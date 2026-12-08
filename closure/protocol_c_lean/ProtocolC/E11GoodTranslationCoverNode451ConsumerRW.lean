/-
  Protocol C — Downstream `487ca603 hyp[5]` (AST Node `451`) -> `79e37ba0` -> `a960a967`
  11-Edge Moser Spindle `CertRW` Consumer Module
  ======================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.E11DisplacedCentreGlobalE1E3RW` ONLY —
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms;
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Directly formalizes the downstream finite-combinatorial `487ca603 -> 79e37ba0 -> a960a967`
  consumer pipeline as closed, `checkDomain`-certified, zero-shadowing
  (`noShadowingNNF [] [] = true`) `TargetCalculus.RWProof` (`CertRW`) proofs:

  0. **Part 0 — Pinned Read-Only Metadata & SHA-256 Digests (`487ca603`, `79e37ba0`, `a960a967`):**
     - `487ca603` (`tree3-e11-same-path-placement-public.json`, `1,457` AST nodes, root `1456`,
       `hyp[5]` = AST node `451`: `¬∃ v3153. (1, v3153) ∈ V86`),
     - `79e37ba0` (`tree3-e11-same-path-placement-geometry.json`, `1,022` AST nodes, root `1021`,
       `arm[3]` = node `684`, `arm[4]` = node `1009`, `presence` = node `780`,
       `exclusion` = node `867`, `proper` = node `1005`),
     - `a960a967` (`upstream_hxc_binding` from `bind_79e37ba0_to_upstream_hxc.py` +
       `receipt_79e37ba0_hxc_binding.json`, comprehending `V8 (L)` to the exact 11 Moser spindle edges).

  1. **Part 1 — Pure First-Order `V5`/`V4`/`V8` Comprehension & 11-Edge Moser Spindle `CertRW`
     Certificates (Zero `ringCtx` Needed):**
     - `certV5PresenceTautologyRW`: `79e37ba0` `arm[4].rhs[0]` (AST node `780`) tautological
       collapse from `V5 (N)` comprehension (`tree3_e11_placement_palette_failures.py:37, 67-75`).
     - `certV4ExclusionTautologyRW`: `79e37ba0` `arm[4].rhs[1]` (AST node `867`) tautological
       collapse from `V4 (E)` comprehension (`tree3_e11_placement_palette_failures.py:38, 76-85`).
     - `certV8Spindle11ForwardRW`: `79e37ba0` `arm[3]` (AST node `684`) forward discharge of all
       11 Moser spindle edge memberships `k ∈ V8` (`k = 0..10`) from `V8` ACA_0 comprehension.
     - `certV8Spindle11BackwardRW`: `79e37ba0` `arm[4].rhs[2]` (AST node `1005`) -> `a960a967`
       `phys_proper_11` collapse (`∀ z, z ∈ V8 → z ∈ V10` from the 11 concrete spindle pairs).
     - `certMoserSpindleNo3ColouringRW`: Direct 7-vertex, 11-edge Moser spindle chromatic
       contradiction (`SPINDLE = [(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(0,5),(4,5),(4,6),(5,6),(3,6)]`:
       no 3-colouring `(c0..c6) ∈ {0,1,2}^7` avoids all 11 edges).
     - `certFiveToThreeSpindleReductionRW`: 5-colouring + outsider `{3, 4}` elimination -> 3-colouring.

  2. **Part 2 — Cleared-Denominator Union-Bound Arithmetic into `487ca603 hyp[5]` (AST Node `451`,
     Shared `ringCtx`):**
     - `certNode451RosterCoverUnionInRing`: Universal `2^40`-cleared selected-roster union bound
       `∀ e j, e ≤ 10 → j ≤ 32 → 7 * (2^19 + 169 * (e + (j + j))) < 2^22`
       (`vol(pairFailure) ≤ 10/2^40 ∧ vol(absent) ≤ 2^-35 → 7*(2^-21 + 169*badPairs) < 2^-18`).
     - `certNode451SpindleCoverUnionInRing`: Universal `2^40`-cleared finite-spindle union bound
       `∀ e j, e ≤ 10 → j ≤ 32 → 7 * (169 * (e + (j + j))) + 11 * 2^16 < 2^22`
       (`vol(pairFailure) ≤ 10/2^40 ∧ vol(absent) ≤ 2^-35 → 7*169*badPairs + 11*2^-24 < 2^-18`).
     - `certNode451CoverNotFullInRing`: Strict cover deficit `∀ b, b < 2^22 → b ≠ 2^22`
       (bad cover cannot exhaust the `2^-18` translation square).

  3. **Part 3 — Master Conjoined Certificate `certNode451ConsumerFull`, Algebraic `rwLen` Bound,
     Soundness & Direct `Nat` Extraction:**
     - Conjoins all 9 certificates into a single closed `CertRW` paying `certDischargeRingCtx` ONCE.
     - Proves `checkDomain`, `noShadowingNNF [] [] = true`, `certNode451ConsumerFull_rwLen_decomp`,
       `rwProof_sound_sequent` soundness, and `certNode451ConsumerFull_extract_nat`.

  4. **Part 4 — Explicit Conditional Plug-In Theorem (`node451_spindle_consumer_conditional`):**
     - Plugs `certE11DisplacedCentreE1E3Full` + `certNode451ConsumerFull` + an explicit conditional
       `Hyp5Node451PlacementWitness` (gated on `DisplacedCentreGlobalE1E3OpenPremises`, keeping
       `PREM-E1-GLOBAL-PROPER-RIGIDITY` & `487ca603 hyp[5]` strictly conditional — ZERO overclaiming!)
       into the downstream `False` (`0 = 1`) contradiction.
-/
import ProtocolC.E11DisplacedCentreGlobalE1E3RW

namespace ProtocolC.E11GoodTranslationCoverNode451ConsumerRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.E11DisplacedCentreGlobalE1E3RW

/-! ## Part 0: Pinned Read-Only Metadata & SHA-256 Digests (`487ca603`, `79e37ba0`, `a960a967`) -/

/-- Exact read-only AST & SHA-256 metadata for `487ca603` (`tree3-e11-same-path-placement-public.json`). -/
def sha256PublicFormula487ca603 : String :=
  "487ca6035cde8c8b3bfbd4c982015563aa6c8869d80ce02b044c3341fa8cde20"
def sha256PublicFile487ca603 : String :=
  "6a6b682fef8321f0b477ad939a5f9c8fa456ce9fead2155d020b1bbdc16bb408"
def public487ca603AstNodes : Nat := 1457
def public487ca603RootNode : Nat := 1456
def public487ca603Hyp5CoverNode : Nat := 451

/-- Exact read-only AST & SHA-256 metadata for `79e37ba0` (`tree3-e11-same-path-placement-geometry.json`). -/
def sha256GeometryFormula79e37ba0 : String :=
  "79e37ba03b39618897bb9c707ddfbe4671f955ace16cd5e1351b1144869b6027"
def sha256GeometryFile79e37ba0 : String :=
  "0a4fd9bfa684bb008f0723104a89979ff047c71423f7e8d36fcb26abb38bbe5d"
def geometry79e37ba0AstNodes : Nat := 1022
def geometry79e37ba0RootNode : Nat := 1021
def geometry79e37ba0Arm3UnitEdgesNode : Nat := 684
def geometry79e37ba0Arm4PresenceNode : Nat := 780
def geometry79e37ba0Arm4ExclusionNode : Nat := 867
def geometry79e37ba0Arm4ProperNode : Nat := 1005
def geometry79e37ba0Arm4RootNode : Nat := 1009

/-- Exact read-only SHA-256 metadata for `a960a967` (`bind_79e37ba0_to_upstream_hxc.py` &
    `receipt_79e37ba0_hxc_binding.json`). -/
def sha256UpstreamHxcBindingA960a967 : String :=
  "a960a967588cda5697b1702e5235c8e37e67c2b8aa33c6e7f0467b6d28844448"
def sha256BridgeHxcTo79e37ba0 : String :=
  "6f7e0860893cb16034ebb4330739c171de5e58b1bffec14a20aece701890c4d9"
def sha256JoinedHxcCutInto487ca603 : String :=
  "962b16bf6f971155d93b784569f62757ca5d6c43098cb0084a85beda430a6a0e"
def sha256BindScript : String :=
  "3ce39cbe1ba3581745d862f06f5865352e77fb0350c5dabca363cbb7dd1189c3"

/-- Exact 11 unit edges of the 7-vertex Moser spindle (`geometry_orbit_proofs.py:64-65`). -/
def moserSpindleEdges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3),
   (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)]

theorem moserSpindleEdges_length : moserSpindleEdges.length = 11 := rfl

/-! ## Section 0: Compact Local `CertRW` Helpers (Pure FO + `ringCtx`) -/

private def packOr2 {a b : NNFForm} {side : List NNFForm}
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

private theorem noShadowingNNF_wrapAllVars_c :
    ∀ (vs ns : List Nat) (body : NNFForm),
      vs.Nodup → (∀ v ∈ vs, v ∉ ns) →
      noShadowingNNF (vs ++ ns) [] body = true →
      noShadowingNNF ns [] (wrapAllVars vs body) = true
  | [], _, _, _, _, h => h
  | v :: vs, ns, body, hnd, hdisj, h => by
    rcases List.nodup_cons.mp hnd with ⟨hvNotIn, hndTail⟩
    have hvNotNs : v ∉ ns := hdisj v List.mem_cons_self
    have hdisjTail : ∀ w ∈ vs, w ∉ v :: ns := by
      intro w hw hmem
      rcases List.mem_cons.mp hmem with rfl | hns
      · exact hvNotIn hw
      · exact hdisj w (List.mem_cons_of_mem v hw) hns
    have hbody' : noShadowingNNF (vs ++ (v :: ns)) [] body = true :=
      noShadowingNNF_mono
        (fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem v h1))
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact List.mem_append.mpr (Or.inl List.mem_cons_self)
            · exact List.mem_append.mpr (Or.inr h3))
        (fun _ h => h) h
    have htail := noShadowingNNF_wrapAllVars_c vs (v :: ns) body hndTail hdisjTail hbody'
    simp [wrapAllVars, noShadowingNNF, hvNotNs, htail]

private def certWrapAllVarsClosedC :
    ∀ (vs : List Nat) (body : NNFForm),
      vs.Nodup → noShadowingNNF vs [] body = true →
      CertRW [body] → CertRW [wrapAllVars vs body]
  | [], _, _, _, p => p
  | v :: vs, body, hnd, hns, p =>
    have hnd' : v ∉ vs ∧ vs.Nodup := List.nodup_cons.mp hnd
    have hnsTail : noShadowingNNF vs [] body = true :=
      noShadowingNNF_mono (fun x hx => List.mem_cons_of_mem v hx) (fun _ h => h) hns
    have hnsAll : noShadowingNNF [] [] (wrapAllVars (v :: vs) body) = true :=
      noShadowingNNF_wrapAllVars_c (v :: vs) [] body hnd (fun _ _ h => by cases h) (by simpa using hns)
    let pInner : CertRW [wrapAllVars vs body] := certWrapAllVarsClosedC vs body hnd'.2 hnsTail p
    mkAllNum (side := []) v (wrapAllVars vs body) v (freeForTermNNF_self v _)
      (fun _ hq => by cases hq) (by simp [freeVarsNNF]) hnsAll (fun _ hq => by cases hq)
      (certCast (by rw [substNNF_self]) pInner)

/-- Weakening from `[.nmem t V, .mem t V]` into any sequent containing both literals. -/
private def memTautIn {side : List NNFForm} (hside : noShadowSeq side) (t : Term) (V : Nat)
    (hN : .nmem t V ∈ side) (hP : .mem t V ∈ side) : CertRW side :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact hN
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact hP
      · cases ht2) hside (certLitTaut (.mem t V) rfl)

/-- Weakening from `[.neq s t, .eq s t]` into any sequent containing both literals. -/
private def eqTautIn {side : List NNFForm} (hside : noShadowSeq side) (s t : Term)
    (hN : .neq s t ∈ side) (hP : .eq s t ∈ side) : CertRW side :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact hN
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact hP
      · cases ht2) hside (certLitTaut (.eq s t) rfl)

/-- Single-`Ax2Subst`, zero-cut membership substitution: `⊢ t ≠ s, t ∈ V, s ∉ V`. -/
private def certMemSubstRev (V : Nat) (s t : Term) : CertRW [.neq t s, .mem t V, .nmem s V] :=
  certCast (by simp [substNNF, dualNNF, substTerm])
    ⟨.ax2Subst [] 0 (.nmem (.var 0) V) t s rfl, noShadowSeq_triple rfl rfl rfl⟩

/-- From `a ≠ x, b ≠ x, a = b ∈ side`, derive `CertRW side`. -/
private def foEqViaRightC {side : List NNFForm} (hside : noShadowSeq side) (a b x : Term)
    (ha : .neq a x ∈ side) (hb : .neq b x ∈ side) (hab : .eq a b ∈ side) : CertRW side :=
  let pSym' : CertRW (.eq x b :: side) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ hb
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · cases ht2) (noShadowSeq_cons_of rfl hside) (certEqSymm b x)
  let pTr' : CertRW (.neq x b :: side) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ ha
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht2 with rfl | ht3
          · exact List.mem_cons_of_mem _ hab
          · cases ht3) (noShadowSeq_cons_of rfl hside) (certEqTrans a x b)
  certCut (.eq x b) hside pSym' pTr'

private def litHyp0C {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq s t :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (certLitTaut (.eq s t) rfl)

private def litHyp1C {φ : NNFForm} {s t : Term} {side : List NNFForm}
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

/-! ## Part 1: Pure First-Order `V5`/`V4`/`V8` & 11-Edge Moser Spindle `CertRW` Certificates -/

/-! ### 1A. `V5 (N)` Presence Tautology (`79e37ba0` `arm[4].rhs[0]`, AST Node `780`) -/

/-- Formula 1 (`tree3_e11_placement_palette_failures.py:37, 67-75`, `79e37ba0` node `780`):
    Under `V5 (N)` comprehension `(a ∈ V7 ∧ a ∉ V22) ∨ (a ∉ V7 ∧ a ∉ V23) → a ∈ V5`,
    avoiding `V5` (`a ∉ V5`) makes `arm[4].rhs[0]` (`(a ∈ V7 → a ∈ V22) ∧ (a ∉ V7 → a ∈ V23)`) tautological!
    In NNF: `∀ a, (((a ∈ V7 ∧ a ∉ V22) ∨ (a ∉ V7 ∧ a ∉ V23)) ∧ a ∉ V5) ∨ a ∈ V5 ∨ ((a ∉ V7 ∨ a ∈ V22) ∧ (a ∈ V7 ∨ a ∈ V23))`. -/
def v5PresenceTautForm : NNFForm :=
  let a := Term.var 0
  let angular := NNFForm.or (.and (.mem a 7) (.nmem a 22)) (.and (.nmem a 7) (.nmem a 23))
  wrapAllVars [0]
    (.or (.and angular (.nmem a 5))
      (.or (.mem a 5)
        (.and (.or (.nmem a 7) (.mem a 22)) (.or (.mem a 7) (.mem a 23)))))

def certV5PresenceTautologyRW : CertRW [v5PresenceTautForm] :=
  let a := Term.var 0
  let cB3 := NNFForm.and (.mem a 7) (.nmem a 22)
  let cB4 := NNFForm.and (.nmem a 7) (.nmem a 23)
  let angular := NNFForm.or cB3 cB4
  let negComp := NNFForm.and angular (.nmem a 5)
  let goalL := NNFForm.or (.nmem a 7) (.mem a 22)
  let goalR := NNFForm.or (.mem a 7) (.mem a 23)
  let goal := NNFForm.and goalL goalR
  -- Prove `⊢ goalL, negComp, a ∈ V5`
  let pL : CertRW [goalL, negComp, .mem a 5] :=
    let s := [.nmem a 7, .mem a 22, .mem a 5]
    have hs : noShadowSeq s := noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl)
    let pAng : CertRW (angular :: s) :=
      certOrIntroLeft cB3 cB4 rfl rfl hs
        (certAndIntro (a := .mem a 7) (b := .nmem a 22) rfl rfl hs
          (memTautIn (noShadowSeq_cons_of rfl hs) a 7 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
          (memTautIn (noShadowSeq_cons_of rfl hs) a 22 List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    let pN5 : CertRW (.nmem a 5 :: s) :=
      memTautIn (noShadowSeq_cons_of rfl hs) a 5 List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    let pNeg : CertRW (negComp :: s) := certAndIntro rfl rfl hs pAng pN5
    packOr2 rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp ht3 with rfl | ht4
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              · cases ht4)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl))) pNeg)
  -- Prove `⊢ goalR, negComp, a ∈ V5`
  let pR : CertRW [goalR, negComp, .mem a 5] :=
    let s := [.mem a 7, .mem a 23, .mem a 5]
    have hs : noShadowSeq s := noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl)
    let pAng : CertRW (angular :: s) :=
      certOrIntroRight cB3 cB4 rfl rfl hs
        (certAndIntro (a := .nmem a 7) (b := .nmem a 23) rfl rfl hs
          (memTautIn (noShadowSeq_cons_of rfl hs) a 7 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))
          (memTautIn (noShadowSeq_cons_of rfl hs) a 23 List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    let pN5 : CertRW (.nmem a 5 :: s) :=
      memTautIn (noShadowSeq_cons_of rfl hs) a 5 List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    let pNeg : CertRW (negComp :: s) := certAndIntro rfl rfl hs pAng pN5
    packOr2 rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp ht3 with rfl | ht4
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              · cases ht4)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl))) pNeg)
  let pGoal : CertRW [goal, negComp, .mem a 5] :=
    certAndIntro rfl rfl (noShadowSeq_pair rfl rfl) pL pR
  let pStep1 : CertRW [.or (.mem a 5) goal, negComp] :=
    packOr2 rfl rfl (noShadowSeq_singleton rfl)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_self
            · cases ht3) (noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl)) pGoal)
  let pBody : CertRW [.or negComp (.or (.mem a 5) goal)] :=
    packOr2 rfl rfl (fun _ h => by cases h)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · cases ht2) (noShadowSeq_pair rfl rfl) pStep1)
  certWrapAllVarsClosedC [0] _ (by decide) rfl pBody

/-! ### 1B. `V4 (E)` Exclusion Tautology (`79e37ba0` `arm[4].rhs[1]`, AST Node `867`) -/

/-- Formula 2 (`tree3_e11_placement_palette_failures.py:38, 76-85`, `79e37ba0` node `867`):
    Under `V4 (E)` comprehension `((i ∈ V20 ∧ (i ∈ V30 ∨ i ∈ V31)) ∨ (i ∈ V21 ∧ (i ∈ V32 ∨ i ∈ V33))) → i ∈ V4`,
    avoiding `V4` (`i ∉ V4`) makes `arm[4].rhs[1]` (`(i ∈ V20 → i ∉ V30 ∧ i ∉ V31) ∧ (i ∈ V21 → i ∉ V32 ∧ i ∉ V33)`) tautological! -/
def v4ExclusionTautForm : NNFForm :=
  let i := Term.var 0
  let conf3 := NNFForm.and (.mem i 20) (.or (.mem i 30) (.mem i 31))
  let conf4 := NNFForm.and (.mem i 21) (.or (.mem i 32) (.mem i 33))
  let conflict := NNFForm.or conf3 conf4
  wrapAllVars [0]
    (.or (.and conflict (.nmem i 4))
      (.or (.mem i 4)
        (.and (.or (.nmem i 20) (.and (.nmem i 30) (.nmem i 31)))
              (.or (.nmem i 21) (.and (.nmem i 32) (.nmem i 33))))))

/-- Clean zero-branch helper for `certV4ExclusionTautologyRW`: prove
    `⊢ (i ∉ cV ∨ (i ∉ lV ∧ i ∉ rV)), conflict ∧ i ∉ 4, i ∈ 4`
    given a conflict-injection closure `inj`. -/
private def v4ExclArm (cV lV rV : Nat) (conflict : NNFForm) (hConf : noShadowingNNF [] [] conflict = true)
    (inj : ∀ {s : List NNFForm}, noShadowSeq s →
      CertRW (.and (.mem (.var 0) cV) (.or (.mem (.var 0) lV) (.mem (.var 0) rV)) :: s) →
      CertRW (conflict :: s)) :
    CertRW [.or (.nmem (.var 0) cV) (.and (.nmem (.var 0) lV) (.nmem (.var 0) rV)),
            .and conflict (.nmem (.var 0) 4), .mem (.var 0) 4] :=
  let i := Term.var 0
  let negComp := NNFForm.and conflict (.nmem i 4)
  have hNegC : noShadowingNNF [] [] negComp = true := by simp [negComp, noShadowingNNF, hConf]
  -- Left conjunct: `⊢ i ∉ lV, i ∉ cV, negComp, i ∈ 4`
  let sL := [.nmem i lV, .nmem i cV, .mem i 4]
  have hsL : noShadowSeq sL := noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl)
  let pL : CertRW [.nmem i lV, .nmem i cV, negComp, .mem i 4] :=
    let pDisj : CertRW (.or (.mem i lV) (.mem i rV) :: sL) :=
      certOrIntroLeft (.mem i lV) (.mem i rV) rfl rfl hsL
        (memTautIn (noShadowSeq_cons_of rfl hsL) i lV (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
    let pC : CertRW (.mem i cV :: sL) :=
      memTautIn (noShadowSeq_cons_of rfl hsL) i cV
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
    let pN4 : CertRW (.nmem i 4 :: sL) :=
      memTautIn (noShadowSeq_cons_of rfl hsL) i 4 List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    let pNeg : CertRW (negComp :: sL) := certAndIntro hConf rfl hsL (inj hsL (certAndIntro rfl rfl hsL pC pDisj)) pN4
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht2 with rfl | ht3
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht3 with rfl | ht4
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · cases ht4)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_pair hNegC rfl))) pNeg
  -- Right conjunct: `⊢ i ∉ rV, i ∉ cV, negComp, i ∈ 4`
  let sR := [.nmem i rV, .nmem i cV, .mem i 4]
  have hsR : noShadowSeq sR := noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl)
  let pR : CertRW [.nmem i rV, .nmem i cV, negComp, .mem i 4] :=
    let pDisj : CertRW (.or (.mem i lV) (.mem i rV) :: sR) :=
      certOrIntroRight (.mem i lV) (.mem i rV) rfl rfl hsR
        (memTautIn (noShadowSeq_cons_of rfl hsR) i rV (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
    let pC : CertRW (.mem i cV :: sR) :=
      memTautIn (noShadowSeq_cons_of rfl hsR) i cV
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
    let pN4 : CertRW (.nmem i 4 :: sR) :=
      memTautIn (noShadowSeq_cons_of rfl hsR) i 4 List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    let pNeg : CertRW (negComp :: sR) := certAndIntro hConf rfl hsR (inj hsR (certAndIntro rfl rfl hsR pC pDisj)) pN4
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht2 with rfl | ht3
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht3 with rfl | ht4
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · cases ht4)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_pair hNegC rfl))) pNeg
  let pAnd : CertRW [.and (.nmem i lV) (.nmem i rV), .nmem i cV, negComp, .mem i 4] :=
    certAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_pair hNegC rfl)) pL pR
  packOr2 rfl rfl (noShadowSeq_pair hNegC rfl)
    (certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_pair hNegC rfl))) pAnd)

def certV4ExclusionTautologyRW : CertRW [v4ExclusionTautForm] :=
  let i := Term.var 0
  let conf3 := NNFForm.and (.mem i 20) (.or (.mem i 30) (.mem i 31))
  let conf4 := NNFForm.and (.mem i 21) (.or (.mem i 32) (.mem i 33))
  let conflict := NNFForm.or conf3 conf4
  let negComp := NNFForm.and conflict (.nmem i 4)
  let g3 := NNFForm.or (.nmem i 20) (.and (.nmem i 30) (.nmem i 31))
  let g4 := NNFForm.or (.nmem i 21) (.and (.nmem i 32) (.nmem i 33))
  let goal := NNFForm.and g3 g4
  let p3 := v4ExclArm 20 30 31 conflict rfl (fun hs p => certOrIntroLeft conf3 conf4 rfl rfl hs p)
  let p4 := v4ExclArm 21 32 33 conflict rfl (fun hs p => certOrIntroRight conf3 conf4 rfl rfl hs p)
  let pGoal : CertRW [goal, negComp, .mem i 4] :=
    certAndIntro rfl rfl (noShadowSeq_pair rfl rfl) p3 p4
  let pStep1 : CertRW [.or (.mem i 4) goal, negComp] :=
    packOr2 rfl rfl (noShadowSeq_singleton rfl)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_self
            · cases ht3) (noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl)) pGoal)
  let pBody : CertRW [.or negComp (.or (.mem i 4) goal)] :=
    packOr2 rfl rfl (fun _ h => by cases h)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · cases ht2) (noShadowSeq_pair rfl rfl) pStep1)
  certWrapAllVarsClosedC [0] _ (by decide) rfl pBody

/-! ### 1C. `V8 (L)` 11-Edge Moser Spindle Comprehension — Forward (`arm[3]` Node `684`) &
    Backward `phys_proper_11` Collapse (`arm[4].rhs[2]` Node `1005` -> `a960a967`) -/

/-- Exact 11-edge disjunction `⋁_{k=0}^{10} z = numeral k` indexing `moserSpindleEdges`. -/
def spindle11Disj (z : Term) : NNFForm :=
  let rec go : List Nat → NNFForm
    | [] => .eq z (numeral 0)
    | [k] => .eq z (numeral k)
    | k :: ks => .or (.eq z (numeral k)) (go ks)
  go [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- Conjunction `⋀_{k=0}^{10} numeral k ∈ V` for all 11 Moser spindle edges. -/
def spindle11AllMem (V : Nat) : NNFForm :=
  let rec go : List Nat → NNFForm
    | [] => .mem (numeral 0) V
    | [k] => .mem (numeral k) V
    | k :: ks => .and (.mem (numeral k) V) (go ks)
  go [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- Disjunction `⋁_{k=0}^{10} numeral k ∉ V` (exact NNF dual of `spindle11AllMem V`). -/
def spindle11AnyNmem (V : Nat) : NNFForm :=
  let rec go : List Nat → NNFForm
    | [] => .nmem (numeral 0) V
    | [k] => .nmem (numeral k) V
    | k :: ks => .or (.nmem (numeral k) V) (go ks)
  go [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- Dual of `spindle11Disj z`: `⋀_{k=0}^{10} z ≠ numeral k`. -/
def spindle11AllNeq (z : Term) : NNFForm :=
  let rec go : List Nat → NNFForm
    | [] => .neq z (numeral 0)
    | [k] => .neq z (numeral k)
    | k :: ks => .and (.neq z (numeral k)) (go ks)
  go [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- Formula 3 (`79e37ba0` `arm[3]` AST node `684`, `bind_79e37ba0_to_upstream_hxc.py:149-185`):
    Forward `V8 (L)` ACA_0 comprehension:
    `(∀ z, (⋁_{k=0}^{10} z = k) → z ∈ V8) → ⋀_{k=0}^{10} k ∈ V8`.
    In NNF: `(∃ z, (⋁_{k=0}^{10} z = k) ∧ z ∉ V8) ∨ ⋀_{k=0}^{10} k ∈ V8`. -/
def v8Spindle11ForwardForm : NNFForm :=
  .or (.ex 0 (.and (spindle11Disj (.var 0)) (.nmem (.var 0) 8)))
      (spindle11AllMem 8)

private def proveInSpindle11Disj {side : List NNFForm} (hside : noShadowSeq side) :
    ∀ (ks : List Nat) (k : Nat), k ∈ ks →
      CertRW (spindle11Disj.go (numeral k) ks :: side)
  | [], _, h => False.elim (by cases h)
  | [j], k, h => by
    have hk : k = j := by simpa using h
    subst hk
    exact certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · cases ht) (noShadowSeq_cons_of rfl hside) (certEqRefl (numeral k))
  | j :: j2 :: js, k, h => by
    by_cases hkj : k = j
    · subst hkj
      have hnsR : noShadowingNNF [] [] (spindle11Disj.go (numeral k) (j2 :: js)) = true := by
        clear hside h
        induction (j2 :: js) with
        | nil => rfl
        | cons x xs ih =>
          cases xs with
          | nil => rfl
          | cons y ys => simp [spindle11Disj.go, noShadowingNNF, ih]
      exact certOrIntroLeft (.eq (numeral k) (numeral k)) _ rfl hnsR hside
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_self
          · cases ht) (noShadowSeq_cons_of rfl hside) (certEqRefl (numeral k)))
    · have hkTail : k ∈ j2 :: js := by
        rcases List.mem_cons.mp h with rfl | ht
        · exact False.elim (hkj rfl)
        · exact ht
      have hnsR : noShadowingNNF [] [] (spindle11Disj.go (numeral k) (j2 :: js)) = true := by
        clear hside h hkTail hkj
        induction (j2 :: js) with
        | nil => rfl
        | cons x xs ih =>
          cases xs with
          | nil => rfl
          | cons y ys => simp [spindle11Disj.go, noShadowingNNF, ih]
      exact certOrIntroRight (.eq (numeral k) (numeral j)) _ rfl hnsR hside
        (proveInSpindle11Disj hside (j2 :: js) k hkTail)

private def v8ForwardEdge (k : Nat) (hk : k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) :
    CertRW [.mem (numeral k) 8, .ex 0 (.and (spindle11Disj (.var 0)) (.nmem (.var 0) 8))] :=
  let exF := NNFForm.ex 0 (.and (spindle11Disj (.var 0)) (.nmem (.var 0) 8))
  let s := [.mem (numeral k) 8]
  have hs : noShadowSeq s := noShadowSeq_singleton rfl
  have hSub : substNNF 0 (numeral k) (.and (spindle11Disj (.var 0)) (.nmem (.var 0) 8)) =
      .and (spindle11Disj (numeral k)) (.nmem (numeral k) 8) := by
    simp [spindle11Disj, spindle11Disj.go, substNNF, substTerm, numeral]
  have hFree : freeForTermNNF 0 (numeral k) (.and (spindle11Disj (.var 0)) (.nmem (.var 0) 8)) = true := by
    simp [spindle11Disj, spindle11Disj.go, freeForTermNNF]
  have hnsDisj : noShadowingNNF [] [] (spindle11Disj (numeral k)) = true := by
    simp [spindle11Disj, spindle11Disj.go, noShadowingNNF]
  let pDisj : CertRW (spindle11Disj (numeral k) :: s) :=
    proveInSpindle11Disj hs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] k hk
  let pNmem : CertRW (.nmem (numeral k) 8 :: s) :=
    memTautIn (noShadowSeq_cons_of rfl hs) (numeral k) 8 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  let pEx : CertRW (exF :: s) :=
    certExNumIntro 0 (.and (spindle11Disj (.var 0)) (.nmem (.var 0) 8)) (numeral k) hFree rfl hs
      (certCast (by rw [hSub]) (certAndIntro hnsDisj rfl hs pDisj pNmem))
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2) (noShadowSeq_pair rfl rfl) pEx

def certV8Spindle11ForwardRW : CertRW [v8Spindle11ForwardForm] :=
  let exF := NNFForm.ex 0 (.and (spindle11Disj (.var 0)) (.nmem (.var 0) 8))
  let hEx : noShadowSeq [exF] := noShadowSeq_singleton rfl
  let e (k : Nat) (hk : k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) := v8ForwardEdge k hk
  let c9_10 := certAndIntro rfl rfl hEx (e 9 (by decide)) (e 10 (by decide))
  let c8 := certAndIntro rfl rfl hEx (e 8 (by decide)) c9_10
  let c7 := certAndIntro rfl rfl hEx (e 7 (by decide)) c8
  let c6 := certAndIntro rfl rfl hEx (e 6 (by decide)) c7
  let c5 := certAndIntro rfl rfl hEx (e 5 (by decide)) c6
  let c4 := certAndIntro rfl rfl hEx (e 4 (by decide)) c5
  let c3 := certAndIntro rfl rfl hEx (e 3 (by decide)) c4
  let c2 := certAndIntro rfl rfl hEx (e 2 (by decide)) c3
  let c1 := certAndIntro rfl rfl hEx (e 1 (by decide)) c2
  let c0 : CertRW [spindle11AllMem 8, exF] := certAndIntro rfl rfl hEx (e 0 (by decide)) c1
  packOr2 rfl rfl (fun _ h => by cases h)
    (certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · cases ht2) (noShadowSeq_pair rfl rfl) c0)

/-- Formula 4 (`79e37ba0` `arm[4].rhs[2]` AST node `1005` -> `a960a967` `phys_proper_11`):
    Backward `V8 (L)` collapse:
    `(∀ z, z ∈ V8 → ⋁_{k=0}^{10} z = k) → (⋀_{k=0}^{10} k ∈ V10) → ∀ z, z ∈ V8 → z ∈ V10`.
    In NNF: `(∃ w, w ∈ V8 ∧ ⋀_{k=0}^{10} w ≠ k) ∨ (⋁_{k=0}^{10} k ∉ V10) ∨ (∀ z, z ∉ V8 ∨ z ∈ V10)`. -/
def v8Spindle11BackwardForm : NNFForm :=
  .or (.ex 1 (.and (.mem (.var 1) 8) (spindle11AllNeq (.var 1))))
    (.or (spindle11AnyNmem 10)
      (.all 0 (.or (.nmem (.var 0) 8) (.mem (.var 0) 10))))

private def v8BackEdge (k : Nat) (hk : k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])
    {side : List NNFForm} (hside : noShadowSeq side)
    (hMem : .mem (.var 0) 10 ∈ side) :
    CertRW (.neq (.var 0) (numeral k) :: spindle11AnyNmem 10 :: side) :=
  let rec injectNmem : ∀ (ks : List Nat) (j : Nat), j ∈ ks →
      CertRW (.nmem (numeral j) 10 :: .neq (.var 0) (numeral j) :: side) →
      CertRW (spindle11AnyNmem.go 10 ks :: .neq (.var 0) (numeral j) :: side)
    | [], _, h, _ => False.elim (by cases h)
    | [m], j, h, p => by
      have hm : j = m := by simpa using h
      subst hm; exact p
    | m :: m2 :: ms, j, h, p => by
      have hnsR : noShadowingNNF [] [] (spindle11AnyNmem.go 10 (m2 :: ms)) = true := by
        clear hside hMem h p
        induction (m2 :: ms) with
        | nil => rfl
        | cons x xs ih =>
          cases xs with
          | nil => rfl
          | cons y ys => simp [spindle11AnyNmem.go, noShadowingNNF, ih]
      by_cases hjm : j = m
      · subst hjm
        exact certOrIntroLeft (.nmem (numeral j) 10) _ rfl hnsR (noShadowSeq_cons_of rfl hside) p
      · have hjTail : j ∈ m2 :: ms := by
          rcases List.mem_cons.mp h with rfl | ht
          · exact False.elim (hjm rfl)
          · exact ht
        exact certOrIntroRight (.nmem (numeral m) 10) _ rfl hnsR (noShadowSeq_cons_of rfl hside)
          (injectNmem (m2 :: ms) j hjTail p)
  let pSubst : CertRW (.nmem (numeral k) 10 :: .neq (.var 0) (numeral k) :: side) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hMem)
        · rcases List.mem_cons.mp ht2 with rfl | ht3
          · exact List.mem_cons_self
          · cases ht3) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
      (certMemSubstRev 10 (numeral k) (.var 0))
  let pInj := injectNmem [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] k hk pSubst
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pInj

def certV8Spindle11BackwardRW : CertRW [v8Spindle11BackwardForm] :=
  let z := Term.var 0
  let exF := NNFForm.ex 1 (.and (.mem (.var 1) 8) (spindle11AllNeq (.var 1)))
  let anyF := spindle11AnyNmem 10
  let sBase : List NNFForm := [.nmem z 8, .mem z 10]
  have hsBase : noShadowSeq sBase := noShadowSeq_pair rfl rfl
  let sMid : List NNFForm := anyF :: sBase
  have hsMid : noShadowSeq sMid := noShadowSeq_cons_of rfl hsBase
  let e (k : Nat) (hk : k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) :=
    v8BackEdge k hk hsBase (List.mem_cons_of_mem _ List.mem_cons_self)
  let c9_10 := certAndIntro rfl rfl hsMid (e 9 (by decide)) (e 10 (by decide))
  let c8 := certAndIntro rfl rfl hsMid (e 8 (by decide)) c9_10
  let c7 := certAndIntro rfl rfl hsMid (e 7 (by decide)) c8
  let c6 := certAndIntro rfl rfl hsMid (e 6 (by decide)) c7
  let c5 := certAndIntro rfl rfl hsMid (e 5 (by decide)) c6
  let c4 := certAndIntro rfl rfl hsMid (e 4 (by decide)) c5
  let c3 := certAndIntro rfl rfl hsMid (e 3 (by decide)) c4
  let c2 := certAndIntro rfl rfl hsMid (e 2 (by decide)) c3
  let c1 := certAndIntro rfl rfl hsMid (e 1 (by decide)) c2
  let pAllNeq : CertRW (spindle11AllNeq z :: sMid) := certAndIntro rfl rfl hsMid (e 0 (by decide)) c1
  let pMem8 : CertRW (.mem z 8 :: sMid) :=
    memTautIn (noShadowSeq_cons_of rfl hsMid) z 8
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
  have hSub : substNNF 1 z (.and (.mem (.var 1) 8) (spindle11AllNeq (.var 1))) =
      .and (.mem z 8) (spindle11AllNeq z) := by
    simp [z, spindle11AllNeq, spindle11AllNeq.go, substNNF, substTerm, numeral]
  have hFree : freeForTermNNF 1 z (.and (.mem (.var 1) 8) (spindle11AllNeq (.var 1))) = true := by
    simp [z, spindle11AllNeq, spindle11AllNeq.go, freeForTermNNF]
  let pEx : CertRW (exF :: sMid) :=
    certExNumIntro 1 (.and (.mem (.var 1) 8) (spindle11AllNeq (.var 1))) z hFree rfl hsMid
      (certCast (by rw [hSub]) (certAndIntro rfl rfl hsMid pMem8 pAllNeq))
  let pOrZ : CertRW [.or (.nmem z 8) (.mem z 10), exF, anyF] :=
    packOr2 rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp ht3 with rfl | ht4
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · cases ht4)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl))) pEx)
  have h0_fresh : ∀ q ∈ [exF, anyF], 0 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [exF, spindle11AllNeq, spindle11AllNeq.go, freeVarsNNF, termVars, numeral]
    · rcases List.mem_cons.mp ht with rfl | ht2
      · simp [anyF, spindle11AnyNmem, spindle11AnyNmem.go, freeVarsNNF, termVars, numeral]
      · cases ht2
  let pAllZ : CertRW [.all 0 (.or (.nmem z 8) (.mem z 10)), exF, anyF] :=
    mkAllNum 0 (.or (.nmem z 8) (.mem z 10)) 0 (freeForTermNNF_self 0 _) h0_fresh
      (by simp [freeVarsNNF]) rfl (noShadowSeq_pair rfl rfl) (certCast (by rw [substNNF_self]) pOrZ)
  let pStep1 : CertRW [.or anyF (.all 0 (.or (.nmem z 8) (.mem z 10))), exF] :=
    packOr2 rfl rfl (noShadowSeq_singleton rfl)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_self
            · cases ht3) (noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl)) pAllZ)
  packOr2 rfl rfl (fun _ h => by cases h)
    (certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · cases ht2) (noShadowSeq_pair rfl rfl) pStep1)

/-! ### 1D. 7-Vertex, 11-Edge Moser Spindle Chromatic Contradiction (`certMoserSpindleNo3ColouringRW`) -/

/-- NNF negation of 3-colouring `x ∈ {0, 1, 2}`: `x ≠ 0 ∧ (x ≠ 1 ∧ x ≠ 2)`. -/
abbrev notTriCol (x : Term) : NNFForm :=
  .and (.neq x (numeral 0)) (.and (.neq x (numeral 1)) (.neq x (numeral 2)))

/-- Helper: given `a ≠ uA, b ≠ uB, c ≠ uC ∈ s` with `{uA, uB, uC} = {0, 1, 2}` and
    `a = d, b = d, c = d ∈ s`, split `notTriCol d` (`d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 2`) to close `notTriCol d :: s`! -/
private def diamondCloseD (a b c d : Term) (uA uB uC : Nat)
    {s : List NNFForm} (hs : noShadowSeq s)
    (hA : .neq a (numeral uA) ∈ s) (hB : .neq b (numeral uB) ∈ s) (hC : .neq c (numeral uC) ∈ s)
    (hAD : .eq a d ∈ s) (hBD : .eq b d ∈ s) (hCD : .eq c d ∈ s)
    (hCov : ∀ u ∈ [0, 1, 2], u = uA ∨ u = uB ∨ u = uC) :
    CertRW (notTriCol d :: s) :=
  let closeU (u : Nat) (hu : u ∈ [0, 1, 2]) : CertRW (.neq d (numeral u) :: s) :=
    let hs' := noShadowSeq_cons_of rfl hs
    if h0 : u = uA then
      foEqViaRightC hs' a d (numeral u) (h0 ▸ List.mem_cons_of_mem _ hA) List.mem_cons_self (List.mem_cons_of_mem _ hAD)
    else if h1 : u = uB then
      foEqViaRightC hs' b d (numeral u) (h1 ▸ List.mem_cons_of_mem _ hB) List.mem_cons_self (List.mem_cons_of_mem _ hBD)
    else
      have h2 : u = uC := by
        rcases hCov u hu with rfl | rfl | rfl
        · exact False.elim (h0 rfl)
        · exact False.elim (h1 rfl)
        · rfl
      foEqViaRightC hs' c d (numeral u) (h2 ▸ List.mem_cons_of_mem _ hC) List.mem_cons_self (List.mem_cons_of_mem _ hCD)
  certAndIntro (a := .neq d (numeral 0)) (b := .and (.neq d (numeral 1)) (.neq d (numeral 2)))
    rfl rfl hs (closeU 0 (by decide))
    (certAndIntro (a := .neq d (numeral 1)) (b := .neq d (numeral 2))
      rfl rfl hs (closeU 1 (by decide)) (closeU 2 (by decide)))

/-- Helper: given `a ≠ uA, b ≠ uB ∈ s` (`uA ≠ uB`, both in `{0,1,2}`), split `notTriCol c` and close `notTriCol c :: notTriCol d :: s`! -/
private def diamondCloseCD (a b c d : Term) (uA uB uC : Nat)
    {s : List NNFForm} (hs : noShadowSeq s)
    (hA : .neq a (numeral uA) ∈ s) (hB : .neq b (numeral uB) ∈ s)
    (hAC : .eq a c ∈ s) (hBC : .eq b c ∈ s)
    (hAD : .eq a d ∈ s) (hBD : .eq b d ∈ s) (hCD : .eq c d ∈ s)
    (hCov : ∀ u ∈ [0, 1, 2], u = uA ∨ u = uB ∨ u = uC) :
    CertRW (notTriCol c :: notTriCol d :: s) :=
  let sD := notTriCol d :: s
  have hsD : noShadowSeq sD := noShadowSeq_cons_of rfl hs
  let closeU (u : Nat) (hu : u ∈ [0, 1, 2]) : CertRW (.neq c (numeral u) :: sD) :=
    let hs' := noShadowSeq_cons_of rfl hsD
    if h0 : u = uA then
      foEqViaRightC hs' a c (numeral u)
        (h0 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA)) List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hAC))
    else if h1 : u = uB then
      foEqViaRightC hs' b c (numeral u)
        (h1 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB)) List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hBC))
    else
      have h2 : u = uC := by
        rcases hCov u hu with rfl | rfl | rfl
        · exact False.elim (h0 rfl)
        · exact False.elim (h1 rfl)
        · rfl
      let sC := .neq c (numeral u) :: s
      have hsC : noShadowSeq sC := noShadowSeq_cons_of rfl hs
      let pD : CertRW (notTriCol d :: sC) :=
        diamondCloseD a b c d uA uB uC hsC
          (List.mem_cons_of_mem _ hA) (List.mem_cons_of_mem _ hB) (h2 ▸ List.mem_cons_self)
          (List.mem_cons_of_mem _ hAD) (List.mem_cons_of_mem _ hBD) (List.mem_cons_of_mem _ hCD) hCov
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2)) hs' pD
  certAndIntro (a := .neq c (numeral 0)) (b := .and (.neq c (numeral 1)) (.neq c (numeral 2)))
    rfl rfl hsD (closeU 0 (by decide))
    (certAndIntro (a := .neq c (numeral 1)) (b := .neq c (numeral 2))
      rfl rfl hsD (closeU 1 (by decide)) (closeU 2 (by decide)))

/-- Core diamond apex-equality `CertRW` (`K_4 \ {(a, d)}` on 3 colours forces `a = d`):
    `⊢ notTriCol a, notTriCol b, notTriCol c, notTriCol d, a = b, a = c, b = c, b = d, c = d, a = d, side`. -/
def certDiamondApexEq {side : List NNFForm} (hside : noShadowSeq side) (a b c d : Term) :
    CertRW (notTriCol a :: notTriCol b :: notTriCol c :: notTriCol d ::
            .eq a b :: .eq a c :: .eq b c :: .eq b d :: .eq c d :: .eq a d :: side) :=
  let eqs := [.eq a b, .eq a c, .eq b c, .eq b d, .eq c d, .eq a d] ++ side
  have heqs : noShadowSeq eqs :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)))))
  let sBCD := notTriCol b :: notTriCol c :: notTriCol d :: eqs
  have hsBCD : noShadowSeq sBCD := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl heqs))
  let branchA (uA u1 u2 : Nat) (hCov12 : ∀ u ∈ [0, 1, 2], u = uA ∨ u = u1 ∨ u = u2)
      (hCov21 : ∀ u ∈ [0, 1, 2], u = uA ∨ u = u2 ∨ u = u1) :
      CertRW (.neq a (numeral uA) :: sBCD) :=
    let sCD := notTriCol c :: notTriCol d :: .neq a (numeral uA) :: eqs
    have hsCD : noShadowSeq sCD := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl heqs))
    let closeB (uB : Nat) (huB : uB ∈ [0, 1, 2]) : CertRW (.neq b (numeral uB) :: sCD) :=
      let hs' := noShadowSeq_cons_of rfl hsCD
      if h0 : uB = uA then
        foEqViaRightC hs' a b (numeral uB)
          (h0 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      else
        let uC := if uB = u1 then u2 else u1
        have hCov : ∀ u ∈ [0, 1, 2], u = uA ∨ u = uB ∨ u = uC := by
          by_cases hb1 : uB = u1
          · subst hb1; simpa [uC] using hCov12
          · have hb2 : uB = u2 := by
              rcases hCov12 uB huB with rfl | rfl | rfl
              · exact False.elim (h0 rfl)
              · exact False.elim (hb1 rfl)
              · rfl
            subst hb2; simpa [uC, hb1] using hCov21
        let sAB := .neq b (numeral uB) :: .neq a (numeral uA) :: eqs
        have hsAB : noShadowSeq sAB := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl heqs)
        let pCD : CertRW (notTriCol c :: notTriCol d :: sAB) :=
          diamondCloseCD a b c d uA uB uC hsAB
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
            hCov
        certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp ht2 with rfl | ht3
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht3))) hs' pCD
    let pB : CertRW (notTriCol b :: sCD) :=
      certAndIntro (a := .neq b (numeral 0)) (b := .and (.neq b (numeral 1)) (.neq b (numeral 2)))
        rfl rfl hsCD (closeB 0 (by decide))
        (certAndIntro (a := .neq b (numeral 1)) (b := .neq b (numeral 2))
          rfl rfl hsCD (closeB 1 (by decide)) (closeB 2 (by decide)))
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
      (noShadowSeq_cons_of rfl hsBCD) pB
  certAndIntro (a := .neq a (numeral 0)) (b := .and (.neq a (numeral 1)) (.neq a (numeral 2)))
    rfl rfl hsBCD
    (branchA 0 1 2 (by decide) (by decide))
    (certAndIntro (a := .neq a (numeral 1)) (b := .neq a (numeral 2))
      rfl rfl hsBCD
      (branchA 1 0 2 (by decide) (by decide))
      (branchA 2 0 1 (by decide) (by decide)))

/-- Right-nested disjunction of a non-empty list of formulas. -/
def bigOrList : List NNFForm → NNFForm
  | [] => .neq .zero .zero
  | [f] => f
  | f :: fs => .or f (bigOrList fs)

private theorem noShadow_bigOrList : ∀ fs : List NNFForm,
    (∀ f ∈ fs, noShadowingNNF [] [] f = true) → noShadowingNNF [] [] (bigOrList fs) = true
  | [], _ => rfl
  | [f], h => h f List.mem_cons_self
  | f :: g :: fs, h => by
    simp [bigOrList, noShadowingNNF, h f List.mem_cons_self,
      noShadow_bigOrList (g :: fs) (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Pack a sequent `fs` into `[bigOrList fs]` via `packOr2`. -/
private def packBigOr : ∀ (fs : List NNFForm) (side : List NNFForm),
    noShadowSeq fs → noShadowSeq side →
    CertRW (fs ++ side) → CertRW (bigOrList fs :: side)
  | [], _, _, hside, p =>
    certWk (fun f hf => List.mem_cons_of_mem _ hf) (noShadowSeq_cons_of rfl hside) p
  | [_], _, _, _, p => p
  | f :: g :: fs, side, hfs, hside, p =>
    have hf : noShadowingNNF [] [] f = true := hfs f List.mem_cons_self
    have htail : noShadowSeq (g :: fs) := fun x hx => hfs x (List.mem_cons_of_mem _ hx)
    have hBig : noShadowingNNF [] [] (bigOrList (g :: fs)) = true := noShadow_bigOrList (g :: fs) htail
    let pSwap : CertRW ((g :: fs) ++ (f :: side)) :=
      certWk (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | ht
        · exact List.mem_append.mpr (Or.inr List.mem_cons_self)
        · rcases List.mem_append.mp ht with h1 | h2
          · exact List.mem_append.mpr (Or.inl h1)
          · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2)))
        (fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact htail x h1
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hf
            · exact hside x h3) p
    let pRec : CertRW (bigOrList (g :: fs) :: f :: side) :=
      packBigOr (g :: fs) (f :: side) htail (noShadowSeq_cons_of hf hside) pSwap
    packOr2 hf hBig hside
      (certWk (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
        (noShadowSeq_cons_of hf (noShadowSeq_cons_of hBig hside)) pRec)

/-- The 18-disjunct body of the 7-vertex, 11-edge Moser spindle chromatic contradiction:
    7 vertex 3-colouring hypotheses + all 11 exact `moserSpindleEdges` equalities. -/
def moserSpindleClauseList : List NNFForm :=
  [notTriCol (.var 0), notTriCol (.var 1), notTriCol (.var 2), notTriCol (.var 3),
   notTriCol (.var 4), notTriCol (.var 5), notTriCol (.var 6),
   .eq (.var 0) (.var 1), .eq (.var 0) (.var 2), .eq (.var 1) (.var 2),
   .eq (.var 1) (.var 3), .eq (.var 2) (.var 3),
   .eq (.var 0) (.var 4), .eq (.var 0) (.var 5), .eq (.var 4) (.var 5),
   .eq (.var 4) (.var 6), .eq (.var 5) (.var 6),
   .eq (.var 3) (.var 6)]

/-- Formula 5 (`geometry_orbit_proofs.py:64-65`, `tree3_e11_point_mass.py`):
    `∀ c0..c6, (⋀_{v=0}^6 c_v ∈ {0, 1, 2}) → ⋁_{(u,v) ∈ SPINDLE} c_u = c_v`. -/
def moserSpindleNo3ColForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4, 5, 6] (bigOrList moserSpindleClauseList)

/-- Standalone closed `CertRW` refuting any 3-colouring of the 7-vertex, 11-edge Moser spindle
    by applying `certDiamondApexEq` to `(c0,c1,c2,c3)` and `(c0,c4,c5,c6)` + transitivity onto `(c3,c6)`! -/
def certMoserSpindleNo3ColouringRW : CertRW [moserSpindleNo3ColForm] :=
  let c0 := Term.var 0; let c1 := Term.var 1; let c2 := Term.var 2; let c3 := Term.var 3
  let c4 := Term.var 4; let c5 := Term.var 5; let c6 := Term.var 6
  let base := moserSpindleClauseList
  have hbase : noShadowSeq base := by
    intro f hf
    simp only [base, moserSpindleClauseList, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  -- Diamond 1 (`0,1,2,3`): `⊢ c0 = c3, base`
  let p03 : CertRW (.eq c0 c3 :: base) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [base, moserSpindleClauseList, c0, c1, c2, c3])
      (noShadowSeq_cons_of rfl hbase) (certDiamondApexEq (side := []) (fun _ h => by cases h) c0 c1 c2 c3)
  -- Diamond 2 (`0,4,5,6`): `⊢ c0 = c6, base`
  let p06 : CertRW (.eq c0 c6 :: base) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [base, moserSpindleClauseList, c0, c4, c5, c6])
      (noShadowSeq_cons_of rfl hbase) (certDiamondApexEq (side := []) (fun _ h => by cases h) c0 c4 c5 c6)
  -- From `c0 = c3` and `c0 = c6`, derive `c3 = c6` (which is already in `base`!) via `certEqSymm` + `certEqTrans`
  let pSym : CertRW (.eq c3 c0 :: .neq c0 c3 :: base) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hbase)) (certEqSymm c0 c3)
  let pTr : CertRW (.neq c3 c0 :: .neq c0 c6 :: base) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp [base, moserSpindleClauseList, c3, c6])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hbase)) (certEqTrans c3 c0 c6)
  let pCutSym : CertRW (.neq c0 c3 :: .neq c0 c6 :: base) :=
    certCut (.eq c3 c0) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hbase))
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2)))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hbase))) pSym)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hbase))) pTr)
  let pCut03 : CertRW (.neq c0 c6 :: base) :=
    certCut (.eq c0 c3) (noShadowSeq_cons_of rfl hbase)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hbase)) p03)
      pCutSym
  let pBase : CertRW base := certCut (.eq c0 c6) hbase p06 pCut03
  let pPacked : CertRW [bigOrList base] :=
    packBigOr base [] hbase (fun _ h => by cases h) (certCast (by simp) pBase)
  certWrapAllVarsClosedC [0, 1, 2, 3, 4, 5, 6] _ (by decide) rfl pPacked

/-! ### 1E. 5-Colouring + Outsider `{3, 4}` Elimination -> 3-Colouring (`certFiveToThreeSpindleReductionRW`) -/

/-- Formula 6: bridges 5-colouring + `certSpindleOutsiderElimRW` (`c ≠ 3 ∧ c ≠ 4`) directly into
    `certMoserSpindleNo3ColouringRW` (`c = 0 ∨ c = 1 ∨ c = 2`):
    `∀ c, (c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) → c ≠ 3 → c ≠ 4 → (c = 0 ∨ c = 1 ∨ c = 2)`. -/
def fiveToThreeSpindleRedForm : NNFForm :=
  let c := Term.var 0
  let notFive := NNFForm.and (.neq c (numeral 0))
    (.and (.neq c (numeral 1)) (.and (.neq c (numeral 2)) (.and (.neq c (numeral 3)) (.neq c (numeral 4)))))
  wrapAllVars [0]
    (.or notFive (.or (.eq c (numeral 3)) (.or (.eq c (numeral 4))
      (.or (.eq c (numeral 0)) (.or (.eq c (numeral 1)) (.eq c (numeral 2)))))))

def certFiveToThreeSpindleReductionRW : CertRW [fiveToThreeSpindleRedForm] :=
  let c := Term.var 0
  let s : List NNFForm := [.eq c (numeral 3), .eq c (numeral 4), .eq c (numeral 0), .eq c (numeral 1), .eq c (numeral 2)]
  have hs : noShadowSeq s :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl)))
  let l0 : CertRW (.neq c (numeral 0) :: s) :=
    eqTautIn (noShadowSeq_cons_of rfl hs) c (numeral 0) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let l1 : CertRW (.neq c (numeral 1) :: s) :=
    eqTautIn (noShadowSeq_cons_of rfl hs) c (numeral 1) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  let l2 : CertRW (.neq c (numeral 2) :: s) :=
    eqTautIn (noShadowSeq_cons_of rfl hs) c (numeral 2) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  let l3 : CertRW (.neq c (numeral 3) :: s) :=
    eqTautIn (noShadowSeq_cons_of rfl hs) c (numeral 3) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  let l4 : CertRW (.neq c (numeral 4) :: s) :=
    eqTautIn (noShadowSeq_cons_of rfl hs) c (numeral 4) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let pCore := certAndIntro rfl rfl hs l0
    (certAndIntro rfl rfl hs l1 (certAndIntro rfl rfl hs l2 (certAndIntro rfl rfl hs l3 l4)))
  let pPacked := packBigOr _ [] (noShadowSeq_cons_of rfl hs) (fun _ h => by cases h) (certCast (by simp [c]) pCore)
  certWrapAllVarsClosedC [0] _ (by decide) rfl pPacked

/-! ## Part 2: Cleared-Denominator Union-Bound Arithmetic into `487ca603 hyp[5]` (AST Node `451`) -/

/-! ### 2.0 Compact `ringCtx` Power-of-2 & Slack Helpers (`binTerm ≤ 256` ONLY) -/

private theorem maxVarTerm_pow2PredT_c : ∀ k, maxVarTerm (pow2PredT k) = 0
  | 0 => rfl
  | k + 1 => by simp [pow2PredT, maxVarTerm, maxVarTerm_pow2PredT_c k]

private def certPow2SuccC {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    ∀ k, CertRW (.eq (.succ (pow2PredT k)) (pow2T k) :: side)
  | 0 => rRefl hside (.succ .zero)
  | k + 1 =>
    let ih := certPow2SuccC hside hr k
    let p := pow2PredT k
    let two := Term.succ (.succ .zero)
    let tp := Term.mul two p
    let h1 : CertRW (.eq (.succ (.succ tp)) (.add tp two) :: side) :=
      rTrans hside (rSuccCong hside (rSuccCong hside (rSymm hside (rAddZeroR hside tp))))
        (rTrans hside (rSuccCong hside (rSymm hside (rAddSuccR hside tp .zero)))
          (rSymm hside (rAddSuccR hside tp (.succ .zero))))
    rTrans hside h1
      (rTrans hside (rSymm hside (rMulSuccR hside two p)) (rMulCongR hside two ih))

private def certPow2AddC {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    ∀ a b, CertRW (.eq (pow2T (a + b)) (.mul (pow2T a) (pow2T b)) :: side)
  | 0, b => certCast (by rw [Nat.zero_add]; rfl) (rSymm hside (rMulOneL hside hr (pow2T b)))
  | a + 1, b =>
    let ih := certPow2AddC hside hr a b
    certCast (by rw [Nat.succ_add]; rfl)
      (rTrans hside (rMulCongR hside (.succ (.succ .zero)) ih)
        (rSymm hside (rMulAssoc hside hr (.succ (.succ .zero)) (pow2T a) (pow2T b)
          (by decide) (by rw [maxVarTerm_pow2T]; decide))))

private def certPow2EqBinC {side : List NNFForm} (hside : noShadowSeq side) (k : Nat) :
    CertRW (.eq (pow2T k) (binTerm (2 ^ k)) :: side) :=
  certCast (by rw [pow2T_eq_binTerm k]) (rRefl hside (pow2T k))

private def w169x74C : Term :=
  .add (.mul (binTerm 169) (binTerm 182)) (.mul (binTerm 87) (binTerm 256))

/-- Prove `169 * 74 + w169x74C = 2^16` inside `ringCtx` (largest `binTerm` = `256`). -/
private def cert169x74SlackC {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    CertRW (.eq (.add (.mul (binTerm 169) (binTerm 74)) w169x74C) (pow2T 16) :: side) :=
  have hb : ∀ n, maxVarTerm (binTerm n) < 20 := fun n => by rw [maxVarTerm_binTerm]; decide
  let hProd : CertRW (.eq (.add (.mul (binTerm 169) (binTerm 74)) w169x74C) (.mul (binTerm 256) (binTerm 256)) :: side) :=
    rTrans hside
      (rSymm hside (rAddAssoc hside hr (.mul (binTerm 169) (binTerm 74))
        (.mul (binTerm 169) (binTerm 182)) (.mul (binTerm 87) (binTerm 256))
        (by simp [maxVarTerm, maxVarTerm_binTerm]) (by simp [maxVarTerm, maxVarTerm_binTerm])))
      (rTrans hside
        (rAddCongL hside (.mul (binTerm 87) (binTerm 256))
          (rTrans hside (rSymm hside (rMulLDist hside hr (binTerm 169) (binTerm 74) (binTerm 182) (hb _) (hb _)))
            (rMulCongR hside (binTerm 169) (certBinAdd hside hr 74 182))))
        (rTrans hside (rSymm hside (rMulRDist hside hr (binTerm 169) (binTerm 87) (binTerm 256) (hb _) (hb _) (hb _)))
          (rMulCongL hside (binTerm 256) (certBinAdd hside hr 169 87))))
  rTrans hside hProd
    (rTrans hside (rMulCong hside (rSymm hside (certPow2EqBinC hside 8)) (rSymm hside (certPow2EqBinC hside 8)))
      (rSymm hside (certPow2AddC hside hr 8 8)))

/-- Shared helper for universal `e ≤ 10 ∧ j ≤ 32`:
    from `e + v13 = 10` and `j + v14 = 32`, prove
    `169 * (e + (j + j)) + (169 * (v13 + (v14 + v14)) + w169x74C) = 2^16`. -/
private def wBadPairsSlack : Term :=
  .add (.mul (binTerm 169) (.add (.var 13) (.add (.var 14) (.var 14)))) w169x74C

private def certBadPairs169Slack {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (h1 : CertRW (.eq (.add (.var 0) (.var 13)) (binTerm 10) :: side))
    (h2 : CertRW (.eq (.add (.var 1) (.var 14)) (binTerm 32) :: side)) :
    CertRW (.eq (.add (.mul (binTerm 169) (.add (.var 0) (.add (.var 1) (.var 1)))) wBadPairsSlack) (pow2T 16) :: side) :=
  let e := Term.var 0; let j := Term.var 1
  let w0 := Term.add (.var 13) (.add (.var 14) (.var 14))
  let h2j : CertRW (.eq (.add (.add j j) (.add (.var 14) (.var 14))) (binTerm 64) :: side) :=
    rTrans hside (rAddFourMid hside hr j j (.var 14) (.var 14) (by decide) (by decide) (by decide))
      (rTrans hside (rAddCong hside h2 h2) (certBinAdd hside hr 32 32))
  let h74 : CertRW (.eq (.add (.add e (.add j j)) w0) (binTerm 74) :: side) :=
    rTrans hside (rAddFourMid hside hr e (.add j j) (.var 13) (.add (.var 14) (.var 14)) (by decide) (by decide) (by decide))
      (rTrans hside (rAddCong hside h1 h2j) (certBinAdd hside hr 10 64))
  let h169 : CertRW (.eq (.add (.mul (binTerm 169) (.add e (.add j j))) (.mul (binTerm 169) w0))
                         (.mul (binTerm 169) (binTerm 74)) :: side) :=
    rTrans hside (rSymm hside (rMulLDist hside hr (binTerm 169) (.add e (.add j j)) w0
        (by rw [maxVarTerm_binTerm]; decide) (by decide)))
      (rMulCongR hside (binTerm 169) h74)
  rTrans hside
    (rSymm hside (rAddAssoc hside hr (.mul (binTerm 169) (.add e (.add j j))) (.mul (binTerm 169) w0) w169x74C
      (by simp [e, j, maxVarTerm, maxVarTerm_binTerm]) (by simp [w0, maxVarTerm, maxVarTerm_binTerm])))
    (rTrans hside (rAddCongL hside w169x74C h169) (cert169x74SlackC hside hr))

/-! ### 2A. Universal Selected-Roster Union Bound into `487ca603 hyp[5]` (`certNode451RosterCoverUnionInRing`) -/

/-- Formula 7 (`487ca603 hyp[5]` AST node `451`, `Tree3E11SelectedSectorDigits.namedTranslatedRoster`):
    `∀ e j, e ≤ 10 → j ≤ 32 → 7 * (2^19 + 169 * (e + (j + j))) < 2^22`.
    At exact scale `2^40`: `vol(pairFailure) ≤ 10/2^40 ∧ vol(absent) ≤ 2^-35 → 7*(2^-21 + 169*badPairs) < 2^-18`. -/
def node451RosterCoverUnionForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLeFormW 13 (.var 0) (binTerm 10))
      (.or (notLeFormW 14 (.var 1) (binTerm 32))
        (ltFormW 15 (.mul (binTerm 7) (.add (pow2T 19) (.mul (binTerm 169) (.add (.var 0) (.add (.var 1) (.var 1))))))
                    (pow2T 22))))

private def rosterCoverFinalEq {s : List NNFForm} (hs : noShadowSeq s) (hr : HasRing s)
    (h1 : CertRW (.eq (.add (.var 0) (.var 13)) (binTerm 10) :: s))
    (h2 : CertRW (.eq (.add (.var 1) (.var 14)) (binTerm 32) :: s)) :
    let lhs := Term.mul (binTerm 7) (.add (pow2T 19) (.mul (binTerm 169) (.add (.var 0) (.add (.var 1) (.var 1)))))
    let wWit := Term.add (.mul (binTerm 7) wBadPairsSlack) (pow2PredT 16)
    CertRW (.eq (.add lhs (.succ wWit)) (pow2T 22) :: s) :=
  let e := Term.var 0; let j := Term.var 1; let p16 := pow2T 16
  let term169 := Term.mul (binTerm 169) (.add e (.add j j))
  let lhs := Term.mul (binTerm 7) (.add (pow2T 19) term169)
  let hInner : CertRW (.eq (.add (.add (pow2T 19) term169) wBadPairsSlack) (.mul (binTerm 9) p16) :: s) :=
    rTrans hs (rAddAssoc hs hr (pow2T 19) term169 wBadPairsSlack
        (by rw [maxVarTerm_pow2T]; decide) (by simp [term169, e, j, maxVarTerm, maxVarTerm_binTerm]))
      (rTrans hs
        (rAddCong hs
          (rTrans hs (certPow2AddC hs hr 3 16) (rMulCongL hs p16 (certPow2EqBinC hs 3)))
          (rTrans hs (certBadPairs169Slack hs hr h1 h2) (rSymm hs (rMulOneL hs hr p16))))
        (rTrans hs (rSymm hs (rMulRDist hs hr (binTerm 8) (binTerm 1) p16
            (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_pow2T]; decide)))
          (rMulCongL hs p16 (certBinAdd hs hr 8 1))))
  let h63 : CertRW (.eq (.add lhs (.mul (binTerm 7) wBadPairsSlack)) (.mul (binTerm 63) p16) :: s) :=
    rTrans hs
      (rSymm hs (rMulLDist hs hr (binTerm 7) (.add (pow2T 19) term169) wBadPairsSlack
        (by rw [maxVarTerm_binTerm]; decide) (by simp [term169, e, j, maxVarTerm, maxVarTerm_pow2T, maxVarTerm_binTerm])))
      (rTrans hs (rMulCongR hs (binTerm 7) hInner)
        (rTrans hs (rSymm hs (rMulAssoc hs hr (binTerm 7) (binTerm 9) p16
            (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide)))
          (rMulCongL hs p16 (certBinMul hs hr 7 9))))
  rTrans hs (rAddCongR hs lhs (rSymm hs (rAddSuccR hs (.mul (binTerm 7) wBadPairsSlack) (pow2PredT 16))))
    (rTrans hs (rSymm hs (rAddAssoc hs hr lhs (.mul (binTerm 7) wBadPairsSlack) (.succ (pow2PredT 16))
        (by simp [lhs, term169, e, j, maxVarTerm, maxVarTerm_pow2T, maxVarTerm_binTerm])
        (by simp [wBadPairsSlack, w169x74C, maxVarTerm, maxVarTerm_binTerm])))
      (rTrans hs (rAddCong hs h63 (rTrans hs (certPow2SuccC hs hr 16) (rSymm hs (rMulOneL hs hr p16))))
        (rTrans hs (rSymm hs (rMulRDist hs hr (binTerm 63) (binTerm 1) p16
            (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_pow2T]; decide)))
          (rTrans hs (rMulCongL hs p16 (rTrans hs (certBinAdd hs hr 63 1) (rSymm hs (certPow2EqBinC hs 6))))
            (rSymm hs (certPow2AddC hs hr 6 16))))))

def certNode451RosterCoverUnionInRing : CertRW (node451RosterCoverUnionForm :: ringCtx) :=
  let lhs := Term.mul (binTerm 7) (.add (pow2T 19) (.mul (binTerm 169) (.add (.var 0) (.add (.var 1) (.var 1)))))
  let concl := ltFormW 15 lhs (pow2T 22)
  let prem2 := notLeFormW 14 (.var 1) (binTerm 32)
  let prem1 := notLeFormW 13 (.var 0) (binTerm 10)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add (.var 0) (.var 13)) (binTerm 10) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add (.var 1) (.var 14)) (binTerm 32) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let wWit := Term.add (.mul (binTerm 7) wBadPairsSlack) (pow2PredT 16)
  have hSubBin : ∀ n, substTerm 15 wWit (binTerm n) = binTerm n := fun n =>
    substTerm_of_not_mem (by rw [termVars_binTerm]; simp)
  have hSubPow : ∀ k, substTerm 15 wWit (pow2T k) = pow2T k := fun k =>
    substTerm_of_not_mem (by rw [termVars_pow2T]; simp)
  let pEx : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add lhs (.succ (.var 15))) (pow2T 22)) wWit rfl rfl hs2
      (certCast (by simp [lhs, wWit, substNNF, substTerm, hSubBin, hSubPow])
        (rosterCoverFinalEq hs2 hr2 (litHyp1C rfl hs0) (litHyp0C hs1)))
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  have h14_s1 : ∀ q ∈ s1, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [freeVarsNNF, termVars, termVars_binTerm]
    · rcases List.mem_cons.mp hq1 with rfl | ht
      · simp [concl, lhs, freeVarsNNF, termVars, termVars_binTerm, termVars_pow2T]
      · exact ringCtx_freeVars_nil q ht 14
  let pAll14 : CertRW (prem2 :: s1) :=
    mkAllNum 14 (.neq (.add (.var 1) (.var 14)) (binTerm 32)) 14 (freeForTermNNF_self 14 _) h14_s1
      (by simp [freeVarsNNF]) rfl hs1 (certCast (by rw [substNNF_self]) pBody)
  let pPack1 : CertRW (.or prem2 concl :: .neq (.add (.var 0) (.var 13)) (binTerm 10) :: ringCtx) :=
    packOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht3)))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pAll14)
  let sMid := .or prem2 concl :: ringCtx
  have hsMid : noShadowSeq sMid := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have h13_sMid : ∀ q ∈ sMid, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [prem2, concl, lhs, freeVarsNNF, termVars, termVars_binTerm, termVars_pow2T]
    · exact ringCtx_freeVars_nil q ht 13
  let pAll13 : CertRW (prem1 :: sMid) :=
    mkAllNum 13 (.neq (.add (.var 0) (.var 13)) (binTerm 10)) 13 (freeForTermNNF_self 13 _) h13_sMid
      (by simp [freeVarsNNF]) rfl hsMid
      (certCast (by rw [substNNF_self])
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
          (noShadowSeq_cons_of rfl hsMid) pPack1))
  rWrapAllVars [0, 1] _ (by decide) rfl (packOr2 rfl rfl noShadowSeq_ringCtx pAll13)

/-! ### 2B. Universal Finite-Spindle Union Bound into `487ca603 hyp[5]` (`certNode451SpindleCoverUnionInRing`) -/

/-- Formula 8 (`487ca603 hyp[5]` AST node `451`, `Tree3E11D4ScheduledSpindleTest`):
    `∀ e j, e ≤ 10 → j ≤ 32 → 7 * (169 * (e + (j + j))) + 11 * 2^16 < 2^22`. -/
def node451SpindleCoverUnionForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLeFormW 13 (.var 0) (binTerm 10))
      (.or (notLeFormW 14 (.var 1) (binTerm 32))
        (ltFormW 15 (.add (.mul (binTerm 7) (.mul (binTerm 169) (.add (.var 0) (.add (.var 1) (.var 1)))))
                          (.mul (binTerm 11) (pow2T 16)))
                    (pow2T 22))))

private def spindleCoverFinalEq {s : List NNFForm} (hs : noShadowSeq s) (hr : HasRing s)
    (h1 : CertRW (.eq (.add (.var 0) (.var 13)) (binTerm 10) :: s))
    (h2 : CertRW (.eq (.add (.var 1) (.var 14)) (binTerm 32) :: s)) :
    let lhs := Term.add (.mul (binTerm 7) (.mul (binTerm 169) (.add (.var 0) (.add (.var 1) (.var 1)))))
                        (.mul (binTerm 11) (pow2T 16))
    let wWit := Term.add (.mul (binTerm 7) wBadPairsSlack) (.add (.mul (binTerm 45) (pow2T 16)) (pow2PredT 16))
    CertRW (.eq (.add lhs (.succ wWit)) (pow2T 22) :: s) :=
  let e := Term.var 0; let j := Term.var 1; let p16 := pow2T 16
  let term169 := Term.mul (binTerm 169) (.add e (.add j j))
  let tA := Term.mul (binTerm 7) term169
  let tB := Term.mul (binTerm 11) p16
  let lhs := Term.add tA tB
  let hA : CertRW (.eq (.add tA (.mul (binTerm 7) wBadPairsSlack)) (.mul (binTerm 7) p16) :: s) :=
    rTrans hs (rSymm hs (rMulLDist hs hr (binTerm 7) term169 wBadPairsSlack
        (by rw [maxVarTerm_binTerm]; decide) (by simp [term169, e, j, maxVarTerm, maxVarTerm_binTerm])))
      (rMulCongR hs (binTerm 7) (certBadPairs169Slack hs hr h1 h2))
  let h18 : CertRW (.eq (.add lhs (.mul (binTerm 7) wBadPairsSlack)) (.mul (binTerm 18) p16) :: s) :=
    rTrans hs (rAddAssoc hs hr tA tB (.mul (binTerm 7) wBadPairsSlack)
        (by simp [tA, term169, e, j, maxVarTerm, maxVarTerm_binTerm])
        (by simp [tB, p16, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T]))
      (rTrans hs (rAddCongR hs tA (rAddComm hs hr tB (.mul (binTerm 7) wBadPairsSlack)
          (by simp [tB, p16, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T])))
        (rTrans hs (rSymm hs (rAddAssoc hs hr tA (.mul (binTerm 7) wBadPairsSlack) tB
            (by simp [tA, term169, e, j, maxVarTerm, maxVarTerm_binTerm])
            (by simp [wBadPairsSlack, w169x74C, maxVarTerm, maxVarTerm_binTerm])))
          (rTrans hs (rAddCongL hs tB hA)
            (rTrans hs (rSymm hs (rMulRDist hs hr (binTerm 7) (binTerm 11) p16
                (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_pow2T]; decide)))
              (rMulCongL hs p16 (certBinAdd hs hr 7 11))))))
  let w46 := Term.add (.mul (binTerm 45) p16) (pow2PredT 16)
  let h46 : CertRW (.eq (.succ w46) (.mul (binTerm 46) p16) :: s) :=
    rTrans hs (rSymm hs (rAddSuccR hs (.mul (binTerm 45) p16) (pow2PredT 16)))
      (rTrans hs (rAddCongR hs (.mul (binTerm 45) p16) (certPow2SuccC hs hr 16))
        (rTrans hs (rSymm hs (rMulSuccL hs hr (binTerm 45) p16 (by rw [maxVarTerm_binTerm]; decide)))
          (rMulCongL hs p16 (certBinSucc hs hr 45))))
  rTrans hs (rAddCongR hs lhs (rSymm hs (rAddSuccR hs (.mul (binTerm 7) wBadPairsSlack) w46)))
    (rTrans hs (rSymm hs (rAddAssoc hs hr lhs (.mul (binTerm 7) wBadPairsSlack) (.succ w46)
        (by simp [lhs, tA, tB, term169, e, j, p16, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T])
        (by simp [wBadPairsSlack, w169x74C, maxVarTerm, maxVarTerm_binTerm])))
      (rTrans hs (rAddCong hs h18 h46)
        (rTrans hs (rSymm hs (rMulRDist hs hr (binTerm 18) (binTerm 46) p16
            (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_pow2T]; decide)))
          (rTrans hs (rMulCongL hs p16 (rTrans hs (certBinAdd hs hr 18 46) (rSymm hs (certPow2EqBinC hs 6))))
            (rSymm hs (certPow2AddC hs hr 6 16))))))

def certNode451SpindleCoverUnionInRing : CertRW (node451SpindleCoverUnionForm :: ringCtx) :=
  let lhs := Term.add (.mul (binTerm 7) (.mul (binTerm 169) (.add (.var 0) (.add (.var 1) (.var 1)))))
                      (.mul (binTerm 11) (pow2T 16))
  let concl := ltFormW 15 lhs (pow2T 22)
  let prem2 := notLeFormW 14 (.var 1) (binTerm 32)
  let prem1 := notLeFormW 13 (.var 0) (binTerm 10)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add (.var 0) (.var 13)) (binTerm 10) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add (.var 1) (.var 14)) (binTerm 32) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let wWit := Term.add (.mul (binTerm 7) wBadPairsSlack) (.add (.mul (binTerm 45) (pow2T 16)) (pow2PredT 16))
  have hSubBin : ∀ n, substTerm 15 wWit (binTerm n) = binTerm n := fun n =>
    substTerm_of_not_mem (by rw [termVars_binTerm]; simp)
  have hSubPow : ∀ k, substTerm 15 wWit (pow2T k) = pow2T k := fun k =>
    substTerm_of_not_mem (by rw [termVars_pow2T]; simp)
  let pEx : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add lhs (.succ (.var 15))) (pow2T 22)) wWit rfl rfl hs2
      (certCast (by simp [lhs, wWit, substNNF, substTerm, hSubBin, hSubPow])
        (spindleCoverFinalEq hs2 hr2 (litHyp1C rfl hs0) (litHyp0C hs1)))
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  have h14_s1 : ∀ q ∈ s1, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [freeVarsNNF, termVars, termVars_binTerm]
    · rcases List.mem_cons.mp hq1 with rfl | ht
      · simp [concl, lhs, freeVarsNNF, termVars, termVars_binTerm, termVars_pow2T]
      · exact ringCtx_freeVars_nil q ht 14
  let pAll14 : CertRW (prem2 :: s1) :=
    mkAllNum 14 (.neq (.add (.var 1) (.var 14)) (binTerm 32)) 14 (freeForTermNNF_self 14 _) h14_s1
      (by simp [freeVarsNNF]) rfl hs1 (certCast (by rw [substNNF_self]) pBody)
  let pPack1 : CertRW (.or prem2 concl :: .neq (.add (.var 0) (.var 13)) (binTerm 10) :: ringCtx) :=
    packOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht3)))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pAll14)
  let sMid := .or prem2 concl :: ringCtx
  have hsMid : noShadowSeq sMid := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have h13_sMid : ∀ q ∈ sMid, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [prem2, concl, lhs, freeVarsNNF, termVars, termVars_binTerm, termVars_pow2T]
    · exact ringCtx_freeVars_nil q ht 13
  let pAll13 : CertRW (prem1 :: sMid) :=
    mkAllNum 13 (.neq (.add (.var 0) (.var 13)) (binTerm 10)) 13 (freeForTermNNF_self 13 _) h13_sMid
      (by simp [freeVarsNNF]) rfl hsMid
      (certCast (by rw [substNNF_self])
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
          (noShadowSeq_cons_of rfl hsMid) pPack1))
  rWrapAllVars [0, 1] _ (by decide) rfl (packOr2 rfl rfl noShadowSeq_ringCtx pAll13)

/-! ### 2C. Strict Cover Deficit (`b < 2^22 → b ≠ 2^22`, `certNode451CoverNotFullInRing`) -/

/-- Formula 9 (`487ca603 hyp[5]` AST node `451` cover-deficit witness):
    `∀ b, b < 2^22 → b ≠ 2^22` (bad cover cannot exhaust the `2^-18` translation square). -/
def node451CoverNotFullForm : NNFForm :=
  wrapAllVars [0] (.or (notLtFormW 13 (.var 0) (pow2T 22)) (.neq (.var 0) (pow2T 22)))

def certNode451CoverNotFullInRing : CertRW (node451CoverNotFullForm :: ringCtx) :=
  let b := Term.var 0
  let p22 := pow2T 22
  let s0 := .neq b p22 :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add b (.succ (.var 13))) p22 :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let h1 : CertRW (.eq (.add b (.succ (.var 13))) p22 :: s1) := litHyp0C hs0
  let h2 : CertRW (.eq b p22 :: s1) := litHyp1C rfl noShadowSeq_ringCtx
  let hSum : CertRW (.eq (.add p22 (.succ (.var 13))) (.add p22 .zero) :: s1) :=
    rTrans hs1 (rAddCongL hs1 (.succ (.var 13)) (rSymm hs1 h2))
      (rTrans hs1 h1 (rSymm hs1 (rAddZeroR hs1 p22)))
  let hCanc : CertRW (.eq (.succ (.var 13)) .zero :: s1) :=
    rAddCancelL hs1 hr1 (by decide) (by decide) hSum
  let hNeZ : CertRW (.neq (.succ (.var 13)) .zero :: s1) :=
    rLift rfl hs1 (certSuccNonZero (.var 13))
  let pBody : CertRW s1 := certCut (.eq (.succ (.var 13)) .zero) hs1 hCanc hNeZ
  have h13_s0 : ∀ q ∈ s0, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [b, p22, freeVarsNNF, termVars, termVars_pow2T]
    · exact ringCtx_freeVars_nil q ht 13
  let pAll13 : CertRW (notLtFormW 13 b p22 :: s0) :=
    mkAllNum 13 (.neq (.add b (.succ (.var 13))) p22) 13 (freeForTermNNF_self 13 _) h13_s0
      (by simp [freeVarsNNF]) rfl hs0 (certCast (by rw [substNNF_self]) pBody)
  rWrapAllVars [0] _ (by decide) rfl (packOr2 rfl rfl noShadowSeq_ringCtx pAll13)

/-! ## Part 3: Master Conjoined Certificate `certNode451ConsumerFull`, Exact `rwLen` Bound,
    Soundness & Direct `Nat` Extraction -/

def node451ConsumerFullForm : NNFForm :=
  .and v5PresenceTautForm
    (.and v4ExclusionTautForm
      (.and v8Spindle11ForwardForm
        (.and v8Spindle11BackwardForm
          (.and moserSpindleNo3ColForm
            (.and fiveToThreeSpindleRedForm
              (.and node451RosterCoverUnionForm
                (.and node451SpindleCoverUnionForm
                  node451CoverNotFullForm)))))))

private theorem noShadow_and_c {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true) :
    noShadowingNNF [] [] (.and a b) = true := by
  simp [noShadowingNNF, ha, hb]

theorem node451ConsumerFullForm_noShadowing :
    noShadowingNNF [] [] node451ConsumerFullForm = true :=
  noShadow_and_c rfl (noShadow_and_c rfl (noShadow_and_c rfl (noShadow_and_c rfl
    (noShadow_and_c rfl (noShadow_and_c rfl (noShadow_and_c rfl (noShadow_and_c rfl rfl)))))))

def certV5PresenceTautologyInRing : CertRW (v5PresenceTautForm :: ringCtx) :=
  rLift rfl noShadowSeq_ringCtx certV5PresenceTautologyRW

def certV4ExclusionTautologyInRing : CertRW (v4ExclusionTautForm :: ringCtx) :=
  rLift rfl noShadowSeq_ringCtx certV4ExclusionTautologyRW

def certV8Spindle11ForwardInRing : CertRW (v8Spindle11ForwardForm :: ringCtx) :=
  rLift rfl noShadowSeq_ringCtx certV8Spindle11ForwardRW

def certV8Spindle11BackwardInRing : CertRW (v8Spindle11BackwardForm :: ringCtx) :=
  rLift rfl noShadowSeq_ringCtx certV8Spindle11BackwardRW

def certMoserSpindleNo3ColouringInRing : CertRW (moserSpindleNo3ColForm :: ringCtx) :=
  rLift rfl noShadowSeq_ringCtx certMoserSpindleNo3ColouringRW

def certFiveToThreeSpindleReductionInRing : CertRW (fiveToThreeSpindleRedForm :: ringCtx) :=
  rLift rfl noShadowSeq_ringCtx certFiveToThreeSpindleReductionRW

/-- Conjoined 9-law downstream `487ca603 hyp[5]` / `79e37ba0` / `a960a967` certificate in `ringCtx`. -/
def certNode451ConsumerFullInRing : CertRW (node451ConsumerFullForm :: ringCtx) :=
  have h8 : noShadowingNNF [] [] (.and node451SpindleCoverUnionForm node451CoverNotFullForm) = true :=
    noShadow_and_c rfl rfl
  have h7 := noShadow_and_c (a := node451RosterCoverUnionForm) rfl h8
  have h6 := noShadow_and_c (a := fiveToThreeSpindleRedForm) rfl h7
  have h5 := noShadow_and_c (a := moserSpindleNo3ColForm) rfl h6
  have h4 := noShadow_and_c (a := v8Spindle11BackwardForm) rfl h5
  have h3 := noShadow_and_c (a := v8Spindle11ForwardForm) rfl h4
  have h2 := noShadow_and_c (a := v4ExclusionTautForm) rfl h3
  let hRing := noShadowSeq_ringCtx
  certAndIntro rfl h2 hRing certV5PresenceTautologyInRing
    (certAndIntro rfl h3 hRing certV4ExclusionTautologyInRing
      (certAndIntro rfl h4 hRing certV8Spindle11ForwardInRing
        (certAndIntro rfl h5 hRing certV8Spindle11BackwardInRing
          (certAndIntro rfl h6 hRing certMoserSpindleNo3ColouringInRing
            (certAndIntro rfl h7 hRing certFiveToThreeSpindleReductionInRing
              (certAndIntro rfl h8 hRing certNode451RosterCoverUnionInRing
                (certAndIntro rfl rfl hRing certNode451SpindleCoverUnionInRing
                  certNode451CoverNotFullInRing)))))))

/-- Master closed `CertRW` discharging `ringCtx` ONCE across all 9 downstream consumer laws! -/
def certNode451ConsumerFull : CertRW [node451ConsumerFullForm] :=
  certDischargeRingCtx node451ConsumerFullForm_noShadowing certNode451ConsumerFullInRing

theorem certNode451ConsumerFull_checkDomain : checkDomain certNode451ConsumerFull.1 :=
  certNode451ConsumerFull.2

private theorem foldl_add_shift_c : ∀ (xs : List Nat) (acc : Nat),
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_c xs (acc + x), foldl_add_shift_c xs x]; omega

private theorem seqWidth_cons_le_c (a : NNFForm) (s : List NNFForm) :
    seqWidth (a :: s) ≤ nnfLen a + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_c]; omega

private theorem nnfLen_and_c (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl
private theorem nnfLen_and_right_c (a b : NNFForm) : nnfLen b ≤ nnfLen (.and a b) := by
  rw [nnfLen_and_c]; omega

private theorem certAndIntro_ring_step_c {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW (a :: ringCtx)) (pb : CertRW (b :: ringCtx))
    {M : Nat} (hpb : rwLen pb.1 ≤ M)
    (hF : nnfLen (.and a b) < 14000) (hW : seqWidth ringCtx < 5000) :
    rwLen (certAndIntro ha hb noShadowSeq_ringCtx pa pb).1 ≤ rwLen pa.1 + M + 40000 := by
  rw [certAndIntro_rwLen]
  have hsw := seqWidth_cons_le_c (.and a b) ringCtx
  omega

private theorem combine9_rwLen {dis full a1 a2 a3 a4 a5 a6 a7 a8 a9 fLen : Nat}
    (hDis : dis < full + 22 * fLen + 2 ^ 23)
    (hIn : full ≤ a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + a9 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000)
    (hF : fLen < 14000) :
    dis < a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + 2 ^ 24 := by omega

/-- Proved shared-context `rwLen` decomposition bound (`< sum + 2^24`, with `2^25 < tower 5`). -/
theorem certNode451ConsumerFull_rwLen_decomp :
    rwLen certNode451ConsumerFull.1 <
      rwLen certV5PresenceTautologyInRing.1 +
      rwLen certV4ExclusionTautologyInRing.1 +
      rwLen certV8Spindle11ForwardInRing.1 +
      rwLen certV8Spindle11BackwardInRing.1 +
      rwLen certMoserSpindleNo3ColouringInRing.1 +
      rwLen certFiveToThreeSpindleReductionInRing.1 +
      rwLen certNode451RosterCoverUnionInRing.1 +
      rwLen certNode451SpindleCoverUnionInRing.1 +
      rwLen certNode451CoverNotFullInRing.1 + 2 ^ 24 := by
  have hW : seqWidth ringCtx < 5000 := by decide
  have hf1 : nnfLen v5PresenceTautForm < 500 := by decide
  have hf2 : nnfLen v4ExclusionTautForm < 500 := by decide
  have hf3 : nnfLen v8Spindle11ForwardForm < 1000 := by decide
  have hf4 : nnfLen v8Spindle11BackwardForm < 1000 := by decide
  have hf5 : nnfLen moserSpindleNo3ColForm < 2500 := by decide
  have hf6 : nnfLen fiveToThreeSpindleRedForm < 500 := by decide
  have hf7 : nnfLen node451RosterCoverUnionForm < 1500 := by decide
  have hf8 : nnfLen node451SpindleCoverUnionForm < 1500 := by decide
  have hf9 : nnfLen node451CoverNotFullForm < 1000 := by decide
  have hF0 : nnfLen node451ConsumerFullForm < 14000 := by
    simp only [node451ConsumerFullForm, nnfLen_and_c]; omega
  have hF1 := Nat.lt_of_le_of_lt (nnfLen_and_right_c _ _) hF0
  have hF2 := Nat.lt_of_le_of_lt (nnfLen_and_right_c _ _) hF1
  have hF3 := Nat.lt_of_le_of_lt (nnfLen_and_right_c _ _) hF2
  have hF4 := Nat.lt_of_le_of_lt (nnfLen_and_right_c _ _) hF3
  have hF5 := Nat.lt_of_le_of_lt (nnfLen_and_right_c _ _) hF4
  have hF6 := Nat.lt_of_le_of_lt (nnfLen_and_right_c _ _) hF5
  have hF7 := Nat.lt_of_le_of_lt (nnfLen_and_right_c _ _) hF6
  have hIn : rwLen certNode451ConsumerFullInRing.1 ≤
      rwLen certV5PresenceTautologyInRing.1 +
      (rwLen certV4ExclusionTautologyInRing.1 +
       (rwLen certV8Spindle11ForwardInRing.1 +
        (rwLen certV8Spindle11BackwardInRing.1 +
         (rwLen certMoserSpindleNo3ColouringInRing.1 +
          (rwLen certFiveToThreeSpindleReductionInRing.1 +
           (rwLen certNode451RosterCoverUnionInRing.1 +
            (rwLen certNode451SpindleCoverUnionInRing.1 +
             rwLen certNode451CoverNotFullInRing.1 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000 := by
    unfold certNode451ConsumerFullInRing; dsimp only
    exact certAndIntro_ring_step_c _ _ certV5PresenceTautologyInRing _
      (certAndIntro_ring_step_c _ _ certV4ExclusionTautologyInRing _
        (certAndIntro_ring_step_c _ _ certV8Spindle11ForwardInRing _
          (certAndIntro_ring_step_c _ _ certV8Spindle11BackwardInRing _
            (certAndIntro_ring_step_c _ _ certMoserSpindleNo3ColouringInRing _
              (certAndIntro_ring_step_c _ _ certFiveToThreeSpindleReductionInRing _
                (certAndIntro_ring_step_c _ _ certNode451RosterCoverUnionInRing _
                  (certAndIntro_ring_step_c _ _ certNode451SpindleCoverUnionInRing certNode451CoverNotFullInRing
                    (Nat.le_refl _) hF7 hW)
                  hF6 hW) hF5 hW) hF4 hW) hF3 hW) hF2 hW) hF1 hW) hF0 hW
  exact combine9_rwLen
    (certDischargeRingCtx_rwLen_le node451ConsumerFullForm_noShadowing certNode451ConsumerFullInRing) hIn hF0

/-- Standard-model soundness of `certNode451ConsumerFull` via `rwProof_sound_sequent`. -/
theorem certNode451ConsumerFull_sound (env : Env) :
    holdsNNF env node451ConsumerFullForm := by
  have h := rwProof_sound_sequent certNode451ConsumerFull.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_ite_c (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- Direct extraction of the core `Nat` & set-predicate downstream consumer theorems
    from the single kernel-verified `TargetCalculus.RWProof` `certNode451ConsumerFull`! -/
theorem certNode451ConsumerFull_extract_nat (env : Env) :
    -- (1) `V5 (N)` presence tautology (AST node 780)
    (∀ a : Nat,
      (((env.2 7 a ∧ ¬env.2 22 a) ∨ (¬env.2 7 a ∧ ¬env.2 23 a)) → env.2 5 a) →
      ¬env.2 5 a →
      ((env.2 7 a → env.2 22 a) ∧ (¬env.2 7 a → env.2 23 a))) ∧
    -- (2) `V4 (E)` exclusion tautology (AST node 867)
    (∀ i : Nat,
      (((env.2 20 i ∧ (env.2 30 i ∨ env.2 31 i)) ∨ (env.2 21 i ∧ (env.2 32 i ∨ env.2 33 i))) → env.2 4 i) →
      ¬env.2 4 i →
      ((env.2 20 i → ¬env.2 30 i ∧ ¬env.2 31 i) ∧ (env.2 21 i → ¬env.2 32 i ∧ ¬env.2 33 i))) ∧
    -- (3) `V8 (L)` 11-edge forward comprehension (AST node 684)
    ((∀ z : Nat, z ≤ 10 → env.2 8 z) →
      env.2 8 0 ∧ env.2 8 1 ∧ env.2 8 2 ∧ env.2 8 3 ∧ env.2 8 4 ∧
      env.2 8 5 ∧ env.2 8 6 ∧ env.2 8 7 ∧ env.2 8 8 ∧ env.2 8 9 ∧ env.2 8 10) ∧
    -- (4) `V8 (L)` -> `phys_proper_11` (`V10`) backward collapse (AST node 1005 -> `a960a967`)
    ((∀ z : Nat, env.2 8 z → z ≤ 10) →
      (env.2 10 0 ∧ env.2 10 1 ∧ env.2 10 2 ∧ env.2 10 3 ∧ env.2 10 4 ∧
       env.2 10 5 ∧ env.2 10 6 ∧ env.2 10 7 ∧ env.2 10 8 ∧ env.2 10 9 ∧ env.2 10 10) →
      ∀ z : Nat, env.2 8 z → env.2 10 z) ∧
    -- (5) 7-vertex, 11-edge Moser spindle chromatic contradiction
    (∀ c0 c1 c2 c3 c4 c5 c6 : Nat,
      (c0 = 0 ∨ c0 = 1 ∨ c0 = 2) → (c1 = 0 ∨ c1 = 1 ∨ c1 = 2) → (c2 = 0 ∨ c2 = 1 ∨ c2 = 2) →
      (c3 = 0 ∨ c3 = 1 ∨ c3 = 2) → (c4 = 0 ∨ c4 = 1 ∨ c4 = 2) → (c5 = 0 ∨ c5 = 1 ∨ c5 = 2) →
      (c6 = 0 ∨ c6 = 1 ∨ c6 = 2) →
      c0 = c1 ∨ c0 = c2 ∨ c1 = c2 ∨ c1 = c3 ∨ c2 = c3 ∨
      c0 = c4 ∨ c0 = c5 ∨ c4 = c5 ∨ c4 = c6 ∨ c5 = c6 ∨ c3 = c6) ∧
    -- (6) 5-colouring + outsider elimination -> 3-colouring
    (∀ c : Nat,
      (c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) → c ≠ 3 → c ≠ 4 → (c = 0 ∨ c = 1 ∨ c = 2)) ∧
    -- (7) Universal `2^40`-cleared selected-roster cover union bound (< 2^-18)
    (∀ e j : Nat, e ≤ 10 → j ≤ 32 → 7 * (2 ^ 19 + 169 * (e + (j + j))) < 2 ^ 22) ∧
    -- (8) Universal `2^40`-cleared finite-spindle cover union bound (< 2^-18)
    (∀ e j : Nat, e ≤ 10 → j ≤ 32 → 7 * (169 * (e + (j + j))) + 11 * 2 ^ 16 < 2 ^ 22) ∧
    -- (9) Strict cover deficit (`b < 2^22 → b ≠ 2^22`)
    (∀ b : Nat, b < 2 ^ 22 → b ≠ 2 ^ 22) := by
  have h := certNode451ConsumerFull_sound env
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a hcomp hn5
    have h1' := h1 a
    simp only [wrapAllVars, holdsNNF, evalTerm, envUpdateNum, updateNum_eq_ite_c,
      Nat.reduceBEq, ↓reduceIte] at h1'
    rcases h1' with ⟨hang, hn5'⟩ | hm5 | ⟨hl, hr⟩
    · exact False.elim (hn5' (hcomp hang))
    · exact False.elim (hn5 hm5)
    · exact ⟨fun h7 => hl.elim (fun hn => False.elim (hn h7)) id,
             fun hn7 => hr.elim (fun h7 => False.elim (hn7 h7)) id⟩
  · intro i hcomp hn4
    have h2' := h2 i
    simp only [wrapAllVars, holdsNNF, evalTerm, envUpdateNum, updateNum_eq_ite_c,
      Nat.reduceBEq, ↓reduceIte] at h2'
    rcases h2' with ⟨hconf, hn4'⟩ | hm4 | ⟨hl, hr⟩
    · exact False.elim (hn4' (hcomp hconf))
    · exact False.elim (hn4 hm4)
    · exact ⟨fun h20 => hl.elim (fun hn => False.elim (hn h20)) id,
             fun h21 => hr.elim (fun hn => False.elim (hn h21)) id⟩
  · intro hall
    simp only [v8Spindle11ForwardForm, spindle11Disj, spindle11Disj.go, spindle11AllMem, spindle11AllMem.go,
      numeral, holdsNNF, evalTerm, envUpdateNum, updateNum_eq_ite_c, Nat.reduceBEq, ↓reduceIte] at h3
    rcases h3 with ⟨z, hdz, hnz⟩ | hgoal
    · have hzle : z ≤ 10 := by
        rcases hdz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact False.elim (hnz (hall z hzle))
    · exact hgoal
  · intro hcomp h11 z hz8
    simp only [v8Spindle11BackwardForm, spindle11AllNeq, spindle11AllNeq.go, spindle11AnyNmem, spindle11AnyNmem.go,
      numeral, holdsNNF, evalTerm, envUpdateNum, updateNum_eq_ite_c, Nat.reduceBEq, ↓reduceIte] at h4
    rcases h4 with ⟨w, hw8, hne⟩ | hany | hall
    · have hwle := hcomp w hw8
      rcases hne with ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩
      omega
    · rcases h11 with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩
      rcases hany with f | f | f | f | f | f | f | f | f | f | f
      · exact False.elim (f m0)
      · exact False.elim (f m1)
      · exact False.elim (f m2)
      · exact False.elim (f m3)
      · exact False.elim (f m4)
      · exact False.elim (f m5)
      · exact False.elim (f m6)
      · exact False.elim (f m7)
      · exact False.elim (f m8)
      · exact False.elim (f m9)
      · exact False.elim (f m10)
    · exact (hall z).elim (fun hn => False.elim (hn hz8)) id
  · intro c0 c1 c2 c3 c4 c5 c6 t0 t1 t2 t3 t4 t5 t6
    have h5' := h5 c0 c1 c2 c3 c4 c5 c6
    simp only [wrapAllVars, bigOrList, moserSpindleClauseList, notTriCol, numeral,
      holdsNNF, evalTerm, envUpdateNum, updateNum_eq_ite_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5'
    rcases h5' with ⟨n0, n1, n2⟩ | ⟨n0, n1, n2⟩ | ⟨n0, n1, n2⟩ | ⟨n0, n1, n2⟩ |
                    ⟨n0, n1, n2⟩ | ⟨n0, n1, n2⟩ | ⟨n0, n1, n2⟩ | hEdges
    · rcases t0 with rfl | rfl | rfl <;> simp_all
    · rcases t1 with rfl | rfl | rfl <;> simp_all
    · rcases t2 with rfl | rfl | rfl <;> simp_all
    · rcases t3 with rfl | rfl | rfl <;> simp_all
    · rcases t4 with rfl | rfl | rfl <;> simp_all
    · rcases t5 with rfl | rfl | rfl <;> simp_all
    · rcases t6 with rfl | rfl | rfl <;> simp_all
    · exact hEdges
  · intro c hc5 hne3 hne4
    have h6' := h6 c
    simp only [wrapAllVars, numeral, holdsNNF, evalTerm, envUpdateNum, updateNum_eq_ite_c,
      Nat.reduceBEq, ↓reduceIte] at h6'
    rcases h6' with ⟨n0, n1, n2, n3, n4⟩ | e3 | e4 | h3col
    · rcases hc5 with rfl | rfl | rfl | rfl | rfl <;> simp_all
    · exact False.elim (hne3 e3)
    · exact False.elim (hne4 e4)
    · exact h3col
  · intro e j hle1 hle2
    have h7' := h7 e j
    simp only [wrapAllVars, notLeFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm, evalTerm_pow2T,
      envUpdateNum, updateNum_eq_ite_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h7'
    rcases h7' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (10 - e) (Nat.add_sub_of_le hle1))
    · exact False.elim (hno2 (32 - j) (Nat.add_sub_of_le hle2))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro e j hle1 hle2
    have h8' := h8 e j
    simp only [wrapAllVars, notLeFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm, evalTerm_pow2T,
      envUpdateNum, updateNum_eq_ite_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h8'
    rcases h8' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (10 - e) (Nat.add_sub_of_le hle1))
    · exact False.elim (hno2 (32 - j) (Nat.add_sub_of_le hle2))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro b hlt
    have h9' := h9 b
    simp only [wrapAllVars, notLtFormW, holdsNNF, evalTerm, evalTerm_pow2T,
      envUpdateNum, updateNum_eq_ite_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h9'
    rcases h9' with hno | hne
    · exact False.elim (hno (2 ^ 22 - b - 1) (by omega))
    · exact hne

/-! ## Part 4: Exact Conditional Plug-In Theorem Consuming `487ca603 hyp[5]` (Node `451`) +
    `certE11DisplacedCentreE1E3Full` (Zero Overclaiming!) -/

/-- Explicit conditional witness for `487ca603 hyp[5]` (AST node `451`) + `79e37ba0` -> `a960a967`:
    a translated 7-vertex Moser spindle placement avoiding `V5 (N)` and `V4 (E)` with
    opposite-sector polarity flags and 11-edge physical properness `phys_proper_11`.
    Obtaining this witness from `08ae60bf`/`77d06a7a` remains strictly conditional on
    `DisplacedCentreGlobalE1E3OpenPremises` (`PREM-E1-GLOBAL-PROPER-RIGIDITY` + `hyp[5]` node `451`). -/
structure Hyp5Node451PlacementWitness : Type where
  /-- Cleared `2^40`-scaled bad-pair numerator `e ≤ 10` (`vol(pairFailure) ≤ 10/2^40`). -/
  ePairFail : Nat
  /-- Cleared `2^40`-scaled absence numerator `j ≤ 32` (`vol(absent) ≤ 1/2^35`). -/
  jAbsent : Nat
  hPairLe : ePairFail ≤ 10
  hAbsentLe : jAbsent ≤ 32
  /-- Physical 5-colouring values at the 7 translated Moser spindle vertices `0..6`. -/
  col : Fin 7 → Nat
  hCol5 : ∀ v : Fin 7, col v = 0 ∨ col v = 1 ∨ col v = 2 ∨ col v = 3 ∨ col v = 4
  /-- Opposite-sector pulled-palette outsider witness `(p0, p1)` at each vertex (`arm[1]` + `arm[4].rhs[0]` node `780`). -/
  pal0 : Fin 7 → Nat
  pal1 : Fin 7 → Nat
  hOppPresence : ∀ v : Fin 7, (pal0 v = 3 ∧ pal1 v = 4) ∨ (pal0 v = 4 ∧ pal1 v = 3)
  /-- E3 pair-exclusion at each vertex (`arm[4].rhs[1]` node `867`). -/
  hExcl3 : ∀ v : Fin 7, col v = 3 → pal0 v ≠ 3 ∧ pal1 v ≠ 3
  hExcl4 : ∀ v : Fin 7, col v = 4 → pal0 v ≠ 4 ∧ pal1 v ≠ 4
  /-- `a960a967` `phys_proper_11` on all 11 Moser spindle edges (`arm[4].rhs[2]` node `1005`). -/
  hProper11 :
    col ⟨0, by decide⟩ ≠ col ⟨1, by decide⟩ ∧ col ⟨0, by decide⟩ ≠ col ⟨2, by decide⟩ ∧
    col ⟨1, by decide⟩ ≠ col ⟨2, by decide⟩ ∧ col ⟨1, by decide⟩ ≠ col ⟨3, by decide⟩ ∧
    col ⟨2, by decide⟩ ≠ col ⟨3, by decide⟩ ∧ col ⟨0, by decide⟩ ≠ col ⟨4, by decide⟩ ∧
    col ⟨0, by decide⟩ ≠ col ⟨5, by decide⟩ ∧ col ⟨4, by decide⟩ ≠ col ⟨5, by decide⟩ ∧
    col ⟨4, by decide⟩ ≠ col ⟨6, by decide⟩ ∧ col ⟨5, by decide⟩ ≠ col ⟨6, by decide⟩ ∧
    col ⟨3, by decide⟩ ≠ col ⟨6, by decide⟩

/-- Direct downstream refutation consuming BOTH kernel-verified `CertRW` certificates
    (`certE11DisplacedCentreE1E3Full` + `certNode451ConsumerFull`) on any
    `Hyp5Node451PlacementWitness`, deriving BOTH the strict `< 2^-18` bad-cover bounds
    and the downstream `False` (`0 = 1`) contradiction! -/
theorem node451_spindle_consumer_refutation (env : Env) (w : Hyp5Node451PlacementWitness) :
    (7 * (2 ^ 19 + 169 * (w.ePairFail + (w.jAbsent + w.jAbsent))) < 2 ^ 22 ∧
     7 * (169 * (w.ePairFail + (w.jAbsent + w.jAbsent))) + 11 * 2 ^ 16 < 2 ^ 22 ∧
     7 * (2 ^ 19 + 169 * (w.ePairFail + (w.jAbsent + w.jAbsent))) ≠ 2 ^ 22) ∧
    False := by
  have hUp := certE11DisplacedCentreE1E3Full_extract_nat env
  have hDown := certNode451ConsumerFull_extract_nat env
  have hOutElim := hUp.2.2.1
  have hSpindle := hDown.2.2.2.2.1
  have hFiveToThree := hDown.2.2.2.2.2.1
  have hRoster := hDown.2.2.2.2.2.2.1 w.ePairFail w.jAbsent w.hPairLe w.hAbsentLe
  have hSpCov := hDown.2.2.2.2.2.2.2.1 w.ePairFail w.jAbsent w.hPairLe w.hAbsentLe
  have hNotFull := hDown.2.2.2.2.2.2.2.2 _ hRoster
  have hCol3 : ∀ v : Fin 7, w.col v = 0 ∨ w.col v = 1 ∨ w.col v = 2 := by
    intro v
    have hne := hOutElim (w.col v) (w.pal0 v) (w.pal1 v) (w.hExcl3 v) (w.hExcl4 v) (w.hOppPresence v)
    exact hFiveToThree (w.col v) (w.hCol5 v) hne.1 hne.2
  have hMono := hSpindle
    (w.col ⟨0, by decide⟩) (w.col ⟨1, by decide⟩) (w.col ⟨2, by decide⟩) (w.col ⟨3, by decide⟩)
    (w.col ⟨4, by decide⟩) (w.col ⟨5, by decide⟩) (w.col ⟨6, by decide⟩)
    (hCol3 ⟨0, by decide⟩) (hCol3 ⟨1, by decide⟩) (hCol3 ⟨2, by decide⟩) (hCol3 ⟨3, by decide⟩)
    (hCol3 ⟨4, by decide⟩) (hCol3 ⟨5, by decide⟩) (hCol3 ⟨6, by decide⟩)
  rcases w.hProper11 with ⟨e01, e02, e12, e13, e23, e04, e05, e45, e46, e56, e36⟩
  have hFalse : False := by
    rcases hMono with h | h | h | h | h | h | h | h | h | h | h
    · exact e01 h
    · exact e02 h
    · exact e12 h
    · exact e13 h
    · exact e23 h
    · exact e04 h
    · exact e05 h
    · exact e45 h
    · exact e46 h
    · exact e56 h
    · exact e36 h
  exact ⟨⟨hRoster, hSpCov, hNotFull⟩, hFalse⟩

/-- **Exact Conditional End-to-End Plug-In Theorem (Zero Overclaiming):**
    Combines the unconditionally kernel-verified `CertRW` certificates
    `certE11DisplacedCentreE1E3Full` (11 laws) and `certNode451ConsumerFull` (9 laws)
    with explicit open antecedent hypotheses `P : DisplacedCentreGlobalE1E3OpenPremises`
    (`PREM-E1-GLOBAL-PROPER-RIGIDITY`, `finiteStageToLimitingE3Bridge`, and
    `goodTranslationCoverDischarge` for `487ca603 hyp[5]` AST node `451`) plus a bridge
    producing a `Hyp5Node451PlacementWitness` into `False`. -/
theorem node451_spindle_consumer_conditional (env : Env)
    (P : DisplacedCentreGlobalE1E3OpenPremises)
    (hBridge : P.globalE1OffNullProperness → P.finiteStageToLimitingE3Bridge →
      P.goodTranslationCoverDischarge → Nonempty Hyp5Node451PlacementWitness) :
    holdsNNF env e11DisplacedCentreE1E3FullForm ∧
    holdsNNF env node451ConsumerFullForm ∧
    checkDomain certE11DisplacedCentreE1E3Full.1 ∧
    checkDomain certNode451ConsumerFull.1 ∧
    noShadowingNNF [] [] node451ConsumerFullForm = true ∧
    (P.globalE1OffNullProperness → P.finiteStageToLimitingE3Bridge →
      P.goodTranslationCoverDischarge → False) := by
  refine ⟨certE11DisplacedCentreE1E3Full_sound env,
          certNode451ConsumerFull_sound env,
          certE11DisplacedCentreE1E3Full_checkDomain,
          certNode451ConsumerFull_checkDomain,
          node451ConsumerFullForm_noShadowing, ?_⟩
  intro hE1 hFin hHyp5
  rcases hBridge hE1 hFin hHyp5 with ⟨w⟩
  exact (node451_spindle_consumer_refutation env w).2

end ProtocolC.E11GoodTranslationCoverNode451ConsumerRW

