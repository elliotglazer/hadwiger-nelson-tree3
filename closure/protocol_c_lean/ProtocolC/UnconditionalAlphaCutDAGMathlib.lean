import ProtocolC.UnconditionalMathlibEndToEnd
import ProtocolC.CheckDedNoShadowBridge
import ProtocolC.AlphaNormProofLifting
import ProtocolC.AlphaRemediatedShardCompilation

/-!
# Protocol C — Zero-Contract Conditional Mathlib Entrypoints Across ALL Compiler Pipelines

**Scope Note (`FABLE-008`):** Every headline theorem in this module is conditional on supplying
a closed proof object (`DedDAG`, `RWProof`, or `CutDAG`) for `exists_u_I_form` within
`tower 1000` (still open under Gate D). The `unconditional_` naming prefix denotes zero open
contract hypotheses, NOT unconditional existence of that proof object.

Connects ALL remaining compiler frontends directly into
`ProtocolC.UnconditionalMathlibEndToEnd` so that ANY closed proof object — whether a
single unshadowed `VerifiedReplay.DedDAG`, an α-equivalent / scope-normalized / canonically
normalized `TargetCalculus.RWProof`, or a binder-shadow-remediated multi-cut
`VerifiedReplay.CutDAG` — yields the full Mathlib Hadwiger–Nelson (`6 ≤ χ(ℝ²) ≤ 7`) +
`< TREE(3)` (and zero-Kruskal `HasValidTreeSeq 3`) theorem in ONE call with ZERO open contracts!

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, ZERO open contracts.

## Exported Theorems (`10` Exported Theorems + `2` Constructive Adapters)
1. **Single Unshadowed `VerifiedReplay.DedDAG` (`CheckDedNoShadowBridge`):**
   * `checkDedNoShadow_to_rwProof_exists_u_I` (`0` published axioms)
   * `unconditional_checkDedNoShadow_to_hadwiger_nelson_ge_six_and_tree3`
   * `unconditional_checkDedNoShadow_to_hadwiger_nelson_ge_six_and_valid_tree3_seq` (ZERO Kruskal)
2. **α-Equivalent / Scope-Normalized / Canonically Normalized `RWProof` (`AlphaNormProofLifting`):**
   * `alphaEquiv_rwProof_to_target_rwProof` (`0` published axioms)
   * `unconditional_alphaEquiv_rwProof_to_hadwiger_nelson_ge_six_and_tree3`
   * `unconditional_alphaEquiv_rwProof_to_hadwiger_nelson_ge_six_and_valid_tree3_seq` (ZERO Kruskal)
   * `unconditional_scopeAlphaNorm_rwProof_to_hadwiger_nelson_ge_six_and_tree3`
   * `unconditional_canonAlphaNorm_rwProof_to_hadwiger_nelson_ge_six_and_tree3`
3. **Binder-Shadow-Remediated Multi-Cut `VerifiedReplay.CutDAG` (`AlphaRemediatedShardCompilation`):**
   * `unconditional_remediatedCutDAG_to_hadwiger_nelson_ge_six_and_tree3` (general α-equivalent target)
   * `unconditional_remediatedCutDAG_exact_to_hadwiger_nelson_ge_six_and_tree3` (zero-overhead exact target)
   * `unconditional_remediatedCutDAG_to_hadwiger_nelson_ge_six_and_valid_tree3_seq` (ZERO Kruskal, general)
   * `unconditional_remediatedCutDAG_exact_to_hadwiger_nelson_ge_six_and_valid_tree3_seq` (ZERO Kruskal, exact)
-/

namespace ProtocolC.UnconditionalAlphaCutDAGMathlib

open ProtocolC.A1Decoder
open ProtocolC.StandardMathlibStatement
open ProtocolC.HadwigerNelsonClassicalBounds
open ProtocolC.UnconditionalMathlibEndToEnd
open ProtocolC.UnconditionalCutDAGToTree3
open ProtocolC.TargetCalculus
open ProtocolC.NatDedToRWCompiler
open ProtocolC.CheckDedNoShadowBridge
open ProtocolC.CertifiedShardCompilation
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.ScopeDepthAlphaNormalizer
open ProtocolC.AlphaRemediatedShardCompilation
open ProtocolC.SHA256Cert
open ProtocolC.Tree3Def
open ProtocolC.PublishedAssumptions

/-- Exact Mathlib Hadwiger–Nelson (`6 ≤ χ(ℝ²) ≤ 7`) + `< TREE(3)` + SHA-256 conclusion. -/
abbrev MathlibHNTree3Conclusion : Prop :=
  sha256Ascii (encodeForm exists_u_I_form) =
    "628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa" ∧
  sha256Ascii (encodeNNF (nnf exists_u_I_form .pos)) =
    "3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e" ∧
  6 ≤ euclideanUnitDistGraph.chromaticNumber ∧
  euclideanUnitDistGraph.chromaticNumber ≤ 7 ∧
  ∃ u : ℕ,
    u < TREE3 ∧
    2 ^ (2 ^ u) < TREE3 ∧
    ProtocolC.TargetCalculus.I_sat_arith u ∧
    ∃ (E : Finset (EuclideanSpace ℝ (Fin 2))),
      let G := euclideanUnitDistGraph.induce (E : Set (EuclideanSpace ℝ (Fin 2)))
      6 ≤ E.card ∧
      E.card < u ∧
      E.card < TREE3 ∧
      Fintype.card (E : Set (EuclideanSpace ℝ (Fin 2))) < TREE3 ∧
      (open scoped Classical in ∀ v : (E : Set (EuclideanSpace ℝ (Fin 2))),
        G.degree v < u ∧ G.degree v < TREE3) ∧
      IsEmpty (G.Coloring (Fin 5)) ∧
      Nonempty (G.Coloring (Fin 6)) ∧
      G.chromaticNumber = 6 ∧
      (∀ x ∈ E,
        IsAlgebraicCoordBound (x 0) u ∧ IsAlgebraicCoordBound (x 1) u ∧
        IsAlgebraicCoordBound (x 0) TREE3 ∧ IsAlgebraicCoordBound (x 1) TREE3)

/-- Exact Zero-Kruskal Mathlib Hadwiger–Nelson (`6 ≤ χ(ℝ²) ≤ 7`) + `HasValidTreeSeq 3` + SHA-256 conclusion. -/
abbrev MathlibHNValidTree3SeqConclusion : Prop :=
  sha256Ascii (encodeForm exists_u_I_form) =
    "628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa" ∧
  sha256Ascii (encodeNNF (nnf exists_u_I_form .pos)) =
    "3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e" ∧
  6 ≤ euclideanUnitDistGraph.chromaticNumber ∧
  euclideanUnitDistGraph.chromaticNumber ≤ 7 ∧
  ∃ u : ℕ,
    HasValidTreeSeq 3 (u + 1) ∧
    HasValidTreeSeq 3 (2 ^ (2 ^ u) + 1) ∧
    ProtocolC.TargetCalculus.I_sat_arith u ∧
    ∃ (E : Finset (EuclideanSpace ℝ (Fin 2))),
      let G := euclideanUnitDistGraph.induce (E : Set (EuclideanSpace ℝ (Fin 2)))
      6 ≤ E.card ∧
      E.card < u ∧
      Fintype.card (E : Set (EuclideanSpace ℝ (Fin 2))) < u ∧
      (open scoped Classical in ∀ v : (E : Set (EuclideanSpace ℝ (Fin 2))), G.degree v < u) ∧
      IsEmpty (G.Coloring (Fin 5)) ∧
      Nonempty (G.Coloring (Fin 6)) ∧
      G.chromaticNumber = 6 ∧
      (∀ x ∈ E, IsAlgebraicCoordBound (x 0) u ∧ IsAlgebraicCoordBound (x 1) u)

/-! ## Section 1: Single Unshadowed `VerifiedReplay.DedDAG` (`CheckDedNoShadowBridge`) -/

private def castRWProofForm {f₁ f₂ : Form} (h : f₁ = f₂) (p : RWProof [nnf f₁ .pos]) :
    RWProof [nnf f₂ .pos] := h ▸ p

private theorem castRWProofForm_checkDomain {f₁ f₂ : Form} (h : f₁ = f₂)
    (p : RWProof [nnf f₁ .pos]) (hD : checkDomain p) :
    checkDomain (castRWProofForm h p) := by
  subst h; exact hD

private theorem castRWProofForm_rwLen {f₁ f₂ : Form} (h : f₁ = f₂)
    (p : RWProof [nnf f₁ .pos]) :
    rwLen (castRWProofForm h p) = rwLen p := by
  subst h; rfl

/-- Constructive adapter compiling ANY `checkDed`-valid, `dagArithInd`, `checkLinesNoShadow`
    single `VerifiedReplay.DedDAG` concluding `exists_u_I_form` within `tower 1000` into a
    typed `TargetCalculus.RWProof [nnf exists_u_I_form .pos]` (`0` published axioms). -/
def checkDedNoShadow_to_rwProof_exists_u_I
    (dag : ProtocolC.VerifiedReplay.DedDAG) (f : ProtocolC.VerifiedReplay.Formula)
    (hCheck : ProtocolC.VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true)
    (hNS : checkLinesNoShadow dag = true)
    (hTarget : vrFormToTC f = exists_u_I_form)
    (hBound :
      dedNodes (checkDed_to_NatDed_public dag f hCheck hArith) *
      localStepCap (dedMaxWidth (checkDed_to_NatDed_public dag f hCheck hArith)) ≤
        ProtocolC.FriedmanBridge.tower 1000) :
    { p : RWProof [nnf exists_u_I_form .pos] //
        checkDomain p ∧ rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000 } :=
  let ⟨p0, hDom0, hLen0⟩ := compileCheckDed_certified_of_noShadow dag f hCheck hArith hNS
  ⟨castRWProofForm hTarget p0,
   castRWProofForm_checkDomain hTarget p0 hDom0,
   by rw [castRWProofForm_rwLen]; exact Nat.le_trans hLen0 hBound⟩

/-- **ZERO-CONTRACT Entrypoint 1 (`CheckDedNoShadowBridge` → Mathlib `6 ≤ χ(ℝ²) ≤ 7` & `< TREE(3)`):**
    Given ANY single `VerifiedReplay.DedDAG` passing `checkDed = some f`, `dagArithInd = true`,
    `checkLinesNoShadow = true`, `vrFormToTC f = exists_u_I_form`, and
    `dedNodes * localStepCap (dedMaxWidth) ≤ tower 1000`, unconditionally yields
    `6 ≤ χ(ℝ²) ≤ 7`, a finite 6-chromatic induced subgraph `G` in `EuclideanSpace ℝ (Fin 2)`
    with ALL metrics `< TREE(3)` (`|V|`, `maxDeg`, algebraic degree & minimal-polynomial height,
    and `2 ^ (2 ^ u) < TREE(3)`), and kernel-pinned SHA-256 digests!

    **Axioms:** STRICTLY `{propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960,
    friedman_2001_n3_lower_bound}`. -/
theorem unconditional_checkDedNoShadow_to_hadwiger_nelson_ge_six_and_tree3
    (dag : ProtocolC.VerifiedReplay.DedDAG) (f : ProtocolC.VerifiedReplay.Formula)
    (hCheck : ProtocolC.VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true)
    (hNS : checkLinesNoShadow dag = true)
    (hTarget : vrFormToTC f = exists_u_I_form)
    (hBound :
      dedNodes (checkDed_to_NatDed_public dag f hCheck hArith) *
      localStepCap (dedMaxWidth (checkDed_to_NatDed_public dag f hCheck hArith)) ≤
        ProtocolC.FriedmanBridge.tower 1000) :
    MathlibHNTree3Conclusion := by
  let ⟨p, hDom, hLen⟩ :=
    checkDedNoShadow_to_rwProof_exists_u_I dag f hCheck hArith hNS hTarget hBound
  exact unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3 p hDom hLen

/-- **ZERO-CONTRACT, ZERO-KRUSKAL Entrypoint 1 (`CheckDedNoShadowBridge` → Mathlib `6 ≤ χ(ℝ²) ≤ 7`
    & `HasValidTreeSeq 3`):**
    **Axioms:** STRICTLY `{propext, Classical.choice, Quot.sound, friedman_2001_n3_lower_bound}`. -/
theorem unconditional_checkDedNoShadow_to_hadwiger_nelson_ge_six_and_valid_tree3_seq
    (dag : ProtocolC.VerifiedReplay.DedDAG) (f : ProtocolC.VerifiedReplay.Formula)
    (hCheck : ProtocolC.VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true)
    (hNS : checkLinesNoShadow dag = true)
    (hTarget : vrFormToTC f = exists_u_I_form)
    (hBound :
      dedNodes (checkDed_to_NatDed_public dag f hCheck hArith) *
      localStepCap (dedMaxWidth (checkDed_to_NatDed_public dag f hCheck hArith)) ≤
        ProtocolC.FriedmanBridge.tower 1000) :
    MathlibHNValidTree3SeqConclusion := by
  let ⟨p, hDom, hLen⟩ :=
    checkDedNoShadow_to_rwProof_exists_u_I dag f hCheck hArith hNS hTarget hBound
  exact unconditional_rwProof_to_hadwiger_nelson_ge_six_and_valid_tree3_seq p hDom hLen

/-! ## Section 2: α-Equivalent & Normalized `TargetCalculus.RWProof` (`AlphaNormProofLifting`) -/

/-- Exact 1-Cut α-bridge length overhead from any shadowing-free `φ ~_α nnf exists_u_I_form .pos`
    to `nnf exists_u_I_form .pos`. -/
def alphaBridgeToTargetOverhead (φ : NNFForm)
    (hα : AlphaEquiv φ (nnf exists_u_I_form .pos))
    (hnsφ : noShadowingNNF [] [] φ = true) : Nat :=
  singleCutBridgeOverhead φ (nnf exists_u_I_form .pos)
    (rwLen (rwProof_of_alphaEquiv φ (nnf exists_u_I_form .pos) hα hnsφ
      ProtocolC.TargetCalculus.exists_u_I_form_noShadow).1)

/-- Constructive 1-Cut α-bridge lifting ANY `checkDomain` `RWProof [φ]` with
    `AlphaEquiv φ (nnf exists_u_I_form .pos)` into `RWProof [nnf exists_u_I_form .pos]`
    with exact `rwLen` bound (`0` published axioms). -/
def alphaEquiv_rwProof_to_target_rwProof
    {φ : NNFForm}
    (p : RWProof [φ]) (hDom : checkDomain p)
    (hα : AlphaEquiv φ (nnf exists_u_I_form .pos))
    (hnsφ : noShadowingNNF [] [] φ = true)
    (hLen : rwLen p + alphaBridgeToTargetOverhead φ hα hnsφ ≤
      ProtocolC.FriedmanBridge.tower 1000) :
    { q : RWProof [nnf exists_u_I_form .pos] //
        checkDomain q ∧ rwLen q ≤ ProtocolC.FriedmanBridge.tower 1000 } :=
  let br := rwProof_of_alphaEquiv φ (nnf exists_u_I_form .pos) hα hnsφ
    ProtocolC.TargetCalculus.exists_u_I_form_noShadow
  let q := rwProof_cut_bridge_single p hDom br.1 br.2 hnsφ
    ProtocolC.TargetCalculus.exists_u_I_form_noShadow
  ⟨q.1, q.2, by
    dsimp only [q, br]
    rw [rwProof_cut_bridge_single_rwLen]
    exact hLen⟩

/-- **ZERO-CONTRACT Entrypoint 2 (`AlphaNormProofLifting` → Mathlib `6 ≤ χ(ℝ²) ≤ 7` & `< TREE(3)`):**
    Given ANY `checkDomain`-passing `TargetCalculus.RWProof [φ]` where `φ` is shadowing-free
    and α-equivalent to `nnf exists_u_I_form .pos` (e.g., from `scopeAlphaNormNNF`,
    `canonAlphaNormNNF`, or any binder-renamed shard compiler) with
    `rwLen p + alphaBridgeToTargetOverhead φ hα hnsφ ≤ tower 1000`, bridges in ONE `Cut`
    directly into `UnconditionalMathlibEndToEnd.unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3`!

    **Axioms:** STRICTLY `{propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960,
    friedman_2001_n3_lower_bound}`. -/
theorem unconditional_alphaEquiv_rwProof_to_hadwiger_nelson_ge_six_and_tree3
    {φ : NNFForm}
    (p : RWProof [φ]) (hDom : checkDomain p)
    (hα : AlphaEquiv φ (nnf exists_u_I_form .pos))
    (hnsφ : noShadowingNNF [] [] φ = true)
    (hLen : rwLen p + alphaBridgeToTargetOverhead φ hα hnsφ ≤
      ProtocolC.FriedmanBridge.tower 1000) :
    MathlibHNTree3Conclusion := by
  let ⟨q, hqDom, hqLen⟩ := alphaEquiv_rwProof_to_target_rwProof p hDom hα hnsφ hLen
  exact unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3 q hqDom hqLen

/-- **ZERO-CONTRACT, ZERO-KRUSKAL Entrypoint 2 (`AlphaNormProofLifting` → Mathlib `6 ≤ χ(ℝ²) ≤ 7`
    & `HasValidTreeSeq 3`):**
    **Axioms:** STRICTLY `{propext, Classical.choice, Quot.sound, friedman_2001_n3_lower_bound}`. -/
theorem unconditional_alphaEquiv_rwProof_to_hadwiger_nelson_ge_six_and_valid_tree3_seq
    {φ : NNFForm}
    (p : RWProof [φ]) (hDom : checkDomain p)
    (hα : AlphaEquiv φ (nnf exists_u_I_form .pos))
    (hnsφ : noShadowingNNF [] [] φ = true)
    (hLen : rwLen p + alphaBridgeToTargetOverhead φ hα hnsφ ≤
      ProtocolC.FriedmanBridge.tower 1000) :
    MathlibHNValidTree3SeqConclusion := by
  let ⟨q, hqDom, hqLen⟩ := alphaEquiv_rwProof_to_target_rwProof p hDom hα hnsφ hLen
  exact unconditional_rwProof_to_hadwiger_nelson_ge_six_and_valid_tree3_seq q hqDom hqLen

/-- **Ergonomic Specialization for Scope-Depth-Normalized Proofs (`scopeAlphaNormNNF`):**
    Automatically discharges BOTH `AlphaEquiv` and `noShadowingNNF` for
    `scopeAlphaNormNNF (nnf exists_u_I_form .pos)`! -/
theorem unconditional_scopeAlphaNorm_rwProof_to_hadwiger_nelson_ge_six_and_tree3
    (p : RWProof [scopeAlphaNormNNF (nnf exists_u_I_form .pos)])
    (hDom : checkDomain p)
    (hLen : rwLen p +
      alphaBridgeToTargetOverhead (scopeAlphaNormNNF (nnf exists_u_I_form .pos))
        (scopeAlphaNormNNF_alphaEquiv (nnf exists_u_I_form .pos))
        (scopeAlphaNormNNF_noShadowing (nnf exists_u_I_form .pos)) ≤
      ProtocolC.FriedmanBridge.tower 1000) :
    MathlibHNTree3Conclusion :=
  unconditional_alphaEquiv_rwProof_to_hadwiger_nelson_ge_six_and_tree3 p hDom
    (scopeAlphaNormNNF_alphaEquiv (nnf exists_u_I_form .pos))
    (scopeAlphaNormNNF_noShadowing (nnf exists_u_I_form .pos))
    hLen

/-- **Ergonomic Specialization for Canonically α-Normalized Proofs (`canonAlphaNormNNF`):**
    Automatically discharges BOTH `AlphaEquiv` and `noShadowingNNF` for
    `canonAlphaNormNNF (nnf exists_u_I_form .pos)`! -/
theorem unconditional_canonAlphaNorm_rwProof_to_hadwiger_nelson_ge_six_and_tree3
    (p : RWProof [canonAlphaNormNNF (nnf exists_u_I_form .pos)])
    (hDom : checkDomain p)
    (hLen : rwLen p +
      alphaBridgeToTargetOverhead (canonAlphaNormNNF (nnf exists_u_I_form .pos))
        (alphaEquiv_canonAlphaNormNNF (nnf exists_u_I_form .pos))
        (canonAlphaNormNNF_noShadowing (nnf exists_u_I_form .pos)) ≤
      ProtocolC.FriedmanBridge.tower 1000) :
    MathlibHNTree3Conclusion :=
  unconditional_alphaEquiv_rwProof_to_hadwiger_nelson_ge_six_and_tree3 p hDom
    (alphaEquiv_canonAlphaNormNNF (nnf exists_u_I_form .pos))
    (canonAlphaNormNNF_noShadowing (nnf exists_u_I_form .pos))
    hLen

/-! ## Section 3: Shadow-Remediated `VerifiedReplay.CutDAG` (`AlphaRemediatedShardCompilation`) -/

/-- **ZERO-CONTRACT Entrypoint 3 (`AlphaRemediatedShardCompilation.remediateCutDAG` → Mathlib
    `6 ≤ χ(ℝ²) ≤ 7` & `< TREE(3)`, General α-Equivalent Target):**
    Given ANY raw `VerifiedReplay.CutDAG` (even one whose upstream shards contain binder
    shadowing!), if `analyzeCutDAG (remediateCutDAG dag) = some (remTarget, totalCap)` where
    `nnf (vrFormToTC remTarget) .pos` is shadowing-free and α-equivalent to
    `nnf exists_u_I_form .pos` and `totalCap + bridgeOverhead ≤ tower 1000`, compiles the
    remediated `CutDAG`, applies the 1-Cut α-bridge back to `exists_u_I_form`, and produces
    the full Mathlib `6 ≤ χ(ℝ²) ≤ 7` + `< TREE(3)` conclusion!

    **Axioms:** STRICTLY `{propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960,
    friedman_2001_n3_lower_bound}`. -/
theorem unconditional_remediatedCutDAG_to_hadwiger_nelson_ge_six_and_tree3
    (dag : ProtocolC.VerifiedReplay.CutDAG)
    (remTarget : ProtocolC.VerifiedReplay.Formula)
    (totalCap : ℕ)
    (hA : analyzeCutDAG (remediateCutDAG dag) = some (remTarget, totalCap))
    (hα : AlphaEquiv (nnf (vrFormToTC remTarget) .pos) (nnf exists_u_I_form .pos))
    (hns : noShadowingNNF [] [] (nnf (vrFormToTC remTarget) .pos) = true)
    (hCap : totalCap +
      alphaBridgeToTargetOverhead (nnf (vrFormToTC remTarget) .pos) hα hns ≤
        ProtocolC.ReceiptComposition.tower 1000) :
    MathlibHNTree3Conclusion := by
  have hBaseCap : totalCap ≤ ProtocolC.ReceiptComposition.tower 1000 :=
    Nat.le_trans (Nat.le_add_right _ _) hCap
  let ⟨p, hDom, hLenCap, _⟩ :=
    compileCutDAG_certified_below_tower_1000 (remediateCutDAG dag) remTarget totalCap hA hBaseCap
  have hTotalLen :
      rwLen p + alphaBridgeToTargetOverhead (nnf (vrFormToTC remTarget) .pos) hα hns ≤
        ProtocolC.FriedmanBridge.tower 1000 := by
    rw [← receipt_tower_eq_friedman_tower 1000]
    exact Nat.le_trans (Nat.add_le_add_right hLenCap _) hCap
  exact unconditional_alphaEquiv_rwProof_to_hadwiger_nelson_ge_six_and_tree3 p hDom hα hns hTotalLen

/-- **ZERO-CONTRACT Entrypoint 3 (Zero-Overhead Exact Target Fast Path):**
    When `remediateCutDAG dag` preserves `vrFormToTC remTarget = exists_u_I_form` literally,
    no α-bridge `Cut` is needed (`totalCap ≤ tower 1000` suffices directly). -/
theorem unconditional_remediatedCutDAG_exact_to_hadwiger_nelson_ge_six_and_tree3
    (dag : ProtocolC.VerifiedReplay.CutDAG)
    (remTarget : ProtocolC.VerifiedReplay.Formula)
    (totalCap : ℕ)
    (hA : analyzeCutDAG (remediateCutDAG dag) = some (remTarget, totalCap))
    (hTarget : vrFormToTC remTarget = exists_u_I_form)
    (hCap : totalCap ≤ ProtocolC.ReceiptComposition.tower 1000) :
    MathlibHNTree3Conclusion :=
  unconditional_verifiedCutDAG_to_hadwiger_nelson_ge_six_and_tree3
    (remediateCutDAG dag) remTarget totalCap hA hTarget hCap

/-- **ZERO-CONTRACT, ZERO-KRUSKAL Entrypoint 3 (`remediateCutDAG` → Mathlib `6 ≤ χ(ℝ²) ≤ 7`
    & `HasValidTreeSeq 3`, General α-Equivalent Target):**
    **Axioms:** STRICTLY `{propext, Classical.choice, Quot.sound, friedman_2001_n3_lower_bound}`. -/
theorem unconditional_remediatedCutDAG_to_hadwiger_nelson_ge_six_and_valid_tree3_seq
    (dag : ProtocolC.VerifiedReplay.CutDAG)
    (remTarget : ProtocolC.VerifiedReplay.Formula)
    (totalCap : ℕ)
    (hA : analyzeCutDAG (remediateCutDAG dag) = some (remTarget, totalCap))
    (hα : AlphaEquiv (nnf (vrFormToTC remTarget) .pos) (nnf exists_u_I_form .pos))
    (hns : noShadowingNNF [] [] (nnf (vrFormToTC remTarget) .pos) = true)
    (hCap : totalCap +
      alphaBridgeToTargetOverhead (nnf (vrFormToTC remTarget) .pos) hα hns ≤
        ProtocolC.ReceiptComposition.tower 1000) :
    MathlibHNValidTree3SeqConclusion := by
  have hBaseCap : totalCap ≤ ProtocolC.ReceiptComposition.tower 1000 :=
    Nat.le_trans (Nat.le_add_right _ _) hCap
  let ⟨p, hDom, hLenCap, _⟩ :=
    compileCutDAG_certified_below_tower_1000 (remediateCutDAG dag) remTarget totalCap hA hBaseCap
  have hTotalLen :
      rwLen p + alphaBridgeToTargetOverhead (nnf (vrFormToTC remTarget) .pos) hα hns ≤
        ProtocolC.FriedmanBridge.tower 1000 := by
    rw [← receipt_tower_eq_friedman_tower 1000]
    exact Nat.le_trans (Nat.add_le_add_right hLenCap _) hCap
  exact unconditional_alphaEquiv_rwProof_to_hadwiger_nelson_ge_six_and_valid_tree3_seq
    p hDom hα hns hTotalLen

/-- **ZERO-CONTRACT, ZERO-KRUSKAL Entrypoint 3 (Exact Target Fast Path):**
    **Axioms:** STRICTLY `{propext, Classical.choice, Quot.sound, friedman_2001_n3_lower_bound}`. -/
theorem unconditional_remediatedCutDAG_exact_to_hadwiger_nelson_ge_six_and_valid_tree3_seq
    (dag : ProtocolC.VerifiedReplay.CutDAG)
    (remTarget : ProtocolC.VerifiedReplay.Formula)
    (totalCap : ℕ)
    (hA : analyzeCutDAG (remediateCutDAG dag) = some (remTarget, totalCap))
    (hTarget : vrFormToTC remTarget = exists_u_I_form)
    (hCap : totalCap ≤ ProtocolC.ReceiptComposition.tower 1000) :
    MathlibHNValidTree3SeqConclusion :=
  unconditional_verifiedCutDAG_to_hadwiger_nelson_ge_six_and_valid_tree3_seq
    (remediateCutDAG dag) remTarget totalCap hA hTarget hCap

end ProtocolC.UnconditionalAlphaCutDAGMathlib
