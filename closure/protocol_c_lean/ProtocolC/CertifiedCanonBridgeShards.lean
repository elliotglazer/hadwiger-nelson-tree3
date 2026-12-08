/-
  Protocol C — Agent `PC-CANON-SHARDS`: Computable `checkDomain`-Certified `TargetCalculus.RWProof`
  Bidirectional Bridges Between Live Proof Shards, `exists_u_I_form`, and `canonAlphaNormNNF`
  ================================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus, TargetIFormula,
  LiveShardChecks, RealShardReplay, AlphaNormalizationNoShadow, AlphaNormProofLifting,
  CanonicalBinderCompression, TargetFormulaAdmissibilityCert, LiveShardAdmissibilityAudit}`
  ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  1. **General Reusable Roundtrip Combinators (`canon_roundtrip_rwProof`,
     `transfer_from_canon_single_cut`, `transfer_to_canon_single_cut`):**
     For ANY shadowing-free `φ : NNFForm` (`noShadowingNNF [] [] φ = true`), constructs
     BOTH computable `checkDomain`-certified bidirectional `RWProof` bridges:
       - `canonBridgeTo φ hns : { p : RWProof [dualNNF φ, canonAlphaNormNNF φ] // checkDomain p }`
       - `canonBridgeFrom φ hns : { p : RWProof [dualNNF (canonAlphaNormNNF φ), φ] // checkDomain p }`
     AND transfers ANY dense canonical proof `q : RWProof [canonAlphaNormNNF φ]` back to its
     literal raw unnormalized endpoint `RWProof [φ]` in ONE single `RWProof.cut` (+ one `Wk`)!

  2. **All 6 Clean Live Shard Bidirectional Computable `CertRW` Bridges + Exact Compression:**
     - `arith_comm_assoc_target` (`LiveShardChecks`, 72L): `221 → 89` (`2.48×` smaller)
     - `p10_1_target` (`LiveShardChecks`, 310L): `78,767 → 105` (`750.2×` smaller!)
     - `p10_1_downstream_target` (`LiveShardChecks`, 3-node bridge): `78,655 → 63` (`1,248.5×` smaller!)
     - `f1_99_root_formula` (`LiveShardChecks`, 104-node root): `463 → 463` (`1.00×`, 0 binders)
     - `m1d_pow2_total_unique_target` (`RealShardReplay`, 81L): `4,760 → 1,156` (`4.12×` smaller)
     - `p9_1_row_major_and_side_match_target` (`RealShardReplay`, 620L): `37,757 → 1,641` (`23.0×` smaller!)

  3. **Literal `exists_u_I_form` (`628023bb...` / `3d7ade98...`) Bidirectional `CertRW` Bridges:**
     - Constructs computable `exists_u_I_bridge_to_canon` and `exists_u_I_bridge_from_canon`
       with `checkDomain = true` bridging literal `nnf exists_u_I_form .pos` (`22,991` B) ↔
       `canonAlphaNormNNF (nnf exists_u_I_form .pos)` (`62,462` B).
     - Honestly records that `exists_u_I_form` is ALREADY shadowing-free and tightly packed
       with low sibling variable IDs (`maxNumVarNNF = 41` across `186` quantifiers), so global
       renumbering (`1..186`) expands `22,991 → 62,462` (`2.72×`, still `< 2^16` and far below
       the `CanonicalBinderCompression` universal ceiling `550,050`), while `alphaNormIfShadowed`
       remains the exact identity (`0` overhead) and `exists_u_I_bridge_from_canon` pulls back
       any canonical proof to the literal `22,991`-byte target in 1 single `RWProof.cut`!
-/
import ProtocolC.TargetCalculus
import ProtocolC.TargetIFormula
import ProtocolC.LiveShardChecks
import ProtocolC.RealShardReplay
import ProtocolC.AlphaNormalizationNoShadow
import ProtocolC.AlphaNormProofLifting
import ProtocolC.CanonicalBinderCompression
import ProtocolC.TargetFormulaAdmissibilityCert
import ProtocolC.LiveShardAdmissibilityAudit

namespace ProtocolC.CertifiedCanonBridgeShards

open ProtocolC.TargetCalculus
open ProtocolC.LiveShardChecks
open ProtocolC.RealShardReplay
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.CanonicalBinderCompression
open ProtocolC.TargetFormulaAdmissibilityCert
open ProtocolC.LiveShardAdmissibilityAudit

/-! ## Part 1: General Reusable Bidirectional Combinators (`canon_roundtrip_rwProof` & 1-Cut Transfer) -/

/-- Computable `checkDomain`-certified forward bridge from ANY shadowing-free `φ` to
    `canonAlphaNormNNF φ`. -/
def canonBridgeTo (φ : NNFForm) (hns : noShadowingNNF [] [] φ = true) :
    { p : RWProof [dualNNF φ, canonAlphaNormNNF φ] // checkDomain p } :=
  rwProof_of_alphaEquiv φ (canonAlphaNormNNF φ)
    (alphaEquiv_symm (alphaEquiv_canonAlphaNormNNF φ))
    hns (canonAlphaNormNNF_noShadowing φ)

/-- Computable `checkDomain`-certified reverse bridge from `canonAlphaNormNNF φ` back to
    ANY shadowing-free `φ`. -/
def canonBridgeFrom (φ : NNFForm) (hns : noShadowingNNF [] [] φ = true) :
    { p : RWProof [dualNNF (canonAlphaNormNNF φ), φ] // checkDomain p } :=
  rwProof_of_alphaEquiv (canonAlphaNormNNF φ) φ
    (alphaEquiv_canonAlphaNormNNF φ)
    (canonAlphaNormNNF_noShadowing φ) hns

/-- **General Reusable Roundtrip Combinator (`canon_roundtrip_rwProof`)**:
    For ANY shadowing-free `φ : NNFForm`, bundles BOTH computable `checkDomain`-certified
    bidirectional `RWProof` bridges between `φ` and `canonAlphaNormNNF φ`. -/
def canon_roundtrip_rwProof (φ : NNFForm) (hns : noShadowingNNF [] [] φ = true) :
    { p : RWProof [dualNNF φ, canonAlphaNormNNF φ] // checkDomain p } ×
    { p : RWProof [dualNNF (canonAlphaNormNNF φ), φ] // checkDomain p } :=
  (canonBridgeTo φ hns, canonBridgeFrom φ hns)

/-- **Single-Cut Reverse Transfer (`transfer_from_canon_single_cut`)**:
    Given ANY `checkDomain`-certified proof `q : RWProof [canonAlphaNormNNF φ]` proved in
    dense canonical form, transfers `q` back to the literal raw unnormalized endpoint
    `RWProof [φ]` using ONE single `RWProof.cut` (zero-cost structural `.wk` on `q`). -/
def transfer_from_canon_single_cut (φ : NNFForm) (hns : noShadowingNNF [] [] φ = true)
    (q : RWProof [canonAlphaNormNNF φ]) (hq : checkDomain q) :
    { p : RWProof [φ] // checkDomain p } :=
  let hnsCan : noShadowingNNF [] [] (canonAlphaNormNNF φ) = true := canonAlphaNormNNF_noShadowing φ
  let hnsOut : noShadowSeq [φ] := fun f hf => by
    simp only [List.mem_singleton] at hf; subst hf; exact hns
  let hnsLeft : noShadowSeq [canonAlphaNormNNF φ, φ] := fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hnsCan
    · exact hns
  let pLeft : RWProof [canonAlphaNormNNF φ, φ] :=
    .wk (fun f hf => by
      simp only [List.mem_singleton] at hf; subst hf; exact List.mem_cons_self) q
  let hpLeft : checkDomain pLeft := ⟨hnsLeft, hq⟩
  let bFrom := canonBridgeFrom φ hns
  ⟨.cut [φ] (canonAlphaNormNNF φ) pLeft bFrom.1, ⟨hnsOut, hpLeft, bFrom.2⟩⟩

/-- Exact `rwLen` accounting for `transfer_from_canon_single_cut`
    (1 single `Cut` + `rwLen q` + `rwLen (canonBridgeFrom φ hns)` — zero `.wk` overhead!). -/
theorem transfer_from_canon_single_cut_rwLen (φ : NNFForm) (hns : noShadowingNNF [] [] φ = true)
    (q : RWProof [canonAlphaNormNNF φ]) (hq : checkDomain q) :
    rwLen (transfer_from_canon_single_cut φ hns q hq).1 =
      "Cut".length + seqWidth [φ] + groupWidth [nnfLen (canonAlphaNormNNF φ)] + seqWidth [φ] + 3 +
      rwLen q + rwLen (canonBridgeFrom φ hns).1 := by
  rfl

/-- **Single-Cut Forward Transfer (`transfer_to_canon_single_cut`)**:
    Given ANY `checkDomain`-certified proof `q : RWProof [φ]` of a shadowing-free raw formula,
    transfers `q` into its dense canonical form `RWProof [canonAlphaNormNNF φ]` using ONE single
    `RWProof.cut` (zero-cost structural `.wk` on `q`). -/
def transfer_to_canon_single_cut (φ : NNFForm) (hns : noShadowingNNF [] [] φ = true)
    (q : RWProof [φ]) (hq : checkDomain q) :
    { p : RWProof [canonAlphaNormNNF φ] // checkDomain p } :=
  let hnsCan : noShadowingNNF [] [] (canonAlphaNormNNF φ) = true := canonAlphaNormNNF_noShadowing φ
  let hnsOut : noShadowSeq [canonAlphaNormNNF φ] := fun f hf => by
    simp only [List.mem_singleton] at hf; subst hf; exact hnsCan
  let hnsLeft : noShadowSeq [φ, canonAlphaNormNNF φ] := fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hns
    · exact hnsCan
  let pLeft : RWProof [φ, canonAlphaNormNNF φ] :=
    .wk (fun f hf => by
      simp only [List.mem_singleton] at hf; subst hf; exact List.mem_cons_self) q
  let hpLeft : checkDomain pLeft := ⟨hnsLeft, hq⟩
  let bTo := canonBridgeTo φ hns
  ⟨.cut [canonAlphaNormNNF φ] φ pLeft bTo.1, ⟨hnsOut, hpLeft, bTo.2⟩⟩

/-- Exact `rwLen` accounting for `transfer_to_canon_single_cut`
    (1 single `Cut` + `rwLen q` + `rwLen (canonBridgeTo φ hns)` — zero `.wk` overhead!). -/
theorem transfer_to_canon_single_cut_rwLen (φ : NNFForm) (hns : noShadowingNNF [] [] φ = true)
    (q : RWProof [φ]) (hq : checkDomain q) :
    rwLen (transfer_to_canon_single_cut φ hns q hq).1 =
      "Cut".length + seqWidth [canonAlphaNormNNF φ] + groupWidth [nnfLen φ] +
        seqWidth [canonAlphaNormNNF φ] + 3 +
      rwLen q + rwLen (canonBridgeTo φ hns).1 := by
  rfl

/-! ## Part 2: Computable `checkDomain`-Certified Bidirectional Bridges for All 6 Clean Live Shards -/

/-- Shard 1 (`arith_comm_assoc_target`, `LiveShardChecks`, 72L): computable forward & reverse bridges. -/
def arith_comm_assoc_bridge_to_canon :
    { p : RWProof [dualNNF (shardPosNNF arith_comm_assoc_target),
                   canonAlphaNormNNF (shardPosNNF arith_comm_assoc_target)] // checkDomain p } :=
  canonBridgeTo (shardPosNNF arith_comm_assoc_target) shard1_arith_comm_assoc_clean.1

def arith_comm_assoc_bridge_from_canon :
    { p : RWProof [dualNNF (canonAlphaNormNNF (shardPosNNF arith_comm_assoc_target)),
                   shardPosNNF arith_comm_assoc_target] // checkDomain p } :=
  canonBridgeFrom (shardPosNNF arith_comm_assoc_target) shard1_arith_comm_assoc_clean.1

/-- Shard 2 (`p10_1_target`, `LiveShardChecks`, 310L): computable forward & reverse bridges. -/
def p10_1_bridge_to_canon :
    { p : RWProof [dualNNF (shardPosNNF p10_1_target),
                   canonAlphaNormNNF (shardPosNNF p10_1_target)] // checkDomain p } :=
  canonBridgeTo (shardPosNNF p10_1_target) shard2_p10_1_clean.1

def p10_1_bridge_from_canon :
    { p : RWProof [dualNNF (canonAlphaNormNNF (shardPosNNF p10_1_target)),
                   shardPosNNF p10_1_target] // checkDomain p } :=
  canonBridgeFrom (shardPosNNF p10_1_target) shard2_p10_1_clean.1

/-- Shard 3 (`p10_1_downstream_target`, `LiveShardChecks`, 3-node bridge): computable bridges. -/
def p10_1_downstream_bridge_to_canon :
    { p : RWProof [dualNNF (shardPosNNF p10_1_downstream_target),
                   canonAlphaNormNNF (shardPosNNF p10_1_downstream_target)] // checkDomain p } :=
  canonBridgeTo (shardPosNNF p10_1_downstream_target) shard3_p10_1_downstream_clean.1

def p10_1_downstream_bridge_from_canon :
    { p : RWProof [dualNNF (canonAlphaNormNNF (shardPosNNF p10_1_downstream_target)),
                   shardPosNNF p10_1_downstream_target] // checkDomain p } :=
  canonBridgeFrom (shardPosNNF p10_1_downstream_target) shard3_p10_1_downstream_clean.1

/-- Shard 4 (`f1_99_root_formula`, `LiveShardChecks`, 104-node root): computable bridges. -/
def f1_99_root_bridge_to_canon :
    { p : RWProof [dualNNF (shardPosNNF f1_99_root_formula),
                   canonAlphaNormNNF (shardPosNNF f1_99_root_formula)] // checkDomain p } :=
  canonBridgeTo (shardPosNNF f1_99_root_formula) shard4_f1_99_root_clean.1

def f1_99_root_bridge_from_canon :
    { p : RWProof [dualNNF (canonAlphaNormNNF (shardPosNNF f1_99_root_formula)),
                   shardPosNNF f1_99_root_formula] // checkDomain p } :=
  canonBridgeFrom (shardPosNNF f1_99_root_formula) shard4_f1_99_root_clean.1

/-- Shard 5 (`m1d_pow2_total_unique_target`, `RealShardReplay`, 81L): computable bridges. -/
def m1d_pow2_bridge_to_canon :
    { p : RWProof [dualNNF (shardPosNNF m1d_pow2_total_unique_target),
                   canonAlphaNormNNF (shardPosNNF m1d_pow2_total_unique_target)] // checkDomain p } :=
  canonBridgeTo (shardPosNNF m1d_pow2_total_unique_target) shard5_m1d_pow2_clean.1

def m1d_pow2_bridge_from_canon :
    { p : RWProof [dualNNF (canonAlphaNormNNF (shardPosNNF m1d_pow2_total_unique_target)),
                   shardPosNNF m1d_pow2_total_unique_target] // checkDomain p } :=
  canonBridgeFrom (shardPosNNF m1d_pow2_total_unique_target) shard5_m1d_pow2_clean.1

/-- Shard 7 (`p9_1_row_major_and_side_match_target`, `RealShardReplay`, 620L): computable bridges. -/
def p9_1_row_major_bridge_to_canon :
    { p : RWProof [dualNNF (shardPosNNF p9_1_row_major_and_side_match_target),
                   canonAlphaNormNNF (shardPosNNF p9_1_row_major_and_side_match_target)] //
        checkDomain p } :=
  canonBridgeTo (shardPosNNF p9_1_row_major_and_side_match_target) shard7_p9_1_row_major_clean.1

def p9_1_row_major_bridge_from_canon :
    { p : RWProof [dualNNF (canonAlphaNormNNF (shardPosNNF p9_1_row_major_and_side_match_target)),
                   shardPosNNF p9_1_row_major_and_side_match_target] // checkDomain p } :=
  canonBridgeFrom (shardPosNNF p9_1_row_major_and_side_match_target) shard7_p9_1_row_major_clean.1

/-! ## Part 3: Literal `exists_u_I_form` (`628023bb...` / `3d7ade98...`) Bidirectional `CertRW` Bridges -/

/-- Computable `checkDomain`-certified forward bridge from literal `nnf exists_u_I_form .pos`
    (`3d7ade98...`, `22,991` B) to `canonAlphaNormNNF exists_u_I_pos_nnf` (`62,462` B). -/
def exists_u_I_bridge_to_canon :
    { p : RWProof [dualNNF exists_u_I_pos_nnf, canonAlphaNormNNF exists_u_I_pos_nnf] //
        checkDomain p } :=
  canonBridgeTo exists_u_I_pos_nnf exists_u_I_pos_noShadowing

/-- Computable `checkDomain`-certified reverse bridge from `canonAlphaNormNNF exists_u_I_pos_nnf`
    back to the literal `22,991`-byte target `exists_u_I_pos_nnf` (`3d7ade98...`). -/
def exists_u_I_bridge_from_canon :
    { p : RWProof [dualNNF (canonAlphaNormNNF exists_u_I_pos_nnf), exists_u_I_pos_nnf] //
        checkDomain p } :=
  canonBridgeFrom exists_u_I_pos_nnf exists_u_I_pos_noShadowing

/-- Single-cut pull-back specialized to literal `exists_u_I_form`: any `checkDomain`-certified
    proof of `[canonAlphaNormNNF exists_u_I_pos_nnf]` transfers immediately to
    `[exists_u_I_pos_nnf]` (`3d7ade98...`) with `checkDomain = true`! -/
def exists_u_I_transfer_from_canon
    (q : RWProof [canonAlphaNormNNF exists_u_I_pos_nnf]) (hq : checkDomain q) :
    { p : RWProof [exists_u_I_pos_nnf] // checkDomain p } :=
  transfer_from_canon_single_cut exists_u_I_pos_nnf exists_u_I_pos_noShadowing q hq

/-! ## Part 4: Kernel-Verified Exact Compression & Admissibility Table Across All 6 Clean Shards
    and Literal `exists_u_I_form` (`by rfl` + `CanonicalBinderCompression`) -/

section KernelCompressionTable

set_option Elab.async false
set_option maxRecDepth 262144
set_option maxHeartbeats 1200000

/-- Exact kernel-verified BEFORE vs AFTER `canonAlphaNormNNF` unary `nnfLen` table across ALL 6
    clean live shards (`by rfl`):
    - `arith_comm_assoc`: `221 → 89` (`2.48×` compression)
    - `p10_1`: `78,767 → 105` (`750.2×` compression!)
    - `p10_1_downstream`: `78,655 → 63` (`1,248.5×` compression!)
    - `f1_99_root`: `463 → 463` (`1.00×`, exact identity, 0 binders)
    - `m1d_pow2`: `4,760 → 1,156` (`4.12×` compression)
    - `p9_1_row_major`: `37,757 → 1,641` (`23.0×` compression!) -/
theorem live_shards_canon_compression_table :
    (nnfLen (shardPosNNF arith_comm_assoc_target) = 221 ∧
     nnfLen (canonAlphaNormNNF (shardPosNNF arith_comm_assoc_target)) = 89) ∧
    (nnfLen (shardPosNNF p10_1_target) = 78767 ∧
     nnfLen (canonAlphaNormNNF (shardPosNNF p10_1_target)) = 105) ∧
    (nnfLen (shardPosNNF p10_1_downstream_target) = 78655 ∧
     nnfLen (canonAlphaNormNNF (shardPosNNF p10_1_downstream_target)) = 63) ∧
    (nnfLen (shardPosNNF f1_99_root_formula) = 463 ∧
     nnfLen (canonAlphaNormNNF (shardPosNNF f1_99_root_formula)) = 463 ∧
     canonAlphaNormNNF (shardPosNNF f1_99_root_formula) = shardPosNNF f1_99_root_formula) ∧
    (nnfLen (shardPosNNF m1d_pow2_total_unique_target) = 4760 ∧
     nnfLen (canonAlphaNormNNF (shardPosNNF m1d_pow2_total_unique_target)) = 1156) ∧
    (nnfLen (shardPosNNF p9_1_row_major_and_side_match_target) = 37757 ∧
     nnfLen (canonAlphaNormNNF (shardPosNNF p9_1_row_major_and_side_match_target)) = 1641) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Exact kernel-verified `canonAlphaNormNNF` metrics on literal `exists_u_I_form` (`3d7ade98...`):
    - Raw positive NNF: `22,991` B (`maxNumVarNNF = 41`, `numBindersNNF = 186`, `ast = 2,895`)
    - Canonical positive NNF: `62,462` B (`maxNumVarNNF = 186`, `< 2^16`, and strictly inside the
      `CanonicalBinderCompression` universal ceiling `(186 + 0 + 4) * 2895 = 550,050`!)
    - Canonical negative NNF: `62,597` B (`< 2^16`). -/
theorem exists_u_I_canon_metrics :
    nnfLen exists_u_I_pos_nnf = 22991 ∧
    nnfLen (canonAlphaNormNNF exists_u_I_pos_nnf) = 62462 ∧
    nnfLen (dualNNF (canonAlphaNormNNF exists_u_I_pos_nnf)) = 62597 ∧
    maxNumVarNNF (canonAlphaNormNNF exists_u_I_pos_nnf) = 186 ∧
    nnfLen (canonAlphaNormNNF exists_u_I_pos_nnf) < 2 ^ 16 ∧
    nnfLen (canonAlphaNormNNF exists_u_I_pos_nnf) ≤
      (max (numBindersNNF exists_u_I_pos_nnf) (setBindersNNF exists_u_I_pos_nnf) + 4) *
        totalAstNodesNNF exists_u_I_pos_nnf := by
  have hraw : nnfLen exists_u_I_pos_nnf = 22991 := rfl
  have hcan : nnfLen (canonAlphaNormNNF exists_u_I_pos_nnf) = 62462 := rfl
  have hcanN : nnfLen (dualNNF (canonAlphaNormNNF exists_u_I_pos_nnf)) = 62597 := rfl
  have hmax : maxNumVarNNF (canonAlphaNormNNF exists_u_I_pos_nnf) = 186 := rfl
  have hceil := canonAlphaNormNNF_closed_nnfLen_le_tight
    exists_u_I_pos_closed_num exists_u_I_pos_closed_set
  exact ⟨hraw, hcan, hcanN, hmax, by omega, hceil⟩

/-- **Unified Certification Theorem (`all_canon_bridges_checkDomain`)**:
    Certifies `checkDomain = true` simultaneously on ALL 14 computable bidirectional `RWProof`
    bridges (6 clean live shards + literal `exists_u_I_form`, both `to_canon` and `from_canon`)
    together with the exact `nnfLen` compression table! -/
theorem all_canon_bridges_checkDomain :
    checkDomain arith_comm_assoc_bridge_to_canon.1 ∧
    checkDomain arith_comm_assoc_bridge_from_canon.1 ∧
    checkDomain p10_1_bridge_to_canon.1 ∧
    checkDomain p10_1_bridge_from_canon.1 ∧
    checkDomain p10_1_downstream_bridge_to_canon.1 ∧
    checkDomain p10_1_downstream_bridge_from_canon.1 ∧
    checkDomain f1_99_root_bridge_to_canon.1 ∧
    checkDomain f1_99_root_bridge_from_canon.1 ∧
    checkDomain m1d_pow2_bridge_to_canon.1 ∧
    checkDomain m1d_pow2_bridge_from_canon.1 ∧
    checkDomain p9_1_row_major_bridge_to_canon.1 ∧
    checkDomain p9_1_row_major_bridge_from_canon.1 ∧
    checkDomain exists_u_I_bridge_to_canon.1 ∧
    checkDomain exists_u_I_bridge_from_canon.1 :=
  ⟨arith_comm_assoc_bridge_to_canon.2, arith_comm_assoc_bridge_from_canon.2,
   p10_1_bridge_to_canon.2, p10_1_bridge_from_canon.2,
   p10_1_downstream_bridge_to_canon.2, p10_1_downstream_bridge_from_canon.2,
   f1_99_root_bridge_to_canon.2, f1_99_root_bridge_from_canon.2,
   m1d_pow2_bridge_to_canon.2, m1d_pow2_bridge_from_canon.2,
   p9_1_row_major_bridge_to_canon.2, p9_1_row_major_bridge_from_canon.2,
   exists_u_I_bridge_to_canon.2, exists_u_I_bridge_from_canon.2⟩

end KernelCompressionTable

end ProtocolC.CertifiedCanonBridgeShards
