# PC-6 Report: Block-Bad Words, Friedman Ackermann/Diagonal Hierarchy & Guarded-Tree Splicing in Pure Lean 4

**Agent:** Protocol C Agent 6 (`PC-6`)  
**Toolchain:** Lean `v4.30.0-rc2` (`Init` ONLY — **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, **zero custom or published axioms**, **zero BOM**, **zero hardcoded paths**)  
**Complementary Scope:** Complements `Tree3ThreeLetterStartup.lean` with zero overlap — provides the foundational `Subseq`/`IsBlockBadWord` library (`n(1) = 3`, `n(2) = 11`), general `A_ack`/`B_diag`/`B_iter`/`scale` strict monotonicity & Section 3.5 Lemma 3.10 comparisons, and reusable finite-tree height/homomorphism/guarded-tree splicing theorems.

---

## 1. Deliverable & Build Metrics

| File | Lines | Bytes | SHA-256 | Clean Compile Time | Peak RAM | `.olean` Size | Status |
|---|---:|---:|---|---:|---:|---:|---|
| `ProtocolC/BlockBadTreeEncoding.lean` | 1,685 | 75,320 | `FA63B3380F9D74E6633A14684A0B5B70629A1CB83EA611E7D9A83450B657E7D6` | `3.29s`–`4.24s` | `400.5 MB` (`-j 1`) / `412.7 MB` (default) | `3,306,560 B` | **PASS** (0 errors, 0 warnings) |

- **Hygiene Audit:** `HAS_BOM = False`, `0` code-level `sorry`/`admit`/`native_decide`/`unsafe`/`axiom`, `0` hardcoded filesystem paths or staging references.

---

## 2. Formalized Theorems (`namespace ProtocolC.BlockBadTreeEncoding`)

### 2.1 Scattered Subsequences (`Subseq`) & Block-Bad Words (`IsBlockBadWord`)
- **Direct connection to `PublishedAssumptions`:** `Subseq` (`abbrev` for `PublishedAssumptions.IsSubseq`), `Subseq_iff_published`, `IsBlockBadWord_iff_published`.
- **Order & list algebra:** `Subseq.refl`, `Subseq.of_cons_left`, `Subseq.not_cons_nil`, `Subseq.trans`, `Subseq.length_le`, `Subseq.eq_of_length_eq`, `Subseq.antisymm`, `Subseq.append_left`, `Subseq.append_right`, `Subseq.append`, `Subseq.take_self`, `Subseq.drop_self`, `Subseq.map`, `Subseq.of_map_inj`.
- **Constructive kernel decision procedures (ZERO `native_decide`):** `subseqDec` + `subseqDec_sound` / `subseqDec_complete` / `subseqDec_iff` (`instDecidableSubseq`), `isBlockBadBool` + `isBlockBadBool_iff` (`instDecidableIsBlockBadWord`).
- **Block & closure lemmas:** `block_length`, `block_take_eq`, `block_map`, `IsBlockBadWord.take`, `IsBlockBadWord.of_append_left`, `IsBlockBadWord.map_inj`.
- **Exact small values (witnessed by kernel `rfl` + universal upper bounds):**
  - `n1_witness` (`000`), `n1_witness_valid`, `n1_upper_bound`, `n1_exact` (`n(1) = 3`).
  - `n2_witness` (`01110000000`, blocks `01, 111, 1100, 10000, 000000`), `n2_witness_valid`, `n2_upper_bound`, `n2_exact` (`n(2) = 11`).
  - `not_blockBad_01100001000`: formally verifies that `01100001000` is *not* block-bad (`block 1 = [0,1] ⊑ [0,0,0,0,1] = block 4`), confirming `01110000000` as the exact Friedman `n(2) = 11` witness.

### 2.2 Fast-Growing Ackermann (`A_ack`), Diagonal (`B_diag`, `B_iter`), `tower`, and `scale`/`W_weight`
- **Values & positivity:** `A_ack_0`, `A_ack_at_one`, `A_ack_at_two`, `A_ack_pos_of_pos`, `iter_A_ack_pos`.
- **Strict monotonicity in both arguments:** `A_ack_strict_mono_arg` (`∀ k, a < b → A_ack k a < A_ack k b`), `A_ack_strict_mono_rank_step` (`3 ≤ t → A_ack k t < A_ack (k+1) t`), `A_ack_strict_mono_rank`, `A_ack_strict_mono_both`.
- **Diagonal & iterated diagonal monotonicity:** `B_diag_gt_self`, `B_diag_strict_mono`, `B_diag_mono`, `B_iter_strict_mono_steps`, `B_iter_mono_steps`, `B_iter_strict_mono_arg`, `B_iter_mono_arg`.
- **Section 3.5 & Friedman hierarchy comparisons:**
  - `tower_lt_A_ack_3_succ`, `tower_lt_A_ack_3_add_3` (`tower k < A_ack 3 (k + 3)`).
  - `A_ack_lt_B_iter_4`, `tower4_lt_B_iter_3`, `pow2_18_lt_B_iter_3`.
  - `A_ack_7_184_lt_B_iter_4`, `A_ack_7_184_lt_B_iter_5` (`A_ack 7 184 < B_iter 4 1 < B_iter 5 1`).
  - `A_ack_7198_158386_lt_B_iter_4`, `A_ack_7198_158386_lt_B_iter_5` (`A_ack 7198 158386 < B_iter 4 1 < B_iter 5 1`).
  - `section_3_5_diagonal_chain` (`B^3(1) = B(4)`, `B^4(1) = B(B(4)) < B(B(7000)) < B(B(B^3(1))) = B^5(1)`).
  - `section_3_5_full_comparison` (full Section 3.5 Lemma 3.10 chain for `d ≤ 2^(2^1000)` and `1 ≤ x ≤ tower 1006`).
- **Exact `W_weight`, `guardScale`, and `scale` arithmetic:**
  - `W_weight_double` (`2 * W_weight d = d * (d + 3)`), `W_weight_strict_mono`, `W_weight_mono`, `W_weight_pos`.
  - `guardScale d = W_weight d + d + 3`: `guardScale_ge_three`, `guardScale_pos`, `guardScale_strict_mono`, `guardScale_mono`.
  - `scale d = 2 * d^2 + 10 * d + 24`: `scale_eq_four_mul` (`scale d = 4 * (W_weight d + d + 6)`), `scale_eq_four_guardScale_add_12` (`scale d = 4 * guardScale d + 12`), `scale_ge_24`, `scale_pos`, `scale_strict_mono`, `scale_mono`, `guardScale_lt_scale`.

### 2.3 Tree Height, Relabeling, Guarded Trees & General Sequence Splicing
- **Height & embedding monotonicity:** `treeHeight`, `treeHeight_node`, `treeHeight_pos`, `treeHeight_ge_one`, `heightList_le_of_forall`, `mem_le_heightList`, `treeHeight_mem_lt`, `treeHeight_le_size`, `embed_height_le`.
- **Label homomorphisms:** `mapLabel`, `mapLabelList_eq_map`, `mapLabel_node`, `size_mapLabel`, `hasLabel_mapLabel`, `embed_mapLabel`, `embed_of_embed_mapLabel_inj`.
- **Guarded trees (Section 3.5 Theorem 3.11(2)):**
  - `guardChain`, `size_guardChain`, `treeHeight_guardChain`, `hasLabel_guardChain`, `embed_self_guardChain`, `guardChain_reflects_embed`.
  - `pathTree`, `size_pathTree`, `treeHeight_pathTree`, `hasLabel_pathTree`.
  - `guardedTree`, `size_guardedTree`, `treeHeight_guardedTree_ge`, `hasLabel_guardedTree`, `guardedTree_reflects_embed`.
  - `guarded_root_no_embed_ungarded`, `guarded_height_no_embed_unguarded`.
- **Bad-sequence transfer & valid `IsValidTreeSeq` splicing:**
  - `IsBadTreeSeq`, `homomorphic_bad_seq_transfer`, `homomorphic_valid_tree_seq_transfer`, `homomorphic_bad_seq_transfer_mapLabel`, `homomorphic_valid_tree_seq_transfer_mapLabel`.
  - `append_valid_tree_seq`, `append_valid_tree_seq_of_disjoint_roots`, `append_valid_tree_seq_of_label_separation`, `append_valid_tree_seq_of_height_separation`.
  - `append_valid_tree3_seq_guarded_suffix`: lifts an unlabelled `LTree 1` bad sequence via `guardedTree` with all-`c0` side paths of height `≤ d` and splices onto a valid marked `LTree 3` starter/comb prefix to yield `IsValidTreeSeq 3 (pre ++ suf)`.

---

## 3. Machine-Verified `#print axioms` Audit (ALL 112 Public Theorems)

Verified via standalone `lean.exe` against the compiled `ProtocolC/BlockBadTreeEncoding.olean`:

| Axiom Set | Count | Representative Theorems |
|---|---:|---|
| `{}` (zero axioms) | 16 | `Subseq.refl`, `Subseq.trans`, `Subseq.of_map_inj`, `A_ack_0`, `A_ack_at_one`, `treeHeight_node` |
| `{propext}` | 9 | `subseqDec_iff`, `block_map`, `IsBlockBadWord.map_inj`, `not_blockBad_01100001000` |
| `{propext, Quot.sound}` | 70 | `n1_witness_valid`, `n2_witness_valid`, `A_ack_strict_mono_arg`, `B_diag_strict_mono`, `B_iter_strict_mono_steps`, `tower_lt_A_ack_3_add_3`, `A_ack_7_184_lt_B_iter_5`, `section_3_5_full_comparison`, `scale_eq_four_mul`, `embed_height_le`, `guarded_root_no_embed_ungarded`, `homomorphic_bad_seq_transfer`, `append_valid_tree_seq_of_disjoint_roots` |
| `{propext, Classical.choice, Quot.sound}` | 17 | `n1_exact`, `n2_exact`, `IsBlockBadWord.take`, `A_ack_strict_mono_rank`, `A_ack_strict_mono_both`, `embed_of_embed_mapLabel_inj`, `guardedTree_reflects_embed`, `append_valid_tree3_seq_guarded_suffix` |
| **Any custom / published / `sorryAx` / `Lean.ofReduceBool`** | **0** | **NONE** |

**Total:** `112 / 112` public theorems strictly satisfy `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`.
