# Protocol C — `PC-N3-COMB` Completion Report (`ProtocolC/FriedmanN3AndTree3UpperBounds.lean`)

**Module:** `ProtocolC/FriedmanN3AndTree3UpperBounds.lean`  
**Toolchain:** Lean 4 `v4.30.0-rc2` (`Init` + `ProtocolC.{CalculusConversion, Tree3Def, PublishedAssumptions, FriedmanBridge, CombStartup, ThreeLetterCombBridge, CutEliminationComplexity}` only — **zero Mathlib**)  
**Status:** **PASS — 23/23 public theorems kernel-verified**, `0` warnings, `0` errors, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` BOMs, `0` hardcoded paths.

---

## 1. Mission & Scope

Unite `CutEliminationComplexity` + `Tree3Def` + `PublishedAssumptions` + `FriedmanBridge` + `CombStartup` + `ThreeLetterCombBridge` into a clean, self-contained combinatorial `TREE(k)` / `n(k)` monotonicity module and complete `tower 28 < tower 1000 < tower 1006 < A_7198(158386) < n(3) < TREE(3)` chain:

1. **Label-Lift Functor & `TREE(k)` Monotonicity (`0` published axioms for finite witnesses):**
   - `liftTree (f : Fin k₁ → Fin k₂) : LTree k₁ → LTree k₂`
   - `liftTree_size`, `liftTree_embed_of_embed`, `embed_of_liftTree_embed`, `liftTree_embed_iff` (for injective `f`), `bad_seq_lift`, `hasValidTreeSeq_mono_labels` (`k₁ ≤ k₂ → HasValidTreeSeq k₁ L → HasValidTreeSeq k₂ L`, strictly `[propext, Quot.sound]`).
   - `tree_monotone_labels` (`k₁ ≤ k₂ → TREE k₁ ≤ TREE k₂`) and `tree1_le_tree2_lt_tree3` (`TREE 1 = 1 ≤ TREE 2 = 3 < TREE 3`, using ONLY `kruskal_tree_theorem_1960` + standard axioms).
2. **Concrete Kernel-Verified Finite Witnesses (`0` `native_decide`, pure kernel `rfl`):**
   - Exact `n(1) = 3`: `n1_exact_witness` (`IsBlockBadWord 1 [0, 0, 0]`) and `n1_exact_upper_bound` (`∀ w : List (Fin 1), IsBlockBadWord 1 w → w.length ≤ 3`).
   - Concrete `n(2) ≥ 11`: Friedman's 11-letter 2-alphabet word `[0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]` (`n2_ge_11_witness`).
   - Concrete `tree3_has_len_39 : HasValidTreeSeq 3 39` (`0` published axioms, via `CombStartup.markedPrefix`) and `thirtyNine_le_TREE3 : 39 ≤ TREE3` (`kruskal_tree_theorem_1960` only).
3. **Complete Quantitative Chain `tower 28 < tower 1000 < tower 1006 < A_7198(158386) < n(3) < TREE(3)`:**
   - `tower_eq_friedman` and `ackA_eq_A_ack`: exact alignment across all modules.
   - `protocol_c_budget_lt_A7198`: `tower 28 < tower 1000 < tower 1006 < ackA 7198 158386` (strictly `[propext, Quot.sound]` — ZERO published axioms!).
   - `valid_tree3_seq_gt_blockBadWord3`: every 3-letter block-bad word `w` yields `HasValidTreeSeq 3 (14 + 5 * (w.length / 2))` and `HasValidTreeSeq 3 (w.length + 1)` (ZERO published axioms!).
   - `exists_n3_word_lt_TREE3` & `protocol_c_full_chain_lt_TREE3`: proves `tower 28 < tower 1000 < tower 1006 < ackA 7198 158386 < TREE3` strictly within `{propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960, friedman_2001_n3_lower_bound}` (**ZERO `n(4)`, ZERO FOM #271–#273**!).

---

## 2. Artifact Manifest & Build Metrics

| File (repo-relative under `protocol_c_lean/`) | Bytes | Lines | SHA-256 |
|---|---:|---:|---|
| `ProtocolC/FriedmanN3AndTree3UpperBounds.lean` | 22,977 | 480 | `99168bfc0e4972bf16b4a1bef04fd0fb48514cdda812114be313b50c4a9a3cd3` |
| `.lake/build/lib/lean/ProtocolC/FriedmanN3AndTree3UpperBounds.olean` | 1,007,376 | — | `f6e7c55ff87b615176e024fabf49717a04d779326fea80bdc09710819a206382` |

**Cold Compile (`lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/FriedmanN3AndTree3UpperBounds.olean ProtocolC/FriedmanN3AndTree3UpperBounds.lean`):**
- Exit code: `0` | Warnings/errors: **`0`** | Wall-clock: **`4,135 ms` (`4.14 s`)** | Peak RAM: **`~302 MB`** (`< 450 MB`).
- Hygiene: `bom: 0`, `sorry: 0`, `admit: 0`, `native_decide: 0`, `axiom: 0`, `unsafe: 0`, `Mathlib: 0`, `hardcoded_paths: 0`.

---

## 3. `#print axioms` Summary (`23/23` Public Theorems, `AXIOMS_EXIT=0`)

| Axiom Tier | Theorems (`23` total) | Exact Axioms |
|---|---|---|
| Standard only (`18`) | `liftTree_node`, `liftTree_size`, `liftTree_embed_of_embed`, `embed_of_liftTree_embed`, `liftTree_embed_iff`, `bad_seq_lift`, `hasValidTreeSeq_mono_labels`, `isSubseqBool_of_isSubseq`, `isBlockBadWord_of_bool`, `n1_exact_witness`, `n1_exact_upper_bound`, `n2_ge_11_witness`, `isBlockBadWord_map_castLE`, `tree3_has_len_39`, `tower_eq_friedman`, `ackA_eq_A_ack`, `protocol_c_budget_lt_A7198`, `valid_tree3_seq_gt_blockBadWord3` | `⊆ {propext, Classical.choice, Quot.sound}` |
| Kruskal (1960) only (`3`) | `tree_monotone_labels`, `tree1_le_tree2_lt_tree3`, `thirtyNine_le_TREE3` | `{propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960}` |
| Kruskal (1960) + Friedman (2001) `n(3)` (`2`) | `exists_n3_word_lt_TREE3`, `protocol_c_full_chain_lt_TREE3` | `{propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960, friedman_2001_n3_lower_bound}` |

**Zero** `friedman_2001_n4_lower_bound`, **zero** FOM #271–#273 axioms, **zero** `sorryAx`, **zero** `Lean.ofReduceBool`.
