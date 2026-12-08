# Protocol C — Agent 3 (`PC-3`) Formal Verification Report

**Scope:** Pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms, zero hardcoded paths) formalization of every calculus-conversion bound, NNF/RW symbol-length bound, exponential tower conversion bound, and modular cut-composition soundness theorem.

---

## 1. Build, Resource & Axiom Audit Summary

| Artifact | Lines | Standalone Compile | `#print axioms` Audit | Audited Declarations | Peak RAM | Standard Axioms Only |
| --- | ---: | ---: | ---: | ---: | ---: | :---: |
| `ProtocolC/CalculusConversion.lean` | 1,271 | **3.04 s** (`EXIT=0`) | **4.35 s** (`EXIT=0`) | **69** public theorems | **385.8 MB** (`< 1,024 MB`) | PASS (`⊆ {propext, Classical.choice, Quot.sound}`) |
| `ProtocolC/ReceiptComposition.lean` | 1,170 | **4.11 s** (`EXIT=0`) | **5.55 s** (`EXIT=0`) | **59** public theorems & certified builders | **456.8 MB** (`< 1,024 MB`) | PASS (`⊆ {propext, Classical.choice, Quot.sound}`) |

### Static & Kernel Hygiene Verification
- `sorry` / `sorryAx`: **0** across all 128 audited declarations.
- `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`: **0** across all 128 audited declarations.
- Custom `axiom` declarations: **0**.
- Hardcoded filesystem paths: **0**.
- Distinct `#print axioms` signatures observed across all 128 declarations:
  - `does not depend on any axioms`
  - `depends on axioms: [propext]`
  - `depends on axioms: [propext, Quot.sound]`
  - `depends on axioms: [propext, Classical.choice, Quot.sound]`

---

## 2. Formally Proved Theorems — `ProtocolC/CalculusConversion.lean`

Namespace: `ProtocolC.CalculusConversion`

### 2.1 Lemma 1.4 (Prefix AST NNF Length & Local Window Scaffolding Bounds)
Mirrors `sec_a1_a4_foundations_and_calculi.md` Lemma 1.4, `tree3_recurrence_proof.py` (`encode`), and `tree3_rw_bar.py` (`nnf`, `check_logical_window`):
- Exact prefix AST inductive types: `Term` (`0, v<i>., s, +, *`), `QuantVar` (`v<i>., V<i>.`), `Form` (`=, m, !, &, |, >, A, E`), exact ASCII length functions `termLen`, `formLen`, exact `nnf : Form → Bool → Form`, and `nnfLen f pol := formLen (nnf f pol)`.
- `nnf_isNNF`: `∀ f pol, isNNF (nnf f pol) = true`.
- `nnf_idempotent`: `∀ f pol, nnf (nnf f pol) false = nnf f pol`.
- `lemma_1_4_nnf_bound_4_3`: `∀ f pol, 3 * nnfLen f pol ≤ 4 * formLen f`.
- `lemma_1_4_nnf_bound_2`: `∀ f pol, nnfLen f pol ≤ 2 * formLen f`.
- `targetRuleCount_le_two`: every `LogicalRule` in `check_logical_window` (`Wl, Wr, L!, R!, cut, RA, LA, RE, LE, R>, L&, R|, R&, L|, L>`) emits `≤ 2` target RW inferences.
- `lemma_1_4_local_scaffold`: for every `W : LocalWindow`, `localScaffold W ≤ 32 * W.windowWidth + 512`.

### 2.2 Theorem 1.5 (Master A3 Ordered/Set-LK → `tree3_rw_bar`, Flat Codec & Literal-Cut Simulation)
- **Theorem 1.5(2) — Master A3 RW Bound (Eq. 1.2):**
  - `a3Scale w_loc L_leaf := max L_leaf (32 * w_loc + 512)` (`a3Scale_ge_512 : 512 ≤ a3Scale w_loc L_leaf`).
  - `L_RW_A3 N_src w_loc L_leaf := let S := a3Scale w_loc L_leaf; let N_RW := N_src * S; 16 * N_RW * (8 * N_RW * S + 2 * S) * ((S + 2 * N_RW + 2) / 2 + 1)`.
  - `L_RW_A3_param_le`: for all `N_src ≥ 1, S ≥ 5`, `L_RW_A3_param N_src S ≤ 256 * N_src ^ 3 * S ^ 4`.
  - `theorem_1_5_master_A3_bound`: for all `N_src ≥ 1` and all `w_loc, L_leaf`, `L_RW_A3 N_src w_loc L_leaf ≤ 256 * N_src ^ 3 * (a3Scale w_loc L_leaf) ^ 4`.
  - `theorem_1_5_corpus_107_bound`: `1 ≤ N_src < 2^24 ∧ S < 2^22 → L_RW_A3 < 2^170`.
  - `theorem_1_5_corpus_123_bound`: `1 ≤ N_src < 2^24 ∧ S < 2^24 → L_RW_A3 < 2^178`.
- **Theorem 1.5(3) — Indexed Postorder Flat Codec (`tree3_flat_proof_codec`):**
  - `flatVarLen_le_two_mul`: binary variable printing `v<bin>.` satisfies `flatVarLen j ≤ 2 * (j + 2)`.
  - `flatTermLen_le_four_mul` / `flatFormLen_le_four_mul`: structural induction proving `flatFormLen f ≤ 4 * formLen f`.
  - `theorem_1_5_flat_codec_bound`: for any unshared proof tree `t : RWProofTree`, `t.flatLen t.nodes ≤ 4 * t.rawLen + t.nodes + (t.nodes - 1) * bitlength t.nodes`.
  - `theorem_1_5_flat_corpus_bound`: `L < 2^178 ∧ n ≤ L → flatCodecBound L n < 2^186`.
- **Theorem 1.5(4) — Literal-Cut Two-Sided LK Simulation (`L ≥ 8`, `d = L + 1`):**
  - `cutBlockLines_closed`: `cutBlockLines d = 2 * d^2 + 7 * d + 6`, and `cutBlockLines_lt` / `idBlockLines_lt`: `< 16 * d^2` for `d ≥ 9`.
  - `bitlength_simLines_cap`: `bitlength (16 * d^3) ≤ 5 + 3 * d`.
  - `theorem_1_5_lit_cut_lines`: `L ≥ 8 → litCutSimLines L < 16 * (L + 1)^3`.
  - `theorem_1_5_lit_cut_lineLen`: `L ≥ 8 → litCutSimLineLen L < 64 * (L + 1)^2`.
  - `theorem_1_5_lit_cut_total`: `L ≥ 8 → litCutSimLines L * litCutSimLineLen L < 1024 * (L + 1)^5`.

### 2.3 Theorem 1.6 (A4 `Cut+CA` Reuse Bound & Crossover)
- `theorem_1_6_cut_ca_bound`: closed-form reuse pricing `≤ S_Lambda + N_main * lamLen + k * (2 * lamLen^2 + 4 * c_sub * lamLen + caLen + 4 * lamLen)`.
- `theorem_1_6_crossover_iff` & `theorem_1_6_crossover_sufficient`: exact crossover equivalence and sufficient dominance criterion `L_Cut_RW < L_inline`.
- `nestedTreeSize_ge_pow` & `dag_lt_nestedTree`: exponential unshared tree size `≥ m^h` vs. linear DAG `h + 1 < m^h` for `m ≥ 2, h ≥ 2`.

### 2.4 Lemma 8.2 & Theorem 8.3 (Exponential Tower Conversion & Subtotal Arithmetic)
- `lemma_8_2_base`, `lemma_8_2_tower_conversion_lt`, `lemma_8_2_tower_conversion`:
  For all `h ≥ 3`, `c, N, d < tower h`, and `r : Nat`:
  `iterExp r (c * (N + 1) ^ d) < tower (h + r + 2)` (and `≤ tower (h + r + 2)`).
- `theorem_8_3_paper_ordered_rollup`: `2^155 + 2^34 + 2^69 + 2^33 + 2^80 + 2^69 + 2^85 + 2^92 + 2^26 + 2^33 < 2^156`.
- `theorem_8_3_base_lt_tower5`: for `N < 2^156`, `2^186 * (N + 1)^5 < 2^967 < tower 5`.
- `theorem_8_3_subtotal_corollary`: for `N < 2^156`, `iterExp 20 (2^186 * (N + 1)^5) ≤ tower 27 < tower 1000`.
- `theorem_8_3_quadratic_initializer`: `L_full ≤ tower 1000 → 1024 * L_full^2 < tower 1001`.
- `theorem_8_3_sentinel_godel_bound`: `L_full ≤ tower 1000 → 2^(8 * L_full + 1) < tower 1002 < tower 1006`.

---

## 3. Formally Proved Theorems — `ProtocolC/ReceiptComposition.lean`

Namespace: `ProtocolC.ReceiptComposition`

### 3.1 Exact Python Mirror (`ProofReceipt`, `ordCap`, `oneSidedBound`, `cutJoin`, `applyJoin`)
Mirrors bit-for-bit:
- `tree3_d4_native_stream_sequents.py` / `tree3_certificate_segmented_replay.py`: `ordCap S C W = S * 2048 * (C + 6)^3 * (W + 16)`.
- `tree3_raw_prefix_guarded_cut_price.py`: `oneSidedLeafCap C W = max (2^20 * (W + 64)^4) (32 * 16 * (C + 14) * (W + 16) + 512)`, `oneSidedBound S C W = let L := oneSidedLeafCap C W; let N := S * L; 16 * N * (2 * N * L + L) * (1 + (L + 2 * N + 2) / 2)`, `applyReceipt`, `applyJoin`.
- `prove_e11_charge_sum_and_translation_cover.py` (`sequent_cut_join`): `cutJoin outer inputs` with `S' = outer.S + ∑ S_i + 3k`, `C' = max (max outer.C (max_i C_i)) (if k = 0 then 0 else 2)`, `W' = max outer.W (max_i W_i)`.

#### Bit-for-Bit Cross-Check Against Python (`tree3_raw_prefix_guarded_cut_price.py`)
Evaluated identically in Lean `#eval` and Python:
- `word = Receipt(295_987_549, 8, 4_472_498)`:
  - `ordCap` = `7439422269976867602432` (exact match)
  - `oneSidedLeafCap` = `419590253603759905416356913217536` (exact match)
  - `bitlength (oneSidedBound)` = `523` (exact match)
- `marker.apply(word)`:
  - `bitlength (oneSidedBound)` = `527` (exact match)

### 3.2 Monotonicity, A3 Dominance & Algebraic Power-of-2 Bound
- `ordCap_mono`, `oneSidedLeafCap_mono`, `oneSidedBound_mono`: monotonicity in all three coordinates `(S, C, W)`.
- `oneSidedBound_le_A3_master`: `oneSidedBound S C W ≤ L_RW_A3_param S (oneSidedLeafCap C W)`.
- `cutJoin_le_applyJoin`: for `2 ≤ outer.C`, `cutJoin` (`+ 3k`) is dominated componentwise and in `oneSidedBound` by `applyJoin` (`+ 12k`).
- `oneSidedBound_lt_pow2`: for `1 ≤ S < 2^s`, `C + 14 < 2^c`, `W + 64 < 2^w`:
  `oneSidedBound S C W < 2 ^ (8 + 3 * s + 4 * max (20 + 4 * w) (9 + c + w))`.

### 3.3 Formal Cut-Composition Soundness & Transitive DAG Composition
- `sequentCutJoinDeriv_unshared`, `sequentCutJoinDeriv_closed`, `sequentCutJoinDeriv_maxCtx`, `sequentCutJoinDeriv_maxWidth_le`: exact node count (`S_out + ∑ S_i + 3k`), closure (`0` open assumptions), context, and width invariants of `sequent_cut_join`.
- `sequent_cut_join_sound`: splices certified closed supplier derivations into a certified closed outer derivation and returns `CertifiedDeriv (cutJoin rOut (inputs.map (·.1)))`.
- `spliceHyps_closed`, `spliceHyps_unshared_weighted`, `spliceHyps_unshared_linear`, `spliceHyps_maxCtx_le`, `spliceHyps_maxWidth_le`, `spliceHyps_cutJoin_sound`: general cut-hypothesis splicing for derivations with open hypothesis leaves (arbitrary multiplicities and single-use linear specialization), certifying `0` open assumptions and `CertifiedDeriv (cutJoin rOut inputs)`.
- `dag_composition_sound` & `dag_stage_closed_and_bounded`: strong induction over any acyclic topologically ordered `ValidReceiptDAG` whose leaves have `0` open assumptions, certifying closure (`0` open assumptions) and exact `ordBound`, `oneSidedBound`, and `< 2 ^ rwBitCap` at every stage.

### 3.4 R1 + Subtotal Headroom Theorems
- `headroom_lt_two_pow_1000`: any closed certified derivation with `oneSidedBound r.S r.C r.W < 2^1000` satisfies `rw < tower 5 < tower 978 ≤ tower 1000`.
- `headroom_lt_tower_978`: any closed certified derivation with `oneSidedBound r.S r.C r.W < tower 978` satisfies `rw ≤ tower 1000`, `iterExp 20 rw < tower 998`, and `∀ c d < tower 978, iterExp 20 (c * (rw + 1)^d) ≤ tower 1000`.
- `r1_concrete_headroom`: any R1-class closed derivation (`1 ≤ S < 2^42`, `C + 14 < 2^18`, `W + 64 < 2^49`, covering R1's verified closed receipt `tree3-r1-closed-raw-g-to-a1-price.json`: `S = 2,909,950,679,170`, `C = 210,715`, `W = 317,387,904,931,840`, exact RW `< 2^980`, PR rank `87`) satisfies `oneSidedBound S C W < 2^998 < 2^1000 < tower 5`.
