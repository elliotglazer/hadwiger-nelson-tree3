# Protocol C — `PC-GRAPH-BOUND` Completion Report (`ProtocolC/WitnessToGraphSizeBounds.lean`)

**Module:** `ProtocolC/WitnessToGraphSizeBounds.lean`  
**Toolchain:** Lean 4 `v4.30.0-rc2` (`Init` + `ProtocolC.TargetIFormula` + `ProtocolC.FriedmanN3AndTree3UpperBounds` only — **zero Mathlib**)  
**Status:** **PASS — 21/21 public theorems kernel-verified**, `0` warnings, `0` errors, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` BOMs, `0` hardcoded paths.

---

## 1. Mission & Scope

Seal every quantitative inequality from `u < tower 1000` (and `u < tower 1006`, `u < ackA 7198 158386`) through Definition 1.1 (`TargetCalculus.I_sat_arith u`, matching `A1Decoder.a1_decoder_sound_explicit` without importing Mathlib) to finite decoded graph invariants `< TREE(3)`:

1. **Pure-`Init` `I_sat_arith` Extraction & `A1Decoder` Graph Metric Bounds (`0` published axioms):**
   - `betaRel_unique`, `powerTable_beta_eq`, `powerTable_val_eq` on `TargetCalculus.powerTable`.
   - `height_bound_lt_T`: pure-`Init` proof of `h * (h + 2) ^ m < (4 * h) ^ (10 * m ^ 4)`.
   - `sq_lt_five_pow` (`∀ n ≥ 1, n ^ 2 < 5 ^ n`) and `half_sq_lt_five_pow` (`n * (n - 1) / 2 < 5 ^ n`).
   - `a1_witness_extracts_params` & `a1DecodedAdmissible_of_decoder_bounds`: extracts exact `(n, m, h, q, T)` from `I_sat_arith u` with `n < u`, `m < h < u`, `T = (4 * h) ^ (10 * m ^ 4)`, `128 * (h * T) < q < u`, `5 ^ n < u`.
   - `decoded_vertices_lt_u`, `decoded_maxVertexDeg_lt_u`, `decoded_edges_lt_u_and_sq` (`|E(G')| < 5 ^ n < u` AND `≤ u * (u - 1) / 2 < u ^ 2`), `decoded_coordAlgDeg_lt_u`, `decoded_coordHeight_lt_u`, and `decoded_all_metrics_lt_u`.
2. **Tower & Ackermann Absorption Lemmas (`0` published axioms):**
   - `mul_succ_lt_pow2` (`∀ x ≥ 5, (x + 1) * x < 2 ^ x`) and `poly_lt_tower_succ_of_lt` (`4 ≤ k → c, d ≤ tower (k - 1) → u < tower k → c * (u + 1) ^ d < tower (k + 1)`).
   - `tower_1000_absorption_lt_A7198`: `u < tower 1000 → c, d ≤ tower 999 → c * (u + 1) ^ d < tower 1001 ∧ 2 ^ u < tower 1001 ∧ 2 ^ (2 ^ u) < tower 1002 ∧ tower 1002 < tower 1006 ∧ tower 1006 < ackA 7198 158386`.
   - `tower_1006_absorption_lt_A7198`: `u < tower 1006 → 2 ^ u < tower 1007 ∧ 2 ^ (2 ^ u) < tower 1008 ∧ tower 1008 < ackA 7198 158386`.
3. **Final `TREE(3)` Corollaries (`n(3)` + Kruskal 1960 ONLY — ZERO `n(4)`, ZERO FOM):**
   - `decoded_graph_all_metrics_lt_TREE3_of_lt_TREE3`, `decoded_graph_all_metrics_lt_TREE3_of_lt_A7198`, and `decoded_graph_all_metrics_lt_TREE3` proving `|V(G')| < TREE3`, `|E(G')| < TREE3`, `maxDeg(G') < TREE3`, `maxCoordAlgDeg < TREE3`, `maxCoordHeight < TREE3`, and `2 ^ (2 ^ u) < TREE3`.

---

## 2. Artifact Manifest & Build Metrics

| File (repo-relative under `protocol_c_lean/`) | Bytes | Lines | SHA-256 |
|---|---:|---:|---|
| `ProtocolC/WitnessToGraphSizeBounds.lean` | 22,992 | 472 | `be77baba1bfbe28f04e1d6704a69913bbc629ed58ed437a7c569010efcc7e148` |
| `.lake/build/lib/lean/ProtocolC/WitnessToGraphSizeBounds.olean` | 925,560 | — | `0f7735162ce522030ccce4bb50efe9482ef493a28791313aba931328c26c6448` |

**Cold Compile (`lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/WitnessToGraphSizeBounds.olean ProtocolC/WitnessToGraphSizeBounds.lean`):**
- Exit code: `0` | Warnings/errors: **`0`** | Wall-clock: **`2,758 ms` (`2.76 s`)** | Peak RSS: **`317.75 MB`** (`< 450 MB`).
- Hygiene: `bom: 0`, `sorry: 0`, `admit: 0`, `native_decide: 0`, `axiom: 0`, `unsafe: 0`, `Mathlib_import: 0`, `hardcoded_paths: 0`.

---

## 3. Verbatim `#print axioms` Summary (`21/21` Public Theorems, `AXIOMS_EXIT=0`)

```text
'ProtocolC.WitnessToGraphSizeBounds.betaRel_unique' depends on axioms: [propext, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.powerTable_beta_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.powerTable_val_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.height_bound_lt_T' depends on axioms: [propext, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.sq_lt_five_pow' depends on axioms: [propext, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.half_sq_lt_five_pow' depends on axioms: [propext, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.a1_witness_extracts_params' depends on axioms: [propext, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.a1DecodedAdmissible_of_decoder_bounds' depends on axioms: [propext, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.decoded_vertices_lt_u' does not depend on any axioms
'ProtocolC.WitnessToGraphSizeBounds.decoded_maxVertexDeg_lt_u' depends on axioms: [propext, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.decoded_edges_lt_u_and_sq' depends on axioms: [propext, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.decoded_coordAlgDeg_lt_u' depends on axioms: [propext, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.decoded_coordHeight_lt_u' does not depend on any axioms
'ProtocolC.WitnessToGraphSizeBounds.decoded_all_metrics_lt_u' depends on axioms: [propext, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.mul_succ_lt_pow2' depends on axioms: [propext, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.poly_lt_tower_succ_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.tower_1000_absorption_lt_A7198' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.tower_1006_absorption_lt_A7198' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.WitnessToGraphSizeBounds.decoded_graph_all_metrics_lt_TREE3_of_lt_TREE3' depends on axioms: [propext, Classical.choice, Quot.sound, ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960]
'ProtocolC.WitnessToGraphSizeBounds.decoded_graph_all_metrics_lt_TREE3_of_lt_A7198' depends on axioms: [propext, Classical.choice, Quot.sound, ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960, ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound]
'ProtocolC.WitnessToGraphSizeBounds.decoded_graph_all_metrics_lt_TREE3' depends on axioms: [propext, Classical.choice, Quot.sound, ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960, ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound]
```

**Zero** `friedman_2001_n4_lower_bound`, **zero** FOM #271–#273 axioms, **zero** `sorryAx`, **zero** `Lean.ofReduceBool`.
