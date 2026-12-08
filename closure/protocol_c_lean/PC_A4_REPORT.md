# Protocol C — `PC-A4` Completion Report (`ProtocolC/A4LemmaPool.lean`)

**Module:** `ProtocolC/A4LemmaPool.lean`  
**Toolchain:** Lean 4 `v4.30.0-rc2` (`Init` + `ProtocolC.CalculusConversion` only — **zero Mathlib**)  
**Status:** **PASS — 35/35 theorems kernel-verified**, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` hardcoded paths.

---

## 1. Mission & Scope

Eliminate the external Python attestation for Manuscript Section 1.4 (`a4_cut_ca_pool.json`) by formally verifying inside Lean 4's kernel:

1. The exact **25-group A4 shared lemma pool** (`20` `Cut+CA` + `5` `Macro-Inline`; `22` `ACA_0` + `3` `ACA_0 + Π^1_2-BI`), matched field-for-field (`350/350` group fields + `4/4` A3 constants) against `neon_tracks/track_02_a3_a4/a4_cut_ca_pool.json`.
2. Exact pool totals (`sumCutCA = 6,341,893,444 < 2^33`, and even including all `k * perUseCost` instantiation sites `sumCutCAWithPerUse = 7,949,323,526 < 2^33`) and bounded-multiplicity `Macro-Inline` totals (`sumMacroInline = 2,861,106,267 < 2^32`).
3. **Zero-anomaly crossover verification** across all 20 `Cut+CA` groups (`∀ g ∈ cutCAGroups, g.singleProveCost + g.k * g.perUseCost < g.k * g.unsharedRWSize`), exact formula consistency with `ProtocolC.CalculusConversion.a4PerUseCost`, direct Theorem 1.6 `L_Cut_RW < L_inline` bounds (both conservative `c_sub = 1` and actual `c_sub = g.paramSubFactor`), universal crossover for every `k ≥ 2`, aggregate savings, and a negative mutation check showing `k = 1` fails crossover on every group.
4. Exact **Section 1.3 (`A3`)** unconditional primitive-recursive interpretation rollup (`217,076,481,196,773,999,676 < 2^70`, plus exact `R2` 439-instruction and `R3` `U_CA + 247` root-cut subtotals).
5. Direct **Theorem 8.3 global rollup bridge** plugging `sumCutCA` (and `sumCutCAWithPerUse`) directly into `N_paper < 2^156`, `2^186 * (N_paper + 1)^5 < 2^967 < tower 5`, and `iterExp 20 (2^186 * (N_paper + 1)^5) ≤ tower 27 < tower 1000`.

---

## 2. Artifact Manifest & Build Metrics

| File (repo-relative under `protocol_c_lean/`) | Bytes | Lines | SHA-256 |
|---|---:|---:|---|
| `ProtocolC/A4LemmaPool.lean` | 25,911 | 417 | `971c54a2490292a0c2bbba3fe2831ffae2ffcebeb012aa1e29315f8d25dc903f` |
| `.lake/build/lib/lean/ProtocolC/A4LemmaPool.olean` | 943,688 | — | `fcf1b1d25ec9954f8dfd575f8e0f285dc96a65d7b928a46ba8d9b78c1403f115` |
| Reference input: `neon_tracks/track_02_a3_a4/a4_cut_ca_pool.json` | 129,186 | 1,169 | `eab93651ba419c389d74b8267f903fb7f2091993cef18c3476c144ab666550ca` |

**Cold Compile Measurement (`lean -R . -o .lake/build/lib/lean/ProtocolC/A4LemmaPool.olean ProtocolC/A4LemmaPool.lean`):**
- Exit code: `0`
- Warnings / errors: `0` (`stdout = 0 B`, `stderr = 0 B`)
- Wall-clock time: `1,691 ms` (`1.69 s`)
- Peak working set (RAM): `321.25 MB` (`< 400 MB` budget)

**Source Hygiene & JSON Cross-Check Audit:**
- `sorry`: `0` | `admit`: `0` | `native_decide`: `0` | `axiom`: `0` | `unsafe`: `0` | `Mathlib`: `0` | hardcoded paths: `0`
- Field-by-field JSON match: `25/25` groups × `14` fields (`350/350`) + `4/4` A3 constants = **`0` mismatches**.

---

## 3. Verified Theorem Inventory & `#print axioms` Audit

All **35 public theorems** in `ProtocolC.A4LemmaPool` were checked via `#print axioms` (`AXIOMS_EXIT=0`). Every theorem depends strictly on a subset of `{propext, Classical.choice, Quot.sound}` (with **25/35 depending on zero axioms**):

| # | Theorem | Key Statement Verified | Axioms |
|---:|---|---|---|
| 1 | `a4_total_groups_eq_25` | `allGroups.length = 25` | none |
| 2 | `a4_cut_ca_count_eq_20` | `cutCAGroups.length = 20` | none |
| 3 | `a4_macro_inline_count_eq_5` | `macroInlineGroups.length = 5` | none |
| 4 | `a4_strategy_partition` | `cutCAGroups.length + macroInlineGroups.length = allGroups.length` | none |
| 5 | `a4_aca0_count_eq_22` | `aca0Groups.length = 22` | none |
| 6 | `a4_bi_count_eq_3` | `biGroups.length = 3` | none |
| 7 | `a4_theory_partition` | `aca0Groups.length + biGroups.length = allGroups.length` | none |
| 8 | `a4_bi_group_ids` | `biGroups.map (·.id) = ["A4-C1", "A4-C4", "A4-C5"]` | none |
| 9 | `a4_macro_inline_group_ids` | `macroInlineGroups.map (·.id) = ["A4-04", "A4-05", "A4-08", "A4-09", "A4-C5"]` | none |
| 10 | `a4_pool_ids_exact` | Exact 25-element ordered ID list matches `a4_cut_ca_pool.json` | none |
| 11 | `a4_cut_ca_total_exact` | `sumCutCA = 6341893444` | none |
| 12 | `a4_cut_ca_lt_pow33` | `sumCutCA < 2 ^ 33` | none |
| 13 | `a4_cut_ca_with_per_use_exact` | `sumCutCAWithPerUse = 7949323526` | none |
| 14 | `a4_cut_ca_with_per_use_lt_pow33` | `sumCutCAWithPerUse < 2 ^ 33` | none |
| 15 | `a4_macro_inline_single_prove_zero` | `∀ g ∈ macroInlineGroups, singleProveCost = 0 ∧ contextCarryPerNode = 0 ∧ perUseCost = unsharedRWSize` | none |
| 16 | `a4_macro_inline_bounded_total` | `sumMacroInline = 2861106267 ∧ sumMacroInline < 2 ^ 32` | none |
| 17 | `a4_pool_plus_macro_lt_pow34` | `sumCutCA + sumMacroInline = 9202999711 ∧ sumCutCA + sumMacroInline < 2 ^ 34` | none |
| 18 | `a4_cut_ca_per_use_matches_thm16` | `∀ g ∈ cutCAGroups, g.perUseCost = a4PerUseCost g.statementLen g.paramSubFactor g.caInstLen` | none |
| 19 | `a4_cut_ca_structural_invariants` | `∀ g ∈ cutCAGroups, singleProveCost = unsharedRWSize ∧ contextCarryPerNode = statementLen ∧ 2 ≤ k ∧ 2 ≤ paramSubFactor` | none |
| 20 | `a4_cut_ca_two_per_use_lt_unshared` | `∀ g ∈ cutCAGroups, 2 * g.perUseCost < g.unsharedRWSize` | none |
| 21 | `crossover_of_two_per_use_lt` | `sp = unsh → 2 * pu < unsh → 2 ≤ k → sp + k * pu < k * unsh` | `propext, Quot.sound` |
| 22 | `a4_cut_ca_strict_margin_all_k_ge_2` | `∀ g ∈ cutCAGroups, ∀ k ≥ 2, g.singleProveCost + k * g.perUseCost < k * g.unsharedRWSize` | `propext, Quot.sound` |
| 23 | `a4_all_20_groups_pass_crossover` | `∀ g ∈ cutCAGroups, g.singleProveCost + g.k * g.perUseCost < g.k * g.unsharedRWSize` | none |
| 24 | `a4_all_20_groups_pass_L_Cut_RW_zero_ctx` | `∀ g ∈ cutCAGroups, L_Cut_RW g.singleProveCost 0 g.statementLen g.k g.paramSubFactor g.caInstLen < L_inline g.unsharedRWSize 0 0 g.k 1` | `propext` |
| 25 | `a4_all_20_groups_pass_L_Cut_RW_actual_csub` | `∀ g ∈ cutCAGroups, L_Cut_RW ... < L_inline g.unsharedRWSize 0 0 g.k g.paramSubFactor` | `propext, Quot.sound` |
| 26 | `a4_aggregate_cut_ca_savings` | `sumCutCAInlineBaseline = 22155648562 ∧ sumCutCAInlineWithCsub = 83535188132 ∧ sumCutCAWithPerUse < both` | none |
| 27 | `a4_mut_single_use_fails_crossover` | `∀ g ∈ cutCAGroups, ¬ (g.singleProveCost + 1 * g.perUseCost < 1 * g.unsharedRWSize)` | `propext, Quot.sound` |
| 28 | `a3_r2_r3_breakdowns_exact` | Exact 439-instruction R2 cap rollup (`287,230,697`) and R3 subtotal (`1,071,081,199`) | none |
| 29 | `a3_pr_uncond_total_exact` | `a3R4TaitToRW = 217076481194795083520 ∧ a3TotalUnconditionalRW = 217076481196773999676` | none |
| 30 | `a3_pr_uncond_lt_pow70` | `a3TotalUnconditionalRW < 2 ^ 70` | none |
| 31 | `a4_in_theorem_8_3_paper_ordered_rollup` | `paperOrderedRollupWithA4 < 2 ^ 156` | `propext, Quot.sound` |
| 32 | `a4_full_in_theorem_8_3_paper_ordered_rollup` | `paperOrderedRollupWithA4Full < 2 ^ 156` | `propext, Quot.sound` |
| 33 | `a4_theorem_8_3_base_lt_tower5` | `2 ^ 186 * (paperOrderedRollupWithA4 + 1) ^ 5 < 2 ^ 967 ∧ 2 ^ 967 < tower 5` | `propext, Classical.choice, Quot.sound` |
| 34 | `a4_theorem_8_3_subtotal_corollary` | `iterExp 20 (2 ^ 186 * (paperOrderedRollupWithA4 + 1) ^ 5) ≤ tower 27 ∧ tower 27 < tower 1000` | `propext, Classical.choice, Quot.sound` |
| 35 | `a4_full_theorem_8_3_subtotal_corollary` | Same Theorem 8.3 subtotal corollary with `paperOrderedRollupWithA4Full` | `propext, Classical.choice, Quot.sound` |

---

## 4. Standalone Replay Commands

From the `protocol_c_lean/` directory (assuming `ProtocolC/CalculusConversion.olean` is built under `.lake/build/lib/lean/`):

```powershell
$env:LEAN_PATH = ".lake\build\lib\lean"
lean -R . -o .lake\build\lib\lean\ProtocolC\A4LemmaPool.olean ProtocolC\A4LemmaPool.lean
```

Axiom audit replay:

```powershell
$env:LEAN_PATH = ".lake\build\lib\lean"
@'
import ProtocolC.A4LemmaPool
open ProtocolC.A4LemmaPool
#print axioms a4_cut_ca_total_exact
#print axioms a4_cut_ca_lt_pow33
#print axioms a4_all_20_groups_pass_crossover
#print axioms a4_in_theorem_8_3_paper_ordered_rollup
#print axioms a4_theorem_8_3_subtotal_corollary
'@ | lean -R . --stdin
```
