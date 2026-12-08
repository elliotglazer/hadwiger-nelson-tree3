# Protocol C (`CP-R2-POWER-TO-K2-BRIDGE-RW`): Kernel-Certified `power -> K2` Target-Calculus Bridge & `63,358`-Row Audit Report

## 1. Executive Summary

This deliverable directly attacks **R2 Bottleneck B** — upgrading `bc11c4cf`'s closed native `N2` deduction (`eff5a00aa4f5ea52409520dff09f3bc66bc96f010c827cf96d8997f836f9a43f`, `77,221` reachable steps, `0` open hypotheses, `0` BI leaves, `0` binder shadows) and its remaining `63,358`-row `power -> K2` modular ticket (`tree3-gram-k2-power-native.json.gz`) into a **pure-`Init` kernel-certified Protocol C `TargetCalculus.RWProof` / `CertRW` compiler bridge** with explicit closed-form `rwLen` bounds `< 2^161` (`K2` spliced), `< 2^164` (modular Phase 16 portfolio), `< 2^174` (single-wire `N2`), and `< tower 5 < tower 1000`.

| Metric | Verified Result |
| :--- | :--- |
| Lean module | `ProtocolC/CompiledR2PowerToK2BridgeRW.lean` (`2,685` lines, `163,261` bytes, UTF-8 without BOM) |
| Compiled artifact | `.lake/build/lib/lean/ProtocolC/CompiledR2PowerToK2BridgeRW.olean` (`3,678,968` bytes) |
| Standalone build command | `LEAN_PATH=.lake/build/lib/lean lean -j 1 -R . -D Elab.async=false -o .lake/build/lib/lean/ProtocolC/CompiledR2PowerToK2BridgeRW.olean ProtocolC/CompiledR2PowerToK2BridgeRW.lean` |
| Lean exit code | **`0`** (`0` errors, `0` warnings) |
| Compile time / Peak RSS | **`13.72 s`** / **`447.1 MB`** (strictly `< 800 MB`) |
| Imports | `ProtocolC.{TargetCalculus, VerifiedReplay, NatDedToRWCompiler, ReceiptComposition, CheckDedNoShadowBridge, CertifiedShardCompilation}` (pure `Init`, **0 Mathlib**) |
| Kernel axiom footprint | Strictly `⊆ {propext, Classical.choice, Quot.sound}` across all **`60 / 60`** audited exports (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms) |
| Hygiene checks | `0` `sorry`, `0` `native_decide`, `0` `#print`/`#check`/`#eval` in `.lean`, `0` BOMs, `0` local path leaks |

---

## 2. Independent Audit of `bc11c4cf` and `bc11c4cf..07b792ca` (`63,358`-Row `power -> K2` Wire)

### 2.1 Pinned Source & Formula Digests (Independently Re-Verified)

Both `tree3_gram_original_native_verify.py` and `tree3_gram_native_price.py` were independently re-executed read-only against `tree3-gram-k2-power-native.json.gz`:

| Artifact / Endpoint | Value / Pinned SHA-256 Digest |
| :--- | :--- |
| `tree3-gram-k2-power-native.json.gz` (compressed, `1,309,805` bytes) | `40dc68b07d209c368394d78f8f68b429d47d3308366cd2b98fdae88afde7bcc5` |
| `tree3-gram-k2-power-native.json` (uncompressed, `8,452,226` bytes) | `c26bb58cb73543ae60ef653d85c8eda95271600e8b6a89e88753d7884c4c2d45` |
| `tree3-gram-n2-complete-native.json.gz` (`bc11c4cf`, `1,633,922` bytes) | `22d4830c0d42343e7be9a214351c4a16bc2de7efcc3fc9c33eee884ac9af9dd2` |
| `tree3-gram-n2-complete-native.json` (uncompressed, `10,525,562` bytes) | `788014a2cc75fc611c233e840e04e7331b9b78d4c82e6fff4d0ce08e099628fb` |
| `power` antecedent (`L1190`, node `f75509`, `308` DAG nodes, `tree_size = 2,427`, `asciiLen = 718,359`, closed) | `d32010cad8fe8effa401c5825b09813630a7258035acd39b0397fb91b7f4568d` |
| `K2` consequent (`L63356`, node `f29934`, `2,452` DAG nodes, `tree_size = 37,640`, `asciiLen = 43,953,122`, closed) | `5e6971a3c0857cea15a4ef18c7d4a778ea9246f5a065274427c71207b7ddf1cf` |
| `power -> K2` head (`L63357 = intro 1190 63356`, node `f153659`, `2,668` DAG nodes, `tree_size = 40,068`, `asciiLen = 44,671,482`, closed) | `71e01af42059368ecbb57a6a6134ab0dd69d3de02ca0c16d0531e8ae1ff75d2c` |
| Later grouped Lean replay archive (`e604ea81`: `tree3-gram-k2-kernel-sources.tar.gz`, `511` modules, `12,216,035` bytes) | `b79635f6a58b9d715f305351cf9f3671a69baaee2c6b77b6cdabf4f2f51cd725` |

### 2.2 Exact DP & Budget Accounting (`bc11c4cf`)

| Deduction | Reachable Rows | Shared AST Nodes | Unshared `dedNodes` | `maxWidth` | Exact Compiler Tariff `nodes * 32768 * (maxWidth + 32)^4` | Strict Power |
| :--- | :---: | :---: | :---: | :---: | :--- | :---: |
| `power -> K2` (`tree3-gram-k2-power-native.json.gz`) | `63,358` | `153,660` | `10,283,278` | `1,597,453,747` | `2,194,293,496,629,744,736,381,874,269,105,044,513,411,141,402,624` | **`< 2^161`** |
| Modular Phase 16 portfolio (all `20` entries in `tree3-gram-original-portfolio-projected-cost.json`) | modular | modular | modular | modular | `15,803,498,293,319,623,619,314,134,877,206,329,617,327,346,282,067` | **`< 2^164`** |
| Single-wire `N2` (`tree3-gram-n2-complete-native.json.gz`, `eff5a00a...`) | `77,221` | `193,179` | `16,844,590` | `13,437,048,963` | `17,993,928,169,910,061,446,118,125,465,497,318,237,522,259,763,200,000` | **`< 2^174`** |

Key structural facts verified across all `63,358` rows of `power -> K2`:
- **`0`** bar-induction (`barNatPi11`) steps; **`32 / 32`** `ind` matrices arithmetic; **`13 / 13`** `comp` matrices arithmetic; **`0`** open hypotheses on `L63357`; **`100%`** zero binder shadowing (`noShadow = true`); max open assumptions on any intermediate line = `28`; `56,596 / 63,358` lines are closed (`0` open assumptions).
- Top-level proof split at `L63357 = intro 1190 63356`:
  - `L63352` (`f33903 = f1609 -> K2`, closed, `13,196`-line cone): Phase 8→9→10→11 receiver chain (`G2 -> H2 -> I3 -> J2 -> K2`).
  - `L63355` (`f1609`, under `[power]`, `50,629`-line cone): `power -> G2` combining all 13 `G2` arms.
  - `L63356 = apply L63352 L63355` (`K2` under `[power]`), closed by `L63357 = intro 1190 63356`.

### 2.3 Exact `33`-Rule Row & AST-Size Breakdown (`63,358` Rows, `11,534,493` Total Unshared Formula Tree Nodes)

| Rule (`DedStep`) | Rows | Share | Total Formula Tree Nodes | Max Formula Tree Nodes | Prior `c447246e`/`e604ea81` Coverage (`RuleRead` / `RuleCosts`) | `CompiledR2PowerToK2BridgeRW` Coverage |
| :--- | :---: | :---: | :---: | :---: | :--- | :--- |
| `specN` | `21,612` | `34.11%` | `2,380,918` | `12,657` | `RuleCosts` only (raw `rfl` `checkStep` + raw `rfl` `cleanForm`) | `checkStep_specN` + `analyzeStep_specN` + **`O(1)` `cleanForm_specN`** |
| `trans` | `18,908` | `29.84%` | `1,518,731` | `541` | `RuleRead` + `RuleCosts` | `checkStep_trans` + `analyzeStep_trans` + **`O(1)` `cleanForm_eq`** |
| `cong` | `13,121` | `20.71%` | `1,042,949` | `541` | `RuleCosts` only (raw `rfl` `checkStep`) | `checkStep_cong` + `analyzeStep_cong` + **`O(1)` `cleanForm_eq`** + `substTerm_of_hasFreeN_false` |
| `sym` | `3,981` | `6.28%` | `368,453` | `539` | `RuleCosts` only (raw `rfl` `checkStep`) | `checkStep_sym` + `analyzeStep_sym` + **`O(1)` `cleanForm_eq`** |
| `hyp` | `1,150` | `1.82%` | `437,071` | `27,007` | None (raw `rfl` both) | `checkStep_hyp` + `analyzeStep_hyp` + memoized `vrNnfNeg` |
| `genN` | `923` | `1.46%` | `1,238,160` | `16,326` | None (raw `rfl` both) | `checkStep_genN` + `analyzeStep_genN` + `cleanForm_allN_of_not_boundN` |
| `apply` | `904` | `1.43%` | `1,345,470` | `76,880` | `RuleRead` + `RuleCosts` (raw `rfl` `cleanForm` on 76.8K nodes!) | `checkStep_apply` + `analyzeStep_apply` + **`O(1)` `cleanForm_imp_cons`** |
| `intro` | `572` | `0.90%` | `1,663,019` | `77,352` | None (raw `rfl` on 77.3K-node formulas!) | `checkStep_intro` + `analyzeStep_intro` + **`O(1)` `cleanForm_intro`** |
| `right` | `373` | `0.59%` | `216,424` | `21,645` | None | `checkStep_right` + `analyzeStep_right` + **`O(1)` `cleanForm_and_right`** |
| `openN` | `368` | `0.58%` | `111,332` | `4,021` | None | `checkStep_openN` + `analyzeStep_openN` + **`O(1)` parent `cleanForm`** |
| `left` | `366` | `0.58%` | `113,201` | `11,698` | None | `checkStep_left` + `analyzeStep_left` + **`O(1)` `cleanForm_and_left`** |
| `witnessN` | `338` | `0.53%` | `75,161` | `1,430` | None | `checkStep_witnessN` + `analyzeStep_witnessN` + `cleanForm_exN_of_not_boundN` |
| `both` | `246` | `0.39%` | `357,880` | `37,640` | None | `checkStep_both` + `analyzeStep_both` + **`O(1)` `cleanForm_both`** |
| `cases` | `89` | `0.14%` | `18,163` | `1,418` | None | `checkStep_cases` + `analyzeStep_cases` + **`O(1)` parent `cleanForm`** |
| `genS` | `69` | `0.11%` | `288,340` | `16,332` | None | `checkStep_genS` + `analyzeStep_genS` + `cleanForm_allS_of_not_boundS` |
| `specS` | `68` | `0.11%` | `208,061` | `12,049` | None | `checkStep_specS` + `analyzeStep_specS` + **`O(1)` `cleanForm_specS`** |
| `explode` | `56` | `0.09%` | `10,638` | `1,283` | None | `checkStep_explode` + `analyzeStep_explode` |
| `openS` | `36` | `0.06%` | `67,296` | `4,021` | None | `checkStep_openS` + `analyzeStep_openS` + **`O(1)` parent `cleanForm`** |
| `subst` | `33` | `0.05%` | `6,936` | `1,093` | None | `checkStep_subst` + `analyzeStep_subst` + **`O(1)` `cleanForm_substN`** |
| `ind` | `32` | `0.05%` | `4,816` | `1,431` | None | `checkStep_ind` + `analyzeStep_ind` (`32/32` arith) |
| `orright` / `orleft` | `28` / `24` | `0.08%` | `9,996` | `1,021` | None | `checkStep_or*` + `analyzeStep_or*` + **`O(1)` `cleanForm_or_intro`** |
| `reflex` / `comp` / `witnessS` / `notintro` / `em` / `6 PA axioms` | `19` / `13` / `13` / `7` / `3` / `6` | `0.10%` | `47,502` | `4,021` | None | **Full `checkStep_*` + `analyzeStep_*` (`33/33` rules = `100%`)** |
| **TOTAL** | **`63,358`** | **`100%`** | **`11,534,493`** | **`77,352`** | `2/33` `RuleRead`, `5/33` `RuleCosts` | **`33/33` `checkStep_*` + `analyzeStep_*`; `96.76%` `O(1)` `cleanForm`** |

### 2.4 Root Cause of the Slow `bc11c4cf..07b792ca` Replay

Commits `c447246e` and `e604ea81` built a 511-module resumable replay archive (`tree3-gram-k2-kernel-sources.tar.gz`) using `Tree3GramRuleRead` (only `apply`, `trans`) and `Tree3GramRuleCosts` (only `trans`, `sym`, `cong`, `specN`, `apply`). The audit above exposes the exact residual kernel bottleneck:
1. **`noShadowingNNF` tree explosion**: `cost_specN` (`21,612` rows) and `cost_app` (`904` rows, up to `76,880` tree nodes) still proved `clean out.formula = true` by raw `rfl`, while `intro` (`572` rows, up to `77,352` tree nodes!), `genN` (`923` rows, `1.24M` nodes), `both` (`246` rows, `357K` nodes), `right`, `left`, `specS`, `genS` had **zero** typed lemmas at all.
2. **Proved elimination in `CompiledR2PowerToK2BridgeRW`**:
   - Pure `O(1)` `cleanForm` propagation (`cleanForm_specN`, `cleanForm_specS`, `cleanForm_substN`, `cleanForm_eq`, `cleanForm_imp_cons`, `cleanForm_intro`, `cleanForm_both`, `cleanForm_and_left/right`, `cleanForm_or_intro`, `cleanForm_not`, `cleanForm_em`, `cleanForm_pa*`) eliminates raw `noShadowingNNF` traversal on **`61,306 / 63,358` rows (`96.76%`)** and **`9,441,705 / 11,534,493` formula tree nodes (`81.86%`)**!
   - Adding `cleanForm_allN_of_not_boundN`, `cleanForm_exN_of_not_boundN`, `cleanForm_allS_of_not_boundS`, and `cleanForm_exS_of_not_boundS` raises `nnf`-free shadow verification to **`62,649 / 63,358` rows (`98.88%`)** and **`11,088,490 / 11,534,493` tree nodes (`96.13%`)**!

---

## 3. Architecture of `ProtocolC.CompiledR2PowerToK2BridgeRW`

1. **Section 1 — Persistent-Prefix `PTree` & Chunked `analyzeDedAux` Composition Engine**:
   - `prefixTree`, `prefixTree_zero`, `prefixTree_set_eq`, `prefixTree_get_eq`, `analyzeDedAux_advance_prefix`, `analyzeDedAux_last_prefix`, `PrefixChunk`, `prefixChunk_singleton`, `prefixChunk_compose`, `analyzeDed_finish_prefix`, `analyzeDed_of_prefix_all`.
2. **Section 2 — `O(1)` Shadow-Freedom Propagation Algebra (`cleanForm`)**:
   - `cleanForm_eq`, `cleanForm_mem`, `cleanForm_not`, `cleanForm_and`, `cleanForm_or`, `cleanForm_imp`, `cleanForm_and_left/right`, `cleanForm_imp_ant/cons`, `cleanForm_intro`, `cleanForm_both`, `cleanForm_or_intro`, `cleanForm_em`, `cleanForm_pa*`, **`noShadowingNNF_substN` / `cleanForm_substN` / `cleanForm_specN`**, **`noShadowingNNF_substS` / `cleanForm_specS`**, and `cleanForm_{all,ex}{N,S}_of_not_bound{N,S}`.
3. **Section 3 — Memoized Width & Substitution Short-Circuit Algebra**:
   - `vrW_*` (`Term`), `vrFW_*` (`Formula`), `vrNnfPos_*` / `vrNnfNeg_*` (for `hyp` context widths), plus `substTerm_of_hasFreeN_false`, `substN_of_hasFreeN_false`, `substS_of_hasFreeS_false`.
4. **Section 4 — Complete `33 / 33`-Rule `O(1)` `checkStep_*` + `analyzeStep_*` Library**:
   - Typed zero-allocation step-check and cost-update theorems for every rule used in `tree3-gram-k2-power-native.json.gz`.
5. **Section 5 — Generic Modular `power -> K2` Certified `CertRW` Compiler & Budget Bridge**:
   - `powerToK2Tariff_eq` (`= 2,194,293,496,629,744,736,381,874,269,105,044,513,411,141,402,624 < 2^161`).
   - `phase16ModularTotal_eq` (`= 15,803,498,293,319,623,619,314,134,877,206,329,617,327,346,282,067 < 2^164`) and `phase16ModularWithRwCutMP_lt_pow164` (even replacing nominal `K2cut` with Protocol C's conservative quadratic `cutMPOverhead` ceiling `32 * (2*718359 + 2*43953122 + 4)^2 < 2^58`, the combined Phase 16 portfolio remains `< 2^164`!).
   - `singleWireN2Tariff_eq` (`= 17,993,928,169,910,061,446,118,125,465,497,318,237,522,259,763,200,000 < 2^174`).
   - **`compilePowerToK2_certified`** & **`compilePowerToK2_from_prefix_certified`**: compiles ANY `analyzeDed`-verified `power -> K2` `DedDAG` (`nodes ≤ 10,283,278`, `maxWidth ≤ 1,597,453,747`, `noShadow = true`) to a literal `{ p : RWProof [nnf (vrFormToTC (.imp powerForm k2Form)) .pos] // checkDomain p ∧ rwLen p ≤ powerToK2Tariff ∧ rwLen p < 2^161 ∧ rwLen p ≤ tower 5 ∧ rwLen p < tower 1000 }`.
   - **`splicePowerToK2_certified`**: splices ANY `checkDomain`-certified `power` supplier (`rwLen ≤ 503,943,080,908,648,414,085,490,238,664,269,029,504`) with `compilePowerToK2_certified` via `CertifiedShardCompilation.rwCutMP` into a literal closed `TargetCalculus.RWProof` of `K2` (`checkDomain`, `rwLen < 2^161 < tower 5 < tower 1000`).
   - **`compileSingleWireN2_certified`**: single-wire `77,221`-row `bc11c4cf` (`eff5a00a...`) compiler theorem (`< 2^174 < tower 5 < tower 1000`).
6. **Section 6 — Live Pure-Kernel Verification on Real `bc11c4cf` Artifacts**:
   - **Exact `power` antecedent (`f75509`, `308` shared AST nodes)**: kernel-proved `k2_power_formula_isClosed = true`, `k2_power_formula_asciiLen : vrFW k2_power_formula = 718359` (via memoized DAG `vrFW_*` proofs — zero tree explosion!), and `k2_power_formula_cleanForm = true`.
   - **Verbatim `43`-line, `18`-rule closed sub-derivation `L24594` (`f71564`: `∀ v1, ∀ v0, v1 < S(v0) → (v1 < v0 ∨ v1 = v0)`)**: extracted directly from `tree3-gram-k2-power-native.json.gz`, kernel-certified (`LineStats = ⟨47, 170, 170, true⟩`, `asciiLen = 154`, `checkDomain`, `rwLen < 2^52 < tower 5 < tower 1000`, standard-model sound).
   - **Live end-to-end `PrefixChunk` + `compilePowerToK2_certified` + `splicePowerToK2_certified` execution**: verified `livePremDag` step-by-step via `PrefixChunk` / `prefixChunk_compose` / `checkStep_*` / `analyzeStep_*` / `cleanForm_*` (zero raw `rfl` on `analyzeDed`), compiled `liveInstDag` via `compilePowerToK2_certified`, and spliced them live via `splicePowerToK2_certified` (`rwCutMP`) into `liveSplicedConcCert`.

---

## 4. Exact Minimal Remaining Step to Close the Full `63,358`-Row Replay

Full `63,358`-row replay (`153,660` shared AST nodes, `63,358` `DedStep`s) exceeds a single `< 800 MB` / `< 30 s` pure-`Init` Lean invocation purely due to AST elaboration volume (`~12.2 MB` compressed Lean sources across `511` grouped modules). To close Bottleneck B in one shot with Astra + Neon:

1. **Upgrade the row emitter (`tree3_gram_fast_k2_read.py` + `tree3_gram_fast_stats.py`)** to import `ProtocolC.CompiledR2PowerToK2BridgeRW` instead of the partial `2`-rule `Tree3GramRuleRead` / `5`-rule `Tree3GramRuleCosts`:
   - Route all `33 / 33` rules through `checkStep_*` and `analyzeStep_*`.
   - Replace every raw `rfl` `cleanForm` proof on `specN` (`21,612`), `apply` (`904`), `intro` (`572`), `both` (`246`), `left`/`right` (`739`), `openN`/`openS` (`404`), `cases` (`89`), `specS` (`68`), `subst` (`33`), `orleft`/`orright` (`52`), `notintro` (`7`), `em` (`3`) with `O(1)` `cleanForm_*` lemmas (`96.76%` of rows, `81.86%` of formula tree nodes).
   - Route `genN` (`923`), `genS` (`69`), `witnessN` (`338`), `witnessS` (`13`) through `cleanForm_{all,ex}{N,S}_of_not_bound{N,S}` (raising `nnf`-free coverage to `98.88%` of rows / `96.13%` of tree nodes).
   - Compose contiguous row batches via `PrefixChunk` + `prefixChunk_compose` + `analyzeDed_finish_prefix` (or keep `analyzeDedAux_advance_prefix`).
2. **One-line handoff into Protocol C `CertRW` (`< 2^161` / `< 2^164` / `< tower 5 < tower 1000`)**:
   Once the chunked replay emits `hK2 : analyzeDed rest0 = some (.imp k2_power_formula k2_target_formula, ⟨10283278, 1597453747, 1597453747, true⟩)`, pass `hK2` directly to:
   - `ProtocolC.CompiledR2PowerToK2BridgeRW.compilePowerToK2_certified` (producing the closed `checkDomain`-certified `RWProof` of `power -> K2` with `rwLen ≤ 2,194,293,496,629,744,736,381,874,269,105,044,513,411,141,402,624 < 2^161`), and
   - `ProtocolC.CompiledR2PowerToK2BridgeRW.splicePowerToK2_certified` (splicing the already-certified `SeedPaidPowerLaws` / bounded-coding `power` witness to discharge `K2` directly into `Tree3GramN2OriginalTwo.portfolio` with total Phase 16 cost `< 2^164 < tower 5 < tower 1000`).

---

## 5. Verbatim `#print axioms` Audit (`60 / 60` Exports via `lean --stdin`)

```text
'ProtocolC.CompiledR2PowerToK2BridgeRW.prefixTree_set_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.prefixTree_get_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.analyzeDedAux_advance_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.analyzeDedAux_last_prefix' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.prefixChunk_compose' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.analyzeDed_of_prefix_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.cleanForm_specN' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.cleanForm_specS' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.cleanForm_substN' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.cleanForm_allN_of_not_boundN' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.cleanForm_allS_of_not_boundS' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.substTerm_of_hasFreeN_false' depends on axioms: [propext]
'ProtocolC.CompiledR2PowerToK2BridgeRW.substN_of_hasFreeN_false' depends on axioms: [propext]
'ProtocolC.CompiledR2PowerToK2BridgeRW.substS_of_hasFreeS_false' depends on axioms: [propext]
'ProtocolC.CompiledR2PowerToK2BridgeRW.checkStep_specN' depends on axioms: [propext]
'ProtocolC.CompiledR2PowerToK2BridgeRW.analyzeStep_specN' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.checkStep_trans' depends on axioms: [propext]
'ProtocolC.CompiledR2PowerToK2BridgeRW.analyzeStep_trans' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.checkStep_cong' depends on axioms: [propext]
'ProtocolC.CompiledR2PowerToK2BridgeRW.analyzeStep_cong' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.checkStep_sym' depends on axioms: [propext]
'ProtocolC.CompiledR2PowerToK2BridgeRW.analyzeStep_sym' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.checkStep_apply' depends on axioms: [propext]
'ProtocolC.CompiledR2PowerToK2BridgeRW.analyzeStep_apply' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.checkStep_intro' depends on axioms: [propext]
'ProtocolC.CompiledR2PowerToK2BridgeRW.analyzeStep_intro' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.checkStep_ind' depends on axioms: [propext]
'ProtocolC.CompiledR2PowerToK2BridgeRW.analyzeStep_ind' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.checkStep_comp' depends on axioms: [propext]
'ProtocolC.CompiledR2PowerToK2BridgeRW.analyzeStep_comp' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.powerToK2Tariff_eq' does not depend on any axioms
'ProtocolC.CompiledR2PowerToK2BridgeRW.powerToK2Tariff_lt_pow161' does not depend on any axioms
'ProtocolC.CompiledR2PowerToK2BridgeRW.singleWireN2Tariff_eq' does not depend on any axioms
'ProtocolC.CompiledR2PowerToK2BridgeRW.singleWireN2Tariff_lt_pow174' does not depend on any axioms
'ProtocolC.CompiledR2PowerToK2BridgeRW.phase16ModularTotal_eq' does not depend on any axioms
'ProtocolC.CompiledR2PowerToK2BridgeRW.phase16ModularTotal_lt_pow164' does not depend on any axioms
'ProtocolC.CompiledR2PowerToK2BridgeRW.phase16ModularWithRwCutMP_lt_pow164' does not depend on any axioms
'ProtocolC.CompiledR2PowerToK2BridgeRW.powerToK2Spliced_lt_pow161' does not depend on any axioms
'ProtocolC.CompiledR2PowerToK2BridgeRW.compilePowerToK2_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.compilePowerToK2_from_prefix_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.splicePowerToK2_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.compileSingleWireN2_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.k2_power_formula_asciiLen' does not depend on any axioms
'ProtocolC.CompiledR2PowerToK2BridgeRW.k2_power_formula_isClosed' does not depend on any axioms
'ProtocolC.CompiledR2PowerToK2BridgeRW.k2_power_formula_cleanForm' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.k2_l24594_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.k2_l24594_checkDed' depends on axioms: [propext]
'ProtocolC.CompiledR2PowerToK2BridgeRW.k2_l24594_dagArithInd' depends on axioms: [propext]
'ProtocolC.CompiledR2PowerToK2BridgeRW.k2_l24594_target_closed' does not depend on any axioms
'ProtocolC.CompiledR2PowerToK2BridgeRW.k2_l24594_target_asciiLen' does not depend on any axioms
'ProtocolC.CompiledR2PowerToK2BridgeRW.k2_l24594_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2PowerToK2BridgeRW.k2_l24594_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.k2_l24594_certified_rwProof_below_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.k2_l24594_rwLen_lt_pow52' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.k2_l24594_rwLen_lt_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.k2_l24594_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.liveInst_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.liveArrowCert' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.livePrem_analyzeDed_via_prefixChunks' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.livePremCert' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.liveSplicedConcCert' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PowerToK2BridgeRW.liveSplicedConc_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
