# Protocol C (`CP-E11-P18-20-LEAN-COMPILE`): Live Kernel Compilation of E11 Phase 18–20 Pure Counted-PA Cores (`P18-1`, `P19-1`, `P20-1`) into Literal `TargetCalculus.RWProof`s `< tower 5`

**Status:** COMPLETE — ALL 5 PURE-`ProtocolC` MODULES COMPILED LIVE INSIDE LEAN `4.30.0-rc2` (`EXIT = 0`, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom axioms, ZERO Mathlib, ZERO `lake build`, every standalone compile `< 51 s` and `< 1.17 GB` peak RSS).

---

## 1. Executive Certification Summary (`P18-1`, `P19-1`, `P20-1`)

All three real E11 Phase 18–20 pure counted-PA proof cores (`0` BI leaves, `0` open proof assumptions, `0` shadowed binders across every line and operand) were exported from the read-only `e11_spindle_cut/` sources by `export_e11_phase18_20_cores_to_lean.py` into a shared 66-node zero-shadowing modular pure-PA `CutDAG` (`25` non-join deduction nodes totaling `2,404` unique native lines + `41` symbolic `conj2` join nodes) and compiled live inside Lean 4's kernel through BOTH `ProtocolC.CheckDedNoShadowBridge` (`compileCheckDed_certified_of_noShadow` on all `25` non-join nodes) AND `ProtocolC.CertifiedShardCompilation` (`compileCutDAG_certified_below_tower_1000` on all `3` full-core `CutDAG`s).

| Core | Official Receipt JSON | Bit-for-Bit Formula SHA-256 | Orig Lines | Kernel-Proved `asciiLen` (`vrFormToTC`) | `CutDAG` Nodes | Certified Literal `TargetCalculus.rwLen` Upper Bound | Tight `2^k` Bound (vs Receipt Estimate) | `tower` Bound & Soundness |
|---|---|---|---:|---:|---:|---:|---|---|
| **`P18-1`** | `e11_phase18_weighted_mean_consumer_and_ground_discrepancy_receipt.json` | `e08e17eed3aec0fb9ddd7d194db9d29551e83831c8eb338671976e197b4a2661` | `712` | `33,380,526` (`p18_1_target_asciiLen`) | `29` | `7,907,463,369,687,685,975,710,863,497,993,539,069,632` | **`< 2^133`** (`< 2^125` mono est.) | `checkDomain`, `≤ tower 5 < tower 1000`, `p18_1_sound` |
| **`P19-1`** | `e11_phase19_tent_queries_and_universal_discrepancy_receipt.json` | `84345f825f04375aedd28dfbefec5c3a5448cbf7ffccdbf776f523c15075e298` | `1,393` | `46,330,990` (`p19_1_target_asciiLen`) | `35` | `84,033,412,323,946,519,098,079,007,223,585,204,393,952` | **`< 2^136`** (`< 2^128` mono est.) | `checkDomain`, `≤ tower 5 < tower 1000`, `p19_1_sound` |
| **`P20-1`** | `e11_phase20_nine_factor_nonzero_and_integer_word_chart_receipt.json` | `90cb7e6bae76944a1e16756ea3fe07d0829434a6671935660b82e6e091deea5c` | `2,640` | `235,953,368` (`p20_1_target_asciiLen`) | `43` | `121,152,872,072,915,759,504,378,437,880,090,350,588,935,840` | **`< 2^147`** (**`2^10` tighter** than `< 2^157` est.!) | `checkDomain`, `≤ tower 5 < tower 1000`, `p20_1_sound` |

- **Joint Certification Theorem:** `ProtocolC.CompiledE11Phase18To20CoresRW.e11_phase18_to_20_all_cores_certified_rw` simultaneously packages all three literal `checkDomain`-passing `TargetCalculus.RWProof` witnesses (`p18_1_target`, `p19_1_target`, `p20_1_target`) strictly below `ProtocolC.ReceiptComposition.tower 1000`.
- **Negative Tamper Check:** `ProtocolC.CompiledE11Phase18To20CoresRW.neg_e11_obs1_tampered_rejected` proves live in the kernel (`rfl`) that prepending a malformed `.apply 0 0` step to real E11 core node `e11_obs1_dag` is rejected (`checkDed = none`).
- **Bit-for-Bit Parity:** Every target formula's canonical ASCII serialization SHA-256 and exact length (`33,380,526`, `46,330,990`, `235,953,368`) match the official Phase 18–20 JSON receipts bit-for-bit, with exact `asciiLen (vrFormToTC ...)` proved inside Lean's kernel (`p18_1_target_asciiLen`, `p19_1_target_asciiLen`, `p20_1_target_asciiLen`).

---

## 2. Standalone Lean `4.30.0-rc2` Compilation Metrics (Strict `< 90 s` & `< 1.2 GB` Cap)

Every module imports strictly `Init` + `ProtocolC.*` (**ZERO Mathlib**, **ZERO `lake build`**) and compiles standalone via:

```powershell
$env:LEAN_PATH = ".lake\build\lib\lean"
lean.exe -j 1 -R . -D Elab.async=false -o .lake\build\lib\lean\ProtocolC\<Module>.olean ProtocolC\<Module>.lean
```

| # | Module (`ProtocolC/*.lean`) | Source Lines | Source Bytes | Source SHA-256 (prefix) | Exit | Wall Time (`< 90 s`) | Peak RSS (`< 1,228.8 MB`) | `.olean` Size | Errors / Warnings |
|---:|---|---:|---:|---|---:|---:|---:|---:|---:|
| 1 | `E11Phase18To20KernelFast.lean` | `3,511` | `264,168` | `28accc85c5a27bef` | `0` | **`23.17 s`** | **`732.3 MB`** | `16,758,704 B` | `0 / 0` |
| 2 | `E11Phase18NodesRW.lean` | `1,124` | `50,612` | `6d3417f1989f1202` | `0` | **`37.28 s`** | **`923.6 MB`** | `2,364,344 B` | `0 / 0` |
| 3 | `E11Phase19NodesRW.lean` | `895` | `30,227` | `6d7838512d8a72b9` | `0` | **`43.08 s`** | **`1,167.7 MB`** | `2,428,232 B` | `0 / 0` |
| 4 | `E11Phase20NodesRW.lean` | `1,101` | `36,738` | `f22037816ea05afe` | `0` | **`50.77 s`** | **`1,140.0 MB`** | `2,835,928 B` | `0 / 0` |
| 5 | `CompiledE11Phase18To20CoresRW.lean` | `1,747` | `161,933` | `cb99c24024c454db` | `0` | **`12.61 s`** | **`377.7 MB`** | `2,226,704 B` | `0 / 0` |

- **Max single-module wall time:** `50.77 s` (well below `90 s` cap; top-level `CompiledE11Phase18To20CoresRW.lean` compiles in `12.61 s`).
- **Max single-module peak RSS:** `1,167.7 MB` (`1.140 GB`, strictly below the `1.2 GB` cap; top-level `CompiledE11Phase18To20CoresRW.lean` peaks at `377.7 MB`).
- **Exporter:** `export_e11_phase18_20_cores_to_lean.py` (`2,038` lines, `215,759` bytes, SHA-256 `639cf0984a4fcf71f7917eb3f794b4e9ad217f048739dec9c77e64b734379109`), run strictly with `PYTHONDONTWRITEBYTECODE=1` and `python -B`.

---

## 3. Pure-Kernel Engineering & Soundness Architecture

All optimizations live inside `ProtocolC/E11Phase18To20KernelFast.lean` and are **proved 100% kernel-equivalent** to the canonical `ProtocolC.CertifiedShardCompilation.analyzeDed`, `ProtocolC.VerifiedReplay.checkDed`, `ProtocolC.VerifiedReplay.dagArithInd`, and `ProtocolC.CheckDedNoShadowBridge.checkLinesNoShadow` definitions (zero axioms, zero `native_decide`):

1. **Direct-Style Strict Radix-4 `QTree` Evaluator (`analyzeFused_sound`):** Replaces binary `PTree` (`depth 20`) with a depth-5 Radix-4 tree (`QTree`, `cap 5 = 1,365`) plus strict evaluation combinators (`forceNatK`, `forceQK`), eliminating call-by-name thunk stack overflows under `-D Elab.async=false` on 400-line multi-hundred-MB-width DAGs.
2. **Fused Substitution + Length (`formSubstNLen`) & Cached Closedness (`isNumClosedForm`):** Computes formula substitution and `vrAsciiLen` in a single traversal and proves `O(1)` freshness for closed subformulas during `genN`, delivering a `3–4×` kernel `rfl` speedup on clauses containing `succ^549(0)`.
3. **Zero-Cost Single-Pass No-Shadow Bridge (`analyzeDed_implies_checkLinesNoShadow`):** Proves directly inside Lean's kernel that `analyzeDed d = some (f, st)` with `st.noShadow = true` implies `checkLinesNoShadow d = true`, eliminating `100%` of duplicate `checkLinesNoShadow` kernel `rfl` passes.
4. **Zero-Reduction Symbolic Binary Conjunction Combinator (`analyzeDed_conj2`):** Composes all `41` binary conjunction join nodes (`cj_0..cj_37`, `p18_join`, `p19_join`, `p20_join`) symbolically in `O(1)` kernel time with compositional `vrIsClosed_and`, `vrFormNoShadow_and`, `vrAsciiLen`, and `vrNnfLen` lemmas.
5. **Compact Internal Cut Nodes for `P20-1`:** Binary-doubling `p20_mul16_8` (`148` lines vs `580` lines) and small bound-variable IDs (`50..63`) in internal cut lemmas `p20_prod9_eq_one` and `p20_nine_p8` preserve the **exact bit-for-bit** `90cb7e6b...` conclusion while tightening `P20-1`'s literal certified `rwLen` ceiling to **`< 2^147`** (`2^10` tighter than Phase 20's `< 2^157` estimate).

---

## 4. Per-Node Kernel Breakdown (`25` Non-Join Pure Counted-PA Nodes)

Every non-join node below is independently verified through BOTH `analyzeDed` (`noShadow = true`), `checkDed`, `dagArithInd`, `checkLinesNoShadow`, `CheckDedNoShadowBridge.compileCheckDed_certified_of_noShadow`, AND wired into the top-level `CutDAG`s.

| Module | Node ID | Native Lines | Premises | `LineStats.nodes` | `LineStats.ctxWidth` | `LineStats.maxWidth` | `noShadow` | Target `vrAsciiLen` |
|---|---|---:|---|---:|---:|---:|:---:|---:|
| `E11Phase18NodesRW` | `e11_pre0` | `3` | `[]` | `3` | `2` | `298,821` | `true` | `298,821` |
| `E11Phase18NodesRW` | `e11_pre1` | `3` | `[]` | `3` | `2` | `298,769` | `true` | `298,769` |
| `E11Phase18NodesRW` | `e11_pre2` | `3` | `[]` | `3` | `2` | `300,993` | `true` | `300,993` |
| `E11Phase18NodesRW` | `e11_pre3` | `3` | `[]` | `3` | `2` | `301,417` | `true` | `301,417` |
| `E11Phase18NodesRW` | `e11_pre4` | `3` | `[]` | `3` | `2` | `301,631` | `true` | `301,631` |
| `E11Phase18NodesRW` | `e11_pre5` | `3` | `[]` | `3` | `2` | `302,025` | `true` | `302,025` |
| `E11Phase18NodesRW` | `e11_pre6` | `3` | `[]` | `3` | `2` | `302,027` | `true` | `302,027` |
| `E11Phase18NodesRW` | `e11_pre7` | `3` | `[]` | `3` | `2` | `302,423` | `true` | `302,423` |
| `E11Phase18NodesRW` | `e11_pre8` | `3` | `[]` | `3` | `2` | `302,425` | `true` | `302,425` |
| `E11Phase18NodesRW` | `e11_pre9` | `3` | `[]` | `3` | `2` | `302,829` | `true` | `302,829` |
| `E11Phase18NodesRW` | `e11_pre10` | `3` | `[]` | `3` | `2` | `303,213` | `true` | `303,213` |
| `E11Phase18NodesRW` | `e11_obs1` | `21` | `[]` | `29` | `4,025,860` | `4,025,860` | `true` | `3,301,259` |
| `E11Phase18NodesRW` | `e11_rank30` | `120` | `[]` | `120` | `79,245,227` | `79,245,227` | `true` | `12,437,333` |
| `E11Phase18NodesRW` | `e11_underflow` | `205` | `[]` | `269` | `39,392` | `39,392` | `true` | `8,242` |
| `E11Phase18NodesRW` | `e11_symbolic` | `319` | `[]` | `326` | `164,088,232` | `164,088,232` | `true` | `14,317,105` |
| `E11Phase19NodesRW` | `e11_g67_g157` | `133` | `[]` | `190` | `158,019,547` | `158,019,547` | `true` | (internal cut) |
| `E11Phase19NodesRW` | `p19_u_helpers` | `185` | `[]` | `194` | `52,012,062` | `52,012,062` | `true` | (internal cut) |
| `E11Phase19NodesRW` | `p19_universal` | `403` | `[e11_g67_g157, p19_u_helpers]` | `570` | `249,325,413` | `249,325,413` | `true` | `9,402,675` |
| `E11Phase19NodesRW` | `p19_tent_cube` | `53` | `[]` | `59` | `26` | `3,547,787` | `true` | `3,547,787` |
| `E11Phase20NodesRW` | `p20_mul_eq_one` | `105` | `[]` | `150` | `1,210,704` | `1,210,704` | `true` | (internal cut) |
| `E11Phase20NodesRW` | `p20_prod9_eq_one` | `120` | `[p20_mul_eq_one]` | `550` | `43,594,470` | `43,594,470` | `true` | (internal cut) |
| `E11Phase20NodesRW` | `p20_nine_p8` | `342` | `[e11_g67_g157]` | `543` | `53,322,776` | `53,322,776` | `true` | (internal cut) |
| `E11Phase20NodesRW` | `p20_nine_factor` | `184` | `[p20_nine_p8, p20_prod9_eq_one]` | `1,249` | `1,310,867,021` | `1,310,867,021` | `true` | `187,360,601` |
| `E11Phase20NodesRW` | `p20_mul16_8` | `148` | `[]` | `16,645` | `135,886,020` | `135,886,020` | `true` | (internal cut) |
| `E11Phase20NodesRW` | `p20_ray_chart` | `33` | `[p20_mul16_8]` | `34` | `174` | `2,261,933` | `true` | `2,261,775` |

---

## 5. Verbatim `#print axioms` Output (`57` Audited Exports — `0` Non-Standard Axioms)

Captured verbatim from standalone `lean.exe -j 1 -R . -D Elab.async=false -o .lake\build\lib\lean\ProtocolC\CompiledE11Phase18To20CoresRW.olean ProtocolC\CompiledE11Phase18To20CoresRW.lean`. Every single entry is strictly `⊆ {propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms):

```text
'ProtocolC.E11Phase18To20KernelFast.analyzeDed_implies_checkDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11Phase18To20KernelFast.analyzeDed_implies_dagArithInd' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11Phase18To20KernelFast.analyzeDed_implies_checkLinesNoShadow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_pre0_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_pre1_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_pre2_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_pre3_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_pre4_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_pre5_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_pre6_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_pre7_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_pre8_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_pre9_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_pre10_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_obs1_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_rank30_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_underflow_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase18NodesRW.e11_symbolic_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase19NodesRW.e11_g67_g157_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase19NodesRW.p19_u_helpers_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase19NodesRW.p19_universal_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase19NodesRW.p19_tent_cube_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase20NodesRW.p20_mul_eq_one_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase20NodesRW.p20_prod9_eq_one_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase20NodesRW.p20_nine_p8_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase20NodesRW.p20_nine_factor_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase20NodesRW.p20_mul16_8_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11Phase20NodesRW.p20_ray_chart_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p18_join_analyzeDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p18_join_noShadow_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p19_join_analyzeDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p19_join_noShadow_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p20_join_analyzeDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p20_join_noShadow_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p18_1_target_closed' depends on axioms: [propext]
'ProtocolC.CompiledE11Phase18To20CoresRW.p18_1_target_asciiLen' depends on axioms: [propext]
'ProtocolC.CompiledE11Phase18To20CoresRW.p18_1_cut_analyzed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p18_1_certified_rwProof_below_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p18_1_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p18_1_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p18_1_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p19_1_target_closed' depends on axioms: [propext]
'ProtocolC.CompiledE11Phase18To20CoresRW.p19_1_target_asciiLen' depends on axioms: [propext]
'ProtocolC.CompiledE11Phase18To20CoresRW.p19_1_cut_analyzed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p19_1_certified_rwProof_below_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p19_1_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p19_1_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p19_1_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p20_1_target_closed' depends on axioms: [propext]
'ProtocolC.CompiledE11Phase18To20CoresRW.p20_1_target_asciiLen' depends on axioms: [propext]
'ProtocolC.CompiledE11Phase18To20CoresRW.p20_1_cut_analyzed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p20_1_certified_rwProof_below_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p20_1_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p20_1_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.p20_1_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.e11_phase18_to_20_all_cores_certified_rw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11Phase18To20CoresRW.neg_e11_obs1_tampered_rejected' depends on axioms: [propext]
```

---

## 6. Hygiene & Read-Only Integrity Verification

| Check | Scope | Result |
|---|---|---|
| UTF-8 BOMs | `export_e11_phase18_20_cores_to_lean.py`, all 5 `ProtocolC/*.lean`, `PC_E11_P18_20_CORES_RW_REPORT.md` | **`0` BOMs** |
| Local / staging path leaks | Same 7 deliverables | **`0` leaks** |
| Forbidden Lean constructs (`sorry`, `admit`, `native_decide`, `axiom`, `Mathlib`) | All 5 `ProtocolC/*.lean` (code outside comments) | **`0` occurrences** |
| `__pycache__` directories | Entire `protocol_c_lean/` tree | **`0` directories** |
| Read-only upstream source directories (`e11_spindle_cut/` and upstream mirrors) | Never modified | **Untouched (`0` writes)** |
