# Protocol C (`CP-R2-HISTORY-GUARDS-RW`): Kernel-Compiled Real R2 Phase 21–22 History & Guard Proof Cores Report

## 1. Executive Summary

This deliverable live-compiles **all three target complementary real R2 Phase 21–22 pure-PA zero-shadowing proof cores** (`V1b`, `U1b`, and `U1c` — **`1,915` native deduction lines total**, zero overlap with `ProtocolC.CompiledR2CoreShardsRW` which covers `U1f`, `V1a`, `W1a`, `U1e`) strictly inside **Lean `4.30.0-rc2`'s kernel** into **literal `checkDomain`-certified `TargetCalculus.RWProof` derivations strictly below `tower 5 < tower 1000`**, using **pure `Init` + `ProtocolC.*` ONLY** (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).

| Metric | Verified Result |
| :--- | :--- |
| Lean module | `ProtocolC/CompiledR2HistoryAndGuardsRW.lean` (`5,616` lines, `341,397` bytes) |
| Deterministic exporter | `export_r2_history_and_guards_to_lean.py` (repo-portable, `python -B`, `PYTHONDONTWRITEBYTECODE=1`, zero hardcoded local paths) |
| Standalone build command | `LEAN_PATH=.lake/build/lib/lean lean --root=. -j 1 -o .lake/build/lib/lean/ProtocolC/CompiledR2HistoryAndGuardsRW.olean ProtocolC/CompiledR2HistoryAndGuardsRW.lean` |
| Lean exit code | **`0`** (`0` errors, `0` warnings) |
| Combined compile time (all 3 shards: `1,915` native lines) | **`178.852 s`** (individual standalone timings: `V1b` `43.65 s`, `U1c` `57.78 s`, `U1b` `94.45 s`) |
| Peak RSS | **`2,311.5 MB`** combined across all 3 shards (`1,309.2 MB` `V1b` alone, `1,668.8 MB` `U1c` alone, `1,987.1 MB` `U1b` alone — driven by Lean 4's `MetaM` + C++ kernel `whnf` caches on 544–760 line derivations containing `549`-deep `.succ` numerals and `850K`-char formulas; optional `--chunk-size` checkpointing also implemented and verified at `EXIT=0`) |
| Output `.olean` size | **`14,118,168` bytes** |
| Imports | `ProtocolC.{TargetCalculus, VerifiedReplay, NatDedToRWCompiler, ReceiptComposition, CheckDedNoShadowBridge, CertifiedShardCompilation}` (pure `Init`, **0 Mathlib**) |
| Kernel axiom footprint | Strictly `⊆ {propext, Classical.choice, Quot.sound}` across all **`36 / 36`** audited exports (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms) |

---

## 2. Kernel-Compiled R2 Phase 21–22 History & Guard Shards (`V1b`, `U1b`, `U1c`)

Each shard was extracted directly from the R2 Phase 21–22 builders (`prove_b6_phase21_all_heads_noshadow_and_rw_ports.py` and `prove_b6_phase22_rw_certified_ports_and_finebox_splice.py`), cross-checked bit-for-bit against the published Phase 21–22 receipt JSON SHA-256 digests and `formula_ascii_len` values before emission, and then **replayed, shadow-checked, DP-analyzed, and compiled to literal `TargetCalculus.RWProof`s strictly inside Lean's kernel**.

| Key | R2 Phase 21–22 Zero-Shadowing Core | Native Lines | Receipt SHA-256 (`encode(concl)`) | Kernel `asciiLen` (`rfl`) | Kernel `LineStats` (`nodes, ctxW, maxW, noShadow`) (`rfl`) | Exponents `(s, w)` | Literal Proved `rwLen` Upper Bound (`nodes * localStepCap maxWidth`) | Strict Power Bound (kernel) | `< tower 5 < tower 1000` |
| :--- | :--- | :---: | :--- | :---: | :--- | :---: | :--- | :---: | :---: |
| `v1b` | `V1b_noshadow_rank30_discrepancy_5cols_guards` (all 50 numeral inequalities `{30, 443, 492, 504, 549} ∩ d10 = ∅`) | `611` | `4717252323f4a4a96018facd491162e5e0d607ef9b382f0d4a3c5141657b8804` | `27,044` | `⟨729, 6414555, 6414555, true⟩` | `(10, 23)` | `40,443,828,711,065,077,767,423,157,265,006,592` | `< 2^115` | Verified |
| `u1b` | `U1b_noshadow_rslot_sbody_step_part_rlen` (clean zero-shadowing history helper) | `544` | `3d174236a5acb6e9a70e44e1506b5d8b07f22cf07b20b924716be6d570a0d377` | `849,959` | `⟨2929, 17301256, 17301256, true⟩` | `(12, 25)` | `8,599,695,001,564,389,233,671,501,124,512,776,192` | `< 2^123` | Verified |
| `u1c` | `U1c_noshadow_install_11_banks_onto_V_ext_12eq` (installs 11 banks onto `V_ext` with outer `V92`/`v(95)`) | `760` | `3df2bce98c5313a7be4a62522b656ad4f51b57a68001b1e93729218e85fe4ba4` | `362,496` | `⟨824, 2581435, 2581435, true⟩` | `(10, 22)` | `1,199,067,017,913,386,205,670,031,717,302,272` | `< 2^110` | Verified |

### Kernel Verification Engineering (`analyzeDedFast` + Single-Pass Soundness Bridges)

To keep all `1,915` native lines fast and completely faithful to the upstream `CertifiedShardCompilation` and `CheckDedNoShadowBridge` contracts without altering either upstream module:
1. **Zero-allocation `analyzeDedFast` equivalence (`analyzeDedFast_eq`)**: proves `analyzeDedFast dag = CertifiedShardCompilation.analyzeDed dag` universally by computing `vrTermLen`, `vrAsciiLen`, `vrNnfLen`, `vrNnfLenSubst`, and `CheckDedNoShadowBridge.vrFormNoShadow` directly on `VerifiedReplay.Formula` — eliminating per-line `vrFormToTC` / `nnf` / `substNNF` intermediate AST allocations during kernel `rfl` reduction.
2. **Single-pass `analyzeDed` → `checkDed` & `dagArithInd` bridges (`analyzeDed_implies_checkDed`, `analyzeDed_implies_dagArithInd`)**: derives both `VerifiedReplay.checkDed dag = some target` and `dagArithInd dag = true` directly from `analyzeDed dag = some (target, stats)`, eliminating redundant kernel `checkStep` traversals per shard.
3. **Pure-constructor 16-step `.succ` DAG sharing**: interning `.succ` chains every 16 constructors avoids cascading `private def` bloat for numerals up to `549` while keeping every term in pure `.succ` constructor head form (zero `Nat.rec` unfolding).

### Per-Shard Kernel Exports (`k ∈ {v1b, u1b, u1c}`, `12` exports per shard = `36` total)

1. `<k>_analyzeDed : analyzeDed <k>_dag = some (<k>_target, <k>_stats)`
2. `<k>_checkDed : VerifiedReplay.checkDed <k>_dag = some <k>_target`
3. `<k>_dagArithInd : dagArithInd <k>_dag = true`
4. `<k>_target_closed : <k>_target.isClosed = true` (`rfl`)
5. `<k>_target_asciiLen : asciiLen (vrFormToTC <k>_target) = <exact receipt asciiLen>`
6. `<k>_noShadow_check : checkLinesNoShadow <k>_dag = true` (`rfl`)
7. `<k>_noShadowDed : HoldsNoShadowDed (checkDed_to_NatDed_public <k>_dag <k>_target <k>_checkDed <k>_dagArithInd)`
8. `<k>_rwProof_via_noShadowBridge : { p : RWProof [nnf (vrFormToTC <k>_target) .pos] // checkDomain p ∧ ... }` (via `CheckDedNoShadowBridge.compileCheckDed_certified_of_noShadow`)
9. `<k>_certified_rwProof_below_tower_1000 : { p : RWProof [nnf (vrFormToTC <k>_target) .pos] // checkDomain p ∧ rwLen p ≤ cap ∧ rwLen p ≤ tower 5 ∧ rwLen p ≤ tower 1000 }` (via `CertifiedShardCompilation.compileAnalyzedDed_certified_below_tower_1000`)
10. `<k>_rwLen_lt_pow2 : rwLen <k>_certified_rwProof_below_tower_1000.1 < 2 ^ <cap_exp>`
11. `<k>_rwLen_lt_tower_1000 : rwLen <k>_certified_rwProof_below_tower_1000.1 < ReceiptComposition.tower 1000`
12. `<k>_sound : ∀ env : Env, holds env (vrFormToTC <k>_target)`

---

## 3. Verbatim `#print axioms` Audit (`36 / 36` Exports)

All `36` exported theorems and certified proof constructors pass with `EXIT=0`, `0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`, and `0` `Lean.trustCompiler`:

```text
'ProtocolC.CompiledR2HistoryAndGuardsRW.v1b_checkDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.v1b_dagArithInd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.v1b_target_closed' does not depend on any axioms
'ProtocolC.CompiledR2HistoryAndGuardsRW.v1b_target_asciiLen' depends on axioms: [propext]
'ProtocolC.CompiledR2HistoryAndGuardsRW.v1b_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2HistoryAndGuardsRW.v1b_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.v1b_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.v1b_analyzeDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.v1b_certified_rwProof_below_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.v1b_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.v1b_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.v1b_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1b_checkDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1b_dagArithInd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1b_target_closed' does not depend on any axioms
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1b_target_asciiLen' depends on axioms: [propext]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1b_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1b_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1b_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1b_analyzeDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1b_certified_rwProof_below_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1b_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1b_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1b_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1c_checkDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1c_dagArithInd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1c_target_closed' does not depend on any axioms
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1c_target_asciiLen' depends on axioms: [propext]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1c_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1c_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1c_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1c_analyzeDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1c_certified_rwProof_below_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1c_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1c_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2HistoryAndGuardsRW.u1c_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
