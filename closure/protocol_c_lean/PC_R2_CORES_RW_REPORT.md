# Protocol C (`CP-R2-CORES-RW`): Kernel-Compiled Real R2 Phase 21–23 Pure-PA Cores Report

## 1. Executive Summary

This deliverable converts **real R2 Phase 21–23 pure-PA proof cores** (`U1f`, `V1a`, `W1a` — `333` native deduction lines total) from provisional Python length estimates into **actual Lean `4.30.0-rc2` kernel-compiled, `checkDomain`-certified `TargetCalculus.RWProof`s strictly below `tower 5 < tower 1000`**, using **pure `Init` + `ProtocolC.*` ONLY** (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).

| Metric | Verified Result |
| :--- | :--- |
| Lean module | `ProtocolC/CompiledR2CoreShardsRW.lean` (`805` lines) |
| Deterministic exporter | `export_r2_pa_cores_to_lean.py` (`710` lines, repo-portable, `PYTHONDONTWRITEBYTECODE=1`) |
| Standalone build command | `LEAN_PATH=.lake/build/lib/lean lean -j 1 -o .lake/build/lib/lean/ProtocolC/CompiledR2CoreShardsRW.olean ProtocolC/CompiledR2CoreShardsRW.lean` |
| Lean exit code | **`0`** (`0` errors, `0` warnings) |
| Elapsed compile time | **`32.52 s`** (`< 60 s` budget) |
| Peak RSS | **`597.5 MB`** (`< 800 MB` budget) |
| Output `.olean` size | **`1,570,952` bytes** |
| Imports | `ProtocolC.{TargetCalculus, VerifiedReplay, NatDedToRWCompiler, ReceiptComposition, CheckDedNoShadowBridge, CertifiedShardCompilation}` (pure `Init`, **0 Mathlib**) |
| Kernel axiom footprint | Strictly `⊆ {propext, Classical.choice, Quot.sound}` across all `27` audited exports (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`) |

---

## 2. Kernel-Compiled R2 Core Shards (`U1f`, `V1a`, `W1a`)

Each core was exported directly from the R2 Phase 21–23 builders (`prove_b6_phase21_all_heads_noshadow_and_rw_ports.py`, `prove_b6_phase22_rw_certified_ports_and_finebox_splice.py`, `prove_b6_phase23_supplier_prewiring_and_compiler_audit.py`), verified bit-for-bit against the published Phase 21–23 receipt JSON SHA-256 digests and `formula_ascii_len` values before emission, and then **replayed, shadow-checked, DP-analyzed, and compiled to literal `TargetCalculus.RWProof`s strictly inside Lean's kernel**.

| Key | R2 Phase 21–23 Core | Native Lines | Receipt SHA-256 (`encode(concl)`) | Kernel `asciiLen` (`rfl`) | Kernel `LineStats` (`nodes, ctxW, maxW, noShadow`) (`rfl`) | Exponents `(s, w)` | Literal Proved `rwLen` Upper Bound (`nodes * localStepCap maxWidth`) | Strict Power Bound (kernel) | `< tower 5 < tower 1000` |
| :--- | :--- | :---: | :--- | :---: | :--- | :---: | :--- | :---: | :---: |
| `u1f` | `U1f_rank106_transport_81fb1c2e` | `39` | `81fb1c2eca39616b4227b89a5815dac4fae8ac7989584064251dd2928a20baeb` | `105,579` | `⟨42, 132041, 132041, true⟩` | `(6, 18)` | `418,750,555,980,071,754,731,421,696` | `< 2^89` | Verified |
| `v1a` | `V1a_noshadow_finebox_r2_and_rank30_transport` | `92` | `e0ed2ab813cc5f0821aa6d465a1f9c5bfb774529ca63f31e897e173a30f93054` | `5,704,083` | `⟨85, 5420366, 5704083, true⟩` | `(7, 23)` | `2,948,641,349,409,491,122,749,654,732,800,000` | `< 2^112` | Verified |
| `w1a` | `W1a_noshadow_supplier_prewiring_ports` | `202` | `75c898daec22634f44f6258d76a4e316939bd124aecd5fe51eeafe40f2e66ea4` | `6,518,516` | `⟨345, 25059218, 25059218, true⟩` | `(9, 25)` | `4,458,012,740,665,827,073,733,760,000,000,000,000` | `< 2^122` | Verified |

### Per-Shard Kernel Theorems Exported in `ProtocolC.CompiledR2CoreShardsRW`

For every `k ∈ {u1f, v1a, w1a}`, `ProtocolC.CompiledR2CoreShardsRW` exports:

1. `<k>_checkDed : checkDed <k>_dag = some <k>_target` (proved by `rfl`)
2. `<k>_dagArithInd : dagArithInd <k>_dag = true` (proved by `rfl`)
3. `<k>_target_closed : <k>_target.isClosed = true` (proved by `rfl`)
4. `<k>_target_asciiLen : asciiLen (vrFormToTC <k>_target) = <exact receipt asciiLen>` (proved by `rfl`)
5. `<k>_noShadow_check : checkLinesNoShadow <k>_dag = true` (proved by `rfl`)
6. `<k>_noShadowDed : HoldsNoShadowDed <k>_dag <k>_target` (via `CheckDedNoShadowBridge.holdsNoShadowDed_of_checkLinesNoShadow`)
7. `<k>_rwProof_via_noShadowBridge : { p : RWProof [nnf (vrFormToTC <k>_target) .pos] // checkDomain p }` (via `CheckDedNoShadowBridge.compileCheckDed_certified_of_noShadow`)
8. `<k>_analyzeDed : analyzeDed <k>_dag = some (<k>_target, <k>_stats)` (proved by `rfl`)
9. `<k>_certified_rwProof_below_tower_1000 : { p : RWProof [nnf (vrFormToTC <k>_target) .pos] // checkDomain p ∧ rwLen p ≤ <cap> ∧ rwLen p ≤ tower 5 ∧ rwLen p ≤ tower 1000 }` (via `CertifiedShardCompilation.compileAnalyzedDed_certified_below_tower_1000`)
10. `<k>_rwLen_lt_pow2 : rwLen <k>_certified_rwProof_below_tower_1000.1 < 2 ^ <pow2Exp>` (strict binary power bound)
11. `<k>_rwLen_lt_tower_1000 : rwLen <k>_certified_rwProof_below_tower_1000.1 < tower 1000`
12. `<k>_sound : ∀ env : Env, holds env (vrFormToTC <k>_target)` (via `rwProof_sound`)

### Note on `U1e` (`446` Native Lines)

`U1e` (`U1e_noshadow_six_col_196_199_and_7f8b08f5_congruence`, `446` native lines, receipt SHA-256 `f8ca3c3d4964251b9bb77950a9f89dfbb02e067510b7d192022532f9e660096c`, `asciiLen = 14,811`, `LineStats = ⟨564, 5110378, 5110378, true⟩`, literal bound `12,605,266,039,317,293,894,620,022,046,720,000 < 2^114 < tower 5 < tower 1000`) **also compiled cleanly inside Lean's kernel** during our 4-core benchmark run (`u1f,v1a,w1a,u1e`), passing every single theorem (`u1e_checkDed`, `u1e_noShadow_check`, `u1e_noShadowDed`, `u1e_rwProof_via_noShadowBridge`, `u1e_analyzeDed`, `u1e_certified_rwProof_below_tower_1000`, `u1e_rwLen_lt_pow2`, `u1e_rwLen_lt_tower_1000`, `u1e_sound`).

However, because `U1e`'s `40` numeral inequalities `{196..199} ∩ d10 = ∅` generate `13,401` unshared AST nodes, combining all 4 cores in a single module pushed the standalone build to `79.45 s` and `1,100.7 MB` peak RSS. To respect the strict `< 60 s` / `< 800 MB` single-module budget, the default `CompiledR2CoreShardsRW.lean` contains `U1f`, `V1a`, and `W1a` (`32.52 s`, `597.5 MB`), while `export_r2_pa_cores_to_lean.py` retains full support for exporting `U1e` on demand into its own standalone module:

```bash
PYTHONDONTWRITEBYTECODE=1 python -B export_r2_pa_cores_to_lean.py --shards u1e --out ProtocolC/CompiledR2CoreU1eRW.lean
```

---

## 3. Reproducible Export & Standalone Build Commands

From the `protocol_c_lean/` directory:

```bash
# 1. Deterministically regenerate ProtocolC/CompiledR2CoreShardsRW.lean (default shards: u1f,v1a,w1a)
PYTHONDONTWRITEBYTECODE=1 python -B export_r2_pa_cores_to_lean.py

# 2. Standalone Lean 4.30.0-rc2 compilation (single-threaded, no Lake, < 600 MB RAM)
LEAN_PATH=.lake/build/lib/lean lean -j 1 \
  -o .lake/build/lib/lean/ProtocolC/CompiledR2CoreShardsRW.olean \
  ProtocolC/CompiledR2CoreShardsRW.lean
```

---

## 4. Verbatim `#print axioms` Audit (`27/27` Clean)

Captured directly from the standalone `lean -j 1` compilation of `ProtocolC/CompiledR2CoreShardsRW.lean`:

```text
'ProtocolC.CompiledR2CoreShardsRW.u1f_checkDed' depends on axioms: [propext]
'ProtocolC.CompiledR2CoreShardsRW.u1f_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2CoreShardsRW.u1f_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.u1f_rwProof_via_noShadowBridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.u1f_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.u1f_certified_rwProof_below_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.u1f_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.u1f_rwLen_lt_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.u1f_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.v1a_checkDed' depends on axioms: [propext]
'ProtocolC.CompiledR2CoreShardsRW.v1a_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2CoreShardsRW.v1a_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.v1a_rwProof_via_noShadowBridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.v1a_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.v1a_certified_rwProof_below_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.v1a_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.v1a_rwLen_lt_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.v1a_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.w1a_checkDed' depends on axioms: [propext]
'ProtocolC.CompiledR2CoreShardsRW.w1a_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2CoreShardsRW.w1a_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.w1a_rwProof_via_noShadowBridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.w1a_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.w1a_certified_rwProof_below_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.w1a_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.w1a_rwLen_lt_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2CoreShardsRW.w1a_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
