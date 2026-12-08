# Protocol C Critical-Path Report (`CP-E11-EARLIER-CORES-RW`): Live Kernel Compilation of Real E11 Phase 3–5 Pure-PA / ACA₀ Proof Cores into `checkDomain`-Passing `TargetCalculus.RWProof`s `< tower 5 < tower 1000`

## Executive Summary

**`ProtocolC/CompiledE11EarlierCoresRW.lean`** (`1,109` lines; `26` public theorems + `1` private theorem = `27` kernel-verified theorems; `20` public defs including `9` certified `RWProof` witness defs), generated reproducibly by **`export_e11_earlier_cores_to_lean.py`** (`1,015` lines), upgrades **FOUR** real closed earlier E11 Phase 3–5 pure-PA / ACA₀ proof cores (**`P3-4`**, **`P4-5`**, **`P5-1`**, and live kernel α-remediated **`P5-3`** — **`670` total native lines**, zero overlap with `CompiledE11CoreShardsRW.lean` or `RealShardReplay.lean`) into **ACTUAL LITERAL KERNEL-COMPILED `checkDomain`-passing `TargetCalculus.RWProof`s** strictly below `tower 5 < tower 1000` inside Lean 4's kernel (`v4.30.0-rc2`, pure `Init` + `ProtocolC.{VerifiedReplay, ReceiptComposition, CheckDedNoShadowBridge, CertifiedShardCompilation, AlphaRemediatedShardCompilation}` ONLY — **ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms**).

Peak working-set memory stayed strictly below `800 MB` (**`688.3 MB`** peak RSS, `75.72s` wall time, `0` warnings, `0` errors).

---

## Live Kernel-Compiled E11 Phase 3–5 Earlier Cores

Every exported core was cross-checked bit-for-bit against its Phase 3–5 receipt JSON canonical formula SHA-256 (`0` semantic drift), verified in Lean 4's kernel for `checkDed = some concl` and `dagArithInd = true`, and compiled via BOTH `CheckDedNoShadowBridge.compileCheckDed_certified_of_noShadow` AND `CertifiedShardCompilation.compileAnalyzedDed_certified_below_tower_1000` (with live kernel α-remediation and 1-Cut canonical `scopeAlphaNormNNF` transfer via `AlphaRemediatedShardCompilation` for `P5-3`):

| Core | Native Lines | Exact Formula SHA-256 (Receipt-Verified) | Shadowing Status | Unshared `nodes` | Exact `maxWidth` | Certified Literal `rwLen` Upper Bound | Tower Ceiling |
|---|---:|---|---|---:|---:|---:|---|
| **`P5-1`** | `309` | `c0f545309a83ab93eea5a90ed0daa4c85dfed53be3b884d44159bf8d9fbff03d` | Clean (`noShadow = true`) | `688` | `122,743` | `≤ 5,122,454,911,913,239,142,400,000,000` (`< 2^93`) | `≤ tower 5 < tower 1000` |
| **`P3-4`** | `147` | `007c122188e0725ee2d0317196ac404ec1a08af2243b61d36d6fac0e8edd7d52` | Clean (`noShadow = true`) | `211` | `1,879` | `≤ 92,209,387,763,821,805,568` (`< 2^67`) | `≤ tower 5 < tower 1000` |
| **`P4-5`** | `42` | `d7c7d1ed1ddebca5650fd0d40136ca0029b8cfd3d625fcfc1f7792198ef62e7a` | Clean (`noShadow = true`) | `46` | `748` | `≤ 557,938,303,303,680,000` (`< 2^59`) | `≤ tower 5 < tower 1000` |
| **`P5-3`** | `172` | `b9270ad2c6ac4b8a0011b1d3d9f2e7ca13f892f1e69aa6b417e925c90bcd5e2b` | Live α-remediated (`v11` via `gen`) + 1-Cut canonical `scopeAlphaNormNNF` | `207` | `4,596` *(remediated; orig `4,662`)* | Remediated: `≤ 3,111,671,065,689,829,933,056` (`< 2^72`)<br>Canonical 1-Cut: `≤ 3,111,671,066,689,829,933,056` (`< 2^72`) | `≤ tower 5 < tower 1000` |

### Receipt JSON Cross-Check (100% Exact SHA-256 Match)
- **`P3-4`** (`007c122188e0725ee2d0317196ac404ec1a08af2243b61d36d6fac0e8edd7d52`) → matches `e11_spindle_cut/e11_charge_sum_and_translation_cover_receipt.json`
- **`P4-5`** (`d7c7d1ed1ddebca5650fd0d40136ca0029b8cfd3d625fcfc1f7792198ef62e7a`) → matches `e11_spindle_cut/e11_survey_midpoint_exceptional_counter_receipt.json`
- **`P5-1`** (`c0f545309a83ab93eea5a90ed0daa4c85dfed53be3b884d44159bf8d9fbff03d`) → matches `e11_spindle_cut/e11_rounded_survey_3bee8883_cut_receipt.json` and `e11_spindle_cut/e11_image_and_truth_table_cut_receipt.json`
- **`P5-3`** (`b9270ad2c6ac4b8a0011b1d3d9f2e7ca13f892f1e69aa6b417e925c90bcd5e2b`) → matches `e11_spindle_cut/e11_rounded_survey_3bee8883_cut_receipt.json`

### Mathematical Role of Each Compiled Core
- **`P5-1` (`c0f54530...`, `309` lines):** Phase 5 18-flag union routing core (`prove_e11_rounded_survey_3bee8883_cut.py::prove_18_flag_union_routing_core`) dispatching the 18 rounded-survey flag clauses in pure first-order/ACA₀ logic.
- **`P3-4` (`007c1221...`, `147` lines):** Phase 3 anti-vacuity core (`prove_e11_charge_sum_and_translation_cover.py::prove_phase3_anti_vacuity_core`) using arithmetic induction (`ind`) and arithmetic comprehension (`comp`) to witness non-vacuity of the Phase 3 charge-sum & translation-cover hypotheses.
- **`P4-5` (`d7c7d1ed...`, `42` lines):** Phase 4 anti-vacuity core (`prove_e11_survey_midpoint_exceptional_counter.py::prove_phase4_anti_vacuity_core`) using comprehension (`comp`), existential opening (`openS`), and second-order witnessing (`witnessS`).
- **`P5-3` (`b9270ad2...`, `172` lines):** Phase 5 anti-vacuity core (`prove_e11_rounded_survey_3bee8883_cut.py::prove_phase5_anti_vacuity_core`), demonstrating end-to-end **live kernel α-remediation**:
  1. `p5_3_orig_shadow_rejected`: proves `checkLinesNoShadow p5_3_cert = false` (confirming original `P5-3` shadows number variable `v11`).
  2. `p5_3_shadowing_vars_detected`: proves `findShadowingGenVars p5_3_cert = ([11], [])`.
  3. `p5_3_remediated_analyzed` & `p5_3_remediated_noShadow_check`: live-evaluates `remediateDedShadowing p5_3_cert` inside Lean 4's kernel, verifying `nodes = 207`, `maxWidth = 4,596`, `checkLinesNoShadow = true`, and `AlphaEquiv` to the original `P5-3` target (`p5_3_remediated_alphaEquiv`).
  4. `p5_3_remediated_certified_rw`: compiles the remediated DAG directly into a `checkDomain`-passing `RWProof` with `rwLen ≤ 3,111,671,065,689,829,933,056 < 2^72 ≤ tower 5 < tower 1000`.
  5. `p5_3_scope_canonical_certified_rw`: applies `transfer_certified_rw_single_cut` to transfer the remediated `RWProof` via a single canonical α-equivalence cut to `p5_3_orig_scope_nnf := scopeAlphaNormNNF (nnf (vrFormToTC p5_3_target) .pos)` with `rwLen ≤ 3,111,671,066,689,829,933,056 < 2^72 ≤ tower 5 < tower 1000` AND proves standard-model truth of the exact original `P5-3` target (`∀ env, holdsNNF env (nnf (vrFormToTC p5_3_target) .pos)`).
- **Joint Bundle, Single-Pass Analyzer & Negative Tamper Test:**
  - `e11_phase3_to_5_earlier_cores_certified_rw`: simultaneous existential packaging of all four certified `TargetCalculus.RWProof`s (`P3-4`, `P4-5`, `P5-1`, and canonical 1-Cut `P5-3`) with `checkDomain`, exact unshared `rwLen` ceilings, `rwLen < tower 1000`, and standard-model truth of original `P5-3`.
  - `neg_p5_1_tampered_rejected`: live kernel `rfl` proof that prepending a malformed `.apply 0 0` step to real shard `P5-1` is immediately rejected (`checkDed ... = none`).
  - `analyzeDed_implies_checkDed_and_arith`: single-pass kernel lemma deriving `checkDed` and `dagArithInd` directly from `analyzeDed` without redundant kernel replay of `checkStep`.

### Suite Selection & Memory-Budget Engineering
Earlier E11 Phases 1–13 were profiled per-shard under standalone `lean.exe -j 1 -o`:
- `P6-4` (`603` lines) and `P7-1b` (standalone `31.35s` / `862.5 MB` due to deep `numeral(92)`/`numeral(115)` `succinj` chains) exceeded the strict `< 800 MB` peak-RSS ceiling when bundled (`1,061.2 MB` combined).
- Selecting the 4-core Phase 3–5 suite (`P3-4`, `P4-5`, `P5-1`, and live α-remediated `P5-3`, `670` total native lines) keeps peak RSS comfortably under budget at **`688.3 MB`** while demonstrating both clean-DAG compilation (`P3-4`, `P4-5`, `P5-1`) and live kernel α-remediation + 1-Cut canonical transfer (`P5-3`).

---

## Build, Performance & Kernel Verification

### Reproducible Export (`python -B`, `PYTHONDONTWRITEBYTECODE=1`)
```
PYTHONDONTWRITEBYTECODE=1 python -B export_e11_earlier_cores_to_lean.py
```

### Standalone Pure-`Init` Compilation (`Lean v4.30.0-rc2`, ZERO Mathlib)
```
lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/CompiledE11EarlierCoresRW.olean ProtocolC/CompiledE11EarlierCoresRW.lean
```
- **Exit Code:** `0`
- **Stdout / Stderr:** Empty (`0` errors, `0` warnings)
- **Wall Time:** `75.72s`
- **Peak Working Set RSS:** `688.3 MB` (`< 800 MB`)
- **Output `.olean` Size:** `2,410.3 KB` (`2.35 MB`)
- **Standalone `#print axioms` Audit (all `35/35` public theorems + certified `RWProof` defs):** `EXIT=0`, `1.77s`, `271.4 MB` peak RSS

### Verbatim `#print axioms` Output (`EXIT=0`)
```text
'ProtocolC.CompiledE11EarlierCoresRW.analyzeDed_implies_checkDed_and_arith' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p5_1_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p5_1_kernel_check' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p5_1_dagArithInd' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p5_1_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledE11EarlierCoresRW.p5_1_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p5_1_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p5_1_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p3_4_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p3_4_kernel_check' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p3_4_dagArithInd' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p3_4_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledE11EarlierCoresRW.p3_4_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p3_4_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p3_4_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p4_5_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p4_5_kernel_check' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p4_5_dagArithInd' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p4_5_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledE11EarlierCoresRW.p4_5_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p4_5_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p4_5_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p5_3_orig_shadow_rejected' depends on axioms: [propext]
'ProtocolC.CompiledE11EarlierCoresRW.p5_3_shadowing_vars_detected' depends on axioms: [propext]
'ProtocolC.CompiledE11EarlierCoresRW.p5_3_remediated_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p5_3_remediated_kernel_check' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p5_3_remediated_dagArithInd' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p5_3_remediated_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledE11EarlierCoresRW.p5_3_remediated_alphaEquiv' depends on axioms: [propext]
'ProtocolC.CompiledE11EarlierCoresRW.p5_3_remediated_noShadow' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p5_3_remediated_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p5_3_remediated_certified_rw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.p5_3_scope_canonical_certified_rw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.e11_phase3_to_5_earlier_cores_certified_rw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11EarlierCoresRW.neg_p5_1_tampered_rejected' depends on axioms: [propext]
```

Every audited declaration depends strictly on a subset of `{propext, Classical.choice, Quot.sound}`.

---

## Hygiene & Audit Summary

| Check | Result |
|---|---|
| `sorry` / `admit` / `native_decide` / `axiom` / `Mathlib` in Lean code | `0` / `0` / `0` / `0` / `0` |
| UTF-8 BOM across `export_e11_earlier_cores_to_lean.py`, `ProtocolC/CompiledE11EarlierCoresRW.lean`, `PC_E11_EARLIER_CORES_RW_REPORT.md` | `False` / `False` / `False` |
| Hardcoded local / staging path tokens across all 3 deliverables | `0` |
| `__pycache__` directories inside `protocol_c_lean` | `0` |
| Overlap with `CompiledE11CoreShardsRW.lean` or `RealShardReplay.lean` | `0` |
