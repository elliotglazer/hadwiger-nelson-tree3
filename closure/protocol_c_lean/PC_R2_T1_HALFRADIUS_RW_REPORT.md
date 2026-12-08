# Protocol C (`CP-R2-HALFRADIUS-AND-T1-RW`): Kernel-Compiled Real R2 Phase 20 & 23 Pure-PA Cores (`T1` + Exact `W1b` 12-Site Half-Radius) & Live Multi-Cut `remediateCutDAG` Report

## 1. Executive Summary

This deliverable live-compiles the **real R2 Phase 20 & 23 zero-shadowing pure-PA proof cores** (`T1_noshadow_emitter_carrier_lock` and the **exact bit-for-bit canonical `W1b_noshadow_12site_half_radius_arithmetic`** proving all 4 subtraction-free 12-site half-radius PA theorems `9k ≤ 4m`, `9K ≤ 4N`, `18P ≤ 13N`, grade-5 `¬(15 ≤ K)`) **plus two live multi-cut R2 composition chains** directly inside Lean `4.30.0-rc2`'s kernel into literal **`checkDomain`-passing `TargetCalculus.RWProof`s strictly below `tower 5 < tower 1000`**, using **pure `Init` + `ProtocolC.*` ONLY** (`0` Mathlib, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms).

| Metric | Verified Result |
| :--- | :--- |
| Lean module | `ProtocolC/CompiledR2T1AndHalfRadiusRW.lean` (`2,017` lines, `78,843` bytes) |
| Reproducible exporter | `export_r2_t1_and_halfradius_to_lean.py` (repo-portable, `python -B`, `PYTHONDONTWRITEBYTECODE=1`) |
| Standalone build command | `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/CompiledR2T1AndHalfRadiusRW.olean ProtocolC/CompiledR2T1AndHalfRadiusRW.lean` |
| Lean exit code | **`0`** (`0` errors, `0` warnings) |
| Elapsed compile time | **`84.30 s`** (`< 90 s` budget; `T1` + Chain B alone: `11.90 s`) |
| Peak RSS | **`1,126.4 MB`** (`T1` + Chain B alone: `395.6 MB`; see modular breakdown below) |
| Output `.olean` size | **`4,879,408` bytes** |
| Imports | `ProtocolC.{TargetCalculus, VerifiedReplay, NatDedToRWCompiler, ReceiptComposition, CheckDedNoShadowBridge, CertifiedShardCompilation, AlphaRemediatedShardCompilation}` (pure `Init`, **0 Mathlib**) |
| Hygiene | UTF-8 BOM: `False`, `__pycache__`: `0`, hardcoded local paths / staging refs: `0` |
| Kernel axiom footprint | Strictly `⊆ {propext, Classical.choice, Quot.sound}` across all **`29/29`** audited exports (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`) |

---

## 2. Live Kernel-Compiled R2 Cores & Multi-Cut Composition Chains

All target formulas are verified bit-for-bit against the Phase 20, 21, and 23 receipt JSON SHA-256 digests and canonical `formula_ascii_len` values before export, and then **replayed, shadow-checked, DP-analyzed, and compiled to literal `TargetCalculus.RWProof`s strictly inside Lean `4.30.0-rc2`'s kernel (`by rfl` / `by decide`)**.

### 2A. Compiled Pure-PA Cores (`T1` & Exact 8-Node Modular `W1b`)

| Artifact | Receipt SHA-256 (`encode(concl)`) | Kernel `asciiLen` (`rfl`) | Native Lines | Exact Kernel `LineStats` / Nodes | Literal Proved `rwLen` Upper Bound | Strict Binary Bound | `< tower 5 < tower 1000` |
| :--- | :--- | :---: | :---: | :--- | :--- | :---: | :---: |
| **`T1`** (`T1_noshadow_emitter_carrier_lock`, Phase 20) | `648b17a7981fdbad71a99e68fe5a23d8496e5bca69101155f948fd39d2865e0a` | `2,852,029` | `91` | `⟨99, 3957732, 3957732, true⟩` | `795,948,016,561,873,723,221,612,599,181,312` | `< 2^110` | Verified |
| **`W1b`** (`W1b_noshadow_12site_half_radius_arithmetic`, Phase 23, 8-node `CutDAG` → exact `2f238deb...`) | `2f238deb2866e58ec24c7ff63592a6b21e35602b6b5d9d56f2dd1f687c0b5d2f` | `1,073,421` | `1,300` (8 nodes, max `286`L/node) | 8 zero-shadowing nodes compiled via `compileCutDAG_certified_below_tower_1000` | `17,552,731,133,049,215,935,947,639,215,712` | **`< 2^104`** (tighter than Phase 23's monolithic `2^107` estimate!) | Verified |

#### Modular 8-Node Pure-PA Breakdown of Exact `W1b` (`2f238deb2866e58ec24c7ff63592a6b21e35602b6b5d9d56f2dd1f687c0b5d2f`)
Replacing Phase 23's monolithic 3,014-line generic `Polynomial` preamble with an 8-node pure-PA `CutDAG` reduces total lines from `3,646 → 1,300` (max `286` lines per node), keeps every node `noShadow = true`, and compiles directly to the **exact bit-for-bit Phase 23 `W1b` formula** (`((thm1 ∧ thm2) ∧ (thm3 ∧ thm4))`):

| Idx | Node Key | Mathematical Content | Premises | Native Lines | Kernel `LineStats` (`rfl`) | Cumulative `CutDAG` Cap |
| :-: | :--- | :--- | :---: | :---: | :--- | :--- |
| 0 | `w1b_ring` | 7 PA semiring laws (`add_comm`, `add_assoc`, `mul_dist_r`, `mul_comm`, `mul_dist_l`, `mul_assoc`, `left_one`) | `[]` | `234` | `⟨1304, 2204, 2204, true⟩` | `1,068,106,906,354,006,884,352` (`< 2^70`) |
| 1 | `w1b_ground7` | 7 ground equalities (`1+8=9`, `2*9=18`, `2*4=8`, `9+4=13`, `2*15+2=32`, `8+S(6)=15`, `4*2=8`) | `[0]` | `286` | `⟨414, 5203, 5203, true⟩` | `11,256,765,739,269,154,723,104` (`< 2^74`) |
| 2 | `w1b_helpers` | `add_cancel_left ∧ zero_or_succ ∧ slack_halve` | `[0]` | `238` | `⟨297, 740305, 740305, true⟩` | `2,923,642,076,176,554,726,815,808,520,320` (`< 2^102`) |
| 3 | `w1b_thm1` | `half_radius_single_colour_9k_le_4m` (`9k ≤ 4m`) | `[0, 1, 2]` | `116` | `⟨152, 811915, 811915, true⟩` | `5,088,374,645,857,787,509,415,947,351,840` (`< 2^103`) |
| 4 | `w1b_thm2` | `half_radius_five_colour_sum_9K_le_4N` (`9K ≤ 4N`) | `[0]` | `205` | `⟨277, 650851, 650851, true⟩` | `1,629,076,274,735,171,354,809,045,639,680` (`< 2^101`) |
| 5 | `w1b_thm3` | `quarter_out_spoke_18P_le_13N` (`18P ≤ 13N`) | `[0, 1]` | `82` | `⟨96, 215064, 215064, true⟩` | `6,733,661,793,020,984,475,655,011,680` (`< 2^93`) |
| 6 | `w1b_thm4` | `grade5_five_colour_sum_le_14` (`9K ≤ 4*32 → ¬(15 ≤ K)`) | `[0, 1, 2]` | `128` | `⟨170, 459178, 459178, true⟩` | `3,171,352,467,628,860,716,868,243,157,408` (`< 2^102`) |
| 7 | `w1b_join` | Balanced conjunction `((thm1 ∧ thm2) ∧ (thm3 ∧ thm4))` = exact `2f238deb...` | `[3, 4, 5, 6]` | `11` | `⟨11, 1073428, 2146843, true⟩` | **`17,552,731,133,049,215,935,947,639,215,712`** (`< 2^104`) |

### 2B. Live Multi-Cut R2 Composition Chains & `remediateCutDAG` Tests

| Chain | Composition | `remediateCutDAG` Behavior | Certified Theorem | Literal Proved `rwLen` Upper Bound | Strict Bound |
| :--- | :--- | :--- | :--- | :--- | :---: |
| **Chain A** (`r2_t1_w1b_unified_cut_dag`) | 10-node unified R2 `CutDAG` joining all 8 `W1b` nodes + `T1` → `T1 ∧ W1b` (`1,396` lines) | Clean zero-shadowing R2 chain compiled directly | `r2_t1_w1b_unified_certified_rw` | `1,435,952,173,709,703,974,139,128,715,030,624` | `< 2^111 < tower 5 < tower 1000` |
| **Chain B** (`r2_t1_v906_raw_cut_dag` → `remediateCutDAG`) | 3-node multi-cut R2 chain: real `T1` (`648b17a7...`) + shadowed `v906` upstream → Join | Raw chain rejected (`r2_t1_v906_raw_cut_rejected : analyzeCutDAG = none`); `remediateCutDAG` repairs `v906 ↦ v0` leaving `T1` verbatim untouched and updates join target | `r2_t1_v906_remediated_cut_certified_rw` | `970,062,079,897,611,463,259,787,588,135,040` | `< 2^110 < tower 5 < tower 1000` |

### 2C. Honest Benchmark Note on `U1a_noshadow_pos_cnt_low_pow2_nbody_num` (`898` Native Lines)

`U1a_noshadow_pos_cnt_low_pow2_nbody_num` (`898` native lines, exact Phase 21 receipt SHA-256 `9cdeee75c6cbcac5118bda62f8e62c0e1786beab1f51d551789ddcf9fc9c60d5`, `asciiLen = 884,885`, predicted `LineStats = ⟨4286, 38014149, 38014149, true⟩`, provisional ceiling `< 2^128`) was **also tested live in Lean `4.30.0-rc2`'s kernel** during our standalone benchmark runs:
- `u1a_checkDed`, `u1a_noShadow_check`, `u1a_noShadowDed`, and `u1a_rwProof_via_noShadowBridge` **all compiled cleanly inside Lean's kernel** with `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`.
- However, because `U1a`'s `898` lines manipulate `884 KB` history formulas (`1,077` interned formulas, `maxWidth = 38,014,149`), even `u1a_checkDed` + `u1a_noShadow_check` required `118.3 s` and `1,772.2 MB` peak RSS (and `u1a_analyzeDed` exceeded default `200,000` heartbeats).
- To keep `ProtocolC/CompiledR2T1AndHalfRadiusRW.lean` fast (`84.30 s`), clean under default heartbeats, and well-behaved in RAM, the default module ships `T1` + exact 8-node `W1b` (`2f238deb...`) + Chains A & B, while `export_r2_t1_and_halfradius_to_lean.py` retains `--mode with_u1a` for dedicated standalone `U1a` runs.

---

## 3. Verbatim `#print axioms` Audit (`29/29` Clean)

Captured directly from the standalone `lean -j 1 -o` compilation of `ProtocolC/CompiledR2T1AndHalfRadiusRW.lean`:

```text
'ProtocolC.CompiledR2T1AndHalfRadiusRW.t1_checkDed' depends on axioms: [propext]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.t1_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.t1_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.t1_rwProof_via_noShadowBridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.t1_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.t1_certified_rwProof_below_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.t1_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.t1_rwLen_lt_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.t1_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_ring_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_ground7_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_helpers_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_thm1_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_thm2_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_thm3_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_thm4_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_join_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_target_closed' does not depend on any axioms
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_target_asciiLen' does not depend on any axioms
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_cut_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_certified_rwProof_below_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_rwLen_lt_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.w1b_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.r2_t1_w1b_unified_cut_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.r2_t1_w1b_unified_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.r2_t1_v906_raw_cut_rejected' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.r2_t1_v906_remediated_cut_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2T1AndHalfRadiusRW.r2_t1_v906_remediated_cut_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
```
