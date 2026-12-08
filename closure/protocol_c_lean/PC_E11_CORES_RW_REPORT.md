# Protocol C Critical-Path Report (`CP-E11-CORES-RW`): Live Kernel Compilation of Real E11 Phase 14–17 Pure-PA Proof Cores into `checkDomain`-Passing `TargetCalculus.RWProof`s `< tower 5 < tower 1000`

## Executive Summary

**`ProtocolC/CompiledE11CoreShardsRW.lean`** (`1,480` lines; `23` public theorems + `1` private theorem = `24` kernel-verified theorems; `16` public defs), generated reproducibly by **`export_e11_pa_cores_to_lean.py`**, upgrades **ALL FOUR** real closed E11 Phase 14–17 pure-PA proof cores (`P14-1`, `P15-1`, `P16-1`, `P17-1` — `337` total native lines, `PR = 0`, `BI = 0`, `0` open assumptions, `noShadowingNNF = true`) from provisional Python estimates into **ACTUAL LITERAL KERNEL-COMPILED `checkDomain`-passing `TargetCalculus.RWProof`s** strictly below `tower 5 < tower 1000` inside Lean 4's kernel (`v4.30.0-rc2`, pure `Init` + `ProtocolC.{VerifiedReplay, ReceiptComposition, CheckDedNoShadowBridge, CertifiedShardCompilation}` ONLY — **ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms**).

---

## Live Kernel-Compiled E11 Phase 14–17 Pure-PA Cores

Every exported core was cross-checked bit-for-bit against its Phase 14–17 receipt JSON canonical formula SHA-256 (`0` semantic drift), verified for `checkDed = some concl`, `dagArithInd = true`, `checkLinesNoShadow = true`, `HoldsNoShadowDed`, and compiled via BOTH `CheckDedNoShadowBridge.compileCheckDed_certified_of_noShadow` AND `CertifiedShardCompilation.compileAnalyzedDed_certified_below_tower_1000`:

| Core | Native Lines | Exact Formula SHA-256 (Receipt-Verified) | Unshared `nodes` | Exact `maxWidth` | Certified Literal `rwLen` Upper Bound | Tower Ceiling |
|---|---:|---|---:|---:|---:|---|
| **`P17-1`** | `186` | `7184bdce47b13b7bfd65ac41a9a1aa0cdce0db26820c9debb91e3857023d40a5` | `194` | `83,271,109` | `≤ 305,653,748,921,094,988,324,862,933,556,370,931,712` (`< 2^128`) | `≤ tower 5 < tower 1000` |
| **`P16-1`** | `65` | `d9df0fdf7000a4865c9a45a281c63b19d186c0c215a0f5d2f3fff36d4f2b7666` | `73` | `6,617,843` | `≤ 4,588,249,589,823,053,760,584,000,000,000,000` (`< 2^112`) | `≤ tower 5 < tower 1000` |
| **`P15-1`** | `49` | `b0eee83db986699d43f9255e5b0b9de57706e4c405b2fa789f8d10e076241aa9` | `57` | `4,246,449` | `≤ 607,353,490,415,935,137,350,268,036,612,096` (`< 2^109`) | `≤ tower 5 < tower 1000` |
| **`P14-1`** | `37` | `cfa3036fd8dad1b54883115e05aa098285a17f1c9476c042e6dd3544f5dc682a` | `45` | `3,467,363` | `≤ 213,145,281,605,632,668,991,931,289,600,000` (`< 2^108`) | `≤ tower 5 < tower 1000` |

### Mathematical Role of Each Compiled Core
- **`P17-1` (`7184bdce...`, `186` lines):** Discharges all `11/11` `b5206dc1` preconditions + `OBS-1` `V12`-functionality `K`-floor transport + 6-clause pure-PA rank-30 discrepancy exclusion (`f280c891`).
- **`P16-1` (`d9df0fdf...`, `65` lines):** Discharges all `11/11` `313b2fce` named-negative preconditions + `OBS-1` `V12`-functionality `K`-floor transport.
- **`P15-1` (`b0eee83d...`, `49` lines):** Discharges Phase 15 source-axes positivity preconditions + `OBS-1` `K`-floor transport.
- **`P14-1` (`cfa3036f...`, `37` lines):** Discharges Phase 14 `OBS-1` owner/`K`-floor transport connector.
- **Joint Bundle & Tamper Test:**
  - `e11_phase14_to_17_all_cores_certified_rw`: simultaneous existential packaging of all four certified `TargetCalculus.RWProof`s with `checkDomain p` and `rwLen p < tower 1000`.
  - `neg_p16_1_tampered_rejected`: live kernel `rfl` proof that prepending a malformed `.apply 0 0` step to `p16_1_cert` is rejected (`checkDed ... = none`).
  - `analyzeDed_implies_checkDed_and_arith`: single-pass kernel lemma deriving `checkDed` and `dagArithInd` directly from `analyzeDed` (avoiding redundant replay of `checkStep`).

---

## Build, Performance & Kernel Verification

### Reproducible Export (`python -B`, `PYTHONDONTWRITEBYTECODE=1`)
```
PYTHONDONTWRITEBYTECODE=1 python -B export_e11_pa_cores_to_lean.py
```

### Standalone Pure-`Init` Compilation (`Lean v4.30.0-rc2`, ZERO Mathlib)
```
lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/CompiledE11CoreShardsRW.olean ProtocolC/CompiledE11CoreShardsRW.lean
```
- **Exit Code:** `0`
- **Stdout / Stderr:** Empty (`0` errors, `0` warnings)
- **Wall Time:** `42.59s` (`< 60s`)
- **Peak Working Set RSS:** `891.7 MB` *(driven by `p17_1_analyzed` `rfl` over 186 lines with 549-deep unary numerals on top of the ~328 MB precompiled `.olean` baseline; `P14-1`, `P15-1`, and `P16-1` add `0 MB` above `P17-1`'s peak)*
- **Output `.olean` Size:** `2,679.8 KB` (`2.62 MB`)
- **Standalone `#print axioms` Audit:** `EXIT=0`, `1.66s`, `261.6 MB` peak RSS

### Verbatim `#print axioms` Output (`EXIT=0`)
```text
'ProtocolC.CompiledE11CoreShardsRW.analyzeDed_implies_checkDed_and_arith' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p14_1_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p14_1_kernel_check' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p14_1_dagArithInd' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p14_1_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledE11CoreShardsRW.p14_1_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p14_1_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p14_1_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p15_1_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p15_1_kernel_check' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p15_1_dagArithInd' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p15_1_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledE11CoreShardsRW.p15_1_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p15_1_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p15_1_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p16_1_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p16_1_kernel_check' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p16_1_dagArithInd' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p16_1_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledE11CoreShardsRW.p16_1_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p16_1_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p16_1_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p17_1_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p17_1_kernel_check' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p17_1_dagArithInd' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p17_1_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledE11CoreShardsRW.p17_1_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p17_1_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.p17_1_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.e11_phase14_to_17_all_cores_certified_rw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledE11CoreShardsRW.neg_p16_1_tampered_rejected' depends on axioms: [propext]
```

### Static Hygiene & Encoding Audit
| Check | `export_e11_pa_cores_to_lean.py` | `ProtocolC/CompiledE11CoreShardsRW.lean` | `PC_E11_CORES_RW_REPORT.md` | Status |
|---|---|---|---|---|
| UTF-8 BOM | `False` | `False` | `False` | PASS |
| `sorry` / `admit` / `native_decide` (code) | N/A | `0` | N/A | PASS |
| Custom `axiom` / `Mathlib` (code) | N/A | `0` | N/A | PASS |
| Hardcoded local/staging paths | `0` | `0` | `0` | PASS |
| `__pycache__` directories | `0` | N/A | N/A | PASS |
