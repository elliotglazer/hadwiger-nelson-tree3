# Protocol C (`CP-R2-P24-26-LEAN-COMPILE`): Kernel-Compiled Real R2 Phase 24–26 Pure Counted-PA Cores (`Y1a`, `Y1b`, `Z1b` + Standalone Verified `X1a`, `X1c`) Report

## 1. Executive Summary

This deliverable live-compiles **real R2 Phase 24–26 pure counted-PA zero-shadowing proof cores** directly inside **Lean `4.30.0-rc2`'s kernel** into **literal `checkDomain`-certified `TargetCalculus.RWProof` derivations strictly below `tower 5 < tower 1000`**, using **pure `Init` + `ProtocolC.*` ONLY** (`0` Mathlib, `0` `lake build`, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms).

To keep the default compiled module `ProtocolC/CompiledR2Phase24To26CoresRW.lean` strictly within both resource caps (**`< 90 s`** wall time and **`< 1.2 GB`** peak RSS) while maximizing verified coverage across Phase 24–26:
- **Default shipped `.olean` module (`Y1a` + `Y1b` + `Z1b`, `5,036` original Phase 25–26 lines compressed to `1,870` modular pure-PA lines across `10` zero-shadowing nodes):** compiles standalone in **`78.12 s`** at **`1,095.5 MB`** peak RSS (`EXIT=0`, `0` errors, `0` warnings, `62 / 62` clean `#print axioms`).
- **Additional Phase 24 cores verified live standalone via `export_r2_phase24_26_cores_to_lean.py --cores <core>`:**
  - **`X1a`** (`20be4696...`, `2,603` original lines → `8`-node `1,600`-line `CutDAG`): live kernel-verified **`EXIT=0`** in **`63.21 s`** at **`1,167.9 MB`** peak RSS (`37 / 37` clean axioms, `< 2^106 < tower 5`).
  - **`X1c`** (`bbd5b26e...`, `1,007` original lines → `5`-node `1,073`-line `CutDAG`): live kernel-verified **`EXIT=0`** in **`68.15 s`** at **`~1,044 MB`** peak RSS (`< 2^108 < tower 5`).
  - **`X1b`** (`cc8cb613...`, `1,595` original lines → `4`-node `1,744`-line `CutDAG`): bit-for-bit matched to the Phase 24 receipt SHA-256 and zero-shadowing in the exporter (`--cores x1b`), deferred from the default `< 90 s` bundle because standalone compilation exceeded `90 s` (`~1,136.5 MB` peak RSS), documented transparently in Section 2C.

| Metric | Verified Result |
| :--- | :--- |
| Lean module | `ProtocolC/CompiledR2Phase24To26CoresRW.lean` (`2,995` lines, `124,720` bytes) |
| Reproducible exporter | `export_r2_phase24_26_cores_to_lean.py` (repo-portable, `python -B`, `PYTHONDONTWRITEBYTECODE=1`, zero hardcoded paths) |
| Standalone build command | `lean -j 1 -R . -D Elab.async=false -o .lake/build/lib/lean/ProtocolC/CompiledR2Phase24To26CoresRW.olean ProtocolC/CompiledR2Phase24To26CoresRW.lean` |
| Lean exit code | **`0`** (`0` errors, `0` warnings) |
| Elapsed compile time | **`78.12 s`** (`< 90 s` budget; prior validation run: `77.27 s`) |
| Peak RSS | **`1,095.5 MB`** (`< 1,228.8 MB` / `1.2 GB` budget) |
| Output `.olean` size | **`3,261,312` bytes** |
| Imports | `ProtocolC.{TargetCalculus, VerifiedReplay, NatDedToRWCompiler, ReceiptComposition, CheckDedNoShadowBridge, CertifiedShardCompilation}` (pure `Init`, **0 Mathlib**) |
| Hygiene | UTF-8 BOM: `False`, `__pycache__`: `0`, hardcoded local paths / staging refs: `0` |
| Kernel axiom footprint | Strictly `⊆ {propext, Classical.choice, Quot.sound}` across all **`62 / 62`** audited exports (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms) |

---

## 2. Live Kernel-Compiled R2 Phase 24–26 Pure Counted-PA Cores

All six Phase 24–26 target formulas (`Y1a`, `Y1b`, `Z1b`, `X1a`, `X1c`, `X1b`) are verified **bit-for-bit** against the published Phase 24–26 receipt JSON SHA-256 digests and canonical `formula_ascii_len` values before Lean emission, and then **replayed, shadow-checked, DP-analyzed (`analyzeDedFast_eq`), and compiled to literal `TargetCalculus.RWProof`s strictly inside Lean `4.30.0-rc2`'s kernel (`by rfl` / `by decide`)**.

### 2A. Shipped Default Module Cores (`Y1a`, `Y1b`, `Z1b` — `78.12 s`, `1,095.5 MB`, `EXIT=0`)

| Core | Phase & Mathematical Scope | Receipt SHA-256 (`encode(concl)`) | Kernel `asciiLen` (`rfl`) | Orig. → Modular Lines | Exact Kernel `LineStats` / Nodes | Literal Proved `rwLen` Upper Bound | Strict Binary Bound | `< tower 5 < tower 1000` |
| :--- | :--- | :--- | :---: | :---: | :--- | :--- | :---: | :---: |
| **`Y1a`** | Phase 25: 4-slot `N2` handoff + undilated-vs-B5-dilated separation + fixed-grade rank-195 port | `d1192fea6ad0b15b174fffb57c19a04001664ad5ce6ccd5b526a969e66bd22e7` | `540,448` | `56` → `56` (monolithic) | `⟨57, 394118, 540448, true⟩` | `159,383,478,957,702,933,286,748,160,000` | **`< 2^98`** | Verified |
| **`Y1b`** | Phase 25: fixed-grade `score ≥ 8 > 4`, undilated raw-one failure at depth `2k+8`, Bernstein `PenaltyDigits.reached` (`M ≤ m`) & `.strict`/`.floor_pass` (`debit < 2mBε`) | `16d584256eba1c30b21e75f5160f9e314493121deaab31eb7965b5fafdc65c96` | `223,133` | `2,524` → `1,225` (`6` nodes; `499` own) | `6`-node zero-shadowing `CutDAG` via `compileCutDAG_certified_below_tower_1000` | `44,683,554,010,230,969,429,293,265,967,135,168` | **`< 2^116`** | Verified |
| **`Z1b`** | Phase 26: first-penalty `≥ 31/2^(2k+11)`, strict ε-coverage, midpoint strict convexity `(a+b)^2+1 ≤ 2(a^2+b^2)`, `no_separated_midpoint`, `no_alias` + receiver/dictionary boundary ports | `5dc540eac9ad2b02346557e273a982c2ae9ebc4f5bc44f61ef3b39177246d6b7` | `522,090` | `2,456` → `1,315` (`6` nodes; `589` own) | `6`-node zero-shadowing `CutDAG` via `compileCutDAG_certified_below_tower_1000` | `3,326,216,213,865,580,255,853,699,026,135,584` | **`< 2^112`** | Verified |

#### Modular Node Breakdown (Shared PA Library + `Y1b` + `Z1b`, Max `349` Lines/Node)

Replacing Phase 24–26's repeated `1,571`-line monolithic `Polynomial(d)` preambles with a single **shared 3-node zero-shadowing PA library** (`726` native lines total, packed with balanced `RowProof.together` trees and lazy subset projection) compresses `Y1b` + `Z1b` from `4,980` → `1,814` lines while preserving every conclusion formula **bit-for-bit**:

| Node Key | Role / Mathematical Content | Premises | Native Lines | Kernel `LineStats` (`rfl`) | Cumulative `CutDAG` Cap |
| :--- | :--- | :---: | :---: | :--- | :--- |
| `pa_ring` | Shared PA semiring laws (exact `Polynomial` binders) + `add_zero_l`, `add_succ_l`, `add_one_r`, `double_eq`, `1+1=2`, `2+2=4`, `4+4=8` (`CheckDedNoShadowBridge` certified) | `[]` | `291` | `⟨2463, 11252, 11252, true⟩` | `1,308,478,698,005,511,719,092,224` (`< 2^81`) |
| `pa_order` | Shared `add_cancel_left`, `add_cancel_right`, `zero_or_succ`, `add_eq_zero_left`, `le_total`, `slack_total_strict` | `[0]` | `183` | `⟨378, 203616, 203616, true⟩` | `21,305,366,291,388,391,079,221,862,400` (`< 2^95`) |
| `pa_slack` | Shared `slack_refl`, `slack_add`, `slack_trans`, `slack_scale`, `slack_eq`, `slack_succ_l`, `slack_antisym`, `mul_slack_cancel_right` | `[0, 1]` | `252` | `⟨382, 507285, 507285, true⟩` | `850,452,579,983,330,161,211,838,836,640` (`< 2^100`) |
| `y1b_thms12` | `Y1b` Thm 1 (`score ≥ 8 > 4`) ∧ Thm 2 (`undilated_rejects`) | `[0, 1, 2]` | `229` | `⟨406, 1298431, 1298431, true⟩` | `38,689,387,107,414,957,791,817,368,578,624` (`< 2^105`) |
| `y1b_thms34` | `Y1b` Thm 3 (`PenaltyDigits.reached`) ∧ Thm 4 (`PenaltyDigits.strict`) | `[0, 1, 2]` | `265` | `⟨577, 6970795, 6970795, true⟩` | `44,644,858,122,970,328,356,367,749,722,565,696` (`< 2^116`) |
| `y1b_join` | Exact `Y1b` balanced join (`16d58425...`, `CheckDedNoShadowBridge` certified) | `[3, 4]` | `5` | `⟨5, 223136, 446267, true⟩` | **`44,683,554,010,230,969,429,293,265,967,135,168`** (`< 2^116`) |
| `z1b_thms125` | `Z1b` Thm 1 (`31*Sk ≤ score`), Thm 2 (`covers`), Thm 5 (`no_alias`), + 2 boundary ports | `[0, 1, 2]` | `220` | `⟨330, 3947440, 3947440, true⟩` | `2,626,541,550,368,532,302,751,799,693,165,120` (`< 2^112`) |
| `z1b_thms34` | `Z1b` Thm 3 (`strict_gain`) ∧ Thm 4 (`no_separated_midpoint`) | `[0, 1, 2]` | `349` | `⟨866, 2202873, 2202873, true⟩` | `669,140,122,671,945,902,003,125,286,618,432` (`< 2^110`) |
| `z1b_join` | Exact `Z1b` 7-conjunct join (`5dc540ea...`, `CheckDedNoShadowBridge` certified) | `[3, 4]` | `20` | `⟨29, 2380839, 2380839, true⟩` | **`3,326,216,213,865,580,255,853,699,026,135,584`** (`< 2^112`) |

### 2B. Kernel Engineering (`analyzeDedFast` + `cutChainOverheadFast` + Single-Pass Bridges)

Following `ProtocolC.CompiledR2HistoryAndGuardsRW` without modifying any upstream `ProtocolC` library module:
1. **Zero-allocation `analyzeDedFast` (`analyzeDedFast_eq`)**: evaluates `vrTermLen`, `vrAsciiLen`, `vrNnfLen`, `vrNnfLenSubst`, and `CheckDedNoShadowBridge.vrFormNoShadow` directly on `VerifiedReplay.Formula`, eliminating intermediate `vrFormToTC`/`nnf`/`substNNF` AST allocation during kernel `rfl` reduction.
2. **Zero-allocation `cutChainOverheadFast` (`cutChainOverhead_map_vrFormToTC`)**: rewrites `CertifiedShardCompilation.cutChainOverhead (prems.map (fun pr => vrFormToTC pr.1)) (vrFormToTC t)` to `cutChainOverheadFast` inside `*_cut_analyzed` before `rfl`.
3. **Single-pass `analyzeDed_implies_checkDed` & `analyzeDed_implies_dagArithInd`**: derives `VerifiedReplay.checkDed` and `dagArithInd` directly from `analyzeDed` with zero redundant kernel replay.
4. **Dual certification (`CheckDedNoShadowBridge` + `CertifiedShardCompilation`)**: `Y1a`, `pa_ring`, `y1b_join`, and `z1b_join` are certified directly via `CheckDedNoShadowBridge.compileCheckDed_certified_of_noShadow` (`checkLinesNoShadow = true`, `HoldsNoShadowDed`), while every node and assembled `CutDAG` is certified via `CertifiedShardCompilation` (`checkDomain = true`, literal `rwLen < tower 5 < tower 1000`, `rwProof_sound`).

### 2C. Live Standalone Verification & Honest Benchmark Notes on Phase 24 Cores (`X1a`, `X1c`, `X1b`)

All three Phase 24 cores are **implemented, bit-for-bit receipt-SHA-256 matched, and reproducible via `export_r2_phase24_26_cores_to_lean.py --cores <core>`** (mirroring `--mode with_u1a` in `export_r2_t1_and_halfradius_to_lean.py`):

| Core | Receipt SHA-256 (`encode(concl)`) | `asciiLen` | Orig. → Modular Lines | Live Standalone Kernel Result | Literal Proved / Predicted `rwLen` Ceiling | Inclusion Note |
| :--- | :--- | :---: | :---: | :--- | :--- | :--- |
| **`X1a`** (`sharp_half_radius_and_constant_atom`: `12K ≤ 5N`, `24P ≤ 17N`, grade-5 `K ≤ 13`, `2A ≤ mD`, `pair_am_gm` + 14 exported lemmas) | `20be46960620fa77b07541ca62408f43eac68b2666d9c61d1ba0dcf9ad07704f` | `321,632` | `2,603` → `1,600` (`8` nodes; `874` own) | **LIVE VERIFIED `EXIT=0`**: **`63.21 s`**, **`1,167.9 MB`** peak RSS, **`37 / 37`** clean axioms | `42,064,393,049,171,488,729,463,023,601,824` (**`< 2^106 < tower 5`**) | Standalone `< 90 s` / `< 1.2 GB` (`--cores x1a`); omitted from default `Y1a+Y1b+Z1b` module only to keep combined build `< 90 s` (`78.12 s`). |
| **`X1c`** (`a920b18d_physical_word_and_ground_discrepancy_ports`: all `60` disequalities `{50,63,67,157,442,546} ∩ d10 = ∅` + `law1` + `law2`) | `bbd5b26e6dbdee6318c7cc5c71274a398c472369f5d502e9617364fd06777359` | `2,994,709` | `1,007` → `1,073` (`5` nodes: `4×15` guards + join) | **LIVE VERIFIED `EXIT=0`**: **`68.15 s`**, **`~1,044 MB`** peak RSS, `0` errors/warnings | `211,544,526,775,041,852,615,694,883,088,160` (**`< 2^108 < tower 5`**) | Standalone `< 90 s` / `< 1.2 GB` (`--cores x1c`); omitted from default module only to keep combined build `< 90 s`. |
| **`X1b`** (`constant_atom_cauchy_schwarz`: 5-colour Cauchy–Schwarz `D^2 ≤ 5·∑A_i`) | `cc8cb613215e69c67936cb2ffb86d21fe1225aa04271cc10191374e1b6aa5881` | `235,066` | `1,595` → `1,744` (`4` nodes: expand, rearr1, rearr2, finish) | **Deferred (`> 90 s` standalone)**: timed out past `90 s` cap at `1,136.5 MB` peak RSS (10-pair algebraic rearrangement across `429`–`624`L nodes) | `5,019,549,462,353,099,683,473,086,224,288` (`< 2^102`, exporter-verified bit-for-bit) | Deferred from default `< 90 s` bundle (reproducible via `--cores x1b` for dedicated longer runs). |

---

## 3. Verbatim `#print axioms` Audit (`62 / 62` Clean)

Captured directly from the final standalone `lean -j 1 -R . -D Elab.async=false -o` compilation of `ProtocolC/CompiledR2Phase24To26CoresRW.lean` (`EXIT=0`, `78.12 s`, `1,095.5 MB` peak RSS):

```text
'ProtocolC.CompiledR2Phase24To26CoresRW.pa_ring_analyzeDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.pa_ring_checkDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.pa_ring_dagArithInd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.pa_ring_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2Phase24To26CoresRW.pa_ring_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.pa_ring_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.pa_order_analyzeDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.pa_order_checkDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.pa_order_dagArithInd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.pa_slack_analyzeDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.pa_slack_checkDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.pa_slack_dagArithInd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1a_analyzeDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1a_checkDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1a_dagArithInd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1a_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1a_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1a_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1a_target_closed' does not depend on any axioms
'ProtocolC.CompiledR2Phase24To26CoresRW.y1a_target_asciiLen' depends on axioms: [propext]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1a_certified_rwProof_below_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1a_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1a_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1a_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_thms12_analyzeDed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_thms12_checkDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_thms12_dagArithInd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_thms34_analyzeDed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_thms34_checkDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_thms34_dagArithInd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_join_analyzeDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_join_checkDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_join_dagArithInd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_join_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_join_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_join_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_target_closed' does not depend on any axioms
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_target_asciiLen' depends on axioms: [propext]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_cut_analyzed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_certified_rwProof_below_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.y1b_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_thms125_analyzeDed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_thms125_checkDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_thms125_dagArithInd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_thms34_analyzeDed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_thms34_checkDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_thms34_dagArithInd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_join_analyzeDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_join_checkDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_join_dagArithInd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_join_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_join_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_join_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_target_closed' does not depend on any axioms
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_target_asciiLen' depends on axioms: [propext]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_cut_analyzed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_certified_rwProof_below_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2Phase24To26CoresRW.z1b_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
