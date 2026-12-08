# Protocol B/C Fable Stage 1 Retest 2 Final Closure Report (`PB-GATE-24`)

**Audit Wave:** `PB-GATE-24` (`2026-12-07`)  
**Fable Retest 2 Verdict Addressed:** `from-fable/20261207T1934Z-FABLE-STAGE1-RETEST2.md` (verdict JSON SHA-256 `82748cd6a8136dac2afe771bb9d3286a699165c386a47c0a92e310d78394ea4e`, evaluated on `398c95cb`: **ALL `12 / 12` prior findings [`FABLE-001`..`FABLE-012`] VERIFIED RESOLVED**, `13/13` Gate B mutations blocked, `49/49` unit tests PASS, Stage 1 Lean closure digest `1ade7b3753b723a789c2ee5ce6cda8c626d97792d8cd697d51f38469643a6e71` byte-identical, leaving ONLY `FABLE-013` and `FABLE-014` for Stage 1 `ACCEPT`)  
**Astra Companion Cross-Check (`19:37Z`):** Unfiltered `env.getModuleFor?` + `Lean.collectAxioms` sweep across `398c95cb` audited **`53,084` constants** with `0` unexpected axioms (strictly internal cross-check, NOT outside review)  
**Repository Base (`main`):** `18b853e3` + `PB-GATE-24` (`143` `ProtocolC/*.lean` modules + root `ProtocolC.lean` = **`144` Lean files**, **`193,773` lines**, **`7,745` theorem/lemma declarations**, 3-pass rebuilt **`68`-page `manuscript/main.pdf`** with full `42`-entry TOC, `0` `[?]`, `0` `??`, `0` overfull `\hbox > 72pt`, `manuscript/RELEASE_MANIFEST.json` **`21 / 21` PASS**)  
**Stage 1 Lean Closure Integrity:** **ZERO edits** to any of the 51 Stage 1 Lean files (`lean-toolchain`, `lake-manifest.json`, `lakefile.toml`, `ProtocolC.lean` untouched) — comment-stripped Stage 1 closure digest remains **`1ade7b3753b723a789c2ee5ce6cda8c626d97792d8cd697d51f38469643a6e71`**  
**Weakest Load-Bearing Review State (Edition 2):** `Argued` *(ready for Fable Stage 1 `ACCEPT`; Gate D & Stage 2 remain explicitly OPEN)*

---

## 1. Exact Closure of the Final 2 Findings (`FABLE-013` & `FABLE-014`)

| Finding ID | Severity | Exact Closure Applied in `PB-GATE-24` | Verification |
|---|---|---|---|
| **`FABLE-013`** | NON_BLOCKING | Rebuilt `manuscript/main.pdf` cleanly with **3 full passes of `pdflatex -interaction=nonstopmode main.tex`**, refreshed `manuscript/RELEASE_MANIFEST.json` (`21/21` exact bytes + SHA-256; `main.pdf` = `1,161,827` bytes, SHA-256 `963d0453849bae00...`), synchronized EVERY page-count quote (`68` pages) across `PROJECT.md`, `REVIEW_LEDGER.md`, `PB_GATE23_FABLE_STAGE1_CLOSURE_REPORT.md`, `closure_ARTIFACT-INDEX.md`, `closure_CORRECTIONS.md`, and `TB_B_AXIOM_AUDIT_REPORT.md`, and added deterministic Gate C check `verify_manuscript_pdf_refs` in `verify_protocol_c_release_gate.py` (using `pdftotext` when present with pure-Python `zlib` stream fallback) failing closed on any `[?]`/`[?,` or `??`. | `main.log`: **`68` pages**, **`42` TOC entries**, `0` undefined citations, `0` undefined references, `0` rerun warnings, `max_ov = 46.16pt` (`0 > 72pt`). `pdftotext` (`223,543` chars) & `zlib` (`135` streams): **`0` `[?]`, `0` `[?,`, `0` `??`**. Gate C: `manifest=21/21`, `pdf_refs=OK(0[?],0??)`. |
| **`FABLE-014`** | NON_BLOCKING | Hardened Gate B in `verify_protocol_c_release_gate.py`: (1) token-level **`set_option` allowlist** (`ALLOWED_LEAN_OPTIONS = {"maxRecDepth", "maxHeartbeats", "Elab.async", "exponentiation.threshold"}` — strictly resource/elaborator-budget thresholds; `exponentiation.threshold 1024` is used in `R2JoinedCenterAndFiniteLineReceiverRW.lean:217` for `2^988`), rejecting any `set_option` outside the allowlist (including `set_option debug.skipKernelTC true` and multi-line forms); (2) extended `FORBIDDEN_LEAN_RE` with `elab`, `macro`, `macro_rules`, `syntax`, `declare_syntax_cat`; (3) token-level ban on `open [scoped] Lean[.*]` and `import Lean[.*]` (including multi-line forms); (4) added `5` dedicated Mutation 14 + `FABLE-013` regression tests in `test_gate_b_and_d_hardening.py`. | `test_gate_b_and_d_hardening.py` **`29/29` PASS** (`54/54` total unit tests PASS); live Gate B `0` false positives across all `144` Lean files, `3/3` axiom statement-hash match. |

---

## 2. Live Read-Only `.lake` `Lean.collectAxioms` Sweep (`9` New Modules -> `143 / 143` = `11,702` Filtered `.thmInfo`s)

Driver & predicate (`verify_lean_suite.py::check_module_axioms`, read-only on existing `.lake` `.olean`s, `-j 1`, zero compilation): iterates `env.constants.map₁` with `env.getModuleIdxFor? name == some idx` on `.thmInfo` records satisfying `!name.isInternal && !isPrivateName name`.

| # | Module (`closure/protocol_c_lean/ProtocolC/`) | Commit | Trust Boundary | Lines | Filtered `.thmInfo` | Elapsed | SHA-256 (16-hex) | Kernel Axioms Used | Status |
|---:|---|---|---|---:|---:|---:|---|---|---|
| 135 | `D4GeometryBankAssemblyRW.lean` | `a7213417` | **TB-A (Pure `Init`)** | `1,425` | **`72`** | `2.63s` | `c592a0b0cb140b76` | `Classical.choice, Quot.sound, propext` | **PASS** |
| 136 | `R2C6SpectralWildGraphAndID1BridgeRW.lean` | `a7213417` | **TB-A (Pure `Init`)** | `2,416` | **`87`** | `2.71s` | `9e557a03d9c83bd6` | `Classical.choice, Quot.sound, propext` | **PASS** |
| 137 | `CompiledE11RasterScanAccumRW.lean` | `8d12ba66` | **TB-A (Pure `Init`)** | `2,419` | **`33`** | `49.25s` | `b372d241c42ce06e` | `Classical.choice, Quot.sound, propext` | **PASS** |
| 138 | `D4E11ActiveGuardFlatLiftRW.lean` | `3b65e3d6` | **TB-A (Pure `Init`)** | `868` | **`96`** | `2.63s` | `1c60109421350a41` | `Classical.choice, Quot.sound, propext` | **PASS** |
| 139 | `CompiledR2C6SignedWeightAndOrdinaryMassRW.lean` | `54b519d7` | **TB-A (Pure `Init`)** | `1,370` | **`30`** | `2.75s` | `66a60473f38307d4` | `Classical.choice, Quot.sound, propext` | **PASS** |
| 140 | `R2JoinedCenterAndFiniteLineReceiverRW.lean` | `133b92d9` | **TB-A (Pure `Init`)** | `1,176` | **`48`** | `2.49s` | `f7410cea1f641277` | `Classical.choice, Quot.sound, propext` | **PASS** |
| 141 | `R2E11ThreeTrackBudgetUnifierRW.lean` | `9be1ed2d` | **TB-A (Pure `Init`)** | `524` | **`44`** | `2.79s` | `451de36e0633c052` | `Classical.choice, Quot.sound, propext` | **PASS** |
| 142 | `CompiledR2Phase24To26CoresRW.lean` | `72fdbc58` | **TB-A (Pure `Init`)** | `2,994` | **`58`** | `2.59s` | `06ba76feb25f11de` | `Classical.choice, Quot.sound, propext` | **PASS** |
| 143 | `E11DisplacedCentreGlobalE1E3RW.lean` | `8bca695d` | **TB-A (Pure `Init`)** | `2,284` | **`32`** | `2.60s` | `095452b24994cf24` | `Classical.choice, Quot.sound, propext` | **PASS** |

- **Cumulative Live `.lake` Coverage:** **`100%` (`143 / 143`) pushed `ProtocolC/*.lean` modules** (`117` TB-A + `26` TB-B, + `ProtocolC.lean` = **`144` Lean files**, **`193,773` lines**, **`7,745` theorem/lemma decls**) = **`11,702` filtered `.thmInfo`s** (`11,202 + 500`, `0` pending, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom/unexpected).

---

## 3. Final Verification Scorecard (`PB-GATE-24` at `18b853e3`)

- **Hardened Release Gate (`verify_protocol_c_release_gate.py --repo-root . --full-neon-trees --strict-release`):**
  - Gate A1: **PASS** (`files=853`, `hard_leaks=0`, `cache=0`)
  - Gate A2: **PASS** (`refs=0`, `files=0`)
  - Gate B: **PASS** (`lean_files=144`, `lines=193,773`, `thms=7,745`, `TB-A=117`, `TB-B=27`, `forbidden=0`, `axioms=3`, `unexpected_axioms=0`, `stmt_hash_mismatch=0`)
  - Gate C: **PASS** (`bom_checked=850`, `bom=0`, `json_files=252`, `parse_err=0`, `lean_digests=144`, **`manifest=21/21`** on 3-pass rebuilt `68`-page `main.pdf`, **`pdf_refs=OK(0[?],0??)`**, `a2_16getter_ast=MATCH(789a5538)`)
  - Gate D (Dynamic): **OPEN (`4` dynamically detected blockers: `OPEN-CLOSED-ENDPOINT`, `OPEN-KERNEL-AUDIT`, `OPEN-MATHEMATICAL-PREMISES`, `OPEN-OUTSIDE-REVIEW`)** -> **`STRICT_EXIT=2`**
- **Unit & Regression Test Suite (`54 / 54` PASS):**
  - `test_gate_b_and_d_hardening.py`: **`29 / 29` PASS** (all `14` Fable Gate B mutations + allowlisted options positive test + Gate C PDF `[?]`/`??` test + dynamic Gate D & `FABLE-012` positive-path tests).
  - `test_a2_getter_ast_portability.py`: **`6 / 6` PASS**.
  - `ci_workflows/test_protocol_b_ci_scripts.py`: **`19 / 19` PASS**.
