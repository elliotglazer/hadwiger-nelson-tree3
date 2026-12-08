# Protocol B/C Live Audit & Fable Stage 1 Remediation Report (`PB-GATE-22`)

**Audit Wave:** `PB-GATE-22` (`2026-12-07`)  
**Repository Snapshot (`main`):** `c216c092` (`127` `ProtocolC/*.lean` modules + root `ProtocolC.lean` = **`128` Lean files**, **`159,075` lines**, **`6,157` theorem/lemma declarations**, `68`-page rebuilt `manuscript/main.pdf` incl. `43804efe` Fable fixes + `c216c092` Lemma 7.6(i) scope clarification, `manuscript/RELEASE_MANIFEST.json` **`21 / 21` PASS**)  
**Cross-Branch Evidence Crosswalk:** branch **`codex/transfer-20261206`**, crosswalk index commit **`926a816bbe1c6de220500c8e8e9d88ef1fdb40d0`** (`unit-distance-cutoff/tree3-review-transfer-evidence.json`, SHA-256 `8694953790e0886b787b6e6d595651be9ca0588fd932d50b2d020aadad3ead4a`), fixed evidence revision **`cb577b046791595f76c965441e3600f6d02d7b20`** (subsequent `codex/transfer-20261206` progress at `4478a7a2` & `9551be75` logged in Section 4)  
**Lean Toolchain:** `leanprover/lean4:v4.30.0-rc2` (`Init` for TB-A; Mathlib `5450b53e5ddc75d46418fabb605edbf36bd0beb6` for TB-B)  
**Weakest Load-Bearing Review State (Edition 2):** `Argued` *(Fable Stage 1 retest pending after complete `FABLE-001`–`FABLE-011` remediation; Gate D & Stage 2 remain explicitly OPEN)*

---

## 1. Complete `FABLE-001`–`FABLE-011` Stage 1 Remediation Matrix

Fable (Anthropic, third independent model family) completed Stage 1 outside review on `983465d2`/`a10cdfa7`, confirming **ZERO defects in the zero-contract Lean 4 + Mathlib bridge** (`124/124` clean-room build pass, `776/776` `#print axioms` clean, independent Python serializer reproducing `6f73d38e`, `628023bb`, `3d7ade98`, faithful `TREE3` & published axioms) and returning `REJECT` solely on `FABLE-001` (`BLOCKING`) and `FABLE-002`–`FABLE-011` (`NON_BLOCKING`). Every single finding has now been closed across Part 1 (`43804efe`) and Part 2 (`PB-GATE-22`):

| Finding ID | Severity | Part / Commit | Exact Remediation Applied |
|---|---|---|---|
| **`FABLE-001`** | **BLOCKING** | `43804efe` + `PB-GATE-22` | Restored OpenAI, *"The Euclidean plane is not five-colorable"* (23 September 2026; released 6 October 2026; bundled archive `unit_distance_extraction_handoff_2026-11-28.zip` SHA-256 `bef09645eef90a97...`, member `sources/openai/build_snapshot/main.tex` SHA-256 `d18d92cbe8e4b8ba...`; review status: unreviewed preprint / source proof adapted for extraction, **NOT** a Lean axiom) in `manuscript/main.tex`, Abstract, Section 4 (`sec_b1_b6.{tex,md}`, `manuscript.md`, rebuilt `67`-page `main.pdf`, refreshed `21/21` `RELEASE_MANIFEST.json`), `PROTOCOL_C_ASSUMPTIONS.md` (`LIT-06`/`NONPUB-05`), `BLIND_DEPENDENCY_RECONSTRUCTION.md` (`EXT-09`), `MANUSCRIPT_ERRATA_PATCH_PLAN.md`, `closure_CORRECTIONS.md` (`C-09`/`C-30`), and `REVIEW_LEDGER.md` (`SRC-11` + corrected `F-LIT-03` disposition). |
| **`FABLE-002`** | NON_BLOCKING | `43804efe` + `PB-GATE-22` | Fixed all `5` bibliography titles (`fom271`, `fom272`, `fom273`, `fom273reply`, and `ar2012` LNCS 7318 pp. 1–10 *"Ordinal analysis and the infinite Ramsey theorem"*) in `manuscript/main.tex` / `main.pdf` and updated `REVIEW_LEDGER.md` (`SRC-05`, `F-LIT-04`). |
| **`FABLE-003`** | NON_BLOCKING | `PB-GATE-22` | Live-probed all `4` newly landed `.olean`s since `PB-GATE-21` (`+207` live kernel `thmInfo`s) -> **`100%` (`127 / 127`)** pushed `ProtocolC/*.lean` (+ `ProtocolC.lean` = `128` Lean files, `159,075` lines, `6,157` decls) = **`10,495` live kernel `thmInfo`s** (`0` pending). Regenerated `PB_GATE22_LIVE_AUDIT_REPORT.md`, `TB_B_AXIOM_AUDIT_CERTIFICATE.json`, `TB_B_AXIOM_AUDIT_REPORT.md`, `PROTOCOL_C_GATE_SNAPSHOT.md` (`manifest=21/21 PASS`), `closure_ARTIFACT-INDEX.md` (`128` files), `PROJECT.md` (`67`-page PDF), and `REVIEW_LEDGER.md` (`F-MANIFEST-21 = RESOLVED`) synchronized to `43804efe`. |
| **`FABLE-004`** | NON_BLOCKING | `43804efe` + `PB-GATE-22` | Replaced hard-coded `OPEN_RELEASE_GATES` + unconditional `return 2` in `verify_protocol_c_release_gate.py` with dynamic repository-state `evaluate_gate_d(...)` (removing stale `OPEN-A2-WIRING` & `OPEN-F-COST`, dynamically returning `0` under `--strict-release` iff 0 blockers remain, else `2`; verified by unit tests for both exit `2` and exit `0`). Removed stale A2-wiring text from `main.tex` Abstract (`43804efe`) and stale `n(4)`/two-contract text from `release_docs/AGENTS.md` (`PB-GATE-22`). |
| **`FABLE-005`** | NON_BLOCKING | `PB-GATE-22` | Hardened Gate B in `verify_protocol_c_release_gate.py`: recursive `rglob("*.lean")`, comment/string/char-literal-stripping Lean 4 lexer detecting EVERY `axiom` keyword token (`@[simp] axiom`, newline before name, `«quoted»`, Unicode-initial), forbidden `+native` (`by decide +native`), removed undeclared `PublishedAssumptions.friedman_2001_n3_lower_bound`, exact SHA-256 pinning of all `3` normalized axiom statements (`ALLOWED_AXIOM_STATEMENT_SHA256`), optional `--run-kernel-audit` flag invoking `verify_lean_suite.py`, and `13` regression tests in `test_gate_b_and_d_hardening.py` (wired into `ci_workflows/protocol_c_ci.yml`) proving all `7` bypasses + `2` spoofing vectors are rejected. |
| **`FABLE-006`** | NON_BLOCKING | `PB-GATE-22` | Updated `PROJECT.md` and `REVIEW_LEDGER.md` to state honestly that `closure/protocol_b_release/ci_workflows/` holds **staged** workflow templates (NOT yet installed under `.github/workflows/`), and that commits are currently pushed directly with asynchronous cross-family review conducted via the relay mailboxes (`codex/neon-relay` & `fable/review-relay`). |
| **`FABLE-007`** | NON_BLOCKING | `43804efe` + `PB-GATE-22` | Embedded explicit branch **`codex/transfer-20261206`**, crosswalk index commit **`926a816bbe1c6de220500c8e8e9d88ef1fdb40d0`** (`unit-distance-cutoff/tree3-review-transfer-evidence.json`, SHA-256 `8694953790e0886b...`), and fixed evidence revision **`cb577b046791595f76c965441e3600f6d02d7b20`** with exact relative paths for every cited Astra file in `REVIEW_LEDGER.md`, `PB_GATE22_LIVE_AUDIT_REPORT.md`, and `sec_f1_f4_assembly_and_tree3.{tex,md}` (`43804efe`). |
| **`FABLE-008`** | NON_BLOCKING | `43804efe` | Updated docstrings in `UnconditionalMathlibEndToEnd.lean` and `A2Discharged.lean` to state explicitly that every theorem is conditional on supplying the closed proof object `p` (zero open contracts, conditional on `p`). |
| **`FABLE-009`** | NON_BLOCKING | `43804efe` | Replaced `"only two open target-calculus serialization interfaces"` with `"open premises"` in Section 8 (`sec_f1_f4_assembly_and_tree3.{tex,md}`, `manuscript.md`, `main.pdf`). |
| **`FABLE-010`** | NON_BLOCKING | `PB-GATE-22` | Added explicit load-bearing rows **`LB-11`** (`HadwigerNelsonClassicalBounds.lean`), **`LB-12`** (`SemanticGlue.lean`), **`LB-13`** (`TargetFormulaSHA256Full.lean`), and **`LB-14`** (`AlgebraicPlaneSubgraphCorollary.lean`) to `REVIEW_LEDGER.md`. |
| **`FABLE-011`** | NON_BLOCKING | `43804efe` | Updated `ThreeLetterCombBridge.lean` `n(3)` provenance docstring (removing the `"Theorem 6.8 / 6.9"` flag and citing Friedman 2001 *JCT-A* **95**(1):102–144, DOI `10.1006/jcta.2000.3154`, preprint Theorem 6.8, and Dougherty computer investigation disclosure). |

---

## 2. Live Read-Only `.lake` `Lean.collectAxioms` Sweep (`4` Newly Landed Modules -> `127 / 127` = `10,495` Kernel `thmInfo`s)

All `4` newly landed `ProtocolC/*.lean` modules since `PB-GATE-21` (`93859860`, `123/123` = `10,288`k) were live-audited read-only from precompiled `.lake` `.olean`s via `Lean.collectAxioms` (`-j 1`, zero compilation):

| # | Module (`closure/protocol_c_lean/ProtocolC/`) | Commit | Trust Boundary | Lines | Public Thms | Live Kernel `thmInfo` | Elapsed | SHA-256 (16-hex) | Kernel Axioms Used | Status |
|---:|---|---|---|---:|---:|---:|---:|---|---|---|
| 124 | `CompiledR2HistoryAndGuardsRW.lean` | `0a461dd8` | **TB-A (Pure `Init`)** | `5,616` | `32` | **`32`** | `45.85s` | `d681e840c184eb59` | `Classical.choice, Quot.sound, propext` | **PASS** |
| 125 | `D4AndE11BudgetInequalitiesRW.lean` | `d0637658` | **TB-A (Pure `Init`)** | `3,648` | `18` | **`39`** | `2.18s` | `db958abf2cf65b01` | `Classical.choice, Quot.sound, propext` | **PASS** |
| 126 | `D4GeometryScanBlockRW.lean` | `7c91a1c0` | **TB-A (Pure `Init`)** | `2,001` | `36` | **`51`** | `2.24s` | `44c63e19998ae01d` | `Classical.choice, Quot.sound, propext` | **PASS** |
| 127 | `E8BareSquareNoPathRW.lean` | `46a8d669` | **TB-A (Pure `Init`)** | `3,587` | `47` | **`85`** | `2.18s` | `6d629dca4c6e6af6` | `Classical.choice, Quot.sound, propext` | **PASS** |

- **Wave `PB-GATE-22` Subtotal:** `4 / 4` TB-A modules, `14,852` lines, **`+207` filtered non-internal/non-private `.thmInfo`s**, `0` forbidden hits, `0` unexpected hits.
- **Scope Note on `E8BareSquareNoPathRW.lean` (`46a8d669`, `5.83 MB < 2^27`):** Places `square => exists 10 geometry witnesses` in its antecedent (arithmetic closure only; does NOT by itself supply those 10 witnesses for an actual colouring).
- **Exact Counting-Definition Disclosure (`FABLE-003` + Astra `1745Z` Catch):**
  - **Driver & Exact Predicate:** All incremental sweeps (`PB-GATE-09`–`PB-GATE-22`) use `closure/protocol_c_lean/verify_lean_suite.py::check_module_axioms`, which iterates `env.constants.map₁` where `env.getModuleIdxFor? name == some idx` and audits every `.thmInfo` satisfying **`!name.isInternal && !isPrivateName name`** via `Lean.collectAxioms` (i.e., **filtered public non-internal/non-private module-owned `.thmInfo` declarations**, NOT an unfiltered count of every `env.getModuleFor?` constant!).
  - **Reconciliation with Historical Baseline & Unfiltered Walks:** Under this filtered driver, cumulative coverage across **`100%` (`127 / 127`)** pushed `ProtocolC/*.lean` modules (`101` TB-A + `26` TB-B, + `ProtocolC.lean` = `128` Lean files, `159,075` lines, `6,157` decls) is **`10,495` audited `.thmInfo` declarations** (`10,288 + 207`, `0` pending, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom/unexpected axioms). Historical `TB_A_AXIOM_AUDIT_CERTIFICATE.json` used an earlier pre-`verify_lean_suite` probe that included `3` extra auxiliary entries on `A2ControlledDescent` (`581` vs `578` strict `!isInternal && !isPrivateName`). By comparison, Astra's `1745Z` **unfiltered** `env.getModuleFor?` + `Lean.collectAxioms` walk across the 35-module closure of `UnconditionalMathlibEndToEnd` alone audited **`17,333` distinct module-owned constants (`12,365` unfiltered `.thmInfo` records, including `1,214` unfiltered `.thmInfo`s on `A2ControlledDescent`) with ZERO unexpected axioms**.

---

## 3. Hardened Gate B Axiom Statement SHA-256 Pins (`FABLE-005`)

Every non-comment `axiom` token across `closure/protocol_c_lean/ProtocolC/**/*.lean` (recursive) is checked against both the exact relative-path allowlist and the exact SHA-256 of its whitespace-normalized Lean 4 statement:

| Exact Relative Path (`ProtocolC/`) | Axiom Name | Pinned Statement SHA-256 (64-hex) | Verified on `43804efe` |
|---|---|---|---|
| `PublishedAssumptions.lean` | `kruskal_tree_theorem_1960` | `b6ceff22f0cd17bc01895fe5bf0e236ff83cef41370513644549df454323a2f9` | **MATCH** |
| `PublishedAssumptions.lean` | `friedman_2001_n4_lower_bound` *(quarantined legacy, unused on headline)* | `36c421de1fc57d5b5c783e93f7fe52ce962211c91a6d68083f64537e333a5ca0` | **MATCH** |
| `ThreeLetterCombBridge.lean` | `friedman_2001_n3_lower_bound` | `372bd274a48593fc605c84de439d1864b266f9b9089b411af19b182d9990b5ae` | **MATCH** |

---

## 4. Cross-Branch Evidence Crosswalk (`codex/transfer-20261206`, `FABLE-007`)

All non-`main` Astra evidence files cited across `REVIEW_LEDGER.md`, `PROJECT.md`, and `manuscript/sections/sec_f1_f4_assembly_and_tree3.{tex,md}` live on branch **`codex/transfer-20261206`**, indexed by **`unit-distance-cutoff/tree3-review-transfer-evidence.json`** at commit **`926a816bbe1c6de220500c8e8e9d88ef1fdb40d0`** (SHA-256 `8694953790e0886b787b6e6d595651be9ca0588fd932d50b2d020aadad3ead4a`), pinned to fixed evidence revision **`cb577b046791595f76c965441e3600f6d02d7b20`** (`31` verified paths including `unit-distance-cutoff/tree3-neon-euclidean-cross-review.json` `0774cd65...`, `unit-distance-cutoff/tree3-neon-extraction-cross-review.json` `bf35125c...`, `unit-distance-cutoff/Tree3ThreeLetterStartup.lean` `e76b815b...`, `unit-distance-cutoff/frontend-transfer/FrontendAllMachinePriced.lean` `d0951e82...`, `unit-distance-cutoff/Tree3ProtocolReplayLength.lean` `8280b0cf...`, `unit-distance-cutoff/Tree3ProtocolCostParameters.lean` `497c7b77...`, `unit-distance-cutoff/Tree3GramPhase16P2.lean` `be9c524e...`, `unit-distance-cutoff/tree3-d4-incoming-penalty-means.json` `593b30da...`, `unit-distance-cutoff/tree3-gram-l2-six-ports.json` `4cdb73d7...`, `unit-distance-cutoff/tree3-d4-r2-seeded-calibration.json` `dd594693...`, and `unit-distance-cutoff/tree3-stage-seed-literal-rw/OfficialCompiler/ScratchIncrement*.json`). Subsequent `codex/transfer-20261206` commits logged for continuity: **`4478a7a2`** (direct W8 grade selection & compact Cantor binary law: `unit-distance-cutoff/Tree3D4R2{CantorLaw,DirectGradeWinner}.lean`, `tree3-d4-cantor-law.json`, `tree3-d4-direct-w8-winner.json`) and **`9551be75`** (same-centre sector checks & native proof receipts: `unit-distance-cutoff/Tree3E11D4*.lean`, `Tree3D4W8*.lean`, `Tree3JoinedGenerator*.lean`, `cutoff-e11-phase10-finite-sector-suppliers.md`, `tree3-stage-seed-literal-rw/OfficialCompiler/SeedNonzeroSource.json`).

---

## 5. Verification Summary (`c216c092` + Hardened Gate & `38 / 38` Unit Tests)

- **Hardened Release Gate (`verify_protocol_c_release_gate.py --full-neon-trees --strict-release` on `c216c092`):**
  - Gate A1: **PASS** (`files=798`, `hard_leaks=0`, `cache=0`)
  - Gate A2: **PASS** (`refs=0`, `files=0`)
  - Gate B: **PASS** (`lean_files=128`, `lines=159,075`, `thms=6,157`, `TB-A=101`, `TB-B=27`, `forbidden=0`, `axioms=3`, `unexpected_axioms=0`, `stmt_hash_mismatch=0`)
  - Gate C: **PASS** (`bom_checked=795`, `bom=0`, `json_files=235`, `parse_err=0`, `lean_digests=128`, **`manifest=21/21`** on `68`-page `main.pdf`, `a2_16getter_ast=MATCH(789a5538)`)
  - Gate D (Dynamic): **OPEN (`3` dynamically detected blockers)** -> **`STRICT_EXIT=2`**
- **Unit & Regression Test Suite (`38 / 38` PASS):**
  - `test_gate_b_and_d_hardening.py -v`: **`13 / 13` PASS** (all `7` Fable Gate B bypasses + `2` spoofing vectors + comments/strings/chars + dynamic Gate D exit `2` and exit `0`).
  - `test_a2_getter_ast_portability.py --repo-root . -v`: **`6 / 6` PASS**.
  - `ci_workflows/test_protocol_b_ci_scripts.py -v`: **`19 / 19` PASS**.
