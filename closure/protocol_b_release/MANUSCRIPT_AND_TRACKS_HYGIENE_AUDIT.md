# Pre-Release Hygiene Audit: `manuscript/`, `neon_tracks/`, & Gate A2 `closure/` Cleanup (`PB-GATE-02`)

**Mode:** Strictly read-only audit on frozen `manuscript/` and `neon_tracks/`; surgical Gate A2 hygiene cleanup completed on `18` static files under `closure/` (`62 -> 0` legacy internal staging/mirror name references).

---

## 1. Executive Scorecard

| Tree Audited | Total Files | Text / JSON Files | `__pycache__` / `.pyc` | BOM / Invalid JSON | Workstation / URI Hard Leaks | Internal-Macro / Staging Name Refs | Status |
|---|---:|---:|---:|---:|---:|---:|---|
| **`closure/` (post-`PB-GATE-02` cleanup)** | — | all `closure/` shards | **0** | **0 / 0** | **0** | **0** *(cleaned `62 -> 0` across 18 files)* | **GREEN (Gate A1 = 0, Gate A2 = 0)** |
| **`manuscript/` (read-only audit)** | `23` | `21` / `1` | **0** | **`1` BOM / `0` parse** | **`1` file (`3` lines)** | **`3` files (`20` lines, `ASTRA_UDC`)** | **ACTION REQUIRED (staged for atomic rebuild)** |
| **`neon_tracks/` (read-only audit)** | `83` | `83` / `10` | **0** | **0 / 0** | **`61` files (`195` lines)** | **`13` files (`ASTRA_UDC`)** | **ACTION REQUIRED (pre-release portability pass)** |

---

## 2. Read-Only Audit of `manuscript/` (`23` Files)

1. **Bytecode & JSON Integrity:**
   - `__pycache__` / `.pyc`: **`0`**.
   - **UTF-8 BOM JSON (`1` finding — `PB-M2-m01`):** `manuscript/RELEASE_MANIFEST.json` begins with a UTF-8 BOM (`0xEF 0xBB 0xBF`). Must be regenerated as strict UTF-8 without BOM during the atomic rebuild.
2. **Workstation / Agent-Directory Hard Leaks (`1` file, `3` lines — `PB-M2-M02`):**
   - `manuscript/GATE_RESULT.md` lines **7, 17, and 19** contain local workstation toolchain/cache paths and agent workspace paths (and line 4 records an internal agent UUID).
3. **Stale Substantive Claims in `manuscript/GATE_RESULT.md` (`PB-M2-M02`):**
   - **Line 3, 59, 63:** Still lists **`R1` (`B1-03`) as OPEN** (`explicit OPEN target-calculus serialization interfaces R1, R2, E11-05`), whereas `R1` is now formally **CLOSED** (`0` open proof assumptions, PR rank `87`, `2,909,950,679,170` sequents, `< 2^154` ordered, `< 2^980` RW, `< 2^982` flat).
   - **Line 59:** Lists stale `B1-03` counts (`ord = 1,080,089,870,898,996,045,927,373,681`, `963`-bit RW, `965`-bit flat).
   - **Line 63:** Lists stale `raw_assembled_ordered = 641,232,128...` (`119` bits) instead of closed R1's `154`-bit ordered total (`< 2^154`).
   - **Lines 39–47:** Recorded file sizes & SHA-256 digests (`main.tex` `5,381` B vs current `5,507` B; `main.pdf` `1,143,856` B vs current `1,144,244` B; `sec_b1_b6`, `sec_f1_f4`) predate the post-R1 manuscript update and must be refreshed atomically alongside `RELEASE_MANIFEST.json`.
4. **Placeholder Path Macros (`3` files, `20` lines):**
   - `manuscript/sections/sec_e1_e11_geometry_and_spindle.md` (lines `91, 92, 94, 95, 103–106`), `sec_e1_e11_geometry_and_spindle.tex` (lines `171–174`, plus lines `158–162`), and compiled `manuscript/manuscript.md` (lines `886, 887, 889, 890, 898–901`) use the shorthand prefix `ASTRA_UDC/` instead of repo-relative `unit-distance-cutoff/`. Normalize to `unit-distance-cutoff/` during the atomic rebuild (see `MANUSCRIPT_ERRATA_PATCH_PLAN.md`).

---

## 3. Read-Only Audit of `neon_tracks/` (`83` Files)

1. **Bytecode & JSON Integrity:**
   - `__pycache__` / `.pyc`: **`0`**.
   - JSON files (`10/10`): **`0` BOM errors, `0` parse errors** (100% strict UTF-8 no-BOM valid JSON).
2. **Workstation / Agent-Directory Hard Leaks (`61 / 83` files, `195` lines total):**
   - Almost all legacy scripts, charters, handoffs, and metadata JSONs in `neon_tracks/` still embed absolute local workstation/agent paths (inherited from the original Objective 2 frozen snapshot before repo-relative discovery was standardized across `closure/`).
   - **Breakdown by directory:**

| Directory (`neon_tracks/...`) | Files w/ Hard Leaks | Matching Lines | Affected Files |
|---|---:|---:|---|
| `(root)` | `7` | `79` | `BOUNDARY_AND_RELAY_AUDIT.md`, `README.md`, `VERIFICATION_MATRIX.md`, `a2_nat_bi_extractor.py`, `dependency_graph.json` (`56` lines!), `verify_end_to_end_tree3.py`, `verify_objective2.py` |
| `tests_acceptance/` | `2` | `8` | `test_hadwiger_acceptance.py`, `test_objective2_acceptance.py` |
| `tests_challenger/` | `7` | `15` | `challenge_{a2_a4,b1_b6_e5_e10,c1_d4,c8_e1_e4,e11,end_to_end_tree3,objective2}.py` |
| `track_01_a2/` | `7` | `19` | `AUDIT_OVERNIGHT_RELAY.md`, `HANDOFF.md`, `INDEPENDENT_VERIFICATION.md`, `audit_r1_local_correctness.py`, `audit_r2_lifetime_and_startup.py`, `verify_a2_extractor.py`, `verify_overnight_witness_272_273.py` |
| `track_02_a3_a4/` | `4` | `6` | `CHARTER.md`, `HANDOFF.md`, `audit_a3_a4_bounds.py`, `emit_a4_cut_ca_pool.py` |
| `track_03_b1_b3/` | `4` | `5` | `CHARTER.md`, `derivation_package.json`, `price_b1_b3_derivations.py`, `verify_b1_b3.py` |
| `track_04_b4_b6/` | `4` | `9` | `CHARTER.md`, `HANDOFF.md`, `derivation_package.json`, `price_b4_b6_derivations.py` |
| `track_05_c1_c4/` | `4` | `7` | `CHARTER.md`, `HANDOFF.md`, `price_c2_c4_derivations.py`, `verify_c1_c4.py` |
| `track_06_c5_c9/` | `5` | `16` | `CHARTER.md`, `HANDOFF.md`, `audit_c5_c9_inequalities.py`, `derivation_package.json`, `price_c5_c9_derivations.py` |
| `track_07_d1_d4/` | `4` | `4` | `CHARTER.md`, `HANDOFF.md`, `derivation_package.json`, `price_d1_d4_derivations.py` |
| `track_08_e1_e4/` | `2` | `3` | `CHARTER.md`, `HANDOFF.md` |
| `track_09_e5_e10/` | `6` | `15` | `CHARTER.md`, `HANDOFF.md`, `REPORT.md`, `derivation_package.json`, `price_e5_e10_derivations.py`, `verify_e5_e10.py` |
| `track_10_e11_f/` | `5` | `9` | `CHARTER.md`, `HANDOFF.md`, `assemble_f1_f4_tree3.py`, `price_e11_derivations.py`, `verify_e11_f.py` |
| **Total `neon_tracks/`** | **`61`** | **`195`** | **Pre-release portability refactor required (repo-root discovery via `Path(__file__).resolve()`)** |

3. **Recommended Remediation Order for `neon_tracks/` (Post-Freeze / Pre-Public-Release):**
   - Replace hardcoded path constants in the `30` Python scripts under `neon_tracks/` with a shared repo-root-first resolver (`Path(__file__).resolve()` + optional `ASTRA_UNIT_DISTANCE_CUTOFF` env var), preserving `a2_nat_bi_extractor.py`'s `16`-getter AST hash (`789a5538...`) intact (note: only lines 27 and 2092 of `a2_nat_bi_extractor.py` — outside the 16 getter functions — carry hardcoded defaults).
   - Strip absolute paths from `dependency_graph.json` (`56` lines) and the `5` track `derivation_package.json` metadata headers, plus the `25` Markdown charters/handoffs/audits, then re-run Gate 1 acceptance tests (`verify_objective2.py`, `test_objective2_acceptance`, `verify_end_to_end_tree3.py`, `test_hadwiger_acceptance`).

---

## 4. Completed Gate A2 Cleanup Manifest (`18` Files in `closure/`, `62 -> 0` Refs)

All `18` static files under `closure/` flagged by `verify_protocol_c_release_gate.py` Gate A2 have been sanitized cleanly (zero `.lean` files modified, zero R2/E11 proof JSON receipts modified, `10/10` `.py` files verified by `ast.parse` + `compile`, `1/1` audit JSON verified strict UTF-8 no-BOM):

| # | Relative Path (`closure/...`) | Gate A2 Before | Gate A2 After | Gate A1 | Verification |
|---:|---|---:|---:|---:|---|
| 1 | `protocol_b_release/ASSEMBLED_PROOF_REVIEW.md` | 15 | **0** | 0 | Clean repo-relative & branch names |
| 2 | `protocol_b_release/PB_FIX_02_SUMMARY.md` | 1 | **0** | 0 | Clean branch ref (`codex/transfer-20261206`) |
| 3 | `protocol_b_release/PB_M2_REMEDIATION_DOSSIER.md` | 1 | **0** | 0 | Clean branch ref (`codex/transfer-20261206`) |
| 4 | `protocol_b_release/assembled_proof_consistency.json` | 18 | **0** | 0 | Strict UTF-8 no-BOM `json.loads` PASS |
| 5 | `protocol_b_release/audit_r1_closed_pr_rank_clean.py` | 1 | **0** | 0 | `ast.parse` + `compile` PASS |
| 6 | `protocol_b_release/ci_workflows/protocol_c_ci.yml` | 3 | **0** | 0 | Env var aligned to `PROTOCOL_C_ASTRA_CUTOFF` |
| 7 | `protocol_b_release/verify_all_closure_hygiene.py` | 1 | **0** | 0 | `ast.parse` + `compile` PASS |
| 8 | `protocol_c_lean/PROTOCOL_C_ASSUMPTIONS.md` | 1 | **0** | 0 | Clean branch ref (`codex/transfer-20261206`) |
| 9 | `protocol_c_lean/export_lean_cert.py` | 3 | **0** | 0 | `ast.parse` + `compile` PASS |
| 10 | `protocol_c_lean/export_real_shards.py` | 2 | **0** | 0 | `ast.parse` + `compile` PASS |
| 11 | `protocol_c_lean/native_decide_audit/NATIVE_DECIDE_AUDIT.md` | 2 | **0** | 0 | Env var aligned to `PROTOCOL_C_ASTRA_CUTOFF` |
| 12 | `protocol_c_lean/native_decide_audit/audit_lean_axioms_and_native_decide.py` | 5 | **0** | 0 | `ast.parse` + `compile` PASS |
| 13 | `r2_b6_cap_rows/PHASE15_SUMMARY.md` | 1 | **0** | 0 | Clean `origin/main` wording |
| 14 | `r2_b6_cap_rows/audit_b6_ec53ddab_196_199_interface_map.py` | 1 | **0** | 0 | `ast.parse` + `compile` PASS |
| 15 | `r2_b6_cap_rows/prove_b6_consume_a2c42d9b_and_expose_107_195.py` | 3 | **0** | 0 | `ast.parse` + `compile` PASS |
| 16 | `r2_b6_cap_rows/prove_b6_dispatched_open_iff_and_gram_digits.py` | 2 | **0** | 0 | `ast.parse` + `compile` PASS |
| 17 | `r2_b6_cap_rows/prove_b6_extend_reconnect_4cols_84_110_177_187.py` | 1 | **0** | 0 | `ast.parse` + `compile` PASS |
| 18 | `r2_b6_cap_rows/prove_b6_ranks_106_156_upstream_model.py` | 1 | **0** | 0 | `ast.parse` + `compile` PASS |
| **Total** | **`18` cleaned files** | **`62`** | **`0`** | **`0`** | **100% Gate A1 = 0 & Gate A2 = 0** |
