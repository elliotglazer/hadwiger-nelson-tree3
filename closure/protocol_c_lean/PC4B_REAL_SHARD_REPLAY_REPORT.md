# Protocol C — Agent 4b (`PC-4b`) Report: Live Semantic Kernel Replay of Real E11 & R2/B6 Cores, Coupled Length-Certification Interface & Open `NatDed -> RWProof` Accounting (`F-COST-01` / `F-COST-02`)

## 1. Summary, Genuine Semantic Progress & Open Length-Accounting Boundary

`PC-4b` scales up `ProtocolC/VerifiedReplay.lean` with live pure-kernel **semantic** verification (`by rfl` / `by decide` in Lean `4.30.0-rc2`, `Init` ONLY — **ZERO Mathlib**, **ZERO `native_decide`**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO hardcoded paths**) across real closed pure-PA and ACA₀ cores from `closure/e11_spindle_cut/` and `closure/r2_b6_cap_rows/` (`M1d`, `P3-1c`, `P9-1`, plus `--from-json` round-trip formula checking of Astra's `N1` `a2c42d9b...`), provides genuinely coupled `TargetCalculus.RWProof` length-certification theorems (`PB-FIX-06`), and publishes a repo-portable JSON interchange schema (`verified_replay_cert_v1`).

> **Mandatory Honesty Notice (`F-COST-01` `7b3ba6cc` & `F-COST-02` `84ea29ba` — OPEN):**
> 1. **What IS proved here:** `checkDed_sound` semantic validity in the standard model for the replayed native DAGs (`M1d`, `P3-1c`, `P9-1`, cross-track CutDAG, and `--from-json` `N1` `a2c42d9b`), plus coupled length-certification theorems (`certified_rwProof_below_tower_1000`, `certified_rwProof_from_direct_leaf`, `certified_rwProof_from_checked_dag`) whenever an actual typed `TargetCalculus.RWProof` and explicit `rwLen p ≤ oneSidedBound S C W` are supplied.
> 2. **What REMAINS OPEN:** Automatic, length-certified conversion from checked `DedDAG` / `NatDed` derivations into literal typed `TargetCalculus.RWProof` objects (`NatDedToRWCompiler.lean`) is **OPEN**. As Astra formally proved in `Tree3ProtocolReplayLength.lean` (`7b3ba6cc`, `F-COST-01`) and `Tree3ProtocolCostParameters.lean` (`84ea29ba`, `F-COST-02`), neither `VerifiedReplay.dedRWCost` nor the legacy decoupled arithmetic ceiling `shared_dag_unshared_rw_le_tower_1000` (which does not tie `(S, C, W)` to `dag`) bounds literal unshared `TargetCalculus.rwLen`.

| File | Role | Status |
|---|---|---|
| `ProtocolC/RealShardReplay.lean` | Live pure-kernel semantic replay (`checkDed_sound`) of real `M1d` (`81L`), `P3-1c` (`169L`), `P9-1` (`620L`) + cross-track `CutDAG` + coupled `TargetCalculus.RWProof` length theorems (`certified_rwProof_*`, `PB-FIX-06`) + legacy decoupled `shared_dag_unshared_rw_le_tower_1000` (flagged `F-COST-02`) + 2 negative mutations | Compiled (`Init` ONLY, `0` warnings, `0` sorry/native_decide; automatic `DedDAG -> RWProof` compiler **OPEN**) |
| `export_real_shards.py` | Repo-portable untrusted exporter (`PYTHONDONTWRITEBYTECODE=1`, DAG-interning AST pool, supports `--shards` up to 6 cores / `4,038` lines AND `--from-json` for `verified_replay_cert_v1`) | Verified (`ExitCode=0`, tested on default and `--from-json` `N1` `a2c42d9b`) |
| `VERIFIED_REPLAY_SCHEMA.md` | Exact `verified_replay_cert_v1` JSON schema for Astra/external exporters + shared-DAG vs. unshared-RW accounting notes | Complete |
| `ProtocolC/LiveShardChecks.lean` & `export_lean_cert.py` | Updated per Astra (`1102Z`) & `PB-M2`: Shard 4 explicitly labeled as a **structural topology & RW-budget fixture** (indexed `addzero` identities, NOT full mathematical F1 ASTs) and R1 metadata corrected to `< 2^980`, PR rank `87` | Re-verified (`Init` ONLY, `0` warnings) |
| `PC4B_REAL_SHARD_REPLAY_REPORT.md` | This completion & audit report (updated `PB-FIX-06` per Astra `1135Z`) | Complete (explicitly tracks `F-COST-01` & `F-COST-02` as **OPEN**) |

---

## 2. Live Kernel-Verified Real Repository Shards

### A. Checked-in Fast Default Module: `ProtocolC/RealShardReplay.lean` (`< 30s`, `< 800 MB` Peak RSS)

Compiled directly with `lean -j 1` (`4.30.0-rc2`, `Init` ONLY): **`ExitCode=0`, `0` warnings, `21.51 s`, Peak RSS `798.1 MB` (`< 800 MB`)**.

| Shard | Track | Source Function | Native Lines | Exact Root AST SHA-256 | Live Kernel Theorems |
|---|---|---|---:|---|---|
| **`M1d`** | R2 / B6 | `closure/r2_b6_cap_rows/prove_b6_base_v0_106_107_195_discharge.py::prove_m1d_pow2_total_unique_from_history` | `81` | `7bba940a44704977...` | `m1d_pow2_total_unique_kernel_check`, `m1d_pow2_total_unique_valid`, `m1d_unshared_rw_le_tower_1000` |
| **`P3-1c`** | E11 | `closure/e11_spindle_cut/prove_e11_charge_sum_and_translation_cover.py::prove_finite_grid_pigeonhole_core` | `169` | `7eef66c883bbe2df...` | `p3_1c_finite_grid_pigeonhole_kernel_check`, `p3_1c_finite_grid_pigeonhole_valid` |
| **`P9-1`** | E11 | `closure/e11_spindle_cut/prove_e11_side_match_and_birth_join.py::prove_row_major_and_side_match_core` | `620` | `ecd1c75f7777af3f...` | `p9_1_row_major_and_side_match_kernel_check`, `p9_1_row_major_and_side_match_valid`, `p9_1_unshared_rw_le_tower_1000` |
| **Cross-Track CutDAG** | R2 + E11 | Cuts verbatim `M1d` (`81L`) + `P3-1c` (`169L`) syntactically via `checkCutDAG` into `master_assembly_cert` | `255` | closed conjunction | `e11_r2_cross_cut_kernel_check`, `e11_r2_cross_cut_assembled` (`HasClosedBoundedRWProof _ (tower 1000)`) |
| **Negative Mutations** | R2 & E11 | 1-line corruption of `M1d` and `P9-1` (`addzero` → `mulzero`) | — | — | `mut_corrupted_m1d_rejected`, `mut_corrupted_p9_1_rejected` (`= none` by `rfl`) |

Combined with `ProtocolC/LiveShardChecks.lean` (`arith` `72L` + `P10-1` `310L` `fc45c545...` + `multi_cut_pa_bridge`), the checked-in `< 800 MB` modules verify **`1,252` verbatim native lines** of real repo PA proofs live inside Lean's kernel.

### B. Extended On-Demand & `--from-json` Live Kernel Replays Verified During Audit

Using `export_real_shards.py` (`--from-json` / `--shards`), we also live-verified larger real R2/B6 and E11 cores inside Lean `4.30.0-rc2`'s kernel (`ExitCode=0`, `0` warnings, `0` `native_decide`, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`):

| Run Mode | Real Cores Verified Verbatim | Native Lines | Wall Time | Peak RSS | Status |
|---|---|---:|---:|---:|---|
| `--from-json` standalone round-trip | **`N1`** (`a2c42d9b3a6b64cc...`, Astra's canonical B6 cut, `9,011`-node root) | `821` | `20.37 s` | `942.7 MB` | PASS (`ExitCode=0`) |
| `--shards M1d,P3_1c,P9_1,P3_1b` (`-j 1`) | `M1d` (`81L`) + `P3-1c` (`169L`) + `P9-1` (`620L`) + **`P3-1b`** (`676L`, `0ceb5f0c...`) | `1,546` | `47.57 s` | `858.3 MB` | PASS (`ExitCode=0`) |
| `--shards M1d,P9_1,N1` (`-j 1`) | `M1d` (`81L`) + `P9-1` (`620L`) + **`N1`** (`821L`, `a2c42d9b...`) + RW bridge | `1,522` | `41.58 s` | `1,090.6 MB` | PASS (`ExitCode=0`) |
| `--shards M1d,P3_1c,P9_1,P3_1b,N1,Q1` | Above + **`Q1`** (`1,671L`, `6ae53d3b...`, exercises **ACA₀ `comp`**!) | `4,038` | `66.00 s` | `2,302.1 MB` | PASS (`ExitCode=0`) |

---

## 3. Length Accounting Audit (`F-COST-01` & `F-COST-02`) & Coupled `TargetCalculus.RWProof` Interface

`ProtocolC/RealShardReplay.lean` imports `ProtocolC.ReceiptComposition` and `ProtocolC.TargetCalculus` (`Init` ONLY) and separates three distinct layers cleanly:

1. **Legacy Numerical Comparison (Decoupled — NOT a literal `TargetCalculus.rwLen` bound):**
   - `tower_eq_rcTower`: `VerifiedReplay.tower n = ReceiptComposition.tower n`.
   - `dedRWCost_le_linear` & `dedRWCost_le_oneSidedBound`: arithmetic comparison showing `dedRWCost dag ≤ ReceiptComposition.oneSidedBound S C W` under `dag.length ≤ S` and per-step bound `4 * W + 32`.
   - `shared_dag_unshared_rw_le_tower_1000` (and its instantiations `m1d_unshared_rw_le_tower_1000`, `p9_1_unshared_rw_le_tower_1000`): **explicitly flagged under `F-COST-02` (`84ea29ba`, `Tree3ProtocolCostParameters.lean`)** as a decoupled arithmetic ceiling on `(S, C, W)` paired with `checkDed_sound` semantic validity. It does **not** tie `(S, C, W)` to `dag` and does **not** construct a typed `TargetCalculus.RWProof` (so `S = 1, C = W = 0` passes even on `binderDed x` whose shortest typed `RWProof` exceeds `tower 1000`).
2. **Genuinely Coupled Protocol C Length Certification (`PB-FIX-06`):**
   - `certified_rwProof_below_tower_1000`: requires an actual typed `p : TargetCalculus.RWProof Γ` AND an explicit coupling `hLen : TargetCalculus.rwLen p ≤ ReceiptComposition.oneSidedBound S C W` alongside `(hS1, hS, hC, hW, hExp)`, proving BOTH `(∀ env, holdsSequent env Γ)` AND literal `TargetCalculus.rwLen p ≤ tower 1000`.
   - `certified_rwProof_from_direct_leaf`: couples a literal singleton `p : TargetCalculus.RWProof [nnf f .pos]` to a `ReceiptComposition.CertifiedDeriv r` with `rwLen p ≤ oneSidedBound cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth` and `oneSidedBound r.S r.C r.W < tower 978`.
   - `certified_rwProof_from_checked_dag`: combines `checkDed dag = some f` with a compiled typed `p : TargetCalculus.RWProof [nnf g .pos]` and `rwLen p ≤ oneSidedBound S C W`.
3. **Remaining Open Load-Bearing Task (`F-COST-01` & `F-COST-02` — OPEN):**
   - Producing `(p, hLen)` automatically from arbitrary checked native `DedDAG`s (including `M1d`, `P3-1c`, `P9-1`, `N1`, and assembled proofs) requires a verified typed compiler (`NatDedToRWCompiler.lean`) that prices DAG unsharing and unary variable/binder lengths faithfully into `TargetCalculus.rwLen`. Compare Astra's `FrontendRecordedBoundRW.lean` (`8bbcd7c6`), which constructs an explicit typed `TargetCalculus.RWProof` for one frontend dependency (`468198a2`) and verifies its exact literal length `rwLen = 419,853,121` by `rfl`.

---

## 4. Honesty Labeling & R1 Metadata Fix (`LiveShardChecks.lean` / `export_lean_cert.py`)

Addressing Astra (`1102Z`) & `PB-M2` item #1:
- `LiveShardChecks.lean` Shard 4 (`f1_99_plus_r1_dag_cert`, `104` nodes / `192` edges) is now explicitly labeled in code comments and `VERIFIED_REPLAY_SCHEMA.md` as a **structural topology & RW-budget fixture** whose 104 nodes prove indexed `addzero` identities (`f1Term k + 0 = f1Term k`) rather than the actual `10^7`–`10^9`-line mathematical F1 formulas.
- `export_lean_cert.py` R1 metadata is corrected to PR rank `87` and RW ceiling `< 2^980` (`R1-CLOSED-PR-RANK-87-RW-LT-2POW980-4564progs`, `rw_symbols = 1 << 980`).
- Re-verified `LiveShardChecks.lean` (`lean -j 1`): `ExitCode=0`, `0` warnings, `20.19s`, `531.0 MB` Peak RSS, all 25 theorems standard axioms only.

---

## 5. Exact `#print axioms` Output (`ProtocolC/RealShardReplay.lean`)

Every public theorem depends **ONLY** on a subset of `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms):

```text
'ProtocolC.RealShardReplay.m1d_pow2_total_unique_kernel_check' depends on axioms: [propext]
'ProtocolC.RealShardReplay.m1d_pow2_total_unique_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealShardReplay.p3_1c_finite_grid_pigeonhole_kernel_check' depends on axioms: [propext]
'ProtocolC.RealShardReplay.p3_1c_finite_grid_pigeonhole_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealShardReplay.p9_1_row_major_and_side_match_kernel_check' depends on axioms: [propext]
'ProtocolC.RealShardReplay.p9_1_row_major_and_side_match_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealShardReplay.e11_r2_cross_cut_kernel_check' depends on axioms: [propext]
'ProtocolC.RealShardReplay.e11_r2_cross_cut_assembled' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealShardReplay.dedRWCost_le_oneSidedBound' depends on axioms: [propext, Quot.sound]
'ProtocolC.RealShardReplay.shared_dag_unshared_rw_le_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealShardReplay.certified_rwProof_below_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealShardReplay.certified_rwProof_from_direct_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealShardReplay.certified_rwProof_from_checked_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealShardReplay.m1d_unshared_rw_le_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealShardReplay.p9_1_unshared_rw_le_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealShardReplay.mut_corrupted_m1d_rejected' depends on axioms: [propext]
'ProtocolC.RealShardReplay.mut_corrupted_p9_1_rejected' depends on axioms: [propext]
```

And from the `--from-json` round-trip of Astra's `N1` (`a2c42d9b3a6b64cc...`, `821` lines):
```text
'ProtocolC.N1FromJson.n1_astra_b6_a2c42d9b_kernel_check' depends on axioms: [propext]
'ProtocolC.N1FromJson.n1_astra_b6_a2c42d9b_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
```
