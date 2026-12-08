# External Referee & Reproduction Guide (`REPRODUCE.md`)

This guide provides self-contained, repo-relative commands to independently reproduce every deterministic verification gate, Lean 4 kernel axiom audit, Protocol B CI security test, native proof-shard replay, and manuscript PDF build from the repository root.

> **Honest Scope Statement (Edition 2 Protocol B / C):** The unconditional `TREE(3)` upper bound for a finite six-chromatic unit-distance graph on $(\mathbb{R}_{\mathrm{alg}})^2$ remains **OPEN** (weakest load-bearing review state: `Argued`). All deterministic hygiene, manifest, Lean 4 axiom, and component proof-subtotal gates (`<= e_27 << e_1000`) are reproducible and **GREEN**; remaining open mathematical, compiler, and review boundaries are listed explicitly in Section 6 below.

---

## Prerequisites

- **Python 3.12+** (pure standard library only; always run with `PYTHONDONTWRITEBYTECODE=1` and `python3 -B` to keep the tree free of `__pycache__`/`.pyc`).
- **Lean 4** pinned via `closure/protocol_c_lean/lean-toolchain` (`leanprover/lean4:v4.30.0-rc2`) and `lake` (optional Mathlib prebuilt cache via `lake exe cache get` inside `closure/protocol_c_lean/`).
- **TeX Live / MiKTeX (`pdflatex` + `pdftotext`)** for rebuilding `manuscript/main.pdf`.

All commands below assume the working directory is the **repository root** (`.`).

---

## 1. Full 3-Tree Deterministic Release-Gate Audit (Gates A1, A2, B, C, D)

Verifies across all three Neon-owned trees (`closure/`, `neon_tracks/`, `manuscript/`):
- **Gate A1:** `0` workstation/user-home/URI/UUID path leaks and `0` `__pycache__`/`.pyc`.
- **Gate A2:** `0` internal staging/mirror/relay directory references.
- **Gate B:** Comment- & string-aware Lean 4 static scan (`0` `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `ofReduceBool`, `trustCompiler`), exact Trust Boundary A (`Init`) vs. B (`Mathlib`) partition, and strict peer-reviewed published-axiom allowlist.
- **Gate C:** `0` UTF-8 BOMs across all `.json`/`.py`/`.md`/`.tex`/`.lean` files, `100%` RFC 8259 JSON validity, `21/21` exact `bytes` & `sha256` match against `manuscript/RELEASE_MANIFEST.json`, and CPython-portable `canonical_ast_dump` (independent of CPython 3.12+ empty-list `type_params=[]` / default-`None` AST fields) verifying `neon_tracks/a2_nat_bi_extractor.py` 16-getter AST SHA-256 `789a553871ab46b0c0f5b2a961d392f5e17fe75bdeedfca5d64db0e982fbf10f` + inline single-integer operand mutation rejection (`53516c82...`).

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B \
  closure/protocol_b_release/verify_protocol_c_release_gate.py \
  --repo-root . --audit-only --full-neon-trees
```

*(Expected exit code: `0`; all 4 deterministic Gates A1, A2, B, C print `PASS`, while Gate D transparently reports open release blockers.)*

---

## 2. Deterministic SHA-256 Checksum Generation & Verification (`SHA256SUMS`)

Generate a canonical sorted POSIX-path `sha256sum` manifest covering all tracked release artifacts across `closure/`, `neon_tracks/`, and `manuscript/`, then verify bit-for-bit integrity (including `--strict-extra` to detect unexpected files):

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B \
  closure/protocol_b_release/generate_release_checksums.py \
  --repo-root . --generate --output /tmp/RELEASE_SHA256SUMS.txt

PYTHONDONTWRITEBYTECODE=1 python3 -B \
  closure/protocol_b_release/generate_release_checksums.py \
  --repo-root . --verify /tmp/RELEASE_SHA256SUMS.txt --strict-extra
```

---

## 3. Lean 4 Protocol C Topological Check & Live Kernel `Lean.collectAxioms` Audit

### 3.1 Inspect Topological Build Order & Trust Boundaries (Zero Build Required)

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B \
  closure/protocol_c_lean/verify_lean_suite.py --list-topo
```

*(Asserts `0` import cycles across all `82+` `ProtocolC/*.lean` modules and prints exact Trust Boundary A pure-`Init` vs. Trust Boundary B `Mathlib` membership.)*

### 3.2 Targeted RAM-Safe (`-j 1`) Verification Across TB-A and TB-B

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B \
  closure/protocol_c_lean/verify_lean_suite.py \
  --only BesselInequalityAndGridRecoverySTD,ChebyshevAndWalshFourierArith,CanonicalBinderCompression
```

### 3.3 Full Suite Kernel `Lean.collectAxioms` Reproduction (`7,879` Kernel Theorems Across `82/82` Modules)

If `.olean`s are not yet built on a fresh checkout, first fetch Mathlib cache and build once inside `closure/protocol_c_lean/`:

```sh
(cd closure/protocol_c_lean && lake exe cache get && lake build ProtocolC ProtocolC.StandardMathlibStatement)
```

Then run the sequential `-j 1` kernel axiom audit across **every** TB-A and TB-B module (reproducing `TB_A_AXIOM_AUDIT_CERTIFICATE.json` and `TB_B_AXIOM_AUDIT_CERTIFICATE.json` with `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` FOM axioms, and `0` custom project axioms):

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B \
  closure/protocol_c_lean/verify_lean_suite.py --verify-all --allow-legacy-n4
```

*(For pure-`Init` TB-A modules only with `< 450 MB` peak RAM, use `--verify-tb-a --allow-legacy-n4`; for read-only TB-B Mathlib `.olean`s only, use `--verify-tb-b --allow-legacy-n4`.)*

---

## 4. Automated CI Security & CPython-Portable AST Regression Tests (`25/25`)

Exercises the CPython-portable `canonical_ast_dump` 16-getter AST pin + mutation/portability regression tests (`test_a2_getter_ast_portability.py`, `6/6`) and the deterministic change classifier (`protocol_b_classify.py`), untrusted-data framing, prompt-injection blocking (`INJ-001` overriding even a mock `ACCEPT`), prior-finding persistence across reruns, strict JSON fail-closed schema validation, multi-family distinctness & disagreement-stays-red unanimity, and real default-branch prompt hashing (`prompts/protocol_b_reviewer.md`, `19/19`) completely offline (zero network calls):

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B \
  closure/protocol_b_release/test_a2_getter_ast_portability.py --repo-root . -v

PYTHONDONTWRITEBYTECODE=1 python3 -B \
  closure/protocol_b_release/ci_workflows/test_protocol_b_ci_scripts.py -v
```

*(Expected: `Ran 6 tests ... OK` + `Ran 19 tests ... OK` = `25/25` PASS, exit code `0`, `0` `__pycache__`.)*

---

## 5. Independent Replay of Native Proof Shards & Manuscript PDF Build

### 5.1 Closed R1 (`B1-03`) Replay & PR-Rank Audit (`< 2^980` RW, PR Rank `87`)

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B closure/r1_replay/run_rollup_and_audit.py
PYTHONDONTWRITEBYTECODE=1 python3 -B closure/r1_replay/audit_r1_pr_ranks_fast.py
```

### 5.2 Latest R2 (`Phases 19–20`: `S2`/`T2`, `0`-Renaming Fixed Points, `< 2^608` RW) & E11 (`Phases 14–15`: `21`-Cut `P15-2/2b`, `< 2^964` RW) Shards

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B closure/r2_b6_cap_rows/prove_b6_phase19_discharge_60_operands_and_emitters.py
PYTHONDONTWRITEBYTECODE=1 python3 -B closure/r2_b6_cap_rows/prove_b6_phase20_noshadow_and_emitter_splice.py
PYTHONDONTWRITEBYTECODE=1 python3 -B closure/e11_spindle_cut/prove_e11_phase14_owner_obs1_and_d4_audit.py
PYTHONDONTWRITEBYTECODE=1 python3 -B closure/e11_spindle_cut/prove_e11_phase15_angular_and_guarded_path_join.py
```

### 5.3 Rebuild `manuscript/main.pdf` (3-Pass `pdflatex`, `66` Pages, `0` `??`)

```sh
(cd manuscript \
  && pdflatex -interaction=nonstopmode -halt-on-error main.tex \
  && pdflatex -interaction=nonstopmode -halt-on-error main.tex \
  && pdflatex -interaction=nonstopmode -halt-on-error main.tex \
  && pdftotext main.pdf - | grep -c '??' || true)
```

*(Expected: `66` pages, `0` undefined citations across `18/18` bibitems, `0` undefined references, and `0` occurrences of `??`.)*

---

## 6. Explicit Open Release Gates (Not Yet Closed)

An external referee verifying this repository should note that the following load-bearing mathematical, compiler, and review boundaries remain **explicitly OPEN** (tracked in `RESEARCH_STATUS.md`, `PROJECT.md`, and `REVIEW_LEDGER.md`):

1. **`R2` (`C1–C4`) Analytic & Physical Calibration:** Remaining nonordinary spectral-invariance premises, full-operand α-normalized cut certificates beyond the abbreviated `PC-INTEROP-3280` regression fixture (`C-18`), full original instruction guards on same-word mass receipts (`15de5e55`), and external DAG pins `b6_original_baseline_scores` & `selected.ava` (`F-BOUNDARY-01`).
2. **`E11-05` & D4 Geometric Denial Bounds:** Numerical convergence thresholds beyond Astra's ordinary-moment grid recovery (`c6b4e533`), existence of an empty original FineBox height under the forced `>= 6 / 2^T` infinite radial variation obstruction (`705cd881`), and a full bounded target-calculus derivation of the 706-/799-clause geometric denial (`0b401570`, `c6b4e533`).
3. **Automatic `NatDed -> RWProof` Cost Compilation (`F-COST-01`, `F-COST-02`) & Final `A2` Wiring:** Automatic length-certified compilation `DedDAG`/`NatDed -> TargetCalculus.RWProof` (`NatDedToRWCompiler.lean`) and final Lean wiring replacing the remaining Python-AST link in `A2ControlledDescentContract`, culminating in a single closed `checkDomain` typed `RWProof` of `exists_u_I_form` (`628023bb...`) with literal `rwLen <= tower 1000`.
4. **Cross-Family Automated Protocol B Review (`Outside reviewed`):** Live execution of `.github/workflows/protocol_c_ci.yml` with both pinned model families (Google Gemini + OpenAI) to advance load-bearing steps from `Argued` to `Outside reviewed`.
