# Protocol C — `CP-R2-PR-TEMPLATES-RW` Verification Report

**Module:** `ProtocolC/CompiledR2PRTemplatesRW.lean`
**Exporter:** `export_r2_pr_templates_to_lean.py` (untrusted, repo-portable, `python -B`)
**Scope:** Live pure-kernel Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.*` ONLY — ZERO Mathlib) compilation of `5` representative real R2 Phase 18–19 PR composition, base, predicate-column, and numeral-distinctness closure templates (`S1a_007`, `S1a_008`, `S1a_001` given `pair_inj`, `R1b` given `pair_inj`, and `S1b` 6-pair distinctness guard sample) directly into literal `checkDomain`-passing `TargetCalculus.RWProof`s strictly below `tower 5 < tower 1000`.

---

## 1. Build, Memory & Hygiene Summary

| Metric | Value |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.30.0-rc2` (pure `Init` + `ProtocolC.{TargetCalculus, VerifiedReplay, NatDedToRWCompiler, ReceiptComposition, CheckDedNoShadowBridge, CertifiedShardCompilation}`, ZERO Mathlib) |
| Standalone compile command | `LEAN_PATH=.lake/build/lib/lean lean -j 1 -o .lake/build/lib/lean/ProtocolC/CompiledR2PRTemplatesRW.olean ProtocolC/CompiledR2PRTemplatesRW.lean` |
| Exit status / diagnostics | `EXIT=0`, `0` errors, `0` warnings |
| Wall-clock compile time (`-j 1`) | **`43.43 s`** (`< 45 s`) |
| Peak RSS (`-j 1`, Win32 `PeakWorkingSetSize`) | **`553.64 MB`** (`PeakPagefileUsage = 398.95 MB`, strictly `< 600 MB`) |
| Lean source file | `ProtocolC/CompiledR2PRTemplatesRW.lean` (`1,221` lines, `66,178` bytes, SHA-256 `e4e62a5fa8e10867f4be78bac7547223466584021312bef8ab5102b31aba6aaa`) |
| Compiled `.olean` artifact | `.lake/build/lib/lean/ProtocolC/CompiledR2PRTemplatesRW.olean` (`2,456,200` bytes) |
| Kernel-verified exports | **`60` audited exports** (`5` templates × `12` theorems/defs each: `checkDed`, `dagArithInd`, `target_closed`, `target_asciiLen`, `noShadow_check`, `noShadowDed`, `rwProof_via_noShadowBridge`, `analyzeDed`, `certified_rwProof_below_tower_1000`, `rwLen_lt_pow2`, `rwLen_lt_tower_1000`, `sound`) |
| Axiom compliance (`#print axioms`) | `60 / 60` strictly `⊆ {propext, Classical.choice, Quot.sound}`; `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms |
| Static hygiene | `0` UTF-8 BOM, `0` `sorry`, `0` `native_decide`, `0` hardcoded local paths, `0` staging refs, `0` `__pycache__` |

---

## 2. Live Kernel-Compiled Templates & Literal `rwLen` Ceilings

Every template below is dead-line pruned to its exact reachable root cone (asserting bit-for-bit identical conclusion formulas and `LineStats` before and after pruning), cross-checked against the Phase 18 (`r2_b6_rank187_physical_and_c20_target_receipt.json`) and Phase 19 (`r2_b6_phase19_discharge_60_operands_receipt.json`) receipts, and **independently certified inside Lean 4's kernel** via BOTH `CheckDedNoShadowBridge.compileCheckDed_certified_of_noShadow` AND `CertifiedShardCompilation.compileAnalyzedDed_certified_below_tower_1000`:

| Lean Prefix | Source R2 Phase 18–19 Template | Shape / Role | Live Lines (Raw) | `LineStats` (`nodes`, `maxWidth`) | Formula ASCII Len (`by rfl`) | Verified Phase 18–19 Receipt SHA-256 (Mode) | Kernel-Certified Literal `rwLen` Bound |
|---|---|---|---:|---:|---:|---|---|
| `s1a_007` | `S1a_007_closure_z_template` | Unconditional `op='z'` (arity `0` constant zero) | `68` (`2,463`) | `94`, `35,268` | `5,269` | `50fe0fdceebb2ec9dad0ba3d904628a121ac0102ddbbe452a67e80c72dda3d47` (`full`) | **`< 2^82 < tower 5 < tower 1000`** |
| `s1a_008` | `S1a_008_closure_c_template` | Unconditional `op='c'` unary composition (`sig=('c',0,None,((0,1),(1,0)))`, `4×` uses) | `131` (`2,526`) | `185`, `268,959` | `24,682` | `19925d68a0ebcdf63a918c79f2c823f4b5518f6a3f1562e6058b39d1a85d7226` (`full`) | **`< 2^95 < tower 5 < tower 1000`** |
| `s1a_001_pi` | `S1a_001_closure_p_given_pair_inj` | Closed `pair_inj → S1a_001` `op='p'` projection (`arity=1, idx=0`) | `93` (`93`) | `131`, `123,926` | `15,390` (conseq `14,230`) | `100ea70c18ebe18d75897b2dc53549e4bdc549d29ecdbfffc5aa65d633777c14` (`conseq`) | **`< 2^90 < tower 5 < tower 1000`** |
| `r1b_187_pi` | `R1b_physical_187_pred_given_pair_inj` | Closed `pair_inj → R1b` Phase 18 5-ary `physical` Boolean predicate column (`P_187`) | `114` (`114`) | `186`, `1,332,698` | `6,399` (conseq `5,239`) | `b9db826496c3cee64767061640a871a33afcbf87dba7aceb1a1a1a54499d2087` (`conseq`) | **`< 2^104 < tower 5 < tower 1000`** |
| `s1b_sample6` | `S1b_numeral_distinctness_sample_6pairs` | Unconditional pure-PA 6-pair `S1b` distinctness guard sample on `{62, 84, 106, 110}` | `81` (`81`) | `101`, `767,204` | `1,115` | `a27c706f85ad7b7a0b20c797f52a19fa858575a13493835f92141016e2ca4d89` (`s1b_sub`, exact conjunct subset) | **`< 2^100 < tower 5 < tower 1000`** |

Notes on receipt cross-checks:
- For `s1a_001_pi` and `r1b_187_pi`, the antecedent `pair_inj` is the exact canonical pairing-injectivity sentence of `InstructionGraphs.inj` (`1,159` ASCII, SHA-256 `a84f4cf60299e942...`), and the consequent matches the Phase 18–19 receipt formula SHA-256 and ASCII length bit-for-bit.
- For `s1b_sample6`, every conjunct is verified to belong to the exact `45`-conjunct formula of `S1b_numeral_distinctness_45` (`a27c706f85ad7b7a...`), proved using the exact `prove_s1b_numeral_distinctness_45` PA induction proof engine (`succinj`, `succnonzero`, `ind`).
- The exporter `export_r2_pr_templates_to_lean.py` also supports `--shards` selection over additional templates (`s1a_053`, `s1a_054`, `s1a_002_pi`, `r1a_12_pi`, `s1b_sample10`, `s1b_45`) while defaulting to the `5`-template `< 45 s` / `< 600 MB` profile above.

---

## 3. Reproducible Build Commands (Repo-Relative)

```powershell
$env:PYTHONDONTWRITEBYTECODE = "1"
python -B export_r2_pr_templates_to_lean.py
$env:LEAN_PATH = ".lake/build/lib/lean"
lean -j 1 -o .lake/build/lib/lean/ProtocolC/CompiledR2PRTemplatesRW.olean ProtocolC/CompiledR2PRTemplatesRW.lean
```

---

## 4. Verbatim `#print axioms` Audit Output (`60 / 60` Clean)

```text
'ProtocolC.CompiledR2PRTemplatesRW.s1a_007_checkDed' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_007_dagArithInd' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_007_target_closed' does not depend on any axioms
'ProtocolC.CompiledR2PRTemplatesRW.s1a_007_target_asciiLen' does not depend on any axioms
'ProtocolC.CompiledR2PRTemplatesRW.s1a_007_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_007_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_007_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_007_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_007_certified_rwProof_below_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_007_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_007_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_007_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_008_checkDed' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_008_dagArithInd' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_008_target_closed' does not depend on any axioms
'ProtocolC.CompiledR2PRTemplatesRW.s1a_008_target_asciiLen' does not depend on any axioms
'ProtocolC.CompiledR2PRTemplatesRW.s1a_008_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_008_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_008_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_008_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_008_certified_rwProof_below_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_008_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_008_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_008_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_001_pi_checkDed' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_001_pi_dagArithInd' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_001_pi_target_closed' does not depend on any axioms
'ProtocolC.CompiledR2PRTemplatesRW.s1a_001_pi_target_asciiLen' does not depend on any axioms
'ProtocolC.CompiledR2PRTemplatesRW.s1a_001_pi_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_001_pi_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_001_pi_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_001_pi_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_001_pi_certified_rwProof_below_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_001_pi_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_001_pi_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1a_001_pi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.r1b_187_pi_checkDed' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.r1b_187_pi_dagArithInd' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.r1b_187_pi_target_closed' does not depend on any axioms
'ProtocolC.CompiledR2PRTemplatesRW.r1b_187_pi_target_asciiLen' does not depend on any axioms
'ProtocolC.CompiledR2PRTemplatesRW.r1b_187_pi_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.r1b_187_pi_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.r1b_187_pi_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.r1b_187_pi_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.r1b_187_pi_certified_rwProof_below_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.r1b_187_pi_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.r1b_187_pi_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.r1b_187_pi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1b_sample6_checkDed' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.s1b_sample6_dagArithInd' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.s1b_sample6_target_closed' does not depend on any axioms
'ProtocolC.CompiledR2PRTemplatesRW.s1b_sample6_target_asciiLen' does not depend on any axioms
'ProtocolC.CompiledR2PRTemplatesRW.s1b_sample6_noShadow_check' depends on axioms: [propext]
'ProtocolC.CompiledR2PRTemplatesRW.s1b_sample6_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1b_sample6_rwProof_via_noShadowBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1b_sample6_analyzeDed' depends on axioms: [propext, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1b_sample6_certified_rwProof_below_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1b_sample6_rwLen_lt_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1b_sample6_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CompiledR2PRTemplatesRW.s1b_sample6_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
