# Protocol C — Literal Target Endpoint Admissibility Certificate (`PC-TARGET-ADMISS`)

## 1. Executive Summary

`ProtocolC/TargetFormulaAdmissibilityCert.lean` directly kernel-verifies **every admissibility precondition** on the literal `22,991`-byte equality-language target sentence `TargetIFormula.exists_u_I_form` (`628023bb...`), its positive NNF (`3d7ade98...`), and its negative NNF (`nnf (.neg exists_u_I_form) .pos`, matching `B2-03`'s `41d08c9c...`) in **pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus, TargetIFormula, AlphaNormalizationNoShadow, ShardFingerprintCertificates}` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms)**:

- **Honest `F-SHADOW-01` Verdict**: **`CLEAN (`noShadowingNNF = true` on BOTH polarities, 0 shadowed binders!)`**
  - `exists_u_I_pos_noShadowing : noShadowingNNF [] [] (nnf exists_u_I_form .pos) = true` (`by rfl`)
  - `exists_u_I_neg_noShadowing : noShadowingNNF [] [] (nnf (.neg exists_u_I_form) .pos) = true`
  - `exists_u_I_alphaNormIfShadowed_eq_self`: `alphaNormIfShadowed` is strictly the syntactic identity (`= id`, zero `nnfLen` overhead) on both polarities!
- **Live Lean `v4.30.0-rc2` build (`lean -j 1`)**: **`EXIT=0`**, **0 errors, 0 warnings**, **`5.800s` (`< 45s`)**, **`349.3 MB` peak RSS (`< 500 MB`)**.

## 2. Kernel-Verified Admissibility Checks & Exact Metrics

| # | Exported Theorem | Verified Property / Exact Value | `#print axioms` |
|---:|---|---|---|
| 1 | `exists_u_I_pos_noShadowing` | `noShadowingNNF [] [] (nnf exists_u_I_form .pos) = true` | `[propext, Quot.sound]` |
| 2 | `exists_u_I_neg_noShadowing` | `noShadowingNNF [] [] (nnf (.neg exists_u_I_form) .pos) = true` | `[propext, Quot.sound]` |
| 3 | `exists_u_I_alphaNormIfShadowed_eq_self` | `alphaNormIfShadowed = id` & `nnfLen` preserved identically on both polarities | `[propext, Quot.sound]` |
| 4 | `exists_u_I_pos_closed_num` | `freeVarsNNF (nnf exists_u_I_form .pos) = []` | `[propext]` |
| 5 | `exists_u_I_pos_closed_set` | `freeSetVarsNNF (nnf exists_u_I_form .pos) = []` | `[propext]` |
| 6 | `exists_u_I_neg_closed_num` | `freeVarsNNF (nnf (.neg exists_u_I_form) .pos) = []` | `[propext, Quot.sound]` |
| 7 | `exists_u_I_neg_closed_set` | `freeSetVarsNNF (nnf (.neg exists_u_I_form) .pos) = []` | `[propext, Quot.sound]` |
| 8 | `exists_u_I_pos_isArithmetic` | `isArithmeticNNF (nnf exists_u_I_form .pos) = true` | `[propext]` |
| 9 | `exists_u_I_neg_isArithmetic` | `isArithmeticNNF (nnf (.neg exists_u_I_form) .pos) = true` | `[propext]` |
| 10 | `exists_u_I_form_isArithmetic` | `isArithmetic exists_u_I_form = true` | `[propext]` |
| 11 | `exists_u_I_pos_outer_exists` | `∃ body, nnf exists_u_I_form .pos = .ex 0 body` (explicit `∃ u, ...`) | `[propext]` |
| 12 | `exists_u_I_pos_nnfLen` | `nnfLen (nnf exists_u_I_form .pos) = 22991` | `[propext]` |
| 13 | `exists_u_I_neg_nnfLen` | `nnfLen (nnf (.neg exists_u_I_form) .pos) = 23126` | `[propext]` |
| 14 | `exists_u_I_pos_nnfAstSize` | `nnfAstSize (nnf exists_u_I_form .pos) = 2895` | `[propext]` |
| 15 | `exists_u_I_pos_maxNumVar` | `maxNumVarNNF (nnf exists_u_I_form .pos) = 41` (`lowerLt 41` gap) | `[propext]` |
| 16 | `exists_u_I_pos_maxSetVar` | `maxSetVarNNF (nnf exists_u_I_form .pos) = 0` | `[propext]` |
| 17 | `exists_u_I_pos_numBinders` | `numBindersNNF (nnf exists_u_I_form .pos) = 186` | `[propext]` |
| 18 | `exists_u_I_pos_setBinders` | `setBindersNNF (nnf exists_u_I_form .pos) = 0` | `[propext]` |
| 19 | `exists_u_I_pos_nnfLen_lt_pow2_15` | `nnfLen exists_u_I_pos_nnf < 2 ^ 15 ∧ nnfLen exists_u_I_neg_nnf < 2 ^ 15` | `[propext]` |
| 20 | `holdsNNF_exists_u_I_pos_iff` | `∀ env, holdsNNF env (nnf exists_u_I_form .pos) ↔ ∃ u : Nat, I_sat_arith u` | `[propext, Classical.choice, Quot.sound]` |
| 21 | `target_endpoint_admissibility_cert` | **Unified 23-conjunct headline certificate** bundling all 4 SHA-256 fingerprints (`628023bb...`, `3d7ade98...`, `41d08c9c...`, `6f73d38e...`), shadowing freedom, `alphaNormIfShadowed = id`, closedness, pure arithmetic, outer `.ex 0`, exact structural metrics, and standard-model semantics | `[propext, Classical.choice, Quot.sound]` |

## 3. Build, Peak RAM & Static Audit Verification

- **Toolchain**: `leanprover/lean4:v4.30.0-rc2`
- **Command** (run from `closure/protocol_c_lean`):
  ```sh
  LEAN_PATH=.lake/build/lib/lean lean -j 1 -R . \
    -o .lake/build/lib/lean/ProtocolC/TargetFormulaAdmissibilityCert.olean \
    ProtocolC/TargetFormulaAdmissibilityCert.lean
  ```
- **Exit code**: `0` (**0 errors, 0 warnings**)
- **Wall-clock time**: **`5.800s`** (`< 45s`)
- **Peak Working Set (RSS)**: **`349.3 MB`** (`< 500 MB`)
- **Static & lexical Lean audit (`audit_lean_axioms_and_native_decide.py`)**:
  - `imports`: `['ProtocolC.TargetCalculus', 'ProtocolC.TargetIFormula', 'ProtocolC.AlphaNormalizationNoShadow', 'ProtocolC.ShardFingerprintCertificates']` (`0` Mathlib)
  - `native_decide`: `0`, `sorry`: `0`, `admit`: `0`, `axiom`: `0`, `unsafe`: `0`, `implemented_by`: `0`, `extern`: `0`, `ofReduceBool`: `0`, `trustCompiler`: `0`
  - `0` UTF-8 BOMs, `0` hardcoded paths.
