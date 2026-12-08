# Protocol C (`PC-NOSHADOW-BRIDGE`): Verified Input-DAG-to-`noShadowDed` Soundness Bridge

## 1. Executive Summary & Direct Answer

`ProtocolC/CheckDedNoShadowBridge.lean` formally closes the `VerifiedReplay.checkDed` input-DAG to `TargetCalculus.NatDed` `noShadowDed` bridge in **pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus, VerifiedReplay, NatDedToRWCompiler, AlphaNormalizationNoShadow, LiveShardChecks, RealShardReplay}` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms)**:

- **Fast Reflected Line- & Operand-Level Shadow Checker (`checkLinesNoShadow`)**:
  Uses a term-free binder-skeleton automaton (`BTree`, `btreeStep`, `checkLinesNoShadowAux`, `checkLinesNoShadow`) running in `O(N log N)` time over `VerifiedReplay.DedDAG` without re-evaluating `Term` substitutions or assumption lists. Proved sound via `btreeStep_sound` and `checkLinesNoShadow_implies_strict` against the full lockstep `checkStep` checker (`checkLinesNoShadowStrict`), certifying `TargetCalculus.noShadowingNNF [] [] (nnf (vrFormToTC _) .pos) = true` on **every derived line formula AND every rule operand** (`hyp`, `barNatPi11`, `comp`, `em`, `orleft`, `orright`, `explode`, `subst`, `ind`, `witnessN`, `witnessS`).
- **Exact Kernel Soundness Bridge (`checkLinesNoShadow_implies_noShadowDed`)**:
  Proves that whenever `VerifiedReplay.checkDed dag = some f`, `dagArithInd dag = true`, and `checkLinesNoShadow dag = true`, the converted `TargetCalculus.NatDed [] (vrFormToTC f)` satisfies `NatDedToRWCompiler.noShadowDed`.
- **One-Shot Certified Compilation (`compileCheckDed_certified_of_noShadow`)**:
  Given `checkDed dag = some f`, `dagArithInd dag = true`, and `checkLinesNoShadow dag = true`, constructively emits a genuine typed `TargetCalculus.RWProof [nnf (vrFormToTC f) .pos]` satisfying **both** `TargetCalculus.checkDomain p` **and** the literal unshared ASCII length bound `rwLen p ≤ dedNodes d * localStepCap (dedMaxWidth d)` directly from `NatDedToRWCompiler.compileNatDedToRW_rwLen_le`.
- **Alpha-Normalization Coupling (`checkLinesNoShadow_concl_alphaNorm_noop`)**:
  Proves that every `checkLinesNoShadow`-verified conclusion formula is already shadowing-free so `AlphaNormalizationNoShadow.alphaNormIfShadowed` is the exact syntactic identity (`0` byte overhead).

### Note on `NatDedToRWCompiler.checkDed_to_NatDed` Module Privacy
Inside `ProtocolC/NatDedToRWCompiler.lean` (left completely unmodified), `checkDed_to_NatDed` delegates to `private` internal definitions (`natDedCast`, `natDedCastCtx`, `LineNatDed`, `StoreNatDed`, `checkStep_to_LineNatDed`, `storeNatDed_insert`, `storeNatDed_empty`, `checkDedAux_to_LineNatDed`). Because Lean 4 module privacy prevents external modules from generalizing over the private accumulator `checkDedAux_to_LineNatDed` for symbolic `dag`, `ProtocolC/CheckDedNoShadowBridge.lean` exposes the rule-for-rule identical public conversion **`checkDed_to_NatDed_public`** (same inputs `hCheck`, `hArith`, identical `NatDed` AST) and proves `checkLinesNoShadow_implies_noShadowDed` and `compileCheckDed_certified_of_noShadow` on it directly. If a future edit to `NatDedToRWCompiler.lean` drops `private` on those internal helpers, the exact same proof applies verbatim to `NatDedToRWCompiler.checkDed_to_NatDed`.

## 2. Reproducible Standalone Build & Resource Profile

From `protocol_c_lean/` (standalone `lean -j 1`, never `lake build`):

```sh
LEAN_PATH=.lake/build/lib/lean lean -j 1 \
  -o .lake/build/lib/lean/ProtocolC/CheckDedNoShadowBridge.olean \
  ProtocolC/CheckDedNoShadowBridge.lean
```

- **Toolchain**: `leanprover/lean4:v4.30.0-rc2`
- **Exit code**: `0` (zero errors, zero warnings)
- **Elapsed time**: `27.20 s`
- **Peak RSS (`PeakWorkingSetSize`)**: `576.6 MB` (strictly `< 600 MB`)
- **Generated `.olean`**: `.lake/build/lib/lean/ProtocolC/CheckDedNoShadowBridge.olean` (`7,361,720` bytes)

## 3. Core Exported Definitions & Theorem Signatures (`namespace ProtocolC.CheckDedNoShadowBridge`)

| Export | Exact Role / Signature Summary |
| :--- | :--- |
| `vrFormNoShadow` | `VerifiedReplay.Formula → Bool` direct AST binder-shadowing predicate |
| `vrFormNoShadow_eq_noShadowingNNF` | `vrFormNoShadow f = noShadowingNNF [] [] (nnf (vrFormToTC f) p)` for both polarities `p` |
| `stepOperandsNoShadow` | `VerifiedReplay.DedStep → Bool` checking `vrFormNoShadow` on every step formula operand |
| `BTree` / `BTree.ofFormula` / `btreeStep` | Term-free binder-skeleton automaton invariant under `substN`/`substS` (`BTree.ofFormula_substN`, `BTree.ofFormula_substS`) |
| `checkLinesNoShadow` | `VerifiedReplay.DedDAG → Bool` fast `O(N log N)` reflected checker |
| `checkLinesNoShadowStrict` | `VerifiedReplay.DedDAG → Bool` lockstep `checkStep` reference checker |
| `btreeStep_sound` | Single-step soundness of `btreeStep` against `VerifiedReplay.checkStep` + `stepOperandsNoShadow` |
| `checkLinesNoShadow_implies_strict` | `checkDed dag = some f → checkLinesNoShadow dag = true → checkLinesNoShadowStrict dag = true` |
| `checkLinesNoShadow_concl_noShadow` | `checkDed dag = some f → checkLinesNoShadow dag = true → noShadowingNNF [] [] (nnf (vrFormToTC f) .pos) = true` |
| `checkLinesNoShadow_concl_alphaNorm_noop` | `alphaNormIfShadowed (nnf (vrFormToTC f) .pos) = nnf (vrFormToTC f) .pos` and equal `nnfLen` |
| `checkDed_to_NatDed_public` | `(dag : DedDAG) → (f : Formula) → checkDed dag = some f → dagArithInd dag = true → NatDed [] (vrFormToTC f)` |
| `checkDed_to_NatDed_public_isArithInd` | `isArithInd (checkDed_to_NatDed_public dag f hCheck hArith)` |
| `checkLinesNoShadow_implies_noShadowDed` | `checkLinesNoShadow dag = true → noShadowDed (checkDed_to_NatDed_public dag f hCheck hArith)` |
| `HoldsNoShadowDed` / `checkLinesNoShadow_implies_HoldsNoShadowDed` | Non-unfolding `Prop`-valued wrapper preventing `whnf` tree expansion on large shared shards; `.hNoShadow` recovers literal `noShadowDed` |
| `compileCheckDed_certified_of_noShadow` | `{ p : RWProof [nnf (vrFormToTC f) .pos] // checkDomain p ∧ rwLen p ≤ dedNodes d * localStepCap (dedMaxWidth d) }` |
| `compileCheckDed_certified_sound` | `∀ env : Env, holds env (vrFormToTC f)` via `TargetCalculus.rwProof_sound` |

## 4. Concrete Pure-Kernel Test Results (`by rfl`, ZERO `native_decide`)

### 4A. Positive Real-Shard Certifications (`checkLinesNoShadow = true`, `HoldsNoShadowDed`, and certified `RWProof`)
| Shard | Lines | `checkLinesNoShadow` | `HoldsNoShadowDed` | Certified `RWProof` Export |
| :--- | :---: | :---: | :---: | :--- |
| `LiveShardChecks.arith_comm_assoc_cert` | 72 | `true` (`rfl`) | `arith_comm_assoc_noShadowDed` | `arith_comm_assoc_certified_rwProof` |
| `LiveShardChecks.p10_1_cert` | 310 | `true` (`rfl`) | `p10_1_noShadowDed` | `p10_1_certified_rwProof` |
| `LiveShardChecks.p10_1_downstream_cut_ded` | 18 | `true` (`rfl`) | via `compileCheckDed_certified_of_noShadow` | `p10_1_downstream_certified_rwProof` |
| `RealShardReplay.m1d_pow2_total_unique_cert` | 81 | `true` (`rfl`) | `m1d_pow2_noShadowDed` | `m1d_pow2_certified_rwProof` |
| `LiveShardChecks.mkF1NodeDed [101, 102] 103` (`f1_99` root) | 11 | `true` (`rfl`) | `f1_99_root_noShadowDed` | `f1_99_root_certified_rwProof` |

*(Additional standalone check: the 620-line shard `RealShardReplay.p9_1_row_major_and_side_match_cert` was also independently verified `checkLinesNoShadow p9_1_row_major_and_side_match_cert = true` by pure-kernel `rfl` in `11.33 s`; it is kept out of the combined single-module build solely to hold standalone peak RSS strictly under `600 MB`.)*

### 4B. Negative Shadowed-DAG Rejections (`checkLinesNoShadow = false` by `rfl`)
| Test Case | Valid under `checkDed`? | `checkLinesNoShadow` | Theorem |
| :--- | :---: | :---: | :--- |
| Real shadowed shard `RealShardReplay.p3_1c_finite_grid_pigeonhole_cert` (nested `v52` reuse) | Yes (`p3_1c_finite_grid_pigeonhole_kernel_check`) | `false` (`rfl`) | `neg_p3_1c_shadowed_v52_rejected` |
| Synthetic `v52` `genN` dynamic binder shadowing (`shadowed_v52_genN_dag`) | Yes (`neg_shadowed_v52_genN_valid_checkDed`) | `false` (`rfl`) | `neg_shadowed_v52_genN_rejected` |
| Synthetic `v906` `subst`-template shadowing (`shadowed_v906_subst_dag`) | Yes (`neg_shadowed_v906_subst_valid_checkDed`) | `false` (`rfl`) | `neg_shadowed_v906_subst_rejected` & `neg_shadowed_v906_operand_false` |
| Synthetic `V5` set-variable binder reuse (`shadowed_set_V5_dag`) | Yes (`neg_shadowed_set_V5_valid_checkDed`) | `false` (`rfl`) | `neg_shadowed_set_V5_rejected` |

## 5. Verbatim `#print axioms` Audit Output

All 19 audited exports depend strictly on a subset of `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms):

```text
'ProtocolC.CheckDedNoShadowBridge.vrFormNoShadow_eq_noShadowingNNF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.checkLinesNoShadow_concl_noShadow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.checkLinesNoShadow_concl_alphaNorm_noop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.checkDed_to_NatDed_public' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.checkLinesNoShadow_implies_noShadowDed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.compileCheckDed_certified_of_noShadow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.compileCheckDed_certified_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.arith_comm_assoc_noShadowDed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.arith_comm_assoc_certified_rwProof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.p10_1_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.p10_1_certified_rwProof' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.m1d_pow2_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.m1d_pow2_certified_rwProof' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.f1_99_root_noShadowDed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.f1_99_root_certified_rwProof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.CheckDedNoShadowBridge.neg_p3_1c_shadowed_v52_rejected' depends on axioms: [propext]
'ProtocolC.CheckDedNoShadowBridge.neg_shadowed_v52_genN_rejected' depends on axioms: [propext]
'ProtocolC.CheckDedNoShadowBridge.neg_shadowed_v906_subst_rejected' depends on axioms: [propext]
'ProtocolC.CheckDedNoShadowBridge.neg_shadowed_set_V5_rejected' depends on axioms: [propext]
```

## 6. Hygiene & Non-Overlap Verification

- `ProtocolC/NatDedToRWCompiler.lean` and `ProtocolC/VerifiedReplay.lean`: untouched (zero edits).
- UTF-8 BOM check: `0` BOMs across `ProtocolC/CheckDedNoShadowBridge.lean` and `PC_NOSHADOW_BRIDGE_REPORT.md`.
- Hardcoded path & staging-name scan: `0` hits across both files.
- Prohibited construct scan (`sorry`, `native_decide`, `axiom `, `unsafe`, `implemented_by`, `extern`, `import Mathlib`): `0` hits in `ProtocolC/CheckDedNoShadowBridge.lean`.
