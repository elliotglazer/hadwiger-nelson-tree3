# Protocol C (`PC-ALPHA-DAG-COMP`): α-Remediated Shard & `CutDAG` Compilation Report

**Module:** `ProtocolC/AlphaRemediatedShardCompilation.lean` (`1,025` lines, `21` public theorems + `7` private helper theorems = `28` theorems; `55` public definitions + `3` private definitions = `58` definitions)  
**Toolchain:** Lean `4.30.0-rc2` (`Init` + `ProtocolC.{TargetCalculus, VerifiedReplay, ReceiptComposition, RealShardReplay, CertifiedShardCompilation, AlphaNormalizationNoShadow, AlphaNormProofLifting, ScopeDepthAlphaNormalizer}` ONLY — **ZERO Mathlib**)  
**Verification Status:** `EXIT=0`, `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` UTF-8 BOM, `0` hardcoded paths; **`30/30` public exports audited strictly `⊆ {propext, Classical.choice, Quot.sound}`**.

---

## 1. Summary of Achievements

`ProtocolC/AlphaRemediatedShardCompilation.lean` resolves the `P3-1c` double-`v52` binder-shadowing rejection (which previously caused `CertifiedShardCompilation.analyzeCutDAG` to reject `e11_r2_cross_cut_dag`) and mirrors the `v906` frontend-adapter binder repair in pure Lean 4:

1. **Computable Capture-Avoiding `VerifiedReplay` α-Remediation Pass (Section 1):**
   - `findShadowingGenVars`: simulates `checkStep` once to automatically detect every numeric/set `.genN`/`.genS` binder colliding with an inner bound quantifier (`findShadowingGenVars p3_1c_finite_grid_pigeonhole_cert = ([52], [])` by `rfl`).
   - `freshNotIn`: allocates the **smallest unused variable ID** (e.g., `v0` for `P3-1c`, strictly shrinking unary `maxWidth` from `18,281 → 18,021`!), backed by an unconditional fallback `maxNatList used + 1` with `freshNotIn_not_mem`.
   - `renameDedBoundVarN` / `renameDedBoundVarS`, `remediateFormula`, `remediateDedShadowing`, and `remediateCutDAG`: capture-avoiding single-pass structural remediation sharing disjoint sibling scopes (so binary connectives commute) and propagating remediated upstream cut targets through downstream `CutNode`s to preserve exact syntactic cut equality end-to-end.
   - General metatheorems proved (Section 2): `formNoShadowDirect_eq_noShadowingNNF`, `remediateFormula_noop_of_noShadow`, `remediateFormulaAux_noShadow`, and `remediateFormula_noShadow`.

2. **Certified 1-Cut α-Bridge Combinator & Canonical Scope Transfer (Section 2):**
   - `rwProof_cut_bridge_single`: transfers any `checkDomain`-certified `RWProof [φ]` to `[ψ]` via **ONE single `RWProof.cut`** against `AlphaNormProofLifting.rwProof_of_alphaEquiv`.
   - `rwProof_cut_bridge_single_rwLen`: exact closed-form `TargetCalculus.rwLen` identity (`rwLen q = rwLen p + singleCutBridgeOverhead φ ψ (rwLen bridge)`).
   - `transfer_certified_rw_single_cut`: composes `CertifiedShardCompilation` witnesses with `AlphaNormProofLifting.rwProof_of_alphaEquiv` and `ScopeDepthAlphaNormalizer.scopeAlphaNormNNF`, proving `checkDomain`, exact unshared `rwLen ≤ totalCap ≤ tower 5 < tower 6 < tower 1000`, AND standard-model soundness `∀ env, holdsNNF env origNNF` of the exact original target.

---

## 2. Live Kernel-Compiled Results (`by rfl` / `by decide`, ZERO `native_decide`)

| Artifact | Shadow Detected | Raw `noShadow` | Remediated `noShadow` | Exact `dedNodes` / Unary `maxWidth` | Direct Compiled `checkDomain` `rwLen` Bound | 1-Cut Canonical `scopeAlphaNormNNF` Bridged `rwLen` Bound (`AlphaNormProofLifting.rwProof_of_alphaEquiv`) | Tower Ceiling |
|---|---|:---:|:---:|---:|---:|---:|---|
| **`P3-1c`** (`p3_1c_finite_grid_pigeonhole_cert`, `169`L) | `([52], [])` (`v52 ↦ v0`) | `false` | **`true`** (`rfl`) | `178` / `18,021` (down from `18,281`) | **`≤ 619,537,310,197,354,909,466,624`** (`80` bits) | **`≤ 619,537,310,197,354,914,087,774`** (`80` bits; scope target `312` B vs `14,111` B, bridge `4,576,892` B) | `< tower 5 < tower 6 < tower 1000` |
| **`e11_r2_cross_cut_dag`** (`M1d` + `P3-1c` → Join, `3`-node `CutDAG`) | Node 1 `P3-1c` (`v52 ↦ v0`) | rejected (`none`) | **`true`** (all 3 nodes) | `M1d`: `83`/`11,356`; `P3-1c`: `178`/`18,021`; Join: `5`/`37,707` | **`≤ 997,618,735,919,939,298,799,424`** (`80` bits) | **`≤ 997,618,735,919,939,303,820,420`** (`80` bits; scope target `777` B vs `18,872` B, bridge `4,961,177` B) | `< tower 5 < tower 6 < tower 1000` |
| **`v906_subst_shadow_cert`** (synthetic `v906` `.subst`-template fixture) | internal `v906 ↦ v0` | `false` | **`true`** (`rfl`) | `10` / `985` | **`≤ 350,536,904,055,521,280`** (`59` bits; recovers **exact literal** `v906_subst_target`!) | Direct exact original target (`0` extra cuts needed) | `< tower 5 < tower 6 < tower 1000` |
| **`v906_outer_gen_shadow_cert`** (synthetic `v906` outer `genN 906` fixture) | `([906], [])` (`v906 ↦ v0`) | `false` | **`true`** (`rfl`) | `4` / `2,739` | **`≤ 7,727,802,769,798,725,632`** (`63` bits) | **`≤ 7,727,802,769,800,000,000`** (`63` bits) | `< tower 5 < tower 6 < tower 1000` |

> **Honest note on original shadowed targets (`P3-1c` & `e11_r2_cross_cut_target`):** Because `TargetCalculus.checkDomain` strictly requires `noShadowingNNF [] []` on the root sequent, no `RWProof` whose literal root formula still contains nested `∀ 52 ... ∀ 52` can pass `checkDomain`. Our pipeline therefore provides **both**: (a) a literal `checkDomain`-passing `RWProof` of the α-remediated target (proved `AlphaEquiv` to the original by `decide`), and (b) a **1-Cut `checkDomain`-passing `RWProof`** of `scopeAlphaNormNNF origNNF` (canonically determined solely by the original formula via `ScopeDepthAlphaNormalizer`), coupled with `∀ env, holdsNNF env origNNF`. Whenever the original target is already shadow-free (as in `v906_subst_shadow_cert`), remediation recovers the **exact literal original target** with `checkDomain = true`.

---

## 3. Build Metrics & Hygiene Audit

- **Standalone Build (`lean -j 1 -o`, Lean `4.30.0-rc2`, zero Mathlib, zero rebuild of `NatDedToRWCompiler.lean` or `CertifiedShardCompilation.lean`):**
  - Exit code: `0` (`0` errors, `0` warnings)
  - Wall time: `57.60 s`
  - Peak RSS: `692.1 MB` (imports precompiled `CertifiedShardCompilation.olean`, `AlphaNormProofLifting.olean`, and `ScopeDepthAlphaNormalizer.olean`, and evaluates all live kernel `rfl`/`decide` checks including both full 1-Cut `rwProof_of_alphaEquiv` bridges)
- **Hygiene Audit (`ProtocolC/AlphaRemediatedShardCompilation.lean` & `PC_ALPHA_DAG_COMP_REPORT.md`):**
  - UTF-8 BOM: `False` (`0` BOM bytes)
  - `sorry` / `admit` / `native_decide` / `axiom` / `unsafe` / `implemented_by` / `Mathlib` in code: **`0`**
  - Hardcoded local paths or staging references: **`0`**

---

## 4. Verbatim `#print axioms` Audit (`30/30` Public Exports Clean)

```text
'ProtocolC.AlphaRemediatedShardCompilation.listMemNat_iff_mem' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.freshNotIn_not_mem' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.formNoShadowDirect_eq_noShadowingNNF' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.remediateFormula_noop_of_noShadow' depends on axioms: [propext]
'ProtocolC.AlphaRemediatedShardCompilation.remediateFormulaAux_noShadow' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.remediateFormula_noShadow' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.rwProof_cut_bridge_single' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.rwProof_cut_bridge_single_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.tower_5_lt_tower_6' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.tower_6_lt_tower_1000' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.transfer_certified_rw_single_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.p3_1c_shadowing_vars_detected' depends on axioms: [propext]
'ProtocolC.AlphaRemediatedShardCompilation.p3_1c_remediated_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.p3_1c_remediated_alphaEquiv' depends on axioms: [propext]
'ProtocolC.AlphaRemediatedShardCompilation.p3_1c_remediated_noShadow' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.p3_1c_remediated_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.p3_1c_scope_canonical_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.e11_r2_cross_cut_remediated_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.e11_r2_cross_cut_remediated_alphaEquiv' depends on axioms: [propext]
'ProtocolC.AlphaRemediatedShardCompilation.e11_r2_cross_cut_remediated_noShadow' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.e11_r2_cross_cut_remediated_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.e11_r2_cross_cut_scope_canonical_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.v906_subst_raw_rejected_shadow' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.v906_subst_remediated_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.v906_subst_remediated_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.v906_outer_gen_shadow_detected' depends on axioms: [propext]
'ProtocolC.AlphaRemediatedShardCompilation.v906_outer_gen_raw_rejected_shadow' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.v906_outer_gen_remediated_analyzed' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.v906_outer_gen_remediated_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlphaRemediatedShardCompilation.v906_outer_gen_scope_canonical_certified_rw' depends on axioms: [propext, Classical.choice, Quot.sound]
```
