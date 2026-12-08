# Protocol C — `PC-SCOPE-SUITE` Report: Universal Optimality of `scopeAlphaNormNNF` Over `canonAlphaNormNNF` + Full 8-Shard & Abbreviated Operand-`3280` Benchmark Suite

- **Module:** `ProtocolC/ScopeAlphaOptimalityAndShardSuite.lean` (`454` lines, `25,053` bytes, `0` errors, `0` warnings)
- **Toolchain:** Lean `v4.30.0-rc2` (`Init` + `ProtocolC.{TargetCalculus, LiveShardChecks, RealShardReplay, AlphaNormalizationNoShadow, AlphaNormProofLifting, CanonicalBinderCompression, ScopeDepthAlphaNormalizer, LiveShardAdmissibilityAudit, AlphaInteropRegression3280}` ONLY — **ZERO Mathlib**)
- **Build Command:** `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/ScopeAlphaOptimalityAndShardSuite.olean ProtocolC/ScopeAlphaOptimalityAndShardSuite.lean`
- **Build Time (`-j 1`):** **`3.513 s`**
- **Peak RSS (`-j 1`):** **`358.09 MB`** (strictly `< 450 MB` / `< 500 MB` budget!)
- **Trust Boundary (`#print axioms` on all 24 exported declarations):**
  - `eight_shards_scope_compression_table`, `freeNumBase_le_succ_maxFree`, `freeSetBase_le_succ_maxFree`: **0 axioms**!
  - ALL 14 universal optimality & quadratic-separation theorems + `op3280_abbreviated_fixture_scope_unified`: **100% constructive `⊆ {propext, Quot.sound}`** (ZERO `Classical.choice`!).
  - All 7 computable `from_scope` bridge terms + `all_eight_shards_scope_noShadow_and_bridges_certified`: strictly `⊆ {propext, Classical.choice, Quot.sound}`.
- **Lexical Audit (`audit_lean_axioms_and_native_decide.py`):** `0` `native_decide`, `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `unsafe`, `0` `implemented_by`, `0` `extern`, `0` `ofReduceBool`, `0` `trustCompiler`.

---

## Part 1: Pointwise Universal Dominance & Quadratic Separation Theorems

We proved **exact pointwise universal dominance** across EVERY `φ : NNFForm` (open OR closed!) — `scopeAlphaNormNNF` NEVER loses by even 1 byte to global-counter `canonAlphaNormNNF`:
1. **`scopeAlphaNormNNF_nnfLen_le_canonAlphaNormNNF`**: `∀ φ : NNFForm, nnfLen (scopeAlphaNormNNF φ) ≤ nnfLen (canonAlphaNormNNF φ)`
2. **`scopeAlphaNorm_maxVar_le_canonAlphaNorm_maxVar`**: `∀ φ : NNFForm, maxNumVarNNF (scopeAlphaNormNNF φ) ≤ maxNumVarNNF (canonAlphaNormNNF φ) ∧ maxSetVarNNF (scopeAlphaNormNNF φ) ≤ maxSetVarNNF (canonAlphaNormNNF φ)`
3. **`scopeAlphaNorm_closed_depth_binder_chain`** (reusing `numQuantDepthNNF_le_numBindersNNF` and `setQuantDepthNNF_le_setBindersNNF`): for every closed `φ`,
   `maxNumVarNNF (scopeAlphaNormNNF φ) ≤ numQuantDepthNNF φ ≤ numBindersNNF φ` and
   `maxSetVarNNF (scopeAlphaNormNNF φ) ≤ setQuantDepthNNF φ ≤ setBindersNNF φ`.
4. **`scopeAlphaNorm_strictly_better_on_wide_tree`**: on the parametric `(n + 1)`-wide disjunction `wideDisj n` of `∀ v0, v0 = v0`:
   - `numQuantDepthNNF (wideDisj n) = 1` vs `numBindersNNF (wideDisj n) = n + 1`
   - `maxNumVarNNF (scopeAlphaNormNNF (wideDisj n)) = 0`
   - **`nnfLen (scopeAlphaNormNNF (wideDisj n)) = 9 * n + 8`** (linear `O(n)`)
   - **`2 * nnfLen (canonAlphaNormNNF (wideDisj n)) = 3 * n * n + 27 * n + 22`** (quadratic `Ω(n²)`)
   - Strict inequality `nnfLen (scopeAlphaNormNNF (wideDisj n)) < nnfLen (canonAlphaNormNNF (wideDisj n))` for EVERY `n : Nat`!

---

## Part 2: Complete 8-Shard + Abbreviated Operand-`3280` Fixture Suite (`by rfl`)

> **Scope Discipline:** Every `#eval rwLen` figure below is an **isolated bidirectional shard-bridge measurement**, strictly separate from any end-to-end `TREE(3)` proof bound. Furthermore, `operand3280Fixture` / `ctx1_standalone_pos` is an **abbreviated interop fixture** (`AlphaInteropRegression3280`), **NOT** the full operand `3280`.

| # | Formula / Shard | Depth `(dN, dS)` vs Binders `(bN, bS)` | Raw `nnfLen` | `canonAlphaNormNNF` `nnfLen` | **`scopeAlphaNormNNF` `nnfLen`** | Gain (`raw → scope` / `canon → scope`) | `noShadow (.pos, .neg)` after `scope` | Isolated `from_scope` `#eval rwLen` (vs `from_canon`) |
|---:|---|---:|---:|---:|---:|---:|:---:|---:|
| 1 | `arith_comm_assoc` (`72L`) | `(3, 0)` vs `(5, 0)` | `221` | `89` | **`56`** | `3.95×` / `1.59×` | `(true, true)` | **`5,366`** (vs `5,816`) |
| 2 | `p10_1` (`310L`) | `(3, 0)` vs `(5, 0)` | `78,767` | `105` | **`77`** | **`1,023.0×`** / `1.36×` | `(true, true)` | **`1,813,884`** (vs `1,814,224`) |
| 3 | `p10_1_downstream` (3-node) | `(1, 0)` vs `(2, 0)` | `78,655` | `63` | **`54`** | **`1,456.6×`** / `1.17×` | `(true, true)` | **`905,683`** (vs `905,795`) |
| 4 | `f1_99_root` (104-node) | `(0, 0)` vs `(0, 0)` | `463` | `463` | **`463`** | `1.00×` / `1.00×` | `(true, true)` | **`1,402`** (vs `1,402`) |
| 5 | `m1d_pow2` (`81L`) | `(3, 1)` vs `(15, 1)` | `4,760` | `1,156` | **`464`** | **`10.3×`** / **`2.49×`** | `(true, true)` | **`271,348`** (vs `292,716`) |
| 6 | `p3_1c` (`169L`, **shadowed `v52` remediated!**) | `(6, 2)` vs `(11, 2)` | `14,579` | `433` | **`312`** | **`46.7×`** / `1.39×` | **`(true, true)`** | *(raw shadowed; normalized directly)* |
| 7 | `p9_1_row_major` (`620L`) | `(6, 0)` vs `(29, 0)` | `37,757` | `1,641` | **`393`** | **`96.1×`** / **`4.18×`** | `(true, true)` | **`2,701,110`** (vs `2,738,085`) |
| 8 | `e11_r2_cross_cut` (**shadowed `v52` remediated!**) | `(6, 2)` vs `(26, 3)` | `19,340` | `2,274` | **`777`** | **`24.9×`** / **`2.93×`** | **`(true, true)`** | *(raw shadowed; normalized directly)* |
| F | `op3280` **abbreviated fixture** (`ctx1_standalone_pos`, open free `v15099`) | `(5, 3)` vs `(6, 4)` | `289,969` (`raw: 106,165`) | `289,332` | **`289,304`** | beats both `ctx1` & `canon`, unifies all 3 contexts! | **`(true, true)`** | **`20,707,016`** (`checkDomain = true`) |
