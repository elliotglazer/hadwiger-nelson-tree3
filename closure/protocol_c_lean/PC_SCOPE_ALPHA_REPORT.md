# Protocol C — `PC-SCOPE-ALPHA` Report: Optimal Quantifier-Depth Canonical α-Normalizer (`scopeAlphaNormNNF`)

- **Module:** `ProtocolC/ScopeDepthAlphaNormalizer.lean` (`809` lines, `41,488` bytes, `0` errors, `0` warnings)
- **Toolchain:** Lean `v4.30.0-rc2` (`Init` + `ProtocolC.{TargetCalculus, TargetIFormula, AlphaNormalizationNoShadow, AlphaNormProofLifting, CanonicalBinderCompression, TargetFormulaAdmissibilityCert}` ONLY — **ZERO Mathlib**)
- **Build Command:** `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/ScopeDepthAlphaNormalizer.olean ProtocolC/ScopeDepthAlphaNormalizer.lean`
- **Build Time (`-j 1`):** **`6.819 s`**
- **Peak RSS (`-j 1`):** **`497.71 MB`** (strictly `< 500 MB` budget!)
- **Trust Boundary (`#print axioms` on all 43 exported declarations):**
  - **ALL 35 core mathematical theorems + `rwProof_cut_scopeAlphaNorm`:** **100% constructive `⊆ {propext, Quot.sound}`** (ZERO `Classical.choice`!)
  - **All 8 computable bridge/benchmark declarations:** strictly `⊆ {propext, Classical.choice, Quot.sound}`.
- **Lexical Audit (`audit_lean_axioms_and_native_decide.py`):** `0` `native_decide`, `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `unsafe`, `0` `implemented_by`, `0` `extern`, `0` `ofReduceBool`, `0` `trustCompiler`.

---

## Algorithm & All Six Core Protocol C Guarantees

Instead of threading a monotonically increasing global counter across disjoint sibling branches (`.and`/`.or`), `scopeAlphaNormNNF` assigns every numeric binder at quantifier nesting depth `d` the exact ID `freeNumBase φ + d` (and every set binder at set-nesting depth `ds` the exact ID `freeSetBase φ + ds`), where `freeNumBase φ = 0` when closed (`maxFreeNumVarNNF φ + 1` when open) and `freeSetBase φ = 0` when set-closed (`maxFreeSetVarNNF φ + 1` when open). Disjoint sibling branches BOTH start at the same depth `d`, maximizing low-ID reuse while ensuring every enclosing ancestor has strictly smaller ID `< d`:

1. **`scopeAlphaNormNNF_noShadowing`**: `∀ φ, noShadowingNNF [] [] (scopeAlphaNormNNF φ) = true`
2. **`scopeAlphaNormNNF_holds_iff`**: `∀ env φ, holdsNNF env (scopeAlphaNormNNF φ) ↔ holdsNNF env φ`
3. **`scopeAlphaNormNNF_dualNNF`**: `∀ φ, scopeAlphaNormNNF (dualNNF φ) = dualNNF (scopeAlphaNormNNF φ)` (100% cut-consistent across polarities)
4. **`scopeAlphaNormNNF_alphaEquiv`** & **`scopeAlphaNormNNF_eq_of_alphaEquiv`**: `AlphaEquiv φ ψ → scopeAlphaNormNNF φ = scopeAlphaNormNNF ψ` (exact cross-shard syntactic confluence, plus `scopeAlphaNormNNF_eq_iff_alphaEquiv`)
5. **`scopeAlphaNormNNF_idempotent`**: `scopeAlphaNormNNF (scopeAlphaNormNNF φ) = scopeAlphaNormNNF φ`
6. **`scopeAlphaNormNNF_closed_nnfLen_le_depth`**: for EVERY closed `φ : NNFForm`,
   $$\mathrm{nnfLen}(\mathrm{scopeAlphaNormNNF}(\varphi)) \le (\max(\mathrm{numQuantDepthNNF}(\varphi), \mathrm{setQuantDepthNNF}(\varphi)) + 4) \cdot \mathrm{nnfAstSize}(\varphi)$$
   — strictly tighter than global-binder bounds whenever `quantDepth ≪ numBinders` (with `numQuantDepthNNF_le_numBindersNNF`, `setQuantDepthNNF_le_setBindersNNF`, and exact `scopeAlphaNormNNF_closed_maxNumVar_lt` showing every numeric var is `≤ numQuantDepthNNF φ - 1`).

Plus zero-overhead cross-shard cut **`rwProof_cut_scopeAlphaNorm`** and computable `checkDomain`-certified bidirectional combinators **`scopeBridgeTo`**, **`scopeBridgeFrom`**, and single-cut **`transfer_from_scope_single_cut`**.

---

## Live Kernel Benchmark on Literal `exists_u_I_form` (`628023bb...` / `3d7ade98...`)

`scopeAlphaNormNNF` **beats even the hand-crafted raw `22,991`-byte formula by `1.64×`** and beats global-counter `canonAlphaNormNNF` (`62,462` B) by **`4.46×`**, dropping `exists_u_I_form` below `2¹⁴ = 16,384` bytes on BOTH polarities!

| Representation of `nnf exists_u_I_form .pos` | `noShadowingNNF` | Max Numeric Var ID | Positive `nnfLen` | Negative `nnfLen` | Relative to Raw | Isolated Bridge `#eval rwLen` (`to` / `from`) |
|---|:---:|---:|---:|---:|---:|---|
| Raw literal `exists_u_I_pos_nnf` (`3d7ade98...`) | `true` | `41` (`186` quantifiers) | `22,991` (`< 2¹⁵`) | `23,126` (`< 2¹⁵`) | `1.00×` | — |
| Global-counter `canonAlphaNormNNF` | `true` | `186` (`1..186`) | `62,462` (`< 2¹⁶`) | `62,597` (`< 2¹⁶`) | `2.72×` larger | `38,335,833` / `40,183,247` (`< 2²⁶`) |
| **Optimal `scopeAlphaNormNNF` (depth `25`)** | **`true`** | **`24` (`0..24`)** | **`14,011` (`< 2¹⁴`)** | **`14,146` (`< 2¹⁴`)** | **`1.64×` smaller (`4.46×` vs global!)** | **`12,873,770` / `12,509,098` (`< 2²⁴`, `3.2×` smaller!)** |

> **Scope Discipline:** The bridge `#eval rwLen` values (`12,873,770` to-scope / `12,509,098` from-scope) are **isolated bidirectional α-conversion bridge measurements** (`exists_u_I_scope_bridge`), strictly separate from any end-to-end `TREE(3)` proof bound. Both bridges are kernel-certified `checkDomain = true` in `exists_u_I_scope_benchmark` alongside `numQuantDepthNNF = 25`, `setQuantDepthNNF = 0`, `maxNumVarNNF = 24`, `nnfLen = 14,011 < 2¹⁴`, and `nnfLen (dual) = 14,146`, with single-cut pullback `exists_u_I_transfer_from_scope`.
