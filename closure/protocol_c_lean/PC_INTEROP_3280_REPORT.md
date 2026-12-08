# Protocol C — Operand-`3280` Three-Context α-Normalization Interop Regression Report (`PC-INTEROP-3280`)

> **Strict Fixture-Scope Clarification (Astra `1253Z` / `closure_CORRECTIONS.md` `C-18`):** All kernel-evaluated lengths below—in particular `rwLen rwProof_bridge_p2_to_portfolio.1 = 39,496,390` (`< 2^26`), `21,675,202`, and `14,087,712`—are **strictly fixture results** on the abbreviated regression formulas (`operand3280Fixture`, `p2ContextFixture`, `portfolioContextFixture`), NOT lengths on the full `3,283`-node Phase 16 `P2` / `Portfolio` ASTs (for example, in the full operand, Astra's `Tree3GramNeonAlphaInterop.embedded_source_num` starts at **`18467`**, whereas the abbreviated regression fixture `p2ContextFixture` starts at **`18466`**). These fixture bridge lengths **MUST NOT** be imported into end-to-end proof-length budgets until full-operand normalization and bridge receipts are constructed and verified on the exact full ASTs.

## 1. Executive Summary

`ProtocolC/AlphaInteropRegression3280.lean` formalizes a standalone, self-contained Protocol C kernel regression suite answering the `15de5e55` (`1225Z`) three-context operand-`3280` fresh-name mismatch observation across:

1. **Context 1 (Standalone operand `3280`, `mid := P2.discharged`)**: `operand3280Fixture` (`firstSet = 92`, `firstNum = 17012` under `alphaNormIfShadowed`),
2. **Context 2 (Whole `P2`, `source := .imp first (.imp second mid)`)**: `p2ContextFixture`, where left premises shift the embedded consequent `right (right (alphaNormIfShadowed (nnf p2ContextFixture .pos)))` to `firstSet = 116`, `firstNum = 18466`,
3. **Context 3 (Consuming `Portfolio`, `port := .imp mid tail`)**: `portfolioContextFixture`, where an explicit literal route witness `[1, 2, 2, 1]` certifies `44821 ≤ maxNumVarNNF (nnf portfolioContextFixture .pos)`, shifting the embedded negative cut input `left (alphaNormIfShadowed (nnf portfolioContextFixture .pos))` to `firstNum = 44822`.

All five interop regression theorems compile in **pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus, AlphaNormalizationNoShadow, AlphaNormProofLifting}` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms)** in **`7.519s`** and **`377.0 MB` peak RSS**.

## 2. Formally Verified Interop Regression Theorems

| # | Theorem / Definition | Verified Result | `#print axioms` |
|---:|---|---|---|
| 1 | `raw_alphaNorm_differs_across_three_contexts` | Proves all pairwise syntactic inequalities (`≠`): `ctx1_standalone_pos ≠ ctx2_p2_embedded_pos`, `ctx1_standalone_neg ≠ ctx3_portfolio_embedded_neg`, `ctx2_p2_embedded_pos ≠ ctx3_portfolio_embedded_pos`, `ctx1_standalone_pos ≠ ctx3_portfolio_embedded_pos`, and `prenormalizedClean3280 ≠ ctx1_standalone_pos`. | `[propext, Quot.sound]` |
| 2 | `three_contexts_are_alphaEquiv` | Proves all three context-extracted normalizations (plus `prenormalizedClean3280` and raw `nnf operand3280Fixture .pos`) are pairwise `AlphaEquiv`, with `noShadowingNNF = true` on all five views (`ctx_all_noShadow`). | `[propext, Quot.sound]` |
| 3 | `canonAlphaNorm_unifies_all_three_contexts` | Proves `canonAlphaNormNNF` collapses ALL THREE contexts, `prenormalizedClean3280`, and raw shadowed `nnf operand3280Fixture .pos` to the **exact same syntactic `noShadowingNNF`-certified formula** (`nnfLen = 289,332`), and commutes identically with `dualNNF` across positive (`P2`) and negative (`Portfolio`) cut ports. | `[propext, Quot.sound]` |
| 4 | `rwProof_typed_bridge_across_differing_fresh_names` (+ `rwProof_cut_bridge_p2_to_portfolio`, `rwProof_cut_canon_zero_overhead`) | Uses `AlphaNormProofLifting.rwProof_of_alphaEquiv`, `rwProof_cut_alphaEquiv`, and `rwProof_cut_canonAlphaNorm` to construct explicit computable `checkDomain`-certified `TargetCalculus.RWProof` bridges across differing fresh-name normalizations (`P2 → Portfolio`, `Standalone → P2`, `Pre-normalized → Standalone`) plus a zero-overhead canonical cut. | `[propext, Classical.choice, Quot.sound]` (`[propext, Quot.sound]` for `rwProof_cut_canon_zero_overhead`) |
| 5 | `alphaNormIfShadowed_identity_on_prenormalized` | Proves `alphaNormIfShadowed` is strictly the syntactic identity (`= id`, **zero `nnfLen` overhead**) on every already shadowing-free formula generically and concretely on `prenormalizedClean3280` (`nnfLen = 106,172`), its dual, `canonAlphaNormNNF`, and all three context outputs. | `[propext, Quot.sound]` |

## 3. Exact Kernel-Evaluated Measurements (`#eval`)

| Artifact / Bridge | Exact Kernel Value | Notes |
|---|---:|---|
| `firstSet` (`prenorm` / `ctx1` / `ctx2` / `ctx3`) | `18` / `92` / `116` / `92` | `ctx1 ≠ ctx2` witnessed by `firstSet` |
| `firstNum` (`prenorm` / `ctx1` / `ctx2` / `ctx3`) | `2733` / `17012` / `18466` / `44822` | Abbreviated fixture (`ctx2`=`18466` vs full `Tree3GramNeonAlphaInterop.embedded_source_num`=`18467`) |
| `nnfLen prenormalizedClean3280` | `106,172` | Unchanged (`0` overhead) under `alphaNormIfShadowed` |
| `nnfLen (canonAlphaNormNNF ...)` | `289,332` | Identical across all 3 contexts (`0` bridging nodes via `rwProof_cut_canon_zero_overhead`) |
| `nnfLen ctx1_standalone_pos` | `289,969` | Standalone `alphaNormIfShadowed` |
| `nnfLen ctx2_p2_embedded_pos` | `310,493` | `P2`-embedded `right (right (alphaNormIfShadowed ...))` |
| `nnfLen ctx3_portfolio_embedded_pos` | `679,309` | `Portfolio`-embedded `dualNNF (left (alphaNormIfShadowed ...))` |
| `rwLen rwProof_bridge_p2_to_portfolio.1` | `39,496,390` | **Fixture only** (`< 2^26`, `checkDomain = true`; do NOT import into full-operand end-to-end bounds) |
| `rwLen rwProof_bridge_standalone_to_p2.1` | `21,675,202` | **Fixture only** (`< 2^25`, `checkDomain = true`; abbreviated regression fixture) |
| `rwLen rwProof_bridge_prenormalized_to_standalone.1` | `14,087,712` | **Fixture only** (`< 2^24`, `checkDomain = true`; abbreviated regression fixture) |

## 4. Build, Peak RAM & Static Audit Verification

- **Toolchain**: `leanprover/lean4:v4.30.0-rc2`
- **Command** (run from `closure/protocol_c_lean`):
  ```sh
  LEAN_PATH=.lake/build/lib/lean lean -j 1 -R . \
    -o .lake/build/lib/lean/ProtocolC/AlphaInteropRegression3280.olean \
    ProtocolC/AlphaInteropRegression3280.lean
  ```
- **Exit code**: `0` (**0 errors, 0 warnings**)
- **Wall-clock time**: **`7.519s`** (`< 45s`)
- **Peak Working Set (RSS)**: **`377.0 MB`** (`< 500 MB`)
- **Static & lexical Lean audit (`audit_lean_axioms_and_native_decide.py`)**:
  - `imports`: `['ProtocolC.TargetCalculus', 'ProtocolC.AlphaNormalizationNoShadow', 'ProtocolC.AlphaNormProofLifting']` (`0` Mathlib)
  - `native_decide`: `0`, `sorry`: `0`, `admit`: `0`, `axiom`: `0`, `unsafe`: `0`, `implemented_by`: `0`, `extern`: `0`, `ofReduceBool`: `0`, `trustCompiler`: `0`
  - `0` UTF-8 BOMs, `0` hardcoded paths.
