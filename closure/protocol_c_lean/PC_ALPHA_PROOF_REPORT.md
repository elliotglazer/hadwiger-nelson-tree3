# Protocol C — `PC-ALPHA-PROOF` Verification Report (`ProtocolC/AlphaNormProofLifting.lean`)

## Executive Summary
`ProtocolC/AlphaNormProofLifting.lean` extends `ProtocolC/AlphaNormalizationNoShadow.lean` into a full **structural α-equivalence, canonical cross-shard α-normalization, substitution-commutation, and constructive computable `RWProof` + `checkDomain` proof-lifting kit** for `ProtocolC.TargetCalculus`, resolving the cross-shard cut and proof-lifting side of `F-SHADOW-01`.

- **Module:** `ProtocolC/AlphaNormProofLifting.lean` (`2,120` lines)
- **Imports:** `ProtocolC.TargetCalculus`, `ProtocolC.AlphaNormalizationNoShadow` (pure Lean 4 `v4.30.0-rc2` `Init` ONLY — **ZERO Mathlib**, **ZERO external packages**)
- **Build Result:** `EXIT=0`, `0` errors, `0` warnings (`~12.8s` single-threaded `-j 1`, `< 450 MB` RAM)
- **Computability:** Every `RWProof` combinator — including `rwProof_of_alphaEquiv`, `rwProof_alpha_convert_head`, `rwProof_alpha_convert_map`, `rwProof_lift_to_alphaNormSeq`, `rwProof_pullback_from_alphaNormSeq`, `rwProof_cut_alpha_normalized`, and `rwProof_cut_canonAlphaNorm` — is **100% computable** (structural fuel recursion on `nnfAstSize φ`, zero `noncomputable` declarations). Live kernel evaluation `#eval rwLen fShadow_internal_bridge.1` returns `824358`.
- **Axiom & Hygiene Audit:**
  - `89` audited public declarations (`76` public `theorem`s + `13` public constructive `RWProof` combinators) verified via `#print axioms`.
  - **Every single audited declaration** depends strictly on a subset of `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms).
  - `0` `sorry` / `admit` / `axiom` / `native_decide` in code; `0` hardcoded paths anywhere in `.lean` or `.md`.

---

## Architecture & Key Verified Results

### Part 1: De Bruijn Erasure & Decidable Structural α-Equivalence (`AlphaEquiv`)
- `DBVar`, `DBTerm`, `DBForm`, `lookupDB`, `toDeBruijnTerm`, `toDeBruijnNNF`, `dualDBForm`
- `AlphaEquiv φ ψ := toDeBruijnNNF [] [] φ = toDeBruijnNNF [] [] ψ` with constructive `DecidableRel AlphaEquiv`
- Equivalence & structural invariants:
  - `alphaEquiv_refl`, `alphaEquiv_symm`, `alphaEquiv_trans`
  - `alphaEquiv_dualNNF` (`AlphaEquiv φ ψ → AlphaEquiv (dualNNF φ) (dualNNF ψ)`)
  - `alphaEquiv_astSize` (`AlphaEquiv φ ψ → nnfAstSize φ = nnfAstSize ψ`)
  - `alphaEquiv_freeVarsNNF`, `alphaEquiv_freeSetVarsNNF` (exact free variable list equality!)
  - `alphaEquiv_isArithmetic` (`ACA₀` arithmeticity preservation)
  - `alphaEquiv_holdsNNF` (exact `(ℕ, 𝒫(ℕ))` standard-model semantic equivalence under every `env : Env`)

### Part 2: Canonical Deterministic α-Normalizer (`canonAlphaNormNNF`) & Cross-Shard Confluence
- `maxFreeNumVarNNF`, `maxFreeSetVarNNF`, `canonAlphaNormNNF`, `canonAlphaNormSeq`
  - Unlike `alphaNormNNF` (whose fresh-binder ceiling `maxNumVarNNF φ + 1` depends on bound variable IDs), `canonAlphaNormNNF` starts fresh binders at `maxFreeNumVarNNF φ + 1` and `maxFreeSetVarNNF φ + 1`.
- Proved guarantees:
  - `alphaEquiv_alphaNormNNF`, `alphaEquiv_alphaNormIfShadowed`, `alphaEquiv_canonAlphaNormNNF`
  - **`canonAlphaNormNNF_eq_of_alphaEquiv`:** `AlphaEquiv φ ψ → canonAlphaNormNNF φ = canonAlphaNormNNF ψ` (exact syntactic convergence across independent proof shards!)
  - **`canonAlphaNormNNF_eq_iff_alphaEquiv`:** `canonAlphaNormNNF φ = canonAlphaNormNNF ψ ↔ AlphaEquiv φ ψ`
  - **`canonAlphaNormNNF_idempotent`:** `canonAlphaNormNNF (canonAlphaNormNNF φ) = canonAlphaNormNNF φ`
  - `alphaNormNNF_eq_of_alphaEquiv_same_ceiling` (confluence for `alphaNormNNF` under matching ceilings)
  - `canonAlphaNormNNF_noShadowing`, `canonAlphaNormNNF_dual_noShadowing`, `canonAlphaNormNNF_holds_iff`, `canonAlphaNormNNF_dualNNF`, `canonAlphaNormNNF_astSize_eq`, `canonAlphaNormNNF_isArithmetic`, `canonAlphaNormSeq_noShadowSeq`, `canonAlphaNormSeq_holdsSequent_iff`

### Part 3: Substitution Commutation & Fresh Eigenvariable Opening
- `substNNF_dualNNF`, `substSetNNF_dualNNF` (exact duality commutation)
- `noShadowingNNF_substNNF`, `noShadowingNNF_substSetNNF`, `noShadowingNNF_mono`
- `termAstSize_substTerm_var`, `nnfAstSize_substNNF_var`, `nnfAstSize_substSetNNF`
- `freeForTermNNF_var_of_gt_maxNumVar`, `freeForSetNNF_of_gt_maxSetVar`
- `substNumDBForm_toDeBruijn_of_not_mem`, `substSetDBForm_toDeBruijn_of_not_mem`
- `alphaEquiv_open_num`, `alphaEquiv_open_set` (opening α-equivalent quantifiers with a shared fresh eigenvariable preserves `AlphaEquiv`)

### Part 4: Computable `RWProof` + `checkDomain` Internal α-Derivation & Proof-Lifting Kit
- **`rwProof_of_alphaEquiv`:** For EVERY shadowing-free α-equivalent pair `φ, ψ`, computably constructs `{ p : RWProof [dualNNF φ, ψ] // checkDomain p }`.
- **`rwProof_alpha_tautology`:** Constructive generalized tautology `{ p : RWProof [dualNNF φ, φ] // checkDomain p }` for every shadowing-free `φ`.
- **`rwProof_alpha_convert_head` & `rwProof_alpha_convert_map`:** Internal `RWProof` + `checkDomain` α-conversion on head formulas and entire sequents.
- **Bidirectional sequent lifting & pullback:**
  - `rwProof_lift_to_alphaNormSeq` (`RWProof Γ → RWProof (alphaNormSeq Γ)`)
  - `rwProof_lift_to_canonAlphaNormSeq` (`RWProof Γ → RWProof (canonAlphaNormSeq Γ)`)
  - `rwProof_pullback_from_alphaNormSeq` (`RWProof (alphaNormSeq Γ) → RWProof Γ` for shadowing-free targets `Γ`)
  - `rwProof_pullback_from_canonAlphaNormSeq` (`RWProof (canonAlphaNormSeq Γ) → RWProof Γ` for shadowing-free targets `Γ`)
- **Zero-overhead cut-consistent gluing:**
  - `rwProof_cut_alpha_normalized` + exact `rwProof_cut_alpha_normalized_rwLen` (glues `alphaNormNNF A :: side` and `alphaNormNNF (dualNNF A) :: side` with zero extra bridging steps)
  - `rwProof_cut_canonAlphaNorm` + exact `rwProof_cut_canonAlphaNorm_rwLen` (glues independent shards `canonAlphaNormNNF A :: side` and `canonAlphaNormNNF (dualNNF B) :: side` for ANY `AlphaEquiv A B` with zero extra bridging steps!)
  - `rwProof_cut_alphaEquiv` (cuts arbitrary shadowing-free `A ~_α B` via internal α-conversion)

### Part 5: Concrete `F-SHADOW-01` Kernel Witness
- `fShadowShard1` (`v2733` inside `v2733`, `V5` inside `V5`) vs `fShadowShard2` (`v4000` inside `v9000`, `V88` inside `V17`):
  - `fShadow_shards_alphaEquiv : AlphaEquiv fShadowShard1 fShadowShard2` (kernel-decided with `0` axioms!)
  - `fShadow_shards_canon_identical : canonAlphaNormNNF fShadowShard1 = canonAlphaNormNNF fShadowShard2`
  - `fShadow_shards_canon_dual_match : canonAlphaNormNNF (dualNNF fShadowShard2) = dualNNF (canonAlphaNormNNF fShadowShard1)`
  - `fShadow_internal_bridge` + `fShadow_internal_bridge_checkDomain` (computable `checkDomain`-valid `RWProof` bridging `alphaNormNNF fShadowShard1` to `alphaNormNNF fShadowShard2`, evaluated live to `rwLen = 824358`).
