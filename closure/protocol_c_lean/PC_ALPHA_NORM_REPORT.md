# Protocol C Agent PC-ALPHA-NORM Report — `ProtocolC/AlphaNormalizationNoShadow.lean` (`F-SHADOW-01`)

## 1. Executive Summary
- **Owned Lean Module:** `ProtocolC/AlphaNormalizationNoShadow.lean` (compiled to `.lake/build/lib/lean/ProtocolC/AlphaNormalizationNoShadow.olean`).
- **Toolchain & Dependencies:** Pure Lean 4 (`v4.30.0-rc2`), `Init` + `ProtocolC.TargetCalculus` ONLY (**ZERO Mathlib**, **ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO hardcoded paths**).
- **Build Result (`lean -j 1`):** `EXIT=0`, `0` errors, `0` warnings, build time **`5.62s`**.
- **Public Theorem Audit:** All **`37`** public theorems verified via `#print axioms`:
  - `AXIOM_CHECK_EXIT=0`, `NON_CONSTRUCTIVE_OR_BAD=0`.
  - **100% of all `37` public theorems are strictly constructive (`⊆ {propext, Quot.sound}`, ZERO `Classical.choice`!)** — with `0` `sorryAx`, `0` `Lean.ofReduceBool`, and `0` custom axioms.

---

## 2. Design & Formalized Guarantees (`ProtocolC.AlphaNormalizationNoShadow`)

### Capture-Avoiding Fresh-Binder Normalizer
- Computes strict upper bounds `maxNumVarNNF φ` and `maxSetVarNNF φ` over every numeric and set variable occurring (free or bound) in `φ`.
- `alphaNormAux (nMap sMap : Nat → Nat) (nextN nextS : Nat) (φ : NNFForm) : NNFForm × Nat × Nat` threads monotonic fresh counters `(nextN, nextS)` across `and`/`or` branches and allocates a globally unique fresh binder ID at every `all`/`ex`/`allSet`/`exSet`, leaving all free variables completely untouched.
- Top-level `alphaNormNNF φ` starts at `(maxNumVarNNF φ + 1, maxSetVarNNF φ + 1)`.
- No-op-when-clean wrapper `alphaNormIfShadowed φ := if noShadowingNNF [] [] φ then φ else alphaNormNNF φ` leaves non-shadowed formulas untouched while remaining 100% cut-consistent and idempotent.
- Sequent-level lifting `alphaNormSeq Γ := Γ.map alphaNormNNF`.

### All Core Protocol C Guarantees Proved
1. **Guaranteed Shadowing Elimination (`F-SHADOW-01`):**
   - `alphaNormAux_noShadowing` and **`alphaNormNNF_noShadowing`**: `∀ φ : NNFForm, noShadowingNNF [] [] (alphaNormNNF φ) = true`.
   - `alphaNormNNF_dual_noShadowing`: `noShadowingNNF [] [] (alphaNormNNF (dualNNF φ)) = true`.
   - `alphaNormSeq_noShadowSeq`: `noShadowSeq (alphaNormSeq Γ)`.
2. **Exact Standard-Model Semantic Preservation in `(ℕ, 𝒫(ℕ))`:**
   - `alphaNormAux_holds_iff` and **`alphaNormNNF_holds_iff`**: `∀ env φ, holdsNNF env (alphaNormNNF φ) ↔ holdsNNF env φ`.
   - `alphaNormSeq_holdsSequent_iff`: `holdsSequent env (alphaNormSeq Γ) ↔ holdsSequent env Γ`.
3. **100% Cut-Consistency Across Polarities (`dualNNF`):**
   - `alphaNormAux_dualNNF` and **`alphaNormNNF_dualNNF`**: `∀ φ, alphaNormNNF (dualNNF φ) = dualNNF (alphaNormNNF φ)`.
   - **`alphaNormIfShadowed_dualNNF`**: `∀ φ, alphaNormIfShadowed (dualNNF φ) = dualNNF (alphaNormIfShadowed φ)`.
4. **Exact Structural AST Size Preservation & Tight Quadratic Canonical ASCII Length Bound:**
   - **`alphaNormNNF_astSize_eq`** & **`alphaNormIfShadowed_astSize_eq`**: `nnfAstSize (alphaNormNNF φ) = nnfAstSize φ` (exact 1-to-1 structural AST node preservation, zero AST blowup).
   - **`alphaNormNNF_isArithmetic`**: `isArithmeticNNF (alphaNormNNF φ) = isArithmeticNNF φ` (`ACA₀` comprehension safety).
   - **Important `nnfLen` note:** Because `TargetCalculus.nnfLen` measures unary ASCII variable width (`encodeVar k` has length `k + 2`), eliminating shadowing on e.g. `∀ v0, ∃ v0, v0 = v0` necessarily allocates a distinct ID `≥ 1`, so unary ASCII `nnfLen` cannot be strictly invariant on shadowed formulas. We therefore prove **both**:
     - **`alphaNormNNF_nnfLen_le`**: `nnfLen (alphaNormNNF φ) ≤ (2 * nnfLen φ + 3) * nnfLen φ` (tight quadratic bound, zero exponential blowup, absorbed cleanly into `tower 1000`), AND
     - **`alphaNormIfShadowed_nnfLen_eq_of_noShadow`**: `noShadowingNNF [] [] φ = true → nnfLen (alphaNormIfShadowed φ) = nnfLen φ` (exact identity on all already shadowing-free formulas) + **`alphaNormIfShadowed_idempotent`**.
5. **Concrete `F-SHADOW-01` Phase-16 `P2` Regression Test (`v2733` + Set Shadowing):**
   - `shadowedP2Example` binds `v2733` existentially inside a universal binder of `v2733` (and `V5` inside `V5`).
   - **`f_shadow_01_regression_verified`** proves by kernel `rfl`:
     - `noShadowingNNF [] [] shadowedP2Example = false`,
     - `noShadowingNNF [] [] (alphaNormNNF shadowedP2Example) = true`,
     - `noShadowingNNF [] [] (alphaNormNNF (dualNNF shadowedP2Example)) = true`,
     - `alphaNormNNF (dualNNF shadowedP2Example) = dualNNF (alphaNormNNF shadowedP2Example)`,
     - `nnfAstSize (alphaNormNNF shadowedP2Example) = nnfAstSize shadowedP2Example`.

---

## 3. Verification Output Summary

| Check | Result |
|---|---|
| `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/AlphaNormalizationNoShadow.olean ProtocolC/AlphaNormalizationNoShadow.lean` | `EXIT=0`, `0` errors, `0` warnings, `5.62s` |
| `#print axioms` on all `37` public theorems | `AXIOM_CHECK_EXIT=0`, `NON_CONSTRUCTIVE_OR_BAD=0` (100% strictly `⊆ {propext, Quot.sound}`, ZERO `Classical.choice`) |
| Hygiene audit (`sorry`, `admit`, `axiom`, `native_decide`, hardcoded paths) | `0` in code, `0` hardcoded paths |
