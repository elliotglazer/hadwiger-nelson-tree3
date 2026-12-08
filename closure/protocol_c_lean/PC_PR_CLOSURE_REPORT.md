# Protocol C Pure-Lean Verification Report: `PC-PR-CLOSURE` (`ProtocolC.PrimitiveRecursiveClosureArith`)

## 1. Executive Summary

`ProtocolC/PrimitiveRecursiveClosureArith.lean` formally proves the Kleene Primitive Recursive Function calculus (`PRFunc`), exact recursion-depth preservation under pure composition (`prRecDepth_comp_le`), the relational `PRGraph` totality and uniqueness metatheorem (`prGraph_iff_eq_prEval`, `prGraph_total`, `prGraph_unique`, `prGraph_comp_elim`), constructive PR realizations with exact `prEval` equations and exact `prRecDepth` bounds for all core PA arithmetic and coding primitives (`const, add, mul, pred, monus, pow, fact, isZero, sign, le, lt, eq, ifZero, min, max, boundedSum, boundedSearch, div, mod, bit, cantorPair`), and the Meyer–Ritchie / Grzegorczyk universal growth envelope (`prEval_iter_grz_bound`, `prEval_bounded_by_recDepth`) in **100% pure `Init` Lean 4 (`v4.30.0-rc2`)** with **ZERO external imports**, **ZERO Mathlib**, **ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom `axiom`s**, and **ZERO `Classical.choice`** across all **99 exported theorems** (`#print axioms ⊆ {propext, Quot.sound}`).

| Metric | Value |
|---|---|
| Module | `ProtocolC.PrimitiveRecursiveClosureArith` ([ProtocolC/PrimitiveRecursiveClosureArith.lean](ProtocolC/PrimitiveRecursiveClosureArith.lean)) |
| Toolchain | Lean 4 `v4.30.0-rc2` (`Init` only — zero imports) |
| Total Lines | `1,236` |
| Exported Theorems | `99` (`100%` constructive) |
| Build Command | `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/PrimitiveRecursiveClosureArith.olean ProtocolC/PrimitiveRecursiveClosureArith.lean` |
| Compile Result | `COMPILE_EXIT=0` (`6.08s`, `0` errors, `0` warnings) |
| Axiom Audit | `AUDIT_EXIT=0`, `FORBIDDEN=0`, `CLASSICAL_CHOICE=0`, `NO_AXIOMS=26`, `PROPEXT=71`, `QUOT_SOUND=50` |

---

## 2. Formalized Sections & Theorem Inventory

### Section 0: Finite-Tuple Helpers (`Fin k → Nat`), `maxFin`, & Uniform Bound Extraction — 10 theorems
- `vecHead_cons`, `vecHead_vec1`, `vecTail_cons`, `vecCons_head_tail`, `maxFin_zero`, `maxFin_cons`, `le_maxFin`, `maxFin_le`, `maxFin_mono`.
- `fin_exists_uniform_bound`: constructive uniform bound extraction over `Fin m` without `Classical.choice`.

### Section 1: Kleene `PRFunc` Calculus, `prEval`, & `prRecDepth` — 11 theorems
- Inductive `PRFunc : Nat → Type` (`zero`, `succ`, `proj`, `comp`, `prec`), `prIter`, `prEval`, `prRecDepth`.
- `prIter_zero`, `prIter_succ`, `prEval_zero`, `prEval_succ`, `prEval_proj`, `prEval_comp`, `prEval_prec_zero`, `prEval_prec_succ`.
- **`prRecDepth_comp_le`**: composing any family of `PRFunc`s of depth `≤ r` never exceeds depth `r` (formalizing why `R2 Phase 18` pure-composition chains preserve PR rank).
- `prRecDepth_comp_zero`, `prRecDepth_prec_le`.

### Section 2: Relational `PRGraph` Totality & Uniqueness Metatheorem (`R2` / `D4`) — 6 theorems
- Relational graph encoding `PRGraph : PRFunc k → (Fin k → Nat) → Nat → Prop` matching PA existential-trace graph equations.
- **`prGraph_iff_eq_prEval`**: `∀ f xs y, PRGraph f xs y ↔ y = prEval f xs`.
- **`prGraph_total`**: `∀ f xs, ∃ y, PRGraph f xs y`.
- **`prGraph_unique`**: `PRGraph f xs y₁ → PRGraph f xs y₂ → y₁ = y₂`.
- **`prGraph_comp_elim`**, `prGraph_comp_eval`, `prGraph_prec_succ_iff`.

### Section 3: Constructive PR Realization of Core PA Arithmetic & Coding Primitives — 52 theorems
- Composition helpers: `prEval_comp1`, `prEval_comp2`, `prEval_comp3`, `eval_dropAccArgs`.
- Exact `prEval` equations & exact `prRecDepth` proofs for all 20 PA primitives:
  - `prConst` (`depth = 0`), `prAdd` (`depth = 1`), `prMul` (`depth = 2`), `prPred` (`depth = 1`), `prRevMonus` / `prMonus` (`depth = 2`), `prRevPow` / `prPow` (`depth = 3`), `prFact` (`depth = 3`),
  - `prIsZero` (`depth = 1`), `prSign` (`depth = 1`), `prLeBool` (`depth = 2`), `prLtBool` (`depth = 2`), `prEqBool` (`depth = 2`), `prIfZero` (`depth = 1`), `prMin` (`depth = 2`), `prMax` (`depth = 2`),
  - `prBoundedSum` (`depth ≤ max 1 (prRecDepth f) + 1`), `prBoundedSearch` + `boundedSearchNat_spec` + `prBoundedSearch_spec` (`depth ≤ max 2 (prRecDepth P) + 1`),
  - `prDiv` (`a / b` exact for all `a, b : Nat`, `depth = 3`), `prMod` (`a % b`, `depth = 3`), `prBit` (`(w / 2^j) % 2`, `depth = 3`), and `prCantorPair` (`(a + b) * (a + b + 1) / 2 + b`, `depth = 3`) + **`prCantorPair_injective`**.

### Section 4: Universal Grzegorczyk Hierarchy Growth Envelope (Meyer–Ritchie Theorem) — 20 theorems
- Exact iteration algebra: `iter_zero`, `iter_succ`, `iter_add`, `iter_mono_arg`, `iter_le_of_infl`, `iter_mono_steps`, `iter_mono_fn`.
- Fast-growing Grzegorczyk hierarchy `grz`: `grz_zero`, `grz_succ`, `grz_gt_self`, `grz_le_self`, `grz_mono_arg`, `grz_le_succ_level`, `grz_mono_level`, `grz_one_eq` (`2 * n + 1`), `grz_succ_ge_two_mul_add_one`, `iter_grz_succ_ge_linear`, `iter_grz_le_grz_succ`.
- **`prEval_iter_grz_bound`**: `∃ c, ∀ xs, prEval f xs ≤ iter (grz (prRecDepth f)) c (maxFin k xs)`.
- **`prEval_bounded_by_recDepth`**: `∃ C, ∀ xs, prEval f xs ≤ grz (prRecDepth f + 1) (maxFin k xs + C)`.

---

## 3. Verbatim `#print axioms` Audit (All 99 Theorems)

```text
'ProtocolC.PrimitiveRecursiveClosureArith.vecHead_cons' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.vecHead_vec1' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.vecTail_cons' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.vecCons_head_tail' depends on axioms: [Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.maxFin_zero' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.maxFin_cons' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.le_maxFin' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.maxFin_le' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.maxFin_mono' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.fin_exists_uniform_bound' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prIter_zero' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.prIter_succ' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_zero' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_succ' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_proj' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_comp' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prec_zero' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prec_succ' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_comp_le' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_comp_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prec_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prGraph_iff_eq_prEval' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prGraph_total' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prGraph_unique' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prGraph_comp_elim' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.prGraph_comp_eval' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prGraph_prec_succ_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_comp1' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_comp2' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_comp3' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prConst' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prConst' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prAdd' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prAdd' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prMul' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prMul' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prPred' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prPred' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prRevMonus' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prMonus' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prMonus' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prRevPow' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prPow' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prPow' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prFact' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prFact' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prIsZero' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prIsZero' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prSign' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prSign' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prLeBool' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prLeBool' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prLtBool' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prLtBool' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prEqBool' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prEqBool' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prIfZero' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prIfZero' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prMin' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prMin' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prMax' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prMax' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.eval_dropAccArgs' depends on axioms: [Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prBoundedSum' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prBoundedSum_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.boundedSearchNat_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.boundedSearchNat_spec' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prBoundedSearch' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prBoundedSearch_spec' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prBoundedSearch_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prDiv' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prDiv' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prMod' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prMod' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prBit' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prBit' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_prCantorPair' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prRecDepth_prCantorPair' depends on axioms: [propext]
'ProtocolC.PrimitiveRecursiveClosureArith.prCantorPair_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.iter_zero' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.iter_succ' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.iter_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.iter_mono_arg' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.iter_le_of_infl' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.iter_mono_steps' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.iter_mono_fn' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.grz_zero' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.grz_succ' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.grz_gt_self' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.grz_le_self' does not depend on any axioms
'ProtocolC.PrimitiveRecursiveClosureArith.grz_mono_arg' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.grz_le_succ_level' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.grz_mono_level' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.grz_one_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.grz_succ_ge_two_mul_add_one' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.iter_grz_succ_ge_linear' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.iter_grz_le_grz_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_iter_grz_bound' depends on axioms: [propext, Quot.sound]
'ProtocolC.PrimitiveRecursiveClosureArith.prEval_bounded_by_recDepth' depends on axioms: [propext, Quot.sound]
```
