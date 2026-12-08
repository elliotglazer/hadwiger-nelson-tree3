# `PC-FOL` Report — `ProtocolC/FirstOrderSyntaxAndSubstitution.lean`

## Overview

`ProtocolC/FirstOrderSyntaxAndSubstitution.lean` ([FirstOrderSyntaxAndSubstitution.lean](ProtocolC/FirstOrderSyntaxAndSubstitution.lean)) is a pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.TargetCalculus` ONLY — zero Mathlib) formalization of exact syntactic size, free-variable occurrence counts, linear-width substitution bounds, NNF linearity and dual involution, semantic coincidence / capture-avoiding substitution, and uniform sequent-width linear bounds directly on `ProtocolC.TargetCalculus.{Term, Form, NNFForm, Polarity, substTerm, substForm, substNNF, dualNNF, nnf, termLen, asciiLen, nnfLen, evalTerm, holdsNNF, holdsSequent}`.

## Build & Verification Metrics

| Metric | Result |
| --- | --- |
| Source file | [ProtocolC/FirstOrderSyntaxAndSubstitution.lean](ProtocolC/FirstOrderSyntaxAndSubstitution.lean) (`938` lines) |
| Toolchain | Lean 4 `v4.30.0-rc2` (`Init` + `ProtocolC.TargetCalculus` only; zero Mathlib) |
| Direct compile time | `8.19s` (`EXIT=0`, `0` errors, `0` warnings) |
| Exported theorems | `57` proved theorems (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`s) |
| Axiom footprint (`#print axioms`) | Every theorem `⊆ {propext, Classical.choice, Quot.sound}` (`40/57` strictly `⊆ {propext, Quot.sound}`) |

### Reproducible Build Command (Repo-Relative)

```bash
LEAN_PATH=.lake/build/lib/lean lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/FirstOrderSyntaxAndSubstitution.olean ProtocolC/FirstOrderSyntaxAndSubstitution.lean
```

```powershell
$env:LEAN_PATH = ".lake\build\lib\lean"
lean -j 1 -R . -o ".lake\build\lib\lean\ProtocolC\FirstOrderSyntaxAndSubstitution.olean" "ProtocolC\FirstOrderSyntaxAndSubstitution.lean"
```

## Formalized Sections & Exported Theorems (`57` Total)

### Section 1: Lengths, AST Size, Occurrence Counts & Free-Variable Predicates (`15` Theorems)
- `termLen_pos_gt_zero`, `formLen_pos`, `nnfLen_pos`, `nnfLen_ge_three`
- `two_mul_occTerm_le_termLen`, `occTerm_le_termLen`, `two_mul_occForm_le_formLen`, `occForm_le_formLen`, `two_mul_occNNF_le_nnfLen`, `occNNF_le_nnfLen`
- `hasFreeVarTerm_true_iff_mem`, `occTerm_eq_zero_iff`, `hasFreeVarNNF_true_iff_mem`, `occNNF_eq_zero_iff`, `occForm_eq_zero_iff`

### Section 2: Exact Linear-Width Substitution Bounds & Unused-Variable Invariance (`13` Theorems)
- `termLen_substTerm_exact`: `termLen (substTerm x s t) + occTerm x t * (x + 2) = termLen t + occTerm x t * termLen s`
- `termLen_substTerm_le`: `termLen (substTerm x s t) ≤ termLen t + occTerm x t * termLen s`
- `termLen_substTerm_le_sub`: `termLen (substTerm x s t) + 2 * occTerm x t ≤ termLen t + occTerm x t * termLen s`
- `nnfLen_substNNF_exact`: `nnfLen (substNNF x s φ) + occNNF x φ * (x + 2) = nnfLen φ + occNNF x φ * termLen s`
- `nnfLen_substNNF_le`: `nnfLen (substNNF x s φ) ≤ nnfLen φ + occNNF x φ * termLen s`
- `nnfLen_substNNF_le_sub`: `nnfLen (substNNF x s φ) + 2 * occNNF x φ ≤ nnfLen φ + occNNF x φ * termLen s`
- `formLen_substForm_exact`, `formLen_substForm_le`
- `substTerm_unused`, `substForm_unused`, `substNNF_unused`, `substTerm_self`, `substNNF_self`

### Section 3: NNF Linearity, Dual Involution & Substitution Commutation (`14` Theorems)
- `dualNNF_involutive_eq`: `dualNNF (dualNNF φ) = φ`
- `nnfSize_dualNNF_eq`: exact AST node-count equality `nnfSize (dualNNF φ) = nnfSize φ`
- `nnfLen_dualNNF_exact`: exact ASCII-length conservation `nnfLen (dualNNF φ) + negAtomsNNF φ = nnfLen φ + posAtomsNNF φ` (accounting for the exact `'!'` prefix added on positive atoms and removed on negative atoms in `TargetCalculus.nnfLen`)
- `nnfLen_dualNNF_le_four_thirds`: sharp `3 * nnfLen (dualNNF φ) ≤ 4 * nnfLen φ`
- `nnfLen_dualNNF_le_add_posAtoms`: `nnfLen (dualNNF φ) ≤ nnfLen φ + posAtomsNNF φ`
- `nnf_neg_eq_dual`: `nnf φ .neg = dualNNF (nnf φ .pos)`
- `nnfSize_nnf_le`: `nnfSize (nnf φ p) ≤ formSize φ` (`C = 1` on AST node size)
- `nnfLen_nnf_le_linear`: `nnfLen (nnf φ p) ≤ 2 * formLen φ` (alongside `TargetCalculus.nnfLen_le_four_thirds`)
- `occNNF_dualNNF_eq`, `occNNF_nnf_eq`
- `substNNF_dualNNF`, `substSetNNF_dualNNF`, `nnf_substForm`, `nnf_substSetForm`

### Section 4: Semantic Coincidence, Capture-Avoiding Substitution & Sequent Linear-Width Bounds (`15` Theorems)
- `evalTerm_coincide_free`, `holdsNNF_coincide_free`, `holdsNNF_substNNF_unused`, `holdsNNF_substNNF_capture_avoiding`
- `sequentLen_append`, `totalOcc_append`, `two_mul_totalOcc_le_sequentLen`, `sequent_totalOcc_le_len`
- `sequent_width_exact_under_subst`: `sequentLen (substSequent x s Γ) + totalOcc x Γ * (x + 2) = sequentLen Γ + totalOcc x Γ * termLen s`
- `sequent_width_linear_under_subst`: `sequentLen (substSequent x s Γ) ≤ sequentLen Γ + totalOcc x Γ * termLen s`
- `sequent_width_mul_bound_under_subst`: `sequentLen (substSequent x s Γ) ≤ sequentLen Γ * (1 + termLen s)`
- `sequent_subst_unused`, `sequent_dualNNF_subst`, `holdsSequent_substSequent_unused`, `holdsSequent_substSequent`

## Verbatim `#print axioms` Audit (`57/57` Clean)

```text
'ProtocolC.FirstOrderSyntaxAndSubstitution.termLen_pos_gt_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.formLen_pos' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.nnfLen_pos' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.nnfLen_ge_three' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.two_mul_occTerm_le_termLen' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.occTerm_le_termLen' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.two_mul_occForm_le_formLen' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.occForm_le_formLen' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.two_mul_occNNF_le_nnfLen' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.occNNF_le_nnfLen' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.hasFreeVarTerm_true_iff_mem' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.occTerm_eq_zero_iff' depends on axioms: [propext]
'ProtocolC.FirstOrderSyntaxAndSubstitution.hasFreeVarNNF_true_iff_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.occNNF_eq_zero_iff' depends on axioms: [propext]
'ProtocolC.FirstOrderSyntaxAndSubstitution.occForm_eq_zero_iff' depends on axioms: [propext]
'ProtocolC.FirstOrderSyntaxAndSubstitution.termLen_substTerm_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.termLen_substTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.termLen_substTerm_le_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.nnfLen_substNNF_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.nnfLen_substNNF_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.nnfLen_substNNF_le_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.formLen_substForm_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.formLen_substForm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.substTerm_unused' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.substForm_unused' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.substNNF_unused' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.substTerm_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.substNNF_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.dualNNF_involutive_eq' depends on axioms: [propext]
'ProtocolC.FirstOrderSyntaxAndSubstitution.nnfSize_dualNNF_eq' depends on axioms: [propext]
'ProtocolC.FirstOrderSyntaxAndSubstitution.nnfLen_dualNNF_exact' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.nnfLen_dualNNF_le_four_thirds' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.nnfLen_dualNNF_le_add_posAtoms' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.nnf_neg_eq_dual' depends on axioms: [propext]
'ProtocolC.FirstOrderSyntaxAndSubstitution.nnfSize_nnf_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.nnfLen_nnf_le_linear' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.occNNF_dualNNF_eq' depends on axioms: [propext]
'ProtocolC.FirstOrderSyntaxAndSubstitution.occNNF_nnf_eq' depends on axioms: [propext]
'ProtocolC.FirstOrderSyntaxAndSubstitution.substNNF_dualNNF' depends on axioms: [propext]
'ProtocolC.FirstOrderSyntaxAndSubstitution.substSetNNF_dualNNF' depends on axioms: [propext]
'ProtocolC.FirstOrderSyntaxAndSubstitution.nnf_substForm' depends on axioms: [propext]
'ProtocolC.FirstOrderSyntaxAndSubstitution.nnf_substSetForm' depends on axioms: [propext]
'ProtocolC.FirstOrderSyntaxAndSubstitution.evalTerm_coincide_free' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.holdsNNF_coincide_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.holdsNNF_substNNF_unused' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.holdsNNF_substNNF_capture_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.sequentLen_append' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.totalOcc_append' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.two_mul_totalOcc_le_sequentLen' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.sequent_totalOcc_le_len' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.sequent_width_exact_under_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.sequent_width_linear_under_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.sequent_width_mul_bound_under_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.sequent_subst_unused' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.sequent_dualNNF_subst' depends on axioms: [propext]
'ProtocolC.FirstOrderSyntaxAndSubstitution.holdsSequent_substSequent_unused' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderSyntaxAndSubstitution.holdsSequent_substSequent' depends on axioms: [propext, Classical.choice, Quot.sound]
```
