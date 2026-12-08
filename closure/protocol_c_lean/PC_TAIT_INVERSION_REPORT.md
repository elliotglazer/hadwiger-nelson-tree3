# Protocol C — `PC-TAIT-INVERSION` Report (`ProtocolC/OneSidedTaitInversionAndContraction.lean`)

## Summary

`ProtocolC/OneSidedTaitInversionAndContraction.lean` builds a constructive, exact `RWProof`-transforming one-sided Tait proof-theory library on `TargetCalculus.RWProof` in **pure Lean 4 (`v4.30.0-rc2`)** with ZERO Mathlib.

- **Source file:** `ProtocolC/OneSidedTaitInversionAndContraction.lean` (`1,079` lines, `56,071` bytes, UTF-8 without BOM)
- **SHA-256:** `5fceaf2a01d511b5357a44b70a0739041a5938d180b63ed935403181c0d4ccc5`
- **Imports:** `ProtocolC.TargetCalculus`, `ProtocolC.CutRankAndSubformulaComplexity`, `ProtocolC.RWProofCombinatorLibrary` (`Init` only; zero Mathlib)
- **Build command:** `lean --root=. -j 1 -o .lake/build/lib/lean/ProtocolC/OneSidedTaitInversionAndContraction.olean ProtocolC/OneSidedTaitInversionAndContraction.lean` (`LEAN_PATH=.lake/build/lib/lean`)
- **Build metrics:** `0` errors, `0` warnings, `11.928s`, peak RSS `440.8 MB` (`< 450 MB`), `.olean` = `5,390,552` bytes
- **Hygiene:** `0` `sorry`/`admit` in code, `0` `native_decide`, `0` custom axioms, `0` `unsafe`, `0` UTF-8 BOMs, `0` hardcoded local paths

## Formalized Results (45 Public Theorems)

### 1. Structural Admissible Rules on `TargetCalculus.RWProof` (Zero `rwLen` Overhead)
- **Helpers:** `seqWidth_cons_le`, `seqWidth_cons_cons_le`, `seqWidth_cons3_le`, `noShadowSeq_of_subset`, `noShadowSeq_cons_iff`
- **`rwSubsetWeakening` (`Γ ⊆ Δ`):** `rwSubsetWeakening_checkDomain`, `rwSubsetWeakening_rwCutRank`, `rwSubsetWeakening_rwBICount`, `rwSubsetWeakening_rwCutCount`, `rwSubsetWeakening_rwLen` (`rwLen = rwLen p`)
- **`rwPermute` (`∀ f, f ∈ Γ ↔ f ∈ Δ`):** `rwPermute_checkDomain` (unconditional!), `rwPermute_metrics` (exact preservation of `rwCutRank`, `rwBICount`, `rwCutCount`, and `0` `rwLen` overhead)
- **`rwContract` (`φ :: φ :: Γ → φ :: Γ`):** `rwContract_checkDomain` (unconditional!), `rwContract_metrics` (exact preservation of `rwCutRank`, `rwBICount`, `rwCutCount`, and `0` `rwLen` blowup)

### 2. Constructive Conjunctive & Disjunctive Inversion Lemmas
- **Cut-free, BI-free propositional identity tautology (`certPropTaut`):** `isQuantFreeNNF_noShadow`, `certLitTaut_bi_and_cut_free`, `certPropTaut_bi_and_cut_free` (`rwBICount = 0 ∧ rwCutRank = 0`)
- **Parametric inversions on arbitrary side sequent `Γ`:** `rwAndInvertLeftWith`, `rwAndInvertRightWith`, `rwOrInvertWith` with exact `rwBICount` equations (`rwAndInvertLeftWith_biCount`, `rwAndInvertRightWith_biCount`, `rwOrInvertWith_biCount`) and closed-form linear `rwLen` upper bounds (`rwAndInvertLeftWith_rwLen_le`, `rwAndInvertRightWith_rwLen_le`, `rwOrInvertWith_rwLen_le`)
- **General, Propositional & Literal instantiations:**
  - General shadowing-free `NNFForm` (`rwProof_alpha_tautology`): `rwAndInvertLeft`, `rwAndInvertRight`, `rwOrInvert`
  - Propositional quantifier-free (`certPropTaut`): `rwAndInvertLeftProp`, `rwAndInvertRightProp`, `rwOrInvertProp` + exact `rwBICount` preservation (`rwAndInvertLeftProp_biCount`, `rwAndInvertRightProp_biCount`, `rwOrInvertProp_biCount`)
  - Fast literal (`certLitTaut`): `rwAndInvertLeftLit`, `rwAndInvertRightLit`, `rwOrInvertLit` + exact `rwBICount` preservation + explicit closed-form linear `rwLen` bounds (`rwAndInvertLeftLit_rwLen_le`, `rwAndInvertRightLit_rwLen_le`, `rwOrInvertLit_rwLen_le`)

### 3. Constructive Single-Step Cut Reduction (Atomic & Propositional)
- **Atomic `ax1` cut elimination (`rwElimAtomicCutLeft`):** `rwElimAtomicCutLeft_properties` (preserves `checkDomain` and `rwBICount`, drops `rwCutCount` by `1`, strictly drops `rwLen`, and drops `rwCutRank`)
- **Propositional principal-cut reducer (`rwReducePropositionalCut`):**
  - `rwReducePropositionalCut_checkDomain` (unconditional `checkDomain` preservation on all `RWProof`s)
  - `rwReducePropositionalCut_cutRank_le`, `rwReducePropositionalCut_biCount_le`
  - Strict cut-rank drop theorems on all 4 principal cases (`and`/`or0`, `and`/`or1`, `or0`/`and`, `or1`/`and`): `rwReducePropositionalCut_and_or0_strict_drop`, `rwReducePropositionalCut_and_or1_strict_drop`, `rwReducePropositionalCut_or0_and_strict_drop`, `rwReducePropositionalCut_or1_and_strict_drop`
- **General 2-cut propositional reduction from inverted premises (`rwReduceAndOrCutFromInversions`):** `rwReduceAndOrCutFromInversions_properties` (preserves `checkDomain` and `rwBICount`, strictly drops cut rank below `nnfComplexity (.and A B) + 1`)

### 4. Concrete Kernel-Checked `RWProof` Witnesses
- `sampleAndCut_verified`: principal `and`/`or0` cut strictly drops `rwCutRank` `2 → 1`, `checkDomain`, `rwBICount = 0`
- `sampleNestedAndCut_verified`: nested conjunction cut strictly drops `rwCutRank` `3 → 2`, `checkDomain`, `rwBICount = 0`
- `sampleAtomicCut_verified`: atomic `ax1` cut eliminated completely `1 → 0` (`rwIsCutFree`), `checkDomain`, `rwBICount = 0`
- `sampleAndInvertLit_verified`: literal conjunctive inversion with `checkDomain`, `rwBICount = 0`, and verified closed-form `rwLen` bound

## Verbatim `#print axioms` Audit (`AUDIT_EXIT=0`, All 45 Public Theorems)

- **29 / 45 theorems strictly constructive `[propext, Quot.sound]`**
- **16 / 45 theorems `[propext, Classical.choice, Quot.sound]`** (only where `TargetCalculus.rwLen` or `omega` on `max` enters)
- **Global closure:** `⊆ {propext, Classical.choice, Quot.sound}` (`0` custom axioms, `0` `Lean.ofReduceBool`, `0` `sorryAx`)

```text
'ProtocolC.OneSidedTaitInversionAndContraction.seqWidth_cons_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.seqWidth_cons_cons_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.seqWidth_cons3_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.noShadowSeq_of_subset' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.noShadowSeq_cons_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwSubsetWeakening_checkDomain' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwSubsetWeakening_rwCutRank' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwSubsetWeakening_rwBICount' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwSubsetWeakening_rwCutCount' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwSubsetWeakening_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwPermute_checkDomain' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwPermute_metrics' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwContract_checkDomain' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwContract_metrics' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.isQuantFreeNNF_noShadow' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.certLitTaut_bi_and_cut_free' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.certPropTaut_bi_and_cut_free' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwAndInvertLeftWith_biCount' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwAndInvertRightWith_biCount' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwOrInvertWith_biCount' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwAndInvertLeftWith_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwAndInvertRightWith_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwOrInvertWith_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwAndInvertLeftProp_biCount' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwAndInvertRightProp_biCount' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwOrInvertProp_biCount' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwAndInvertLeftLit_biCount' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwAndInvertRightLit_biCount' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwOrInvertLit_biCount' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwAndInvertLeftLit_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwAndInvertRightLit_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwOrInvertLit_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwElimAtomicCutLeft_properties' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwReducePropositionalCut_checkDomain' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwReducePropositionalCut_cutRank_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwReducePropositionalCut_biCount_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwReducePropositionalCut_and_or0_strict_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwReducePropositionalCut_and_or1_strict_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwReducePropositionalCut_or0_and_strict_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwReducePropositionalCut_or1_and_strict_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.rwReduceAndOrCutFromInversions_properties' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.sampleAndCut_verified' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.sampleNestedAndCut_verified' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.sampleAtomicCut_verified' depends on axioms: [propext, Quot.sound]
'ProtocolC.OneSidedTaitInversionAndContraction.sampleAndInvertLit_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
```
