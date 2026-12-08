# Protocol C — `PC-EXACT-CUT-RANK` Report (`ProtocolC/CutRankAndSubformulaComplexity.lean`)

## Summary

`ProtocolC/CutRankAndSubformulaComplexity.lean` formalizes exact `NNFForm` logical complexity & quantifier rank, `RWProof` cut-rank & derivation height, the exact cut-free first-order / `Σ⁰₁` subformula property, and the quantitative bridge to `CutEliminationComplexity.elimAllCuts`, `tower 1000`, and the exact target formula `exists_u_I_form` (`nnfLen = 22991`) in **pure Lean 4 (`v4.30.0-rc2`)** with ZERO Mathlib.

- **Source file:** `ProtocolC/CutRankAndSubformulaComplexity.lean` (`1,014` lines, `47,164` bytes, UTF-8 without BOM)
- **SHA-256:** `475af31570ae1b48c394403f62acf8a465308c4867518caf8ddfb4e8a5588c97`
- **Imports:** `ProtocolC.TargetCalculus`, `ProtocolC.TargetIFormula`, `ProtocolC.ATR0Calibration`, `ProtocolC.NaturalOrderBarInductionSoundness`, `ProtocolC.CutEliminationComplexity` (`Init` only; zero Mathlib)
- **Build command:** `lean --root=. -j 1 -o .lake/build/lib/lean/ProtocolC/CutRankAndSubformulaComplexity.olean ProtocolC/CutRankAndSubformulaComplexity.lean` (`LEAN_PATH=.lake/build/lib/lean`)
- **Build metrics:** `0` errors, `0` warnings, `21.294s`, peak RSS `385.6 MB` (`< 450 MB`), `.olean` = `3,558,408` bytes
- **Hygiene:** `0` `sorry`/`admit` in code, `0` `native_decide`, `0` custom axioms, `0` `unsafe`, `0` UTF-8 BOMs, `0` hardcoded local paths

## Formalized Results (41 Public Theorems)

### 1. Exact `NNFForm` Logical Complexity (`nnfComplexity`, `nnfQuantRank`, `nnfSetQuantCount`)
- `nnfComplexity_dual`: `nnfComplexity (dualNNF φ) = nnfComplexity φ`
- `nnfQuantRank_dual`: `nnfQuantRank (dualNNF φ) = nnfQuantRank φ`
- `nnfComplexity_substNNF`: `nnfComplexity (substNNF x t φ) = nnfComplexity φ`
- `nnfQuantRank_substNNF`: `nnfQuantRank (substNNF x t φ) = nnfQuantRank φ`
- `nnfComplexity_substSetNNF`: `nnfComplexity (substSetNNF X Y φ) = nnfComplexity φ`
- `nnfQuantRank_le_complexity`: `nnfQuantRank φ ≤ nnfComplexity φ`
- `nnfComplexity_succ_le_nnfLen`: `nnfComplexity φ + 1 ≤ nnfLen φ`
- `nnfComplexity_le_nnfLen`, `nnfQuantRank_lt_nnfLen`, `isFirstOrderNNF_substNNF`, `isFirstOrderNNF_implies_zero_setQuants`

### 2. `RWProof` Cut-Rank, Derivation Height & Exact Cut-Free Subformula Property
- **Exact composition laws:**
  - `rwCutRank_cut`: `rwCutRank (.cut side f d1 d2) = max (nnfComplexity f + 1) (max (rwCutRank d1) (rwCutRank d2))`
  - `rwHeight_cut`: `rwHeight (.cut side f d1 d2) = max (rwHeight d1) (rwHeight d2) + 1`
  - `rwCutRank_wk`, `rwHeight_wk`, `rwCutRank_and`, `rwHeight_and`
- **Cut-free equivalence & size bounds:**
  - `rwCutRank_eq_zero_iff_rwCutCount_eq_zero`: `rwCutRank p = 0 ↔ rwCutCount p = 0`
  - `rwIsCutFree_iff_rwCutCount_eq_zero`: `rwIsCutFree p ↔ rwCutCount p = 0`
  - `rwNodes_eq_logicalNodes_add_wkCount`: `rwNodes p = rwLogicalNodes p + rwWkCount p`
  - `rwHeight_le_rwLogicalNodes`, `rwHeight_le_rwNodes`, `rwLogicalNodes_le_rwLen`, `rwHeight_le_rwLen`
  - `rwHeight_le_rwNodes_le_rwLen_of_wkFree`: for any `wk`-free proof, `rwHeight p ≤ rwNodes p ∧ rwNodes p ≤ rwLen p`
  - `rwCutRank_le_rwLen`: `rwCutRank p ≤ rwLen p`
- **Exact Cut-Free Subformula & Witness Property:**
  - `cutFree_firstOrder_all_firstOrder`: any cut-free `RWProof` of a first-order sequent contains ONLY first-order formulas throughout its entire derivation tree (`rwAllFormulasFirstOrder p`), with `rwSecondOrderCount p = 0` and `rwBICount p = 0`
  - `cutFree_firstOrder_collapses_to_purePA`: adds `checkDomain p → rwIsPurePA p`
  - `cutFree_sigma01_no_set_quantifiers`: cut-free `ACA₀` proof of any `Σ⁰₁` formula has `rwAllFormulasFirstOrder p ∧ rwSecondOrderCount p = 0 ∧ nnfSetQuantCount φ = 0`

### 3. Quantitative Link to `CutEliminationComplexity.elimAllCuts`, `tower 1000` & `exists_u_I_form`
- `rw_elimAllCuts_le_of_bounds`: `rwLen p ≤ N → rwCutRank p ≤ r → elimAllCuts (rwLen p) (rwCutRank p) ≤ elimAllCuts N r`
- `rw_elimAllCuts_height_le_len`, `rw_elimAllCuts_cutFree`, `rw_elimAllCuts_tower_bound`, `rw_hadwiger_tower1000_headroom`, `rw_elimAllCuts_lt_tower1000`
- **Exact kernel-verified constants on `exists_u_I_form` (`exists_u_I_nnf := nnf exists_u_I_form .pos`):**
  - `exists_u_I_nnf_complexity`: `nnfComplexity exists_u_I_nnf = 332` (`iInitialize = 17`, `iSign = 23`, `iRecurrence = 80`, `iCoordinates = 137`, `iMono = 86`)
  - `exists_u_I_nnf_quantRank`: `nnfQuantRank exists_u_I_nnf = 25` (`iInitialize = 2`, `iSign = 4`, `iRecurrence = 11`, `iCoordinates = 14`, `iMono = 9`)
  - `exists_u_I_nnf_firstOrder`: `isFirstOrderNNF exists_u_I_nnf = true`
  - `exists_u_I_nnf_exact_metrics`: `nnfLen = 22991 ∧ nnfComplexity = 332 ∧ nnfQuantRank = 25 ∧ nnfSetQuantCount = 0`
  - `exists_u_I_cut_elim_headroom`: `nnfLen ≤ tower 4`, `elimAllCuts 22991 333 ≤ tower 337 < tower 1000` (`663` tower levels headroom), `elimAllCuts 22991 25 ≤ tower 29 < tower 1000` (`971` tower levels headroom)
  - `exists_u_I_cutFree_pure_firstOrder`: any cut-free `RWProof` of `[exists_u_I_nnf]` is pure first-order throughout (`rwAllFormulasFirstOrder p ∧ rwSecondOrderCount p = 0 ∧ rwBICount p = 0`)

## Verbatim `#print axioms` Audit (`AUDIT_EXIT=0`, All 41 Public Theorems)

- **10 theorems (`[propext]`):** `nnfComplexity_dual`, `nnfQuantRank_dual`, `nnfComplexity_substNNF`, `nnfQuantRank_substNNF`, `nnfComplexity_substSetNNF`, `isFirstOrderNNF_substNNF`, `isFirstOrderNNF_implies_zero_setQuants`, `exists_u_I_nnf_complexity`, `exists_u_I_nnf_quantRank`, `exists_u_I_nnf_firstOrder`
- **17 theorems (`[propext, Quot.sound]`):** `nnfQuantRank_le_complexity`, `nnfComplexity_succ_le_nnfLen`, `nnfComplexity_le_nnfLen`, `nnfQuantRank_lt_nnfLen`, `rwCutRank_cut`, `rwHeight_cut`, `rwCutRank_wk`, `rwHeight_wk`, `rwCutRank_and`, `rwHeight_and`, `rwCutRank_eq_zero_iff_rwCutCount_eq_zero`, `rwIsCutFree_iff_rwCutCount_eq_zero`, `rwNodes_eq_logicalNodes_add_wkCount`, `rwHeight_le_rwLogicalNodes`, `rwHeight_le_rwNodes`, `exists_u_I_nnf_exact_metrics`, `exists_u_I_cut_elim_headroom`
- **14 theorems (`[propext, Classical.choice, Quot.sound]`):** `rwLogicalNodes_le_rwLen`, `rwHeight_le_rwLen`, `rwHeight_le_rwNodes_le_rwLen_of_wkFree`, `rwCutRank_le_rwLen`, `cutFree_firstOrder_all_firstOrder`, `cutFree_firstOrder_collapses_to_purePA`, `cutFree_sigma01_no_set_quantifiers`, `rw_elimAllCuts_le_of_bounds`, `rw_elimAllCuts_height_le_len`, `rw_elimAllCuts_cutFree`, `rw_elimAllCuts_tower_bound`, `rw_hadwiger_tower1000_headroom`, `rw_elimAllCuts_lt_tower1000`, `exists_u_I_cutFree_pure_firstOrder`

```text
'ProtocolC.CutRankAndSubformulaComplexity.nnfComplexity_dual' depends on axioms: [propext]
'ProtocolC.CutRankAndSubformulaComplexity.nnfQuantRank_dual' depends on axioms: [propext]
'ProtocolC.CutRankAndSubformulaComplexity.nnfComplexity_substNNF' depends on axioms: [propext]
'ProtocolC.CutRankAndSubformulaComplexity.nnfQuantRank_substNNF' depends on axioms: [propext]
'ProtocolC.CutRankAndSubformulaComplexity.nnfComplexity_substSetNNF' depends on axioms: [propext]
'ProtocolC.CutRankAndSubformulaComplexity.nnfQuantRank_le_complexity' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.nnfComplexity_succ_le_nnfLen' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.nnfComplexity_le_nnfLen' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.nnfQuantRank_lt_nnfLen' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.isFirstOrderNNF_substNNF' depends on axioms: [propext]
'ProtocolC.CutRankAndSubformulaComplexity.isFirstOrderNNF_implies_zero_setQuants' depends on axioms: [propext]
'ProtocolC.CutRankAndSubformulaComplexity.rwCutRank_cut' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rwHeight_cut' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rwCutRank_wk' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rwHeight_wk' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rwCutRank_and' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rwHeight_and' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rwCutRank_eq_zero_iff_rwCutCount_eq_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rwIsCutFree_iff_rwCutCount_eq_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rwNodes_eq_logicalNodes_add_wkCount' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rwHeight_le_rwLogicalNodes' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rwHeight_le_rwNodes' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rwLogicalNodes_le_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rwHeight_le_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rwHeight_le_rwNodes_le_rwLen_of_wkFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rwCutRank_le_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.cutFree_firstOrder_all_firstOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.cutFree_firstOrder_collapses_to_purePA' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.cutFree_sigma01_no_set_quantifiers' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rw_elimAllCuts_le_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rw_elimAllCuts_height_le_len' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rw_elimAllCuts_cutFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rw_elimAllCuts_tower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rw_hadwiger_tower1000_headroom' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.rw_elimAllCuts_lt_tower1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.exists_u_I_nnf_complexity' depends on axioms: [propext]
'ProtocolC.CutRankAndSubformulaComplexity.exists_u_I_nnf_quantRank' depends on axioms: [propext]
'ProtocolC.CutRankAndSubformulaComplexity.exists_u_I_nnf_firstOrder' depends on axioms: [propext]
'ProtocolC.CutRankAndSubformulaComplexity.exists_u_I_nnf_exact_metrics' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.exists_u_I_cut_elim_headroom' depends on axioms: [propext, Quot.sound]
'ProtocolC.CutRankAndSubformulaComplexity.exists_u_I_cutFree_pure_firstOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
```
