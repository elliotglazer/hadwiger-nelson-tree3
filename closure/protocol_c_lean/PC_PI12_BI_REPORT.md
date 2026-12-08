# Protocol C — `PC-PI12-BI` Report (`ProtocolC/NaturalOrderBarInductionSoundness.lean`)

## Summary

`ProtocolC/NaturalOrderBarInductionSoundness.lean` formally links the proof-theoretic subsystem hierarchy (`PurePA ⊂ ACA₀ ⊂ NaturalOrder-Π¹₂-BI`) from `ProtocolC.ATR0Calibration` to constructive well-foundedness below $\varepsilon_0$ (`ProtocolC.CantorNormalFormAndHardyArith.cnfLt_wf`) and standard-model soundness in `ProtocolC.TargetCalculus`, using **pure Lean 4 (`v4.30.0-rc2`)** with ZERO Mathlib.

- **Source file:** `ProtocolC/NaturalOrderBarInductionSoundness.lean` (`760` lines, `35,093` bytes, UTF-8 without BOM)
- **SHA-256:** `031340658ad0e2c2f0b727759020a8a3f61896a3522dc9798d98aca4d58e6c4f`
- **Imports:** `ProtocolC.TargetCalculus`, `ProtocolC.ATR0Calibration`, `ProtocolC.CantorNormalFormAndHardyArith` (`Init` only; zero Mathlib)
- **Build command:** `lean --root=. -j 1 -o .lake/build/lib/lean/ProtocolC/NaturalOrderBarInductionSoundness.olean ProtocolC/NaturalOrderBarInductionSoundness.lean` (`LEAN_PATH=.lake/build/lib/lean`)
- **Build metrics:** `0` errors, `0` warnings, `9.93s`, peak RSS `352.7 MB` (`< 450 MB`), `.olean` = `2,198,560` bytes
- **Hygiene:** `0` `sorry`/`admit` in code, `0` `native_decide`, `0` custom axioms, `0` `unsafe`, `0` UTF-8 BOMs, `0` hardcoded local paths

## Formalized Results (55 Public Theorems)

### 1. Well-Foundedness (`Acc`), Progressive Induction & Bar-Induction Soundness (`<` and `< ε₀`)
- **Constructive order-theoretic equivalences (`∅` axioms):**
  - `wf_iff_transfiniteInd`: `WellFounded R ↔ SatisfiesTransfiniteInd R`
  - `wf_iff_genBarInd`: `WellFounded R ↔ SatisfiesGenBarInd R`
  - `wf_iff_pi12BarInd`: `WellFounded R ↔ SatisfiesPi12BarInd R`
  - `acc_iff_forall_progressive`, `acc_of_hom`, `wf_of_hom`
- **Constructive `< ε₀` to `<` bridge (`[propext, Quot.sound]`):**
  - `nat_lt_embeds_cnfLt`: `m < n → CNFLt (cnfNat m) (cnfNat n)`
  - `nat_lt_wf_from_cnfLt_wf`: pulls back `WellFounded (<)` on `Nat` directly from `cnfLt_wf`
  - `cnfLt_transfiniteInd`, `cnfLt_genBarInd`, `cnfLt_pi12BarInd`, `cnf_bar_induction_on_valid`
  - `nat_lt_transfiniteInd`, `nat_lt_genBarInd`, `nat_lt_pi12BarInd`
- **Standard-model soundness for ALL `TargetCalculus.NNFForm` predicates (not just `Π¹₂`):**
  - `naturalRelation_eval_iff`, `naturalRelation_wf`
  - `naturalOrder_bar_induction_all_NNF_sound`: natural-order bar induction holds in `(ℕ, 𝒫(ℕ))` for arbitrary `NNFForm` formulas `φ` (unrestricted quantifier complexity)
  - `naturalOrder_pi12_bi_all_NNF_sound`: `Π¹₂`-form natural-order bar induction holds for arbitrary `NNFForm` matrices `φ` (dropping `isArithmeticNNF`)
  - `naturalOrder_wf_form_valid`: second-order well-foundedness formula holds for every `naturalRelation`-certified `rel`

### 2. Exact Subsystem Conservation & Proof-Tree Metrics (`rwBICount`, `rwCutCount`, `rwBIDepth`, `rwNodes`)
- **Metric definitions & global bounds (`[propext, Quot.sound]`):**
  - `rwNodes_pos` (`1 ≤ rwNodes p`), `rwBICount_le_rwNodes`, `rwCutCount_le_rwNodes`, `rwBICount_add_rwCutCount_le_rwNodes`, `rwBIDepth_le_rwBICount`
- **Exact `ACA₀` characterizations (`[propext, Quot.sound]`):**
  - `rwBIDepth_eq_zero_iff_rwBICount_eq_zero`: `rwBIDepth p = 0 ↔ rwBICount p = 0`
  - `rwBICount_eq_zero_iff_rwIsACA0`: under `checkDomain p`, `rwBICount p = 0 ↔ rwIsACA0 p`
  - `rwBIDepth_eq_zero_iff_rwIsACA0`: under `checkDomain p`, `rwBIDepth p = 0 ↔ rwIsACA0 p`
  - `rwIsPurePA_implies_zero_BI_metrics`
- **Exact additivity & conservation laws (`[propext, Quot.sound]`):**
  - `rwBICount_cut`, `rwCutCount_cut`, `rwBIDepth_cut`, `rwNodes_cut`
  - `rwBICount_wk`, `rwCutCount_wk`, `rwBIDepth_wk`, `rwNodes_wk`
  - `rwBICount_and`, `rwCutCount_and`, `rwBIDepth_and`
  - `rwBICount_or0`, `rwCutCount_or0`, `rwBICount_or1`, `rwCutCount_or1`
  - `rw_cut_aca0_left_preserves_bi_metrics`, `rw_cut_aca0_right_preserves_bi_metrics`
- **99-obligation track ledger BI bound (`∅` / `[propext]`):**
  - `trackLedger99_bi_budget_eq_one` (`= 1`), `trackLedger99_bi_contribution_le_one` (`≤ 1`)
  - `trackLedger99_unique_bi_obligation_is_c401`: every non-`ACA₀` entry in `trackLedger99` is `"C4-01"` with obligation count `1` and BI budget `1`

### 3. Proof-Theoretic Reflection
- **Constructive reflection (`[propext]` / `[propext, Quot.sound]`):**
  - `isSigma01NNF_implies_firstOrder`
  - `aca0_sigma01_zero_bi_reflection`: every `rwIsACA0` proof of a `Σ⁰₁` formula has `rwBICount p = 0`, `rwBIDepth p = 0`, `checkDomain p`, and `rwBICount p ≤ rwNodes p`
  - `naturalOrderBI_structural_reflection`: every `rwIsNaturalOrderPi12BI` proof satisfies `checkDomain p`, `noShadowSeq Γ`, `rwBIDepth p ≤ rwBICount p`, and `rwBICount p + rwCutCount p ≤ rwNodes p`
- **Standard-model reflection (`[propext, Classical.choice, Quot.sound]` via `TargetCalculus.rwProof_sound_sequent`):**
  - `naturalOrderBI_standard_model_reflection`
  - `naturalOrderBI_closed_sentence_reflection`
  - `aca0_closed_sentence_reflection`

## `#print axioms` Breakdown (All 55 Public Theorems)

Audited via `lean --root=. -j 1 --stdin` (`AUDIT_EXIT=0`):
- **8 theorems (`∅` — zero axioms):** `wf_iff_transfiniteInd`, `wf_iff_genBarInd`, `wf_iff_pi12BarInd`, `acc_iff_forall_progressive`, `acc_of_hom`, `wf_of_hom`, `trackLedger99_bi_budget_eq_one`, `trackLedger99_bi_contribution_le_one`
- **2 theorems (`[propext]`):** `trackLedger99_unique_bi_obligation_is_c401`, `isSigma01NNF_implies_firstOrder`
- **37 theorems (`[propext, Quot.sound]`):** all `< ε₀` / `<` constructive well-foundedness & bar-induction theorems (`9`), all `RWProof` BI/cut/depth/node metric & conservation theorems (`26`), and constructive reflection (`2`)
- **8 theorems (`[propext, Classical.choice, Quot.sound]`):** the `5` `naturalRelation_*` semantic bridges (via `TargetCalculus.naturalRelation_sound`) and the `3` classical sequent-calculus standard-model reflection theorems (via `TargetCalculus.rwProof_sound_sequent`)
- **Constructive count:** `47 / 55` theorems strictly `⊆ {propext, Quot.sound}`; `55 / 55` strictly `⊆ {propext, Classical.choice, Quot.sound}`; `0` custom axioms, `0` `Lean.ofReduceBool`, `0` `sorryAx`.
