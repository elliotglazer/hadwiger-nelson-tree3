# Protocol C (`PC-FO-HERBRAND`) — Constructive Herbrand Witness Extraction & First-Order Quantifier Cut-Reduction Report

## 1. Deliverable Summary

| Metric | Value |
|---|---|
| Source file | `ProtocolC/FirstOrderHerbrandWitnessRW.lean` |
| Lines / Bytes | `1,275` lines / `65,095` bytes |
| SHA-256 | `668de9d1ff87fc4f2f8e36c4c692a737d00d4247150b22294fc85cc2f5130fd5` |
| Compiled artifact | `.lake/build/lib/lean/ProtocolC/FirstOrderHerbrandWitnessRW.olean` (`4,726,864` bytes) |
| Imports | `ProtocolC.TargetCalculus`, `ProtocolC.PropositionalCutEliminationRW` (pure Lean 4 `v4.30.0-rc2` `Init` ONLY — ZERO Mathlib) |
| Build command | Standalone `lean.exe --root=. -j 1 -o .lake/build/lib/lean/ProtocolC/FirstOrderHerbrandWitnessRW.olean ProtocolC/FirstOrderHerbrandWitnessRW.lean` |
| Compile time / Peak RSS | `12.024s` / `435.8 MB` (`< 500 MB` limit, `0` errors, `0` warnings) |
| Declarations | `20` public theorems (`+ 14` private helper theorems = `34` theorems total), `18` public definitions, `1` structure (`HerbrandResult`) |
| Prohibited constructs | `0` `sorry` / `admit`, `0` `native_decide`, `0` custom axioms, `0` `unsafe`, `0` UTF-8 BOM |

## 2. Architecture & Main Results

### Part 1 — Term Metrics, Quantifier-Free Substitution, and Pure-FOL Fragments
- Term size/encoding/evaluation ceilings: `termSize`, `maxTermSize`, `maxTermLen`, `maxTermVal`, with `termSize_le_termLen`, `maxTermSize_le_maxTermLen`, `maxTermLen_cons`, `maxTermLen_append`, `evalTerm_le_maxTermVal`.
- Quantifier-free NNF substitution preservation: `isPropNNF_substNNF`, `isPropNNF_freeForTermNNF`, `dualNNF_substNNF`, `isAtomNNF_substNNF`, `substNNF_substVar_fresh_prop`.
- Exact cut-free fragments on `TargetCalculus.RWProof`:
  - `rwIsQuantFreePA`: cut-free, BI-free, quantifier-free PA proofs (`ax1`, `or0`, `or1`, `and2`, `wk`, plus first-order PA axioms `eqRefl`..`succNonZero`).
  - `rwIsPureFOLCutFree`: cut-free, BI-free, induction-free pure-FOL proofs (adds `exNum` and `allNum`).
  - `rwIsQuantFreePA_metrics` and `rwIsPureFOLCutFree_cut_and_bi_free` certify `rwCutCount = 0`, `rwCutRank = 0`, `rwBICount = 0`.

### Part 2 — Constructive Herbrand Disjunction Extraction (Pure Structural Recursion)
- `HerbrandResult`, `herbrandExtractAux`, `herbrandExtract`, `herbrandTerms`, and `herbrand_witness_extraction`:
  - Implemented via pure structural recursion on `p : RWProof Γ` (delegating `.wk` weakening-reassembly steps to 5 small helper functions `herbrandStepOr0`, `herbrandStepOr1`, `herbrandStepAnd`, `herbrandStepExNum`, `herbrandStepWk` — zero `termination_by`, direct kernel `rfl` reduction!).
  - Given any `rwIsPureFOLCutFree p` of a `Σ⁰₁` sequent (`Γ ⊆ (.ex x φ) :: Δ` with `isPropNNF φ = true` and every `ψ ∈ Δ` quantifier-free), constructively returns:
    1. A finite witness list `ts : List Term` (`herbrandTerms p`),
    2. A cut-free, BI-free, quantifier-free proof `q : RWProof (herbrandInsts x φ ts ++ Δ)` (`rwIsQuantFreePA q`),
    3. Exact quantitative bounds: `ts.length ≤ rwNodes p`, `maxTermSize ts ≤ maxTermLen ts ≤ rwLen p`, `rwCutRank q = 0`, `rwCutCount q = 0`, `rwBICount q = 0`, and `checkDomain q`.

### Part 3 — Standard-Model `Σ⁰₁` Witness Ceiling Theorem
- `sigma01_cutFree_explicit_witness_bound`:
  - Combines `herbrandExtract` with `TargetCalculus.rwProof_sound_sequent` to extract, for any cut-free pure-FOL `RWProof` `p` of `[.ex x φ]` (`isPropNNF φ = true`) and any environment `env : Env`, an explicit witness `u : Nat` and Herbrand term `t ∈ herbrandTerms p` satisfying:
    - `u = evalTerm env.1 t`,
    - `holdsNNF (envUpdateNum env x u) φ`,
    - `u ≤ maxTermVal env.1 (herbrandTerms p)`,
    - `(herbrandTerms p).length ≤ rwNodes p` and `maxTermSize (herbrandTerms p) ≤ rwLen p`.

### Part 4 — Constructive Term-Substitution, `allNum` Inversion & Principal Quantifier Cut Reduction
- `propSubstTermProof` & `propSubstTermProof_metrics`: constructive variable-to-term substitution on propositional `RWProof`s preserving **exact** `rwHeight` and `rwCutRank` (and `rwIsPropositional`, `checkDomain`, `rwBICount`).
- `foInvertAllNumPremise`: height-preserving instantiation of an `allNum` premise at any witness term `t` (for quantifier-free body `body` and `noShadowSeq` premise).
- `foReduceQuantCut`, `foReduceAllExCutProp`, & `foReduceAllExCutProp_spec`: principal `allNum`/`exNum` quantifier cut reduction replacing a cut on `all x body` / `ex x (dualNNF body)` (`rwCutRank ≥ nnfComplexity body + 2`) by a cut on the strictly simpler quantifier-free instance `substNNF x t body` (`rwCutRank ≤ nnfComplexity body + 1`) with strict `rwHeight` decrease (`rwHeight < max (rwHeight pAll + 1) (rwHeight pEx + 1) + 1`), exact `rwBICount` preservation, and `checkDomain` preservation.

### Part 5 — Kernel-Checked Concrete Witnesses
- `sampleHerbrandExOr_verified`: `[∃ x, x = 0 ∨ x = S(0)]` extracts `herbrandTerms = [.zero]` (`ts.length = 1 ≤ rwNodes = 3`, `maxTermSize = 1 ≤ rwLen = 19`, `rwCutRank = 0`).
- `sampleHerbrandAddZero_verified`: `[∃ x, x + 0 = x]` extracts `herbrandTerms = [.var 0]` (`ts.length = 1 ≤ rwNodes = 2`, `maxTermSize = 1 ≤ rwLen = 14`, `rwCutRank = 0`).
- `sampleHerbrandTwoWitness_verified`: 2-witness branching conjunction proof extracts `herbrandTerms = [.zero, .succ .zero]` (`ts.length = 2 ≤ rwNodes = 5`, `maxTermSize = 2 ≤ rwLen = 78`, `rwCutRank = 0`).
- `sampleQuantCut_verified`: principal `allNum`/`exNum` quantifier cut reduces `rwCutRank` from `2` to `1` and `rwHeight` from `3` to `2`, preserving `checkDomain` and `rwBICount = 0`.

## 3. Verbatim `#print axioms` Audit

All `27` audited public exports (`20` public theorems + `7` core proof transformers / extractors) pass with `AUDIT_EXIT=0`, `0` custom axioms, `0` `sorryAx`, and `0` `Lean.ofReduceBool` (`14/27` strictly constructive `⊆ {propext, Quot.sound}`; `13/27` additionally inherit `Classical.choice` solely from standard-model / decidability helpers in `TargetCalculus`):

```text
'ProtocolC.FirstOrderHerbrandWitnessRW.termSize_le_termLen' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.maxTermSize_le_maxTermLen' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.maxTermLen_cons' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.maxTermLen_append' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.evalTerm_le_maxTermVal' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.isPropNNF_substNNF' depends on axioms: [propext]
'ProtocolC.FirstOrderHerbrandWitnessRW.isPropNNF_freeForTermNNF' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.dualNNF_substNNF' depends on axioms: [propext]
'ProtocolC.FirstOrderHerbrandWitnessRW.isAtomNNF_substNNF' depends on axioms: [propext]
'ProtocolC.FirstOrderHerbrandWitnessRW.substNNF_substVar_fresh_prop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.rwIsQuantFreePA_metrics' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.rwIsPureFOLCutFree_cut_and_bi_free' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.herbrandExtractAux' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.herbrandExtract' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.herbrandTerms' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.herbrand_witness_extraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.sigma01_cutFree_explicit_witness_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.propSubstTermProof' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.propSubstTermProof_metrics' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.foInvertAllNumPremise' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.foReduceQuantCut' depends on axioms: [propext, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.foReduceAllExCutProp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.foReduceAllExCutProp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.sampleHerbrandExOr_verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.sampleHerbrandAddZero_verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.sampleHerbrandTwoWitness_verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FirstOrderHerbrandWitnessRW.sampleQuantCut_verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
