# Protocol C — `PC-PROP-CUT-ELIM` Report (`ProtocolC/PropositionalCutEliminationRW.lean`)

## Summary

`ProtocolC/PropositionalCutEliminationRW.lean` implements **complete, 100% constructive Gentzen–Tait propositional cut elimination** directly on the quantifier-free fragment of `TargetCalculus.RWProof` in **pure Lean 4 (`v4.30.0-rc2`)** with ZERO Mathlib and ZERO `Classical.choice`.

- **Source file:** `ProtocolC/PropositionalCutEliminationRW.lean` (`1,562` lines, `79,057` bytes, UTF-8 without BOM)
- **SHA-256:** `b786c439bbdea118aea380b56c29ffbcd452c7bc9bf03e3c1a60655d0779def8`
- **Imports:** `ProtocolC.OneSidedTaitInversionAndContraction` (`Init` only; zero Mathlib)
- **Build command:** `lean --root=. -j 1 -o .lake/build/lib/lean/ProtocolC/PropositionalCutEliminationRW.olean ProtocolC/PropositionalCutEliminationRW.lean` (`LEAN_PATH=.lake/build/lib/lean`)
- **Build metrics:** `0` errors, `0` warnings, `17.493s`, peak RSS `466.1 MB` (transitive `.olean` import footprint), `.olean` = `5,848,232` bytes
- **Hygiene:** `0` `sorry`/`admit` in code, `0` `native_decide`, `0` custom axioms, `0` `Classical.choice`, `0` `unsafe`, `0` UTF-8 BOMs, `0` hardcoded local paths

## Formalized Results (15 Public Theorems + 12 Public Constructive Proof Transformers)

### 1. Structural Propositional Fragment (`isPropNNF`, `rwIsPropositional`)
- `isPropNNF_dual`: `isPropNNF (dualNNF φ) = isPropNNF φ`
- `dualNNF_invol`: `dualNNF (dualNNF φ) = φ`
- `rwIsPropositional_conclusion`: every propositional `RWProof` has an `isPropNNF` conclusion sequent
- Structural closure: `rwIsPropositional_subsetWeakening`, `rwIsPropositional_permute` (unconditional), `rwIsPropositional_contract` (unconditional)
- Automatic certification: `noShadowSeq_of_propSeq`, `rwIsPropositional_implies_checkDomain`, `rwIsPropositional_implies_biCount_zero`, `rwIsPropositional_implies_isACA0`, `rwHeight_pos` (`1 ≤ rwHeight p`)

### 2. Height-Preserving, Cut-Rank-Preserving Deep Structural Inversion
- `propInvertAndLAux`, `propInvertAndL`: `RWProof (.and A B :: Γ) → PropBound (A :: Γ) (rwCutRank p) (rwHeight p)` (introduces ZERO new cuts; preserves `rwCutRank ≤ rwCutRank p` and `rwHeight ≤ rwHeight p`)
- `propInvertAndRAux`, `propInvertAndR`: `RWProof (.and A B :: Γ) → PropBound (B :: Γ) (rwCutRank p) (rwHeight p)`
- `propInvertOrAux`, `propInvertOr`: `RWProof (.or A B :: Γ) → PropBound (A :: B :: Γ) (rwCutRank p) (rwHeight p)`

### 3. Single-Rank Reduction & Complete Constructive Propositional Cut Elimination
- `propElimNegLitCutAux`: exact cut-free atomic cut elimination on negative literals (`neq`, `nmem`) over `{ax1, reflex, or0, or1, and, wk}` with exact additive height bound `rwHeight ≤ rwHeight pPos + rwHeight pNeg`
- `propElimTopCut`: eliminates a single cut of complexity `≤ k` between two rank-`≤ k` propositional proofs (atomic case `k = 0` via `propElimNegLitCutAux`, compound `and`/`or` cases `k ≥ 1` via deep structural inversion + 2-cut reduction), returning a rank-`≤ k` propositional proof of height `≤ rwHeight p1 + rwHeight p2` (`k = 0`) or `≤ max (rwHeight p1) (rwHeight p2) + 2` (`k ≥ 1`)
- `propLowerCutRank`: lowers cut rank `k + 1 → k` across an entire propositional `RWProof` with uniform exponential bound `rwHeight q ≤ 2 ^ (rwHeight p)`
- `propElimCutsIter` & `propElimAllCuts`: iterates `propLowerCutRank` `rwCutRank p` times to produce a literal cut-free `TargetCalculus.RWProof`
- **`propElimAllCuts_spec` (Master Theorem):** for EVERY propositional `RWProof p` of `Γ`, `q := propElimAllCuts p hp` satisfies:
  - `rwIsPropositional q`
  - `rwCutRank q = 0` (`rwIsCutFree q`)
  - `rwCutCount q = 0`
  - `rwBICount q = 0`
  - `checkDomain q`
  - `rwHeight q ≤ elimAllCuts (rwHeight p) (rwCutRank p)` (exact `CutEliminationComplexity` bound!)
- `propElimAllCuts_height_tower_bound`: `rwHeight p ≤ tower k → rwHeight (propElimAllCuts p hp) ≤ tower (k + rwCutRank p)`

### 4. Concrete Kernel-Checked Multi-Cut Elimination Witnesses
- `sampleMultiCutProof` / `sampleMultiCutProof_isProp` / **`sampleMultiCut_eliminated`**: multi-cut proof with a rank-3 nested conjunction cut and a rank-2 disjunction cut (`rwCutRank = 3`, `rwCutCount = 2`) reduced by `propElimAllCuts` to a literal cut-free proof with `rwCutRank = 0`, `rwIsCutFree`, `rwCutCount = 0`, `rwBICount = 0`, `checkDomain`
- **`sampleAndCut_fully_eliminated`**: eliminates `sampleAndCutProof` (`rwCutRank = 2`) to a literal cut-free proof with `rwCutRank = 0`, `rwCutCount = 0`, `rwBICount = 0`, `checkDomain`

## Verbatim `#print axioms` Audit (`AUDIT_EXIT=0`, All 27 Public Exports — 100% Constructive!)

- **2 / 27 exports:** `[propext]`
- **25 / 27 exports:** `[propext, Quot.sound]`
- **Global closure:** strictly `⊆ {propext, Quot.sound}` (**`0` `Classical.choice`**, `0` custom axioms, `0` `Lean.ofReduceBool`, `0` `sorryAx`!)

```text
'ProtocolC.PropositionalCutEliminationRW.isPropNNF_dual' depends on axioms: [propext]
'ProtocolC.PropositionalCutEliminationRW.dualNNF_invol' depends on axioms: [propext]
'ProtocolC.PropositionalCutEliminationRW.rwIsPropositional_conclusion' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.rwIsPropositional_subsetWeakening' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.rwIsPropositional_permute' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.rwIsPropositional_contract' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.noShadowSeq_of_propSeq' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.rwIsPropositional_implies_checkDomain' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.rwIsPropositional_implies_biCount_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.rwIsPropositional_implies_isACA0' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.rwHeight_pos' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.propInvertAndLAux' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.propInvertAndRAux' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.propInvertOrAux' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.propInvertAndL' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.propInvertAndR' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.propInvertOr' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.propElimNegLitCutAux' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.propElimTopCut' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.propLowerCutRank' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.propElimCutsIter' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.propElimAllCuts' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.propElimAllCuts_spec' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.propElimAllCuts_height_tower_bound' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.sampleMultiCutProof_isProp' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.sampleMultiCut_eliminated' depends on axioms: [propext, Quot.sound]
'ProtocolC.PropositionalCutEliminationRW.sampleAndCut_fully_eliminated' depends on axioms: [propext, Quot.sound]
```
