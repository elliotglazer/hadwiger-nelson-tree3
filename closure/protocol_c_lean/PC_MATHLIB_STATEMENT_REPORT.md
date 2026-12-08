# Protocol C — Standard Mathlib Statement Report (`PC_MATHLIB_STATEMENT_REPORT.md`)

## Summary

`ProtocolC/StandardMathlibStatement.lean` upgrades the Protocol C top-level Hadwiger–Nelson `< TREE(3)` theorems to 100% standard Mathlib types (`EuclideanSpace ℝ (Fin 2)`, `dist p q = 1`, `SimpleGraph.induce`, `SimpleGraph.Coloring`, `SimpleGraph.chromaticNumber`), discharges `CombStartupAndPaddingContract` completely, provides the `n(3)`-only bridge eliminating `PA-02` (`n(4)`), and includes a concrete 7-vertex Moser spindle non-vacuity proof (`moserGraph.chromaticNumber = 4`).

- **Toolchain:** `leanprover/lean4:v4.30.0-rc2` + Mathlib `5450b53e5ddc75d46418fabb605edbf36bd0beb6`
- **Build Result:** `lake build ProtocolC.StandardMathlibStatement` → `✔ [2850/2850] Built ProtocolC.StandardMathlibStatement (48s)`, exit `0`, total wall time `56.90s`
- **Hygiene:** `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` hardcoded paths

## Key Components Proved

### 1. Standard Euclidean Unit-Distance Graph & Equivalence
- `euclideanUnitDistGraph : SimpleGraph (EuclideanSpace ℝ (Fin 2))` with `Adj p q := dist p q = 1`.
- `toEuclidean : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)` proved injective (`toEuclidean_injective`), preserving squared Euclidean distance (`dist_sq_toEuclidean`), and inducing an exact adjacency equivalence `euclideanUnitDistGraph_adj_iff` with `A1Decoder.UnitDistanceGraph`.
- `hasProperColoring_iff_colorable` and `lift_six_chromatic_to_euclidean`: for any `V : Finset (ℝ × ℝ)` with `¬ HasProperColoring V 5` and `HasProperColoring V 6`, its image `E := V.image toEuclidean` satisfies:
  - `E.card = V.card` and `Fintype.card (E : Set (EuclideanSpace ℝ (Fin 2))) = V.card`,
  - `IsEmpty (G.Coloring (Fin 5))`,
  - `Nonempty (G.Coloring (Fin 6))`,
  - `G.chromaticNumber = 6` (exact Mathlib `SimpleGraph.chromaticNumber` via `SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable`).

### 2. Discharged Standard Mathlib Top-Level Theorems (Zero `CombStartup` Parameter!)
- **`hadwiger_nelson_mathlib_tree3_from_n3_cut_dag`** (takes **ONLY** `A2BoundedRankDescentContract verifiedReplayRWSystem 7197` + `checkCutDAG cd = some (exists_u_I_vr, cap)` + `cap ≤ tower 1000`):
  - **Eliminates BOTH `CombStartupAndPaddingContract` AND `PA-02` (`n(4)`)!**
  - Uses ONLY `kruskal_tree_theorem_1960` and peer-reviewed `friedman_2001_n3_lower_bound` (Friedman 2001 *JCT-A*).
  - Concludes `∃ E : Finset (EuclideanSpace ℝ (Fin 2)), E.card < TREE3 ∧ Fintype.card E < TREE3 ∧ IsEmpty (G.Coloring (Fin 5)) ∧ Nonempty (G.Coloring (Fin 6)) ∧ G.chromaticNumber = 6 ∧ (∀ x ∈ E, IsAlgebraicCoordBound (x 0) TREE3 ∧ IsAlgebraicCoordBound (x 1) TREE3)`.
- **`hadwiger_nelson_mathlib_tree3_from_n3_tc_rw_proof`**: identical `n(3)`-only standard Mathlib theorem from `TargetCalculus.RWProof`.
- **`hadwiger_nelson_mathlib_tree3_from_verified_cut_dag`**, **`hadwiger_nelson_mathlib_tree3_from_tc_rw_proof`**, **`hadwiger_nelson_mathlib_tree3_from_receipt_and_cut_dag`**: discharge `CombStartupAndPaddingContract` directly via `ProtocolC.CombStartup.combStartupAndPadding_proved` (taking ONLY `hA2`).
- **`hadwiger_nelson_mathlib_unconditional_from_verified_cut_dag`**: unconditional soundness (ZERO custom axioms — not even Kruskal or Friedman!) from any `checkCutDAG`-accepted proof of `exists_u_I_vr` to an induced subgraph `G` of `euclideanUnitDistGraph` with `G.chromaticNumber = 6`.

### 3. Concrete Non-Vacuity Witness: 7-Vertex Moser Spindle (`χ = 4`)
- Explicit exact algebraic construction `moserCoord : Fin 7 → ℝ × ℝ` using `Real.sqrt 3` and `Real.sqrt 11`:
  - `0 ↦ (0, 0)`
  - `1, 4 ↦ ((3√11 - √3)/12, ±(3 + √3√11)/12)`
  - `2, 5 ↦ ((3√11 + √3)/12, ±(3 - √3√11)/12)`
  - `3, 6 ↦ (√11 / 2, ±1/2)`
- Proved in `euclideanUnitDistGraph` with standard Lean axioms ONLY (`[propext, Classical.choice, Quot.sound]`):
  - `moserVert_injective` & `moserFinset_card : moserFinset.card = 7`
  - All 11 unit-distance edges (`dist = 1`) and 3 non-edges for the 4-coloring
  - `moserGraph_not_colorable_three : IsEmpty (moserGraph.Coloring (Fin 3))`
  - `moserGraph_colorable_four : Nonempty (moserGraph.Coloring (Fin 4))`
  - `moserGraph_chromaticNumber_eq_four : moserGraph.chromaticNumber = 4`

## Verbatim `#print axioms` Output

```text
'ProtocolC.StandardMathlibStatement.hadwiger_nelson_mathlib_tree3_from_verified_cut_dag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound,
 ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960]
'ProtocolC.StandardMathlibStatement.hadwiger_nelson_mathlib_tree3_from_tc_rw_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound,
 ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960]
'ProtocolC.StandardMathlibStatement.hadwiger_nelson_mathlib_tree3_from_receipt_and_cut_dag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound,
 ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960]
'ProtocolC.StandardMathlibStatement.hadwiger_nelson_mathlib_tree3_from_n3_cut_dag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960,
 ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound]
'ProtocolC.StandardMathlibStatement.hadwiger_nelson_mathlib_tree3_from_n3_tc_rw_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960,
 ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound]
'ProtocolC.StandardMathlibStatement.hadwiger_nelson_mathlib_unconditional_from_verified_cut_dag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.StandardMathlibStatement.moserFinset_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.StandardMathlibStatement.moserGraph_not_colorable_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.StandardMathlibStatement.moserGraph_colorable_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.StandardMathlibStatement.moserGraph_chromaticNumber_eq_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
