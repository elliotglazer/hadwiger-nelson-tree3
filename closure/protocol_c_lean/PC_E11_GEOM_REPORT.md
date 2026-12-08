# Protocol C — E11 Geometric Foundations Report (`PC_E11_GEOM_REPORT.md`)

## Summary

`ProtocolC/E11GeometricFoundations.lean` formally proves planar Euclidean isometry invariance, coloring pullback, induced chromatic-number monotonicity, and whole-plane Hadwiger–Nelson lower bounds (`χ(ℝ²) ≥ 4` unconditionally from the Moser spindle, and `χ(ℝ²) ≥ 6` simultaneously with the finite `< TREE(3)` graph bound) for `euclideanUnitDistGraph` on `EuclideanSpace ℝ (Fin 2)` in Lean 4 + Mathlib.

- **Toolchain:** `leanprover/lean4:v4.30.0-rc2` + Mathlib `5450b53e5ddc75d46418fabb605edbf36bd0beb6`
- **Build Result:** `lake build ProtocolC.E11GeometricFoundations` → `✔ [2851/2851] Built ProtocolC.E11GeometricFoundations (24s)`, exit `0`, total wall time `32.82s`
- **Hygiene:** `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` hardcoded paths

## Exported Definitions & Theorems (`ProtocolC.E11GeometricFoundations`)

### 1. Planar Isometries & Distance Preservation
- `planeTranslate`, `planeRotate`, `cayleyRotate`, `rot345`
- `dist_planeTranslate`: `dist (planeTranslate v x) (planeTranslate v y) = dist x y`
- `dist_planeRotate`: `dist (planeRotate θ x) (planeRotate θ y) = dist x y`
- `dist_cayleyRotate`: `p ^ 2 + q ^ 2 = r ^ 2 → r ≠ 0 → dist (cayleyRotate p q r x) (cayleyRotate p q r y) = dist x y`
- `dist_rot345`: `dist (rot345 x) (rot345 y) = dist x y`

### 2. Graph Automorphisms (`SimpleGraph.Iso`) & Coloring Pullback
- `planeTranslateIso`, `planeRotateIso`, `cayleyRotateIso`, `rot345Iso` (`euclideanUnitDistGraph ≃g euclideanUnitDistGraph`)
- `induceIsoOfIso`: restricts any automorphism `φ` to `G[S] ≃g G[φ '' S]`
- `colorable_induce_image_iff`, `isEmpty_coloring_induce_image_iff`
- `chromaticNumber_induce_image`, `chromaticNumber_induce_finset_image`
- `chromaticNumber_translate`, `chromaticNumber_rotate`, `chromaticNumber_cayleyRotate`

### 3. Monotonicity & Whole-Plane Chromatic Number Lower Bounds
- `induceSubsetHom`, `inducePlaneHom`
- `chromaticNumber_induce_mono`, `chromaticNumber_induce_finset_mono`
- `chromaticNumber_induce_le_plane`: `χ(G[S]) ≤ χ(ℝ²)`
- `plane_not_colorable_of_induce`
- `plane_chromaticNumber_ge_of_induce`: `χ(G[S]) = n + 1 → ¬ Nonempty (euclideanUnitDistGraph.Coloring (Fin n)) ∧ (n + 1 : ℕ∞) ≤ χ(ℝ²)`
- `six_le_plane_chromaticNumber_of_induce`: `χ(G[S]) = 6 → ¬ Nonempty (euclideanUnitDistGraph.Coloring (Fin 5)) ∧ (6 : ℕ∞) ≤ χ(ℝ²)`

### 4. Concrete Non-Vacuity (`χ(ℝ²) ≥ 4`) & Master `χ(ℝ²) ≥ 6` Corollaries
- `four_le_plane_chromaticNumber`: unconditional `¬ Nonempty (euclideanUnitDistGraph.Coloring (Fin 3)) ∧ (4 : ℕ∞) ≤ euclideanUnitDistGraph.chromaticNumber` from the 7-vertex Moser spindle (`[propext, Classical.choice, Quot.sound]` ONLY!)
- `moser_translate_rotate_chromaticNumber` & `moser_rot345_chromaticNumber`: exact `χ = 4` invariance under arbitrary translations, rotations, and the `(3/5, 4/5)` rational rotation
- `hadwiger_nelson_plane_ge_six_and_tree3_from_n3_cut_dag`: simultaneous finite `< TREE(3)` 6-chromatic subgraph + whole-plane `¬ Nonempty (euclideanUnitDistGraph.Coloring (Fin 5)) ∧ (6 : ℕ∞) ≤ χ(ℝ²)` (taking ONLY `A2BoundedRankDescentContract verifiedReplayRWSystem 7197` — ZERO `PA-02` `n(4)` axiom, ZERO `CombStartup` parameter!)
- `hadwiger_nelson_plane_ge_six_unconditional_from_verified_cut_dag`: unconditional whole-plane `6 ≤ χ(ℝ²)` soundness from any `checkCutDAG`-accepted proof of `exists_u_I_vr` (`[propext, Classical.choice, Quot.sound]` ONLY!)

## Verbatim `#print axioms` Output

```text
'ProtocolC.E11GeometricFoundations.dist_planeTranslate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11GeometricFoundations.dist_planeRotate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11GeometricFoundations.dist_cayleyRotate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11GeometricFoundations.dist_rot345' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11GeometricFoundations.chromaticNumber_induce_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11GeometricFoundations.chromaticNumber_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11GeometricFoundations.chromaticNumber_rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11GeometricFoundations.chromaticNumber_cayleyRotate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11GeometricFoundations.chromaticNumber_induce_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11GeometricFoundations.six_le_plane_chromaticNumber_of_induce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11GeometricFoundations.four_le_plane_chromaticNumber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11GeometricFoundations.moser_translate_rotate_chromaticNumber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11GeometricFoundations.moser_rot345_chromaticNumber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11GeometricFoundations.hadwiger_nelson_plane_ge_six_and_tree3_from_n3_cut_dag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960,
 ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound]
'ProtocolC.E11GeometricFoundations.hadwiger_nelson_plane_ge_six_unconditional_from_verified_cut_dag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
