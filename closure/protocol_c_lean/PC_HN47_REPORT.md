# Protocol C — `PC-MATHLIB-HN47` Verification Report (`ProtocolC/HadwigerNelsonClassicalBounds.lean`)

## Build Summary

- **Target:** `lake build ProtocolC.HadwigerNelsonClassicalBounds` (single-threaded build from `protocol_c_lean`)
- **Result:** `✔ [2854/2854] Built ProtocolC.HadwigerNelsonClassicalBounds (47s)` — `Build completed successfully (2854 jobs).`
- **Total Wall Time:** `53.70s` (exit code `0`)
- **Module Size:** `734` lines, `31` audited exported theorems/lemmas/constructions
- **Errors / Warnings in `HadwigerNelsonClassicalBounds.lean`:** `0` errors, `0` warnings
- **Proof Hygiene:** `0` code `sorry`, `0` `admit`, `0` code `native_decide`, `0` custom `axiom`, `0` hardcoded paths or leaked workspace strings

---

## Exported Declarations (`namespace ProtocolC.HadwigerNelsonClassicalBounds`)

### 1. Unconditional Classical Hadwiger–Nelson Bracket `4 ≤ χ(ℝ²) ≤ 7`

- `isbellScale` (`= 4 / 5`), `hexCenter`, `dist_sq_hexCenter` — hexagonal Eisenstein lattice with exact squared distance `s^2 * (da^2 + da * db + db^2)`
- `exists_hexCenter_near` — exact barycentric equilateral-triangle covering theorem: every `p ∈ ℝ²` lies within squared distance `≤ isbellScale^2 / 3 = 16 / 75 < 1 / 4` of a hexagonal lattice center
- `eisenstein_norm_ge_seven` — mod-7 Eisenstein norm separation: `(da, db) ≠ (0, 0) ∧ 7 ∣ (da - 2 * db) → 7 ≤ da^2 + da * db + db^2`
- `isbellCell`, `isbellColorFn`, `isbellSevenColoring : euclideanUnitDistGraph.Coloring (Fin 7)` — explicit proper 7-coloring of the entire Euclidean plane
- `isbell_seven_coloring : Nonempty (euclideanUnitDistGraph.Coloring (Fin 7))`
- `euclideanUnitDistGraph_chromatic_le_seven : euclideanUnitDistGraph.chromaticNumber ≤ (7 : ENat)`
- `hadwiger_nelson_classical_bracket : (4 : ENat) ≤ euclideanUnitDistGraph.chromaticNumber ∧ euclideanUnitDistGraph.chromaticNumber ≤ (7 : ENat)` — unconditional classical Hadwiger–Nelson bracket directly in Mathlib's `SimpleGraph.chromaticNumber`

### 2. Exact `ℝ²` Embeddings of Golomb's 10-Vertex Graph (`χ = 4`) & de Grey's `H_7` (`χ = 3`)

- `quadInt3ToReal`, `quadInt3ToReal_add`, `quadInt3ToReal_sub`, `quadInt3ToReal_mul`, `quadInt3PointToEuclidean`, `dist_sq_quadInt3PointToEuclidean`
- `biquad311ToReal`, `biquad311ToReal_add`, `biquad311ToReal_sub`, `biquad311ToReal_mul`, `biquad311PointToEuclidean`, `dist_sq_biquad311PointToEuclidean`
- **Golomb's 10-Vertex 18-Edge Graph (`χ = 4`):** `golombReal`, `golombReal_injective`, `golombReal_edges_unit`, `golombFinset`, `golombFinset_card`, `golombGraph`, `golombGraph_not_colorable_three`, `golombGraph_colorable_four`, `golombGraph_chromaticNumber_eq_four`, `golomb_embeds_in_euclideanUnitDistGraph`
- **de Grey's 7-Vertex 12-Edge Hexagonal Wheel `H_7` (`χ = 3`):** `hexWheelReal`, `hexWheelReal_injective`, `hexWheelReal_edges_unit`, `hexWheelFinset`, `hexWheelFinset_card`, `hexWheelGraph`, `hexWheel3Coloring`, `hexWheelGraph_not_colorable_two`, `hexWheelGraph_colorable_three`, `hexWheelGraph_chromaticNumber_eq_three`, `hexWheel_H7_embeds_in_euclideanUnitDistGraph`

### 3. Full Euclidean Isometry Automorphism Theorem

- `isometry_aut_unitDistGraph` — every `Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)` induces a graph automorphism `euclideanUnitDistGraph ≃g euclideanUnitDistGraph`
- `coloring_pullback_isometry` — coloring pullback along an arbitrary planar isometry `Φ`
- `chromaticNumber_isometry_image` — exact `chromaticNumber` invariance of any finite planar unit-distance graph under an arbitrary `Φ : ℝ² ≃ᵢ ℝ²`

---

## Verbatim `#print axioms` Audit

All `31` exported theorems/lemmas/constructions were verified via `lake env lean --stdin` (`AXIOM_EXIT=0`). Every declaration depends **strictly** on `{propext, Classical.choice, Quot.sound}`:

```text
'ProtocolC.HadwigerNelsonClassicalBounds.dist_sq_hexCenter' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.exists_hexCenter_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.eisenstein_norm_ge_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.isbell_seven_coloring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.euclideanUnitDistGraph_chromatic_le_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.hadwiger_nelson_classical_bracket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.quadInt3ToReal_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.quadInt3ToReal_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.quadInt3ToReal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.biquad311ToReal_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.biquad311ToReal_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.biquad311ToReal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.dist_sq_quadInt3PointToEuclidean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.dist_sq_biquad311PointToEuclidean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.golombReal_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.golombReal_edges_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.golombFinset_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.golombGraph_not_colorable_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.golombGraph_colorable_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.golombGraph_chromaticNumber_eq_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.golomb_embeds_in_euclideanUnitDistGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.hexWheelReal_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.hexWheelReal_edges_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.hexWheelFinset_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.hexWheelGraph_not_colorable_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.hexWheelGraph_colorable_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.hexWheelGraph_chromaticNumber_eq_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.hexWheel_H7_embeds_in_euclideanUnitDistGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.isometry_aut_unitDistGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.coloring_pullback_isometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.HadwigerNelsonClassicalBounds.chromaticNumber_isometry_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
