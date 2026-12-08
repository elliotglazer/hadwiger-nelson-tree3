# Protocol C — `PC-MATHLIB-2D` Verification Report (`ProtocolC/PlaneMetricAnd2DFourierSTD.lean`)

## Build Summary

- **Target:** `lake build ProtocolC.PlaneMetricAnd2DFourierSTD` (single-threaded build from `protocol_c_lean`)
- **Result:** `✔ [2864/2864] Built ProtocolC.PlaneMetricAnd2DFourierSTD (38s)` — `Build completed successfully (2864 jobs).`
- **Total Wall Time:** `44.48s` (exit code `0`)
- **Module Size:** `718` lines, `19` core exported theorems + `2` exported helper lemmas + `10` definitions
- **Errors / Warnings in `PlaneMetricAnd2DFourierSTD.lean`:** `0` errors, `0` warnings
- **Proof Hygiene:** `0` code `sorry`, `0` `admit`, `0` code `native_decide`, `0` custom `axiom`, `0` hardcoded paths or leaked workspace strings

---

## Exported Declarations (`namespace ProtocolC.PlaneMetricAnd2DFourierSTD`)

### 1. 2D Discrete Torus Fourier Analysis on `Fin M × Fin M` (`D4` / `B4` / `C1–C9`)

- `char2D`, `dft2D` — 2D torus character `exp (2 π i (x₁ k₁ + x₂ k₂) / M)` and 2D discrete Fourier transform `dft2D M f k = ∑ x, f x * exp (-2 π i (x₁ k₁ + x₂ k₂) / M)`
- `char2D_eq_rootOfUnity`, `exp_neg_2D_eq_rootOfUnity` — factorization into `FourierAndPlaneGeometrySTD.rootOfUnity`
- `dft2D_orthogonality` — `∑ x : Fin M × Fin M, char2D M x k = if k = (0, 0) then (M : ℂ) ^ 2 else 0`
- `dft2D_orthogonality_sub` — difference-character orthogonality `∑ k, ω_M((x₁ - y₁) k₁) ω_M((x₂ - y₂) k₂) = if x = y then M^2 else 0`
- `dft2D_inversion` — `∑ k : Fin M × Fin M, dft2D M f k * char2D M x k = (M : ℂ) ^ 2 * f x`
- `dft2D_parseval` — `∑ k : Fin M × Fin M, ‖dft2D M f k‖ ^ 2 = (M : ℝ) ^ 2 * ∑ x : Fin M × Fin M, ‖f x‖ ^ 2`
- `dft2D_zero_mode` — `dft2D M f (0, 0) = ∑ x, f x`
- `dft2D_max_mode_lower_bound` — `0 ≤ c → c ≤ ∑ x, ‖f x‖ ^ 2 → ∃ k, Real.sqrt c ≤ ‖dft2D M f k‖`
- `dft2D_max_nonzero_mode_lower_bound` — mean-zero (`∑ x, f x = 0`) and `0 < c ≤ ∑ x, ‖f x‖ ^ 2` implies `∃ k ≠ (0, 0), Real.sqrt c ≤ ‖dft2D M f k‖`

### 2. Exact Two-Unit-Circle Intersection Geometry in `ℝ²` (`E8` / `E11`)

- `midPt`, `unitAxis`, `perpVec`, `circleAlt`, `circleInterPlus`, `circleInterMinus` — exact midpoint `m = (1/2) • (p + q)`, unit axis `u = (1 / dist p q) • (q - p)`, perpendicular unit vector `u⊥ = (-u₁, u₀)`, altitude `h = √(1 - (d/2)²)`, and intersection points `m ± h • u⊥`
- `two_unit_circles_intersection_witnesses` — for `0 < dist p q < 2`, both `circleInterPlus p q` and `circleInterMinus p q` satisfy `dist · p = 1 ∧ dist · q = 1`, and `circleInterPlus p q ≠ circleInterMinus p q`
- `two_unit_circles_at_most_two_intersections` — for `0 < dist p q < 2`, any `r : EuclideanSpace ℝ (Fin 2)` with `dist r p = 1 ∧ dist r q = 1` equals either `circleInterPlus p q` or `circleInterMinus p q`
- `two_unit_circles_inter_card_le_two` — any `Finset` of common unit-distance neighbors of `p, q` (`0 < dist p q < 2`) has cardinality `≤ 2`
- `two_unit_circles_tangent_unique` — for `dist p q = 2`, the unique common unit-distance point is `midPt p q`
- `two_unit_circles_disjoint_of_dist_gt_two` — for `2 < dist p q`, `¬ ∃ r, dist r p = 1 ∧ dist r q = 1`

### 3. Unit-Distance Graph Perturbation & Minimum Non-Unit Separation (`A1` Metric Core)

- `nonUnitPairs`, `minNonUnitGap` — finset of non-unit pairs `dist (V i) (V j) ≠ 1` and exact minimum gap `δ = min_{dist (V i) (V j) ≠ 1} |dist (V i) (V j) - 1|`
- `nonUnitPairs_nonempty_of_pos` — `0 < n → (nonUnitPairs V).Nonempty`
- `minNonUnitGap_pos` — `0 < minNonUnitGap V hne`
- `minNonUnitGap_le` — `dist (V i) (V j) ≠ 1 → minNonUnitGap V hne ≤ |dist (V i) (V j) - 1|`
- `dist_perturbation_bound` — `|dist p' q' - dist p q| ≤ dist p' p + dist q' q` (general `PseudoMetricSpace`)
- `unit_distance_perturbation_preserves_nonedges_of_gap` — explicit `δ`-gap non-edge preservation under `< δ / 2` vertex perturbations
- `unit_distance_perturbation_preserves_nonedges` — if `∀ i, dist (V' i) (V i) < minNonUnitGap V hne / 2`, every non-edge of `V` remains a non-edge of `V'`
- `unit_distance_perturbation_preserves_distinct` — perturbations `< δ / 2` preserve injectivity when distinct vertices are separated by at least `δ`

---

## Verbatim `#print axioms` Audit

All `21` exported theorems and lemmas were verified via `lake env lean --stdin` (`AXIOM_EXIT=0`). Every declaration depends **strictly** on `{propext, Classical.choice, Quot.sound}`:

```text
'ProtocolC.PlaneMetricAnd2DFourierSTD.char2D_eq_rootOfUnity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.exp_neg_2D_eq_rootOfUnity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.dft2D_orthogonality' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.dft2D_orthogonality_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.dft2D_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.dft2D_parseval' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.dft2D_zero_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.dft2D_max_mode_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.dft2D_max_nonzero_mode_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.two_unit_circles_intersection_witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.two_unit_circles_at_most_two_intersections' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.two_unit_circles_inter_card_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.two_unit_circles_tangent_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.two_unit_circles_disjoint_of_dist_gt_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.nonUnitPairs_nonempty_of_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.minNonUnitGap_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.minNonUnitGap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.dist_perturbation_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.unit_distance_perturbation_preserves_nonedges_of_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.unit_distance_perturbation_preserves_nonedges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.PlaneMetricAnd2DFourierSTD.unit_distance_perturbation_preserves_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
