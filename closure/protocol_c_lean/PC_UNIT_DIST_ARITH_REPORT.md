# Protocol C Verification Report — `PC-UNIT-DIST-ARITH` (`ProtocolC/AlgebraicUnitDistanceCertificate.lean`)

## 1. Executive Summary

- **Module:** `ProtocolC.AlgebraicUnitDistanceCertificate` (`ProtocolC/AlgebraicUnitDistanceCertificate.lean`)
- **Lean Toolchain:** Lean `v4.30.0-rc2` (`Init` + `ProtocolC.{TargetIFormulaWitnessDecode, AlgebraicPlaneAndPolynomialArith, RationalIntervalArithmetic}` ONLY — **ZERO Mathlib**)
- **Build Method:** Standalone `lean.exe -j 1 -R . -o .lake/build/lib/lean/ProtocolC/AlgebraicUnitDistanceCertificate.olean ProtocolC/AlgebraicUnitDistanceCertificate.lean` (`LEAN_PATH=.lake/build/lib/lean`, no `lake build`)
- **Compilation Result:** `EXIT=0` (`0` errors, `0` warnings)
- **Compile Time & Memory:** `11.35 s`, peak RSS `442.30 MB` (`< 450 MB` cap)
- **Theorem / Definition Inventory:** `50` public `theorem`s, `14` public `def`s (`1,400` lines, `73,296` bytes)
- **Trust Hygiene:** `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom` declarations, `0` `unsafe`, `0` Mathlib imports, `0` UTF-8 BOM, `0` hardcoded local paths or staging references
- **Axiom Footprints (`#print axioms`):** ALL `50 / 50` public theorems strictly `⊆ {propext, Classical.choice, Quot.sound}` (`0` published axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`)

## 2. File Integrity & Build Metrics

| Artifact | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `ProtocolC/AlgebraicUnitDistanceCertificate.lean` | `1,400` | `73,296` | `eb3da164632a3a75d98e05a0983a565b5d1d690a3c364246a14f613372047a32` |
| `.lake/build/lib/lean/ProtocolC/AlgebraicUnitDistanceCertificate.olean` | — | `3,123,576` | `36f822f56eb23e8392f0f39e45f0f4fc9c86337d302a94ecead53d7154a73bf7` |

## 3. Formalized Mathematical Content

### Section 1: Exact `edgeNearbyRel` Rational Perturbation Soundness (`14` theorems)
- `intAbs` (`intAbs_nonneg`, `intAbs_le_iff`, `intAbs_lt_iff`, `intAbs_add_le`, `intAbs_sub_le`, `intAbs_mul`, `intAbs_of_nonneg`): constructive integer absolute-value calculus.
- `edgeNearbyRel_iff_int_abs`: exact integer equivalence
  `TargetCalculus.edgeNearbyRel h q x X y Y ↔ |((x : Int) - X)² + ((y : Int) - Y)² - q²| < 32 * h * q`.
- `sqDiff_perturbation_1d` & `edgeNearbyRel_rational_perturbation_int`: cleared-denominator perturbation bound proving that for `2 ≤ h`, `1 ≤ q`, `0 < D`, `x, X, y, Y ≤ h * q`, and coordinate approximations within `2 / q` (`|nx * q - x * D| ≤ 2 * D`, etc.),
  `q * |((nx - nX)² + (ny - nY)²) - D²| < 64 * h * D²` (i.e., `|(x_r - X_r)² + (y_r - Y_r)² - 1| < 64 * h / q`).
- `edgeNearbyRel_lt_inv_two_T_int`: under the `TargetIFormula` / `I_sat_arith` modulus bound `128 * (h * T) < q`, sharpens to `2 * T * |((nx - nX)² + (ny - nY)²) - D²| < D²` (error `< 1 / (2T) < 1 / T`).
- `qAbs_sub_grid_le_two_over_q`, `edgeNearbyRel_ratQ_perturbation_lt_64h_over_q`, & `edgeNearbyRel_ratQ_perturbation_lt_inv_T`: constructive lift to arbitrary `RationalIntervalArithmetic.RatQ` coordinates (allowing four distinct denominators), certifying exact `qLt (qAbs (qSub (qSqDist (xr, yr) (Xr, Yr)) qOne)) ⟨64 * h, q, hq⟩` and `< 1 / T` under `128 * (h * T) < q`.

### Section 2: `Biquad311` Ring Axioms & Exact Moser Spindle Certificate (`14` theorems)
- Full commutative ring laws on `Biquad311` (`ℤ[√3, √11]`): `b311_add_comm`, `b311_add_assoc`, `b311_sub_self`, `b311_mul_comm`, `b311_left_distrib`, `b311_right_distrib`, `b311_mul_sub_left`, `b311_mul_sub_right`, `b311_mul_assoc` (factored cleanly via the quadratic tower `ℤ[√3][√11]`), `b311_sq_sub_comm`, and `b311_sqDist_symm`.
- `moserVertex_pairwise_distinct`, `moserSpindleGraph_exact_unit_distance`, and `moserSpindle_exact_certificate`: certifies all `7` Moser spindle vertices in `(1/12)ℤ[√3, √11]²` are pairwise distinct, all `11 / 11` edges have exact algebraic squared distance `⟨144, 0, 0, 0⟩`, every `moserSpindleGraph.adj` edge matches exact unit distance, and `¬ KColorable 3 moserSpindleGraph ∧ KColorable 4 moserSpindleGraph` (`χ(Moser) = 4`).

### Section 3: Exact Equilateral Diamond (`4v, 5e`) & Golomb Graph (`10v, 18e`) in `(1/12)ℤ[√3, √11]²` (`6` theorems)
- `diamond_exact_certificate`: exact 4-vertex, 5-edge equilateral diamond (`K₄ - e`) with all 4 vertices distinct, all `5 / 5` edges at exact squared distance `⟨144, 0, 0, 0⟩`, constructive tip-color forcing (`f 0 = f 3` in every 3-coloring), and explicit 3-coloring witness (`KColorable 3 diamondGraph`).
- `golombVertex`, `golombEdges` (`18` exact unit edges), `golombGraph`, `golomb_vertex_pairwise_distinct`, `golomb_all_18_unit_distances`, `golombGraph_exact_unit_distance`, `golomb_chromatic_four`, and `golomb_exact_certificate`: exact algebraic realization of the 10-vertex, 18-edge Golomb graph in `(1/12)ℤ[√3, √11]²` with all 10 vertices pairwise distinct, all `18 / 18` edges at exact squared distance `⟨144, 0, 0, 0⟩`, constructive proof of `¬ KColorable 3 golombGraph`, and explicit proper 4-coloring witness `[0, 1, 2, 1, 2, 1, 2, 0, 2, 3]` (`χ(Golomb) = 4`).

### Section 4: Exact `SO(2, ℚ)` Rational Rotation Action on `Biquad311 × Biquad311` (`16` theorems)
- `scaleInt` laws (`scaleInt_add`, `scaleInt_sub`, `scaleInt_add_scalar`, `scaleInt_sub_scalar`, `scaleInt_comp`, `scaleInt_mul_scaleInt`, `scaleInt_injective`).
- `applyRatRotBiquad` group-action theorems:
  - `applyRatRotBiquad_comp`: `applyRatRotBiquad r1 (applyRatRotBiquad r2 p) = applyRatRotBiquad (rotComp r1 r2) p`.
  - `applyRatRotBiquad_inv`: `applyRatRotBiquad ⟨r.m, -r.n⟩ (applyRatRotBiquad r p) = (scaleInt (rotDen r)² p.1, scaleInt (rotDen r)² p.2)`.
  - `applyRatRotBiquad_preserves_sqDist`: `Biquad311.sqDist (rot p) (rot q) = scaleInt (rotDen r * rotDen r) (Biquad311.sqDist p q)`.
  - `applyRatRotBiquad_injective`: preserves pairwise distinctness for every `rotDen r ≠ 0`.
- Concrete Pythagorean instantiations (`rot345 := ⟨2, 1⟩`, `rot51213 := ⟨3, 2⟩`):
  - `rot345_params`, `rot51213_params`
  - `rotated_moser_345_exact`: `7` distinct vertices, `11 / 11` edges at exact `sqDist = ⟨3600, 0, 0, 0⟩ = 60²`.
  - `rotated_moser_51213_exact`: `7` distinct vertices, `11 / 11` edges at exact `sqDist = ⟨24336, 0, 0, 0⟩ = 156²`.
  - `rotated_golomb_345_exact`: `10` distinct vertices, `18 / 18` edges at exact `sqDist = ⟨3600, 0, 0, 0⟩ = 60²`.

## 4. Verbatim `#print axioms` Audit (`50 / 50` Public Theorems)

```text
'ProtocolC.AlgebraicUnitDistanceCertificate.intAbs_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.intAbs_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.intAbs_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.intAbs_add_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.intAbs_sub_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.intAbs_mul' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.intAbs_of_nonneg' depends on axioms: [propext]
'ProtocolC.AlgebraicUnitDistanceCertificate.edgeNearbyRel_iff_int_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.sqDiff_perturbation_1d' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.edgeNearbyRel_rational_perturbation_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.edgeNearbyRel_lt_inv_two_T_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.qAbs_sub_grid_le_two_over_q' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.edgeNearbyRel_ratQ_perturbation_lt_64h_over_q' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.edgeNearbyRel_ratQ_perturbation_lt_inv_T' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.b311_add_comm' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.b311_add_assoc' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.b311_sub_self' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.b311_mul_comm' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.b311_left_distrib' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.b311_right_distrib' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.b311_mul_sub_left' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.b311_mul_sub_right' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.b311_mul_assoc' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.b311_sq_sub_comm' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.b311_sqDist_symm' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.moserVertex_pairwise_distinct' depends on axioms: [propext]
'ProtocolC.AlgebraicUnitDistanceCertificate.moserSpindleGraph_exact_unit_distance' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.moserSpindle_exact_certificate' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.diamond_exact_certificate' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.golomb_vertex_pairwise_distinct' depends on axioms: [propext]
'ProtocolC.AlgebraicUnitDistanceCertificate.golomb_all_18_unit_distances' depends on axioms: [propext]
'ProtocolC.AlgebraicUnitDistanceCertificate.golombGraph_exact_unit_distance' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.golomb_chromatic_four' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.golomb_exact_certificate' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.scaleInt_add' depends on axioms: [propext]
'ProtocolC.AlgebraicUnitDistanceCertificate.scaleInt_sub' depends on axioms: [propext]
'ProtocolC.AlgebraicUnitDistanceCertificate.scaleInt_add_scalar' depends on axioms: [propext]
'ProtocolC.AlgebraicUnitDistanceCertificate.scaleInt_sub_scalar' depends on axioms: [propext]
'ProtocolC.AlgebraicUnitDistanceCertificate.scaleInt_comp' depends on axioms: [propext]
'ProtocolC.AlgebraicUnitDistanceCertificate.scaleInt_mul_scaleInt' depends on axioms: [propext]
'ProtocolC.AlgebraicUnitDistanceCertificate.scaleInt_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.applyRatRotBiquad_comp' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.applyRatRotBiquad_inv' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.applyRatRotBiquad_preserves_sqDist' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.applyRatRotBiquad_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.rot345_params' does not depend on any axioms
'ProtocolC.AlgebraicUnitDistanceCertificate.rot51213_params' does not depend on any axioms
'ProtocolC.AlgebraicUnitDistanceCertificate.rotated_moser_345_exact' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.rotated_moser_51213_exact' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicUnitDistanceCertificate.rotated_golomb_345_exact' depends on axioms: [propext, Quot.sound]
```
