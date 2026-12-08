# Protocol C — `PC-MATHLIB-TRIG` Verification Report (`ProtocolC/RealTrigAndArcsineBoundsSTD.lean`)

## Build Summary

- **Target:** `lake build ProtocolC.RealTrigAndArcsineBoundsSTD` (single-threaded build from `protocol_c_lean`)
- **Result:** `✔ [2432/2432] Built ProtocolC.RealTrigAndArcsineBoundsSTD (19s)` — `Build completed successfully (2432 jobs).`
- **Total Wall Time:** `25.46s` (exit code `0`)
- **Module Size:** `467` lines, `17` exported theorems + `1` definition (`det2`)
- **Errors / Warnings in `RealTrigAndArcsineBoundsSTD.lean`:** `0` errors, `0` warnings
- **Proof Hygiene:** `0` code `sorry`, `0` `admit`, `0` code `native_decide`, `0` custom `axiom`, `0` hardcoded paths or leaked workspace strings

---

## Exported Declarations (`namespace ProtocolC.RealTrigAndArcsineBoundsSTD`)

### 1. Quantitative `sin`/`cos` Taylor Remainder Bounds (`B5` / `C1` / `E8`)

- `abs_sin_le_abs` — `|Real.sin x| ≤ |x|`
- `one_sub_sq_div_two_le_cos` — `1 - x ^ 2 / 2 ≤ Real.cos x`
- `cos_le_one_sub_sq_div_two_add_fourth` — `Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24`
- `abs_sin_sub_self_le_cube_div_six` — `|Real.sin x - x| ≤ |x| ^ 3 / 6`
- `abs_cos_sub_quad_le_fourth_div_24` — `|Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24`

### 2. Bilateral `Real.arcsin` Lipschitz & Secant-Velocity Bounds via MVT (`E8` Phase 13)

- `arcsin_secant_velocity_bounds` — for `0 ≤ r < 1` and distinct `x, y ∈ Set.Icc (-r) r`, `1 ≤ (Real.arcsin y - Real.arcsin x) / (y - x) ∧ (Real.arcsin y - Real.arcsin x) / (y - x) ≤ 1 / Real.sqrt (1 - r ^ 2)`
- `arcsin_lower_lip` — for `0 ≤ r < 1` and `x, y ∈ Set.Icc (-r) r`, `|x - y| ≤ |Real.arcsin x - Real.arcsin y|`
- `arcsin_lower_lip_unit` — unconditional on `Set.Icc (-1) 1`: `|x - y| ≤ |Real.arcsin x - Real.arcsin y|`
- `arcsin_upper_lip` — for `0 ≤ r < 1` and `x, y ∈ Set.Icc (-r) r`, `|Real.arcsin x - Real.arcsin y| ≤ (1 / Real.sqrt (1 - r ^ 2)) * |x - y|`

### 3. Exact `60°` Rotation Determinant & Unit-Circle Secant Geometry (`E8` / `E11`)

- `det2` — oriented 2D determinant `u 0 * v 1 - u 1 * v 0` on `EuclideanSpace ℝ (Fin 2)`
- `det2_unitCirclePt` — `det2 (unitCirclePt θ) (unitCirclePt φ) = Real.sin (φ - θ)`
- `det2_unitCirclePt_pi_div_three` — `det2 (unitCirclePt θ) (unitCirclePt (θ + Real.pi / 3)) = Real.sqrt 3 / 2`
- `det2_unitCirclePt_pi_div_three_pos` — `0 < det2 (unitCirclePt θ) (unitCirclePt (θ + Real.pi / 3))`
- `dot2_unitCirclePt` — `⟪unitCirclePt θ, unitCirclePt φ⟫_ℝ = Real.cos (φ - θ)`
- `dot2_unitCirclePt_pi_div_three` — `⟪unitCirclePt θ, unitCirclePt (θ + Real.pi / 3)⟫_ℝ = 1 / 2`

### 4. Uniform Fejér Kernel `O(1 / (N θ²))` Tail Decay (`STD-16` / `C1–C9`)

- `jordan_abs_sin_ge` — for `|t| ≤ Real.pi / 2`, `(2 / Real.pi) * |t| ≤ |Real.sin t|`
- `fejer_kernel_tail_bound` — for `0 < |θ| ∧ |θ| ≤ Real.pi`, `fejerKernel N θ ≤ Real.pi ^ 2 / (((N : ℝ) + 1) * θ ^ 2)`
- `fejer_kernel_tail_small` — for `0 < δ`, `0 < ε`, and `Real.pi ^ 2 / (ε * δ ^ 2) ≤ (N : ℝ) + 1`, uniformly `∀ θ, δ ≤ |θ| → |θ| ≤ Real.pi → fejerKernel N θ ≤ ε`

---

## Verbatim `#print axioms` Audit

All `17` exported theorems were verified via `lake env lean --stdin` (`AXIOM_EXIT=0`). Every declaration depends **strictly** on `{propext, Classical.choice, Quot.sound}`:

```text
'ProtocolC.RealTrigAndArcsineBoundsSTD.abs_sin_le_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.one_sub_sq_div_two_le_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.cos_le_one_sub_sq_div_two_add_fourth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.abs_sin_sub_self_le_cube_div_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.abs_cos_sub_quad_le_fourth_div_24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.arcsin_secant_velocity_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.arcsin_lower_lip' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.arcsin_lower_lip_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.arcsin_upper_lip' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.det2_unitCirclePt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.det2_unitCirclePt_pi_div_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.det2_unitCirclePt_pi_div_three_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.dot2_unitCirclePt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.dot2_unitCirclePt_pi_div_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.jordan_abs_sin_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.fejer_kernel_tail_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealTrigAndArcsineBoundsSTD.fejer_kernel_tail_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
