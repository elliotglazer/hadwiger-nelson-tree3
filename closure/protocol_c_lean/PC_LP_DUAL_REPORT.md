# `PC-LP-DUAL` Report — `ProtocolC/LinearProgramDualityAndFarkas.lean`

## Overview

`ProtocolC/LinearProgramDualityAndFarkas.lean` ([LinearProgramDualityAndFarkas.lean](ProtocolC/LinearProgramDualityAndFarkas.lean)) is a standalone, **100% constructive pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — zero Mathlib, zero external imports)** formalization of exact integer matrix–vector adjointness, Linear Programming Weak Duality, Farkas infeasibility certificates, `L D Lᵀ` & Symmetric Diagonally Dominant (SDD) PSD certificates, PSD cone closure, and the abstract Fejér–Riesz autocorrelation sum-of-squares positivity theorem (`B4/B6/C1–C9/E11/R2`).

## Build & Verification Metrics

| Metric | Result |
| --- | --- |
| Source file | [ProtocolC/LinearProgramDualityAndFarkas.lean](ProtocolC/LinearProgramDualityAndFarkas.lean) (`794` lines) |
| Toolchain | Lean 4 `v4.30.0-rc2` (`Init` only; zero `import` statements) |
| Direct compile time | `2.95s` (`EXIT=0`, `0` errors, `0` warnings) |
| Exported theorems | `54` proved theorems (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`s) |
| Axiom footprint (`#print axioms`) | **100% constructive (`54/54`)**: every theorem `⊆ {propext, Quot.sound}` (**`0` `Classical.choice`**!) |

### Reproducible Build Command (Repo-Relative)

```bash
LEAN_PATH=.lake/build/lib/lean lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/LinearProgramDualityAndFarkas.olean ProtocolC/LinearProgramDualityAndFarkas.lean
```

```powershell
$env:LEAN_PATH = ".lake\build\lib\lean"
lean -j 1 -R . -o ".lake\build\lib\lean\ProtocolC\LinearProgramDualityAndFarkas.olean" "ProtocolC\LinearProgramDualityAndFarkas.lean"
```

## Formalized Sections & Exported Theorems (`54` Total)

### Helpers (`sumFinI`, Diagonal/Off-Diagonal Split, Squares, Abs & Sign — `17` Theorems)
- `sumFinI_zero`, `sumFinI_succ`, `sumFinI_congr`, `sumFinI_add`, `sumFinI_sub`, `sumFinI_const`, `sumFinI_mul_left`, `sumFinI_mul_right`, `sumFinI_nonneg`, `sumFinI_le_sumFinI`, `sumFinI_comm`, `sumFinI_eq_self_add_offDiag`, `sumFinI_ite_eq`
- `int_mul_self_nonneg`, `intAbs_nonneg`, `intSgn_sq`, `intAbs_mul_intSgn`

### Section 1: Exact Integer Matrix–Vector Algebra & Transpose Adjointness (`12` Theorems)
- `matTranspose_transpose`
- `dotI_comm`, `dotI_zero_left`, `dotI_zero_right`, `dotI_add_left`, `dotI_add_right`, `dotI_scale_left`, `dotI_scale_right`, `dotI_nonneg`, `dotI_mono_right`, `dotI_mono_left`
- `dot_matVec_eq_dot_transpose`: `dotI y (matVec A x) = dotI (matVec (matTranspose A) y) x`

### Section 2: LP Weak Duality, Margin Bounds & Farkas Infeasibility Certificates (`9` Theorems)
- `lp_weak_duality`: `x ≥ 0, A x ≤ b, y ≥ 0, c ≤ Aᵀ y → c · x ≤ b · y`
- `lp_equality_weak_duality`: `x ≥ 0, A x = b, c ≤ Aᵀ y → c · x ≤ b · y` (unconstrained sign on `y`)
- `lp_min_weak_duality`: `x ≥ 0, A x ≥ b, y ≥ 0, Aᵀ y ≤ c → b · y ≤ c · x`
- `dual_margin_cert_sound`, `dual_eq_margin_cert_sound`, `dual_upper_bound_cert_sound`
- `farkas_ineq_cert_sound`: `y ≥ 0, Aᵀ y ≥ 0, b · y < 0 → ¬ ∃ x ≥ 0, A x ≤ b`
- `farkas_eq_cert_sound`: `Aᵀ y ≥ 0, b · y < 0 → ¬ ∃ x ≥ 0, A x = b`
- `farkas_ge_cert_sound`: `y ≥ 0, Aᵀ y ≤ 0, 0 < b · y → ¬ ∃ x ≥ 0, A x ≥ b`

### Section 3: Exact `L D Lᵀ` & Symmetric Diagonally Dominant (SDD) PSD Certificates (`11` Theorems)
- `ldl_quadForm_identity`: `s * quadForm G c = ∑_r d_r * (L_r · c)²`
- `ldl_psd_cert_sound`: `0 < s → (∀ r, 0 ≤ d r) → (∀ i j, s * G i j = ∑_r d_r L_{r,i} L_{r,j}) → IsPSD G`
- `sdd_quadForm_identity`: `2 * quadForm G c = 2 * ∑_i (G_{i,i} - ∑_{j≠i} |G_{i,j}|) c_i² + ∑_i ∑_{j≠i} |G_{i,j}| (c_i + sgn(G_{i,j}) c_j)²`
- `sdd_psd_cert_sound`: symmetric diagonally dominant integer matrices are PSD
- `quadForm_add`, `quadForm_scale`, `psd_cone_closed_add`, `psd_cone_closed_scale`, `psd_cone_closed_add_scale`, `psd_cone_closed_sumFin`, `psd_diag_nonneg`

### Section 4: Abstract Fejér–Riesz Autocorrelation Sum-of-Squares Positivity (`5` Theorems)
- `fejer_riesz_autocorr_identity`: `(∑ c_j C_j)² + (∑ c_j S_j)² = D * quadForm Cdiff c`
- `fejer_riesz_autocorr_nonneg`: `0 < D → (∀ i j, C_i C_j + S_i S_j = D * Cdiff_{i,j}) → IsPSD Cdiff`
- `fejer_riesz_nat_indexed_identity`, `fejer_riesz_nat_indexed_nonneg` (`Nat → Int` sequences)
- `fejer_riesz_weighted_sum_nonneg` (nonnegative quadrature combinations)

## Verbatim `#print axioms` Audit (`54/54` Constructive — `0` `Classical.choice`)

```text
'ProtocolC.LinearProgramDualityAndFarkas.sumFinI_zero' does not depend on any axioms
'ProtocolC.LinearProgramDualityAndFarkas.sumFinI_succ' does not depend on any axioms
'ProtocolC.LinearProgramDualityAndFarkas.sumFinI_congr' does not depend on any axioms
'ProtocolC.LinearProgramDualityAndFarkas.sumFinI_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.sumFinI_sub' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.sumFinI_const' depends on axioms: [propext]
'ProtocolC.LinearProgramDualityAndFarkas.sumFinI_mul_left' depends on axioms: [propext]
'ProtocolC.LinearProgramDualityAndFarkas.sumFinI_mul_right' depends on axioms: [propext]
'ProtocolC.LinearProgramDualityAndFarkas.sumFinI_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.sumFinI_le_sumFinI' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.sumFinI_comm' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.sumFinI_eq_self_add_offDiag' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.sumFinI_ite_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.int_mul_self_nonneg' depends on axioms: [propext]
'ProtocolC.LinearProgramDualityAndFarkas.intAbs_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.intSgn_sq' does not depend on any axioms
'ProtocolC.LinearProgramDualityAndFarkas.intAbs_mul_intSgn' depends on axioms: [propext]
'ProtocolC.LinearProgramDualityAndFarkas.matTranspose_transpose' does not depend on any axioms
'ProtocolC.LinearProgramDualityAndFarkas.dotI_comm' depends on axioms: [propext]
'ProtocolC.LinearProgramDualityAndFarkas.dotI_zero_left' depends on axioms: [propext]
'ProtocolC.LinearProgramDualityAndFarkas.dotI_zero_right' depends on axioms: [propext]
'ProtocolC.LinearProgramDualityAndFarkas.dotI_add_left' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.dotI_add_right' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.dotI_scale_left' depends on axioms: [propext]
'ProtocolC.LinearProgramDualityAndFarkas.dotI_scale_right' depends on axioms: [propext]
'ProtocolC.LinearProgramDualityAndFarkas.dotI_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.dotI_mono_right' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.dotI_mono_left' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.dot_matVec_eq_dot_transpose' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.lp_weak_duality' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.lp_equality_weak_duality' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.lp_min_weak_duality' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.dual_margin_cert_sound' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.dual_eq_margin_cert_sound' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.dual_upper_bound_cert_sound' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.farkas_ineq_cert_sound' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.farkas_eq_cert_sound' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.farkas_ge_cert_sound' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.ldl_quadForm_identity' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.ldl_psd_cert_sound' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.sdd_quadForm_identity' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.sdd_psd_cert_sound' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.quadForm_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.quadForm_scale' depends on axioms: [propext]
'ProtocolC.LinearProgramDualityAndFarkas.psd_cone_closed_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.psd_cone_closed_scale' depends on axioms: [propext]
'ProtocolC.LinearProgramDualityAndFarkas.psd_cone_closed_add_scale' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.psd_cone_closed_sumFin' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.psd_diag_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.fejer_riesz_autocorr_identity' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.fejer_riesz_autocorr_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.fejer_riesz_nat_indexed_identity' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.fejer_riesz_nat_indexed_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.LinearProgramDualityAndFarkas.fejer_riesz_weighted_sum_nonneg' depends on axioms: [propext, Quot.sound]
```
