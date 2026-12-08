# Protocol C — `PC-MATHLIB-BESSEL` Verification Report (`ProtocolC/BesselInequalityAndGridRecoverySTD.lean`)

## Build Summary

- **Target:** `lake build ProtocolC.BesselInequalityAndGridRecoverySTD` (single-threaded build from `protocol_c_lean`)
- **Result:** `✔ [2868/2868] Built ProtocolC.BesselInequalityAndGridRecoverySTD (27s)` — `Build completed successfully (2868 jobs).`
- **Total Wall Time:** `34.67s` (exit code `0`)
- **Module Size:** `690` lines, `13` audited exported theorems + `6` definitions (`gridPt2D`, `gridAvg2D`, `fourierA0`, `fourierCos`, `fourierSin`, `fourierPartialSum`)
- **Errors / Warnings in `BesselInequalityAndGridRecoverySTD.lean`:** `0` errors, `0` warnings
- **Proof Hygiene:** `0` code `sorry`, `0` `admit`, `0` code `native_decide`, `0` custom `axiom`, `0` hardcoded paths or leaked workspace strings

---

## Exported Declarations (`namespace ProtocolC.BesselInequalityAndGridRecoverySTD`)

### 1. 2D Square-Grid Averaging & Ordinary-Coefficient Recovery (`D4`)

- `gridPt2D`, `gridAvg2D` — `M × M` square grid anchored at `p ∈ ℝ²` of side `h` and uniform grid average
- `gridAvg2D_const`, `gridAvg2D_add`, `gridAvg2D_smul`
- `dist_gridPt2D_le` — `0 ≤ h → dist (gridPt2D M h p i j) p ≤ Real.sqrt 2 * h`
- `gridAvg2D_lipschitz_anchor_approx` — `|gridAvg2D M h p g - g p| ≤ L * Real.sqrt 2 * h`
- `abs_gridAvg2D_le_sqrt_mean_sq` — `|gridAvg2D M h p g| ≤ Real.sqrt (gridAvg2D M h p (fun x => (g x) ^ 2))`
- `ordinary_recovery_from_small_wild_mean_sq` — `|gridAvg2D M h p (fun x => g_ord x + g_wild x) - g_ord p| ≤ L * Real.sqrt 2 * h + ε` whenever `g_ord` is `L`-Lipschitz and `gridAvg2D M h p (g_wild^2) ≤ ε^2`

### 2. Continuous `L²[-π, π]` Trigonometric Orthogonality & Bessel's Inequality (`STD-10` / `STD-11`)

- `intervalIntegral_sin_nat_mul` — `∫ θ in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * θ) = 0`
- `intervalIntegral_cos_mul_sin` — `∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) = 0`
- `intervalIntegral_cos_mul_cos` — `∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) = if m = n then (if m = 0 then 2 * Real.pi else Real.pi) else 0`
- `intervalIntegral_sin_mul_sin` — for `m ≥ 1, n ≥ 1`, `∫ θ in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) = if m = n then Real.pi else 0`
- `fourierA0`, `fourierCos`, `fourierSin`, `fourierPartialSum`
- `l2_orthogonality_identity` — exact `L²[-π, π]` projection orthogonality identity for any continuous `f : ℝ → ℝ`
- `bessel_inequality_continuous` — `fourierA0 f ^ 2 + (1 / 2) * ∑ k ∈ Finset.Icc 1 N, (fourierCos f k ^ 2 + fourierSin f k ^ 2) ≤ (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ ^ 2`

---

## Verbatim `#print axioms` Audit

All `13` exported theorems were verified via `lake env lean --stdin` (`AXIOM_EXIT=0`). Every declaration depends **strictly** on `{propext, Classical.choice, Quot.sound}`:

```text
'ProtocolC.BesselInequalityAndGridRecoverySTD.gridAvg2D_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BesselInequalityAndGridRecoverySTD.gridAvg2D_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.BesselInequalityAndGridRecoverySTD.gridAvg2D_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.BesselInequalityAndGridRecoverySTD.dist_gridPt2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BesselInequalityAndGridRecoverySTD.gridAvg2D_lipschitz_anchor_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BesselInequalityAndGridRecoverySTD.abs_gridAvg2D_le_sqrt_mean_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BesselInequalityAndGridRecoverySTD.ordinary_recovery_from_small_wild_mean_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BesselInequalityAndGridRecoverySTD.intervalIntegral_sin_nat_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BesselInequalityAndGridRecoverySTD.intervalIntegral_cos_mul_sin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BesselInequalityAndGridRecoverySTD.intervalIntegral_cos_mul_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BesselInequalityAndGridRecoverySTD.intervalIntegral_sin_mul_sin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BesselInequalityAndGridRecoverySTD.l2_orthogonality_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BesselInequalityAndGridRecoverySTD.bessel_inequality_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
