# Protocol C — `PC-MATHLIB-RATBRIDGE` Verification Report (`ProtocolC/RealToRatIntervalBridge.lean`)

## Build Summary

- **Target:** `lake build ProtocolC.RealToRatIntervalBridge` (single-threaded build from `protocol_c_lean`)
- **Result:** `✔ [2434/2434] Built ProtocolC.RealToRatIntervalBridge (19s)` — `Build completed successfully (2434 jobs).`
- **Total Wall Time:** `25.79s` (exit code `0`)
- **Module Size:** `528` lines, `36` audited exported theorems + `9` definitions
- **Errors / Warnings in `RealToRatIntervalBridge.lean`:** `0` errors, `0` warnings
- **Proof Hygiene:** `0` code `sorry`, `0` `admit`, `0` code `native_decide`, `0` custom `axiom`, `0` hardcoded paths or leaked workspace strings

---

## Exported Declarations (`namespace ProtocolC.RealToRatIntervalBridge`)

### 1. Exact Homomorphism `ratQToReal : RatQ → ℝ` & `RealInInterval`

- `ratQToReal`, `RealInInterval`
- `ratQToReal_qZero`, `ratQToReal_qOne`, `ratQToReal_ofNat`, `ratQToReal_ofInt`
- `ratQToReal_qEq_iff`, `ratQToReal_qLe_iff`, `ratQToReal_qLt_iff`
- `ratQToReal_qAdd`, `ratQToReal_qNeg`, `ratQToReal_qSub`, `ratQToReal_qMul`
- `ratQToReal_qMin`, `ratQToReal_qMax`, `ratQToReal_qAbs`

### 2. Full Real-Number Soundness of Pure-`Init` Interval Arithmetic & `Vec2I`

- `realInInterval_const`, `realInInterval_of_inInterval`, `realInInterval_add`, `realInInterval_neg`, `realInInterval_sub`, `realInInterval_mul`, `realInInterval_sq`, `realInInterval_pos_of_lo_pos`, `realInInterval_neg_of_hi_neg`
- `RealInVec2I`, `realInVec2I_det2I_sound`, `realInVec2I_dot2I_sound`, `realInVec2I_sqNorm2I_sound`, `det2I_certifies_real_nonzero`

### 3. Actual Real `Real.sqrt` Enclosures from Pure-`Init` Certificates

- `real_sqrt_inInterval_of_sq_bounds`, `real_sqrt_inInterval_of_isSqrtEnclosure`
- `real_sqrt2_in_sqrt2I`, `real_sqrt3_in_sqrt3I`, `real_sqrt5_in_sqrt5I`, `real_sqrt11_in_sqrt11I`, `real_sqrt15_in_sqrt15I` (all directly lifting the pure-`Init` `10⁻⁸`-width radical enclosures to Mathlib's `Real.sqrt`)

### 4. Actual Real `Real.sin` & `Real.cos` Taylor-Interval Enclosures

- `qHalf`, `qSixth`, `qTwentyFourth`, `iAbsMax`, `iSinCubic`, `iCosQuad`
- `real_sin_in_cubic_bracket` — pointwise `[x - |x|^3/6, x + |x|^3/6]` AND `RealInInterval (Real.sin x) (iSinCubic I)`
- `real_cos_in_quad_bracket` — pointwise `[1 - x^2/2, 1 - x^2/2 + x^4/24]` AND `RealInInterval (Real.cos x) (iCosQuad I)`

---

## Verbatim `#print axioms` Audit

All `36` exported theorems were verified via `lake env lean --stdin` (`AXIOM_EXIT=0`). Every declaration depends **strictly** on `{propext, Classical.choice, Quot.sound}`:

```text
'ProtocolC.RealToRatIntervalBridge.ratQToReal_qZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.ratQToReal_qOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.ratQToReal_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.ratQToReal_ofInt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.ratQToReal_qEq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.ratQToReal_qLe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.ratQToReal_qLt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.ratQToReal_qAdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.ratQToReal_qNeg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.ratQToReal_qSub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.ratQToReal_qMul' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.ratQToReal_qMin' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.ratQToReal_qMax' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.ratQToReal_qAbs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.realInInterval_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.realInInterval_of_inInterval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealToRatIntervalBridge.realInInterval_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.realInInterval_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.realInInterval_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.realInInterval_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.realInInterval_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.realInInterval_pos_of_lo_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealToRatIntervalBridge.realInInterval_neg_of_hi_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealToRatIntervalBridge.realInVec2I_det2I_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.realInVec2I_dot2I_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.realInVec2I_sqNorm2I_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealToRatIntervalBridge.det2I_certifies_real_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealToRatIntervalBridge.real_sqrt_inInterval_of_sq_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealToRatIntervalBridge.real_sqrt_inInterval_of_isSqrtEnclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealToRatIntervalBridge.real_sqrt2_in_sqrt2I' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.real_sqrt3_in_sqrt3I' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.real_sqrt5_in_sqrt5I' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.real_sqrt11_in_sqrt11I' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.real_sqrt15_in_sqrt15I' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.real_sin_in_cubic_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealToRatIntervalBridge.real_cos_in_quad_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
```
