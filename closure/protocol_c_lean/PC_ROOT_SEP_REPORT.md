# Protocol C Verification Report — `PC-ALGEBRAIC-SEP` (`ProtocolC/AlgebraicRootSeparationArith.lean`)

## 1. Executive Summary

- **Module:** `ProtocolC.AlgebraicRootSeparationArith` (`ProtocolC/AlgebraicRootSeparationArith.lean`)
- **Lean Toolchain:** Lean `v4.30.0-rc2` (`Init` + `ProtocolC.{AlgebraicUnitDistanceCertificate, AlgebraicPlaneAndPolynomialArith, RationalIntervalArithmetic}` ONLY — **ZERO Mathlib**)
- **Build Method:** Standalone `lean.exe -j 1 -R . -o .lake/build/lib/lean/ProtocolC/AlgebraicRootSeparationArith.olean ProtocolC/AlgebraicRootSeparationArith.lean` (`LEAN_PATH=.lake/build/lib/lean`, no `lake build`)
- **Compilation Result:** `EXIT=0` (`0` errors, `0` warnings)
- **Compile Time & Memory:** `5.87 s` (`6.40 s` direct), peak RSS `410.24 MB` (`< 450 MB` cap)
- **Theorem / Definition Inventory:** `42` public `theorem`s, `7` public `def`s (`1,141` lines, `57,922` bytes)
- **Trust Hygiene:** `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom` declarations, `0` `unsafe`, `0` Mathlib imports, `0` UTF-8 BOM, `0` hardcoded local paths or staging references
- **Axiom Footprints (`#print axioms`):** ALL `42 / 42` public theorems strictly `⊆ {propext, Classical.choice, Quot.sound}` (`0` published axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`)

## 2. File Integrity & Build Metrics

| Artifact | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `ProtocolC/AlgebraicRootSeparationArith.lean` | `1,141` | `57,922` | `785ca58d79ff86c0300a298dbdce20bcb6a3f00405caca86bfc7ddcda9a08204` |
| `.lake/build/lib/lean/ProtocolC/AlgebraicRootSeparationArith.olean` | — | `2,386,336` | `7b7c60a76302095178dff2a326a9d99e165183a308a22d31f31cf48e035d5c3d` |

## 3. Formalized Mathematical Content

### Section 1: Integer Polynomial Height, L1-Norm, Multiplication Bounds, & Rational Cauchy Root Bound (`20` theorems)
- `polyHeight` (`max_j |c_j|`) and `polyL1Norm` (`∑_j |c_j|`) with `polyHeight_le_l1Norm` and `polyL1Norm_le_len_mul_height` (`polyL1Norm P ≤ P.length * polyHeight P`).
- Exact addition, scaling, convolution-multiplication, append, and reversal laws:
  - `polyHeight_add_le`, `polyL1Norm_add_le`
  - `polyL1Norm_scale`, `polyHeight_scale`
  - `polyL1Norm_mul_le`: `polyL1Norm (polyMul P Q) ≤ polyL1Norm P * polyL1Norm Q`
  - `polyHeight_mul_le`: `polyHeight (polyMul P Q) ≤ polyL1Norm P * polyHeight Q`
  - `polyHeight_append`, `polyHeight_reverse`, `polyL1Norm_append`, `polyL1Norm_reverse`
- **Rational Cauchy Root Bound (`rational_cauchy_root_bound_lt`, `rational_cauchy_root_bound`):**
  if `evalRatNum P a b = 0` with `0 < b` and `lastCoeff P ≠ 0`, then `a.natAbs < b * (1 + polyHeight P)` (and `≤ b * (1 + polyHeight P)`).
- **Reciprocal Cauchy Nonzero Lower Bound (`evalRatNum_reverse`, `nonzero_root_reciprocal_cauchy_lower_bound`):**
  if `evalRatNum (c₀ :: cs) a b = 0` with `a ≠ 0` and `c₀ ≠ 0`, then `b < a.natAbs * (1 + polyHeight (c₀ :: cs))` (i.e., `|a / b| > 1 / (1 + H(P))`).

### Section 2: Exact Liouville Rational-Approximation & Zero-Forcing Lower Bound (`7` theorems)
- `evalRatNum_ne_zero_ge_one` & `evalRatQ_ne_zero_ge_inv_pow`: for ANY `P ∈ ℤ[x]` of degree `d = P.length - 1` and rational `a / b` (`0 < b`), `evalRatNum P a b ≠ 0 → 1 ≤ |evalRatNum P a b|` and `1 / b^d ≤ |P(a / b)|` in `RatQ`.
- `evalRatNum_scale` (`evalRatNum P (x*k) (y*k) = k^d * evalRatNum P x y`), `evalRatNum_abs_le`, and exact algebraic polynomial Lipschitz bound `evalRatNum_lipschitz`:
  `|evalRatNum P u B - evalRatNum P v B| ≤ d * polyL1Norm P * (R * B)^(d - 1) * |u - v|` whenever `|u|, |v| ≤ R * B` (`1 ≤ R`).
- **Liouville Separation (`liouville_separation_int`, `liouville_separation_ratQ`):**
  whenever `evalRatNum P a b ≠ 0` and `evalRatNum P nr dr = 0` on `[a/b, (a + 2)/b]` with `|a| ≤ R * b`, `2 ≤ b`, `0 < dr`, we have the exact `RatQ` lower bound `1 / (M * b^d) ≤ |nr / dr - a / b|` with `M = d * polyL1Norm P * (R + 1)^d`.

### Section 3: Exact `T = (4 * h)^(10 * m^4)` Zero-Forcing Gap Theorem (`7` theorems)
- `targetPrecisionT m h := (4 * h) ^ (10 * m ^ 4)` (`targetPrecisionT_pos`, `succ_le_two_pow`, `le_eight_pow_pred`, `m_pow_chain`).
- `targetIFormula_T_dominates_liouville`: for all `1 ≤ m` and `2 ≤ h`, proves simultaneously:
  1. `(m + 1) * h * (h + 2)^m < T`
  2. `128 * h * (m * h)^(4 * m^2) < T`
  3. `(2 * h)^(4 * m^2) < T`
  4. `1 + (4 * h)^(2 * m^2) < T`
  5. `m^2 * (m^2 + 1) * (4 * h)^(2 * m^2) * (4 * h)^(m^2) * (4 * h)^(2 * m^4) < T`
- `algebraic_norm_zero_forcing_gap`: any nonzero rational root `a / b` of `c₀ :: cs` (`c₀ ≠ 0`, height `≤ (4 * h)^(2 * m^2)`) satisfies `qLt ⟨1, T, _⟩ (qAbs ⟨a, b, hb⟩)`.
- `liouville_gap_exceeds_inv_T`: any Liouville separation for degree `≤ m^2`, height `≤ (4 * h)^(2 * m^2)`, and `2 ≤ b ≤ (4 * h)^(2 * m^2)` strictly exceeds `1 / T` in `RatQ`.

### Section 4: Concrete Kernel Irrationality & Sharp Pell Convergent Examples (`8` theorems)
- `sqfree_mod_irrational`: constructive strong-descent proof that `a² - p * b² ≠ 0` for all `a : Int`, `0 < b` whenever `r² ≡ 0 (mod p) → r ≡ 0 (mod p)`.
- `sqrt3_rational_separation`, `sqrt11_rational_separation`, `sqrt33_rational_separation`: constructive proof of `|a² - p * b²| ≥ 1` and `|(a/b)² - p| ≥ 1 / b²` in `RatQ` for `p ∈ {3, 11, 33}` (`polySqrt3`, `polySqrt11`, `polySqrt33`).
- `pell_convergents_sharp_liouville_examples` (`rfl`, `0` axioms): verifies sharp attainment `|a² - p * b²| = 1` on Pell convergents `7/4, 26/15, 97/56` (`√3`), `10/3, 199/60` (`√11`), and `23/4` (`√33`), plus exact heights and L1 norms.

## 4. Verbatim `#print axioms` Audit (`42 / 42` Public Theorems)

```text
'ProtocolC.AlgebraicRootSeparationArith.polyHeight_nil' does not depend on any axioms
'ProtocolC.AlgebraicRootSeparationArith.polyHeight_cons' does not depend on any axioms
'ProtocolC.AlgebraicRootSeparationArith.polyHeight_le_l1Norm' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.polyL1Norm_le_len_mul_height' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.polyHeight_add_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.polyL1Norm_add_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.polyL1Norm_scale' depends on axioms: [propext]
'ProtocolC.AlgebraicRootSeparationArith.polyHeight_scale' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.polyL1Norm_mul_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.polyHeight_mul_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.polyHeight_append' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.polyHeight_reverse' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.polyL1Norm_append' depends on axioms: [propext]
'ProtocolC.AlgebraicRootSeparationArith.polyL1Norm_reverse' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.rational_cauchy_root_bound_lt' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.rational_cauchy_root_bound' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.evalRatNum_append_singleton' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.evalRatNum_reverse' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.lastCoeff_reverse_cons' depends on axioms: [propext]
'ProtocolC.AlgebraicRootSeparationArith.nonzero_root_reciprocal_cauchy_lower_bound' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.evalRatNum_ne_zero_ge_one' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.evalRatQ_ne_zero_ge_inv_pow' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.evalRatNum_scale' depends on axioms: [propext]
'ProtocolC.AlgebraicRootSeparationArith.evalRatNum_abs_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.evalRatNum_lipschitz' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.liouville_separation_int' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.liouville_separation_ratQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.targetPrecisionT_pos' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.succ_le_two_pow' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.le_eight_pow_pred' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.m_pow_chain' depends on axioms: [propext]
'ProtocolC.AlgebraicRootSeparationArith.targetIFormula_T_dominates_liouville' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.algebraic_norm_zero_forcing_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.liouville_gap_exceeds_inv_T' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.sqfree_mod_irrational' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.evalRatNum_polySqrt3' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.evalRatNum_polySqrt11' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.evalRatNum_polySqrt33' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.sqrt3_rational_separation' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.sqrt11_rational_separation' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.sqrt33_rational_separation' depends on axioms: [propext, Quot.sound]
'ProtocolC.AlgebraicRootSeparationArith.pell_convergents_sharp_liouville_examples' does not depend on any axioms
```
