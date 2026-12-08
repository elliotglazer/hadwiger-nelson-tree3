# Protocol C — `PC-MATHLIB-RADIAL` Verification Report (`ProtocolC/RealRadialVariationAndContinuitySTD.lean`)

## Build Summary

- **Target:** `lake build ProtocolC.RealRadialVariationAndContinuitySTD` (single-threaded build from `protocol_c_lean`)
- **Result:** `✔ [2868/2868] Built ProtocolC.RealRadialVariationAndContinuitySTD (17s)` — `Build completed successfully (2868 jobs).`
- **Total Wall Time:** `24.10s` (exit code `0`)
- **Module Size:** `346` lines, `17` audited exported theorems + `1` definition (`finiteCosSum`)
- **Errors / Warnings in `RealRadialVariationAndContinuitySTD.lean`:** `0` errors, `0` warnings
- **Proof Hygiene:** `0` code `sorry`, `0` `admit`, `0` code `native_decide`, `0` custom `axiom`, `0` hardcoded paths or leaked workspace strings

---

## Exported Declarations (`namespace ProtocolC.RealRadialVariationAndContinuitySTD`)

### 1. Right-Limit Oscillation Impossibility & Universal Continuous-Fit Error Floor (`D4`)

- `no_right_limit_of_persistent_oscillation` — `¬ ∃ L : ℝ, Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds L)` under persistent amplitude-`δ` oscillation on every `(0, ε)`
- `fit_error_near_zero_of_right_limit` — for any `g` with a finite right limit at `0`, every `ε > 0`, and every `η > 0`, `∃ x ∈ Set.Ioo 0 ε, δ / 2 - η < |f x - g x|`
- `sup_error_ge_half_jump_of_right_limit` — any uniform bound `∀ x ∈ Set.Ioo 0 ε, |f x - g x| ≤ E` forces `δ / 2 ≤ E`
- `sup_error_ge_six_div_two_pow_of_right_limit` — specialization to `δ = 12 / 2^T` yielding `6 / 2^T ≤ E`
- `continuous_at_zero_fit_error_ge_half_jump` — corollary for any `g` continuous at `0`

### 2. Unbounded / Infinite Total Variation on Shrinking Disjoint Annuli (`D4`)

- `partial_variation_ge_mul` — `(N : ℝ) * δ ≤ ∑ k ∈ Finset.range N, |f (r k) - f (s k)|`
- `shifted_partial_variation_ge_mul` — shifted partial variation starting at `N₀`
- `unbounded_variation_near_zero` — for every `ε > 0` and every `M : ℝ`, `∃ N₀ N`, all `r (N₀ + k), s (N₀ + k)` (`k < N`) lie in `(0, ε)` and `M ≤ ∑ k ∈ Finset.range N, |f (r (N₀ + k)) - f (s (N₀ + k))|`
- `persistent_oscillation_of_shrinking_annuli` — shrinking positive annuli imply persistent oscillation near `0`
- `no_right_limit_of_shrinking_annuli` — immediate right-limit obstruction
- `sup_error_ge_half_jump_of_shrinking_annuli` — immediate `δ / 2 ≤ E` approximation error floor

### 3. `1`-Lipschitz Continuity of `circleAvg N` & Finite Cosine Sums (`STD-14` / `STD-16`)

- `abs_cos_sub_cos_le` — `|Real.cos a - Real.cos b| ≤ |a - b|`
- `circleAvg_lipschitz_one` — `|circleAvg N ξ - circleAvg N η| ≤ dist ξ η` for every `N ≥ 1`
- `circleAvg_lipschitzWith_one` — `LipschitzWith 1 (circleAvg N)` for every `N ≥ 1`
- `circleAvg_continuous` — `Continuous (circleAvg N)` for every `N ≥ 1`
- `finiteCosSum`, `finite_cos_sum_continuous_and_right_limit` — global continuity and right limit `∑ j, c j` at `0⁺`
- `finite_cos_sum_cannot_fit_oscillation` — no finite radial cosine sum can uniformly fit persistent amplitude-`δ` oscillation within `< δ / 2` on any `(0, ε)`

---

## Verbatim `#print axioms` Audit

All `17` exported theorems were verified via `lake env lean --stdin` (`AXIOM_EXIT=0`). Every declaration depends **strictly** on `{propext, Classical.choice, Quot.sound}`:

```text
'ProtocolC.RealRadialVariationAndContinuitySTD.no_right_limit_of_persistent_oscillation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.fit_error_near_zero_of_right_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.sup_error_ge_half_jump_of_right_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.sup_error_ge_six_div_two_pow_of_right_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.continuous_at_zero_fit_error_ge_half_jump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.partial_variation_ge_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.shifted_partial_variation_ge_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.unbounded_variation_near_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.persistent_oscillation_of_shrinking_annuli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.no_right_limit_of_shrinking_annuli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.sup_error_ge_half_jump_of_shrinking_annuli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.abs_cos_sub_cos_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.circleAvg_lipschitz_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.circleAvg_lipschitzWith_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.circleAvg_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.finite_cos_sum_continuous_and_right_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.RealRadialVariationAndContinuitySTD.finite_cos_sum_cannot_fit_oscillation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
