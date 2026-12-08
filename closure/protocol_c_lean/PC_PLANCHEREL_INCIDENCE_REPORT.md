# Protocol C — Continuous Plancherel, Periodic Convolution-to-Product & Half-Radius Incidence Report (`PC-MATHLIB-PLANCHEREL`)

## Executive Summary

Implemented and kernel-verified `ProtocolC/PlancherelAndHalfRadiusIncidenceSTD.lean` (`1,873` lines, `30` exported theorems) in Lean `v4.30.0-rc2` + Mathlib, proving:

1. **Continuous Plancherel Polarization & Spectral Cauchy–Schwarz (`STD-11`):**
   - Exact polarization of `parseval_identity_periodic_lipschitz` yielding `plancherel_identity_periodic_lipschitz` for any two `2π`-periodic Lipschitz functions `f, g : ℝ → ℝ`.
   - Exact finite-truncation spectral Cauchy–Schwarz (`fourier_l2_cauchy_schwarz_spectral`) and its continuous `L²[-π, π]` norm corollary (`fourier_spectral_inner_le_l2_norms`).
2. **Continuous Periodic Convolution-to-Product Fourier Theorem (`STD-16`):**
   - Normalized `2π`-periodic convolution `periodicConv f g x := (1 / (2 * π)) * ∫ θ in (-π)..π, f (x - θ) * g θ`, proved `2π`-periodic (`periodicConv_periodic`) and `(Lf * Mg)`-Lipschitz (`periodicConv_lipschitz`).
   - Pointwise and uniform convergence of the exact Fourier product series to `periodicConv f g x` (`periodicConv_fourier_series_tendsto`) via Plancherel applied to `θ ↦ f (x - θ)` and `g`, without requiring Fubini/product-measure machinery.
   - Exact product formulas for every Fourier mode: `fourierA0_periodicConv`, `fourierCos_periodicConv`, `fourierSin_periodicConv`, and the diagonal even-kernel specialization `fourier_periodicConv_of_even`.
3. **Exact Euclidean Half-Radius (`1/2`) & Multi-Site Same-Color Incidence Bounds on `euclideanUnitDistGraph`:**
   - **3-site collinear bound (`≤ 1/2`):** exact distances (`half_radius_collinear_distances`), unconditional pointwise bound `≤ 1` on the 2 collinear half-radius edges (`half_radius_collinear_at_most_one_same_color`), and finite-average `P_same(1/2) ≤ 1/2` (`half_radius_finite_avg_le_half`) for arbitrary color types `α`.
   - **6-site subdivided unit equilateral triangle (`≤ 5/9` on all 9 half-radius edges & `≤ 1/2` on the 6 outer half-radius edges):** exact isometric embedding (`subdivTriPt`, `subdivTri_exact_distances`) and unconditional color-count-independent bound (`subdivided_triangle_half_radius_le_five_ninths`).
   - **12-site half-step triangular lattice (`≤ 4/9` unconditionally!):**
     - Exact isometric embedding `halfLattice12Pt x θ : Fin 12 → EuclideanSpace ℝ (Fin 2)` at arbitrary basepoint `x` and rotation `θ`, with exact Euclidean distances verified across all 9 collinear half-radius diameters (`halfLattice12_diameter_distances`) and all 7 extra unit-distance exclusions (`halfLattice12_extra_unit_distances`).
     - Kernel-verified 12-site cover lemma (`halfLattice12_cover`).
     - **Unconditional pointwise `4/9` bound (`halfLattice12_pointwise_four_ninths`):** for EVERY proper coloring `c : euclideanUnitDistGraph.Coloring α` (arbitrary `α`, finite or infinite!), EVERY basepoint `x ∈ ℝ²`, and EVERY rotation angle `θ ∈ ℝ`, at most `8` of the `18` diameter half-radius edges are monochromatic (`≤ 8/18 = 4/9`).
     - **Pointwise single-color independent-set inequality** (`halfLattice12_independent_set_pointwise_bound`) and **stationary weighted ensemble bound `9 * K ≤ 4 * m`** (`halfLattice12_stationary_single_color_four_ninths`).
   - **Quarter-out (`r ≥ 1/4`) triangle decomposition (`18 * P(r) ≤ 13`):**
     - Exact decomposition of any length-`1/2` Euclidean vector into two length-`r` vectors for `r ≥ 1/4` (`half_vector_decomp_of_ge_quarter`), pointwise color-disagreement triangle inequality (`sameColorInd_triangle_bound`), and the universal `18 * P(r) ≤ 13` bound (`quarter_out_thirteen_eighteenths`).

## Build Verification

- **Command:** `lake build ProtocolC.PlancherelAndHalfRadiusIncidenceSTD` (single-target build)
- **Result:** `✔ [2870/2870] Built ProtocolC.PlancherelAndHalfRadiusIncidenceSTD (30s)` — `Build completed successfully (2870 jobs).`
- **Wall time:** `36.98s` (`EXIT=0`)
- **Errors / Warnings in `ProtocolC/PlancherelAndHalfRadiusIncidenceSTD.lean`:** `0` errors, `0` warnings.

## Theorem Inventory (`30` Audited Exported Theorems)

| # | Theorem | Section | Summary |
|---|---|---|---|
| 1 | `fourierA0_add` | §1 | Linearity of `fourierA0` under `+` |
| 2 | `fourierA0_sub` | §1 | Linearity of `fourierA0` under `-` |
| 3 | `fourierCos_add` | §1 | Linearity of `fourierCos` under `+` |
| 4 | `fourierCos_sub` | §1 | Linearity of `fourierCos` under `-` |
| 5 | `fourierSin_add` | §1 | Linearity of `fourierSin` under `+` |
| 6 | `fourierSin_sub` | §1 | Linearity of `fourierSin` under `-` |
| 7 | `plancherel_identity_periodic_lipschitz` | §1 | Continuous Plancherel polarization (`STD-11`) |
| 8 | `fourier_l2_cauchy_schwarz_spectral` | §1 | Spectral Cauchy–Schwarz for all `N, f, g` |
| 9 | `fourier_spectral_inner_le_l2_norms` | §1 | Spectral inner product bounded by `L²` norms |
| 10 | `periodicConv_periodic` | §2 | `2π`-periodicity of `periodicConv f g` |
| 11 | `periodicConv_lipschitz` | §2 | `(Lf * Mg)`-Lipschitz continuity of `periodicConv f g` |
| 12 | `periodicConv_fourier_series_tendsto` | §2 | Pointwise Fourier product series of `periodicConv f g` |
| 13 | `fourierA0_periodicConv` | §2 | `a₀(f * g) = a₀(f) a₀(g)` (`STD-16`) |
| 14 | `fourierCos_periodicConv` | §2 | `a_m(f * g) = (1/2)(a_m(f) a_m(g) - b_m(f) b_m(g))` (`STD-16`) |
| 15 | `fourierSin_periodicConv` | §2 | `b_m(f * g) = (1/2)(a_m(f) b_m(g) + b_m(f) a_m(g))` (`STD-16`) |
| 16 | `fourier_periodicConv_of_even` | §2 | Even-kernel diagonal convolution specialization |
| 17 | `half_radius_collinear_distances` | §3A | Exact `{1/2, 1/2, 1}` distances on `{x, x + (1/2)•u, x + u}` |
| 18 | `half_radius_collinear_at_most_one_same_color` | §3A | Universal `≤ 1` monochromatic bound on 2 collinear `1/2`-edges |
| 19 | `half_radius_finite_avg_le_half` | §3A | Arbitrary finite-average `P_same(1/2) ≤ 1/2` |
| 20 | `subdivTri_exact_distances` | §3B | Exact distances (3 unit, 9 half-radius) on 6-site subdivided triangle |
| 21 | `subdivided_triangle_half_radius_le_five_ninths` | §3B | Exact `≤ 5/9` (all 9 edges) and `≤ 1/2` (6 outer edges) |
| 22 | `halfLattice12_diameter_distances` | §3C | Exact `{1/2, 1/2, 1}` distances for all 9 lattice diameters |
| 23 | `halfLattice12_extra_unit_distances` | §3C | Exact unit distance for all 7 extra lattice exclusion pairs |
| 24 | `halfLattice12_cover` | §3C | 12-site half-step triangular lattice cover lemma |
| 25 | `halfLattice12_pointwise_four_ninths` | §3C | Unconditional pointwise `≤ 4/9` on `euclideanUnitDistGraph` |
| 26 | `halfLattice12_independent_set_pointwise_bound` | §3C | Pointwise single-color independent-set inequality |
| 27 | `halfLattice12_stationary_single_color_four_ninths` | §3C | Stationary single-color weighted ensemble bound `9 K ≤ 4 m` |
| 28 | `half_vector_decomp_of_ge_quarter` | §3D | Exact decomposition of `‖w‖ = 1/2` into two `‖u‖ = ‖v‖ = r ≥ 1/4` |
| 29 | `sameColorInd_triangle_bound` | §3D | Pointwise color-disagreement triangle inequality |
| 30 | `quarter_out_thirteen_eighteenths` | §3D | Universal `18 * P(r) ≤ 13` for all `r ≥ 1/4` |

## Verbatim `#print axioms` Audit (`30/30` Strictly Standard)

```text
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.fourierA0_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.fourierA0_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.fourierCos_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.fourierCos_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.fourierSin_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.fourierSin_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.plancherel_identity_periodic_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.fourier_l2_cauchy_schwarz_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.fourier_spectral_inner_le_l2_norms' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.periodicConv_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.periodicConv_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.periodicConv_fourier_series_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.fourierA0_periodicConv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.fourierCos_periodicConv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.fourierSin_periodicConv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.fourier_periodicConv_of_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.half_radius_collinear_distances' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.half_radius_collinear_at_most_one_same_color' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.half_radius_finite_avg_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.subdivTri_exact_distances' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.subdivided_triangle_half_radius_le_five_ninths' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.halfLattice12_diameter_distances' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.halfLattice12_extra_unit_distances' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.halfLattice12_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.halfLattice12_pointwise_four_ninths' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.halfLattice12_independent_set_pointwise_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.halfLattice12_stationary_single_color_four_ninths' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.half_vector_decomp_of_ge_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.sameColorInd_triangle_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.PlancherelAndHalfRadiusIncidenceSTD.quarter_out_thirteen_eighteenths' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Hygiene Verification

- `0` code `sorry`, `0` `admit`, `0` code `native_decide`, `0` custom `axiom` declarations.
- `0` hardcoded paths or forbidden local identifiers in `ProtocolC/PlancherelAndHalfRadiusIncidenceSTD.lean` and `PC_PLANCHEREL_INCIDENCE_REPORT.md`.
- File ownership strictly respected: only `ProtocolC/PlancherelAndHalfRadiusIncidenceSTD.lean` and `PC_PLANCHEREL_INCIDENCE_REPORT.md` were created/edited.
