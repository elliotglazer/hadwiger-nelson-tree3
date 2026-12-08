# `PC-GRAPH-COMB` Report — `ProtocolC/DiscreteGraphColoringAndTuran.lean`

## Overview

`ProtocolC/DiscreteGraphColoringAndTuran.lean` ([DiscreteGraphColoringAndTuran.lean](ProtocolC/DiscreteGraphColoringAndTuran.lean)) is a standalone, **100% constructive pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — zero Mathlib, zero external imports)** formalization of finite graph coloring, the independence-ratio chromatic lower bound (`5 * α < n → ¬ 5-colorable`), constructive greedy `(Δ + 1)`-coloring, vertex-minimal `k`-critical minimum degree (`deg G v ≥ k`), odd-cycle non-2-colorability, and Turán's `k`-colorable edge-density bound (`k * twiceEdgeCount G ≤ (k - 1) * n * n`).

## Build & Verification Metrics

| Metric | Result |
| --- | --- |
| Source file | [ProtocolC/DiscreteGraphColoringAndTuran.lean](ProtocolC/DiscreteGraphColoringAndTuran.lean) (`961` lines) |
| Toolchain | Lean 4 `v4.30.0-rc2` (`Init` only; zero `import` statements) |
| Direct compile time | `3.44s` (`EXIT=0`, `0` errors, `0` warnings) |
| Exported theorems | `38` proved theorems (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`s) |
| Axiom footprint (`#print axioms`) | **100% constructive (`38/38`)**: every theorem `⊆ {propext, Quot.sound}` (**`0` `Classical.choice`**!) |

### Reproducible Build Command (Repo-Relative)

```bash
LEAN_PATH=.lake/build/lib/lean lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/DiscreteGraphColoringAndTuran.olean ProtocolC/DiscreteGraphColoringAndTuran.lean
```

```powershell
$env:LEAN_PATH = ".lake\build\lib\lean"
lean -j 1 -R . -o ".lake\build\lib\lean\ProtocolC\DiscreteGraphColoringAndTuran.olean" "ProtocolC\DiscreteGraphColoringAndTuran.lean"
```

## Formalized Sections & Exported Theorems (`38` Total)

### Helpers (`sumFin`, `countFin`, `existsFin`, Pigeonhole & `Nat` Cauchy–Schwarz — `17` Theorems)
- `sumFin_zero`, `sumFin_succ`, `sumFin_congr`, `sumFin_add`, `sumFin_const`, `sumFin_mul_left`, `sumFin_mul_right`, `sumFin_le_sumFin`, `sumFin_comm`, `sumFin_ite_eq`
- `existsFin_true_iff`, `existsFin_false_iff`, `countFin_le_countFin`
- `pigeonhole_avoid_colors`: `countFin S < k → ∃ a : Fin k, S a = false`
- `exists_max_fin`, `two_mul_le_sq_add_sq`, `sumFin_sq_le_mul_sumFin_sq` (`(∑ f a)² ≤ k * ∑ (f a)²`)

### Section 1: Finite Simple Graphs on `Fin n` (`2` Theorems)
- `FinGraph n`, `deg`, `twiceEdgeCount`, `maxDeg`, `IsIndep`, `IsProperColoring`, `IsKColorable`, `colorClass`, `classSize`
- `le_maxFin`, `deg_le_maxDeg`

### Section 2: Independence-Ratio Chromatic Lower Bound (`6` Theorems)
- `color_class_isIndep`: every color class of a proper `k`-coloring is independent (`0` axioms!)
- `sum_color_class_sizes`: `∑_{a : Fin k} classSize c a = n`
- `chromatic_ge_n_div_alpha`: `(∀ S, IsIndep G S → countFin S ≤ α) → IsKColorable G k → n ≤ k * α`
- `not_k_colorable_of_alpha_lt_div`, `not_five_colorable_of_alpha_lt_fifth` (`5 * countFin S < n → n > 0 → ¬ IsKColorable G 5`)
- `exists_large_color_class`: `0 < k → IsProperColoring G k c → ∃ a, IsIndep G (colorClass c a) ∧ n ≤ k * classSize c a`

### Section 3: Constructive Greedy `(Δ + 1)`-Coloring & Vertex-Minimal `k`-Critical Min Degree (`8` Theorems)
- `usedColors`, `usedColors_false_implies_ne`, `countFin_usedColors_le`
- `greedy_coloring_exists`: `(∀ v, deg G v ≤ Δ) → IsKColorable G (Δ + 1)`
- `greedy_coloring_maxDeg`: `IsKColorable G (maxDeg G + 1)`
- `skipFin`, `unskipFin`, `skipFin_unskipFin`, `deleteVertexGraph`, `deg_eq_countFin_skip`
- `vertex_minimal_critical_min_deg`: `¬ IsKColorable G k → IsKColorable (deleteVertexGraph G v) k → k ≤ deg G v`
- `critical_six_chromatic_min_deg_five`: vertex-minimal 6-chromatic graphs satisfy `∀ v, 5 ≤ deg G v` and `5 * (n + 1) ≤ twiceEdgeCount G`

### Section 4: Odd Cycles & Turán `k`-Colorable Edge-Density Theorem (`5` Theorems)
- `oddCycle`, `odd_cycle_not_2_colorable` (`∀ m, ¬ IsKColorable (oddCycle m) 2`)
- `twiceEdgeCount_add_sum_sq_classes_le`: `twiceEdgeCount G + ∑ (classSize c a)² ≤ n * n`
- `k_colorable_turan_edge_bound`: `1 ≤ k → IsKColorable G k → k * twiceEdgeCount G ≤ (k - 1) * n * n`
- `five_colorable_turan_edge_bound`: `IsKColorable G 5 → 5 * twiceEdgeCount G ≤ 4 * n * n`
- `not_k_colorable_of_turan_exceeded`: `1 ≤ k → (k - 1) * n * n < k * twiceEdgeCount G → ¬ IsKColorable G k`

## Verbatim `#print axioms` Audit (`38/38` Constructive — `0` `Classical.choice`)

```text
'ProtocolC.DiscreteGraphColoringAndTuran.sumFin_zero' does not depend on any axioms
'ProtocolC.DiscreteGraphColoringAndTuran.sumFin_succ' does not depend on any axioms
'ProtocolC.DiscreteGraphColoringAndTuran.sumFin_congr' does not depend on any axioms
'ProtocolC.DiscreteGraphColoringAndTuran.sumFin_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.sumFin_const' depends on axioms: [propext]
'ProtocolC.DiscreteGraphColoringAndTuran.sumFin_mul_left' depends on axioms: [propext]
'ProtocolC.DiscreteGraphColoringAndTuran.sumFin_mul_right' depends on axioms: [propext]
'ProtocolC.DiscreteGraphColoringAndTuran.sumFin_le_sumFin' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.sumFin_comm' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.sumFin_ite_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.existsFin_true_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.existsFin_false_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.countFin_le_countFin' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.pigeonhole_avoid_colors' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.exists_max_fin' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.two_mul_le_sq_add_sq' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.sumFin_sq_le_mul_sumFin_sq' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.le_maxFin' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.deg_le_maxDeg' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.color_class_isIndep' does not depend on any axioms
'ProtocolC.DiscreteGraphColoringAndTuran.sum_color_class_sizes' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.chromatic_ge_n_div_alpha' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.not_k_colorable_of_alpha_lt_div' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.not_five_colorable_of_alpha_lt_fifth' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.exists_large_color_class' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.usedColors_false_implies_ne' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.countFin_usedColors_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.greedy_coloring_exists' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.greedy_coloring_maxDeg' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.skipFin_unskipFin' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.deg_eq_countFin_skip' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.vertex_minimal_critical_min_deg' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.critical_six_chromatic_min_deg_five' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.odd_cycle_not_2_colorable' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.twiceEdgeCount_add_sum_sq_classes_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.k_colorable_turan_edge_bound' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.five_colorable_turan_edge_bound' depends on axioms: [propext, Quot.sound]
'ProtocolC.DiscreteGraphColoringAndTuran.not_k_colorable_of_turan_exceeded' depends on axioms: [propext, Quot.sound]
```
