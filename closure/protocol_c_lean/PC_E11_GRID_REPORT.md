# `PC-E11-GRID` Report — `ProtocolC/E11DiscreteGridArithmetic.lean`

## Overview

`ProtocolC/E11DiscreteGridArithmetic.lean` ([E11DiscreteGridArithmetic.lean](ProtocolC/E11DiscreteGridArithmetic.lean)) is a standalone **pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — zero Mathlib, zero external imports)** formalization of the discrete `D4` / dyadic-grid arithmetic, signed-ancestor visit-order antichain invariants, `E11` conservation/pigeonhole ledgers, Eisenstein lattice `ℤ[ω]` geometry, and finite-arithmetic bare-square endpoint-motion inequalities used in the `E11` closure route.

## Build & Verification Metrics

| Metric | Result |
| --- | --- |
| Source file | [ProtocolC/E11DiscreteGridArithmetic.lean](ProtocolC/E11DiscreteGridArithmetic.lean) (`1,250` lines) |
| Toolchain | Lean 4 `v4.30.0-rc2` (`Init` only; zero `import` statements) |
| Direct compile time | `4.07s` (`EXIT=0`, `0` errors, `0` warnings) |
| Exported theorems | `59` proved theorems (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`s) |
| Axiom footprint (`#print axioms`) | Every theorem `⊆ {propext, Classical.choice, Quot.sound}` (`53/59` constructive: `⊆ {propext, Quot.sound}`) |

### Reproducible Build & Audit Commands (Repo-Relative)

```bash
# Direct single-file compilation (no Mathlib, < 400 MB RAM):
LEAN_PATH=.lake/build/lib/lean lean -o .lake/build/lib/lean/ProtocolC/E11DiscreteGridArithmetic.olean ProtocolC/E11DiscreteGridArithmetic.lean
```

```powershell
# PowerShell equivalent:
$env:LEAN_PATH = ".lake\build\lib\lean"
lean -o ".lake\build\lib\lean\ProtocolC\E11DiscreteGridArithmetic.olean" "ProtocolC\E11DiscreteGridArithmetic.lean"
```

## Formalized Sections & Exported Theorems (`59` Total)

### Helpers (`sumFin` & Integer Euclidean/Square Primitives — `11` Theorems)
- `sumFin_zero`, `sumFin_succ`, `sumFin_congr`, `sumFin_add`, `sumFin_const`, `sumFin_mul_left`, `sumFin_le_sumFin`, `exists_lt_of_sumFin_lt`, `sumFin_eq_zero`
- `int_mul_self_nonneg`: `0 ≤ x * x` for all `x : Int`
- `int_ediv_unique`: uniqueness of Euclidean quotient for any positive integer divisor `d > 0`

### Section 1: Dyadic Grid, Signed-Cell Ancestor Hierarchy, First-Mark Antichains & Flat Bit-Tape (`17` Theorems)
- Signed dyadic division & ancestor hierarchy:
  - `ediv_two_bounds`: `2 * Int.ediv x 2 ≤ x ≤ 2 * Int.ediv x 2 + 1`
  - `ediv_pow2_step`: `Int.ediv (Int.ediv x 2) (2^h) = Int.ediv x (2^(h+1))`
  - `ancestor_coord_bounds`: `⌊x / 2^h⌋ * 2^h ≤ x < (⌊x / 2^h⌋ + 1) * 2^h`
  - `ancestor_zero`, `ancestor_succ`, `ancestor_add`, `ancestor_coords`
  - `dyadic_cell_nesting`: exact scaled-box nesting of any signed dyadic cell `c` inside `c.ancestor h`
- Signed-ancestor first-mark visit order (`firstMark`, `firstMarkBit`, `chainFirstMarkSum`):
  - `anyProperAncestor_true_iff`
  - `firstMark_antichain`: no cell and proper ancestor (`1 ≤ h ≤ c.level`) can both be first-marked
  - `firstMark_unique_on_chain`: at most one first-marked height along any root-to-leaf chain
  - `firstMark_sum_le_one_on_chain`: `∑_{h=0}^{c.level} firstMarkBit P (c.ancestor h) ≤ 1`
- Little-endian flat binary-tape encoding (`encodeBits`):
  - `encodeBits_lt_pow2`: `encodeBits N f < 2^N`
  - `testBit_eq_div_mod2`: equivalence with `(n / 2^i) % 2 == 1`
  - `encodeBits_testBit_ge`: surplus-zero (`Nat.testBit (encodeBits N f) i = false` for `i ≥ N`)
  - `encodeBits_testBit_lt`: exact bit extraction (`Nat.testBit (encodeBits N f) i = f ⟨i, hi⟩` for `i < N`)
  - `encodeBits_injective`: injectivity on `Fin N → Bool`

### Section 2: `L * T_coarse = T_D4` Scaling & `E11` Conservation / Pigeonhole Ledgers (`8` Theorems)
- `sumFin_split_add`, `sumFin_fine_pullback`: exact 1D refinement pullback (`∑_{Fin (L * N)} g(⌊i/L⌋) = L * ∑_{Fin N} g`)
- `fine_grid_subdivision_conservation`: exact 2D coarse-to-fine subdivision conservation (`= (L * L) * coarseGridSum N w`)
- `fine_cells_per_coarse_tile`: every coarse tile `(i0, j0)` contains exactly `L * L` fine cells
- `d4_horizon_scaling`: `T_D4 = L * T_coarse` exact block count (`T_D4 / L = T_coarse`), zero remainder (`T_D4 % L = 0`), and block-sum reconstruction
- `e11_defect_survivor_ledger`: `badBirth + badAng + badSep + survivors = total` and budget strictness imply `survivors ≥ total - (B_b + B_a + B_s) ≥ 1`
- `e11_pigeonhole_survivor_exists`: explicit `idx : Fin total` passing all three defect filters when total defect sum `< total`
- `e11_horizon_offset_and_floor`: `offset + (horizon - offset) = horizon`, `min t horizon ≤ horizon`, and `B ≥ 176` floor monotonicity

### Section 3: Eisenstein Lattice `ℤ[ω]`, 60°-Rotation Bijection & Bare-Square Endpoint Motion (`23` Theorems)
- Eisenstein lattice `ℤ[ω]` (`ω² - ω + 1 = 0`, `eisenNorm (a, b) = a² + ab + b²`):
  - `eisenNorm_four_mul` (`4 * N(v) = (2a + b)² + 3b²`), `eisenNorm_nonneg`, `eisenNorm_eq_zero_iff`
  - `rot60Inv_rot60`, `rot60_rot60Inv`: exact 60°-rotation bijection
  - `rot60_norm`, `rot60_pow3_neg`, `rot60_pow6`, `rot60_sub_eq_rot120`, `rot60_equilateral_norm`
  - `eisenNorm_scale`, `rot60_eq_eisenMul_omega`, `eisenMul_norm` (`N(u * v) = N(u) * N(v)`)
  - `eisenstein_two_step_norms`: exact `3 * δ² * N(v)` and `δ² * N(v)` two-step Moser-spindle chord norms
  - `eisenNorm_cauchy_identity` (`4 N(u) N(v) = eisenDot2(u, v)² + 3(a d - b c)²`), `eisenNorm_triangle_sq`
- Exact 2D integer squared distance (`sqDist`):
  - `sqDist_nonneg`, `sqDist_symm`, `sqDist_two_mul_triangle`, `sqDist_triangle_sq`
- Bare-square signed-gap contraction & finite-step crossing:
  - `gap_contraction_linear`: linear contraction invariant `gap k ≤ G - k * margin`
  - `finite_step_crossing_bound`: constructive crossing `∃ t ≤ G.toNat / margin.toNat + 1, gap t ≤ 0`
  - `bare_square_two_step_crossing`: even-step crossing `∃ k ≤ initGap.toNat / margin.toNat + 1, proj (2 * k) ≤ 0`

## Verbatim `#print axioms` Audit (`59/59` Clean)

```text
'ProtocolC.E11DiscreteGridArithmetic.sumFin_zero' does not depend on any axioms
'ProtocolC.E11DiscreteGridArithmetic.sumFin_succ' does not depend on any axioms
'ProtocolC.E11DiscreteGridArithmetic.sumFin_congr' does not depend on any axioms
'ProtocolC.E11DiscreteGridArithmetic.sumFin_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.sumFin_const' depends on axioms: [propext]
'ProtocolC.E11DiscreteGridArithmetic.sumFin_mul_left' depends on axioms: [propext]
'ProtocolC.E11DiscreteGridArithmetic.sumFin_le_sumFin' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.exists_lt_of_sumFin_lt' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.int_mul_self_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.sumFin_eq_zero' does not depend on any axioms
'ProtocolC.E11DiscreteGridArithmetic.int_ediv_unique' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.ediv_two_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.ediv_pow2_step' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.ancestor_coord_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.ancestor_zero' does not depend on any axioms
'ProtocolC.E11DiscreteGridArithmetic.ancestor_succ' does not depend on any axioms
'ProtocolC.E11DiscreteGridArithmetic.ancestor_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.ancestor_coords' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.dyadic_cell_nesting' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.anyProperAncestor_true_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.firstMark_antichain' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.firstMark_unique_on_chain' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.firstMark_sum_le_one_on_chain' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.encodeBits_lt_pow2' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.testBit_eq_div_mod2' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.encodeBits_testBit_ge' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.encodeBits_testBit_lt' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.encodeBits_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.sumFin_split_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.sumFin_fine_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.fine_grid_subdivision_conservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.fine_cells_per_coarse_tile' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.d4_horizon_scaling' depends on axioms: [propext]
'ProtocolC.E11DiscreteGridArithmetic.e11_defect_survivor_ledger' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.e11_pigeonhole_survivor_exists' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.e11_horizon_offset_and_floor' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.eisenNorm_four_mul' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.eisenNorm_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.eisenNorm_eq_zero_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.rot60Inv_rot60' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.rot60_rot60Inv' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.rot60_norm' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.rot60_pow3_neg' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.rot60_pow6' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.rot60_sub_eq_rot120' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.rot60_equilateral_norm' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.eisenNorm_scale' depends on axioms: [propext]
'ProtocolC.E11DiscreteGridArithmetic.rot60_eq_eisenMul_omega' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.eisenMul_norm' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.eisenstein_two_step_norms' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.eisenNorm_cauchy_identity' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.eisenNorm_triangle_sq' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.sqDist_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.sqDist_symm' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.sqDist_two_mul_triangle' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.sqDist_triangle_sq' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.gap_contraction_linear' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.finite_step_crossing_bound' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11DiscreteGridArithmetic.bare_square_two_step_crossing' depends on axioms: [propext, Quot.sound]
```
