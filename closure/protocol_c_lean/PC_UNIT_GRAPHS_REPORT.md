# Protocol C Agent PC-UNIT-GRAPHS Report — `ProtocolC/GolombAndDeGreyCores.lean`

## 1. Executive Summary
- **Owned Lean Module:** `ProtocolC/GolombAndDeGreyCores.lean` (compiled to `.lake/build/lib/lean/ProtocolC/GolombAndDeGreyCores.olean`).
- **Toolchain & Dependencies:** Pure Lean 4 (`v4.30.0-rc2`), `Init` + `ProtocolC.AlgebraicPlaneAndPolynomialArith` ONLY (**ZERO Mathlib**, **ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO hardcoded paths**).
- **Build Result (`lean -j 1`):** `EXIT=0`, `0` errors, `0` warnings, build time **`12.99s`**.
- **Public Theorem Audit:** All **`29`** public theorems verified via `#print axioms`:
  - `AXIOM_CHECK_EXIT=0`, `NON_CONSTRUCTIVE_OR_BAD=0`.
  - **100% of all `29` public theorems are strictly constructive (`⊆ {propext, Quot.sound}`, ZERO `Classical.choice`!)** — with `0` `sorryAx`, `0` `Lean.ofReduceBool`, and `0` custom axioms.

---

## 2. Formalized Unit-Distance Cores & Key Theorems (`ProtocolC.GolombAndDeGreyCores`)

### Part 0 — General Unit-Distance Chromatic Algebra (`ExactUnitGraph`)
- `ExactUnitGraph R n` (exact coordinate-ring metric `sqDist`, exact `unitSq`, vertex map `pos : Fin n → R × R`, certified edge list `edges` with `edges_unit` and `edges_irrefl`).
- `IsKColorable`, `IsSubgraph`, **`subgraph_coloring_pullback`**, **`subgraph_not_colorable_pushforward`**, **`isKColorable_mono`** (all zero axioms!).
- `ExactUnitGraph.mapIso` (isometric transport between coordinate rings preserving unit squared distance), `ExactUnitGraph.disjointUnion`, `disjointUnion_not_colorable_left`, `disjointUnion_not_colorable_right`.

### Part 1 — Exact Algebraic Golomb Graph (`10` Vertices, `18` Edges, `χ = 4`)
- Exact coordinates `golombVertex : Fin 10 → Biquad311 × Biquad311` in `(1/12)ℤ[√3, √11]²` (common denominator `12`, unit squared distance `144 = ⟨144, 0, 0, 0⟩`):
  - Center `(0, 0)`, regular unit hexagon `1..6`, and inner side-`1` equilateral triangle `7..9` at circumradius `1/√3` rotated by `arccos(1/(2√3))` (`12·v₇ = (2, 2√11)`, `12·v₈ = (-1 - √33, √3 - √11)`, `12·v₉ = (-1 + √33, -√3 - √11)`).
- `golombEdges_length` (`18`), **`golomb_all_18_edges_unit_distance`** (all `18` edges exact `⟨144, 0, 0, 0⟩`, `[propext]` only), **`golomb_vertices_distinct`** (all `10` vertices pairwise distinct, `[propext]` only), certified `golombUnitGraph`.
- **`golomb_not_3_colorable`** (`¬ IsKColorable golombEdges 3`, constructive) and **`golomb_is_4_colorable`** (explicit `golomb4Coloring` witness), establishing **`χ(Golomb) = 4`** exactly!

### Part 2 — Moser Spindle Tip-Color Forcing (`B2`/`E11`)
- Certified `moserUnitGraph : ExactUnitGraph Biquad311 7` and `moser_vertices_distinct`.
- **`diamond_forced_opp_eq_in_3col`:** In any 3-coloring of a diamond, opposite tips are forced equal (`c 3 = c 0`).
- **`moser_in_4col_tips_not_both_apex`:** In any 4-coloring of the Moser spindle, `c 3 ≠ c 6 ∧ ¬ (c 3 = c 0 ∧ c 6 = c 0)`.
- **`moser_diamond_pair_forcing`:** In any 4-coloring of a diamond with `c 3 ≠ c 0`, the 4 vertices surject onto ALL 4 colors of `Fin 4`.
- **`moser_4col_some_diamond_uses_all_4_colors`:** In any 4-coloring of the Moser spindle, at least one of its two diamonds uses all 4 colors.

### Part 3 — de Grey (2018) Hexagonal Core `H_7`, 13-Vertex Diamond Wheel `H_13` & Double Spindle `M_13`
- **`H_7` (`7` vertices, `12` edges in `(1/2)ℤ[√3]²`, exact `sqDistQ3 = ⟨4, 0⟩`):**
  - `hexWheelEdges_length` (`12`), **`hexWheel_all_12_edges_unit_distance`**, `hexWheel_vertices_distinct`, `hexWheel_sqrt3_and_diam_distances` (`⟨12, 0⟩` for all 6 `√3`-chords and `⟨16, 0⟩` for all 3 distance-`2` diameters), certified `hexWheelUnitGraph`.
  - **`hexWheel_3col_alternating`:** Unique 3-colorability up to color permutation (`c 1 = c 3 = c 5`, `c 2 = c 4 = c 6`).
  - **`hexWheel_4col_dichotomy`:** Exact de Grey (2018) Stage-1 dichotomy — in any 4-coloring of `H_7`, either some distance-`√3` pair is monochromatic, or ALL THREE diametric distance-`2` pairs `(1,4)`, `(2,5)`, `(3,6)` are monochromatic!
  - **`hexWheel_4col_monochromatic_sqrt3_or_2`:** Every 4-coloring of `H_7` has a monochromatic pair at distance `√3` or `2`.
- **`H_13` (`13` vertices, `24` edges in `(1/2)ℤ[√3]²`, exact `sqDistQ3 = ⟨4, 0⟩`):**
  - `hexStar13Edges_length` (`24`), **`hexStar13_all_24_edges_unit_distance`**, `hexStar13_vertices_distinct`, certified `hexStar13UnitGraph`.
  - **`deGrey_H13_outer_color_forcing`:** In any 4-coloring of `H_13`, either the inner `H_7` has a monochromatic `√3`-pair, or an outer tip matches the center `c 0`, or all three opposite outer pairs `(7,10)`, `(8,11)`, `(9,12)` (at distance `2√3`) are forced monochromatic!
- **`M_13` (`13` vertices, `22` edges in `(1/12)ℤ[√3, √11]²`, exact `sqDist = ⟨144, 0, 0, 0⟩`):**
  - **`doubleMoser13_all_22_edges_unit_distance`**, `doubleMoser13_vertices_distinct`, certified `doubleMoser13UnitGraph`.
  - **`deGrey_M_spindle_13_forcing`:** Proves `¬ IsKColorable doubleMoser13Edges 3` (via subgraph pushforward from `moserEdges`) and proves that every 4-coloring forces at least one upper tip (`3` or `6`) and at least one lower tip (`9` or `12`) to differ from the hub color `c 0`.

---

## 3. Verification Output Summary

| Check | Result |
|---|---|
| `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/GolombAndDeGreyCores.olean ProtocolC/GolombAndDeGreyCores.lean` | `EXIT=0`, `0` errors, `0` warnings, `12.99s` |
| `#print axioms` on all `29` public theorems | `AXIOM_CHECK_EXIT=0`, `NON_CONSTRUCTIVE_OR_BAD=0` (100% strictly `⊆ {propext, Quot.sound}`, ZERO `Classical.choice`) |
| Hygiene audit (`sorry`, `admit`, `axiom`, `native_decide`, hardcoded paths) | `0` in code, `0` hardcoded paths |
