# Protocol C — `PC-MATHLIB-DBE` Verification Report (`ProtocolC/DeBruijnErdosPlaneCompactness.lean`)

## Build Summary

- **Target:** `lake build ProtocolC.DeBruijnErdosPlaneCompactness` (single-threaded build from `protocol_c_lean`)
- **Result:** `✔ [2857/2857] Built ProtocolC.DeBruijnErdosPlaneCompactness (20s)` — `Build completed successfully (2857 jobs).`
- **Total Wall Time:** `27.67s` (exit code `0`)
- **Module Size:** `476` lines, `13` audited exported declarations
- **Errors / Warnings in `DeBruijnErdosPlaneCompactness.lean`:** `0` errors, `0` warnings
- **Proof Hygiene:** `0` code `sorry`, `0` `admit`, `0` code `native_decide`, `0` custom `axiom`, `0` hardcoded paths or leaked workspace strings

---

## Exported Declarations (`namespace ProtocolC.DeBruijnErdosPlaneCompactness`)

### 1. Finite Subgraph Monotonicity & Upper Bound on `euclideanUnitDistGraph`

- `finite_induced_chromatic_le_plane` — `(euclideanUnitDistGraph.induce (V : Set _)).chromaticNumber ≤ euclideanUnitDistGraph.chromaticNumber`
- `finite_induced_chromatic_le_seven` — `(euclideanUnitDistGraph.induce (V : Set _)).chromaticNumber ≤ (7 : ENat)` (via `isbellSevenColoring`)
- `chromaticNumber_ge_succ_of_isEmpty` — `IsEmpty (G.Coloring (Fin k)) → ((k + 1 : ℕ) : ENat) ≤ G.chromaticNumber`
- `plane_chromatic_ge_of_finite_not_colorable` — `IsEmpty ((euclideanUnitDistGraph.induce (V : Set _)).Coloring (Fin k)) → ((k + 1 : ℕ) : ENat) ≤ euclideanUnitDistGraph.chromaticNumber`

### 2. Countable Plane Subgraph De Bruijn–Erdős Compactness (`WKLAndFiniteColoring` → Mathlib)

- `countableUnitGraph` — pullback of `euclideanUnitDistGraph` along `f : ℕ → EuclideanSpace ℝ (Fin 2)` as a `WKLAndFiniteColoring.CountableGraph`
- `countable_plane_compactness` — if every finite prefix image `Finset.image f (Finset.range N)` admits a `k`-coloring in `euclideanUnitDistGraph`, then `Set.range f` admits a `k`-coloring (works for arbitrary, not necessarily injective `f`)
- `countable_plane_not_colorable_finite_witness` — contrapositive extraction: `IsEmpty ((euclideanUnitDistGraph.induce (Set.range f)).Coloring (Fin k))` implies `∃ N, V := Finset.image f (Finset.range N)` has `IsEmpty (G[V].Coloring (Fin k)) ∧ V.card ≤ N`

### 3. Vertex-Minimal `(k+1)`-Critical Unit-Distance Subgraph Extraction (`A1` Theorem 1.2)

- `unitNeighbors`, `mem_unitNeighbors`, `unitDeg` — unit-distance neighborhood and degree inside a finite point set `V ⊆ ℝ²`
- `exists_vertex_minimal_critical_unit_subgraph` — for any `V` with `IsEmpty (G[V].Coloring (Fin k))`, extracts `V₀ ⊆ V` satisfying:
  1. `IsEmpty (G[V₀].Coloring (Fin k))`,
  2. `∀ v ∈ V₀, Nonempty (G[V₀.erase v].Coloring (Fin k))`,
  3. `G[V₀].chromaticNumber = ((k + 1 : ℕ) : ENat)`,
  4. `∀ v ∈ V₀, k ≤ unitDeg V₀ v`, and `k + 1 ≤ V₀.card`
- `sum_unitDeg_ge_of_min_deg` — `k * V₀.card ≤ ∑ v ∈ V₀, unitDeg V₀ v`
- `induce_degree_eq_unitDeg` — `(euclideanUnitDistGraph.induce (V₀ : Set _)).degree v = unitDeg V₀ v.1`
- `twice_edgeFinset_card_ge_of_min_deg` — `k * V₀.card ≤ 2 * (euclideanUnitDistGraph.induce (V₀ : Set _)).edgeFinset.card`

### 4. Consequence for `k = 5` (Vertex-Minimal 6-Chromatic Witness)

- `minimal_six_chromatic_unit_subgraph_properties` — specializes all properties to `k = 5`: `IsEmpty (G₀.Coloring (Fin 5))`, vertex-deletion 5-colorability, exact `G₀.chromaticNumber = 6`, `∀ v ∈ V₀, 5 ≤ unitDeg V₀ v`, `6 ≤ V₀.card`, and `5 * V₀.card ≤ 2 * G₀.edgeFinset.card`

---

## Verbatim `#print axioms` Audit

All `13` exported declarations were verified via `lake env lean --stdin` (`AXIOM_EXIT=0`). Every declaration depends **strictly** on `{propext, Classical.choice, Quot.sound}`:

```text
'ProtocolC.DeBruijnErdosPlaneCompactness.finite_induced_chromatic_le_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.DeBruijnErdosPlaneCompactness.finite_induced_chromatic_le_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.DeBruijnErdosPlaneCompactness.chromaticNumber_ge_succ_of_isEmpty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.DeBruijnErdosPlaneCompactness.plane_chromatic_ge_of_finite_not_colorable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.DeBruijnErdosPlaneCompactness.countableUnitGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DeBruijnErdosPlaneCompactness.countable_plane_compactness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.DeBruijnErdosPlaneCompactness.countable_plane_not_colorable_finite_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.DeBruijnErdosPlaneCompactness.mem_unitNeighbors' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DeBruijnErdosPlaneCompactness.exists_vertex_minimal_critical_unit_subgraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.DeBruijnErdosPlaneCompactness.sum_unitDeg_ge_of_min_deg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.DeBruijnErdosPlaneCompactness.induce_degree_eq_unitDeg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.DeBruijnErdosPlaneCompactness.twice_edgeFinset_card_ge_of_min_deg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.DeBruijnErdosPlaneCompactness.minimal_six_chromatic_unit_subgraph_properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
