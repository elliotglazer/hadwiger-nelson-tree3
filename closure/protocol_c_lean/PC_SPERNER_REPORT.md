# Protocol C Sperner, Handshaking & `K_5` Cycle Combinatorics Report (`PC-SPERNER`)

**Date:** 2026-12-07  
**Toolchain:** `leanprover/lean4:v4.30.0-rc2` (`Init` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO external imports)  
**Compiled Module:** [`ProtocolC/SpernerAndCycleCombinatorics.lean`](ProtocolC/SpernerAndCycleCombinatorics.lean)  
**Build Command:** `lean ProtocolC/SpernerAndCycleCombinatorics.lean -o .lake/build/lib/lean/ProtocolC/SpernerAndCycleCombinatorics.olean`  
**Build Result:** **PASS (`EXIT 0`, `20.99 s`, `0` errors, `0` warnings)**

---

## 1. Executive Summary

`PC-SPERNER` formally eliminates `STD-08` (discrete 1D & 2D Sperner's Lemma) and the E8 discrete square-walk / handshaking / 5-color cycle combinatorics from the unformalized standard-theorem list inside standalone pure Lean 4 (`Init` only):

1. **1D Discrete Sperner Parity (`sperner_1d_odd`, `sperner_1d_exists`, `sperner_1d_exists_oriented`, `sperner_1d_fin3_odd`)**:
   - Exact telescoping parity `transitions1D_mod2 : transitions1D c % 2 = if c 0 != c N then 1 else 0`.
   - Under `c 0 = false` and `c N = true`: odd transition count (`sperner_1d_odd`), existence of an adjacent transition (`sperner_1d_exists`), existence of an oriented `false → true` transition (`sperner_1d_exists_oriented`), and the 3-color `{0, 1}`-boundary corollary (`sperner_1d_fin3_odd`).
2. **2D Grid Triangulation Sperner (`sperner_2d_parity`, `sperner_2d_odd`, `sperner_2d_exists_rainbow`)**:
   - On an `N × M` grid triangulated into `2 * N * M` right triangles with 3-coloring `c : Fin (N + 1) × Fin (M + 1) → Fin 3`:
     - Local triangle parity `triDoorCount_mod2_eq_rainbow`: `triDoorCount a b d % 2 = isRainbow a b d` (proved with zero axioms).
     - Every shared diagonal, interior horizontal, and interior vertical edge belongs to exactly 2 triangles and cancels `mod 2` via `sumFin_pair_mod2`, giving `sperner_2d_parity : rainbowCount N M c % 2 = boundary01Count N M c % 2`.
     - Under standard Sperner boundary conditions (bottom `0 → 1` in `{0, 1}`, left in `{0, 2}`, right in `{1, 2}`, top all `2`), proves `sperner_2d_odd : rainbowCount N M c % 2 = 1` and `sperner_2d_exists_rainbow` (explicit rainbow right triangle).
3. **Graph Handshaking Lemma & Odd-Door Walk Termination (`handshaking_exact`, `sum_deg_even`, `odd_vertices_even`, `exists_interior_odd_vertex`, `exists_other_odd_vertex`, `deg2_walk_other_endpoint`)**:
   - For every finite symmetric loopless graph `G : SimpleGraphFin V`, proves `handshaking_exact : sumFin V (deg G) = 2 * edgeCount G`, `sum_deg_even`, and `odd_vertices_even`.
   - Proves `exists_interior_odd_vertex`: if a boundary predicate `isBdry` has an odd number of odd-degree vertices, there exists an explicit interior odd-degree vertex (`isBdry u = false ∧ deg G u % 2 = 1`).
   - Proves `exists_other_odd_vertex` and `deg2_walk_other_endpoint`: in any max-degree-2 door graph (E8 square-walk / Sperner dual graph), every degree-1 entry vertex pairs with a distinct degree-1 exit vertex.
4. **Finite 5-Color Transition Cycle Classification in `K_5` (`k5_simple_cycles_classification`)**:
   - Kernel-verified exact counts (`rfl`, ZERO `native_decide`): `10` unordered 3-cycles (triangles, matching Astra's `65121f26`), `15` simple undirected 4-cycles, and `12` simple undirected 5-cycles (`10 + 15 + 12 = 37` total), all duplicate-free (`listNoDup = true`).
   - Exact completeness (`mem_trianglesK5_iff`, `mem_fourCyclesK5_iff`, `mem_fiveCyclesK5_iff`) and dihedral orbit-uniqueness (`tri_unique_canonical`, `fourCycle_unique_canonical`, `fiveCycle_unique_canonical`).

---

## 2. Exported Theorem Inventory & Verbatim `#print axioms` Audit

Reproduce from `protocol_c_lean/` with `LEAN_PATH=.lake/build/lib/lean`:

```text
'ProtocolC.SpernerAndCycleCombinatorics.transitions1D_mod2' depends on axioms: [propext, Quot.sound]
'ProtocolC.SpernerAndCycleCombinatorics.sperner_1d_odd' depends on axioms: [propext, Quot.sound]
'ProtocolC.SpernerAndCycleCombinatorics.sperner_1d_exists' depends on axioms: [propext, Quot.sound]
'ProtocolC.SpernerAndCycleCombinatorics.sperner_1d_exists_oriented' depends on axioms: [propext]
'ProtocolC.SpernerAndCycleCombinatorics.sperner_1d_fin3_odd' depends on axioms: [propext, Quot.sound]
'ProtocolC.SpernerAndCycleCombinatorics.triDoorCount_mod2_eq_rainbow' does not depend on any axioms
'ProtocolC.SpernerAndCycleCombinatorics.sperner_2d_parity' depends on axioms: [propext, Quot.sound]
'ProtocolC.SpernerAndCycleCombinatorics.sperner_2d_odd' depends on axioms: [propext, Quot.sound]
'ProtocolC.SpernerAndCycleCombinatorics.sperner_2d_exists_rainbow' depends on axioms: [propext, Quot.sound]
'ProtocolC.SpernerAndCycleCombinatorics.handshaking_exact' depends on axioms: [propext, Quot.sound]
'ProtocolC.SpernerAndCycleCombinatorics.sum_deg_even' depends on axioms: [propext, Quot.sound]
'ProtocolC.SpernerAndCycleCombinatorics.odd_vertices_even' depends on axioms: [propext, Quot.sound]
'ProtocolC.SpernerAndCycleCombinatorics.exists_interior_odd_vertex' depends on axioms: [propext, Quot.sound]
'ProtocolC.SpernerAndCycleCombinatorics.exists_other_odd_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.SpernerAndCycleCombinatorics.deg2_walk_other_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.SpernerAndCycleCombinatorics.k5_simple_cycles_classification' depends on axioms: [propext]
'ProtocolC.SpernerAndCycleCombinatorics.mem_trianglesK5_iff' depends on axioms: [propext]
'ProtocolC.SpernerAndCycleCombinatorics.mem_fourCyclesK5_iff' depends on axioms: [propext]
'ProtocolC.SpernerAndCycleCombinatorics.mem_fiveCyclesK5_iff' depends on axioms: [propext]
'ProtocolC.SpernerAndCycleCombinatorics.tri_unique_canonical' depends on axioms: [propext]
'ProtocolC.SpernerAndCycleCombinatorics.fourCycle_unique_canonical' does not depend on any axioms
'ProtocolC.SpernerAndCycleCombinatorics.fiveCycle_unique_canonical' does not depend on any axioms
```

**Audit Check:** Every theorem satisfies `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` — and all 1D/2D Sperner, handshaking, and interior odd-vertex theorems are completely **constructive** (`[propext, Quot.sound]` or zero axioms; `0` `sorry`, `0` `native_decide`, `0` warnings).
