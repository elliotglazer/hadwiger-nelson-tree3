# Protocol C Verification Report (`PC-DE-GREY-ROTATED`)

## Module Summary

- **Module:** `ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3`
- **Source File:** `ProtocolC/DeGreyRotatedHexAndForcedMonoSqrt3.lean`
- **Compiled Artifact:** `.lake/build/lib/lean/ProtocolC/DeGreyRotatedHexAndForcedMonoSqrt3.olean`
- **Toolchain:** Lean `v4.30.0-rc2` (`Init` + `ProtocolC.DeGrey31VertexCoreAndHexCluster` + `ProtocolC.AlgebraicUnitDistanceCertificate` only; zero external libraries)
- **Lines / Bytes:** `714` lines / `38,173` bytes (`UTF-8`, no BOM)
- **SHA-256:** `34317851505032F68CEA1292525D5CEED36BB74C76021992D9145D070690D123`
- **Public Declarations:** `28` public theorems + `14` public definitions
- **Standalone Build:** `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/DeGreyRotatedHexAndForcedMonoSqrt3.olean ProtocolC/DeGreyRotatedHexAndForcedMonoSqrt3.lean`
  - **Exit Code:** `0` (`0` errors, `0` warnings)
  - **Wall Time:** `7.405 s`
  - **Peak Working Set RSS:** `358.7 MB` (`< 450 MB` cap)

---

## Mathematical & Formal Scope

Breaks the `parityColor4` escape hatch of `ProtocolC.DeGrey31VertexCoreAndHexCluster` constructively via exact biquadratic rotations of the 19-vertex hexagonal cluster `H_19`:

1. **Exact `Biquad311` (`(1/12)ℤ[√3, √11]²`) Embedding & Moser-Angle Rotation (`cos θ = 5/6, sin θ = √11/6`):**
   - `eisenToBiquad311_sqDist_eq`: exact identity `Biquad311.sqDist (eisenToBiquad311 u) (eisenToBiquad311 v) = ⟨144 * eisenNorm (eisenSub u v), 0, 0, 0⟩`.
   - `h19Biquad_all_42_edges_unit`: certifies all `42` unit edges of `H_19` at exact squared distance `⟨144, 0, 0, 0⟩ = 12²`.
   - `rotMoserBiquad_origin`, `rotMoserBiquad_eisen_sqDist`: exact origin-fixing `× 36` squared-distance scaling (`⟨5184 * eisenNorm (eisenSub u v), 0, 0, 0⟩`, unit `sqDist = 72² = 5184`).
   - `rotMoserBiquad_norm3_unit_bridges`: certifies all `6` norm-`3` (`√3`-shell) vertices `h19Vertex (7 + j)` connect to their Moser-rotated images at exact unit squared distance `⟨5184, 0, 0, 0⟩` (`|v - rot_θ(v)|² = 3 · 2(1 - 5/6) = 1`).

2. **Exact `Biquad35` (`(1/16)ℤ[√3, √5]²`) Rotation (`cos φ = 7/8, sin φ = √15/8`) & 37-Vertex Unit-Distance Graph `G_37 = H_19 ∪ rot_φ(H_19)`:**
   - `eisenToBiquad35_sqDist_eq`, `rotPhiBiquad35_sqDist_eq`: exact isometry proofs yielding `biquad35SqDist = ⟨256 * eisenNorm (eisenSub u v), 0, 0, 0⟩` (unit `sqDist = ⟨256, 0, 0, 0⟩ = 16²`, `√3` `sqDist = ⟨768, 0, 0, 0⟩ = 3 · 16²`).
   - `rotPhiBiquad35_norm4_unit_bridges`: certifies all `6` norm-`4` corners `h19Vertex (13 + j)` connect to their `rot_φ`-rotated images at exact unit squared distance `⟨256, 0, 0, 0⟩` (`|v - rot_φ(v)|² = 4 · 2(1 - 7/8) = 1`).
   - `eisenToBiquad35_inj`, `rotPhiBiquad35_inj`, `eisenToBiquad35_ne_rotPhiBiquad35_of_ne_zero`, `g37Vertex_injective`: proves all `37` vertices of `G_37` are pairwise distinct in `(1/16)ℤ[√3, √5]²` (sharing only the origin `g37_shared_origin`).
   - `g37BridgeEdges_length` (`6`), `g37_6_bridge_edges_unit`, `g37Edges_length` (`90 = 42 + 42 + 6`), `g37_all_90_edges_unit`, `g37_edges_irrefl`, and certified `g37UnitGraph : ExactUnitGraph Biquad35 37`.
   - `g37_not_2_colorable`, `g37_3_colorable`, `g37_4_colorable`, `g37_chrom_number_eq_3`: exact chromatic number `χ(G_37) = 3`.

3. **Master 37-Vertex 4-Color Obstruction (Constructive Elimination of the `parityColor4` Escape Hatch):**
   - `rotatedH19_37_every_4col_has_wheel_sqrt3_density`: in **every** proper 4-coloring `c : Fin 37 → Fin 4` of `G_37`, the norm-4 corner unit bridges eliminate the `parityColor4` escape hatch, forcing at least one of the `14` embedded `H_7` wheels (`7` unrotated + `7` rotated) to have `≥ 2` monochromatic `√3`-pairs on its 6-rim (`≥ 1/3` rim `√3`-density).
   - `rotatedH19_37_every_4col_has_mono_sqrt3` & `rotatedH19_37_every_4col_has_distinct_mono_sqrt3`: in **every** proper 4-coloring `c : Fin 37 → Fin 4` of `G_37`, there exist two distinct vertices `u ≠ v : Fin 37` at **exact algebraic squared distance `⟨768, 0, 0, 0⟩ = 3 · 16²` (`dist = √3`)** receiving the same color (`c u = c v`).

---

## Static Hygiene Audit

| Check | Result |
| --- | --- |
| UTF-8 BOM (`ProtocolC/DeGreyRotatedHexAndForcedMonoSqrt3.lean`) | `False` (`0` BOM bytes) |
| `sorry` / `admit` occurrences | `0` |
| `native_decide` occurrences | `0` |
| Custom `axiom` declarations | `0` |
| `unsafe` declarations | `0` |
| `Mathlib` references | `0` |
| Hardcoded local paths | `0` |
| Compiler warnings | `0` |

---

## Axiom Audit (`#print axioms`, 28/28 Public Theorems)

- **Audit Exit Code:** `0`
- **Constructivity Breakdown:** `28 / 28` (**100% constructive**, `⊆ {propext, Quot.sound}`):
  - `2` theorems with `0` axioms (`rotMoserBiquad_origin`, `h19FindIdx_h19Vertex`)
  - `26` theorems depending strictly on `[propext, Quot.sound]`
  - `0` theorems using `Classical.choice`
  - `0` theorems using `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`

### Verbatim `#print axioms` Transcript

```text
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.eisenToBiquad311_sqDist_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.h19Biquad_all_42_edges_unit' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.rotMoserBiquad_origin' does not depend on any axioms
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.rotMoserBiquad_eisen_sqDist' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.rotMoserBiquad_norm3_unit_bridges' depends on axioms: [propext,
 Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.eisenToBiquad35_sqDist_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.rotPhiBiquad35_sqDist_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.rotPhiBiquad35_norm4_unit_bridges' depends on axioms: [propext,
 Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.eisenToBiquad35_inj' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.rotPhiBiquad35_inj' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.eisenToBiquad35_ne_rotPhiBiquad35_of_ne_zero' depends on axioms: [propext,
 Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.g37Vertex_embUnrot' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.g37Vertex_embRot' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.g37Vertex_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.g37_shared_origin' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.g37BridgeEdges_length' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.g37_6_bridge_edges_unit' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.g37Edges_length' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.g37_all_90_edges_unit' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.g37_edges_irrefl' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.g37_not_2_colorable' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.g37_3_colorable' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.g37_4_colorable' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.g37_chrom_number_eq_3' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.h19FindIdx_h19Vertex' does not depend on any axioms
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.rotatedH19_37_every_4col_has_wheel_sqrt3_density' depends on axioms: [propext,
 Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.rotatedH19_37_every_4col_has_mono_sqrt3' depends on axioms: [propext,
 Quot.sound]
'ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3.rotatedH19_37_every_4col_has_distinct_mono_sqrt3' depends on axioms: [propext,
 Quot.sound]
```
