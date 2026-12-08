# Protocol C (`PC-DE-GREY-M31`) Report: Exact `H_19` (`N(z) ≤ 4`), 31-Vertex `H_31` (`N(z) ≤ 7`), `H_19` Distance Spectrum Census, & 4-Color Parity Rigidity in `ℤ[ω]`

## 1. Mission & Clean-Room Verification Summary

`PC-DE-GREY-M31` formally constructs and certifies the 19-vertex radius-2 Eisenstein ball `H_19`, the 31-vertex radius-`√7` hexagonal core `H_31` (`M_31`), the complete `H_19` distance spectrum census (`{1, √3, 2, √7, 3, 2√3, √13, 4}`), and de Grey's 4-color `√3`-obstruction & parity rigidity theorems in **pure Lean 4 (`v4.30.0-rc2`)** using ONLY `Init` + `ProtocolC.DeGreyWheelAndEisensteinColoring` + `ProtocolC.GolombAndDeGreyCores` (**ZERO Mathlib**, **ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO UTF-8 BOMs**, **ZERO hardcoded paths**):

- **Owned Deliverables:**
  - `ProtocolC/DeGrey31VertexCoreAndHexCluster.lean` (`699` lines, UTF-8 no BOM, SHA-256 `698f2ba0c8e0c350eb190ab26095a1051f7ff28b246ca6bbc0e664556db727ad`, `38` public theorems, `10` definitions)
  - `.lake/build/lib/lean/ProtocolC/DeGrey31VertexCoreAndHexCluster.olean` (compiled standalone via `lean.exe -o`)
  - `PC_DE_GREY_M31_REPORT.md` (this report)
- **Clean-Room Standalone Build Results:**
  - Command:
    ```powershell
    $env:LEAN_PATH = ".lake\build\lib\lean"
    lean -j 1 -R . -o .lake\build\lib\lean\ProtocolC\DeGrey31VertexCoreAndHexCluster.olean ProtocolC\DeGrey31VertexCoreAndHexCluster.lean
    ```
  - **Exit Code:** `0` (`0` errors, `0` warnings)
  - **Wall Time:** `18.945 s`
  - **Peak Working Set RAM:** `377.7 MB` (**PASS**, strictly `< 450 MB`)
- **Static & Axiom Hygiene Audit:**
  - `BOM=False`, `0` `sorry` / `admit`, `0` `native_decide`, `0` `axiom`, `0` `unsafe`, `0` Mathlib, `0` hardcoded paths
  - **38 / 38 public theorems** audited via `#print axioms`: **19 / 38** depend on **zero axioms**, **36 / 38** are purely constructive (`⊆ {propext, Quot.sound}`), and **38 / 38** strictly satisfy `⊆ {propext, Classical.choice, Quot.sound}`.

---

## 2. Formalized Theorems (`namespace ProtocolC.DeGrey31VertexCoreAndHexCluster`)

### Part 1 — Exact `H_19`, `H_31` (`M_31`), Embedded Wheels & Chromatic Numbers (`20` theorems)
- **`H_19` (`N(z) ≤ 4`, `19` vertices, `42` unit edges, `7` embedded `H_7` wheels):**
  - `h19Vertex_injective`, `h19Vertex_norm_le_4`, `h19Vertex_norm_set` (`N ∈ {0, 1, 3, 4}`), `h19UnitEdges_length` (`42`), `h19_all_42_edges_unit`, `h19_seven_wheels_closed`.
- **`H_31` (`N(z) ≤ 7`, `31` vertices = `H_19` + `12` norm-7 shell vertices, `72` unit edges, `13` embedded `H_7` wheels):**
  - `h31Vertex_injective`, `h31Vertex_norm_le_7`, `h31_norm7_shell_exact`, `h31UnitEdges_length` (`72`), `h31_all_72_edges_unit`, `h31_thirteen_wheels_closed`.
- **Exact Chromatic Numbers:**
  - `χ(H_19) = 3`: `h19_not_2_colorable`, `h19_3_colorable`, `h19_4_colorable`.
  - `χ(H_31) = 3`: `h31_not_2_colorable`, `h31_3_colorable`.
  - `χ(H_19 ⊔ Moser) = 4` (`26` vertices, `53` unit edges): `h19Moser26Edges_length`, `h19Moser26_not_3_colorable`, `h19Moser26_4_colorable`.

### Part 2 — Canonical `√3`-Free Parity 4-Coloring & 4-Color Rigidity on `H_19` / `H_31` (`7` theorems)
- `parityColor4 ⟨a, b⟩ = 2 * (a mod 2) + (b mod 2)` on all of `ℤ[ω]`:
  - `parityColor4_proper` (proper 4-coloring of all of `ℤ[ω]`)
  - `parityColor4_no_mono_sqrt3` (`0` monochromatic `√3`-pairs)
  - `parityColor4_all_diam2_mono` (`100%` monochromatic distance-2 pairs).
- `cycle6_3col_no_mono_sqrt3_tri`: avoiding monochromatic equilateral `√3`-triangles on an `H_7` rim forces either all `3` opposite diameter-2 pairs equal OR `countSamePairs sqrt3RimPairs r = 2` exactly.
- `h19_4col_seven_wheels_forcing`: all `7` `H_7` wheels in `H_19` simultaneously satisfy the de Grey dichotomy (`≥ 21` wheel-rim monochromatic non-edge pairs).
- `h31_4col_thirteen_wheels_forcing`: all `13` `H_7` wheels in `H_31` simultaneously satisfy the de Grey dichotomy (`≥ 39` wheel-rim monochromatic non-edge pairs).
- `h19_4col_forces_sqrt3_or_parity_rigidity`: EVERY proper 4-coloring of `H_19` EITHER contains `≥ 2` monochromatic `√3`-pairs on some `H_7` rim (`≥ 1/3` rim `√3`-density), OR is rigidly equal to `π ∘ parityColor4` on ALL `19` vertices with ALL `6` outer norm-4 corners sharing the hub color `c ⟨0, 0⟩`.

### Part 3 — Exact `H_19` Distance Spectrum Census (`11` theorems, ALL zero axioms!)
- `h19_total_unordered_pairs` (`171 = 19 * 18 / 2`).
- Exact pair counts at every squared norm (`{1, 3, 4, 7, 9, 12, 13, 16}` ↔ `{1, √3, 2, √7, 3, 2√3, √13, 4}`):
  - `h19_spectrum_norm_1 = 42`, `h19_spectrum_norm_3 = 30`, `h19_spectrum_norm_4 = 27`, `h19_spectrum_norm_7 = 36`, `h19_spectrum_norm_9 = 12`, `h19_spectrum_norm_12 = 9`, `h19_spectrum_norm_13 = 12`, `h19_spectrum_norm_16 = 3`.
- `h19_spectrum_sum` (`42 + 30 + 27 + 36 + 12 + 9 + 12 + 3 = 171`).
- `h19_distance_spectrum_exhaustive`: every distinct pair in `H_19` has squared norm in `{1, 3, 4, 7, 9, 12, 13, 16}`.

---

## 3. Verbatim `#print axioms` Audit (`38 / 38` Public Theorems, `AUDIT_EXIT=0`)

```text
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19Vertex_injective' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19Vertex_norm_le_4' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19Vertex_norm_set' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19UnitEdges_length' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_all_42_edges_unit' depends on axioms: [propext]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_seven_wheels_closed' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h31Vertex_injective' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h31Vertex_norm_le_7' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h31_norm7_shell_exact' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h31UnitEdges_length' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h31_all_72_edges_unit' depends on axioms: [propext]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h31_thirteen_wheels_closed' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_not_2_colorable' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_3_colorable' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_4_colorable' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h31_not_2_colorable' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h31_3_colorable' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19Moser26Edges_length' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19Moser26_not_3_colorable' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19Moser26_4_colorable' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.parityColor4_proper' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.parityColor4_no_mono_sqrt3' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.parityColor4_all_diam2_mono' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.cycle6_3col_no_mono_sqrt3_tri' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_4col_seven_wheels_forcing' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h31_4col_thirteen_wheels_forcing' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_4col_forces_sqrt3_or_parity_rigidity' depends on axioms: [propext, Quot.sound]
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_total_unordered_pairs' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_spectrum_norm_1' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_spectrum_norm_3' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_spectrum_norm_4' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_spectrum_norm_7' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_spectrum_norm_9' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_spectrum_norm_12' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_spectrum_norm_13' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_spectrum_norm_16' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_spectrum_sum' does not depend on any axioms
'ProtocolC.DeGrey31VertexCoreAndHexCluster.h19_distance_spectrum_exhaustive' does not depend on any axioms
```
