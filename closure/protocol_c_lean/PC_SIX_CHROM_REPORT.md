# Protocol C (`PC-SIX-CHROM`) Report: Formal Lean 4 Proofs of 12-Site `P_same(1/2) ≤ 4/9` Averaging, Cauchy–Schwarz Pair Bounds, Mycielski/Hajós Stepping & 5-Color Spindle Chains

## 1. Mission & Clean-Room Verification Summary

`PC-SIX-CHROM` formally proves finite-averaging, chromatic-stepping, and 5-color spindle-chain obstruction theorems in **pure Lean 4 (`v4.30.0-rc2`)** using ONLY `Init` + `ProtocolC.MoserSpindleAndThreeCover` + `ProtocolC.GolombAndDeGreyCores` (**ZERO Mathlib**, **ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO UTF-8 BOMs**, **ZERO hardcoded paths**):

- **Owned Deliverables:**
  - `ProtocolC/SixChromaticObstructionsAndPairAverages.lean` (`1,240` lines, UTF-8 no BOM, SHA-256 `b21aa6046e00bab4ec82778e78eba1113ea7104176cc6668642e2bfc87b54874`, `42` public theorems, `3` private helpers, `21` definitions/structures)
  - `.lake/build/lib/lean/ProtocolC/SixChromaticObstructionsAndPairAverages.olean` (compiled standalone via `lean.exe -o`)
  - `PC_SIX_CHROM_REPORT.md` (this report)
- **Clean-Room Standalone Build Results:**
  - Single-thread (`-j 1`):
    ```powershell
    $env:LEAN_PATH = ".lake\build\lib\lean"
    lean -j 1 -R . -o .lake\build\lib\lean\ProtocolC\SixChromaticObstructionsAndPairAverages.olean ProtocolC\SixChromaticObstructionsAndPairAverages.lean
    ```
    - **Exit Code:** `0` (`0` errors, `0` warnings)
    - **Wall Time:** `8.494 s` (`4.721 s` multi-threaded)
    - **Peak Working Set RAM:** `393.6 MB` (**PASS**, strictly `< 450 MB`)
- **Static & Axiom Hygiene Audit:**
  - `BOM=False`, `0` `sorry` / `admit`, `0` `native_decide`, `0` `axiom`, `0` `unsafe`, `0` Mathlib, `0` hardcoded paths
  - **42 / 42 public theorems** audited via `#print axioms`: **41 / 42** are purely constructive (`⊆ {propext, Quot.sound}`, including `3` with zero axioms), and **42 / 42** strictly satisfy `⊆ {propext, Classical.choice, Quot.sound}`.

---

## 2. Formalized Theorems (`namespace ProtocolC.SixChromaticObstructionsAndPairAverages`)

### Part 1 — Exact 12-Site `P_same(1/2) ≤ 4/9` Finite-Averaging & Cauchy–Schwarz Bounds (`19` theorems)
- **Exact 6-Site & 12-Site `P_same ≤ 4/9` Theorems (arbitrary color type `α` with `DecidableEq`, zero brute force):**
  - `countSamePairs_append`, `block6TargetPairs_length` (`9`), `sites12TargetPairs_length` (`18`)
  - `block6_samePairs_le_four`: on the exact `(1/2)ℤ[√3]²` 6-site block (`unit edges (0,2), (0,5), (2,5), (3,5)`, `9` cross-pairs), every proper coloring satisfies `countSamePairs ≤ 4`.
  - `sites12_samePairs_le_eight`: on the canonical 12-site configuration (`8` unit edges, `18` target pairs), every proper coloring satisfies `countSamePairs ≤ 8`.
  - `sites12_p_same_le_four_ninths`: exact rational cross-multiplied form `9 * countSamePairs sites12TargetPairs col ≤ 4 * sites12TargetPairs.length`.
  - Sharpness: `sharp12Color_proper` and `sites12_four_ninths_sharp` (`9 * 8 = 4 * 18`).
- **Pure-`Nat` Cauchy–Schwarz & Monochromatic-Pair Lower Bounds:**
  - `two_mul_le_sq_add_sq`, `two_mul_sum_le_sumSq_add_mul_sq`
  - `cauchy_schwarz_nat : ∀ k, sumNat f k * sumNat f k ≤ k * sumSqNat f k`
  - `five_coloring_cauchy_schwarz : sumNat c 5 = N → N * N ≤ 5 * sumSqNat c 5`
  - `sumNat_add`, `sumNat_congr`, `sumNat_ite_eq_one`, `sum_classSize_eq`, `two_mul_monoUnordered_add_N_eq_sumSq`
  - `k_coloring_mono_unordered_pairs_ge : N * N ≤ k * (2 * monoUnorderedPairs col N + N)`
  - `five_coloring_mono_unordered_pairs_ge : N * N ≤ 5 * (2 * monoUnorderedPairs col N + N)`.

### Part 2 — Constructive Mycielski & Hajós Chromatic Stepping Lemmas (`15` theorems)
- **Mycielski Construction `mycielski G : FinGraph (2 * n + 1)`:**
  - `skipColor_inj`
  - `mycielski_triangle_free : IsTriangleFree G → IsTriangleFree (mycielski G)`
  - `mycielski_chromatic_step : ¬ IsGColorable G k → ¬ IsGColorable (mycielski G) (k + 1)`
  - `mycielski_colorable_succ : IsGColorable G k → IsGColorable (mycielski G) (k + 1)`
  - Base `K_2` (`graphK2_triangle_free`, `graphK2_not_1_colorable`, `graphK2_2_colorable`) and iterated tower `iterMycielski_properties`:
    - `grotzsch_11_triangleFree_chi4` (`11` vertices, triangle-free, `χ = 4`)
    - `mycielski_23_triangleFree_chi5` (`23` vertices, triangle-free, `χ = 5`)
    - `mycielski_47_triangleFree_chi6` (`47` vertices, triangle-free, `χ = 6`)
    - `exists_triangleFree_chi_eq` (triangle-free graph of exact chromatic number `k + 2` for every `k`).
- **Hajós Join & Hub Amalgamation:**
  - `hajosJoin_not_k_colorable : ¬ IsGColorable G1 k → ¬ IsGColorable G2 k → ¬ IsGColorable (hajosJoin G1 G2) k`
  - `hubEmb_zero`, `hubAmalg_joint_forcing` (joint simultaneous forcing across `m` hub-glued branches).

### Part 3 — 5-Color Spindle Chain & Dichromatic-Pair Forcing (`8` theorems)
- `moser_5col_at_most_one_missing_color`: every properly 5-colored Moser spindle occupies `≥ 4` of the `5` colors (direct corollary of `MoserSpindleAndThreeCover.spindle_18_flags_cover_all`).
- `moser_5col_hub_tip_diff`: at least one outer tip (`3` or `6`) differs from hub `0`.
- `liftFin5_lt5`, `mono_pair_is_non_edge`: every monochromatic pair under a proper coloring is a non-unit-distance pair.
- `moser7_5col_forced_mono_nonedges`: every proper 5-coloring of `M_7` forces `≥ 2` monochromatic non-unit-distance pairs.
- `twinSpindle13_5col_forcing`: directly on `GolombAndDeGreyCores.doubleMoser13Edges` (`M_13`), proves upper/lower tip diversity, `≥ 4`-color occupancy, and `≥ 11` forced monochromatic non-unit-distance pairs.
- `mSpindleStar_5col_forcing`: for any `m` Moser spindles sharing hub `0` (`6 * m + 1` vertices), proves per-spindle `≥ 4`-color occupancy, `≥ m` non-hub outer tips, and `(6*m+1)^2 ≤ 5 * (2 * monoUnorderedPairs + (6*m+1))`.
- `mSpindleEdgeFan_5col_forcing`: for any `m` Moser spindles sharing base edge `(0, 1)` (`5 * m + 2` vertices), proves per-spindle `≥ 4`-color occupancy, `≥ m` non-hub outer tips, and `(5*m+2)^2 ≤ 5 * (2 * monoUnorderedPairs + (5*m+2))`.

---

## 3. Verbatim `#print axioms` Audit (`42 / 42` Public Theorems, `AUDIT_EXIT=0`)

```text
'ProtocolC.SixChromaticObstructionsAndPairAverages.countSamePairs_append' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.block6TargetPairs_length' depends on axioms: [propext]
'ProtocolC.SixChromaticObstructionsAndPairAverages.block6_samePairs_le_four' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.sites12TargetPairs_length' depends on axioms: [propext]
'ProtocolC.SixChromaticObstructionsAndPairAverages.sites12_samePairs_le_eight' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.sites12_p_same_le_four_ninths' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.sharp12Color_proper' depends on axioms: [propext]
'ProtocolC.SixChromaticObstructionsAndPairAverages.sites12_four_ninths_sharp' depends on axioms: [propext]
'ProtocolC.SixChromaticObstructionsAndPairAverages.two_mul_le_sq_add_sq' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.two_mul_sum_le_sumSq_add_mul_sq' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.cauchy_schwarz_nat' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.five_coloring_cauchy_schwarz' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.sumNat_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.sumNat_congr' does not depend on any axioms
'ProtocolC.SixChromaticObstructionsAndPairAverages.sumNat_ite_eq_one' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.sum_classSize_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.two_mul_monoUnordered_add_N_eq_sumSq' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.k_coloring_mono_unordered_pairs_ge' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.five_coloring_mono_unordered_pairs_ge' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.skipColor_inj' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.mycielski_triangle_free' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.mycielski_chromatic_step' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.mycielski_colorable_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.graphK2_triangle_free' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.graphK2_not_1_colorable' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.graphK2_2_colorable' depends on axioms: [propext]
'ProtocolC.SixChromaticObstructionsAndPairAverages.iterMycielski_properties' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.grotzsch_11_triangleFree_chi4' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.mycielski_23_triangleFree_chi5' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.mycielski_47_triangleFree_chi6' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.exists_triangleFree_chi_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.hajosJoin_not_k_colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.hubEmb_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.hubAmalg_joint_forcing' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.moser_5col_at_most_one_missing_color' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.moser_5col_hub_tip_diff' depends on axioms: [propext]
'ProtocolC.SixChromaticObstructionsAndPairAverages.liftFin5_lt5' does not depend on any axioms
'ProtocolC.SixChromaticObstructionsAndPairAverages.mono_pair_is_non_edge' does not depend on any axioms
'ProtocolC.SixChromaticObstructionsAndPairAverages.moser7_5col_forced_mono_nonedges' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.twinSpindle13_5col_forcing' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.mSpindleStar_5col_forcing' depends on axioms: [propext, Quot.sound]
'ProtocolC.SixChromaticObstructionsAndPairAverages.mSpindleEdgeFan_5col_forcing' depends on axioms: [propext, Quot.sound]
```
