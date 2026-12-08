# Protocol C — `PC-DECODER-ARITH` Completion Report (`ProtocolC/TargetIFormulaWitnessDecode.lean`)

**Module:** `ProtocolC/TargetIFormulaWitnessDecode.lean`  
**Toolchain:** Lean 4 `v4.30.0-rc2` (`Init` + `ProtocolC.TargetIFormula` + `ProtocolC.WitnessToGraphSizeBounds` + `ProtocolC.AlgebraicPlaneAndPolynomialArith` only — **zero Mathlib**)  
**Status:** **PASS — 25/25 public theorems kernel-verified**, `0` warnings, `0` errors, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` published axioms, `0` BOMs, `0` hardcoded paths.

---

## 1. Mission & Scope

Certify the complete pure-arithmetic decoding and semantic correctness of `ProtocolC.TargetCalculus.I_sat_arith u` without Mathlib:

1. **Exact Base-`k` / Base-5 Coloring Enumeration Bijection (`9` theorems):**
   - `extractDigit base c i := (c / base ^ i) % base`, `extractColor c i : Fin 5`, `encodeDigits`, `encodeColoring`.
   - Exact inverse proofs (`encodeDigits_lt`, `extractDigit_encodeDigits`, `encodeDigits_extractDigit`, `extractColor_encodeColoring`, `encodeColoring_lt`, `encodeColoring_extractColor`).
   - `hasColorDigit_implies_extractColor`: exact equivalence between `TargetCalculus.hasColorDigit` under `powerTable u n 5 cp cs` and `extractColor`.
   - `base5_enum_iff_not_fiveColorable` & `base5_enum_implies_not_fiveColorable`:
     `(∀ c < 5 ^ n, ∃ i j : Fin n, G.adj i j ∧ extractColor c i.val = extractColor c j.val) ↔ (∀ f : Fin n → Fin 5, ∃ i j : Fin n, G.adj i j ∧ f i = f j)`.
2. **Exact Homogeneous Horner Evaluation (`evalRatNum`), Decoded Graph `G` & `n ≥ 6` (`9` theorems):**
   - `horner_evalRatNum_exact`: links `TargetIFormula.coordOk` directly to `AlgebraicPlaneAndPolynomialArith.evalRatNum`, proving exact sign change `evalRatNum P a q < 0 < evalRatNum P (a + 2) q` with `|c_j| < h` and zero wraparound under `h * (h + 2) ^ m < T < q`.
   - `edgeNearbyRel_symm`, `decodedNearUnitGraph`, `i_sat_arith_implies_not_fiveColorable`: every `I_sat_arith u` witness defines a symmetric, irreflexive finite graph `G : FinGraph n` (`0 < n < u`) with `¬ FiveColorable G`.
   - `fiveColorable_of_le_five`, `min_vertices_ge_6` (`¬ FiveColorable G → 6 ≤ n`), and `i_sat_arith_n_ge_6` (`6 ≤ n ∧ n < u ∧ 15625 < u`).
3. **Concrete Positive & Negative Arithmetic Decoding Tests (`7` theorems, `0` `native_decide`):**
   - Negative test (`K_5`): `k5ProperCode = 2930 = 0 + 1*5 + 2*25 + 3*125 + 4*625 < 5^5 = 3125` gives a proper 5-coloring of `K_5` (`k5_code_digits_exact`, `k5_properly_fiveColorable_by_code_2930`).
   - Positive test 1 (`K_6`): constructive `pigeonhole_fin` + `k6_not_fiveColorable_and_base5_obstructed` (both `¬ FiveColorable (completeGraph 6)` and base-5 obstruction for all `c < 5^6`).
   - Positive test 2 (`K_4` base-3 enumeration): `not_kColorable_of_enumBool` + `k4_not_threeColorable_by_base3_enum` verified across all `3^4 = 81` codes by pure kernel `rfl`.
   - Positive test 3 (7-vertex Moser spindle): `moser_spindle_chromatic_four` (`¬ KColorable 3 moserSpindleGraph ∧ KColorable 4 moserSpindleGraph`).

---

## 2. Artifact Manifest & Build Metrics

| File (repo-relative under `protocol_c_lean/`) | Bytes | Lines | SHA-256 |
|---|---:|---:|---|
| `ProtocolC/TargetIFormulaWitnessDecode.lean` | 33,447 | 660 | `0d7c29046dc6e7945d2e149947d49b16180201c12edd885779f58800e5ba6e0a` |
| `.lake/build/lib/lean/ProtocolC/TargetIFormulaWitnessDecode.olean` | 1,836,384 | — | `c9a2f06c7c84a5ed231db488f43f697954693848374b0c5c69fb6f4d0788f4ba` |

**Cold Compile (`lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/TargetIFormulaWitnessDecode.olean ProtocolC/TargetIFormulaWitnessDecode.lean`):**
- Exit code: `0` | Warnings/errors: **`0`** | Wall-clock: **`7,026 ms` (`7.03 s`)** | Peak RSS: **`343.39 MB`** (`< 450 MB`).
- Hygiene: `bom: 0`, `sorry: 0`, `admit: 0`, `native_decide: 0`, `axiom: 0`, `unsafe: 0`, `Mathlib_import: 0`, `hardcoded_paths: 0`.

---

## 3. Verbatim `#print axioms` Summary (`25/25` Public Theorems, `AXIOMS_EXIT=0`)

```text
'ProtocolC.TargetIFormulaWitnessDecode.encodeDigits_lt' depends on axioms: [propext, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.extractDigit_encodeDigits' depends on axioms: [propext]
'ProtocolC.TargetIFormulaWitnessDecode.encodeDigits_extractDigit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.extractColor_encodeColoring' depends on axioms: [propext]
'ProtocolC.TargetIFormulaWitnessDecode.encodeColoring_lt' depends on axioms: [propext, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.encodeColoring_extractColor' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.hasColorDigit_implies_extractColor' depends on axioms: [propext, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.base5_enum_iff_not_fiveColorable' depends on axioms: [propext, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.base5_enum_implies_not_fiveColorable' depends on axioms: [propext, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.betaRel_eq_readCell' depends on axioms: [propext, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.coordPolyFrom_length' depends on axioms: [propext]
'ProtocolC.TargetIFormulaWitnessDecode.evalRatNum_cons' depends on axioms: [propext]
'ProtocolC.TargetIFormulaWitnessDecode.horner_evalRatNum_exact' depends on axioms: [propext, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.edgeNearbyRel_symm' does not depend on any axioms
'ProtocolC.TargetIFormulaWitnessDecode.i_sat_arith_implies_not_fiveColorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.fiveColorable_of_le_five' does not depend on any axioms
'ProtocolC.TargetIFormulaWitnessDecode.min_vertices_ge_6' depends on axioms: [propext, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.i_sat_arith_n_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.k5_code_digits_exact' does not depend on any axioms
'ProtocolC.TargetIFormulaWitnessDecode.k5_properly_fiveColorable_by_code_2930' does not depend on any axioms
'ProtocolC.TargetIFormulaWitnessDecode.pigeonhole_fin' depends on axioms: [propext, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.k6_not_fiveColorable_and_base5_obstructed' depends on axioms: [propext, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.not_kColorable_of_enumBool' depends on axioms: [propext, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.k4_not_threeColorable_by_base3_enum' depends on axioms: [propext, Quot.sound]
'ProtocolC.TargetIFormulaWitnessDecode.moser_spindle_chromatic_four' depends on axioms: [propext, Quot.sound]
```

**Zero** published axioms, **zero** custom axioms, **zero** `sorryAx`, **zero** `Lean.ofReduceBool`.
