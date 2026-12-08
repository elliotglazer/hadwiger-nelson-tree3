# `PC-PA-CODE` Report — `ProtocolC/FiniteSequenceCodingAndPA.lean`

## Overview

`ProtocolC/FiniteSequenceCodingAndPA.lean` ([FiniteSequenceCodingAndPA.lean](ProtocolC/FiniteSequenceCodingAndPA.lean)) is a standalone, **100% constructive pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — zero Mathlib, zero external imports)** formalization of the finite sequence coding, base-2 visible-prefix invariance, Bézout / Chinese Remainder Theorem, and `Δ₀` bounded least-witness primitives (`STD-01`..`STD-06` and `R2` Phases 14–15).

## Build & Verification Metrics

| Metric | Result |
| --- | --- |
| Source file | [ProtocolC/FiniteSequenceCodingAndPA.lean](ProtocolC/FiniteSequenceCodingAndPA.lean) (`1,216` lines) |
| Toolchain | Lean 4 `v4.30.0-rc2` (`Init` only; zero `import` statements) |
| Direct compile time | `2.45s` (`EXIT=0`, `0` errors, `0` warnings) |
| Exported theorems | `109` proved theorems + `3` computable witness/decidability builders (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`s) |
| Axiom footprint (`#print axioms`) | **100% constructive (`112/112`)**: every declaration `⊆ {propext, Quot.sound}` (**`0` `Classical.choice`**!) |

### Reproducible Build & Audit Commands (Repo-Relative)

```bash
# Direct single-file compilation (no Mathlib, < 400 MB RAM):
LEAN_PATH=.lake/build/lib/lean lean -o .lake/build/lib/lean/ProtocolC/FiniteSequenceCodingAndPA.olean ProtocolC/FiniteSequenceCodingAndPA.lean
```

```powershell
# PowerShell equivalent:
$env:LEAN_PATH = ".lake\build\lib\lean"
lean -o ".lake\build\lib\lean\ProtocolC\FiniteSequenceCodingAndPA.olean" "ProtocolC\FiniteSequenceCodingAndPA.lean"
```

## Formalized Sections & Exported Theorems (`109` Theorems + `3` Constructive Builders)

### Section 1: Cantor Pairing, `Int ↔ Nat` ZigZag, & Packed vs. Balanced `k`-Tuple Bijections (`75` Theorems)
- **Triangular numbers & Cantor pairing (`17` theorems)**:
  - `tri_zero`, `two_dvd_mul_succ`, `two_mul_tri`, `tri_succ`, `tri_mono`, `tri_strictMono`, `le_tri`, `lt_tri_succ`
  - `findDiagAux_spec`, `findDiag_spec`, `diag_unique` (structural diagonal finder)
  - `unpair_pair`, `pair_unpair`, `pair_inj`, `le_pair_left`, `le_pair_right`, `lt_pair_right_succ`
- **ZigZag `Int ↔ Nat` bijection (`4` theorems)**:
  - `unZigZag_zigZag`, `zigZag_unZigZag`, `zigZag_inj`, `unZigZag_inj`
- **Right-nested `packK` vs. balanced-tree `balK` bijections for `k ∈ {3, 4, 5, 6, 7, 8}` (`54` theorems — `9` per arity)**:
  - For each `K ∈ {3, 4, 5, 6, 7, 8}`: `unpackK_packK`, `packK_unpackK`, `packK_injective`, `unbalK_balK`, `balK_unbalK`, `balK_injective`, `packToBalK_packK`, `balToPackK_packToBalK`, `packToBalK_balToPackK`

### Section 2: Base-2 `word_digit` Arithmetic & Visible-Prefix Invariance (`14` Theorems)
- `pow2Sum_add_one`, `pow2Sum_eq` (`∑_{i=0}^{n-1} 2^i = 2^n - 1`), `lt_two_pow_self`
- `bit_lt_two`, `bit_eq_zero_or_one`, `bit_eq_zero_of_lt_pow2`
- `prefixMod_lt`, `prefixMod_eq_self` (`w < 2^h → prefixMod w h = w`)
- `bit_of_mul_two_add`, `bit_div_two`
- `bit_prefixMod_eq` (`j < h → bit (prefixMod w h) j = bit w j`)
- `mod_pow2_succ`, `prefixMod_eq_iff_bits_eq` (`w₁ % 2^h = w₂ % 2^h ↔ ∀ j < h, bit w₁ j = bit w₂ j`)
- `word_eq_of_all_bits_eq` (`(∀ j, bit w₁ j = bit w₂ j) → w₁ = w₂`)

### Section 3: Constructive `List Nat ↔ Nat` Coding & Bézout / CRT (`14` Theorems)
- **Sequence coding (`5` theorems)**:
  - `decodeList_zero`, `decodeList_succ`, `decodeList_encodeList`, `encodeList_decodeList`, `encodeList_injective`
- **Constructive Extended GCD, Bézout, & Two-Modulus CRT (`9` theorems)**:
  - `extGcd_spec`, `bezout` (`Coprime m n → ∃ a b : Int, a * m + b * n = 1`)
  - `int_emod_eq_of_sub_eq_mul`, `int_emod_emod_mul_right`, `int_emod_emod_mul_left`
  - `crt_two` (`m > 0 → n > 0 → Coprime m n → ∀ r₁ r₂, ∃ x < m * n, x % m = r₁ % m ∧ x % n = r₂ % n`)
  - `mul_dvd_of_coprime_dvd`, `dvd_sub_of_mod_eq`, `crt_two_unique`

### Section 4: Constructive `Δ₀` Bounded Least-Witness Search & Quantifier Decidability (`6` Theorems + `3` Builders)
- `firstTrue_some_spec`, `firstTrue_none_spec`
- `bounded_least_witness`: `(∃ x < n, P x = true) → ∃ x < n, P x = true ∧ ∀ y < x, P y = false`
- `bounded_least_witness_unique`
- `boundedExistsBool_iff`, `boundedForallBool_iff`
- Constructive Type-level builders: `leastWitness`, `bounded_decidable_exists`, `bounded_decidable_forall`

## Verbatim `#print axioms` Audit (`112/112` Constructive — `0` `Classical.choice`)

```text
'ProtocolC.FiniteSequenceCodingAndPA.tri_zero' does not depend on any axioms
'ProtocolC.FiniteSequenceCodingAndPA.two_dvd_mul_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.two_mul_tri' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.tri_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.tri_mono' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.tri_strictMono' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.le_tri' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.lt_tri_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.findDiagAux_spec' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.findDiag_spec' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.diag_unique' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unpair_pair' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pair_unpair' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pair_inj' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.le_pair_left' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.le_pair_right' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.lt_pair_right_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unZigZag_zigZag' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.zigZag_unZigZag' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.zigZag_inj' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unZigZag_inj' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unpack3_pack3' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pack3_unpack3' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pack3_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unbal3_bal3' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bal3_unbal3' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bal3_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.packToBal3_pack3' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.balToPack3_packToBal3' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.packToBal3_balToPack3' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unpack4_pack4' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pack4_unpack4' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pack4_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unbal4_bal4' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bal4_unbal4' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bal4_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.packToBal4_pack4' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.balToPack4_packToBal4' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.packToBal4_balToPack4' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unpack5_pack5' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pack5_unpack5' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pack5_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unbal5_bal5' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bal5_unbal5' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bal5_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.packToBal5_pack5' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.balToPack5_packToBal5' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.packToBal5_balToPack5' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unpack6_pack6' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pack6_unpack6' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pack6_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unbal6_bal6' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bal6_unbal6' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bal6_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.packToBal6_pack6' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.balToPack6_packToBal6' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.packToBal6_balToPack6' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unpack7_pack7' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pack7_unpack7' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pack7_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unbal7_bal7' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bal7_unbal7' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bal7_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.packToBal7_pack7' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.balToPack7_packToBal7' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.packToBal7_balToPack7' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unpack8_pack8' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pack8_unpack8' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pack8_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.unbal8_bal8' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bal8_unbal8' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bal8_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.packToBal8_pack8' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.balToPack8_packToBal8' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.packToBal8_balToPack8' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pow2Sum_add_one' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.pow2Sum_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.lt_two_pow_self' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bit_lt_two' does not depend on any axioms
'ProtocolC.FiniteSequenceCodingAndPA.bit_eq_zero_or_one' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bit_eq_zero_of_lt_pow2' depends on axioms: [propext]
'ProtocolC.FiniteSequenceCodingAndPA.prefixMod_lt' does not depend on any axioms
'ProtocolC.FiniteSequenceCodingAndPA.prefixMod_eq_self' depends on axioms: [propext]
'ProtocolC.FiniteSequenceCodingAndPA.bit_of_mul_two_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bit_div_two' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bit_prefixMod_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.mod_pow2_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.prefixMod_eq_iff_bits_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.word_eq_of_all_bits_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.decodeList_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.decodeList_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.decodeList_encodeList' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.encodeList_decodeList' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.encodeList_injective' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.extGcd_spec' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bezout' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.int_emod_eq_of_sub_eq_mul' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.int_emod_emod_mul_right' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.int_emod_emod_mul_left' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.crt_two' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.mul_dvd_of_coprime_dvd' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.dvd_sub_of_mod_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.crt_two_unique' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.firstTrue_some_spec' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.firstTrue_none_spec' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bounded_least_witness' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bounded_least_witness_unique' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.boundedExistsBool_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.boundedForallBool_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.leastWitness' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bounded_decidable_exists' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteSequenceCodingAndPA.bounded_decidable_forall' depends on axioms: [propext, Quot.sound]
```
