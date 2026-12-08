# Protocol C — `PC-DIVMOD-POW2-RW` Report: Constructive, Literal `checkDomain`-Certified `TargetCalculus.RWProof` DivMod, Powers of 2 & 5, Bit/Base-5 Extraction & Word-Distinctness Library

- **Module:** `ProtocolC/DivModPow2AndBitOpsRW.lean` (`562` lines, `30,032` bytes, `0` errors, `0` warnings)
- **Declaration Counts:** **`15` public theorems** (+ `5` private helper lemmas = `20` theorems) + **`24` computable `CertRW` combinators / specs / benchmarks**
- **Toolchain:** Lean `v4.30.0-rc2` (`Init` + `ProtocolC.PrimitiveRecursiveEvalRW` ONLY — **ZERO Mathlib**)
- **Build Command:** `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/DivModPow2AndBitOpsRW.olean ProtocolC/DivModPow2AndBitOpsRW.lean`
- **Build Time (`-j 1`):** **`5.681 s`**
- **Peak RSS (`-j 1`):** **`359.96 MB`** (strictly `< 450 MB` budget!)
- **Lexical Audit (`audit_lean_axioms_and_native_decide.py`):** `0` `native_decide`, `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `unsafe`, `0` `implemented_by`, `0` `extern`, `0` `ofReduceBool`, `0` `trustCompiler`.

---

## Part 1: Literal `CertRW` Combinators & Proved Constructive `rwLen` Upper Bounds

Every combinator builds an actual, literal `TargetCalculus.RWProof` with `checkDomain = true` (ZERO proxy cost):

| Combinator | Certified Sequent | Proved Constructive `rwLen` Upper Bound |
|---|---|---|
| `certEvalDivMod a b hb` | `[numTerm a = numTerm b * numTerm (a / b) + numTerm (a % b) ∧ a % b < b]` | `≤ 10000 * (a + b + 1)³` |
| `certEvalDivModRight a b hb` | `[numTerm a = numTerm (a / b) * numTerm b + numTerm (a % b) ∧ a % b < b]` | `≤ 10000 * (a + b + 1)³` |
| `certEvalPow base k` | `[powTerm base k = numTerm (base ^ k)]` | `≤ 7000 * (k + 1)² * (base^k + base + 1) * (base^k + 1) * (base + 2)` |
| `certEvalPow2 k` | `[powTerm 2 k = numTerm (2 ^ k)]` | `≤ 28000 * (k + 1)² * (2^k + 3) * (2^k + 1)` |
| `certEvalPow5 k` | `[powTerm 5 k = numTerm (5 ^ k)]` | `≤ 49000 * (k + 1)² * (5^k + 6) * (5^k + 1)` |
| `certEvalBit x i` | `[powTerm 2 i = 2^i ∧ x = (x/2^i)·2^i + x%2^i ∧ x%2^i < 2^i ∧ x/2^i = 2·q + bitAt x i ∧ bitAt x i < 2]` | composed via `certEvalPow2` + `certEvalDivModRight` + `certEvalDivMod` |
| `certEvalDigit5 c i` | `[powTerm 5 i = 5^i ∧ c = 5^i·(c/5^i) + c%5^i ∧ c%5^i < 5^i ∧ c/5^i = 5·q + digit5At c i ∧ digit5At c i < 5]` | composed via `certEvalPow5` + `2 × certEvalDivMod` |
| `certBitDistinct x y i h` | `[bitSpecForm x i ∧ bitSpecForm y i ∧ bitAt x i ≠ bitAt y i ∧ x ≠ y]` | composed via `2 × certEvalBit` + `2 × certNumeralNe` |
| `certDigit5Distinct c1 c2 i h` | `[digit5SpecForm c1 i ∧ digit5SpecForm c2 i ∧ digit5At c1 i ≠ digit5At c2 i ∧ c1 ≠ c2]` | composed via `2 × certEvalDigit5` + `2 × certNumeralNe` |

Standard-model `(ℕ, 𝒫(ℕ))` soundness theorems proved: `certEvalDivMod_sound`, `certEvalPow_sound`, `certBitDistinct_sound`.

---

## Part 2: Concrete Live `#eval rwLen` Benchmarks (`all_divmod_bit_benchmarks_certified`)

> **Scope Discipline:** Every `#eval rwLen` value below is the exact character length of an isolated literal `TargetCalculus.RWProof` witness (verified `checkDomain = true` in `all_divmod_bit_benchmarks_certified`), strictly separate from any end-to-end `TREE(3)` bound.

| Benchmark | Certified Arithmetic Statement | Live `#eval rwLen` | `checkDomain` |
|---|---|---:|:---:|
| `bench_divmod_29_5` | `29 = 5 * 5 + 4 ∧ 4 < 5` | `88,988` | **TRUE** |
| `bench_pow2_4` | `powTerm 2 4 = 16` | `64,938` | **TRUE** |
| `bench_pow5_3` | `powTerm 5 3 = 125` | `1,010,965` | **TRUE** |
| `bench_bit_13_2` | `bit 13 2 = 1` (`2^2 = 4`, `13 = 3 * 4 + 1`, `3 = 2 * 1 + 1`, `1 < 2`) | `58,521` | **TRUE** |
| `bench_digit5_2930_3` | `digit5 2930 3 = 3` (`5^3 = 125`, `2930 = 125 * 23 + 55`, `23 = 5 * 4 + 3`, `3 < 5`) | `446,869,375` | **TRUE** |
| `bench_bit_distinct_13_9_2` | `bit 13 2 = 1 ≠ 0 = bit 9 2` and `13 ≠ 9` | `130,974` | **TRUE** |

---

## Part 3: Verbatim `#print axioms` Breakdown (All 24 Audited Exports)

All 24 audited exports depend strictly on `⊆ {propext, Classical.choice, Quot.sound}`:

```text
'ProtocolC.DivModPow2AndBitOpsRW.divModSpecForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.divModRightSpecForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certEvalDivMod' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certEvalDivMod_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certEvalDivModRight' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certEvalDivModRight_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certEvalDivMod_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.termLen_powTerm' depends on axioms: [propext, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certEvalPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certEvalPow_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certEvalPow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certEvalPow2_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certEvalPow5' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certEvalPow5_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certEvalPow_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.bitSpecForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certEvalBit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.digit5SpecForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certEvalDigit5' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.bitDistinctSpecForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certBitDistinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certBitDistinct_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.certDigit5Distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DivModPow2AndBitOpsRW.all_divmod_bit_benchmarks_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
```
