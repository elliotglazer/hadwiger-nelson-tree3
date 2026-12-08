# Protocol C — `PC-CUT-COMPLEXITY` Completion Report (`ProtocolC/CutEliminationComplexity.lean`)

**Module:** `ProtocolC/CutEliminationComplexity.lean`  
**Toolchain:** Lean 4 `v4.30.0-rc2` (`Init` + `ProtocolC.CalculusConversion` only — **zero Mathlib**)  
**Status:** **PASS — 38/38 public theorems kernel-verified**, `0` warnings, `0` errors, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` hardcoded paths.

---

## 1. Mission & Scope

Formally verify the hyperexponential `tower` / `iterExp` cut-elimination complexity calculus, Gentzen–Tait cut-rank reduction bounds, and Grzegorczyk–Ackermann fast-growing hierarchy domination (`tower 1000 < A_3 1002 < A_3 1005 < A_4 1005 ≤ A_7198 158386`) inside pure Lean 4:

1. **Complete `tower` & `iterExp` Absorption Algebra (`Section 2` / `Lemma 8.2`):**
   - Exact algebraic laws: `iterExp_zero`, `iterExp_succ`, `iterExp_succ_right`, `iterExp_add`, `iterExp_lt_succ`, `iterExp_strictMono_left`, `iterExp_mono_left`, `iterExp_mono_both`, `iterExp_tower_eq`.
   - Arithmetic absorption: `add_le_pow2_max` (`a + b ≤ 2 ^ (max a b + 1)`), `mul_lt_pow2_add` (`a * b < 2 ^ (a + b)`), `mul_le_pow2_add`, `two_mul_le_pow2_of_ge_two`.
   - Tower absorption: `pow_le_tower_add_two` (`2 ≤ k → p ≤ tower k → (tower k) ^ p ≤ tower (k + 2)`) and `poly_le_tower_succ` (`2 ≤ k → a, b, d < tower k → a * (tower k) ^ d + b ≤ tower (k + 2)`).
2. **Gentzen–Tait Cut-Rank Reduction Complexity (`Theorems 2.1–2.2`):**
   - `ProofMeasure := (height, cutRank)`, single-step `reduceRank ⟨h, r + 1⟩ = ⟨2 ^ h, r⟩`, and full cut-elimination `elimAllCuts h r`.
   - `elimAllCuts_eq_iterExp` (`elimAllCuts h r = iterExp r h`), `reduceRank_iter` (`iter reduceRank r ⟨h, r⟩ = ⟨elimAllCuts h r, 0⟩`), `elimAllCuts_mono`, `elimAllCuts_tower_bound` (`h ≤ tower k → elimAllCuts h r ≤ tower (k + r)`).
   - `hadwiger_cut_elim_headroom` (`h ≤ tower 5 → r ≤ 20 → elimAllCuts h r ≤ tower 25 ∧ tower 25 < tower 1000 ∧ 1000 - 25 = 975`) and `hadwiger_poly_cut_elim_tower27` (`N < 2^156 → elimAllCuts (2^186 * (N+1)^5) 20 ≤ tower 27 < tower 1000`).
3. **Grzegorczyk–Ackermann Fast-Growing Hierarchy (`ackA k n`) & `tower 1000 < A_7198(158386)`:**
   - Exact alignment with Friedman (2001, *JCT-A* 95:102–144) and `ProtocolC.FriedmanBridge` / `ProtocolC.ThreeLetterCombBridge`: `ackA 0 n = n + 1`, `ackA 1 n = 2 * n`, `ackA 2 n = 2 ^ n`, `ackA 3 n = tower n`, `tower_le_ackA3`.
   - Constructive monotonicity in both arguments (`ackA_strictMono_right`, `ackA_mono_right`, `ackA_gt_arg`, `ackA_mono_left_succ`, `ackA_mono_left`) and strict level separation `ackA_three_lt_four` (`∀ n ≥ 3, ackA 3 n < ackA 4 n`).
   - `tower_1000_lt_A_7198_158386`: proves `tower 1000 < ackA 3 1002 < ackA 3 1005 < ackA 4 1005 ≤ ackA 7198 158386` (purely constructively using only `[propext, Quot.sound]`, zero `Classical.choice`!).

---

## 2. Artifact Manifest & Build Metrics

| File (repo-relative under `protocol_c_lean/`) | Bytes | Lines | SHA-256 |
|---|---:|---:|---|
| `ProtocolC/CutEliminationComplexity.lean` | 21,343 | 501 | `6573e25fdd799c870f09874e259b0d91f1b018c29b1bd0069b5558e92811eaea` |
| `.lake/build/lib/lean/ProtocolC/CutEliminationComplexity.olean` | 568,848 | — | `3eb7d00cf97ba7a153958ad046fbefd7a0fe1d7e748e93db55317f952cfa73ff` |

**Cold Compile Measurement (`lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/CutEliminationComplexity.olean ProtocolC/CutEliminationComplexity.lean`):**
- Exit code: `0`
- Warnings / errors: **`0`** (`stdout = 0 B`, `stderr = 0 B`)
- Wall-clock time: **`2,204 ms` (`2.20 s`)**
- Peak working set (RAM): **`303.16 MB`** (`< 400 MB` budget, `96.8 MB` headroom)

**Source Hygiene Audit:**
- `sorry`: `0` | `admit`: `0` | `native_decide`: `0` | `axiom`: `0` | `unsafe`: `0` | `Mathlib` imports: `0` | hardcoded paths: `0`.

---

## 3. Verified Theorem Inventory & `#print axioms` Audit

All **38 public theorems** passed `#print axioms` (`AXIOMS_EXIT=0`): **10/38 depend on zero axioms**, **27/38 depend constructively on `[propext]` or `[propext, Quot.sound]`**, and **1/38** (`hadwiger_poly_cut_elim_tower27`) additionally inherits `Classical.choice` from `CalculusConversion.theorem_8_3_base_lt_tower5`:

| Group | Theorems | Axioms |
|---|---|---|
| `iterExp` & `tower` algebra (`15`) | `iterExp_zero`, `iterExp_succ`, `iterExp_succ_right`, `iterExp_add`, `iterExp_lt_succ`, `iterExp_strictMono_left`, `iterExp_mono_left`, `iterExp_mono_both`, `iterExp_tower_eq`, `add_le_pow2_max`, `mul_lt_pow2_add`, `mul_le_pow2_add`, `two_mul_le_pow2_of_ge_two`, `pow_le_tower_add_two`, `poly_le_tower_succ` | `[]` (`2`), `[propext]` (`3`), `[propext, Quot.sound]` (`10`) |
| Gentzen–Tait cut elimination (`7`) | `elimAllCuts_eq_iterExp`, `iter_succ_right`, `reduceRank_iter`, `elimAllCuts_mono`, `elimAllCuts_tower_bound`, `hadwiger_cut_elim_headroom`, `hadwiger_poly_cut_elim_tower27` | `[]` (`2`), `[propext]` (`2`), `[propext, Quot.sound]` (`2`), `[propext, Classical.choice, Quot.sound]` (`1`) |
| Grzegorczyk–Ackermann `ackA` (`16`) | `ackA_zero`, `ackA_one`, `ackA_two`, `ackA_three`, `tower_le_ackA3`, `ackA_succ_succ`, `ackA_at_zero`, `ackA_at_one`, `ackA_at_two`, `ackA_strictMono_right`, `ackA_mono_right`, `ackA_gt_arg`, `ackA_mono_left_succ`, `ackA_mono_left`, `ackA_three_lt_four`, `tower_1000_lt_A_7198_158386` | `[]` (`6`), `[propext, Quot.sound]` (`10`) |

---

## 4. Standalone Replay Commands

From `protocol_c_lean/` (with `CalculusConversion.olean` built under `.lake/build/lib/lean/ProtocolC/`):

```powershell
$env:LEAN_PATH = ".lake\build\lib\lean"
lean -j 1 -R . -o .lake\build\lib\lean\ProtocolC\CutEliminationComplexity.olean ProtocolC\CutEliminationComplexity.lean
```

Axiom audit replay:

```powershell
$env:LEAN_PATH = ".lake\build\lib\lean"
@'
import ProtocolC.CutEliminationComplexity
open ProtocolC.CutEliminationComplexity
#print axioms pow_le_tower_add_two
#print axioms poly_le_tower_succ
#print axioms elimAllCuts_tower_bound
#print axioms hadwiger_cut_elim_headroom
#print axioms ackA_mono_left
#print axioms tower_1000_lt_A_7198_158386
'@ | lean -R . --stdin
```
