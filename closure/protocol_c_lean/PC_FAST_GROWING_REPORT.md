# Protocol C Pure-Lean Verification Report: `PC-FAST-GROWING` (`ProtocolC.FastGrowingAndHardyBridge`)

## 1. Executive Summary

`ProtocolC/FastGrowingAndHardyBridge.lean` extends `ProtocolC.CantorNormalFormAndHardyArith` and connects directly to `ProtocolC.CutEliminationComplexity` (`tower`, `elimAllCuts`, `ackA`) in **100% pure constructive Lean 4 (`v4.30.0-rc2`, ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`s, ZERO `Classical.choice`)** across all **56 exported theorems** (`#print axioms ⊆ {propext, Quot.sound}`).

| Metric | Value |
|---|---|
| Module | `ProtocolC.FastGrowingAndHardyBridge` ([ProtocolC/FastGrowingAndHardyBridge.lean](ProtocolC/FastGrowingAndHardyBridge.lean)) |
| Imports | `ProtocolC.CantorNormalFormAndHardyArith`, `ProtocolC.CutEliminationComplexity` (ZERO Mathlib) |
| Toolchain | Lean 4 `v4.30.0-rc2` |
| Total Lines | `745` |
| Exported Theorems | `56` (`100%` constructive) |
| Build Command | `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/FastGrowingAndHardyBridge.olean ProtocolC/FastGrowingAndHardyBridge.lean` |
| Compile Result | `COMPILE_EXIT=0` (`2.62s`, `0` errors, `0` warnings) |
| Peak RSS | `309.7 MB` (`< 450 MB`) |
| Axiom Audit | `AUDIT_EXIT=0`, `FORBIDDEN=0`, `CLASSICAL_CHOICE=0`, `NO_AXIOMS=7`, `PROPEXT=49`, `QUOT_SOUND=48` |

---

## 2. Formalized Sections & Theorem Inventory

### Section 0: Iteration Arithmetic Helpers — 14 theorems
- `iter_zero_eq`, `iter_succ_eq`, `iter_add_eq`, `iter_congr`, `iter_add_ge_of_ge_succ`, `iter_add_ge_of_ge_succ_all`, `iter_mono_arg_ge1`, `iter_strictMono_arg_ge1`, `iter_mono_steps_ge1`, `iter_strictMono_steps_ge1`, `iter_mono_arg_all`, `iter_strictMono_arg_all`, `iter_mono_steps_all`, `iter_mono_fn_all`.

### Section 1: Well-Founded Fast-Growing Hierarchies `fgh` & `fghPlus` on `CNF` (`< ε₀`) — 8 theorems
- Standard Löb–Wainer Fast-Growing Hierarchy `fgh := WellFounded.fix cnfLt_wf fghStep` (`fgh 0 n = n + 1`, `fgh (succ α) n = (fgh α)^[n] n`, `fgh λ n = fgh (fundSeq λ n) n`).
- Shifted `(n + 1)`-iterated Fast-Growing Hierarchy `fghPlus := WellFounded.fix cnfLt_wf fghPlusStep` matching our canonical `fundSeq` identically across all `< ε₀`.
- Exact unfolding equations: `fgh_zero`, `fgh_succ`, `fgh_limit`, `fghPlus_zero`, `fghPlus_succ`, `fghPlus_limit`, `fgh_nat_succ`, `fghPlus_nat_succ`.

### Section 2: Exact Closed Forms, Inflation & Strict Monotonicity — 15 theorems
- **`fgh_one`** (`fgh 1 n = 2 * n`), **`fgh_two`** (`fgh 2 n = n * 2 ^ n`).
- `tower_le_iter_fgh_two`, `tower_lt_iter_fgh_two`, **`fgh_three_ge_tower`** (`tower (n + 1) ≤ fgh 3 (n + 1)`), `tower_lt_fgh_three` (`2 ≤ n → tower n < fgh 3 n`).
- **`fgh_ge_succ`** (`∀ IsCNF α, 1 ≤ n → n + 1 ≤ fgh α n`), **`fghPlus_ge_succ`** (`∀ IsCNF α, ∀ n, n + 1 ≤ fghPlus α n`).
- **`fgh_nat_strictMono_n`**, `fghPlus_nat_strictMono_n`, `fghPlus_nat_mono_n`, `fgh_nat_lt_succ`.
- **`fgh_omega`** (`fgh cnfOmega n = fgh (cnfNat (n + 1)) n`), `fgh_omega_ge_diag` (`1 ≤ n → fgh n n ≤ fgh ω n`), `fgh_omega_gt_diag` (`2 ≤ n → fgh n n < fgh ω n`).

### Section 3: Exact Universal Hardy–Fast-Growing Bridge (ALL `IsCNF α < ε₀`) — 9 theorems
- `hardy_omegaPow_mul`: `hardy (.add α k .zero) n = iter (hardy (cnfOmegaPow α)) (k + 1) n` for all `IsCNF α`.
- **`hardy_omegaPow_eq_fghPlus`**: exact universal identity `hardy (cnfOmegaPow α) n = fghPlus α n` for **every** valid `CNF` ordinal `α < ε₀` and every `n : Nat`.
- Concrete low-level bridges: `hardy_omegaPow_zero`, `hardy_omegaPow_one`, `hardy_omegaPow_two`.
- Direct finite comparison & interleaving: `fgh_nat_le_fghPlus_nat`, `fgh_nat_le_hardy_omegaPow` (`fgh k n ≤ hardy (ω^k) n`), `fghPlus_zero_le_fgh_one_succ`, `fghPlus_one_le_fgh_two_succ`.

### Section 4: Cut-Elimination Tower & `ackA` Ordinal-Hierarchy Bounds — 10 theorems
- Direct `CutEliminationComplexity.ackA` bridges: `ackA_zero_eq_fgh`, `ackA_one_eq_fgh`, `ackA_two_le_fgh`, `ackA_three_le_fgh`.
- Concrete separation chain: `lt_1001_fgh_three_four`, `fgh_three_1001_lt_fgh_four_4`, `fgh_four_4_lt_fgh_omega_4`, and **`tower_1000_lt_fgh_chain`**:
  `tower 1000 < fgh (cnfNat 3) 1001 < fgh (cnfNat 4) 4 < fgh cnfOmega 4`.
- Direct cut-elimination ordinal bounds: **`hadwiger_cut_elim_lt_fgh_omega4`** and **`hadwiger_poly_cut_elim_lt_fgh_omega4`** (`∀ N < 2 ^ 156, elimAllCuts (2 ^ 186 * (N + 1) ^ 5) 20 < fgh cnfOmega 4`).

---

## 3. Verbatim `#print axioms` Audit (All 56 Theorems)

```text
'ProtocolC.FastGrowingAndHardyBridge.iter_zero_eq' does not depend on any axioms
'ProtocolC.FastGrowingAndHardyBridge.iter_succ_eq' does not depend on any axioms
'ProtocolC.FastGrowingAndHardyBridge.iter_add_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.iter_congr' depends on axioms: [propext]
'ProtocolC.FastGrowingAndHardyBridge.iter_add_ge_of_ge_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.iter_add_ge_of_ge_succ_all' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.iter_mono_arg_ge1' does not depend on any axioms
'ProtocolC.FastGrowingAndHardyBridge.iter_strictMono_arg_ge1' does not depend on any axioms
'ProtocolC.FastGrowingAndHardyBridge.iter_mono_steps_ge1' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.iter_strictMono_steps_ge1' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.iter_mono_arg_all' does not depend on any axioms
'ProtocolC.FastGrowingAndHardyBridge.iter_strictMono_arg_all' does not depend on any axioms
'ProtocolC.FastGrowingAndHardyBridge.iter_mono_steps_all' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.iter_mono_fn_all' does not depend on any axioms
'ProtocolC.FastGrowingAndHardyBridge.fgh_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_limit' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fghPlus_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fghPlus_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fghPlus_limit' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_nat_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fghPlus_nat_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_one' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_two' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.tower_le_iter_fgh_two' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.tower_lt_iter_fgh_two' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_three_ge_tower' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.tower_lt_fgh_three' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_ge_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fghPlus_ge_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_nat_strictMono_n' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fghPlus_nat_strictMono_n' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fghPlus_nat_mono_n' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_nat_lt_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_omega' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_omega_ge_diag' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_omega_gt_diag' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.hardy_omegaPow_mul' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.hardy_omegaPow_eq_fghPlus' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.hardy_omegaPow_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.hardy_omegaPow_one' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.hardy_omegaPow_two' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_nat_le_fghPlus_nat' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_nat_le_hardy_omegaPow' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fghPlus_zero_le_fgh_one_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fghPlus_one_le_fgh_two_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.ackA_zero_eq_fgh' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.ackA_one_eq_fgh' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.ackA_two_le_fgh' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.ackA_three_le_fgh' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.lt_1001_fgh_three_four' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_three_1001_lt_fgh_four_4' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.fgh_four_4_lt_fgh_omega_4' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.tower_1000_lt_fgh_chain' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.hadwiger_cut_elim_lt_fgh_omega4' depends on axioms: [propext, Quot.sound]
'ProtocolC.FastGrowingAndHardyBridge.hadwiger_poly_cut_elim_lt_fgh_omega4' depends on axioms: [propext, Quot.sound]
```
