# Protocol C Pure-Lean Verification Report: `PC-ORD-ARITH` (`ProtocolC.CantorNormalFormAndHardyArith`)

## 1. Executive Summary

`ProtocolC/CantorNormalFormAndHardyArith.lean` formally proves 100% constructive Cantor Normal Form (`CNF`) ordinal arithmetic below `ε₀`, Gentzen–Tait well-foundedness `cnfLt_wf` of `< ε₀`, standard ordinal addition (`cnfAdd`), commutative Hessenberg natural sum (`cnfNatSum`), `ω`-exponentiation (`cnfOmegaPow`), canonical fundamental sequences (`fundSeq α n`) with strict descent and monotonicity in `n`, and the well-founded Hardy fast-growing hierarchy (`hardy α n` via `WellFounded.fix cnfLt_wf`) in **100% pure `Init` Lean 4 (`v4.30.0-rc2`)** with **ZERO external imports**, **ZERO Mathlib**, **ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom `axiom`s**, and **ZERO `Classical.choice`** across all **68 exported theorems** (`#print axioms ⊆ {propext, Quot.sound}`).

| Metric | Value |
|---|---|
| Module | `ProtocolC.CantorNormalFormAndHardyArith` ([ProtocolC/CantorNormalFormAndHardyArith.lean](ProtocolC/CantorNormalFormAndHardyArith.lean)) |
| Toolchain | Lean 4 `v4.30.0-rc2` (`Init` only — zero imports) |
| Total Lines | `1,713` |
| Exported Theorems | `68` (`100%` constructive) |
| Build Command | `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/CantorNormalFormAndHardyArith.olean ProtocolC/CantorNormalFormAndHardyArith.lean` |
| Compile Result | `COMPILE_EXIT=0` (`5.58s`, `0` errors, `0` warnings) |
| Axiom Audit | `AUDIT_EXIT=0`, `FORBIDDEN=0`, `CLASSICAL_CHOICE=0`, `NO_AXIOMS=10`, `PROPEXT=58`, `QUOT_SOUND=49` |

---

## 2. Formalized Sections & Theorem Inventory

### Section 1: Cantor Normal Form Trees `CNF` (`< ε₀`), Strict Linear Order & Constructive Well-Foundedness — 20 theorems
- Inductive `CNF` (`zero`, `add e k rest` representing `ω^e · (k + 1) + rest`), `IsCNF`, computable `Decidable (IsCNF a)` (`leadExpLtBool_iff`, `isCNFBool_iff`), total lexicographic comparator `cnfCmp`, `cnfLt`, `cnfLe`.
- Linear order laws: `cnfCmp_refl`, `cnfCmp_eq_iff`, `cnfCmp_swap`, `cnfCmp_gt_iff`, **`cnfLt_irrefl`**, `cnfLt_asymm`, **`cnfLt_trans`**, **`cnfLt_trichotomy`**, `cnfLe_refl`, `cnfLe_of_lt`, `cnfLe_trans`, `cnfLt_of_le_of_lt`, `cnfLt_of_lt_of_le`, `cnfLe_zero_left`, `not_cnfLt_zero`, `leadExpLt_mono`.
- **Constructive `< ε₀` Well-Foundedness**: `cnfLt_acc_of_isCNF` and **`cnfLt_wf : WellFounded (fun a b => IsCNF a ∧ IsCNF b ∧ cnfLt a b)`** via Gentzen–Tait tower-accessibility `Acc` recursion with zero `Classical.choice`.

### Section 2: Exact `CNF` Addition, Hessenberg Natural Sum & `ω`-Exponentiation — 20 theorems
- `cnfNat`, `cnfOmegaPow`, `cnfOmega`, `cnfNat_isCNF`, `cnfOmegaPow_isCNF`, `cnfOmega_isCNF`, **`cnfOmegaPow_strict_mono`**, `cnfNat_lt_iff`.
- Standard ordinal addition `cnfAdd`: `cnfAdd_zero_left`, `cnfAdd_zero_right`, `cnfAdd_nat`, `leadExpLt_cnfAdd`, **`cnfAdd_preserves_isCNF`**, **`cnfAdd_assoc`**, **`cnfAdd_lt_right`**.
- Commutative Hessenberg natural sum `cnfNatSum`: `cnfNatSum_zero_left`, `cnfNatSum_zero_right`, **`cnfNatSum_comm`**, `leadExpLt_cnfNatSum`, **`cnfNatSum_preserves_isCNF`**, **`cnfNatSum_strict_mono_left`**, `cnfNatSum_strict_mono_right`, and **`cnf_add_le_natSum`** (`α + β ≤ α ⊕ β`).

### Section 3: Canonical Fundamental Sequences `fundSeq α n` & Strict Step Descent (`A2` Foundation) — 17 theorems
- Successor/limit classification `isSucc`, `isLimit`, predecessor `cnfPred` (`leadExpLt_cnfPred`, `cnfPred_preserves_isCNF`, `cnfPred_lt`, `cnfAdd_pred_one`).
- Canonical fundamental sequences `fundSeq`: `leadExpLt_of_cnfLt`, **`fundSeq_lt`** (`α[n] < α` for every limit `α` and `n : Nat`), `leadExpLt_fundSeq_omegaPow`, **`fundSeq_preserves_isCNF`**, and **`fundSeq_mono_n`** (`m ≤ n → α[m] ≤ α[n]`).
- Additive-normal compatibility `tailExpGe`: `tailExpGe_zero_left`, `tailExpGe_zero_right`, `tailExpGe_of_cnfLt_right`, `tailExpGe_nat_right`, `isSucc_cnfAdd`, `cnfPred_cnfAdd`, `isLimit_cnfAdd`, and **`fundSeq_cnfAdd`** (`(a + b)[n] = a + b[n]` under `tailExpGe a b`).

### Section 4: Well-Founded Hardy Hierarchy `hardy α n` — 11 theorems
- Constructive well-founded definition `hardy := WellFounded.fix cnfLt_wf hardyStep` (`0` `Classical.choice`).
- **`hardy_zero`** (`H_0(n) = n`), `hardy_succ` (`H_a(n) = H_{cnfPred a}(n + 1)`), `hardy_limit` (`H_a(n) = H_{a[n]}(n)`).
- **`hardy_nat`** (`H_k(n) = n + k`), **`hardy_omega`** (`H_ω(n) = 2 * n + 1`).
- **`hardy_add`** (`H_{a + b}(n) = H_a(H_b(n))` for every additive-normal pair `tailExpGe a b`), `hardy_add_nat` (`H_{a + k}(n) = H_a(n + k)` for every valid `a`), **`hardy_omega_add`** (`H_{ω + k}(n) = 2 * (n + k) + 1`).
- `hardy_omega_mul` (`H_{ω · (k + 1)}(n) = 2 ^ (k + 1) * (n + 1) - 1`), **`hardy_omega_sq_ge_pow2`** (`2 ^ n ≤ H_{ω^2}(n)`), and `hardy_ge_self` (`n ≤ H_a(n)`).

---

## 3. Verbatim `#print axioms` Audit (All 68 Theorems)

```text
'ProtocolC.CantorNormalFormAndHardyArith.cnfCmp_refl' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfCmp_eq_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfCmp_swap' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfCmp_gt_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfLt_irrefl' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfLt_asymm' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfLt_trans' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfLt_trichotomy' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfLe_refl' does not depend on any axioms
'ProtocolC.CantorNormalFormAndHardyArith.cnfLe_of_lt' does not depend on any axioms
'ProtocolC.CantorNormalFormAndHardyArith.cnfLe_trans' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfLt_of_le_of_lt' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfLt_of_lt_of_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfLe_zero_left' does not depend on any axioms
'ProtocolC.CantorNormalFormAndHardyArith.not_cnfLt_zero' does not depend on any axioms
'ProtocolC.CantorNormalFormAndHardyArith.leadExpLtBool_iff' depends on axioms: [propext]
'ProtocolC.CantorNormalFormAndHardyArith.isCNFBool_iff' depends on axioms: [propext]
'ProtocolC.CantorNormalFormAndHardyArith.leadExpLt_mono' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfLt_acc_of_isCNF' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfLt_wf' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfNat_isCNF' does not depend on any axioms
'ProtocolC.CantorNormalFormAndHardyArith.cnfOmegaPow_isCNF' does not depend on any axioms
'ProtocolC.CantorNormalFormAndHardyArith.cnfOmega_isCNF' does not depend on any axioms
'ProtocolC.CantorNormalFormAndHardyArith.cnfOmegaPow_strict_mono' depends on axioms: [propext]
'ProtocolC.CantorNormalFormAndHardyArith.cnfNat_lt_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfAdd_zero_left' does not depend on any axioms
'ProtocolC.CantorNormalFormAndHardyArith.cnfAdd_zero_right' does not depend on any axioms
'ProtocolC.CantorNormalFormAndHardyArith.cnfAdd_nat' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.leadExpLt_cnfAdd' does not depend on any axioms
'ProtocolC.CantorNormalFormAndHardyArith.cnfAdd_preserves_isCNF' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfAdd_assoc' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfAdd_lt_right' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfNatSum_zero_left' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfNatSum_zero_right' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfNatSum_comm' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.leadExpLt_cnfNatSum' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfNatSum_preserves_isCNF' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfNatSum_strict_mono_left' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfNatSum_strict_mono_right' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnf_add_le_natSum' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.leadExpLt_cnfPred' depends on axioms: [propext]
'ProtocolC.CantorNormalFormAndHardyArith.cnfPred_preserves_isCNF' depends on axioms: [propext]
'ProtocolC.CantorNormalFormAndHardyArith.cnfPred_lt' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfAdd_pred_one' depends on axioms: [propext]
'ProtocolC.CantorNormalFormAndHardyArith.leadExpLt_of_cnfLt' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.fundSeq_lt' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.leadExpLt_fundSeq_omegaPow' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.fundSeq_preserves_isCNF' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.fundSeq_mono_n' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.tailExpGe_zero_left' depends on axioms: [propext]
'ProtocolC.CantorNormalFormAndHardyArith.tailExpGe_zero_right' depends on axioms: [propext]
'ProtocolC.CantorNormalFormAndHardyArith.tailExpGe_of_cnfLt_right' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.tailExpGe_nat_right' depends on axioms: [propext]
'ProtocolC.CantorNormalFormAndHardyArith.isSucc_cnfAdd' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.cnfPred_cnfAdd' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.isLimit_cnfAdd' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.fundSeq_cnfAdd' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.hardy_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.hardy_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.hardy_limit' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.hardy_nat' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.hardy_omega' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.hardy_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.hardy_add_nat' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.hardy_omega_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.hardy_omega_mul' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.hardy_omega_sq_ge_pow2' depends on axioms: [propext, Quot.sound]
'ProtocolC.CantorNormalFormAndHardyArith.hardy_ge_self' depends on axioms: [propext, Quot.sound]
```
