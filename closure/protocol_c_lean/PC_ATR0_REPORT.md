# Protocol C — `PC-ATR0` Report (`ProtocolC/ATR0Calibration.lean`)

## Summary

`ProtocolC/ATR0Calibration.lean` formally verifies the proof-theoretic subsystem calibration of **Theorem 8.5** (`sec_f1_f4_assembly_and_tree3.md`, Section 8.4), the deterministic $\omega$-stage relative-jump hierarchy (**Lemma 5.3–5.4**, **Lemma 5.10(1)**, **Theorem 8.5(i)**), the exact **C8** weighted-collision arithmetic (**Lemma 5.9**, **Theorem 5.11**), and the **99-obligation zero-BI track ledger** (**Table 8.1**) in **pure Lean 4 (`v4.30.0-rc2`)** using ONLY `Init` + `ProtocolC.TargetCalculus`.

- **Source file:** `ProtocolC/ATR0Calibration.lean` (`971` lines, `45,316` bytes, UTF-8 without BOM)
- **SHA-256:** `6cbe6935d64aeffe0698b18f29c0e507ff5d3a531598aac4da735d012fa7ed17`
- **Build command:** `lean --root=. -j 1 -o .lake/build/lib/lean/ProtocolC/ATR0Calibration.olean ProtocolC/ATR0Calibration.lean` (`LEAN_PATH=.lake/build/lib/lean`)
- **Build result:** `EXIT=0`, `0` errors, `0` warnings, `25.934s`, `.olean` = `4,114,312` bytes
- **Hygiene:** `0` Mathlib imports, `0` `sorry`/`admit` in code, `0` `native_decide`, `0` custom axioms, `0` `unsafe`, `0` BOMs, `0` hardcoded paths

## Formalized Results (46 Public Theorems)

### 1. Formal Proof-Theoretic Subsystem Predicates on `RWProof` & `NatDed`
- **Predicates & rule counters:** `isFirstOrderForm`, `isFirstOrderNNF`, `rwBICount`, `rwSecondOrderCount`, `rwIsPurePA`, `rwIsACA0`, `rwIsNaturalOrderPi12BI` (`checkDomain`), `natDedBarCount`, `natDedSecondOrderCount`, `natDedIsPurePA`, `natDedIsACA0`, `natDedIsNaturalOrderPi12BI`.
- **Inclusions & monotonicity:**
  - `checkDomain_conclusion_noShadow`, `rwBICount_le_secondOrderCount`
  - `rw_purePA_implies_ACA0`, `rw_ACA0_implies_naturalOrderBI`
  - `natDedBarCount_le_secondOrderCount`, `natDed_purePA_implies_ACA0`, `natDed_ACA0_implies_naturalOrderBI`
- **Unconditional cut / modus-ponens & weakening preservation:**
  - `rw_isPurePA_cut`, `rw_isACA0_cut`, `rw_isNaturalOrderPi12BI_cut`, `rw_isACA0_wk`, `rw_isNaturalOrderPi12BI_wk`
  - `natDed_isPurePA_apply`, `natDed_isACA0_apply`, `natDed_isNaturalOrderPi12BI_apply`
- **Non-vacuity & strict separation witnesses:**
  - `rw_purePA_nonempty`, `rw_ACA0_strictly_extends_purePA`, `rw_naturalOrderBI_strictly_extends_ACA0`
  - `natDed_purePA_nonempty`, `natDed_ACA0_strictly_extends_purePA`, `natDed_naturalOrderBI_strictly_extends_ACA0`

### 2. $\mathsf{ATR}_0$ Deterministic $\omega$-Stage Relative-Jump Hierarchy (Theorem 8.5(i), Lemma 5.4(4), Lemma 5.10(1))
- **Structures & definitions:** `StageSet`, `JumpTable`, `JumpStep`, `finiteStagePrefix`, `ValidStagePrefix`, `mkArithJumpStep`.
- **Theorems:**
  - `finiteStagePrefix_length`, `finiteStagePrefix_getElem`
  - `jumpTable_inv_all`, `jumpTable_transition_all`
  - `atr0_finiteStagePrefix_exists`: pure $\omega$-recursion constructs a `ValidStagePrefix J t` for every `t : Nat` with zero bar induction
  - `jumpTable_shift`: `JumpTable (JumpTable base step a) step b = JumpTable base step (a + b)`
  - `atr0_backbone_composes_without_BI`: composing an `ACA₀`-compatible refutation backbone with `JumpTable` derives the target with zero $\Pi^1_1$-BI and zero $\Pi^1_2$-BI
  - `concrete_omega_jump_prefix_sound`: concrete predicate-tower instantiation on `Nat → Prop`

### 3. Exact C8 Weighted-Collision Arithmetic (Lemma 5.9) & 99-Obligation Track Ledger (Table 8.1)
- **C8 integer inequalities & identity:**
  - `c8_eps_kap_implies_lost_weight_lt_one_sixteenth` (`512 * (epsNum * denK + kapNum * denE) < denE * denK` $\implies$ `16 * errNum < M * (denE * denK)`)
  - `c8_lost_weight_single_den`, `c8_lost_weight_expansion_identity`
  - `c8_cauchy_algebraic_identity`: `(s - e)^2 - (1 + s)(s - 1 - 2e) = (1 + e)^2` in `Int`
  - `c8_cauchy_quadratic_ineq`: `(1 + s)(s - 1 - 2e) ≤ (s - e)^2`
  - `c8_off_diagonal_lower_bound` (`> 5M / (8d)`), `c8_fejer_upper_bound` (`< M / (4d)`)
  - `c8_weighted_collision_contradiction`: strict contradiction `5M > 2M` in elementary arithmetic (zero $\Pi^1_1$-BI)
  - `c8_shift_unique_mask_bound` (`4 * (rTildeNum + epsNum) < den → rNum ≤ rTildeNum + epsNum → 4 * rNum < den`)
- **Kernel-verified 99-obligation track ledger (`rfl`, zero axioms):**
  - `trackLedger99_total_eq_99` (`99`), `trackLedger99_c1_c4_eq_9` (`9`), `trackLedger99_aca0_eq_98` (`98`), `trackLedger99_quant_bi_eq_1` (`1`, `C4-01` only), `trackLedger99_c5_c9_zero_bi` (`0`), `trackLedger99_all_atr0_compatible` (`true`), `trackLedger99_all_natural_order_bi_compatible` (`true`), `trackLedger99_partition` (`98 + 1 = 99`).

## `#print axioms` Verification

Every single one of the 46 public theorems was audited via `lean --root=. -j 1 --stdin`:
- **10 theorems** (`jumpTable_inv_all`, `jumpTable_transition_all`, and all 8 `trackLedger99_*` theorems): `does not depend on any axioms` (`∅`)
- **2 theorems** (`finiteStagePrefix_length`, `jumpTable_shift`): `[propext]`
- **34 remaining theorems**: `[propext, Quot.sound]`
- **Global axiom closure:** strictly `⊆ {propext, Quot.sound}` (`0` `Classical.choice`, `0` custom axioms, `0` `Lean.ofReduceBool`, `0` `sorryAx`).
