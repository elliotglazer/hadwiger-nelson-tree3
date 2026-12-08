# Protocol C Order-Translation & Classical DNE Bridge Report (`PC-ORD`)

**Date:** 2026-12-07  
**Toolchain:** `leanprover/lean4:v4.30.0-rc2` (`Init` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`)  
**Compiled Module:** [`ProtocolC/DirectWitnessOrderTranslation.lean`](ProtocolC/DirectWitnessOrderTranslation.lean)  
**Build Command:** `lean ProtocolC/DirectWitnessOrderTranslation.lean -o .lake/build/lib/lean/ProtocolC/DirectWitnessOrderTranslation.olean` (with `LEAN_PATH=.lake/build/lib/lean`)  
**Build Result:** **PASS (`EXIT 0`, `12.67 s`, `0` errors, `0` warnings)**

---

## 1. Executive Summary

`PC-ORD` eliminates the external Python attestation for `tree3_direct_witness_order_translation.py` (Theorem 8.1(iii): `3,357` native lines, `41,610,886` unshared characters, `< 2^26`) by formally proving inside pure Lean 4 (`Init` only, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`):

1. **Exact Syntactic & Semantic Order-Lowering Bridge (`lowerLt 41` ↔ `recoverLt 41`)**:
   - Proves `asciiLen_lowerLt`: `asciiLen (lowerLt gap f) = ltAsciiLen f + (2 * gap + 7) * ltCount f`.
   - Proves `ltCount_exists_u_I_lt : ltCount exists_u_I_lt = 113` (`12,934 + 89 × 113 = 22,991` ASCII chars) in O(1) kernel time.
   - Defines `recoverLt` mirroring `tree3_direct_witness_order_translation.py :: recover`, proving exact round-trip invertibility `recoverLt_lowerLt`, injectivity `lowerLt_injective`, and `recoverLt_exists_u_I_form : recoverLt 41 exists_u_I_form = some exists_u_I_lt`, plus the three-way semantic equivalence `exists_u_I_three_way_equiv` (`holdsLt env exists_u_I_lt ↔ holds env exists_u_I_form ↔ ∃ u, I_sat_arith u`).
2. **Constructive Structural Order-Translation Derivation Inside `TargetCalculus.NatDed`**:
   - Formalizes `natDedOrderArrows` (exact Lean 4 counterpart of `tree3_direct_witness_order_translation.py :: arrows`) and instantiates it with `ORDER = V(83)`, `X = v(43)`, `Y = v(44)`, `G = v(41)` to construct the genuine closed derivation `natDed_exists_u_I_order_translation : NatDed [] (.allSet 83 (.imp (pairOrderLaw 83) (.and (.imp exists_u_I_form ordered_exists_u_I) (.imp ordered_exists_u_I exists_u_I_form))))`.
3. **Classical Double-Negation Elimination & Refutation-to-Direct-Witness Closure in BOTH `NatDed` and `RWProof`**:
   - **`NatDed`**: `natDed_dne`, `natDed_dne_closed`, `natDed_not_succ_zero_eq_zero`, `natDed_of_neg_imp_bot`, `natDed_refutation_to_exists_u_I`, and `natDed_refutation_implies_arith`.
   - **`RWProof` (one-sided Tait / Rathjen–Weiermann calculus)**:
     - `rwProof_dne`: definitional zero-cost DNE (`rwProof_dne_rwLen : rwLen (rwProof_dne p) = rwLen p`, `0` chars overhead, preserves `checkDomain`).
     - `rwProof_cut_right`: exact single-cut elimination with `rwLen = rwLen p + rwLen pDual + 2 * nnfLen A + nnfLen B + 12` and `checkDomain` preservation.
     - Built-in closed `RWProof` refutations `rwProof_not_bot0` (`rwLen = 18`) and `rwProof_not_succ_zero_eq_zero` (`rwLen ≤ 200`, `checkDomain` proved).
     - Generalized `checkDomain`-preserving Tait tautology `rw_taut` for EVERY `NNFForm` with explicit cubic length bound `rw_taut_empty_rwLen_cubic` (`≤ 48 * (nnfLen f + 2)^3`), giving `rw_taut_exists_u_I_rwLen_lt_pow50 : rwLen (rw_taut (nnf exists_u_I_form .pos) []) < 2^50`.
     - `rwProof_of_neg_imp_bot` and `rwProof_refutation_to_exists_u_I`: converts any closed `checkDomain` `RWProof` of `¬ exists_u_I_form → (s(0) = 0)` into a closed `checkDomain` `RWProof [nnf exists_u_I_form .pos]` with `rwLen < rwLen pImp + 2^51` (`≤ tower 1000` whenever `rwLen pImp ≤ tower 999`) and unconditionally implies `∃ u, I_sat_arith u`.
4. **Exact `< 2^26` Order-Translation Symbol Bound & `< tower 5` RW Headroom**:
   - `ordTransUnsharedChars_lt_pow26`: `41,610,886 < 2^26` (zero axioms).
   - `ordTrans_oneSided_lt_tower5`: any closed order-translation derivation with `1 ≤ S ≤ 41,610,886`, `C + 14 < 2^7`, `W + 64 < 2^16` satisfies `oneSidedBound S C W < 2^422 < 2^1000 < tower 5 < tower 1000`.
   - `ordTrans_a3_rw_lt_pow182`: under `CalculusConversion.L_RW_A3` with `N_src ≤ 41,610,886` and `a3Scale < 2^24`, compiled RW length `< 2^182 < tower 5`.

---

## 2. Exported Theorem & Construction Inventory

| Section | Symbol | Statement / Role |
| :--- | :--- | :--- |
| §1 | `asciiLen_lowerLt` | `asciiLen (lowerLt gap f) = ltAsciiLen f + (2 * gap + 7) * ltCount f` |
| §1 | `ltCount_exists_u_I_lt` | `ltCount exists_u_I_lt = 113` |
| §1 | `exists_u_I_lt_expansion_exact` | `12934` → `22991` via `113` `<`-atoms (`+89` chars each) |
| §1 | `recoverLt_lowerLt`, `lowerLt_injective`, `recoverLt_exists_u_I_form` | Exact syntactic round-trip `recoverLt 41 exists_u_I_form = some exists_u_I_lt` |
| §1 | `exists_u_I_order_equiv`, `exists_u_I_three_way_equiv` | `holdsLt env exists_u_I_lt ↔ holds env exists_u_I_form ↔ ∃ u, I_sat_arith u` |
| §2 | `exists_u_I_lt_fresh43`, `exists_u_I_lt_fresh44` | Freshness of `X = v(43)` and `Y = v(44)` in `exists_u_I_lt` |
| §2 | `natDedOrderArrows` | Constructive structural biconditional builder in `NatDed` (`arrows`) |
| §2 | `natDed_exists_u_I_order_translation` | Closed `NatDed []` derivation of `∀ V(83), pairOrderLaw 83 → (exists_u_I_form ↔ ordered_exists_u_I)` |
| §3 | `natDed_dne`, `natDed_dne_closed`, `natDed_of_neg_imp_bot` | Classical DNE and refutation elimination in `NatDed` |
| §3 | `natDed_refutation_to_exists_u_I`, `natDed_refutation_implies_arith` | Closed `NatDed` refutation `¬ exists_u_I_form → s(0) = 0` yields `exists_u_I_form` and `∃ u, I_sat_arith u` |
| §4 | `nnf_neg_neg`, `rwProof_dne`, `rwProof_dne_rwLen`, `rwProof_dne_checkDomain` | Definitional `0`-overhead DNE in `RWProof` |
| §4 | `rwProof_cut_right`, `rwProof_cut_right_rwLen`, `rwProof_cut_right_checkDomain` | Single-cut refutation elimination in `RWProof` (`+ 2*nnfLen A + nnfLen B + 12`) |
| §4 | `rwProof_not_bot0`, `rwProof_not_succ_zero_eq_zero` | Built-in `checkDomain` `RWProof` refutations (`rwLen = 18` and `≤ 200`) |
| §4 | `rw_taut`, `rw_taut_checkDomain`, `rw_taut_rwLen_le`, `rw_taut_empty_rwLen_cubic`, `rw_taut_exists_u_I_rwLen_lt_pow50` | Generalized `checkDomain` Tait tautology with cubic `rwLen ≤ 48*(L+2)^3` (`< 2^50` on `exists_u_I_form`) |
| §4 | `rwProof_of_neg_imp_bot`, `rwProof_of_neg_imp_bot_rwLen`, `rwProof_of_neg_imp_bot_checkDomain` | Implication-refutation elimination `¬f → bot` in `RWProof` |
| §5 | `ordTransUnsharedChars_lt_pow26` | `41,610,886 < 2^26` |
| §5 | `ordTrans_oneSided_lt_tower5`, `ordTrans_a3_rw_lt_pow182` | `< 2^422 < 2^1000 < tower 5 < tower 1000` and `< 2^182` A3 bound |
| §5 | `rwProof_refutation_to_exists_u_I`, `_checkDomain`, `_rwLen`, `_le_tower1000`, `rwProof_refutation_implies_arith` | End-to-end refutation closure onto `exists_u_I_form` (`< L + 2^51 ≤ tower 1000`) and `∃ u, I_sat_arith u` |

---

## 3. Verbatim `#print axioms` Audit

Reproduce from `protocol_c_lean/` with `LEAN_PATH=.lake/build/lib/lean`:

```text
'ProtocolC.DirectWitnessOrderTranslation.asciiLen_lowerLt' depends on axioms: [propext, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.ltCount_exists_u_I_lt' depends on axioms: [propext, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.exists_u_I_lt_expansion_exact' depends on axioms: [propext, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.recoverLt_lowerLt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.recoverLt_exists_u_I_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.exists_u_I_three_way_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.natDed_exists_u_I_order_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.natDed_dne_closed' depends on axioms: [propext, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.natDed_of_neg_imp_bot' depends on axioms: [propext, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.natDed_refutation_implies_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rwProof_dne' depends on axioms: [propext, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rwProof_dne_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rwProof_cut_right' depends on axioms: [propext, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rwProof_cut_right_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rwProof_cut_right_checkDomain' depends on axioms: [propext, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rw_taut' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rw_taut_checkDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rw_taut_empty_rwLen_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rw_taut_exists_u_I_rwLen_lt_pow50' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rwProof_of_neg_imp_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rwProof_of_neg_imp_bot_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rwProof_of_neg_imp_bot_checkDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.ordTransUnsharedChars_lt_pow26' does not depend on any axioms
'ProtocolC.DirectWitnessOrderTranslation.ordTrans_oneSided_lt_tower5' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.ordTrans_a3_rw_lt_pow182' depends on axioms: [propext, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rwProof_refutation_to_exists_u_I' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rwProof_refutation_to_exists_u_I_checkDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rwProof_refutation_to_exists_u_I_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rwProof_refutation_to_exists_u_I_le_tower1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.DirectWitnessOrderTranslation.rwProof_refutation_implies_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Audit Check:** Every single theorem has `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` (`0` custom axioms, `0` `sorry`, `0` `native_decide`, `0` warnings).
