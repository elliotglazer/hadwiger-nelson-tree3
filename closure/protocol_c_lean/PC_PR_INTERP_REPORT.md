# Protocol C (`PC-PR`) — Theorem 1.5 Part (5) Unconditional PR Interpretation (`< 2^{70}`) Report

## 1. Summary & Verification Metrics

| Metric | Verified Result |
|---|---|
| Lean module | `ProtocolC/PRInterpretation.lean` (`namespace ProtocolC.PRInterpretation`) |
| SHA-256 (`PRInterpretation.lean`) | `05b125b485982b9031b18e0b9ac63314eaabf8410c1553698e410f19e8862532` |
| Size | `1,201` lines (`52,227` bytes), UTF-8 without BOM (`UTF8_BOM = False`) |
| Toolchain | Lean `v4.30.0-rc2` (`Init` ONLY — `0` Mathlib) |
| Standalone compile (`lean.exe -o ...`) | `EXIT=0`, `4.01s`, Peak RSS **`367.9 MB`** (`< 400 MB`), `0` errors, `0` warnings |
| Output artifact | `.lake/build/lib/lean/ProtocolC/PRInterpretation.olean` |
| Static hygiene | `0` `sorry`, `0` `native_decide`, `0` custom `axiom`, `0` `import Mathlib`, `0` hardcoded paths, `0` BOMs |
| `#print axioms` audit | **`65 / 65` public theorems audited**, `0` forbidden axioms (`⊆ {propext, Classical.choice, Quot.sound}`) |

---

## 2. Formally Proved Results (Theorem 1.5 Part (5))

All five requirements of Theorem 1.5 Part (5) (`sec_a1_a4_foundations_and_calculi.md`, lines 63–64 & 72) are proved in pure Lean 4:

1. **Native Tait Term Additivity (`largest_term`)**
   - `taitTermLen_additive`: `taitTermLen t = succCount t + baseLen t`.
   - `taitTermLen_le_largestTerm`: `maxVar t ≤ V → succCount t ≤ max F T → taitTermLen t ≤ V + max F T + 2`.
   - `largestTermBound_exact_witness`: exact tightness witness attaining `V + max F T + 2`.
   - `concrete_largest_term`: `largestTermBound 38724 11285 11285 = 50011` (`38,724 + 11,285 + 2`).

2. **Balanced Pairing Size Recurrence & Inductive `tupleSize_le`**
   - `pairSize a b := 4 + 3 * a + 2 * b`; `pairSize_add_one`: `pairSize a b + 1 = 3 * (a + 1) + 2 * (b + 1)`; `pairSize_step_bound`: `pairSize a b + 1 ≤ 5 * max (a + 1) (b + 1)`.
   - `pairTree_size_le`: general binary pairing tree bound `≤ (L + 1) * 5 ^ depth`.
   - `balancedTupleSize_add_one_le` & **`tupleSize_le`**: strong induction on arity `m ≥ 1` proving `balancedTupleSize xs ≤ (L + 1) * 5 ^ ceilLog2 xs.length`.
   - `concrete_tupleBound_m6`: `tupleBound 6 50011 = 6251500` (`(50,011 + 1) * 5^3`).
   - `concrete_predicateAtomCost`: `predicateAtomCost 170 (tupleBound 6 50011) = 12503518` (`4 + 4 + 3 * 170 + 2 * 6,251,500`).

3. **Relative Tait Translation Bound (`< 2^62`)**
   - `relTaitTree_translatedSize_eq` & `listTranslatedSize_eq`: structural proof that translating an unshared Tait proof tree of `D` nodes and raw size `S_rel` with factor `2 * cost` and background `A_bg` equals `relativeTaitBound cost S_rel D A_bg := 2 * cost * S_rel + D * A_bg`.
   - `relativeTaitBound_mono`: monotonicity in `(cost, S_rel, D, A_bg)`.
   - `concrete_relative_tait_eq`: `relativeTaitBound 12503518 135634587959 2770828 359002 = 3391820018668673180`.
   - `concrete_relative_tait_lt_pow62`: `relativeTaitBound 12503518 135634587959 2770828 359002 < 2 ^ 62`.

4. **Root-Cut Non-Retraversal Discharge & `R1 + R2 + R3 + R4 < 2^70`**
   - `rootCutChainCost_eq`: `rootCutChainCost K endpoint_len A_bg = K * (endpoint_len + A_bg + 20)`.
   - `rootCut_lt_retraverse`: proves strict dominance over retraversal `D * K * step` whenever `K > 0` and `D > 1`.
   - `concrete_root_cut_cost`: `rootCutChainCost 247 3585947 359002 = 974407343`.
   - `concrete_r2_instruction_count`: `396 + 21 + 16 + 5 + 1 = 439`.
   - `concrete_R3_eq`: `R3_concrete = 1071081199`.
   - `concrete_R4_eq`: `R4_concrete = 217076481194795083520` (`64 * 3,391,820,018,668,673,180`).
   - `concrete_unconditional_PR_total_eq`: `R1 + R2 + R3 + R4 = 217076481196773999676`.
   - `concrete_unconditional_PR_lt_pow70`: `unconditionalPRTotal ... < 2 ^ 70` (plus parametric `unconditional_PR_lt_pow70_of_bounds`).

5. **Bounded-Tape History & `ACA0` Comprehension Soundness (`PR → ACA0`)**
   - Rank-stratified instruction tables (`PRInstr`, `WellRanked`), computable standard-model evaluator `evalTable` with all constructor unfolding lemmas (`evalTable_zero`, `evalTable_succ`, `evalTable_proj`, `evalTable_comp`, `evalTable_rec_zero`, `evalTable_rec_succ`, `evalTable_rec_nil`).
   - Bounded computation histories (`TapeEntry`, `ValidStep`, `ValidHistory`), soundness (`validHistory_sound`), and completeness (`exists_validHistory`).
   - `ACA0` comprehension graph `U_graph`: `U_graph_iff_eval`, `U_graph_total`, `U_graph_functional`.
   - Preservation of all five PR defining axioms in `ℕ`: `pr_axiom_zero`, `pr_axiom_succ`, `pr_axiom_proj`, `pr_axiom_comp`, `pr_axiom_rec_zero`, `pr_axiom_rec_succ`, bundled in **`aca0_pr_interpretation_sound`**.

6. **Master Certificate**
   - **`theorem_1_5_part5_master`**: bundles all 11 exact concrete equalities and `< 2^62` / `< 2^70` inequalities into a single top-level theorem.

---

## 3. `#print axioms` Audit Summary (65 / 65 Public Theorems)

- **`[]` (0 axioms, 7 theorems)**: `maxVar_iterateSucc`, `concrete_largest_term`, `relativeTaitBound_mono`, `concrete_relative_tait_eq`, `concrete_relative_tait_lt_pow62`, `concrete_r2_instruction_count`, `concrete_R4_eq`.
- **`[propext]` (3 theorems)**: `concrete_largest_term_of_le`, `validStep_mono`, `validHistory_append`.
- **`[propext, Quot.sound]` (44 theorems)**: `bitlength_*`, `ceilLog2_*`, `le_two_pow_ceilLog2`, `taitTermLen_*`, `baseLen_le_maxVar_add_two`, `succCount_iterateSucc`, `largestTermBound_exact_witness`, `pairSize_*`, `pairTree_size_*`, `balancedTupleSize_*`, `tupleSize_le`, `concrete_tupleBound_m6`, `concrete_predicateAtomCost`, `relTaitTree_translatedSize_eq`, `listTranslatedSize_eq`, `rootCutChainCost_eq`, `rootCut_lt_retraverse`, `concrete_root_cut_cost`, `concrete_R3_eq`, `concrete_unconditional_PR_total_eq`, `concrete_unconditional_PR_lt_pow70`, `unconditional_PR_lt_pow70_of_bounds`, `evalTable_*`, `exists_validHistory`, **`theorem_1_5_part5_master`**.
- **`[propext, Classical.choice, Quot.sound]` (11 theorems)**: `validHistory_sound`, `U_graph_iff_eval`, `U_graph_total`, `U_graph_functional`, `pr_axiom_zero`, `pr_axiom_succ`, `pr_axiom_proj`, `pr_axiom_comp`, `pr_axiom_rec_zero`, `pr_axiom_rec_succ`, **`aca0_pr_interpretation_sound`**.

---

## 4. Standalone Replay Commands

From `protocol_c_lean/`:

```powershell
$env:LEAN_PATH = ".lake/build/lib/lean"
lean.exe -o .lake/build/lib/lean/ProtocolC/PRInterpretation.olean ProtocolC/PRInterpretation.lean
```

Axiom check:

```powershell
$env:LEAN_PATH = ".lake/build/lib/lean"
@"
import ProtocolC.PRInterpretation
open ProtocolC.PRInterpretation
#print axioms tupleSize_le
#print axioms relTaitTree_translatedSize_eq
#print axioms rootCutChainCost_eq
#print axioms aca0_pr_interpretation_sound
#print axioms theorem_1_5_part5_master
"@ | lean.exe --stdin
```
