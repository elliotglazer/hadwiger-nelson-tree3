# Protocol C (`PC-ACA0-SEMANTICS`) — Arithmetical Comprehension, Induction, Hierarchy & Kleene Normal Form Report

## 1. Summary & Verification Metrics

| Metric | Verified Result |
|---|---|
| Lean module | `ProtocolC/ArithmeticalComprehensionAndInduction.lean` |
| Namespace | `ProtocolC.ArithmeticalComprehensionAndInduction` |
| SHA-256 | `6e73f39d9fbc884357276519c674e15ba18a5c89471e657f638c88a6a8b112ff` |
| Size | `1,889` lines (`79,554` bytes), UTF-8 without BOM (`UTF8_BOM = False`) |
| Imports | Pure `Init` + `ProtocolC.{TargetCalculus, FirstOrderSyntaxAndSubstitution, PRInterpretation, TargetIFormula}` (`0` Mathlib) |
| Standalone compile (`lean.exe -o`) | `EXIT=0`, **`2.85s`**, Peak RSS **`416.2 MB`** (`< 450 MB`), `0` errors, `0` warnings |
| Output artifact | `.lake/build/lib/lean/ProtocolC/ArithmeticalComprehensionAndInduction.olean` |
| Static hygiene (`.lean` & `.md`) | `0` incomplete proofs, `0` compiler-trusted decision tactics, `0` custom axioms, `0` Mathlib, `0` hardcoded paths, `0` staging refs, `0` BOMs |
| `#print axioms` audit | **`75 / 75` public theorems audited**, `0` forbidden axioms (`⊆ {propext, Classical.choice, Quot.sound}`) |

---

## 2. Formally Proved Results

### Part 1: Standard Second-Order Model Soundness of `ACA₀` in `TargetCalculus`
- **Arithmeticity & Coincidence**:
  - `isArith` (`:= TargetCalculus.isArithmeticNNF`), `negNNF` (`:= TargetCalculus.dualNNF`).
  - `isArith_negNNF`, `isArith_nnf`, `isArith_substNNF`, `isArith_substSetNNF`.
  - `holdsNNF_coincide`, `holdsNNF_updateSet_not_mem`.
- **`ACA₀` Comprehension**:
  - Explicit witness `comprehensionSet ρ σ x φ := fun n => holdsNNF (updateNum ρ x n, σ) φ`.
  - Exact `NNFForm` comprehension schema `aca0ComprehensionNNF X x φ`.
  - `aca0_comprehension_witness`, **`aca0_comprehension_sound`**, `aca0_comprehension_unique`.
- **Induction, Strong Induction & Least Number Principle**:
  - **`aca0_induction_sound`** (semantic induction for every `TargetCalculus.NNFForm` over `Nat`).
  - **`aca0_induction_axiom_sound`** (validity of the exact `NNFForm` induction axiom `aca0InductionNNF x φ` under capture-avoidance).
  - **`aca0_strong_induction_sound`** (course-of-values induction on any `NNFForm`).
  - **`aca0_least_number_principle`** (every nonempty `NNFForm`-definable subset of `ℕ` has a least element).
  - `aca0_set_induction_sound` and `aca0_arith_induction_from_comprehension`.

### Part 2: Arithmetical Hierarchy (`Δ⁰₀`, `Σ⁰_k`, `Π⁰_k`) & Target `exists_u_I_form` Classification
- **Exact `Δ⁰₀` Recognizer & Bounded Quantifiers**:
  - `isBoundedLtAtom`, `isBoundedNltAtom`, `matchBoundedEx`, `matchBoundedAll`, `isDelta0` on `TargetCalculus.NNFForm`.
  - `boundedExNNF`, `boundedAllNNF`, `boundedExNNF_negNNF`, `isDelta0_boundedEx`, `isDelta0_boundedAll`.
  - Exact self-duality `isDelta0_negNNF` and inclusion `isDelta0_imp_isArith`.
- **`Σ⁰_k` / `Π⁰_k` Hierarchy & Closure**:
  - Structurally recursive `isArithClassStep` / `isArithClass`, yielding `isSigma0 : Nat → NNFForm → Bool` and `isPi0 : Nat → NNFForm → Bool`.
  - Exact duality: **`isSigma0_negNNF : isSigma0 k (negNNF φ) = isPi0 k φ`** and `isPi0_negNNF`.
  - Closure: `isSigma0_and`, `isSigma0_or`, `isPi0_and`, `isPi0_or`, `isSigma0_ex` (`1 ≤ k`), `isPi0_all` (`1 ≤ k`), `sigma01_of_ex_delta0`.
  - Monotonicity & embedding: `isDelta0_imp_isSigma0`, `isDelta0_imp_isPi0`, `isSigma0_imp_isPi0_succ`, `isPi0_imp_isSigma0_succ`, `isSigma0_mono`, `isPi0_mono`, `isSigma0_imp_isArith`, `isPi0_imp_isArith`.
- **Canonical Target `exists_u_I_form` Membership**:
  - General compositional lowering bridge `isDelta0_nnf_lowerLt` on `TargetCalculus.LtForm`.
  - `exists_u_I_matrix_isBoundedLt`, `exists_u_I_body_isDelta0`.
  - **`exists_u_I_isSigma0_1`**: `isSigma0 1 (nnf exists_u_I_form .pos) = true`.
  - **`exists_u_I_isArith`**: `isArith (nnf exists_u_I_form .pos) = true`.
  - **`exists_u_I_dual_isPi0_1`**: `isPi0 1 (negNNF (nnf exists_u_I_form .pos)) = true`.

### Part 3: Kleene `T`-Predicate, Bounded-Step Universal Evaluator & `Σ⁰₁`-Definability
- **Computable Dyadic & Sequence/Tape Gödel Coding**:
  - `pair2` / `unpair2` (`unpair2_pair2`, `unpair2_snd_le`), `encodeList` / `decodeList` (`decodeList_encodeList`), `encodeEntry` / `decodeEntry` (`decodeEntry_encodeEntry`), `encodeHistory` / `decodeHistory` (`decodeHistory_encodeHistory`).
- **Decidable PR History Verification**:
  - `checkStepBool` (`checkStepBool_eq_true_iff : checkStepBool table prev e = true ↔ ValidStep table prev e`).
  - `checkHistoryBool` (`checkHistoryBool_eq_true_iff : checkHistoryBool table h = true ↔ ValidHistory table h`).
- **Kleene `T`-Predicate, Output Extractor `U`, & Normal Form**:
  - `kleeneU (w : Nat) : Nat`, `kleeneT_multi (table) (e argsCode w : Nat) : Bool`, `kleeneT (table) (e x w : Nat) : Bool`.
  - **`kleene_normal_form_multi`** and **`kleene_normal_form`**:
    `evalTable table wf e [x] = y ↔ ∃ w, kleeneT table e x w = true ∧ kleeneU w = y`.
  - **`U_graph_iff_kleene_normal_form`**: exact equivalence between `PRInterpretation.U_graph` and Kleene Normal Form.
  - Bounded-step universal evaluator `evalBounded`: `evalBounded_sound_witness`, **`evalBounded_sound`**, **`evalBounded_complete`**.
  - Exact `Σ⁰₁`-definability: `IsSigma01Rel` and **`kleene_graph_isSigma01`**.

### Part 4: Master Bundled Certificate
- **`pc_aca0_semantics_master`**: simultaneously certifies `ACA₀` comprehension, induction, least-number principle, `Σ⁰_k`/`Π⁰_k` duality, `exists_u_I_form ∈ Σ⁰₁ ∩ isArith`, Kleene normal form, and `Σ⁰₁`-definability of every well-ranked PR table.

---

## 3. `#print axioms` Breakdown (`75 / 75` Public Theorems)

- **`[]` (0 axioms — 7 theorems)**: `aca0_comprehension_witness`, `aca0_comprehension_unique`, `aca0_induction_sound`, `aca0_strong_induction_sound`, `aca0_set_induction_sound`, `aca0_arith_induction_from_comprehension`, `boundedExNNF_negNNF`.
- **`[propext]` (2 theorems)**: `isArith_negNNF`, `isArith_nnf`.
- **`[propext, Quot.sound]` (44 theorems)**: `holdsNNF_coincide`, `holdsNNF_updateSet_not_mem`, `isBoundedLtAtom_negNNF`, `isBoundedNltAtom_negNNF`, `matchBoundedEx_size`, `matchBoundedAll_size`, `matchBoundedEx_isArith`, `matchBoundedAll_isArith`, `matchBoundedEx_negNNF`, `matchBoundedAll_negNNF`, `isDelta0_negNNF`, `isDelta0_imp_isArith`, `isArithClass_negNNF`, `isSigma0_negNNF`, `isPi0_negNNF`, `isDelta0_imp_isArithClass`, `isDelta0_imp_isSigma0`, `isDelta0_imp_isPi0`, `isSigma0_and`, `isSigma0_or`, `isPi0_and`, `isPi0_or`, `isSigma0_ex`, `isPi0_all`, `isArithClass_mono_and_embed`, `isArithClass_succ_of`, `isArithClass_embed_succ`, `isSigma0_imp_isPi0_succ`, `isPi0_imp_isSigma0_succ`, `isSigma0_mono`, `isPi0_mono`, `isArithClass_imp_isArith`, `isSigma0_imp_isArith`, `isPi0_imp_isArith`, `sigma01_of_ex_delta0`, `stripPow2_spec`, `unpair2_pair2`, `stripPow2_snd_lt`, `unpair2_snd_le`, `decodeList_encodeList`, `decodeEntry_encodeEntry`, `decodeHistory_encodeHistory`, `lookupEntryOut_some_imp_mem`, `evalBounded_sound_witness`.
- **`[propext, Classical.choice, Quot.sound]` (22 theorems)**: `isArith_substNNF`, `isArith_substSetNNF`, `aca0_comprehension_sound`, `aca0_induction_axiom_sound`, `aca0_least_number_principle`, `isDelta0_boundedEx`, `isDelta0_boundedAll`, `isDelta0_nnf_lowerLt`, `exists_u_I_matrix_isBoundedLt`, `exists_u_I_body_isDelta0`, `exists_u_I_isSigma0_1`, `exists_u_I_isArith`, `exists_u_I_dual_isPi0_1`, `checkStepBool_eq_true_iff`, `checkHistoryBool_eq_true_iff`, `kleene_normal_form_multi`, `kleene_normal_form`, `U_graph_iff_kleene_normal_form`, `evalBounded_sound`, `evalBounded_complete`, `kleene_graph_isSigma01`, `pc_aca0_semantics_master`.

---

## 4. Standalone Replay Commands

From the Lean project root:

```powershell
$env:LEAN_PATH = ".lake/build/lib/lean"
lean.exe -o .lake/build/lib/lean/ProtocolC/ArithmeticalComprehensionAndInduction.olean ProtocolC/ArithmeticalComprehensionAndInduction.lean
```

Axiom verification:

```powershell
$env:LEAN_PATH = ".lake/build/lib/lean"
@"
import ProtocolC.ArithmeticalComprehensionAndInduction
open ProtocolC.ArithmeticalComprehensionAndInduction
#print axioms aca0_comprehension_sound
#print axioms aca0_induction_sound
#print axioms aca0_least_number_principle
#print axioms isSigma0_negNNF
#print axioms exists_u_I_isSigma0_1
#print axioms kleene_normal_form
#print axioms kleene_graph_isSigma01
#print axioms pc_aca0_semantics_master
"@ | lean.exe --stdin
```
