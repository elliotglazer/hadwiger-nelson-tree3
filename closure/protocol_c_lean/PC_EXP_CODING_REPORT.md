# Protocol C (`PC-EXP-CODING`) — Constructive β-Function Arithmetization of Exponential, Factorial, Horner & Tower Recurrences Report

## 1. Summary & Verification Metrics

| Metric | Verified Result |
|---|---|
| Lean module | `ProtocolC/ExponentialGraphAndBetaCoding.lean` |
| Namespace | `ProtocolC.ExponentialGraphAndBetaCoding` |
| SHA-256 | `100bf1776530211470a1df1861732417ac49b536317daf35d1b08c3bccb5fe90` |
| Size | `631` lines (`28,105` bytes), UTF-8 without BOM (`UTF8_BOM = False`) |
| Imports | Pure `Init` + `ProtocolC.{GodelBetaFunctionAndCRT, TargetIFormula, CutEliminationComplexity}` ONLY (`0` Mathlib) |
| Standalone compile (`lean.exe -o`) | `EXIT=0`, **`1.48s`**, Peak RSS **`307.7 MB`** (`< 450 MB`), `0` errors, `0` warnings |
| Output artifact | `.lake/build/lib/lean/ProtocolC/ExponentialGraphAndBetaCoding.olean` |
| Constructivity & axiom audit | **`50 / 50` public theorems audited**, **`0` `Classical.choice`**, **`0` forbidden axioms** (`⊆ {propext, Quot.sound}`) |
| Static hygiene (`.lean` & `.md`) | `0` incomplete proofs, `0` compiler-trusted decision tactics, `0` custom axioms, `0` hardcoded paths, `0` staging refs, `0` BOMs |

---

## 2. Formally Proved Results (100% Constructive)

### Part 1: General Primitive-Recursive Sequence Recurrence Template (`iterBetaRel`)
- `betaDecode c d i v := TargetCalculus.betaRel i v c d`, `iterSeq f init n`, `iterBetaWitness`, `iterBetaRel`.
- `iterBetaWitness_eval_all`, **`iterBetaRel_sound`**, **`iterBetaRel_complete_explicit`**, **`iterBetaRel_complete`**, **`iterBetaRel_iff`** (`iterBetaRel f init n y ↔ Nat.rec init f n = y`), `iterBetaRel_functional`.
- Explicit closed-form ceiling bounds: `prodModuli_le_pow` (`prodModuli len d ≤ (1 + len * d) ^ len`) and **`iterBetaRel_witness_bounds`** (`d = fact (max (n + 1) (listMax (iterSeq f init n)))`, `c < prodModuli (n + 1) d ≤ (1 + (n + 1) * d) ^ (n + 1)`).

### Part 2: `β`-Function Arithmetization of Exponentiation (`expBetaRel`)
- `expBetaRel b e y`: `∃ c d, β(c, d, 0) = 1 ∧ (∀ i < e, ∃ v, β(c, d, i) = v ∧ β(c, d, i + 1) = v * b) ∧ β(c, d, e) = y`.
- `expBetaRel_eq_iterBetaRel`, **`expBetaRel_iff_pow`** (`expBetaRel b e y ↔ b ^ e = y`), `expBetaRel_sound`, `expBetaRel_complete`, `expBetaRel_functional`.
- **`expBetaRel_witness_bounds`**: explicit ceiling `d ≤ fact (max (e + 1) (max 1 (b ^ e)))` and `c < prodModuli (e + 1) d ≤ (1 + (e + 1) * d) ^ (e + 1)`.
- Direct `TargetIFormula` bridges: **`powerTable_implies_expBetaRel`**, `targetIFormula_exp_4h_10m4`, `targetIFormula_exp_5_n`.

### Part 3: Factorial, Tower, Pure-`β` Tower, `iterExp` & Horner Polynomial Evaluation
- **Factorial**: `factBetaRel`, **`factBetaRel_iff_fact`** (`factBetaRel n y ↔ fact n = y`), `factBetaRel_witness_bounds`.
- **Tower**: `towerBetaRel`, **`towerBetaRel_iff_tower`** (`towerBetaRel k y ↔ tower k = y`).
- **Pure-`β` Arithmetic Tower** (zero `^` primitive; every step uses `expBetaRel 2`): `towerBetaRelPure`, **`towerBetaRelPure_iff_tower`** (`towerBetaRelPure k y ↔ tower k = y`).
- **Cut-Elimination `iterExp`**: `iterExpBetaRel`, **`iterExpBetaRel_iff_iterExp`** (`iterExpBetaRel r x y ↔ iterExp r x = y`).
- **Horner Polynomial Evaluation**: `hornerStep`, `hornerEval`, `hornerEval_nil`, `hornerEval_singleton`, `hornerEval_quadratic`, `hornerEval_append_singleton`, `hornerBetaRel`, **`hornerBetaRel_iff_eval`** (`hornerBetaRel coeffs x y ↔ hornerEval coeffs x = y`), `hornerBetaRel_witness_bounds`.

### Part 4: Zero-Axiom Concrete Kernel Witnesses (`by rfl`) & Master Certificate
- `witness_exp_2_5_decode` (`[1, 2, 4, 8, 16, 32]`, stride `60`) & `witness_exp_2_5_final` (`= 32`) — `by rfl` (`[]`)
- `witness_exp_5_3_decode` (`[1, 5, 25, 125]`, stride `126`) & `witness_exp_5_3_final` (`= 125`) — `by rfl` (`[]`)
- `witness_fact_4_decode` (`[1, 1, 2, 6, 24]`, canonical stride `4! = 24`) & `witness_fact_4_final` (`= 24`) — `by rfl` (`[]`)
- `witness_tower_3_decode` (`[1, 2, 4, 16]`, stride `18`) & `witness_tower_3_final` (`= 16`) — `by rfl` (`[]`)
- `witness_horner_decode` (`[0, 2, 11, 49]`, stride `54`) & `witness_horner_final` (`= 49`) — `by rfl` (`[]`)
- Relational witnesses: `witness_expBetaRel_2_5`, `witness_expBetaRel_5_3`, `witness_factBetaRel_4`, `witness_towerBetaRel_3`, `witness_towerBetaRelPure_3`, `witness_hornerBetaRel_235_4`.
- **`pc_exp_coding_master`**: bundles all general and specialized `β`-arithmetization equivalences (`[propext, Quot.sound]`, zero `Classical.choice`).

---

## 3. Verbatim `#print axioms` Output (`50 / 50` Public Theorems)

Breakdown: **`[]` (`12`)**, **`[propext]` (`8`)**, **`[propext, Quot.sound]` (`30`)**, **`Classical.choice` (`0`)**.

```text
'ProtocolC.ExponentialGraphAndBetaCoding.iterSeq_length' depends on axioms: [propext]
'ProtocolC.ExponentialGraphAndBetaCoding.iterSeq_getElem' depends on axioms: [propext]
'ProtocolC.ExponentialGraphAndBetaCoding.iterBetaWitness_eval_all' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.iterBetaRel_sound' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.iterBetaRel_complete_explicit' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.iterBetaRel_complete' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.iterBetaRel_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.iterBetaRel_functional' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.prodModuli_le_pow' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.iterBetaRel_witness_bounds' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.fact_mono' does not depend on any axioms
'ProtocolC.ExponentialGraphAndBetaCoding.listMax_le_of_forall' depends on axioms: [propext]
'ProtocolC.ExponentialGraphAndBetaCoding.expBetaRel_eq_iterBetaRel' does not depend on any axioms
'ProtocolC.ExponentialGraphAndBetaCoding.expBetaRel_iff_pow' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.expBetaRel_sound' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.expBetaRel_complete' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.expBetaRel_functional' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.pow_le_max_one_pow' depends on axioms: [propext]
'ProtocolC.ExponentialGraphAndBetaCoding.expBetaRel_witness_bounds' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.powerTable_implies_expBetaRel' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.targetIFormula_exp_4h_10m4' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.targetIFormula_exp_5_n' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.factBetaRel_iff_fact' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.factBetaRel_witness_bounds' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.towerBetaRel_iff_tower' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.towerBetaRelPure_iff_tower' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.iterExpBetaRel_iff_iterExp' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.hornerEval_nil' depends on axioms: [propext]
'ProtocolC.ExponentialGraphAndBetaCoding.hornerEval_singleton' depends on axioms: [propext]
'ProtocolC.ExponentialGraphAndBetaCoding.hornerEval_quadratic' depends on axioms: [propext]
'ProtocolC.ExponentialGraphAndBetaCoding.hornerEval_append_singleton' depends on axioms: [propext]
'ProtocolC.ExponentialGraphAndBetaCoding.hornerBetaRel_iff_eval' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.hornerBetaRel_witness_bounds' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.witness_exp_2_5_decode' does not depend on any axioms
'ProtocolC.ExponentialGraphAndBetaCoding.witness_exp_2_5_final' does not depend on any axioms
'ProtocolC.ExponentialGraphAndBetaCoding.witness_exp_5_3_decode' does not depend on any axioms
'ProtocolC.ExponentialGraphAndBetaCoding.witness_exp_5_3_final' does not depend on any axioms
'ProtocolC.ExponentialGraphAndBetaCoding.witness_fact_4_decode' does not depend on any axioms
'ProtocolC.ExponentialGraphAndBetaCoding.witness_fact_4_final' does not depend on any axioms
'ProtocolC.ExponentialGraphAndBetaCoding.witness_tower_3_decode' does not depend on any axioms
'ProtocolC.ExponentialGraphAndBetaCoding.witness_tower_3_final' does not depend on any axioms
'ProtocolC.ExponentialGraphAndBetaCoding.witness_horner_decode' does not depend on any axioms
'ProtocolC.ExponentialGraphAndBetaCoding.witness_horner_final' does not depend on any axioms
'ProtocolC.ExponentialGraphAndBetaCoding.witness_expBetaRel_2_5' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.witness_expBetaRel_5_3' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.witness_factBetaRel_4' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.witness_towerBetaRel_3' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.witness_towerBetaRelPure_3' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.witness_hornerBetaRel_235_4' depends on axioms: [propext, Quot.sound]
'ProtocolC.ExponentialGraphAndBetaCoding.pc_exp_coding_master' depends on axioms: [propext, Quot.sound]
```

---

## 4. Standalone Replay Commands

From the Lean project root:

```powershell
$env:LEAN_PATH = ".lake/build/lib/lean"
lean.exe -o .lake/build/lib/lean/ProtocolC/ExponentialGraphAndBetaCoding.olean ProtocolC/ExponentialGraphAndBetaCoding.lean
```
