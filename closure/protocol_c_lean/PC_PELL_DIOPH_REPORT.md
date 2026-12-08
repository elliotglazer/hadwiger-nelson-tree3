# Protocol C (`PC-PELL-DIOPH`) — Constructive Pell Equation & Matiyasevich Exponential Diophantine Identities Report

## 1. Summary & Verification Metrics

| Metric | Verified Result |
|---|---|
| Lean module | `ProtocolC/PellEquationAndDiophantineBounds.lean` |
| Namespace | `ProtocolC.PellEquationAndDiophantineBounds` |
| SHA-256 | `cb3ba38fbd046cc6f453774636e33f31488ef712668808934abc1c70502bf5e8` |
| Size | `1,051` lines (`50,303` bytes), UTF-8 without BOM (`UTF8_BOM = False`) |
| Imports | Pure `Init` + `ProtocolC.ExponentialGraphAndBetaCoding` ONLY (`0` Mathlib) |
| Standalone compile (`lean.exe -o`) | `EXIT=0`, **`3.71s`**, Peak RSS **`447.0 MB`** (`< 450 MB`), `0` errors, `0` warnings |
| Output artifact | `.lake/build/lib/lean/ProtocolC/PellEquationAndDiophantineBounds.olean` |
| Constructivity & axiom audit | **`46 / 46` public theorems audited**, **`0` `Classical.choice`**, **`0` forbidden axioms** (`⊆ {propext, Quot.sound}`) |
| Static hygiene (`.lean` & `.md`) | `0` incomplete proofs, `0` compiler-trusted decision tactics, `0` custom axioms, `0` hardcoded paths, `0` staging refs, `0` BOMs |

---

## 2. Formally Proved Results (100% Constructive)

### Part 1: Pell Recurrence, Invariant, Addition Formulas, Coprimality & Exponential Growth
- Simultaneous first-order recurrence `pellPair a n`, projections `pellX a n`, `pellY a n`, and exact two-step recurrences (`pellX_two_step`, `pellY_two_step`).
- **`pell_eq_one`**: `∀ a ≥ 1, ∀ n, pellX a n ^ 2 = (a ^ 2 - 1) * pellY a n ^ 2 + 1`.
- Addition formulas (`pell_add`, **`pellX_add`**, **`pellY_add`**):
  `x_{m+n} = x_m x_n + (a^2 - 1) y_m y_n`, `y_{m+n} = x_m y_n + y_m x_n`.
- Exact coprimality **`pell_coprime`**: `NatCoprime (pellX a n) (pellY a n)`.
- Positivity & strict monotonicity: `pellX_pos`, `pellY_pos`, `pellY_strictMono`, `pellX_strictMono`, `pellY_lt_pellX`.
- Exact exponential growth sandwiches (`a ≥ 2`):
  - **`pellY_growth_sandwich`** (`n ≥ 1`): `(2 * a - 1) ^ (n - 1) ≤ pellY a n ≤ (2 * a) ^ (n - 1)`.
  - **`pellX_growth_sandwich_tight`** (`n ≥ 1`): `a * (2 * a - 1) ^ (n - 1) ≤ pellX a n ≤ a * (2 * a) ^ (n - 1)` (note: `pellX 2 1 = 2 < 3 = (2*2-1)^1`, so `a * (2*a - 1)^(n-1)` is the exact tight lower bound for all `n ≥ 1`).
  - **`pellX_growth_sandwich`** (all `n`): `a ^ n ≤ pellX a n ≤ (2 * a) ^ n`.

### Part 2: Congruences, Exact Divisibility, Matiyasevich Stepping & Fermat Descent Uniqueness
- **`pell_mod_congruence`**, **`pellX_mod_congruence`**, **`pellY_mod_congruence`**:
  `pellX a n % (a - 1) = 1 % (a - 1)` and `pellY a n % (a - 1) = n % (a - 1)`.
- **`pellY_mul_dvd`** (`m ∣ n → pellY a m ∣ pellY a n`) and exact iff **`pellY_dvd_iff`** (`pellY a m ∣ pellY a n ↔ m ∣ n` for `a ≥ 2, m ≥ 1`).
- Matiyasevich stepping laws:
  - `pellX_mul_mod_sq`: `pellX a (k * j) ≡ pellX a k ^ j (mod pellY a k ^ 2)`.
  - `pellY_mul_mod_sq`: `pellY a (k * (j + 1)) ≡ (j + 1) * pellX a k ^ j * pellY a k (mod pellY a k ^ 2)`.
  - **`pellY_sq_dvd`**: `pellY a k ^ 2 ∣ pellY a (k * pellY a k)`.
  - **`pellY_sq_dvd_iff`**: `pellY a k ^ 2 ∣ pellY a (k * j) ↔ pellY a k ∣ j` (`a ≥ 1, k ≥ 1`).
- **Constructive Fermat Descent Uniqueness (`pell_uniqueness`)**:
  Every `Nat` solution `(x, y)` of `x ^ 2 = (a ^ 2 - 1) * y ^ 2 + 1` (`a ≥ 2`) equals `(pellX a n, pellY a n)` for a unique `n : Nat`.

### Part 3: Pure-`β` Arithmetization Bridge & Zero-Axiom Kernel Witnesses (`by rfl`)
- **`pellPair_iterBetaRel`**: direct base-`B` (`B = (2 * a)^n + 1`) encoding via `ExponentialGraphAndBetaCoding.iterBetaRel`.
- **`pellBetaRel_iff`**: pure-`β` simultaneous relation `pellBetaRel a n x y ↔ pellX a n = x ∧ pellY a n = y`.
- Zero-axiom (`[]`) `by rfl` kernel witnesses:
  - `witness_pellX_2`: `[1, 2, 7, 26, 97]`, `witness_pellY_2`: `[0, 1, 4, 15, 56]` (`√3` convergents).
  - `witness_pell_eq_2_4`: `97^2 = 3 * 56^2 + 1`.
  - `witness_pellX_3`: `[1, 3, 17, 99]`, `witness_pellY_3`: `[0, 1, 6, 35]` (`√8` convergents).
  - `witness_pellX_2_beta_decode` (stride `120`) and `witness_pellY_2_beta_decode` (stride `60`).
- **`pc_pell_dioph_master`**: bundles all 9 headline Pell, Matiyasevich, Fermat descent, and pure-`β` theorems (`[propext, Quot.sound]`, zero `Classical.choice`).

---

## 3. Verbatim `#print axioms` Output (`46 / 46` Public Theorems)

Breakdown: **`[]` (`13`)**, **`[propext, Quot.sound]` (`33`)**, **`Classical.choice` (`0`)**.

```text
'ProtocolC.PellEquationAndDiophantineBounds.pellX_zero' does not depend on any axioms
'ProtocolC.PellEquationAndDiophantineBounds.pellY_zero' does not depend on any axioms
'ProtocolC.PellEquationAndDiophantineBounds.pellX_succ' does not depend on any axioms
'ProtocolC.PellEquationAndDiophantineBounds.pellY_succ' does not depend on any axioms
'ProtocolC.PellEquationAndDiophantineBounds.pellX_one' does not depend on any axioms
'ProtocolC.PellEquationAndDiophantineBounds.pellY_one' does not depend on any axioms
'ProtocolC.PellEquationAndDiophantineBounds.pellX_two_step' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellY_two_step' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pell_eq_one' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pell_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellX_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellY_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pell_coprime' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellX_pos' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellY_pos' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellY_lt_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellY_strictMono' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellY_mono' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellX_lt_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellX_strictMono' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellX_mono' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellY_lt_pellX' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellY_growth_sandwich' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellX_growth_sandwich_tight' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellX_growth_sandwich' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pell_mod_congruence' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellY_mod_congruence' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellX_mod_congruence' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellY_mul_dvd' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellY_dvd_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellX_mul_mod_sq' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellY_mul_mod_sq' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellY_sq_dvd' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellY_sq_dvd_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pell_uniqueness' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellPair_iterBetaRel' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pellBetaRel_iff' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.witness_pellX_2' does not depend on any axioms
'ProtocolC.PellEquationAndDiophantineBounds.witness_pellY_2' does not depend on any axioms
'ProtocolC.PellEquationAndDiophantineBounds.witness_pell_eq_2_4' does not depend on any axioms
'ProtocolC.PellEquationAndDiophantineBounds.witness_pellX_3' does not depend on any axioms
'ProtocolC.PellEquationAndDiophantineBounds.witness_pellY_3' does not depend on any axioms
'ProtocolC.PellEquationAndDiophantineBounds.witness_pellX_2_beta_decode' does not depend on any axioms
'ProtocolC.PellEquationAndDiophantineBounds.witness_pellY_2_beta_decode' does not depend on any axioms
'ProtocolC.PellEquationAndDiophantineBounds.witness_pellBetaRel_2_4' depends on axioms: [propext, Quot.sound]
'ProtocolC.PellEquationAndDiophantineBounds.pc_pell_dioph_master' depends on axioms: [propext, Quot.sound]
```

---

## 4. Standalone Replay Commands

From the Lean project root:

```powershell
$env:LEAN_PATH = ".lake/build/lib/lean"
lean.exe -o .lake/build/lib/lean/ProtocolC/PellEquationAndDiophantineBounds.olean ProtocolC/PellEquationAndDiophantineBounds.lean
```
