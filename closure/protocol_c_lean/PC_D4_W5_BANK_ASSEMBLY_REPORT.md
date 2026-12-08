# Packet W5 (`CP-D4-W5-BANK-ASSEMBLY-RW`) Verification Report: `ProtocolC/D4GeometryBankAssemblyRW.lean`

## 1. Executive Summary & Build Metrics

`ProtocolC/D4GeometryBankAssemblyRW.lean` executes **Packet W5** of the `221`-clause `D4Geometry` `CertRW` split, importing ONLY `Init` + `ProtocolC.{D4Geometry221ClausesRW, D4GeometryArithBlockRW, D4GeometryScanBlockRW, D4GeometryHornAndReadoutRW, D4AndE11BudgetInequalitiesRW}` (zero Mathlib, zero `lake build`, zero edits to existing files, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero `#print`/`#check` in source, zero `by decide` on proof terms).

| Metric | Measured Value |
|---|---|
| Source file | `ProtocolC/D4GeometryBankAssemblyRW.lean` |
| Source size | `1,426` lines / `78,487` bytes (`UTF-8`, `BOM = False`) |
| Source SHA-256 | `c592a0b0cb140b76b3ff2867a6773d76eaa138d3ff3c09726951ade90a6dacf9` |
| Declarations | `78` public (`24` `def`s, `54` `theorem`s) + `7` private (`2` `def`s, `5` `theorem`s) |
| Standalone compile command | `lean.exe -j 1 -R . -D Elab.async=false -o .lake/build/lib/lean/ProtocolC/D4GeometryBankAssemblyRW.olean ProtocolC/D4GeometryBankAssemblyRW.lean` |
| Toolchain | Lean `v4.30.0-rc2` (`Init` + `ProtocolC.*` ONLY) |
| Diagnostics | **0 errors, 0 warnings** |
| Compile wall time | **`6.55 s`** (`< 60 s` cap) |
| Peak working set / private RAM | **`366.10 MB`** working set (`< 900 MB` cap) / **`156.39 MB`** private |
| `.olean` output | `ProtocolC/D4GeometryBankAssemblyRW.olean` — **`1,959,352` bytes (`1.87 MB`)** |
| Master W1+W2+W3 `rwLen` bound | **`≤ 12,040,000,000 < 2 ^ 34 < 2 ^ 35 < tower 5`** (proved algebraically) |
| Live `#eval rwLen` (`+0` weakening witness) | `demoSmallBankOpen = 28`, `demoBigBankOpen = 28` (**`delta = 0`** exact!), `demoBigBankClosed = 1,674` |
| Live `#eval rwLen` (imported W2/W3/Budgets) | W2 `339,440` (`nnfLen = 400`), W3 `805,727` (`nnfLen = 4,931`), `D4AndE11BudgetsFull` `42,246,348` (`nnfLen = 1,970`) |
| Axiom audit (`#print axioms` via `--stdin`) | **`78 / 78`** public declarations `⊆ {propext, Classical.choice, Quot.sound}` (`0` forbidden/custom axioms) |
| Hygiene | `HAS_BOM = False`, `0` `__pycache__`, `0` hardcoded path leaks, `0` `#print`/`#check`/`sorry`/`admit`/`native_decide` in `.lean` |

---

## 2. Exact Architecture & Certified Deliverables

### 2.1 Part 1 — `D4E11FlatLiteral.liftBank` `+0` RW-Cost Superset Bank Weakening

| Declaration | Role & Formal Type | Proved `rwLen` Bound |
|---|---|---|
| `certD4BankWeakening_zeroOverhead` | Weakens ANY open bank-guarded `CertRW (out :: smallBank.map dualNNF ++ side)` to ANY superset `noShadowing` flat bank `bigBank` (`∀ c ∈ smallBank, c ∈ bigBank`, arbitrary ordering/interleaving) | **EXACT `+0` RW-cost:** `certD4BankWeakening_zeroOverhead_rwLen : rwLen = rwLen p.1` (by `rfl`!) |
| `liftOpenCertRW_to_superset_bank` | Weakens open `smallBank` proof to `bigBank` (`+0`) and folds into `CertRW [bankNNF bigBank out]` via `certBankIntro` | `≤ rwLen p.1 + bigBank.length * (48 + 10 * (bankLenSum bigBank + nnfLen out))` |
| `liftOpenCertRW_to_superset_allSet0` | Weakens open `smallBank` proof to `bigBank` (`+0`), folds into `bankNNF bigBank out`, and introduces `.allSet 0` | `≤ rwLen p.1 + bigBank.length * (48 + 10 * (bankLenSum bigBank + nnfLen out)) + 22 + 2 * (bankLenSum bigBank + nnfLen out)` |
| `certBankPadPrefix` | Zero-cut prefix padding `CertRW (bankNNF smallBank out :: side) → CertRW (bankNNF (extra ++ smallBank) out :: side)` | `≤ rwLen p.1 + extra.length * (8 + 2 * seqWidth side + 2 * (bankLenSum extra + bankLenSum smallBank + nnfLen out))` |
| `certBankWeakeningCutWithTauts` | Closed-to-closed superset bank weakening `CertRW [bankNNF smallBank out] → CertRW [bankNNF bigBank out]` for ANY `smallBank ⊆ bigBank` with explicit per-clause tautologies | Explicit closed-form bound `certBankWeakeningCutWithTauts_rwLen_le` |
| `liftCertRW_to_superset_bank` | Automatic closed-to-closed `CertRW [bankNNF smallBank out] → CertRW [bankNNF bigBank out]` using `rwProof_alpha_tautology` | Inherits `certBankWeakeningCutWithTauts_rwLen_le` |
| `liftAllSet0CertRW_to_superset_bank` | Automatic closed-to-closed `CertRW [.allSet 0 (bankNNF smallBank out)] → CertRW [.allSet 0 (bankNNF bigBank out)]` | Valid for ANY set-quantifier-free, shadowing-free `smallBank ⊆ bigBank` |
| `certW1LiftToSupersetBank` | Concrete lift of W1 (`certW1ArithSummary`, `51` clauses) into ANY superset flat bank `bigBank` (covering the `221`-clause `D4FiniteHorizonLiteral.clauses` bank, `706`-clause `context706`, `789`-guard `08ae60bf` flat bank, and `799`-clause `D4Raster799.context`) | **`< 2 ^ 35`** (`bigBank.length ≤ 800`, `bankLenSum ≤ 2.5M`); **`< 2 ^ 38 < tower 5`** (`bigBank.length ≤ 1000`, `bankLenSum ≤ 20M`) |

### 2.2 Part 2 — Unified Bank-Guarded Master W1+W2+W3 Assembly (`certD4GeometryW123BankAssembly`)

Assembles **W1** (`certD4GeomW1ArithBlock`, `51` arithmetic clauses + `7` ACA₀ inductions + all `14` `D4GeometryArithmetic` functions), **W2** (`certD4GeomW2ScanBlock`, `4` scan inductions + `3` indicator readouts + `3` scan laws + `1 ≠ 0`), and **W3** (`certD4GeomW3HornReadoutBlock`, closed 2-clause readout `704/705` + widest arity-8 `h546` cl. `699` + 9-factor `f503` unpacker + `4` `ValueAdjacent` laws) into ONE closed, `checkDomain`-certified, `noShadowingNNF`-clean `TargetCalculus.RWProof`:

| Theorem / Certificate | Statement / Guarantee |
|---|---|
| `certD4GeometryW123BankAssembly` | `CertRW [d4GeometryW123BankAssemblyTarget]` |
| `certD4GeometryW123BankAssembly_checkDomain` | `checkDomain certD4GeometryW123BankAssembly.1` |
| `d4GeometryW123BankAssemblyTarget_noShadowing` | `noShadowingNNF [] [] d4GeometryW123BankAssemblyTarget = true` |
| `d4GeometryW123BankAssemblyTarget_nnfLen_le` | `nnfLen d4GeometryW123BankAssemblyTarget ≤ 450,000` |
| `certD4GeometryW123BankAssembly_rwLen_le` | **`rwLen certD4GeometryW123BankAssembly.1 ≤ 12,040,000,000`** |
| `certD4GeometryW123BankAssembly_rwLen_lt_2_34` / `_lt_2_35` / `_lt_tower5` | **`rwLen < 2 ^ 34 < 2 ^ 35 < tower 5`** |
| `certD4GeometryW123BankAssembly_sound` | `∀ env : Env, holdsNNF env d4GeometryW123BankAssemblyTarget` (via `rwProof_sound_sequent`) |
| `certD4GeometryW123BankAssembly_extract_nat` | Extracts the ENTIRE W1 (20 graph-realization & PA identity theorems across all 14 functions for any graph set `S` satisfying `w1Clauses51`) + W2 (9 readout/scan laws) + W3 (9-factor `f503` unpack + 4 `ValueAdjacent` laws) contract over `Nat` directly from `certD4GeometryW123BankAssembly` |
| `certD4GeometryW123_unpack_all9_unit_readings` | All-9 unit-reading corollary (`0 < n, 0 < d, 0 < D, n ∣ d, d ∣ D, w = c, pCoarse ≠ 0, pFine ≠ 0, 2^(n+1)*diffSum ≤ D*D`) |
| `certD4GeometryW123SupersetGuarded` | Parametric W1+W2+W3 assembly lifting W1 into ANY superset flat bank `bigBank` (`w1Clauses51 ⊆ bigBank`) with `+0` open weakening cost and proved **`rwLen < 2 ^ 35`** (`bigBank.length ≤ 800`, `bankLenSum ≤ 2.5M`) |

### 2.3 Part 3 — W1+W2+W3 + E11/D4 Budget Inequalities Assembly (`certD4GeometryW123WithBudgets`)

- **`certD4GeometryW123WithBudgets`**: conjoins `certD4GeometryW123BankAssembly` with `D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull` (live `#eval rwLen = 42,246,348`, `nnfLen = 1,970`), with `checkDomain`, `noShadowingNNF = true`, `rwLen ≤ 12,042,000,000 + rwLen certD4AndE11BudgetsFull.1`, semantic soundness, and `certD4GeometryW123WithBudgets_extract_nat` extracting both W1+W2+W3 and all 12 E11/D4 budget inequalities (`349+350+32=731`, `2*731<2048`, coarse-to-fine `L²`, D4 half-radius `9k≤4m` & `12k≤5m`, quarter-out `18p≤13n` & `24p≤17n`, mismatch margins, and 5-term Cauchy-Schwarz).

### 2.4 Part 4 — Modular W4 Plug-In Combinators & W5 Master Budgets

- **`assembleD4FullBankWithColoring`**: accepts ANY closed, shadowing-free W4 `AllUnitPathColoring` certificate `pW4 : CertRW [w4Form]` and produces `CertRW [.and d4GeometryW123BankAssemblyTarget w4Form]` with:
  - `checkDomain`, `noShadowingNNF = true`, soundness (`assembleD4FullBankWithColoring_sound`),
  - `assembleD4FullBankWithColoring_rwLen_le` (`≤ 12,041,000,000 + 2 * nnfLen w4Form + rwLen pW4.1`),
  - **`assembleD4FullBankWithColoring_rwLen_lt_2_35`** & **`_lt_tower5`** (whenever `rwLen pW4.1 < 2 ^ 32` and `nnfLen w4Form ≤ 1,000,000`).
- **`assembleD4SupersetBankWithColoring`**: combines `certD4GeometryW123SupersetGuarded` (over ANY superset flat bank `bigBank` with `w1Clauses51 ⊆ bigBank`) with ANY W4 `CertRW [w4Form]`, proved **`< 2 ^ 36 < tower 5`** (`bigBank.length ≤ 800`, `bankLenSum ≤ 2.5M`, `rwLen pW4.1 < 2^32`, `nnfLen w4Form ≤ 1M`).
- **`certDemoSmallBankOpen` / `certDemoBigBankOpen` / `certDemoBigBankClosed`**: live-evaluable concrete `2`-clause → `5`-clause reordered superset weakening witness verifying **`rwLen = 28 → 28` (`delta = 0`)** live under `#eval`.
- **`d4_w5_full_bank_assembly_rwLen_lt_2_36`** & **`d4_w5_full_bank_assembly_rwLen_lt_tower5`**:
  `rwLen certD4GeometryW123BankAssembly.1 + 2^32 + 2^34 + 2^28 < 2^36 < 2^40 < tower 5`.

---

## 3. Explicit Scope Boundary

- **Proved in Packet W5 (`D4GeometryBankAssemblyRW.lean`):**
  1. Unified closed W1+W2+W3 bank-guarded `CertRW` assembly (`certD4GeometryW123BankAssembly`, `< 2 ^ 34 < 2 ^ 35 < tower 5`) with full soundness and `Nat` extraction across all 14 arithmetic functions, 3 readouts, 3 geometric scans, 9-factor `f503` unpack, and 4 `ValueAdjacent` laws.
  2. Combined W1+W2+W3 + all 12 `D4AndE11BudgetInequalitiesRW` budget laws (`certD4GeometryW123WithBudgets`).
  3. Exact `+0` RW-cost open bank weakening (`certD4BankWeakening_zeroOverhead`) and closed-to-closed superset bank lifting (`liftCertRW_to_superset_bank`, `liftAllSet0CertRW_to_superset_bank`, `certW1LiftToSupersetBank`) for arbitrary flat superset banks (`221`-clause, `706`-clause, `789`-guard `08ae60bf`, `799`-clause).
  4. Modular W4 plug-in combinators (`assembleD4FullBankWithColoring`, `assembleD4SupersetBankWithColoring`) ready for immediate 1-line instantiation once `D4AllUnitPathColoringRW.olean` completes compilation.
- **Not claimed as instantiated in this module:**
  - `D4AllUnitPathColoringRW.olean` was still compiling in parallel when Packet W5 was built, so W4 is NOT imported or concretely instantiated here; once W4 finishes, passing `D4AllUnitPathColoringRW.certD4GeomW4AllUnitColoring` into `assembleD4FullBankWithColoring` immediately yields the closed W1+W2+W3+W4 proof (`< 2 ^ 35 < tower 5`).

---

## 4. Verbatim Live `#eval rwLen` & `#print axioms` Audit Output (`78 / 78` Public Declarations)

Executed via standalone `lean.exe --stdin -j 1 -R .` against `ProtocolC/D4GeometryBankAssemblyRW.olean` (`AUDIT_EXIT=0`):

```text
PUBLIC_DECL_COUNT=78
AUDIT_EXIT=0
demoSmallBankOpen:    rwLen=28
demoBigBankOpen:      rwLen=28  (delta=0)
demoBigBankClosed:    rwLen=1674
w2ScanBlock:          rwLen=339440  nnfLen=400
w3HornReadoutBlock:   rwLen=805727  nnfLen=4931
d4AndE11BudgetsFull:  rwLen=42246348  nnfLen=1970
'ProtocolC.D4GeometryBankAssemblyRW.noSetQuantNNF' does not depend on any axioms
'ProtocolC.D4GeometryBankAssemblyRW.noSetQuant_dual' depends on axioms: [propext]
'ProtocolC.D4GeometryBankAssemblyRW.noSetQuant_bankNNF' depends on axioms: [propext]
'ProtocolC.D4GeometryBankAssemblyRW.noShadowing_setBound_of_noSetQuant' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.freeForSet_0_0_of_noSetQuant' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.substSet_0_0_of_noSetQuant' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.noShadowing_allSet0_of_noSetQuant' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.noShadowSeq_append' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.noShadowSeq_map_dual' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.bankNNF_append' depends on axioms: [propext]
'ProtocolC.D4GeometryBankAssemblyRW.bankLenSum_append' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.holdsNNF_bankNNF_imp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4BankWeakening_zeroOverhead' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4BankWeakening_zeroOverhead_rwLen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.liftOpenCertRW_to_superset_bank' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.liftOpenCertRW_to_superset_bank_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.liftOpenCertRW_to_superset_allSet0' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.liftOpenCertRW_to_superset_allSet0_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certBankPadPrefix' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certBankPadPrefix_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.sumTautRwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certBankWeakeningCutWithTauts' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certBankWeakeningCutWithTauts_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.liftCertRW_to_superset_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.liftAllSet0CertRW_to_superset_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certW1LiftToSupersetBank' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certW1LiftToSupersetBank_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certW1LiftToSupersetBank_rwLen_lt_2_35' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certW1LiftToSupersetBank_rwLen_lt_2_38' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certW1LiftToSupersetBank_rwLen_lt_tower5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.d4GeometryW123BankAssemblyTarget' does not depend on any axioms
'ProtocolC.D4GeometryBankAssemblyRW.d4GeometryW123BankAssemblyTarget_noShadowing' depends on axioms: [propext,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.d4GeomW1ArithTarget_nnfLen_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.d4GeometryW123BankAssemblyTarget_nnfLen_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123BankAssembly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123BankAssembly_checkDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123BankAssembly_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123BankAssembly_rwLen_lt_2_34' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123BankAssembly_rwLen_lt_2_35' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123BankAssembly_rwLen_lt_tower5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123BankAssembly_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.d4Pair' does not depend on any axioms
'ProtocolC.D4GeometryBankAssemblyRW.evalTerm_w1_numTerm' depends on axioms: [propext]
'ProtocolC.D4GeometryBankAssemblyRW.evalTerm_w1_pairTerm' does not depend on any axioms
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123BankAssembly_extract_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123_unpack_all9_unit_readings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.d4GeometryW123SupersetTarget' does not depend on any axioms
'ProtocolC.D4GeometryBankAssemblyRW.d4GeometryW123SupersetTarget_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123SupersetGuarded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123SupersetGuarded_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123SupersetGuarded_rwLen_lt_2_35' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.d4GeometryW123WithBudgetsTarget' does not depend on any axioms
'ProtocolC.D4GeometryBankAssemblyRW.d4GeometryW123WithBudgetsTarget_noShadowing' depends on axioms: [propext,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123WithBudgets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123WithBudgets_checkDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123WithBudgets_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123WithBudgets_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certD4GeometryW123WithBudgets_extract_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.assembleD4FullBankWithColoring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.assembleD4FullBankWithColoring_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.assembleD4FullBankWithColoring_checkDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.assembleD4FullBankWithColoring_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.assembleD4FullBankWithColoring_rwLen_lt_2_35' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.assembleD4FullBankWithColoring_rwLen_lt_tower5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.assembleD4FullBankWithColoring_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.assembleD4SupersetBankWithColoring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.assembleD4SupersetBankWithColoring_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.assembleD4SupersetBankWithColoring_rwLen_lt_2_36' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.assembleD4SupersetBankWithColoring_rwLen_lt_tower5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.assembleD4SupersetBankWithColoring_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.demoSmallBank2' does not depend on any axioms
'ProtocolC.D4GeometryBankAssemblyRW.demoBigBank5' does not depend on any axioms
'ProtocolC.D4GeometryBankAssemblyRW.certDemoSmallBankOpen' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certDemoBigBankOpen' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certDemoBankWeakening_zeroOverhead_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.certDemoBigBankClosed' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.d4_w5_full_bank_assembly_rwLen_lt_2_36' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryBankAssemblyRW.d4_w5_full_bank_assembly_rwLen_lt_tower5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
