# Protocol C Transitive `native_decide` / `sorry` / Axiom Audit (`PC-AUDIT-ND`)

Read-only transitive audit of every `.lean` source file across BOTH the **Protocol C Lean closure (`protocol_c_lean/`)** and **Astra's Lean suite (`unit-distance-cutoff/`)** under Lean `4.30.0-rc2` (`commit 3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc`), paired with pure-kernel `Init`-only replacement templates (`ProtocolC_NoNativeDecideHelpers.lean`).

- **Scanner**: `audit_lean_axioms_and_native_decide.py` (comment- and string-literal-aware Lean 4 lexer + directed `import` graph transitive closure; RAM `24.6 / 34.3 MB` < `400 MB` cap).
- **Machine-readable output**: `lean_native_decide_audit.json`.
- **Pure-kernel helper templates**: `ProtocolC_NoNativeDecideHelpers.lean` (compiled directly with `lean.exe` `v4.30.0-rc2`, `Init` only, `0` `sorry`, `0` `native_decide`, elapsed `1.41s`, Peak WS `294.7 MB` / Peak Private `144.9 MB` < `350 MB` cap).

---

## 1. Executive Summary Counts

| Suite | `.lean` Files | Total Lines | `native_decide` (Direct Files / Occ. / Transitive Files) | `sorry` / `admit` Tactics | Direct Project `axiom` | `unsafe` / `implemented_by` / `extern` | Direct `ofReduceBool` / `trustCompiler` | Clean of `native_decide` |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| **`protocol_c_lean/`** | **22** | 29,998 | **0 / 0 / 0** | **0 / 0** | **1 file (`2` axioms)** | **0 / 0 / 0** | **0 / 0** | **22 / 22 (100.0%)** |
| **`unit-distance-cutoff/`** | **1,078** | 134,607 | **101 / 971 / 173** | **0 / 0** | **0** *(1 transitive via `ProtocolC.FriedmanBridge`)* | **0 / 0 / 0** | **0 / 0** | **905 / 1,078 (84.0%)** |

Key findings:
1. **Protocol C's Lean closure (`protocol_c_lean/`, 22 files, 29,998 lines) is 100% FREE of `native_decide`, `sorry`, `admit`, `unsafe`, `implemented_by`, `extern`, `Lean.ofReduceBool`, and `Lean.trustCompiler`**, and has **0 cross-imports from `unit-distance-cutoff/`**.
2. The **only** project axioms anywhere in `protocol_c_lean/` are the **2 documented external published-theorem axioms** declared in `protocol_c_lean/ProtocolC/PublishedAssumptions.lean`:
   - `kruskal_tree_theorem_1960`
   - `friedman_2001_n4_lower_bound`
   Transitively depended on by `8` Protocol C modules (`ProtocolC.lean`, `MainTheorem.lean`, `PureIntegration.lean`, `FriedmanBridge.lean`, `A2LifetimeRank28.lean`, `BlockBadTreeEncoding.lean`, `CombStartup.lean`, `PublishedAssumptions.lean`), while all `14` kernel/replay/calculus/shard modules (`A1Decoder`, `A2ControlledDescent`, `A4LemmaPool`, `CalculusConversion`, `LiveShardChecks`, `M1FactoredHalt`, `PRInterpretation`, `RealShardReplay`, `ReceiptComposition`, `SemanticGlue`, `TargetCalculus`, `TargetIFormula`, `Tree3Def`, `VerifiedReplay`) have **0 project axioms**.
3. Across all **1,078 `.lean` files** in `unit-distance-cutoff/`:
   - **`0` `sorry`**, **`0` `admit` tactics**, **`0` direct `axiom`s**, **`0` `unsafe`**, **`0` `implemented_by`**, **`0` `extern`**. *(Note: `6` files use `admit` solely as a parameter/predicate identifier such as `(admit : ℕ → ℕ → Prop)` and `(admit := admit)`; `0` tactic uses.)*
   - **`101` files** directly contain **`971` `native_decide` occurrences**, transitively tainting **`173` files** (`101` direct + `72` indirect-only), leaving **`905 / 1,078` (`84.0%`) completely clean**.

---

## 2. Critical-Path vs Non-Blocking Classification of All `native_decide` Modules

### A. Current Protocol C Closure (`protocol_c_lean/`): **0 Blocking Modules**
- **Direct `native_decide`**: `0`
- **Transitive `native_decide`**: `0`
- **Cross-imports from `unit-distance-cutoff/`**: `0` *(Only one reverse import exists: `unit-distance-cutoff/Tree3ThreeLetterStartup.lean` imports `ProtocolC.FriedmanBridge`.)*

### B. Exact `unit-distance-cutoff/` Dependency Structure: **100% Confined to Two Compiled-Machine Families**

All **101** direct `native_decide` modules (`971` occurrences) live exclusively in **two** module families:

| Family / Island | Direct Modules | Direct `native_decide` Occ. | Transitively Tainted Modules | Blocking Status for Protocol C |
| --- | ---: | ---: | ---: | --- |
| **`Tree3Seed*`** *(compiled seed-machine row/register/flag certificates)* | **50** | **653** | **173** *(root `Tree3SeedTagFourOriginal` is imported by all 173 tainted modules!)* | **Critical-path taint risk IF imported** into Protocol C without pure-kernel replacement (NOT currently imported by `ProtocolC`) |
| **`Tree3Joined*`** *(joined polynomial/word/arithmetic instruction certificates)* | **51** | **318** | **65** *(all 65 also transitively import `Tree3Seed*`)* | **Non-blocking standalone analytic/instruction certificates** unless imported into Protocol C (NOT currently imported by `ProtocolC`) |
| **All other 977 modules** (`Tree3C1*`, `Tree3E11*`, `Tree3D4*`, `Tree3E8*`, `Tree3E10*`, `Tree3Cap*`, etc.) | **0** | **0** | **0** *(outside the 46 downstream `Tree3Selected*`/`Tree3Projection*`/`Tree3Gram*`/`Tree3Incoming*`/`Tree3Source*`/`Tree3SuccessorProjection*`/`Tree3PhysicalMomentRegisters` importers of `Tree3Seed*`)* | **Clean / Non-blocking** |

### C. Spotlight on Key Referenced Modules

| Module (`unit-distance-cutoff/`) | Direct `native_decide` | Transitive `native_decide` Deps | Imported by `ProtocolC`? | Status |
| --- | ---: | ---: | --- | --- |
| `Tree3SeedTagFourCheck.lean` | **0** | **0** | No | **100% pure kernel (clean)** |
| `Tree3SeedTagFourVM.lean` | **0** | **0** | No | **100% pure kernel (clean)** |
| `Tree3SeedTagFourOriginal.lean` | **1** | **1** | No | **Root taint node** (`172` transitive importers — replacing this single `native_decide` is prerequisite #1 to de-taint the seed DAG!) |
| `Tree3SeedTagFourWord.lean` | **9** | **2** | No | Direct taint (`171` transitive importers) |
| `Tree3SeedTagFourPhysical.lean` | **3** | **4** | No | Direct taint (`165` transitive importers) |
| `Tree3SeedTagFourStack.lean` | **0** | **2** | No | Indirect taint via `Tree3SeedTagFourOriginal`, `Tree3SeedTagFourWord` |
| `Tree3SelectedSourceFamily.lean` | **0** | **49** | No | Indirect taint via `49` `Tree3Seed*` modules |
| `Tree3SelectedSourceTower.lean` | **0** | **48** | No | Indirect taint via `48` `Tree3Seed*` modules |

### D. Top 15 Direct `native_decide` Modules in `unit-distance-cutoff/`

| Module | Family | Direct `native_decide` | Transitive Importers | Primary Idiom |
| --- | --- | ---: | ---: | --- |
| `Tree3SeedInvalidPrefix` | `Tree3Seed` | 47 | 96 | Register/flag list subset & exclusion |
| `Tree3SeedValidPrefix` | `Tree3Seed` | 43 | 122 | Register/flag list subset & exclusion |
| `Tree3SeedSingletonDenominator` | `Tree3Seed` | 40 | 156 | Instruction-row block checker (`checked originalProgram ...`) |
| `Tree3SeedEuclidean` | `Tree3Seed` | 39 | 149 | Block verifier (`verified ... = true`) |
| `Tree3SeedGeneralBit` | `Tree3Seed` | 31 | 126 | Register/flag subset & finite lookup |
| `Tree3SeedHoleProjection` | `Tree3Seed` | 28 | 112 | Register/flag list subset (`cleared ⊆ flags`) |
| `Tree3SeedKeyProjection` | `Tree3Seed` | 28 | 137 | Register/flag list subset (`cleared ⊆ flags`) |
| `Tree3JoinedWordIteration` | `Tree3Joined` | 27 | 12 | Register membership & finite lookup |
| `Tree3SeedOraclePreparation` | `Tree3Seed` | 26 | 130 | Register/flag list subset (`cleared ⊆ flags`) |
| `Tree3JoinedWordAtoms` | `Tree3Joined` | 24 | 17 | Register membership (`∈ used`) |
| `Tree3JoinedArithmeticAtoms` | `Tree3Joined` | 23 | 34 | Register membership (`∈ used`) |
| `Tree3SeedKeyHeight` | `Tree3Seed` | 21 | 138 | Guarded flag disjointness (`∀ j ∈ flags, j ≠ ... → j ∉ dirty`) |
| `Tree3JoinedOrdinaryTest` | `Tree3Joined` | 20 | 1 | Block checker (`checked noCalls install = true`) |
| `Tree3SeedSingletonReturns` | `Tree3Seed` | 20 | 162 | Program row lookup (`originalProgram 3651 = .dec ...`) |
| `Tree3SeedSingletonClamp` | `Tree3Seed` | 18 | 157 | Instruction-row block checker (`checked originalProgram ...`) |

### E. Idiom Breakdown Across All `971` `native_decide` Occurrences

| Idiom Category | Occurrences | Pure-Kernel Replacement in `ProtocolC_NoNativeDecideHelpers.lean` |
| --- | ---: | --- |
| Finite register/flag membership, subset, disjointness | 238 | `subsetBool_sound`, `sortedSubsetBool_sound` (`O(n+m)`), `disjointBool_sound`, `filteredDisjointBool_sound`, `nodupBool_sound` |
| Instruction-row & block trace checkers (`checked`/`verified`) | 141 | `checkTraceBool_sound` (`by rfl` reflection into `Steps`) |
| Program row & address-table lookups (`originalProgram`, `address`) | 61 | `BinTable.checkBatchBool_sound` (`O(log N)` balanced tree + `by rfl`) |
| Finite case-splits / boolean exhaustion (`cases ... <;>`) | 47 | `allFinBool_sound` (`by rfl`) |
| Finite bijection / inverse checks (`forward (back i) = i`) | 6 | `bijectionBool_sound` (`by rfl`) |
| Other finite arithmetic / bit-slice / table checks | 478 | `checkBitSliceBool_sound` + `allFinBool_sound` / `by rfl` / `by decide` |

---

## 3. Pure-Kernel Helper Verification (`ProtocolC_NoNativeDecideHelpers.lean`)

Compiled standalone with Lean `4.30.0-rc2` (`Init` ONLY — zero Mathlib, zero `sorry`, zero `native_decide`):
- **Compile status**: `ExitCode = 0`, `Elapsed = 1.41s`, `PeakWS = 294.7 MB`, `PeakPrivate = 144.9 MB` (`< 350 MB` cap).
- **Verified `#print axioms` output** (ALL strictly `⊆ {propext, Quot.sound} ⊆ {propext, Classical.choice, Quot.sound}`; **0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`, 0 `sorryAx`, 0 `Classical.choice`**):
  - `[propext]`: `BinTable.checkBatchBool_sound`, `checkTraceBool_sound`, `allFinBool_sound`, `bijectionBool_sound`, `checkBitSliceBool_sound`, `demo_bintable_rows`, `demo_counter_block_steps`, `demo_fin16_bijection`, `demo_bit_slice_tag7`.
  - `[propext, Quot.sound]`: `subsetBool_sound`, `sortedSubsetBool_sound`, `filteredDisjointBool_sound`, `demo_sorted_flag_subset`.

---

## 4. Repo-Portable Replay Commands

```powershell
$env:PYTHONDONTWRITEBYTECODE = "1"
# Optional: $env:PROTOCOL_C_ASTRA_CUTOFF = "<path-to-unit-distance-cutoff>"

# 1. Re-run transitive Lean axiom / native_decide / sorry audit (< 40 MB RAM)
python -B audit_lean_axioms_and_native_decide.py

# 2. Compile pure-kernel Init-only replacement templates & print axioms (< 300 MB RAM)
& "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.30.0-rc2\bin\lean.exe" ProtocolC_NoNativeDecideHelpers.lean
```
