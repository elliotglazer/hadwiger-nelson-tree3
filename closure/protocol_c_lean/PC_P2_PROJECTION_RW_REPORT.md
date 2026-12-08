# Protocol C Slot F Report: `ProtocolC/P2WitnessProjectionRW.lean` (`CP-P2-WITNESS-PROJECTION-RW`)

## 1. Executive Summary & Exact Correspondence to Astra's `P2.second`

`ProtocolC/P2WitnessProjectionRW.lean` implements the kernel-verified, pure-`Init` target-calculus (`TargetCalculus.RWProof`, `checkDomain`-certified `CertRW`) witness-projection and witness-lifting combinator library corresponding directly to Astra's Phase 16 `P2.second` reduction (`Tree3GramPhase16P2.second = n3178` and `r2_b6_cap_rows/PHASE16_SUMMARY.md`).

### Exact Structural Correspondence (`P2.second` / `n3178`)
In `Tree3GramPhase16P2.lean` (`Tree3GramPhase16P2.full = .imp first (.imp second discharged)` with `first = n89`, `second = n3178`, `discharged = n3280`):
1. **Balanced Depth-3 8-Field Conjunction Tree (`p2SecondTree8`):**
   `n3178` is an exact balanced depth-3 conjunction of 8 closed fields:
   ```text
   n3178 = ((n1748 ∧ n18) ∧ (n1816 ∧ n1985)) ∧ ((n2005 ∧ n2215) ∧ (n2486 ∧ n3175))
   ```
   - **Field 1 (`n1748`):** The first quantified witness field:
     `∀S₀ ∀v₂₇₃₃ ∀v₂₇₀₀ ∀v₂₇₀₁, (v₂₇₀₀ ≠ v₂₇₃₃ → v₂₇₀₁ ≠ v₂₇₃₃ → v₂₇₀₁ ≠ v₂₇₀₀ → ∃S₂₃ ∃S₂₁ ∃S₅₅ ∃S₇₃ ∃S₇₄ ∃S₇₅ ∃S₇₆ ∃S₇₇ ∃S₇₈ ∃S₇₉ ∃S₈₀ ∃S₈₁ ∃S₈₂ ∃S₈₃, (n270 ∧ n1726))`
     (exact Phase 15 `N2` 14-set-witness block `V23, V21, V55, V73..V83`, whose first 8 second-order set binders are literally `[23, 21, 55, 73, 74, 75, 76, 77]`, corresponding to nodes `n1741..n1734`).
   - **Fields 2–8 (`[n18, n1816, n1985, n2005, n2215, n2486, n3175]`):** The seven remaining closed fields (`n18` pair injectivity `same_pair`, plus auxiliary L2 obligations `n1816`, `n1985`, `n2005`, `n2215`, `n2486`, `n3175`) that are reducible to `F1` via target-calculus projections.
2. **Bidirectional Certified Target-Calculus Reductions:**
   - **Existential Field Projection (`certProjectExistentialFirst` & `certProject8FieldsToFirst`):** Given ANY certified proof `CertRW [∃w1 ∃w2 … ∃wk, (A1 ∧ Rest)]` (supporting arbitrary mixed first-order `.num x` and second-order `.set U` binders), constructs a literal `checkDomain`-certified `RWProof` of `CertRW [∃w1, A1]` whenever `w2..wk` are fresh for `A1`, with an explicit linear-in-`k` `rwLen` upper bound (`certProjectExistentialFirst_rwLen_le`, `certProject8FieldsToFirst_rwLen_le`).
   - **Functional / Equational Lifting from First Witness (`certLiftFirstWitnessToKFields` & `certLiftFirstWitnessTo8Fields`):** Given `p1 : CertRW [∃w1, A1]` and a target-calculus projection/witness-construction proof `pProj : CertRW [dualNNF A1, peelExChain specs (∃w2..wk, Matrix)]` supplying explicit term witnesses (`ExWitnessSpec.num x t`) or second-order set variable aliases (`ExWitnessSpec.set U V`), constructs a literal `checkDomain`-certified `RWProof` of `CertRW [∃w1 ∃w2 … ∃wk, Matrix]` with an exact closed-form `rwLen` identity (`certLiftFirstWitnessToKFields_rwLen_eq`, `certLiftFirstWitnessTo8Fields_rwLen_eq`).
   - **Exact 8-Field `P2.second` Balanced Tree Projection & Assembly (`p2SecondTree8`, `certP2SecondProjectToFirst`, `certP2SecondAssembleFromFirstAndSeven`):**
     - `certP2SecondProjectToFirst` projects `CertRW [p2SecondTree8 F1..F8]` to `CertRW [F1]` in 3 certified `certAndElimLeft` steps with exact closed-form `rwLen` identity (`certP2SecondProjectToFirst_rwLen_eq`).
     - `certP2SecondAssembleFromFirstAndSeven` assembles `CertRW [p2SecondTree8 F1..F8]` from `p1 : CertRW [F1]` plus 7 certified target-calculus projections `q2..q8 : CertRW [dualNNF F1, F_i]` with exact closed-form `rwLen` identity (`certP2SecondAssembleFromFirstAndSeven_rwLen_eq`, showing exact `8 × rwLen p1` reuse + `∑ rwLen q_i` + linear tree-assembly overhead).
   - **Zero-Shadowing `scopeAlphaNormNNF` Bridges (`certProject8FieldsScopeNorm`, `certLiftFirstTo8FieldsScopeNorm`):** Lift both 8-field projection and 8-field witness assembly end-to-end into `scopeAlphaNormNNF` coordinates via `transfer_from_scope_single_cut` and `scopeBridgeTo`, preserving `noShadowingNNF [] [] = true` at every intermediate node.

## 2. Build, Footprint, and Hygiene Metrics

| Metric | Value |
|---|---|
| Source file | `ProtocolC/P2WitnessProjectionRW.lean` |
| Imports (ZERO Mathlib) | `ProtocolC.TargetCalculus`, `ProtocolC.RWProofCombinatorLibrary`, `ProtocolC.AlphaNormProofLifting`, `ProtocolC.ScopeDepthAlphaNormalizer` |
| Lines / Bytes | `1,481` lines / `80,564` bytes |
| Source SHA-256 | `65ff0e39290114fba4751a7ca7d6c6484e668c078206067987534212de53fe50` |
| `.olean` size / SHA-256 | `3,799,136` bytes / `2c6a29add6c87922f3432f814cea707e198ab2e8d84d21049f2d4d9ff82efa25` |
| Standalone `lean.exe -j 1 -o` exit / warnings | `EXIT=0`, `0` errors, `0` warnings |
| Build time (standalone) | `12.36 s` (RSS run: `15.65 s`) |
| Peak RSS | `447.54 MB` (`< 500 MB` cap) |
| Declarations | `2` inductive types (`WitnessBinder`, `ExWitnessSpec`), `39` public theorems (`+8` private), `62` public defs (`+2` private) |
| Code-only hygiene | `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, `0` `unsafe`, `0` Mathlib, `0` BOM, `0` hardcoded paths |

## 3. Live `#eval rwLen` Benchmark Results (All Certified `< 2^24 = 16,777,216`)

All 9 benchmark proofs are live `CertRW` terms (`checkDomain = true`, `noShadowingNNF [] [] = true`), with both kernel-proved bounds (`p2_witness8_live_benchmark`) and exact live `#eval rwLen` evaluations:

| Benchmark | Structure | Formula `nnfLen` | Live `#eval rwLen` | Share of `2^24` | `noShadowingNNF` |
|---|---|---:|---:|---:|:---:|
| `bench8Num_firstProof` | `∃x10, (x10 = x10)` | `38` | `154` | `0.0009%` | `true` |
| `bench8Num_liftedProof` | 8 numeric witnesses `[10..17]` lifted from `w1` | `401` | `10,697` | `0.0638%` | `true` |
| `bench8Num_projectedProof` | 8 numeric witnesses `[10..17]` projected to `w1` | `38` | `19,088` | `0.1138%` | `true` |
| `bench8Num_scopeNormProof` | Round-trip `scopeAlphaNormNNF` pullback + 8-field projection + re-norm | `38` | `53,841` | `0.3209%` | `true` |
| `bench8Set_firstProof` | `∃S23, (0 ∈ S23 ∨ 0 ∉ S23)` (leading `N2` set witness) | `82` | `714` | `0.0043%` | `true` |
| `bench8Set_liftedProof` | 8 second-order set binders `[23,21,55,73,74,75,76,77]` (`n1741..n1734`) lifted from `V23` | `1,533` | `34,832` | `0.2076%` | `true` |
| `bench8Set_projectedProof` | 8 second-order set binders `[23,21,55,73,74,75,76,77]` projected to `V23` | `82` | `65,455` | `0.3901%` | `true` |
| `benchP2Tree_assembled` | Exact depth-3 8-field `P2.second` tree assembled from `F1` + 7 projections | `152` | `7,673` | `0.0457%` | `true` |
| `benchP2Tree_projectedToFirst` | Exact depth-3 8-field `P2.second` tree projected back to `F1` | `82` | `17,485` | `0.1042%` | `true` |

Note: Even the largest single benchmark (`65,455` RW symbols) sits more than `256×` below `2^24` (`16,777,216`) and more than `245,000×` below Astra's closed `P2` proof cost (`16,089,000,180 < 2^34`).

## 4. Key Exported API & Theorems (`39` Public Theorems)

- **Section 1 — Certified Core Quantifier & Conjunction Combinators:**
  - `substSetNNF_self`, `freeForSetNNF_self`
  - `noShadowing_of_ex`, `noShadowing_of_all`, `noShadowing_of_exSet`, `noShadowing_of_allSet`
  - `certExNumIntro` / `certExNumIntro_rwLen`, `certExSetIntro` / `certExSetIntro_rwLen`
  - `certAllNumIntroSide` / `certAllNumIntroSide_rwLen`, `certAllSetIntroSide` / `certAllSetIntroSide_rwLen`
  - `certAndElimLeft` / `certAndElimLeft_rwLen`, `certAndElimRight` / `certAndElimRight_rwLen`
- **Section 2 — General `k`-Field & 8-Field Existential Projection:**
  - `WitnessBinder`, `wrapOneEx`, `wrapOneAll`, `wrapExBinders`, `wrapAllBinders`, `freshForForm`, `allFreshForForm`
  - `dualNNF_wrapOneEx`, `dualNNF_wrapExBinders`
  - `noShadowing_wrapOneEx_body`, `noShadowing_wrapOneAll_body`, `noShadowing_wrapExBinders_body`
  - `freshForForm_self_ex`, `freshForForm_wrapOneEx`
  - `certAllOneIntroSide` / `certAllOneIntroSide_rwLen`, `certAllBindersIntroSide` / `certAllBindersIntroSide_rwLen`
  - `nnfLen_wrapAllBinders_le`, `allOneCost_le`, `allBindersCost_le`, `certExOneSelfIntro_rwLen`
  - `certProjectExistentialFirst` / `certProjectExistentialFirst_rwLen_le`
  - `certProject8FieldsToFirst` / `certProject8FieldsToFirst_rwLen_le`
- **Section 3 — Functional / Equational Witness Lifting & Exact `P2.second` 8-Field Tree:**
  - `ExWitnessSpec`, `peelOneEx`, `peelExChain`, `allowedExChain`
  - `noShadowing_peelOneEx`, `noShadowing_peelExChain`
  - `certIntroExOne` / `certIntroExOne_rwLen`, `certIntroExChain` / `certIntroExChain_rwLen_eq`
  - `certLiftFirstWitnessToKFields` / `certLiftFirstWitnessToKFields_rwLen_eq`
  - `certLiftFirstWitnessTo8Fields` / `certLiftFirstWitnessTo8Fields_rwLen_eq`
  - `p2SecondTree8` / `p2SecondTree8_noShadowing`
  - `certP2SecondProjectToFirst` / `certP2SecondProjectToFirst_rwLen_eq`
  - `certP2SecondAssembleFromFirstAndSeven` / `certP2SecondAssembleFromFirstAndSeven_rwLen_eq`
  - `certProject8FieldsScopeNorm`, `certLiftFirstTo8FieldsScopeNorm`
- **Section 4 — Concrete Live 8-Field `P2.second` Benchmarks:**
  - `bench8Num_noShadow`, `bench8Set_noShadow`, `p2_witness8_live_benchmark`

## 5. Axiom Audit (`#print axioms` on ALL 39 Public Theorems + 8 Main Combinator Defs)

Every single public theorem and combinator definition depends strictly on Lean's standard core axioms `⊆ {propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms):

- **Zero axioms (`2` theorems):**
  `dualNNF_wrapOneEx`, `dualNNF_wrapExBinders`
- **`[propext, Quot.sound]` (`17` theorems + `1` main def):**
  `noShadowing_of_ex`, `noShadowing_of_all`, `noShadowing_of_exSet`, `noShadowing_of_allSet`, `noShadowing_wrapOneEx_body`, `noShadowing_wrapOneAll_body`, `noShadowing_wrapExBinders_body`, `freshForForm_self_ex`, `freshForForm_wrapOneEx`, `nnfLen_wrapAllBinders_le`, `allOneCost_le`, `allBindersCost_le`, `noShadowing_peelOneEx`, `noShadowing_peelExChain`, `p2SecondTree8_noShadowing`, `bench8Num_noShadow`, `bench8Set_noShadow`, and combinator def `certP2SecondAssembleFromFirstAndSeven`.
- **`[propext, Classical.choice, Quot.sound]` (`20` theorems + `7` main defs):**
  `substSetNNF_self`, `freeForSetNNF_self`, `certExNumIntro_rwLen`, `certExSetIntro_rwLen`, `certAllNumIntroSide_rwLen`, `certAllSetIntroSide_rwLen`, `certAndElimLeft_rwLen`, `certAndElimRight_rwLen`, `certAllOneIntroSide_rwLen`, `certAllBindersIntroSide_rwLen`, `certExOneSelfIntro_rwLen`, `certProjectExistentialFirst_rwLen_le`, `certProject8FieldsToFirst_rwLen_le`, `certIntroExOne_rwLen`, `certIntroExChain_rwLen_eq`, `certLiftFirstWitnessToKFields_rwLen_eq`, `certLiftFirstWitnessTo8Fields_rwLen_eq`, `certP2SecondProjectToFirst_rwLen_eq`, `certP2SecondAssembleFromFirstAndSeven_rwLen_eq`, `p2_witness8_live_benchmark`, and combinator defs `certProjectExistentialFirst`, `certProject8FieldsToFirst`, `certLiftFirstWitnessToKFields`, `certLiftFirstWitnessTo8Fields`, `certP2SecondProjectToFirst`, `certProject8FieldsScopeNorm`, `certLiftFirstTo8FieldsScopeNorm`.
