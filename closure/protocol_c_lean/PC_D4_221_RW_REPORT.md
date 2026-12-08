# Protocol C — `CP-D4-221-CLAUSES-RW` Report

**Target:** Counted, `checkDomain`-Certified, `noShadowingNNF`-Clean `TargetCalculus.RWProof` Core Combinators, Finite-Arithmetic Certificates & 221-Clause Parallelization Blueprint for the `D4GeometryPhysical` / `D4Geometry706Denial` Proof Architecture.

---

## 1. Deliverable & Build Summary

| Metric | Value |
|---|---|
| Lean Module | `ProtocolC/D4Geometry221ClausesRW.lean` |
| Report | `PC_D4_221_RW_REPORT.md` |
| Toolchain | Lean `v4.30.0-rc2` (`Init` + `ProtocolC.*` ONLY — ZERO Mathlib) |
| Imports | `ProtocolC.{TargetCalculus, AlphaNormalizationNoShadow, AlphaNormProofLifting, RWProofCombinatorLibrary, Phase19DistinctnessAndPAAxiomsRW, PASemiringLawsRW, FriedmanBridge}` |
| Source Size | `1,837` lines / `104,262` bytes |
| SHA-256 | `5864DDEF2DEE3F471A5E9622F79AC0AF3420BF03A8886D2E0FF9573C6396B0A6` |
| Compiled `.olean` | `6,347,240` bytes (`6.05 MB`, standalone `lean.exe -j 1 -R . -o ...`) |
| Compile Time | `31.39 s` (`0` errors, `0` warnings) |
| Peak Working Set (RSS) | `1,032.88 MB` (baseline import of dependencies alone: `252.99 MB`; note: zero `by decide` on proof terms — all `rwLen` proofs are purely algebraic) |
| Public Declarations | `33` public `theorem`s + `32` public `def`s (`65` total) |
| Axiom Audit | `AUDIT_EXIT=0`; ALL `65/65` public declarations `⊆ {propext, Classical.choice, Quot.sound}` (`0` custom axioms, `0` published axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`) |
| Hygiene | `HAS_BOM = False`, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `unsafe`, `0` `axiom`, `0` hardcoded local paths / staging refs |

---

## 2. Certified `CertRW` Combinators & Finite-Arithmetic Certificates (`D4Geometry221ClausesRW.lean`)

All proof terms carry explicit `checkDomain` certificates (ensuring `noShadowingNNF [] [] = true` at every sequent and natural-order BI admissibility) and closed-form algebraic `rwLen` upper bounds strictly below `tower 5 = 2 ^ 65536`:

### Part 1: Counted Bank-Wrapper, Multi-Premise Horn-Clause Discharge & Side-Context Set Induction

| Declaration | Role in 221-Clause Denial Chain | Certified `rwLen` Bound |
|---|---|---|
| `bankNNF` / `bankLenSum` / `nnfLen_bankNNF_le` | Right-nested NNF bank implication `ls ↦ ¬L_0 ∨ (¬L_1 ∨ ... ∨ out)` matching `D4FiniteHorizonNNF.bank` | `nnfLen (bankNNF ls out) ≤ bankLenSum ls + nnfLen out` |
| `certBankPad` / `certBankPad_rwLen_le` | Lifts `CertRW (out :: side)` to `CertRW (bankNNF ls out :: side)` | `≤ rwLen p.1 + ls.length * (8 + 2 * seqWidth side + 2 * (bankLenSum ls + nnfLen out))` |
| `certBankIntro` / `certBankIntro_rwLen_le` | Folds `CertRW (out :: ls.map dualNNF ++ side)` into `CertRW (bankNNF ls out :: side)` (counterpart of `D4GeometryPhysical.emitBank`) | `≤ rwLen p.1 + ls.length * (40 + 4 * seqWidth side + 10 * (bankLenSum ls + nnfLen out))` |
| `certAllSetIntro0` / `certAllSetIntro0_rwLen` | Universal set quantifier introduction on set variable `0` (counterpart of `D4GeometryPhysical.guarded` & `D4Geometry706Denial.target`) | `= 14 + 2 * nnfLen (.allSet 0 body) + rwLen p.1` |
| `certOrTautPub` / `certOrTautPub_rwLen_le` | Closed-form disjunction tautology combinator | `≤ 60 + 24 * nnfLen a + 24 * nnfLen b + rwLen ta.1 + rwLen tb.1` |
| `certHornTautLit` / `certHornTautLit_rwLen_le` | Closed-form Horn-clause tautology for literal premise lists | `≤ (16 + 4 * nnfLen concl) + prems.length * (80 + 72 * (bankLenSum prems + nnfLen concl))` |
| `certHornDischargeLit` / `certHornDischargeLit_rwLen_le` | **Engine for all 197 non-recursive Horn/composition clauses + 2 readout clauses** (arbitrary arity `0..8`) | `≤ rwLen pClause.1 + sumPremRwLen prems pPrems + prems.length * (56 + 4 * seqWidth side + 24 * (bankLenSum prems + nnfLen concl) + prems.length * (80 + 72 * (bankLenSum prems + nnfLen concl)))` |
| `certMemComp` / `certMemIndSide` | **Engine for all 11 primitive-recursion inductions** (`h67, h157, h50, h27, h63, h131, h99, h537, h535, h533, h545`) over bank set variable `0` via fresh ACA0 comprehension set variable `1` | Linear in base + step + side width (`certIndUnpackSet_rwLen_le`: `≤ 9000 + 1000 * x + 1000 * U`) |

### Part 2: Certified Zero-Product Split & 9-Factor `f503` Unpacker (`D4GeometryValueAdjacent`)

| Declaration | Role | Certified `rwLen` Bound |
|---|---|---|
| `certOneNeZero` / `certOneNeZero_rwLen_le` | `⊢ 1 ≠ 0` | `≤ 2,050` |
| `certEqOneImpliesNeZero` / `certEqOneImpliesNeZero_rwLen_le` | `⊢ t ≠ 1, t ≠ 0` (line 14 of `Tree3D4GeometryValueAdjacent`) | `≤ 2,300 + 20 * termLen t` |
| `certMulNeZeroLeft` / `certMulNeZeroLeft_rwLen_lt` | `⊢ s * t = 0, s ≠ 0` | `< 2 ^ 16 + 1,000 + 80 * termLen s + 80 * termLen t` |
| `certMulNeZeroRight` / `certMulNeZeroRight_rwLen_lt` | `⊢ s * t = 0, t ≠ 0` | `< 1,200 + 100 * termLen s + 80 * termLen t` |
| `certProdNeZeroSplit` | Literal `CertRW` `mul_ne_zero_iff` forward split: `⊢ s * t = 0, (s ≠ 0 ∧ t ≠ 0)` | Sum of `certMulNeZeroLeft` + `certMulNeZeroRight` + `certAndIntro` |
| `certProd9Unpack` / `certF503UnpackDemo` / `certF503UnpackDemo_rwLen_lt` | **Literal 9-factor `f503` unpacker** (`prod9 f1..f9 = 1 ⊢ f1 ≠ 0 ∧ ... ∧ f9 ≠ 0`) | `< 2 ^ 22 + 9 * rwLen p.1` (for symbolic `v1..v9` witness) |

### Part 3: Unique Indicator-Readout PA Laws + Master 19-Law Conjunction (`certD4GeomArithCore`)

Extending `ProtocolC.Phase19DistinctnessAndPAAxiomsRW` + `ProtocolC.PASemiringLawsRW` with **zero overlap**:

| Declaration | Formula | Certified `rwLen` Bound |
|---|---|---|
| `certZeroOrSucc` / `certZeroOrSucc_rwLen_lt` | `∀ v0, v0 = 0 ∨ ∃ v1, v0 = S(v1)` (foundation for `pos_read` & `zero_read` in `Tree3D4GeometryScans`) | `< 2 ^ 15 = 32,768` |
| `certAddEqZeroRight` / `certAddEqZeroRight_rwLen_lt` | `∀ v0 ∀ v2, v0 + v2 ≠ 0 ∨ v2 = 0` (foundation for `eq` & `sumScan` in `Tree3D4GeometryArithmetic`) | `< 2 ^ 16 = 65,536` |
| `certD4GeomArithCore` / `certD4GeomArithCore_rwLen_lt_2_27` / `certD4GeomArithCore_rwLen_lt_tower5` | Closed conjunction of all **19** universal PA laws (`1 ≠ 0`, `zeroOrSucc`, `addEqZeroRight`, and all 16 Peano semiring + cancellation laws in `PASemiringLawsRW.certPASemiringFull`) | `< 2 ^ 27 < tower 5` (standard-model sound via `certD4GeomArithCore_sound`) |

### Part 4: Concrete `h546` Arity-8 Witness & 221-Clause Total `rwLen` Budget

- `certHorn8Demo`: concrete `checkDomain`-certified 8-premise literal Horn discharge witness matching `h546`, the widest of all 221 used clauses in `Tree3D4GeometryRead706` / `Tree3D4GeometryGraphRealization`.
- `d4_221_clause_rwLen_lt_tower5`: kernel-verified arithmetic budget theorem proving:
  ```
  197 * 2^20 + 11 * 2^24 + 2 * 2^20 + rwLen certD4GeomArithCore.1 + 2^22 + 2^35 + 2^20 < 2^40 < tower 5
  ```

---

## 3. Exact Dependency Decomposition of All 6 Geometry Modules & 221 Used Clauses

### 3.1 Exact Role of the 6 Semantic Geometry Modules

| Module | Exact Contents | Status / Literal `CertRW` Replacement Path |
|---|---|---|
| `Tree3D4GeometryShapes.lean` | 28 pure `rfl` definitional unfoldings: 14 arithmetic primitives (`f67, f157, f99, f27, f63, f50, f17, f30, f66, f148, f131, f129, f124, f115`), 3 scan recurrences (`f545, f535, f533`), and the 9-factor product `f503` (`geometry_value`). | **Zero proof cost in `RWProof`:** definitional abbreviations of terms/clauses; directly represented as `Term` / `NNFForm` abbreviations when emitting the 221 clause steps. |
| `Tree3D4GeometryArithmetic.lean` | 14 soundness theorems (`add, mul, power, pred, sub, zero, positive, le, eq, choose, divrev, quot, rem, digit`) over `Nat`, relying on `Nat.mul_succ`, `Nat.mul_comm`, `Nat.add_mul`, `Nat.one_mul`, `Nat.sub_succ`, `Nat.mod_eq_sub_mul_div`. | **PA Laws Certified (`certD4GeomArithCore` + `PAOrderAndInequalityLawsRW`):** 19 semiring/cancellation/zero-trichotomy laws + 12 order laws ALREADY certified in `CertRW`. Remaining work: instantiate primitive-recursion `CertRW` proofs for the 14 functions using `certMemIndSide` + `certHornDischargeLit` (Work-Packet W1). |
| `Tree3D4GeometryScans.lean` | 3 scan inductions (`readings`, `pairs`, `proper`) + 3 indicator readouts (`pos_read`, `zero_read`, `le_read`). | **Induction & Indicator Combinators Certified (`certMemIndSide`, `certZeroOrSucc`, `certAddEqZeroRight`):** Remaining work: emit the 3 scan inductions (`f545`, `f535`, `f533`) and the 3 readout lemmas in `CertRW` (Work-Packet W2). |
| `Tree3D4GeometryValueAdjacent.lean` | `adjacent_of_value`: takes `f503 n d w D v = 1`, splits 9 non-zero factors via `mul_ne_zero_iff`, applies `zero_read`/`pos_read`/`le_read` + `Nat.mul_assoc`, and feeds `extract` / `scanCard` from `Tree3D4AllUnitPath`. | **9-Factor Split Certified (`certProd9Unpack` / `certF503UnpackDemo`, `< 2^22`):** Remaining work: connect the 9 extracted non-zero factors to `Tree3D4AllUnitPath`'s finite-horizon contradiction (`extract` / `scanCard` / `allUnitPath` denial) in `CertRW` (Work-Packet W3). |
| `Tree3D4GeometryPhysical.lean` | Wraps `closed_valid` over `D4Raster799.context` (799 clauses, 221 used, indices `0..794`) via `D4FiniteHorizonNNF.bank` + `.allSet 0`. | **Wrapper Combinators Certified (`certBankIntro`, `certBankPad`, `certAllSetIntro0`):** Directly wraps the 221-clause `CertRW` refutation into the exact closed `D4GeometryPhysical.guarded` NNF sentence (Work-Packet W5). |
| `Tree3D4Geometry706Denial.lean` | Wraps `closed_valid` over `context706` (706 clauses, 221 used, indices `0..705`) via `D4FiniteHorizonNNF.bank` + `.allSet 0`. | **Wrapper Combinators Certified (`certBankIntro`, `certBankPad`, `certAllSetIntro0`):** Directly wraps the 221-clause `CertRW` refutation into the exact closed `D4Geometry706Denial.target` NNF sentence (Work-Packet W5). |

### 3.2 Exact 221-Clause Anatomy (`Tree3D4GeometryRead706` & `Tree3D4GeometryGraphRealization`)

Both `Tree3D4GeometryRead706` (`context706`, length `706`, max used index `705`) and `Tree3D4GeometryGraphRealization` (`D4Raster799.context`, length `799`, max used index `794`) consist of **209 theorems** (`208` `h_k` graph-realization theorems + `1` `geometry_value` theorem) referencing **221 unique clauses** (every referenced clause used **exactly once**):

1. **197 Non-Recursive Horn / Composition Clauses** (`1` clause each = `197` clauses):
   - Premise arities range from `0` to `8` (widest single clause is `h546` with `8` premises, demonstrated by `certHorn8Demo`).
   - Every one compiles mechanically via `certHornDischargeLit` (`rwLen` additive in premise proofs plus quadratic-in-arity `≤ 8` constant overhead).
2. **11 Primitive-Recursion Induction Theorems** (`2` clauses each, base + step = `22` clauses):
   - Arithmetic core (`7` inductions): `h67` (`f67` add, `induction x1`), `h157` (`f157` mul, `induction x1`), `h50` (`f50` isZero, `induction x0`), `h27` (`f27` pred, `induction x0`), `h63` (`f63` sub, `induction x1`), `h131` (`f131` divrev, `induction x1`), `h99` (`f99` power, `induction x1`).
   - Geometric scan core (`4` inductions): `h537` (`f537` coarsening/projection scan, `induction x4`), `h535` (`f535` inner pair-properness scan, `induction x4`), `h533` (`f533` outer properness scan, `induction x3`), `h545` (`f545` disagreement sum scan, `induction x6`).
   - Every one compiles via `certMemIndSide` over set variable `0` using fresh comprehension set variable `1`.
3. **2 Final Readout Clauses** (`geometry_value`):
   - Indices `704, 705` in `context706` (`793, 794` in `D4Raster799.context`), discharging the final `f503` graph-value readout.
   - Exact sum: `197 + 22 + 2 = 221`.

### 3.3 Clean Parallelization Work-Packets for Remaining Workers

| Packet | Scope | Exact Inputs / Dependencies | Target `rwLen` Budget |
|---|---|---|---|
| **W1** | `Tree3D4GeometryRead706` / `GraphRealization` — Arithmetic block (`h67, h157, h50, h27, h63, h131, h99` + ~60 arithmetic Horn clauses) & `Tree3D4GeometryArithmetic` 14 soundness proofs in `CertRW` | `D4Geometry221ClausesRW` (`certHornDischargeLit`, `certMemIndSide`, `certD4GeomArithCore`) + `PAOrderAndInequalityLawsRW` | `< 2 ^ 28` |
| **W2** | `Tree3D4GeometryRead706` / `GraphRealization` — Scan block (`h537, h535, h533, h545` + ~65 geometric/scan Horn clauses) & `Tree3D4GeometryScans` (`readings`, `pairs`, `proper`, `pos_read`, `zero_read`, `le_read`) in `CertRW` | `D4Geometry221ClausesRW` (`certHornDischargeLit`, `certMemIndSide`, `certZeroOrSucc`, `certAddEqZeroRight`) + W1 | `< 2 ^ 29` |
| **W3** | `Tree3D4GeometryRead706` / `GraphRealization` — Remaining ~72 Horn clauses (including arity-8 `h546`) + 2 readout clauses (`704, 705` / `793, 794`) + `Tree3D4GeometryValueAdjacent` (`certProd9Unpack` -> `adjacent_of_value`) | `D4Geometry221ClausesRW` (`certHornDischargeLit`, `certProd9Unpack`) + W1 + W2 | `< 2 ^ 29` |
| **W4** | `Tree3D4AllUnitPath` finite-horizon coloring / unit-distance contradiction in `CertRW` (`extract`, `scanCard`, final denial of unit-distance 4-coloring on the finite raster) | `D4Geometry221ClausesRW` + `PAOrderAndInequalityLawsRW` + `FiniteGraphColoringRW` / `GolombAndEighteenFlagRW` | `< 2 ^ 32` |
| **W5** | Final Bank Assembly (`Tree3D4Geometry706Denial.closed_valid` & `Tree3D4GeometryPhysical.closed_valid` in `CertRW`) | W1–W4 + `certBankIntro` + `certBankPad` + `certAllSetIntro0` + `d4_221_clause_rwLen_lt_tower5` | `< 2 ^ 40 < tower 5` |

---

## 4. Verbatim `#print axioms` Audit (`65 / 65` Public Declarations)

Verified via standalone `lean.exe -j 1` (`AUDIT_EXIT = 0`):

- **Zero axioms (`12`):**
  `bankNNF`, `bankNNF_nil`, `bankNNF_cons`, `bankLenSum`, `memCompBody`, `memCompAll`, `prod9`, `prod9NonZeroForm`, `zeroOrSuccBody`, `zeroOrSuccForm`, `addEqZeroRightForm`, `d4GeomArithCoreForm`.
- **`[propext]` only (`1`):**
  `isLiteral_dual`.
- **Constructive `[propext, Quot.sound]` (`20`):**
  `bankNNF_noShadowing`, `nnfLen_bankNNF_le`, `seqWidth_cons_le`, `noShadowing_of_isLiteral`, `memCompAll_noShadowing`, `memCompEx_noShadowing`, `prod9NonZeroForm_noShadowing`, `certD4GeomArithCore_noShadowing`, `pow2_40_lt_tower5`, `pow2_27_lt_tower5`, `certBankPad`, `certBankIntro`, `certAllSetIntro0`, `certOrTautPub`, `certHornTautLit`, `certHornDischargeLit`, `certMemComp`, `certMPEq`, `certMPNeq`, `certHorn8Demo`.
- **Standard Lean core `[propext, Classical.choice, Quot.sound]` (`32`):**
  `certBankPad_rwLen_le`, `certBankIntro_rwLen_le`, `certAllSetIntro0_rwLen`, `certOrTautPub_rwLen_le`, `certHornTautLit_rwLen_le`, `certHornDischargeLit_rwLen_le`, `sumPremRwLen`, `certMemIndSide`, `certOneNeZero`, `certOneNeZero_rwLen_le`, `certEqOneImpliesNeZero`, `certEqOneImpliesNeZero_rwLen_le`, `certMPEq_rwLen`, `certMPNeq_rwLen`, `certMulNeZeroLeft`, `certMulNeZeroLeft_rwLen_lt`, `certMulNeZeroRight`, `certMulNeZeroRight_rwLen_lt`, `certProdNeZeroSplit`, `certProd9Unpack`, `certZeroOrSucc`, `certZeroOrSucc_rwLen_lt`, `certAddEqZeroRight`, `certAddEqZeroRight_rwLen_lt`, `certD4GeomArithCore`, `certD4GeomArithCore_checkDomain`, `certD4GeomArithCore_sound`, `certD4GeomArithCore_rwLen_lt_2_27`, `certD4GeomArithCore_rwLen_lt_tower5`, `certF503UnpackDemo`, `certF503UnpackDemo_rwLen_lt`, `d4_221_clause_rwLen_lt_tower5`.
- **Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, custom/published axioms):** **`0`**.
