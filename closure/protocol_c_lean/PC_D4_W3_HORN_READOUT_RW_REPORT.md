# Packet W3 (`CP-D4-W3-HORN-READOUT-RW`) Verification Report: `ProtocolC/D4GeometryHornAndReadoutRW.lean`

## 1. Executive Summary & Build Metrics

`ProtocolC/D4GeometryHornAndReadoutRW.lean` executes **Packet W3** of the `221`-clause `D4Geometry` `CertRW` decomposition (`PC_D4_221_RW_REPORT.md`, §3.3), compiling purely against `Init` + `ProtocolC.D4Geometry221ClausesRW` + `ProtocolC.D4GeometryScanBlockRW` (zero Mathlib, zero `lake build`, zero import of `D4GeometryArithBlockRW`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero `by decide` on proof terms).

| Metric | Measured Value |
|---|---|
| Source file | `ProtocolC/D4GeometryHornAndReadoutRW.lean` |
| Source size | `1,986` lines / `123,868` bytes (`UTF-8`, `BOM = False`) |
| Source SHA-256 | `2b074ea69638f67e3f944166d62e416cc766e8d64fea8ad79360fe3186eeabdd` |
| Declarations | `96` public (`58` `def`s, `38` `theorem`s) + `60` private (`25` `def`s, `35` `theorem`s) |
| Standalone compile command | `lean.exe -j 1 -R . -D Elab.async=false -o .lake/build/lib/lean/ProtocolC/D4GeometryHornAndReadoutRW.olean ProtocolC/D4GeometryHornAndReadoutRW.lean` |
| Toolchain | Lean `v4.30.0-rc2` (`Init` + `ProtocolC.*` ONLY) |
| Diagnostics | **0 errors, 0 warnings** |
| Compile wall time | **`16.33 s`** (`< 60 s` cap) |
| Peak working set / private RAM | **`499.15 MB`** working set (`< 900 MB` cap) / **`293.66 MB`** private |
| `.olean` output | `ProtocolC/D4GeometryHornAndReadoutRW.olean` — **`5,034,696` bytes (`4.80 MB`)** |
| Master certificate live `#eval rwLen` | **`805,727`** (`< 2^20 = 1,048,576`; proved algebraically `< 2^24 < tower 5`) |
| Master certificate `nnfLen` | **`4,931`** (`noShadowingNNF [] [] d4GeomW3HornReadoutBlockForm = true`) |
| Axiom audit (`#print axioms`) | **`96 / 96`** public declarations `⊆ {propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms) |
| Hygiene | `HAS_BOM = False`, `0` `__pycache__`, `0` hardcoded path leaks, `0` `by decide` on proof terms |

---

## 2. Exact Clause-by-Clause Mapping to `Tree3D4GeometryRead706`, `Tree3D4GeometryGraphRealization` & `Tree3D4GeometryValueAdjacent`

Both `context706` (`Tree3D4GeometryRead706.lean`, `706` clauses, max used index `705`) and `D4Raster799.context` (`Tree3D4GeometryGraphRealization.lean`, `799` clauses, max used index `794`) share identical clause indices for all 197 non-recursive Horn clauses and all 11 primitive-recursion inductions (22 clauses), differing only on the final 2 readout clauses (`704, 705` vs `793, 794`).

### 2.1 General Arity-0, 4, 5, 6, 8 Horn Bounds (`Part 1`)

Completing the W2 arity-1/2/3 bounds (`certHorn1_rwLen_le`..`certHorn3_rwLen_le`), Part 1 provides exact algebraic `rwLen` bounds over `D4Geometry221ClausesRW.certHornDischargeLit` covering every remaining non-recursive Horn arity (`0` [38 clauses], `4` [6 clauses], `5` [3 clauses], `6` [2 clauses], `8` [1 clause]):

| Declaration | Arity Covered | Role |
|---|---|---|
| `certHorn0` / `certHorn0_rwLen` | `0` (38 clauses, e.g. `h191` cl. `246`) | Exact zero-premise Horn discharge (`rwLen = rwLen pClause.1`) |
| `certHorn4_rwLen_le` | `4` (6 clauses) | Explicit additive + constant algebraic bound over `certHorn4` |
| `certHorn5_rwLen_le` | `5` (3 clauses: `h539` cl. `580`, `h534` cl. `584`, `h532` cl. `590`) | Explicit algebraic bound over `certHorn5` |
| `certHorn6_rwLen_le` | `6` (2 clauses: `h538` cl. `621`, `h536` cl. `627`) | Explicit algebraic bound over `certHorn6` |
| `certHorn8Side_rwLen_le` | `8` (1 clause: widest `h546` cl. `699`) | Explicit algebraic bound over `certHorn8Side` |
| `stageArgsTerm`, `stageAtom549`, `g503Atom` | 5-arg & 6-arg readout atoms | Exact `TargetCalculus.Term` pairing `pair(n, pair(d, pair(w, pair(D, v))))` with `evalTerm_stageArgsTerm`, `stageAtom549_isLiteral`, `g503Atom_isLiteral` |
| `d4FactorIds` / `d4FactorIds_length` | 9-factor list | Exact ordered factor IDs `[415, 416, 417, 454, 456, 425, 534, 532, 418]` (`length = 9`) |

### 2.2 All 9 Exact Factors of `f503`, Discrepancy-Cap Pipeline, Widest Arity-8 `h546` & 9-Factor Product Chain (`Part 2`)

Every factor of `f503`, the fine-grid size chain, the discrepancy-cap pipeline (including the widest arity-8 clause `h546` cl. `699`), and the 10-clause 9-factor product accumulation chain (`h191, h510..h503`) is formalized via `certHornDischargeLit`:

#### The 9 Exact Factors of `f503` (`d4FactorIds = [415, 416, 417, 454, 456, 425, 534, 532, 418]`)

| # | Factor | Clause Index | Arity | Premises in `Read706` / `GraphRealization` | Semantic Unit Reading (`ValueAdjacent`) | `D4GeometryHornAndReadoutRW` Wrapper / Bound |
|---:|---|---:|---:|---|---|---|
| 1 | `h415` | `568` | `2` | `h82, h17` | `f17 n ≠ 0 → 0 < n` | `certH415Factor` |
| 2 | `h416` | `533` | `2` | `h83, h17` | `f17 d ≠ 0 → 0 < d` | `certH416Factor` |
| 3 | `h417` | `571` | `2` | `h85, h17` | `f17 D ≠ 0 → 0 < D` | `certH417Factor` |
| 4 | `h454` | `574` (`h455`: `573`) | `2` (`3`) | `h455, h50` (`h83, h82, h124`) | `f50 (d % n) ≠ 0 → n ∣ d` | `certH455RemDN`, `certH454Factor` |
| 5 | `h456` | `577` (`h457`: `576`) | `2` (`3`) | `h457, h50` (`h85, h83, h124`) | `f50 (D % d) ≠ 0 → d ∣ D` | `certH457RemDd`, `certH456Factor` |
| 6 | `h425` | `581` (`h424`: `579`, `h539`: `580`) | `3` (`2`, `5`) | `h84, h539, h66` (`h82, h28`; `h82, h83, h85, h86, h538`) | `f66 w (coarsen v) ≠ 0 → w = coarsen(v)` | `certH424SuccN`, `certH539CoarsenEval`, `certH425Factor` |
| 7 | `h534` | `584` | `5` | `h82, h83, h84, h513, h533` | `properScan n d w ≠ 0` | W2 `certH534ProperCoarse` + W3 `certH534ProperCoarse_rwLen_le` |
| 8 | `h532` | `590` (`h423..h511`: `586..589`) | `5` (`2,3,3,3`) | `h424, h85, h86, h511, h533` | `properScan (n+1) D v ≠ 0` | `certH423FineGridN`, `certH491FineMulD`, `certH512FineSide`, `certH511FineArea`, W2 `certH532ProperFine` + W3 `certH532ProperFine_rwLen_le` |
| 9 | `h418` | `703` (`h442..h492`: `694..702`) | `3` (incl. **arity-8 `h546` cl. `699`**) | `h443, h492, h30` | `2^(n+1)*f546 + 1 ≤ D*D → 2^(n+1)*f546 ≤ D*D` | `certH442Pow2`, `certH421AddN3`, `certH490MulD`, `certH516SideD`, `certH515AreaD`, `certH546ReadingsFull_rwLen_le`, `certH444ScaledDiff`, `certH443ScaledDiffPlus1`, `certH492DSq`, `certH418Factor`, composed `certD4DiscrepancyCapChain` |

#### The 9-Factor Product Accumulation Chain (`h191, h510..h503`)

| Step | Clause Index | Arity | Multiplication Step (`f157`) | Wrapper |
|---|---:|---:|---|---|
| `h191` | `246` | `0` | constant `1` | `certH191One` |
| `h510` | `569` | `3` | `h191 * h415` | composed inside `certD4NineFactorProductChain` |
| `h509` | `570` | `3` | `h510 * h416` | composed inside `certD4NineFactorProductChain` |
| `h508` | `572` | `3` | `h509 * h417` | composed inside `certD4NineFactorProductChain` |
| `h507` | `575` | `3` | `h508 * h454` | composed inside `certD4NineFactorProductChain` |
| `h506` | `578` | `3` | `h507 * h456` | composed inside `certD4NineFactorProductChain` |
| `h502` | `582` | `3` | `h506 * h425` | composed inside `certD4NineFactorProductChain` |
| `h505` | `585` | `3` | `h502 * h534` | composed inside `certD4NineFactorProductChain` |
| `h504` | `591` | `3` | `h505 * h532` | composed inside `certD4NineFactorProductChain` |
| `h503` | `592` | `3` | `h504 * h418` (`= geometry_value`) | `certD4NineFactorProductChain` + `certD4NineFactorProductChain_rwLen_le` |

### 2.3 The 2 Final Readout Clauses (`Part 3`)

| Readout Clause | `context706` (`Read706`) | `D4Raster799.context` (`GraphRealization`) | Arity | Sequent / Rule | `D4GeometryHornAndReadoutRW` Wrapper & Bound |
|---|---:|---:|---:|---|---|
| First readout clause | cl. **`704`** | cl. **`793`** | `1` | `stageAtom549 n d w D v → g503Atom n d w D v 1` | `certReadoutClause704` + `certReadoutClause704_rwLen_le` |
| Second readout clause | cl. **`705`** | cl. **`794`** | `2` | `g503Atom n d w D v f503 ∧ g503Atom n d w D v 1 → f503 = 1` | `certReadoutClause705` + `certReadoutClause705_rwLen_le` |
| Composed 2-clause readout | cl. **`704, 705`** | cl. **`793, 794`** | `1 + 2` | `stageAtom549 ∧ g503Atom(... f503) → f503 = 1` | `certGeometryValueReadout` + `certGeometryValueReadout_rwLen_le` |

### 2.4 Concrete `Tree3D4GeometryValueAdjacent` 9-Factor Unpacker & Bridge Laws (`Part 4`)

Part 4 provides both parametric side-context unpackers and closed universal `CertRW` theorems:
- **`certProd9UnpackImplies`** + **`certProd9UnpackImplies_rwLen_lt`**: recursive right-peeling 9-factor unpacker deriving `prod9 f1..f9 ≠ 1 ∨ (f1 ≠ 0 ∧ ... ∧ f9 ≠ 0)` in `CertRW` with zero AST blowup (`< 2^21 + 24000 * (sum termLen)`).
- **`certProd9UnpackSide`**: linear-1x wrapper over `certProd9UnpackImplies` + `certMPNeq` (eliminates the `9 * rwLen p` duplication of `D4Geometry221ClausesRW.certProd9Unpack`).
- **`certReadoutAndUnpack9`**: end-to-end W3 bridge composing `certGeometryValueReadout` (`cl. 704/705` / `793/794`) directly into `certProd9UnpackSide`, producing all 9 non-zero factor readings `[415, 416, 417, 454, 456, 425, 534, 532, 418]` from `stageAtom549` + `g503Atom`.
- **`certDvdOfModZero`**, **`certEqReadSumZero`**, **`certSuccLeImpliesLe`** (plus imported `PASemiringLawsRW.certMulAssoc`): exact `CertRW` formalizations of the arithmetic bridge laws used in `Tree3D4GeometryValueAdjacent.adjacent_of_value`.

---

## 3. Concrete `CertRW` Certificates: Proved Algebraic Bounds vs. Live `#eval rwLen`

Every concrete closed certificate below is a literal `checkDomain`-certified `TargetCalculus.RWProof` with `noShadowingNNF [] [] = true`, an algebraic upper bound proved strictly without `by decide` on proof terms, and a live `#eval rwLen` measurement:

| Certificate | Target Law / Clause Role | `nnfLen` | Live `#eval rwLen` | Proved Algebraic Bound | Bound Theorem |
|---|---|---:|---:|---:|---|
| `certReadoutTwoClauseClosed` | Closed universal 2-clause final readout (`cl. 704, 705` / `793, 794`) via `certBankIntro` + `certAllSetIntro0` | `4,252` | **`273,721`** | `< 2^23` (`8,388,608`) | `certReadoutTwoClauseClosed_rwLen_lt` |
| `certH546Arity8Closed` | Closed universal widest arity-8 Horn discharge (`h546` cl. `699`) via `certHorn8Side` + `certBankIntro` + `certAllSetIntro0` | `251` | **`44,704`** | `< 2^21` (`2,097,152`) | `certH546Arity8Closed_rwLen_lt` |
| `certF503Prod9UnpackClosed` | Closed universal `f503 = 1 → f415≠0 ∧ f416≠0 ∧ f417≠0 ∧ f454≠0 ∧ f456≠0 ∧ f425≠0 ∧ f534≠0 ∧ f532≠0 ∧ f418≠0` | `222` | **`359,911`** | `< 2^22` (`4,194,304`) | `certF503Prod9UnpackClosed_rwLen_lt` |
| `certDvdOfModZero` | `∀ a b q r, b = a*q + r → r = 0 → ∃ k, b = a*k` (`f50 (d%n) ≠ 0 → n ∣ d`, `f50 (D%d) ≠ 0 → d ∣ D`) | `57` | **`2,163`** | `< 2^15` (`32,768`) | `certDvdOfModZero_rwLen_lt` |
| `certEqReadSumZero` | `∀ a b, (a ∸ b) + (b ∸ a) = 0 → a ∸ b = 0 ∧ b ∸ a = 0` (`f66` equality readout for `h425`: `w = coarsen(v)`) | `62` | **`31,669`** | `< 2^19` (`524,288`) | `certEqReadSumZero_rwLen_lt` |
| `certSuccLeImpliesLe` | `∀ a b, (∃ k, b = S(a) + k) → (∃ k, b = a + k)` (`2^(n+1)*f546 + 1 ≤ D*D → 2^(n+1)*f546 ≤ D*D` for `h418`) | `46` | **`21,294`** | `< 2^17` (`131,072`) | `certSuccLeImpliesLe_rwLen_lt` |
| `certMulAssoc` (imported) | `∀ a b c, (a * b) * c = a * (b * c)` (left-vs-right association in `adjacent_of_value`) | `35` | **`59,263`** | `< 2^19` (`524,288`) | `PASemiringLawsRW.certMulAssoc_rwLen_lt` |
| **`certD4GeomW3HornReadoutBlock`** | **Master Packet W3 conjunction (readout 704/705 + arity-8 `h546` + 9-factor `f503` unpack + 4 `ValueAdjacent` laws)** | **`4,931`** | **`805,727`** | **`< 2^24 < tower 5`** | `certD4GeomW3HornReadoutBlock_rwLen_lt_2_24`, `_tower5` |

### Soundness, `Nat` Extraction & Packet W3 Budget Theorems (`Part 5`)

- **`certD4GeomW3HornReadoutBlock_checkDomain`**: `checkDomain certD4GeomW3HornReadoutBlock.1`
- **`certD4GeomW3HornReadoutBlock_noShadowing`**: `noShadowingNNF [] [] d4GeomW3HornReadoutBlockForm = true`
- **`certD4GeomW3HornReadoutBlock_sound`**: `∀ env : Env, holdsNNF env d4GeomW3HornReadoutBlockForm` (via `rwProof_sound_sequent`)
- **`certD4GeomW3HornReadoutBlock_extract_nat`**: extracts all 7 `Nat`-level theorems (closed 2-clause readout `704/705`, closed arity-8 `h546` discharge, closed 9-factor `f503` unpack, `dvdOfModZero`, `eqReadSumZero`, `succLeImpliesLe`, `mulAssoc`) directly from the single kernel-checked `RWProof` term `certD4GeomW3HornReadoutBlock`.
- **`certD4GeomW3_unpack_all9_unit_readings`**: combines `certD4GeomW3HornReadoutBlock_extract_nat` (Packet W3) with `certD4GeomW2ScanBlock_extract_nat` (Packet W2) to unpack `f503 = 1` into all **9** exact unit readings (`0 < n`, `0 < d`, `0 < D`, `n ∣ d`, `d ∣ D`, `w = coarsenVal`, `properCoarse ≠ 0`, `properFine ≠ 0`, `2^(n+1) * readingsVal ≤ D * D`) for `Tree3D4GeometryValueAdjacent`.
- **`d4_w3_horn_readout_rwLen_lt_2_29`** & **`d4_w3_horn_readout_rwLen_lt_tower5`**: proves that the full Packet W3 budget (`72` remaining Horn clauses `≤ 2^20` each + `2` final readout clauses `≤ 2^20` each + `rwLen certD4GeomW3HornReadoutBlock.1` + `2^22` for `certProd9Unpack`) is strictly `< 2^29 < tower 5`.

---

## 4. Explicit Scope Boundary (Packet W3 vs. Remaining Packets W1, W2, W4, W5)

**What Packet W3 (`D4GeometryHornAndReadoutRW.lean`) proves (and ONLY what it claims):**
1. General arity-`0, 4, 5, 6, 8` algebraic `rwLen` bounds completing the Horn discharge suite over `D4Geometry221ClausesRW.certHornDischargeLit`.
2. Certified `CertRW` Horn discharge wrappers and compositions for all **9** exact `f503` factors (`[415, 416, 417, 454, 456, 425, 534, 532, 418]`), the fine-grid size chain (`h423..h511`), the discrepancy-cap pipeline (`h442..h418`) including the widest arity-8 clause `h546` (cl. `699`), the 10-clause 9-factor product chain (`h191, h510..h503`), and the **2** final readout clauses (`704, 705` in `Read706` / `793, 794` in `GraphRealization`).
3. Closed, `checkDomain`-certified, `noShadowingNNF`-clean `TargetCalculus.RWProof` certificates for the 2-clause readout, arity-8 `h546`, the recursive zero-blowup 9-factor `f503` unpacker, and all 4 `Tree3D4GeometryValueAdjacent` bridge laws (`dvdOfModZero`, `eqReadSumZero`, `succLeImpliesLe`, `mulAssoc`), bundled into **`certD4GeomW3HornReadoutBlock`** (`rwLen = 805,727 < 2^24 < tower 5`) with `certD4GeomW3_unpack_all9_unit_readings` ready to plug into Packet W5 assembly.

**What remains outside Packet W3 (strictly NOT claimed here):**
- **Packet W1 (`D4GeometryArithBlockRW.lean`):** the `7` primitive arithmetic inductions (`h67, h157, h50, h27, h63, h131, h99`), ~60 arithmetic Horn clauses, and `Tree3D4GeometryArithmetic` 14 soundness proofs in `CertRW` (not imported by W3).
- **Packet W2 (`D4GeometryScanBlockRW.lean`, already compiled):** the `4` geometric scan inductions (`h537, h535, h533, h545`), scan Horn wrappers, and `Tree3D4GeometryScans` readout/scan certificates (imported read-only by W3).
- **Packet W4:** `Tree3D4AllUnitPath` finite-horizon coloring / unit-distance contradiction in `CertRW` (`extract`, `scanCard`, final denial of unit-distance 4-coloring on the finite raster).
- **Packet W5:** final end-to-end `221`-clause bank assembly (`Tree3D4Geometry706Denial.closed_valid` and `Tree3D4GeometryPhysical.closed_valid`) combining Packets W1–W4 via `certBankIntro`, `certBankPad`, and `certAllSetIntro0` into full `221`-clause closure.

---

## 5. Verbatim Live `#eval rwLen` & `#print axioms` Audit Output (`96 / 96` Public Declarations)

Executed via standalone `lean.exe -j 1` against the compiled `ProtocolC/D4GeometryHornAndReadoutRW.olean` (`AUDIT_EXIT=0`):

```text
PUBLIC_DECL_COUNT=96
AUDIT_EXIT=0
readoutTwoClause:     rwLen=273721  nnfLen=4252
h546Arity8:           rwLen=44704  nnfLen=251
f503Prod9Unpack:      rwLen=359911  nnfLen=222
dvdOfModZero:         rwLen=2163  nnfLen=57
eqReadSumZero:        rwLen=31669  nnfLen=62
succLeImpliesLe:      rwLen=21294  nnfLen=46
mulAssoc:             rwLen=59263  nnfLen=35
d4GeomW3HornReadout:  rwLen=805727  nnfLen=4931
'ProtocolC.D4GeometryHornAndReadoutRW.d4FactorIds' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.d4FactorIds_length' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.stageArgsTerm' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.evalTerm_stageArgsTerm' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.stageAtom549' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.stageAtom549_isLiteral' depends on axioms: [propext]
'ProtocolC.D4GeometryHornAndReadoutRW.g503Atom' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.g503Atom_isLiteral' depends on axioms: [propext]
'ProtocolC.D4GeometryHornAndReadoutRW.certHorn0' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certHorn0_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certHorn4_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certHorn5_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certHorn6_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certHorn8Side_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH415Factor' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH416Factor' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH417Factor' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH455RemDN' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH454Factor' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH457RemDd' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH456Factor' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH424SuccN' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH539CoarsenEval' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH425Factor' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH534ProperCoarse_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH532ProperFine_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH546ReadingsFull_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH423FineGridN' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH491FineMulD' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH512FineSide' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH511FineArea' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH442Pow2' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH421AddN3' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH490MulD' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH516SideD' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH515AreaD' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH444ScaledDiff' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH443ScaledDiffPlus1' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH492DSq' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH418Factor' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certD4DiscrepancyCapChain' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH191One' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certD4NineFactorProductChain' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certD4NineFactorProductChain_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.h546Arity8ClauseForm' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.h546Arity8BodyForm' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.h546Arity8Form' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.h546Arity8Form_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH546Arity8Closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certH546Arity8Closed_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certReadoutClause704' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certReadoutClause704_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certReadoutClause705' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certReadoutClause705_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certGeometryValueReadout' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certGeometryValueReadout_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.readoutClause704Form' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.readoutClause705Form' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.readoutTwoClauseLs' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.readoutTwoClauseBodyForm' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.readoutTwoClauseForm' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.readoutTwoClauseForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certReadoutTwoClauseClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certReadoutTwoClauseClosed_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certProd9UnpackImplies' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certProd9UnpackSide' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certReadoutAndUnpack9' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.f503Prod9UnpackBody' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.f503Prod9UnpackForm' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.f503Prod9UnpackForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certF503Prod9UnpackClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certProd9UnpackImplies_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certF503Prod9UnpackClosed_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.dvdOfModZeroForm' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.dvdOfModZeroForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certDvdOfModZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certDvdOfModZero_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.eqReadSumZeroForm' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.eqReadSumZeroForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certEqReadSumZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certEqReadSumZero_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.succLeImpliesLeForm' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.succLeImpliesLeForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certSuccLeImpliesLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certSuccLeImpliesLe_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm' does not depend on any axioms
'ProtocolC.D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_checkDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_rwLen_lt_2_24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_rwLen_lt_tower5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_extract_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.certD4GeomW3_unpack_all9_unit_readings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.d4_w3_horn_readout_rwLen_lt_2_29' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryHornAndReadoutRW.d4_w3_horn_readout_rwLen_lt_tower5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
