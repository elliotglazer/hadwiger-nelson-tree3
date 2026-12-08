# Packet W2 (`CP-D4-W2-SCAN-BLOCK-RW`) Verification Report: `ProtocolC/D4GeometryScanBlockRW.lean`

## 1. Executive Summary & Build Metrics

`ProtocolC/D4GeometryScanBlockRW.lean` executes **Packet W2** of the `221`-clause `D4Geometry` `CertRW` decomposition (`PC_D4_221_RW_REPORT.md`, §3.3), compiling purely against `Init` + `ProtocolC.D4Geometry221ClausesRW` (zero Mathlib, zero `lake build`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero `by decide` on proof terms).

| Metric | Measured Value |
|---|---|
| Source file | `ProtocolC/D4GeometryScanBlockRW.lean` |
| Source size | `2,001` lines / `117,234` bytes (`UTF-8`, `BOM = False`) |
| Declarations | `84` public (`48` `def`s, `36` `theorem`s) + `53` private (`26` `def`s, `27` `theorem`s) |
| Standalone compile command | `lean.exe -j 1 -R . -o .lake/build/lib/lean/ProtocolC/D4GeometryScanBlockRW.olean ProtocolC/D4GeometryScanBlockRW.lean` |
| Diagnostics | **0 errors, 0 warnings** |
| Compile wall time | **`30.31 s`** (`< 45 s` cap) |
| Peak private RAM / working set | **`609.8 MB`** private (`777.3 MB` working set) |
| `.olean` output | `ProtocolC/D4GeometryScanBlockRW.olean` — **`5,807,224` bytes (`5.54 MB`)** |
| Master certificate live `#eval rwLen` | **`339,440`** (`< 2^19 = 524,288`; proved algebraically `< 2^24 < tower 5`) |
| Master certificate `nnfLen` | **`400`** (`noShadowingNNF [] [] d4GeomW2ScanBlockForm = true`) |
| Axiom audit (`#print axioms`) | Every public export `⊆ {propext, Classical.choice, Quot.sound}` (0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 custom axioms) |

---

## 2. Exact Clause-by-Clause Mapping to `Tree3D4GeometryScans`, `Tree3D4GeometryRead706` & `Tree3D4GeometryGraphRealization`

All scan-block clause indices below were verified against both `context706` (`Tree3D4GeometryRead706.lean`) and `D4Raster799.context` (`Tree3D4GeometryGraphRealization.lean`), where the scan inductions and supporting scan Horn clauses share identical indices.

### 2.1 The 4 Geometric Scan Primitive-Recursion Inductions (via `certMemIndSide` + counted `certScanMemIndCounted`)

| Scan Induction | Role in `Tree3D4GeometryShapes` / `Scans` | Induction Var | Base Clause (Arity 1) | Step Clause (Arity 2) | `D4GeometryScanBlockRW` Combinator |
|---|---|---|---|---|---|
| `h537` | Coarsening / projection scan | `x4` (`var 4`) | cl. `596` (`← h269`) | cl. `615` (`← ih, h517`) | `certH537ScanInd` (built on `certScanPrimRec` → `D4Geometry221ClausesRW.certMemIndSide`) |
| `h535` | Inner pair-properness scan (`pairs`) | `x4` (`var 4`) | cl. `623` (`← h268`) | cl. `625` (`← ih, h498`) | `certH535ScanInd` |
| `h533` | Outer properness scan (`proper`) | `x3` (`var 3`) | cl. `626` (`← h184`) | cl. `629` (`← ih, h493`) | `certH533ScanInd` |
| `h545` | Disagreement sum scan (`readings`) | `x6` (`var 6`) | cl. `665` (`← h547`) | cl. `667` (`← ih, h441`) | `certH545ScanInd` |

In addition to `certScanPrimRec` (which delegates directly to `D4Geometry221ClausesRW.certMemIndSide`), Part 2 exports **`certScanMemIndCounted`** together with its **closed-form algebraic length bound** `certScanMemIndCounted_rwLen_le`:
$$\operatorname{rwLen}(\text{certScanMemIndCounted}) \le \operatorname{rwLen}(p_{\text{base}}) + \operatorname{rwLen}(p_{\text{step}}) + 26\,\operatorname{seqWidth}(\text{side}) + 200\,\operatorname{termLen}(t) + 80\,\operatorname{termLen}(t[x:=0]) + 80\,\operatorname{termLen}(t[x:=S(x)]) + 1800x + 15000.$$

### 2.2 The 9 Primary Supporting Scan Horn Clause Wrappers (via `certHornDischargeLit`)

| Wrapper in `D4GeometryScanBlockRW` | Clause Index | Arity | Premise Dependencies in `context706` / `D4Raster799.context` | Underlying Combinator |
|---|---|---|---|---|
| `certH517Step` | cl. `614` | `3` | `h518, h445, h67` (step helper for `h537`) | `certHorn3` (`certHorn3_rwLen_le`) |
| `certH538Coarsen` | cl. `621` | `6` | `h75, h78, h79, h81, h500, h537` (coarsening readout) | `certHorn6` |
| `certH498Step` | cl. `624` | `3` | `h439, h487, h157` (step helper for `h535` / `pairs_step`) | `certHorn3` (`certHorn3_rwLen_le`) |
| `certH536PairsFull` | cl. `627` | `6` | `h82, h83, h84, h85, h513, h535` (full inner `pairs` readout) | `certHorn6` |
| `certH493Step` | cl. `628` | `3` | `h86, h536, h157` (step helper for `h533` / `proper_step`) | `certHorn3` (`certHorn3_rwLen_le`) |
| `certH534ProperCoarse` | cl. `584` | `5` | coarse properness wrapper over `h533` | `certHorn5` |
| `certH532ProperFine` | cl. `590` | `5` | fine properness wrapper over `h533` | `certHorn5` |
| `certH441Step` | cl. `666` | `3` | `h96, h450, h67` (step helper for `h545` / `readings_step`) | `certHorn3` (`certHorn3_rwLen_le`) |
| `certH546ReadingsFull` | cl. `699` | `8` | `h422, h83, h84, h421, h85, h86, h515, h545` (full `readings` readout) | `certHorn8Side` |

Part 1 also provides exact `TargetCalculus.Term` pairing (`pairTerm`, `evalTerm_pairTerm`, `termLen_pairTerm`, matching `D4NativePathFields.pair a b = (a + b) * (a + b) + a`), compact $O(\log n)$ numeral terms (`numTerm`, `evalTerm_numTerm`), graph-atom encoders (`graphAtom4`..`graphAtom8` with `_isLiteral` proofs), and counted Horn discharge wrappers `certHorn1`..`certHorn6` and `certHorn8Side` (with explicit closed-form algebraic bounds `certHorn1_rwLen_le`, `certHorn2_rwLen_le`, `certHorn3_rwLen_le`).

---

## 3. Concrete `CertRW` Certificates: Algebraic Bounds vs. Live `#eval rwLen`

Every readout and scan law from `Tree3D4GeometryScans.lean` is instantiated as a literal `checkDomain`-certified `TargetCalculus.RWProof` with `noShadowingNNF = true`, a purely algebraic upper bound proved without `by decide` on proof terms, and a live `#eval rwLen` measurement:

| Certificate | `Tree3D4GeometryScans` Target | `nnfLen` | Live `#eval rwLen` | Proved Algebraic Bound | Bound Theorem |
|---|---|---:|---:|---:|---|
| `certPosRead` | `pos_read` (`f17 a ≠ 0 → 0 < a`) | `39` | **`7,853`** | `< 2^16` (`65,536`) | `certPosRead_rwLen_lt` |
| `certZeroRead` | `zero_read` (`f50 a ≠ 0 → a = 0`) | `39` | **`8,139`** | `< 2^16` (`65,536`) | `certZeroRead_rwLen_lt` |
| `certLeRead` | `le_read` (`f30 a b ≠ 0 → a ≤ b`) | `111` | **`11,077`** | `< 2^17` (`131,072`) | `certLeRead_rwLen_lt` |
| `certReadingsSumScanZero` | `readings` / `f545` (`x + y = 0 → x = 0 ∧ y = 0`) | `30` | **`31,945`** | `< 2^18` (`262,144`) | `certReadingsSumScanZero_rwLen_lt` |
| `certReadingsStepCong` | `readings` / `f545` step add congruence | `55` | **`1,784`** | `< 2^15` (`32,768`) | `certReadingsStepCong_rwLen_lt` |
| `certPairsProdScanNonZero` | `pairs` / `f535` & `proper` / `f533` (`x * y ≠ 0 → x ≠ 0 ∧ y ≠ 0`) | `28` | **`8,747`** | `< 2^18` (`262,144`) | `certPairsProdScanNonZero_rwLen_lt` |
| `certPairsStepCong` | `pairs` / `f535` & `proper` / `f533` step mul congruence | `55` | **`1,784`** | `< 2^15` (`32,768`) | `certPairsStepCong_rwLen_lt` |
| `certPairsChooseReadout` | `f148` choose indicator readout (`(1*b+0*1=b) ∧ (0*b+1*1=1)`) | `30` | **`264,429`** | `< 2^22 + 2^19` (`4,718,592`) | `certPairsChooseReadout_rwLen_lt` |
| `certOneNeZero` (imported) | `proper_base` (`1 ≠ 0`) | `5` | `—` | `≤ 2,050` | `certOneNeZero_rwLen_le` |
| **`certD4GeomW2ScanBlock`** | **Master Packet W2 conjunction (all 3 readouts + all 3 scans + `1 ≠ 0`)** | **`400`** | **`339,440`** | **`< 2^24 < tower 5`** | `certD4GeomW2ScanBlock_rwLen_lt_2_24`, `_tower5` |

### Soundness, `Nat` Extraction & Packet W2 Budget Theorems
- **`certD4GeomW2ScanBlock_checkDomain`**: `checkDomain certD4GeomW2ScanBlock.1`
- **`certD4GeomW2ScanBlock_noShadowing`**: `noShadowingNNF [] [] d4GeomW2ScanBlockForm = true`
- **`certD4GeomW2ScanBlock_sound`**: `∀ env : Env, holdsNNF env d4GeomW2ScanBlockForm` (via `rwProof_sound_sequent`)
- **`certD4GeomW2ScanBlock_extract_nat`**: extracts all 9 `Nat`-level theorems (`pos_read`, `zero_read`, `le_read`, bilateral `x + y = 0 → x = 0 ∧ y = 0`, add step congruence, `x * y ≠ 0 → x ≠ 0 ∧ y ≠ 0`, mul step congruence, both `choose` indicator branches, and `1 ≠ 0`) directly from the single kernel-checked `RWProof` term `certD4GeomW2ScanBlock`.
- **`d4_w2_scan_block_rwLen_lt_2_29`** & **`d4_w2_scan_block_rwLen_lt_tower5`**: proves that the full Packet W2 budget (`4` scan inductions `≤ 2^24` each + `65` supporting geometric/scan Horn clauses `≤ 2^20` each + `rwLen certD4GeomW2ScanBlock.1`) is strictly `< 2^29 < tower 5`.

---

## 4. Explicit Scope Boundary (Packet W2 vs. Remaining Packets W1, W3–W5)

**What Packet W2 (`D4GeometryScanBlockRW.lean`) proves:**
1. Reusable, `checkDomain`-certified `TargetCalculus.RWProof` induction engines for all **4** geometric scan inductions (`h537`, `h535`, `h533`, `h545`), built on `D4Geometry221ClausesRW.certMemIndSide` plus the public counted engine `certScanMemIndCounted` with closed-form algebraic `rwLen` bound.
2. Reusable, `checkDomain`-certified Horn discharge wrappers for the **9** primary supporting scan clauses (`h517`, `h538`, `h498`, `h536`, `h493`, `h534`, `h532`, `h441`, `h546`) plus general arity `1..6` and `8` Horn combinators (`certHorn1`..`certHorn6`, `certHorn8Side`) and `pairTerm` / `numTerm` / `graphAtom4..8` encoders.
3. Literal, closed, kernel-checked `CertRW` certificates for all **3** readouts (`pos_read`, `zero_read`, `le_read`) and all **3** geometric scan laws (`readings`/`f545`, `pairs`/`f535`, `proper`/`f533` + `choose` indicator + `1 ≠ 0`), bundled into **`certD4GeomW2ScanBlock`** (`rwLen = 339,440 < 2^24 < tower 5`), ready to plug directly into Packet W5 bank assembly.

**What remains outside Packet W2 (NOT claimed here):**
- **Packet W1 (`D4GeometryArithBlockRW.lean`):** the `7` primitive arithmetic inductions (`h67, h157, h50, h27, h63, h131, h99`) and `50` arithmetic Horn clauses.
- **Packet W3:** the `95` remaining non-inductive geometry/encoding/raster Horn clauses (including coordinate/distance/lookup clauses) and concrete bank clause instantiation across all `221` clauses.
- **Packet W4:** `Tree3D4GeometryValueAdjacent` / `Tree3D4GeometryGraphRealization` finite-graph / adjacency assembly connecting the instantiated `f503` product-of-9 readout to the full `D4` graph-coloring refutation.
- **Packet W5:** final end-to-end `221`-clause bank assembly combining Packets W1–W4 into one unified `CertRW` derivation of the complete `D4Geometry` bank.

---

## 5. Verbatim `#print axioms` Audit Output

Executed via standalone `lean.exe -j 1` against the compiled `ProtocolC/D4GeometryScanBlockRW.olean` (`AUDIT_EXIT=0`):

```text
posRead:              rwLen=7853  nnfLen=39
zeroRead:             rwLen=8139  nnfLen=39
leRead:               rwLen=11077  nnfLen=111
readingsSumScanZero:  rwLen=31945  nnfLen=30
readingsStepCong:     rwLen=1784  nnfLen=55
pairsProdScanNonZero: rwLen=8747  nnfLen=28
pairsStepCong:        rwLen=1784  nnfLen=55
pairsChooseReadout:   rwLen=264429  nnfLen=30
d4GeomW2ScanBlock:    rwLen=339440  nnfLen=400
'ProtocolC.D4GeometryScanBlockRW.evalTerm_pairTerm' does not depend on any axioms
'ProtocolC.D4GeometryScanBlockRW.evalTerm_numTerm' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certHorn1' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certHorn1_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certHorn2' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certHorn2_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certHorn3' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certHorn3_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certHorn4' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certHorn5' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certHorn6' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certHorn8Side' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certScanPrimRec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certH537ScanInd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certH535ScanInd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certH533ScanInd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certH545ScanInd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certH517Step' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certH538Coarsen' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certH498Step' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certH536PairsFull' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certH493Step' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certH534ProperCoarse' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certH532ProperFine' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certH441Step' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certH546ReadingsFull' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certScanMemIndCounted' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certScanMemIndCounted_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certPosRead' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certPosRead_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certZeroRead' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certZeroRead_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certLeRead' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certLeRead_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certReadingsSumScanZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certReadingsSumScanZero_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certReadingsStepCong' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certReadingsStepCong_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certPairsProdScanNonZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certPairsProdScanNonZero_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certPairsStepCong' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certPairsStepCong_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certPairsChooseReadout' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certPairsChooseReadout_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certD4GeomW2ScanBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certD4GeomW2ScanBlock_checkDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certD4GeomW2ScanBlock_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certD4GeomW2ScanBlock_rwLen_lt_2_24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certD4GeomW2ScanBlock_rwLen_lt_tower5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certD4GeomW2ScanBlock_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.certD4GeomW2ScanBlock_extract_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.d4_w2_scan_block_rwLen_lt_2_29' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4GeometryScanBlockRW.d4_w2_scan_block_rwLen_lt_tower5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
