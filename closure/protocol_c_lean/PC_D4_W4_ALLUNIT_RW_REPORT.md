# Packet W4 (`CP-D4-W4-ALLUNIT-COLORING-RW`) Verification Report: `ProtocolC/D4AllUnitPathColoringRW.lean`

## 1. Executive Summary & Build Metrics

`ProtocolC/D4AllUnitPathColoringRW.lean` executes **Packet W4** of the `221`-clause `D4Geometry` `CertRW` decomposition (`PC_D4_221_RW_REPORT.md`), formalizing the `Tree3D4AllUnitPath` finite-horizon coloring extraction, 9-reading (`G415(s,1)..G418(s,1)`) Horn/bank dispatchers, 3-, 4-, and 5-color finite-horizon Moser coloring contradictions, and finite-horizon stage-sequence denial in literal `checkDomain`-certified `TargetCalculus.RWProof` (`CertRW`, `noShadowingNNF [] [] = true`). It compiles purely against `Init` + `ProtocolC.{D4Geometry221ClausesRW, D4GeometryScanBlockRW, FiniteGraphColoringRW}` (zero Mathlib, zero `lake build`, zero overlap with W1 `D4GeometryArithBlockRW` or W3 `D4GeometryHornAndReadoutRW`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero `by decide` on proof terms).

| Metric | Measured Value |
|---|---|
| Source file | `ProtocolC/D4AllUnitPathColoringRW.lean` |
| Source size | `4,080` lines / `247,035` bytes (`UTF-8`, `BOM = False`) |
| Source SHA-256 | `573ae659e887bf2971326d5c3b60a4e96b30eaa7d64c608f9c83f473e6d532d5` |
| Declarations | `83` public (`49` `def`s, `34` `theorem`s) + `111` private (`38` `def`/`abbrev`s, `73` `theorem`s) |
| Imports | `ProtocolC.D4Geometry221ClausesRW`, `ProtocolC.D4GeometryScanBlockRW`, `ProtocolC.FiniteGraphColoringRW` (pure `Init` + `ProtocolC.*` only) |
| Standalone compile command | `lean.exe -j 1 -R . -D Elab.async=false -o .lake/build/lib/lean/ProtocolC/D4AllUnitPathColoringRW.olean ProtocolC/D4AllUnitPathColoringRW.lean` |
| Diagnostics | **0 errors, 0 warnings** (`EXIT = 0`) |
| Compile wall time | **`47.60 s`** (`< 60 s` cap) |
| Peak private RAM / working set | **`718.95 MB`** private (`882.75 MB` working set, strictly `< 900 MB` cap) |
| `.olean` output | `.lake/build/lib/lean/ProtocolC/D4AllUnitPathColoringRW.olean` — **`16,497,392` bytes (`15.73 MB`)** |
| Master certificate live `#eval rwLen` | **`3,095,156`** (`< 2^22 = 4,194,304`; proved algebraically `< 2^26 = 67,108,864 < tower 5`) |
| Master certificate `nnfLen` | **`5,320`** (`noShadowingNNF [] [] d4GeomW4AllUnitColoringForm = true`) |
| Axiom audit (`#print axioms`) | Every public export (`83/83`) `⊆ {propext, Classical.choice, Quot.sound}` (0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 custom axioms) |

---

## 2. Exact Correspondence to `Tree3D4AllUnitPath` & Supporting `unit-distance-cutoff` Modules

### 2.1 Part 1: 9 Unit-Distance Graph Readings (`G415(s,1)..G418(s,1)`), Arity-9 Horn/Bank Dispatchers & `splitOne`

| `D4AllUnitPathColoringRW` Definition | Upstream Target (`unit-distance-cutoff`) | Role in `CertRW` |
|---|---|---|
| `g415Atom`, `g416Atom`, `g417Atom`, `g454Atom`, `g456Atom`, `g425Atom`, `g534Atom`, `g532Atom`, `g418Atom`, `g503Atom`, `nineReadingsAtoms` | `Tree3D4GeometryGraphRealization` / `D4Raster799.context` (`G415..G418` + `G503` product of 9 readings) | Exact `graphAtom*` encodings of the 9 unit-distance graph readings and their product `G503` (`nineReadingsAtoms_all_isLiteral`) |
| `certHorn9` (`certHorn9_rwLen_le`), `certNineReadingsDispatch`, `certNineReadingsBankCut` | Arity-9 Horn discharge & bank cut connecting the 9 readings to `G503` (`f503`) | Counted arity-9 Horn dispatcher with closed-form algebraic `rwLen` bound + bank-level 9-reading cut combinator |
| `certSplitOneLeft` (`certSplitOneLeftAt`), `certSplitOneRightAt`, `certSplitOne`, `certProd9EqOne` | `Tree3D4SelectedDigitSources.splitOne` (`a * b = 1 → a = 1 ∧ b = 1`) & 9-factor unpacking of `f503 = 1` | Literal closed `CertRW` proof of `∀ v0 ∀ v2, v0 * v2 ≠ 1 ∨ (v0 = 1 ∧ v2 = 1)` and 9-factor conjunction unpacker `prod9EqOneForm` |

### 2.2 Part 2: Finite-Horizon Coloring Extraction (`extract` / `scanCard`) & Rational Pythagorean Scaling (`all_real`)

| Certificate in `D4AllUnitPathColoringRW` | Upstream Target | Closed NNF Formula (`noShadowingNNF = true`) |
|---|---|---|
| `certLtSuccSplit` | `Tree3PaletteRegisteredGridRows.get` step (`i < m + 1 → i = m ∨ i < m`) | `∀ v0 ∀ v2, (∀ v3, v0 + S(v3) ≠ S(v2)) ∨ v0 = v2 ∨ ∃ v4, v0 + S(v4) = v2` |
| `certFlattenLtSquare` | `Tree3PaletteRegisteredGridRows.flatten` (`x < s ∧ y < s → x + s * y < s * s`, witness `v5 := s * v4 + v3`) | `∀ v0..v4, v1 + S(v3) ≠ v0 ∨ v2 + S(v4) ≠ v0 ∨ ∃ v5, (v1 + v0 * v2) + S(v5) = v0 * v0` |
| `certScanCardRowStep` | `Tree3PaletteRegisteredGridCaps.rowsSum` / `scanCard` | `∀ v0 ∀ v1 ∀ v2, v0 * S(v1) = v0 * v1 + v0 ∧ v2 + v0 * v1 = v0 * v1 + v2` |
| `certMarkedCapDropOne` | `Tree3PaletteRegisteredGridCaps.markedCap` & `Tree3D4GeometryValueAdjacent.adjacent_of_value` | `∀ v0 ∀ v1, (∀ v2, (v0 + 1) + v2 ≠ v1) ∨ ∃ v3, v0 + S(v3) = v1` |
| `certPairOKProperColor` | `Tree3PaletteRegisteredGridRows.extract` edge properness (`pairOK ≠ 0 → c1 ≠ c2`) | `∀ v0 ∀ v1 ∀ v2, v0 * (v1 * v2) = 0 ∨ (v0 ≠ 0 ∧ v1 ≠ 0 ∧ v2 ≠ 0)` |
| `certPythagoreanScale` | `Tree3D4AllUnitPath.all_real` rational-denominator clearing (`a² + b² = q² → (a·u)² + (b·u)² = (q·u)²`) | `∀ v3..v6, v3*v3 + v4*v4 ≠ v5*v5 ∨ (v3*v6)*(v3*v6) + (v4*v6)*(v4*v6) = (v5*v6)*(v5*v6)` |

### 2.3 Part 3: Finite-Horizon Unit-Distance Coloring Contradictions & Stage-Sequence Denial in `CertRW`

| Certificate / Combinator | Upstream Target / Graph Obstruction | Structure in Literal `CertRW` |
|---|---|---|
| `certDiamondForcesEqOn`, `certMoserCoreOn` | Parametric 3-color Moser diamond (`16` leaves) & 7-vertex Moser spindle over arbitrary 3-color palettes `[c0, c1, c2]` | Reusable parametric `CertRW` refutation engine + algebraic `rwLen` bounds (`certDiamondForcesEqOn_rwLen_lt_2_18`, `certMoserCoreOn_rwLen_lt`) |
| `certMoserNot3Colorable` (re-exported from `FiniteGraphColoringRW`) | 3-color Moser spindle (`7` vertices, `11` edges, colors `{0,1,2}`) | Imported `CertRW` certificate (`rwLen = 86,875 < 2^19`) |
| `certMoserSuspensionNot4Colorable` | 4-color Moser suspension `M_7 + apex` (`8` vertices, `18` edges, colors `{0,1,2,3}`) | Splits apex vertex `7` into 4 cases; each branch drops color `c` via `certDropColor4` and invokes `certMoserCoreOn` (`4 × 32 = 128` branching leaves; `rwLen = 528,443 < 2^22`) |
| `certRaster5ColorMoserExclusion` | 5-color finite-horizon raster obstruction (`digit w 5 idx ∈ {0..4}` on `M_7`) | Lifts 5-color proper coloring avoiding `{3, 4}` to 3-color Moser spindle via 7 calls to `certLift5To3` + `certMoserCoreOn 0 1 2` (`rwLen = 225,002 < 2^21`) |
| `certFiniteHorizonStageDenial` | `D4NativeNoPath.denied` & `D4FiniteHorizonCut.no_realized_transition` (`stage(n,d,w) ∧ stage(n+1,D,v) ∧ ¬adj(n,d,w,D,v)` refutes universal transition law) | Cut-free sequent derivation closing `∀ V_0` via `certAllSetIntro0` over bank-encoded `stageAtom` (`1000`) and `adjAtom` (`549`), with distinct binders `0..4` vs `5..9` (`noShadowingNNF = true`, `rwLen = 130,766 < 2^20`) |

---

## 3. Concrete `CertRW` Certificates: Algebraic Bounds vs. Live `#eval rwLen`

Every closed Packet W4 certificate is a literal, kernel-checked `checkDomain`-certified `TargetCalculus.RWProof` (`noShadowingNNF = true`) with a purely algebraic `rwLen` upper bound (ZERO `by decide` on proof terms) and a live `#eval rwLen` measurement:

| Certificate | Role | `nnfLen` | Live `#eval rwLen` | Proved Algebraic Bound | Bound Theorem |
|---|---|---:|---:|---:|---|
| `certSplitOneLeft` | Left factor of `splitOne` (`a*b = 1 → a = 1`) | `25` | **`52,565`** | `< 2^19 + 2^14` (`540,672`) | `certSplitOneLeft_rwLen_lt` |
| `certSplitOne` | Full `Tree3D4SelectedDigitSources.splitOne` | `33` | **`220,541`** | `< 2^22` (`4,194,304`) | `certSplitOne_rwLen_lt` |
| `certLtSuccSplit` | `productScan` / `get` trichotomy (`i < m+1 → i = m ∨ i < m`) | `61` | **`19,370`** | `< 2^18` (`262,144`) | `certLtSuccSplit_rwLen_lt` |
| `certFlattenLtSquare` | 2D→1D `flatten` bound (`x < s ∧ y < s → x + s*y < s*s`) | `91` | **`197,835`** | `< 2^22` (`4,194,304`) | `certFlattenLtSquare_rwLen_lt` |
| `certScanCardRowStep` | `rowsSum` / `scanCard` step law | `53` | **`32,509`** | `< 2^19` (`524,288`) | `certScanCardRowStep_rwLen_lt` |
| `certMarkedCapDropOne` | `markedCap` / `adjacent_of_value` (`a+1 ≤ b → a < b`) | `47` | **`54,940`** | `< 2^20` (`1,048,576`) | `certMarkedCapDropOne_rwLen_lt` |
| `certPairOKProperColor` | `extract` `pairOK` proper-coloring discharge | `81` | **`2,223`** | `< 2^15` (`32,768`) | `certPairOKProperColor_rwLen_lt` |
| `certPythagoreanScale` | `all_real` rational-denominator Pythagorean scaling | `168` | **`1,498,636`** | `< 2^25` (`33,554,432`) | `certPythagoreanScale_rwLen_lt` |
| `certMoserNot3Colorable` (imp.) | 3-color Moser spindle (`M_7`, 7v / 11e) | `380` | **`86,875`** | `< 2^19` (`524,288`) | `certMoserNot3Colorable_rwLen_bound` |
| `certMoserSuspensionNot4Colorable` | 4-color Moser suspension (`M_7 + apex`, 8v / 18e) | `644` | **`528,443`** | `< 2^22` (`4,194,304`) | `certMoserSuspensionNot4Colorable_rwLen_lt` |
| `certRaster5ColorMoserExclusion` | 5-color finite-horizon Moser raster exclusion | `716` | **`225,002`** | `< 2^21` (`2,097,152`) | `certRaster5ColorMoserExclusion_rwLen_lt` |
| `certFiniteHorizonStageDenial` | Bank-encoded finite-horizon stage-sequence denial (`∀ V_0`) | `3,036` | **`130,766`** | `< 2^20` (`1,048,576`) | `certFiniteHorizonStageDenial_rwLen_lt` |
| **`certD4GeomW4AllUnitColoring`** | **Master Packet W4 conjunction (all 11 closed certificates)** | **`5,320`** | **`3,095,156`** | **`< 2^26 < tower 5`** | `certD4GeomW4AllUnitColoring_rwLen_lt_2_26`, `_tower5` |

### Soundness, Direct `Nat` Extraction & Packet W4 Composition Budget Theorems
- **`certD4GeomW4AllUnitColoring_checkDomain`**: `checkDomain certD4GeomW4AllUnitColoring.1`
- **`certD4GeomW4AllUnitColoring_noShadowing`**: `noShadowingNNF [] [] d4GeomW4AllUnitColoringForm = true`
- **`certD4GeomW4AllUnitColoring_sound`**: `∀ env : Env, holdsNNF env d4GeomW4AllUnitColoringForm` (via `rwProof_sound_sequent`)
- **`certD4GeomW4AllUnitColoring_extract_nat`**: extracts all 11 `Nat`-level and set-model theorems directly from the single kernel-checked `RWProof` term `certD4GeomW4AllUnitColoring` (`splitOne`, `ltSuccSplit`, `flattenLtSquare`, `scanCardRowStep`, `markedCapDropOne`, `pairOKProperColor`, `pythagoreanScale`, 3-color Moser non-3-colorability, 4-color Moser suspension non-4-colorability, 5-color Moser raster exclusion, and finite-horizon stage-sequence denial over arbitrary `S : Nat → Prop`).
- **`d4_w4_allunit_coloring_rwLen_lt_2_32`** & **`d4_w4_allunit_coloring_rwLen_lt_tower5`**: proves that the full Packet W4 composition budget (9-reading bank dispatch + 9-factor `splitOne` unpacking + extraction/Pythagorean/Moser/stage-denial assembly + `rwLen certD4GeomW4AllUnitColoring.1`) is strictly `< 2^32 < tower 5`.

---

## 4. Explicit Scope Boundary (Packet W4 vs. Packets W1–W3, W5 & Guarded Antecedents)

**What Packet W4 (`D4AllUnitPathColoringRW.lean`) proves:**
1. Reusable `checkDomain`-certified arity-9 Horn/bank cut dispatchers (`certHorn9`, `certNineReadingsDispatch`, `certNineReadingsBankCut`) for the 9 unit-distance graph readings (`G415(s,1)..G418(s,1)`) and `G503`, plus literal `CertRW` proofs of `Tree3D4SelectedDigitSources.splitOne` (`certSplitOne`) and 9-factor unpacking (`certProd9EqOne`).
2. Literal, closed, kernel-checked `CertRW` proofs of the finite-horizon coloring extraction and scaling laws (`certLtSuccSplit`, `certFlattenLtSquare`, `certScanCardRowStep`, `certMarkedCapDropOne`, `certPairOKProperColor`, `certPythagoreanScale`).
3. Literal, closed, kernel-checked `CertRW` finite-horizon coloring contradictions (`certDiamondForcesEqOn`, `certMoserCoreOn`, `certMoserSuspensionNot4Colorable`, `certRaster5ColorMoserExclusion`, plus imported `certMoserNot3Colorable`) and the bank-encoded finite-horizon stage-sequence denial (`certFiniteHorizonStageDenial`).
4. Master Packet W4 conjunction **`certD4GeomW4AllUnitColoring`** (`rwLen = 3,095,156 < 2^26 < tower 5`, `nnfLen = 5,320`, `noShadowingNNF = true`, sound in `(ℕ, 𝒫(ℕ))`, with direct `Nat` extraction `certD4GeomW4AllUnitColoring_extract_nat`), ready to plug directly into Packet W5.

**What remains outside Packet W4 (NOT claimed here):**
- **Packet W1 (`D4GeometryArithBlockRW.lean`):** the `7` primitive arithmetic inductions (`h67, h157, h50, h27, h63, h131, h99`) and `50` arithmetic Horn clauses.
- **Packet W2 (`D4GeometryScanBlockRW.lean`):** the `4` geometric scan inductions (`h537, h535, h533, h545`) and scan readouts (imported by W4).
- **Packet W3 (`D4GeometryHornAndReadoutRW.lean`):** the remaining non-inductive geometry/encoding/raster Horn clauses and concrete readout bank derivations.
- **Packet W5 & guarded-geometry antecedents:** final end-to-end assembly of Packets W1–W4 into the complete `221`-clause `D4Geometry` bank (`D4GeometryPhysical.guarded` / `D4Geometry706Denial.target`), discharging any remaining guarded-geometry antecedents, and closing `exists_u_I_form` — **Packet W4 does NOT claim closed `exists_u_I_form`**.

---

## 5. Hygiene Audit & Verbatim `#print axioms` Output

- **Hygiene:** `0` UTF-8 BOMs, `0` `sorry`/`admit`/`native_decide`/`unsafe`/`axiom`, `0` Mathlib references, `0` local/staging path leaks, `0` `__pycache__` artifacts.
- **Audit command:** standalone `lean.exe -j 1 -R .` importing compiled `ProtocolC.D4AllUnitPathColoringRW` (`AUDIT_EXIT = 0`):

```text
certSplitOneLeft:                 rwLen=52565  nnfLen=25
certSplitOne:                     rwLen=220541  nnfLen=33
certLtSuccSplit:                  rwLen=19370  nnfLen=61
certFlattenLtSquare:              rwLen=197835  nnfLen=91
certScanCardRowStep:              rwLen=32509  nnfLen=53
certMarkedCapDropOne:             rwLen=54940  nnfLen=47
certPairOKProperColor:            rwLen=2223  nnfLen=81
certPythagoreanScale:             rwLen=1498636  nnfLen=168
certMoserNot3Colorable (imp):     rwLen=86875  nnfLen=380
certMoserSuspensionNot4Colorable: rwLen=528443  nnfLen=644
certRaster5ColorMoserExclusion:   rwLen=225002  nnfLen=716
certFiniteHorizonStageDenial:     rwLen=130766  nnfLen=3036
certD4GeomW4AllUnitColoring:      rwLen=3095156  nnfLen=5320
'ProtocolC.D4AllUnitPathColoringRW.g415Atom' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.g416Atom' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.g417Atom' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.g454Atom' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.g456Atom' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.g425Atom' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.g534Atom' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.g532Atom' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.g418Atom' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.g503Atom' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.nineReadingsAtoms' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.nineReadingsAtoms_all_isLiteral' depends on axioms: [propext]
'ProtocolC.D4AllUnitPathColoringRW.certHorn9' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certHorn9_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certNineReadingsDispatch' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certNineReadingsBankCut' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.splitOneLeftForm' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.splitOneForm' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.splitOneForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certSplitOneLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certSplitOneLeft_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certSplitOneLeftAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certSplitOneLeftAt_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certSplitOneRightAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certSplitOneRightAt_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certSplitOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certSplitOne_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.prod9EqOneForm' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.prod9EqOneForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certProd9EqOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.ltSuccSplitForm' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.ltSuccSplitForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certLtSuccSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certLtSuccSplit_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.flattenLtSquareForm' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.flattenLtSquareForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certFlattenLtSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certFlattenLtSquare_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.scanCardRowStepForm' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.scanCardRowStepForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certScanCardRowStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certScanCardRowStep_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.markedCapDropOneForm' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.markedCapDropOneForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certMarkedCapDropOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certMarkedCapDropOne_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.pairOKProperColorForm' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.pairOKProperColorForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certPairOKProperColor' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certPairOKProperColor_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.pythagoreanScaleForm' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.pythagoreanScaleForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certPythagoreanScale' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certPythagoreanScale_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certDiamondForcesEqOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certMoserCoreOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.moserSuspEdges' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.moserSuspNot4ColorableForm' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.moserSuspNot4ColorableForm_noShadowing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certMoserSuspensionNot4Colorable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.raster5ColorMoserSeq' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.raster5ColorMoserForm' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.raster5ColorMoserForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certRaster5ColorMoserExclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.stageAtom' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.adjAtom' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.stageTransMatrix' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.finiteHorizonStageDenialForm' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.finiteHorizonStageDenialForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certFiniteHorizonStageDenial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certFiniteHorizonStageDenial_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certMoserSuspensionNot4Colorable_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certRaster5ColorMoserExclusion_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.d4GeomW4AllUnitColoringForm' does not depend on any axioms
'ProtocolC.D4AllUnitPathColoringRW.certD4GeomW4AllUnitColoring_noShadowing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certD4GeomW4AllUnitColoring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certD4GeomW4AllUnitColoring_checkDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certD4GeomW4AllUnitColoring_rwLen_lt_2_26' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certD4GeomW4AllUnitColoring_rwLen_lt_tower5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certD4GeomW4AllUnitColoring_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.certD4GeomW4AllUnitColoring_extract_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.d4_w4_allunit_coloring_rwLen_lt_2_32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AllUnitPathColoringRW.d4_w4_allunit_coloring_rwLen_lt_tower5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
