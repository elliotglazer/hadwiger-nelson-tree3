# Protocol C — Packet W1 Report: Actual `CertRW` Derivations for the 51-Clause `D4GeometryArithmetic` Block

**Module:** `ProtocolC/D4GeometryArithBlockRW.lean` (`7,283` lines, `463,339` bytes)  
**Compiled artifact:** `.lake/build/lib/lean/ProtocolC/D4GeometryArithBlockRW.olean` (`19,703,032` bytes / `18.79 MB`)  
**Toolchain:** Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.*` ONLY — zero Mathlib, zero `lake build`)

---

## 1. Executive Summary & Honest Scope Boundary

Packet W1 (`ProtocolC.D4GeometryArithBlockRW`) replaces the combinator budget for the arithmetic foundation of the 221-clause `D4Geometry` split with **actual, guarded `TargetCalculus.RWProof` (`CertRW`) derivations** verified directly by the Lean 4 kernel:

- **Exact 51-clause W1 bank (`w1Clauses51`):** All `51` clauses (`0..26, 29..32, 34..46, 59..62, 152..154`) matching `D4FiniteHorizonLiteral.clauses[i]` verbatim, with `w1Clauses51_length : w1Clauses51.length = 51`, `w1Clauses51_noShadowing`, `w1Side_noShadowSeq`, `w1Side_closed`, `w1Side_noSet1`, `seqWidth_w1Side_le ≤ 410,000`, and `bankLenSum_w1Clauses51_le ≤ 410,000`.
- **All 44 W1 graph theorems (`10` base 0-premise axioms + `7` genuine ACA0 primitive-recursion inductions + `27` supporting/derived Horn & composition theorems):** Derived directly over `w1Side := w1Clauses51.map dualNNF` using zero-cut Tait clause-discharge combinators (`certClause0Use`–`certClause3Use`), side-context equality transfer (`certMemEqTransferBack`/`Fwd`), and modular ACA0 induction combinators (`certMemIndSideBound`, `certExIndSide`, `certW1PrimRec2`).
- **All 14 `D4GeometryArithmetic` functions + exact PA identities:**
  - Exact PA-term graph realizations: `add` (`f67 a b = a + b`) and `mul` (`f157 a b = a * b`);
  - Exact PA boundary identities: `pred 0 = 0`, `pred (S a) = a`, `zero 0 = 1`, `zero (S a) = 0`, `positive 0 = 0`, `positive (S a) = 1`, `sub a 0 = a`, `power a 0 = 1`, and `divrev a 0 = 0`;
  - Universal graph totality for all `14` arithmetic functions: `add (67)`, `mul (157)`, `pred (27)`, `zero (50)`, `positive (17)`, `sub (63)`, `le (30)`, `eq (66)`, `power (99)`, `choose (148)`, `divrev (131)`, `quot (129)`, `rem (124)`, and `digit (115)`.
- **Single closed, bank-guarded Master Certificate (`certD4GeomW1ArithBlock`):**
  - Target: `d4GeomW1ArithTarget := .allSet 0 (bankNNF w1Clauses51 w1ArithSummaryForm)` (quantifying over all `20` certified formulas in `w1ArithSummaryForm`),
  - `certD4GeomW1ArithBlock_checkDomain : checkDomain certD4GeomW1ArithBlock.1`,
  - `d4GeomW1ArithTarget_noShadowing : noShadowingNNF [] [] d4GeomW1ArithTarget = true`,
  - `certD4GeomW1ArithBlock_sound : ∀ ρ : Env, holdsNNF ρ d4GeomW1ArithTarget`,
  - Algebraic `rwLen` bounds (zero `by decide` on proof terms):
    - `certD4GeomW1ArithBlock_rwLen_le : rwLen certD4GeomW1ArithBlock.1 ≤ 12,000,000,000`
    - `certD4GeomW1ArithBlock_rwLen_lt_2_34 : rwLen certD4GeomW1ArithBlock.1 < 2 ^ 34`
    - `certD4GeomW1ArithBlock_rwLen_lt_2_35 : rwLen certD4GeomW1ArithBlock.1 < 2 ^ 35`
    - `certD4GeomW1ArithBlock_rwLen_lt_tower5 : rwLen certD4GeomW1ArithBlock.1 < tower 5`

### Honest Scope Boundary (W1 vs. W2–W5)
- **Covered by this module (Packet W1 ONLY):** The `51` arithmetic clauses (`0..26, 29..32, 34..46, 59..62, 152..154`), `44` arithmetic graph theorems, `7` arithmetic primitive-recursion inductions, and `14` `D4GeometryArithmetic` functions.
- **Outside Packet W1 (separate modules / downstream packets):**
  - **Packet W2 (`D4GeometryScanBlockRW`, already completed separately):** The `4` scan inductions (`h537, h535, h533, h545`) and scan clauses.
  - **Packet W3:** Remaining non-W1/W2 unit-step, raster, and grid Horn clauses.
  - **Packet W4:** `AllUnitPath` finite-geometry contradiction and `f503` product-unpack bridge.
  - **Packet W5:** Full `706`/`799`-clause bank assembly into `D4Geometry706Denial.target`.

---

## 2. Exact 51-Clause W1 Bank & Coverage Table

Every one of the `51` clauses in `w1Clauses51` (0-based indices `0..50`) is directly discharged via `certClause0Use`–`certClause3Use` in at least one W1 derivation:

| `w1Clauses51` Index | Original Clause ID | Graph Function / Role | Discharged In |
|---:|---:|---|---|
| `0` | `0` | `f105 = 0` (const 0) | `certH105` |
| `1` | `1` | `f27 0 = 0` (`pred` base) | `certH27_zero` |
| `2` | `2` | `f60 a b = a` (proj1) | `certH60` |
| `3` | `3` | `f27 (S a) = a` (`pred` step) | `certH27_step`, `certH27_succ` |
| `4` | `4` | `f15 a = a` (id) | `certH15` |
| `5` | `5` | `f63 a 0 = a` (`sub` base) | `certH63_all`, `certH63_zero_right` |
| `6` | `6` | `f74 a b c = c` (proj3/3) | `certH74` |
| `7` | `7` | `f70 a b c = pred c` | `certH70_open` |
| `8` | `8` | `f63 a (S b) = pred (f63 a b)` (`sub` step) | `certH63_all` |
| `9` | `9` | `f25 a = S a` (succ) | `certH25` |
| `10` | `10` | `f16 = 1` (const 1) | `certH16` |
| `11` | `11` | `f50 0 = 1` (`zero` base) | `certH50_zero` |
| `12` | `12` | `f30 a b = zero (sub a b)` (`le`) | `certH30_all` |
| `13` | `13` | `f67 a 0 = a` (`add` base) | `certH67_base` |
| `14` | `14` | `f71 a b c = S c` | `certH71` |
| `15` | `15` | `f67 a (S b) = S (f67 a b)` (`add` step) | `certH67_step` |
| `16` | `16` | `f28 a = 0` (const0_1) | `certH28` |
| `17` | `17` | `f157 a 0 = 0` (`mul` base) | `certH157_base` |
| `18` | `18` | `f72 a b c = a` (proj1/3) | `certH72` |
| `19` | `19` | `f62 a b c = c + a` | `certH62` |
| `20` | `20` | `f157 a (S b) = f157 a b + a` (`mul` step) | `certH157_step` |
| `21` | `21` | `f185 a b = 0` (const0_2) | `certH185` |
| `22` | `22` | `f50 (S a) = 0` (`zero` step) | `certH50_step`, `certH50_succ` |
| `23` | `23` | `f69 a b = b` (proj2) | `certH69` |
| `24` | `24` | `f64 a b = sub b a` | `certH64_all` |
| `25` | `25` | `f65 a b = sub a b + sub b a` | `certH65_all` |
| `26` | `26` | `f66 a b = zero (f65 a b)` (`eq`) | `certH66_all` |
| `27` | `29` | `f98 a = 1` (const1_1) | `certH98` |
| `28` | `30` | `f99 a 0 = 1` (`power` base) | `certH99_all`, `certH99_base` |
| `29` | `31` | `f155 a b c = c * a` | `certH155` |
| `30` | `32` | `f99 a (S b) = f99 a b * a` (`power` step) | `certH99_all` |
| `31` | `34` | `f131 a 0 = 0` (`divrev` base) | `certH131_all`, `certH131_zero_right` |
| `32` | `35` | `f17 a = zero (zero a)` (`positive`) | `certH17_inner`, `certH17_zero`, `certH17_succ_at` |
| `33` | `36` | `f18 a b c = positive a` | `certH18_open` |
| `34` | `37` | `f154 a b c = a * S c` | `certH154_open` |
| `35` | `38` | `f73 a b c = b` (proj2/3) | `certH73` |
| `36` | `39` | `f68 a b c = S b` | `certH68_open` |
| `37` | `40` | `f33 a b c = le (a * S c) (S b)` | `certH33_open` |
| `38` | `41` | `f132 a b c = positive a * f33 a b c` | `certH132_open` |
| `39` | `42` | `f111 a b c = c + f132 a b c` | `certH111_open` |
| `40` | `43` | `f131 a (S b) = f111 a b (f131 a b)` (`divrev` step) | `certH131_all` |
| `41` | `44` | `f129 a b = divrev b a` (`quot`) | `certH129_all` |
| `42` | `45` | `f128 a b = b * quot a b` | `certH128_all` |
| `43` | `46` | `f124 a b = sub a (b * quot a b)` (`rem`) | `certH124_all` |
| `44` | `59` | `f149 a b c = positive a * b` | `certH149_open` |
| `45` | `60` | `f61 a b c = zero a` | `certH61_open` |
| `46` | `61` | `f156 a b c = zero a * c` | `certH156_open` |
| `47` | `62` | `f148 a b c = f149 a b c + f156 a b c` (`choose`) | `certH148_open`, `certH148_all` |
| `48` | `152` | `f100 a b c = power b c` | `certH100_open` |
| `49` | `153` | `f112 a b c = quot a (power b c)` | `certH112_open` |
| `50` | `154` | `f115 a b c = rem (f112 a b c) b` (`digit`) | `certH115_open`, `certH115_all` |

---

## 3. All 7 ACA0 Primitive-Recursion Inductions & 14 Arithmetic Functions (`rwLen` Bounds)

| # | Function (`Tag`) | Induction / Combinator | Certificate | Proved `rwLen` Upper Bound |
|---:|---|---|---|---|
| 1 | `add` (`67`) | **Induction 1** (`certMemIndSideBound` + PA `addzero`/`addsucc`) | `certH67_all` | `≤ 75,000,000` |
| 2 | `mul` (`157`) | **Induction 2** (`certMemIndSideBound` + PA `mulzero`/`mulsucc`) | `certH157_all` | `≤ 170,000,000` |
| 3 | `pred` (`27`) | **Induction 3** (`certExIndSide`) + exact `pred (S v0) = v0` | `certH27_all`, `certH27_succ` | `≤ 65,000,000`, `≤ 95,000,000` |
| 4 | `zero` (`50`) | **Induction 4** (`certExIndSide`) + exact `zero (S v0) = 0` | `certH50_all`, `certH50_succ` | `≤ 80,000,000`, `≤ 110,000,000` |
| 5 | `positive` (`17`) | 2-premise composition + exact `positive (S v0) = 1` | `certH17_all`, `certH17_succ` | `≤ 200,000,000`, `≤ 160,000,000` |
| 6 | `sub` (`63`) | **Induction 5** (`certW1PrimRec2`) + exact `sub v0 0 = v0` | `certH63_all`, `certH63_zero_right` | `≤ 170,000,000`, `≤ 18,000,000` |
| 7 | `le` (`30`) | `certW1Comp2Arity2` (`h63, h50`) | `certH30_all` | `≤ 285,000,000` |
| 8 | `eq` (`66`) | `certW1Comp3Arity2` (`h64, h65`) + `certW1Comp2Arity2` (`h66`) | `certH66_all` | `≤ 635,000,000` |
| 9 | `power` (`99`) | **Induction 6** (`certW1PrimRec2`) + exact `power v0 0 = 1` | `certH99_all`, `certH99_base` | `≤ 290,000,000`, `≤ 35,000,000` |
| 10 | `choose` (`148`) | `h18 → h149`, `h61 → h156`, `h148` (`certW1Comp3Arity3Open`) | `certH148_all` | `≤ 905,000,000` |
| 11 | `divrev` (`131`) | **Induction 7** (`certW1PrimRec2`) + exact `divrev v0 0 = 0` | `certH131_all`, `certH131_zero_right` | `≤ 1,250,000,000`, `≤ 18,000,000` |
| 12 | `quot` (`129`) | `certW1Comp3Arity2` (`h69, h60, h131`) | `certH129_all` | `≤ 1,300,000,000` |
| 13 | `rem` (`124`) | `certW1Comp3Arity2` (`h128`), `certW1Comp3Arity2` (`h124`) | `certH124_all` | `≤ 1,750,000,000` |
| 14 | `digit` (`115`) | `h100 → h112 → h115` (`certW1Comp3Arity3Open`) | `certH115_all` | `≤ 3,505,000,000` |
| — | **Master W1** | `certW1ArithSummary` + `certBankIntro` (`51`) + `certAllSetIntro0` | `certD4GeomW1ArithBlock` | `≤ 12,000,000,000 < 2 ^ 34 < tower 5` |

---

## 4. Verification, Resource Profile & Axiom / Hygiene Audit

### Standalone Compilation (No `lake build`, No Mathlib)
- Command: `lean.exe -j 1 -R . -D Elab.async=false -o .lake/build/lib/lean/ProtocolC/D4GeometryArithBlockRW.olean ProtocolC/D4GeometryArithBlockRW.lean`
- Result: **`EXIT = 0`**, **`0` errors**, **`0` warnings**
- Wall time: **`71.88 s`** (`.olean` size: **`19,703,032` bytes / `18.79 MB`**)
- Peak RSS (measured during standalone compile): **`782 MB`** (`< 900 MB` cap, over `115 MB` headroom)

### Complete `#print axioms` Audit (`367 / 367` Public Declarations)
Audited all `367` public `def`/`theorem` declarations in `ProtocolC.D4GeometryArithBlockRW` against the compiled `.olean` (`0.99 s`, `EXIT = 0`):
- `[]` (no axioms): `113` declarations
- `[propext]`: `25` declarations
- `[propext, Quot.sound]`: `51` declarations
- `[propext, Classical.choice, Quot.sound]`: `178` declarations
- **Nonstandard / forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, custom `axiom`):** **`0`**

Selected verbatim `#print axioms` entries:
```text
'ProtocolC.D4GeometryArithBlockRW.certH67_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certH157_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certH27_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certH50_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certH63_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certH99_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certH148_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certH131_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certH115_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certW1ArithSummary' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certD4GeomW1ArithBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certD4GeomW1ArithBlock_checkDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certD4GeomW1ArithBlock_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certD4GeomW1ArithBlock_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certD4GeomW1ArithBlock_rwLen_lt_2_34' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certD4GeomW1ArithBlock_rwLen_lt_2_35' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4GeometryArithBlockRW.certD4GeomW1ArithBlock_rwLen_lt_tower5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Hygiene Scan
- UTF-8 BOM: **`False`** (both `.lean` and `.md`)
- Code-level `sorry` / `admit` / `native_decide` / `unsafe` / `axiom` / `Mathlib`: **`0`**
- Hardcoded local paths or staging directory references: **`0`**
- `__pycache__` directories: **`0`**
