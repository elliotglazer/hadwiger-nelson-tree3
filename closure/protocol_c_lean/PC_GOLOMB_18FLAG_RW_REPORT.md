# PC-GOLOMB-18FLAG-RW Report: `ProtocolC/GolombAndEighteenFlagRW.lean`

## Executive Summary

`ProtocolC/GolombAndEighteenFlagRW.lean` extends `ProtocolC/FiniteGraphColoringRW.lean` with constructive, **literal `checkDomain`-certified `TargetCalculus.RWProof`s** (`CertRW`, ZERO proxy cost, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, ZERO Mathlib) directly inside pure `Init` + `ProtocolC.FiniteGraphColoringRW` + `ProtocolC.MoserSpindleAndThreeCover`:

1. **Structural Non-3-Colorability of the 10-Vertex, 18-Edge Golomb Graph (`certGolombNot3Colorable`):**
   - Canonical unit-distance Golomb graph (`golombEdges`, 18 edges: hub `0` spokes to hexagon `1..6`, 6 rim edges `1-2-3-4-5-6-1`, inner equilateral triangle `7-8-9-7`, and 3 bridges `(1,7), (3,8), (5,9)`).
   - Compact structural proof (**ZERO `3^10 = 59,049` brute force!**): composes two 16-node spoke-fan forcings (`certHubFanForcesEq 0 1 2 3` [`22,161`] forcing `c1 = c3` and `certHubFanForcesEq 0 3 4 5` [`26,883`] forcing `c3 = c5`) via 2 `Cut`s into an 18-leaf inner-triangle shared-color refutation (`certTriangleAvoidSharedMid 1 3 5 7 8 9` [`44,558`]).
   - Exact algebraic kernel-verified length `certGolombNot3Colorable_rwLen_eq : rwLen certGolombNot3Colorable.1 = 186527` (`< 2^18`), shadowing-free (`certGolombNot3Colorable_noShadowing`), and sound (`certGolombNot3Colorable_sound`).
2. **Parametric 2-Color-Avoidance 5-Color Moser Spindle (`certMoser5ColorAvoidPair`) & Exact E11 18-Flag Exclusion (`certSpindle18Flags5Color`):**
   - Exact 18-flag disjunction `spindle18FlagsForm a b` (`7` forbidden-color site flags `c_i = a ∨ c_i = b` + `11` monochromatic Moser spindle edges, `(spindle18FlagList a b).length = 18`) matching `MoserSpindleAndThreeCover.spindleFlag` / `spindle_18_flags_cover_all` (`fcc9179e`).
   - For EVERY distinct forbidden pair `{a, b} ⊂ {0, 1, 2, 3, 4}`, `certMoser5ColorAvoidPair` reduces 5 colors to the remaining 3 colors via zero-cut branch elimination (`certReduce5To3`) and invokes `certMoserNot3ColorableOnColors` (directly reusing `FiniteGraphColoringRW.certMoserNot3Colorable` for `{3, 4}`!) in **1 SINGLE `Cut`** (**ZERO `5^7 = 78,125` brute force!**).
   - Exact algebraic kernel-verified length `certSpindle18Flags5Color_rwLen_eq : rwLen certSpindle18Flags5Color.1 = 230875` (`< 2^18`), shadowing-free (`spindle18FlagsForm_noShadowing`), sound (`certMoser5ColorAvoidPair_sound`, `certSpindle18Flags5Color_sound`), and semantically bridged directly to `MoserSpindleAndThreeCover.spindleFlag` (`certMoser5ColorAvoidPair_implies_spindleFlag`, `certSpindle18Flags5Color_implies_base5_word`).
3. **Hexagonal Wheel `H_7` (`χ(H_7) = 3`): `certWheelH7Not2Colorable` & `certWheelH7Proper3Colorable`:**
   - Lower bound (`certWheelH7Not2Colorable`): reuses `FiniteGraphColoringRW.certK3Not2Colorable` (`4,981`) directly in **1 SINGLE `Cut`** via the embedded triangle `{0, 1, 2}` → exact kernel-verified `rwLen = 39,714` (`< 2^16`).
   - Upper bound (`certWheelH7Proper3Colorable`): explicit existential witness `(0, 1, 2, 1, 2, 1, 2)` via `certInColors3Num`, `12 × certNumeralNe`, and `7 × certExNumIntroClosed` → exact kernel-verified `rwLen = 20,183` (`< 2^15`).

> **Scope note:** All `rwLen` figures below are isolated finite graph-coloring `TargetCalculus.RWProof` sizes in this module and are independent of any end-to-end `TREE(3)` upper bound.

---

## Build, Memory & Audit Summary

| Metric | Measured Value |
|---|---|
| Source file | `ProtocolC/GolombAndEighteenFlagRW.lean` (`1,601` lines, `88,359` bytes, UTF-8 without BOM) |
| Imports | `ProtocolC.FiniteGraphColoringRW`, `ProtocolC.MoserSpindleAndThreeCover` (**ZERO Mathlib**) |
| Build command | Standalone `lean.exe -j 1 -R . -o .lake/build/lib/lean/ProtocolC/GolombAndEighteenFlagRW.olean ProtocolC/GolombAndEighteenFlagRW.lean` |
| Build time (`-j 1`) | **`28.589 s`** (`0` errors, `0` warnings, `.olean` generated: `5,963,536` bytes) |
| Peak RSS (`-j 1`) | **`540.35 MB`** (single-threaded standalone compile with `set_option Elab.async false` and all 4 exact kernel `rwLen` proofs) |
| Declarations | **`40` public theorems** (`+ 3` private = `43` theorems total), **`28` public `def`/`abbrev`** (`+ 1` private = `29` defs total) |
| Lexical hygiene audit | `native_decide: 0`, `sorry: 0`, `admit: 0`, `axiom: 0`, `unsafe: 0`, `implemented_by: 0`, `extern: 0`, `ofReduceBool: 0`, `trustCompiler: 0` |
| Kernel axioms (all 54 audited exports) | Strictly `⊆ {propext, Classical.choice, Quot.sound}` (`4` zero-axiom, `4` `[propext]`, `7` `[propext, Quot.sound]`, `39` `[propext, Classical.choice, Quot.sound]`) |

---

## Live `#eval rwLen` & Exact Kernel Verification Table

All certificates are literal `CertRW` terms (`{ p : RWProof // checkDomain p = true }`) in `ProtocolC.TargetCalculus`.

| Certificate | Statement | Graph / Palette | Proof Architecture | Exact `rwLen` | Upper Bound | Verification |
|---|---|---:|---|---:|---|---|
| `certGolombNot3Colorable` | Golomb graph is not 3-colorable | `10v, 18e, 3c` | 2 × `certHubFanForcesEq` (`22,161` + `26,883`) + `certTriangleAvoidSharedMid` (`44,558`), 2 `Cut`s | **`186,527`** | `< 2^18` (`262,144`) | Kernel-proved `certGolombNot3Colorable_rwLen_eq` + `_bound` + live `#eval` |
| `certSpindle18Flags5Color` | E11 18-flag 5-color Moser spindle (`{3, 4}` forbidden) | `7v, 11e, 5c` (`18` flags) | 0-cut `certReduce5To3` + **1 `Cut`** on `certMoserNot3Colorable` (`86,875`) | **`230,875`** | `< 2^18` (`262,144`) | Kernel-proved `certSpindle18Flags5Color_rwLen_eq` + `_bound` + live `#eval` |
| `certMoser5ColorAvoidPair 0 1` | 18-flag 5-color Moser spindle (`{0, 1}` forbidden) | `7v, 11e, 5c` (palette `{2,3,4}`) | 0-cut `certReduce5To3` + **1 `Cut`** on `certMoserNot3ColorableOnColors 2 3 4` | **`235,169`** | `< 2^18` (`262,144`) | `checkDomain = true` + live `#eval` |
| `certMoser5ColorAvoidPair 1 3` | 18-flag 5-color Moser spindle (`{1, 3}` forbidden) | `7v, 11e, 5c` (palette `{0,2,4}`) | 0-cut `certReduce5To3` + **1 `Cut`** on `certMoserNot3ColorableOnColors 0 2 4` | **`233,128`** | `< 2^18` (`262,144`) | `checkDomain = true` + live `#eval` |
| `certWheelH7Not2Colorable` | Hexagonal wheel `H_7` is not 2-colorable | `7v, 12e, 2c` | **1 `Cut`** directly reusing `certK3Not2Colorable` (`4,981`) on `{0, 1, 2}` | **`39,714`** | `< 2^16` (`65,536`) | Kernel-proved `certWheelH7Not2Colorable_rwLen_eq` + `_bound` + live `#eval` |
| `certWheelH7Proper3Colorable` | Hexagonal wheel `H_7` is properly 3-colorable | `7v, 12e, 3c` | Witness `(0,1,2,1,2,1,2)` + `12 × certNumeralNe` + `7 × certExNumIntroClosed` | **`20,183`** | `< 2^15` (`32,768`) | Kernel `rfl` (`certWheelH7Proper3Colorable_rwLen_eq`) + `_bound` + live `#eval` |

### Verbatim Live `#eval` Output

```text
Golomb_not_3_colorable: rwLen=186527
Spindle_18flags_5color_3_4: rwLen=230875
Spindle_18flags_5color_0_1: rwLen=235169
Spindle_18flags_5color_1_3: rwLen=233128
WheelH7_not_2_colorable: rwLen=39714
WheelH7_proper_3_colorable: rwLen=20183
```

---

## Verbatim `#print axioms` Audit (All 54 Audited Exports)

All 54 audited declarations depend exclusively on standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`) — ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO `sorryAx`, ZERO custom axioms:

```text
'ProtocolC.GolombAndEighteenFlagRW.dualNNF_wrapAllVars' depends on axioms: [propext]
'ProtocolC.GolombAndEighteenFlagRW.dualNNF_disjList' depends on axioms: [propext]
'ProtocolC.GolombAndEighteenFlagRW.dualNNF_notInColorsList' depends on axioms: [propext]
'ProtocolC.GolombAndEighteenFlagRW.noShadowingNNF_wrapAllVars' depends on axioms: [propext, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.noShadowingNNF_wrapExVars' depends on axioms: [propext, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certWrapExVarsSelf' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certConjListMapIntro' depends on axioms: [propext, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certBridgeColorCollision' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certBridgeColorCollisionRev' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.golombEdges_length' does not depend on any axioms
'ProtocolC.GolombAndEighteenFlagRW.certGolombNot3Colorable_noShadowing' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certHubFanForcesEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certTriangleAvoidSharedMid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certGolombNot3Colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certGolombNot3Colorable_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certDiamondForcesEqColors' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.moserNot3ColorableColorsForm_012' does not depend on any axioms
'ProtocolC.GolombAndEighteenFlagRW.moserNot3ColorableColorsForm_noShadowing' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certMoserNot3ColorableOnColors' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.spindle18FlagList_length' does not depend on any axioms
'ProtocolC.GolombAndEighteenFlagRW.spindle18FlagsForm_noShadowing' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.mem_or_remaining3Colors' depends on axioms: [propext, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.remaining3Colors_length' depends on axioms: [propext, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certReduce5To3' depends on axioms: [propext, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certMoser5ColorAvoidPair' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certSpindle18Flags5Color' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certMoser5ColorAvoidPair_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certSpindle18Flags5Color_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.moserEdges_match_threeCover' depends on axioms: [propext]
'ProtocolC.GolombAndEighteenFlagRW.certMoser5ColorAvoidPair_implies_spindleFlag' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certSpindle18Flags5Color_implies_base5_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.wheelH7Edges_length' does not depend on any axioms
'ProtocolC.GolombAndEighteenFlagRW.certWheelH7Not2Colorable_noShadowing' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certWheelH7Not2Colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certWheelH7Not2Colorable_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certWheelH7Proper3Colorable_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certWheelH7Proper3Colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certWheelH7Proper3Colorable_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certPackDisjListAux_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certWrapAllVars_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certPackNonColorableBody_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certHubFanForcesEq_0123_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certHubFanForcesEq_0345_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certTriangleAvoidSharedMid_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certGolombNot3Colorable_rwLen_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certGolombNot3Colorable_rwLen_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certMoserNot3ColorableOnColors_012_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certSpindle18Flags5Color_rwLen_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certSpindle18Flags5Color_rwLen_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certWheelH7Not2Colorable_rwLen_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certWheelH7Not2Colorable_rwLen_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certWheelH7Proper3Colorable_rwLen_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.certWheelH7Proper3Colorable_rwLen_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.GolombAndEighteenFlagRW.all_golomb_18flag_wheel_rw_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
```
