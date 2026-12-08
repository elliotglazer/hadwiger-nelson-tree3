# PC-GRAPH-CERT-RW Report: `ProtocolC/FiniteGraphColoringRW.lean`

## Executive Summary

`ProtocolC/FiniteGraphColoringRW.lean` implements constructive, **literal `checkDomain`-certified `TargetCalculus.RWProof`s** (`CertRW`, ZERO proxy cost, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, ZERO Mathlib) for finite graph coloring and non-colorability theorems inside pure `Init` + `ProtocolC.{DivModPow2AndBitOpsRW, RWProofCombinatorLibrary, Phase19DistinctnessAndPAAxiomsRW}`:

1. **Structural Non-3-Colorability of the 7-Vertex Moser Spindle (`certMoserNot3Colorable`):**
   - Uses a genuine **structural diamond-forcing proof** (`certDiamondForcesEq` on the two overlapping `K_4 - e` diamonds `{0,1,2,3}` and `{0,4,5,6}` forcing `v_0 = v_3` and `v_0 = v_6`, followed by `certEqForkTrans` to contradict the closing edge `(3, 6)`), **NOT** `3^7 = 2,187`-branch brute force (`32` branching nodes total).
   - Proved admissible (`certMoserNot3Colorable_noShadowing : noShadowingNNF [] [] moserNot3ColorableForm = true`), kernel-checked for exact length (`certMoserNot3Colorable_rwLen_eq : rwLen certMoserNot3Colorable.1 = 86875`), bounded (`certMoserNot3Colorable_rwLen_bound : rwLen certMoserNot3Colorable.1 < 2^17`), and proved sound (`certMoserNot3Colorable_sound`).
2. **General Recursive Pigeonhole Non-`k`-Colorability of `K_{k+1}` (`certPigeonholeColors`):**
   - Constructive branch-and-prune pigeonhole proof builder (`k!` pruned branches rather than `k^{k+1}`), instantiated to:
     - `certK3Not2Colorable` (`K_3` is not 2-colorable): exact `rwLen = 4,981` (`by rfl`, `< 2^13`),
     - `certK4Not3Colorable` (`K_4` is not 3-colorable): exact `rwLen = 30,916` (`by rfl`, `< 2^15`),
     - `certK6Not5Colorable` (`K_6` is not 5-colorable): exact live `#eval rwLen = 1,993,960` (`< 2^21`).
   - Proved universally sound (`certPigeonholeColors_sound`) and shadowing-free (`nonColorableForm_noShadowing`).
3. **Positive 5-Coloring Witness of `K_5` (`certK5Properly5Colorable`):**
   - Explicit existential witness `(v_0, v_1, v_2, v_3, v_4) = (0, 1, 2, 3, 4)` using `certNumeralNe` on all `10` edges of `K_5`, color-domain witnesses for each numeral `0..4`, and `5` applications of `certExNumIntroClosed`.
   - Exact `rwLen = 26,074` (`by rfl`, `< 2^15`), shadowing-free (`certK5Properly5Colorable_noShadowing`), and sound (`certK5Properly5Colorable_sound`).

> **Scope note:** All `rwLen` figures below are isolated finite graph-coloring `TargetCalculus.RWProof` sizes in this module and are independent of any end-to-end `TREE(3)` upper bound.

---

## Build, Memory & Audit Summary

| Metric | Measured Value |
|---|---|
| Source file | `ProtocolC/FiniteGraphColoringRW.lean` (`1,005` lines, `51,259` bytes, UTF-8 without BOM) |
| Imports | `ProtocolC.DivModPow2AndBitOpsRW`, `ProtocolC.RWProofCombinatorLibrary`, `ProtocolC.Phase19DistinctnessAndPAAxiomsRW` (**ZERO Mathlib**) |
| Build command | Standalone `lean.exe -j 1 -R . -o .lake/build/lib/lean/ProtocolC/FiniteGraphColoringRW.olean ProtocolC/FiniteGraphColoringRW.lean` |
| Build time (`-j 1`) | **`15.565 s`** (`0` errors, `0` warnings, `.olean` generated) |
| Peak RSS (`-j 1`) | **`426.77 MB`** (`< 450 MB`) |
| Declarations | **`21` public theorems** (`+ 6` private = `27` theorems total), **`28` public `def`/`abbrev`** (`+ 3` private = `31` defs total) |
| Lexical hygiene audit | `native_decide: 0`, `sorry: 0`, `admit: 0`, `axiom: 0`, `unsafe: 0`, `implemented_by: 0`, `extern: 0`, `ofReduceBool: 0`, `trustCompiler: 0` |
| Kernel axioms (all 32 audited exports) | Strictly `⊆ {propext, Classical.choice, Quot.sound}` |

---

## Live `#eval rwLen` & Kernel Verification Table

All certificates are literal `CertRW` terms (`{ p : RWProof // checkDomain p = true }`) in `ProtocolC.TargetCalculus`.

| Certificate | Graph / Statement | Vertices / Edges / Colors | Proof Architecture | Exact `rwLen` | Upper Bound | Verification |
|---|---|---:|---|---:|---|---|
| `certK3Not2Colorable` | `K_3` is not 2-colorable | `3 / 3 / 2` | `certPigeonholeColors 2` (`2!`-pruned) | **`4,981`** | `< 2^13` (`8,192`) | Kernel `rfl` (`certK3Not2Colorable_rwLen_eq`) + live `#eval` |
| `certK4Not3Colorable` | `K_4` is not 3-colorable | `4 / 6 / 3` | `certPigeonholeColors 3` (`3!`-pruned) | **`30,916`** | `< 2^15` (`32,768`) | Kernel `rfl` (`certK4Not3Colorable_rwLen_eq`) + live `#eval` |
| `certK6Not5Colorable` | `K_6` is not 5-colorable | `6 / 15 / 5` | `certPigeonholeColors 5` (`5!`-pruned) | **`1,993,960`** | `< 2^21` (`2,097,152`) | `checkDomain = true` + live `#eval` |
| `certK5Properly5Colorable` | `K_5` is properly 5-colorable | `5 / 10 / 5` | Witness `(0,1,2,3,4)` + `10 × certNumeralNe` + `5 × certExNumIntroClosed` | **`26,074`** | `< 2^15` (`32,768`) | Kernel `rfl` (`certK5Properly5Colorable_rwLen_eq`) + live `#eval` |
| `certMoserNot3Colorable` | Moser Spindle `M_7` is not 3-colorable | `7 / 11 / 3` | Structural diamond-forcing (`certDiamondForcesEq 0 1 2 3` [`22,242`] + `certDiamondForcesEq 0 4 5 6` [`29,325`] + `certEqForkTrans 0 3 6`, `32` branching nodes vs `3^7 = 2,187`) | **`86,875`** | `< 2^17` (`131,072`) | Kernel `rfl` (`certMoserNot3Colorable_rwLen_eq`) + `certMoserNot3Colorable_rwLen_bound` + live `#eval` |

### Verbatim Live `#eval` Output

```text
K3_not_2_colorable: rwLen=4981
K4_not_3_colorable: rwLen=30916
K6_not_5_colorable: rwLen=1993960
K5_properly_5_colorable: rwLen=26074
Moser7_not_3_colorable: rwLen=86875
```

---

## Structural Proof Architecture

1. **Formula & Admissibility Infrastructure (`nonColorableForm`, `noShadowingNNF`):**
   - `inColorsList v k` encodes `(v = 0 ∨ ... ∨ v = k-1)`, `notInColorsList v k` encodes its De Morgan dual `(v ≠ 0 ∧ ... ∧ v ≠ k-1)`, and `nonColorableForm nVerts k edges` builds `∀ v_0 ... ∀ v_{n-1}, (∨_v ¬inColors(v, k)) ∨ (∨_{(u,v) ∈ E} u = v)`.
   - `nonColorableForm_noShadowing` proves `noShadowingNNF [] [] (nonColorableForm nVerts k edges) = true` uniformly for all `nVerts`, `k`, and `edges` (quantifier-free body wrapped with distinct universal binders `0, 1, ..., nVerts - 1`).
2. **Equality-Refutation & Transitivity Combinators (`certSameColorCollision`, `certSameColorCollisionRev`, `certSplitNotInColors`, `certEqForkTrans`):**
   - `certSameColorCollision` derives `u ≠ c, v ≠ c, u = v` via equality-substitution (`certEqSubstEqLeft` + `certEqRefl`) without introducing extra cuts beyond the equality substitution step.
   - `certSplitNotInColors` recursively splits a `notInColorsList v k` conjunction into `k` branches `v ≠ 0`, ..., `v ≠ k-1`.
   - `certEqForkTrans` derives `u ≠ w, u = a, u = b, a = b` by combining `certEqSubstEqRight` and `certEqSymm`.
3. **Moser Spindle Structural Diamond-Forcing (`certDiamondForcesEq`, `certMoserNot3Colorable`):**
   - `moserEdges` encodes all `11` edges of the 7-vertex Moser spindle (`(0,1), (0,2), (1,2), (1,3), (2,3), (0,4), (0,5), (4,5), (4,6), (5,6), (3,6)`).
   - `certDiamondForcesEq a b c d` certifies that on any 3-colored diamond `K_4 - {a, d}` (vertices `a, b, c, d` with edges `(a,b), (a,c), (b,c), (b,d), (c,d)`), the opposite tips `a` and `d` must receive the same color (`a = d`), using a `3 × 2 = 6`-case split on `(b, c)` and a `3`-way split on `a` and `d` (with immediate pruning whenever `b = c` or `a ∈ {b, c}` or `d ∈ {b, c}`).
   - `certMoserNot3Colorable` cuts `v_0 = v_3` (from `certDiamondForcesEq 0 1 2 3`, `rwLen = 22,242`) and `v_0 = v_6` (from `certDiamondForcesEq 0 4 5 6`, `rwLen = 29,325`) into `certEqForkTrans 0 3 6` against the closing edge `(3, 6)`, yielding a `rwLen = 86,875` proof (`< 2^17`).
4. **General `K_{k+1}` Pigeonhole Engine (`certPigeonholeColors`):**
   - `certPigeonholeCore` recurses on remaining unused colors and remaining vertices: when vertex `v` is split across `k` colors, any color already assigned to an earlier vertex `u < v` immediately collides via the complete-graph edge `(u, v)` (`certSameColorCollision`), leaving only `k - 1` colors for the remaining vertices.
   - Termination is proved constructively via `length_filter_erase_lt`.
5. **Positive `K_5` 5-Coloring Certificate (`certK5Properly5Colorable`):**
   - Constructs `k5Properly5ColorableForm = ∃ v_0 ... ∃ v_4, (∧_{i < 5} inColors(v_i, 5)) ∧ (∧_{i < j < 5} v_i ≠ v_j)`, proves all `10` pairwise inequalities `0 ≠ 1, ..., 3 ≠ 4` via `certNumeralNe`, proves each numeral `0..4` satisfies `inColorsList`, and existentially generalizes all `5` variables via `certExNumIntroClosed`.

---

## Verbatim `#print axioms` Audit (All 32 Audited Exports)

All 32 audited declarations depend exclusively on standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`) — ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO `sorryAx`, ZERO custom axioms:

```text
'ProtocolC.FiniteGraphColoringRW.noShadowingNNF_of_quantFree' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.isQuantFreeNNF_dualNNF' depends on axioms: [propext]
'ProtocolC.FiniteGraphColoringRW.dualNNF_inColorsList' depends on axioms: [propext]
'ProtocolC.FiniteGraphColoringRW.inColorsList_quantFree' depends on axioms: [propext]
'ProtocolC.FiniteGraphColoringRW.notInColorsList_quantFree' depends on axioms: [propext]
'ProtocolC.FiniteGraphColoringRW.disjList_quantFree' depends on axioms: [propext]
'ProtocolC.FiniteGraphColoringRW.conjList_quantFree' depends on axioms: [propext]
'ProtocolC.FiniteGraphColoringRW.nonColorableSeq_quantFree' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.nonColorableSeq_noShadow' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.nonColorableForm_noShadowing' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certSameColorCollision' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certSameColorCollisionRev' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certSplitNotInColors' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certEqForkTrans' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certMoserNot3Colorable_noShadowing' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certDiamondForcesEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certMoserNot3Colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certMoserNot3Colorable_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certPigeonholeColors' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certK3Not2Colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certK4Not3Colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certK6Not5Colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certPigeonholeColors_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certK5Properly5Colorable_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certK5Properly5Colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certK5Properly5Colorable_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certK3Not2Colorable_rwLen_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certK4Not3Colorable_rwLen_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certK5Properly5Colorable_rwLen_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certMoserNot3Colorable_rwLen_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.certMoserNot3Colorable_rwLen_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FiniteGraphColoringRW.all_graph_coloring_rw_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
```
