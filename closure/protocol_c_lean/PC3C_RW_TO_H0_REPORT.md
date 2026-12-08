# Protocol C Agent 3c (`PC-3c`) Verification Report: End-to-End `RWProof → ClosedH0 → H2` Compilation & Controlled-Descent Extraction

**Status:** COMPLETE — **0 `sorry`**, **0 `native_decide`**, **0 custom axioms**, **0 warnings**, **0 Mathlib dependencies**, **0 hardcoded paths**.

---

## 1. Deliverables & Toolchain

- **Primary Lean 4 module:** `ProtocolC/RWToClosedH0.lean` (2,861 lines, `namespace ProtocolC.RWToClosedH0`)
- **Imports:** `ProtocolC.TargetCalculus`, `ProtocolC.TargetIFormula`, `ProtocolC.A2ControlledDescent` (`Init` only — ZERO Mathlib)
- **Compiler:** Lean `v4.30.0-rc2`
- **Build & audit verification:**
  - `.olean` build (`lean.exe -R . -o RWToClosedH0.olean ProtocolC/RWToClosedH0.lean`): **`EXIT=0`**, **14.61 s**, **503.9 MB** peak private RAM (`< 600 MB`), **0 stdout bytes**, **0 stderr bytes** (zero errors, zero warnings).
  - Full `#print axioms` audit across **80/80** public theorems & key definitions: **`EXIT=0`**, **2.10 s**, **`BAD_AXIOM_COUNT=0`**, all axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`.

---

## 2. Formally Proved Components

### Section 1: Term-Evaluation Equivalence (`TermEquiv`) & `ClosedH0` Lifting
- `evalCTerm`, `CTermEquiv`, mutually recursive `SetRefEquiv` & `TermEquiv` with proved reflexivity, symmetry, transitivity, and preservation of `negC`, `highRank`, `arRank`, `noFreeSetVar`, `isTrueLit`, `isConj2`, `isDisj2`, `WellTypedIdx`, `substNumC`, `substSetC`, and `compC`.
- `arTermEquivId`: constructive arithmetic identity derivation for any two `TermEquiv` closed arithmetic formulas (`highRank = 0`, `noFreeSetVar = true`) at exact ordinal `O_nat (2 * arRank A + 2)`.
- `closedH0MapTermEquiv` & `closedH0Weaken`: lifts any `ClosedH0 Γ b α` derivation along arbitrary weakening, permutation, contraction, AND `TermEquiv` term substitutions while preserving **both** `b` and `α` identically (handling both structural `.wk` and arbitrary compound-term `.exNum` with zero ordinal or cut-rank overhead!).

### Section 2: Masked Two-Sorted Environment Closing & `nnfToCForm` (Lemma 2.1)
- Masked two-sorted environments `NumEnv := Nat → Option Nat`, `SetEnv := Nat → Option SetRef` (`maskN`, `setN`, `maskS`, `setS`, `OnlyPreds`, `ValidEnv`), `closeTerm`, `closeNNF`, `closeSeq`, `termToCTerm`, and `nnfToCForm`.
- Complete **Lemma 2.1** formalization:
  - `closeNNF_dualNNF` & `nnfToCForm_dualNNF`: duality commutation (`dualNNF` ↔ `negC`).
  - `closeTerm_substTerm`, `closeNNF_substNumC`, `closeNNF_substSetC`: unconditional number/set component substitution identities.
  - `closeTerm_coincide`, `closeNNF_coincide`, `closeNNF_setN_not_mem`, `closeNNF_setS_not_mem`, `closeNNF_eq_nnfToCForm`: freshness invariance.
  - `closeNNF_substNNF_var`, `closeNNF_substSetNNF_var`, `closeNNF_substNNF_termEquiv`: exact capture-free substitution identities for variables and arbitrary compound terms.
  - `highRank_closeNNF`, `highRankNNF_eq_zero_of_isArithmetic`, `noFreeSetVar_closeNNF_arith`, `highRankNNF_le_nnfLen`.

### Section 3: Standard-Model Semantic Equivalence (`A2.holds` ↔ `TC.holdsNNF`)
- `holds_closeNNF_iff`: for every arithmetic `TargetCalculus.NNFForm` with no free set variables and every valuation `ρ`, `A2ControlledDescent.holds (closeNNF (fun x => some (ρ x)) defaultSetEnv f) ↔ TargetCalculus.holdsNNF (ρ, fun _ _ => False) f`.
- `holds_nnfToCForm_iff`: for every closed arithmetic `NNFForm`, `A2ControlledDescent.holds (nnfToCForm f) ↔ TargetCalculus.holdsNNF defaultEnv f`.
- `holds_exNum_witness_iff`: witness-by-witness equivalence for closed arithmetic existential sentences `.ex x body`.

### Section 4: Proof Metrics, Initial `H0`/`H2` Ordinals & Exact `8 * L^2 + 32 * L + 29` Vertex Bound
- Exact proof metrics matching Manuscript Section 2.3 & Proposition 3.3(2): `proofBIDepth p`, `proofHeight p`, `proofHighBound p`, `initialH0Ord p = ω^{b+1}·(h+2)`, `initialH2Ord p = ε_{exp_ω^d(ω^{b+1}·(h+2))}`, and Gallier ordinal tree vertex count `alphaInitVerts b h d := 2 * ((h + 2) * (4 * b + 6) - 1 + 2 * d + 4) - 1`.
- Proved unconditionally for every `p : TargetCalculus.RWProof Γ`:
  - `proofBIDepth_le_rwLen`, `proofHeight_le_rwLen`, `proofHighBound_le_rwLen`
  - `alphaInitVerts_le_quad` & `initialH2Ord_vertex_bound`:
    `alphaInitVerts (proofBIDepth p) (proofHeight p) (proofHighBound p) ≤ 8 * (rwLen p)^2 + 32 * rwLen p + 29`.

### Section 5–6: Complete `RWProof → ClosedH0 → H2` Compiler
- Derived `ClosedH0` gadgets matching Manuscript Proposition 2.2:
  - `closedH0_ca` (`CA0..CA5 → Id`, ordinal `ω · 2`, high bound `0`)
  - `closedH0_ia` + `closedH0_iaChain` (`IA_Unpack..IA_U5 → IA_Chain → IA_And → Id`, ordinal `ω · 2`, high bound `0`)
  - `closedH0_bi` + `naturalRelation_counter_ge` (`UnfoldBI → CounterBI → CounterBI_Y → CounterBI_ge/lt → BridgeZ0..Z2 → Id` via `Nat.strongRecOn`, ordinal `ω^{b2+2}·(h2+3)`, high bound `max 5 d2`)
- Master compiler `rwProofToClosedH0` covering **all 21 constructors** of `TargetCalculus.RWProof` (`ax1`, `ax2Subst`, `ia`, `ca`, `reflex`, `addzero`, `addsucc`, `mulzero`, `mulsucc`, `succinj`, `succnonzero`, `or0`, `or1`, `and`, `allNum`, `allSet`, `exNum`, `exSet`, `cut`, `wk`, `bi`), packaged into `rwProofToClosedH0Node` and `rwProofToH2Root`.
- `rwProofToH2Root_spec`: certifies `H2.WF`, `h2_ar_bound = 0`, exact end-sequent preservation, `h2_ord = initialH2Ord p < φ₁(φ₁(0)) < φ₂(0)`, and `alphaInitVerts ≤ 8 * L^2 + 32 * L + 29`.

### Section 7: End-to-End Controlled-Descent Extraction Theorems
- `rwProof_sigma01_controlled_descent_extraction`: for ANY closed arithmetic existential sentence `.ex x body` and ANY checked `p : RWProof [.ex x body]`, extracts a true witness `∃ u : Nat, A2.holds (substNumC x u (nnfToCForm body)) ∧ TC.holdsNNF (envUpdateNum defaultEnv x u) body` via `A2ControlledDescent.theorem_2_2_concrete_extraction`.
- **`rwProof_controlled_descent_extraction`**: from ANY closed `p : TargetCalculus.RWProof [nnf exists_u_I_form .pos]` with `checkDomain p`, produces the verified Stage-2 `H2` descent root `t0 = rwProofToH2Root p hDom` (satisfying `H2.WF`, `h2_ar_bound = 0`, `h2_ord < φ₁(φ₁(0)) < φ₂(0)`, `alphaInitVerts ≤ 8 * (rwLen p)^2 + 32 * rwLen p + 29`) AND extracts a true numerical witness **`∃ u : Nat, TargetCalculus.I_sat_arith u`** via `A2ControlledDescent.theorem_2_2_concrete_extraction`!

---

## 3. Complete `#print axioms` Audit Summary (80/80 Declarations)

| Axiom Set | Count | Representative Declarations |
| --- | ---: | --- |
| `[]` (no axioms) | 6 | `nnfToCForm`, `termEquiv_refl`, `ctermEquiv_refl`, etc. |
| `[propext]` | 27 | `nnfToCForm_dualNNF`, `closeNNF_dualNNF`, `highRankNNF_le_nnfLen`, etc. |
| `[propext, Quot.sound]` | 16 | `alphaInitVerts_le_quad`, `evalCTerm_substTerm`, `closeTerm_coincide`, etc. |
| `[propext, Classical.choice, Quot.sound]` | 31 | `holds_closeNNF_iff`, `holds_nnfToCForm_iff`, `holds_exNum_witness_iff`, `arTermEquivId`, `closedH0MapTermEquiv`, `closedH0_ca`, `closedH0_ia`, `closedH0_bi`, `rwProofToClosedH0`, `rwProofToH2Root_spec`, `rwProof_sigma01_controlled_descent_extraction`, `rwProof_controlled_descent_extraction` |
| **Forbidden (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms)** | **0** | **CLEAN** |

Static hygiene scan of `ProtocolC/RWToClosedH0.lean`:
- `sorry` / `native_decide` in code: **0** (1 mention in header comment only)
- `axiom` / `partial` / `unsafe` declarations: **0**
- Hardcoded workstation / user-home / URI file paths: **0**
