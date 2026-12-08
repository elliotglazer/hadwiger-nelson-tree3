# Protocol C Pure-Lean Verification Report: `PC-PROOF-TREE` (`ProtocolC.SequentProofTreeCombinatorics`)

## 1. Executive Summary

`ProtocolC/SequentProofTreeCombinatorics.lean` formally proves the exact combinatorics of sequent proof-DAG unfolding versus proof-tree size, linear versus binary-shared cut chains, balanced binary cut-tree depth, and unary-width versus structural-AST proof-length accounting (`F-COST-01` / `F-COST-02` mathematical foundation) in **100% pure `Init` Lean 4 (`v4.30.0-rc2`)** with **ZERO external imports**, **ZERO Mathlib**, **ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom `axiom`s**, and **ZERO `Classical.choice`** across all **50 exported theorems** (`#print axioms ⊆ {propext, Quot.sound}`).

| Metric | Value |
|---|---|
| Module | `ProtocolC.SequentProofTreeCombinatorics` ([ProtocolC/SequentProofTreeCombinatorics.lean](ProtocolC/SequentProofTreeCombinatorics.lean)) |
| Toolchain | Lean 4 `v4.30.0-rc2` (`Init` only — zero imports) |
| Total Lines | `1,527` |
| Exported Theorems | `50` (`100%` constructive) |
| Build Command | `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/SequentProofTreeCombinatorics.olean ProtocolC/SequentProofTreeCombinatorics.lean` |
| Compile Result | `COMPILE_EXIT=0` (`8.19s`, `0` errors, `0` warnings) |
| Axiom Audit | `AUDIT_EXIT=0`, `FORBIDDEN=0`, `CLASSICAL_CHOICE=0`, `NO_AXIOMS=3`, `PROPEXT=47`, `QUOT_SOUND=42` |

---

## 2. Formalized Sections & Theorem Inventory

### Section 0: Finite-Sum Arithmetic Helpers (`sumFin`) — 9 theorems
- `sumFin_zero`, `sumFin_succ`, `sumFin_congr`, `sumFin_add`, `sumFin_const`, `sumFin_mul_left`, `sumFin_mul_right`, `sumFin_le_sumFin`, `sumFin_ite_eq`

### Section 1: Abstract Proof Trees (`PTree`) & Topological Proof DAGs (`ProofDAG`) — 9 theorems
- Inductive `PTree` (`leaf`, `unary`, `binary`), `treeNodes`, `treeCost`, `treeDepth`, `treeLeaves`, `completeBinTree`.
- Inductive `DAGStep` (`dLeaf`, `dUnary`, `dBinary`), `ProofDAG := List DAGStep`, `stepCost`, `IsTopological`, `unfoldAt`, `unfoldTree`, `unfoldedNodes`, `unfoldedCost`, `dagTotalCost`.
- `treeNodes_pos`, `treeLeaves_pos`, `treeLeaves_le_treeNodes`, `treeDepth_lt_treeNodes`.
- `treeNodes_add_one_le_pow2_depth`, `treeNodes_le_pow2_depth`, `treeLeaves_le_pow2_depth`: exact `treeNodes t ≤ 2 ^ (treeDepth t + 1) - 1` and `treeLeaves t ≤ 2 ^ treeDepth t`.
- `completeBinTree_depth`, `completeBinTree_nodes`: exact tightness witness `treeNodes (completeBinTree c d) = 2 ^ (d + 1) - 1`.

### Section 2: Exponential Unfolding Bounds, Tight Lower Bound, Path-Multiplicity DP & Bounded Reuse (`F-COST-01`) — 17 theorems
- **General Exponential Upper Bound**: `dag_unfoldAt_nodes_add_one_le_pow2`, `dag_unfoldedNodes_le_pow2_len` (`unfoldedNodes D ≤ 2 ^ D.length - 1` for every nonempty `D`).
- **Tight Exponential Lower-Bound Family (`doublingDAG n`)**: `doublingDAG_length`, `doublingDAG_getElem_zero`, `doublingDAG_getElem_succ`, `doublingDAG_topological`, `doublingDAG_unfoldAt_eq`, and `doublingDAG_unfoldedNodes_eq` proving simultaneously:
  - `unfoldedNodes (doublingDAG n) = 2 ^ (n + 1) - 1`,
  - `unfoldedCost (doublingDAG n) = 2 ^ (n + 1) - 1`,
  - `dagTotalCost (doublingDAG n) = n + 1`.
- **Exact Top-Down Path-Multiplicity Accounting**: `pathMult`, `directRefs`, `refCount`, `reuseNodesAbove`, `totalReuseNodes`.
  - `pathMult_eq_zero_of_lt`, `pathMult_self`.
  - `unfoldAt_cost_eq_sum_pathMult`: exact conservation `treeCost (unfoldAt D r) = ∑_{j < D.length} pathMult D r j * stepCost D[j]`.
  - `unfoldAt_nodes_eq_sum_pathMult`: exact conservation `treeNodes (unfoldAt D r) = ∑_{j < D.length} pathMult D r j`.
  - `pathMult_eq_sum_parents`: exact reverse-direction flow equation `pathMult D root u = ∑_{i < D.length} pathMult D root i * directRefs D i u` for all `u < root < D.length`.
- **Bounded-Reuse & Zero-Blowup Theorems**:
  - `pathMult_le_pow2_reuse`: under fanout `refCount D v ≤ 2`, every node satisfies `pathMult D root u ≤ 2 ^ totalReuseNodes D`.
  - `dag_bounded_reuse_bound`: if `totalReuseNodes D ≤ C` and `∀ v, refCount D v ≤ 2`, then `unfoldedNodes D ≤ D.length * 2 ^ C + (if D.length = 0 then 1 else 0)` and `unfoldedCost D ≤ dagTotalCost D * 2 ^ C`.
  - `dag_single_use_no_blowup`: if `∀ v, refCount D v ≤ 1` (`C = 0`), then `unfoldedNodes D ≤ D.length + (if D.length = 0 then 1 else 0)` and `unfoldedCost D ≤ dagTotalCost D`.
  - `dag_linear_chain_no_blowup`: on `linearChainDAG cs` (nonempty), exact equality `unfoldedCost = cs.sum` and `unfoldedNodes = cs.length`.

### Section 3: Cut-Chain Composition & Balanced Binary Cut Trees (`Theorem 1.5` / `1.6`) — 12 theorems
- `sumCosts`, `sumNodes`, `maxDepth`, `chainCuts`, `log2Ceil`, `balancedCuts`.
- `sumCosts_append`, `sumNodes_append`, `maxDepth_append`.
- `chainCuts_cost_linear`, `chainCuts_nodes_linear`: exact linear cost `sumCosts ts + cutCost * (ts.length - 1)` and node count `sumNodes ts + (ts.length - 1)`.
- `log2Ceil_zero`, `log2Ceil_one`, `log2Ceil_ge_two`, `log2Ceil_mono`.
- `balancedCuts_cost_linear`, `balancedCuts_cost_eq_chainCuts`: exact cost identity `treeCost (balancedCuts cutCost ts) = treeCost (chainCuts cutCost ts)` (zero duplication).
- `balancedCuts_depth_logarithmic`: exact logarithmic depth bound `treeDepth (balancedCuts cutCost ts) ≤ maxDepth ts + log2Ceil ts.length`.

### Section 4: Unary-Width vs. Structural-AST Cost Scaling (`F-COST-01` `binderDed`) — 3 theorems
- `StepMeta`, `UnaryStepBound`, `unaryProofLen`.
- `unary_cost_bounded_by_var_and_ast`: `steps.length ≤ N`, `astSize ≤ A`, `maxVarId ≤ V` implies `unaryProofLen steps ≤ N * ((V + 2) * A)`.
- `alpha_renormalization_caps_unary_cost`: alpha-renormalization capping variable IDs at `V_cap` caps total unary proof length at `steps.length * ((V_cap + 2) * A)` independently of original binder IDs.
- `unbounded_binder_breaks_ast_only_bound`: constructive counterexample proving `∀ B : Nat, ∃ steps, steps.length = 2 ∧ (∀ m ∈ steps, m.astSize = 3 ∧ UnaryStepBound m) ∧ B < unaryProofLen steps`, proving formally that structural AST bounds alone cannot bound unary-encoded variable length without binder/alpha-renormalization.

---

## 3. Verbatim `#print axioms` Audit (All 50 Theorems)

```text
'ProtocolC.SequentProofTreeCombinatorics.sumFin_zero' does not depend on any axioms
'ProtocolC.SequentProofTreeCombinatorics.sumFin_succ' does not depend on any axioms
'ProtocolC.SequentProofTreeCombinatorics.sumFin_congr' does not depend on any axioms
'ProtocolC.SequentProofTreeCombinatorics.sumFin_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.sumFin_const' depends on axioms: [propext]
'ProtocolC.SequentProofTreeCombinatorics.sumFin_mul_left' depends on axioms: [propext]
'ProtocolC.SequentProofTreeCombinatorics.sumFin_mul_right' depends on axioms: [propext]
'ProtocolC.SequentProofTreeCombinatorics.sumFin_le_sumFin' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.sumFin_ite_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.treeNodes_pos' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.treeLeaves_pos' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.treeLeaves_le_treeNodes' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.treeDepth_lt_treeNodes' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.treeNodes_add_one_le_pow2_depth' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.treeNodes_le_pow2_depth' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.treeLeaves_le_pow2_depth' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.completeBinTree_depth' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.completeBinTree_nodes' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.dag_unfoldAt_nodes_add_one_le_pow2' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.dag_unfoldedNodes_le_pow2_len' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.doublingDAG_length' depends on axioms: [propext]
'ProtocolC.SequentProofTreeCombinatorics.doublingDAG_getElem_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.doublingDAG_getElem_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.doublingDAG_topological' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.doublingDAG_unfoldAt_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.doublingDAG_unfoldedNodes_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.pathMult_eq_zero_of_lt' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.pathMult_self' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.unfoldAt_cost_eq_sum_pathMult' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.unfoldAt_nodes_eq_sum_pathMult' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.pathMult_eq_sum_parents' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.pathMult_le_pow2_reuse' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.dag_bounded_reuse_bound' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.dag_single_use_no_blowup' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.dag_linear_chain_no_blowup' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.sumCosts_append' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.sumNodes_append' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.maxDepth_append' depends on axioms: [propext]
'ProtocolC.SequentProofTreeCombinatorics.chainCuts_cost_linear' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.chainCuts_nodes_linear' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.log2Ceil_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.log2Ceil_one' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.log2Ceil_ge_two' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.log2Ceil_mono' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.balancedCuts_cost_linear' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.balancedCuts_cost_eq_chainCuts' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.balancedCuts_depth_logarithmic' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.unary_cost_bounded_by_var_and_ast' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.alpha_renormalization_caps_unary_cost' depends on axioms: [propext, Quot.sound]
'ProtocolC.SequentProofTreeCombinatorics.unbounded_binder_breaks_ast_only_bound' depends on axioms: [propext, Quot.sound]
```
