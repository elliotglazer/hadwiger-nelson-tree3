# Protocol C Convergence Report (`PC-A2-DISCHARGE`): 100% Kernel Discharge of `A2BoundedRankDescentContract` at Rank 28

## Executive Summary

**`ProtocolC/A2Discharged.lean`** (`5,705` lines; `143` public theorems + `52` private theorems = `195` kernel-checked theorems; `27` public defs/abbrevs + `7` private defs) **100% kernel-discharges `ProtocolC.ThreeLetterCombBridge.A2BoundedRankDescentContract`** for `ProtocolC.PureIntegration.targetCalculusRWSystem` at rank **`28`** (and by monotonicity at rank **`7197`**) in **pure Lean 4 (`v4.30.0-rc2`, `Init` + existing pure-`Init` `ProtocolC.*` modules ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms)**.

This eliminates the **LAST open contract** in the entire `RWProof → TREE(3)` formalization:

1. **`ProtocolC.A2Discharged.a2BoundedRankDescentContract_discharged`**
   Proves `A2BoundedRankDescentContract targetCalculusRWSystem 28` using **ONLY** standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` (**ZERO published axioms**!).
2. **`ProtocolC.A2Discharged.a2BoundedRankDescentContract_7197_discharged`**
   Proves `A2BoundedRankDescentContract targetCalculusRWSystem 7197` using **ONLY** `{propext, Classical.choice, Quot.sound}`.
3. **`ProtocolC.A2Discharged.unconditional_rwProof_to_valid_tree3_seq`**
   Given ANY closed `checkDomain` `TargetCalculus.RWProof` of `exists_u_I_form` with `rwLen p ≤ tower 1000`, unconditionally produces `∃ u, HasValidTreeSeq 3 (u + 1) ∧ I_sat_arith u`. Axioms: **ONLY** `{propext, Classical.choice, Quot.sound, friedman_2001_n3_lower_bound}` (**ZERO Kruskal, ZERO contracts**).
4. **`ProtocolC.A2Discharged.unconditional_rwProof_to_I_sat_lt_TREE3`**
   Given ANY closed `checkDomain` `TargetCalculus.RWProof` of `exists_u_I_form` with `rwLen p ≤ tower 1000`, unconditionally proves `∃ u < TREE3, I_sat_arith u`. Axioms: **ONLY** `{propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960, friedman_2001_n3_lower_bound}` (**ZERO contracts**).

---

## Proof Architecture (`ProtocolC/A2Discharged.lean`)

### Section 1: Exact Order-Isomorphic Reflection `NFOrd → A2LifetimeRank28.Ord` & Gallier `N` Bounds
- Defines `toR28Raw : RawOrd → A2LifetimeRank28.Ord` and `toR28 : NFOrd → A2LifetimeRank28.Ord`, mapping `.omegaPow α` to `.cons .zero (toR28Raw α)` and `.phi1 α` to `.cons ordOne (toR28Raw α)`.
- Proves exact structural normal-form preservation (`toR28_isNormal`) and strict order isomorphism (`toR28_ordLt : ordLt a b → A2LifetimeRank28.ordLt (toR28 a) (toR28 b)`), both using only `[propext, Quot.sound]`.
- Proves exact Gallier rank-28 `gallierN` bounds for every `A2ControlledDescent` ordinal constructor (`nsum`, `mkOmegaPow`, `mkPhi1`, `O_nat`, `O_omegaPowTimes`, `predEps`, `natMul`), culminating in `gallierN_toR28_h1_ord_le` and `gallierN_toR28_h2_ord_le` matching `A2LifetimeRank28.D_cubic` and `P_env`.
- Proves shifted ordinal monotonicity and normal-form preservation for `ω + toR28 α` and the finite witness tail `ordNat k` (`r28_ordAdd_omega_strict_mono`, `r28_ordNat_lt_ordAdd_omega`, `r28_ordNat_lt`).

### Section 2: Unshared Formula Charge `chCForm`, Structural `BoundedGapC` & Bounded False-Premise Extraction
- Defines unshared numeric/formula charges `chTerm`, `chCForm`, `chIdx`, and rank-bounding formula size `rkSizeC`.
- Defines the syntactic bounded-universal / quantifier-free gap predicate `BoundedGapC : CForm → Prop`, closed under `compC` (`boundedGap_compC`) and `substNumC` (`boundedGap_substNumC`), and proves **`boundedGap_exists_u_I`** and **`chCForm_exists_u_I_le`** (exact concrete charge bound `chCForm (nnfToCForm (nnf exists_u_I_form .pos)) ≤ z_init L`, checked with only `[propext, Quot.sound]`).
- Proves **`exists_bounded_false_premise`**: for ANY false `isConj2` formula `A` satisfying `BoundedGapC A`, there exists a well-typed false premise index `ξ` with `¬ holds (compC A ξ)` and explicit exponential charge bound `chIdx ξ ≤ 2 ^ chCForm A` (handling bounded universal quantifiers `∀ x < t, φ(x)` without ever stepping outside `G_env`).

### Section 3: Charged `ClosedH0` Compilation & Stage-1/Stage-2 Envelope Propagation
- Defines `ClosedH0Charged` on `ClosedH0` derivations (tracking `2 ≤ s`, `gallierN (toR28 α) ≤ D_cubic s`, cut-formula `rkSizeC ≤ P_env s`, and disjunctive witness `chIdx ζ ≤ P_env s`), with modular charged constructors (`ch_ax`, `ch_id`, `ch_rep`, `ch_conj`, `ch_disj`, `ch_cut`).
- Proves charged compilation of every `TargetCalculus.RWProof` rule — including `IA` (`charged_iaChain`, `charged_ia`), `CA` (`charged_ca`), natural-order bar induction `BI` (`charged_bi`), `Cut`, equality/PA axioms, and all propositional/first-order/second-order logical rules — into **`chargedRWToClosedH0`**, with one-step soundness **`closedH0Node_step_charged`**.
- Defines `H1Charged`, `H2Charged`, `h1Nodes`, and `h2Nodes`, and proves:
  - **`h2_shifted_vertex_le_P_env`**: `(ordToTree (ordAdd ordOmega (toR28 (h2_ord concreteH0System t)))).size ≤ P_env c` whenever `H2Charged t c` and `h2Nodes t ≤ c`.
  - **`h1_step_charged`** and **`h2_step_charged`**: exact single-step `iter P_env` propagation of witness charges, cut `rkSizeC`, `H2Charged`, and `h2Nodes` through Buchholz `f/cut/i/r/e` reductions.
  - **`h2_step_G_env`**: absorbs `iter P_env (3 * h2Nodes t)` into `G_env`.

### Section 4: Pointwise `I_sat_arith` Bridge, Well-Founded Bounded Descent & Crown Jewel Theorems
- **Pointwise Semantic Equivalence (`PointwiseISatBridge`):** Proves `holdsLt_exists_u_I_body_iff` and **`holds_substNumC_exists_u_I_iff (u : Nat) : holds (substNumC 0 u (nnfToCForm exists_u_I_body_nnf)) ↔ TargetCalculus.I_sat_arith u`** for the EXACT witness `u` (using only public definitions and lemmas from `TargetIFormula`), ensuring the extracted witness satisfies BOTH `I_sat_arith u` and `u < seq.len`.
- **Single-Step & Well-Founded Descent:** Proves **`h2_bounded_descent_step`** (preserving `H2.WF`, `h2_ar_bound = 0`, `FalseSideInv`, `H2Charged`, `h2Nodes`, `BoundedGapC`, and `chCForm` across every `A_step` transition) and **`extract_bounded_descent_trace`** (by well-founded induction on `wellFounded_ordLt` below $\varphi_2(0)$), returning a finite strictly-descending trace `ts 0, ..., ts (M - 1)` and true witness `u ≤ G_env (iter A_step (M - 1) z0)`.
- **Rank-28 Shifted Sequence + Witness Tail (`rwProof_to_rank28_badTreeSeq`):** Builds the length-`M + u + 1` ordinal sequence
  $$\alpha(i) = \begin{cases} \omega + \mathrm{toR28}(\mathrm{h2\_ord}(ts(i))) & i < M \\ \mathrm{ordNat}(u - (i - M)) & M \le i \le M + u \end{cases}$$
  verifies `IsNormal`, strict `ordLt` descent, and `(ordToTree (α i)).size ≤ f_pure z0 i`, and packages it via `A2LifetimeRank28.descent_to_PRBoundedBadTreeSeq_rank28` into `PRBoundedBadTreeSeq 28 (z_init (rwLen p))` with `u < M + u + 1 = seq.len`.
- **Crown Jewel Discharges:**
  - `a2BoundedRankDescentContract_discharged` (rank `28`, ZERO published axioms)
  - `a2BoundedRankDescentContract_7197_discharged` (rank `7197`, ZERO published axioms)
  - `unconditional_rwProof_to_valid_tree3_seq` (Kruskal-free, `friedman_2001_n3_lower_bound` only)
  - `unconditional_rwProof_to_I_sat_lt_TREE3` (zero-contract `RWProof → ∃ u < TREE3, I_sat_arith u`)

---

## Build, Performance & Kernel Verification

### Direct Pure-`Init` Compilation (`Lean v4.30.0-rc2`, ZERO Mathlib)
- **Command (from `protocol_c_lean`):**
  ```
  lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/A2Discharged.olean ProtocolC/A2Discharged.lean
  ```
  *(Note: `A2Discharged.lean` imports precompiled `.olean` modules `ProtocolC.TargetCalculus`, `ProtocolC.TargetIFormula`, `ProtocolC.A2ControlledDescent`, `ProtocolC.RWToClosedH0`, `ProtocolC.A2LifetimeRank28`, `ProtocolC.ThreeLetterCombBridge`, and `ProtocolC.PureIntegration`. Ensure `A2ControlledDescent.olean` and `RWToClosedH0.olean` are built into `.lake/build/lib/lean/ProtocolC/` or reachable on `LEAN_PATH`.)*
- **Exit Code:** `0`
- **Stdout / Stderr:** Empty (`0` errors, `0` warnings)
- **Wall Time:** `45.32s`
- **Peak Working Set RAM:** `996.7 MB` *(reduced from `4,118.6 MB` / `95.57s` by making `iter_mono_steps_gen`, `iter_succ_right_gen`, `iter_two_eq`, and `iter_three_eq` polymorphic in `f : Nat → Nat` so the kernel never unfolds `G_env` or `A_step` during `isDefEq`)*
- **Output `.olean` Size:** `19.51 MB`
- **Standalone Axiom-Audit Import Time / RAM:** `1.14s` / `267.5 MB`

### Verbatim `#print axioms` Audit (`EXIT=0`)
```text
'ProtocolC.A2Discharged.toR28_ordLt' depends on axioms: [propext, Quot.sound]
'ProtocolC.A2Discharged.toR28_isNormal' depends on axioms: [propext, Quot.sound]
'ProtocolC.A2Discharged.exists_bounded_false_premise' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.A2Discharged.boundedGap_exists_u_I' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.A2Discharged.chCForm_exists_u_I_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.A2Discharged.closedH0Node_step_charged' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.A2Discharged.chargedRWToClosedH0' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.A2Discharged.h2_shifted_vertex_le_P_env' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.A2Discharged.h1_step_charged' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.A2Discharged.h2_step_charged' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.A2Discharged.h2_step_G_env' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.A2Discharged.holds_substNumC_exists_u_I_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.A2Discharged.h2_bounded_descent_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.A2Discharged.extract_bounded_descent_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.A2Discharged.rwProof_to_rank28_badTreeSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.A2Discharged.a2BoundedRankDescentContract_discharged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.A2Discharged.a2BoundedRankDescentContract_7197_discharged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.A2Discharged.unconditional_rwProof_to_valid_tree3_seq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound]
'ProtocolC.A2Discharged.unconditional_rwProof_to_I_sat_lt_TREE3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960,
 ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound]
```

### Static Hygiene Audit (`ProtocolC/A2Discharged.lean`)
| Check | Non-Comment Code Matches | Status |
|---|---|---|
| `sorry` | `0` | PASS |
| `admit` | `0` | PASS |
| `native_decide` | `0` | PASS |
| `axiom` declarations | `0` | PASS |
| `Mathlib` imports/refs | `0` | PASS |
| Local/hardcoded paths | `0` (raw & code) | PASS |

### Declaration Summary
- **Total Lines:** `5,705`
- **Public Theorems:** `143`
- **Private Theorems:** `52`
- **Total Kernel-Verified Theorems:** `195`
- **Public Defs / Abbrevs:** `27`
- **Private Defs:** `7`
