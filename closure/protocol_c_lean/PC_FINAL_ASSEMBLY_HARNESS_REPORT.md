# Protocol C Final Assembly Harness Report (`CP-FINAL-ASSEMBLY-HARNESS`)

> **Honest Gate D Scope Notice:**
> `ProtocolC/FinalAssemblyCutDAGHarness.lean` is a **pre-wired, zero-contract plug-and-play assembly harness**, **NOT** a closed proof of `exists_u_I_form`. It does **not** create or touch `ProtocolC/FinalUnconditionalTree3Theorem.lean`, and makes **zero** claim that `ClosedExistsUIWitness` has been proved. Dynamic Gate D remains strictly **`OPEN`** until closed `R1`, `R2`, and `E11-05` proofs are landed and plugged into the harness.

---

## 1. Build, Resource & Hygiene Summary

| Metric | Measured Result | Budget / Requirement | Status |
|---|---|---|---|
| Lean 4 toolchain | `leanprover/lean4:v4.30.0-rc2` | Standalone `lean -j 1 -R . -D Elab.async=false` | PASS |
| Trust boundary | Pure `Init` + `ProtocolC.*` ONLY | Zero Mathlib, zero `lake build` | PASS |
| Compile wall time | **`8.451 s`** | `< 30 s` | PASS |
| Compile peak RSS | **`401.26 MB`** | `< 700 MB` | PASS |
| Exit code | **`0`** (`0` errors, `0` warnings) | `0` | PASS |
| Forbidden tokens (`sorry`, `admit`, `native_decide`, `+native`, `unsafe`, `extern`, `implemented_by`) | **`0`** | `0` | PASS |
| Custom axioms / `axiom` declarations | **`0`** | `0` | PASS |
| UTF-8 BOMs / path leaks / `__pycache__` | **`0`** | `0` | PASS |
| `FinalUnconditionalTree3Theorem.lean` untouched | **Confirmed absent (Gate D `OPEN`)** | Must stay `OPEN` | PASS |

Exact standalone compile invocation (from `protocol_c_lean/` with `LEAN_PATH=.lake/build/lib/lean`):
```text
lean -j 1 -R . -D Elab.async=false -o .lake/build/lib/lean/ProtocolC/FinalAssemblyCutDAGHarness.olean ProtocolC/FinalAssemblyCutDAGHarness.lean
```

---

## 2. Exact Gate D Target Proposition & API Specification

Module: `ProtocolC/FinalAssemblyCutDAGHarness.lean`
Namespace: `ProtocolC.FinalAssemblyCutDAGHarness`
Imports (pure `Init` transitive closure):
- `ProtocolC.TargetCalculus`
- `ProtocolC.VerifiedReplay`
- `ProtocolC.NatDedToRWCompiler`
- `ProtocolC.ReceiptComposition`
- `ProtocolC.CheckDedNoShadowBridge`
- `ProtocolC.CertifiedShardCompilation`
- `ProtocolC.AlphaRemediatedShardCompilation`
- `ProtocolC.UnconditionalCutDAGToTree3`
- `ProtocolC.TargetFormulaAdmissibilityCert`

### 2.1 Exact Gate D Target Proposition

```lean
def ClosedExistsUIWitness : Prop :=
  ∃ p : ProtocolC.TargetCalculus.RWProof
          [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos],
    ProtocolC.TargetCalculus.checkDomain p ∧
    ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000
```

`closedExistsUIWitness_gate_d_compat` proves definitional identity (`fun h => h`) with `verify_protocol_c_release_gate.py`'s `CLOSED_ENDPOINT_KERNEL_CHECK_LEAN`.

### 2.2 Core Size & Splicing Primitives (Polymorphic in `target : Form`)

| Declaration | Signature / Role | Key Property |
|---|---|---|
| `nnfLen_le_rwLen_singleton` | `p : RWProof [φ] → nnfLen φ ≤ rwLen p` | Automatically bounds intermediate formula sizes (`G_raw`, `B6_law`, `target`) from singleton `rwLen` — **zero extra width hypotheses needed** on callers |
| `quad_overhead_le_tower_add_two` | `3 ≤ k → M ≤ tower k → 65536 * (M + 4)^2 ≤ tower (k + 2)` | Uniform quadratic-overhead tower absorption (`k = 990 → 992 < 1000`; `k = 995 → 997 < 1000`) |
| `rwUnpackOr` | `RWProof [.or a b] → RWProof [a, b]` | Single `Cut` against `And (rwIdentity a) (rwIdentity b)`, preserves `checkDomain`, quadratic `rwLen` bound |
| `rwContractOr` | `RWProof [.or φ φ] → RWProof [φ]` | Classical Clavius / reductio contraction (`¬φ → φ` ⊢ `φ`) |
| `rwContractDup` | `RWProof [φ, φ] → RWProof [φ]` | Zero-overhead `.wk` sequent contraction (`rwLen` unchanged) |
| `rwRefuteBot` | `RWProof [nnf (.imp (.neg target) bot) .pos] → RWProof [nnf bot .neg] → RWProof [nnf target .pos]` | Single-`Cut` refutation discharge |
| `spliceThreeTrackRWProofs` | `R1 : G_raw → target`, `R2 : ¬target → B6_law`, `E11 : B6_law → G_raw` → `RWProof [nnf target .pos]` | 3 disjunction unpackings + 2 top-level `Cut`s (`B6_law`, `G_raw`); `checkDomain` preserved automatically; `rwLen ≤ 65536 * (M + 4)^2 ≤ tower (k + 2)` |
| `spliceThreeTrackContradictionRWProofs` | `R2 : ¬target → B6_law`, `E11 : B6_law → G_raw`, `R1 : G_raw → bot`, `pNotBot : ¬bot` → `RWProof [nnf target .pos]` | Equivalent contradiction-endpoint 3-track splice (3 `Cut`s) |

### 2.3 The Four Plug-In Assembly Combinators (`⊆ {propext, Classical.choice, Quot.sound}`)

1. **Combinator 1 — Three-Track `RWProof` Splice:**
   - `assemble_from_three_track_rwProofs`:
     Takes closed `checkDomain`-passing `RWProof`s of:
     - `pR1  : RWProof [nnf (.imp G_raw exists_u_I_form) .pos]` (`rwLen ≤ tower 990`),
     - `pR2  : RWProof [nnf (.imp (.neg exists_u_I_form) B6_law) .pos]` (`rwLen ≤ tower 990`),
     - `pE11 : RWProof [nnf (.imp B6_law G_raw) .pos]` (`rwLen ≤ tower 990`),
     and produces `ClosedExistsUIWitness` with proved `rwLen ≤ tower 992 < tower 1000`.
   - Companion `assemble_from_three_track_contradiction_rwProofs`:
     Same for the `G_raw → bot` + `¬bot` refutation shape (`rwLen ≤ tower 990` each → `rwLen ≤ tower 992 < tower 1000`).

2. **Combinator 2 — Verified `CutDAG` Assembly:**
   - `assemble_from_verified_cutDAG`:
     Takes any acyclic `dag : VerifiedReplay.CutDAG`, `target : VerifiedReplay.Formula`, `totalCap : Nat` with `analyzeCutDAG dag = some (target, totalCap)`, `vrFormToTC target = exists_u_I_form`, and `totalCap ≤ FriedmanBridge.tower 1000` → `ClosedExistsUIWitness`.
   - Companion `assemble_from_checkDed_noShadow`:
     Single-`DedDAG` bridge via `CheckDedNoShadowBridge.compileCheckDed_certified_of_noShadow` for `checkDed dag = some target`, `dagArithInd dag = true`, `checkLinesNoShadow dag = true`.

3. **Combinator 3 — α-Remediated Shadowed `CutDAG` Assembly:**
   - `assemble_from_alpha_remediated_cutDAG`:
     Takes any shadowed `dag : VerifiedReplay.CutDAG` such that `analyzeCutDAG (remediateCutDAG dag) = some (remTarget, totalCap)` with exact target recovery `vrFormToTC remTarget = exists_u_I_form` (guaranteed when only intermediate nodes are shadowed, since `exists_u_I_form` is kernel-certified shadowing-free by `TargetFormulaAdmissibilityCert.exists_u_I_pos_noShadowing`) and `totalCap ≤ tower 1000` → `ClosedExistsUIWitness`.
   - Companion `assemble_from_alpha_remediated_cutDAG_alphaBridge`:
     Handles the general case where even the root target's binders were α-renamed (`AlphaEquiv (nnf (vrFormToTC remTarget) .pos) (nnf exists_u_I_form .pos)`), applying ONE `Cut` via `AlphaRemediatedShardCompilation.rwProof_cut_bridge_single` + `AlphaNormProofLifting.rwProof_of_alphaEquiv` back to exact literal `[nnf exists_u_I_form .pos]`.

4. **Combinator 4 — Negation-Refutation / DNE / Contraction Assembly:**
   - `assemble_from_negation_refutation_rwProof`:
     Takes `p : RWProof [nnf (.neg exists_u_I_form) .neg]` (`checkDomain p`, `rwLen p ≤ tower 995`) → `ClosedExistsUIWitness` (zero overhead, strictly `< tower 1000`).
   - `assemble_from_reductio_imp_rwProof`:
     Takes `p : RWProof [nnf (.imp (.neg exists_u_I_form) exists_u_I_form) .pos]` (classical Clavius / reductio `¬Φ → Φ`, i.e., `[.or Φ Φ]`, `rwLen p ≤ tower 995`) → `ClosedExistsUIWitness` via `rwContractOr` (`rwLen ≤ tower 997 < tower 1000`).
   - `assemble_from_double_pos_rwProof`:
     Takes `p : RWProof [nnf exists_u_I_form .pos, nnf exists_u_I_form .pos]` (`rwLen p ≤ tower 995`) → `ClosedExistsUIWitness` via zero-overhead `rwContractDup`.
   - `assemble_from_falsum_refutation_rwProof`:
     Takes `p : RWProof [nnf (.imp (.neg exists_u_I_form) (.neg (.eq .zero .zero))) .pos]` (`rwLen p ≤ tower 995`) → `ClosedExistsUIWitness` via one `Cut` against `RWProof.reflex [] .zero` (`rwLen ≤ tower 997 < tower 1000`).
   - *Soundness note:* A sequent `[nnf exists_u_I_form .pos, nnf exists_u_I_form .neg]` is Excluded Middle (`Φ ∨ ¬Φ`), which is tautologically provable for every formula via `rwIdentity` and cannot soundly imply `[nnf exists_u_I_form .pos]`; the four sound negation-refutation / contraction forms above cover every valid classical elimination route.

### 2.4 Conditional Master Wiring to `UnconditionalCutDAGToTree3`

`ClosedExistsUIWitness` is kept explicitly as an input hypothesis (never asserted or assumed):
- `closedExistsUIWitness_to_non5Colorable_graph_valid_tree3_seq (hW : ClosedExistsUIWitness)`: Kruskal-free `HasValidTreeSeq 3 (u + 1) ∧ HasValidTreeSeq 3 (2^(2^u) + 1)` + decoded non-5-colorable graph (`6 ≤ |V(G)|`, all metrics `< u`) + pinned 360-block SHA-256 digests (`628023bb...`, `3d7ade98...`). Axioms: `{propext, Classical.choice, Quot.sound, friedman_2001_n3_lower_bound}`.
- `closedExistsUIWitness_to_non5Colorable_graph_lt_TREE3 (hW : ClosedExistsUIWitness)`: Full `< TREE3` decoded non-5-colorable graph (all 5 metrics AND `2^(2^u)` strictly `< TREE3`) + pinned SHA-256 digests. Axioms: `{propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960, friedman_2001_n3_lower_bound}`.
- `three_track_rwProofs_to_non5Colorable_graph_lt_TREE3`: One-shot composition of `assemble_from_three_track_rwProofs` + `closedExistsUIWitness_to_non5Colorable_graph_lt_TREE3`.

---

## 3. Ten-Line Drop-In Template for `ProtocolC/FinalUnconditionalTree3Theorem.lean`

The instant closed `R1`, `R2`, and `E11-05` proofs land (either as 3 `RWProof`s or as a single `CutDAG`), dropping this 10-line module into `ProtocolC/FinalUnconditionalTree3Theorem.lean` satisfies Gate D's live `CLOSED_ENDPOINT_KERNEL_CHECK_LEAN` check immediately:

```lean
import ProtocolC.FinalAssemblyCutDAGHarness
-- import ProtocolC.<ClosedR1Track>
-- import ProtocolC.<ClosedR2Track>
-- import ProtocolC.<ClosedE11Track>

namespace ProtocolC.FinalUnconditionalTree3Theorem

theorem closed_exists_u_I_rwProof :
    ProtocolC.FinalAssemblyCutDAGHarness.ClosedExistsUIWitness :=
  ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_three_track_rwProofs
    pR1 hDomR1 hLenR1 pR2 hDomR2 hLenR2 pE11 hDomE11 hLenE11

theorem hadwiger_nelson_non5Colorable_graph_lt_TREE3 :=
  ProtocolC.FinalAssemblyCutDAGHarness.closedExistsUIWitness_to_non5Colorable_graph_lt_TREE3
    closed_exists_u_I_rwProof

end ProtocolC.FinalUnconditionalTree3Theorem
```

*(Alternative 4-line `CutDAG` / α-remediated `CutDAG` drop-in: replace the body of `closed_exists_u_I_rwProof` with `assemble_from_verified_cutDAG finalCutDAG finalTarget finalCap hAnalyzed hTarget hCap` or `assemble_from_alpha_remediated_cutDAG finalCutDAG remTarget finalCap hRemAnalyzed hTarget hCap`. To additionally export the Mathlib `6 ≤ χ(ℝ²) ≤ 7` statement, import `ProtocolC.UnconditionalMathlibEndToEnd` and apply `unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3` to `closed_exists_u_I_rwProof`.)*

---

## 4. Live Concrete End-to-End Smoke Test Results

Section 5 of `ProtocolC/FinalAssemblyCutDAGHarness.lean` constructs a concrete synthetic 3-track proof-by-contradiction fixture (`smokeTargetV := (0 + 0 = 0)`, `smokeB6V := (1 + 0 = 1)`, `smokeGRawV := (0 + 0 = 0) ∧ (1 + 0 = 1)`), verifies all three `DedDAG` tracks (`smokeR2_ded`, `smokeE11_ded`, `smokeR1_ded`) via **both** `analyzeDed` (`by rfl`) and `CheckDedNoShadowBridge.checkLinesNoShadow` (`by rfl`), and executes all four assembly paths live inside Lean 4's kernel:

| Smoke Test Path | Kernel Status | Live `#eval rwLen` | Proved Upper Bound |
|---|---|---|---|
| `smoke_spliced_rwProof` (`spliceThreeTrackRWProofs` on compiled `R1`, `R2`, `E11`) | `checkDomain` proved; `< tower 5` proved | **`3,239`** | `< tower 5` (`decide` = `true`) |
| `smoke_cutDAG_compiled_rw` (4-node 3-track `CutDAG` → `analyzeCutDAG` → `compileCutDAG`) | `analyzeCutDAG = some (_, 98495923221408)` by `rfl`; `checkDomain` proved | **`9,970`** | `≤ 98,495,923,221,408 < 2^47 < tower 5` |
| `smoke_remediated_cutDAG_compiled_rw` (nested-`v906` shadowed `CutDAG` → raw `none` by `rfl` → `remediateCutDAG` → `compileCutDAG`) | `analyzeCutDAG (remediateCutDAG _) = some (_, 219968839804253088)` by `rfl`; `checkDomain` proved | **`15,259`** | `≤ 219,968,839,804,253,088 < 2^58 < tower 5` |
| `smoke_contracted_rwProof` (`rwContractOr` on `¬smokeTargetV → smokeTargetV`) | `checkDomain` proved; `< tower 5` proved | **`809`** | `< 2^45 < tower 5` |

Verbatim live `#eval` output emitted during standalone compilation:
```text
(3239, 9970, 15259, 809, true)
```

---

## 5. Verbatim `#print axioms` Output

```text
'ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_three_track_rwProofs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_three_track_contradiction_rwProofs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_verified_cutDAG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_checkDed_noShadow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_alpha_remediated_cutDAG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_alpha_remediated_cutDAG_alphaBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_negation_refutation_rwProof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_reductio_imp_rwProof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_double_pos_rwProof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_falsum_refutation_rwProof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FinalAssemblyCutDAGHarness.closedExistsUIWitness_to_non5Colorable_graph_valid_tree3_seq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound]
'ProtocolC.FinalAssemblyCutDAGHarness.closedExistsUIWitness_to_non5Colorable_graph_lt_TREE3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960,
 ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound]
'ProtocolC.FinalAssemblyCutDAGHarness.three_track_rwProofs_to_non5Colorable_graph_lt_TREE3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960,
 ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound]
'ProtocolC.FinalAssemblyCutDAGHarness.smoke_spliced_rwProof_checkDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FinalAssemblyCutDAGHarness.smoke_spliced_rwProof_lt_tower_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FinalAssemblyCutDAGHarness.smoke_contracted_rwProof_checkDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FinalAssemblyCutDAGHarness.smoke_contracted_rwProof_lt_tower_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
