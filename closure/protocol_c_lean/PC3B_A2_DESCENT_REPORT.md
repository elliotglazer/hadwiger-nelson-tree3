# Protocol C Agent 3b (`PC-3b`) Verification Report: Section 2 (`A2`) Controlled Buchholz Descent & Witness Extraction

**Status:** COMPLETE â€” **0 `sorry`**, **0 `native_decide`**, **0 custom axioms**, **0 Mathlib dependencies**, **0 hardcoded paths**.

---

## 1. Deliverables & Toolchain

- **Primary Lean 4 module:** `ProtocolC/A2ControlledDescent.lean` (4,052 lines, `namespace ProtocolC.A2ControlledDescent`)
- **Compiler:** Lean `v4.30.0-rc2` (`Init` ONLY â€” zero Mathlib, zero `Std` external packages)
- **Build verification:**
  - Direct typecheck (`lean.exe ProtocolC/A2ControlledDescent.lean`): `EXIT=0`, **11.41 s**, zero errors, zero warnings.
  - Single-threaded `.olean` build (`lean.exe -R . -j 1 -o A2ControlledDescent.olean ProtocolC/A2ControlledDescent.lean`): `EXIT=0`, **24.55 s**, **458 MB** peak private RAM (`< 512 MB`), zero errors, zero warnings.
  - Full `#print axioms` audit across **129/129** public theorems & key definitions: `EXIT=0`, **12.97 s**, **0 forbidden axioms**.

---

## 2. Formally Proved Results (Section-by-Section Coverage of Manuscript Section 2 / `A2`)

### Section 1: Concrete Veblen Ordinals Below $\varphi_2(0) < \Gamma_0$ & Pure-Lean-4 Well-Foundedness
- **Notation & Decidable Order:**
  - `PTerm` (`omegaPow`, `phi1`), `RawOrd`, and canonical descending normal-form subtype `NFOrd` (enforcing strictly valid descending principal terms and forbidding redundant `Ï‰^{Ï†â‚(Î²)}` wrappers).
  - Structural decidable comparison (`cmpTerm`, `cmpOrd`, `ordLt`) with proved irreflexivity (`ordLt_irrefl`), transitivity (`ordLt_trans`), and trichotomy (`ordLt_trichotomy`).
- **Constructive Pure-Lean-4 Well-Foundedness (ZERO `Classical.choice`!):**
  - `wellFounded_ordLt : WellFounded ordLt` proved directly via Gentzenâ€“SchÃ¼tte accessibility (`acc_cons_nf`, `acc_allLe_of_acc_term`, `acc_omegaPow`, `acc_phi1`, `wellFounded_all`).
  - `#print axioms ProtocolC.A2ControlledDescent.wellFounded_ordLt` $\implies$ `[propext, Quot.sound]` (zero `Classical.choice`, zero `sorryAx`).
- **Lemma 2.3 (Complete Ordinal Arithmetic Library):**
  - Natural sum `#` (`nsum`): `nsum_comm`, `nsum_lt_right`, `nsum_lt_left`, `lt_nsum_of_pos`, `lt_nsum_one`.
  - Exponentiation & Veblen $\varphi_1$: `omegaPow_lt`, `phi1_lt`, `two_principals_lt`, `omegaPow_lt_phi1`, `finite_exponent_wrappers` ($\forall a < c, b < c, n : \mathbb{N},\; (\lambda x.\,\omega^x)^n(\max(\varepsilon_a,\varepsilon_b) \# 1) < \varepsilon_c$).
  - Finite coefficients & $\varepsilon_0$ bounds: `omegaPowTimes_lt_coeff`, `omegaPowTimes_lt_exp`, `nat_lt_omega`, `omegaPowTimes_nat_lt_eps0`, `iterOmegaPow_lt_eps0`.

### Section 2: `CForm` Language, Arithmetic Predicators, Ranks & Lemma 2.2
- **Syntax:** `CTerm`, `evalTerm`, `substTerm`, mutually inductive `SetRef` (`var`, `pred`) and `CForm` (`eq`, `neq`, `mem`, `nmem`, `conj`, `disj`, `allNum`, `exNum`, `allSet`, `exSet`) with explicit structural `DecidableEq`, De Morgan negation `negC`, substitutions `substNumC`/`substSetC`, high rank `highRank`, arithmetic rank `arRank`, `noFreeSetVar`, literal classifiers `isTrueLit`/`isFalseLit`, conjunctive/disjunctive classifiers `isConj1`/`isDisj1`/`isConj2`/`isDisj2`, `isW0For`, index type `Idx`, decidable well-typedness `WellTypedIdx` (`instDecidableWellTypedIdx`), and component operator `compC`.
- **Lemma 2.2 (All Parts Proved):**
  - `negC_involutive`
  - `dual_part`: `WellTypedIdx A Î¾ â†’ negC (compC A Î¾) = compC (negC A) Î¾`
  - `high_part`: `0 < highRank A â†’ WellTypedIdx A Î¾ â†’ highRank (compC A Î¾) < highRank A`
  - `ar_part`: `highRank A = 0 â†’ WellTypedIdx A Î¾ â†’ arRank (compC A Î¾) < arRank A`
  - `compC_preserves_ar_closed`: `highRank A = 0 â†’ noFreeSetVar A = true â†’ WellTypedIdx A Î¾ â†’ highRank (compC A Î¾) = 0 âˆ§ noFreeSetVar (compC A Î¾) = true`

### Section 3: Well-Founded Arithmetic Tarski Semantics
- `holds : CForm â†’ Prop` defined by well-founded recursion on `arRank`, together with:
  - `holds_of_isTrueLit`
  - `holds_negC_iff`: `highRank A = 0 â†’ noFreeSetVar A = true â†’ (holds (negC A) â†” Â¬ holds A)`
  - `holds_conj2_false_exists`: if a closed arithmetic conjunctive formula `A` is false, there exists a well-typed `Î¾` with `Â¬ holds (compC A Î¾)`.
  - `holds_disj2_false_comp`: if a closed arithmetic disjunctive formula `A` is false, every well-typed component `compC A Î¾` is false.

### Section 4: Sequent Calculus Algebra, Local Correctness `LC` & Stage 0 (`H0`)
- Full sequent-calculus transformation lemmas: `invert_principal`, `invert_passive_cons`, `invert_passive_rep`, `reduce_principal_left`, `reduce_principal_right`, `reduce_passive_rep`, `reduce_passive_cons`, `eliminate_cut`, `eliminate_cut_flip`.
- Exact Buchholz `Rule` (`ax`, `rep`, `conj`, `disj`, `cut`), Local Correctness predicate `LC`, and `ValidH0System` interface.
- Unfolding & chain ordinal theorems matching Manuscript Section 2:
  - `gapLit_true_of_ge`
  - `bi_unfolding_ordinals` (natural-order `barNatPi11` bar-induction unfolding)
  - `id_unfolding_ordinals` (arithmetic identity expansion $2\cdot\mathrm{ar}(A)+2 \to 2\cdot\mathrm{ar}(A)+1 \to 2\cdot\mathrm{ar}(\mathrm{comp}_c(A,\xi))+2$)
  - `ia_chain_ordinals` (induction axiom chain)
  - `ca_chain_ordinals` (comprehension axiom `CA` chain)

### Section 5: Buchholz Operator Stages $H_0 \to H_1 \to H_2$ (Propositions 2.3â€“2.4 & Theorem 2.1)
- **Stage 1 (`H1`: High-Cut Drop to Arithmetic Cuts):**
  - Inductive operator language `H1` (`h0`, `i1`, `r1`, `e1`) + `wrapE1`.
  - **Proposition 2.3 (`h1_LC_and_WF`):** proves `LC` and `H1.WF` for all well-formed `H1` nodes, with every `H1` ordinal strictly `< Ï†â‚(0) = Îµâ‚€`.
- **Stage 2 (`H2`: Full Arithmetic Cut Elimination):**
  - Inductive operator language `H2` (`f`, `cut2`, `i2`, `r2`, `e2`) + `wrapE2`.
  - **Proposition 2.4 (`h2_LC_and_WF`):** proves `LC` and `H2.WF` for all well-formed `H2` nodes, preserving strict ordinal bounds below $\varphi_2(0)$.
- **Theorem 2.1 (`theorem_2_1_main_LC_and_ordinal`):**
  - For any `H0` root $h$ with high-cut bound $d$, `h2Root sys h` (`F (wrapE1 d (H1.h0 h))`) satisfies `H2.WF`, arithmetic cut-rank bound `0` (`h2_ar_bound = 0`), identical end-sequent (`h2_end`), and strict ordinal bound `ordLt (h2_ord ...) (mkPhi1 (mkPhi1 O_zero))` ($< \varphi_1(\varphi_1(0)) < \varphi_2(0)$).

### Section 6: Semantic False-Side Invariant & Finite Witness Extraction (Theorem 2.2)
- `FalseSideInv`: every non-target formula in the sequent is closed, arithmetic (`highRank = 0`, `noFreeSetVar = true`), and semantically false (`Â¬ holds F`).
- Exact single-step controlled-descent theorems:
  - `step_preserves_LC`
  - `step_decreases_ord` (strictly decreasing in `ordLt`)
  - `step_preserves_false_side`
- **Theorem 2.2 (`theorem_2_2_witness_extraction` & `theorem_2_2_from_H0_root`):**
  - By well-founded induction on `wellFounded_ordLt`, any cut-free (`b = 0`) well-formed `H2` derivation whose end-sequent consists of target $\Sigma^0_1$ formulas `âˆƒ x Ï†(x)` (or any `ValidH0System` root via `h2Root`) terminates in finitely many steps and extracts a true numerical witness `âˆƒ u : Nat, holds (substNumC x u Ï†)`.

### Section 7: Concrete Non-Vacuous `ClosedH0` / `ValidH0System` Instantiation
- Indexed concrete closed derivation tree `ClosedH0 : List CForm â†’ Nat â†’ NFOrd â†’ Type` covering `ax`, `id`/`idS` (arithmetic identity expansion), `rep`, `conj`, `disj`, and `cut` (supporting `CA`, `IA`, and natural-order `BI` derivations).
- `concreteH0System : ValidH0System` (proves `LC`, `WF`, and `< Îµâ‚€` invariants unconditionally).
- `theorem_2_2_concrete_extraction`: end-to-end witness extraction directly from any concrete `ClosedH0Node` derivation of `âˆƒ x Ï†(x)`.

---

## 3. Complete `#print axioms` Audit Summary

All **129** public `theorem` declarations and key definitions (`wellFounded_ordLt`, `concreteH0System`, `h2Root`) were checked via `#print axioms`:

| Axiom Set | Count | Notes |
| --- | ---: | --- |
| `[]` (no axioms) | 2 | Purely computational/structural |
| `[propext]` | 29 | `dual_part`, `invert_principal`, `reduce_principal_left`, `eliminate_cut`, etc. |
| `[propext, Quot.sound]` | 86 | `wellFounded_ordLt`, all Lemma 2.3 ordinal theorems, `h1_LC_and_WF`, `theorem_2_1_main_LC_and_ordinal` (zero `Classical.choice`!) |
| `[propext, Classical.choice, Quot.sound]` | 12 | `holds_negC_iff`, `h2_LC_and_WF`, `step_preserves_LC`, `step_decreases_ord`, `step_preserves_false_side`, `theorem_2_2_witness_extraction`, `theorem_2_2_from_H0_root`, `concreteH0System`, `theorem_2_2_concrete_extraction`, etc. |
| **Forbidden (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms)** | **0** | **CLEAN** |

Static hygiene scan of `ProtocolC/A2ControlledDescent.lean`:
- `sorry` in code: **0** (2 mentions only in doc comments)
- `native_decide` in code: **0** (1 mention only in doc comment)
- `axiom` / `partial` / `unsafe` declarations: **0**
- Hardcoded file paths (Windows/macOS absolute paths): **0**
