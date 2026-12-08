# Protocol C — `PC-R2-NE45` Verification Report
**Module:** `ProtocolC/Phase19DistinctnessAndPAAxiomsRW.lean`
**Scope:** Actual, literal, `checkDomain`-certified `TargetCalculus.RWProof` derivations with proved explicit `rwLen` upper bounds (zero `F-COST-01` / `F-COST-02` proxy gap) for:
1. All **45 / 45** R2 Phase 19 numeral distinctness guards on `[62, 84, 106, 107, 110, 139, 156, 177, 187, 195]`;
2. **6 universal PA arithmetic laws** derived from `RWProof.ia` (induction) + `RWProof.ca` (comprehension) + PA base axioms, conjoined into `certPAArithCore6`.

---

## 1. Build, Computability & Hygiene Summary

| Metric | Value |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.30.0-rc2` (pure `Init` + `ProtocolC.{TargetCalculus, RWProofCombinatorLibrary}`, zero Mathlib) |
| Direct compile command | `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/Phase19DistinctnessAndPAAxiomsRW.olean ProtocolC/Phase19DistinctnessAndPAAxiomsRW.lean` |
| Exit status / diagnostics | `EXIT=0`, `0` errors, `0` warnings |
| Compile wall-clock time | `22.70s` |
| Source line count | `1,413` lines |
| `.olean` artifact size | `5,092,440` bytes |
| Public declarations audited (`#print axioms`) | `62 / 62` (`25` theorems + `37` computable `def`s) |
| Axiom compliance | `62 / 62` strictly `⊆ {propext, Classical.choice, Quot.sound}`; `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms |
| Computability | `100%` computable (`0` `noncomputable` declarations) |
| Hygiene / path-leak audit | `0` forbidden tokens, `0` hardcoded paths across `.lean` and `.md` |

---

## 2. Live `#eval rwLen` & Proved Explicit Upper Bounds (Zero Proxy Gap)

Every term below is an **actual literal `TargetCalculus.RWProof`** bundled with a kernel-checked `checkDomain` proof (`CertRW`), evaluated live via `#eval rwLen` in compiled Lean bytecode (`12.54s` total for the full 62-declaration `#print axioms` audit plus all 10 live `#eval` benchmarks):

| Certificate (`CertRW`) | Formula Proved | Live `#eval rwLen` (chars) | Proved Explicit Upper Bound | Theorem |
|---|---|---:|---:|---|
| `certPhase19Distinct45` | $\bigwedge_{0 \le i < j < 10} \overline{c_i} \neq \overline{c_j}$ (all 45/45 R2 Phase 19 guards) | **67,218,988** | `276,859,666 < 2 ^ 30` (`1,073,741,824`) | `certPhase19Distinct45_rwLen_bound` |
| `certAddZeroRight` | $\forall v_0,\; v_0 + 0 = v_0$ | **58** | `< 2 ^ 10` (`1,024`) | `certAddZeroRight_rwLen_lt` |
| `certAddZeroLeft` | $\forall v_0,\; 0 + v_0 = v_0$ | **7,255** | `< 2 ^ 16` (`65,536`) | `certAddZeroLeft_rwLen_lt` |
| `certAddSuccLeft` | $\forall v_0\,\forall v_1,\; S(v_0) + v_1 = S(v_0 + v_1)$ | **11,780** | `< 2 ^ 16` (`65,536`) | `certAddSuccLeft_rwLen_lt` |
| `certAddComm` | $\forall v_0\,\forall v_1,\; v_0 + v_1 = v_1 + v_0$ | **30,043** | `< 2 ^ 18` (`262,144`) | `certAddComm_rwLen_lt` |
| `certAddAssoc` | $\forall v_0\,\forall v_1\,\forall v_2,\; (v_0 + v_1) + v_2 = v_0 + (v_1 + v_2)$ | **16,428** | `< 2 ^ 16` (`65,536`) | `certAddAssoc_rwLen_lt` |
| `certMulZeroLeft` | $\forall v_0,\; 0 \cdot v_0 = 0$ | **7,391** | `< 2 ^ 16` (`65,536`) | `certMulZeroLeft_rwLen_lt` |
| `certPAArithCore6` | Conjunction of all 6 universal PA laws | **73,837** | `< 2 ^ 25` (`33,554,432`) | `certPAArithCore6_rwLen_bound` |

---

## 3. Architecture & Key Formal Results

### Part 1 — All 45 / 45 R2 Phase 19 Numeral Distinctness Guards
- **Target column list:** `phase19Cols := [62, 84, 106, 107, 110, 139, 156, 177, 187, 195]`, generating `phase19Pairs` (`45` ordered pairs `(a, b)` with `a < b`).
- **Tight quadratic bound (`certNumeralNe_rwLen_tight`):** Refines the generic `certNumeralNe_rwLen_le` directly from `certSuccInj_numeral_rwLen_le` to
  $$\mathrm{rwLen}(\text{certNumeralNe}\;a\;b) \le (1650 + 200(a + b + 1))(\min(a,b) + 1),$$
  reducing the proved sum over all 45 pairs from `~2.2 × 10^9` down to `neConjRwLenBound phase19Pairs = 276,859,666 < 2 ^ 30` (within `4.12×` of the exact live `rwLen = 67,218,988`).
- **Soundness & certification:**
  - `certPhase19Distinct45_noShadowing : noShadowingNNF [] [] phase19Distinct45Form = true`
  - `certPhase19Distinct45_checkDomain : checkDomain certPhase19Distinct45.1`
  - `certPhase19Distinct45_rwLen_bound : rwLen certPhase19Distinct45.1 < 2 ^ 30`
  - `certPhase19Distinct45_sound : ∀ ρ σ, evalNNF ρ σ phase19Distinct45Form`

### Part 2 — Reusable First-Order Induction Combinator `certEqInd` (`RWProof.ia` + `RWProof.ca`)
- **Explicit-tautology eliminators:** `certAllSetInstWithTaut` and `certOrElimWithTaut` accept explicit closed-form tautology proofs (avoiding `rwProof_of_alphaEquiv` and keeping every `rwLen` bound algebraically tractable).
- **Comprehension & induction unpacker:**
  - `certEqComp x lhs rhs` produces the comprehension axiom $\exists V_0\,\forall x\,(x \in V_0 \leftrightarrow \mathit{lhs} = \mathit{rhs})$ via `RWProof.ca`.
  - `certCompFwd` / `certCompBwd` derive both directions of $t \in V_0 \leftrightarrow \mathit{lhs}[x:=t] = \mathit{rhs}[x:=t]$ at arbitrary terms `t`.
  - `certIndUnpack` unpacks `RWProof.ia` into the 3-formula disjunctive sequent `⊢ 0 ∉ V0, ∃x (x ∈ V0 ∧ S(x) ∉ V0), ∀x (x ∈ V0)`.
  - `certEqInd x lhs rhs base step` combines `certIndUnpack`, `certEqComp`, `certCompFwd`, and `certCompBwd` into a single reusable first-order equality induction combinator with proved closed-form bound `certEqInd_rwLen_le`.
- **Step helpers & universal instantiators:** `certEqStepPre`, `certEqStepPost`, `certAllEqInst`, `certAddSuccPA`, `certMulSuccPA`, and `certAll01EqInst` — each paired with an exact algebraic `_rwLen_le` lemma.

### Part 3 — Six Literal Universal PA Laws & Conjunction `certPAArithCore6`
- Proves all 6 universal PA laws directly as `CertRW` terms, including capture-free 2-variable instantiation of `certAddSuccLeft` at `(v1, v0)` via fresh pivot variable `v2` inside `certAddComm`.
- Exports:
  - `certPAArithCore6_noShadowing : noShadowingNNF [] [] paArithCore6Form = true`
  - `certPAArithCore6_checkDomain : checkDomain certPAArithCore6.1`
  - `certPAArithCore6_rwLen_bound : rwLen certPAArithCore6.1 < 2 ^ 25`
  - `certPAArithCore6_sound : ∀ ρ σ, evalNNF ρ σ paArithCore6Form`
  - `certPAArithCore6_extract_laws` recovering all 6 standard `Nat` arithmetic identities directly from `certPAArithCore6_sound`.
