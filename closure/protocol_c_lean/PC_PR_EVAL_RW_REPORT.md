# Protocol C — `PC-PR-EVAL-RW` Report: Constructive, Literal `checkDomain`-Certified `TargetCalculus.RWProof` Primitive-Recursive Evaluation Library

- **Module:** `ProtocolC/PrimitiveRecursiveEvalRW.lean` (`938` lines, `51,712` bytes, `0` errors, `0` warnings)
- **Declaration Counts:** **`24` public theorems** (+ `6` private lemmas = `30` theorems) + **`35` computable `CertRW` combinators / formulas / benchmarks**
- **Toolchain:** Lean `v4.30.0-rc2` (`Init` + `ProtocolC.{TargetCalculus, AlphaNormalizationNoShadow, AlphaNormProofLifting, RWProofCombinatorLibrary, Phase19DistinctnessAndPAAxiomsRW}` ONLY — **ZERO Mathlib**)
- **Build Command:** `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/PrimitiveRecursiveEvalRW.olean ProtocolC/PrimitiveRecursiveEvalRW.lean`
- **Build Time (`-j 1`):** **`8.010 s`**
- **Peak RSS (`-j 1`):** **`422.47 MB`** (strictly `< 500 MB` budget!)
- **Trust Boundary (`#print axioms` on all 37 audited exports):** strictly `⊆ {propext, Classical.choice, Quot.sound}` (`certExNumIntro`, `certExNumIntroClosed`, `certEvalPred`, `certPRComposeElim`, `certPRBoundedRecChain`, `two_mul_cantorPair`, `noShadowingNNF_mono_subset`, `freeForTermNNF_numTerm`, etc. are **100% constructive `⊆ {propext, Quot.sound}`**; remaining combinators inherit `Classical.choice` only via `RWProofCombinatorLibrary` / `by_cases`).
- **Lexical Audit (`audit_lean_axioms_and_native_decide.py`):** `0` `native_decide`, `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `unsafe`, `0` `implemented_by`, `0` `extern`, `0` `ofReduceBool`, `0` `trustCompiler`.

---

## Part 1: Literal `CertRW` Numeral-Evaluation Combinators & Proved Polynomial `rwLen` Upper Bounds

Every combinator below constructs an actual, literal `TargetCalculus.RWProof` with `checkDomain = true` (ZERO proxy cost):

| PR Combinator | Certified Sequent | Proved Constructive `rwLen` Upper Bound |
|---|---|---|
| `certEvalAdd a b` | `[numTerm a + numTerm b = numTerm (a + b)]` | `≤ 1200 * (a + b + 1) * (b + 1)` (`O((a+b)b)`) |
| `certEvalMul a b` | `[numTerm a * numTerm b = numTerm (a * b)]` | `≤ 2600 * (a*b + a + b + 1) * (a + 1) * (b + 1)` (`O(a²b²)`) |
| `certEvalPred a` | `[predSpecForm a (a - 1)]` (`(a=0 ∧ r=0) ∨ a=S(r)`) | `≤ 110 + 15 * a` (`O(a)`) |
| `certEvalLe a b h` | `[∃ v0, numTerm a + v0 = numTerm b]` (`a ≤ b`) | `≤ 1300 * (a + b + 1) * (b + 1)` (`O((a+b)b)`) |
| `certEvalLt a b h` | `[∃ v0, numTerm a + S(v0) = numTerm b]` (`a < b`) | `≤ 1300 * (a + b + 1) * (b + 1)` (`O((a+b)b)`) |
| `certEvalLeOrLt a b` | `[leWitnessForm a b ∨ ltWitnessForm b a]` | decidable total-order dichotomy for ALL `a, b : Nat` |
| `certEvalMonus a b` | `[monusSpecForm a b (a - b)]` | `≤ 1500 * (a + b + 2)²` (`O((a+b)²)`) |
| `certEvalCantorPair a b` | `[(a+b)·S(a+b) + (b+b) = pair(a,b) + pair(a,b)]` | `≤ 11200 * (a + b + 2)⁴` (`O((a+b)⁴)`) |

---

## Part 2: Generic `R1a` / `S1a` PR Composition & Bounded-Recursion Witness-Closure Combinators

1. **`certExNumIntro` / `certExNumIntroClosed`**: literal `RWProof.exNum` introduction with `freeForTermNNF_numTerm` (closed numerals are always capture-free) and exact `rwLen` identities (`certExNumIntro_rwLen`, `certExNumIntroClosed_rwLen`).
2. **`certPRWitnessComposeGround`** (`R1a` ground existential composition): given shadowing-free inner witness `CertRW [substNNF yVar (numTerm yVal) φBody]` and outer witness `CertRW [substNNF zVar (numTerm zVal) (substNNF yVar (numTerm yVal) ψBody)]` (`zVar ∉ freeVarsNNF φBody`), constructively assembles `CertRW [.ex yVar (.ex zVar (.and φBody ψBody))]` preserving `noShadowingNNF`, with exact closed-form `certPRWitnessComposeGround_rwLen`.
3. **`certPRComposeElim`** (quantifier-elimination PR composition): given `CertRW [.ex y φ]` and parametric step `CertRW [dualNNF (substNNF y (.var e) φ), χ]` at fresh eigenvariable `e` (e.g. `χ = .ex z ψ`), derives `CertRW [χ]` in **1 `.allNum` + 1 `Cut`**, 100% constructive (`[propext, Quot.sound]`), with exact closed-form `certPRComposeElim_rwLen`.
4. **`certPRBoundedRecChain`** (`S1a` `k`-step bounded-recursion trace): given base `CertRW [S 0]` and step rules `∀ i, CertRW [dualNNF (S i), S (i + 1)]`, derives `CertRW [S k]` with linear overhead bound `certPRBoundedRecChain_rwLen_le`:
   `rwLen ≤ rwLen p0 + recStepRwLenSum S step k + k * (12 + 3 * recMaxStateWidth S k)`.

---

## Part 3: Concrete Live `#eval rwLen` Benchmarks (`all_pr_eval_benchmarks_certified`)

> **Scope Discipline:** Every `#eval rwLen` value below is the exact character length of an isolated literal `TargetCalculus.RWProof` evaluation witness (verified `checkDomain = true` in `all_pr_eval_benchmarks_certified`), separate from any end-to-end `TREE(3)` bound.

| Benchmark | Certified Statement | Live `#eval rwLen` | `checkDomain` |
|---|---|---:|:---:|
| `bench_pr_add_5_7` | `5 + 7 = 12` | `12,429` | **TRUE** |
| `bench_pr_mul_3_4` | `3 * 4 = 12` | `27,753` | **TRUE** |
| `bench_pr_pred_5` | `pred(5) = 4` | `104` | **TRUE** |
| `bench_pr_pred_0` | `pred(0) = 0` | `97` | **TRUE** |
| `bench_pr_monus_9_4` | `9 ∸ 4 = 5` | `8,195` | **TRUE** |
| `bench_pr_monus_3_7` | `3 ∸ 7 = 0` | `6,164` | **TRUE** |
| `bench_pr_le_4_9` | `∃ d, 4 + d = 9` | `8,137` | **TRUE** |
| `bench_pr_lt_4_9` | `∃ d, 4 + S(d) = 9` | `8,138` | **TRUE** |
| `bench_pr_pair_2_3` | `pair(2, 3) = 18` (`(2+3)·6 + 6 = 18 + 18`) | `202,408` | **TRUE** |
| `bench_pr_compose_2step` | `∃ y ∃ z, (2 + 3 = y) ∧ (y * 4 = z)` (`y=5, z=20`) | `54,220` | **TRUE** |
| `bench_pr_bounded_rec_3step` | 3-step `certPRBoundedRecChain` trace (`0 → 1 → 2 → 3`) | `183` | **TRUE** |
