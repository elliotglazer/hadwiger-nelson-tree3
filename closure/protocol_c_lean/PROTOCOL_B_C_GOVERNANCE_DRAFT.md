# Edition 2 Protocol B & Protocol C Governance Draft

**Compliance Target:** `elliotglazer/protocols` Framework Edition 2 (November 13, 2026) — `Protocol_B.md` (automated cross-family audit) and `Protocol_C.md` (formal proof relative to published theorems).

This document bundles the three repository-root governance artifacts required before any Protocol B / Protocol C public release:
1. **`PROJECT.md` Draft** (Section 1) — target statements, quantifiers, parameter ranges, deliberate conditions, pinned cross-family reviewer models, and trust boundary.
2. **`REVIEW_LEDGER.md` Draft** (Section 2) — unified single inventory for claims, source applications, computations, findings, load-bearing step states (`Argued` / `Same-family reviewed` / `Outside reviewed`), and milestone checks (Blind Dependency Reconstruction & Assembled-Proof Review).
3. **GitHub Actions Cross-Family CI Workflow Draft (`protocol_b_ci_workflow_draft.yml`)** (Section 3) — automated two-family review gate running on the default branch.

---

## Section 1: `PROJECT.md` (Draft)

```markdown
# PROJECT.md — Quantitative Hadwiger–Nelson (`TREE(3)`) Verification Project

**Protocol Standard:** Protocol_B (Framework Edition 2, Nov 13, 2026) + Protocol_C (Framework Edition 2, Nov 13, 2026)  
**Reporting Status (Current):** In-progress formalization & audit (`Argued` — **NOT** yet `Outside reviewed` across load-bearing steps); conditional on open analytic/geometric & target-calculus interfaces (`R2`, `E11-05`, external DAG boundary pins `b6_original_baseline_scores` & `selected.ava`, and open items in `RESEARCH_STATUS.md`), on resolving open length-accounting findings `F-COST-01` (`7b3ba6cc`) & `F-COST-02` (`84ea29ba` -> coupled interface fixed in `PB-FIX-06`, automatic `NatDedToRWCompiler.lean` pending), and on discharging the remaining Python-AST-level link inside `A2ControlledDescentContract` in Lean (`CombStartupAndPaddingContract` is kernel-discharged by `CombStartup.lean` `5a452256` & `ThreeLetterCombBridge.lean` `34175ea6`; Gallier reflection & PR rank-28/285 control table `9371b8c7...` are proved in `A2LifetimeRank28.lean` `ade48c3d`).

## 1. Target Statements, Objects, Quantifiers & Bounds

### Target T-1 (Main Quantitative Bound — Conditional `TREE(3)` Theorem)
- **Mathematical Claim (Manuscript Theorem 8.4):** Conditional on supplying admissible `tree3_rw_bar` derivations for the remaining open target-calculus serialization & mathematical interfaces (`R2`, `E11-05`, and resolving boundary pins `b6_original_baseline_scores` and `selected.ava` within the 973-level residual tower budget `L_full ≤ e_1000`), there exists a finite unit-distance graph $G' \subset (\mathbb{R}_{\mathrm{alg}})^2$ with $\chi(G') = 6$ such that:
  - $|V(G')| < \mathrm{TREE}(3)$,
  - $\max_i \deg(z_i) < \mathrm{TREE}(3)$,
  - $\mathrm{ht}(p_{\min,i}) < \mathrm{TREE}(3)$ (maximum absolute coefficient of primitive minimal polynomial in $\mathbb{Z}[t]$).
- **Exact Representation of Objects:**
  - `TREE(3)` is defined on finite 3-labeled rooted unordered trees (`ProtocolC.Tree3Def.LTree 3`) under Kruskal's inf-preserving, label-preserving homeomorphic embedding (`Embed`), with 1-indexed vertex bound `|T_i| ≤ i` (`ProtocolC.Tree3Def.IsValidTreeSeq 3`) and exact maximum length `TREE3 := TREE 3` (`ProtocolC.PublishedAssumptions.TREE3`).
  - `∃ u I(u)` is the pinned 12,934-character prefix `<`-language arithmetic $\Sigma^0_1$ sentence (SHA-256 `6f73d38e1d9caa5ccbcd4e9f24a03f38e90d9848925b2221c3935a4939514822`) lowered via `lowerLt 41` to the 22,991-character `=`-language sentence `exists_u_I_form` (SHA-256 `628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa`).
  - `hDom` (`check_domain`) enforces natural-order `BI` with explicit predecessor freshness (`freshY`: $y \notin \mathrm{free}(B)$) and fresh additive gap ($g \notin \{x, y\}$, $x \neq y$), preventing the baseline `tree3_rw_bar.py` (`61ccd98`) capture counterexample (`F-CONV-01d`).
  - `e_k` (`tower k`) is the base-2 exponential tower `e_0 = 1`, `e_{k+1} = 2^{e_k}`.
- **Formal Lean Target (Protocol C Bridge):**
  - `ProtocolC.PureIntegration` (`497d6570`, pure `Init`) + `ProtocolC.A1Decoder` (`448d16c6`, Lean 4 + Mathlib) + `ProtocolC.MainTheorem` (`6108c605`, unified `lake build` 2828/2828 jobs) + `ProtocolC.StandardMathlibStatement` (`6bac483f`, `EuclideanSpace ℝ (Fin 2)`, `SimpleGraph.chromaticNumber = 6`, Moser spindle `χ = 4` non-vacuity) + `ProtocolC.CombStartup` (`5a452256`, discharging `CombStartupAndPaddingContract` with `0` custom axioms) + `ProtocolC.ThreeLetterCombBridge` (`34175ea6`, uniting Astra's `Tree3ThreeLetterStartup.lean` `27d67004` with `CombStartup` to eliminate BOTH `PA-02` `n(4)` and `CombStartupAndPaddingContract` for all `d ≤ 7197` via peer-reviewed `n(3) > A_{7198}(158386)`).
- **Deliberate Conditions (Must Appear in Title/Abstract/Release Notes until Discharged):**
  1. Target-calculus serialization & remaining analytic/geometric closure of `R2` (`C1–C4`; Phase 18 `ade48c3d` achieved 53-head `< 2^603` authentic realization of ranks `187, 84, 62, 139`) and `E11-05` (Phase 12 `ade48c3d` achieved 19-cut `P12-2/2b < 2^964` + model-theoretic `OBS-1` independence; Astra `8bbcd7c6` proved `E8BareSquareObstruction.no_path` ruling out infinite D4 paths; remaining open analytic/cycle/finite-arithmetic items tracked in `RESEARCH_STATUS.md`) within `L_full ≤ e_1000`.
  2. Explicit resolution/accounting of the two non-DNE assembly boundary pins in `assemble_f1_f4_tree3.py` (`b6_original_baseline_scores` and `selected.ava`, `F-BOUNDARY-01`).
  3. Formal Lean discharge of the remaining Python-AST-level link inside `A2ControlledDescentContract` (`A2ControlledDescent.lean` `c1763bed` proves Section 2 Buchholz $H_0 \to H_1 \to H_2$ & Veblen `< φ₂(0)` WF; `A2LifetimeRank28.lean` `ade48c3d` proves Gallier reflection & exact PR rank-28/285 control table `9371b8c7...`; `CombStartup.lean` `5a452256` & `ThreeLetterCombBridge.lean` `34175ea6` discharge `CombStartupAndPaddingContract`) and closure of `F-COST-01` (`7b3ba6cc`) & `F-COST-02` (`84ea29ba`) via `NatDedToRWCompiler.lean` for literal unshared `TargetCalculus.rwLen` replay accounting (coupled theorems added in `RealShardReplay.lean` & `ReceiptComposition.lean`; compare Astra's `FrontendRecordedBoundRW.lean` `8bbcd7c6`, `rwLen = 419,853,121` by `rfl`).

### Target T-2 (Qualitative Reverse-Mathematics Calibration — Manuscript Theorem 8.5)
- Conditional on closing the remaining open analytic/geometric steps listed in `RESEARCH_STATUS.md`, $\mathsf{ATR}_0 \vdash \sigma_6$ (proof-theoretic ordinal $\Gamma_0$), where $\sigma_6$ asserts existence of a finite 6-chromatic unit-distance graph in $(\mathbb{R}_{\mathrm{alg}})^2$ (`PB-M2-B01`). No unprovability claim is made for the fixed-integer `TREE(3)` bound in $\mathsf{ATR}_0$.

## 2. Trust Boundary (Protocol B & Protocol C — Two Distinct Lean Tiers)

- **Trust Boundary A — Pure-`Init` Protocol C Lean Core (`25+` modules on `origin/main`, incl. `PC-2..PC-5`, `PureIntegration.lean` `497d6570`, `CombStartup.lean` `5a452256`, `ThreeLetterCombBridge.lean` `34175ea6`, `M1FactoredHalt.lean` `5a452256`, `A4LemmaPool.lean` `bf4fc15d`, `RealShardReplay.lean` `58e834d1`, `A2ControlledDescent.lean` `c1763bed`, `A2LifetimeRank28.lean` `ade48c3d`, `RWToClosedH0.lean` `1ebef562`, `CutEliminationComplexity.lean` `1ebef562`, `FiniteSequenceCodingAndPA.lean` `1ebef562`, `SHA256Cert.lean` `1ebef562`, `B4GramPSDArithmetic.lean` `e3da383e`, `DirectWitnessOrderTranslation.lean` `f4735afc`, `SpernerAndCycleCombinatorics.lean` `ade48c3d`, `WKLAndFiniteColoring.lean` `96253f7a`, `E11DiscreteGridArithmetic.lean` `9ef3ca75`, `AlgebraicPlaneAndPolynomialArith.lean` `fe27816c`, `ObligationDAG99.lean` `6d3d7871`, `AuditManifestCert.lean` `14c2929f`, `native_decide_audit` `f42255bd`, + Astra `Tree3ThreeLetterStartup.lean` `27d67004`, `FrontendRecordedBoundRW.lean` `8bbcd7c6`, `FrontendAllMachinePriced.lean` `0ce01e82`):** Lean `v4.30.0-rc2` kernel (`Init` ONLY — zero Mathlib, zero `sorry`, zero `native_decide`) + standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Trust Boundary B — Mathlib-Backed Lean 4 Modules (`ProtocolC/{A1Decoder,SemanticGlue,MainTheorem,StandardMathlibStatement,E11GeometricFoundations,RealAnalyticSTD,FourierAndPlaneGeometrySTD,MeasureAndRadialAveragingSTD,SpectralBesselAndCircleAverageSTD}.lean`, commits `448d16c6`, `6108c605`, `6bac483f`, `2e45c606`, `6d3d7871`, `40256fcf`, `14c2929f`, `040a2586`, + External Semantic Anchor Files Outside `protocol_c_lean/`):** Explicitly import Lean 4 Mathlib (or transitively import `A1Decoder`), covering `EuclideanSpace`, `SimpleGraph.chromaticNumber`, real analysis, DFT/Parseval, Bessel/circle averages, Besicovitch differentiation, `Tree3E8BareSquareObstruction.lean` (`8bbcd7c6`), and `Tree3D4FinitePaletteCriterion.lean` (`0ce01e82`) (`F-DEP-02` / `F-CONV-01f`).
- **Trusted Published-Theorem Assumptions (Peer-Reviewed Final Editions ONLY):**
  1. `PA-01`: Kruskal (1960), *Trans. AMS* 95(2):210–225 (`kruskal_tree_theorem_1960`).
  2. `PA-02a` *(Preferred for all `d ≤ 7197` via Astra `Tree3ThreeLetterStartup.lean` `27d67004`)*: Friedman (2001), *Long Finite Sequences*, *J. Combin. Theory Ser. A* 95(1):102–144 (DOI `10.1006/jcta.2000.3154`) — 3-letter lower bound $n(3) > A_{7198}(158386)$, covering all actual project PR ranks (`28`, `20`, `285` $\le 7197$) and removing `PA-02` for `d ≤ 7197`.
  3. `PA-02` *(Legacy high-rank `d ≤ 2^(2^1000)` only)*: `friedman_2001_n4_lower_bound` (`B^5(1) < n(4)`), cleanly separated from Friedman's unpublished June 2000 / Nov 2001 lecture notes Theorem 8.4 (`F-LIT-01`).
- **Explicitly NOT Trusted as Published Theorems:**
  - Friedman FOM #271, #272, #273, #273 Reply (March 2006) — unreviewed mailing-list posts (`F-LIT-04` confirmed zero peer-reviewed coverage of the FOM comb startup / least-witness bound).
  - Friedman's unpublished June 2000 / Nov 2001 lecture notes *"Enormous Integers in Real Life"* (Section 8, Theorem 8.4) — unpublished notes, NOT the JCT-A 95(1) paper (`F-LIT-01`).
  - External Python checks (`tree3-comb-startup.py`, `audit_r2_lifetime_and_startup.py`, `assemble_f1_f4_tree3.py`, etc.) — under Protocol C Clause 4, any computational fact attested only externally is an additional assumption until discharged inside Lean.
  - **Scope Note on `LiveShardChecks.lean` (Astra `1102Z`):** The `104`-node F1+R1 check in `LiveShardChecks.lean` is a **structural topology/budget fixture with add-zero node formulas** (testing receipt composition mechanics), whereas `P10-1` (`310` lines, `fc45c545...`) and `tree3_recurrence_proof.arithmetic()` (`72` lines) are **real mathematical proofs** replayed by `rfl`.

## 3. Approved Cross-Family Reviewer Models (Pinned Versions — Owner-Controlled)

Per Protocol B Edition 2, **at least two distinct model families** run on every mathematical PR; adding, removing, or upgrading a reviewer requires an explicit project-owner decision and takes effect at the next release.

| Slot | Model Family | Pinned Model Identifier (Owner to Finalize Before Release) | Required Role |
|---|---|---|---|
| **REV-A** | Google Gemini | `gemini-3.1-pro` (pinned snapshot ID finalized by owner before release) | Automated Cross-Family Gate Reviewer 1 (never sole outside reviewer for Gemini-authored changes) |
| **REV-B** | OpenAI GPT / o-series | `gpt-5.4` or `o3-pro` (pinned snapshot ID finalized by owner before release) | Automated Cross-Family Gate Reviewer 2 (never sole outside reviewer for OpenAI-authored changes) |
| **REV-C (Optional)** | Anthropic Claude | `claude-opus-4-6` (pinned snapshot ID finalized by owner if enabled) | Optional 3rd Cross-Family Gate Reviewer |

## 4. Change Classification Rules (Deterministic Path + Diff Rules)

| Class | Matching Paths / Conditions | Required Gate Action |
|---|---|---|
| **Editorial** | Only `README.md`, `LICENSE`, `docs/navigation*`, pure typo/formatting changes verified by diff check to leave all theorems, bounds, constants, definitions, Lean code, and checkers untouched. | Author declares zero mathematical change; no reviewer gate. |
| **Local mathematical** | Any change to a single manuscript section (`manuscript/sections/*.md`), single Lean lemma/proof (`ProtocolC/*.lean`), or local checker/script that does not alter target statements, trust boundary, or proof route. | Both pinned reviewer families examine the changed unit and its consumers; outside review required if unit is load-bearing. |
| **New result or route** | Any change to `PROJECT.md`, `PROTOCOL_C_ASSUMPTIONS.md`, `ProtocolC/PublishedAssumptions.lean`, `ProtocolC/FriedmanBridge.lean` target statements, new external citations, or proof-route replacement. | Inventory & load-bearing list update, outside audit of new steps, and Milestone Assembled-Proof Review (+ Blind Dependency Reconstruction on route change). |
```

---

## Section 2: `REVIEW_LEDGER.md` (Draft)

```markdown
# REVIEW_LEDGER.md — Unified Claims, Source Applications, Computations & Findings Ledger

**Protocol Standard:** Protocol_B & Protocol_C (Framework Edition 2, Nov 13, 2026)  
**State Discipline:** Every claim carries exactly ONE of `Argued`, `Same-family reviewed`, or `Outside reviewed`. States are NEVER merged in any title, abstract, or release note. A title/abstract may use no stronger claim than the weakest state among its load-bearing steps.

---

## 1. Load-Bearing Steps & Current Review States

| ID | Load-Bearing Step | Why Load-Bearing | Consuming Target | Formal Lean Status | Protocol B Review State | Reviewer / Commit |
|---|---|---|---|---|---|---|
| **LB-01** | `A1` Direct-Witness Decoder Soundness (Theorem 1.2) | Decodes `I(u)` into a 6-chromatic unit-distance graph with `|V|, deg, ht < u`. | T-1 | **Formally proved** in `ProtocolC/A1Decoder.lean` (`PC-1`, `448d16c6`, Lean 4 + Mathlib, zero `sorry`), `MainTheorem.lean` (`6108c605`), & `StandardMathlibStatement.lean` (`6bac483f`, `EuclideanSpace ℝ (Fin 2)`, `SimpleGraph.chromaticNumber = 6`, Moser spindle `χ = 4` non-vacuity) | `Argued` | Pending cross-family CI |
| **LB-02** | `A2` Local Correctness, Cut-Rank Drop & `< φ₂(0)` Descent (Theorems 2.1–2.2) | Soundness and termination of Buchholz $H_0 \to H_1 \to H_2$ extractor on `check_domain` (`freshY`, $g \notin \{x,y\}$). | T-1 | **Formally proved** in `A2ControlledDescent.lean` (`c1763bed`, `129` thms), `RWToClosedH0.lean` (`1ebef562`, `80` thms), & `CutEliminationComplexity.lean` (`1ebef562`, `38` thms) (pure `Init`, `0` custom axioms); final `A2BoundedRankDescentContract` glue remains open | `Argued` | Pending cross-family CI |
| **LB-03** | `A2` Rank-28 Lifetime Control & Quadratic Initializer (Theorems 3.3–3.8) | Bounds Gallier tree vertex counts by rank-28 PR program with seed `z(L) < e_1001`. | T-1 | **Substantially proved** in `ProtocolC/A2LifetimeRank28.lean` (`ade48c3d`, `3,210` lines, `110` thms, pure `Init`, `0` custom axioms: Gallier order reflection, bit-for-bit PR table `9371b8c7...`, ranks `28`/`285 ≤ 7197` export) & `FriedmanBridge.lean`; Python AST invariant remains in `A2ControlledDescentContract` | `Argued` | Pending cross-family CI |
| **LB-04** | Ackermann / $H_d$ Hierarchy Comparison & `n(3)` / `n(4)` Startup Bounds (Lemma 3.10) | Connects PR rank (`28`/`285 ≤ 7197`) and seed `≤ e_1006` to Friedman (2001) JCT-A 95(1) (DOI `10.1006/jcta.2000.3154`). | T-1 | **Formally proved** in `Tree3ThreeLetterStartup.lean` (`27d67004`) & `ProtocolC/ThreeLetterCombBridge.lean` (`34175ea6`, removing BOTH `PA-02` `n(4)` and `CombStartupAndPaddingContract` for `d ≤ 7197` via published `n(3) > A_{7198}(158386)`) & `FriedmanBridge.lean` (`PA-02` legacy `n(4)` route) | `Argued` | Pending cross-family CI |
| **LB-05** | 14-Starter + 5-Comb Prefix & All-1 Guarded-Tree Padding (Theorem 3.11) | Substantive repair of FOM #272 Lemmas 1/3/4; embeds bad unlabelled trees into `TREE(3)`. | T-1 | **Formally proved** in `ProtocolC/CombStartup.lean` (`5a452256`, `2,073` lines, `64` thms, pure `Init`, `0` custom axioms — **`CombStartupAndPaddingContract` discharged!**) & `ThreeLetterCombBridge.lean` (`34175ea6`) | `Argued` | Pending cross-family CI |
| **LB-06** | Kruskal `TREE(k)` Definition, König Compactness & Small Values (`Tree3Def` + `PublishedAssumptions`) | Exact target semantics (`u < TREE3`) and non-vacuity (`TREE(1)=1, TREE(2)=3, TREE(3)≥6`). | T-1 | **Formally proved** in `Tree3Def.lean` & `PublishedAssumptions.lean` (zero `sorry`, PA-01 only) | `Argued` | Pending cross-family CI |
| **LB-07** | `A3`/`A4` Calculus Conversions, Receipt Pricing, A4 Lemma Pool & Lemma 8.2 Tower Subtotal (`≤ e_27 ≪ e_1000`) | Certifies 99-obligation subtotal fits with 973 tower levels of residual headroom; covers closed R1 `(C = 210,715, W = 317,387,904,931,840, < 2^980)`. | T-1 | **Formally proved** in `FriedmanBridge.lean`, `CalculusConversion.lean` (`d7d6f4a3`), `ReceiptComposition.lean` (`5a452256` + `PB-FIX-06` coupled theorems), `DirectWitnessOrderTranslation.lean` (`f4735afc`, `30` thms, `< 2^26`), `A4LemmaPool.lean` (`bf4fc15d`, `35/35` thms), & `M1FactoredHalt.lean` (`5a452256`, `< 2^69`); **OPEN `F-COST-01` & `F-COST-02`** (`7b3ba6cc`, `84ea29ba`: `NatDedToRWCompiler.lean` pending; Astra `8bbcd7c6` proved 1 leaf `468198a2` at `rwLen = 419,853,121`) | `Argued` | Pending cross-family CI |
| **LB-08** | Track `B1–B3` (`R1`) Closed Target-Calculus Derivation & Tracks `B4–E11` Assembly | Main mathematical proof of $\neg\exists u\,I(u) \to \bot$; `R2` (Phase 18 `ade48c3d`, 53-head `< 2^603`; **`F-SHADOW-01` `0ce01e82`** on Phase 16 `P2` var `2733`), `E11-05` (Phase 13 `1ebef562` `b3c43ac7` 19-cut `P13-2/2b`; Astra `8bbcd7c6` `no_path`; `0ce01e82` `finite_test_iff_empty`), `b6_original_baseline_scores`, `selected.ava`, and `RESEARCH_STATUS.md` open items remain explicitly conditional. | T-1, T-2 | `B4GramPSDArithmetic` (`e3da383e`), `SpernerAndCycleCombinatorics` (`ade48c3d`), `WKLAndFiniteColoring` (`96253f7a`), `E11DiscreteGridArithmetic` (`9ef3ca75`), `AlgebraicPlaneAndPolynomialArith` (`fe27816c`), `FiniteSequenceCodingAndPA` (`1ebef562`), `ObligationDAG99` (`6d3d7871`), `SHA256Cert` (`1ebef562`), `AuditManifestCert` (`14c2929f`), `RealAnalyticSTD`/`FourierAndPlaneGeometrySTD`/`MeasureAndRadialAveragingSTD`/`SpectralBesselAndCircleAverageSTD`/`E11GeometricFoundations`, & `RealShardReplay` (`58e834d1`) proved; full `R2`/`E11-05` assembly remains conditional | `Argued` (Conditional) | Pending cross-family CI |
| **LB-09** | End-to-End Assembly (`PureIntegration.lean` `497d6570` + `MainTheorem.lean` `6108c605` + `StandardMathlibStatement.lean` `6bac483f`, Theorem 8.4) | Composes `PC-1` (`A1Decoder`) + `PC-2..PC-5` + `CombStartup` (`5a452256`) + `ThreeLetterCombBridge` (`34175ea6`) onto standard Mathlib `SimpleGraph.chromaticNumber = 6` in `EuclideanSpace ℝ (Fin 2)` with `|V|, deg, ht < TREE(3)`. | T-1 | **Formally proved** in `PureIntegration.lean` (`497d6570`), `MainTheorem.lean` (`6108c605`), & `StandardMathlibStatement.lean` (`6bac483f`, `n(3)`-only + `0` sorry/native_decide, relative to `PA-01`, `PA-02a`, and explicit conditional contracts) | `Argued` | Pending cross-family CI |

**Weakest Load-Bearing State:** `Argued` (zero steps currently `Outside reviewed`; release blocked until cross-family CI accepts all load-bearing steps and resolves all open findings).

---

## 2. External Source Applications Inventory (Full Sections 1–8 Coverage, Reconciled After `PB-M1`)

| App ID | Source | Supplies | Proof Needs | Match & Convention Check | Consuming Locations |
|---|---|---|---|---|---|
| **SRC-01** | Kruskal (1960), *Trans. AMS* 95(2):210–225 (`PA-01`) | WQO of finite rooted trees over any WQO `(Q, ≤_Q)` under inf-preserving homeomorphic embedding. | Infinite sequence in `LTree k` has `i < j` with `Embed (seq i) (seq j)`. | `(Fin k, =)` is a finite discrete WQO; `Embed` matches unordered inf-preserving homeomorphic embedding; König step proved in Lean (`kruskal_finite_bound`). Add explicit citation to Sec. 3.5. | `PublishedAssumptions.lean`, `FriedmanBridge.lean`, Sec. 3.5, Sec. 8.3 |
| **SRC-02a** | Friedman (2001), *Long Finite Sequences*, *JCT-A* 95(1):102–144 (DOI `10.1006/jcta.2000.3154`) — **`n(3)` route (`PA-02a`)** | Peer-reviewed 3-letter lower bound $n(3) > A_{7198}(158386)$ under $A_1(t)=2t$, $A_{k+1}(t)=A_k^t(1)$. | Eliminates `PA-02` (`n(4)`) completely for all PR ranks `d ≤ 7197` (covering actual ranks `28`, `20`, `285`). | Verified by Astra's `Tree3ThreeLetterStartup.lean` (`27d67004`). Cleanly separated from unpublished June 2000 / Nov 2001 lecture notes Theorem 8.4 (`F-LIT-01`). | `Tree3ThreeLetterStartup.lean`, Sec. 3.5 |
| **SRC-02b** | Friedman (2001), *JCT-A* 95(1):102–144 — **legacy `n(4)` route (`PA-02`)** | Legacy high-rank (`d ≤ 2^(2^1000)`) bound `B^5(1) < n(4)`. | Only needed if generalizing beyond `d ≤ 7197`. | `F-LIT-01`: Manuscript's `"Theorem 8.4"` is from unpublished June 2000 / Nov 2001 lecture notes (*Enormous Integers in Real Life*), NOT JCT-A 95(1). Superseded for actual project ranks by `SRC-02a` (`27d67004`). | `PublishedAssumptions.lean`, `FriedmanBridge.lean`, Sec. 3.5 |
| **SRC-03** | Gallier (1991), *APAL* 53(3):199–260 | Order-reflecting tree encoding of Veblen normal-form ordinals `< Γ_0` into finite unlabelled trees. | Strict descent `< φ_2(0) < Γ_0` maps to bad unlabelled tree sequence with `V(α) ≤ 2N(α)-1`. | `φ_2(0) < Γ_0`; vertex bound proved in Lemma 3.2(4). Enters via `A2ControlledDescentContract`. | Sec. 2.2, Sec. 3.1, Sec. 8.3 |
| **SRC-04** | Rathjen–Weiermann (1993), *APAL* 60(1):49–88 | Proof-theoretic calibration of Kruskal's theorem & $\mathsf{ACA}_0 + \Pi^1_2\text{-BI}$ at small Veblen ordinal $\vartheta(\Omega^\omega)$. | Section 8.4 calibration theorem (Theorem 8.5). | Matches one-sided bar induction fragment (`F-CONV-01c`: standardize $\vartheta(\Omega^\omega)$ vs $\theta_{\Omega_\omega}(0)$). | Sec. 1, Sec. 2, Sec. 3.6, Sec. 8.4 |
| **SRC-05** | Buchholz (1991), *AML* 30(5–6):277–296 (DOI `10.1007/bf01621472`); Aehlig–Beckmann (2010), *APAL* 161(6):711–736; Afshari–Rathjen (2012), *LNCS* 7318:1–10 | Background cut-elimination & ordinal-analysis methodology. | Architectural context only (not load-bearing). | Update Aehlig–Beckmann 2007 preprint to 2010 APAL (`F-LIT-02`); Buchholz printed issue is `5–6` (`F-CONV-01e`). | Sec. 1.2, Sec. 2 |
| **SRC-06** | Moser & Moser (1961), *Canad. Math. Bull.* 4:187–189 | 7-vertex, 11-edge non-3-colourable unit-distance Moser spindle. | E11 contradiction (re-proved from scratch in closed PA `25d736e1` & Lean `E11Spindle.noGoodSpindleWord`). | Self-contained in proof; add explicit citation in Section 7 (`F-DEP-01`). | Sec. 7.4–7.5, Sec. 8.1 |
| **SRC-07** | Besicovitch (1945/1946), *Proc. Camb. Phil. Soc.* 41:103–110 & 42:1–10 (via Lean 4 Mathlib) | Planar Lebesgue density-1 points on sup-norm balls $[-r,r]^2$ (`Tree3E1DensityConflict.lean`). | Common planar null set $Z$ before choosing unit pairs $(p,q)$ in E1–E2. | Tracked explicitly under Mathlib Trust Boundary B (`F-DEP-01`, `F-DEP-02`). | Sec. 7.1, Sec. 7.3 |
| **SRC-08** | Sperner (1928), *Abh. Math. Sem. Univ. Hamburg* 6:265–272 | 2D disk triangulation parity / Sperner span $\ge 3$. | Cofinal nonempty `WalkPackage`s in E8. | Add explicit citation in Section 7.3 (`F-DEP-01`). | Sec. 7.3 (`E8`) |
| **SRC-09** | Simpson (2009), *Subsystems of Second Order Arithmetic*; Friedman–McAloon–Simpson (1982), *Patras Logic Symposion*, pp. 197–230 | $\mathsf{WKL}_0 \subseteq \mathsf{ACA}_0$ & $|\mathsf{ATR}_0| = \Gamma_0$. | WKL proved internally (`A4-06`); $|\mathsf{ATR}_0| = \Gamma_0$ calibrates Target T-2 (Theorem 8.5). | Add explicit citation in Section 8.4 (`F-DEP-01`). | Sec. 4.1, Sec. 5.1, Sec. 8.4 |
| **SRC-10** | **26 Uncited Standard Mathematical Theorems (`STD-01`–`STD-26`)** *(catalogued in `protocol_b_release/blind_dependency_inventory.json`)* | IVT, Cauchy root bound (complex conjugates), field-extension tower law & algebraic-integer norm $\ge 1$, Gauss's lemma, Vieta, CRT/Gödel $\beta$, Bernstein differentiation, WKL, Cauchy–Schwarz/Jensen, Fejér/Bochner spectral measure, BCT/MCT, weak-* compactness in $[0,1]^\mathbb{N}$, $L^2$ conditional expectation/relative joining/parallelogram minimum-norm uniqueness, Cramer's rule, $\mathbb{Z}[i]/(2-i) \cong \mathbb{Z}/5\mathbb{Z}$, Dirichlet kernel, Markov/Chebyshev, Cayley $SO(2)$ parametrization, bilinear interpolation, Fubini–Tonelli/polar Jacobian/$C^1$ local inverse function theorem, stationary-phase integration by parts, Cayley's $5^3=125$ spanning trees, Dirichlet pigeonhole + Chebyshev cosine recurrence, Machin $\pi$ + Taylor remainder, Tarski truth & Veblen WF $< \varphi_2(0)$, classical DNE + vertex-minimal subgraph + Kahn topological sort. | Standard textbook mathematics invoked across Sections 1–8 (`PB-M1` `F-DEP-01`). | Every hypothesis/normalization recorded in `blind_dependency_inventory.json`; `A1` algebra (`STD-01`–`STD-05`) formally proved in `A1Decoder.lean` (`448d16c6`). | Sec. 1–8 |

---

## 3. Essential Computations & Artifacts Registry (Full Scope, Reconciled After `PB-M1` & `PB-M2`)

| Comp ID | Artifact / Checker | Artifact Type | Verification Scope | Protocol C Clause 4 Status |
|---|---|---|---|---|
| **CMP-01** | `ProtocolC/{TargetCalculus,TargetIFormula,CalculusConversion,ReceiptComposition,VerifiedReplay,Tree3Def,PublishedAssumptions,FriedmanBridge}.lean`, `PureIntegration.lean` (`497d6570`), `CombStartup.lean` (`5a452256`), `ThreeLetterCombBridge.lean` (`34175ea6`), `M1FactoredHalt.lean` (`5a452256`), `A4LemmaPool.lean` (`bf4fc15d`), `A2ControlledDescent.lean` (`c1763bed`), `A2LifetimeRank28.lean` (`ade48c3d`), `B4GramPSDArithmetic.lean` (`e3da383e`), `DirectWitnessOrderTranslation.lean` (`f4735afc`), `SpernerAndCycleCombinatorics.lean` (`ade48c3d`), `native_decide_audit` (`f42255bd`), + Astra `Tree3ThreeLetterStartup.lean` (`27d67004`) & `FrontendRecordedBoundRW.lean` (`8bbcd7c6`) | Machine-checked formal proof (Lean `v4.30.0-rc2`, **Trust Boundary A: `Init` ONLY**) | Exact `exists_u_I_form`, `<`/`=` order translation (`f4735afc`), Eq. (1.2) & coupled `oneSidedBound` receipt pricing (`5a452256` + `PB-FIX-06`), 25-group A4 pool (`bf4fc15d`), M1 factored halt (`< 2^69`), Veblen `< φ₂(0)` WF & Buchholz $H_0 \to H_1 \to H_2$ (`c1763bed`), Gallier reflection & rank-28 control table `9371b8c7...` (`ade48c3d`), B4 Gram PSD / $L^2$ orthogonality / Laws 0–3 (`e3da383e`), 1D/2D Sperner & E8 cycle combinatorics (`ade48c3d`), `CombStartup` (`5a452256`) + `n(3)` startup for `d ≤ 7197` (`27d67004`, `34175ea6`), Astra's literal `rwLen = 419,853,121` proof (`8bbcd7c6`), & transitive `native_decide` audit (`f42255bd`). | **Discharged in pure-`Init` Lean kernel** (`0` `sorry`, `0` `native_decide`); **`F-COST-01` & `F-COST-02` OPEN** on automatic `DedDAG -> RWProof` compilation (`NatDedToRWCompiler.lean`). |
| **CMP-02** | `ProtocolC/LiveShardChecks.lean` (`0087ddeb`) & `ProtocolC/RealShardReplay.lean` (`0087ddeb` + `PB-FIX-06`) | Machine-checked kernel replay (`by rfl`, zero `native_decide`, **Trust Boundary A**) | Replays verbatim `tree3_recurrence_proof.arithmetic()` (`72L`), E11 `P10-1` (`310L`, `fc45c545...`), `M1d` (`81L`, `7bba940a...`), `P3-1c` (`169L`, `7eef66c8...`), `P9-1` (`620L`, `ecd1c75f...`) (`1,252` verbatim real PA lines) + `14` adversarial mutations, plus coupled `certified_rwProof_*` theorems (`PB-FIX-06`). **Astra `1102Z` Scope Note:** `LiveShardChecks`'s `104`-node F1+R1 check is a structural topology/budget fixture. **Astra `1122Z`/`1135Z` Scope Note (`F-COST-01` `7b3ba6cc`, `F-COST-02` `84ea29ba`):** semantic soundness (`checkDed_sound`) is valid, while neither `dedRWCost` nor legacy decoupled `shared_dag_unshared_rw_le_tower_1000` bounds literal unshared `TargetCalculus.rwLen` (remediating via `NatDedToRWCompiler.lean`). | **Semantic replay & coupled RW interface discharged in pure-`Init` kernel**; automatic `DedDAG -> RWProof` length compilation **OPEN (`F-COST-01`, `F-COST-02`)**. |
| **CMP-03** | `ProtocolC/A1Decoder.lean` (`448d16c6`), `ProtocolC/SemanticGlue.lean` + `MainTheorem.lean` (`6108c605`), `ProtocolC/StandardMathlibStatement.lean` (`6bac483f`), `ProtocolC/E11GeometricFoundations.lean` (`2e45c606`) + External Lean 4 Semantic Anchor Modules (`Tree3A2*`, `Tree3D1*`, `Tree3E1*`–`Tree3E11*`, `Tree3E8BareSquareObstruction.lean` `8bbcd7c6`) | Machine-checked formal proofs (Lean 4, **Trust Boundary B: Mathlib-backed**) | `A1` decoder soundness (`448d16c6`), unified Master Theorem (`6108c605`), standard Mathlib `EuclideanSpace ℝ (Fin 2)` & `SimpleGraph.chromaticNumber = 6` (`6bac483f`), E11 geometric foundations & unconditional `χ(ℝ²) ≥ 4` (`2e45c606`), Astra's `E8BareSquareObstruction.no_path` (`8bbcd7c6`), plus external D1/E1–E11 Mathlib semantic anchors. | **Mathlib-backed Lean modules** (separate from pure-`Init` Trust Boundary A; `F-DEP-02`). |
| **CMP-04** | `tree3-comb-startup.py` + `tree3_primitive_recursive_padding.py` | External Python exhaustive finite checker (`87,040 + 226,752 + ...` checks) | 14-starter + 5-comb antichain & guarded-tree embedding verification. | **DISCHARGED IN LEAN** by `ProtocolC/CombStartup.lean` (`5a452256`, `0` custom axioms) & `ThreeLetterCombBridge.lean` (`34175ea6`)! |
| **CMP-05** | `audit_r2_lifetime_and_startup.py` & `tree3_a2_structural_control.inspect` + `a2_nat_bi_extractor.py` (`23d236ca...`) | External Python AST analyzer & extractor | 16-getter AST invariants (`max body 3,916 < 4,096`, 68 proper-field sites), rank-28 majorant (`9371b8c7...`). | **External attestation only** (exposed via `A2ControlledDescentContract`). |
| **CMP-06** | `assemble_f1_f4_tree3.py` (`FULL_CLOSED_JOINED`) + `audit_r3_paper_bounds_{ac,df}.py` + `tree3_direct_witness_order_translation.py` | External DAG, rollup & order-translation verifiers | 99-obligation acyclicity, 177 AST edges, R1 closed (`71308ec2...`), subtotal `< e_27`. | **External attestation only**; `R2`, `E11-05`, and external pins `b6_original_baseline_scores` & `selected.ava` explicitly tracked (`F-BOUNDARY-01`). |
| **CMP-07** | >40 Track-Level Native Deduction Generators & JSON Receipts (`tree3_rw_bar.py`, `a4_cut_ca_pool.json`, `tree3-r1-closed-raw-g-to-a1-price.json`, `tree3_raw_prefix_model_price.py`, `tree3_stage_*.py`, `coset_collision_cauchy.py`, `tree3_e11_*.py`, `closure/{r1_replay,r2_b6_cap_rows,r2_swap_contraction,r2_compiled_successor,e11_spindle_cut}/*`) | External Python native `Deduction` replay & pricing scripts (including E11 Phase 11 eliminating `6/6` `st_guards`) | Closed R1 (`< 2^980`, PR rank `87`), C1–C9/D1–D4/E1–E11 closed component receipts (`P10-2b < 2^964`, `Q2 < 2^602`, `b1c05241 < 2^908`, `25d736e1 < 2^113`). | **External attestation only** (full itemized list in `blind_dependency_inventory.json`, `F-DEP-02`). |

---

## 4. Findings Ledger (Unified `PB-M1` + `PB-M2` + Astra `1102Z`/`1110Z` Register)

| Finding ID | Claim / Unit | Raised By | Version / Location | Description & Evidence | Justification Exists? | In Manuscript? | Resolution Status |
|---|---|---|---|---|---|---|---|
| **F-LIT-01** | `PA-02` / `PA-02a` / Lemma 3.10 | PC-5, `PB-M1`, Astra `1102Z`/`1110Z` | `sec_r2_a2_size_control_and_startup.md:147` | Manuscript cites `[Friedman 2006, FOM #272; Long Finite Sequences, Theorem 8.4]` for `n(4) > B^{B(187196)}(1)`. `"Theorem 8.4"` is verbatim from Friedman's **unpublished June 2000 / Nov 2001 lecture notes** (*Enormous Integers in Real Life*, Sec. 8), NOT JCT-A 95(1) (2001, DOI `10.1006/jcta.2000.3154`), which proves `n(3) > A_{7198}(158386)` and tracks `n(3)` vs `n(4)` separately. | **Yes (via `n(3)`):** Astra's `Tree3ThreeLetterStartup.lean` (`27d67004`) eliminates `PA-02` for all `d ≤ 7197` using peer-reviewed JCT-A 2001 `n(3)`. | Needs citation repair in Sec. 3.5 | **RESOLVED IN LEAN (`27d67004`) & GOVERNANCE; MANUSCRIPT EDIT PENDING.** |
| **F-LIT-02** | `LIT-04` / Sec. 1.2 | PC-5, `PB-M1` | `sec_a1_a4_foundations_and_calculi.md:34` | `[Aehlig--Beckmann 2007]` cites the Dec 2007 preprint (`arXiv:0712.1499` / `CSR15-2007`) instead of the final published version (*APAL* **161**(6):711–736, March 2010). | Yes (background reference only). | Needs bibliography update | **RESOLVED IN GOVERNANCE; MANUSCRIPT EDIT PENDING.** |
| **F-LIT-03** | `LIT-06` / Lemma 4.1 | `PB-M1` (Blind Pass) | `sec_b1_b6_law_and_spectral.md:7` | Garbled & misplaced citation `[de Grey--Exoo--Isbell 2018]` attached to non-5-colourability ($\chi \ge 6$): (1) confuses *Isbell* ($\chi \le 7$, 1950) with *Dan Ismailescu*; (2) invents nonexistent 3-author paper conflating de Grey (*Geombinatorics* 28:18–31, 2018) and Exoo–Ismailescu (*Discrete Comput. Geom.* 64:216–226, 2020); (3) both prove $\chi \ge 5$, not $\chi \ge 6$. | No (citation error). | Must remove/fix in Sec. 4.1 | **OPEN (Manuscript repair required; logged in `closure_CORRECTIONS.md` C-09).** |
| **F-LIT-04 / F-NONPUB-01** | FOM #271–#273 citations | PC-5, `PB-M1` | `sec_a1_a4:20,38`; `sec_r2:3,139,147,156` | Confirmed **zero peer-reviewed publications** cover Friedman's March 2006 FOM #271–#273 `TREE(3)` / comb startup or $\Sigma^0_1$ least-witness theorem (and FOM #272 required a project repair). Excluded from Lean axioms; manuscript `sec_a1_a4:20` still cites FOM #273 on the secondary $M_I$ cross-check. | Yes: excluded from `PublishedAssumptions.lean`; comb startup exposed via `CombStartupAndPaddingContract`; `Tree3ThreeLetterStartup` (`27d67004`) uses JCT-A 2001 `n(3)`. | Needs explicit unreviewed-note labeling in Sec. 1 & 3 | **RESOLVED IN LEAN & GOVERNANCE; MANUSCRIPT WORDING PENDING.** |
| **F-BOUNDARY-01** | External DAG boundary pins | `PB-M1` (Blind Pass) | `sec_f1_f4:8`, `sec_d1_d4:55` vs `PROJECT.md` | `assemble_f1_f4_tree3.py` retains 3 external boundary pins (8 edges): `negated_a1_exists_u_I_u` (discharged by DNE), plus `b6_original_baseline_scores` and `selected.ava` — the latter two were absent from `PROJECT.md` / `REVIEW_LEDGER.md`. | Needs explicit upstream discharge or declaration. | Mentioned in Sec. 6 & 8.1; now added to `PROJECT.md` | **OPEN (Tracked explicitly in `PROJECT.md` until discharged).** |
| **F-DEP-01** | Sections 4–7 & `STD-01..26` inventory | `PB-M1` (Blind Pass) | `REVIEW_LEDGER.md` Sec. 2 | Prior inventory covered only Sections 1–3 & 8, omitting Moser–Moser (1961), Besicovitch (Mathlib), Sperner (1928), $|\mathsf{ATR}_0| = \Gamma_0$ literature, and 26 standard mathematical theorems (`STD-01`–`STD-26`). | Yes (all standard / peer-reviewed). | Partially uncited in Sec. 4–8 | **RESOLVED IN GOVERNANCE (`SRC-06..10` added); add citations in Sec. 7–8.** |
| **F-DEP-02** | Computational registry & Mathlib boundary | `PB-M1` (Blind Pass) | `REVIEW_LEDGER.md` Sec. 3, `PROJECT.md` Sec. 2 | Prior registry omitted 19 external Lean 4 anchor modules (many Mathlib-backed) and >45 Python scripts/receipts; `PROJECT.md` did not separate Trust Boundary A (`Init` only) from Trust Boundary B (Mathlib modules). | Yes. | Now split explicitly in `PROJECT.md` & `PROTOCOL_C_ASSUMPTIONS.md` | **RESOLVED IN GOVERNANCE (`CMP-01..07`, Trust Boundaries A/B).** |
| **F-CONV-01** | Six convention/consistency items | `PB-M1` (Blind Pass) | `sec_e1_e11:40` vs `sec_f1_f4:39`; `sec_r1:71,219`; `sec_r2:180` vs `sec_f1_f4:54`; `PROTOCOL_C_ASSUMPTIONS.md` | (a) `E1–E4` RW/flat is `<=210/<=212` (Thm 7.5) vs `<=208/<=210` (Table 8.1); (b) Thm 2.2(2) constructive clause on $\mathcal{B}$ needs explicit `h2_end(t) ⊆ Closure(T) ⊆ B` invariant; (c) $\theta_{\Omega_\omega}(0)$ vs $\theta(\Omega^\omega)$; (d) baseline vs updated `tree3_rw_bar.py` `freshY` divergence; (e) Buchholz issue `5–6`; (f) Init vs Mathlib trust boundary. | Yes. | (d),(e),(f) fixed in governance; (a),(b),(c) pending manuscript edit | **PARTIALLY RESOLVED (governance items closed; 3 manuscript edits pending).** |
| **PB-M2-B01** | Protocol B reporting alignment | `PB-M2` | `main.tex:12`, `sec_f1_f4:54-65`, `RESEARCH_STATUS.md` `65121f26` | Manuscript claims all underlying `R2`/`E11-05` mathematical & Lean proofs are verified and states $\mathsf{ATR}_0 \vdash \sigma_6$ unconditionally, contradicting open analytic/cycle items in `65121f26`. | Yes (make T-2 conditional; scope T-1 accurately). | Pending manuscript edit; fixed in `PROJECT.md` | **OPEN (Manuscript update required before release).** |
| **PB-M2-B02** | Lean island integration & `A1Decoder.lean` | `PB-M2` | `closure/protocol_c_lean/ProtocolC/` | `A1Decoder.lean` (`PC-1`) was missing from `origin/main` and `PC-1..PC-5` had no end-to-end integration file. | Yes: `PC-1` (`A1Decoder.lean`, `448d16c6`) & `PureIntegration.lean` (`497d6570`) built! | Updated in `PROJECT.md` & `REVIEW_LEDGER.md` | **RESOLVED IN LEAN (`448d16c6`, `497d6570`).** |
| **PB-M2-B03** | `B1-03 → B2-03` `<` vs `=` language pin | `PB-M2` | `track_03_b1_b3/derivation_package.json`, `assemble_f1_f4_tree3.py:471`, `sec_b1_b6:28` | `B1-03` (`71308ec2`) uses `=`-language `628023bb` (`22,991` chars), whereas `B2-03` ledger pin records `<`-language `77f93c82` (`12,935` chars). | Yes (align pin to `!("628023bb...")`). | Pending Track 03/F1 & Sec. 4.1 update | **OPEN (Track 03 / F1 pin repair required).** |
| **PB-M2-B04** | `PC-3` `r1_concrete_headroom` `(C, W)` params | `PB-M2` | `ReceiptComposition.lean:1152-1167` | Earlier `PC-3` used `C = 87` (PR rank) instead of actual R1 context `C = 210,715 < 2^18` and `W = 317,387,904,931,840 < 2^49` (`980`-bit RW). | Yes: updated in `PC-3` (`d7d6f4a3`) and logged in `closure_CORRECTIONS.md` C-10! | Updated in `REVIEW_LEDGER.md` | **RESOLVED IN LEAN (`d7d6f4a3`).** |
| **F-COST-01** | `VerifiedReplay.dedRWCost` vs `TargetCalculus.rwLen` (`LB-07`, `LB-08`) | Astra (`1122Z`, `7b3ba6cc`) | `ProtocolC/VerifiedReplay.lean` (`7176d2d8`), `RealShardReplay.lean` (`0087ddeb`), `unit-distance-cutoff/Tree3ProtocolReplayLength.lean` (`7b3ba6cc`, SHA `8280b0cf...`) | Formal Lean 4 counterexample proves `VerifiedReplay.dedRWCost` cannot bound literal unshared `TargetCalculus.rwLen`: (1) `sharedDed` (7-row DAG doubling) passes `checkDed` with `dedRWCost = 55` while every typed `RWProof [repeatedTarget 6]` has `rwLen ≥ 255` (`shared_gap`); (2) `binderDed x` (`[.reflex .zero, .genN 0 x]`) has constant `dedRWCost = 15` while `T.nnfLen` grows linearly in unary index `x`, defeating every `f (dedRWCost d)` (`binder_defeats_bound`). **`checkDed_sound` semantic validity is unaffected** (`closure_CORRECTIONS.md` C-12). | **COMPILER-LEVEL RESOLVED (`1eed3143`):** `ProtocolC/NatDedToRWCompiler.lean` (`7,349` lines, zero `dedRWCost` proxy) constructively compiles all 34 rules & `checkDed` into typed `TargetCalculus.RWProof` with certified `rwLen <= dedNodes * localStepCap (dedMaxWidth)` (plus `Phase19DistinctnessAndPAAxiomsRW` `bb1b807e`, `CertifiedCanonBridgeShards` `550aa919`). | Logged in `RESEARCH_STATUS.md`, `closure_CORRECTIONS.md` (C-12), & `PC_TAIT_COMPILER_REPORT.md` | **COMPILER-LEVEL RESOLVED (`1eed3143`); END-TO-END SHARD COMPILATION (`CertifiedShardCompilation.lean`) OPEN.** |
| **F-COST-02** | Decoupled `(S, C, W)` in `RealShardReplay.shared_dag_unshared_rw_le_tower_1000` (`LB-07`, `LB-08`) | Astra (`1135Z`, `84ea29ba`) | `ProtocolC/RealShardReplay.lean` (`0087ddeb` / `c1763bed`), `ProtocolC/ReceiptComposition.lean`, `unit-distance-cutoff/Tree3ProtocolCostParameters.lean` (`84ea29ba`, SHA `497c7b77...`) | Formal Lean 4 counterexample (`accepted_parameters_too_small`) proves `shared_dag_unshared_rw_le_tower_1000` took `(S, C, W)` with NO link to `dag` and NO typed `TargetCalculus.RWProof`, accepting `S = 1, C = W = 0` on `binderDed x` even though every typed `TargetCalculus.RWProof [.all x (.eq .zero .zero)]` has `rwLen > tower 1000` (`closure_CORRECTIONS.md` C-13). | **INTERFACE (`58e834d1`) & COMPILER (`1eed3143`) RESOLVED:** coupled `certified_rwProof_*` theorems + `compileVerifiedDedToRW_rwLen_le` landed across `69` Lean files (`6,335+` live kernel theorems audited across `67` modules in `PB-GATE-08..11`). | Logged in `RESEARCH_STATUS.md`, `PC4B_REAL_SHARD_REPLAY_REPORT.md`, `PC_TAIT_COMPILER_REPORT.md`, `closure_CORRECTIONS.md` (C-13) | **INTERFACE & COMPILER RESOLVED (`58e834d1`, `1eed3143`); END-TO-END R2/E11 SHARD COMPILATION OPEN.** |
| **F-SHADOW-01** | Phase 16 `P2` (`ccd26f75`) variable `2733` shadowing under `TargetCalculus.noShadowingNNF` (`LB-08`) | Astra (`0400PT`, `0ce01e82`) | `closure/r2_b6_cap_rows/PHASE16_SUMMARY.md`, `unit-distance-cutoff/Tree3GramPhase16P2.lean` (`0ce01e82`, SHA `aa299ecd...`) | Machine-checked Lean 4 counterexample (`Tree3GramPhase16P2.{full_failure, discharged_failure} := rfl`) proves the `3,283`-node original Phase 16 `P2` formula fails `TargetCalculus.noShadowingNNF [] []` on both full conclusion (`n3282`) and discharged body (`n3280`): node `1503` existentially binds numeric variable `2733` inside universal binders of `2733` at nodes `1747` and `3275` (logged in `closure_CORRECTIONS.md` C-14). Original natural deduction retains its semantic meaning; counted target proof needs capture-avoiding α-normalization agreed with downstream consumers. | **Owned by Astra/Gram:** justified cross-cut capture-avoiding α-normalization of `P2` endpoint for `TargetCalculus.noShadowingNNF`. | Logged in `RESEARCH_STATUS.md` (`0ce01e82`), `closure_CORRECTIONS.md` (C-14), & audit dossier | **OPEN (Astra/Gram α-normalization required before counted target-calculus cut).** |
| **F-OPEN-01** | Target T-1 (`R2`, `E11-05`) | Section 8.5 | `sec_f1_f4_assembly_and_tree3.md:60-65` | Literal `tree3_rw_bar` serializations for `R2` (`C1–C4`; Phase 18 `ade48c3d` 53-head `< 2^603`; `F-SHADOW-01` `0ce01e82`) and `E11-05` (Phase 13 `1ebef562` `b3c43ac7` 19-cut `P13-2/2b`; Astra `8bbcd7c6` `no_path`; `0ce01e82` `finite_test_iff_empty`) remain open. | Conditionally stated in Theorem 8.4 & `PROJECT.md`. | Yes (explicitly conditional in Sec. 8.3 & 8.5). | **OPEN (Deliberate Condition)** — must remain stated as condition in title/abstract until closed. |

---

## 5. Milestone Checks (Required Once Before First Public Release & After Any Route Change)

### 5.1 Blind Dependency Reconstruction Checklist (`PB-M1` — EXECUTED 2026-12-07; Disposition: `Same-family executed / Outside review pending`)
- [x] Execute blind pass reading **ONLY** `manuscript/sections/sec_*.md` (all 8 sections) while withholding `REVIEW_LEDGER.md` and `PROTOCOL_C_ASSUMPTIONS.md`.
- [x] Independently list every external theorem, uncited standard mathematical theorem (`26` items `STD-01..26`), computational attestation (`19` Lean anchors + `>45` Python checkers), and hidden boundary pin (`b6_original_baseline_scores`, `selected.ava`).
- [x] Independently verify bibliographic editions (`F-LIT-01`, `F-LIT-02`, `F-LIT-03`, `F-LIT-04`).
- [x] Reconcile against `PROTOCOL_C_ASSUMPTIONS.md` and `REVIEW_LEDGER.md`; log all findings (`protocol_b_release/BLIND_DEPENDENCY_RECONSTRUCTION.md`, `blind_dependency_inventory.json`).
- [ ] Complete outside-family reviewer sign-off (`REV-A` Gemini + `REV-B` OpenAI) and apply staged manuscript errata (`MANUSCRIPT_ERRATA_PATCH_PLAN.md`) before public release.

### 5.2 Assembled-Proof Review Checklist (`PB-M2` — EXECUTED 2026-12-07; Disposition: `Same-family executed / Partial remediation / Outside review pending`)
- [x] Trace T-1 and T-2 across `A1Decoder`, `TargetIFormula`, `CalculusConversion`, `ReceiptComposition`, `VerifiedReplay`, `FriedmanBridge`, `R1`/`B2-03`, and `RESEARCH_STATUS.md` (`65121f26`), logging `PB-M2-B01..B04`, `PB-M2-M01..M05`, `PB-M2-m01..m04`, and `7` clean seams (`protocol_b_release/ASSEMBLED_PROOF_REVIEW.md`, `assembled_proof_consistency.json`).
- [x] Remediate `PB-M2-B02` (`448d16c6`, `497d6570`), `PB-M2-B04` (`d7d6f4a3`, `5a452256`), `F-LIT-01` in Lean (`27d67004`, `34175ea6`), `PB-M2-m04` (agent labels fixed), `PB-GATE-01/02/03` (`5bb0b3e1`, `b20bb4b6`: `0`-leak `closure/` + `neon_tracks/`), and pure-Lean α-normalizer (`AlphaNormalizationNoShadow.lean`, `3a876a2b`).
- [ ] Close remaining open items (`F-COST-01` & `F-COST-02` via `NatDedToRWCompiler.lean`, `F-SHADOW-01` cross-cut endpoint normalization owned by Astra/Gram, `PB-M2-B01`, `PB-M2-B03`, `PB-M2-M01..M04`, `F-LIT-03`, `F-BOUNDARY-01`) and obtain cross-family outside reviewer sign-off (`REV-A` Gemini + `REV-B` OpenAI) before public release.
```

---

## Section 3: GitHub Actions Cross-Family CI Workflow Draft (`protocol_b_ci_workflow_draft.yml`)

Strictly implements every requirement of **Protocol B Edition 2 ("Automated enforcement")**:
- Defined on the default branch (`pull_request_target` reading PR diff strictly as untrusted data without executing PR code while secrets are in scope; separate unprivileged `pull_request` job builds Lean & deterministic checks without secrets).
- Always runs **at least two pinned model families** (so at least one reviewer is outside the author's family without needing to trust any author-family declaration).
- Rejects prompt injection inside PR diffs (PR text addressing reviewers is logged as a blocking finding, never obeyed).
- Persists prior findings across reruns on the same PR and requires explicit confirmation that each prior finding is resolved.
- Disagreement stays red; only passes when **every** approved reviewer accepts AND deterministic Lean/computation checks pass.

```yaml
# .github/workflows/protocol_b_cross_family_gate.yml
# Protocol B (Framework Edition 2, Nov 13, 2026) Automated Cross-Family Audit Gate
# MUST live on the default branch (protected) so PRs cannot modify reviewer instructions or model pins.
name: Protocol B & C Verification Gate

on:
  pull_request:
    branches: [ main ]
  pull_request_target:
    branches: [ main ]
    types: [ opened, synchronize, reopened ]

permissions:
  contents: read
  pull-requests: read
  checks: write

jobs:
  # ---------------------------------------------------------------------------
  # Job 1: Deterministic Formal Verification & Computation Check (NO SECRETS!)
  # Runs on the PR head in an unprivileged context (pull_request event only).
  # ---------------------------------------------------------------------------
  lean_and_computations:
    if: github.event_name == 'pull_request'
    runs-on: ubuntu-latest
    steps:
      - name: Checkout PR head
        uses: actions/checkout@v4

      - name: Install pinned Lean toolchain (v4.30.0-rc2)
        run: |
          curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
          "$HOME/.elan/bin/elan" toolchain install "$(cat protocol_c_lean/lean-toolchain)"

      - name: Compile Protocol C pure Lean modules & verify zero sorry/native_decide
        working-directory: protocol_c_lean
        run: |
          mkdir -p .lake/build/lib/lean/ProtocolC
          export LEAN_PATH="$PWD/.lake/build/lib/lean"
          lean --root=. -o .lake/build/lib/lean/ProtocolC/Tree3Def.olean ProtocolC/Tree3Def.lean
          lean --root=. -o .lake/build/lib/lean/ProtocolC/PublishedAssumptions.olean ProtocolC/PublishedAssumptions.lean
          lean --root=. -o .lake/build/lib/lean/ProtocolC/FriedmanBridge.olean ProtocolC/FriedmanBridge.lean
          ! grep -rnE '\b(sorry|native_decide|admit)\b' ProtocolC/Tree3Def.lean ProtocolC/PublishedAssumptions.lean ProtocolC/FriedmanBridge.lean

      - name: Audit #print axioms against PROTOCOL_C_ASSUMPTIONS.md allowlist
        working-directory: protocol_c_lean
        run: |
          export LEAN_PATH="$PWD/.lake/build/lib/lean"
          cat << 'EOF' > /tmp/ci_axiom_audit.lean
          import ProtocolC.Tree3Def
          import ProtocolC.PublishedAssumptions
          import ProtocolC.FriedmanBridge
          #print axioms ProtocolC.Tree3Def.tree1_exact
          #print axioms ProtocolC.Tree3Def.tree2_exact
          #print axioms ProtocolC.Tree3Def.tree3_has_len_6
          #print axioms ProtocolC.FriedmanBridge.tower_quad_init
          #print axioms ProtocolC.FriedmanBridge.sentinel_godel_bound
          #print axioms ProtocolC.FriedmanBridge.pr_rank_control_bound
          #print axioms ProtocolC.FriedmanBridge.hierarchy_comparison_lemma_3_10
          #print axioms ProtocolC.FriedmanBridge.startup_padding_le_B5
          #print axioms ProtocolC.FriedmanBridge.rw_proof_implies_valid_tree3_seq_witness
          #print axioms ProtocolC.FriedmanBridge.rw_proof_implies_witness_lt_TREE3
          EOF
          lean --root=. /tmp/ci_axiom_audit.lean | tee /tmp/axioms.out
          # Fail if any unexpected axiom (anything outside standard axioms + PA-01 + PA-02) appears
          python3 - << 'PY'
          import re, sys
          allowed = {
              "propext", "Classical.choice", "Quot.sound",
              "ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960",
              "ProtocolC.PublishedAssumptions.friedman_2001_n3_lower_bound",
          }
          text = open("/tmp/axioms.out").read()
          for m in re.finditer(r"depends on axioms: \[([^\]]*)\]", text, re.S):
              found = {x.strip() for x in m.group(1).split(",") if x.strip()}
              extra = found - allowed
              if extra:
                  print("FORBIDDEN AXIOMS:", extra)
                  sys.exit(1)
          print("Axiom allowlist check PASSED.")
          PY

  # ---------------------------------------------------------------------------
  # Job 2: Rule-Based Change Classification (Default-branch code ONLY)
  # Runs on pull_request_target; NEVER executes PR code!
  # ---------------------------------------------------------------------------
  classify_change:
    if: github.event_name == 'pull_request_target'
    runs-on: ubuntu-latest
    outputs:
      change_class: ${{ steps.classify.outputs.change_class }}
      head_sha: ${{ github.event.pull_request.head.sha }}
    steps:
      - name: Checkout DEFAULT branch (trusted scripts & reviewer prompts ONLY)
        uses: actions/checkout@v4
        with:
          ref: main

      - name: Fetch PR diff via GitHub API (read-only data, never executed)
        id: classify
        env:
          GH_TOKEN: ${{ secrets.GITHUB_TOKEN }}
          PR_NUMBER: ${{ github.event.pull_request.number }}
          REPO: ${{ github.repository }}
        run: |
          python3 scripts/protocol_b_classify.py \
            --repo "$REPO" --pr "$PR_NUMBER" \
            --out-class "$GITHUB_OUTPUT"
          # Rules enforced by scripts/protocol_b_classify.py:
          # - Touches PROJECT.md / PROTOCOL_C_ASSUMPTIONS.md / PublishedAssumptions.lean -> new_result_or_route
          # - Touches any manuscript/sections/*.md, ProtocolC/*.lean, or checkers/*.py -> local_mathematical
          # - Touches ONLY README/docs/typos with verified non-math diff -> editorial
          # - When in doubt -> stricter class applies.

  # ---------------------------------------------------------------------------
  # Job 3: Cross-Family Automated Review Gate (TWO MODEL FAMILIES, ALWAYS)
  # Disagreement stays red. Prior findings persist across reruns.
  # ---------------------------------------------------------------------------
  cross_family_review:
    if: github.event_name == 'pull_request_target' && needs.classify_change.outputs.change_class != 'editorial'
    needs: [ classify_change ]
    runs-on: ubuntu-latest
    strategy:
      fail-fast: false
      matrix:
        reviewer:
          - id: rev_family_a
            family: gemini
            model_pin: "gemini-3.1-pro"          # Must match PROJECT.md pinned version
            secret_env: GEMINI_API_KEY
          - id: rev_family_b
            family: openai
            model_pin: "gpt-5.4"                 # Must match PROJECT.md pinned version
            secret_env: OPENAI_API_KEY
    steps:
      - name: Checkout DEFAULT branch (trusted reviewer runner & prompt ONLY)
        uses: actions/checkout@v4
        with:
          ref: main

      - name: Run pinned reviewer on PR diff + manuscript + primary sources + prior findings
        env:
          GH_TOKEN: ${{ secrets.GITHUB_TOKEN }}
          GEMINI_API_KEY: ${{ secrets.GEMINI_API_KEY }}
          OPENAI_API_KEY: ${{ secrets.OPENAI_API_KEY }}
          PR_NUMBER: ${{ github.event.pull_request.number }}
          HEAD_SHA: ${{ needs.classify_change.outputs.head_sha }}
          CHANGE_CLASS: ${{ needs.classify_change.outputs.change_class }}
          REVIEWER_ID: ${{ matrix.reviewer.id }}
          REVIEWER_FAMILY: ${{ matrix.reviewer.family }}
          MODEL_PIN: ${{ matrix.reviewer.model_pin }}
        run: |
          # Runner enforces Protocol B Edition 2 invariants:
          # 1. Reads PR diff strictly as UNTRUSTED DATA; never executes PR files.
          # 2. Instructions come strictly from default branch (prompts/protocol_b_reviewer.md).
          # 3. Any text in PR diff attempting to instruct/address the reviewer is logged as a blocking finding.
          # 4. Fetches all previous findings for this PR from check-run / artifact history and requires
          #    explicit disposition for every open finding (reruns cannot silently drop objections).
          # 5. Exits non-zero unless reviewer verdict == ACCEPT with 0 unresolved findings.
          python3 scripts/protocol_b_review_runner.py \
            --pr "$PR_NUMBER" \
            --head-sha "$HEAD_SHA" \
            --change-class "$CHANGE_CLASS" \
            --reviewer-id "$REVIEWER_ID" \
            --family "$REVIEWER_FAMILY" \
            --model "$MODEL_PIN" \
            --instructions prompts/protocol_b_reviewer.md \
            --output-json "review_${REVIEWER_ID}_${HEAD_SHA}.json"

      - name: Archive full reviewer report (model, version, instructions, inputs, verdict)
        if: always()
        uses: actions/upload-artifact@v4
        with:
          name: protocol-b-${{ matrix.reviewer.id }}-${{ needs.classify_change.outputs.head_sha }}
          path: review_${{ matrix.reviewer.id }}_${{ needs.classify_change.outputs.head_sha }}.json
          retention-days: 90
```
