# Closure Dependency Graph (`closure/` $\leftrightarrow$ `unit-distance-cutoff/` $\leftrightarrow$ `protocol_c_lean/`)

This document records the exact, machine-verified dependency graph connecting Neon's `closure/` proof shards, Astra's read-only `unit-distance-cutoff/` heads, and the `closure/protocol_c_lean/` Lean `v4.30.0-rc2` formalization. Every cross-boundary cut edge is verified by exact formula AST SHA-256 match (never by informal filename correspondence).

> **Honesty Boundary:** Dashed/labeled open boundaries mark genuine mathematical or serialization premises that remain open as of December 7, 2026. No closed cut below discharges an open upstream premise without explicitly stating it as an antecedent.

---

## 1. High-Level Architecture Diagram

```mermaid
flowchart TD
    subgraph UDC["unit-distance-cutoff/ (Astra Verified Heads, Read-Only)"]
        R1_ASTRA["R1 Closed Cut 71308ec2<br/>G_raw -> exists u I(u) (< 2^980)"]
        B6_LEDGER["2bc122ef Cap Ledger (< 2^511)<br/>+ 4e4a6b34, ff1ee4c6, 3a9e6ad2"]
        B6_RECV["a2c42d9b Receiver<br/>+ 32a6065f 5-Actual Optimizer<br/>+ 95347087 geometry-join (C, O)"]
        SPARSE_ALG["cfccadec times_simple (< 2^588)<br/>+ 728820df word-algebra (< 2^593)"]
        RECT_VAL["c203a884 psd_pairs Z-table (< 2^565)"]
        B0A3["b0a3e1fb Projection Head (< 2^695)<br/>+ 50032234 B4 Gram PSD (< 2^326)"]
        FRONT_5A["5aba6e80 Tag-7 Frontend Route<br/>+ bf6225dc 6 Comparison Sites"]
        E11_PACK["7ea9d68d / 08ae60bf Packing Cut<br/>+ 3c1a9573 Mask Tail (< 2^696)<br/>+ f0f1e5c0 Shared Bucket (< 2^614)<br/>+ 4ae7a5d9 / 3bee8883 Survey"]
        E11_487["487ca603 Common-Path Cut (< 2^554)<br/>+ d51a24d4 11 Edge Norms (< 2^459)"]
    end

    subgraph CLOSURE["closure/ (Neon Native Deduction Shards)"]
        R1_REP["r1_replay/<br/>Independent Replay & PR-Rank 87<br/>(CLOSED)"]
        R2_B6["r2_b6_cap_rows/ Phases 1-17<br/>G1/G2 -> M2 -> N2 -> P2 -> Q2 (< 2^602)"]
        R2_SWAP["r2_swap_contraction/ Phases 1-3<br/>57cc3bf3 -> P3-5 c8a18f89 (< 2^696)"]
        R2_JOIN["r2_joining_pairing/ Phases 1-3B<br/>B2 34a974e4 (< 2^696)"]
        R2_RECT["r2_compiled_rect/<br/>scale_simple + C_op + R_op<br/>1022b5e4 (< 2^621)"]
        R2_SUCC["r2_compiled_successor/ Phases 1-5<br/>42/42 Calls 29134785 (< 2^789)<br/>Handoff c91fee61 (< 2^644)"]
        E11_SPIN["e11_spindle_cut/ Phases 1-10<br/>P7-2 -> P8-2 -> P9-2 -> P10-2/2b (< 2^964)"]
        E11_DEF["e11_edge_defects/<br/>11 Strict Defect Bounds (< 2^599)"]
    end

    subgraph LEAN["closure/protocol_c_lean/ (Lean v4.30.0-rc2, Init Only)"]
        PC2["TargetCalculus + TargetIFormula<br/>exists u I(u) = 628023bb (22,991 B)"]
        PC3["CalculusConversion + ReceiptComposition<br/>A3/A4, Lemma 8.2, DAG Soundness"]
        PC4["VerifiedReplay + LiveShardChecks<br/>Kernel rfl Replay (P10-1, 104-node DAG)"]
        PC5["Tree3Def + PublishedAssumptions + FriedmanBridge<br/>PA-01 Kruskal, PA-02 Friedman -> u < TREE(3)"]
    end

    R1_ASTRA --> R1_REP
    B6_LEDGER --> R2_B6
    B6_RECV --> R2_B6
    R2_B6 -->|"ede43666 / 86e63757 / e924a8fa (< 2^724)"| B6_RECV
    B0A3 --> R2_JOIN
    B0A3 --> R2_SWAP
    B6_LEDGER --> R2_SWAP
    R2_JOIN --> R2_SWAP
    SPARSE_ALG --> R2_RECT
    RECT_VAL --> R2_RECT
    FRONT_5A --> R2_SUCC
    E11_PACK --> E11_SPIN
    E11_487 --> E11_SPIN
    E11_487 --> E11_DEF
    E11_DEF --> E11_SPIN

    R1_REP --> PC4
    E11_SPIN -->|"P10-1 fc45c545 (310L verbatim)"| PC4
    PC2 --> PC3
    PC2 --> PC5
    PC3 --> PC5
    PC4 --> PC5
```

---

## 2. Exact Machine-Verified Cross-Boundary Edges

### 2.1 R1 Closure Chain (`r1_replay/` $\leftrightarrow$ `unit-distance-cutoff/`)

| Consumer | Upstream Supplier Head (`unit-distance-cutoff/`) | Verified SHA-256 (16) | Exact Relation |
|---|---|---|---|
| `r1_replay/run_rollup_and_audit.py` | `tree3-raw-possible-all-axes-closed-price.json` | `822b65c914b68106` | 20 upstream suppliers (`1,514,856,505,084` seqs) |
| `r1_replay/run_rollup_and_audit.py` | `tree3-r1-audited-axis-price.json` | `ec58b359f3123879` | 13 downstream + wrapper (`1,395,094,174,083` seqs) |
| `r1_replay/run_rollup_and_audit.py` | `tree3-r1-closed-raw-g-to-a1-head.json` | `7639fced319a4540` (file) / `71308ec2f3ac7f90` (AST) | Bit-for-bit match to Track 03 `B1-03` consequent (`1,024,870` B) |
| `r1_replay/audit_r1_pr_ranks_fast.py` | Bernstein/Horner/Reader PR catalogues (582 JSONs) | `r1_pr_rank_scan.json` | Exact PR rank = `87` (`0` refs to `tree3-r1-original-*`) |

### 2.2 R2 / B6 Cap Rows & Optimizer Carrier Chain (`r2_b6_cap_rows/` $\leftrightarrow$ `unit-distance-cutoff/`)

| Consumer (Phase) | Upstream Supplier(s) | Verified SHA-256 (16) | Discharged / Exposed Interface |
|---|---|---|---|
| `r2_b6_cap_rows` Phase 7B `G2` (`5f4e8f22...`) | Astra `2bc122ef`, `4e4a6b34`, `ff1ee4c6`, `3a9e6ad2` + `G1` (`40eb31cf...`) + Phase 4B/7 cores | `2bc122efddd2436c`, `40eb31cffae2d698` | Eliminates `sh' <= sh`; discharges `2bc122ef`'s `individual` antecedent by pure MP (`< 2^566`) |
| Phase 8–12 (`H2` $\to$ `I3` $\to$ `J2` $\to$ `K2` $\to$ `L2`) | Cumulative 15 $\to$ 20 $\to$ 23 $\to$ 26 $\to$ 31 heads + `3a42e390` bounded coding | `0cada2b5412b3db8` (`L2`) | Discharges `rank_affine`, `80479dd4`, 12 score-bank eqs, and auxiliary-carrier `f8d5f8fa` (`< 2^581`) |
| Phase 13 `M2` (`5ad97c45...`) | 35 heads (adds `106/107/195` base/score discharge onto `L2`) | `5ad97c45a3dc5e57` | Eliminates `3e25edd0`, preserving all 74 inherited columns (`< 2^581`) |
| Phase 15 `N2` (`9c516e4e...`) | 36 heads: `M2` + Astra `a2c42d9b` receiver | `9c516e4e52160e8f` | Consumes `a2c42d9b` inside `M2`; exposes `107`/`195` witnesses (`< 2^602`) |
| Phase 16 `P2` (`ccd26f75...`) | 37 heads: `P1` (`3f040b50...`) + `N2` + upstream `O` (`95347087` / `e1862640`) | `ccd26f752756f889` | Splices `O[106, 156]` onto `V21`/`V23` while preserving all other cols from `E` (`< 2^602`) |
| **Reverse Consumption by Astra** | Neon Phase 16 `P2` (`ccd26f75...`) $\to$ Astra `ede43666...` $\to$ `86e63757...` $\to$ `e924a8fa...` | `e924a8fa7c5f334b` | Astra attaches `P2` into both sign branches (`< 2^724`) and physical source model (`< 2^736`) |
| Phase 17 `Q2` (`d812e55e...`) | 38 heads: `Q1` (`6ae53d3b...`) + `P1` + `N2` + `geometry-join` (`95347087`) | `d812e55e11da8960` | Reindexes authentic `C[25]->110`, `C[36]->177`, totality-only `C[20]->84`, conditional `E_187->187` (`< 2^602`) |

### 2.3 R2 Swap, Joining, Rectangle Operator & Compiled Successor Chains

| Consumer | Upstream Supplier(s) | Verified SHA-256 (16) | Exact Cut Role |
|---|---|---|---|
| `r2_joining_pairing` `B2` (`34a974e4...`) | Astra `b0a3e1fb...` (`< 2^695`) + `B1` (`3a3c1bb2...`) | `b0a3e1fbd18d8e19` | Actual MP consumer expecting `approx_optimizer_law` (`< 2^696`) |
| `r2_swap_contraction` `P3-5` (`c8a18f89...`) | Astra `2bc122ef` + B4 `50032234` + Phase 2 `57cc3bf3` + `P3-1a..P3-2c` + `B2` `34a974e4` | `c8a18f897d0ccab0` | Fires `r.apply(b2_clause, built_opt)` directly into `34a974e4` $\to$ `b0a3e1fb` (`< 2^696`) |
| `r2_compiled_rect` `outer-scan` (`2aa5da67...`) | Astra `cfccadecd182` (`I, O`), `11681f07`, `6d78a3c0`, `ebe35366` + `34f76ec2` (`S`) | `2aa5da67e047c73f` | Constructs `A` (verbatim `astra_append_graph`), `S`, `C_op`, `R_op` (`< 2^612`) |
| `r2_compiled_rect` `outer-correctness` (`1022b5e4...`) | Astra `ab64224d`, `728820df`, `d5191b04`, `ce02e889`, `6d78a3c0` + psd_pairs `c203a884` + `aed22869`, `8521cd09`, `2aa5da67` | `1022b5e402566b02` | Proves `C_op` soundness + exact `R_op` $\equiv$ `Z_{V_U, T_proj}` equivalence (`< 2^621`) |
| `r2_compiled_successor` `all-21-calls` (`29134785...`) | Astra `5aba6e80` (Tag-7 frontend) + Stationary `bf6225dc` (6 sites) + 6 `successor_bit` arithmetic routines | `291347857ea02c2d` | Discharges all `42/42` mode-specific call-site contracts on `5aba6e80` (`< 2^789`) |
| `r2_compiled_successor` `handoff` (`c91fee61...`) | Astra `02b7e309`, `0918e69a`, `c6f43734`, `910cc177`/`433801a4` + Phase 4 `a2e5788f` | `c91fee612d192a8f` | Connects certified `PC 323675 -> PC 234564` into Phase 4 `H1`/`H2` (`< 2^644`) |

### 2.4 E11-05 Spindle Cut & Edge Defects Chain (`e11_spindle_cut/`, `e11_edge_defects/` $\leftrightarrow$ `unit-distance-cutoff/`)

| Consumer | Upstream Supplier(s) | Verified SHA-256 (16) | Discharged / Remaining Boundary |
|---|---|---|---|
| `e11_edge_defects` `theorem_c2` (`fac0a159...`) | Astra `d51a24d4` (11 edge norms, `< 2^459`) + `89788ad7` coded mesh | `fac0a159271292eb` | Converts all 11 exact squared edge lengths to public enclosure inequalities (`< 2^599`) |
| `e11_spindle_cut` `P6-1` + `P6-2` + `P6-4` | Astra `3bee8883` (`< 2^540`) + `tree3_spindle_cover_image` | `55cfaf9238f95b65`, `9057e82bf840b520` | Eliminates `image` (`e1695d3d`) & 18-flag `truth` (`fcc9179e`); lifts `Bad_sep` bottleneck (`< 2^585`) |
| `e11_spindle_cut` `P7-1` + `P7-2` (`9ae4a49c...`) | Archived `family` (`f515964a`) + `transport` (`9fb17ae1`) + `P6-3c` (`a4de8cf1`) | `9ae4a49cf5156b02` | Eliminates all `187/187` `stock_survey` clauses on disjoint `V(30)` (`< 2^606`) |
| `e11_spindle_cut` `P8-1b` + `P8-2` (`eb96edc1...`) | `P7-2` + Angular `f0f1e5c0` (`< 2^614`) + `1ffcc8ec` (`< 2^476`) + `P8-0` (`56d8d14b`) + `7ea9d68d` + `4ae7a5d9` | `eb96edc1e5b8de63` | Eliminates all `189/189` survey-bank clauses, all 18 flag inclusions, and `Bad_sep`; 13-cut to `0=1` (`< 2^964`) |
| `e11_spindle_cut` `P9-2` | `P8-2` + `4a7d6eed` (`< 2^422`) + `3c1a9573` (`< 2^696`) + `640e8d6d` (`< 2^674`) | `ecd1c75f7777af3f` (`P9-1`) | 16-cut physical side-match & D4 birth-counter join (`< 2^964`) |
| `e11_spindle_cut` `P10-1b`, `P10-2`, `P10-2b` | `P9-2` + `9764edaf` + `42b212ed` + `08ae60bf` (`< 2^718`) + `P10-1` (`fc45c545`) | `68b3c3f79417a6bc`, `f0694ddc1f4b0560` | Connects all `458/458` antecedents of `3c1a9573` onto `V3`; discharges `5/6` `st_guards` (`< 2^964`); leaves `MISS-1`..`MISS-5` open |

### 2.5 Protocol C Lean 4 Internal Module Graph (`closure/protocol_c_lean/`, `50+` Modules Verified Acyclic by `verify_lean_suite.py`)

Every `.lean` module under `closure/protocol_c_lean/ProtocolC/` is partitioned deterministically by `verify_lean_suite.py` (`--list-topo`, Kahn's topological sort, `0` import cycles) into **Trust Boundary A (Pure `Init` transitive closure)** and **Trust Boundary B (`Mathlib`, direct or transitive)**:

| Lean Module Cluster | Trust Boundary | External Axioms Used | Consumed Upstream / Downstream Role |
|---|---|---|---|
| `TargetCalculus`, `TargetIFormula`, `TargetFormulaSHA256Full` (`e9f0ee16`), `DirectWitnessOrderTranslation` (`f4735afc`), `FirstOrderSyntaxAndSubstitution` (`e213c24d`), `AlphaNormalizationNoShadow` (`3a876a2b`), `AlphaNormProofLifting` (`fb0bb871`) | **A (`Init`)** | Standard only | Formal target calculus (`NatDed`, `RWProof`, `checkDomain`), bit-for-bit `exists u I(u)` + kernel SHA-256 (`628023bb`/`3d7ade98`/`9371b8c7`), `<`/`=` order translation, and decidable capture-avoiding α-normalization + `RWProof` cut-gluing (`F-SHADOW-01` / `15de5e55`) |
| `CalculusConversion`, `ReceiptComposition` (`58e834d1`), `VerifiedReplay`, `LiveShardChecks`, `RealShardReplay` (`58e834d1`), `ObligationDAG99`, `SHA256Cert`, `AuditManifestCert`, `A4LemmaPool`, `M1FactoredHalt` | **A (`Init`)** | Standard only | Eq. (1.2), coupled `certified_rwProof_*` bounds (`PB-FIX-06`), `1,252`-line verbatim `rfl` replay, 99-obligation DAG, 25-group A4 pool, and M1 `< 2^69` halt |
| `A2ControlledDescent` (`c1763bed`), `A2LifetimeRank28` (`ade48c3d`), `RWToClosedH0` (`1ebef562`), `CutEliminationComplexity` (`1ebef562`), `Tree3Def`, `CombStartup` (`5a452256`) | **A (`Init`)** | Standard only (`0` custom axioms) | Veblen `< φ₂(0)` WF, Buchholz $H_0 \to H_1 \to H_2$, Gallier reflection & PR rank-28/285 table (`9371b8c7...`), `TREE(1)=1, TREE(2)=3, TREE(3)>=6`, and kernel discharge of `CombStartupAndPaddingContract` |
| `B4GramPSDArithmetic`, `WKLAndFiniteColoring`, `SpernerAndCycleCombinatorics`, `DiscreteGraphColoringAndTuran` (`ea9718de`), `E11DiscreteGridArithmetic`, `AlgebraicPlaneAndPolynomialArith`, `FiniteSequenceCodingAndPA`, `RationalIntervalArithmetic` (`42701dbb`), `FiniteProbabilityAndMomentInequalities` (`6f14032b`), `LinearProgramDualityAndFarkas` (`a99774ba`) | **A (`Init`)** | Standard only | Constructive pure-`Init` discharge of finite Gram PSD, WKL, Sperner, Turán/Kempe coloring, E11 discrete grid, CRT/Gödel $\beta$, exact $\mathbb{Q}$ intervals, finite probability/4-tick transfer, and LP duality / Farkas / Fejér–Riesz SOS |
| `PublishedAssumptions`, `ThreeLetterCombBridge` (`34175ea6`), `FriedmanBridge`, `PureIntegration` (`497d6570`) | **A (`Init`)** | Standard + `PA-01` (Kruskal 1960) + `PA-02a` (Friedman 2001 *JCT-A* `n(3)` for `d <= 7197`; legacy `PA-02` `n(4)` isolated in `FriedmanBridge`) | Conditional master `TREE(3)` theorems & pure-`Init` integration (`CombStartupAndPaddingContract` eliminated by `ThreeLetterCombBridge`) |
| `A1Decoder` (`448d16c6`), `SemanticGlue`, `MainTheorem` (`6108c605`), `StandardMathlibStatement` (`6bac483f`), `HadwigerNelsonClassicalBounds` (`dd603b00`), `E11GeometricFoundations`, `RealAnalyticSTD`, `FourierAndPlaneGeometrySTD`, `MeasureAndRadialAveragingSTD`, `SpectralBesselAndCircleAverageSTD`, `PlaneMetricAnd2DFourierSTD` (`533df3e5`), `RealTrigAndArcsineBoundsSTD` (`c7fe2822`), `ProtocolC.lean` | **B (`Mathlib`)** | Standard (+ `PA-01` & `PA-02a` `n(3)` on master `TREE(3)` exports only) | `A1` decoder soundness, standard Mathlib `EuclideanSpace ℝ (Fin 2)` & `SimpleGraph.chromaticNumber = 6`, unconditional $4 \le \chi(\mathbb{R}^2) \le 7$, 2D torus DFT/Parseval, trig/arcsin Lipschitz, Bessel, and Besicovitch differentiation |

### 2.6 Release-Engineering & Edition 2 CI Tooling (`closure/protocol_b_release/` + `closure/protocol_c_lean/`)

- `closure/protocol_c_lean/verify_lean_suite.py` (`PB-GATE-07`): RAM-safe `-j 1` Kahn topological builder & `#print axioms` verifier.
- `closure/protocol_b_release/verify_protocol_c_release_gate.py` (`PB-GATE-01`/`05`): full 3-tree (`closure/`, `neon_tracks/`, `manuscript/`) Gate A1/A2/B/C/D auditor (`100%` GREEN across `551+` files, `21/21` manifest, `789a5538...` 16-getter AST).
- `closure/protocol_b_release/generate_release_checksums.py` (`PB-GATE-06`): deterministic canonical `sha256sum` generator & `--strict-extra` verifier (`554+` files).
- `closure/protocol_b_release/ci_workflows/`: `protocol_b_classify.py`, `protocol_b_review_runner.py`, `prompts/protocol_b_reviewer.md`, `test_protocol_b_ci_scripts.py` (`19/19` tests PASS), `protocol_c_ci.yml`.

---

## 3. Open Upstream Boundaries (Explicitly Unclosed as of December 7, 2026)

1. **R2 (`B6` / Optimizer / Analytic Law & `F-SHADOW-01`):** Supplying a single carrier for the remaining outer premises, upstream analytic spectral-invariance calibration, and completing the cross-cut capture-avoiding α-normalized endpoint proofs (`0ce01e82` `Tree3GramPhase16P2` & `15de5e55` `Tree3GramNeonAlphaInterop`, utilizing `AlphaNormProofLifting.lean` `fb0bb871`).
2. **R2 (Compiled Frontend & Evaluator):** Closing the Tag-7 `PC 262887 -> PC 323675` selector body, non-Tag-7 tags `{3, 4, 5, 8, 9}`, full original instruction guards on same-word mass receipts (`15de5e55`), and external boundary pins `b6_original_baseline_scores` & `selected.ava` (`F-BOUNDARY-01`).
3. **E11-05 & D4 Open Obstructions:** Resolving `OBS-1` (`V12`-functionality proved independent of `08ae60bf` in Phase 12), Astra `15de5e55`'s 704-clause guard limit (requiring additional raster clauses), Astra `705cd881`'s forced infinite radial variation obstruction (`>= 6 / 2^T` supremum error; empty original height existence open), and full literal `tree3_rw_bar` serialization.
4. **Protocol C (Formal End-to-End Discharge & Cross-Family CI):** Closing `F-COST-01`/`F-COST-02` via automatic `NatDedToRWCompiler.lean` for arbitrary checked `DedDAG`s, finishing final Lean `A2BoundedRankDescentContract` wiring (replacing the remaining Python-AST link), supplying an unconditionally closed `checkDomain` typed `RWProof` of `exists u I(u)` with literal `rwLen <= tower 1000`, and running the live Edition 2 two-family CI gate (Gemini + OpenAI) to advance load-bearing steps from `Argued` to `Outside reviewed`.
