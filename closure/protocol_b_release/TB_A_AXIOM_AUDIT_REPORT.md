# Trust Boundary A (Pure `Init`) Complete `#print axioms` / `Lean.collectAxioms` Audit Report (`PB-GATE-08`)

> **Audit Verdict:** **PASS (`100%` CLEAN)** — Every compiled public theorem (`1,993` user-declared public theorems / `5,220` total kernel `thmInfo` declarations across all `39` pushed Trust Boundary A pure-`Init` Lean `v4.30.0-rc2` modules) was kernel-checked via `Lean.collectAxioms` sequentially (`-j 1`).
> - **`0` `sorryAx`**, **`0` `Lean.ofReduceBool` (`native_decide`)**, **`0` `Lean.trustCompiler`**, **`0` FOM #271–#273 axioms**, **`0` custom project axioms**, **`0` unexpected axioms**.
> - **`34/39` modules (`1,969/1,993` user public theorems, `98.8%`)** depend strictly on Lean standard kernel axioms $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$.
> - **Legacy `n(4)` isolation:** Only `10` theorems across `FriedmanBridge, CombStartup, PureIntegration` touch legacy `friedman_2001_n4_lower_bound` (in `CombStartup`, `62/64` public theorems including `comb_startup_and_padding_contract` are `100%` standard-axiom-only; only its 2 legacy `FriedmanBridge` wrappers `rw_proof_implies_valid_tree3_seq_witness_discharged` and `rw_proof_implies_witness_lt_TREE3_discharged` inherit `n(4)`). All `d <= 7197` startup exports use peer-reviewed `friedman_2001_n3_lower_bound` (`ThreeLetterCombBridge`, ZERO `n(4)`!).

## 1. Global Theorem-Level Kernel Axiom Breakdown

| Exact Kernel Axiom Set (`Lean.collectAxioms`) | User Public Theorems | All Kernel `thmInfo` |
|---|---:|---:|
| `Quot.sound, propext` | 1,100 | 1,634 |
| `propext` | 333 | 857 |
| `(none)` | 268 | 2,359 |
| `Classical.choice, Quot.sound, propext` | 266 | 343 |
| `Classical.choice, ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960, Quot.sound, propext` | 10 | 10 |
| `Classical.choice, ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound, ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960, Quot.sound, propext` | 5 | 5 |
| `Classical.choice, ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound, Quot.sound, propext` | 3 | 3 |
| `Classical.choice, ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960, ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound, Quot.sound, propext` | 3 | 3 |
| `Quot.sound` | 2 | 3 |
| `ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound, Quot.sound, propext` | 2 | 2 |
| `Classical.choice, ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound, Quot.sound, propext` | 1 | 1 |
| **Total Audited** | **1,993** | **5,220** |

## 2. Per-Module Audit Table (Deterministic Topological Order — All 39 Pushed TB-A Modules)

| # | Module | Lines | User Thms | Kernel Thms | Status | Kernel Axioms Used | SHA-256 (16-hex) |
|---:|---|---:|---:|---:|---|---|---|
| 1 | `ProtocolC/A2ControlledDescent.lean` | 4,052 | 152 | 581 | **PASS** | `Classical.choice, Quot.sound, propext` | `741de8f9be5efaa4` |
| 2 | `ProtocolC/AlgebraicPlaneAndPolynomialArith.lean` | 1,197 | 52 | 108 | **PASS** | `Quot.sound, propext` | `712fe8875d7408ae` |
| 3 | `ProtocolC/B4GramPSDArithmetic.lean` | 806 | 60 | 63 | **PASS** | `Classical.choice, Quot.sound, propext` | `980849a981e989e3` |
| 4 | `ProtocolC/CalculusConversion.lean` | 1,270 | 78 | 231 | **PASS** | `Classical.choice, Quot.sound, propext` | `19959423ddd228ae` |
| 5 | `ProtocolC/A4LemmaPool.lean` | 417 | 37 | 44 | **PASS** | `Classical.choice, Quot.sound, propext` | `971c54a2490292a0` |
| 6 | `ProtocolC/CutEliminationComplexity.lean` | 501 | 38 | 49 | **PASS** | `Classical.choice, Quot.sound, propext` | `6573e25fdd799c87` |
| 7 | `ProtocolC/DiscreteGraphColoringAndTuran.lean` | 961 | 40 | 52 | **PASS** | `Quot.sound, propext` | `74ce74e73aba644a` |
| 8 | `ProtocolC/E11DiscreteGridArithmetic.lean` | 1,250 | 59 | 87 | **PASS** | `Classical.choice, Quot.sound, propext` | `028b7a53b56b8ff5` |
| 9 | `ProtocolC/FiniteProbabilityAndMomentInequalities.lean` | 1,049 | 53 | 56 | **PASS** | `Quot.sound, propext` | `3f2761e5613e4333` |
| 10 | `ProtocolC/FiniteSequenceCodingAndPA.lean` | 1,216 | 109 | 150 | **PASS** | `Quot.sound, propext` | `18393ccf8cf8f16b` |
| 11 | `ProtocolC/GolombAndDeGreyCores.lean` | 812 | 32 | 36 | **PASS** | `Quot.sound, propext` | `122c414e2d7c84a2` |
| 12 | `ProtocolC/LinearProgramDualityAndFarkas.lean` | 794 | 54 | 57 | **PASS** | `Quot.sound, propext` | `8611a03b50f3d6cc` |
| 13 | `ProtocolC/ObligationDAG99.lean` | 1,154 | 35 | 89 | **PASS** | `Classical.choice, Quot.sound, propext` | `cce69f5b16582e4f` |
| 14 | `ProtocolC/RationalIntervalArithmetic.lean` | 1,345 | 97 | 120 | **PASS** | `Quot.sound, propext` | `174306bee247e037` |
| 15 | `ProtocolC/ReceiptComposition.lean` | 1,230 | 75 | 151 | **PASS** | `Classical.choice, Quot.sound, propext` | `e1b4582f54d14baa` |
| 16 | `ProtocolC/SpernerAndCycleCombinatorics.lean` | 818 | 50 | 58 | **PASS** | `Classical.choice, Quot.sound, propext` | `5eeacf67145f28a9` |
| 17 | `ProtocolC/TargetCalculus.lean` | 2,531 | 55 | 561 | **PASS** | `Classical.choice, Quot.sound, propext` | `a8644fce1f05545a` |
| 18 | `ProtocolC/AlphaNormalizationNoShadow.lean` | 820 | 37 | 144 | **PASS** | `Quot.sound, propext` | `e29424de05f8c629` |
| 19 | `ProtocolC/AlphaNormProofLifting.lean` | 2,120 | 87 | 279 | **PASS** | `Classical.choice, Quot.sound, propext` | `3eda363e2ebea404` |
| 20 | `ProtocolC/AlphaInteropRegression3280.lean` | 436 | 13 | 32 | **PASS** | `Classical.choice, Quot.sound, propext` | `b9e6cb4d50a3811d` |
| 21 | `ProtocolC/FirstOrderSyntaxAndSubstitution.lean` | 938 | 57 | 164 | **PASS** | `Classical.choice, Quot.sound, propext` | `f7560347de21070f` |
| 22 | `ProtocolC/M1FactoredHalt.lean` | 1,052 | 59 | 184 | **PASS** | `Classical.choice, Quot.sound, propext` | `5a66fb0e49af59d3` |
| 23 | `ProtocolC/TargetIFormula.lean` | 1,044 | 23 | 155 | **PASS** | `Classical.choice, Quot.sound, propext` | `18a875aa0ba4d2ee` |
| 24 | `ProtocolC/DirectWitnessOrderTranslation.lean` | 2,395 | 47 | 163 | **PASS** | `Classical.choice, Quot.sound, propext` | `c763f07cd758b260` |
| 25 | `ProtocolC/RWToClosedH0.lean` | 2,861 | 89 | 255 | **PASS** | `Classical.choice, Quot.sound, propext` | `50ac159cff0ecb59` |
| 26 | `ProtocolC/Tree3Def.lean` | 772 | 26 | 45 | **PASS** | `Classical.choice, Quot.sound, propext` | `13fbb9e8d02d2681` |
| 27 | `ProtocolC/AuditManifestCert.lean` | 492 | 14 | 43 | **PASS** | `Classical.choice, Quot.sound, propext` | `f77b777de2a92517` |
| 28 | `ProtocolC/PublishedAssumptions.lean` | 368 | 11 | 11 | **PASS** | `Classical.choice, ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960, Quot.sound, propext` | `032fc21a1fa3ee39` |
| 29 | `ProtocolC/FriedmanBridge.lean` | 819 | 54 | 70 | **PASS** | `Classical.choice, ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound, ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960, Quot.sound, propext` | `e59e13d6507091ac` |
| 30 | `ProtocolC/A2LifetimeRank28.lean` | 3,210 | 114 | 355 | **PASS** | `Classical.choice, Quot.sound, propext` | `6b51babcfaea4632` |
| 31 | `ProtocolC/CombStartup.lean` | 2,073 | 64 | 137 | **PASS** | `Classical.choice, ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound, ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960, Quot.sound, propext` | `39ca6b23e3b05ab5` |
| 32 | `ProtocolC/ThreeLetterCombBridge.lean` | 245 | 9 | 10 | **PASS** | `Classical.choice, ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960, ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound, Quot.sound, propext` | `4b9f33a4fc9b20d0` |
| 33 | `ProtocolC/VerifiedReplay.lean` | 2,646 | 63 | 403 | **PASS** | `Classical.choice, Quot.sound, propext` | `b964b3c8d72963db` |
| 34 | `ProtocolC/LiveShardChecks.lean` | 806 | 21 | 21 | **PASS** | `Classical.choice, Quot.sound, propext` | `d74a4e0447c2a339` |
| 35 | `ProtocolC/PureIntegration.lean` | 784 | 32 | 123 | **PASS** | `Classical.choice, ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound, ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960, Quot.sound, propext` | `2069da821eb606d4` |
| 36 | `ProtocolC/RealShardReplay.lean` | 1,288 | 19 | 25 | **PASS** | `Classical.choice, Quot.sound, propext` | `ee1a1249836a8a50` |
| 37 | `ProtocolC/SHA256Cert.lean` | 739 | 20 | 26 | **PASS** | `Classical.choice, Quot.sound, propext` | `5247e93ee58b22b3` |
| 38 | `ProtocolC/TargetFormulaSHA256Full.lean` | 1,221 | 6 | 15 | **PASS** | `Classical.choice, Quot.sound, propext` | `32288b1ed68d434f` |
| 39 | `ProtocolC/WKLAndFiniteColoring.lean` | 805 | 52 | 67 | **PASS** | `Classical.choice, Quot.sound, propext` | `3d5d11eab87ffa10` |

## 3. Machine-Readable Certificate & Reproducibility

- Machine-readable JSON certificate: `closure/protocol_b_release/TB_A_AXIOM_AUDIT_CERTIFICATE.json` (strict UTF-8 no BOM).
- Reproducible sequential `-j 1` verification command:
```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_c_lean/verify_lean_suite.py --verify-tb-a --allow-legacy-n4
```
