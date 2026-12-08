# Public Crowdsourcing Roadmap: From Protocol B Paper Proof to a Full Metamath Zero (MM0) Derivation of $\chi(G(A^2)) \in \{6, 7\}$ in $\Pi^1_1\text{-}\mathrm{CA}_0$

> **Status & Scope (Edition 2 Protocol B / C / D Transparency):**
> - **Completed & Outside-Reviewed (`Protocol C Stage 1`, Fable `ACCEPT` at `c406de11`):** The entire conditional Lean 4 + Mathlib extraction bridge (`51`-module closure digest `1ade7b37...`) proving that *any* closed, domain-checked `TargetCalculus.RWProof` of the pinned sentence `exists_u_I_form` (`628023bb...`) with literal unshared length $\le e_{1000}$ yields a finite $6$-chromatic unit-distance graph $G' \subset (\mathbb{R}_{\mathrm{alg}})^2$ with $|V(G')|, \max_i \deg(z_i), \mathrm{ht}(p_{\min}) < \mathrm{TREE}(3)$, and hence $\chi(G(A^2)) \in \{6, 7\}$. The 51-module closure declares three allowlisted peer-reviewed axioms (legacy `PA-02` `n(4)` is used in 20 audited theorems across 5 modules: `MainTheorem` 7, `PureIntegration` 5, `StandardMathlibStatement` 3, `FriedmanBridge` 3, `CombStartup` 2), while the primary headline theorems (`UnconditionalMathlibEndToEnd.lean:164` and `AlgebraicPlaneSubgraphCorollary.lean`) depend solely on **Kruskal (1960)** (`PA-01`) and **Friedman (2001, JCT-A 95(1))** (`PA-02a`).
> - **Semantic Checks in Lean 4 + Mathlib (`codex/transfer-20261206` @ `5dbd6ad4`):** The `487`-module local geometric closure (`Tree3E8BareSquareObstruction.no_path`, `Tree3D4FiniteLevelObstruction.finite_obstruction`, `Tree3D4ProjectedWild.cofinal`, and `Tree3D4ForcedWild.original_obstruction`) is clean (`0` `sorry`, `0` `axiom`, `0` `native_decide`). On R2, `Tree3D4C9ForcedSuccessor.forced`, `Tree3W8OriginalSubtraction.source`, and `Tree3E8BareSquareObstruction.no_path` have standard-axiom receipts, whereas `Tree3GramC8OriginalSuccessor.actual` has no `#print axioms` receipt at `5dbd6ad4` and the `1,120`-module 3-file R2 import closure includes `49` legacy `Tree3Seed*` files using `native_decide` (no compiled combined R2 wrapper receipt and no Lean graph-endpoint theorem exist on `5dbd6ad4`, and classical Mathlib proofs do not establish $\mathsf{ACA}_0$ provability or an object-calculus derivation).
> - **Current Milestone (`Protocol B`, Fable Retest 4 `ACCEPT` at tag `protocol-b-accept-2026-12-08` / `fdd52528`; Weakest Load-Bearing State: `Argued`):** Mathematical paper proof (`manuscript/main.pdf`, Theorems 8.1, 8.3, 8.5, 8.7 & Corollary 8.6) showing that the $\chi(\mathbb{R}^2) \ge 6$ proof formalizes inside $\mathsf{ACA}_0 + \text{natural-order }\Pi^1_2\text{-}\mathrm{BI}$ with Theorem 8.3 headline claim `rwLen(p) <= tower(1000) = e_{1000}` resting on Theorem 8.1, the proved Lemma 8.2(ii) $\mathsf{LK}_2^{\mathrm{BI}} \to \mathsf{TargetCalculus.RWProof}$ simulation lemma (`<= 6 * nu` rules/step), relational pairing, and bounded-depth macro unfolding, supported by a schematic 54-definition / 76-lemma size model (`D01`–`D54`, `L01`–`L76`, max depth `9`, max schema-unfolded `nnfLen = 24,192`, arithmetical shadow-free `D41 StageStepBI` `24,192` chars / `360` nodes, conservative estimated $\mathsf{LK}_2^{\mathrm{BI}}$ step counts; size-model arithmetic checked by `closure/protocol_b_release/verify_theorem_8_3_inventory.py`) plus Section 1 Theorem 1.5(5) `< 2^{68}` PR layer, yielding conservative model estimates `< 2^{70}` (baseline + Thm 1.5(5)), `L_env,direct < 2^{107} << e_5 << e_{1000}` (16x-per-layer conservative unfolding envelope + Thm 1.5(5)), and `L_full,R1 < 2^{982} < 2^{1000} << 2^{65536} = e_5 << e_{1000}` even substituting full legacy Track 03 `R1` (`< 2^{981}`). Independent third-family outside reviewer Fable (Anthropic) returned **`ACCEPT`** on Retest 4 at pin `fdd52528` (verdict SHA-256 `c9c6f1c1...`, archived in `closure/protocol_b_release/reviews/fable_protocol_b_accept_verdict.json` & `fable_protocol_b_accept_review.md`; `0` new findings; ALL `FABLE-015`–`FABLE-027` resolved). **Scope of Fable's `ACCEPT`:** (1) not a referee-level verification of unchanged Sections 6–7 proofs; (2) Theorem 8.1 remains **`Argued`** (checked as classical mathematics, not as a checked formalization), keeping weakest load-bearing state **`Argued`**; (3) Theorem 8.3 accepted under owner-confirmed line 49 as a paper argument with estimated inputs and wide margin; (4) no Lean ran during Protocol B rounds (Stage 1 kernel results carry over because `closure/protocol_c_lean` tree `2a8b977d...` is unchanged); (5) one model's Protocol B audit with those limits — not a verification that $\chi(G') = 6$ is true — covering pin `fdd52528` only. Literal closed Lean 4 `TargetCalculus.RWProof` construction & Stage 2 remain open machine-checked formalization (Protocol C Gate D).
> - **End-State Target of This Roadmap (`Protocol D` → `MM0`):** A single, zero-extra-axiom **Metamath Zero (`mm0` / `.mmb`)** derivation from the axioms of **$\Pi^1_1\text{-}\mathrm{CA}_0$** proving $\chi(G(A^2)) \in \{6, 7\}$, independently verifiable in seconds by the minimal `mm0-c` kernel.

---

## 1. High-Level Four-Track Architecture (Maximum Parallelism)

The journey from our current state to a standalone $\Pi^1_1\text{-}\mathrm{CA}_0$ derivation in MM0 factors into **four largely parallel workstreams** synchronized by **one pinned interface contract**: the exact syntax and domain-checker specification of `TargetCalculus` ($\mathsf{ACA}_0 + \text{natural-order } \Pi^1_2\text{-}\mathrm{BI}$) and the pinned $\Sigma^0_1$ sentence `exists_u_I_form` (`628023bb...`).

```mermaid
flowchart LR
  S0["Current Baseline:<br/>Protocol B Paper Proof +<br/>Stage 1 Lean Bridge (c406de11)<br/>+ Semantic Lean R2 & E8"]

  T1["Track 1 (Protocol C -> Gate D)<br/>Closed Lean TargetCalculus.RWProof<br/>of exists_u_I_form (len <= e_1000)<br/>modulo Kruskal 1960 & Friedman 2001"]
  T2["Track 2 (Protocol D in Lean 4)<br/>Formalize Kruskal (1960) &<br/>Friedman (2001) n(3) in Lean 4<br/>-> Zero-Axiom Lean Theorem"]
  T3A["Track 3a (MM0 Object Proof)<br/>Explicit MM0 derivation of<br/>exists_u_I_form in ACA_0 + Pi^1_2-BI<br/>(len <= e_1000, DAG-shared)"]
  T3B["Track 3b (MM0 Meta-Bridge + Compiler)<br/>Prove MainTheorem in MM0 from Pi^1_1-CA_0<br/>+ Automated Translator (3a) -> Pi^1_1-CA_0"]

  END["Final Artifact (.mmb):<br/>Pi^1_1-CA_0 |-_MM0 chi(G(A^2)) in {6,7}<br/>Checked in seconds by mm0-c"]

  S0 --> T1
  S0 --> T2
  S0 --> T3A
  S0 --> T3B
  T1 --> T3A
  T2 --> T3B
  T3A --> END
  T3B --> END
```

### Why the Final MM0 Proof Checks in Seconds (No `TREE(3)` Blowup!)
A common misconception is that eliminating cuts from an $\mathsf{ACA}_0 + \Pi^1_2\text{-}\mathrm{BI}$ proof inside MM0 would produce a $\mathrm{TREE}(3)$-sized proof file. **It does not.**
1. **Track 3b** proves the **meta-theorem `MainTheorem_MM0` ONCE** inside MM0 from the axioms of $\Pi^1_1\text{-}\mathrm{CA}_0$:
   $$\Pi^1_1\text{-}\mathrm{CA}_0 \vdash_{\mathrm{MM0}} \forall p,\; \bigl(\mathrm{CheckDom}(p, \ulcorner\exists u\, I(u)\urcorner) \land |p| \le e_{1000}\bigr) \longrightarrow \chi(G(A^2)) \in \{6, 7\}.$$
   Because $|\Pi^1_1\text{-}\mathrm{CA}_0| = \psi_0(\Omega_\omega) > \vartheta(\Omega^\omega) = |\mathsf{ACA}_0 + \Pi^1_2\text{-}\mathrm{BI}|$, $\Pi^1_1\text{-}\mathrm{CA}_0$ proves Kruskal's theorem, Friedman's $n(3)$ lower bound, the Buchholz $H_0 \to H_1 \to H_2$ cut-elimination soundness & $<\varphi_2(0)$ descent, the `A1` algebraic-plane decoder, and the $7$-colouring of $\mathbb{R}^2$ in a fixed, human-sized MM0 proof (~40k–80k lines).
2. **Track 3a** supplies the concrete finite derivation $p$ of $\exists u\, I(u)$ in $\mathsf{ACA}_0 + \Pi^1_2\text{-}\mathrm{BI}$ (with literal unshared length $\ll e_5 \ll e_{1000}$, represented compactly as a DAG).
3. **Track 3b's automated compiler** translates the DAG proof $p$ into a compact MM0 `.mmb` proof of the finite reflection judgment $\mathrm{CheckDom}(\ulcorner p\urcorner, \ulcorner\exists u\, I(u)\urcorner) \land |\ulcorner p\urcorner| \le e_{1000}$ (using MM0's native DAG-sharing definitions, polynomial in the DAG size of $p$), and applies **one Modus Ponens** with `MainTheorem_MM0` to emit the final standalone $\Pi^1_1\text{-}\mathrm{CA}_0$ derivation of $\chi(G(A^2)) \in \{6, 7\}$.

---

## 2. Granular Crowdsourcing Work-Packets (By Track)

Every packet below is designed to be **independently claimable, self-contained, and machine-checkable** via CI with a pinned interface contract.

---

### Track 1: Full Unconditional Protocol C in Lean 4 (Closing Gate D Modulo Published Theorems)

**Goal:** Construct an explicit closed Lean term `p : TargetCalculus.RWProof [nnf exists_u_I_form .pos]` with `checkDomain p = true` and `rwLen p ≤ tower 1000`, plugging into our already-verified `ProtocolC/FinalAssemblyCutDAGHarness.lean` and `ProtocolC/UnconditionalMathlibEndToEnd.lean` (`c406de11`).

**Already Closed in Lean / Native `CutDAG`:**
- `R1` (`B1–B3`): closed (`71308ec2...`, `< 2^980` RW, `0` open assumptions).
- `K2` (`63,358` original rows): closed (`ffc60889`, `< 2^161` RW, `510/510` modules).
- `622`-equation machine-arithmetic bank (`< 2^46`), Phase 16 `P1`/`P2`, `600b9b9e` (`< 2^675`), `2dfb5fe8` (`< 2^672` `WKL₀` compactness cut), `D4GeometryFullW1ToW4InstantiatedRW` (`< 2^36`), `D4RegisteredRasterUnpackRW` (`< 2^23`), `D4Sub03B02PositiveStageExistenceRW` (`< 2^19`).

**Open Parallel Shards in Track 1:**

| Shard ID | Scope & Deliverable | Depends On | Difficulty | Machine-Checkable Acceptance Criterion |
|---|---|---|---|---|
| **T1-E1** | `SUB-03B-01`: `C6` (`rank 503`/`545` + PA witness) $\to$ physical `adjacent` under `706`/`799`-clause bank | None (ready now) | Medium | `CertRW` compiling standalone, `0` custom axioms, `rwLen < 2^28` |
| **T1-E2** | `WKLFiniteTreePathACA0RW`: `WKL₀ ⊂ ACA₀` leftmost-path extraction on `scheduleBound` trees in `TargetCalculus` | None (ready now) | Medium | `CertRW` using `RWProof.ca` + `RWProof.ind`, `rwLen < 2^25` |
| **T1-E3** | `SUB-03B-03a`: Compile `E8` Branch 1 (`IsolatedOn` $\to$ forest/Sperner/Moser spindle contradiction) in `ACA₀` `CutDAG` | None (ready now) | Hard | Closed `CutDAG` compiling via `CertifiedShardCompilation`, `rwLen < tower 5` |
| **T1-E4** | `SUB-03B-03b`: Compile `E8` Branch 2 (`¬IsolatedOn` $\to$ 403-sector / bare pentagon / bare square elimination) in `ACA₀` `CutDAG` | None (ready now) | Hard | Closed `CutDAG`, `0` shadowing, `rwLen < tower 5` |
| **T1-E5** | `SUB-03B-04`: Splice bank-guarded `03b32cc9` (`¬registeredRaster`) into `600b9b9e` $\to$ `2dfb5fe8` $\to$ `cutoff c0039032` | `T1-E1..E4` | Easy | Closed `CertRW` proving `c0039032`, `rwLen < tower 900` |
| **T1-P1** | Legacy `N2 → P2` remaining 4 premises (`M1a`, history verification, bounded coding, `L2`) + Lean length cert of `77,221`-step `N2` | None (ready now) | Medium | Closed `CertRW` discharging all 10 `N2` premises, `rwLen < 2^180` |
| **T1-P2** | Legacy frontend `4,384` arbitrary-`P` physical guards + `20,814`-row authentic-formatter attachment (`< 2^903`) | None (ready now) | Medium | Closed `CertRW`, `checkDomain = true`, `rwLen < 2^910` |
| **T1-P3** | Full `63,358`-row `K2` `O(1)` `PrefixChunk` emission via `generate_power_to_k2_o1_chunks.py` (`35/35` pilot already green) | None (ready now) | Easy (CPU) | All `383` chunk `.olean`s compiled, `0` custom axioms, `< 2^161` |
| **T1-P4** | Historical W8 cut-register correspondence (or clean `FineBox` bypass replacing legacy W8 register encoding) | None (ready now) | Medium | Closed `CertRW` connecting `FineBox` outputs to `B6` floors |
| **T1-R1** | `ACA₀` library of separable `L²` orthogonal projection, weak-* compactness (`WKL₀`), and `F_σ` `σ`-compactness of `range(freq)` in `CutDAG` | None (ready now) | Hard | Reusable `CutDAG` library in `TargetCalculus`, `0` shadowing, `< 2^40` |
| **T1-R2** | `ACA₀` formalization of `C4`/`C7` (`1/m` equal-mass cosets + tent-kernel barycenter correction `B` + corrected difference law `ν`) | `T1-R1` | Very Hard | Closed `CutDAG` in `TargetCalculus`, `rwLen < tower 5` |
| **T1-R3** | `ACA₀` formalization of `C5` two-stage subtraction (`Tree3W8OriginalSubtraction`) + `C1`/`C2`/`C9` rotation cover & balanced tree | `T1-R1` | Hard | Closed `CutDAG` in `TargetCalculus`, `rwLen < tower 5` |
| **T1-R4** | `ACA₀ + Π¹₂-BI` formalization of `C8` finite polynomial template bank + Fejér/Cauchy-Schwarz clash (`Tree3GramC8OriginalSuccessor`) | `T1-R1, T1-R2` | Hard | Closed `CutDAG` proving `m_S = 0` on successor, `rwLen < tower 5` |
| **T1-ASM** | Final `FinalUnconditionalTree3Theorem.lean` splice into `FinalAssemblyCutDAGHarness` | `T1-E5, T1-P1..P4, T1-R3, T1-R4` | Easy | `verify_protocol_c_release_gate.py --strict-release` returns **`EXIT 0`** (Gate D `READY`) |

*(Note: A smart strategic optimization for Track 1 is **R2 Finitization** — replacing `T1-R1..R4` + `T1-P1..P4` with a clean, self-contained `ACA₀ + Π¹₂-BI` proof of `∃ u I(u)` directly from the paper's forward architecture, bypassing all legacy `unit-distance-cutoff` W8/frontend/formatter debt entirely!)*

---

### Track 2: Formalizing the Two Published Theorems in Lean 4 (Protocol C → Protocol D)

**Goal:** Eliminate the **only two** peer-reviewed external Lean axioms (`kruskal_tree_theorem_1960` and `friedman_2001_n3_lower_bound`) from `ProtocolC/PublishedAssumptions.lean` and `ProtocolC/ThreeLetterCombBridge.lean`, achieving a **zero-axiom Lean 4 formalization** of:
> *"Every closed, domain-checked `ACA₀ + Π¹₂-BI` derivation of `∃ u I(u)` of length $\le e_{1000}$ implies $\chi(G(A^2)) \in \{6, 7\}$."*
*(And combined with Track 1, an unconditional Protocol D Lean 4 theorem with `0` extra axioms!)*

**100% Parallelizable Today — Zero Dependence on Track 1!**

| Shard ID | Scope & Deliverable | Depends On | Difficulty | Machine-Checkable Acceptance Criterion |
|---|---|---|---|---|
| **T2-K1** | Nash-Williams Minimal Bad Sequence (MBS) machinery & Higman's Lemma on finite lists over any WQO (in Lean 4, `0` `sorry`) | None (ready now) | Easy–Med | Clean Lean 4 proof of `HigmanWQO` (can adapt existing Mathlib `WellQuasiOrdered` / Isabelle AFP proofs) |
| **T2-K2** | **Kruskal's Tree Theorem (1960)** for `ProtocolC.Tree3Def.LTree k` and `Embed` (inf-preserving, label-preserving homeomorphic embedding) | `T2-K1` | Medium | Proves exact signature of `ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960` with `[propext, Classical.choice, Quot.sound]` ONLY |
| **T2-F1** | Friedman (2001, JCT-A 95(1)) Section 1–2: $k$-letter block-subsequence combinatorics, Ackermann hierarchy $A_k(t)$ (`A_1(t)=2t, A_{k+1}(t)=A_k^t(1)`), and Dougherty's recursion framework | None (ready now) | Medium | Lean 4 library matching `ProtocolC.ThreeLetterCombBridge.A_ack` & `IsBlockBadWord 3` |
| **T2-F2** | Friedman (2001, JCT-A 95(1)) Section 3–5: Explicit construction of a 3-letter block-bad word of length $> A_{7198}(158386)$ (Dougherty's tree/word encoding) | `T2-F1` | Hard | Proves exact signature of `ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound` with standard axioms ONLY |
| **T2-D** | Drop `axiom` declarations in `PublishedAssumptions.lean` & `ThreeLetterCombBridge.lean`, re-verify `MainTheorem` & `AlgebraicPlaneSubgraphCorollary` | `T2-K2, T2-F2` | Easy | `#print axioms` on `UnconditionalMathlibEndToEnd` & `AlgebraicPlaneSubgraphCorollary` = **`[propext, Classical.choice, Quot.sound]` ONLY** |

---

### Track 3a: Explicit MM0 Derivation of $\exists u\, I(u)$ in $\mathsf{ACA}_0 + \Pi^1_2\text{-}\mathrm{BI}$

**Goal:** Produce an explicit, concrete, DAG-compressed derivation $p$ of `exists_u_I_form` (`628023bb...`) inside the MM0 specification of $\mathsf{ACA}_0 + \Pi^1_2\text{-}\mathrm{BI}$ with literal unshared length $|p| \le e_{1000}$.

**Two Convergent Ways Contributors Can Build Track 3a (Can Run in Parallel!):**
- **Path 3a-Direct (Clean MM0-Native):** Write the paper's forward proof (`B1–B6 → C1–C9 → D1–D4 → E1–E8`) directly in MM0 / `mm1` targeting `aca0_pi12_bi.mm0` — **completely bypassing** the legacy `unit-distance-cutoff` PR-machine encoding (`N2`/`K2`/W8/frontend)!
- **Path 3a-Export (Auto-Export from Track 1):** Export Track 1's Lean `CutDAG` / `TargetCalculus.RWProof` automatically into `aca0_pi12_bi.mm0` via a verified serializer.

| Shard ID | Scope & Deliverable | Depends On | Difficulty | Machine-Checkable Acceptance Criterion |
|---|---|---|---|---|
| **T3a-SPEC** | **`aca0_pi12_bi.mm0`:** Pinned MM0 specification of `TargetCalculus` ($\mathsf{ACA}_0 + \text{natural-order } \Pi^1_2\text{-}\mathrm{BI}$), bit-for-bit aligned with Lean `ProtocolC/TargetCalculus.lean` and `exists_u_I_form` (`628023bb...`) | None (ready now) | Easy | `mm0-c` verifies spec; SHA-256 of encoded `exists_u_I_form` matches `628023bb...` bit-for-bit |
| **T3a-PA** | `mm1` tactic / automation library for `PA` arithmetic, finite sequences, `Gödel β`, `Cut`-spine composition, and scope-depth α-normalization in `aca0_pi12_bi.mm0` | `T3a-SPEC` | Medium | Compiles sample `PA` & `WKL₀` proofs in `< 1 s` with verified `noShadowing` & length certificates |
| **T3a-A1** | `mm1` proof of `A1` + `B1–B6`: $\neg \exists u\, I(u) \to$ invariant 5-colouring law on Cantor cube & scalar spectral measures (reusing closed `R1` architecture) | `T3a-PA` | Medium | `mm0-c` accepts `b1_b6_law.mmb`, unshared length $< 2^{160}$ |
| **T3a-C** | `mm1` proof of `C1–C9`: `ACA₀` separable `L²` projection, `F_σ` `range(freq)` chart, `1/m` cosets + tent-kernel barycenter, `C5` subtraction, `C8` Fejér clash, `C9` off-zero rational wild vanishing | `T3a-PA, T3a-A1` | Very Hard | `mm0-c` accepts `c1_c9_wild_vanishing.mmb`, unshared length $< 2^{250}$ |
| **T3a-DE** | `mm1` proof of `D1–D4` + `E1–E8` (`E8BareSquareObstruction.no_path` + `D4FiniteLevelObstruction` + 2D Vitali `5×` + 1D dyadic density) $\to \bot$ | `T3a-PA, T3a-C` | Hard | `mm0-c` accepts `d1_e8_contradiction.mmb`, unshared length $< 2^{250}$ |
| **T3a-TOP** | Final DNE + `lowerLt 41` assembly emitting `exists_u_I_aca0.mmb` (concrete proof object `p` + verified length certificate $|p| \ll e_5 \ll e_{1000}$) | `T3a-A1, T3a-C, T3a-DE` | Easy | `mm0-c` verifies `aca0_pi12_bi.mm0 ⊢ exists_u_I_form` |

---

### Track 3b: MM0 Meta-Bridge in $\Pi^1_1\text{-}\mathrm{CA}_0$ + Automated Translator `(3a) → Π¹₁-CA₀` (100% Parallel with Track 3a!)

**Goal:** (i) Formalize the entire Stage 1 + Track 2 extraction theorem (`MainTheorem_MM0`) inside MM0 from the axioms of **$\Pi^1_1\text{-}\mathrm{CA}_0$**, and (ii) build the automated compiler tool that translates **any** `aca0_pi12_bi.mm0` proof object from Track 3a into a standalone **$\Pi^1_1\text{-}\mathrm{CA}_0$** MM0 proof of $\chi(G(A^2)) \in \{6, 7\}$.

**Can Start TODAY — Zero Dependence on Track 1 or Track 3a Completion!**

| Shard ID | Scope & Deliverable | Depends On | Difficulty | Machine-Checkable Acceptance Criterion |
|---|---|---|---|---|
| **T3b-AX** | **`pi11_ca0.mm0`:** Standard minimal MM0 axiomatization of second-order arithmetic $\Pi^1_1\text{-}\mathrm{CA}_0$ (PA + induction + $\Pi^1_1$-comprehension) + clean definitions of `A` (bounded-degree/height real algebraic numbers), Euclidean unit distance on `A²`, `TREE(3)`, and `χ(G(A²)) ∈ {6, 7}` | None (ready now) | Easy | Community-audited minimal `.mm0` header (~200 lines), zero extra axioms, matches Simpson (2009) Ch. VI |
| **T3b-HEX** | Classical upper bound $\chi(G(\mathbb{R}^2)) \le 7$ (hence $\chi(G(A^2)) \le 7$) in `pi11_ca0.mm0` via explicit periodic hexagonal tiling (porting `ProtocolC/HadwigerNelsonClassicalBounds.lean`) | `T3b-AX` | Easy | `mm0-c` verifies `pi11_ca0 ⊢ chi_A2_le_7` |
| **T3b-A1** | Port `ProtocolC/A1Decoder.lean` + `AlgebraicPlaneSubgraphCorollary.lean` into `pi11_ca0.mm0` (Sturm/IVT root isolation, Cauchy bound, Gauss lemma, vertex-minimal subgraph $\to \exists u < \mathrm{TREE}(3), I(u) \implies \chi(G(A^2)) \ge 6$) | `T3b-AX` | Medium | `mm0-c` verifies `pi11_ca0 ⊢ witness_lt_tree3_implies_chi_A2_ge_6` |
| **T3b-A2** | Port `A2ControlledDescent.lean`, `A2Discharged.lean`, `A2LifetimeRank28.lean`, `RWToClosedH0.lean` into `pi11_ca0.mm0` (proving `H_0 → H_1 → H_2` `< φ₂(0)` descent + Gallier reflection + rank-28 PR control inside $\Pi^1_1\text{-}\mathrm{CA}_0$) | `T3b-AX, T3a-SPEC` | Hard | `mm0-c` verifies `pi11_ca0 ⊢ checkDom_rw_implies_bad_gallier_seq` |
| **T3b-COMB** | Port `CombStartup.lean` + `ThreeLetterCombBridge.lean` into `pi11_ca0.mm0` (14-starter + 5-comb + all-1 guarded-tree padding) | `T3b-AX` | Medium | `mm0-c` verifies `pi11_ca0 ⊢ bad_gallier_and_n3_implies_u_lt_tree3` |
| **T3b-KRUS** | Port Track 2's `T2-K2` (**Kruskal 1960** via minimal bad sequences — directly provable in $\Pi^1_1\text{-}\mathrm{CA}_0$!) into `pi11_ca0.mm0` | `T3b-AX` (guided by `T2-K2`) | Medium | `mm0-c` verifies `pi11_ca0 ⊢ kruskal_LTree_3` & totality of `TREE(3)` |
| **T3b-FRIED** | Port Track 2's `T2-F2` (**Friedman 2001 JCT-A $n(3) > A_{7198}(158386)$** — provable already in $\mathsf{RCA}_0$ / $\mathsf{EFA}$!) into `pi11_ca0.mm0` | `T3b-AX` (guided by `T2-F2`) | Hard | `mm0-c` verifies `pi11_ca0 ⊢ friedman_n3_lower_bound` |
| **T3b-META** | Assemble **`MainTheorem_MM0`** in `pi11_ca0.mm0`: $\forall p,\; \mathrm{CheckDom}(p, \ulcorner\exists u\, I(u)\urcorner) \land |p| \le e_{1000} \to \chi(G(A^2)) \in \{6, 7\}$ | `T3b-HEX, T3b-A1, T3b-A2, T3b-COMB, T3b-KRUS, T3b-FRIED` | Easy | `mm0-c` verifies `MainTheorem_MM0` from $\Pi^1_1\text{-}\mathrm{CA}_0$ alone! |
| **T3b-TOOL** | **Automated Translator (`aca0_to_pi11ca0_mm0`):** Rust/Python CLI taking *any* `.mmb` / `CutDAG` proof of `exists_u_I_form` from `aca0_pi12_bi.mm0`, automatically emitting the DAG-shared `.mmb` reflection proof of `CheckDom(p, ∃u I(u)) ∧ |p| ≤ e_{1000}`, and applying `MP` with `MainTheorem_MM0`! | `T3a-SPEC, T3b-META` | Medium | End-to-end CI test: synthetic toy `ACA₀ + Π¹₂-BI` proof $\xrightarrow{\text{auto}}$ `mm0-c`-verified $\Pi^1_1\text{-}\mathrm{CA}_0$ `.mmb` theorem in `< 5 s`! |

---

### Shared Golden Test Fixture & Units Specification (Tracks 3a & 3b Synchronization Contract)

To guarantee bit-for-bit interoperability between **Track 3a** (object derivation in `aca0_pi12_bi.mm0`), **Track 3b** (`MainTheorem_MM0` in `pi11_ca0.mm0` + `T3b-TOOL`), and **Track 1** (`ProtocolC/TargetCalculus.lean`), all three tracks share one frozen **Golden Test Fixture** validated in CI:

1. **Pinned Target, Semantics & Unary Binder Encoding:**
   - **Target sentence:** `exists_u_I_form` (`22,991` ASCII bytes, SHA-256 `628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa`; NNF `nnf exists_u_I_form .pos`, `22,991` ASCII bytes, SHA-256 `3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e`).
   - **Length metric:** literal **unshared** tree ASCII symbol length `TargetCalculus.rwLen` (exact byte count of the unshared `RWProof` serialization, never DAG node count).
   - **Domain predicate:** exact `TargetCalculus.checkDomain` (`noShadowSeq`, `naturalRelation rel y x = true`, and `freshY` checking `y ∉ freeVarsNNF B`).
   - **Unary binder encoding:** `encodeVar k` = `"v" ++ "i"^k ++ "."` (ASCII length `k + 2`), matching `ProtocolC/TargetCalculus.lean` bit-for-bit so that variable-index costs and scope-depth α-normalization behave identically across Lean and MM0.

2. **Mandatory Positive, Stress, and Negative Counterexample Tests in CI:**
   - **(a) DAG-shared vs. unshared `rwLen` stress test:** A fixture derivation reusing a shared subproof node across a small DAG (e.g., an $n$-step diamond of repeated subproofs) whose **DAG node count** is linear $O(n)$ while its **unshared `rwLen`** is strictly larger (exponential in $n$). Both `T3a-SPEC` and `T3b-TOOL` must report the exact unshared `TargetCalculus.rwLen` (matching Lean `#eval rwLen`) and MUST fail CI if a checker substitutes DAG size for unshared `rwLen`.
   - **(b) Failing `BI` freshness & shadowing counterexamples:** Explicit invalid derivations that MUST be rejected (`checkDomain = false` / `CheckDom` unprovable):
     1. A `RWProof.bi` node violating `freshY` (`y ∈ freeVarsNNF B`),
     2. A `RWProof.bi` node violating `naturalRelation` variable disjointness (`g ∈ {x, y}` in `∃ g. s(y + g) = x`), and
     3. A shadowed binder (`noShadowingNNF [] [] = false`).

3. **Explicit Units Convention (Tracks 1–3b):**
   Every quantitative inequality in this roadmap and its CI checks uses one of three strictly distinguished units:
   - **Serialized unshared symbol length ($L = \mathrm{rwLen}(p)$ / $|p|$):** Exact ASCII byte count of the unshared `RWProof` tree (e.g., `exists_u_I_form` $= 22{,}991$ symbols; `rwLen ≪ e_5 ≪ e_{1000}` and `|p| ≤ e_{1000}` are always **unshared ASCII symbol lengths**, never DAG sizes).
   - **Bit length ($\log_2 L$, or raw bit count $8L$):** Reported as $\log_2(\mathrm{rwLen})$ when comparing orders of magnitude (e.g., `< 2^161` symbols $\iff$ bitlength $\le 161$), and explicitly labelled in bits ($8L$) whenever raw bitstream sizes are quoted.
   - **Integer Gödel code ($G(w) < 2^{8L+1}$):** The unsigned base-$256$ natural-number encoding of an $L$-byte ASCII string $w$, satisfying $G(w) < 256^L = 2^{8L} < 2^{8L+1}$ (so any symbol-length bound $L \le e_{1000}$ implies Gödel code $G(w) < 2^{8 e_{1000} + 1} < e_{1001}$).

---

## 3. Recommended Crowdsourcing Waves & Contribution Protocol

### Wave 1 — Immediate Parallel Launch (Zero Bottlenecks, 12+ Independent Shards Open Day 1!)
Contributors can claim **any** of these simultaneously right after repo publication:
- **Lean 4 / Combinatorics specialists:** `T2-K1` (Higman/MBS), `T2-K2` (Kruskal 1960), `T2-F1`/`T2-F2` (Friedman 2001 $n(3)$).
- **MM0 / `mm1` specialists:** `T3a-SPEC` (`aca0_pi12_bi.mm0`), `T3b-AX` (`pi11_ca0.mm0`), `T3b-HEX` (7-colouring), `T3b-A1` (`A1Decoder`), `T3b-COMB` (`CombStartup`), `T3b-TOOL` (reflection compiler prototype on toy proofs).
- **Reverse-Math / `ACA₀` formalizers:** `T3a-PA` (`mm1` PA/WKL library), `T1-E1`/`T1-E2`/`T1-E3`/`T1-E4` (E8 in `ACA₀`), `T1-P3` (full `K2` chunk run).

### Wave 2 — Core Assembly
- Merge `T2-D` (**Zero-Axiom Protocol D Lean Bridge**).
- Merge `T3b-A2` + `T3b-KRUS` + `T3b-FRIED` $\to$ **`MainTheorem_MM0` live in `pi11_ca0.mm0`!**
- Test `T3b-TOOL` end-to-end on synthetic `ACA₀ + Π¹₂-BI` proofs.
- Complete `T3a-A1`, `T3a-C`, `T3a-DE` (either natively in `mm1` or exported from Track 1).

### Wave 3 — Final One-Command Synthesis & Independent Verification
1. Run `aca0_to_pi11ca0_mm0 exists_u_I_aca0.mmb --meta main_theorem_pi11ca0.mmb --out chi_A2_in_6_7.mmb`.
2. Verify with the standalone C kernel:
   ```bash
   mm0-c pi11_ca0.mm0 chi_A2_in_6_7.mmb
   ```
3. Result: **`EXIT 0`** — a single, standalone, zero-extra-axiom **$\Pi^1_1\text{-}\mathrm{CA}_0$** proof of $\chi(G(A^2)) \in \{6, 7\}$ audited solely against the ~200-line `pi11_ca0.mm0` specification and the ~1,000-line `mm0-c` verifier!

---

## 4. Verification Standards for Crowdsourced PRs
- **Lean 4 PRs (Tracks 1 & 2):** Must pass `verify_protocol_c_release_gate.py` (zero `sorry`, zero `native_decide`, zero `+native`, zero `elab`/`macro`/`syntax`, allowlisted `set_option` only, `#print axioms` strictly `⊆ {propext, Classical.choice, Quot.sound}`).
- **MM0 PRs (Tracks 3a & 3b):** Must pass `mm0-c` verification from scratch against the frozen `aca0_pi12_bi.mm0` or `pi11_ca0.mm0` headers with zero `axiom` additions outside the header and zero unverified `sorry`s.
- **No Premature Claims:** Each shard updates its status row (`OPEN` → `IN_PROGRESS` → `MERGED_VERIFIED`) only after CI green-checks the exact proof artifact.
