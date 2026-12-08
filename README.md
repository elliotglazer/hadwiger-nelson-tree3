# Hadwiger–Nelson `TREE(3)` Upper Bound — Public Research Release

This repository is the clean public release for:

> **A Hadwiger–Nelson subgraph with chromatic number 6 and `<TREE(3)` vertices**

It contains the 91-page manuscript (title and 3-sentence abstract refined on top of the Fable-audited `v1.0-protocol-b-accept` snapshot; Sections 1–8 unchanged), the outside-reviewed Stage 1 Lean 4 + Mathlib extraction bridge, the complete archive of independent outside-review reports and verdicts, the Theorem 8.3 size-model checker, the pinned `A2` extractor, and the automated release-hygiene and axiom-audit gate. Internal multi-agent working logs and transfer branches are intentionally kept out of this public repository.

---

## Verification Status & Epistemic Scope

Under Framework Edition 2 (`Protocol B` / `Protocol C`) reporting discipline, the release separates three distinct tiers:

1. **Edition 2 Protocol B Paper Proof ([manuscript/main.pdf](manuscript/main.pdf), Sections 4–8) — Fable Protocol B `ACCEPT` (weakest load-bearing state: `Argued`):**
   - Argues on paper in $\mathsf{ACA}_0 + \text{natural-order }\Pi^1_2\text{-BI}$ that there exists a finite six-chromatic unit-distance graph $G' \subset (\mathbb{R}_{\mathrm{alg}})^2$ with $|V(G')|, \max_i \deg(z_i), \mathrm{ht}(p_{\min,i}) < \mathrm{TREE}(3)$ and $\chi(G(A^2)) \in \{6, 7\}$ (Theorems 8.1, 8.3, 8.5, Corollary 8.6), together with the qualitative calibration $\mathsf{ATR}_0 \vdash \sigma_6$ (Theorem 8.7).
   - Theorem 8.3 establishes `rwLen(p) <= tower(1000) = e_{1000}` on paper via Theorem 8.1, the proved Lemma 8.2(ii) $\mathsf{LK}_2^{\mathrm{BI}} \to \mathsf{TargetCalculus.RWProof}$ simulation (`<= 6 * nu` rules/step), relational pairing, and bounded-depth macro unfolding, supported by a schematic 54-definition / 76-lemma size model (`D01`–`D54`, `L01`–`L76`; arithmetic checked by [verify_theorem_8_3_inventory.py](closure/protocol_b_release/verify_theorem_8_3_inventory.py)) yielding conservative model estimates `< 2^{70}` (baseline + Thm 1.5(5)), `L_env,direct < 2^{107} << e_5 << e_{1000}` (16x-per-layer conservative unfolding envelope), and `< 2^{982} < 2^{1000}` even under full legacy Track 03 `R1` replacement.
   - Independent third-family outside reviewer **Fable (Anthropic)** returned **`ACCEPT`** on Retest 4 at the audited pin (`fdd52528`, `0` new findings, all `FABLE-015`–`FABLE-027` resolved; [verdict JSON](closure/protocol_b_release/reviews/fable_protocol_b_accept_verdict.json) SHA-256 `c9c6f1c1...`, [full report](closure/protocol_b_release/reviews/fable_protocol_b_accept_review.md), [complete round history](closure/protocol_b_release/reviews/fable_history/)).
   - **Exact 5-point scope inseparable from Fable's `ACCEPT`:**
     1. *Not* a referee-level verification of all unchanged mathematics in Sections 6–7 (detailed checks covered parts touched by findings, not unchanged proofs such as Lemma 7.4, Lemma 7.7(i)/(iii), Lemma 7.9, and Section 6).
     2. Theorem 8.1 (formalizability in $\mathsf{ACA}_0 + \text{natural-order }\Pi^1_2\text{-BI}$) remains **`Argued`** (checked as classical mathematics, not as a checked formalization), so the overall weakest load-bearing review state remains **`Argued`**.
     3. Theorem 8.3 is accepted under owner-confirmed `protocol_b_reviewer.md` §3.4 line 49 as a paper argument with estimated inputs and a very wide margin (no literal compiled derivation exists; building one is Gate D).
     4. No Lean ran during Protocol B rounds (Stage 1 kernel results carry over because `closure/protocol_c_lean/` is unchanged).
     5. This is one model's Protocol B audit with those limits — *not* a verification that $\chi(G') = 6$ (Theorem 8.5) is true — and covers the audited pin only.

2. **Protocol C Stage 1 Lean 4 Extraction Bridge ([closure/protocol_c_lean/](closure/protocol_c_lean/), 51-module closure digest `1ade7b37...`) — `Outside reviewed` (`ACCEPT`):**
   - Formally proves in Lean 4 + Mathlib that *any* closed, domain-checked `TargetCalculus.RWProof` of the pinned $\Sigma^0_1$ sentence `exists_u_I_form` (`628023bb...`) of literal unshared length $\le e_{1000}$ yields a finite 6-chromatic algebraic unit-distance graph with $|V(G')|, \max_i \deg(z_i), \mathrm{ht}(p_{\min,i}) < \mathrm{TREE}(3)$ and $\chi(G(A^2)) \in \{6, 7\}$ (`ProtocolC/UnconditionalMathlibEndToEnd.lean:164` and `ProtocolC/AlgebraicPlaneSubgraphCorollary.lean`).
   - Accepted by Fable ([Stage 1 report](closure/protocol_b_release/reviews/fable_stage1_accept_review.md), [Stage 1 verdict JSON](closure/protocol_b_release/reviews/fable_stage1_verdict.json) SHA-256 `98c75f4a...`).
   - Across `187` pushed Lean files (`265,209` lines, `10,154` declarations): `0` `sorry`, `0` `native_decide`, `0` `+native`, `0` custom axioms. The 51-module Stage 1 closure declares three allowlisted peer-reviewed axioms (`PA-01` Kruskal 1960, `PA-02a` Friedman 2001 `n(3)`, and legacy `PA-02` `n(4)`, used in 20 audited theorems across 5 modules); the primary headline theorems (`UnconditionalMathlibEndToEnd.lean:164` and `AlgebraicPlaneSubgraphCorollary.lean`) depend solely on `PA-01` and `PA-02a`.

3. **Open Machine-Checked Formalization (Protocol C Gate D) — `OPEN` (`STRICT_EXIT = 2`):**
   - Constructing a literal closed Lean 4 term of type `TargetCalculus.RWProof [nnf exists_u_I_form .pos]` (`FinalUnconditionalTree3Theorem.lean`) and running Stage 2 outside review remain **OPEN** and are blueprinted in the [MM0 / Protocol C formalization roadmap](closure/FORMALIZATION_ROADMAP_MM0.md).

---

## Repository Contents

| Path | Description |
| --- | --- |
| [manuscript/main.pdf](manuscript/main.pdf) · [manuscript/manuscript.md](manuscript/manuscript.md) | 91-page Edition 2 Protocol B manuscript (`sha256: 9c1b3083...`, `0` `[?]`, `0` `??`; Sections 1–8 unchanged from audited tag `v1.0-protocol-b-accept`), LaTeX sources (`manuscript/main.tex`, `manuscript/sections/`), and frozen [RELEASE_MANIFEST.json](manuscript/RELEASE_MANIFEST.json) (`21/21` exact digests). |
| [closure/protocol_c_lean/](closure/protocol_c_lean/) | Lean 4 (`v4.30.0-rc2`) + Mathlib Stage 1 extraction bridge (`187` `.lean` files, `0` `sorry`/`native_decide`/`+native`/custom axioms). |
| [closure/protocol_b_release/reviews/](closure/protocol_b_release/reviews/) | Complete public archive of Fable's Stage 1 (`ACCEPT`) and Edition 2 Protocol B (`ACCEPT`) review reports, verdict JSONs, provenance metadata, and round-by-round history (`fable_history/`). |
| [closure/protocol_b_release/verify_theorem_8_3_inventory.py](closure/protocol_b_release/verify_theorem_8_3_inventory.py) | Executable DAG & arithmetic checker for the schematic 54-definition / 76-lemma Theorem 8.3 size model. |
| [closure/protocol_b_release/verify_protocol_c_release_gate.py](closure/protocol_b_release/verify_protocol_c_release_gate.py) | Deterministic release-gate verifier (`A1` leak hygiene, `A2` staging hygiene, `B` Lean axiom/token/statement-hash audit, `C` JSON/BOM/manifest/PDF/AST audit, `D` dynamic Gate D status). |
| [closure/protocol_b_release/release_docs/](closure/protocol_b_release/release_docs/) | Governance documentation ([PROJECT.md](closure/protocol_b_release/release_docs/PROJECT.md), [REVIEW_LEDGER.md](closure/protocol_b_release/release_docs/REVIEW_LEDGER.md), [REPRODUCE.md](closure/protocol_b_release/release_docs/REPRODUCE.md), [CITATION.bib](closure/protocol_b_release/release_docs/CITATION.bib)). |
| [closure/FORMALIZATION_ROADMAP_MM0.md](closure/FORMALIZATION_ROADMAP_MM0.md) | Crowdsourcing roadmap from Protocol B paper proof to Protocol C Gate D and a zero-axiom Metamath Zero (`.mmb`) derivation in $\Pi^1_1\text{-}\mathrm{CA}_0$. |
| [neon_tracks/a2_nat_bi_extractor.py](neon_tracks/a2_nat_bi_extractor.py) | Reference `A2` extractor whose 16-getter canonical AST SHA-256 (`789a5538...`) is pinned by Gate C and `test_a2_getter_ast_portability.py`. |
| [RESEARCH_STATUS.md](RESEARCH_STATUS.md) | Concise status ledger matching the audited release state. |

---

## Quick Verification Commands

```sh
# 1. Verify the Theorem 8.3 schematic 54-definition / 76-lemma size model
python -B closure/protocol_b_release/verify_theorem_8_3_inventory.py

# 2. Run all 57 unit tests (release gate hardening, AST portability, CI envelope checks)
python -B -m unittest discover -s closure/protocol_b_release -p "test_*.py"
python -B -m unittest discover -s closure/protocol_b_release/ci_workflows -p "test_*.py"

# 3. Run the strict 3-tree release gate (Gates A1/A2/B/C PASS; Gate D honestly exits 2 as OPEN)
python -B closure/protocol_b_release/verify_protocol_c_release_gate.py --repo-root . --full-neon-trees --strict-release
```
