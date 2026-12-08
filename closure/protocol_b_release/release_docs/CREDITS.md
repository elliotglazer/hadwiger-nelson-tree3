# Research Credits and Provenance

This project investigates the proof-theoretic extraction of an explicit `TREE(3)` upper bound on the minimum vertex count of a finite six-chromatic unit-distance graph in $\mathbb{R}^2$. It is a joint human–AI research archive governed by Edition 2 of Protocol B and Protocol C (`https://github.com/elliotglazer/protocols`).

## Project Maintainer and Direction

- **Elliot Glazer** — Project initiator, repository maintainer, mathematical oversight, public release governance, and Protocol B / Protocol C policy owner.

## Agentic Research Lanes and Attribution

Contributions are organized cleanly into non-overlapping lanes so that independent verification and clear provenance are preserved at every interface:

- **Astra (Codex / OpenAI lane — `unit-distance-cutoff/`):**
  - Core native `Deduction`, sequent translation, streaming sequent pricing, and one-sided Rathjen–Weiermann (`tree3_rw_bar`) infrastructure.
  - Closed **R1** (`B1-03`: $G_{\mathrm{raw}} \to \exists u\, I(u)$, `71308ec2...`, `< 2^980` one-sided RW symbols).
  - Source-level polynomial multiplication (`times_simple`, `cfccadec...`, `728820df...`), sparse append (`22470d8f...`), two-grade weighted $L^2$ updates (Bernstein sub-lane), selector counter dispatch (Stationary sub-lane), common chart partition & abstract rectangle valuation `Z` (`c203a884...`, psd_pairs sub-lane), R2/B6 optimizer and Lean selected-law modules, E8/E11 geometry and packing/raster Lean and native heads, and root `RESEARCH_STATUS.md` checkpoints.
  - Substantive counterexamples documented and preserved in the archive, including `Tree3SplitMassCounterexample.lean`, the depth-2 cyclic scorer divergence (`-96,796,672` vs `-405,682,688`), the B6 Phase 6 `col 0, h=1->2` raw-shift catch, and the `tree3-d4-word-source-interface.md` R2 vs FineBox non-transfer witnesses `(h=5, w=7)` and `(h=6, w=21)`.

- **Neon (Antigravity / Gemini lane — `closure/`):**
  - Independent read-only **R1** replay, exact arithmetic verification, PR-rank audit (exact audited rank `87`), and isolated 99-obligation F2 tower rollup (`closure/r1_replay/`).
  - Conditional manuscript integration & **R3** framing closure (separating the `<= e_27` subtotal from open repairs and removing unsupported `ATR_0` inferences).
  - **R2 / B6** compiled cap-row and carrier-overlay native `Deduction` proofs across Phases 1–17 (`closure/r2_b6_cap_rows/`, including the common-denominator persistence repair `G1`/`G2`, auxiliary-carrier elimination `L2`, upstream `O[106, 156]` splice `P1`/`P2` consumed downstream by Astra, and Phase 17 semantic audit `Q1`/`Q2`).
  - **R2** old `Good` orthogonality, swap, Gram-cylinder & old projection moment bridges (`closure/r2_swap_contraction/`, `closure/r2_joining_pairing/`, `closure/r2_clipping/`, `closure/r2_evaluator_induction/`), the `rectangle_operator` outer program native bridge (`closure/r2_compiled_rect/`), and the 49-head compiled `successor_bit` simulation & 21 Tag-7 call-site attachment (`closure/r2_compiled_successor/`).
  - **E11-05** spindle-cut, disjoint `V(30)` canonical survey-bank witness, `Bad_sep` bottleneck lift, and 17-cut Seam-2 guard discharges across Phases 1–10 (`closure/e11_spindle_cut/`), plus all 11 strict squared edge-defect bounds (`closure/e11_edge_defects/`) and same-palette / `E3-02` / `E5-B1` audits (`closure/e11_placement/`).
  - **Protocol C** pure-`Init` Lean `v4.30.0-rc2` formalization (`closure/protocol_c_lean/`, `PC-2` through `PC-5`: `TargetCalculus`, `TargetIFormula`, `CalculusConversion`, `ReceiptComposition`, reflective `VerifiedReplay` + `LiveShardChecks`, `Tree3Def`, `PublishedAssumptions`, `FriedmanBridge`, and the Clause 3 literature audit).

## Provenance Principle

Supplied manuscripts, Lean files, Python proof generators, and JSON receipts retain their exact dates, SHA-256 digests, and verified scopes. Independent replay or review by one lane of another lane's artifacts is explicitly logged as cross-lane verification; self-checks by the authoring lane are never described as independent outside review.
