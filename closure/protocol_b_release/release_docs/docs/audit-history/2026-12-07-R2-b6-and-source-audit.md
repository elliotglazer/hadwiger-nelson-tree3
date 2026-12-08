# Audit Dossier: 2026-12-07 — R2 Compiled B6 Cap Rows, Source Semantics, Outer Rectangle Program & Compiled Successor

- **Date:** 2026-12-07
- **Scope:** `closure/r2_b6_cap_rows/` (Phases 1–17), `closure/r2_swap_contraction/` (Phases 1–3), `closure/r2_compiled_rect/`, `closure/r2_compiled_successor/` (Phases 1–5), `closure/r2_joining_pairing/`, `closure/r2_evaluator_induction/`, `closure/r2_clipping/`, cross-checked against Astra `unit-distance-cutoff/` heads.
- **Overall Lane Status:** **OPEN** (substantial native `Deduction` infrastructure and cross-lane cuts verified with `0` open proof assumptions on their conditional targets; upstream single-carrier guards, `col 84`/`col 187` PR semantics, selector body `PC 262887 -> 323675`, and first-order pricing of the analytic Lean calibration remain open).

---

## 1. Key Mathematical Catches & Verified Repairs Across R2

1. **One-sided split-mass obstruction (`Tree3SplitMassCounterexample`, see `closure_CORRECTIONS.md` C-01):**
   - Verified 3-atom `twiceMass` counterexample (`16(a+b+c) >= 21 > 16`). Repaired in `r2_b6_cap_rows` Phases 4–4B (`prove_b6_two_sided_strict_cut_mp.py`, `< 2^551`) using two-sided finite additivity at a common denominator.
2. **Raw shift non-monotonicity `sh' <= sh` (`col 0, h = 1 -> 2`, C-02):**
   - Repaired in Phase 7B (`prove_b6_normalized_persistence_and_individual_discharge.py`): `G1` (`40eb31cf...`, `4,974` lines, `< 2^480`, `rw_bar.audit`-verified) proves common-denominator persistence at $2^{h'}$ with **zero** `sh' <= sh` assumption, and 13-head MP `G2` (`5f4e8f22...`, `< 2^566`) discharges Astra `2bc122ef`'s `individual` antecedent.
3. **Depth-2 cyclic scorer divergence (`-96,796,672` vs `-405,682,688`, C-03):**
   - Confirmed on the 4-element cyclic chart (`247` vs `976` entries at $4\times$ scale). Handled cleanly by per-branch calibration in Phase 8 `H2` (`6137f6cc...`, `< 2^581`), matching Astra's `Tree3CapSlopePrefix.lean`.
4. **Carrier Consolidation & Upstream Model Splice (Phases 10–16):**
   - Eliminated PR-bank coherence `80479dd4` (`J2` `73abcf57...`), score-bank 12-equation inventory (`K2`), auxiliary carrier `f8d5f8fa` (`L2` `0cada2b5...`), and `3e25edd0` (`M2` `5ad97c45...`, `< 2^581`).
   - Phase 15 `N2` (`9c516e4e...`, `< 2^602`) consumed Astra's `a2c42d9b` receiver; Phase 16 `P1`/`P2` (`3f040b50...`, `ccd26f75...`, 37-head MP, `< 2^602`) spliced authentic upstream `O[106, 156]` (`component`, `base`) from `95347087`/`e1862640` onto `V21`/`V23`.
   - **Cross-lane consumption verified:** Astra independently recovered `P2` as `tree3-incoming-phase16-source-head.json` (`ede43666...`), attached it to both sign branches (`86e63757...`, `< 2^712`), paid the 74-column mixed transport (`e924a8fa...`, `< 2^724`), and reconnected the physical source model (`< 2^736`).
5. **Phase 17 Four-Column Semantic Audit (`{84, 110, 177, 187}`, C-07):**
   - `Q1`/`Q2` (`6ae53d3b...`, `d812e55e...`, 38-head MP, `< 2^602`) rigorously separated authentic PR semantics (`{62, 139}` on both `O` & `C`; `{110, 177}` on `C[25]`/`C[36]` + `O[1078]`) from `col 84` (**totality-only** in `geometry-join` Field 5 `415c5bfa...`) and `col 187` (**genuinely absent** from both `C` and `O`, conditional extensional transport only, `130` PR functions + `1` predicate needed).

---

## 2. Companion R2 Native Bridges Audited

- **Same-$W$ Gram & Old Projection Moments (`r2_swap_contraction` Phase 3 + `r2_joining_pairing` Phase 3B):**
  - `P3-5` (`c8a18f89...`, `< 2^696`) constructs the exact `approx_optimizer_law` antecedent (Laws 0–3) and fires genuine modus ponens into `B2` (`34a974e4...`) $\to$ Astra `b0a3e1fb...` (`0` open proof assumptions; 6/6 mutation rejections passed).
- **Rectangle-Witness Outer Program (`r2_compiled_rect/`):**
  - 5 verified native `Deduction` modules (`r2-rect-outer-algebra` `aed22869...` `< 2^490` with `rw_bar.audit` core `64124895...`, `r2-scale-simple-scan` `34f76ec2...` `< 2^565`, `r2-scale-simple-value` `8521cd09...` `< 2^558`, `r2-rectangle-operator-outer-scan` `2aa5da67...` `< 2^612`, `r2-rectangle-operator-outer-correctness` `1022b5e4...` `< 2^621`).
  - Verbatim AST identity verified for `I_def`, `O_def` (`cfccadecd182...`), `A_def` (`728820df47...`), and `S_def`; exact equivalence proved against psd_pairs's `Z` table (`c203a88468...`); compiled target `1860b2bb...` (`172,455` rows) verified against trivial 1-atom, 5-atom, and 2 negative-control models.
- **Compiled `successor_bit` Frontend (`r2_compiled_successor/` Phases 1–5):**
  - 49 replayed native `Deduction` heads (`verify_all_heads.py`), including all 6 standalone arithmetic routines (`neq-diagonal`, `nmul`, `pairing`, `left`, `right`, `height`), all **21/21 literal call sites (`42/42` mode obligations)** discharged on Astra `5aba6e80...` (`29134785...`, `< 2^789` local), and the `PC 323675 -> PC 234564` handoff (`c91fee61...`, `< 2^644` composed) into Phase 4 `a2e5788f...`.

---

## 3. Open R2 Boundaries (Explicitly Unclosed)

1. **Single-carrier upstream supply for `32a6065f`:** `5` outer premises (`22` cols, `707` fns + `18` preds), `5/7` unrealized under-chart guards (`uc[2..6]`), `col 84` full PR graph equation (from `tree3_optimizer_origin_joint.assemble(chord_target=True)`), and `col 187` (`130` fns + `1` pred).
2. **Analytic law & calibration pricing:** Translating and pricing the Lean selected-law / Gram-calibration / ordinary-trial proofs (`Tree3JoinedOrdinaryTest.lean`, `Tree3CapSlopePrefix.lean`) inside the first-order target calculus.
3. **Remaining compiled frontend/selector blocks:** Tag-7 selector body `PC 262887 -> PC 323675`, non-Tag-7 tags `{3, 4, 5, 8, 9}`, and remaining ordinary frontend instruction occurrences (`1,332` as of Dec 7, 2:47 a.m. PT).
