# `PB-FIX-02` Summary — Governance, Inventory, Literature & Corrections Remediation

**Scope:** Remediated all governance, dependency-inventory, literature-citation, and correction-ledger findings from `PB-M1` (Blind Dependency Reconstruction), `PB-M2` (Assembled-Proof Review), and Astra's `1102Z`/`1110Z` updates across all four owned deliverables.

## Files Updated (Zero Hardcoded Machine Paths)

1. `protocol_c_lean/PROTOCOL_C_ASSUMPTIONS.md`
   - Separated **Friedman (2001), *J. Combin. Theory Ser. A* 95(1):102–144 (DOI `10.1006/jcta.2000.3154`)** (`PA-02a`: peer-reviewed 3-letter lower bound $n(3) > A_{7198}(158386)$, wired via Astra's `Tree3ThreeLetterStartup.lean` [`27d67004`] removing `PA-02` for all `d ≤ 7197` — covering actual PR ranks `28`, `20`, `285`) from **Friedman's unpublished June 2000 / Nov 2001 lecture notes *"Enormous Integers in Real Life"*** (Section 8, Theorem 8.4, `NONPUB-04`) and FOM #271–#273 (`NONPUB-01..03`).
   - Updated `Aehlig--Beckmann` to *Ann. Pure Appl. Logic* **161**(6):711–736 (2010) (`F-LIT-02`), `Buchholz (1991)` to *Arch. Math. Logic* Vol. 30 **Issue 5–6** (pp. 277–296, DOI `10.1007/bf01621472`, `F-CONV-01e`), and logged `F-LIT-03` (`LIT-06`: `[de Grey--Exoo--Isbell 2018]` 3-way error vs de Grey 2018 / Exoo–Ismailescu 2020, $\chi \ge 5$), Moser–Moser (1961), Besicovitch (Mathlib), Sperner (1928), and Simpson / Friedman–McAloon–Simpson (`LIT-07..10`).
   - Split Lean trust boundaries explicitly into **Trust Boundary A** (pure-`Init` `PC-2..PC-5` + `PureIntegration.lean` `497d6570` + `Tree3ThreeLetterStartup.lean` `27d67004`) vs **Trust Boundary B** (Mathlib-backed `PC-1` `A1Decoder.lean` `448d16c6` + 19 semantic anchor modules).
   - Added Astra's `1102Z` scope note on `LiveShardChecks.lean` (`104`-node F1+R1 check is a structural topology/budget fixture with add-zero node formulas; `P10-1` and `arithmetic()` are real mathematical proofs), updated `PC-3` (`d7d6f4a3`), and noted E11 Phase 11 (`6/6` `st_guards` eliminated).

2. `protocol_c_lean/PROTOCOL_B_C_GOVERNANCE_DRAFT.md`
   - Updated `PROJECT.md` draft with dual Trust Boundaries A/B, `PA-02a` (`27d67004`) vs legacy `PA-02`, `freshY` / $g \notin \{x, y\}$ in `hDom`, explicit disclosure of `b6_original_baseline_scores` & `selected.ava` (`F-BOUNDARY-01`), conditional framing of Target T-2 against `RESEARCH_STATUS.md` (`codex/transfer-20261206`) (`65121f26`), and Astra's `1102Z` `LiveShardChecks.lean` scope note.
   - Updated `REVIEW_LEDGER.md` draft:
     - `LB-01..LB-09` synced with `PC-1` (`448d16c6`), `PC-3` (`d7d6f4a3`), `PureIntegration` (`497d6570`), `Tree3ThreeLetterStartup` (`27d67004`), and E11 Phase 11 (`6/6` `st_guards` eliminated).
     - Section 2 (`SRC-01..SRC-10`) expanded to full Sections 1–8 coverage including all 26 uncited standard mathematical theorems (`STD-01..26`), Moser–Moser (1961), Besicovitch (Mathlib), Sperner (1928), and $|\mathsf{ATR}_0| = \Gamma_0$ literature (`F-DEP-01`).
     - Section 3 (`CMP-01..CMP-07`) expanded to cover Trust Boundary A, `LiveShardChecks` (`1102Z` note), Trust Boundary B (`A1Decoder.lean` + 19 Lean anchors), and >45 Python scripts/receipts (`F-DEP-02`).
     - Section 4 unified Findings Ledger populated with `F-LIT-01`, `F-LIT-02`, `F-LIT-03`, `F-LIT-04`/`F-NONPUB-01`, `F-BOUNDARY-01`, `F-DEP-01`, `F-DEP-02`, `F-CONV-01`, `PB-M2-B01..B04`, and `F-OPEN-01`.
     - Section 5 Milestone Checklists updated to reflect completed `PB-M1` and `PB-M2` audits.

3. `protocol_b_release/release_docs/docs/audit-history/2026-12-07-Protocol-C-lean-audit.md`
   - Updated build/axiom table and Clause 3/4 audit to include `PC-1` (`448d16c6`), `PC-3` (`d7d6f4a3`), `PureIntegration.lean` (`497d6570`), `Tree3ThreeLetterStartup.lean` (`27d67004`), E11 Phase 11 (`6/6` `st_guards` eliminated), Astra's `1102Z` `LiveShardChecks.lean` scope note, dual Trust Boundaries A/B, and all `PB-M1`/`PB-M2` literature & governance updates.

4. `protocol_b_release/release_docs/closure_CORRECTIONS.md`
   - Added three new substantive entries:
     - **`C-09`**: `F-LIT-03` (`[de Grey--Exoo--Isbell 2018]` 3-way citation error in Lemma 4.1).
     - **`C-10`**: `PB-M2-B04` (`C = 87` PR rank confused with actual R1 sequent context `C = 210,715` and `W = 317,387,904,931,840`, fixed in `PC-3` `d7d6f4a3`, plus Astra `1102Z` `LiveShardChecks.lean` fixture scope note).
     - **`C-11`**: `F-LIT-01` & `PB-M1` / Astra `1102Z`/`1110Z` convergence separating Friedman (2001) *JCT-A* 95(1):102–144 (`n(3) > A_{7198}(158386)`, DOI `10.1006/jcta.2000.3154`) from unpublished June 2000 / Nov 2001 lecture notes Theorem 8.4 (`n(4)`), and documenting `Tree3ThreeLetterStartup.lean` (`27d67004`) eliminating `PA-02` for all `d ≤ 7197`.
