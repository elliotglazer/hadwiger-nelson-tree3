# Audit Integration and Historical Claims Protocol

This protocol governs how mathematical objections, counterexamples, interface mismatches, and repairs are investigated, classified, and recorded in `docs/audit-history/` and `closure_CORRECTIONS.md`. It is modeled on the audit-history discipline established in `elliotglazer/diophantine-z-q` and Edition 2 of Protocol B and Protocol C.

---

## 1. Before Responding to an Objection or Counterexample

1. **Freeze exact targets by commit and SHA-256.** Identify the exact formula AST SHA-256, JSON receipt SHA-256, Lean declaration, or manuscript section under review.
2. **Read the actual formal statement — never rely on a summary or PASS label.** Inspect the exact quantifiers, free variables, set-variable indices (e.g., `V(0)` vs `V(30)` vs `V(3)`), PR rank tags, and binder scopes (`exists C, O` vs free `V0`).
3. **Classify the historical/upstream status separately from the current integration status:**
   - *Upstream / mathematical status:* `disproved (counterexample recorded)`, `prior proof verified`, `prior inputs found — connecting cut needed`, `genuinely new mathematics required`, `citation/attribution correction`, or `unresolved`.
   - *Integration / manuscript status:* `incorporated`, `partly incorporated`, or `open / pending`.
4. **Record both what was checked and what was NOT checked.** Finding that one conditional cut replays with `0` open proof assumptions does not imply its exposed antecedents hold; failing to find an upstream proof is not proof that none exists.

---

## 2. Before Marking a Repair Incorporated

1. **Verify exact syntactic compatibility at the cut boundary.** Confirm verbatim AST equality (by exact formula SHA-256, not just informal description) between the supplier's conclusion and the consumer's antecedent. Specifically audit:
   - Carrier set variables and rank-bank numbering (preventing collisions such as E11 `188` vs `914` on `V(0)` or `V3_674` vs `V0_914` on 11 ranks),
   - Full PR defining equations vs totality-only clauses (preventing silent semantic loss such as B6 Phase 17 `col 84` Field 5),
   - Denominator and normalization conventions (preventing false raw-shift monotonicity such as `sh' <= sh` at `col 0, h = 1 -> 2`),
   - Fixed-height word predicates across different arithmetic encodings (preventing false transfers such as R2 `0965235a...` vs FineBox `57577a8c...`),
   - Published-source provenance under Protocol C Clause 3 (excluding unreviewed mailing-list posts from Lean `axiom`s).
2. **Run positive finite-model and negative mutation checks.** Every new native `Deduction` or Lean checker must pass concrete positive models and reject targeted adversarial mutations (e.g., violated `meet_law`, flipped sign, mismatched cut formula, cycle, or under-declared RW cap).
3. **Obtain independent review.** A substantive repair must be reviewed by a lane or reviewer other than its author before being marked independently accepted. Repeated checks by the authoring agent do not count as independent review.
4. **Update receipts and dossiers together.** Any changed formula or manuscript section invalidates prior SHA-256 bindings until re-verified and logged in a dated dossier in this directory.

---

## 3. Dated Audit Dossiers in This Directory

- [`2026-12-06-R1-closure.md`](2026-12-06-R1-closure.md) — Independent read-only replay, AST equality check, PR-rank audit (`87`), and 99-obligation F2 tower rollup for closed **R1 (`B1-03`)**.
- [`2026-12-07-R2-b6-and-source-audit.md`](2026-12-07-R2-b6-and-source-audit.md) — Audit of **R2** (`r2_b6_cap_rows` Phases 1–17, `r2_swap_contraction`, `r2_compiled_rect`, `r2_compiled_successor`), counterexamples caught, and open upstream boundaries.
- [`2026-12-07-E11-spindle-audit.md`](2026-12-07-E11-spindle-audit.md) — Audit of **E11-05** (`e11_spindle_cut` Phases 1–10, `e11_edge_defects`, `e11_placement`), rank-bank collisions resolved, and open `MISS-1`..`MISS-5` boundaries.
- [`2026-12-07-Protocol-C-lean-audit.md`](2026-12-07-Protocol-C-lean-audit.md) — Audit of **Protocol C** Lean `v4.30.0-rc2` formalization (`PC-2`..`PC-5`), `#print axioms` verification, Clause 3 literature audit, and open conditional contracts.
