# Contributing and Reviewing

Mathematical corrections, counterexamples, dependency checks, proof-replay reports, Lean 4 formalizations, and proof-length improvements are welcome contributions. Please make each report specific enough that an independent reader can reproduce the exact issue from the repository state alone.

> **Current Mathematical Status (December 7, 2026):** The unconditional `TREE(3)` upper bound on the minimum vertex count of a six-chromatic unit-distance graph in $\mathbb{R}^2$ remains **open**. `R1` (`B1-03`: $G_{\mathrm{raw}} \to \exists u\, I(u)$) and `R3` (conditional manuscript framing) are closed; `R2`, `E11-05`, and full unconditional `Protocol C` formalization remain open. Passing CI or replaying a conditional shard verifies that the recorded computations and derivations reproduce; it does not establish that an unclosed premise holds.

Proposed changes follow **Protocol B (Edition 2)** and **Protocol C (Edition 2)** as documented in [`docs/research-review/README.md`](docs/research-review/README.md) and [`https://github.com/elliotglazer/protocols`](https://github.com/elliotglazer/protocols).

---

## 1. Mathematical & Counterexample Reports

Open an issue or pull request containing:

1. **Exact target identification:** Commit SHA, exact file path and SHA-256 digest, and the specific theorem, equation, receipt head, Lean declaration, or `Deduction` line under discussion.
2. **Exact gap or failure:** State clearly whether the finding is a **false statement** (with an explicit counterexample), an **incomplete justification** (missing connecting step or hypothesis check), an **interface/carrier mismatch** (e.g., mismatched rank banks or free-variable scopes), or a **citation/accounting issue**.
3. **Relevant hypotheses and conventions:** Quote the exact hypotheses, PR rank indices, set-variable assignments, or published-theorem conventions checked.
4. **Reproducible check:** Supply a minimal self-contained command (using `PYTHONDONTWRITEBYTECODE=1 python3 -B` for Python or standalone `lean` for Lean `v4.30.0-rc2`) that reproduces the issue or verifies the proposed repair.

All substantive counterexamples and repairs are preserved permanently in [`closure_CORRECTIONS.md`](closure_CORRECTIONS.md) and dated dossiers under [`docs/audit-history/`](docs/audit-history/PROTOCOL.md).

---

## 2. Pull Requests & Review Discipline

1. **Follow Protocol B (Edition 2):** Mathematical, proof-generator, and Lean changes require independent review under [`docs/research-review/README.md`](docs/research-review/README.md). Self-review by the author of a change is never sufficient for independent acceptance.
2. **Follow the Audit-Integration Protocol:** Before marking an objection resolved or claiming a repair is incorporated, verify the source statement, hypotheses, carrier/index alignment, and consuming passage under [`docs/audit-history/PROTOCOL.md`](docs/audit-history/PROTOCOL.md).
3. **Complete-Manuscript Rule for Official Claims:** Focused notes, shard scripts, and Lean modules are encouraged as incremental contributions. However, before promoting any new unconditional theorem or global proof-length record, maintainers must integrate the result into the complete manuscript (TeX source + matching built PDF) with synchronized receipts and independent review.
4. **Protocol C Rules for Lean 4 Contributions (`closure/protocol_c_lean/`):**
   - Zero `sorry`, zero `admit`, zero `native_decide` (`Lean.ofReduceBool`), zero `unsafe`, and zero project-specific axioms.
   - Any external published-theorem `axiom` must satisfy Protocol C Clause 3 (final peer-reviewed published edition, faithful hypotheses and conventions, zero opaque types, zero unreviewed mailing-list posts) and be documented prominently in `closure/protocol_c_lean/PROTOCOL_C_ASSUMPTIONS.md`.
   - Every public theorem must be audited with `#print axioms` and build cleanly under the pinned Lean toolchain (`v4.30.0-rc2`).
5. **Repository Hygiene & Portability:**
   - No hardcoded absolute machine paths, local user directories, or temporary workspace links.
   - No Python bytecode caches (`__pycache__/`, `*.pyc`) committed; always run scripts with `PYTHONDONTWRITEBYTECODE=1` and `python3 -B`.
   - Keep research receipts and public audit notes self-contained and reproducible; do not commit raw private agent-to-agent mailbox transcripts.
   - Respect shard ownership boundaries: `unit-distance-cutoff/` is maintained by Astra's lane, `closure/` by Neon's lane, and root status files by repository maintainers.
