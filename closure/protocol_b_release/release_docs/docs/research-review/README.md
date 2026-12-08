# Research Review Guide (Protocol B & Protocol C, Edition 2)

This repository follows **Protocol B (Edition 2)** for independent outside review and **Protocol C (Edition 2)** for formal verification relative to published theorems, as published in [`https://github.com/elliotglazer/protocols`](https://github.com/elliotglazer/protocols) (Framework Edition 2, November 13, 2026).

> **Scope & Status Notice (December 7, 2026):** The unconditional `TREE(3)` upper bound for a finite six-chromatic unit-distance graph remains **open**. `R1` (`B1-03`: $G_{\mathrm{raw}} \to \exists u\, I(u)$) and `R3` (conditional manuscript framing) are closed. `R2`, `E11-05`, and full unconditional `Protocol C` discharge remain open. Passing automated replays verifies reproducibility of the checked artifacts; it does **not** establish that unclosed upstream hypotheses hold.

---

## 1. Core Review Principles (Protocol B, Edition 2)

1. **Two Independent Reviewers for Substantive Changes:** Mathematical arguments, proof-generator scripts (`unit-distance-cutoff/`, `closure/`), Lean 4 modules (`closure/protocol_c_lean/`), and policy updates require independent review without unresolved blocking findings. Self-review by the author of a PR or shard never satisfies outside-review requirements.
2. **Distinction Between Automated Checks and Mathematical Acceptance:**
   - Replaying Python `Deduction` scripts, streaming sequent pricers, `tree3_rw_bar.audit`, or `lean` builds verifies that the formal derivations and finite checks compile and match their recorded SHA-256 digests.
   - Mathematical acceptance additionally requires verifying that every theorem statement faithfully matches the claimed target AST, that no hidden proxy or carrier mismatch was introduced, and that all remaining premises are stated transparently.
3. **Explicit Admin Override Rules:** A repository administrator may explicitly override an individual recorded finding or incomplete-scope item, one item at a time, naming the administrator and rationale. Any overridden item is permanently marked **not outside reviewed**. An override never repairs a mathematical gap.
4. **Complete-Manuscript Rule for Official Claims:** Focused proof shards and Lean modules may be merged incrementally as clearly scoped conditional artifacts. Before promoting any official new unconditional theorem or global proof-length bound, maintainers must integrate all closed components into the complete manuscript (TeX project + matching built PDF) with synchronized receipts and independent review.
5. **Audit-History Preservation:** All substantive mathematical counterexamples, interface mismatches, and repairs are tracked permanently in [`../../closure_CORRECTIONS.md`](../../closure_CORRECTIONS.md) and dated dossiers under [`../audit-history/`](../audit-history/PROTOCOL.md).

---

## 2. Protocol C Requirements for Lean 4 Artifacts (`closure/protocol_c_lean/`)

All Lean 4 contributions are reviewed against the five clauses of **Protocol C (Edition 2)**:

- **Clause 1 (Target Faithfulness):** Formal targets (`exists_u_I_form`, `NatDed`, `RWProof`, `TREE3`) match the repository's concrete mathematical objects bit-for-bit (`exists_u_I_form` = `22,991` ASCII bytes, SHA-256 `628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa`).
- **Clause 2 (Transparent Assumptions & Scope):** The manuscript and documentation report the exact same hypotheses and limitations as the Lean theorem statements (`Protocol C formal verification relative to published-theorem assumptions`).
- **Clause 3 (Faithful Published-Theorem Axioms Only):** Every `axiom` in `ProtocolC/PublishedAssumptions.lean` must state a final peer-reviewed published theorem faithfully on concrete types (currently only `PA-01` Kruskal 1960 *Trans. AMS* 95:210–225 and `PA-02` Friedman 2001 *JCT-A* 95:102–144). Unpublished or unreviewed mailing-list posts (explicitly including FOM #271–#273) are prohibited as axioms and must either be proved in Lean or exposed as explicit conditional theorem parameters (`A2ControlledDescentContract`, `CombStartupAndPaddingContract`).
- **Clause 4 (Kernel-Discharged Computation):** Zero `sorry`, zero `admit`, zero `native_decide` (`Lean.ofReduceBool`), zero `unsafe`. Every public theorem is audited via `#print axioms`. Any check executed only in Python is explicitly labeled an external attestation, not a kernel-discharged proof.
- **Clause 5 (Independent Reproducibility):** Pure-`Init` Lean `v4.30.0-rc2` build with zero Mathlib dependency, zero hardcoded paths, and `< 1 GB` peak RSS per module.

---

## 3. Outside-Contributor Pull Request Checklist

Before opening a pull request, verify:

1. **Exact Scope:** State clearly whether the PR closes a conditional bridge, repairs a counterexample, adds a Lean proof, or updates documentation.
2. **Portability & Hygiene:** Confirm zero hardcoded machine paths, zero `__pycache__/` files, and zero private mailbox transcripts.
3. **Replay Output:** Attach the exact command run (`PYTHONDONTWRITEBYTECODE=1 python3 -B ...` or `lean ...`), exit code, verified SHA-256 digest(s), and peak memory.
4. **Honest Boundaries:** List every remaining open premise or external dependency explicitly; never silently substitute a weaker proxy formula or omit an unclosed antecedent.
5. **Audit Integration:** If addressing a prior finding or counterexample, link the corresponding entry in [`../../closure_CORRECTIONS.md`](../../closure_CORRECTIONS.md) and follow [`../audit-history/PROTOCOL.md`](../audit-history/PROTOCOL.md).
