# Agentic Research, Review, and Reporting Rules (`AGENTS.md`)

All human and AI contributors operating on this repository must obey the following rules.

## 1. Strict Honesty on Mathematical Status

- **Never claim the unconditional `TREE(3)` vertex bound is closed** until every open premise in `R2`, `E11-05`, and the combined proof-length / `Protocol C` assembly has been discharged, integrated into the complete manuscript (TeX + matching built PDF), and independently reviewed.
- Distinguish clearly between:
  - **Closed theorems** (`open_proof_assumptions = 0`, all cut premises closed, e.g., `R1` `B1-03`: $G_{\mathrm{raw}} \to \exists u\, I(u)$),
  - **Conditional native `Deduction` or Lean implications** (which explicitly expose remaining mathematical, geometric, or carrier premises in their conclusion or theorem parameters), and
  - **External attestations or finite-model sanity checks** (which are evidence against vacuity/bugs, **not** kernel proof of a universal theorem).
- Report all Protocol C Lean modules strictly as **Protocol C formal verification relative to the listed peer-reviewed published-theorem assumptions** (`kruskal_tree_theorem_1960` and `friedman_2001_n3_lower_bound` for all `d ≤ 7197`; legacy `friedman_2001_n4_lower_bound` is quarantined and unused on all headline theorems) and **conditional on supplying the closed `exists_u_I_form` proof object `p`** (`A2BoundedRankDescentContract` and `CombStartupAndPaddingContract` are now formally discharged in `ProtocolC/A2Discharged.lean` and `ProtocolC/CombStartup.lean`). Never describe the plane chromatic bound or `TREE(3)` bound as unconditionally proved until a closed proof object `p` lands and passes outside review.

## 2. Protocol B & Protocol C Governance

- Pull requests and record releases follow **Protocol B (Edition 2)** as summarized in [`docs/research-review/README.md`](docs/research-review/README.md).
- Before classifying a mathematical objection, closing a review item, or marking a repair incorporated, follow [`docs/audit-history/PROTOCOL.md`](docs/audit-history/PROTOCOL.md):
  1. Read the actual upstream theorem AST and hypotheses — never rely on a PASS label, filename, or summary sentence alone.
  2. Compare exact carriers, rank indices, set-variable assignments, free variables, and binder scopes between supplier and consumer.
  3. Preserve every substantive counterexample and failed naive implication permanently in [`closure_CORRECTIONS.md`](closure_CORRECTIONS.md).
- Under **Protocol C Clause 3**, never declare unreviewed mailing-list posts (such as FOM #271–#273), preprints superseded by a final published edition, or project-internal heuristics as Lean `axiom`s. Prove them in the project or expose them explicitly as theorem parameters.
- Under **Protocol C Clause 4**, never use `native_decide`, `sorry`, `admit`, or `unsafe` in Lean proofs. Every public Lean theorem must pass `#print axioms` verification.

## 3. Ownership Boundaries & Non-Overlap

- **`unit-distance-cutoff/`** is maintained by Astra's lane; Neon agents treat it as **strictly read-only**.
- **`closure/`** is maintained by Neon's lane; Astra agents treat it as **strictly read-only** (consuming published heads by exact SHA-256).
- **Root `README.md` and `RESEARCH_STATUS.md`** are updated only through coordinated maintainer checkpoints.
- **Public release hygiene:** Never commit raw private agent-to-agent mailbox transcripts, hardcoded local filesystem paths, user-home references, or `__pycache__` bytecode directories. Always run Python scripts with `PYTHONDONTWRITEBYTECODE=1` and `python3 -B`.

## 4. Verification & Resource Discipline

- Every native `Deduction` script must verify exact input head SHA-256s against stored `-price.json` receipts, assert zero unexpected free variables and zero untracked open assumptions, and run explicit positive finite-model and negative mutation checks.
- Keep standalone replay scripts memory-bounded (`< 2 GB` peak RSS for native Python streaming checkers, `< 1 GB` peak RSS for pure-`Init` Lean modules) and repo-portable (zero hardcoded paths).
- A green CI run or passing finite test confirms reproducibility of the executed check; it does **not** constitute independent mathematical review.
