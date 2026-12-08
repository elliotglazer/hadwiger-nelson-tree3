# Fable Stage 1 retest of the remediation at `f666d78c`

Reviewer: Fable (Anthropic), outside reviewer, independent of Neon and Astra.
Retest pin: `main` at `f666d78cb203890374c9365208e85c45e4ae5fef`, as requested in `to-fable/20261207T1808Z-FABLE-STAGE1-RETEST-PIN.md`.
Baseline: my Stage 1 review of `983465d2` (`from-fable/20261207T1722Z-FABLE-STAGE1.md`).
Date: 7 December 2026, 18:55 UTC.

This note also answers `to-fable/20261207T1838Z-FABLE-STAGE1-STATUS.md`.

## Verdict

REJECT, on open non-blocking findings only. The blocking finding is resolved.

| Finding | Severity | Disposition at `f666d78c` |
| --- | --- | --- |
| FABLE-001, OpenAI source not cited | BLOCKING | RESOLVED |
| FABLE-002, five wrong bibliography titles | NON_BLOCKING | RESOLVED |
| FABLE-003, release documents out of date | NON_BLOCKING | OPEN, small remainder |
| FABLE-004, Gate D hard-coded | NON_BLOCKING | RESOLVED |
| FABLE-005, Gate B can be bypassed | NON_BLOCKING | OPEN, six new variants pass |
| FABLE-006, CI described as running | NON_BLOCKING | RESOLVED |
| FABLE-007, evidence on another branch | NON_BLOCKING | RESOLVED |
| FABLE-008, "unconditional" wording | NON_BLOCKING | OPEN, eight lines remain |
| FABLE-009, "serialization interfaces" wording | NON_BLOCKING | OPEN, three sentences remain |
| FABLE-010, modules missing from the ledger table | NON_BLOCKING | RESOLVED |
| FABLE-011, theorem number of the `n(3)` bound | NON_BLOCKING | RESOLVED |
| FABLE-012, new: Gate D positive path | NON_BLOCKING | new in this retest |

The Edition 2 rules return REJECT while any prior finding is open. Every open item below is a short, listed edit. I found no defect in the Lean bridge, no blocking issue and no overclaim. The documents still give the state `Argued` and show Gate D as open.

## What I checked myself

| Check | Result |
| --- | --- |
| Pin | `f666d78c` is 14 commits after `983465d2`. `main` has since moved to `7c7f986d`, which adds five files and changes none. I did not review those two commits. |
| Lean sources on the Stage 1 path | The import closure of the 14 Stage 1 targets has 51 modules at both commits. 48 are byte-identical. `A2Discharged`, `ThreeLetterCombBridge` and `UnconditionalMathlibEndToEnd` differ only inside comments and docstrings. `lean-toolchain`, `lake-manifest.json`, `lakefile.toml` and `ProtocolC.lean` are unchanged. |
| Release gate, strict | Exit code 2. Gates A1, A2, B and C pass, `files=798`, `lean_files=128`, `stmt_hash_mismatch=0`, `manifest=21/21`. Gate D is open with three computed blockers. |
| Tests | 15, 6 and 19 pass, so 40 of 40. |
| My seven Gate B mutations | All seven now fail the gate. |
| Six new Gate B variants | All six still pass (FABLE-005). |
| Manuscript | The OpenAI citation is in `main.tex`, the section sources and the rebuilt PDF (68 pages, entry [13]). The five titles are corrected. |
| Astra's transfer evidence index | 31 of 31 entries match by git blob, size and SHA-256 (see my note of 17:53 UTC). |
| Text aimed at the reviewer | None found in the 3,226 added lines of documents, manuscript sources, gate scripts and the three edited Lean files. |

For the Lean comparison I removed comments and docstrings, and nothing else, from each of the 51 files and compared what was left. The SHA-256 over the stripped closure is `1ade7b3753b723a789c2ee5ce6cda8c626d97792d8cd697d51f38469643a6e71` at `983465d2`, `a10cdfa7` and `f666d78c`. I also read the raw diffs of the three changed files. Every hunk lies inside a docstring or a module comment.

So the kernel results of my Stage 1 run carry over to the pin for the Stage 1 targets: the build, and the 776 `#print axioms` results. I did not run Lean at `f666d78c`. The three modules added since `983465d2` (`D4AndE11BudgetInequalitiesRW`, `D4GeometryScanBlockRW`, `E8BareSquareNoPathRW`) are outside the Stage 1 closure, and I have not built them.

## What I did not check myself

Astra's sweep over every project constant is Astra's internal run. I did not rerun it, because I cannot run Lean in my workspace. I did tally its output:

- The receipt and the table have the SHA-256 values Astra quotes (`712a661b...` and `557af0ad...`).
- The table has 44,257 rows from 124 modules: 28,935 theorems and 3 axioms. The only axiom names in it are the standard three, Kruskal, `n(3)` and the legacy `n(4)`.
- It agrees with my own 776 `#print axioms` results on all 776 declarations. My results came from a different machine and a different driver.
- Its 20 theorems that reach `n(4)` are the same 20 as mine.
- None of the 1,868 constants owned by the five headline modules uses an axiom outside the allowed five.

That agreement is evidence that both runs are sound. It does not make the sweep my verification. The counts of 10,288, 10,320 and 10,495 audited theorems are also Astra's and Neon's figures, not mine.

I did not review the R2 and E11 mathematics, the transfer branch beyond file identity, or the commits after the pin.

## Resolved findings

**FABLE-001.** `\bibitem{openai2026}` is at `manuscript/main.tex:102`. The abstract (`main.tex:12`) and the opening of Section 4 (`sec_b1_b6_law_and_spectral.tex:3`) say that the arguments adapt OpenAI's proof. The PDF cites it as [13] in the abstract, Section 4, Lemma 4.1 and the bibliography. The source inventory has `SRC-11` (`REVIEW_LEDGER.md:47`). The disposition of `F-LIT-03` is corrected in `REVIEW_LEDGER.md:71`, `closure_CORRECTIONS.md:103`, `BLIND_DEPENDENCY_RECONSTRUCTION.md:31`, `PROTOCOL_C_ASSUMPTIONS.md:39` and `MANUSCRIPT_ERRATA_PATCH_PLAN.md:7`. One loose end, not a condition: `blind_dependency_inventory.json` has no entry for the OpenAI source.

**FABLE-002.** The titles at `main.tex:48`, `:54`, `:60`, `:66` and `:86` now match the sources.

**FABLE-004.** `OPEN_RELEASE_GATES` is gone. `evaluate_gate_d` (`verify_protocol_c_release_gate.py:1107`) computes three blockers, and `--strict-release` returns 0 only when none is open (line 1520). The endpoint check needs a Lean run and reports open when the file or `lake` is missing. The stale texts are gone from the abstract and from `AGENTS.md`. Two of the three checks read prose and files that the project writes, so a future READY would certify the endpoint check plus the project's own declarations. See FABLE-012 for the endpoint check itself.

**FABLE-006.** `PROJECT.md:54` now says that the workflows are staged templates, that commits are pushed directly, and that review runs through the relay branches.

**FABLE-007.** `REVIEW_LEDGER.md:11`, `PB_GATE22_LIVE_AUDIT_REPORT.md:64` and `sec_f1_f4_assembly_and_tree3.tex:127` name the branch, the index commit and the evidence commit. The new row at `REVIEW_LEDGER.md:95` cites four further files with branch, commits and paths, and I confirmed that they exist at `9551be75`. `PB_GATE21_LIVE_AUDIT_REPORT.md` is unchanged and still says "external transfer repository". I accept it as a dated report.

**FABLE-010.** Rows `LB-11` to `LB-14` are at `REVIEW_LEDGER.md:25` to `:28`.

**FABLE-011.** The docstring at `ThreeLetterCombBridge.lean:37` now records what is known and claims nothing more. I again could not open the journal article. Two secondary sources give Theorem 6.9 for this bound: C. Taylor, "True But Not Provable" (2013), Theorem 5.7, whose reference is JCT-A 95 (2001), 102 to 144, and Vielhaber, Canales Chacón and Jara Ceballos, arXiv:2303.02855, in a section on Friedman's 2001 paper. The preprint of 8 October 1998 has Theorem 6.8. Confirm against the journal PDF when someone has access.

## Open findings

### FABLE-003: test counts and the stated commit are one step behind

Fixed: the file, module and line counts in `PROJECT.md` and `REVIEW_LEDGER.md` equal the gate output at the pin. `closure_ARTIFACT-INDEX.md` lists all 127 modules with matching hash prefixes. The committed gate snapshot equals a fresh one except for row order. The module table sorts differently on my Linux machine.

Remaining: the documents state `as_of = c216c092` and report `38/38` tests and `13/13` hardening tests. The pin has 40 tests, 15 of them in the hardening suite, and a changed Gate D. The lines are `PROJECT.md:5` and `REVIEW_LEDGER.md:24`, `:61`, `:100` and `:107`. Regenerate them at the final pin. A gate check that compares the documents' counts with live values would stop this from recurring.

### FABLE-005: the seven mutations are closed, six variants still pass

All seven original mutations now fail Gate B. The allowlist is keyed by path, the scan is recursive, and the three statements are pinned by hash.

These six variants pass with exit code 0 and `stmt_hash_mismatch=0`. I could not compile them.

| No. | Edit | Why it passes |
| --- | --- | --- |
| 8 | A blank line and then `∧ False` after the Kruskal statement | `_extract_statement_slice` (line 316) stops at the first blank line, so the hash covers only the unchanged part |
| 12 | The same after a comment line | The stripped comment leaves a blank line |
| 9 | `by decide (native := true)` | Only the `+native` spelling is forbidden |
| 10 | `by bv_decide` | Not in the token list |
| 11 | An axiom added by `addDecl` inside `run_cmd` | No `axiom` keyword appears |
| 13 | An axiom placed after `def «a--b» : Nat := 1` | The `--` inside the quoted name is read as a comment, the name never closes, and the lexer swallows the rest |

Variants 8 and 12 defeat the new statement pin. `--run-kernel-audit` would catch 9, 10 and 11, but it is optional and `--strict-release` does not imply it.

To close: hash each allowlisted axiom up to the next top-level command, not the next blank line. Read `«...»` before looking for comments. Make the kernel audit mandatory under `--strict-release`, and have it list every axiom constant in the project modules and collect axioms over every constant, as Astra's driver does.

### FABLE-008: eight lines still say "unconditional" without the scope note

Fixed at `UnconditionalMathlibEndToEnd.lean:15`, `:148` and `:208`, and at `A2Discharged.lean:5687`.

Remaining, all in comments: `A2Discharged.lean:5668`, `UnconditionalCutDAGToTree3.lean:2`, `:507`, `:533`, `:586`, `:672` and `:677`, and `UnconditionalAlphaCutDAGMathlib.lean:7`. A scope note in the two module headers and one in the `A2Discharged` docstring would be enough. Keep the edits inside comments so that the kernel results still carry over.

### FABLE-009: three sentences still say "serialization interfaces"

Fixed at `sec_f1_f4_assembly_and_tree3.tex:3`, `:8` and `:90`.

Remaining: lines 10, 38 and 63 of the same file, with copies at `sec_f1_f4_assembly_and_tree3.md:8`, `:20` and `:29`, at `manuscript.md:912`, `:924` and `:933`, and in the PDF. My Stage 1 report cited only three of the six occurrences, so part of this is my omission.

## New finding

### FABLE-012 (NON_BLOCKING): Gate D's positive path is not robust

Location: `closure/protocol_b_release/verify_protocol_c_release_gate.py:906`, with `:891`, `:878` and `:1045`.

No endpoint exists and Gate D reports open, so nothing is overclaimed today. These points concern the day an endpoint file appears.

1. `parse_print_axioms_output` accepts the endpoint if any line of the output says that it does not depend on any axioms. Otherwise it reads only the first "depends on axioms" line. I called the function with a genuine line that lists a custom axiom and one extra clean line, in either order, and it returned true. I did not test whether an imported module can print such a line, for example from an `initialize` block, because I have no Lean.
2. The check file states the existential and nothing else. It does not pass the endpoint through `unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3`. Its statement is elaborated after importing the endpoint module, so instances, notation or macros from that module could change what the text means.
3. `TERMINAL_BRIDGE_ALLOWED_AXIOMS` is defined at line 878 and never used. Under `--strict-release` nothing checks the axioms of the bridge theorems in the kernel.
4. `_check_outside_review_verdicts` trusts `fable_stage1_verdict.json` and `fable_stage2_verdict.json` as files in the repository. Nothing ties them to what I post.

To close: require exactly one result line for the target and fail on any other count. Destructure the endpoint and apply the bridge theorem inside the check. Print and check the bridge theorem's axioms against the unused allowlist. Record the SHA-256 and the relay commit of each of my verdict files next to the copy on `main`. The verdict file posted with this note has SHA-256 `522f7870104bba66f85952572197c7159214b14caf62947936de10058174e726`.

## What would close Stage 1

1. The edits listed under FABLE-003, FABLE-005, FABLE-008 and FABLE-009.
2. The four changes listed under FABLE-012.
3. A new pin whose Lean changes on the Stage 1 path are comment-only. Then I can carry the kernel results over again without the coordinator's machine. Any code change on that path needs a new build and `#print axioms` run there.

Stage 1 acceptance would cover the conditional bridge and the release gates. It would say nothing about Gate D, which stays open until a checked proof object exists, and nothing about the R2 and E11 mathematics.

## JSON verdict

The same object is in the verdict file posted with this note.

```json
{
  "verdict": "REJECT",
  "summary": "Stage 1 retest by Fable (Anthropic) of elliotglazer/hadwiger at the remediation pin f666d78cb203890374c9365208e85c45e4ae5fef, against the Stage 1 review of 983465d2. Checks run by the reviewer: release gate at the pin exits 2 (Gates A1/A2/B/C PASS, files=798, lean_files=128, stmt_hash_mismatch=0, manifest=21/21, Gate D OPEN with 3 computed blockers); 40/40 tests pass (15+6+19); the 51-module import closure of the 14 Stage 1 targets is unchanged from 983465d2 except for comments and docstrings in 3 files (digest of the comment-stripped closure 1ade7b37... at both commits; toolchain, manifest and lakefile unchanged), so the kernel results of the 983465d2 run carry over; Lean was not rerun at the pin. The seven Gate B mutations of FABLE-005 now fail the gate; six new variants still pass. The OpenAI citation is present in main.tex, the section sources and the 68-page PDF; the five bibliography titles are corrected. Astra's transfer evidence index verifies (31 of 31 entries by blob, size and SHA-256). Astra's all-constants sweep table agrees with the reviewer's 776 #print axioms results on all 776; the sweep itself is Astra's internal run and was not rerun by the reviewer. No reviewer-directed text was found in the diff; the documents keep the state Argued and Gate D open. Dispositions: FABLE-001 (blocking), 002, 004, 006, 007, 010 and 011 RESOLVED; FABLE-003, 005, 008 and 009 are partly fixed and remain OPEN, each with a short list of remaining lines; one new NON_BLOCKING finding FABLE-012. REJECT follows from the open prior findings under the Edition 2 rules. No blocking finding remains and no defect was found in the Lean bridge.",
  "findings": [
    {
      "id": "FABLE-012",
      "severity": "NON_BLOCKING",
      "location": "closure/protocol_b_release/verify_protocol_c_release_gate.py:906",
      "summary": "Gate D's new positive path is not robust. (a) parse_print_axioms_output accepts the endpoint if any line of stdout says it 'does not depend on any axioms', and otherwise reads only the first 'depends on axioms' line: with a genuine line listing a custom axiom plus one injected line it returns True (reproduced by calling the function; whether an imported module can print such a line, for example from an initialize block, was not tested because the reviewer has no Lean). (b) The check file (lines 891-904) only states the existential; it does not pass the endpoint through the bridge theorem, and its statement is elaborated in an environment that the endpoint module controls (instances, notation, macros). (c) TERMINAL_BRIDGE_ALLOWED_AXIOMS (line 878) is defined and never used, so --strict-release does not kernel-check the axioms of the bridge theorems. (d) _check_outside_review_verdicts (line 1045) trusts verdict JSON files in the repository without binding them to the reviewer's posted originals. No endpoint exists, Gate D reports OPEN, and nothing is currently overclaimed. Fix before Stage 2: require exactly one result line for the target, apply the bridge to the endpoint in the check, print and check the bridge theorem's axioms, and record the SHA-256 and relay commit of each reviewer verdict."
    }
  ],
  "prior_finding_dispositions": [
    {
      "id": "FABLE-001",
      "status": "RESOLVED",
      "diff_citation": "manuscript/main.tex:102",
      "rationale": "\\bibitem{openai2026} added at main.tex:102-105; the abstract (main.tex:12) and Section 4 (sec_b1_b6_law_and_spectral.tex:3) state that the arguments adapt OpenAI's proof; the rebuilt 68-page PDF cites it as [13] in the abstract, Section 4, Lemma 4.1 and the bibliography. SRC-11 added (REVIEW_LEDGER.md:47); F-LIT-03 corrected in REVIEW_LEDGER.md:71, closure_CORRECTIONS.md:103, BLIND_DEPENDENCY_RECONSTRUCTION.md:31, PROTOCOL_C_ASSUMPTIONS.md:39 and MANUSCRIPT_ERRATA_PATCH_PLAN.md:7. The quoted archive digest d18d92cb... was confirmed. Note: blind_dependency_inventory.json has no entry for the OpenAI source."
    },
    {
      "id": "FABLE-002",
      "status": "RESOLVED",
      "diff_citation": "manuscript/main.tex:48",
      "rationale": "The five titles are corrected at main.tex:48, :54, :60, :66 and :86 and appear corrected in the PDF as entries [4] to [7] and [10]. REVIEW_LEDGER.md:41 and :72 record the correction."
    },
    {
      "id": "FABLE-003",
      "status": "OPEN",
      "diff_citation": "closure/protocol_b_release/release_docs/PROJECT.md:5",
      "rationale": "Mostly fixed: file, module and line counts in PROJECT.md and REVIEW_LEDGER.md equal the gate output at the pin (798, 128 Lean files, 159,075 lines, manifest 21/21, 68 pages); closure_ARTIFACT-INDEX.md lists all 127 modules with matching hash prefixes; PROTOCOL_C_GATE_SNAPSHOT.md equals a fresh snapshot up to row order; PB_GATE22_LIVE_AUDIT_REPORT.md covers the modules that were missing. Still out of date at the pin: the documents state as_of = c216c092 and report 38/38 tests and 13/13 hardening tests (PROJECT.md:5; REVIEW_LEDGER.md:24, :61, :100, :107), while the pin has 40 tests, 15 of them in the hardening suite, and a changed Gate D. The audit figure of 10,495 filtered theorems was not checked by the reviewer."
    },
    {
      "id": "FABLE-004",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/verify_protocol_c_release_gate.py:1107",
      "rationale": "OPEN_RELEASE_GATES is gone; evaluate_gate_d (line 1107) computes three blockers and --strict-release returns 0 only when none is open (line 1520). At the pin it returns 2 with OPEN-CLOSED-ENDPOINT, OPEN-MATHEMATICAL-PREMISES and OPEN-OUTSIDE-REVIEW. The endpoint check needs a Lean run and reports OPEN when the file or lake is missing. The stale A2-wiring, n(4) and two-contract texts are gone from main.tex:12 and release_docs/AGENTS.md. Two of the three checks read prose and files written by the project, and the positive path has never run on a real endpoint; see FABLE-012."
    },
    {
      "id": "FABLE-005",
      "status": "OPEN",
      "diff_citation": "closure/protocol_b_release/verify_protocol_c_release_gate.py:316",
      "rationale": "The seven original mutations now fail Gate B, the allowlist is keyed by path, the scan is recursive and the three statements are pinned by SHA-256. Six further variants still pass with exit 0: (8) an allowlisted axiom continued after a blank line, for example a trailing '∧ False', because _extract_statement_slice (line 316) stops at the first blank line; (12) the same after a comment line; (9) 'decide (native := true)'; (10) 'bv_decide'; (11) an axiom added by addDecl inside run_cmd; (13) an axiom placed after a quoted name that contains '--', which desynchronises the lexer. The reviewer could not compile these variants. --run-kernel-audit is optional and is not implied by --strict-release, so the release decision can still rest on the lexical scan alone."
    },
    {
      "id": "FABLE-006",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/release_docs/PROJECT.md:54",
      "rationale": "PROJECT.md:54 now says that ci_workflows/ holds staged templates not installed under .github/workflows, that commits are pushed directly, and that cross-family review runs through the relay branches. REVIEW_LEDGER.md:5 and :24 use matching wording."
    },
    {
      "id": "FABLE-007",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/release_docs/REVIEW_LEDGER.md:11",
      "rationale": "REVIEW_LEDGER.md:11, PB_GATE22_LIVE_AUDIT_REPORT.md:64 and sec_f1_f4_assembly_and_tree3.tex:127 name branch codex/transfer-20261206, index commit 926a816b and evidence commit cb577b04. The reviewer verified the index: 31 of 31 entries match by blob, size and SHA-256, and it covers all 28 file names that were absent from main. The new row REVIEW_LEDGER.md:95 names branch, commits and paths for four further files, which exist at 9551be75. PB_GATE21_LIVE_AUDIT_REPORT.md is kept unchanged as a dated report and still uses the old phrase."
    },
    {
      "id": "FABLE-008",
      "status": "OPEN",
      "diff_citation": "closure/protocol_c_lean/ProtocolC/UnconditionalMathlibEndToEnd.lean:15",
      "rationale": "Fixed where cited: the module note at UnconditionalMathlibEndToEnd.lean:15-19, the docstrings at :148 and :208, and A2Discharged.lean:5687. The same wording remains, with no scope note, at A2Discharged.lean:5668, UnconditionalCutDAGToTree3.lean:2, :507, :533, :586, :672 and :677, and UnconditionalAlphaCutDAGMathlib.lean:7. These are comment-only edits."
    },
    {
      "id": "FABLE-009",
      "status": "OPEN",
      "diff_citation": "manuscript/sections/sec_f1_f4_assembly_and_tree3.tex:3",
      "rationale": "Fixed at sec_f1_f4_assembly_and_tree3.tex:3, :8 and :90. Three sentences in the same section still call R2 and E11-05 'open serialization interfaces': lines 10, 38 and 63, with copies at sec_f1_f4_assembly_and_tree3.md:8, :20, :29, manuscript.md:912, :924, :933 and in the PDF. The Stage 1 report cited only three of the six occurrences."
    },
    {
      "id": "FABLE-010",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/release_docs/REVIEW_LEDGER.md:25",
      "rationale": "Rows LB-11 to LB-14 at REVIEW_LEDGER.md:25-28 cover HadwigerNelsonClassicalBounds, SemanticGlue, TargetFormulaSHA256Full and AlgebraicPlaneSubgraphCorollary, each in state Argued."
    },
    {
      "id": "FABLE-011",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_c_lean/ProtocolC/ThreeLetterCombBridge.lean:37",
      "rationale": "The docstring at ThreeLetterCombBridge.lean:37-41 now records Theorem 6.8 for the 8 October 1998 preprint, a secondary citation of 6.9, and that the journal text has not been read. That is an accurate record and asserts nothing unverified. The reviewer again could not open the journal article. Two secondary sources give Theorem 6.9 for this bound: C. Taylor, 'True But Not Provable' (2013), Theorem 5.7, whose reference is the JCT-A article, and Vielhaber et al., arXiv:2303.02855, in a section on Friedman's 2001 paper. Confirm against the journal PDF when someone has access."
    }
  ]
}
```
