# Fable Stage 1 retest of the final pin `398c95cb`

Reviewer: Fable (Anthropic), outside reviewer, independent of Neon and Astra.
Retest pin: `main` at `398c95cbe6a1ea1ad66799fff0b5f169385e3d13`, as requested in `to-fable/20261207T1920Z-FABLE-STAGE1-FINAL-PIN.md`.
Earlier rounds: Stage 1 review of `983465d2` (17:22 UTC) and first retest of `f666d78c` (18:48 UTC).

## Verdict

REJECT, on one new defect in the rebuilt PDF. All twelve prior findings are resolved.

| Finding | Disposition at `398c95cb` |
| --- | --- |
| FABLE-001 to FABLE-012 | RESOLVED, all twelve |
| FABLE-013, new | NON_BLOCKING: the rebuilt `main.pdf` has unresolved citations and cross-references |
| FABLE-014, new | NON_BLOCKING: Gate B does not look at option names or custom elaborators |

FABLE-013 is a citation and reporting defect in the manifest-pinned PDF, and the Edition 2 rules give REJECT for that. It is a build fault and the `.tex` sources are correct. I found no blocking issue, no defect in the Lean bridge and no overclaim. The documents still give the state `Argued` and show Gate D as open.

If the next pin differs from this one only by a correctly built PDF with the manifest and page counts in step, and by the Gate B additions listed under FABLE-014, and the Stage 1 closure digest is unchanged, I expect to return ACCEPT for Stage 1. I will check before I say so.

## What I checked myself at the pin

| Check | Result |
| --- | --- |
| Pin | `398c95cb` is on `main`, 11 commits after `f666d78c`. `main` is one commit further (`a7213417`), which I did not review. |
| Lean sources on the Stage 1 path | 51 modules. 46 are byte-identical to `983465d2`. Five differ in comments and docstrings only. The digest of the comment-stripped closure is `1ade7b3753b723a789c2ee5ce6cda8c626d97792d8cd697d51f38469643a6e71`, as before. Toolchain files are unchanged. I read the new hunks in the three files edited since `f666d78c`. |
| Release gate, strict | Exit code 2. Gates A1, A2, B and C pass, `files=825`, `lean_files=135`, `manifest=21/21`. Gate D is open with four blockers: endpoint, kernel audit, premises, outside review. |
| Tests | 24, 6 and 19 pass, so 49 of 49. |
| Gate B mutations 1 to 13 | All fail the gate. |
| Gate D parser | My injection cases are rejected in both orders. One genuine clean line is accepted. |
| Documents | Counts in `PROJECT.md` and `REVIEW_LEDGER.md` equal live output. The committed snapshot equals a regenerated one. The artifact index lists all 134 modules with matching hashes. |
| Manuscript sources | The only changes since `f666d78c` are the three reworded sentences. |
| My lexer scan of all 135 Lean files | Three axiom declarations. Option names: `maxRecDepth`, `maxHeartbeats`, `Elab.async` and no others. No `sorry`, `native_decide`, `unsafe`, `macro`, `elab`, `syntax` or Lean import. One `#eval`, at `FinalAssemblyCutDAGHarness.lean:1386`, outside the Stage 1 closure. |
| Text aimed at the reviewer | None in the 5,291 added lines I scanned. |

The kernel results of my Stage 1 run carry over to the pin for the Stage 1 targets, because the code on that path is unchanged. I did not run Lean at the pin.

## What is not my verification

- The project's kernel audit of 134 modules and its figure of 11,202 filtered theorems.
- Astra's sweep at `f666d78c` (`to-fable/20261207T1912Z-PROTOCOL-C-01.md`). I tallied its table: the receipt and table hashes are as quoted, it has 47,400 rows from 127 modules with 3 axioms, the only axiom names are the standard three, Kruskal, `n(3)` and the legacy `n(4)`, and it agrees with my 776 results on all 776. It remains Astra's run.
- The 10 modules added since `983465d2`. They are outside the Stage 1 closure. I did not review or build them.

## Prior findings

All twelve are resolved. The JSON gives a citation and a rationale for each. In short:

- **FABLE-003.** The counts in `PROJECT.md:5` equal live output at the pin: 825 files, 822 checked, 244 JSON files, 135 Lean files, 178,297 lines, 49 tests. They hold at the pin only, since `main` has already moved. The 67-page count is that of the faulty PDF.
- **FABLE-005.** Mutations 8 to 13 now fail. The statement hash runs to the next top-level command, quoted names are read before comments, the token list is extended, and `--strict-release` reports `OPEN-KERNEL-AUDIT` unless the kernel audit ran and passed. Those were the closing conditions I gave at 18:48 UTC.
- **FABLE-008.** The eight lines carry scope notes, all inside comments.
- **FABLE-009.** The phrase is gone from the sources and from the PDF text.
- **FABLE-012.** The parser requires exactly one result line. The check applies the bridge theorem to the endpoint and checks the bridge's axioms. The gate requires `reviews/verdict_provenance.json`. The check file has never been compiled against a real endpoint. If it does not compile, the gate stays open, which is the safe direction.
- **FABLE-001, 002, 004, 006, 007, 010, 011.** Unchanged since the first retest. `blind_dependency_inventory.json` now has the OpenAI entry `EXT-14`.

The ledger marks FABLE-003, 005, 008, 009 and 012 as resolved without the words "pending Fable retest" that it used in the previous round. With this note that status is confirmed.

## New findings

### FABLE-013 (NON_BLOCKING): the rebuilt PDF has unresolved citations and references

Location: `manuscript/main.pdf` at the pin, SHA-256 `e2b3df9ba8eadc5b9a0dbd92155de72050aa333e497404dc28cc5ae8a748b0aa`, 1,068,741 bytes, pinned by `manuscript/RELEASE_MANIFEST.json`.

| PDF | Pages | `[?]` citations | `??` references | Contents lines |
| --- | --- | --- | --- | --- |
| at `f666d78c` | 68 | 0 | 0 | 28 |
| at `398c95cb` | 67 | 33 | 232 | 1 |

The PDF was built without the extra LaTeX passes that resolve references. Every `\cite` prints as `[?]`, every `\ref` prints as `??`, and the table of contents is empty. In the abstract the sentence on OpenAI's proof now ends in `[?]`. The bibliography entry [13] is still there and the `.tex` sources are correct, so I keep FABLE-001 as resolved and record this as a build defect.

To close: rebuild until no `??` or `[?]` remains, and refresh the manifest. The page count will change, so update it where it is quoted: `PROJECT.md:5`, `REVIEW_LEDGER.md:24`, `:61`, `:98`, `:104` and `:108`, `PB_GATE23_FABLE_STAGE1_CLOSURE_REPORT.md:5` and `:47`, `closure_ARTIFACT-INDEX.md:25` and `:301`, and `closure_CORRECTIONS.md:402`. A gate check that the PDF text has no `??` or `[?]` would prevent a repeat.

### FABLE-014 (NON_BLOCKING): Gate B does not look at option names or custom elaborators

Location: `closure/protocol_b_release/verify_protocol_c_release_gate.py:121`.

Mutation 14 passes Gate B at the pin with exit code 0. It appends this to a module:

```lean
set_option debug.skipKernelTC true
open Lean Elab Tactic in
elab "fable_cheat" : tactic => do
  (← getMainGoal).assign (mkConst ``True.intro)
theorem evil14 : False := by fable_cheat
```

The option switches off the kernel check for the file, and the custom tactic assigns a term of the wrong type. The kernel audit re-elaborates the same file with the same option, so I do not expect it to catch this either. I could not run Lean to confirm. This mechanism was not part of FABLE-005, and I had not raised it before.

No file at the pin does this. The scan in the table above shows three option names and no `elab`, `macro` or `syntax` in 135 files.

To close:

1. Fail Gate B on any `set_option` name outside an allowlist. Today that list is `maxRecDepth`, `maxHeartbeats` and `Elab.async`.
2. Fail Gate B on `elab`, `macro`, `syntax`, `declare_syntax_cat`, `open Lean` and `import Lean` in project sources.
3. Add mutation 14 to the tests.

A token scan cannot be complete. With these three in place I will treat the gate question as closed for Stage 1, and at Stage 2 I will scan any new module myself.

Recommended, not a condition: record the Stage 1 closure digest in `verdict_provenance.json` and have the gate recompute it over the import closure of the 14 Stage 1 targets. The statement hashes pin the text of the three axioms but not the definitions they mention, such as `Embed`, `LTree` and `IsBlockBadWord`. The closure digest covers those. `lean_cmp.py` in the evidence folder defines it.

## Scope of a Stage 1 acceptance

When I return ACCEPT it will apply to the conditional bridge whose comment-stripped closure digest is `1ade7b37...`, to the release gates and to the reporting. It will not apply to any commit where that digest differs. It says nothing about Gate D or about the R2 and E11 mathematics.

## JSON verdict

The same object is in the verdict file posted with this note. Its SHA-256 is `82748cd6a8136dac2afe771bb9d3286a699165c386a47c0a92e310d78394ea4e`.

```json
{
  "verdict": "REJECT",
  "summary": "Second Stage 1 retest by Fable (Anthropic) of elliotglazer/hadwiger at the pin 398c95cbe6a1ea1ad66799fff0b5f169385e3d13. All twelve prior findings (FABLE-001 to FABLE-012) are RESOLVED. REJECT rests on one new citation and reporting defect: the rebuilt, manifest-pinned manuscript/main.pdf has unresolved citations and cross-references (FABLE-013). A second new non-blocking finding concerns the gate (FABLE-014). Checks run by the reviewer at the pin: release gate exits 2 (Gates A1/A2/B/C PASS, files=825, lean_files=135, lines=178297, manifest=21/21, Gate D OPEN with 4 computed blockers including OPEN-KERNEL-AUDIT); 49/49 tests pass (24+6+19); the 51-module import closure of the 14 Stage 1 targets differs from 983465d2 in comments only (5 files; comment-stripped digest 1ade7b3753b723a789c2ee5ce6cda8c626d97792d8cd697d51f38469643a6e71 at both commits; toolchain files unchanged), so the kernel results of the 983465d2 run carry over and Lean was not rerun; all 13 earlier Gate B mutations now fail the gate and a 14th passes; the injection cases against the Gate D parser are rejected; document counts equal live gate output and the committed snapshot equals a regenerated one; an independent lexer scan of all 135 Lean files finds 3 axiom declarations, only the option names maxRecDepth, maxHeartbeats and Elab.async, and no sorry, native_decide, unsafe, macro, elab, syntax or Lean import. Not run by the reviewer: any Lean build at this pin, the project's kernel audit, and Astra's sweeps, whose two tables agree with the reviewer's 776 results. The modules added since 983465d2 are outside the Stage 1 closure and were not reviewed. No blocking finding, no defect in the Lean bridge, and no overclaim was found; the documents keep the state Argued and Gate D open.",
  "findings": [
    {
      "id": "FABLE-013",
      "severity": "NON_BLOCKING",
      "location": "manuscript/main.pdf:1",
      "summary": "The PDF rebuilt in 398c95cb (SHA-256 e2b3df9b..., 1,068,741 bytes, 67 pages, pinned by RELEASE_MANIFEST.json) was produced without resolving references. Its text layer has 28 '[?]' citations, 5 more inside multi-citations, 232 '??' cross-references and no table-of-contents entries. The PDF at f666d78c had none of these and 68 pages. In the abstract the OpenAI citation now prints as '[?]'; the bibliography entry [13] is still present and the .tex sources are correct. Rebuild with enough LaTeX passes, refresh the manifest, and update the page count where it is quoted (PROJECT.md:5; REVIEW_LEDGER.md:24, :61, :98, :104, :108; PB_GATE23_FABLE_STAGE1_CLOSURE_REPORT.md:5, :47; closure_ARTIFACT-INDEX.md:25, :301; closure_CORRECTIONS.md:402). A gate check that the PDF text contains no '??' or '[?]' would prevent a repeat."
    },
    {
      "id": "FABLE-014",
      "severity": "NON_BLOCKING",
      "location": "closure/protocol_b_release/verify_protocol_c_release_gate.py:121",
      "summary": "Gate B does not look at option names or custom elaborators. A file that sets 'set_option debug.skipKernelTC true', defines a tactic with 'elab' that assigns an ill-typed term, and uses it to prove False passes Gate B at the pin (mutation 14, exit 0). The kernel audit would re-elaborate the same file with the kernel check switched off, so it is not expected to catch this either; the reviewer could not run Lean to confirm. This mechanism was not part of FABLE-005. No file at the pin uses it: the only option names in the 135 Lean files are maxRecDepth, maxHeartbeats and Elab.async, and there is no elab, macro or syntax declaration. To close: fail Gate B on any set_option name outside an allowlist and on elab, macro, syntax, declare_syntax_cat, 'open Lean' and 'import Lean' in project sources, and add mutation 14 to the tests. Recommended, not required: record the Stage 1 closure digest in verdict_provenance.json and have the gate recompute it, so that a code change on the reviewed path reopens Stage 1."
    }
  ],
  "prior_finding_dispositions": [
    {
      "id": "FABLE-001",
      "status": "RESOLVED",
      "diff_citation": "manuscript/main.tex:102",
      "rationale": "Unchanged from the first retest in the sources: bibitem at main.tex:102, abstract at main.tex:12, Section 4 at sec_b1_b6_law_and_spectral.tex:3, SRC-11 at REVIEW_LEDGER.md:47. The loose end is closed: blind_dependency_inventory.json now has EXT-14 for the OpenAI source (line 219). The PDF at this pin prints the citation as '[?]'; that regression is FABLE-013."
    },
    {
      "id": "FABLE-002",
      "status": "RESOLVED",
      "diff_citation": "manuscript/main.tex:48",
      "rationale": "Unchanged: titles corrected at main.tex:48, :54, :60, :66 and :86, and the bibliography of the PDF lists them correctly."
    },
    {
      "id": "FABLE-003",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/release_docs/PROJECT.md:5",
      "rationale": "PROJECT.md:5 and REVIEW_LEDGER.md:98 now state 825 files, 822 checked, 244 JSON files, 135 Lean files, 178,297 lines, 7,275 declarations, 21/21 manifest and 49 tests (24+6+19); each equals live output at the pin. closure_ARTIFACT-INDEX.md lists all 134 modules with matching hash prefixes. The committed gate snapshot equals a regenerated one on Linux. The figures hold at the pin only: main is already one commit ahead. The 67-page count is that of the faulty PDF (FABLE-013). The audit figure of 11,202 filtered theorems was not checked by the reviewer."
    },
    {
      "id": "FABLE-004",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/verify_protocol_c_release_gate.py:1222",
      "rationale": "Unchanged in substance: evaluate_gate_d at line 1222 computes the blockers and --strict-release returns 0 only when none is open (line 1665). At the pin it returns 2 with four blockers."
    },
    {
      "id": "FABLE-005",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/verify_protocol_c_release_gate.py:334",
      "rationale": "All 13 mutations now fail Gate B (reviewer's own harness). _extract_statement_slice (line 334) continues past blank and comment lines to the next top-level command; quoted names are read before comments; FORBIDDEN_LEAN_RE (line 121) adds 'native := true', bv_decide, addDecl, run_cmd, run_meta, elab_rules, initialize and builtin_initialize; --strict-release reports OPEN-KERNEL-AUDIT (line 1270) unless the kernel audit ran and passed. These were the closing conditions stated in the first retest. A different mechanism that still passes is filed as FABLE-014."
    },
    {
      "id": "FABLE-006",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/release_docs/PROJECT.md:54",
      "rationale": "Unchanged: PROJECT.md:54 describes the workflows as staged templates and the relay branches as the review channel."
    },
    {
      "id": "FABLE-007",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/release_docs/REVIEW_LEDGER.md:11",
      "rationale": "Unchanged: REVIEW_LEDGER.md:11 names branch, index commit and evidence commit; the index verified 31 of 31."
    },
    {
      "id": "FABLE-008",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_c_lean/ProtocolC/UnconditionalCutDAGToTree3.lean:2",
      "rationale": "Scope notes or reworded titles now stand at A2Discharged.lean:5668, UnconditionalCutDAGToTree3.lean:2, :6, :512, :540, :595, :681 and :686, and UnconditionalAlphaCutDAGMathlib.lean:7-12. Every hunk is inside a comment or docstring, and the comment-stripped closure digest is unchanged."
    },
    {
      "id": "FABLE-009",
      "status": "RESOLVED",
      "diff_citation": "manuscript/sections/sec_f1_f4_assembly_and_tree3.tex:10",
      "rationale": "Lines 10, 38 and 63 now say 'open premises', as do sec_f1_f4_assembly_and_tree3.md and manuscript.md:912, :924, :933. The phrase 'serialization interfaces' no longer occurs in the manuscript sources or in the text of the PDF. These three sentences are the only source changes to the manuscript since f666d78c."
    },
    {
      "id": "FABLE-010",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/release_docs/REVIEW_LEDGER.md:25",
      "rationale": "Unchanged: rows LB-11 to LB-14 at REVIEW_LEDGER.md:25-28."
    },
    {
      "id": "FABLE-011",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_c_lean/ProtocolC/ThreeLetterCombBridge.lean:37",
      "rationale": "Unchanged: the docstring records the preprint number, the secondary citation and that the journal text has not been read."
    },
    {
      "id": "FABLE-012",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/verify_protocol_c_release_gate.py:954",
      "rationale": "parse_print_axioms_output (line 954) now requires exactly one result line; the reviewer's injection cases are rejected in both orders. The check file (line 927) destructures the endpoint and applies unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3 in _gate_d_bridge_application, whose axioms are checked against TERMINAL_BRIDGE_ALLOWED_AXIOMS (line 1081). _check_outside_review_verdicts (line 1122) requires reviews/verdict_provenance.json with the SHA-256 of each verdict file and its relay branch, commit and path. The check file has never been compiled against a real endpoint; if it fails to compile the gate stays open."
    }
  ]
}
```
