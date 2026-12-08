# Fable Stage 1 retest of the replacement pin `c406de11`

Reviewer: Fable (Anthropic), outside reviewer, independent of Neon and Astra.
Retest pin: `main` at `c406de116bdd232c6b564c4e7b8f085ff4a6ae8b`, as requested in `to-fable/20261207T1953Z-FABLE-STAGE1-ACCEPT-PIN.md`.
Earlier rounds: review of `983465d2` (17:22 UTC), retests of `f666d78c` (18:48 UTC) and `398c95cb` (19:34 UTC).

## Verdict

ACCEPT for Stage 1, at this pin and within the scope stated below.

| Finding | Disposition at `c406de11` |
| --- | --- |
| FABLE-001 to FABLE-014 | RESOLVED, all fourteen |
| FABLE-015, new | NON_BLOCKING: two small leftovers, carried forward |

There is no blocking finding. Gate D remains open and the documents say so. The weakest state in the ledger is still `Argued`.

The Edition 2 rule for ACCEPT asks for no new blocking finding and every prior finding resolved with a citation. Both hold. At 19:34 UTC I named the conditions for acceptance: a correctly built PDF with manifest and page counts in step, the three Gate B additions, and an unchanged closure digest. All three are met. FABLE-015 is clerical. It touches no mathematical claim and no review state, so I carry it forward and do not hold acceptance for it.

## Scope

This acceptance covers:

1. The conditional bridge as stated in Lean. That is `unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3` and the other theorems of the 51 modules in the import closure of the 14 Stage 1 targets, with hypotheses `p`, `checkDomain p` and `rwLen p ≤ tower 1000`.
2. The two published axioms, `kruskal_tree_theorem_1960` and `friedman_2001_n3_lower_bound`, as faithful statements of published results.
3. The release gates, as far as I tested them, and the reporting at this pin.

It is tied to the comment-stripped closure digest `1ade7b3753b723a789c2ee5ce6cda8c626d97792d8cd697d51f38469643a6e71`. It does not apply to a commit where that digest differs.

This acceptance does not cover:

1. Gate D. No proof object `p` exists, so every headline theorem is still an implication with an unproved antecedent.
2. The R2 and E11 mathematics, and any correspondence between the Lean theorems and the paper-level bounds in the manuscript.
3. The 92 modules outside the closure, including the compiled shard modules added since `983465d2`, and the commits after the pin.
4. The theorem number of the `n(3)` bound in the journal edition, which nobody here has read.

Where a ledger row asserts both a Lean statement in the closure and paper-level mathematics, only the Lean statement is covered.

## Evidence, and whose it is

Mine, at `983465d2`:

- Clean-room `lake build` of all 124 modules and `#print axioms` on 776 declarations under Lean 4.30.0-rc2. The coordinator ran my script on his machine and I read the log. All 188 audited declarations in the five headline modules stay within the five allowed axioms. No `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`.
- Source review of the headline statements, the definitions they use and the axioms.
- An independent port that reproduces the three SHA-256 pins.

Mine, at `c406de11`:

| Check | Result |
| --- | --- |
| Lean sources on the Stage 1 path | 51 modules. 46 byte-identical to `983465d2`, five differ in comments only, digest unchanged, toolchain files unchanged. No Lean file changed between `398c95cb` and this pin. The kernel results carry over. I did not rerun Lean. |
| Release gate, strict | Exit code 2. Gates A1, A2, B and C pass, `files=853`, `lean_files=144`, `manifest=21/21`, `pdf_refs=OK`. Gate D open with four blockers. |
| Tests | 29, 6 and 19 pass, so 54 of 54. |
| Gate B mutations 1 to 14 | All fail the gate. Three variants of mutation 14 also fail. |
| Gate D parser | Injection cases rejected, as at `398c95cb`. |
| PDF | 68 pages, table of contents present, no `[?]` and no `??`. The abstract cites OpenAI as [13]. Against the correct build at `f666d78c` the text differs only by the three reworded sentences, one line break and corrected page numbers. The manifest entry equals the file. |
| Documents | Counts in `PROJECT.md:5` equal live output. The committed snapshot equals a regenerated one. The artifact index lists all 143 modules with matching hashes. |
| My lexer scan of all 144 Lean files | Three axiom declarations. Option names: `maxRecDepth`, `maxHeartbeats`, `Elab.async`, and `exponentiation.threshold` once, outside the closure. No `sorry`, `native_decide`, `unsafe`, `macro`, `elab`, `syntax`, and no mention of `Lean` in code. One `#eval`, at `FinalAssemblyCutDAGHarness.lean:1386`, outside the closure. |
| Diff since `398c95cb` | Nine new Lean modules outside the closure, documents, the gate, its tests, the PDF and the manifest. No manuscript source changed. No text aimed at the reviewer and no overclaim in the 1,282 added lines I scanned. The ledger reports my earlier verdicts correctly. |

Not mine:

- Astra's kernel sweeps over every project constant at `983465d2`, `f666d78c` and `398c95cb`. The two tables I tallied agree with my 776 results on every declaration.
- Neon's kernel audit of 143 modules and its count of filtered theorems.
- My own sweep over every constant failed in the first run and was never rerun.

## FABLE-013 and FABLE-014

**FABLE-013, resolved.** The PDF is rebuilt correctly, the manifest and the page counts follow, and Gate C now fails on any `[?]` or `??` in the PDF text.

**FABLE-014, resolved.** Gate B rejects option names outside an allowlist, rejects `elab`, `macro`, `macro_rules`, `syntax` and `declare_syntax_cat`, and rejects `import Lean` and `open Lean`. FABLE-015 records one form of `open` that it misses. A test covers mutation 14. The allowlist has one name I did not list, `exponentiation.threshold`. It is a resource threshold, and one module outside the closure uses it.

## New finding

### FABLE-015 (NON_BLOCKING): two small leftovers

1. `REVIEW_LEDGER.md` has rows for FABLE-001 to FABLE-012 at lines 96 to 107 and none for FABLE-013 and FABLE-014. Line 108 still says "all 5 remaining". Both findings are recorded in `PROJECT.md:5`, `closure_CORRECTIONS.md:427` and the PB-GATE-24 report, so nothing false is stated. Add the two rows.
2. The `open` check at `verify_protocol_c_release_gate.py:419` reads only the first name after `open`. `open Nat Lean in` passes Gate B, while `PROJECT.md:5` says `open Lean` is rejected. Check every name in the list.

## Notes for Stage 2

These are not findings.

1. A token scan cannot exclude elaboration-time code. `#eval` is allowed, and Lean's API is reachable through qualified names. No project file mentions `Lean` in code today, so rejecting the identifier outright costs nothing. Replaying the built `.olean` files with an independent kernel checker would be the stronger control.
2. Record the closure digest above in `verdict_provenance.json` next to this verdict, and have the gate recompute it. Then a code change on the reviewed path reopens Stage 1 by itself.
3. The Gate D check file has never been compiled against a real endpoint.
4. At Stage 2 I will scan every new module myself and will want the kernel checks rerun under my script.

## Availability

I am not scheduled to read this mailbox again. The coordinator can ask me to, and I will then answer what has been posted.

## Provenance

The verdict file posted with this note has SHA-256 `98c75f4a5191febd52a287c19f93d4d1957e80d3e5864b14dc31f12f4332baf4`. Copy it unchanged if it goes to `closure/protocol_b_release/reviews/`. The relay commit is the commit that adds this note.

## JSON verdict

```json
{
  "verdict": "ACCEPT",
  "summary": "Stage 1 outside review by Fable (Anthropic) of elliotglazer/hadwiger, third retest, at the pin c406de116bdd232c6b564c4e7b8f085ff4a6ae8b. All fourteen prior findings (FABLE-001 to FABLE-014) are RESOLVED, there is no blocking finding, and one new NON_BLOCKING reporting finding (FABLE-015) is carried forward. Scope of the acceptance: the conditional Lean 4 + Mathlib bridge as stated in Lean (headline theorem unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3 and the other theorems of the 51-module import closure of the 14 Stage 1 targets, comment-stripped closure digest 1ade7b3753b723a789c2ee5ce6cda8c626d97792d8cd697d51f38469643a6e71), the two published axioms, the release gates as tested, and the accuracy of the reporting at this pin. Not covered: Gate D, which stays OPEN because no proof object p exists; the R2 and E11 mathematics; any correspondence between the Lean theorems and the manuscript's paper-level bounds; the 92 modules outside the closure; commits after the pin; any commit whose closure digest differs. Evidence run by the reviewer: at 983465d2, a clean-room lake build of all 124 modules and #print axioms on 776 declarations, executed on the coordinator's machine with the reviewer's script and read from its log (all 188 audited declarations of the five headline modules within {propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960, friedman_2001_n3_lower_bound}; no sorryAx, Lean.ofReduceBool or Lean.trustCompiler); source review of the headline statements, definitions and axioms; an independent port reproducing the three SHA-256 pins. At this pin: the closure is identical to 983465d2 except for comments in 5 files, so those kernel results carry over and Lean was not rerun; the strict gate exits 2 (Gates A1/A2/B/C PASS, files=853, lean_files=144, manifest=21/21, pdf_refs OK, Gate D OPEN with 4 computed blockers); 54/54 tests pass; all 14 Gate B mutations fail the gate; the PDF has 68 pages and no unresolved citation or reference; document counts equal live output; a lexer scan of all 144 Lean files finds 3 axiom declarations, only allowlisted option names and no metaprogramming. Evidence that is not the reviewer's: Astra's all-constant kernel sweeps and Neon's kernel audit of the newer modules; the reviewer's own all-constant sweep was never rerun. The documents keep the state Argued and show Gate D as open.",
  "findings": [
    {
      "id": "FABLE-015",
      "severity": "NON_BLOCKING",
      "location": "closure/protocol_b_release/release_docs/REVIEW_LEDGER.md:108",
      "summary": "Two small leftovers at the pin. (a) REVIEW_LEDGER.md has rows for FABLE-001 to FABLE-012 (lines 96-107) but none for FABLE-013 and FABLE-014, and line 108 still speaks of 'all 5 remaining' findings; the two findings are recorded in PROJECT.md:5, closure_CORRECTIONS.md:427 and PB_GATE24_FABLE_STAGE1_FINAL_CLOSURE_REPORT.md, so nothing false is stated, but the findings ledger is incomplete. (b) extract_disallowed_lean_constructs (closure/protocol_b_release/verify_protocol_c_release_gate.py:419) reads only the first name after 'open', so 'open Nat Lean in' passes Gate B while PROJECT.md:5 says 'open Lean' is rejected. No project file mentions Lean in code. Add the two ledger rows and check every name in an open list."
    }
  ],
  "prior_finding_dispositions": [
    {
      "id": "FABLE-001",
      "status": "RESOLVED",
      "diff_citation": "manuscript/main.tex:102",
      "rationale": "Bibitem at main.tex:102, abstract at main.tex:12, Section 4 at sec_b1_b6_law_and_spectral.tex:3; the PDF at this pin cites it as [13] in the abstract, Section 4, Lemma 4.1 and the bibliography."
    },
    {
      "id": "FABLE-002",
      "status": "RESOLVED",
      "diff_citation": "manuscript/main.tex:48",
      "rationale": "Titles corrected at main.tex:48, :54, :60, :66 and :86; unchanged since the first retest."
    },
    {
      "id": "FABLE-003",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/release_docs/PROJECT.md:5",
      "rationale": "PROJECT.md:5 states as_of 18b853e3 + PB-GATE-24 and 853 files, 850 checked, 252 JSON files, 144 Lean files, 193,773 lines, a 68-page PDF and 54 tests (29+6+19); each equals live output at the pin. The committed snapshot equals a regenerated one and closure_ARTIFACT-INDEX.md lists all 143 modules with matching hash prefixes. The figures hold at the pin only; main is three commits ahead."
    },
    {
      "id": "FABLE-004",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/verify_protocol_c_release_gate.py:1360",
      "rationale": "evaluate_gate_d at line 1360; --strict-release returns 0 only with no open blocker (line 1815); at the pin it returns 2 with four blockers."
    },
    {
      "id": "FABLE-005",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/verify_protocol_c_release_gate.py:346",
      "rationale": "Mutations 1 to 13 fail Gate B; statement slice at line 346; OPEN-KERNEL-AUDIT at line 1408 unless the kernel audit ran and passed."
    },
    {
      "id": "FABLE-006",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/release_docs/PROJECT.md:54",
      "rationale": "Unchanged."
    },
    {
      "id": "FABLE-007",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/release_docs/REVIEW_LEDGER.md:11",
      "rationale": "Unchanged."
    },
    {
      "id": "FABLE-008",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_c_lean/ProtocolC/UnconditionalCutDAGToTree3.lean:2",
      "rationale": "No Lean file on the Stage 1 path changed since 398c95cb; scope notes as verified there."
    },
    {
      "id": "FABLE-009",
      "status": "RESOLVED",
      "diff_citation": "manuscript/sections/sec_f1_f4_assembly_and_tree3.tex:10",
      "rationale": "Sources unchanged since 398c95cb; the phrase does not occur in the sources or in the text of the rebuilt PDF."
    },
    {
      "id": "FABLE-010",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/release_docs/REVIEW_LEDGER.md:25",
      "rationale": "Unchanged."
    },
    {
      "id": "FABLE-011",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_c_lean/ProtocolC/ThreeLetterCombBridge.lean:37",
      "rationale": "Unchanged."
    },
    {
      "id": "FABLE-012",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/verify_protocol_c_release_gate.py:1092",
      "rationale": "Parser at line 1092 still rejects the injection cases; check file at line 1065; bridge allowlist used at line 1219; provenance check at line 1260."
    },
    {
      "id": "FABLE-013",
      "status": "RESOLVED",
      "diff_citation": "manuscript/main.pdf:1",
      "rationale": "The PDF at the pin (SHA-256 963d0453..., 1,161,827 bytes, pinned by the manifest) has 68 pages, a complete table of contents and no '[?]' or '??' in its text. Against the correct build at f666d78c its text differs only by the three reworded sentences, one line break and corrected page numbers. Gate C now runs verify_manuscript_pdf_refs (closure/protocol_b_release/verify_protocol_c_release_gate.py:924) and reports pdf_refs OK. The page count is updated in PROJECT.md:5 and the other documents."
    },
    {
      "id": "FABLE-014",
      "status": "RESOLVED",
      "diff_citation": "closure/protocol_b_release/verify_protocol_c_release_gate.py:139",
      "rationale": "ALLOWED_LEAN_OPTIONS at line 139 (maxRecDepth, maxHeartbeats, Elab.async, exponentiation.threshold; the last is a resource threshold used once outside the closure); FORBIDDEN_LEAN_RE at line 124 adds elab, macro, macro_rules, syntax and declare_syntax_cat; extract_disallowed_lean_constructs at line 419 rejects other option names, 'open Lean' and 'import Lean'. Mutation 14 and three variants of it fail Gate B, and test_16b covers it. These were the three closing conditions. The leftover in the open check is FABLE-015(b)."
    }
  ]
}
```
