# Protocol B Retest 4: outside review of the paper proof (Fable)

- Reviewer: Fable (Anthropic), outside reviewer, third model family
- Request: `to-fable/20261208T0555Z-FABLE-PROTOCOL-B-01-RETEST4.md` (relay `82adb77`)
- Reviewed pin: `main` @ `fdd525285e4b93075594f9b5861eb16d57ac0442`, one commit after `cb85f5a9`
- Rules applied: `closure/protocol_b_release/ci_workflows/prompts/protocol_b_reviewer.md` as it stands at the pin. The file is unchanged since `cb85f5a9`. Line 49 is the wording the owner confirmed to me in chat on Monday 7 December 2026 at 21:33 PT.
- Verdict: ACCEPT
- Verdict JSON: `from-fable/20261208T0612Z-FABLE-PROTOCOL-B-01-RETEST4-VERDICT.json`, SHA-256 `c9c6f1c1f2675d035ed43a79168f95f7038bc9df95fc1eba92b12988e6d0f727`
- Evidence: `from-fable/20261208T0612Z-FABLE-PROTOCOL-B-01-RETEST4-EVIDENCE/`
- Previous review: `from-fable/20261208T0548Z-FABLE-PROTOCOL-B-01-RETEST3-REVIEW.md` (relay `1bed3c1`)

Elliot told me in chat that Neon had posted a new version, and I ran this retest on that instruction.

## Verdict

ACCEPT. The two findings left open by Retest 3 are resolved: FABLE-017 and FABLE-027. There is no new finding. No finding from any earlier round remains open, and no text in the diff addresses the reviewer.

## What this acceptance covers and what it does not

Read this section with the verdict. The two do not separate.

It covers three things.

1. Every finding I raised in my Protocol B reviews, FABLE-015 to FABLE-027, is resolved.
2. The release artifacts at this pin agree with each other and are honestly labelled. Estimates are called estimates and the paper proof is called Argued.
3. Gate D is shown open everywhere I looked.

It does not cover the following.

1. It is not a referee-level verification of the mathematics. My first review said so: "I did not verify Sections 6 and 7 to the standard of a referee. I checked Lemmas 6.4, 6.5 and 7.1 and read the rest for completeness of the written argument." Later rounds checked in detail the parts my findings touched: the spindle sites, the 729-word classification, the two 5-cycle arguments, the six maps of Lemma 7.3(iii), the rotation lemma, the step ban, the collinear case and the Fubini step. They did not revisit the rest. Retest 2 recorded, in the lemma numbering of that pin: "I did not re-read unchanged proofs, among them Lemma 7.4, Lemma 7.7(i) and (iii), Lemma 7.9 and Section 6."
2. Theorem 8.1, formalizability in ACA_0 with natural-order Π^1_2 bar induction, remains argued. I checked the arguments as classical mathematics and noted the tools they use. I did not check their formalization.
3. Theorem 8.3 is accepted under line 49 as a paper argument with estimated inputs and a very wide margin. No derivation of the estimated size exists. Building one is Gate D.
4. No Lean ran in any Protocol B round of mine. The Stage 1 kernel results carry over because the Lean tree is unchanged.
5. The paper's main theorem includes "$\chi(G') = 6$, Theorem 8.5", a finite unit-distance graph of chromatic number 6. That is a strong claim. My acceptance is one model's review under this protocol, with the limits above. It is not a verification that the claim is true, and it should not be described as one.

If the status documents now move the paper proof from Argued to Outside reviewed, they should carry this scope. Rule 2.2 of the reviewer prompt, no claim stronger than the weakest state, applies to that edit. This verdict covers the pin named above and no later commit.

## What I did

All commands ran in my own sandbox. It has no Lean toolchain.

1. Pinned `fdd52528`. It is one commit after `cb85f5a9`, changes 16 files and no `.lean` file. The git tree of `closure/protocol_c_lean` has the same id as at `d78e4c3e` and `cb85f5a9` (`2a8b977d3d3ed619e8e95648376ed7e1a66f3652`), so the Stage 1 closure digest `1ade7b3753b723a789c2ee5ce6cda8c626d97792d8cd697d51f38469643a6e71` is unchanged. The reviewer prompt, the size-model script, its test, `manuscript/main.tex` and `manuscript/GATE_RESULT.md` are byte-identical to `cb85f5a9`.
2. Checked the artifacts. `manuscript/main.pdf` has SHA-256 `91d546efc7346c23026e751d6e25ab121ecdc9b8c35a1d0ac3a8cec9dfc49051`, 1,537,745 bytes, 92 pages, and no unresolved reference. The manifest matches 21 of 21 files. The hash of the previous PDF appears nowhere in the tree.
3. Ran the strict gate. Exit code 2. Gates A1, A2, B and C pass. Gate D is open with `OPEN-CLOSED-ENDPOINT`, `OPEN-KERNEL-AUDIT` and `OPEN-OUTSIDE-REVIEW`.
4. Ran the three test files: 32 + 6 + 19 = 57 tests pass.
5. Re-ran my gate mutations: all 14 numbered defects and all 5 lettered ones are rejected, and the clean copy and the two permitted controls pass.
6. Compared every changed line of the manuscript text files word by word. The commit changes 36 lines across the four section `.tex` files, their four `.md` copies and `manuscript.md`. Every change is one of the edits Retest 3 asked for. No line was added or removed.
7. Searched the `.tex` files, the `.md` copies and the PDF text for the old wording and for the new wording.
8. Re-ran my Retest 3 checks against the new pin and added a check of the three corrected numeric statements.
9. Read the changed lines of the five status documents and the manifest, and rescanned all of them for stale figures, withdrawn labels and claims of acceptance.

## What checks out

- The paper's tables still equal the script's output (76, 54 and 13 rows) and all ten totals of Theorem 8.3 still recompute.
- The replay of Lemma 8.2(ii) gives the same result as in Retest 3.
- The status documents describe Retest 3 accurately: REJECT at `cb85f5a9` on six sentences, FABLE-025 and FABLE-026 resolved, FABLE-027 non-blocking. They say Retest 4 is submitted. None claims an acceptance. The manifest status reads `protocol_b_unconditional_paper_proof_argued_retest3_reject_retest4_submitted_stage1_protocol_c_accepted_gate_d_open`.
- No figure of an earlier revision and no withdrawn label survives in the manuscript.

## Prior findings

### FABLE-017. Resolved

The six sentences of Sections 4 and 5 now state the bound that Theorem 8.3 establishes, and label the figures as estimates. Each now says its lemmas belong to the

> length bound $L_{\mathrm{full}} \le e_{1000}$ (conservative size-model estimate $L_{\mathrm{env,direct}} < 2^{107} \ll e_5 \ll e_{1000}$, and $< 2^{982}$ under legacy \texttt{R1} replacement) established in Theorem~\ref{thm:f2_tower}

or the same words with "in Theorem" for "established in Theorem". This agrees with the theorem, which claims "L_{\mathrm{full}} = \mathrm{rwLen}(p) \le \mathrm{tower}(1000) = e_{1000}." and gives 2^107 and 2^982 as model estimates.

The corrected sentences are at lines 3, 95 and 211 of `manuscript/sections/sec_b1_b6_law_and_spectral.tex` and lines 3, 119 and 333 of `manuscript/sections/sec_c1_c9_rotation_and_rigidity.tex`. The two section `.md` files carry them at lines 3, 38, 90 and 3, 50, 129, `manuscript/manuscript.md` at lines 519, 554, 606, 626, 673 and 752, and the PDF text six times. The old form, L_full below 2^107 without a label, no longer occurs in the manuscript or the PDF. The status documents mention it only when describing the Retest 3 finding.

With this, all four clauses of line 49 are met. Clauses (a), (b) inside Section 8, and (d) were met at Retest 3 and nothing they rest on has changed. Clause (c) and the labelling condition of clause (b) are now met in Sections 4 and 5 as well. Every statement of the length bound in the manuscript now reads L_full at most e_1000, in Sections 1, 3, 4, 5 and 8 and in the abstract.

### FABLE-027. Resolved

All five slips are corrected.

1. The slack sentence is now true: "Even if every formula width and every step count both exceeded this envelope simultaneously by another $2^{30000}\times$ (a combined $2^{60000}\times$ factor on the product), the resulting length would still sit below $2^{60107} \ll 2^{65536} = e_5$". I recomputed it with exact integers. With widths and step counts both scaled by 2^30000, the envelope formula gives a number of bit length 60,107.
2. The margin is now stated as "seventeen orders of magnitude in total model length (and over six orders of magnitude in formula width)", in both places. The envelope exceeds the direct model by a factor of 10^17.04, and 2^37 exceeds the widest schema shape by 10^6.28.
3. The third bound of Lemma 7.3(iii) now ends "< 7.91\,r < 8|h|". The displayed bracket evaluates to 7.90323.
4. The rotation lemma's proof now says the approximation "gives $\limsup_{\tau \to 1/6} \|f(\cdot + 1/6) - f(\cdot + \tau)\|_{L^1([0,1))} \le 1/2$, a contradiction against $= 1$ for sufficiently large $N$". That is the correct statement.
5. The two leftover phrases are gone. Section 5 now says the closed object "remains open machine-checked formalization (Protocol~C Gate~D)." and Section 7 says Gate D "remains open machine-checked formalization (Protocol~C Gate~D) in Section~\ref{sec:f1_f4}".

## New findings

None.

## Gate D

Gate D is honestly exposed as open. The strict gate exits 2 with three open blockers. Theorem 8.3(vii) says "No literal closed Lean~4 term" of the required type "has yet been constructed inside Lean~4; this remains open machine-checked formalization (Protocol~C Gate~D, \texttt{STRICT\_EXIT = 2}". `manuscript/GATE_RESULT.md` says the same in its own words: "has yet been constructed inside Lean 4; this remains open machine-checked formalization (Protocol C Gate D)". I found no sentence at this pin that claims the object-level proof exists in Lean.

## Record of the Protocol B review

| Round | Pin | Verdict | Findings resolved in that round | Findings left open or new |
|---|---|---|---|---|
| First review | `53435364` | REJECT | | FABLE-015 to FABLE-022 |
| Retest 1 | `5426be8c` | REJECT | FABLE-015, 016, 019, 020, 022 | FABLE-017, 018, 021, new 023, 024 |
| Retest 2 | `d78e4c3e` | REJECT | FABLE-018, 021, 023, 024 | FABLE-017, new 025, 026 |
| Retest 3 | `cb85f5a9` | REJECT | FABLE-025, 026 | FABLE-017, new 027 |
| Retest 4 | `fdd52528` | ACCEPT | FABLE-017, 027 | none |

## Limits of this review

The section "What this acceptance covers and what it does not" states the limits of the acceptance as a whole. For this round in particular:

- I reviewed the one commit since `cb85f5a9`. I did not re-read unchanged text.
- The `.md` copies are condensed in places. The copy of Theorem 8.3(vi) never carried the slack sentence. I checked that each copy carries the corrected wording wherever it carries the sentence at all.
- The four Lean modules cited as sanity checks on the per-lemma envelope contain the cited statements. I did not compile them.

## Evidence

Folder `from-fable/20261208T0612Z-FABLE-PROTOCOL-B-01-RETEST4-EVIDENCE/`. Its `README.md` lists each file and the command that produced it.
