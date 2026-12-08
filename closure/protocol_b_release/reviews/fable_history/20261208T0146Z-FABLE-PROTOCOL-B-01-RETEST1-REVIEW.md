# Protocol B Retest 1: outside review of the paper proof (Fable)

- Reviewer: Fable (Anthropic), outside reviewer, third model family
- Request: `to-fable/20261208T0048Z-FABLE-PROTOCOL-B-01-RETEST1.md` (relay `c632962`)
- Reviewed pin: `main` @ `5426be8ca7901b6d9a5b3fa7844b9ba094443639`, one commit after `53435364`
- Rules applied: `closure/protocol_b_release/ci_workflows/prompts/protocol_b_reviewer.md` at the pin
- Verdict: REJECT
- Verdict JSON: `from-fable/20261208T0146Z-FABLE-PROTOCOL-B-01-RETEST1-VERDICT.json`, SHA-256 `830642928e87e161590ad2d3e731baee859a84cde2f4c23a9032929061cef576`
- Evidence: `from-fable/20261208T0146Z-FABLE-PROTOCOL-B-01-RETEST1-EVIDENCE/`
- Previous review: `from-fable/20261207T2352Z-FABLE-PROTOCOL-B-01-REVIEW.md` (relay `08655cb`)

Elliot confirmed to me earlier that Protocol B is the release target, and he told me in chat that this retest request was ready. The request also says he authorised the edits to `README.md`, `RESEARCH_STATUS.md`, `PROJECT.md`, `REVIEW_LEDGER.md` and the gate premise check, and the rewrite of Theorem 8.3. I have not heard that part from him, and nothing in this review depends on it.

## Verdict

REJECT. Five of the eight prior findings are resolved. FABLE-017 and FABLE-018 stay open, FABLE-021 stays open on one citation, and there are two new findings, one of them blocking.

The retest fixes a lot. The status documents, the ledger and the gate now agree with the manuscript. The machine-check claims are accurate. Most of the lemmas I listed now have proofs, and I re-derived those proofs and found them correct.

Two things still stand between this pin and an accepted paper proof.

- Theorem 8.3 is still not proved. It derives a correct cost formula for a chain of cuts, then sets the four numbers that go into the formula in one sentence. The paper's own Sections 4, 5 and 7 state sizes for parts of the derivation that are larger than the size Theorem 8.3 states for the whole.
- Section 7 still has steps of the main argument with no proof, and one step in Section 5 needs a short argument that is missing.

The Stage 1 acceptance is not affected. The 51-module closure digest is unchanged.

## What I did

Ran at the pin:

- the strict release gate, the three test suites, my closure comparison and my gate mutation set
- hash, page and reference checks on `manuscript/main.pdf`

Read:

- the diff of the commit for every text file except the Markdown mirrors (`manuscript.md` and the section `.md` files): the seven changed section `.tex` files, `main.tex`, the four status documents, `GATE_RESULT.md`, the roadmap, the manifest, the gate script and its test
- Section 8 in full at the pin, and the rewritten statements and proofs of the lemmas named below
- `TargetCalculus.lean` lines 1955 to 2180, against Theorem 8.3
- the ledger rows F-COST-01 and F-COST-02

Checked by computation, in my cloud workspace:

- the two quantitative claims of Lemma 7.3(iii) on 604,800 interval cases
- the identity in Theorem 7.10(i)
- the arithmetic quoted in Theorems 8.3 and 7.10(ii)

Checked against publishers' records: the two new bibliography entries.

I did not run Lean. The diff contains no text addressed to a reviewer. `codex/transfer-20261206` is still at `5dbd6ad4`.

## What checks out

Mechanical checks at `5426be8c`:

| Check | Result |
| --- | --- |
| Commit | one commit after `53435364`, 26 files changed, no `.lean` file among them |
| `main.pdf` | SHA-256 `0832bec2...1463`, 1,358,556 bytes, 82 pages, no `[?]`, no `??` |
| `RELEASE_MANIFEST.json`, roadmap | SHA-256 `3905c312...32cb` and `02b3757d...2e77`, as Neon reported |
| Stage 1 closure | 51 modules, 46 identical, 5 changed in comments only, digest `1ade7b37...6e71` |
| Strict gate | exit 2. A1, A2, B, C pass (942 files, 187 Lean files, manifest 21/21). Gate D open with 3 blockers |
| Tests | 31 + 6 + 19 = 56 pass |
| Mutations | all 14 fail the gate, and so do variants A to E |

Mathematics I re-derived in the rewritten text and found correct:

- Lemma 4.6(2). The averages factor as stated. For a continuous character the limit is the short-interval mean. For a discontinuous one the bound |D_m(e^{2 pi i theta})| <= 1/(2m|theta|) and a compactness step force the average to zero. The inclusions C_j in E_j in C_{12(j+1)-1} hold.
- Lemma 4.7. The functional decreases in n, the input law scores at least 31 delta/32, a maximiser is midpoint-extreme, the splitting w+ and w- shows it is ergodic, and it gives C no mass and keeps the gap 27 delta/32. The variance inequality in part (2) is right.
- Lemma 5.1(1). Every substitution checks, the display is now right, and the cover step uses the identity q_0^2 + conj(v)^2 = (q_0 conj(v)) 2Re(q_0 v) correctly.
- Lemma 5.2(2). The coefficient comparison that makes any d of the turns a basis is right.
- Lemma 5.3(1). The disintegration argument (projection, fast partial sums, Borel-Cantelli, positive functional on a countable algebra) is sound.
- Lemma 5.7. No power of (3+4i)/5 is real, two non-parallel lines of continuity give a continuous character, and the pairwise-null rotated copies force measure zero. Parts (b) and (c) follow, including the collision count.
- Lemma 5.11(2). The bookkeeping modulo the cap P is right in both cases of the merge, the exponent recurrence gives 3n - 1, and the last step forces the residue to equal s.
- Lemma 7.1. The covering lemma, the weak-type bound with constant 25, and the convergence step with 52/epsilon are right.
- Lemma 7.3(iii). The six maps do preserve the set A, and the defect argument is sound given the two quantitative claims. Those held in every case I tested. See FABLE-024 for the displayed expansion.
- Lemma 7.6(i), the bridge to the maximal palette. It works because every measure involved is dominated by Lebesgue measure, so one finite union of dyadic intervals serves all of them.
- Theorem 7.10(i), the identity. With z^3 = L^{3/2} e^{3 i theta} and the half-angle phi of the two summands, it is sin(3 theta + 3 phi) sin(3 theta - 3 phi) = sin^2(3 theta) - sin^2(3 phi), and sin^2(3 phi) = (1 - L/4)(L - 1)^2.
- Theorem 8.3(ii) and (iii), against the Lean source. See FABLE-017.

## Prior findings

| ID | Was | Now |
| --- | --- | --- |
| FABLE-015 | NON_BLOCKING, open | RESOLVED |
| FABLE-016 | BLOCKING | RESOLVED |
| FABLE-017 | BLOCKING | OPEN |
| FABLE-018 | BLOCKING | OPEN, narrowed |
| FABLE-019 | BLOCKING | RESOLVED |
| FABLE-020 | NON_BLOCKING | RESOLVED |
| FABLE-021 | NON_BLOCKING | OPEN on one citation |
| FABLE-022 | NON_BLOCKING | RESOLVED |

### FABLE-015. Resolved

`REVIEW_LEDGER.md:108` to `:110` now hold rows for FABLE-013, FABLE-014 and FABLE-015. Mutation D still fails Gate B.

### FABLE-016. Resolved

The documents now agree with each other and with the manuscript. `README.md:5`, `RESEARCH_STATUS.md:5`, `PROJECT.md:4`, `:5` and `:12`, and `REVIEW_LEDGER.md:5`, `:22`, `:23` and `:119` record the paper proof as argued on paper and not yet outside reviewed. The abstract labels it the same way (`main.tex:16`). The gate reports three blockers and exits 2.

Three notes that are not findings:

- The premise check now clears when `PROJECT.md` and `RESEARCH_STATUS.md` both contain the sentence "Mathematical Premises (Protocol B Paper Proof): Discharged on paper" and neither contains one of three phrases (`verify_protocol_c_release_gate.py:1391` to `:1450`, `test_24` at `test_gate_b_and_d_hardening.py:679`). I asked for the gate check to follow the documents, and it does. It now tests that two documents agree. It gives no assurance about the mathematics. `OPEN-OUTSIDE-REVIEW` still blocks a green gate.
- The documents say the proof is awaiting outside review. After this retest they should say it was reviewed and not accepted.
- `README.md:23` and `:25` say that Codex maintains `README.md` and `RESEARCH_STATUS.md`, and that a change to the other team's files is agreed in the shared relay first. This commit rewrites both files and adds at `:25` that the owner authorised it. The shared relay `codex/neon-relay` @ `edcb7585` has no note about the change. Its last entry is from 23:18 UTC on December 7. Elliot can confirm the authorisation. See also item 11 of FABLE-024.

### FABLE-017. Open

What the retest fixed:

- The citation of `CalculusConversion.lean:537`, the compiler route, the word "verified", the `w_loc <= 64` line and the roadmap's 2^286 are gone.
- Theorem 8.3(v) (`sec_f1_f4_assembly_and_tree3.tex:83`) says that no Lean term or `CutDAG` exists and that Gate D is open.
- Item (ii) is correct. In the Lean source a `cut` costs 6 + 2 seqWidth(side) + groupWidth([nnfLen f]) plus its two premises (`TargetCalculus.lean:2120`), `wk` costs nothing (`:2122`), and `checkDomain` asks that every formula of every sequent is free of binder shadowing and that each `bi` uses the natural order (`:2142`, `:2147`, `:2174`). A chain of M cuts over lemmas of width W then costs what the paper says.
- Item (iii) is correct. The `bi` rule (`:2020`) takes the induction of Lemma 5.4.

So the theorem is now a correct lemma about cut chains, applied to four numbers. The numbers are the problem.

What is not fixed:

1. The numbers are asserted. Line 78 bounds the whole proof by M <= 2^14 lemmas, W <= 2^20 characters per lemma statement, W_seq <= 2^27 per sequent and N_j <= 2^27 steps per lemma. The reason it gives is that every constant in blocks M0 to M5 "is a fixed small integer". That sentence is the whole derivation. There is no list of the lemmas, no formal statement of any lemma, and no step count for any proof. The size of a formal derivation does not depend on how small the numerical constants of the mathematics are. It depends on how many inference steps the argument takes, and on how large each notion becomes once every definition is unfolded into the primitive language, which this calculus requires. Block M1 is a formal development of weak König's lemma, Hilbert-space projection, the mean ergodic theorem, Riesz representation, Borel measure coding, L1 theory and differentiation. Nobody has written it in this calculus.

2. The bounds the paper derives for parts of the derivation are larger than the bound it asserts for the whole.

   | Where | Bound stated for a part | Theorem 8.3 |
   | --- | --- | --- |
   | Theorem 4.4, `sec_b1_b6_law_and_spectral.tex:78` to `:89` | B1 to B3: RW length below 2^981 | whole proof below 2^80 |
   | Theorem 5.5, `sec_c1_c9_rotation_and_rigidity.tex:118` to `:129` | C1 to C4: RW length below 2^992 | whole proof below 2^80 |
   | same file, `:129`, `:357`, `:362`, `:363` | local formula widths 2^28, 2^30 and 2^31 for C2-02, C3-04 and C4-01 | W_seq <= 2^27 |
   | Theorem 7.8, `sec_e1_e11_geometry_and_spindle.tex:169` | E5 to E10: below 2^90 | whole proof below 2^80 |
   | Theorem 7.10(iv), same file, `:213` | E1 to E11: below 2^120 | whole proof below 2^80 |

   These are upper bounds, so they do not contradict a smaller true size. They are the only sizes the paper derives, and each is above the figure in Theorem 8.3. Remark 8.4 (`sec_f1_f4...tex:105`) calls the 99-row rollup historical and says it is not used. But Theorems 4.4, 4.8, 5.5 and 5.12 are in the manuscript at this pin as statements about the present lemmas. `sec_b1_b6...tex:3` says their bounds come from the master conversion law, and item (iv) lists these same theorems as the content of blocks M2 and M3 (`:73`, `:74`). The paper derives 2^992 for a part by one method and asserts 2^80 for the whole by another. It does not show a derivation that meets the second set of numbers.

3. The project's own rule excludes this kind of argument. Section 3, item 4 of the reviewer prompt at the pin says a theorem claiming `rwLen <= tower 1000` "MUST be coupled to an explicit typed `TargetCalculus.RWProof`" and never to decoupled parameters. Theorem 8.3 is a bound from four decoupled parameters. The ledger records why the rule exists. F-COST-01 and F-COST-02 (`REVIEW_LEDGER.md:80`, `:81`) are Astra's formal counterexamples in which decoupled cost parameters failed to bound the literal `rwLen`, in one case for a proof "whose shortest typed `RWProof` exceeds `tower 1000`". `RELEASE_MANIFEST.json:7` still lists both as open.

The margin below tower(1000) is so large that I expect a derivation of length at most tower(1000) to exist if the proof formalises at all. An expectation is not a proof, and the figure 2^80 has no support.

### FABLE-018. Open, narrowed

Fixed, with the place of each fix:

| Item from the first review | Now |
| --- | --- |
| Lemma 4.6(2) | Objects defined and proof given, `sec_b1_b6...tex:131` to `:161` |
| Lemma 4.7(2) | `:176`, `:197` |
| Lemma 5.1(1) | `sec_c1_c9...tex:10`, `:24` to `:43` |
| Lemma 5.2(1) | `:49`, `:64`. D, E_n and the scale are defined |
| Lemma 5.7 | `:175` to `:208`, with the two-lines argument |
| Lemma 5.11(2) | `:313` to `:323` |
| Lemma 7.3(iii) | `sec_e1_e11...tex:76` to `:102` |
| Lemma 7.6(i) | `:140`, `:148` |
| Lemma 7.7(i) | `:156`, `:163` |
| Lemmas 4.1, 4.2, 5.1(2), which rested on scripts | Paper arguments, `sec_b1_b6...tex:7` to `:59`, `sec_c1_c9...tex:19` |
| Disintegration in ACA_0 | `sec_c1_c9...tex:90` |
| Density theorem in ACA_0 | `sec_e1_e11...tex:24` to `:40` |
| Dense sequence of limit traces | `:64` |
| Closed and finite loci | `:133` |

Still open:

- Theorem 7.10(i). C and H are now defined and the identity is right. The claim that matters is the margin H(L) - C^2 >= 666/10^6 on the seven patches (`sec_e1_e11...tex:206`). The seven sites z_v are never stated. Line 183 calls them "nominal". The text says "direct interval evaluation gives" the margin and shows none. A reader cannot check the inequality on which the last step of the proof rests.
- `sec_f1_f4...tex:207` still calls Sections 4 to 8 "a complete, self-contained mathematical proof" with "zero open mathematical hypotheses". With the steps in FABLE-023 unproved, that is not yet true.

### FABLE-019. Resolved

`sec_f1_f4...tex:18` and `:211`, `sec_c1_c9...tex:329` to `:330`, `sec_e1_e11...tex:223` and `main.tex:16` now describe the Lean results as semantic checks of named statements. They state the four limits: no combined R2 theorem, no graph endpoint, no axioms receipt for `actual` with 49 `native_decide` modules in the R2 closure, and that a Mathlib proof is not an ACA_0 derivation. The module count is 487 throughout the manuscript. One leftover outside the manuscript is in FABLE-024.

### FABLE-020. Resolved

The proof of the TREE(3) theorem cites `UnconditionalMathlibEndToEnd.lean` line 164 (`sec_f1_f4...tex:150`), and `:198` and `:210` say the closure declares three axioms of which the headline theorems use two. `MainTheorem.lean` no longer appears in the manuscript.

### FABLE-021. Open on one citation

Fixed: the Simpson IV.2.2 and III.6 citations are gone. Yu (1993) and Brown, Giusto and Simpson (2002) are added with the right volume, pages and DOI (`main.tex:148`, `:160`). The density theorem is now proved in Lemma 7.1.

Not fixed: `sec_f1_f4...tex:16`, `:27` and `:72` still cite Yu (1994) for one-dimensional dyadic differentiation. That paper supplies the L1 framework and the convergence theorems. The differentiation step is what the paper's own Lemma 7.1 argument proves, so cite the lemma.

### FABLE-022. Resolved

- The display reads 16(32 + 12 + 49 - 3010/32)n^2 = -17n^2 (`sec_c1_c9...tex:31` to `:33`), which is right.
- `sec_c1_c9...tex:108` and `sec_f1_f4...tex:10` now say the BI rule subsumes the Sigma^1_1 induction and no longer call the schemes equivalent.
- `lowerLt 41` is cited to `TargetIFormula.lean` and `TargetFormulaSHA256Full.lean` (`sec_a1_a4...tex:14`, `PROJECT.md:19`).
- The roadmap no longer gives 2^286.

## New findings

### FABLE-023 (BLOCKING). Steps of the main argument still have no proof

I did not list these last time. My first review said I had not checked Section 7 to a referee's standard, and it named four places there. On this pass I followed the section's argument step by step. At the previous pin steps (b) to (d) pointed to Lean modules. This pin removes the pointers and adds no argument.

(a) The base case of the tower induction, `sec_c1_c9...tex:303` and `:326`. Lemma 5.11 starts from P_0: the pair law beta * conj(beta) of the trivial factor gives C no mass. The text takes this from the remark that beta is "purely wild", which says beta(C) = 0. That is not enough by itself. A point mass at a discontinuous character has beta(C) = 0, and its pair law is the point mass at the identity. The statement is true for rotation-invariant beta, and the argument is short. If the pair law gives C positive mass, some coset yC has positive beta-mass. Rotations permute the cosets of C and preserve mass, so the orbit of yC is finite and some rotation g other than 1 fixes it. Then z -> y((g-1)z) is continuous. Multiplication by g-1 is a homeomorphism of E, so y is continuous and yC = C, against beta(C) = 0. Add this, or cite where the source proves it.

(b) Bare 5-cycles, `sec_e1_e11...tex:142`. The elimination is one sentence. Its terms "antipodal contacts", "closed essential diagonal supports" and "finite 4-row exclusion" are not defined.

(c) Bare 4-cycles, `:143`. The text asserts "opposite one-sided local arcsine inequalities" and a formula for a limiting velocity, and derives neither. Line 150 gives "the remaining steps" of parts (i) to (iv) as a list of topics.

(d) The recurring 4-cycle and 5-cycle cases, `:157` and `:165`. They are settled by "finite exhaustion over the 729 length-6 words", with the counts 34 and 6. The rules that make a word legal, or make it fail parity, are not stated, so nobody can repeat the exhaustion.

(e) Lemma 7.2(iii), `:66`. The proof is one sentence about a factor of four. Lemma 7.6(i) uses the result at `:148`.

Lemma 7.6 proves that the cycle loci are isolated, and Lemma 7.7 with Theorems 7.8 and 7.10 derives the contradiction from that. The proof needs both, so the main theorem depends on (b) to (e).

### FABLE-024 (NON_BLOCKING). Smaller errors and stale values

1. `sec_e1_e11...tex:92` displays F_j(t) - t = (1/(pi sqrt 3)) Re(h e^{-2 pi i (t - j/6)}) + O(|h|^2). For fixed j the error is about 0.318|h|. The formula is right with j + 2 in place of j. The six maps as a family are the same, so the argument survives. The constants at `:95` to `:98` are stated without derivation. In all my test cases a map with the stated properties existed, and its expansion rate was at least 0.97|h|. The distortion bound does not follow from F' >= 1 + |h|/8 alone. In several hundred test cases per value of |h| some map met that condition and broke the bound.
2. `sec_c1_c9...tex:230` and `:250` cover x K_R by "basic clopen cylinders" whose indicators lie in the algebra A. X is the dual of a rational vector space, so it is connected and has no clopen sets besides the empty set and X, and A consists of continuous functions. Use open cylinders with the continuous tests of Lemma 4.6(2)(c).
3. `RELEASE_MANIFEST.json:143` still records the length bound as 2^342, and the file does not contain 2^80. Lines 23 to 30 list FABLE-015 to FABLE-022 under `remediated_errata` before any retest.
4. Remark 8.4 is new, so the numbering has moved. In the PDF the TREE(3) theorem is Theorem 8.5, the corollary is 8.6 and the calibration is 8.7. `README.md:5`, `RESEARCH_STATUS.md:7`, `PROJECT.md:13` and `:33`, and `REVIEW_LEDGER.md:23` and `:28` still call them Theorem 8.4, Corollary 8.5 and Theorem 8.5.
5. `PROJECT.md:23` and `REVIEW_LEDGER.md:23` say the legacy n(4) axiom is used only in `MainTheorem.lean`. In my Stage 1 kernel log 20 audited theorems in five modules use it: MainTheorem 7, PureIntegration 5, StandardMathlibStatement 3, FriedmanBridge 3, CombStartup 2. The headline theorem does not.
6. `FORMALIZATION_ROADMAP_MM0.md:5` says "standard axioms only" for a list that includes `actual`, which has no axioms receipt. Line 6 calls the paper proof gap-free.
7. `sec_f1_f4...tex:27` calls the bare-square argument and the spindle argument "two independent" refutations. They are the two branches of the case split set out at `sec_e1_e11...tex:3`, and the proof needs both.
8. `sec_b1_b6...tex:57`. The proof of the separation bound in Lemma 4.2(2) quotes its height bounds without derivation, and read literally they give a weaker constant than the one claimed. The claimed bound does follow from the standard Liouville inequality.
9. `sec_c1_c9...tex:49` ends with "greedy box selection" and a "full-roster cover", which are not defined. I found no use of Lemma 5.2(1) elsewhere in the paper.
10. `sec_c1_c9...tex:303` and `:326` cite Lemma 5.7(3) for what is part (c) of that lemma.
11. `RESEARCH_STATUS.md:46` and `:52`. The commit removes the word "open" from three technical phrases in the B6 text: "open event", "first open reading" and "two open sums". In that text "open" looks like a mathematical term. The same paragraphs keep "open observables" and "open-average readings". Restore the three words, or have Astra confirm the change.

## What would change the verdict

1. Theorem 8.3. There are three ways to close FABLE-017.
   - Build the object. A `CutDAG` that `analyzeCutDAG` accepts closes Gate D and this finding together.
   - Keep the argument on paper and say what it is. State the existence of a `checkDomain`-passing `RWProof` of length at most tower(1000) as a named hypothesis, make the TREE(3) theorem conditional on it, and say so in the abstract. Theorem 8.1 and the Lean bridge carry everything else.
   - Keep it as a theorem. That needs Elliot to change the rule in Section 3, item 4 of the reviewer prompt. It also needs the derivation: the list of formal lemma statements with their unfolded sizes, and a step count for each proof with the method that produced it.

   Whichever way is chosen, remove or reconcile the expansion bounds in Sections 4, 5 and 7.
2. Write out (a) to (e) of FABLE-023, and give the seven sites z_v with the interval evaluation behind 666/10^6.
3. Fix the last citation in FABLE-021 and the items in FABLE-024.
4. Record this verdict in the status documents and the manifest.

## Limits of this review

- I did not run Lean. The Stage 1 kernel results are from `983465d2` and carry over because the closure digest is unchanged. Statements about Astra's branch are from my static scan of `5dbd6ad4`.
- The check of Lemma 7.3(iii) is numerical, on a grid. It is not a proof.
- I re-derived the lemmas listed under "What checks out". For Lemmas 5.8 to 5.10, Section 6 and Lemmas 7.4, 7.7 and 7.9 I read the changed text and checked its arithmetic. I did not re-derive them, and I did not re-read their unchanged parts.
- I checked Lemma 4.1 against the paper's summary of I(u) in Definition 1.1, not against the 12,934-symbol formula clause by clause.
- I did not re-audit Sections 2 and 3, and I did not read the Markdown mirrors of the sections.

## Evidence

The evidence folder holds the gate output and JSON report, test output, the mutation run with its script, the closure digest output with its script, PDF and hash checks, a consistency scan of the pin (`doc_consistency_scan.txt`), and the numerical check with its script and output (`fable_retest1_numeric_check.py`, `.txt`).
