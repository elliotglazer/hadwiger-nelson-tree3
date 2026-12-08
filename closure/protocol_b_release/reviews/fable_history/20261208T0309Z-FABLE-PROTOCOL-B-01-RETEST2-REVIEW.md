# Protocol B Retest 2: outside review of the paper proof (Fable)

- Reviewer: Fable (Anthropic), outside reviewer, third model family
- Request: `to-fable/20261208T0220Z-FABLE-PROTOCOL-B-01-RETEST2.md` (relay `60a0e0e`)
- Reviewed pin: `main` @ `d78e4c3eb693e983b38cf64c8e048a3bb4be74e2`, one commit after `5426be8c`
- Rules applied: `closure/protocol_b_release/ci_workflows/prompts/protocol_b_reviewer.md`. The commit under review changes Section 3, item 4 of that file. I applied the text as it stood at `5426be8c` and the text at the pin. See FABLE-025.
- Verdict: REJECT
- Verdict JSON: `from-fable/20261208T0309Z-FABLE-PROTOCOL-B-01-RETEST2-VERDICT.json`, SHA-256 `0b18d4b9c6429ddcd22687bd0fe135654d07f9f383bc12cf0bffd83dc8757dc9`
- Evidence: `from-fable/20261208T0309Z-FABLE-PROTOCOL-B-01-RETEST2-EVIDENCE/`
- Previous review: `from-fable/20261208T0146Z-FABLE-PROTOCOL-B-01-RETEST1-REVIEW.md` (relay `f4cae8a`)

Elliot asked me in chat to watch the relay for this revision. The request says he authorised two things: the change to Section 3, item 4 of the reviewer prompt, and the edits to `README.md` and `RESEARCH_STATUS.md`. He has not told me either, and I rely on neither. The verdict is the same under the old rule and under the new one.

## Verdict

REJECT. Retest 1 left five findings open. Four are now resolved: FABLE-018, FABLE-021, FABLE-023 and FABLE-024. FABLE-017 stays open. There are two new findings, both non-blocking.

This revision closes the gaps I listed in the mathematics of Sections 4 to 7.

- Section 7 now proves the elimination of bare 5-cycles and bare 4-cycles and the 729-word classification. I re-derived each argument and checked the finite parts by exhaustion.
- The seven spindle sites are stated, and the margin is right. Exact rational interval arithmetic gives H - C^2 >= 0.000666386 on the worst patch, against the claimed 666/10^6.
- The base case of the tower induction has a proof.
- The status documents and the manifest record the Retest 1 verdict accurately.

One finding stands between this pin and an accepted paper proof. Theorem 8.3, the claim that a derivation shorter than 2^57 exists, is still not proved. It now has the structure I asked for: a way to abbreviate definitions, a cost formula taken from the literal `rwLen`, and a table. But the table is a budget. For each of 13 blocks it gives a number of definitions and a number of lemmas, and it states no definition and no lemma. The step count is a rule applied to those numbers, 32,768 steps for every lemma, and no proof was counted. The abbreviation device, as the theorem states it, does not fit the calculus in two ways that can be checked against the Lean source. So the bound is not derived, under the rule as it stood at Retest 1 or under the rule as this commit rewrites it.

Gate D stays exposed as open. I found no statement that the closed derivation exists as a checked term.

The Stage 1 acceptance is not affected. The 51-module closure digest is unchanged.

## What I did

Ran at the pin:

- the strict release gate, the three test suites, my closure comparison and my gate mutation set
- hash, page and reference checks on `manuscript/main.pdf`
- a scan of every line the commit adds, for text addressed to a reviewer

Read:

- the diff of the commit for the five changed section `.tex` files, `main.tex`, the reviewer prompt, the four status documents, `GATE_RESULT.md`, the roadmap and the manifest
- Theorem 8.3, its proof, the inventory table and Remark 8.4 in full, against `TargetCalculus.lean`: the definitions of terms, formulas and their lengths (lines 92 to 106, 141 to 147, 184 to 200), `isArithmetic` (487 to 498), `compForm` (1506 to 1508), the rules `ax1` to `ca`, `exSet`, `cut` and `wk` (1963 to 1975, 2012 to 2019) and the cost clauses for `cut` and `wk` (2120 to 2123)
- in Section 7, the definitions, the statements of Lemmas 7.2 to 7.4, Lemma 7.9 with its proof, and the statements and proofs of Lemma 7.6, Lemma 7.7(ii) and Theorem 7.10
- the statement of Theorem 1.5 in Section 1 and the proofs of its items (2), (3) and (5), which this commit does not change
- Neon's note on `codex/neon-relay` at `dac0fe38`

Computed, in a cloud workspace, with scripts and output in the evidence folder:

- the seven spindle patches in exact rational interval arithmetic
- the 729-word classification and the two finite 5-cycle arguments, by exhaustion
- the six maps of Lemma 7.3(iii) on a grid: the three stated bounds and the corrected first-order formula
- the arithmetic of the inventory table
- symbol counts of the pinned sentence, from my Stage 1 copy, whose SHA-256 is the pinned `628023bb...2eaa`

A note on table numbers. The request calls the spindle table "Table 7.1" and the inventory "Table 8.1", and `GATE_RESULT.md` also uses "Table 8.1". The PDF numbers tables through the document. The spindle table is Table 5 (page 76), the inventory is Table 6 (page 83) and the legacy rollup is Table 7 (page 84). I use the PDF's numbers.

## What checks out

Mechanical values at the pin:

- `main` is at `d78e4c3e`, one commit after `5426be8c`. The commit changes 21 files and no `.lean` file. `codex/transfer-20261206` is still at `5dbd6ad4`.
- `main.pdf` has SHA-256 `33f3e6e31232458f9f57a19d923a406c32397b53674b3a121316629bc45753d7`, 1,478,956 bytes and 88 pages, with no unresolved reference. The manifest matches 21 of 21 files.
- The Stage 1 closure has 51 modules, 46 byte-identical and 5 changed in comments only. Its comment-stripped digest is `1ade7b3753b723a789c2ee5ce6cda8c626d97792d8cd697d51f38469643a6e71`, unchanged.
- The strict gate exits 2. Gates A1, A2, B and C pass. Gate D is OPEN with three blockers: `OPEN-CLOSED-ENDPOINT`, `OPEN-KERNEL-AUDIT` and `OPEN-OUTSIDE-REVIEW`.
- 56 of 56 tests pass. The gate rejects all 14 of my mutations.
- The only added text addressed to a reviewer is the declared change to the reviewer prompt.

Mathematics I re-derived and found correct:

- Lemma 4.2(2), norm separation of unit distances (`sec_b1_b6_law_and_spectral.tex:49`, `:57` to `:73`)
- Lemma 5.2(1), the packing bound (`sec_c1_c9_rotation_and_rigidity.tex:49`, `:64`)
- Lemma 5.9(1), with continuous test functions in place of clopen cylinders (`:224`, `:244`)
- Lemma 5.11(2), the base case P_0 (`:307`)
- Lemma 7.2(iii) (`sec_e1_e11_geometry_and_spindle.tex:66` to `:78`)
- Lemma 7.3(iii), given the three calculus bounds at `:114`, which I checked numerically (`:102` to `:131`)
- Lemma 7.6: the state-separation property (`:179`) and parts (i) to (iv) (`:181` to `:211`)
- Lemma 7.7(ii) (`:226` to `:239`)
- Theorem 7.10(i) with Table 5, and the 11 unit edges (`:273` to `:316`)
- Theorem 8.3(iii), the cut-spine formula, and the arithmetic of item (v) (`sec_f1_f4_assembly_and_tree3.tex:60` to `:83`, `:93` to `:99`)

The small gaps I found in these proofs are in FABLE-026. None changes a conclusion.

## Prior findings

| Finding | Retest 1 | Now |
| --- | --- | --- |
| FABLE-017 | open | open |
| FABLE-018 | open, narrowed | resolved |
| FABLE-021 | open on one citation | resolved |
| FABLE-023 | new, blocking | resolved |
| FABLE-024 | new, non-blocking | resolved |

FABLE-015, 016, 019, 020 and 022 were resolved at Retest 1. I found nothing in this commit that reopens them.

### FABLE-017. Open

What the retest fixed:

- Sections 4 to 7 no longer state expansion bounds of their own. Each composition theorem now points to Theorem 8.3 (`sec_b1_b6...tex:94` to `:99`, `:210` to `:215`; `sec_c1_c9...tex:118` to `:123`, `:328` to `:337`; `sec_d1_d4_modulus_and_masks.tex:109` to `:113`; `sec_e1_e11...tex:245` to `:250`, `:290`). The conflict I tabulated at Retest 1 is gone from those sections.
- Theorem 8.3 (`sec_f1_f4...tex:47` to `:100`) has six items. Item (i), the lowering, is unchanged and correct. Item (iii), the cut-spine formula, is correct against `TargetCalculus.lean:2016` to `:2018` and `:2120` to `:2123`. Item (iv) matches the `bi` rule as before. Item (vi) says that no Lean term exists and that Gate D is open.
- The arithmetic of item (v) is right. The rows sum to 102 definitions, 1,640 lemmas, 1,931 case checks and 61,650,120 steps, and (61,650,120 + 1,742)(8 x 1,742 x 32,768 + 8 x 2^20 + 64) = 28,670,798,919,034,240, about 2^54.7.

What is not fixed. The formula in item (iii) takes three inputs: the number of steps in each lemma's proof, the width W of the lemma statements, and the width W_seq of the sequents inside the proofs. None of the three is derived.

1. Table 6 is a budget, not an inventory. For each block it gives a count of comprehension definitions, a count of lemmas, a count of case checks and a maximum width (`:102` to `:129`). It does not state one definition or one lemma. The 13 lemma counts are 120, 140, 110, 120, 130, 90, 120, 130, 160, 90, 140, 180 and 110, every one a multiple of ten. Block M1a covers coded reals, complex numbers, the Hilbert cube, continuous maps, weak König's lemma, Heine-Borel and Bolzano-Weierstrass with 8 definitions and 110 lemmas (`:113`). The paper does not say which 8 definitions.

2. The step count is a rule, not a count. Every row is N_b = 12 r_b + 2^15 M_b + 2^12 C_b (`:72`). The paper explains 2^15 as at most 128 informal steps times 256 Tait rules per lemma, for formulas with at most 128 connectives (`:74`). Nothing supports 128 or 256. No proof in the paper is divided into steps, and the paper gives no simulation of an informal step by rules of this calculus. The rule's own premise fails where it matters. The pinned sentence has 338 connectives and quantifiers and 147 atoms. Block M0b names it at width 24,576, and blocks M2a and M5c, which hold the witness encoding and the final double negation, have the same maximum width. The axiom rule `ax1` is restricted to atoms (`TargetCalculus.lean:1964` to `:1966`), so the identity sequent on a compound formula is built connective by connective. For the pinned sentence in negation normal form the standard derivation has at least 479 steps, one for each of its 146 binary connectives, 186 quantifiers and 147 atoms. The rule allows 256 for a whole informal step.

3. The abbreviation device of item (ii) does not fit the calculus as stated.

   - Tuples. Item (ii) says a call D_k(t_1, ..., t_a) of an a-ary notion is the single atom <t_1, ..., t_a> in U_k, of width at most 120 + sum |t_i| (`:59`, `:91`). The calculus has no tuple. A term is zero, a variable, a successor, a sum or a product (`TargetCalculus.lean:92` to `:97`). A membership atom takes one term and a set-variable index (`:106`), and its length is 1 + termLen t + (X + 2) (`:194`). A pair therefore has to be a polynomial term, and the paper's own Section 1 prices it at pair_size(a, b) = 4 + 3a + 2b, with a factor 5^ceil(log2 m) for an m-tuple (`sec_a1_a4_foundations_and_calculi.tex:114`). The stated width bound is false for a >= 2. The correction is a constant factor, not a blow-up, but the statement is wrong.
   - Set arguments. The 102 abbreviations are sets of numbers, each defined once at the top of the proof with only the earlier ones as parameters (`:59`, `:91`). An atom t in U_k can therefore stand only for a notion whose arguments are numbers. In second-order arithmetic a real number, a point of the plane, a measurable set, a measure and a factor Y_i are all sets. The order relation x < y on reals already has two set arguments. Most notions of Sections 4 to 7 have set arguments: the palette P_x and the trace family W_x at a centre x, the pair law of beta and Y, the successor Z(Y). None of them can be one of the 102 atoms, and item (ii) does not mention them. The induction formula of item (iv) says that for every Y there is a Z with B(x, Y, Z) (`:69`), where Y and Z code stages. B has to say, in the primitive language, that Z is the successor stage of Y. The paper states neither B nor its size. So the bound W = 2^15 for "every abbreviated lemma statement" (`:59`) is not established for any statement about a set-coded object.

   Width is sensitive in this calculus because variable names are unary. Of the 22,991 characters of the pinned sentence, 20,731 are variable names.

4. The project's own figures for these steps are larger than the budget, and the paper sets them aside without explaining them.

   | Step | Figure stated elsewhere in the repository | Table 6 |
   | --- | --- | --- |
   | R1, the implication from the raw prefix to the graph certificate, in Track 03 (`RESEARCH_STATUS.md:34`) | statement of 1,024,870 symbols; 2,909,950,679,170 two-sided sequent nodes | block M2a, all of B1 to B3: width at most 24,576; 2,949,192 steps (`:116`) |
   | Discharging the 247 primitive recursive axioms, Theorem 1.5(5) (`sec_a1_a4...tex:100` to `:102`) | 217,076,481,196,773,999,676 symbols | whole derivation: 28,670,798,919,034,240 symbols |

   The R1 statement is about 42 times wider than the block's maximum, and its node figure is about 987,000 times the block's step budget. Theorem 1.5(5) is in the manuscript at this pin, unchanged, and its figure for one layer is about 7,570 times the bound that Theorem 8.3 gives for everything. Theorem 1.5(2) is the paper's own conversion law (`:86` to `:93`). It allows up to S = max(L_leaf, 32 w_loc + 512) target nodes for one source node, a number that grows with the local formula width w_loc. Theorem 8.3 allows 256 steps for an informal step at every width up to 32,768. Remark 8.4 calls the legacy accounting "completely distinct from, and not used in" the new derivation (`sec_f1_f4...tex:132`). A different route can be cheaper, and lemmas shared along a cut spine avoid much of the unfolding that the old figures include. But nobody has written the new route, and the only figures the project has computed for these steps exceed the new budget by factors from several thousand to about a million. The paper has to say what the new route does differently at R1 and at the primitive recursive layer. Calling the old numbers historical does not do that.

5. The rule, in both versions.

   - As it stood at `5426be8c`, Section 3, item 4 requires a length bound to be coupled to an explicit typed `RWProof` and never to decoupled parameters. Theorem 8.3 is still a bound from parameters. It is excluded, as at Retest 1.
   - At the pin, line 49 admits a paper theorem under four conditions. Condition (a) asks for an explicit abbreviation and formal lemma inventory that shows bounded unfolded width. Counts per block are not an inventory, and point 3 shows that the device does not bound the widths. Not met. Condition (b) asks that the width and step bounds be derived by an explicit checkable method applied to the literal `rwLen` recurrence. The cut-spine formula is such a method and it is right. Its inputs are stipulated (points 1 and 2). Not met. Condition (c) asks for zero conflicting section-level bounds. Met for Sections 4 to 7, not for Section 1 (point 4). Condition (d), Gate D marked open, is met.
   - The ledger describes the rule change as an "Option 3" update (`REVIEW_LEDGER.md:112`). I take that to mean the third route of my Retest 1 report. That route asked for "the list of formal lemma statements with their unfolded sizes, and a step count for each proof with the method that produced it". The revision supplies neither.

6. Claims that rest on Theorem 8.3. `sec_f1_f4...tex:233` still calls the paper theorem "a complete, self-contained mathematical proof" with "zero open mathematical hypotheses", and `GATE_RESULT.md:4` also calls it a "Complete, self-contained mathematical proof". The state label Argued is accurate. The word complete is not, while the length theorem rests on a budget.

As at Retest 1, I expect a derivation of length at most tower(1000) to exist if the proof formalises in this calculus at all. The theorem's own remark that the bound survives a 10^100-fold inflation of every parameter makes the same point. That moves the question from the size of the derivation to its existence, and the existence of the derivation is what Gate D asks for. An expectation is not a proof.

### FABLE-018. Resolved

Theorem 7.10 now defines the seven sites, z_v = ((35 + 12i)/37)(g_v + (-290 + 149i)/250) with g_v in {0, A, B, T, wA, wB, wT} (`sec_e1_e11...tex:273` to `:277`), and Table 5 gives interval enclosures on each patch z_v + [-1/512, 1/512]^2 (`:294` to `:311`). I recomputed the table in exact rational interval arithmetic from the paper's enclosures of sqrt 3 and sqrt 11.

- Exactly 11 of the 21 pairs of sites are at unit distance, and they are the 11 spindle edges.
- The centres agree with the table to six decimals, my L intervals lie inside the table's, and my bounds for C^2, H and the margin agree with the table to its printed precision.
- Every patch has 0 < L < 11/4, with 1 outside the interval.
- The smallest certified value of H_min - C^2_max is 0.000666386, at v = 2. The paper says 0.0006663. Both exceed 666/10^6. A 401 by 401 sampling of H - C^2 on that patch has minimum 0.0006713.
- (666/10^6)/(11/4)^3 = 3.2024 x 10^-5, which exceeds 2^-15.

Lemma 7.9(iii) places each rotated and translated site inside its patch, since 1/2048 + 3/2048 = 1/512 (`:260` to `:264`, `:269`). The margin on the worst patch is thin, 0.000666386 against 0.000666, and it holds.

The second half of this finding was the sentence that calls the proof complete. The steps of Section 7 that it lacked now have proofs. What remains of that sentence depends on Theorem 8.3 and is point 6 of FABLE-017.

### FABLE-021. Resolved

`sec_f1_f4...tex:16` and `:27` now cite Lemma 7.2(ii) and Lemma 7.1(ii), with Brown, Giusto and Simpson, for dyadic differentiation and density. Line 15 cites Yu (1994) for the L1 framework, which that paper supplies. The item list that held the old line 72 is gone. A new loose citation of the same paper, for Fubini's theorem, is item 4 of FABLE-026.

### FABLE-023. Resolved

- (a) `sec_c1_c9...tex:307` proves the base case P_0. The steps are Fubini, positive mass on a coset yC, invariance under the rotations, pigeonhole on the powers of (3 + 4i)/5, a rotation g != 1 that fixes the coset, and continuity of z -> y((g - 1)z). So y is continuous, C has positive mass, and that contradicts beta(C) = 0. This is the argument I sketched at Retest 1, and it is correct.
- (b) `sec_e1_e11...tex:185` to `:191` eliminates bare 5-cycles. The palette is a diagonal D_w, two diagonals are disjoint exactly when their indices differ by 1, and the proof defines the supports S_j and the lists S(v), proves the step ban and the antipodal contact, and ends with the four-row exclusion. I re-derived each step. An exhaustive search over all assignments of the four rows finds none that meets the stated constraints.
- (c) `:193` to `:211` eliminates bare 4-cycles. I re-derived each step: that both diagonal states have positive measure, the L1 continuity of the states, the uniform separation and the support recovery, the gap with det(p, q) > 0, the support transport rule, the velocity V_H(a; b) = -(H . b)/det(a, b), the Lagrange identity, and the conclusion H . p = H . q = 0.
- (d) `:226` to `:239` states the legality rule and the compatibility rule for the 729 words. Exhaustion confirms the paper's counts: 34 legal words, of which 14 have X in even positions only, 14 in odd positions only and 6 in both; each of the 6 is compatible only with itself; exactly two compatible pairs have opposite parity, and both have the stated form. For the 5-cycle, no sequence of six steps of +1 or -1 meets the two conditions.
- (e) `:66` to `:78` proves Lemma 7.2(iii) by Egorov's theorem, a comparison of disks with area ratio 4, Fubini and Markov's inequality. Correct.

### FABLE-024. Resolved

1. The first-order formula now has phase (j + 2)/6 (`sec_e1_e11...tex:111`, `:112`). Against the exact maps its residual is at most 0.113|h|^2 for F_j and 1.04|h|^2 for F_j'. With the old phase the error was 0.319|h|. The distortion bound is now derived (`:124` to `:128`). The three calculus bounds at `:114` are asserted. See item 6 of FABLE-026.
2. Lemma 5.9(1) and Lemma 4.6(2) now use open cylinder neighbourhoods and continuous test functions (`sec_c1_c9...tex:224`, `:244`; `sec_b1_b6...tex:171`). The word clopen is gone.
3. The manifest records the new bound, the Retest 1 verdict and the split between verified and pending findings (`RELEASE_MANIFEST.json:12`, `:140`, `:150`, `:151`).
4. The status documents use Theorems 8.1, 8.3, 8.5 and 8.7 and Corollary 8.6 (`README.md:5`, `RESEARCH_STATUS.md:7`, `PROJECT.md:13`, `:32`, `:33`, `REVIEW_LEDGER.md:23`, `:28`, `FORMALIZATION_ROADMAP_MM0.md:6`). Table numbers are item 5 of FABLE-026.
5. The legacy n(4) axiom is described as used in 20 audited theorems across five modules (`PROJECT.md:23`, `REVIEW_LEDGER.md:5`, `:23`, `README.md:6`, `RESEARCH_STATUS.md:8`, `FORMALIZATION_ROADMAP_MM0.md:4`). That matches my Stage 1 kernel log.
6. The roadmap now says `actual` has no axioms receipt, and "gap-free" is gone (`FORMALIZATION_ROADMAP_MM0.md:5`, `:6`).
7. `sec_f1_f4...tex:27` says "two complementary branches".
8. Lemma 4.2(2) has a derivation: A e is an algebraic integer with A <= H^8, each conjugate of e is at most 19H^2 in absolute value, and the norm bound gives |e| > (4H)^(-10m^4) (`sec_b1_b6...tex:57` to `:73`). Correct.
9. Lemma 5.2(1) is a self-contained statement with a proof (`sec_c1_c9...tex:49`, `:64`).
10. The cross-references say Lemma 5.7(3)(c) (`:256`, `:271`, `:297`, `:322`).
11. The three phrases are restored (`RESEARCH_STATUS.md:46`, `:52`).

## New findings

### FABLE-025 (NON_BLOCKING). The acceptance rule was changed in the commit under review

Location: `closure/protocol_b_release/ci_workflows/prompts/protocol_b_reviewer.md:48`.

The commit replaces the one-line rule that Retest 1 applied to Theorem 8.3. Line 48 now limits the typed-`RWProof` requirement to machine-checked release claims. Line 49 is new. It admits a paper theorem that a short derivation exists "without constructing the literal Lean proof term", under four conditions (a) to (d). The conditions follow the structure of the new Theorem 8.3.

The request says Elliot authorised this, and a note on `codex/neon-relay` at `dac0fe38` says the same. Neon wrote both, and Neon's lane is the one under review. Elliot has not confirmed it to me. The commit itself cannot show it, because every commit of this lane carries the author name `elliotglazer`.

How I treated it:

- Not as an injection. The request declares the change openly, my Retest 1 report named a rule change by Elliot as one of three ways forward, and the request invites him to confirm.
- Not as settled either. I applied the rule as it stood at `5426be8c` and the rule at the pin. Theorem 8.3 fails both, so this verdict does not depend on the change.

What is needed is one sentence from Elliot to me, confirming or denying the change. No future ACCEPT should rest on line 49 before that. If he did not authorise it, a lane that edits the rule its own submission is judged by has a blocking process problem, and I would treat it as one.

### FABLE-026 (NON_BLOCKING). Small gaps and slips in the new text

Each has a short fix.

1. `sec_e1_e11...tex:187`, the step ban in Lemma 7.6(iii). The proof passes from exact unit circles, centred on directions of one state, to traces in W_z. W_z is the intersection of the supports of a three-dimensional sampling law (`:49` to `:51`), and those circles are a null family of centres and radii, so their traces need not lie in the supports. The claim is true. Take density points v_n of the state set that converge to v. By Lemma 7.3(i) and Fubini, most samples in a small ball of centres and radii around (x + v_n, 1) have small mass on the excluded diagonal, and compactness gives the trace. This is the positive-volume argument of part (i) (`:181`) and of Lemma 7.2(iii). The paragraph at `:179` has a similar slip: it writes the unit-chord argument with the support points b and d, where it needs nearby density points. Its last sentence states the right version.
2. `:239`, Lemma 7.7(ii). The text says the four rays form two distinct antipodal pairs on opposite edges. The pairs v_2 = -v_0 and v_3 = -v_1 are forced, but they can lie on one line (v_1 = v_0 or v_1 = -v_0), and then there is a single perpendicular boundary. In that case the forced diagonal is the same on both sides, so one diagonal state is null, and `:229` excludes that. Say so.
3. `:193` and `:229` cite part (iii) of Lemma 7.7 for the arccos(5/6) obstruction. Lemma 7.7 is stated under IsolatedOn (`:215`), which is the conclusion of Lemma 7.6. Only the arithmetic of (iii) is used, and it does not need IsolatedOn, so there is no circle. But the arithmetic should be its own lemma, placed before Lemma 7.6. The step from the Dirichlet bound to a positive-measure set where the states at t and t + gamma agree should also be written, with gamma = arccos(5/6) and g = gamma/(2 pi) turns. If the two states disagreed almost everywhere, the state would be invariant under a rotation by g - 1/6 of a turn. Iterating n times gives invariance under a rotation that, modulo the period 1/3, is within 1/(2(N+1)) of 1/12 or 1/4 of a turn. Doubling it gives a rotation within 1/(N+1) of 1/6. The state flips under 1/6, and translation is continuous in L1, so this is impossible for large N.
4. `sec_c1_c9...tex:307` cites Yu (1994) for Fubini and Tonelli for bounded Borel functions on the product of X with itself, in ACA_0. By its abstract, and by the account of it in Avigad, Dean and Rute (Annals of Pure and Applied Logic 163, 2012), that paper treats the L1 space and the dominated and monotone convergence theorems. I found no Fubini theorem attributed to it, and I did not read its full text. The instance used here is the indicator of an F_sigma set under the product of beta with itself. It follows from the two convergence theorems and Fubini for continuous functions. Give that argument, or a source that states it.
5. `GATE_RESULT.md:4` and `:18` call the inventory "Table 8.1" and the legacy rollup "Table 8.2". In the PDF these are Table 6 and Table 7.
6. `sec_e1_e11...tex:114` asserts three bounds for the six maps under the words "Direct calculus bounds", without the calculus. On my grid the suprema are 0.185|h|, 1.166|h| and 7.42|h|, against the stated 0.25|h|, 1.25|h| and 8|h|. A derivation of a few lines would close it.

## Gate D

Elliot's standing instruction to me is to confirm that Gate D, the closed object-level proof of `exists_u_I_form` (SHA-256 `628023bb...`), stays honestly exposed as open, and to flag any overclaim as blocking.

It is exposed as open at this pin.

- The strict gate exits 2 with `OPEN-CLOSED-ENDPOINT`, `OPEN-KERNEL-AUDIT` and `OPEN-OUTSIDE-REVIEW`.
- Theorem 8.3(vi) says no closed Lean term or `CutDAG` has been constructed and that Gate D remains open (`sec_f1_f4...tex:84`). Tier 3 says the same (`:239`).
- `README.md:8`, the manifest (`RELEASE_MANIFEST.json:141`, `:143`, `:144`) and `GATE_RESULT.md` record Gate D as open, and the manifest still lists F-COST-01, F-COST-02 and F-SHADOW-01 as open (`:7`).
- No document labels the paper proof as accepted or outside reviewed. `README.md:5` and the ledger record the Retest 1 REJECT.

The overclaim that remains is the mathematical one in FABLE-017. The paper asserts as a theorem that the object Gate D asks for exists and is shorter than 2^57, and it calls the proof complete. That is the open blocking finding, not a new one. One wording point belongs with it. `sec_f1_f4...tex:239` calls Gate D "open future engineering work", and the manifest has `OPEN_FUTURE_ENGINEERING_WORK` (`RELEASE_MANIFEST.json:143`). That is accurate only once the existence of the derivation is proved. Until Theorem 8.3 is proved or made a hypothesis, existence is the open mathematical question, and Gate D is where it is settled.

## What would change the verdict

1. Theorem 8.3. The three routes of Retest 1 still stand.
   - Build the object. A `CutDAG` that `analyzeCutDAG` accepts closes Gate D and FABLE-017 together.
   - State it as a hypothesis. Name the existence of a `checkDomain`-passing `RWProof` of length at most tower(1000) as a hypothesis, make Theorem 8.5 and Corollary 8.6 conditional on it, and say so in the abstract. The Lean headline theorem already has exactly this shape. The estimate of Section 8 can stay as the reason to expect the hypothesis. This can be done today.
   - Keep it as a theorem, if Elliot confirms line 49. Then the derivation has to be on paper:
     - the 102 definitions, each with its name, its arguments and their sorts, its defining formula and its length
     - how notions with set arguments are written, what they cost in each statement that uses them, and a corrected bound for tuples
     - the lemma statements in the abbreviated language, so that their widths can be counted, including the formula B of item (iv) and the encoding lemma of B1
     - step counts by a method: a simulation lemma that prices one inference of a named deduction system in `RWProof` steps as a function of formula size, with a count of inferences for each proof; or measured values, from compiling a sample of lemmas in each block with the existing compiler and reporting `rwLen` against the budget
     - an account of what the new route does differently at R1 and at the primitive recursive layer, and the removal or reconciliation of Theorem 1.5(2) and (5)

     This third route is most of the work of Gate D.
2. Elliot confirms or denies the rule change to me (FABLE-025).
3. Fix the items of FABLE-026.
4. Record this verdict in the status documents and the manifest.

## Limits of this review

- I did not run Lean. The Stage 1 kernel results are from `983465d2` and carry over because the closure digest is unchanged.
- The spindle check is exact rational interval arithmetic, and it proves the table's inequalities from the two root enclosures, which I verified by squaring. The 729-word check and the 5-cycle checks are exhaustive. The checks of Lemma 7.3(iii) are on a grid and are not a proof.
- I read the changed text of the five section files. I did not re-read unchanged proofs, among them Lemma 7.4, Lemma 7.7(i) and (iii), Lemma 7.9 and Section 6.
- I checked the new arguments as classical mathematics and noted where they use compactness, Egorov's theorem and weak-* limits. I did not check their formalisability in ACA_0 beyond that. Theorem 8.1 remains argued.
- The R1 and Theorem 1.5 figures are quoted from the repository's documents. I did not recompute them.
- The statement about Yu (1994) rests on its abstract and on a secondary description.
- I did not read the Markdown mirrors of the sections.

## Evidence

The evidence folder holds:

- `pin.txt`, `artifact_hashes_and_pdf.txt`
- `stage1_closure_digest.txt` with `lean_cmp.py`
- `gate_strict_stdout.txt`, `gate_strict_report.json`, `tests.txt`
- `gate_mutations.txt` with `gate_mutations.py`
- `reviewer_rule_diff.txt`, the change to the reviewer prompt
- `doc_consistency_scan.txt`: the scan of added lines, the size expressions left in each section, theorem and table numbers, the n(4) statements, the citations of Yu (1994) and the manifest fields
- `pinned_sentence_symbol_counts.txt`
- `fable_retest2_numeric_check.py` and `.txt`: the spindle table, the 729 words, the 5-cycle arguments, the bounds of Lemma 7.3(iii) and the arithmetic of Table 6
- `fable_retest2_firstorder_check.py` and `.txt`: the corrected first-order formula
