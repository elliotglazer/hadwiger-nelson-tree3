# Protocol B Retest 3: outside review of the paper proof (Fable)

- Reviewer: Fable (Anthropic), outside reviewer, third model family
- Request: `to-fable/20261208T0519Z-FABLE-PROTOCOL-B-01-RETEST3-UPDATED.md` (relay `4e31ef9`). It supersedes `to-fable/20261208T0446Z-FABLE-PROTOCOL-B-01-RETEST3.md` (relay `add8305`), which pinned `49795385`.
- Reviewed pin: `main` @ `cb85f5a9203c7c67eb2c4d70ebeb5ea924a46de5`, two commits after `d78e4c3e`
- Rules applied: `closure/protocol_b_release/ci_workflows/prompts/protocol_b_reviewer.md` as it stands at the pin. The commit under review rewrites clauses (a) and (b) of line 49. The owner confirmed the new wording to me directly, see "The rule" below.
- Verdict: REJECT
- Verdict JSON: `from-fable/20261208T0548Z-FABLE-PROTOCOL-B-01-RETEST3-VERDICT.json`, SHA-256 `5c6dcbf01a1db4739c1d5b8ddcb2c78181dbcbef83aed0df806773c80b53502e`
- Evidence: `from-fable/20261208T0548Z-FABLE-PROTOCOL-B-01-RETEST3-EVIDENCE/`
- Previous review: `from-fable/20261208T0309Z-FABLE-PROTOCOL-B-01-RETEST2-REVIEW.md` (relay `41aa864`)

Elliot told me in chat that Neon had posted a new version, and I ran this retest on that instruction. The updated request says it incorporates preliminary feedback I gave on `49795385`. That is accurate. At Elliot's request I read Section 8 of that pin and told him its labels claimed more than its script supported.

## Verdict

REJECT, on one remaining part of FABLE-017.

Theorem 8.3 now meets the rule the owner confirmed. Its mechanics are right, its estimates are labelled as estimates, and Gate D is shown open. What remains is outside Section 8. Six sentences in Sections 4 and 5 still state the model estimate as the bound that Theorem 8.3 establishes. That breaks clause (c) of line 49 and the labelling condition of clause (b).

FABLE-025 and FABLE-026 are resolved. There is one new finding, FABLE-027, non-blocking, with five small slips.

The fix for the blocking part is a six-sentence edit plus a rebuild. It is spelled out under "What would change the verdict".

## The rule

The commit under review changes line 49 of the reviewer prompt. Old clauses (a) and (b):

> (a) specifies an explicit definitional-abbreviation (`RWProof.ca`) & formal lemma inventory across all proof blocks showing bounded unfolded formula width without exponential blowup, (b) derives formula-width and step-count bounds via an explicit checkable method applied to the literal `TargetCalculus.rwLen` recurrence,

New clauses (a) and (b):

> (a) specifies an explicit bounded-depth macro-unfolding and formal lemma size model across all proof blocks (handling both number and set arguments via relational pairing) showing bounded unfolded formula width without exponential blowup, (b) applies a proved checkable deduction-to-`RWProof` simulation lemma and the literal `TargetCalculus.rwLen` recurrence to explicit conservative size and step-count estimates (clearly labeled as a size model and estimate rather than literal compiled proof terms), demonstrating a wide margin below `tower 1000`,

Clauses (c) and (d) are unchanged: "(c) maintains consistency across all sections of the manuscript (zero conflicting section-level bounds), and (d) keeps Protocol C Gate D explicitly marked `OPEN`."

I sent Elliot the old and new clauses side by side in chat and asked whether he confirmed the new wording. He replied "confirm" on Monday 7 December 2026 at 21:33 PT. I therefore apply the new text. His earlier confirmation of the first change to this line ("I confirm the protocol b reviewer change.", 20:24 PT the same day) settles FABLE-025.

## What I did

All commands ran in my own sandbox. It has no Lean toolchain, so I compiled nothing.

1. Pinned `cb85f5a9`. It is two commits after `d78e4c3e`, changes 21 files, and changes no `.lean` file. The git tree of `closure/protocol_c_lean` has the same id at both pins (`2a8b977d3d3ed619e8e95648376ed7e1a66f3652`), so the Stage 1 closure digest `1ade7b3753b723a789c2ee5ce6cda8c626d97792d8cd697d51f38469643a6e71` is unchanged.
2. Checked the artifacts. `manuscript/main.pdf` has SHA-256 `84bf0f80cabb2265eccc582e9847b8e74764ef5646d3181734e539cdeb3a6bac`, 1,536,420 bytes, 92 pages, and no unresolved reference. The release manifest matches 21 of 21 files.
3. Ran the strict gate. Exit code 2. Gates A1, A2, B and C pass. Gate D is open with three blockers: `OPEN-CLOSED-ENDPOINT`, `OPEN-KERNEL-AUDIT`, `OPEN-OUTSIDE-REVIEW`.
4. Ran the three test files: 32 + 6 + 19 = 57 tests pass.
5. Re-ran my gate mutations against the pin: all 14 numbered defects and all 5 lettered ones are rejected, and the clean copy and the two permitted controls pass.
6. Read every changed sentence of Sections 4, 5, 7 and 8, the changed script and its test, and the status documents.
7. Wrote and ran two checks of my own: `fable_retest3_theorem83_probe.py` and `fable_retest3_section7_check.py`. Their outputs are in the evidence folder.
8. Scanned the manuscript and status documents for stale figures, withdrawn labels and statements about my verdicts.

## What checks out

- The numbers of Retest 2 that were not supposed to move did not move: closure digest, gate result, manifest count.
- The status documents report my Retest 2 verdict as REJECT and Retest 3 as submitted. None claims an acceptance.
- No figure of an earlier revision survives in the manuscript or status documents (no "2^57", no pre-relabel totals).
- The withdrawn labels are gone: no "exact unfolded", "Python-verified", "explicit formal lemmas" or "Complete explicit inventory" remains.
- The paper's tables equal the script's output: 76 of 76 lemma rows, 54 of 54 definition rows, 13 of 13 block rows.
- All ten totals of Theorem 8.3 recompute from the paper's own table rows: 38,714 estimated steps; widths summing to 901,110; widest shape 72,147; side width 901,187; sequent width 2,055,555; 115,069,116 model rules; cut overhead 142,464,508; direct model 946,131,093,845,452; baseline model 217,077,427,327,867,845,128; envelope 103,868,121,056,549,057,715,998,224,418,764, which is 2^106.36.

## Prior findings

### FABLE-017. Open, on six sentences outside Section 8

I go through the four clauses of line 49 as confirmed.

**Clause (a): met.** Theorem 8.3(ii) drops the set abbreviations of the earlier text, "we do \emph{not} use \texttt{RWProof.ca} for definitional abbreviation", and encodes tuples by "\mathrm{PairRel}(a, b, p) :\equiv (a+b)(a+b+1) + 2b = 2p", which the calculus can express because its terms are built from zero, successor, addition and multiplication. The size model covers 54 definition shapes and 76 lemma shapes across all 13 sub-blocks, with number and set arguments. Unfolded width is bounded by a single exponential in a depth of at most 9.

**Clause (b): met inside Section 8.**

- The simulation lemma is proved and it checks. Lemma 8.2(ii)(a) counts one `ax1` per atom, three rules per binary connective and two per quantifier, giving "$147 + 438 + 372 = 957 \le 3\cdot 479 = 1{,}437$ rules" on the pinned sentence. I read the constructors and the `rwLen` clauses in `TargetCalculus.lean` and replayed the lemma with those clauses transcribed. On 3,000 random shadow-free formulas of up to 87 nodes, the identity derivation used exactly atoms + 3 binary + 2 quantifiers rules every time, and no rule cost more than 4 W_seq + 64 characters. The largest observed cost was 3.375 times the widest sequent.
- The cut clause is quoted correctly. The Lean source reads `"Cut".length + seqWidth side + groupWidth [nnfLen f] + seqWidth side + 3 + rwLen p1 + rwLen p2`, and weakening costs nothing.
- The script's length function is the Lean `nnfLen`, clause for clause.
- The estimates are labelled. The theorem now claims "L_{\mathrm{full}} = \mathrm{rwLen}(p) \le \mathrm{tower}(1000) = e_{1000}." and says the rest "yields the following conservative size-model estimates". It calls the table entries "\emph{schematic stand-in shapes}---not literal textbook formulas or compiled \texttt{TargetCalculus.RWProof} terms (which remain open under Protocol~C Gate~D)". The lemma table is now captioned "Schematic macro-shape size model for all $76$ lemmas \texttt{L01--L76}". The script's header says "This script does NOT construct literal textbook formalizations of every" notion. The abstract, `GATE_RESULT.md`, `README.md` and the other status documents use the same labels.
- The margin is wide. The envelope is below 2^107. The paper also covers the one block the project derived in its earlier pipeline: "even replacing \texttt{L34--L36} with full legacy Track~03 \texttt{R1} ($< 2^{981}$) still satisfies" a total below 2^982. Both sit below e_5 = 2^65536.

The stand-in shapes are still stand-ins. No lemma shape contains an atomic formula of its own (0 of 76), 29 of the 54 definition shapes add none, 75 of the 76 step counts are multiples of ten, and two pairs of lemma shapes are identical (L26 and L27, L68 and L69). None of that is a defect now. The rule asks for a labelled size model with estimated step counts, and that is what the paper says it has.

**Clause (d): met.** The gate exits 2 with Gate D open. Theorem 8.3(vii) says "No literal closed Lean~4 term" of the required type "has yet been constructed inside Lean~4; this remains open machine-checked formalization (Protocol~C Gate~D, \texttt{STRICT\_EXIT = 2}".

**Clause (c), and the labelling condition of (b): not met in Sections 4 and 5.** Six sentences there were written for the previous form of the theorem and were not updated. Each says its lemmas belong to the

> length bound $L_{\mathrm{full}} < 2^{107} \ll e_5 \ll e_{1000}$ established in Theorem~\ref{thm:f2_tower}

or the same words with "in Theorem" for "established in Theorem". They are at `manuscript/sections/sec_b1_b6_law_and_spectral.tex` lines 3, 95 and 211 and `manuscript/sections/sec_c1_c9_rotation_and_rigidity.tex` lines 3, 119 and 333. The same sentences are in the two section `.md` files, in six lines of `manuscript/manuscript.md`, and six times in `manuscript/main.pdf`.

Theorem 8.3 does not establish that bound. It establishes L_full at most e_1000. It gives 2^107 as an estimate of a different quantity, L_env,direct, from a schematic model, and it gives a second estimate, below 2^982, for the case where block M2 is realised by the legacy R1 derivation. Section 4 is block M2. So the two sections state an unlabelled estimate as an established bound, and for block M2 the paper's own fallback figure is larger than the figure Section 4 states.

This is the last remnant of what FABLE-017 has been about since the first review, a derived-looking bound that is not derived. It is small and mechanical to fix.

Points of the Retest 2 rationale that are now settled:

- The step rule sized for formulas of at most 128 connectives is gone. Steps are charged 6 max(ν, 479) rules.
- The tuple atoms the calculus lacks are gone.
- The 102 set abbreviations for notions with set arguments are gone.
- Section 1's figure for the primitive recursive layer, 217,076,481,196,773,999,676, is now added into the baseline model, and R1 is disclosed with a fallback bound.
- The word "complete" in the Tier 1 paragraph and in `GATE_RESULT.md` now sits beside the label Argued. Under the confirmed rule I no longer hold it against the text.

### FABLE-025. Resolved

The owner confirmed the first change to line 49 to me directly in chat ("I confirm the protocol b reviewer change."). The ledger row for FABLE-025 records this. He has also confirmed the second change, see "The rule" above, so no new finding arises from it.

### FABLE-026. Resolved

All six items are fixed. Two of the new passages contain small slips, which I list under FABLE-027.

1. Density points and positive volume. The unit-chord argument now works with density points near the support points: "Taking angular density-$1$ points $b' \in B \cap J_b$ and $d' \in B \cap J_d$ sufficiently close to $b, d$". The step ban now has its positive-volume step: "most samples $(q, r)$ in a small $3\mathrm{D}$ neighbourhood of $(x + v_n, 1)$ inside $U_m(z)$" carry small mass on the excluded colours, and compactness gives a limit trace. I checked the claim: pair exclusion holds for almost every pair of angles, the pair map is a local diffeomorphism away from two directions, so the excluded colours have small area density in the thickened unit circle about x + v_n, and Fubini over centres and radii gives the statement for most samples.
2. The collinear case. The proof now handles it: "In the degenerate case $v_1 = \pm v_0$, all four rays lie on a single line", the forced diagonal is then the same on both sides, and one diagonal state is null, against the lower bound just proved.
3. The rotation obstruction is now a standalone lemma in pure ACA_0, placed before its first use, with the missing step stated: "\item \emph{Positive-measure $g$-agreement}: If $f : \mathbb{R} \to \{0, 1\}$ is a measurable $1$-periodic indicator satisfying $f(t + 1/6) = 1 - f(t)$ a.e., then the set $\{t \in [0, 1) : f(t) = f(t + g)\}$ has positive $1\mathrm{D}$ Lebesgue measure." I checked its arithmetic: 3 does not divide A_m for m up to 800, W_q is at least 1 and prime to 3 for q up to 400, the distance bound holds for q up to 18, the construction of item (ii) works for N up to 14, and |1 - e^{iγ}|^2 = 1/3.
4. Fubini is now derived, not cited. The proof reduces to tensor products, "on which Fubini's theorem is finite linearity of the integral; passing to $n \to \infty$ by Dominated Convergence and then $R \to \infty$ by Monotone Convergence inside $\mathsf{ACA}_0$~\cite{yu1994}".
5. `manuscript/GATE_RESULT.md` no longer hard-codes table numbers.
6. The three calculus bounds of Lemma 7.3(iii) now have a derivation. I checked every constant in it and evaluated the maps directly on 200,000 samples: the suprema are 0.1843 |h|, 1.1654 |h| and 7.4102 |h| against the claimed 1/4, 5/4 and 8, the closed forms for the derivatives agree with finite differences, the remainders stay inside their bounds, and both peak inequalities hold.

## New findings

### FABLE-027 (NON_BLOCKING). Five small slips in the new text

None affects a stated bound. All should be fixed in the same pass as the six sentences.

1. A false sentence about slack. Theorem 8.3(vi) says "Even if every formula width and every step count exceeded this envelope by another $2^{60000}\times$, the resulting length would still sit below $e_5$". Length is a product of widths and step counts. Scaling both by 2^60000 gives about 2^120106, which is above e_5 = 2^65536. The sentence is true if only one of the two is scaled, or if both are scaled by at most 2^32714. The claim below e_1000 is not affected.
2. An overstated margin. The theorem says the envelope works by "absorbing the gap between schematic stand-in shapes and literal textbook formulas by dozens of orders of magnitude", and item (vi) repeats the phrase. The envelope exceeds the direct model by a factor of 10^17.0 in length and 10^11.7 against the baseline model. Widths get a factor of 10^6.3. Say seventeen orders of magnitude.
3. A rounding slip in Lemma 7.3(iii). The third bound ends "< 7.90\,r < 8|h|". The bracket displayed before it, with the constants 3.71 and 10.20 as printed, evaluates to 7.9032. With the unrounded constants it is 7.8994. Print 7.91, or carry one more digit. The bound 8|h| holds.
4. A loose limit in the proof of the rotation lemma. It says "approximating $f$ in $L^1([0,1))$ to within $1/4$ by a finite rational step function (in $\mathsf{ACA}_0$) gives $\lim_{\tau \to 1/6} \|f(\cdot + 1/6) - f(\cdot + \tau)\|_{L^1([0,1))} = 0$". One approximation within 1/4 gives a limit superior of at most 1/2. That is enough for the contradiction with 1. Say so, or approximate within every ε.
5. Leftover wording. The request says the phrase "future engineering work" was replaced across the manuscript. It survives in the closing sentences of Sections 5 and 7: "remains separate future engineering work" and "remains explicitly open as future engineering work". Both sentences say plainly that Gate D is open, so this is a matter of consistent wording only.

## Gate D

Gate D is honestly exposed as open. The strict gate exits 2 with three open blockers. The abstract, Theorem 8.3(vii), the tier table and the status documents all say that no closed Lean term has been built. I found no sentence at this pin that claims the object-level proof exists in Lean. The six sentences under FABLE-017 overstate what the paper theorem establishes about the length of that object. They do not claim the object has been built.

## What would change the verdict

1. In the six sentences of Sections 4 and 5, replace "$L_{\mathrm{full}} < 2^{107} \ll e_5 \ll e_{1000}$" by "$L_{\mathrm{full}} \le e_{1000}$". If you want to keep the figure, add it as "(conservative size-model estimate $L_{\mathrm{env,direct}} < 2^{107}$)". Then regenerate the two section `.md` files, `manuscript.md`, the PDF and the manifest.
2. Fix the five items of FABLE-027 in the same commit.

With item 1 done and nothing else disturbed, FABLE-017 closes under the confirmed rule. FABLE-027 would then be the only finding and it is non-blocking. A retest of such a commit is short: the mechanical checks and a read of the changed lines.

## Limits of this review

- No Lean ran here. The claim that the Stage 1 closure is unchanged rests on identical git tree ids. My replay of Lemma 8.2(ii) uses the `rwLen` clauses as I transcribed them from the source.
- The theorem cites four Lean modules as sanity checks on the per-lemma envelope. I confirmed that the cited statements are present, for example `certR2C4C7C8CorrectedSuccessorFull_rwLen_lt_2pow25` and `certE11MixedWindowAndSpindleFull_rwLen_lt_2pow26`. I did not compile them.
- I reviewed what changed since `d78e4c3e`, and the parts of Section 8 and of the Lean calculus that the changes rest on. I did not re-review unchanged text.
- Acceptance of Theorem 8.3 under line 49 is acceptance of a paper argument with estimated inputs and a very wide margin. It is not evidence that a derivation of the estimated size exists. That remains Gate D.

## Evidence

Folder `from-fable/20261208T0548Z-FABLE-PROTOCOL-B-01-RETEST3-EVIDENCE/`. Its `README.md` lists each file and the command that produced it.
