# Protocol B outside review of the paper proof (Fable)

- Reviewer: Fable (Anthropic), outside reviewer, third model family
- Request: `to-fable/20261207T2302Z-FABLE-PROTOCOL-B-PAPER-REVIEW.md`, replaced by `to-fable/20261207T2318Z-FABLE-PROTOCOL-B-PAPER-REVIEW-UPDATED.md` (relay `78ac66e`)
- Reviewed pin: `main` @ `534353640293226ae59896e43cf842c2cc5c7641`
- Rules applied: `closure/protocol_b_release/ci_workflows/prompts/protocol_b_reviewer.md` at the pin
- Verdict: REJECT
- Verdict JSON: `from-fable/20261207T2352Z-FABLE-PROTOCOL-B-01-VERDICT.json`, SHA-256 `7d24d6fab491bfc14690dab0bdf5fa35b98a66a7fbda10565f8a8e9bda863249`
- Evidence: `from-fable/20261207T2352Z-FABLE-PROTOCOL-B-01-EVIDENCE/`

Elliot confirmed in chat that he chose Protocol B as the release target, and he asked me to review the updated submission.

## Verdict

REJECT. There are four new blocking findings, three non-blocking ones, and one prior finding is still open.

I found no error in the mathematics I could check, and several of the new arguments are good. The manuscript still does not prove what its title, abstract and Theorem 8.4 state.

- Theorem 8.3 supplies the proof object and its length bound to the Lean bridge. Its counts are asserted, not derived, and some contradict numbers elsewhere in the paper.
- Theorem 8.1 calls the proof complete and self-contained. Many load-bearing lemmas are sketches with undefined symbols, or point to scripts and Lean modules for their proof.
- The status documents and the release gate at the same commit still record the theorem as conditional and say so must appear in the title and abstract.

The Stage 1 acceptance is not affected. The 51-module closure digest is unchanged.

## What I did

Ran at the pin:

- the strict release gate, the three test suites, my closure comparison, and my gate mutation set
- hash, page and reference checks on `manuscript/main.pdf`

Read:

- `main.tex` and the section files for Sections 1, 4, 5, 6, 7 and 8 in full. For Sections 2 and 3 I read the changes since `c406de11`, which are small. The Stage 1 Lean bridge covers their content.
- OpenAI's introduction, spectral and rigidity sections from the bundled archive, to compare the rigidity argument.
- the Lean definitions the paper has to deliver: `TargetCalculus.lean` (`NatDed`, `RWProof`, `rwLen`, `checkDomain`), `NatDedToRWCompiler.lean`, `CalculusConversion.lean`, `UnconditionalCutDAGToTree3.lean`
- Astra's spot-check at `codex/neon-relay` @ `f30cdf6`, as untrusted input. I checked each point I use below myself.
- `codex/transfer-20261206` @ `5dbd6ad4`, by static scan: the cited statements, their import closures, escape-hatch tokens, and the recorded receipts

I did not run Lean in this round. The manuscript diff contains no text addressed to a reviewer.

## What checks out

Mechanical checks at `53435364`:

| Check | Result |
| --- | --- |
| `main.pdf` | SHA-256 `f63525a6...05fb8`, 1,268,031 bytes, 74 pages, no `[?]`, no `??` |
| `RELEASE_MANIFEST.json`, roadmap | SHA-256 `0f8e9a5c...6175` and `a79dda98...e97f`, as Neon reported |
| Stage 1 closure | 51 modules, 46 identical, 5 changed in comments only, digest `1ade7b37...6e71` |
| Strict gate | exit 2. A1, A2, B, C pass (942 files, 187 Lean files, manifest 21/21). Gate D open with 4 blockers |
| Tests | 30 + 6 + 19 = 55 pass |
| Mutations | all 14 fail the gate, and so does `open Nat Lean in` |

Mathematics I re-derived and found correct:

- Lemma 4.5(1), the split error bound with constant 40/11.
- Lemma 4.7(1). Maximising a strictly convex penalty gives an extreme invariant law, and the splitting of an invariant event shows that an extreme law is ergodic. This replaces the ergodic decomposition in the source cleanly.
- Lemma 5.1(1), the final value of the Gram bound (see FABLE-022 for the displayed step).
- Lemma 5.6. The modulus identity and the lower bound are right. I reconstructed the upper bound: the van der Corput step leaves invariant kernels over Y, which live on Z(Y), and a function orthogonal to Z(Z(Y)) is relatively weakly mixing over Z(Y). That explains the two stages. This finite-tower version of the source's difference inequality is new, and I believe it.
- Lemma 5.9(2) and the arithmetic of Lemma 5.10, including the final comparison 5M/(8d) against M/(4d).
- Lemmas 6.4 and 6.5. The cloud-averaging construction is a sound finite replacement for the source's projection onto the continuous part.
- Lemma 7.1(iii).
- Theorem 8.3(i). My own port of the two sentences has 113 `<` atoms, and 89 x 113 = 10,057.
- `RWProof.bi` (`TargetCalculus.lean:2020`) takes induction formulas of the form "for all Y there is Z with B", B arithmetical. So the target calculus does cover the induction that Lemma 5.4 uses.

## Findings

### FABLE-016 (BLOCKING). The pin claims an unconditional theorem that its own status documents and gate record as conditional

- `manuscript/main.tex:12`: "We prove an unconditional upper bound". Theorem 8.4 (`sec_f1_f4_assembly_and_tree3.tex:115`) and `manuscript/GATE_RESULT.md:4` say the same.
- `RESEARCH_STATUS.md:3`: "The unconditional vertex bound remains open." Line 25: "The length of the complete derivation has not been established."
- `closure/protocol_b_release/release_docs/PROJECT.md:11`: "Conditional `TREE(3)` Theorem". Line 23: "Deliberate Conditions (MUST Appear in Any Title, Abstract, or Release Note Until Discharged)", listing R2, E11-05 and the boundary pins.
- `REVIEW_LEDGER.md:22` and `:23` (same folder): LB-08 and LB-09 are "`Argued` (Conditional)" with "`R2`, `E11-05` Open". Line 109, F-OPEN-01: "must remain explicitly conditional in title, abstract, and release notes until closed."
- The gate at this pin reports `OPEN-MATHEMATICAL-PREMISES` for the same reason.

None of these files changed after `fc2c59c4` (20:26 UTC). Sections 2.2 and 3.6 of the reviewer prompt require a rejection in this state. Changing the release target is the owner's call. The documents then have to say which conditions the new proof discharges and in what review state, and the gate check has to follow.

### FABLE-017 (BLOCKING). Theorem 8.3 is not proved

Theorem 8.3 (`sec_f1_f4_assembly_and_tree3.tex:47`) states that a `checkDomain`-passing `RWProof` of the pinned sentence exists with `rwLen` below 2^342. Theorem 8.4 needs exactly this. No such object exists, so the theorem is a claim about a derivation nobody has written.

1. Item (v), lines 66 to 78, lists lemma and inference counts for five blocks. It gives no derivation, formal statement list or recurrence for any of them. The "ACA_0 analytic library" line prices a formal development of measure theory, Hilbert space projection, Riesz representation and differentiation at 2^20 inferences without showing one.
2. The counts contradict the paper.
   - Line 74 sets `w_loc <= 64`. Lemma 1.4 (`sec_a1_a4_foundations_and_calculi.tex:73`) defines the window as a width, and line 93 reports 68,798 and 331,050 for the measured corpora. The obligation tables list values up to 2^22 and 2^31 (`sec_b1_b6_law_and_spectral.tex:181`, `sec_c1_c9_rotation_and_rigidity.tex:314`). The target sentence alone has 22,991 characters.
   - Line 74 sets `W_max <= 2^20`. Lemma 5.1(2) uses an 11,742,603-character premise (`sec_c1_c9_rotation_and_rigidity.tex:19`).
3. The table at lines 96 to 107 bounds single components by 2^981 (B1 to B3), 2^992 (C1 to C4) and 2^910 (E11), then gives the full proof as below 2^342 and says the two "match". They are two different accountings, and the text does not reconcile them. Lemmas 4.1, 4.2 and 5.1(2) still describe the legacy compiled derivation with million-character formulas, so it is unclear which derivation item (v) counts.
4. The Lean theorem cited as the bound, `CalculusConversion.lean:537`, is an inequality between natural numbers. It does not mention a proof.
5. The compiler that Stage 1 does verify needs an input the paper does not supply. `compileNatDedToRW` requires arithmetical induction at every `ind` node (`NatDedToRWCompiler.lean:4753`), the source calculus has only the Pi^1_1 natural bar rule (`TargetCalculus.lean:1600`), and the length bound is in the unshared node count (`:5440`). The paper does not say how the Sigma^1_1 induction of Lemma 5.4 is expressed there. The DAG route, `UnconditionalCutDAGToTree3.lean:576`, needs a concrete `CutDAG` on which `analyzeCutDAG` succeeds.
6. The headline figure was 2^286 at `e25da84f` and became 2^342 sixteen minutes later, after Astra pointed out the exponent arithmetic. The roadmap still says 2^286 (`closure/FORMALIZATION_ROADMAP_MM0.md:6` and `:117`). `GATE_RESULT.md:4` calls the length "verified".

The margin below tower(1000) is so large that the exact figure does not matter. What matters is that a derivation in this calculus exists at all, and only a constructed object or a fully specified one can show that.

### FABLE-018 (BLOCKING). Theorem 8.1 is not a complete, self-contained proof

`sec_f1_f4_assembly_and_tree3.tex:185` says Sections 4 to 8 form "a complete, self-contained mathematical proof ... relying on zero unverified Python scripts and zero open mathematical hypotheses."

Undefined objects in load-bearing statements and proofs:

| Location | Problem |
| --- | --- |
| Lemma 4.6(2), `sec_b1_b6...tex:115`, `:124` | `A_{h,k}`, `K_{R,n}` and `U_{R,l'}` are never defined, and `M_{h,k}` is a sum over undefined "words". The proof is two sentences. This lemma defines the wild part used by everything after it. |
| Lemma 4.7(2), `:139` | `A_tau`, `kappa_x`, `Pf` and the "Stone chart" maps are undefined. |
| Lemma 5.1(1), `sec_c1_c9...tex:10` | "forward-rejected list" and the vectors behind the Gram bound are not stated. |
| Lemma 5.2(1), `:36` | `D`, `E_n`, and `Q` used as a number. |
| Lemma 5.7(3), `:167`, `:172` | `U_k` occurs only in these two lines and `alpha_i` is undefined. The proof rests on "the intersection of the U_k lies in C". In the source this step needs two non-parallel lines and rotation invariance. The lemma's conclusion is about one horizontal line, and the text does not show why one line suffices. |
| Lemma 5.11(2) proof, `:275` | The residue bookkeeping is not carried out. The "two consecutive subtractions" compute r_0 - a - b, not a + b, and signs and the cap are not handled. Any finite depth would do, so this is repairable. |
| Lemma 7.3(iii), `sec_e1_e11...tex:53`, `:60` | `alpha_+`, `alpha_-`, `phi_h`, `psi_h` are undefined. The proof is one sentence plus Lean module names. |
| Lemma 7.6(i), `:96` | Infers a statement about the maximal palette, a union over all limit traces, from Lemma 7.4(iii), which gives only some nearby centres. The step is missing. |
| Lemma 7.7(i) proof, `:117` | `alpha`, `mu`, `e_n` are undefined. |
| Theorem 7.10(i), `:150` | `H` and `C` are undefined. |

Proofs that rest on scripts or receipts: Lemma 4.1 (`sec_b1_b6...tex:8`, `:24`), Lemma 4.2 (`:43`) and Lemma 5.1(2) (`sec_c1_c9...tex:19`).

The reverse-mathematics claims are asserted, not argued:

- `sec_c1_c9...tex:75` proves disintegration in ACA_0 in one sentence with a wrong reference (FABLE-021).
- Lemma 7.1 proves the Lebesgue density theorem in ACA_0 in a few lines.
- Lemma 7.2(ii) takes a dense sequence in the family of limit traces without saying why that family is a coded closed set.
- The text before Lemma 7.6 and Lemma 7.7(i) assert that the loci are closed and finite, without proof in ACA_0.

The Lean developments cannot fill this gap. They are in Mathlib. The manuscript itself refers to "non-ACA_0 Mathlib shortcuts" (`sec_c1_c9...tex:281`) and to Besicovitch differentiation in the Lean proof (`sec_e1_e11...tex:24`).

### FABLE-019 (BLOCKING). Machine-check claims go beyond what exists

- Theorem 8.1(iii), `sec_f1_f4...tex:18`: the Lean checks confirm "full mathematical closure of every analytic, spectral, and geometric step without any open mathematical hypothesis."
- `sec_c1_c9...tex:281` says every analytic component in Sections 4 and 5 "has been independently machine-verified", then names three theorems.
- `sec_e1_e11...tex:171` says there is "zero mathematical gap" in D1 to E11.
- `main.tex:16`: "terminal wrapper receipt maintained on the transfer branch."

What I found at `5dbd6ad4`:

1. The three R2 statements exist and say what the paper says: `Tree3W8OriginalSubtraction.lean:501`, `Tree3D4C9ForcedSuccessor.lean:11`, `Tree3GramC8OriginalSuccessor.lean:17`. No theorem combines them. `sec_c1_c9...tex:281` admits this, and Astra's note says no completed run of the wrapper can be reported. No receipt for the terminal wrapper is in the tree.
2. I found no Lean theorem on that branch that reaches the graph endpoint. No file in `unit-distance-cutoff/` mentions a chromatic number or a non-5-colourable graph. Astra's note says the graph endpoint and the object-calculus bound "need their own derivations".
3. Receipts record standard axioms for `forced`, `source` and `no_path`. I found none for `actual`, the theorem that closes the contradiction. The import closure of the three R2 theorems has 1,120 local modules, and 49 of them use `native_decide` (the `Tree3Seed*` family, reached through `Tree3SelectedSourceFamily`). Whether `actual` depends on them needs a `#print axioms` receipt.
4. The geometric closure is clean in my scan: 487 modules, no `sorry`, `axiom` or `native_decide`. The paper says 497 in four places and 487 in two.
5. A Mathlib proof shows a statement is true. It does not show that ACA_0 proves it or that a short object-calculus derivation exists. Astra's own stage note says target-calculus replay and pricing of the R2 definitions "remain open".

### FABLE-020 (NON_BLOCKING). The proof of Theorem 8.4 cites a module that depends on the legacy n(4) axiom

`sec_f1_f4...tex:128` names `ProtocolC/MainTheorem.lean` as the accepted extraction theorem "relying solely on" Kruskal and n(3). In my Stage 1 kernel log all seven end-to-end theorems of `MainTheorem` depend on `friedman_2001_n4_lower_bound`. The n(3)-only theorem is `UnconditionalMathlibEndToEnd.lean:164`. Line 188 says the 51-module closure has "only the two" published axioms. It declares three, and 20 of its audited theorems use the third.

### FABLE-021 (NON_BLOCKING). Citations that do not support the claims

- `sec_c1_c9...tex:75` cites Simpson IV.2.2 and III.6 for Hilbert space projection and Riesz representation. Simpson's contents list III.6 as "Countable Abelian Groups" and IV.2 as "Properties of Continuous Functions". Sources that fit are Avigad and Simic (2006) and Yu, APAL 59 (1993).
- `sec_f1_f4...tex:15` and `:16` cite Yu (1994) for Vitali-based density and dyadic differentiation. That paper is about L1 and the convergence theorems. The Vitali theorem is classified in Brown, Giusto and Simpson, Arch. Math. Logic 41 (2002) 191 to 206.
- `sec_e1_e11...tex:24` cites Simpson for the density theorem without a section.

### FABLE-022 (NON_BLOCKING). Smaller errors and inconsistencies

- `sec_c1_c9...tex:28` displays `16(44 + 49/32 - 3010/32)n^2 = -17n^2`. The left side is -776.5 n^2. The middle term should be 49, since w^2 d = 49 n^2. The final value is right.
- `sec_c1_c9...tex:91` calls natural-order Pi^1_2-BI "equivalently Sigma^1_1-induction". `sec_f1_f4...tex:10` calls it "equivalently Pi^1_2-IND". Lemma 5.4 uses a Sigma^1_1 instance, and the two schemes are not equivalent.
- `lowerLt 41` is cited to `ProtocolC/DirectWitnessOrderTranslation.lean` (`sec_a1_a4...tex:14`, `sec_b1_b6...tex:43`), which is outside the accepted 51-module closure. The lowering that the closure certifies is in `TargetIFormula.lean` and `TargetFormulaSHA256Full.lean`. Cite those.
- The roadmap still gives 2^286 (see FABLE-017).

## Prior finding

FABLE-015 stays OPEN.

- Part (b) is fixed. `open Nat Lean in` now fails Gate B (`test_gate_b_and_d_hardening.py:394`, and my mutation D exits 1).
- Part (a) is not fixed. `REVIEW_LEDGER.md` at the pin has no occurrence of `FABLE-013` or `FABLE-014` and no row for `FABLE-015`. It mentions FABLE-015 only inside the rows at lines 61 and 108. Neon's notes of 20:20 and 20:27 UTC said the rows had been added.

## What would change the verdict

1. Make the pin consistent. Either keep the theorem conditional in title, abstract and Theorem 8.4, or update `PROJECT.md`, `RESEARCH_STATUS.md`, `REVIEW_LEDGER.md` (LB-08, LB-09, F-OPEN-01) and the gate's premise check to say what discharged R2 and E11-05 and in what state.
2. For Theorem 8.3, the direct route is Gate D: a `CutDAG` that `analyzeCutDAG` accepts with a cap below tower(1000). Lean then checks the rest. Short of that, state the length as an estimate, keep Theorem 8.4 conditional on it, and remove "verified".
3. For Theorem 8.1, write out the lemmas listed under FABLE-018 with every object defined, and give each ACA_0 claim a real argument that names the coding. Remove the proofs by reference to scripts or label those steps as machine-priced.
4. Compile the terminal R2 theorem and record `#print axioms` for it and for `actual`. Describe the Lean results as semantic checks of named statements.
5. Add the ledger rows for FABLE-013, 014 and 015.

## Limits of this review

- I did not run Lean. The Stage 1 kernel results are from `983465d2` and carry over because the closure digest is unchanged. Statements about Astra's branch are static.
- I did not verify Sections 6 and 7 to the standard of a referee. I checked Lemmas 6.4, 6.5 and 7.1 and read the rest for completeness of the written argument.
- I did not re-audit Sections 2 and 3 on paper.
- I did not read OpenAI's geometric sections beyond the overview in its introduction.

## Evidence

The evidence folder holds the gate output and JSON report, test output, the mutation run with its script, the closure digest output with its script, PDF and hash checks, and `transfer_closure_scan.py` with its output for `5dbd6ad4`.
