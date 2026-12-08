# PB-M2 & PB-M1 Unified Atomic Remediation Dossier (`PB-FIX-03`)

**Purpose:** Exact, line-by-line remediation blueprint covering all remaining findings from Milestone Check #2 (`ASSEMBLED_PROOF_REVIEW.md` / `PB-M2`) and Milestone Check #1 (`BLIND_DEPENDENCY_RECONSTRUCTION.md` / `PB-M1`), staged for **one atomic post-closure rebuild** of `manuscript/` + `RELEASE_MANIFEST.json` + `GATE_RESULT.md` without disturbing the current 21/21 manifest integrity beforehand.

**Already Remediated & Verified (Outside Frozen `manuscript/`):**
- `PB-M2-B04`: Fixed in `closure/protocol_c_lean/ProtocolC/ReceiptComposition.lean` (`r1_concrete_headroom` updated to R1's exact `C + 14 < 2^18, W + 64 < 2^49`, proving `< 2^998 < 2^1000 < tower 5` with `[propext, Classical.choice, Quot.sound]`) & `PC3_REPORT.md`.
- `PB-M2-M04`: Fixed across all 21 legacy Python scripts in `closure/` (`py_compile` 21/21 PASS, `0` hardcoded path leaks, `0` `__pycache__`).
- `PB-M2-m04`: Fixed in `closure/protocol_c_lean/PROTOCOL_B_C_GOVERNANCE_DRAFT.md` (`LB-01 → PC-1`, `LB-07 → PC-3`).
- `PB-M2-M03`: Cleanly isolated in `protocol_b_release/audit_r1_closed_pr_rank_clean.py` + `r1_pr_rank_audit_clean.json` (`audited_max_pr_rank = 87`, `bare_pr_function_max_rank = 85`, `0` exploratory `tree3-r1-original-*` refs; exploratory `max_rank = 528` explicitly segregated).
- CI Gate Added: `protocol_b_release/verify_all_closure_hygiene.py` (enforces `0` hardcoded paths, `0` `__pycache__`/`.pyc`, `0` Lean `sorry`/`admit`/`native_decide`/`unsafe`, and strict UTF-8 no-BOM JSON across all `closure/` shards).

---

## 1. Atomic Blueprint for `PB-M2-B01` (Protocol B Reporting Alignment vs `RESEARCH_STATUS.md` `65121f26`)

**Protocol B Rule:** *"A title, abstract or release note may not use a stronger word than the weakest state of any load-bearing step. An unresolved premise must appear in the stated result as a condition."*

| Target File & Line | Current Text (Problematic) | Exact Atomic Replacement |
|---|---|---|
| `manuscript/main.tex:12` (Abstract) | `explicitly isolating only the two remaining open literal \texttt{tree3\_rw\_bar} serialization interfaces in \texttt{R2} and \texttt{E11-05} (whose underlying mathematical proofs and Lean~4 semantics are verified)` | `explicitly isolating the open \texttt{R2} (\texttt{C1--C4}) and \texttt{E11-05} interfaces—including both their remaining literal \texttt{tree3\_rw\_bar} serializations and the unresolved analytic/geometric and physical-compatibility premises tracked in the repository status ledger (nonordinary spectral invariance, 15 four-cycle and 12 five-cycle accumulating-cycle cases of the 37-cycle obstruction, and the reranked Gram-beta/physical-placement supply). Under Edition 2 Protocol B/C state discipline, the weakest load-bearing review state is currently \emph{Argued} (pending automated cross-family review and Lean discharge of \texttt{A2ControlledDescentContract} and \texttt{CombStartupAndPaddingContract}).` |
| `manuscript/sections/sec_f1_f4_assembly_and_tree3.md:54-58` (& `.tex`) | `*(i) Qualitative \sigma_6 in \mathsf{ATR}_0 (\Gamma_0): \mathsf{ATR}_0 \vdash \sigma_6.*` (stated unconditionally) | Expose the exact analytic/geometric hypotheses as explicit conditions: `*(i) Conditional qualitative calibration in \mathsf{ATR}_0 (\Gamma_0): conditional on supplying the remaining open analytic/geometric steps of Sections 5 and 7 (nonordinary spectral invariance and elimination/recurrence of the 15 four-cycle and 12 five-cycle transition cases tracked in RESEARCH_STATUS.md), the \mathsf{ACA}_0-compatible backbone plus arithmetical transfinite recursion along \omega yields \mathsf{ATR}_0 \vdash \sigma_6 without \Pi^1_2\text{-BI}.*` |
| `manuscript/sections/sec_f1_f4_assembly_and_tree3.md:64-65` (& `.tex`) | `1. R2 (C1--C4): ... is proved mathematically in Section 5, while its literal tree3_rw_bar serialization remains open.` / `2. E11-05: ... is proved mathematically in Section 7, while its literal tree3_rw_bar serialization remains open.` | Replace with exact alignment to `RESEARCH_STATUS.md` (`codex/transfer-20261206`) (`65121f26`), `closure/r2_b6_cap_rows/PHASE16_SUMMARY.md` & `PHASE17_SUMMARY.md` (`col 84` totality-only on `geometry-join`, `col 187` conditional extensional-only, 5 outer + 5/7 under-chart guards), and `closure/e11_spindle_cut/PHASE10_SUMMARY.md` (`MISS-1..MISS-5`, R2 vs FineBox counterexamples `(h=5, w=7)` and `(h=6, w=21)`), separating Section 5/7 paper-level arguments from verified Lean 4 theorems and open analytic/geometric & target-calculus obligations. |
| `manuscript/sections/sec_e1_e11_geometry_and_spindle.md:46-60,96` (& `.tex`) | Lemma 7.6(i) & Lemma 7.7(ii) present 37-cycle isolation & 4-/5-cycle elimination unconditionally; item 6 says `proved mathematically in Section 7 and verified semantically in Lean 4` | Annotate clearly which sub-results are Lean-verified (10 triangle cases excluded under D4 path hypothesis via `Tree3E8SelectedCircleSmoothing.lean`; `E11Placement.triangle_from_labelled_arcs` conditional on `hZ, hE, hN, arcs, exclusion`) vs. which remain open in the formalization (15 four-cycles and 12 five-cycles as accumulating cycles, physical recurrence, and literal `tree3_rw_bar` serialization). |

---

## 2. Atomic Blueprint for `PB-M2-B03` (`B1-03 → B2-03` Formula-Language Seam Alignment)

**Root Cause:**
- `B1-03` (`tree3-r1-closed-raw-g-to-a1-head.json`, SHA-256 `71308ec2...`, `1,024,870` chars) proves `G_raw → exists_u_I_form` where `exists_u_I_form` is the **`=`-language** (`lowerLt 41`) **`22,991`-char** sentence (SHA-256 `628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa`).
- `price_b1_b3_derivations.py:1390` executes `prove_b2_03_contraposition(G_raw, a1_ded_ast)` on `a1_ded_ast` = `exists_u_I_form` (`628023bb...`), whose negation `("!", a1_ded_ast)` is **`22,992` chars** in the `=`-language.
- **Mismatch:** `price_b1_b3_derivations.py:1261-1266`, `track_03_b1_b3/derivation_package.json`, `assemble_f1_f4_tree3.py:471`, and `sec_b1_b6_law_and_spectral.md:28` instead recorded `negated_a1_exists_u_I_u` as `("!" + a1_text)` = `77f93c82...` (`12,935` chars in the **`<`-language**), while `tree3_direct_witness_order_translation.py` (`41,610,886` chars) is only credited at the F1 exit!

**Exact Atomic Patch (4 Files):**
1. **`neon_tracks/track_03_b1_b3/price_b1_b3_derivations.py:1260-1266`**:
   - Compute `neg_a1_eq_ast = ("!", a1_ded_ast)` (using `encode(neg_a1_eq_ast)`, `22,992` chars, exact `=`-language negation of `628023bb...`) as the `B2-03` antecedent `negated_a1_exists_u_I_u_eq`, matching `prove_b2_03_contraposition(G_raw, a1_ded_ast)` and `B1-03` (`71308ec2...`) bit-for-bit!
   - Retain `a1_sig` (`6f73d38e...`, `12,934` chars, `<`-language) explicitly as the final `F1` translated target bridged from `628023bb...` (`22,991` chars, `=`-language) by `tree3_direct_witness_order_translation.py` (`41,610,886` chars) and formally proved equivalent in Lean by `ProtocolC.TargetCalculus.holds_exists_u_I_iff` / `holds_lowerLt_iff`.
2. **`neon_tracks/track_03_b1_b3/derivation_package.json`**:
   - Re-run `price_b1_b3_derivations.py` so `B2-03`'s antecedent carries the `22,992`-char `=`-language negation SHA-256 of `628023bb...`.
3. **`neon_tracks/track_10_e11_f/assemble_f1_f4_tree3.py:471,579`**:
   - Update the pinned external boundary SHA-256 from `77f93c82...` (`12,935`-char `<`-language) to `sha256(encode(("!", a1_ded_ast)))` (`22,992`-char `=`-language), verifying `negated_a1_exists_u_I_u` matches `B1-03`'s consequent `628023bb...` with zero language gap, and explicitly check `tree3_direct_witness_order_translation.py` mapping `628023bb... → 6f73d38e...`.
4. **`manuscript/sections/sec_b1_b6_law_and_spectral.md:28` (& `.tex`)**:
   - Update `12,935 symbols, SHA-256 77f93c82...` to `22,992 symbols in equality language (negation of 628023bb...), bridged to the 12,934-symbol <-language pin 6f73d38e... at F1 via tree3_direct_witness_order_translation.py`.

---

## 3. Atomic Blueprint for `PB-M2-M02`, `PB-M2-m01`, `PB-M2-m02`, `PB-M2-m03`

1. **`PB-M2-M02` (`manuscript/GATE_RESULT.md` Refresh & Path Sanitization):**
   - Re-run Gate 1 (`verify_objective2.py`, `test_objective2_acceptance`, `verify_end_to_end_tree3.py`, `test_hadwiger_acceptance`) on the post-R1 / post-remediation rebuilt manuscript tree.
   - Update `GATE_RESULT.md`:
     - Replace `explicit OPEN target-calculus serialization interfaces R1, R2, E11-05` with `R1 CLOSED (open_proof_assumptions = 0, PR rank 87, < 2^980 RW); R2 and E11-05 OPEN`.
     - Replace stale `raw_assembled_ordered = 641,232,128...` (`119` bits) with `17,698,212,646,948,028,869,654,652,287,227,315,133,056,219,776` (`154` bits `< 2^154`).
     - Refresh all file sizes & SHA-256 digests (`main.tex`, `main.pdf`, `manuscript.md`, `sec_b1_b6`, `sec_f1_f4`, etc.) so `GATE_RESULT.md` and `RELEASE_MANIFEST.json` agree **100%**.
     - **Strip all 10 hardcoded local workstation paths** (lines 7, 17, 19, 68–70) using repo-relative command invocations (`python -u -B neon_tracks/verify_objective2.py`, `lean --version`, etc.).
2. **`PB-M2-m01` (`manuscript/RELEASE_MANIFEST.json` UTF-8 No BOM):**
   - Regenerate `RELEASE_MANIFEST.json` using UTF-8 **without BOM** (`[System.Text.UTF8Encoding]::new($false)` in PowerShell or Python `encoding="utf-8"`), verified by `assert not raw.startswith(b"\xef\xbb\xbf")` and strict `json.loads(raw.decode("utf-8"))`.
3. **`PB-M2-m02` (Symbol-Length Metric Glossary in `sec_a1_a4` / `sec_f1_f4`):**
   - Insert a concise 6-row Symbol-Length Metric Glossary box in Section 1.3 (and cross-reference in Section 8.2) explicitly distinguishing:
     - `ordCap(S, C, W) = S * 2048 * (C + 6)^3 * (W + 16)` (unshared ordered sequents),
     - `Receipt.one_sided(S, C, W)` (`2*N*L + L`, exact match to `tree3_raw_prefix_guarded_cut_price.py` and `ReceiptComposition.oneSidedBound`),
     - `L_RW^A3` Eq. (1.2) (`8*N*S + 2*S`, conservative ~4× upper bound; `oneSidedBound ≤ L_RW_A3_param` proved in Lean),
     - `TargetCalculus.rwLen` (exact unshared `tree3_rw_bar` ASCII stream length),
     - `flatCodecBound = 4*L + n + (n - 1) * bitlength(n)` (indexed postorder line codec),
     - Partial closure receipts (e.g. `950005c7` / `d122008b` `< 2^736` partial subtotal excluding the `< 2^356` archived physical-model indexed ceiling and external `five_actual` optimizer) vs. closed 0-assumption receipts (`R1` `< 2^980`, `P10-2b` `< 2^964`, `Q2` `< 2^602`).
4. **`PB-M2-m03` (`sec_b1_b6_law_and_spectral.{md,tex}` Table 4.1 Parity):**
   - Synchronize the `B1-03` RW column in `sec_b1_b6_law_and_spectral.tex` to match `.md` line 79: `$\le 981$ ($< 2^{980}$ ledger)` (and `$\le 983$ ($< 2^{982}$ ledger)` for Flat).

---

## 4. Atomic Blueprint for `PB-M1` Literature & Convention Findings (`F-LIT-01..04`, `F-BOUNDARY-01`, `F-CONV-01(a)–(f)`)

| ID | Target File & Line | Exact Required Atomic Edit |
|---|---|---|
| **`F-LIT-01`** | `sec_r2_a2_size_control_and_startup.md:139,147` (& `.tex`, `main.tex` bib) | Remove `FOM #272` and `Theorem 8.4` from the *Long Finite Sequences* citation (`Theorem 8.4` is from Friedman's unpublished June 2000 lecture notes *Enormous Integers in Real Life*, Sec. 8). Cite peer-reviewed **H. M. Friedman, *"Long Finite Sequences"*, J. Combin. Theory Ser. A 95(1):102–144 (2001)** (confirm exact JCT-A theorem number against final PDF; note `PA-02` needs only the strictly weaker corollary $B^5(1) < n(4)$). Add explicit citation of **J. B. Kruskal (1960), *Trans. AMS* 95(2):210–225** in Section 3.5. |
| **`F-LIT-02`** | `sec_a1_a4_foundations_and_calculi.md:52` (& `.tex`, `main.tex:68-71`) | Update `[Aehlig--Beckmann 2007]` preprint citation to final peer-reviewed edition: **K. Aehlig and A. Beckmann, *"On the computational complexity of cut-reduction"*, *Annals of Pure and Applied Logic* 161(6):711–736 (2010)**. |
| **`F-LIT-03`** | `sec_b1_b6_law_and_spectral.md:7` (& `.tex`, `main.tex:78-80`) | Remove the garbled `[de Grey--Exoo--Isbell 2018]` citation from the non-5-colourability clause! Replace with accurate background references (only where discussing $\chi(\mathbb{R}^2) \ge 5$, NOT $\chi \ge 6$): (1) A. D. N. J. de Grey, *Geombinatorics* 28 (2018), pp. 18–31; (2) G. Exoo & D. Ismailescu, *Discrete Comput. Geom.* 64 (2020), pp. 216–226. |
| **`F-LIT-04`** | `sec_a1_a4_foundations_and_calculi.md:38,56` & `sec_r2_a2_size_control_and_startup.md:3,139,147,156` (& `.tex`, `main.tex:29-51`) | Explicitly label Friedman FOM #271–#273 (March 2006) as **unreviewed electronic mailing-list historical notes** (NOT peer-reviewed published axioms); clarify that Theorem 3.11 is **project-proved** (repairing FOM #272 Lemmas 1/3/4) and that `M_I` least-witness extraction relies on the project's own A2 extractor rather than FOM #273 as an authority. |
| **`F-BOUNDARY-01`** | `PROJECT.md` & `REVIEW_LEDGER.md` (promoted from `PROTOCOL_B_C_GOVERNANCE_DRAFT.md`) | Explicitly register all **3 external boundary pins** (`negated_a1_exists_u_I_u`, `b6_original_baseline_scores`, and `selected.ava` — 8 edges in `assemble_f1_f4_tree3.py`), documenting how `negated_a1_exists_u_I_u` is discharged by classical DNE and how `b6_original_baseline_scores` & `selected.ava` connect to the open `R2`/`E11-05` boundaries. |
| **`F-CONV-01(a)`** | `sec_f1_f4_assembly_and_tree3.md:39` (`Table 8.1`) vs `sec_e1_e11_geometry_and_spindle.md:38,40` | Reconcile `E1--E4 (Track 08)` RW/Flat bitlength cap (`\le 208` / `\le 210` in Table 8.1 vs. `\le 210` / `\le 212` in Theorem 7.5; confirm exact value in `audit_r3_paper_bounds_df.py` and synchronize both tables to the exact audited bound). |
| **`F-CONV-01(b)`** | `sec_r1_a2_local_correctness.md:219` (& `.tex`) | In Theorem 2.2(2), add the explicit closure invariant `h2_end(t) \subseteq \mathrm{Closure}(T) \subseteq \mathcal{B}` (since `h2_ar_bound(t) = 0` eliminates all $H_2$ cuts) so the constructive totality claim is unconditional on `check_domain` derivations of $\exists u\,I(u)$. |
| **`F-CONV-01(c)`** | `sec_r2_a2_size_control_and_startup.md:180` vs `sec_f1_f4_assembly_and_tree3.md:54-58` | Standardize the small Veblen ordinal notation to $\vartheta(\Omega^\omega)$ (or $\theta(\Omega^\omega)$) across both Section 3 and Section 8 (replacing $\theta_{\Omega_\omega}(0)$ in `sec_r2:180`). |
| **`F-CONV-01(d)`** | `PROJECT.md` (`hDom` / `check_domain` contract) | Explicitly pin `freshY` ($y \notin \mathrm{free}(B)$) and `g \notin \{x, y\}` in `PROJECT.md`'s formal `check_domain` definition, noting the baseline `61ccd98` vs. updated `tree3_rw_bar.py` replay divergence documented in Remark 2.1. |
| **`F-CONV-01(e)`** | `closure/protocol_c_lean/PROTOCOL_C_ASSUMPTIONS.md:34` (`LIT-02`) | Update Buchholz (1991) *Arch. Math. Logic* Vol. 30 `Issue 5` → **`Issue 5–6`** (pp. 277–296, DOI `10.1007/bf01621472`). |
| **`F-CONV-01(f)`** | `PROJECT.md` Section 2 & `REVIEW_LEDGER.md` Sections 2–3 (`F-DEP-01`, `F-DEP-02`) | Explicitly separate the **pure-`Init` Lean `v4.30.0-rc2` core** (`PC-2`–`PC-5`) from the **Mathlib-backed Lean `v4.30.0-rc2` modules** (`PC-1` `A1Decoder.lean` and the 19 external `Tree3A2*`/`Tree3D1*`/`Tree3E1..E11*` Lean anchors), and expand `REVIEW_LEDGER.md` Sections 2–3 to cover Sections 4–7 sources (`Moser–Moser 1961`, `Besicovitch 1945/1946`, `Sperner 1928`, `Simpson 2009`), `STD-01..26`, and the >45 external Python checkers/receipts. |

---

## 5. Atomic Execution Checklist (Post-R2/E11 Closure or Before Pre-Release)

1. Apply Sections 1–4 edits atomically to `manuscript/sections/*.{md,tex}`, `manuscript/main.tex`, `neon_tracks/track_03_b1_b3/price_b1_b3_derivations.py`, `neon_tracks/track_10_e11_f/assemble_f1_f4_tree3.py`, and repo-root `PROJECT.md` / `REVIEW_LEDGER.md` / `PROTOCOL_C_ASSUMPTIONS.md`.
2. Rebuild `manuscript/manuscript.md` and `manuscript/main.pdf` (3-pass `pdflatex`, `0` `??`, `0` undefined refs).
3. Re-run Gate 1 (`verify_objective2.py`, `test_objective2_acceptance`, `verify_end_to_end_tree3.py`, `test_hadwiger_acceptance`), write clean path-free `manuscript/GATE_RESULT.md`, and regenerate UTF-8 (no-BOM) `manuscript/RELEASE_MANIFEST.json`.
4. Run CI verification gates:
   ```powershell
   $env:PYTHONDONTWRITEBYTECODE = "1"
   python -B protocol_b_release/audit_r1_closed_pr_rank_clean.py
   python -B protocol_b_release/verify_all_closure_hygiene.py --closure-dir closure
   ```
5. Verify `PB-M2-B02` (`A1Decoder.lean` synced + `AssemblyBridge.lean` compiled) and `PB-M2-M01` (`VerifiedReplay.lean` metric clarification & `export_lean_cert.py` R1 cap update) pass clean Lean `v4.30.0-rc2` builds.
