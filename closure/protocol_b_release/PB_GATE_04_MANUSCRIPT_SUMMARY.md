# PB-GATE-04 Summary: Clean, Errata-Remediated `manuscript/` Staging & Rebuild

**Status:** COMPLETE (`PASS`)  
**Staged Output Directory:** `manuscript_sanitized/` (outside frozen publication clone; exact `23/23` file parity with baseline `manuscript/`)  
**Read-Only Source Integrity:** `git status --short` on publication clone = empty (`0` modifications)

---

## 1. Remediated Findings Applied Across `.tex`, `.md`, `manuscript.md`, and `main.pdf`

| Finding ID | Scope & Exact Remediation | Verified Outcome |
|---|---|---|
| **`F-LIT-01`** | Added `\bibitem{kruskal1960}`, `\bibitem{friedman2001}` (*JCT-A* **95**(1):102–144, DOI `10.1006/jcta.2000.3154`), and `\bibitem{friedman2000notes}` (unpublished June 2000 / Nov 2001 lecture notes, historical context only). Updated Section 3.5 (`sec_r2_a2_size_control_and_startup.{tex,md}`) to use Friedman (2001)'s peer-reviewed three-letter bound $n(3) > A_{7198}(158386)$ for all PR ranks $d \le 7197$ (covering ranks $28, 20, 285$; machine-checked in `Tree3ThreeLetterStartup.lean` & `ProtocolC/ThreeLetterCombBridge.lean`) and cite `ProtocolC/CombStartup.lean`. | `0` stale `"Theorem 8.4 of Long Finite Sequences"` claims |
| **`F-LIT-02`** | Replaced `\bibitem{ab2007}` (wrong title & preprint venue) with `\bibitem{ab2010}` (Aehlig–Beckmann, *On the Computational Complexity of Cut-Reduction*, *APAL* **161**(6):711–736, 2010, DOI `10.1016/j.apal.2009.08.002`), updated `sec_a1_a4.{tex,md}`, and added exact issue numbers & DOIs for `buchholz1991` (Issue 5–6), `rw1993` (Issue 1), `gallier1991` (Issue 3), and `ar2012` (*APAL* 2009 + *LNCS* 7318, 2012). | `0` `ab2007` or `Aehlig--Beckmann 2007` references |
| **`F-LIT-03`** | Replaced garbled `\bibitem{dgr2018}` / `[de Grey--Exoo--Isbell 2018]` in `main.tex` and `sec_b1_b6.{tex,md}` with separate `\bibitem{degrey2018}` (*Geombinatorics* **28**(1):18–31) and `\bibitem{exooismailescu2020}` (*DCG* **64**(1):216–226, DOI `10.1007/s00454-019-00058-1`), accurately framing them as prior $\chi(\mathbb{R}^2) \ge 5$ bounds. | `0` `dgr2018` or `Isbell` references |
| **`F-LIT-04`** | Labeled FOM #271, #272, #273, #273 Reply as unreviewed historical notes (not peer-reviewed axioms), cross-referenced `ProtocolC/M1FactoredHalt.lean` in Section 1.1, and added + cited `\bibitem{mosermoser1961}`, `\bibitem{sperner1928}`, `\bibitem{besicovitch1945}`, and `\bibitem{simpson2009}` across Sections 7 and 8. | `18/18` bibitems cited (`0` missing, `0` uncited) |
| **`PB-M2-B01`** | Aligned `main.tex` Abstract, Section 7.5(6) (`sec_e1_e11.{tex,md}`), Theorem 8.5 (now explicitly **conditional** $\mathsf{ATR}_0 \vdash \sigma_6$), and Section 8.5 (`sec_f1_f4.{tex,md}`) with Edition 2 Protocol B/C discipline: weakest review state `Argued`, explicit open `R2` (`C1--C4`, incl. `F-SHADOW-01` `Tree3GramPhase16P2.{full_failure, discharged_failure}` & external pins `b6_original_baseline_scores`, `selected.ava`), explicit open `E11-05` (citing `E8BareSquareObstruction.no_path`, conditional `E11Placement.triangle_from_labelled_arcs`, Phase 12 `OBS-1` independence), explicit open `F-COST-01`/`F-COST-02` `NatDed -> RWProof` length compilation, and closed `R1` + `FrontendAllMachinePriced.lean` (`checkDomain` & literal `rwLen <= 54,994,866,822,475 < 2^46`). | Full Edition 2 Protocol B/C alignment |
| **`PB-M2-B03` & `PB-M2-m03`** | Aligned Lemma 4.2 (`sec_b1_b6.{tex,md}`) to specify the `22,992`-symbol `=`-language negation of `628023bb...` (bridged at `F1` to the `12,934`-symbol `<`-language pin `6f73d38e...` via `tree3_direct_witness_order_translation.py` & `ProtocolC/DirectWitnessOrderTranslation.lean`), and synchronized Table 4.1 `.tex` `B1-03` row with `.md` (`Closed R1`, `< 2^980` / `< 2^982` ledger). | `.tex` / `.md` parity verified |
| **`F-CONV-01(a)/(b)/(c)`** | `(a)` Fixed Table 8.1 `E1--E4 (Track 08)` from `<= 208 / <= 210` to `<= 210 / <= 212` matching Theorem 7.5(iv) in both `.tex` and `.md`. `(b)` Added explicit `h2_ar_bound(t) = 0` $\implies$ `h2_end(t) \subseteq Closure(T) \subseteq \mathcal{B}` invariant in Theorem 2.2(2) (`sec_r1_a2_local_correctness.{tex,md}`). `(c)` Standardized $\theta_{\Omega_\omega}(0) \to \theta(\Omega^\omega)$ in `sec_r2_a2_size_control_and_startup.{tex,md}`. | `0` residual convention mismatches |
| **Hygiene & Packaging** | Normalized all internal `unit-distance-cutoff/` path prefixes in `sec_e1_e11.{tex,md}`; rebuilt `manuscript.md` (`252,188` B, `969` lines); ran 3-pass `pdflatex` to rebuild `main.pdf` (`66` pages, `1,151,034` B, `0` fatal errors, `0` undefined citations/refs, `0` `??` in `pdftotext`); sanitized `GATE_RESULT.md` (`0` workstation paths, `0` agent UUIDs, `R1 = CLOSED` + accurate open boundaries + updated digests); regenerated `RELEASE_MANIFEST.json` as strict UTF-8 **without BOM** (`21/21` exact `bytes` & `sha256`). | `Gate A1 = 0`, `Gate A2 = 0`, `BOM = 0`, `__pycache__ = 0` |

---

## 2. Rebuilt Key Artifact Digests (`manuscript_sanitized/`)

| File | Bytes | SHA-256 |
|---|---:|---|
| `main.tex` | `8,279` | `9585a377396baa722457ad99dfb153be73200905fe8814ac922217e5826f9ced` |
| `main.pdf` (`66` pp, `0` `??`) | `1,151,034` | `ccca913c1ac6051d97051b694a5cdc8911c2cc19348ca88ede7ea2222eb867e5` |
| `manuscript.md` (`969` lines) | `252,188` | `9da7ea65d13016c0e17e3ecb7ad45ba141145163fe2de7ea8b320bb34eaf475f` |
| `GATE_RESULT.md` | `12,165` | `43df4e3bd5bd432052b31a2946a4d62f1ff544e49697ca463161c47d84a65b09` |
| `RELEASE_MANIFEST.json` (UTF-8 no BOM) | `4,754` | `b296cf5e40a327e5d51ef2c2f5dabb182669adc0e7b1a1e44f5df06a08d47d92` |

---

## 3. Verification Checklist

- **Exact file-set parity:** `23/23` files match baseline `manuscript/` (all temporary `.aux/.log/.out/.toc` removed).
- **LaTeX 3-pass compile (`pdflatex -interaction=nonstopmode -halt-on-error main.tex`):** Pass 1 `rc=0`, Pass 2 `rc=0`, Pass 3 `rc=0`; `66` pages; `0` undefined citations; `0` undefined references; `0` rerun warnings; `pdftotext` `??` count = `0`.
- **BibTeX / Cross-Ref Structural Audit:** `18/18` `\bibitem` entries cited (`0` missing, `0` uncited); `68` `\ref`/`\eqref` across `110` `\label`s (`0` missing).
- **Manifest Integrity:** `RELEASE_MANIFEST.json` parses cleanly via `json.loads(raw.decode("utf-8"))` (no BOM), with `21/21` exact `bytes` and `sha256` matches.
- **Public-Release Leak Audit:** `Gate A1 = 0` workstation/user/UUID leaks; `Gate A2 = 0` internal staging/mirror/relay refs; `0` UTF-8 BOMs across all text/JSON files; `0` `__pycache__`/`.pyc`.
