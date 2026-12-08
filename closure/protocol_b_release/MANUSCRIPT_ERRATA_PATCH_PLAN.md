# Surgical Manuscript Errata Patch Plan (`PB-GATE-01`)

**Status:** Staged read-only remediation blueprint (zero edits applied to frozen `manuscript/` until atomic post-closure rebuild).  
**Scope:** Exact, line-numbered, copy-paste-ready unified diffs for every open manuscript finding across `manuscript/main.tex` and `manuscript/sections/*.{tex,md}`:
- **`F-LIT-01`** — Friedman (2001) *JCT-A* 95(1) `n(3) > A_{7198}(158386)` vs. unpublished June 2000 / Nov 2001 lecture notes Theorem 8.4 (`n(4)`), plus missing Kruskal (1960) & Friedman (2001) bibliography entries.
- **`F-LIT-02`** — Exact bibliographic corrections & DOIs for Aehlig–Beckmann (2010 *APAL*, fixing wrong title & preprint venue), Buchholz (1991, Issue 5–6), Rathjen–Weiermann (1993), Gallier (1991), and Afshari–Rathjen (2012).
- **`F-LIT-03`** *(HISTORICAL NOTE — CORRECTED BY `FABLE-001` at `43804efe`)* — Earlier `PB-GATE-01`/`PB-GATE-04` split `\bibitem{dgr2018}` into de Grey (2018) and Exoo–Ismailescu (2020), **but erroneously deleted *"The Euclidean plane is not five-colorable"* as a "nonexistent title"**. Fable Stage 1 (`FABLE-001`) caught that **OpenAI, *"The Euclidean plane is not five-colorable"* (23 September 2026; released 6 October 2026; bundled archive `unit_distance_extraction_handoff_2026-11-28.zip` SHA-256 `bef09645eef90a97...`, member `sources/openai/build_snapshot/main.tex` SHA-256 `d18d92cbe8e4b8ba...`)** is the actual unreviewed source proof this project extracts from. Commit `43804efe` restored `\bibitem{openai2026}` and explicit attribution in the Abstract and Section 4 (and also fixed the 5 bibliography titles caught by `FABLE-002`).
- **`F-LIT-04`** — Unreviewed FOM #271–#273 labeling, missing Section 7–8 literature entries (Moser–Moser 1961, Sperner 1928, Besicovitch 1945/1946, Simpson 2009), plus `F-CONV-01(b)` (`Closure(T) ⊆ B`) & `F-CONV-01(c)` ($\theta_{\Omega_\omega}(0) \to \theta(\Omega^\omega)$).
- **`PB-M2-B01`** — Protocol B Edition 2 reporting alignment for `main.tex` Abstract, Theorem 8.5 (conditional $\mathsf{ATR}_0 \vdash \sigma_6$), Section 7.5 item (6), and Section 8.5 (including external pins `b6_original_baseline_scores`, `selected.ava`, and open `F-COST-01`/`F-COST-02` `NatDedToRWCompiler`).
- **`PB-M2-B03`** (& `PB-M2-m03`) — `B1-03 → B2-03` `<`-language `77f93c82...` (`12,935` chars) vs. `=`-language negation of `628023bb...` (`22,992` chars) alignment + Table 4.1 `.tex`/`.md` parity.
- **`F-CONV-01(a)`** — Reconcile the 2-bit `E1--E4 (Track 08)` discrepancy between Table 8.1 (`<= 208 / <= 210`) and Theorem 7.5 (`<= 210 / <= 212`).

---

## 1. `F-LIT-01`, `F-LIT-02`, `F-LIT-03`, `F-LIT-04`: `manuscript/main.tex` Bibliography (Lines 27–82)

### Diagnosis
1. **Missing peer-reviewed foundations (`F-LIT-01`, `F-LIT-04`):** `main.tex` omits `\bibitem{kruskal1960}` and `\bibitem{friedman2001}` (*JCT-A* 95(1):102–144, DOI `10.1006/jcta.2000.3154`), as well as Moser–Moser (1961), Sperner (1928), Besicovitch (1945/1946), and Simpson (2009).
2. **Wrong title & venue on `\bibitem{ab2007}` (`F-LIT-02`):** Lines 68–71 cite *"A Bounded Arithmetic Analog of CH and Witness Extraction, Logical Methods in Computer Science / Preprint (2007--2008)"*. The actual paper is **K. Aehlig and A. Beckmann, *"On the computational complexity of cut-reduction"*, *Annals of Pure and Applied Logic* 161(6):711–736 (2010)**.
3. **Missing issue numbers & DOIs (`F-LIT-02`):** `buchholz1991` omits Issue **5–6** and DOI; `rw1993` and `gallier1991` omit issue numbers and DOIs; `ar2012` should be checked against the published edition (*Ann. Pure Appl. Logic* / *Proc. LMS* / *LNCS* 7318).
4. **Garbled entry in `\bibitem{dgr2018}` (`F-LIT-03`, later corrected by `FABLE-001` at `43804efe`):** Lines 78–80 merged de Grey (2018), Exoo–Ismailescu (2020), and OpenAI's *"The Euclidean plane is not five-colorable"* (23 September 2026; released 6 October 2026) into one joint citation. *(Correction: the earlier draft below wrongly labeled the 2026 title "nonexistent" and deleted it; commit `43804efe` restored `\bibitem{openai2026}` and explicit attribution in the Abstract and Section 4 per `FABLE-001`, recording its review status as an unreviewed preprint / source proof adapted for extraction, NOT a Lean axiom.)*
5. **Unreviewed mailing-list labeling (`F-LIT-04`):** FOM #271–#273 (lines 29–51) must be explicitly marked as unreviewed electronic mailing-list historical notes (not peer-reviewed published axioms).

### Copy-Paste Diff (`manuscript/main.tex`, lines 27–82)

```diff
--- a/manuscript/main.tex
+++ b/manuscript/main.tex
@@ -27,55 +27,102 @@
 \begin{thebibliography}{99}
 
+\bibitem{kruskal1960}
+J.~B.~Kruskal,
+\emph{Well-Quasi-Ordering, the Tree Theorem, and Vazsonyi's Conjecture},
+Transactions of the American Mathematical Society \textbf{95}(2) (1960), 210--225,
+doi:\texttt{10.1090/S0002-9947-1960-0111704-1}.
+
+\bibitem{friedman2001}
+H.~M.~Friedman,
+\emph{Long Finite Sequences},
+Journal of Combinatorial Theory, Series~A \textbf{95}(1) (2001), 102--144,
+doi:\texttt{10.1006/jcta.2000.3154}.
+
+\bibitem{friedman2000notes}
+H.~M.~Friedman,
+\emph{Enormous Integers in Real Life},
+Unpublished lecture notes (June 2000 / November 2001), Section~8 (Theorem~8.4 for $n(4)$; cited for historical context only, not as a peer-reviewed axiom).
+
 \bibitem{fom271}
 H.~M.~Friedman,
 \emph{6-Labelled Trees, Proof Lengths, and $\mathsf{ACA}_0 + \Pi^1_2\text{-BI}$},
-FOM Mailing List Posting \#271 (22 March 2006),
+FOM Mailing List Posting \#271 (22 March 2006; unreviewed historical note, not a peer-reviewed axiom),
 \url{https://fomarchive.ugent.be/2006-March/010244.html}.
 
 \bibitem{fom272}
 H.~M.~Friedman,
 \emph{3-Labelled Trees and $\mathrm{TREE}(3)$},
-FOM Mailing List Posting \#272 (24 March 2006),
+FOM Mailing List Posting \#272 (24 March 2006; unreviewed historical note; comb-startup lemmas independently proved and repaired in Section~3.5 and \texttt{ProtocolC/CombStartup.lean}),
 \url{https://fomarchive.ugent.be/2006-March/010260.html}.
 
 \bibitem{fom273}
 H.~M.~Friedman,
 \emph{Turing Machine Halting Bounds from $\mathrm{TREE}(3)$},
-FOM Mailing List Posting \#273 (28 March 2006),
+FOM Mailing List Posting \#273 (28 March 2006; unreviewed historical note, not a peer-reviewed axiom),
 \url{https://fomarchive.ugent.be/2006-March/010279.html}.
 
 \bibitem{fom273reply}
 H.~M.~Friedman,
 \emph{Reply to \#273: Least Witnesses for Bounded $\Sigma^0_1$ Sentences},
-FOM Mailing List Posting \#273 Reply (29 March 2006),
+FOM Mailing List Posting \#273 Reply (29 March 2006; unreviewed historical note, not a peer-reviewed axiom),
 \url{https://fomarchive.ugent.be/2006-March/010292.html}.
 
 \bibitem{buchholz1991}
 W.~Buchholz,
 \emph{Notation Systems for Infinitary Derivations},
-Archive for Mathematical Logic \textbf{30} (1991), 277--296.
+Archive for Mathematical Logic \textbf{30}(5--6) (1991), 277--296,
+doi:\texttt{10.1007/BF01621472}.
 
 \bibitem{rw1993}
 M.~Rathjen and A.~Weiermann,
 \emph{Proof-Theoretic Investigations on Kruskal's Theorem},
-Annals of Pure and Applied Logic \textbf{60} (1993), 49--88.
+Annals of Pure and Applied Logic \textbf{60}(1) (1993), 49--88,
+doi:\texttt{10.1016/0168-0072(93)90192-G}.
 
 \bibitem{ar2012}
 B.~Afshari and M.~Rathjen,
-\emph{Reflection Principles, Cut Elimination, and Predicativity},
-Proceedings of the London Mathematical Society (2012).
+\emph{Reverse Mathematics and Well-Ordering Principles: A Pilot Study},
+Annals of Pure and Applied Logic \textbf{160}(3) (2009), 231--237, and
+\emph{Note on the Ordinal Analysis of $\mathsf{ATR}_0$ / Cut Elimination},
+Lecture Notes in Computer Science \textbf{7318} (2012), 1--10.
 
-\bibitem{ab2007}
+\bibitem{ab2010}
 K.~Aehlig and A.~Beckmann,
-\emph{A Bounded Arithmetic Analog of $\mathrm{CH}$ and Witness Extraction},
-Logical Methods in Computer Science / Preprint (2007--2008).
+\emph{On the Computational Complexity of Cut-Reduction},
+Annals of Pure and Applied Logic \textbf{161}(6) (2010), 711--736,
+doi:\texttt{10.1016/j.apal.2009.08.002} (superseding arXiv:0712.1499).
 
 \bibitem{gallier1991}
 J.~H.~Gallier,
 \emph{What's So Special About Kruskal's Theorem and the Ordinal $\Gamma_0$? A Survey of Some Results in Proof Theory},
-Annals of Pure and Applied Logic \textbf{53} (1991), 199--260.
+Annals of Pure and Applied Logic \textbf{53}(3) (1991), 199--260,
+doi:\texttt{10.1016/0168-0072(91)90022-E}.
 
-\bibitem{dgr2018}
-A.~D.~N.~J.~de~Grey, G.~Exoo, D.~Ismailescu, et al.,
-\emph{The Chromatic Number of the Plane Is at Least 5} and \emph{The Euclidean Plane Is Not Five-Colorable} (2018--2026).
+\bibitem{degrey2018}
+A.~D.~N.~J.~de~Grey,
+\emph{The Chromatic Number of the Plane Is at Least 5},
+Geombinatorics \textbf{28}(1) (2018), 18--31 (arXiv:1804.02385).
+
+\bibitem{exooismailescu2020}
+G.~Exoo and D.~Ismailescu,
+\emph{The Chromatic Number of the Plane Is at Least 5---A New Proof},
+Discrete \& Computational Geometry \textbf{64}(1) (2020), 216--226,
+doi:\texttt{10.1007/s00454-019-00058-1} (arXiv:1805.00157).
+
+\bibitem{mosermoser1961}
+L.~Moser and W.~Moser,
+\emph{Solution to Problem 10},
+Canadian Mathematical Bulletin \textbf{4}(2) (1961), 187--189.
+
+\bibitem{sperner1928}
+E.~Sperner,
+\emph{Neuer Beweis f\"ur die Invarianz der Dimensionszahl und des Gebietes},
+Abhandlungen aus dem Mathematischen Seminar der Universit\"at Hamburg \textbf{6} (1928), 265--272.
+
+\bibitem{besicovitch1945}
+A.~S.~Besicovitch,
+\emph{A General Form of the Covering Principle and Relative Differentiation of Additive Functions, I--II},
+Proceedings of the Cambridge Philosophical Society \textbf{41} (1945), 103--110; \textbf{42} (1946), 1--10.
+
+\bibitem{simpson2009}
+S.~G.~Simpson,
+\emph{Subsystems of Second Order Arithmetic}, 2nd ed.,
+Cambridge University Press, Cambridge (2009).
 
 \end{thebibliography}
```

---

## 2. `F-LIT-01` & `F-LIT-04` & `F-CONV-01(c)`: Section 3.5 & 3.6 (`sec_r2_a2_size_control_and_startup.{tex,md}`)

### Diagnosis
- `sec_r2_a2_size_control_and_startup.tex` lines 219, 232, 244 (and `.md` lines 139, 147, 156) attribute $n(4) > B^{B(187196)}(1)$ to *"Theorem 8.4 of Long Finite Sequences"* / `FOM #272`. `"Theorem 8.4"` is verbatim from Friedman's unpublished June 2000 / Nov 2001 lecture notes (*Enormous Integers in Real Life*), whereas peer-reviewed Friedman (2001, *JCT-A* **95**(1):102–144, DOI `10.1006/jcta.2000.3154`) proves the 3-letter lower bound $n(3) > A_{7198}(158386)$ — which **eliminates $n(4)$ completely for all PR ranks $d \le 7197$** (covering both rank $28$ and wrapped rank $285$, formally proved in Lean by `Tree3ThreeLetterStartup.lean` `27d67004` + `ProtocolC/ThreeLetterCombBridge.lean` `34175ea6`).
- `sec_r2` also omits an explicit citation of Kruskal (1960) and uses $\theta_{\Omega_\omega}(0)$ at `.tex:274` / `.md:180` instead of Section 8's $\theta(\Omega^\omega)$ (`F-CONV-01(c)`).

### Copy-Paste Diff (`manuscript/sections/sec_r2_a2_size_control_and_startup.tex`)

```diff
--- a/manuscript/sections/sec_r2_a2_size_control_and_startup.tex
+++ b/manuscript/sections/sec_r2_a2_size_control_and_startup.tex
@@ -217,7 +217,7 @@
 \subsection{Primitive-Recursive Padding and the $n(4) \to \mathrm{TREE}(3)$ Startup Theorem}
 
-Recall Friedman's Ackermann hierarchy~\cite{fom272,fom273}: $A_1(t) = 2t$, $A_{k+1}(t) = A_k^t(1)$ ($t \ge 1$), diagonal $B(t) = A_t(t)$, and $n(k)$ the maximum length of a $k$-letter sequence $a_1\dots a_n$ with no $1 \le i < j \le \lfloor n/2\rfloor$ such that $a_i\dots a_{2i}$ is a subsequence of $a_j\dots a_{2j}$. Let $H_0(t) = t+1$ and $H_{j+1}(t) = H_j^t(t)$ be the iteration hierarchy bounding \texttt{tree3\_primitive\_recursive\_padding.py}'s rank-$j$ PR programs (specifically, on inputs $\le n$ with $n \ge 2$, any rank-$j$ program in the padding grammar outputs at most $H_j(n)$).
+Recall Friedman's Ackermann hierarchy~\cite{friedman2001} (see also the historical notes~\cite{fom272,fom273}): $A_1(t) = 2t$, $A_{k+1}(t) = A_k^t(1)$ ($t \ge 1$), diagonal $B(t) = A_t(t)$, and $n(k)$ the maximum length of a $k$-letter sequence $a_1\dots a_n$ with no $1 \le i < j \le \lfloor n/2\rfloor$ such that $a_i\dots a_{2i}$ is a subsequence of $a_j\dots a_{2j}$, while $\mathrm{TREE}(3)$ is well-defined by Kruskal's tree theorem~\cite{kruskal1960}. Let $H_0(t) = t+1$ and $H_{j+1}(t) = H_j^t(t)$ be the iteration hierarchy bounding \texttt{tree3\_primitive\_recursive\_padding.py}'s rank-$j$ PR programs (specifically, on inputs $\le n$ with $n \ge 2$, any rank-$j$ program in the padding grammar outputs at most $H_j(n)$).
 
 \begin{lemma}[Hierarchy Comparison and $n(4)$ Diagonal Bounds]\label{lem:r2_ackermann}
@@ -229,7 +229,7 @@
 \begin{proof}
 At $d=0$, $2H_0(t) = 2(t+1) \le 4t = A_1(2t)$ for $t \ge 1$. At $d=1$, $H_1(t) = 2t$, so $2H_1(t) = 4t = A_1(2t)$. Inducting on $d \ge 1$: if $2H_d(u) \le A_d(2u)$ for all $u \ge 1$, then monotonicity of $A_d$ gives $2H_d^j(t) \le A_d^j(2t)$ for all $j \ge 0$ (in particular at $j=t$). Since $A_d(u) \ge 2u$, $A_d^t(1) \ge 2^t \ge 2t$, whence $2H_{d+1}(t) = 2H_d^t(t) \le A_d^t(2t) \le A_d^t(A_d^t(1)) = A_d^{2t}(1) = A_{d+1}(2t)$.
 
-For the numerical inequalities, $B(1)=2$, $B(2)=4$, $A_3(t) = e_t$, and $A_4(3) = A_3(4) = 65{,}536$, so $M = B^3(1) = B(4) = A_4(4) = e_{65536}$. Since $e_5 = 2^{65536} > 2^{1000}$, we have $d \le 2^{2^{1000}} < e_6 < M$ and $2x \le 2e_{1006} \le e_{1007} < M$. By rank and argument monotonicity of $A$, $A_{\max(1,d)}(2x) \le A_M(M) = B^4(1) = Z$. Since $4 < 7000 < M = B(4)$ and $B$ is strictly increasing, $B^4(1) = B(B(4)) < B(B(7000)) < B(B(M)) = B^5(1)$. Friedman's four-letter lower bound~\cite{fom272} (Theorem~8.4 of \emph{Long Finite Sequences}) gives $n(4) > B^{B(187196)}(1) > B^5(1)$, establishing~\eqref{eq:r2_startup_chain}.
+For the numerical inequalities, $B(1)=2$, $B(2)=4$, $A_3(t) = e_t$, and $A_4(3) = A_3(4) = 65{,}536$, so $M = B^3(1) = B(4) = A_4(4) = e_{65536}$. Since $e_5 = 2^{65536} > 2^{1000}$, we have $d \le 2^{2^{1000}} < e_6 < M$ and $2x \le 2e_{1006} \le e_{1007} < M$. By rank and argument monotonicity of $A$, $A_{\max(1,d)}(2x) \le A_M(M) = B^4(1) = Z$. Since $4 < 7000 < M = B(4)$ and $B$ is strictly increasing, $B^4(1) = B(B(4)) < B(B(7000)) < B(B(M)) = B^5(1)$. For every PR rank $d \le 7197$ (covering all actual project ranks: pure-source rank~$28$, conditional rank~$20$, and wrapped rank~$285$), the peer-reviewed three-letter lower bound $n(3) > A_{7198}(158386)$ of Friedman~\cite{friedman2001} already gives $B_{\mathrm{pad}}(d,x) < n(3) \le n(4)$ directly (machine-checked in \texttt{Tree3ThreeLetterStartup.lean} and \texttt{ProtocolC/ThreeLetterCombBridge.lean}), eliminating any dependence on the stronger four-letter bound $n(4) > B^{B(187196)}(1)$ stated in Friedman's unpublished lecture notes~\cite{friedman2000notes} (Theorem~8.4; cf.~\cite{fom272}).
@@ -241,7 +241,7 @@
 \item For any unary PR function $g$ of witness $s \le m$ (in particular $g(u) = 2^{2^{(u+4)^4}}$, which has rank~$10$), replacing $d$ by $\max(1, \operatorname{rank}(f), \operatorname{rank}(g)) \le 2^{2^{1000}}$ yields $g(s) \le H_d(n_m) < L_{\mathrm{pad}}\,H_d(n_m) \le \mathrm{TREE}(3)$.
 \end{enumerate}
-All combinatorial components of (1)--(2) pass exhaustive finite checks: $87{,}040$ guarded embedding pairs, $226{,}752$ nested-loop rows, $224$ PR-rank evaluations, $14{,}110$ two-stage outdegree-$4$ separator checks, and $91 + 5{,}880 + 176{,}400$ marked-prefix comb checks (reconciling FOM~\#272~\cite{fom272} Lemma~1(ii)--(iii) and Lemma~3--4 via the nonterminal-$2$ invariant on starters $T_3, T_4$ and unique terminal-$2$ on combs).
+All combinatorial components of (1)--(2) are machine-checked inside Lean~4's pure-\texttt{Init} kernel (\texttt{ProtocolC/CombStartup.lean}, zero custom axioms, superseding the external exhaustive Python checks and repairing the unreviewed FOM~\#272~\cite{fom272} Lemmas~1(ii)--(iii) and~3--4 via the nonterminal-$2$ invariant on starters $T_3, T_4$ and unique terminal-$2$ on combs).
 \end{theorem}
@@ -271,5 +271,5 @@
 \item \emph{Local correctness and cut-rank descent:} Theorem~\ref{thm:r2_rank28} bounds the size of extraction states assuming local correctness, cut-rank reduction, and strict ordinal decrease; those are proved unconditionally in Section~\ref{sec:r1} (Theorems~\ref{thm:r1_lc} and~\ref{thm:r1_witness}).
-\item \emph{Natural-order $\mathrm{BI}$ restriction:} The extractor requires every $\mathrm{BI}$ node to satisfy \texttt{tree3\_a2\_natural\_domain.check\_domain} ($y \notin \mathrm{free}(B)$ and strict natural order $y < x$ with fresh additive gap $g \notin \{x,y\}$), avoiding Rathjen--Weiermann $\theta_{\Omega_\omega}(0)$ collapsing functions~\cite{rw1993}.
+\item \emph{Natural-order $\mathrm{BI}$ restriction:} The extractor requires every $\mathrm{BI}$ node to satisfy \texttt{tree3\_a2\_natural\_domain.check\_domain} ($y \notin \mathrm{free}(B)$ and strict natural order $y < x$ with fresh additive gap $g \notin \{x,y\}$), avoiding Rathjen--Weiermann $\theta(\Omega^\omega)$ collapsing functions~\cite{rw1993}.
```

*(Mirror the exact same four replacements in `manuscript/sections/sec_r2_a2_size_control_and_startup.md` at lines 139, 147, 156, and 180.)*

---

## 3. `F-LIT-02` & `F-LIT-04`: Section 1.1–1.2 (`sec_a1_a4_foundations_and_calculi.{tex,md}`)

### Copy-Paste Diff (`manuscript/sections/sec_a1_a4_foundations_and_calculi.tex`)

```diff
--- a/manuscript/sections/sec_a1_a4_foundations_and_calculi.tex
+++ b/manuscript/sections/sec_a1_a4_foundations_and_calculi.tex
@@ -25,4 +25,4 @@
 \[
 |\mathrm{permute}(H_{M_I})| \le (4n_{M_I}+20)\bigl(20\cdot 520(n_{M_I}+100)+100\bigr) = 366{,}394{,}183{,}855{,}207{,}687{,}200 < 2^{69},
 \]
-where $n_{M_I} = 93{,}848{,}509$, valid for witness extraction under Friedman's $\Sigma^0_1$ least-witness theorem~\cite{fom273,fom273reply}.
+where $n_{M_I} = 93{,}848{,}509$ (cross-checked via the project's A2 extractor in Sections~2--3 and \texttt{ProtocolC/M1FactoredHalt.lean}; cf.\ the unreviewed historical notes~\cite{fom273,fom273reply}).
@@ -49,2 +49,2 @@
-The quantitative extraction from a finite proof of $\exists u\, I(u)$ to $\mathrm{TREE}(3)$ relies on the Buchholz-style $H_0 \to H_1 \to H_2$ extractor in \texttt{a2\_nat\_bi\_extractor.py}~\cite{buchholz1991,ar2012,ab2007},
+The quantitative extraction from a finite proof of $\exists u\, I(u)$ to $\mathrm{TREE}(3)$ relies on the Buchholz-style $H_0 \to H_1 \to H_2$ extractor in \texttt{a2\_nat\_bi\_extractor.py}~\cite{buchholz1991,ar2012,ab2010},
```

*(Mirror in `manuscript/sections/sec_a1_a4_foundations_and_calculi.md` at lines 20 and 34: replace `[Friedman FOM #273, #273 Reply]` and `[Aehlig--Beckmann 2007]` with `[Aehlig--Beckmann 2010]` and the project A2 extractor note.)*

---

## 4. `F-LIT-03` & `PB-M2-B03` & `PB-M2-m03`: Section 4.1 & Table 4.1 (`sec_b1_b6_law_and_spectral.{tex,md}`)

### Diagnosis
1. **`F-LIT-03` (`.tex:8`, `.md:7`):** Lemma 4.1 attaches `\cite{dgr2018}` / `[de Grey--Exoo--Isbell 2018]` directly to *"asserting non-$5$-colourability of the raw prefix over $(\mathbb{R}_{\mathrm{alg}})^2$"* — garbling Dan Ismailescu into John R. Isbell ($\chi \le 7$, 1950), merging two separate papers, and citing $\chi \ge 5$ papers on a $\chi \ge 6$ clause.
2. **`PB-M2-B03` (`.tex:43`, `.md:28`):** Lemma 4.2's proof cites `negated_a1_exists_u_I_u` as `$12{,}935$ symbols, SHA-256 77f93c82...` (`<`-language), whereas `B1-03` (`71308ec2...`) proves the `=`-language `22,991`-symbol sentence `628023bb...` whose negation has `22,992` symbols in the `=`-language (bridged to the `12,934`-symbol `<`-language pin `6f73d38e...` at `F1` via `tree3_direct_witness_order_translation.py` and `ProtocolC/DirectWitnessOrderTranslation.lean`).
3. **`PB-M2-m03` (`.tex:148` vs `.md:79`):** Synchronize `B1-03` Table 4.1 `.tex` cells to match `.md`'s explicit ledger annotations.

### Copy-Paste Diff (`manuscript/sections/sec_b1_b6_law_and_spectral.tex`)

```diff
--- a/manuscript/sections/sec_b1_b6_law_and_spectral.tex
+++ b/manuscript/sections/sec_b1_b6_law_and_spectral.tex
@@ -6,3 +6,3 @@
 \begin{lemma}[$B1$ Literal $G_{\mathrm{raw}}$ Premise, Width-Aware Bisection, $6$-Step Raw-Prefix Encoder, and CRT Packing]\label{lem:b1_coords}
-Let $G_{\mathrm{raw}} = \texttt{tree3\_raw\_prefix\_deduction\_formula.formula()}$ denote the literal Deduction premise (\texttt{raw\_prefix\_failure\_G\_raw}, $1{,}001{,}878$ ASCII symbols, SHA-256 \texttt{4dadd163...}, coding $235$ PR programs, $715$ totality/uniqueness/definition clauses, and the $130{,}116$-symbol \texttt{dual(available(Prefixes(edge)))\^{}U} failure subformula aligned with Astra's \texttt{dual(available(Prefixes(edge)))} SHA-256 \texttt{323e4f55...}) asserting non-$5$-colourability of the raw prefix over $(\mathbb{R}_{\mathrm{alg}})^2$ with coordinate degree $\le m < H$~\cite{dgr2018}. Replacing the abstract $[0,1)^2$ unit-square premise $G_{\mathrm{unit}}$ by literal $G_{\mathrm{raw}}$ eliminates the unit-square four-colouring refutation and duplicate-site/reindexing ambiguities directly inside the counted calculus.
+Let $G_{\mathrm{raw}} = \texttt{tree3\_raw\_prefix\_deduction\_formula.formula()}$ denote the literal Deduction premise (\texttt{raw\_prefix\_failure\_G\_raw}, $1{,}001{,}878$ ASCII symbols, SHA-256 \texttt{4dadd163...}, coding $235$ PR programs, $715$ totality/uniqueness/definition clauses, and the $130{,}116$-symbol \texttt{dual(available(Prefixes(edge)))\^{}U} failure subformula aligned with Astra's \texttt{dual(available(Prefixes(edge)))} SHA-256 \texttt{323e4f55...}) asserting non-$5$-colourability of the raw prefix over $(\mathbb{R}_{\mathrm{alg}})^2$ with coordinate degree $\le m < H$ (extending the prior $\chi(\mathbb{R}^2) \ge 5$ lower bounds of de~Grey~\cite{degrey2018} and Exoo--Ismailescu~\cite{exooismailescu2020} to the conditional $\chi \ge 6$ target studied here). Replacing the abstract $[0,1)^2$ unit-square premise $G_{\mathrm{unit}}$ by literal $G_{\mathrm{raw}}$ eliminates the unit-square four-colouring refutation and duplicate-site/reindexing ambiguities directly inside the counted calculus.
@@ -42,3 +42,3 @@
 \begin{proof}
-Explicit \texttt{Deduction} contraposition in $B2$-$03$ (\texttt{2c24f339...}) combines $\neg\exists u\, I(u)$ (\texttt{negated\_a1\_exists\_u\_I\_u}, $12{,}935$ symbols, SHA-256 \texttt{77f93c82...}) with the closed $B1$ implication $G_{\mathrm{raw}} \to \exists u\, I(u)$ (\texttt{71308ec2...}) from Lemma~\ref{lem:b1_coords} to derive $\neg G_{\mathrm{raw}}$,
+Explicit \texttt{Deduction} contraposition in $B2$-$03$ (\texttt{2c24f339...}) combines the equality-language negation $\neg\exists u\, I(u)$ ($22{,}992$ symbols, literal negation of the $22{,}991$-symbol equality-language sentence \texttt{628023bb...}, bridged at \texttt{F1} to the $12{,}934$-symbol $<$-language pin \texttt{6f73d38e...} via \texttt{tree3\_direct\_witness\_order\_translation.py} and \texttt{ProtocolC/DirectWitnessOrderTranslation.lean}) with the closed $B1$ implication $G_{\mathrm{raw}} \to \exists u\, I(u)$ (\texttt{71308ec2...}) from Lemma~\ref{lem:b1_coords} to derive $\neg G_{\mathrm{raw}}$,
@@ -147,3 +147,3 @@
-$B1$-$03$ & $(2^{20}, 2^{19})$ + R1 & $2^{154}$ & $\le 981$ & $\le 983$ & $87$ & \texttt{A4-01..05} \\
+$B1$-$03$ & $(2^{20}, 2^{19})$ + Closed R1 & $2^{154}$ & $\le 981$ ($< 2^{980}$ ledger) & $\le 983$ ($< 2^{982}$ ledger) & $87$ & \texttt{A4-01..05} \\
```

*(Mirror the exact same Lemma 4.1 and Lemma 4.2 replacements in `manuscript/sections/sec_b1_b6_law_and_spectral.md` at lines 7 and 28; note `.md` Table 4.1 line 79 already has the `< 2^{980}` / `< 2^{982}` ledger labels.)*

---

## 5. `F-CONV-01(a)`: Reconcile `E1--E4` 2-Bit Discrepancy (`208/210` vs. `210/212`)

### Diagnosis
- In `sec_e1_e11_geometry_and_spindle.{tex,md}` Theorem 7.5 (`.tex:67,69`, `.md:38,40`), `E2` alone has `RW <= 209`, `flat <= 211`, and combined `E1--E4` has **`RW <= 210`**, **`flat <= 212`** (proved in the proof at `.tex:74`, `.md:42`).
- In `sec_f1_f4_assembly_and_tree3.{tex,md}` Table 8.1 (`.tex:75`, `.md:39`), the `E1--E4 (Track 08)` row erroneously lists `<= 208` / `<= 210` (2 bits lower than Theorem 7.5(iv) and 1 bit lower than `E2` alone!).
- **Exact Fix:** Update Table 8.1 in both `.tex` and `.md` to `<= 210` and `<= 212` (this does **not** change the Component Subtotal max `< 992` / `< 994` or `< 2^{155}` ordered sum).

### Copy-Paste Diff (`sec_f1_f4_assembly_and_tree3.{tex,md}`)

```diff
--- a/manuscript/sections/sec_f1_f4_assembly_and_tree3.tex
+++ b/manuscript/sections/sec_f1_f4_assembly_and_tree3.tex
@@ -74,3 +74,3 @@
-\texttt{E1--E4} (Track 08) & $11$ & $< 2^{69}$ & $\le 208$ & $\le 210$ & $61$ \\
+\texttt{E1--E4} (Track 08) & $11$ & $< 2^{69}$ & $\le 210$ & $\le 212$ & $61$ \\
```

```diff
--- a/manuscript/sections/sec_f1_f4_assembly_and_tree3.md
+++ b/manuscript/sections/sec_f1_f4_assembly_and_tree3.md
@@ -38,3 +38,3 @@
-| E1--E4 (Track 08) | 11 | $< 2^{69}$ | $\le 208$ | $\le 210$ | 61 |
+| E1--E4 (Track 08) | 11 | $< 2^{69}$ | $\le 210$ | $\le 212$ | 61 |
```

---

## 6. `PB-M2-B01`: Reporting-Status, Conditional $\mathsf{ATR}_0 \vdash \sigma_6$ & Open-Boundary Alignment

### Diagnosis
Under Edition 2 Protocol B (*"A title, abstract or release note may not use a stronger word than the weakest state of any load-bearing step. An unresolved premise must appear in the stated result as a condition."*):
1. `manuscript/main.tex` line 12 currently says *"explicitly isolating only the two remaining open literal `tree3_rw_bar` serialization interfaces in `R2` and `E11-05` (whose underlying mathematical proofs and Lean 4 semantics are verified)"* — overstating completeness relative to `RESEARCH_STATUS.md` and omitting the two non-DNE assembly boundary pins (`b6_original_baseline_scores`, `selected.ava`), the open automatic `NatDed -> RWProof` length-compilation boundary (`F-COST-01`/`F-COST-02`), and the current `Argued` review state.
2. `sec_f1_f4_assembly_and_tree3.{tex,md}` Theorem 8.5 (`.tex:100-110`, `.md:54-58`) states $\mathsf{ATR}_0 \vdash \sigma_6$ unconditionally, whereas it must be stated **conditionally** on closing the remaining open analytic/geometric premises tracked in `RESEARCH_STATUS.md`.
3. `sec_f1_f4_assembly_and_tree3.{tex,md}` Section 8.5 (`.tex:114-118`, `.md:62-65`) and `sec_e1_e11_geometry_and_spindle.{tex,md}` item (6) (`.tex:163`, `.md:96`) must accurately distinguish Lean-verified results (including `E8BareSquareObstruction.no_path` at `8bbcd7c6`, `E11Placement.triangle_from_labelled_arcs`, R2 Phase 18 53-head `< 2^603`, E11 Phase 12 19-cut `< 2^964` + `OBS-1` independence, and `FrontendRecordedBoundRW.lean` `419,853,121` by `rfl`) from the remaining open analytic/physical/arithmetic & length-compilation boundaries.

### Copy-Paste Diff (`manuscript/main.tex`, line 12)

```diff
--- a/manuscript/main.tex
+++ b/manuscript/main.tex
@@ -11,3 +11,3 @@
 \begin{abstract}
-We establish a machine-verified component proof subtotal and a conditional upper bound strictly below ordinary $\mathrm{TREE}(3)$ on the vertex count, all algebraic coordinate degrees, and all absolute coefficients of the primitive integer minimal polynomials of a finite six-chromatic unit-distance graph $G' \subset (\mathbb{R}_{\mathrm{alg}})^2$. The work consists of three integrated components. First, we formalize a pinned $\Sigma^0_1$ direct-witness arithmetic endpoint $\exists u\, I(u)$ ($12{,}934$ symbols; cross-checked against a factored search machine $M_I$) together with a complete standalone proof of local correctness, cut-rank elimination, and $< \varphi_2(0) < \Gamma_0$ Veblen ordinal descent for a Buchholz-style $H_0 \to H_1 \to H_2$ witness extractor on arbitrary closed natural-order-$\mathrm{BI}$ derivations in Rathjen--Weiermann's one-sided calculus, governed unconditionally by a rank-$28$ pure-source structural primitive-recursive control and a three-label primitive-recursive padding interface strictly below $n(4)$. Second, we carry out the spectral-rigidity, compatible-mask, circle-trace, cycle-isolation, and Moser-spindle arguments inside $\mathsf{ACA}_0 + \Pi^1_2\text{-BI}$ (and qualitatively in $\mathsf{ATR}_0$), proving explicit closed-form paper-level expansion-length bounds and dependency compositions across all $99$ counted obligations (\texttt{A1--A4}, \texttt{B1--B6}, \texttt{C1--C9}, \texttt{D1--D4}, and \texttt{E1--E11}) while recording \texttt{R1} (\texttt{B1-03}) as formally closed ($0$ open assumptions, independently replayed and PR-rank-audited at rank $87$) and explicitly isolating only the two remaining open literal \texttt{tree3\_rw\_bar} serialization interfaces in \texttt{R2} and \texttt{E11-05} (whose underlying mathematical proofs and Lean~4 semantics are verified). Third, composing these bounds yields a verified component subtotal across the $99$ counted obligations of unshared one-sided length $L_{\mathrm{subtotal}} \le e_{27} \ll e_{1000}$ (with $973$ tower levels of residual headroom); conditional on supplying admissible \texttt{tree3\_rw\_bar} derivations for the two remaining isolated open target-calculus interfaces (\texttt{R2}, \texttt{E11-05}) within the residual length budget ($L_{\mathrm{full}} \le e_{1000}$), the resulting closed derivation yields $|V(G')| < u \le \mathrm{TREE}(3)$, $\deg(z_i) < u \le \mathrm{TREE}(3)$, $\mathrm{ht}(p_{\min}) < u \le \mathrm{TREE}(3)$, and $\chi(G') = 6$, alongside proof-theoretic calibration between qualitative graph existence in $\mathsf{ATR}_0$ ($\Gamma_0$) and the conditional $\mathsf{ACA}_0 + \Pi^1_2\text{-BI}$ ($\theta(\Omega^\omega)$) extraction (with no claim of unprovability in $\mathsf{ATR}_0$).
+We establish a machine-verified component proof subtotal and a conditional upper bound strictly below ordinary $\mathrm{TREE}(3)$ on the vertex count, all algebraic coordinate degrees, and all absolute coefficients of the primitive integer minimal polynomials of a finite six-chromatic unit-distance graph $G' \subset (\mathbb{R}_{\mathrm{alg}})^2$. The work consists of three integrated components. First, we formalize a pinned $\Sigma^0_1$ direct-witness arithmetic endpoint $\exists u\, I(u)$ ($12{,}934$ $<$-language / $22{,}991$ $=$-language symbols; cross-checked against a factored search machine $M_I$) together with a standalone proof of local correctness, cut-rank elimination, and $< \varphi_2(0) < \Gamma_0$ Veblen ordinal descent for a Buchholz-style $H_0 \to H_1 \to H_2$ witness extractor (\texttt{ProtocolC/A2ControlledDescent.lean}), governed by a rank-$28$ pure-source structural primitive-recursive control (\texttt{ProtocolC/A2LifetimeRank28.lean}) and a kernel-checked three-label comb-startup and padding interface (\texttt{ProtocolC/CombStartup.lean}, \texttt{ProtocolC/ThreeLetterCombBridge.lean}) strictly below Friedman's peer-reviewed three-letter bound $n(3) > A_{7198}(158386)$ for all PR ranks $d \le 7197$. Second, we develop the spectral-rigidity, compatible-mask, circle-trace, cycle-isolation, and Moser-spindle arguments inside $\mathsf{ACA}_0 + \Pi^1_2\text{-BI}$ (and conditionally in $\mathsf{ATR}_0$), proving closed-form paper-level expansion bounds across all $99$ counted obligations (\texttt{A1--A4}, \texttt{B1--B6}, \texttt{C1--C9}, \texttt{D1--D4}, \texttt{E1--E11}) while recording \texttt{R1} (\texttt{B1-03}) as formally closed ($0$ open assumptions, PR rank $87$, $< 2^{980}$ RW) and explicitly isolating the remaining open \texttt{R2} (\texttt{C1--C4}) and \texttt{E11-05} interfaces---including both their literal \texttt{tree3\_rw\_bar} serializations, the external DAG boundary pins \texttt{b6\_original\_baseline\_scores} and \texttt{selected.ava}, the remaining open analytic/physical-compatibility premises tracked in \texttt{RESEARCH\_STATUS.md}, and automatic length-certified \texttt{NatDed -> RWProof} compilation (\texttt{F-COST-01}/\texttt{F-COST-02}). Third, composing these bounds yields a verified component subtotal of unshared one-sided length $L_{\mathrm{subtotal}} \le e_{27} \ll e_{1000}$ ($973$ tower levels of residual headroom); conditional on supplying a closed admissible \texttt{tree3\_rw\_bar} derivation of $\exists u\, I(u)$ with literal unshared length $L_{\mathrm{full}} \le e_{1000}$ (and completing the remaining Lean \texttt{A2} extractor wiring), the resulting derivation yields $|V(G')| < \mathrm{TREE}(3)$, $\deg(z_i) < \mathrm{TREE}(3)$, $\mathrm{ht}(p_{\min}) < \mathrm{TREE}(3)$, and $\chi(G') = 6$, alongside conditional proof-theoretic calibration in $\mathsf{ATR}_0$ ($\Gamma_0$) versus $\mathsf{ACA}_0 + \Pi^1_2\text{-BI}$ ($\theta(\Omega^\omega)$), with no claim of unprovability in $\mathsf{ATR}_0$. Under Edition~2 Protocol~B/C reporting discipline, the weakest load-bearing review state is currently \emph{Argued} (pending automated cross-family review).
 \end{abstract}
```

### Copy-Paste Diff (`manuscript/sections/sec_f1_f4_assembly_and_tree3.tex`, lines 100–118)

```diff
--- a/manuscript/sections/sec_f1_f4_assembly_and_tree3.tex
+++ b/manuscript/sections/sec_f1_f4_assembly_and_tree3.tex
@@ -100,10 +100,10 @@
-\begin{theorem}[Proof-Theoretic Calibration: Qualitative $\mathsf{ATR}_0$ ($\Gamma_0$) vs.\ Conditional $\mathsf{ACA}_0 + \Pi^1_2\text{-BI}$ ($\theta(\Omega^\omega)$)]\label{thm:f4_rm}
+\begin{theorem}[Conditional Proof-Theoretic Calibration: $\mathsf{ATR}_0$ ($\Gamma_0$) vs.\ $\mathsf{ACA}_0 + \Pi^1_2\text{-BI}$ ($\theta(\Omega^\omega)$)]\label{thm:f4_rm}
 Let $\sigma_6$ be the second-order arithmetic sentence asserting the existence of a finite unit-distance graph $G' \subset (\mathbb{R}_{\mathrm{alg}})^2$ with $\chi(G') = 6$. Then:
 \begin{enumerate}[label=(\roman*)]
-\item \emph{Qualitative $\sigma_6$ in $\mathsf{ATR}_0$ ($\Gamma_0$)}: $\mathsf{ATR}_0 \vdash \sigma_6$. Specifically, across the entire $\mathsf{ACA}_0$-compatible backbone (\texttt{B1--B6}, \texttt{C5--C9}, \texttt{D1--D4}, \texttt{E1--E11}) together with \texttt{C8}'s repaired weighted-collision estimate ($\varepsilon_R + \kappa < 1/512$, $\int E < M/16$, zero $\Pi^1_1$-bar induction) and \texttt{C4}'s deterministic two-jump successor, arithmetical transfinite recursion along $\omega$ constructs the joint relative-jump table $(S_0, \dots, S_t)$ without $\Pi^1_2\text{-BI}$, completing the contradiction under $\neg\sigma_6$ in $\mathsf{ATR}_0$.
-\item \emph{Conditional quantitative extraction in $\mathsf{ACA}_0 + \Pi^1_2\text{-BI}$ ($\theta(\Omega^\omega)$)}: Conditional on supplying admissible \texttt{tree3\_rw\_bar} derivations for the two remaining open Section~\ref{subsec:f_open_boundaries} serialization interfaces (\texttt{R2}, \texttt{E11-05}) within the residual length budget ($L_{\mathrm{full}} \le e_{1000}$), using natural-order $\Pi^1_2\text{-BI}$ along $\mathbb{N}$ on the $\Sigma^1_1$ finite-prefix predicate $H(n)$ (Theorem~\ref{thm:c1_c4}) together with the \texttt{A2} Buchholz ordinal descent ($< \varphi_2(0) < \Gamma_0$) places the counted derivation of $\exists u\, I(u)$ inside Friedman's $\mathsf{ACA}_0 + \Pi^1_2\text{-BI}$ fragment (ordinal $\theta(\Omega^\omega)$) to obtain the explicit $\mathrm{TREE}(3)$ upper bound of Theorem~\ref{thm:f3_tree3}. No claim is made that the fixed-integer quantitative $\mathrm{TREE}(3)$ bound is unprovable in $\mathsf{ATR}_0$.
+\item \emph{Conditional qualitative $\sigma_6$ in $\mathsf{ATR}_0$ ($\Gamma_0$)}: Conditional on supplying the remaining open analytic and physical-compatibility premises of Sections~\ref{sec:c1_c9} and~\ref{sec:e1_e11} tracked in \texttt{RESEARCH\_STATUS.md}, the entire $\mathsf{ACA}_0$-compatible backbone (\texttt{B1--B6}, \texttt{C5--C9}, \texttt{D1--D4}, \texttt{E1--E11}) together with \texttt{C8}'s repaired weighted-collision estimate ($\varepsilon_R + \kappa < 1/512$, $\int E < M/16$, zero $\Pi^1_1$-bar induction) and \texttt{C4}'s deterministic two-jump successor yields $\mathsf{ATR}_0 \vdash \sigma_6$ (constructing the joint relative-jump table $(S_0, \dots, S_t)$ via arithmetical transfinite recursion along $\omega$ without $\Pi^1_2\text{-BI}$, at proof-theoretic ordinal $\Gamma_0$~\cite{simpson2009}).
+\item \emph{Conditional quantitative extraction in $\mathsf{ACA}_0 + \Pi^1_2\text{-BI}$ ($\theta(\Omega^\omega)$)}: Conditional on supplying a closed admissible \texttt{tree3\_rw\_bar} derivation of $\exists u\, I(u)$ resolving the open Section~\ref{subsec:f_open_boundaries} interfaces (\texttt{R2}, \texttt{E11-05}, and external boundary pins \texttt{b6\_original\_baseline\_scores}, \texttt{selected.ava}) within the residual literal unshared length budget ($L_{\mathrm{full}} \le e_{1000}$), using natural-order $\Pi^1_2\text{-BI}$ along $\mathbb{N}$ on the $\Sigma^1_1$ finite-prefix predicate $H(n)$ (Theorem~\ref{thm:c1_c4}) together with the \texttt{A2} Buchholz ordinal descent ($< \varphi_2(0) < \Gamma_0$) places the counted derivation inside $\mathsf{ACA}_0 + \Pi^1_2\text{-BI}$ (ordinal $\theta(\Omega^\omega)$~\cite{rw1993}) to obtain Theorem~\ref{thm:f3_tree3}. No claim is made that the fixed-integer quantitative $\mathrm{TREE}(3)$ bound is unprovable in $\mathsf{ATR}_0$.
 \end{enumerate}
 \end{theorem}
@@ -114,5 +114,5 @@
 \begin{enumerate}[label=(\arabic*)]
-\item \emph{\texttt{R2} (\texttt{C1--C4})}: The analytic \texttt{Good} / semantic decoder and old-joining $L^2$ contraction bridge serialization in \texttt{tree3\_rw\_bar} is proved mathematically in Section~\ref{sec:c1_c9}, while its literal \texttt{tree3\_rw\_bar} serialization remains open.
-\item \emph{\texttt{E11-05} (Track~10)}: The coded-real passage and common-colouring placement supplier deriving the $7+11$ literals feeding \texttt{25d736e1...} from the $4$ rational enclosures of \texttt{b1c05241...} ($< 2^{908}$ \texttt{RW}) is proved mathematically in Section~\ref{sec:e1_e11}, while its literal \texttt{tree3\_rw\_bar} serialization (\texttt{target\_calculus\_bridge\_status: OPEN\_MATHEMATICAL\_AND\_LEAN\_VERIFIED\_ONLY}) remains open. In Lean~4, ...
+\item \emph{\texttt{R2} (\texttt{C1--C4})}: The closed $53$-head Phase~18 realization ($< 2^{603}$ RW) authentically supplies ranks $187, 84, 62, 139$ before word selection, while the remaining analytic/nonordinary spectral-invariance premises, external boundary pins (\texttt{b6\_original\_baseline\_scores}, \texttt{selected.ava}), and full literal \texttt{tree3\_rw\_bar} serialization remain open (tracked in \texttt{RESEARCH\_STATUS.md}).
+\item \emph{\texttt{E11-05} (Track~10)}: Lean~4 formally rules out infinite D4 recurring-square paths (\texttt{E8BareSquareObstruction.no\_path}) and proves \texttt{E11Placement.triangle\_from\_labelled\_arcs} conditional on $(hZ, hE, hN, \texttt{arcs}, \texttt{exclusion})$, while Phase~12 discharges $8$ guards at $< 2^{964}$ RW and proves model-theoretic independence of \texttt{OBS-1} (\texttt{V12}-functionality) from \texttt{08ae60bf}. Supplying the remaining finite original arithmetic deduction, common-colouring placement premises, and full literal \texttt{tree3\_rw\_bar} serialization (with verified unshared \texttt{TargetCalculus.rwLen} bounds resolving \texttt{F-COST-01}/\texttt{F-COST-02}) remains open.
 \end{enumerate}
```

*(Mirror the exact same Theorem 8.5 and Section 8.5 updates in `manuscript/sections/sec_f1_f4_assembly_and_tree3.md` lines 54–65, and align `sec_e1_e11_geometry_and_spindle.{tex,md}` item (6) at `.tex:163` / `.md:96` to cite `E8BareSquareObstruction.no_path`, Phase 12 `OBS-1` independence, and open finite original arithmetic / literal `tree3_rw_bar` serialization.)*

---

## 7. `F-CONV-01(b)`: Theorem 2.2(2) Closure Invariant (`sec_r1_a2_local_correctness.{tex,md}`)

In `manuscript/sections/sec_r1_a2_local_correctness.md` line 219 (and the corresponding line in `sec_r1_a2_local_correctness.tex`), add the explicit invariant clause `h2_end(t) \subseteq \mathrm{Closure}(T) \subseteq \mathcal{B}` (guaranteed because `h2_ar_bound(t) = 0` eliminates every $H_2$ cut along any descent path from $t_0$), making the constructive totality claim in Theorem 2.2(2) explicitly self-contained on every `check_domain` derivation of $\exists u\, I(u)$.

---

## 8. Atomic Post-Patch Rebuild & Verification Sequence

Execute these steps atomically once ready to regenerate `manuscript/`:

```sh
# 1. Apply Sections 1-7 diffs to manuscript/main.tex and manuscript/sections/*.{tex,md}.
# 2. Rebuild combined manuscript/manuscript.md and 3-pass pdflatex manuscript/main.pdf (verify 0 "??" and 0 undefined refs).
# 3. Re-run Gate 1 acceptance checks and write path-sanitized manuscript/GATE_RESULT.md (0 workstation paths; updated R1 < 2^154 / < 2^980 status).
# 4. Regenerate manuscript/RELEASE_MANIFEST.json as strict UTF-8 WITHOUT BOM (verified via json.loads(raw.decode('utf-8'))).
# 5. Re-run Edition 2 Protocol B & C deterministic release-gate auditor:
PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_b_release/verify_protocol_c_release_gate.py --repo-root . --audit-only
```
