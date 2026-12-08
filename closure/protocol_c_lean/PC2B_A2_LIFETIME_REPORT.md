# Protocol C Agent PC-2b Report — `ProtocolC/A2LifetimeRank28.lean`

## 1. Executive Summary
- **Owned Lean Module:** `ProtocolC/A2LifetimeRank28.lean` (compiled to `.lake/build/lib/lean/ProtocolC/A2LifetimeRank28.olean`).
- **Toolchain & Dependencies:** Pure Lean 4 (`v4.30.0-rc2`), `Init` + `ProtocolC.Tree3Def` + `ProtocolC.FriedmanBridge` ONLY (**ZERO Mathlib**, **ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO hardcoded paths**).
- **Build Result:** `EXIT=0`, `0` errors, `0` warnings, build time **`22.40s`**.
- **Public Theorem Audit:** All **`110`** public theorems + **`2`** public `PRBoundedBadTreeSeq` constructors (`descent_to_PRBoundedBadTreeSeq_rank28`, `linear_descent_to_PRBoundedBadTreeSeq`) verified via `#print axioms`: **100% strictly `⊆ {propext, Classical.choice, Quot.sound}`** (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms, `0` published-theorem axioms needed inside this module).
- **Bit-for-Bit PR Control Table Match:** `serializePRTable a2ControlTable` produces exact length **`308` bytes**, `SHA-256 = 9371b8c72686d596c4847da0033f7bdeedf70e950d51755fab4d307b7eed295b` — **bit-for-bit identical** to `tree3_a2_structural_control.majorant()` (`40` definitions, ranks `13 / 18 / 25 / 28`).
- **Astra 3-Letter Startup Export (`Tree3ThreeLetterStartup`):** Explicitly exports exact bounded rank `d = 28 ≤ 7197` (and wrapped rank `normIfaceRank 276 = 285 ≤ 7197`) together with `z_init L ≤ tower 1006` via `rank28_and_285_le_7197` and `a2_descent_bounded_rank_7197`.

---

## 2. Formalized Sections & Key Theorems

### Part 1 — Gallier (1991) $\Gamma_0$ Ordinal-to-Finite-Tree Reflection (`sec_r2_a2_size_control_and_startup.md` §3.1; `tree3-gamma0-tree-reflection.py`)
- Exact inductive Veblen ordinal representation below $\Gamma_0$ (`Ord`: `zero | cons i a rest`), exact Veblen comparator `ordCmp`, normal-form predicate `IsNormal`, Veblen `phi`, ordinal addition `ordAdd`, natural sum `ordNSum`, and 3-child helper `val3`.
- **Unconditional strict total order on `Ord`:** `ordCmp_refl`, `ordCmp_eq_iff`, `ordCmp_swap`, `ordLt_irrefl`, `ordLt_asymm`, `ordLe_total`, `ordLe_antisym`, `ordLt_trans`, `ordLe_trans`, `ordLt_arg_cons`, `ordLt_idx_cons`.
- **Normal-form & monotonicity laws:** `isNormal_phi`, `isNormal_ordAdd`, `isNormal_val3`, `ordAdd_mono`, `phi_mono`, `val3_mono`, `ordLe_add_val3`, `ordLe_phi_val3`, `val3_le_phi_swap`.
- **Gallier valuation & encoding on `LTree 1`:**
  - `treeValue : LTree 1 → Ord` (using `topTwo` on child valuations) and `ordToTree : Ord → LTree 1` (using `splitLast` on multi-term sums, matching `tree3-gamma0-tree-reflection.py :: encode` & `value` exactly).
  - `treeValue_normal`: `IsNormal (treeValue t)`.
  - `treeValue_mono`: Kruskal embedding `Embed s t → ordLe (treeValue s) (treeValue t)`.
  - `treeValue_ordToTree`: exact section `IsNormal α → treeValue (ordToTree α) = α`.
  - **`gallier_order_reflection`:** `IsNormal α → IsNormal β → Embed (ordToTree α) (ordToTree β) → ¬ ordLt β α`.
  - **`strict_descent_yields_bad_tree_seq`:** Any strictly decreasing normal ordinal sequence $\alpha_0 > \alpha_1 > \dots > \alpha_{m-1}$ maps via `ordToTree` to a bad sequence of finite unlabelled trees `LTree 1`.

### Part 2 — Exact Gallier Sizes, Initial Ordinal, Cubic $D(s)$ & Structural $H_1/H_2$ Control (§3.1–3.2)
- Exact syntax-node count `gallierN` and padding-leaf count `gallierPad`:
  - `ordToTree_size_eq`: `(ordToTree α).size = gallierN α + gallierPad α`.
  - `ordToTree_size_le` (Lemma 3.2(4)): `(ordToTree α).size ≤ 2 * gallierN α - 1`.
  - `gallierN_ordNat`, `gallierN_omegaPowMul` (Lemma 3.2(1)): $N(n) = 4n - 1$, $N(\omega^e \cdot m) = (4e + 2)m - 1$.
  - `gallierN_nsum_le`, `gallierN_omegaPow_le`, `gallierN_ordEps_le`, `gallierN_max_nsum_one_le`, `gallierN_ordAdd_omega_le` (Lemma 3.2(2)–(3)).
- Exact shifted initial ordinal `alphaInit b h d` (Proposition 3.3):
  - `gallierN_alphaInit`: $N(\alpha_{\mathrm{init}}) = (h + 2)(4b + 6) - 1 + 2d + 4$.
  - `gallierPad_alphaInit`: $\mathrm{pad}(\alpha_{\mathrm{init}}) = (h + 2)(b + 2) + d + 2$.
  - `ordToTree_alphaInit_size_le` (Proposition 3.3(2)): $V(\alpha_{\mathrm{init}}) \le 8L^2 + 32L + 29$ for $b, h, d \le L$.
  - `alphaInit_benchmark_1_13_5` (Proposition 3.3(3)): exact benchmark `(b, h, d) = (1, 13, 5) ↦ N = 163, V = 215`.
- Cubic $H_0$ envelope `D_cubic s` and structural $H_1/H_2$ descriptor tree `H12Desc` (Lemma 3.4 & Proposition 3.5):
  - `h0_ord_N_le_D`: covers all 6 classes (all 28 $H_0$ constructors) with $N(o) \le D(s)$.
  - `h12_ord_N_le`: $N(o(t)) \le (D(s) + 4) k(t) - 4$.
  - `h12_shifted_vertex_le`: $V(\omega + o(t)) \le 2(D(s) + 4)s + 11$ for $k(t) \le s$.

### Part 3 — Exact 40-Definition Rank-28 PR Control Table & Universal $H_d$ Domination (§3.3–3.5)
- `PRProg` (`zero`, `succ`, `proj`, `comp`, `primRec`), exact `prRank` (`comp ⇒ 1 + max`, `primRec ⇒ 2 + max`), and structural `prEval` (using `prRecLoop`).
- **`prEval_le_H_iter`:** Universal PR-rank domination theorem — every `PRProg` of rank $r$ on inputs $\le n$ ($n \ge 2$) outputs $\le H_{\mathrm{iter}}\ r\ n$.
- Exact 40-row `a2ControlTable` (`a2ControlTable_len : a2ControlTable.length = 40`, `a2ControlTable_ranks_exact` verifying ranks `3, 4, 7, 10, 11, 13, 16, 17, 18, 25, 28` at rows `6, 7, 10, 18, 19, 21, 23, 29, 30, 37, 39`).
- Direct `PRProg` realizations (`progElementary`, `progGetter`, `progAdvance`, `progElapsed`) with exact ranks (`prRank_progElementary = 13`, `prRank_progGetter = 18`, `prRank_progAdvance = 25`, `prRank_progElapsed = 28`) and exact semantic identities (`prEval_progElementary`, `prEval_progGetter`, `prEval_progAdvance`, `prEval_progElapsed`) to `P_env`, `G_env`, `A_step`, `f_pure`.
- **`f_pure_le_H_iter_28`:** `∀ z i, f_pure z i ≤ H_iter 28 (max 2 (max z (i + 1)))`.
- **`pr_rank_reconciliation`** (Proposition 3.9): `a2ControlTable.length = 40 ∧ prRank progElapsed = 28 ∧ normIfaceRank 9 = 20 ∧ normIfaceRank 276 = 285 ∧ 28 < 285 ∧ 285 ≤ 2^(2^1000)`.
- Envelope dominations: `P_env_dominates_h12_vertex` (`2 * (D_cubic s + 4) * s + 11 ≤ P_env s`), `tail_vertex_le_A` (`8 * w + 1 ≤ A_step w`).

### Part 4 — Bad Tree Sequence Extraction & Bounded-Rank Startup Exports
- `descent_to_PRBoundedBadTreeSeq_rank28`: constructs `PRBoundedBadTreeSeq 28 (z_init L)` directly from any strictly decreasing normal Gallier ordinal descent bounded by `f_pure (z_init L) i`.
- `linear_le_H_iter_2` & `linear_descent_to_PRBoundedBadTreeSeq`: constructs `PRBoundedBadTreeSeq 2 (c + z0)` for any linear vertex-growth bound $V(\alpha_i) \le c(i + z_0)$.
- `a2_descent_B_pad_le_B5`: `L ≤ tower 1000 → B_pad 28 (z_init L) ≤ B_iter 5 1`.
- `a2_descent_implies_valid_tree3_seq_witness`: under `CombStartupAndPaddingContract` and ANY block-bad 4-letter word `w` satisfying `B_pad 28 (z_init L) ≤ 14 + 5 * (w.length / 2)`, produces `HasValidTreeSeq 3 (u + 1)`.
- `a2_descent_implies_witness_lt_bound`: lifts to `u < T` for any upper bound `T` on `HasValidTreeSeq 3` (e.g. `PublishedAssumptions.hasValidTreeSeq_le_TREE3`).
- **`rank28_and_285_le_7197` & `a2_descent_bounded_rank_7197`:** Explicit bounded-rank (`d = 28 ≤ 7197`, wrapped `285 ≤ 7197`) and seed (`z_init L ≤ tower 1006`) package directly ready for `Tree3ThreeLetterStartup` (Friedman 2001 JCT-A 3-letter `n(3) > A_7198(158386)` lift without `PA-02`).

---

## 3. Verification Output Summary

| Check | Result |
|---|---|
| `lean -R . -o .lake/build/lib/lean/ProtocolC/A2LifetimeRank28.olean ProtocolC/A2LifetimeRank28.lean` | `EXIT=0`, `0` errors, `0` warnings, `22.40s` |
| `#print axioms` on all `110` public theorems + `2` public constructors | `AXIOM_CHECK_EXIT=0`, `BAD_LINES=0`; every theorem `⊆ {propext, Classical.choice, Quot.sound}` |
| `serializePRTable a2ControlTable` SHA-256 vs `tree3_a2_structural_control.majorant()` | `LEN=308`, `SHA-256 = 9371b8c72686d596c4847da0033f7bdeedf70e950d51755fab4d307b7eed295b`, `EXACT_SHA_MATCH = True` |
| Forbidden-token / hardcoded-path audit (`sorry`, `admit`, `axiom`, `native_decide`, host paths) | `0` in code (1 doc-header prose mention of `ZERO sorry, ZERO native_decide` only), `0` hardcoded paths |
