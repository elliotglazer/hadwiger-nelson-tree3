# Closure Artifact Index (`closure/`)

> **Honest Project Status (December 7, 2026):** The unconditional `TREE(3)` vertex bound for a finite six-chromatic unit-distance graph in the Euclidean plane remains **OPEN**. **R1** (`B1-03`: $G_{\mathrm{raw}} \to \exists u\, I(u)$) and **R3** (conditional manuscript framing) are **CLOSED**. **R2** (compiled spectral/optimizer source semantics and analytic calibration), **E11-05** (complete geometric/packing source supply and combined proof price), and full **Protocol C** unconditional end-to-end discharge remain **OPEN**. Every artifact below states its exact hypotheses, open boundaries, verified SHA-256 digests, and reproducible replay command.

All scripts under `closure/` are repo-portable, run read-only against `unit-distance-cutoff/` with `PYTHONDONTWRITEBYTECODE=1` and `python3 -B`, and require `< 2 GB` RAM unless noted.

---

## 1. Summary Matrix by Shard

| Shard Directory | Domain | Status | Files | Headline Verified Artifact (SHA-256 Prefix) | One-Sided `RW` Bound | Open Proof Assump. (Post-Cut) |
|---|---|---|---:|---|---|---:|
| `closure/r1_replay/` | Independent R1 (`B1-03`) replay & PR-rank audit | **CLOSED** | 9 | `71308ec2f3ac7f90...` (`G_raw -> exists u I(u)`) | $< 2^{980}$ (flat $< 2^{982}$) | 0 |
| `closure/r2_b6_cap_rows/` | R2 / B6 compiled cap rows & optimizer carriers (Phases 1–23) | **OPEN** (signed optimizer retention, `N2`/consumer, bounded deduction) | 80+ | Phases 22–23 (`bde4bf44`, `3700f2a6`): `163/163` zero-shadowing `W2` + `11/11` module audit (`0/11,592` failures) + `4` `98012ccd` certified `RWProof` ports (`40.52B < 2^36`) | $< 2^{608}$ (prov.) | 0 (conditional on exposed source clauses) |
| `closure/r2_swap_contraction/` | R2 old `Good` orthogonality, swap, Gram & projection moments (Phases 1–3) | **OPEN** (per-scale cell law & same-$W$ persistence) | 9 | Phase 3 `P3-5`: `c8a18f897d0ccab0...` (into `34a974e4`) | $< 2^{696}$ | 0 (conditional on exposed premises) |
| `closure/r2_compiled_successor/` | R2 compiled `successor_bit` simulation & 21 Tag-7 call sites (Phases 1–5) | **OPEN** (selector body `PC 262887 -> 323675` & non-Tag-7 tags) | 97 | Phase 5 `tag7-frontend-all-21-calls`: `291347857ea02c2d...` | $< 2^{789}$ local (`< 2^{644}` handoff) | 0 (42/42 call sites discharged) |
| `closure/r2_compiled_rect/` | R2 rectangle-witness outer program (`scale_simple`, `C_op`, `R_op`) | **OPEN** (upstream `T_proj` analytic calibration) | 17 | `r2-rectangle-operator-outer-correctness`: `1022b5e402566b02...` | $< 2^{621}$ | 0 (conditional on `meet_law` & `T_proj`) |
| `closure/r2_evaluator_induction/` | R2 outer polynomial trace & truth-path contact | **OPEN** (analytic contact supplier) | 7 | `t4_outer_polynomial_truth_path_contact`: `0e9ea552d1df22aa...` | $< 2^{615}$ | 0 |
| `closure/r2_joining_pairing/` | R2 bilinear pairing, tag-9 cut & `b0a3e1fb` actual MP (Phases 1–3B) | **OPEN** (selected-law projection loss) | 14 | Phase 3B `B2`: `34a974e42003d647...` / `B3`: `dddc8f0818ab9a9f...` | $< 2^{696}$ | 0 |
| `closure/r2_clipping/` | R2 polynomial clipping & $2^{-k-3}$ uniform error transfer | **OPEN** (analytic cap/contact inputs) | 3 | `prove_r2_clipping_and_error.py` (`6` closed PA deductions) | native PA audited | 0 |
| `closure/e11_spindle_cut/` | E11-05 spindle cut, survey banks & rendered-midpoint chain (Phases 1–17) | **OPEN** (`OBS-1` independent, `15de5e55`, `705cd881`, `0b401570`, `c6b4e533`, `98012ccd` bounded geometric derivation) | 95+ | Phase 17 (`786cce60`): consumed `b5206dc1` (all `19` words bound) + live pure-PA 6-clause rank-30 splice `f280c891` + `noShadowingNNF=True` | $< 2^{964}$ (prov.) | 0 (`19` words bound; open upstream premises) |
| `closure/e11_edge_defects/` | E11-05 all 11 squared unit-length defect bounds & `d51a24d4` enclosures | **CLOSED** (local arithmetic bridge) | 5 | `theorem_c2`: `fac0a159271292eb...`, `theorem_b`: `ce4d946a56194ac2...` | $< 2^{599}$ | 0 |
| `closure/e11_placement/` | E11-05 same-palette covers, `E3-02` & `E5-B1` (`1/64`) resolution | **OPEN** (upstream geometric avoidance) | 8 | `same_palette_covers` (`ca6fde52...`) + `phase2_analytic` (`0b577845...`) | native PA audited | 0 |
| `closure/protocol_c_lean/` | Protocol C Lean `v4.30.0-rc2` formalization (`133` TB-A `Init`-only + `26` TB-B Mathlib + `ProtocolC.lean` = `160` Lean files, `verify_lean_suite.py`) | **100% LIVE AUDITED (`PB-GATE-08..25`: `159/159` live = `12,290` filtered `.thmInfo`s, `0` pending; Fable Stage 1 `ACCEPT` at `c406de11`!)** (open: final closed R2/E11 endpoint compilation into `exists_u_I_form`) | 235+ | `159` pushed `ProtocolC/*.lean` + `ProtocolC.lean` = `160` files (`224,197`L, `8,546` decls; 51-module Stage 1 closure `1ade7b37...` accepted by Fable) | Kernel-checked (`PA-01` + `PA-02a` `n(3)`) | `0` open contracts on Mathlib bridge (conditional on `p`) |
| `closure/protocol_b_release/` | Edition 2 Protocol B blind audit (`PB-M1`), assembled review (`PB-M2`), hardened 3-tree release auditor (`14/14` Gate B bypasses + `set_option` allowlist + `FABLE-015` multi-`open` + Gate C PDF refs + kernel-typed Gate D `FABLE-012`), `55/55` unit tests, archived Fable Stage 1 `ACCEPT` (`reviews/fable_stage1_verdict.json` + `verdict_provenance.json`), `PB_GATE25_2030Z_CONSOLIDATED_READINESS_LEDGER.md`, TB-A/TB-B certificates & staged CI templates (`PB-GATE-01..25`) | **DETERMINISTIC GATES GREEN + STAGE 1 `ACCEPT`** (`A1/A2/B/C PASS`, `55/55` unit tests, `159/159` live = `12,290` filtered `.thmInfo`s, `21/21` manifest on 3-pass `68`-page `main.pdf`; `STRICT_EXIT=2` with `4` Gate D blockers) | 56+ | `PB-GATE-01..25` + `reviews/fable_stage1_verdict.json` (`98c75f4a...`) + `test_gate_b_and_d_hardening.py` (`30/30`) + `test_a2_getter_ast_portability.py` (`6/6`) + `test_protocol_b_ci_scripts.py` (`19/19`) | Governance / CI | Tracks `FABLE-001..015`, `C-01..C-33` |

---

## 2. Detailed Per-Shard Artifact Tables & Replay Commands

### 2.1 `closure/r1_replay/` — Closed R1 (`B1-03`) Independent Replay & PR-Rank Audit

- **Target formula:** `G_raw -> exists u I(u)` (`1,024,870` ASCII symbols, `0` free variables, `0` unencoded PR symbols, SHA-256 `71308ec2f3ac7f90602bbd8c28135ae4979e1ab1a3f1f9226b9b3f47587cae55`).
- **Pinned upstream JSON SHA-256s verified verbatim:**
  - `tree3-raw-possible-all-axes-closed-price.json`: `822b65c914b6810610b1754f2b256ef392deec295ed7a7a8d36243b41357b15e` (`1,514,856,505,084` sequents)
  - `tree3-r1-audited-axis-price.json`: `ec58b359f31238793aff43fa4b218ee9c4eb6f9683adf53d7af350253f689825` (`1,395,094,174,083` sequents)
  - `tree3-r1-closed-raw-g-to-a1-head.json`: `7639fced319a454084f934d142addef40584c518c68c1ffdfd2719a94208ef2a`
  - `tree3-r1-closed-raw-g-to-a1-price.json`: `05d2b53c119c54c40767404a06ecd75c43885162531b3503f383cd3f9a7f3ac6` (`2,909,950,679,170` total sequents, $C = 210{,}715$, $W = 317{,}387{,}904{,}931{,}840$, ordered $< 2^{154}$, RW $< 2^{980}$, flat $< 2^{982}$).
- **Audited PR rank:** `87` (`graph_name` predicate max across 945/954/969/993/1,087-column catalogues; bare PR function max `85`; 0 references to exploratory `tree3-r1-original-*` across 1,511 modules).
- **Replay:**
  ```sh
  PYTHONDONTWRITEBYTECODE=1 python3 -B closure/r1_replay/run_rollup_and_audit.py
  PYTHONDONTWRITEBYTECODE=1 python3 -B closure/r1_replay/audit_r1_pr_ranks_fast.py
  ```

### 2.2 `closure/r2_b6_cap_rows/` — R2 / B6 Compiled Cap Rows & Optimizer Carriers (Phases 1–17)

| Phase | Script | Receipt JSON | Headline Verified Theorem / Audit | SHA-256 (16) | Composed `RW` |
|---|---|---|---|---|---:|
| 1 | `prove_b6_all_event_cap_rows.py` | `r2_b6_cap_rows_receipt.json` | All-event cap rows & `open_average_bounds` on $W$ (`753d2a0f...`) | `753d2a0f928aa77e` (ref) | $< 2^{600}$ |
| 2 | `prove_b6_on_W_row_identification.py` | `r2_b6_on_W_identification_receipt.json` | Native PA `Tree3CapRowBernstein` & on-$W$ row identification | see receipt | native PA |
| 3 | `prove_b6_raw_pr_prefix_original_reads.py` | `r2_b6_raw_pr_prefix_original_reads_receipt.json` | Raw PR prefix bounds (`Q1`–`Q4`) from compiled reads | `540c1696d4fbbe9b` (ref) | $< 2^{502}$ |
| 4 | `prove_b6_packed_field_and_multiaxis_sum.py` | `r2_b6_packed_field_and_multiaxis_sum_receipt.json` | Packed field & dual-cut closure (`R1a`–`R4`) rejecting `Tree3SplitMassCounterexample` | see receipt | native PA |
| 4B | `prove_b6_two_sided_strict_cut_mp.py` | `r2_b6_two_sided_strict_cut_mp_receipt.json` | 7-head pure MP dual strict-cut bridge (`96` wrapper lines) | see receipt | $< 2^{551}$ |
| 5 | `prove_b6_small_depth_dispatch_matching.py` | `r2_b6_small_depth_dispatch_matching_receipt.json` | Small-depth dispatch matching (`D1`–`D4`) into `2bc122ef` | see receipt | $< 2^{551}$ |
| 6 | `prove_b6_physical_packed_row_native_pricing.py` | `r2_b6_physical_packed_row_native_pricing_receipt.json` | 8-head MP physical prefix agreement (`111` lines) | `2bf308c835d6c52b` | $< 2^{562}$ |
| 7 | `prove_b6_score_raw_prefix_reader_bridge.py` | `r2_b6_score_raw_prefix_reader_receipt.json` | 13-head MP bridge for `Tree3CapScoreRaw` (`2,065` lines) | `9802f94ae020fff3` | $< 2^{566}$ |
| 7B | `prove_b6_normalized_persistence_and_individual_discharge.py` | `r2_b6_normalized_persistence_and_individual_discharge_receipt.json` | `G1` (`4,974` lines, ZERO `sh' <= sh`) + 13-head MP `G2` (`individual` discharged) | `40eb31cffae2d698` / `5f4e8f224dd68018` | $< 2^{480}$ / $< 2^{566}$ |
| 8 | `prove_b6_dispatched_rank_interpretation_and_word_match.py` | `r2_b6_dispatched_rank_interpretation_and_word_match_receipt.json` | 15-head MP `H2`: per-branch calibration & `rank_affine` discharge (`234` lines) | `6137f6cc63e7fe10` | $< 2^{581}$ |
| 9 | `prove_b6_dispatched_open_iff_and_gram_digits.py` | `r2_b6_dispatched_open_iff_and_gram_digits_receipt.json` | 20-head MP `I3`: cap arithmetic & dispatched digit selection (`208` lines) | `b6ef7fd15bb90a19` | $< 2^{581}$ |
| 10 | `prove_b6_pr_bank_coherence_80479dd4.py` | `r2_b6_pr_bank_coherence_80479dd4_receipt.json` | 23-head MP `J2`: PR bank coherence `80479dd4` discharge (`184` lines) | `73abcf57a0f185c2` | $< 2^{581}$ |
| 11 | `prove_b6_v0_score_bank_12eq_attachment.py` | `r2_b6_v0_score_bank_12eq_attachment_receipt.json` | 26-head MP `K2`: `V0` score-bank 12-equation inventory & attachment (`2,698` lines) | see receipt | $< 2^{581}$ |
| 12 | `prove_b6_single_carrier_v_ext_witness_f8d5f8fa.py` | `r2_b6_single_carrier_v_ext_witness_f8d5f8fa_receipt.json` | 31-head MP `L2`: single-carrier `V_ext` witness eliminating `f8d5f8fa` (`1,913` lines) | `0cada2b5412b3db8` | $< 2^{581}$ |
| 13 | `prove_b6_base_v0_106_107_195_discharge.py` | `r2_b6_base_v0_106_107_195_discharge_receipt.json` | 35-head MP `M2`: discharges `3e25edd0` (`106/107/195`) preserving 74 cols (`661` lines) | `5ad97c45a3dc5e57` | $< 2^{581}$ |
| 14 | `audit_b6_ec53ddab_196_199_interface_map.py` | `r2_b6_ec53ddab_196_199_interface_map.json` | Exact interface map of `ec53ddab` (`196..199`) against `62010ba0` | audit JSON | — |
| 15 | `prove_b6_consume_a2c42d9b_and_expose_107_195.py` | `r2_b6_consume_a2c42d9b_and_expose_107_195_receipt.json` | 36-head MP `N2`: consumes Astra `a2c42d9b` receiver & exposes `107`/`195` (`855` lines) | `9c516e4e52160e8f` | $< 2^{602}$ |
| 16 | `prove_b6_ranks_106_156_upstream_model.py` | `r2_b6_ranks_106_156_upstream_model_receipt.json` | `P1` (`3f040b50...`, `< 2^311`) + 37-head MP `P2`: splices upstream `O[106, 156]` into `N2` | `ccd26f752756f889` | $< 2^{602}$ |
| 17 | `prove_b6_extend_reconnect_4cols_84_110_177_187.py` | `r2_b6_extend_reconnect_4cols_receipt.json` | `Q1` (`6ae53d3b...`, `< 2^301`) + 38-head MP `Q2`: authentic `{110, 177}` on `C`, totality-only `84`, conditional `187` | `d812e55e11da8960` | $< 2^{602}$ |

- **Replay (latest phase):**
  ```sh
  PYTHONDONTWRITEBYTECODE=1 python3 -B closure/r2_b6_cap_rows/prove_b6_extend_reconnect_4cols_84_110_177_187.py
  ```

### 2.3 `closure/r2_swap_contraction/` — Old `Good` Orthogonality, Swap & Projection Moments (Phases 1–3)

- **Phase 1 (`prove_r2_orthogonality_and_swap.py`):** Old `Good` orthogonality, cylinder splitting, parallelogram identity, Cauchy modulus, and cuts into `df9da2d3`, `C5`, `C9`.
- **Phase 2 (`prove_r2_good_semantic_bridge.py`):** Closed finite-partition orthogonality theorem (`57cc3bf36d10b20b...`, `K*u <= W*D^2`, `< 2^476`).
- **Phase 3 (`prove_r2_same_W_gram_and_old_projection_bridge.py`, `r2_same_W_gram_and_old_projection_receipt.json`):**
  - 6 closed pure-PA cores (`B4` `50032234...` `< 2^326`, `P3-1a` `6c131c92...` `< 2^443`, `P3-1b` `7b2f4fdd...` `< 2^436`, `P3-2a` `6c1f3956...` `< 2^424`, `P3-2b` `cebd2b83...` `< 2^422`, `P3-2c` `6466b7d8...` `< 2^424`), each `< 5,000` native lines and full `rw_bar.audit`.
  - 3 actual-MP cuts: `P3-3` (`2b48a9fe...`, `< 2^528`), `P3-4` (`7a70ac09...`, `< 2^535`), `P3-5` (`c8a18f89...`, `< 2^696`, directly feeding `34a974e4` -> `b0a3e1fb`).
- **Replay:**
  ```sh
  PYTHONDONTWRITEBYTECODE=1 python3 -B closure/r2_swap_contraction/prove_r2_same_W_gram_and_old_projection_bridge.py
  ```

### 2.4 `closure/r2_compiled_successor/` — Compiled `successor_bit` Simulation & 21 Tag-7 Call Sites (Phases 1–5)

- **49 independently replayed native `Deduction` heads** (`10` Phase 1 + `3` Phase 2 + `11` Phase 3 + `11` Phase 4 + `14` Phase 5), verified by `verify_all_heads.py`.
- **Phase 5 highlights (`tag7_frontend_arithmetic_routines_deduction.py`, `tag7_frontend_21_calls_and_handoff_deduction.py`):**
  - 6 standalone `successor_bit` arithmetic routines on the `323,806`-row machine (`a1d90314...`): `neq-diagonal` (`e074a2ae...`, `< 2^604`), `nmul` (`fe6d09bc...`, `< 2^645`), `pairing` (`f679127f...`, `< 2^722`), `left` (`2cde8331...`, `< 2^673`), `right` (`1963bff5...`, `< 2^682`), `height` (`03c1487c...`, `< 2^728`).
  - Full 21-call-site (`42/42` mode obligations) attachment onto `5aba6e80...`: `tag7-frontend-all-21-calls-head.json` (`291347857ea02c2d...`, `< 2^789` local).
  - Certified handoff `PC 323675 -> PC 234564` into Phase 4 `a2e5788f...`: `tag7-pc323675-to-pc234564-handoff-head.json` (`c91fee612d192a8f...`, `< 2^585` local, `< 2^644` composed).
- **Replay:**
  ```sh
  PYTHONDONTWRITEBYTECODE=1 python3 -B closure/r2_compiled_successor/verify_all_heads.py
  ```

### 2.5 `closure/r2_compiled_rect/`, `r2_evaluator_induction/`, `r2_joining_pairing/`, `r2_clipping/`

- **`closure/r2_compiled_rect/`** (5 native `Deduction` modules for the `172,455`-row `rectangle_operator` outer program `1860b2bb...`, `0` open assumptions):
  - `r2-rect-outer-algebra`: `aed22869ecf66d2e...` (`19,372` lines, `< 2^490`; core `64124895...` `rw_bar.audit`-verified: `2,910,367` unshared nodes)
  - `r2-scale-simple-scan`: `34f76ec2e435021f...` (`4,292` lines, `< 2^565`)
  - `r2-scale-simple-value`: `8521cd091fe921a2...` (`37,832` lines, `< 2^558`)
  - `r2-rectangle-operator-outer-scan`: `2aa5da67e047c73f...` (`5,529` lines, `< 2^612`, verbatim `I/O/A/S` match with `cfccadecd182...` & `728820df47...`)
  - `r2-rectangle-operator-outer-correctness`: `1022b5e402566b02...` (`15,329` lines, `< 2^621`, exact equivalence with psd_pairs `c203a88468...`)
  - Replay: `PYTHONDONTWRITEBYTECODE=1 python3 -B closure/r2_compiled_rect/verify_r2_rectangle_operator_outer.py`
- **`closure/r2_evaluator_induction/`**: `t1` (`9de543b9...`, `< 2^596`), `t2` (`c0b6540c...`, `< 2^596`), `t3` (`0068f848...`), `t4` (`0e9ea552...`, `< 2^615`).
  - Replay: `PYTHONDONTWRITEBYTECODE=1 python3 -B closure/r2_evaluator_induction/prove_r2_outer_polynomial_trace.py`
- **`closure/r2_joining_pairing/`**: Phase 3B actual MP consumer `B1` (`3a3c1bb2...`, `< 2^433`), `B2` (`34a974e4...`, `< 2^696`), `B3` (`dddc8f08...`, `< 2^696`) into `b0a3e1fb...`.
  - Replay: `PYTHONDONTWRITEBYTECODE=1 python3 -B closure/r2_joining_pairing/prove_r2_b0a3e1fb_actual_mp_specialization.py`
- **`closure/r2_clipping/`**: 6 closed native PA clipping & $2^{-k-3}$ uniform error transfer deductions (`prove_r2_clipping_and_error.py`).

### 2.6 `closure/e11_spindle_cut/` (Phases 1–11), `e11_edge_defects/`, & `e11_placement/`

| Phase | Script (`closure/e11_spindle_cut/`) | Receipt JSON | Headline Verified Result | Target SHA-256 (16) | Composed `RW` |
|---|---|---|---|---|---:|
| 1 | `verify_487ca603_common_path_cut.py`, `bind_79e37ba0_to_upstream_hxc.py`, `prove_e11_coded_real_to_labels_cut.py` | `receipt_487ca603_verification.json`, `receipt_79e37ba0_hxc_binding.json`, `receipt_e11_spindle_cut.json` | Independent verification of `487ca603...` (`< 2^554`) & upstream `(H, x, c)` binding of `79e37ba0...` | `6f7e0860893cb160` | $< 2^{554}$ / native |
| 2 | `prove_e11_directional_and_rectangle_records.py` | `receipt_phase2_directional_and_rectangles.json` | 28 directional comparisons -> 14 sector labels & finite rectangle records | see receipt | native PA |
| 3 | `prove_e11_charge_sum_and_translation_cover.py` | `e11_charge_sum_and_translation_cover_receipt.json` | Same-centre charge sum (`350 + 349 + 32 <= 731`), surviving centre & Astra cuts (`P3-1a`..`P3-4`) | `ecca3724ee33fc42` (`P3-2`) | $< 2^{699}$ / $< 2^{964}$ |
| 4 | `prove_e11_survey_midpoint_exceptional_counter.py` | `e11_survey_midpoint_exceptional_counter_receipt.json` | 8-cut rendered-midpoint exceptional counter (`7ea9d68d` + `4ae7a5d9`, `P4-1`..`P4-5`) | `dc851dfeae9dbb12` (`P4-1`) | $< 2^{964}$ |
| 5 | `prove_e11_rounded_survey_3bee8883_cut.py` | `e11_rounded_survey_3bee8883_cut_receipt.json` | Direct `3bee8883` rounded-survey 10-cut into `P3-2` & Phase 4 | `c0f545309a83ab93` (`P5-1`) | $< 2^{964}$ |
| 6 | `prove_e11_image_and_truth_table_cut.py` | `e11_image_and_truth_table_cut_receipt.json` | Eliminates `image` (`e1695d3d`, `P6-1`) & 18-flag `truth` (`fcc9179e`, `P6-2`) + relaxed bucket `P6-4` (`3e1750f7...`) | `55cfaf9238f95b65` / `9057e82bf840b520` | $< 2^{585}$ / $< 2^{964}$ |
| 7 | `prove_e11_canonical_survey_bank_witness.py` | `e11_canonical_survey_bank_witness_receipt.json` | Disjoint `V(30)` canonical survey-bank witness eliminating all `187/187` `stock_survey` clauses (`P7-1`, `P7-2`) | `9ae4a49cf5156b02` (`P7-2`) | $< 2^{606}$ |
| 8 | `prove_e11_shared_bucket_f0f1e5c0_join.py` | `e11_shared_bucket_f0f1e5c0_join_receipt.json` | `P8-0` empty `Bad_sep` (`56d8d14b...`) + `P8-1b` all `189/189` bank clauses + 13-cut `P8-2` (`eb96edc1...`) | `eb96edc1e5b8de63` (`P8-2`) | $< 2^{623}$ / $< 2^{964}$ |
| 9 | `prove_e11_side_match_and_birth_join.py` | `e11_side_match_and_birth_join_receipt.json` | 16-cut physical side-match (`4a7d6eed`) & D4 birth-counter join (`P9-1` `ecd1c75f...`, `P9-2`) | `ecd1c75f7777af3f` (`P9-1`) | $< 2^{964}$ |
| 10 | `prove_e11_seam2_bank_and_guards_join.py` | `e11_seam2_bank_and_guards_join_receipt.json` | `P10-1` (`fc45c545...`, `< 2^381`), 5-cut `P10-1b` (`c549f94c...`, `< 2^706`), 17-cut `P10-2` (`68b3c3f7...`) & `P10-2b` (`f0694ddc...`) discharging `5/6` `st_guards` | `68b3c3f79417a6bc` / `f0694ddc1f4b0560` | $< 2^{964}$ |
| 11 | `prove_e11_st_guard1_and_stage_selection.py` (`514ba103`) | `e11_st_guard1_and_stage_selection_receipt.json` | `P11-1` (`5d4df705...`, `1,383L`, `< 2^404`) + 18-cut `P11-2` / `P11-2b`: **eliminates all `6/6` `st_guards`** & isolates endogenous `OBS-1` (`V12`-func) | `5d4df705...` (`P11-1`) | $< 2^{964}$ |

- **`closure/e11_edge_defects/`**: `prove_e11_eleven_edge_defects.py` (`core_five_classes_strict` `69904eef...`, `theorem_a` `a68f6212...`, `theorem_b` `ce4d946a...`) and `prove_d51a24d4_to_public_enclosures.py` (`theorem_c1` `75a16476...`, `theorem_c2` `fac0a159...`, $< 2^{599}$).
- **`closure/e11_placement/`**: `prove_same_palette_trace_covers.py` (`1a..1d`), `prove_binary_separation_and_e5_audit.py` (`2a..2d`, resolving `E3-02` & `E5-B1` `1/64` separation), `prove_e3_e5_analytic_obligations.py` (`2p_a1..2p_c2`).
- **Replay (latest E11 phase):**
  ```sh
  PYTHONDONTWRITEBYTECODE=1 python3 -B closure/e11_spindle_cut/prove_e11_st_guard1_and_stage_selection.py
  ```

### 2.7 `closure/protocol_c_lean/` — Lean `v4.30.0-rc2` Protocol C Formalization (`159` Pushed `ProtocolC/*.lean` + `ProtocolC.lean` = `160` Lean Files, `224,197` Lines, `12,290` Filtered `.thmInfo`s)

Zero `sorry`, zero `native_decide` (`Lean.ofReduceBool`), zero `+native`, zero `unsafe`, zero project-specific axioms (`100%` clean across hardened Gate B static/statement-hash audit, `PB-GATE-08`–`PB-GATE-25` live `.lake` `Lean.collectAxioms` certificates via `verify_lean_suite.py::check_module_axioms` [`!name.isInternal && !isPrivateName name` `.thmInfo` filter] covering **`100%` (`159 / 159`) pushed modules = `12,290` filtered `.thmInfo` declarations** with **`0` pending**, and `native_decide_audit/`; Astra's `a4203bcf` exact-candidate sweep on `c406de11` audited `57,311` constants / `39,378` theorems and matched `11,702` filtered `.thmInfo`s exactly with `0` unexpected axioms). Explicitly partitioned into **Trust Boundary A (`133` pushed pure-`Init` modules)** and **Trust Boundary B (`26` pushed `Mathlib` modules + `ProtocolC.lean` = `27` files)** — dynamically discovered, verified acyclic (`0` import cycles), and sequentially auditable via `closure/protocol_c_lean/verify_lean_suite.py`.

> **Landmark Zero-Contract Bridge & Remaining Scope (`closure_CORRECTIONS.md` C-12..C-33):** **`A2Discharged`** (`252`k), **`UnconditionalCutDAGToTree3`** (`23`k), **`UnconditionalMathlibEndToEnd`** (`9`k — passed Fable Stage 1 Lean bridge review with zero defects; independently internal cross-checked by Astra `codex/transfer-20261206` `0066b0c3` `0774cd65...`), **`UnconditionalAlphaCutDAGMathlib`** (`10`k), and **`AlgebraicPlaneSubgraphCorollary`** (`3`k, `chi(A^2) in {6,7}`) close the entire extraction + Mathlib bridge with **ZERO open contracts** (conditional on supplying closed proof object `p`). `D4Geometry221ClausesRW` (`60`k) is a combinator budget (`221/221` index match), and `E8BareSquareNoPathRW` (`85`k) places `square => exists 10 geometry witnesses` in its antecedent (arithmetic closure only). Final closed R2/E11 endpoint compilation into `exists_u_I_form` and Fable Stage 1 retest / Stage 2 outside review remain **OPEN**.

#### Complete `160`-File Protocol C Lean SHA-256 & Role Catalog (`133` TB-A + `27` TB-B, `224,197` Lines, `as_of = 07568cd1 + PB-GATE-25`)

| # | File (`closure/protocol_c_lean/`) | Trust Boundary | Lines | Filtered `.thmInfo` | SHA-256 (16-hex) | Verified Role |
|---:|---|---|---:|---:|---|---|
| 1 | `ProtocolC/A1Decoder.lean` | TB-B (`Mathlib`) | 1,622 | 30 | `acabe85c8c2a891f` | Direct-witness `I(u)` algebraic graph decoder soundness (`chi=6`) |
| 2 | `ProtocolC/A2ControlledDescent.lean` | TB-A (`Init`) | 4,052 | 581 | `741de8f9be5efaa4` | Veblen `< phi_2(0)` WF, Buchholz `H0->H1->H2` cut-rank drop |
| 3 | `ProtocolC/A2Discharged.lean` | TB-A (`Init`) | 5,709 | 252 | `8ada698106c8c7e7` | **100% pure-`Init` discharge of `A2BoundedRankDescentContract` (`252`k LIVE, `0` open contracts!)** |
| 4 | `ProtocolC/A2LifetimeRank28.lean` | TB-A (`Init`) | 3,210 | 355 | `6b51babcfaea4632` | Gallier tree reflection & exact PR rank-28/285 table |
| 5 | `ProtocolC/A4LemmaPool.lean` | TB-A (`Init`) | 417 | 44 | `971c54a2490292a0` | 25-group A4 lemma pool pricing & accounting |
| 6 | `ProtocolC/ATR0Calibration.lean` | TB-A (`Init`) | 971 | 216 | `6cbe6935d64aeffe` | Constructive subsystems, omega-jump hierarchy, C8 & 99-node ledger |
| 7 | `ProtocolC/AlgebraicPlaneAndPolynomialArith.lean` | TB-A (`Init`) | 1,197 | 108 | `712fe8875d7408ae` | Integer polynomial/CRT/algebraic-plane constructive arithmetic |
| 8 | `ProtocolC/AlgebraicPlaneSubgraphCorollary.lean` | TB-B (`Mathlib`) | 136 | 3 | `79021e82aca97539` | Zero-contract `A^2` bounded-complexity algebraic subplane `chi(A^2) in {6,7}` |
| 9 | `ProtocolC/AlgebraicRootSeparationArith.lean` | TB-A (`Init`) | 1,141 | 52 | `785ca58d79ff86c0` | Cauchy root bound, Liouville `RatQ` separation & `T=(4h)^(10m^4)` gap |
| 10 | `ProtocolC/AlgebraicUnitDistanceCertificate.lean` | TB-A (`Init`) | 1,400 | 62 | `eb3da164632a3a75` | `edgeNearbyRel < 1/T`, `Q(sqrt3,sqrt11)` Moser/Golomb & `SO(2,Q)` |
| 11 | `ProtocolC/AlphaInteropRegression3280.lean` | TB-A (`Init`) | 436 | 32 | `b9e6cb4d50a3811d` | Abbreviated operand-`3280` 3-context alpha-interop fixture |
| 12 | `ProtocolC/AlphaNormProofLifting.lean` | TB-A (`Init`) | 2,120 | 279 | `3eda363e2ebea404` | Decidable `AlphaEquiv`, `canonAlphaNormNNF` & `RWProof` cut-gluing |
| 13 | `ProtocolC/AlphaNormalizationNoShadow.lean` | TB-A (`Init`) | 820 | 144 | `e29424de05f8c629` | Capture-avoiding binder alpha-normalizer (`noShadowingNNF`) |
| 14 | `ProtocolC/AlphaRemediatedShardCompilation.lean` | TB-A (`Init`) | 1,025 | 49 | `d069518be30b1d10` | Capture-avoiding alpha-remediation + 1-cut bridge (`P3-1c`, `e11_r2_cross_cut_dag`, `v906`) |
| 15 | `ProtocolC/ArithmeticalComprehensionAndInduction.lean` | TB-A (`Init`) | 1,889 | 147 | `6e73f39d9fbc8843` | `ACA_0` comprehension, induction & Kleene normal form (`147`k) |
| 16 | `ProtocolC/AuditManifestCert.lean` | TB-A (`Init`) | 492 | 43 | `f77b777de2a92517` | Protocol C release-manifest & witness fingerprint certificates |
| 17 | `ProtocolC/B4GramPSDArithmetic.lean` | TB-A (`Init`) | 806 | 63 | `980849a981e989e3` | Constructive B4 Gram PSD, Cauchy-Schwarz & `L^2` orthogonality |
| 18 | `ProtocolC/BesselInequalityAndGridRecoverySTD.lean` | TB-B (`Mathlib`) | 690 | 13 | `bf3efd3377b36cd1` | 2D grid ordinary recovery, `L^2` trig orthogonality & Bessel |
| 19 | `ProtocolC/BlockBadTreeEncoding.lean` | TB-A (`Init`) | 1,685 | 139 | `fa63b3380f9d74e6` | Block-bad sequences (`n(1)=3, n(2)=11`), Ackermann & guarded trees |
| 20 | `ProtocolC/BochnerAndPositiveDefiniteSTD.lean` | TB-B (`Mathlib`) | 365 | 17 | `524da56975060faf` | Positive-definite kernels & Bochner/Herglotz spectral bounds |
| 21 | `ProtocolC/C1C9ArithmeticBounds.lean` | TB-A (`Init`) | 509 | 59 | `eedc945d2a1e3a1d` | B4-B6, C1-C9 Gaussian/Chebyshev/Machin & D1-D4 exact Q bounds |
| 22 | `ProtocolC/CalculusConversion.lean` | TB-A (`Init`) | 1,270 | 231 | `19959423ddd228ae` | Eq. (1.2) sequent-to-RW calculus conversion bounds |
| 23 | `ProtocolC/CanonicalBinderCompression.lean` | TB-A (`Init`) | 534 | 33 | `f9ce6c7e9b33b01b` | Dense `canonAlphaNorm` capping unary `nnfLen` by AST size |
| 24 | `ProtocolC/CantorNormalFormAndHardyArith.lean` | TB-A (`Init`) | 1,713 | 124 | `e0cb30c8e84a32f3` | Constructive `< eps0` CNF arithmetic, Hessenberg sum & Hardy |
| 25 | `ProtocolC/CertifiedCanonBridgeShards.lean` | TB-A (`Init`) | 326 | 5 | `0684f4786f34915b` | 14 live `checkDomain` `RWProof` canonical bridge shards |
| 26 | `ProtocolC/CertifiedShardCompilation.lean` | TB-A (`Init`) | 2,644 | 74 | `14c6d6e7d7095ae8` | `O(N log N)` DP `analyzeDed` + live shard/`CutDAG` `RWProof` `< tower 5` |
| 27 | `ProtocolC/ChebyshevAndFejerApproxSTD.lean` | TB-B (`Mathlib`) | 412 | 20 | `608f3a6573aee7bb` | Mathlib Chebyshev polynomials & Fejer uniform approximation |
| 28 | `ProtocolC/ChebyshevAndWalshFourierArith.lean` | TB-A (`Init`) | 1,499 | 114 | `9b877fd6e01aefdc` | Integer Chebyshev, multi-angle trig, Fejer nonneg & WHT Parseval |
| 29 | `ProtocolC/CheckDedNoShadowBridge.lean` | TB-A (`Init`) | 2,858 | 157 | `cfc361e105a3e455` | Fast `BTree` reflected `checkLinesNoShadow -> noShadowDed` & `v52`/`v906` tests |
| 30 | `ProtocolC/CombStartup.lean` | TB-A (`Init`) | 2,073 | 137 | `39ca6b23e3b05ab5` | 14-starter + 5-comb prefix & all-1 guarded-tree padding (`0` axioms) |
| 31 | `ProtocolC/CompiledE11CommonCentreWindowChargeRW.lean` | TB-A (`Init`) | 2,837 | 41 | `6269eed7f0093ee7` | 609ed0e6 E11 C1-C12 common-centre window charge `CertRW < 2^27` (`41`k) |
| 32 | `ProtocolC/CompiledE11CoreShardsRW.lean` | TB-A (`Init`) | 1,480 | 23 | `01e56c11746704ee` | Real E11 cores (`P14-1`/`P15-1`/`P16-1`/`P17-1`) live-compiled to `RWProof < tower 5` (113th file) |
| 33 | `ProtocolC/CompiledE11EarlierCoresRW.lean` | TB-A (`Init`) | 1,109 | 26 | `1bd968c0f41bf42b` | Real E11 `P5-1`/`P3-4`/`P4-5` + alpha-remediated `P5-3` compiled `< tower 5` |
| 34 | `ProtocolC/CompiledE11FixedDepthS2aConsumerRW.lean` | TB-A (`Init`) | 1,309 | 46 | `59c56c052d57d10d` | E11 fixed-depth S2a consumer `CertRW` (`46`k) |
| 35 | `ProtocolC/CompiledE11RasterScanAccumRW.lean` | TB-A (`Init`) | 2,419 | 33 | `b372d241c42ce06e` | E11 N3: 13 PA/scan/from_layer laws compiled `< 2^26` (`33`k) |
| 36 | `ProtocolC/CompiledE11SpernerSpatialTripleRW.lean` | TB-A (`Init`) | 2,637 | 38 | `c5696019221880b5` | b3d7ff44 17/17 pinned Sperner spatial triple `CertRW` (`rwLen=4.56M < 2^23`, 160th file) |
| 37 | `ProtocolC/CompiledR2C1OriginalRotationCoverRW.lean` | TB-A (`Init`) | 998 | 10 | `312b2dd36db3264b` | b3d7ff44 9 C1 original rotation-cover Gram laws `CertRW` (`rwLen=3.77M < 2^22`) |
| 38 | `ProtocolC/CompiledR2C6ExactWinningAddressesRW.lean` | TB-A (`Init`) | 1,169 | 12 | `4d21b96480c96163` | a889fab7/96463d6e/5f96bb0c exact C6 winning addresses `CertRW < 2^22` |
| 39 | `ProtocolC/CompiledR2C6SignedWeightAndOrdinaryMassRW.lean` | TB-A (`Init`) | 1,370 | 30 | `66a60473f38307d4` | 897a9991 10 PA signed-weight & ordinary-mass laws `< 2^24` (`30`k) |
| 40 | `ProtocolC/CompiledR2CoreShardsRW.lean` | TB-A (`Init`) | 805 | 30 | `c3f859bba5d00d8d` | Real R2 cores (`U1f < 2^89`, `V1a < 2^112`, `W1a < 2^122`) live-compiled to `RWProof < tower 5` |
| 41 | `ProtocolC/CompiledR2CoreU1eRW.lean` | TB-A (`Init`) | 1,032 | 10 | `30c487dc032d9b3e` | Real R2 core `U1e` live-compiled to literal `checkDomain` `RWProof < 2^114` |
| 42 | `ProtocolC/CompiledR2HistoryAndGuardsRW.lean` | TB-A (`Init`) | 5,616 | 32 | `d681e840c184eb59` | Real R2 `V1b`+`U1b`+`U1c` (`1,915` native lines) compiled to `RWProof < tower 5` |
| 43 | `ProtocolC/CompiledR2PRTemplatesRW.lean` | TB-A (`Init`) | 1,221 | 50 | `e4e62a5fa8e10867` | 5 live Phase 18-19 R2 PR templates compiled `< tower 5` |
| 44 | `ProtocolC/CompiledR2Phase24To26CoresRW.lean` | TB-A (`Init`) | 2,994 | 58 | `06ba76feb25f11de` | Compiled R2 Phases 24-26 cores (`Y1a < 2^98`, `Y1b < 2^116`, `Z1b < 2^112`) |
| 45 | `ProtocolC/CompiledR2Phase24X1aRW.lean` | TB-A (`Init`) | 2,580 | 37 | `2ba830b0a194e319` | R2 Phase 24 `X1a` core compiled to `CertRW` (`37`k) |
| 46 | `ProtocolC/CompiledR2Phase24X1bRW.lean` | TB-A (`Init`) | 2,037 | 26 | `6bd82ea5dd3e7690` | R2 Phase 24 `X1b` core compiled to `CertRW` (`26`k) |
| 47 | `ProtocolC/CompiledR2Phase24X1cRW.lean` | TB-A (`Init`) | 2,448 | 26 | `57363869fd8dd078` | R2 Phase 24 `X1c` core compiled to `CertRW` (`26`k) |
| 48 | `ProtocolC/CompiledR2Phase27ErgodicAndBandsRW.lean` | TB-A (`Init`) | 1,883 | 34 | `d45f892d08c43d13` | Phase 27 10 PA ergodic/band cores compiled to `CertRW < 2^24` |
| 49 | `ProtocolC/CompiledR2Phase27To29CutDAGsRW.lean` | TB-A (`Init`) | 1,826 | 55 | `46b3937c87fa5e75` | R2 Ph27-29 `CutDAG` cores (`AA1a`/`AB1a`/`AC1a < 2^98`, `AA1b < 2^103`) |
| 50 | `ProtocolC/CompiledR2Phase28To30CutDAGsRW.lean` | TB-A (`Init`) | 2,697 | 63 | `f28c5b8a78429f8b` | 14/14 Ph24-30 R2 `CutDAG` cores kernel-compiled (`63`k) |
| 51 | `ProtocolC/CompiledR2Phase31CutDAGsRW.lean` | TB-A (`Init`) | 1,548 | 35 | `867bfcd3054aae7b` | 16/16 Ph24-31 R2 `CutDAG` cores kernel-compiled (`35`k) |
| 52 | `ProtocolC/CompiledR2PowerToK2BridgeRW.lean` | TB-A (`Init`) | 2,685 | 199 | `007fdb103a82ab58` | 33/33-rule O(1) `power -> K2` bridge engine (`199`k, 135th file) |
| 53 | `ProtocolC/CompiledR2S1BarrierAndOldFactorEnergyRW.lean` | TB-A (`Init`) | 1,348 | 42 | `43d98f87a78316d3` | 8b75bffb S1 barrier & old-factor energy `CertRW` (`rwLen=1.33M < 2^27`) |
| 54 | `ProtocolC/CompiledR2S1EnergyAndFejerArithRW.lean` | TB-A (`Init`) | 1,724 | 36 | `dbc95a92884c47ab` | S1 N1-N6 13 PA/Fejer/C1/C5/C8 energy laws `CertRW < 2^26` (`36`k) |
| 55 | `ProtocolC/CompiledR2SeedFrameGroupBudgetRW.lean` | TB-A (`Init`) | 1,041 | 21 | `36295071ab104e41` | b3d7ff44 64-port `< 2^195` seed-frame group budget `CertRW < 2^24` |
| 56 | `ProtocolC/CompiledR2SeedJoiningWildFourierRW.lean` | TB-A (`Init`) | 1,352 | 31 | `ce429ee16a4ca00d` | 4c3cd63f + 18cd31ca: 10 PA seed-joining/wild-Fourier cores `CertRW < 2^25` |
| 57 | `ProtocolC/CompiledR2T1AndHalfRadiusRW.lean` | TB-A (`Init`) | 2,017 | 27 | `84faadb044f3d666` | `T1` + exact full `W1b` 8-node `CutDAG` + 10-node unified `T1&W1b` `< tower 5` |
| 58 | `ProtocolC/CutEliminationComplexity.lean` | TB-A (`Init`) | 501 | 49 | `6573e25fdd799c87` | Buchholz cut-elimination tower complexity & ordinal bounds |
| 59 | `ProtocolC/CutRankAndSubformulaComplexity.lean` | TB-A (`Init`) | 1,014 | 185 | `475af31570ae1b48` | Exact cut-rank & subformula-complexity bounds (`185`k) |
| 60 | `ProtocolC/D4AndE11BudgetInequalitiesRW.lean` | TB-A (`Init`) | 3,648 | 39 | `db958abf2cf65b01` | `12` literal `CertRW` E11/D4 budget laws `< 2^26` |
| 61 | `ProtocolC/D4E11ActiveGuardFlatLiftRW.lean` | TB-A (`Init`) | 868 | 96 | `1c60109421350a41` | 18cd31ca flat-789 `+0` RW active-guard lift (`96`k) |
| 62 | `ProtocolC/D4Geometry221ClausesRW.lean` | TB-A (`Init`) | 1,836 | 60 | `5864ddef2dee3f47` | 221-clause `CertRW` combinator budget & 9-factor unpacker (`221/221` index match) |
| 63 | `ProtocolC/D4GeometryArithBlockRW.lean` | TB-A (`Init`) | 7,283 | 280 | `30a19b2246d450cd` | Packet W1: 51 clauses, 44 graph theorems `CertRW < 2^34` (`280`k) |
| 64 | `ProtocolC/D4GeometryBankAssemblyRW.lean` | TB-A (`Init`) | 1,425 | 72 | `c592a0b0cb140b76` | Packet W5: D4 geometry bank assembly `+0` RW lift (`72`k) |
| 65 | `ProtocolC/D4GeometryHornAndReadoutRW.lean` | TB-A (`Init`) | 1,985 | 43 | `2b074ea69638f67e` | Packet W3: D4 geometry Horn & readout `CertRW` (`rwLen=805k < 2^20`) |
| 66 | `ProtocolC/D4GeometryScanBlockRW.lean` | TB-A (`Init`) | 2,001 | 51 | `44c63e19998ae01d` | Packet W2: `4` scan inductions + `9` Horn wrappers + master `CertRW` `339k < 2^19` |
| 67 | `ProtocolC/DeBruijnErdosPlaneCompactness.lean` | TB-B (`Mathlib`) | 476 | 12 | `8dba4dbab4f5aa81` | De Bruijn-Erdos compactness for finite plane subgraphs |
| 68 | `ProtocolC/DeGrey31VertexCoreAndHexCluster.lean` | TB-A (`Init`) | 698 | 43 | `698f2ba0c8e0c350` | `H19`/`H31` wheels, 4-col parity rigidity & 8-shell distance spectrum |
| 69 | `ProtocolC/DeGreyRotatedHexAndForcedMonoSqrt3.lean` | TB-A (`Init`) | 713 | 38 | `34317851505032f6` | Exact `37v`/`90e` `G37` in `Q(sqrt3,sqrt5)` forcing mono `sqrt3` in 4-colorings |
| 70 | `ProtocolC/DeGreyWheelAndEisensteinColoring.lean` | TB-A (`Init`) | 864 | 47 | `0ee6f0781147d250` | `Z[omega]` kissing=6 & `S3` rigidity, sharp `5/12`/`17/24`, `H_7` dichotomy |
| 71 | `ProtocolC/DirectWitnessOrderTranslation.lean` | TB-A (`Init`) | 2,395 | 163 | `c763f07cd758b260` | `<`-to-`=` lowering (`lowerLt 41`, `12,934 -> 22,991` chars) |
| 72 | `ProtocolC/DiscreteGraphColoringAndTuran.lean` | TB-A (`Init`) | 961 | 52 | `74ce74e73aba644a` | Turan, Brooks, Kempe & finite graph coloring combinatorics |
| 73 | `ProtocolC/DivModPow2AndBitOpsRW.lean` | TB-A (`Init`) | 562 | 19 | `b749e74aa8dd91ed` | Literal `CertRW` for `divMod`, `pow2`/`pow5`, `bit`/`digit5` |
| 74 | `ProtocolC/E11DiscreteGridArithmetic.lean` | TB-A (`Init`) | 1,250 | 87 | `028b7a53b56b8ff5` | E11 discrete lattice/grid & pigeonhole arithmetic |
| 75 | `ProtocolC/E11DisplacedCentreGlobalE1E3RW.lean` | TB-A (`Init`) | 2,284 | 32 | `095452b24994cf24` | 1834Z Astra offload #2: displaced-centre global E1/E3 `rwLen=32.1M < 2^25` (144th file) |
| 76 | `ProtocolC/E11GeometricFoundations.lean` | TB-B (`Mathlib`) | 410 | 25 | `5a44451f0688beb6` | Mathlib E11 Moser-spindle & geometric constraint foundations |
| 77 | `ProtocolC/E11GoodTranslationCoverNode451ConsumerRW.lean` | TB-A (`Init`) | 1,818 | 46 | `7e64333ef2adeae4` | E11 good-translation cover Node-451 Moser consumer `CertRW` (`46`k) |
| 78 | `ProtocolC/E11PhysicalTentArithmeticRW.lean` | TB-A (`Init`) | 2,062 | 74 | `6552b01824d52de1` | `8bd03b30` E3 physical tent arithmetic `CertRW < 2^26` (124th file) |
| 79 | `ProtocolC/E8BareSquareNoPathRW.lean` | TB-A (`Init`) | 3,587 | 85 | `6d629dca4c6e6af6` | E8 `no_path` arithmetic closure `RWProof` (`5.83 MB < 2^27`; `10` witnesses in antecedent; 128th file) |
| 80 | `ProtocolC/ExponentialGraphAndBetaCoding.lean` | TB-A (`Init`) | 631 | 51 | `100bf17765302114` | Constructive `iterBetaRel`, `exp`/`fact`/`tower`/Horner beta coding |
| 81 | `ProtocolC/FastGrowingAndHardyBridge.lean` | TB-A (`Init`) | 745 | 58 | `079ebc72db4ff8d1` | Constructive `H_{omega^a} = F^+_a` & `tower 1000 < F_omega(4)` |
| 82 | `ProtocolC/FinalAssemblyCutDAGHarness.lean` | TB-A (`Init`) | 1,418 | 47 | `c0cfca69d6b55cb5` | Conditional Gate D assembly `CutDAG` plug-in harness & 4 combinators |
| 83 | `ProtocolC/FiniteGraphColoringRW.lean` | TB-A (`Init`) | 1,005 | 56 | `274381e4f33e7e01` | Literal `CertRW`: `Moser7=86,875`, `K3=4,981`, `K4=30,916`, `K5`, `K6` |
| 84 | `ProtocolC/FiniteProbabilityAndMomentInequalities.lean` | TB-A (`Init`) | 1,049 | 56 | `3f2761e5613e4333` | Variance, Markov, Chebyshev, Paley-Zygmund & 4-tick transfer |
| 85 | `ProtocolC/FiniteSequenceCodingAndPA.lean` | TB-A (`Init`) | 1,216 | 150 | `18393ccf8cf8f16b` | Godel beta-function, pairing & finite sequence coding in PA |
| 86 | `ProtocolC/FirstOrderHerbrandWitnessRW.lean` | TB-A (`Init`) | 1,275 | 60 | `668de9d1ff87fc4f` | Constructive Herbrand extraction, `Sigma01` witness ceiling & quant cut red. |
| 87 | `ProtocolC/FirstOrderSyntaxAndSubstitution.lean` | TB-A (`Init`) | 938 | 164 | `f7560347de21070f` | Two-sorted FO syntax, free vars & capture-avoiding substitution |
| 88 | `ProtocolC/FourierAndPlaneGeometrySTD.lean` | TB-B (`Mathlib`) | 481 | 27 | `d74ac728b9512655` | Mathlib 2D Fourier & Euclidean plane geometry foundations |
| 89 | `ProtocolC/FriedmanBridge.lean` | TB-A (`Init`) | 819 | 70 | `e59e13d6507091ac` | Ackermann / `H_d` startup hierarchy bridge to `TREE(3)` |
| 90 | `ProtocolC/FriedmanN3AndTree3UpperBounds.lean` | TB-A (`Init`) | 480 | 33 | `99168bfc0e4972bf` | End-to-end `n(3)` startup chain `< TREE(3)` (zero `n(4)`) |
| 91 | `ProtocolC/GodelBetaFunctionAndCRT.lean` | TB-A (`Init`) | 949 | 70 | `535f59417fd4824f` | Constructive Bezout/CRT, Godel beta coding & `betaRel` completeness |
| 92 | `ProtocolC/GolombAndDeGreyCores.lean` | TB-A (`Init`) | 812 | 36 | `122c414e2d7c84a2` | Golomb 10-vertex & de Grey finite unit-distance cores |
| 93 | `ProtocolC/GolombAndEighteenFlagRW.lean` | TB-A (`Init`) | 1,601 | 67 | `48975ebe54e5f551` | Literal `CertRW`: Golomb=`186,527`, E11 18-flag=`230,875`, `H_7`=`39,714`/`20,183` (110th file) |
| 94 | `ProtocolC/HadwigerNelsonClassicalBounds.lean` | TB-B (`Mathlib`) | 734 | 52 | `aa0f038bd6b5f652` | Unconditional `4 <= chi(R^2) <= 7`, Moser/Golomb/`H_7` bounds |
| 95 | `ProtocolC/LinearProgramDualityAndFarkas.lean` | TB-A (`Init`) | 794 | 57 | `8611a03b50f3d6cc` | LP weak duality, Farkas certs, `LDL^T`/SDD PSD & Fejer-Riesz |
| 96 | `ProtocolC/LiveShardAdmissibilityAudit.lean` | TB-A (`Init`) | 572 | 49 | `61d296cb1775a779` | Live 8-shard `noShadowingNNF` audit & double-`v52` remediation |
| 97 | `ProtocolC/LiveShardChecks.lean` | TB-A (`Init`) | 806 | 21 | `d74a4e0447c2a339` | Kernel `rfl` replay of embedded PA proof shards |
| 98 | `ProtocolC/M1FactoredHalt.lean` | TB-A (`Init`) | 1,052 | 184 | `5a66fb0e49af59d3` | M1 factored halting-trace bound (`< 2^69`) |
| 99 | `ProtocolC/MainTheorem.lean` | TB-B (`Mathlib`) | 265 | 10 | `b0e78b18942976a3` | Conditional end-to-end `TREE(3)` theorem integrating A1 + A2 + PC |
| 100 | `ProtocolC/MeasureAndRadialAveragingSTD.lean` | TB-B (`Mathlib`) | 522 | 21 | `4df8c5185a21f13f` | Mathlib Besicovitch differentiation & radial circle averaging |
| 101 | `ProtocolC/MoserSpindleAndThreeCover.lean` | TB-A (`Init`) | 898 | 55 | `31e8d66ac484d761` | Constructive Moser spindle 18-flag & 3-cover arithmetic |
| 102 | `ProtocolC/NatDedToRWCompiler.lean` | TB-A (`Init`) | 7,349 | 395 | `11dfd3b2a0adea45` | Constructive 34-rule `checkDed/NatDed -> RWProof` compiler (`7,349`L) |
| 103 | `ProtocolC/NaturalOrderBarInductionSoundness.lean` | TB-A (`Init`) | 760 | 146 | `031340658ad0e2c2` | `< eps0` bar induction, unrestricted NNF soundness & BI metrics |
| 104 | `ProtocolC/ObligationDAG99.lean` | TB-A (`Init`) | 1,154 | 89 | `cce69f5b16582e4f` | 99-obligation assembly DAG topology & budget rollup |
| 105 | `ProtocolC/OneSidedTaitInversionAndContraction.lean` | TB-A (`Init`) | 1,079 | 71 | `5fceaf2a01d511b5` | Zero-overhead perm/contract, Tait inversions & single-step cut reduction |
| 106 | `ProtocolC/P2WitnessProjectionRW.lean` | TB-A (`Init`) | 1,481 | 123 | `65ff0e39290114fb` | Exact 8-field `P2.second` witness projection/lifting `CertRW` (`7.6k-65.5k`) |
| 107 | `ProtocolC/PAOrderAndInequalityLawsRW.lean` | TB-A (`Init`) | 2,755 | 61 | `46d48244b09da037` | All 12 universal PA order/cancel/AM-GM laws in literal `CertRW` (`rwLen=3,181,557`) |
| 108 | `ProtocolC/PASemiringLawsRW.lean` | TB-A (`Init`) | 2,047 | 65 | `e9d7fd3b92e608e2` | 16 universal PA semiring/cancellation laws in literal `CertRW` (`<1M`) |
| 109 | `ProtocolC/PRInterpretation.lean` | TB-A (`Init`) | 1,201 | 154 | `05b125b485982b90` | PR bound `< 2^70` & `ACA_0` interpretation soundness |
| 110 | `ProtocolC/ParsevalRiemannLebesgueSTD.lean` | TB-B (`Mathlib`) | 831 | 12 | `823788e35e7dbdd7` | Riemann-Lebesgue, `L^2` best trig approx, Parseval & uniqueness |
| 111 | `ProtocolC/PellEquationAndDiophantineBounds.lean` | TB-A (`Init`) | 1,051 | 46 | `cb3ba38fbd046cc6` | Constructive Pell invariant, `pellY_dvd_iff`, Matiyasevich & Fermat descent |
| 112 | `ProtocolC/Phase19DistinctnessAndPAAxiomsRW.lean` | TB-A (`Init`) | 1,413 | 50 | `137537412f001e83` | Literal `CertRW` of 45/45 Phase 19 numeral neqs + 6 PA laws |
| 113 | `ProtocolC/PlancherelAndHalfRadiusIncidenceSTD.lean` | TB-B (`Mathlib`) | 1,873 | 38 | `c464c655e419c6e3` | Continuous Plancherel/conv + unconditional 12-site `4/9` & `13/18` on `R^2` |
| 114 | `ProtocolC/PlaneMetricAnd2DFourierSTD.lean` | TB-B (`Mathlib`) | 718 | 23 | `4fe8c175610b33d8` | 2D torus DFT/Parseval & 2-unit-circle rigidity in Mathlib |
| 115 | `ProtocolC/PrimitiveRecursiveClosureArith.lean` | TB-A (`Init`) | 1,236 | 151 | `fd35248eb977f9bb` | 99 constructive PR closure & code-evaluation theorems |
| 116 | `ProtocolC/PrimitiveRecursiveEvalRW.lean` | TB-A (`Init`) | 938 | 39 | `f461602cc111cb4c` | Literal `checkDomain` `RWProof` combinators for PR evaluation |
| 117 | `ProtocolC/PropositionalCutEliminationRW.lean` | TB-A (`Init`) | 1,562 | 28 | `b786c439bbdea118` | Constructive full propositional cut elimination on `RWProof` (100th file) |
| 118 | `ProtocolC/PublishedAssumptions.lean` | TB-A (`Init`) | 368 | 11 | `032fc21a1fa3ee39` | Peer-reviewed `PA-01` Kruskal (1960) & legacy `PA-02` declarations |
| 119 | `ProtocolC/PureIntegration.lean` | TB-A (`Init`) | 784 | 123 | `2069da821eb606d4` | Pure-`Init` end-to-end integration theorem (`PC-2..PC-5`) |
| 120 | `ProtocolC/R2C6SpectralWildGraphAndID1BridgeRW.lean` | TB-A (`Init`) | 2,416 | 87 | `9e557a03d9c83bd6` | R2 C6 spectral wild graph & ID1 bridge `CertRW` (`87`k) |
| 121 | `ProtocolC/R2C6SpectralWildTestReaderRW.lean` | TB-A (`Init`) | 2,600 | 73 | `b1148481e7e32118` | 1834Z Astra offload: spectral/wild test reader `CertRW` (`rwLen=4.17M < 2^27`) |
| 122 | `ProtocolC/R2E11ThreeTrackBudgetUnifierRW.lean` | TB-A (`Init`) | 524 | 44 | `451de36e0633c052` | 9-module kernel 3-track budget unification `< 2^165 << tower 990` (`44`k) |
| 123 | `ProtocolC/R2JoinedCenterAndFiniteLineReceiverRW.lean` | TB-A (`Init`) | 1,176 | 48 | `f7410cea1f641277` | 18cd31ca joined-center ledger + finite_line separation (`48`k) |
| 124 | `ProtocolC/R2TwistSeparationAndMomentsRW.lean` | TB-A (`Init`) | 2,407 | 54 | `a060dbdcaedd8eaf` | 07b792ca + 09e2253e 12 twist-separation/moment `CertRW` laws (`rwLen=13.98M < 2^24`) |
| 125 | `ProtocolC/RWProofCombinatorLibrary.lean` | TB-A (`Init`) | 1,532 | 148 | `9144bab3cea60d26` | Reusable `TargetCalculus.RWProof` combinator library |
| 126 | `ProtocolC/RWToClosedH0.lean` | TB-A (`Init`) | 2,861 | 255 | `50ac159cff0ecb59` | `RWProof` translation into closed Buchholz `H0` derivations |
| 127 | `ProtocolC/RadialBesselAndSpectralDecaySTD.lean` | TB-B (`Mathlib`) | 947 | 29 | `a65a2b9ff2a7aa4d` | Wallis Taylor `J0`, positive-definiteness & `-0.408 < J0(3.83) < -0.400` |
| 128 | `ProtocolC/RationalIntervalArithmetic.lean` | TB-A (`Init`) | 1,345 | 120 | `174306bee247e037` | Exact Q interval arithmetic & `sqrt(2)..sqrt(15)` Taylor brackets |
| 129 | `ProtocolC/RealAnalyticSTD.lean` | TB-B (`Mathlib`) | 666 | 24 | `d7e1d8ecee8f0476` | Mathlib real-analytic inequalities & Taylor bounds |
| 130 | `ProtocolC/RealRadialVariationAndContinuitySTD.lean` | TB-B (`Mathlib`) | 346 | 18 | `db24b8fc6f825487` | Real radial variation & continuity bounds in Mathlib |
| 131 | `ProtocolC/RealShardReplay.lean` | TB-A (`Init`) | 1,288 | 25 | `ee1a1249836a8a50` | 1,252-line PA shard replay, 14 mutations & coupled `certified_rwProof_*` |
| 132 | `ProtocolC/RealToRatIntervalBridge.lean` | TB-B (`Mathlib`) | 528 | 47 | `303b54ff9f9c6c38` | Mathlib real-to-rational enclosure bridge |
| 133 | `ProtocolC/RealTrigAndArcsineBoundsSTD.lean` | TB-B (`Mathlib`) | 467 | 17 | `fd73c2892dd8ae03` | Mathlib sin/cos Taylor & MVT arcsin Lipschitz bounds |
| 134 | `ProtocolC/ReceiptComposition.lean` | TB-A (`Init`) | 1,230 | 151 | `e1b4582f54d14baa` | One-sided `RW` receipt composition & coupled `certified_rwProof_*` |
| 135 | `ProtocolC/SHA256Cert.lean` | TB-A (`Init`) | 739 | 26 | `5247e93ee58b22b3` | Pure-Lean SHA-256 implementation & test-vector certificates |
| 136 | `ProtocolC/ScopeAlphaOptimalityAndShardSuite.lean` | TB-A (`Init`) | 454 | 20 | `d9c983c5d587ff4f` | Universal dominance of `scopeAlphaNormNNF` & `1,023x-1,456x` shards |
| 137 | `ProtocolC/ScopeDepthAlphaNormalizer.lean` | TB-A (`Init`) | 809 | 70 | `e2a95d679a16bb53` | Quantifier-depth `scopeAlphaNormNNF` (`exists_u_I` `22,991->14,011` B) |
| 138 | `ProtocolC/SemanticGlue.lean` | TB-B (`Mathlib`) | 69 | 7 | `10531add68107d76` | Semantic bridge connecting TB-A syntax to Mathlib `A1Decoder` |
| 139 | `ProtocolC/SequentProofTreeCombinatorics.lean` | TB-A (`Init`) | 1,527 | 127 | `33eec444c9f11c82` | Sequent proof-tree induction & structural size combinatorics |
| 140 | `ProtocolC/ShardFingerprintCertificates.lean` | TB-A (`Init`) | 866 | 12 | `05fd24fb5ea7ecd1` | Pinned live-shard formula SHA-256 fingerprint certificates |
| 141 | `ProtocolC/SixChromaticObstructionsAndPairAverages.lean` | TB-A (`Init`) | 1,239 | 74 | `b21aa6046e00bab4` | Sharp 12-site `4/9`, Cauchy-Schwarz, Mycielski `chi=4..6` & spindles |
| 142 | `ProtocolC/SpectralBesselAndCircleAverageSTD.lean` | TB-B (`Mathlib`) | 636 | 16 | `12973341f8a1e65d` | Mathlib Bessel functions & spherical/circle averages |
| 143 | `ProtocolC/SpectralDensityAndMoserChromaticSTD.lean` | TB-B (`Mathlib`) | 955 | 36 | `86aef5473b31b629` | `J0` decay `O(1/sqrt r)`, half-radius LP `alpha < 2/7`, exact `M13` & `H19` |
| 144 | `ProtocolC/SpernerAndCycleCombinatorics.lean` | TB-A (`Init`) | 818 | 58 | `5eeacf67145f28a9` | Constructive 1D/2D Sperner lemma & cycle parity combinatorics |
| 145 | `ProtocolC/StandardMathlibStatement.lean` | TB-B (`Mathlib`) | 612 | 25 | `922f6ab18544d9d8` | Mathlib `EuclideanSpace R (Fin 2)` `chromaticNumber = 6` master export |
| 146 | `ProtocolC/TargetCalculus.lean` | TB-A (`Init`) | 2,531 | 561 | `a8644fce1f05545a` | Two-sorted AST, `NatDed`, `RWProof`, `checkDomain` & `noShadowingNNF` |
| 147 | `ProtocolC/TargetFormulaAdmissibilityCert.lean` | TB-A (`Init`) | 253 | 22 | `e008d2842d5df846` | Kernel admissibility & `noShadowingNNF` certificate for `exists_u_I` |
| 148 | `ProtocolC/TargetFormulaSHA256Full.lean` | TB-A (`Init`) | 1,221 | 15 | `32288b1ed68d434f` | Kernel SHA-256 of `628023bb`, `3d7ade98`, `9371b8c7` |
| 149 | `ProtocolC/TargetIFormula.lean` | TB-A (`Init`) | 1,044 | 155 | `18a875aa0ba4d2ee` | Literal `22,991`-char `exists_u_I_form` & `I_sat_arith` definition |
| 150 | `ProtocolC/TargetIFormulaWitnessDecode.lean` | TB-A (`Init`) | 660 | 37 | `0d7c29046dc6e794` | Base-5 bijection, Horner eval & `I_sat_arith -> non-5-colorable, n>=6` |
| 151 | `ProtocolC/ThreeLetterCombBridge.lean` | TB-A (`Init`) | 247 | 10 | `55140176c623f110` | Unites `CombStartup` + `PA-02a` `n(3)` for all `d <= 7197` |
| 152 | `ProtocolC/Tree3Def.lean` | TB-A (`Init`) | 772 | 45 | `13fbb9e8d02d2681` | Exact `LTree k`, `Embed`, `IsValidTreeSeq` & `TREE(1..3)` small values |
| 153 | `ProtocolC/UnconditionalAlphaCutDAGMathlib.lean` | TB-B (`Mathlib`) | 376 | 10 | `d44208a2ae16700a` | Zero-contract 4-entrypoint compiler/alpha -> `6<=chi(R^2)<=7` & `G'<TREE(3)` |
| 154 | `ProtocolC/UnconditionalCutDAGToTree3.lean` | TB-A (`Init`) | 737 | 23 | `2040abdb3d19ab93` | Zero-contract `CutDAG -> RWProof -> non-5-colorable graph < TREE3` + SHA-256 (`23`k LIVE) |
| 155 | `ProtocolC/UnconditionalMathlibEndToEnd.lean` | TB-B (`Mathlib`) | 346 | 9 | `39beb0672f2e8765` | **ZERO-CONTRACT Mathlib end-to-end: `RWProof`/`CutDAG` -> `6<=chi(R^2)<=7` & `G'<TREE(3)`** |
| 156 | `ProtocolC/VerifiedReplay.lean` | TB-A (`Init`) | 2,646 | 403 | `b964b3c8d72963db` | Typed `checkDed` DAG checker & `checkDed_sound` semantic soundness |
| 157 | `ProtocolC/WKLAndFiniteColoring.lean` | TB-A (`Init`) | 805 | 67 | `3d5d11eab87ffa10` | Constructive Weak Konig's Lemma & finite coloring trees |
| 158 | `ProtocolC/WitnessToGraphSizeBounds.lean` | TB-A (`Init`) | 472 | 24 | `be77baba1bfbe28f` | Pure-`Init` `A1` graph metrics & tower absorption `< A_7198 < TREE(3)` |
| 159 | `ProtocolC/ZeroFrequencyAtomAndTentMeasureSTD.lean` | TB-B (`Mathlib`) | 511 | 27 | `6f2ee114536e39a9` | Mathlib `A<=m/2`, `sum A>=1/5`, tent `sinc^2>=0` & precision-p box split |
| 160 | `ProtocolC.lean` | TB-B (`Mathlib`) | 13 | 0 *(root import)* | `1ef199c84bb861a4` | Root library aggregator importing TB-A + TB-B exports |

- **Verification Tooling:** `closure/protocol_c_lean/verify_lean_suite.py` (RAM-safe `-j 1` dynamic Kahn topological verifier & `Lean.collectAxioms` auditor) + `native_decide_audit/audit_lean_axioms_and_native_decide.py`.
- **Replay (from repo root):**
  ```sh
  # Dynamic topological order & Trust Boundary A/B partition (zero build, 159 modules, 0 cycles):
  PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_c_lean/verify_lean_suite.py --list-topo
  # RAM-safe sequential (-j 1) targeted verification + Lean.collectAxioms audit:
  PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_c_lean/verify_lean_suite.py --only FinalAssemblyCutDAGHarness,CompiledR2Phase27ErgodicAndBandsRW,R2C6SpectralWildTestReaderRW,D4GeometryArithBlockRW,D4GeometryHornAndReadoutRW,CompiledR2SeedJoiningWildFourierRW,CompiledR2PowerToK2BridgeRW
  # Full sequential (-j 1) live kernel axiom audit across all TB-A + TB-B modules:
  PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_c_lean/verify_lean_suite.py --verify-all --allow-legacy-n4
  ```

### 2.8 `closure/protocol_b_release/` — Edition 2 Protocol B Governance, Blind Audit, Staged CI Templates & Release Hygiene Suite (`PB-GATE-01..25`)

- **`PB-M1` & `PB-M2` (`514ba103`, `a21b14c5`):** `BLIND_DEPENDENCY_RECONSTRUCTION.md`, `blind_dependency_inventory.json`, `ASSEMBLED_PROOF_REVIEW.md`, `assembled_proof_consistency.json`, `PB_M2_REMEDIATION_DOSSIER.md`.
- **`PB-GATE-01..25` (`5bb0b3e1` through `07568cd1 + PB-GATE-25`):**
  - `OUTSIDE_REVIEW_FABLE_PACKET.md` (`f3c1a5df`): Stage 1 clean-room outside-review packet for Fable (third model family) + Stage 2 instant closure trigger.
  - `reviews/{fable_stage1_verdict.json, verdict_provenance.json}` + `PB_GATE25_2030Z_CONSOLIDATED_READINESS_LEDGER.md`: Archived Fable Stage 1 **`ACCEPT`** (`c406de11`, `98c75f4a...`), complete `FABLE-001`–`FABLE-015` closure matrix, `100%` (`159/159`) live `.lake` `Lean.collectAxioms` sweep (`12,290` filtered `.thmInfo`s, exact filter predicate disclosed), `codex/transfer-20261206` crosswalk (`926a816b`/`cb577b04`), and `3` axiom statement SHA-256 pins.
  - `SEEDAT_675_NATIVE_DECIDE_AUDIT.md`: critical-path audit of Astra's `675` inherited `seedAt` `_nativeDecide_*` declarations (`codex/transfer-20261206` at `cb577b04`: `unit-distance-cutoff/tree3-d4-r2-seeded-calibration.json`, `abeba5d8...`).
  - `verify_protocol_c_release_gate.py`: hardened Gate B (`rglob`, full Lean 4 lexer + `«...»` guillemet tracking, all `14/14` Fable bypasses closed + `set_option` allowlist, 3 axiom statement SHA-256 pins, mandatory `--run-kernel-audit` under `--strict-release`) + Gate C PDF `[?]`/`??` ref check (`FABLE-013`) + kernel-typed Gate D positive-path hardening (`FABLE-012`; `STRICT_EXIT=2` with `4` open blockers, `0` when ready) + `PROTOCOL_C_GATE_SNAPSHOT.md` (`21/21` manifest on 3-pass `68`-page `main.pdf`).
  - `test_gate_b_and_d_hardening.py` (`30/30`) + `test_a2_getter_ast_portability.py` (`6/6`) + `ci_workflows/test_protocol_b_ci_scripts.py` (`19/19`) = **`55/55` PASS** (`0` `__pycache__`).
  - `TB_A_AXIOM_AUDIT_CERTIFICATE.json` / `TB_A_AXIOM_AUDIT_REPORT.md` + `TB_B_AXIOM_AUDIT_CERTIFICATE.json` / `TB_B_AXIOM_AUDIT_REPORT.md` (**`100%` (`159/159`)** live `.lake` modules = **`12,290` filtered `.thmInfo`s**, `0` pending, `0` forbidden/custom/unexpected).
  - `generate_release_checksums.py`, staged `ci_workflows/` templates (not yet installed under `.github/workflows/`), and `release_docs/` (`AGENTS.md`, `PROJECT.md`, `REVIEW_LEDGER.md`, `REPRODUCE.md`, `closure_CORRECTIONS.md` `C-01`–`C-33`, `closure_ARTIFACT-INDEX.md`, `closure_DEPENDENCIES.md`).
