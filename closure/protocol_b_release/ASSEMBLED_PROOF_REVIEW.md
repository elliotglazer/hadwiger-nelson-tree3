# Protocol B Milestone Check #2: Assembled-Proof & Convention Consistency Review (`PB-M2`)

**Governance Standard:** `Protocol_B` & `Protocol_C` (Framework Edition 2, November 13, 2026)  
**Review Date (UTC):** `2026-12-07`  
**Reviewer Role:** Independent non-author reviewer tracing every announced claim through its upstream suppliers and auditing object, syntax, and metric conventions across every interface seam.  
**Snapshot Audited:** `manuscript/` (`r1-closed-20261206-1913`), `closure/` (`r1_replay`, `r2_b6_cap_rows`, `r2_swap_contraction`, `r2_compiled_successor`, `e11_spindle_cut`, `protocol_c_lean`), `neon_tracks/`, and `RESEARCH_STATUS.md` (`codex/transfer-20261206`) (commit `65121f263a8116b67bcb46dadab6073e915e186e`).  
**Machine-Readable Companion Ledger:** `assembled_proof_consistency.json`

---

## 1. Executive Verdict

- **Release Verdict:** **`HOLD_FOR_REMEDIATION`** (`release_ready = false`)
- **Weakest Protocol B Load-Bearing State:** **`Argued`** (`0` steps `Outside reviewed`)
- **Finding Tally:** **`4 BLOCKING`**, **`5 MAJOR`**, **`4 MINOR`**, **`7 CLEAN`**

The mathematical architecture, bit-for-bit `∃ u I(u)` serialization, exponential tower hierarchy (`e_k`), closed `R1` arithmetic (`< 2^980` RW, PR rank `87`), and recent `R2`/`E11` closure shards (`P10-2b`, `Q2`, `950005c7`) are impressively well-engineered and internally rigorous. **However**, four **`BLOCKING`** seam and reporting-discipline defects prevent immediate Protocol B / Protocol C public release until remediated:

1. **`PB-M2-B01` (`BLOCKING`) — Protocol B Reporting-Rule Violation (`manuscript/` vs `RESEARCH_STATUS.md` (`codex/transfer-20261206`) `65121f26`):** `main.tex` Abstract and `sec_f1_f4` claim `R2` and `E11-05` are only open as literal `tree3_rw_bar` serializations *"whose underlying mathematical proofs and Lean 4 semantics are verified"*, and Theorem 8.5(i) states $\mathsf{ATR}_0 \vdash \sigma_6$ unconditionally — directly contradicting `RESEARCH_STATUS.md` (`codex/transfer-20261206`) (`65121f26`, Dec 7, 2:53 a.m.), where 15 four-cycles and 12 five-cycles of the 37 transition cycles, the nonordinary spectral invariance condition, and the physical compatibility/optimizer premises remain explicitly open.
2. **`PB-M2-B02` (`BLOCKING`) — Five Disconnected Lean Islands & Missing `A1Decoder.lean` in `closure/protocol_c_lean/` (`origin/main`):** `ProtocolC/A1Decoder.lean` (`PC-1`) is missing from `closure/protocol_c_lean/ProtocolC/` (`origin/main`), and the 9 Lean files that are present form disconnected islands (`PC-2`, `PC-3a`, `PC-3b`, `PC-4`, `PC-5`) with zero cross-island imports and no formal glue instantiating `FriedmanBridge.RWProofSystem` or proving `TargetCalculus.I_sat_arith u ↔ A1Decoder.I_sat u`.
3. **`PB-M2-B03` (`BLOCKING`) — Bit-Level Language Mismatch at `B1-03 → B2-03` (`12,935`-char `<`-language pin `77f93c82` vs `22,991`-char `=`-language target `628023bb`):** Closed `B1-03` (`71308ec2`) proves `G_raw → exists_u_I_form` in the `=`-language (`628023bb`, `22,991` chars), and `price_b1_b3_derivations.py:1390` contraposes against `a1_ded_ast` (`628023bb`), yet `B2-03`'s ledger pin `negated_a1_exists_u_I_u` (`derivation_package.json`, `assemble_f1_f4_tree3.py:471`, `sec_b1_b6:28`) records the `<`-language negation `77f93c82` (`12,935` chars).
4. **`PB-M2-B04` (`BLOCKING`) — Wrong R1 `(C, W)` Parameters in `PC-3` `ReceiptComposition.lean::r1_concrete_headroom`:** Claims to cover closed R1 via `C = 87` (`C + 14 < 2^7`) and `W = 33,308,712` (`W + 64 < 2^26`) yielding `< 2^630`, confusing R1's **PR rank** (`87`) with its actual **sequent context** (`C = 210,715 < 2^18`) and using the wrong width (`W = 317,387,904,931,840 < 2^49`, actual RW = `980` bits `< 2^980`).

---

## 2. Announced Claims Trace Matrix

| Claim ID | Announced Claim in `manuscript/` | Upstream Suppliers Audited | Assembled Status | Linked Findings |
|---|---|---|---|---|
| **CLM-01** | Conditional `\|V(G')\| < TREE(3)`, `max deg(z_i) < TREE(3)`, `ht(p_min) < TREE(3)`, `χ(G') = 6` on $(\mathbb{R}_{\mathrm{alg}})^2$ | `A1Decoder.lean` (local scratch), `TargetCalculus`/`TargetIFormula`, `Tree3Def`/`PublishedAssumptions`/`FriedmanBridge`, Sections 1–3 & 8 | Conditional, blocked by Lean island gap, `B1-03 → B2-03` pin mismatch, and Protocol B reporting alignment | `PB-M2-B01`, `PB-M2-B02`, `PB-M2-B03`, `PB-M2-M05` |
| **CLM-02** | Qualitative $\mathsf{ATR}_0 \vdash \sigma_6$ ($\Gamma_0$) | Sections 4–7 (`B1–E11`) vs `RESEARCH_STATUS.md` (`codex/transfer-20261206`) (`65121f26`) | **BLOCKING:** Stated unconditionally in Theorem 8.5(i) despite open analytic/geometric steps in `65121f26` | `PB-M2-B01` |
| **CLM-03** | $\mathsf{ACA}_0 + \Pi^1_2\text{-BI}$ 99-obligation component subtotal $L_{\mathrm{subtotal}} \le e_{27} \ll e_{1000}$ (973 tower levels headroom) | `assemble_f1_f4_tree3.py`, `CalculusConversion.lean`, `ReceiptComposition.lean`, `FriedmanBridge.lean`, `VerifiedReplay.lean` | Tower arithmetic clean; `PC-3` `r1_concrete_headroom` parameters wrong; `PC-4` `dedRWCost` metric misaligned | `PB-M2-B04`, `PB-M2-M01`, `PB-M2-m02`, `PB-M2-C03`, `PB-M2-C05` |
| **CLM-04** | `R1` (`B1-03`: $G_{\mathrm{raw}} \to \exists u\,I(u)$) formally CLOSED (`0` open assumptions, `71308ec2`, `< 2^154` ord, `< 2^980` RW, `< 2^982` flat, max PR rank `87`) | `closure/r1_replay/`, `neon_tracks/track_03_b1_b3/derivation_package.json`, `manuscript/GATE_RESULT.md`, `RELEASE_MANIFEST.json` | Closed `R1` core verified; downstream `B2-03` pin, `GATE_RESULT.md`, `r1_pr_rank_audit.json`, `PC-3`, and `PC-4` drifted | `PB-M2-B03`, `PB-M2-B04`, `PB-M2-M01`, `PB-M2-M02`, `PB-M2-M03`, `PB-M2-m03`, `PB-M2-C05` |
| **CLM-05** | `R2` (`C1–C4`) and `E11-05` explicitly isolated as OPEN target-calculus serialization interfaces | `RESEARCH_STATUS.md` (`codex/transfer-20261206`) (`65121f26`), `r2_b6_cap_rows` (`Q2 < 2^602`), `r2_swap_contraction`, `r2_compiled_successor`, `e11_spindle_cut` (`P10-2b < 2^964`), `950005c7` (`< 2^736` partial) | Closure shards are 100% honest; manuscript overstates completeness of underlying mathematical/Lean proofs | `PB-M2-B01`, `PB-M2-C06` |

---

## 3. Detailed Seam-by-Seam Consistency Audit

### 3.1 Seam 1: `∃ u I(u)` Endpoint Identity (`PC-1` ↔ `PC-2` ↔ `R1` ↔ `B2-03` ↔ `F1`)

| Object / Property | `PC-1` (`A1Decoder.lean`) | `PC-2` (`TargetIFormula.lean`) | `R1` (`B1-03`, `71308ec2`) | `B2-03` Ledger Pin (`derivation_package.json`) | Match Status |
|---|---|---|---|---|---|
| `<`-language sentence (`12,934` chars) | — (semantic `I_sat`) | `exists_u_I_lt` (`6f73d38e...`, proved) | — | `negated_a1_exists_u_I_u = !exists_u_I_lt` (`77f93c82...`, `12,935` chars) | **MISMATCH vs `B1-03` (`PB-M2-B03`)** |
| `=`-language lowered sentence (`22,991` chars, `lowerLt 41`) | — | `exists_u_I_form` (`628023bb...`, proved) | Consequent of `71308ec2` = `628023bb...` (`22,991` chars) | Actual `prove_b2_03_contraposition` uses `a1_ded_ast` (`628023bb...`), NOT `77f93c82...` | **PC-2 ↔ R1 CLEAN (`PB-M2-C01`); B2-03 pin drifted (`PB-M2-B03`)** |
| NNF (`22,991` chars) | — | `nnf exists_u_I_form .pos` (`3d7ade98...`, proved) | Target of `tree3_rw_bar.nnf` | — | **CLEAN (`PB-M2-C01`)** |
| Gödel $\beta$ divisor | `1 + (index + 1) * stride`, `t < num + 1` | `(index + 1) * stride + 1`, `t < num + 1` | Same | Same | **CLEAN (`PB-M2-C02`)** |
| Flat cell addressing | `((index * (m + 2)) + column) * 9 + slot` | `((index * (m + 2) + col) * 9) + slot` | Same | Same | **CLEAN (`PB-M2-C02`)** |
| Horner recurrence & sign convention | `pos + (ep*nneg + b*nfac) = neg + (ep*npos + p*nfac)`, `ep = a + 2*side`, `side=0: pos<neg`, `side=1: neg<pos` (`G_0 = q^{m+1}`, `F_0 = q^m p_i(v/q)`) | Exact same equation, parenthesization, and sign convention | Same | Same | **CLEAN (`PB-M2-C02`)** |
| Edge margin & separation | `32 * (h * q)`, `128 * (h * T) < q`, `T = (4*h)^(10*m^4)` | Exact same | Same | Same | **CLEAN (`PB-M2-C02`)** |
| Formal Lean bridge `I_sat_arith u ↔ I_sat u` | `A1Decoder.lean` missing from `origin/main` | Proves `holds env exists_u_I_form ↔ ∃ u, I_sat_arith u` | — | — | **MISSING (`PB-M2-B02`)** |

### 3.2 Seam 2: Symbol-Length, Tower, and Receipt Metric Consistency (`sec_a1_a4`, `sec_f1_f4`, `PC-2`, `PC-3`, `PC-4`, `PC-5`, Closure Receipts)

| Metric / Formula | Manuscript (`sec_a1_a4`, `sec_f1_f4`) | `PC-3` (`CalculusConversion` & `ReceiptComposition`) | `PC-2` (`TargetCalculus`) / `PC-4` (`VerifiedReplay`) / `PC-5` (`FriedmanBridge`) | Consistency Verdict |
|---|---|---|---|---|
| **Tower `e_k`** | `e_0 = 1`, `e_{k+1} = 2^{e_k}` | Identical (`tower` in both files) | Identical (`tower` in `VerifiedReplay` & `FriedmanBridge`) | **CLEAN (`PB-M2-C03`)** |
| **Ordered cap `ordCap`** | `S * 2048 * (C + 6)^3 * (W + 16)` | Identical (`ReceiptComposition.ordCap`) | — | **CLEAN (`PB-M2-C03`)** |
| **Flat codec `flat`** | `4*L + n + (n - 1) * bitlength(n)` | Identical (`CalculusConversion.flatCodecBound`) | — | **CLEAN (`PB-M2-C03`)** |
| **One-sided RW bound** | Eq. (1.2) `L_RW^A3`: `16*N*(8*N*S + 2*S)*((S+2N+2)/2 + 1)` | `CalculusConversion` proves Eq. (1.2); `ReceiptComposition.oneSidedBound` uses `2*N*L + L` (bit-for-bit match to Python `Receipt.one_sided()`) and proves `oneSidedBound ≤ L_RW_A3_param` | `PC-2` `rwLen` = exact unshared ASCII length; **`PC-4` `dedRWCost` = linear shared-DAG AST node count (NOT unshared RW ASCII length!)** | **Eq. 1.2 vs `Receipt.one_sided()`: MINOR (`PB-M2-m02`); `PC-4` `dedRWCost`: MAJOR (`PB-M2-M01`)** |
| **Closed R1 (`B1-03`)** | `S = 2,909,950,679,170`, `C = 210,715`, `W = 317,387,904,931,840`, `< 2^154` ord, `< 2^980` RW, `< 2^982` flat, PR rank `87` | **`r1_concrete_headroom` assumes `C = 87 < 2^7 - 14`, `W = 33,308,712 < 2^26 - 64`, claiming `< 2^630`!** | **`PC-4` `export_lean_cert.py` hardcodes `1 << 64` and `4564` programs (`max_rank = 528`)!** | **BLOCKING (`PB-M2-B04`) & MAJOR (`PB-M2-M01`, `PB-M2-M03`)** |
| **Closure Shards (`P10-2b`, `Q2`, `950005c7`/`d122008b`)** | Outside 99-obligation subtotal (`R2`, `E11-05` open) | Governed by `cutJoin` / `applyJoin` (`oneSidedBound`) | `P10-2b`: `< 2^964` (`0` open); `Q2`: `< 2^602` (`0` open); `950005c7`: `< 2^736` **partial** (excludes `< 2^356` archived physical-model indexed ceiling & external `five_actual`) | **CLEAN (`PB-M2-C06`, note `PB-M2-m02`)** |

### 3.3 Seam 3: Protocol B Reporting Rule & Manuscript vs `RESEARCH_STATUS.md` (`65121f26`)

Edition 2 `Protocol_B.md` mandates:
> *"A title, abstract or release note may not use a stronger word than the weakest state of any load-bearing step. An unresolved premise must appear in the stated result as a condition."*

Checking every top-level claim against this rule:
- **`main.tex` Title**: *"A Machine-Verified Proof Subtotal and Conditional Ordinary TREE(3) Upper Bound..."* — properly frames the `TREE(3)` bound as conditional, **but** omits the Protocol B review state (`Argued`) and still relies on the abstract's overclaim below.
- **`main.tex` Abstract (line 12)**: Claims `R2` and `E11-05` are only open as literal `tree3_rw_bar` serializations *"whose underlying mathematical proofs and Lean 4 semantics are verified"*. **Fails Protocol B** against `RESEARCH_STATUS.md` (`codex/transfer-20261206`) (`65121f26`, Dec 7, 2:53 a.m.), which explicitly reports open mathematical/Lean gaps in the 37-cycle obstruction (15 four-cycles and 12 five-cycles still possible), nonordinary spectral invariance, and the physical compatibility/optimizer supply.
- **`sec_f1_f4_assembly_and_tree3.md` Theorem 8.5(i) (line 55)**: States $\mathsf{ATR}_0 \vdash \sigma_6$ **unconditionally**, without exposing the unresolved analytic/geometric premises from `65121f26`. **Fails Protocol B** (`PB-M2-B01`).
- **`manuscript/GATE_RESULT.md` vs `RELEASE_MANIFEST.json`**: `RELEASE_MANIFEST.json` reports `R1` closed (`r1-closed-20261206-1913`), while `GATE_RESULT.md` inside the same manifest is from the prior pre-R1 snapshot (`R1` still `OPEN`, 5 stale file hashes, 10 hardcoded local paths). **Fails release hygiene** (`PB-M2-M02`).

---

## 4. Complete Findings Register (Severity-Ranked)

### `BLOCKING` (4 Findings)

1. **`PB-M2-B01` — Protocol B Reporting-Rule Violation (`manuscript/` vs `RESEARCH_STATUS.md` (`codex/transfer-20261206`) `65121f26`)**
   - *Locations:* `manuscript/main.tex:12`, `manuscript/sections/sec_f1_f4_assembly_and_tree3.md:54-65`, `manuscript/sections/sec_e1_e11_geometry_and_spindle.md:46-60,96`, `RESEARCH_STATUS.md:3,7,17,27` (`codex/transfer-20261206`).
   - *Fix:* Remove blanket claims that all underlying `R2`/`E11-05` mathematical & Lean proofs are complete; expose all open analytic/geometric premises as explicit conditions in Theorem 8.5(i) and Section 8.5; disclose weakest Protocol B state (`Argued`) and Protocol C contracts (`A2ControlledDescentContract`, `CombStartupAndPaddingContract`).
2. **`PB-M2-B02` — Five Disconnected Lean Islands & Missing `A1Decoder.lean` in `closure/protocol_c_lean/` (`origin/main`)**
   - *Locations:* `closure/protocol_c_lean/ProtocolC/` (missing `A1Decoder.lean`), `TargetIFormula.lean`, `FriedmanBridge.lean:700-818`.
   - *Fix:* Sync `A1Decoder.lean` into `closure/protocol_c_lean/ProtocolC/` (`origin/main`) and add `AssemblyBridge.lean` instantiating `FriedmanBridge.RWProofSystem` with `TargetCalculus.RWProof` / `rwLen` / `exists_u_I_form`, proving `TargetCalculus.I_sat_arith u ↔ A1Decoder.I_sat u`, and composing with `A1Decoder.a1_decoder_sound`.
3. **`PB-M2-B03` — `B1-03 → B2-03` Formula-Language Seam Mismatch (`77f93c82` `<`-language vs `628023bb` `=`-language)**
   - *Locations:* `neon_tracks/track_03_b1_b3/price_b1_b3_derivations.py:1255-1266,1299-1302,1390`, `neon_tracks/track_03_b1_b3/derivation_package.json`, `neon_tracks/track_10_e11_f/assemble_f1_f4_tree3.py:471,579`, `manuscript/sections/sec_b1_b6_law_and_spectral.md:28`.
   - *Fix:* Pin `negated_a1_exists_u_I_u` in Track 03 / F1 to `!("628023bb...")` (`22,992` chars, `=`-language) matching `B1-03` and `prove_b2_03_contraposition` bit-for-bit, with `tree3_direct_witness_order_translation.py` explicitly bridging `628023bb` (`=`-language) ↔ `6f73d38e` (`<`-language) at the exit seam.
4. **`PB-M2-B04` — Wrong R1 `(C, W)` Parameters in `PC-3` `ReceiptComposition.lean::r1_concrete_headroom`**
   - *Locations:* `closure/protocol_c_lean/ProtocolC/ReceiptComposition.lean:34,1152-1167`, `closure/protocol_c_lean/PC3_REPORT.md:113`.
   - *Fix:* Change hypotheses from `C + 14 < 2^7, W + 64 < 2^26` (`< 2^630`) to `C + 14 < 2^18, W + 64 < 2^49`, yielding `oneSidedBound S C W < 2^998 < 2^1000 < tower 5` via `oneSidedBound_lt_pow2` (genuinely covering actual closed R1's `C = 210,715`, `W = 317,387,904,931,840`, `980`-bit RW bound).

### `MAJOR` (5 Findings)

5. **`PB-M2-M01` — `PC-4` `VerifiedReplay.lean` `dedRWCost` Metric Drift & Shard 4 Placeholder / Stale R1 Cap (`1 << 64`, `4564` / `528`)**: Distinguish shared-DAG AST cost from unshared `tree3_rw_bar` ASCII length; update `export_lean_cert.py:462-464` to R1's actual `980`-bit RW cap and PR rank `87`.
6. **`PB-M2-M02` — Stale Pre-R1 `manuscript/GATE_RESULT.md` & 10 Hardcoded Local Paths**: Refresh Gate 1 on the post-R1 snapshot (`154`-bit ordered rollup, updated digests for `main.tex`, `main.pdf`, `manuscript.md`, `sec_b1_b6`, `sec_f1_f4`) and remove all 10 hardcoded Windows/toolchain paths.
7. **`PB-M2-M03` — `closure/r1_replay/r1_pr_rank_audit.json` Conflates Exploratory `528` with Closed R1 `87`**: Separate `closed_r1_reachable` (`max_rank = 87`, `bare_pr_rank = 85`) from `exploratory_directory_scan` (`count = 4564`, `max_rank = 528`).
8. **`PB-M2-M04` — 21 Legacy Closure Python Scripts Contain Hardcoded Local Paths**: Sanitize hardcoded paths across `r1_replay` (5), `r2_b6_cap_rows` (3), `r2_swap_contraction` (2), `r2_compiled_successor` (8), and `e11_spindle_cut` (3). (`protocol_c_lean` has `0` leaks.)
9. **`PB-M2-M05` — Protocol C Clause 3 Literature Alignment in Manuscript (`F-LIT-01`, `F-LIT-02`, `F-NONPUB-01`)**: Update `main.tex`, `sec_a1_a4`, and `sec_r2_a2` to cite Aehlig–Beckmann (2010 APAL), verify Friedman (2001 JCT-A 95) theorem numbering against the published PDF, and separate unreviewed FOM #271–#273 posts from peer-reviewed sources.

### `MINOR` (4 Findings)

10. **`PB-M2-m01`** — Remove UTF-8 BOM from `manuscript/RELEASE_MANIFEST.json` for RFC 8259 strict JSON compliance.
11. **`PB-M2-m02`** — Add a concise Symbol-Length Metric Glossary explaining `Receipt.one_sided()` (`2*N*L + L`) vs Eq. (1.2) `L_RW^A3` (`8*N*S + 2*S`), and partial (`950005c7` `< 2^736`) vs closed subtotal receipts.
12. **`PB-M2-m03`** — Harmonize `sec_b1_b6_law_and_spectral.md` line 79 (`< 2^{980}` ledger parenthetical) with `.tex` Table 4.1.
13. **`PB-M2-m04`** — Fix agent labels in `PROTOCOL_B_C_GOVERNANCE_DRAFT.md` (`LB-01` → `PC-1`, `LB-07` → `PC-3`).

### `CLEAN` (7 Verified Seams)

- **`PB-M2-C01`**: `PC-2` `TargetIFormula.lean` matches Python `tree3_independent_coordinates.py` and `R1` `B1-03` consequent bit-for-bit (`6f73d38e`, `628023bb`, `3d7ade98`).
- **`PB-M2-C02`**: `PC-1` `A1Decoder.I_sat` and `PC-2` `TargetIFormula.I_sat_arith` match quantifier-for-quantifier and convention-for-convention (Gödel $\beta$, Horner signs, `32*H*q`, `128*H*T < q`).
- **`PB-M2-C03`**: `tower` (`e_k`), `iterExp`/`E_iter`, `ordCap`, and `flatCodecBound` are 100% consistent across manuscript and Lean.
- **`PB-M2-C04`**: `RELEASE_MANIFEST.json` `21/21` on-disk SHA-256 digests and `manuscript.md` `8/8` verbatim section inclusions pass with `0` mismatches.
- **`PB-M2-C05`**: Closed `R1` (`B1-03`) replay arithmetic and 99-obligation F2 subtotal rollup (`L_subtotal ≤ e_27 ≪ e_1000`, `973` tower levels headroom) are verified consistent.
- **`PB-M2-C06`**: Recent `R2`/`E11` closure shards (`P10-2b < 2^964`, `Q2 < 2^602`, `950005c7`/`d122008b < 2^736` partial) are internally consistent and honestly scoped.
- **`PB-M2-C07`**: `closure/protocol_c_lean/` (`origin/main`) has `0` `sorry`, `0` `native_decide`, `0` hardcoded paths, and only 2 peer-reviewed published axioms (`PA-01`, `PA-02`).

---

## 5. Recommended Remediation Order Before Release

1. **Patch `PC-3` (`PB-M2-B04`) & Sync/Bridge `PC-1..PC-5` (`PB-M2-B02`)**: Update `r1_concrete_headroom` to `C + 14 < 2^18, W + 64 < 2^49` (`< 2^998 < 2^1000`); copy `A1Decoder.lean` into `closure/protocol_c_lean/ProtocolC/` (`origin/main`) and add `AssemblyBridge.lean`.
2. **Fix `B1-03 → B2-03` Pin (`PB-M2-B03`) & Refresh `GATE_RESULT.md` / `RELEASE_MANIFEST.json` (`PB-M2-M02`, `PB-M2-m01`)**: Align `negated_a1_exists_u_I_u` to `=`-language `!("628023bb...")`, re-run Gate 1 cleanly without local paths, and re-save `RELEASE_MANIFEST.json` without BOM.
3. **Align Manuscript Reporting with Protocol B & `65121f26` (`PB-M2-B01`, `PB-M2-M05`, `PB-M2-m02`, `PB-M2-m03`)**: Update `main.tex`, `sec_f1_f4`, `sec_a1_a4`, `sec_b1_b6`, and `sec_r2_a2` so every open analytic/geometric premise and Protocol B state (`Argued`) is exposed honestly.
4. **Clean Metadata & Path Hygiene (`PB-M2-M01`, `PB-M2-M03`, `PB-M2-M04`, `PB-M2-m04`)**: Clarify `VerifiedReplay` cost naming & R1 node cap (`< 2^980`, PR rank `87`), split `r1_pr_rank_audit.json`, sanitize the 21 legacy Python scripts, and fix the 2 labels in `PROTOCOL_B_C_GOVERNANCE_DRAFT.md`.
