# PC-5 Final Report: Faithful Published-Theorem Axioms, Kruskal `TREE(3)` Definition, Friedman/Buchholz Bridge & Edition 2 Protocol B/C Governance Package

**Agent:** Protocol C Agent 5 (`PC-5`)  
**Toolchain:** Lean `v4.30.0-rc2` (`Init` ONLY — **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, **zero hardcoded filesystem paths**)  
**Governance Reference:** `elliotglazer/protocols` Framework Edition 2 (November 13, 2026) — verbatim `Protocol_B.md` & `Protocol_C.md` checked directly.

---

## 1. Owned Deliverables & Clean Build Metrics

| File | Bytes | SHA-256 | Clean Compile Time | Peak RAM | `.olean` Size | Status |
|---|---:|---|---:|---:|---:|---|
| `ProtocolC/Tree3Def.lean` | 33,463 | `13FBB9E8D02D26816736747C95CC1BB45A1D41AE21628B5AE90476FD9F72A82E` | `3.15s` | `410.5 MB` | `2,365,040 B` | **PASS** (0 errors, 0 warnings) |
| `ProtocolC/PublishedAssumptions.lean` | 16,904 | `032FC21A1FA3EE391808E91646BE7E474ABEE32534DAA08BEADEE9BA9E285FC8` | `1.17s` | `291.5 MB` | `476,288 B` | **PASS** (0 errors, 0 warnings) |
| `ProtocolC/FriedmanBridge.lean` | 35,765 | `E59E13D6507091AC9EC28CC15EFE37F3378FDFD7164B0E9BD3B3EA5CAEABD13A` | `1.94s` | `358.0 MB` | `1,476,264 B` | **PASS** (0 errors, 0 warnings) |
| `PROTOCOL_C_ASSUMPTIONS.md` | 12,524 | `50B6480530575C6ABEF3E89577859545E5F93BDCBD6C151A344A7D83FC14E562` | — | — | — | **COMPLETE** |
| `PROTOCOL_B_C_GOVERNANCE_DRAFT.md` | 28,266 | `6AB853582C2DF0740FF29825094475885D816ABD014695AF3EAF80AE1423F6DA` | — | — | — | **COMPLETE** |

- Total clean build time: **`6.26s`**, max peak RAM: **`410.5 MB`** (well under `1,024 MB` limit).
- Hygiene audit: **`0`** `sorry`/`admit`/`native_decide`/`unsafe` occurrences, **`0`** hardcoded filesystem paths.

---

## 2. Compiled Theorems & Machine-Verified `#print axioms` Audit

### 2.1 `ProtocolC/Tree3Def.lean` (ZERO custom axioms!)
- Concrete finite `k`-labeled rooted unordered trees (`LTree k`), vertex count (`LTree.size`), label occurrence (`LTree.hasLabel`), exact Kruskal (1960) / Friedman inf-preserving, label-preserving homeomorphic tree embedding (`Embed`), valid Kruskal sequences (`IsValidTreeSeq k`), prefix closure (`IsValidTreeSeq.take`), length existence/bounds (`HasValidTreeSeq`, `TreeSeqLenBound`), and explicit finite enumeration of bounded-size trees (`treesOfSizeLE`, `mem_treesOfSizeLE`).
- Proved theorems & exact `#print axioms`:
  - `Embed.refl`, `Embed.trans` → `[propext, Quot.sound]`
  - `Embed.size_le`, `tree1_exact` (`TREE(1) = 1`), `tree2_exact` (`TREE(2) = 3`), `tree3_has_len_6` (`TREE(3) ≥ 6`), `tree3_has_len_4` (`TREE(3) > 3`), `mem_treesOfSizeLE` → `[propext, Classical.choice, Quot.sound]`

### 2.2 `ProtocolC/PublishedAssumptions.lean` (ONLY 2 peer-reviewed published axioms; ZERO opaque types; ZERO project/FOM axioms!)
- Declares ONLY two faithful peer-reviewed published-theorem axioms:
  1. `kruskal_tree_theorem_1960` — J. B. Kruskal, *Trans. AMS* 95(2):210–225 (1960).
  2. `friedman_2001_n4_lower_bound` — H. M. Friedman, *J. Combin. Theory Ser. A* 95(1):102–144 (2001), weakened to `∃ w : List (Fin 4), IsBlockBadWord 4 w ∧ B_iter 5 1 < w.length`.
- **Formally proved in Lean** directly from `kruskal_tree_theorem_1960` via König's Lemma (zero extra axioms):
  - `kruskal_finite_bound`, `TREE (k : Nat) : Nat`, `TREE_spec_bound`, `TREE_spec_exists`, `lt_TREE_iff`, `lt_TREE_of_valid_seq`, `TREE_eq_of_exact`, `TREE_one_eq` (`TREE 1 = 1`), `TREE_two_eq` (`TREE 2 = 3`), `TREE3`, `six_le_TREE3` (`6 ≤ TREE3`), `three_lt_TREE3` (`3 < TREE3`).
  - Exact `#print axioms` for all of the above: `[propext, Classical.choice, Quot.sound, ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960]`.

### 2.3 `ProtocolC/FriedmanBridge.lean` (All Section 3 & Lemma 8.2 inequalities + Master Bridge Theorems!)
- **Unconditionally proved inequalities** (`#print axioms`: `[propext, Quot.sound]` ONLY — not even `Classical.choice`!):
  - `pow2_dominates_1024_sq` (`∀ u ≥ 32, 1024 * u^2 < 2^u`)
  - `tower_quad_init` (`L ≤ tower 1000 → 1024 * L^2 < tower 1001`)
  - `z_init_lt_tower_1001` (`L ≤ tower 1000 → z_init L ≤ 1024 * (tower 1000)^2 ∧ z_init L < tower 1001`)
  - `sentinel_godel_bound` (`L ≤ tower 1000 → 2^(8*L + 1) < tower 1002 ∧ tower 1002 < tower 1006`)
  - `pr_rank_control_bound` (`max 20 (276 + 9) = 285 ∧ 285 < tower 4 ∧ 285 ≤ 2^(2^1000)`)
  - `initial_vertex_quad_bound` (Proposition 3.3(2): `≤ 8L^2 + 32L + 29`)
  - `tower_conversion_lemma_8_2` (Lemma 8.2: `E_iter r (c * (N + 1)^d) ≤ tower (h + r + 2)`) & `subtotal_lt_tower_1000` (`tower 27 < tower 1000`)
  - `hierarchy_comparison_lemma_3_10` (Lemma 3.10: `∀ d t, 1 ≤ t → 2 * H_iter d t ≤ A_ack (max 1 d) (2 * t)`)
  - `guarded_tree_size_budget` (Theorem 3.11(2): `d + 2 + u + W_weight d * u + (scale d - 1) ≤ scale d * u`)
  - `startup_padding_le_B5` (`d ≤ 2^(2^1000) → x ≤ tower 1006 → B_pad d x ≤ B_iter 5 1`)
- **Published-axiom startup & Master Bridge theorems:**
  - `startup_padding_lt_n4` → `[propext, Quot.sound, ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound]`
  - `rw_proof_implies_valid_tree3_seq_witness` (`∃ u, HasValidTreeSeq 3 (u + 1) ∧ sys.I_sat_arith u`) → `[propext, Quot.sound, ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound]`
  - `rw_proof_implies_witness_lt_TREE3` (`∃ u, u < TREE3 ∧ sys.I_sat_arith u`) → `[propext, Classical.choice, Quot.sound, ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound, ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960]`

---

## 3. Critical Protocol C Clause 3 Published-Source Audit Findings

1. **`F-NONPUB-01` — FOM #271, #272, #273, #273 Reply (March 2006) are NOT peer-reviewed published theorems:**  
   These are moderated electronic mailing-list postings on the FOM list (and FOM #272 Lemmas 1(ii)–(iii) & 3–4 even required an explicit project repair in Section 3.5). Under Protocol C Clause 3 (*"Unpublished, disputed or unknown results cannot be listed as published-theorem assumptions. Prove them in the project, or state a conditional target with the premise exposed"*), **ZERO FOM postings are declared as axioms**:
   - The `n(4) > B^5(1)` lower bound is sourced exclusively from peer-reviewed **Friedman (2001), *Long Finite Sequences*, *JCT-A* 95(1):102–144** (`PA-02`).
   - The 14-starter + 5-comb startup & all-1 guarded-tree padding construction is exposed explicitly as a conditional theorem hypothesis (`CombStartupAndPaddingContract`) in `FriedmanBridge.lean` until formalized inside Lean.
   - The $H_0 \to H_1 \to H_2$ extractor + rank-28 lifetime control is exposed explicitly as a conditional theorem hypothesis (`A2ControlledDescentContract`) until wired to the formal Lean proofs of Sections 2 & 3.1–3.4.
2. **`F-LIT-01` — Friedman (2001) exact theorem number check:**  
   Section 3.5 cites `[Friedman 2006, FOM #272; Long Finite Sequences, Theorem 8.4]` for `n(4) > B^{B(187196)}(1)`. Because the JCT-A 95 (2001) numbering vs Friedman's lecture-notes numbering can differ (Section 6 / Theorem 6.8 vs Theorem 8.4), this is logged as an explicit Protocol B outside-review verification item against the final JCT-A 95 PDF.
3. **`F-LIT-02` — Aehlig–Beckmann preprint vs final published version:**  
   Section 1.2 cites `[Aehlig--Beckmann 2007]` (Swansea report `CSR15-2007` / `arXiv:0712.1499`). Under Protocol C Clause 3, the bibliography should cite the final peer-reviewed publication: **K. Aehlig & A. Beckmann, *"On the computational complexity of cut-reduction"*, *Annals of Pure and Applied Logic* 161(6):711–736 (2010)** (background reference only; not an axiom).
4. **Protocol C Clause 4 (Computation Discharged):**  
   External Python exhaustive checks (`tree3-comb-startup.py`, `audit_r2_lifetime_and_startup.py`, `assemble_f1_f4_tree3.py`) are explicitly marked in `REVIEW_LEDGER.md` as external attestations (NOT kernel-discharged), while all `Tree3Def`, `PublishedAssumptions`, and `FriedmanBridge` proofs are 100% kernel-checked in Lean `v4.30.0-rc2`.
