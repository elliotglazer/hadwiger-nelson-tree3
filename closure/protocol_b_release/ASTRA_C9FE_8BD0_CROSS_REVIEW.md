# Cross-Review of Astra Checkpoints `c9fe9cf8` and `8bd03b30`

**Audited commits:**
- `c9fe9cf8bbe58badcab187bcd661a19e71cbea64` — *Verify signed physical readback and exact original calculus components* (`88` files changed, `+23,165 / -11`)
- `8bd03b30b181599eca9c1c1f08a0809e536fe950` — *Cross-check Neon extraction and certify original physical tent decisions* (`32` files changed, `+4,435 / -3`)

**Audit method:** Strictly read-only inspection (`python -B`, `PYTHONDONTWRITEBYTECODE=1`) of commit trees, cryptographic SHA-256 digests, internal receipt consistency, Lean 4.30.0-rc2 source hygiene across all newly added/modified `.lean` files (plus the 28-file `original-increment.zip` archive), and exact structural formula-DAG clause overlap against our pinned `08ae60bf` (`cutoff-e11-d4-packing-residue-flat-coordinate-rows-head.json`, `789` `raster_hyps` on `V0`, `578` `pack_hyps` on `V3`).

---

## 1. Independent SHA-256 & Receipt Verification

All three primary target artifacts and every internal cross-referenced receipt hash matched **100% bit-for-bit**:

| Artifact (repo-relative) | Expected SHA-256 | Independently Verified SHA-256 | Bytes | Status |
|---|---|---|---:|---|
| `unit-distance-cutoff/tree3-d4-r2-physical-readback.json` | `64978ae7814b0b4dcaf3fce3057c132cb221824abe3fed9652347afa83f6c838` | `64978ae7814b0b4dcaf3fce3057c132cb221824abe3fed9652347afa83f6c838` | 2,479 | **EXACT MATCH** |
| `unit-distance-cutoff/tree3-d4-universal-discrepancy-rw-replay.json` | `c4f5d6f28fbb87d46cbe4c6c1cf8faa243e761870d4020a61917a299738b0613` | `c4f5d6f28fbb87d46cbe4c6c1cf8faa243e761870d4020a61917a299738b0613` | 5,137 | **EXACT MATCH** |
| `unit-distance-cutoff/tree3-stage-seed-literal-rw/Compiler/original-increment.zip` | `03ec7293944b3f77cebcd98f0106f213588adc73940ba9302b2c396ea3511bd5` | `03ec7293944b3f77cebcd98f0106f213588adc73940ba9302b2c396ea3511bd5` | 133,718 | **EXACT MATCH** |
| `unit-distance-cutoff/tree3-d4-ground-universal-rw-706-head.json` | *(recorded in commit)* | `814cd50edb7cac390a5f0282aceb84958543eeea8d380d75bcf45aaff415e0e3` | 779,187 | **VERIFIED** |
| `unit-distance-cutoff/tree3-d4-ground-universal-rw-length.json` | *(recorded in commit)* | `157f44c52f43a2cfdeeee10d689905d3d006ba9299c67f14d19c424dc7930c72` | 843 | **VERIFIED** |
| `unit-distance-cutoff/tree3-neon-extraction-cross-review.json` | *(8bd03b30)* | `bf35125caed62ffc1cedbf0b8e0dbab6bb7c9006874847dc1f5fe4212df8075a` | 6,468 | **VERIFIED** |
| `unit-distance-cutoff/cutoff-e11-phase10-physical-tent-decisions.md` | *(8bd03b30)* | `9fc51e7b0e07700bc73fdc8b917e41f5ceac8950a80b77e8a1c179392828a3d1` | 4,458 | **VERIFIED** |
| `unit-distance-cutoff/cutoff-e11-first-mark-phase10-weighted-mean-tent-queries-price.json` | *(8bd03b30)* | `c31acb5a08e2a633f2dca6f715b555471f3b92062bf9c2a143f1eb0325e33b8d` | 566 | **VERIFIED** |
| `unit-distance-cutoff/cutoff-e11-first-mark-phase10-weighted-mean-tent-queries-head.json` | *(8bd03b30)* | `528a482960df8d7dc26b92ad35aa1292211f8e92832e050d93cfc4eb752976b5` | 538,106 | **VERIFIED** |
| `unit-distance-cutoff/cutoff-e11-packing-protocol-c/cutoff-e11-first-mark-phase10-weighted-mean-tent-queries-local-nd.json.gz` | `4eb32544b5a75fb4c0003c57a2b2b782130f3b24e5b7387680f43f66d21a7b78` | `4eb32544b5a75fb4c0003c57a2b2b782130f3b24e5b7387680f43f66d21a7b78` | 47,084 | **EXACT MATCH** |
| `unit-distance-cutoff/cutoff-e11-packing-protocol-c/cutoff-e11-first-mark-phase10-weighted-mean-tent-queries-local-lk.json.gz` | `1157dc1bf2d9c5890d926e8c17c985d54d32fdfcbd9cd0df4626567f124fd9e6` | `1157dc1bf2d9c5890d926e8c17c985d54d32fdfcbd9cd0df4626567f124fd9e6` | 47,885 | **EXACT MATCH** |
| `unit-distance-cutoff/tree3-stage-seed-literal-rw/OfficialCompiler/ScratchIncrement.json` | *(c9fe9cf8)* | `a1bde17d6733301bc1fcb3b2c8b0c811cba3be43a97ec2cde51a9a4b8bbde5cd` | 808 | **VERIFIED** |
| `unit-distance-cutoff/tree3-stage-seed-literal-rw/OfficialCompiler/ScratchIncrementSite.json` | *(8bd03b30)* | `d41b0858ad833ed61309b73308b2cc25a56f42bde417d9b8a9de84ad5e1cd769` | 820 | **VERIFIED** |
| `unit-distance-cutoff/tree3-stage-seed-provisional-traces/scratch-physical-inc-concrete.jsonl.gz` | `8808566b337b3676dfbd0749fbcc31e426780c49aa80fd433a586c0d05c1db30` | `8808566b337b3676dfbd0749fbcc31e426780c49aa80fd433a586c0d05c1db30` | 24,202 | **EXACT MATCH** |
| `unit-distance-cutoff/tree3-stage-seed-provisional-traces/scratch-physical-inc-concrete-suffix.jsonl.gz` | `15773b1d62c8380c5b6bedae849552cf027e625beb447753b7751a526e6b8a86` | `15773b1d62c8380c5b6bedae849552cf027e625beb447753b7751a526e6b8a86` | 9,541 | **EXACT MATCH** |

### Internal Receipt Cross-Checks (All Passed 100%)
- **`tree3-d4-r2-physical-readback.json`**: All **4/4** Lean module hashes (`Tree3D4R2PhysicalRetention.lean`, `Tree3D4R2AllRadii.lean`, `Tree3D4R2PhysicalLeastWords.lean`, `Tree3D4R2PhysicalAffineRows.lean`) match on disk. Reported axioms for all 10 exported theorems are standard `[propext, Classical.choice, Quot.sound]`.
- **`tree3-d4-universal-discrepancy-rw-replay.json`**: Structural digest of `tree3-d4-ground-universal-rw-706-head.json` recomputed independently as `333f84db3be4fc81fd4b52d8ee90cb2adac3f8c3780e4488c7792e271f024e62`, matching `full.full` and `tree3-d4-ground-universal-rw-length.json` bit-for-bit. Exact unshared literal length **`rwLen = 25,740,674,785`** verified strictly in `[2^34, 2^35)` (`17,179,869,184 <= 25,740,674,785 < 34,359,738,368`). Focused sub-proof lengths: `Tree3D4UniversalUnderflow` = `12,001,925`, `Tree3D4CanonicalMultiply` = `15,255,986`, `Tree3D4Rank50Total` = `1,822,855` (4/4 artifact hashes match); final specialized cuts: numerator `1,986,222,206`, denominator `360,631,763`, underflow comparator `28,358,275`. Notably, `D4UniversalCapRW.literal` is reported **axiom-free** (`does not depend on any axioms`).
- **`original-increment.zip` & `OfficialCompiler`**: All **28/28** `.lean` files inside `original-increment.zip` (`31,737` total lines) plus `OfficialCompiler/SeedStage/ScratchIncrement.lean` (`2,819` lines) match `original-increment.json` (`29/29` hashes). Both `original-increment.json` (`actual_rwLen_upper = 34,125,553,442,359,477,517,846,934,505,939,960,397,824`, exact max width `35,575,881`, `1,175` native inferences / `650,138` unfolded NatDed nodes) and `OfficialCompiler/ScratchIncrement.json` (`actual_rwLen_upper = 43,284,146,650,347,911,373,536,154,317,678,152,843,264`, official context width `37,754,435`) satisfy **`rwLen < 2^135`** (tight: `>= 2^134`). In `8bd03b30`, `OfficialCompiler/ScratchIncrementSite.json` (`1,209` native inferences / `650,172` unfolded NatDed nodes, context width `42,466,380`, `actual_rwLen_upper = 69,288,390,444,416,978,355,043,038,905,231,480,979,456 < 2^136`) matches `scratch-physical-inc-concrete.jsonl.gz` (`8808566b...`) and both `SeedStage/ScratchIncrementSite*.lean` hashes.
- **`frontend-transfer/zero-literal-verified.json` & `zero-dp-verified.json`**: All **12/12** Lean module hashes and **3/3** generator hashes match on disk; direct literal upper bound `3,663,106,511,886,478,567,292,148,476,862,297,440,256 < 2^132` (`105` native inferences, `117` unfolded nodes, exact max width `175,813,961`), independent official analyzer DP upper bound `52,157,556,367,801,830,079,111,672,777,228,588,056,576 < 2^136` (conservative width `341,523,285`).
- **Neon extraction cross-review (`8bd03b30`)**:
  - `tree3-neon-extraction-cross-review.json` matches our local `protocol_c_lean` sources **15/15** bit-for-bit for commit `84ab2ec2` (`ProtocolC.A2Discharged`) and **27/27** bit-for-bit for commit `8410b39f` (`ProtocolC.UnconditionalCutDAGToTree3`).
  - `OfficialCompiler/sources.sha256` matches our local `protocol_c_lean` sources **9/9** bit-for-bit.
  - Astra confirmed `ProtocolC.A2Discharged.a2BoundedRankDescentContract_discharged` uses only `[propext, Classical.choice, Quot.sound]`, and both `unconditional_rwProof_to_I_sat_lt_TREE3` and `unconditional_verifiedCutDAG_to_non5Colorable_graph_lt_TREE3` depend only on `[propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960, friedman_2001_n3_lower_bound]`, with zero custom unexpected axioms.

---

## 2. Lean 4 Source Hygiene Audit (`c9fe9cf8`, `8bd03b30`, and `original-increment.zip`)

We scanned all **47** newly added/modified `.lean` files across `c9fe9cf8` (`40` files) and `8bd03b30` (`7` files) — totaling **`24,900` lines** and **`2,317` theorem/lemma declarations** — plus all **28** `.lean` files inside `original-increment.zip` (`31,737` lines), after stripping comments and string literals:

| Check | `c9fe9cf8` (40 `.lean`) | `8bd03b30` (7 `.lean`) | `original-increment.zip` (28 `.lean`) | Notes |
|---|---:|---:|---:|---|
| `sorry` | **0** | **0** | **0** | Clean across all 75 files |
| `admit` (tactic) | **0** | **0** | **0** | **Disambiguation:** `Tree3D4R2PhysicalRetention.lean` lines 41, 44, 45 use `admit` strictly as a bound parameter identifier `(admit keep : ℕ → ℕ → Prop)` for optimizer admission — NOT the tactic `admit`! |
| `axiom` declarations | **0** | **0** | **0** | Zero custom axioms introduced |
| `unsafe` / `implemented_by` / `@[extern]` | **0** | **0** | **0** | Clean across all 75 files |
| `native_decide` | **24** (in 9 files) | **0** | **0** | **Strictly isolated to 9 `Tree3JoinedFillDigits*.lean` modules in `c9fe9cf8`** (see breakdown below) |

### Exact `native_decide` Breakdown (Confined Exclusively to `Tree3JoinedFillDigits*`)
- `Tree3JoinedFillDigitsBody.lean`: `1`
- `Tree3JoinedFillDigitsCold.lean`: `8`
- `Tree3JoinedFillDigitsColdBody.lean`: `1`
- `Tree3JoinedFillDigitsColumns.lean`: `2`
- `Tree3JoinedFillDigitsCompare.lean`: `2`
- `Tree3JoinedFillDigitsLT.lean`: `7`
- `Tree3JoinedFillDigitsRadix.lean`: `1`
- `Tree3JoinedFillDigitsStreams.lean`: `1`
- `Tree3JoinedFillDigitsWidth.lean`: `1`
- **All other 38 `.lean` files** in `c9fe9cf8` & `8bd03b30` — including ALL D4 physical readback modules, ALL D4 universal discrepancy/multiply/underflow/rank50 literal `RWProof` modules, ALL `FrontendZero*` modules, ALL `OfficialCompiler/SeedStage/*` modules, ALL 28 archived `original-increment.zip` files, and ALL 5 `Tree3E11*` physical tent decision modules in `8bd03b30` — have **ZERO `native_decide`**, **ZERO `sorry`**, **ZERO tactic `admit`**, and **ZERO custom axioms**.

---

## 3. Exact Clause-Overlap Audit: `333f84db` (706-Clause `25.74B` Universal Discrepancy) vs `08ae60bf` (`789` `raster_hyps`)

We independently decoded the full formula DAGs of `tree3-d4-ground-universal-rw-706-head.json` (`333f84db...`) and our pinned `cutoff-e11-d4-packing-residue-flat-coordinate-rows-head.json` (`08ae60bf7760d474f32ebc2c446459f99440447f45fa5b1aa22facfc9934f486`, `789` unique `raster_hyps` on `V0` and `578` `pack_hyps` on `V3`):

- **Exact 706-clause prefix match with `25f704fb` (`cap-nonzero-rw-706`)**: **`True` (`706/706` identical clauses)**.
- **Full 706-clause guard overlap**:
  - Verbatim in `08ae60bf` `789` `raster_hyps` (`V0`): **`656 / 706`** (`50` unused cofinal/non-raster clauses absent, all with indices in `[28..119]`).
  - Verbatim in `08ae60bf` `578` `pack_hyps` (`V0 → V3`): **`275 / 706`**.
- **Active used-clause overlap (`37` clauses actually consumed by `D4UniversalCapRW`, `rwLen = 25,740,674,785`)**:
  - Used indices: `[0..22, 242, 244, 245, 246, 471, 579, 592, 694, 700, 701, 702, 703, 704, 705]`.
  - Verbatim in `08ae60bf` `789` `raster_hyps` (`V0`): **`37 / 37` (100%, `0` missing!)**.
  - Verbatim in `08ae60bf` `578` `pack_hyps` (`V0 → V3`): **`37 / 37` (100%, `0` missing!)**.
- **Focused sub-proof overlap (all 100% verbatim in BOTH `raster_hyps` and `pack_hyps`)**:
  - `Tree3D4UniversalUnderflow` (`rwLen = 12,001,925`, `15` clauses `[0..12, 21, 22]`): **`15 / 15` raster, `15 / 15` pack**.
  - `Tree3D4CanonicalMultiply` (`rwLen = 15,255,986`, `11` clauses `[4, 6, 9, 13..20]`): **`11 / 11` raster, `11 / 11` pack**.
  - `Tree3D4Rank50Total` (`rwLen = 1,822,855`, `6` clauses `[0, 9, 10, 11, 21, 22]`): **`6 / 6` raster, `6 / 6` pack**.
- **Binder hygiene (`noShadowingNNF`)**: **`True`** (`0` shadowed binders, `24` bound number variables, `1` bound set variable `V0`, `max_bound_num = 24927`).
- **Conclusion digest**: `3d5fab9bbed448fbc636bf97ee864874a6b4e0d7ee0f4b973b74a379ba8ea94a`, proving `∀ s a m c, P549(s) → G504(s,a) → G99(2, S n, m) → G546(s, c) → ∀ t, (S t) + (D * D) ≠ S(m * c)` (i.e., `2^(n+1) * c + 1 ≤ D^2` in `TargetCalculus.naturalRelation` form).

---

## 4. Physical Tent Decision Findings (`8bd03b30`)

We independently verified all 5 ordinary analytic Lean 4 modules (`Tree3E11PositiveBoxSplit`, `Tree3E11PositiveScheduledChart`, `Tree3E11FiniteBoxTentTruth`, `Tree3E11FiniteTentSelectedChart`, `Tree3E11WeightedMeanTentQueries`), the audit logs, and the native derivation head (`77d06a7ad3c4855cd93fe03b34160d8b23fcbf369a9dfefefb613c0c51771ba1`):

1. **Analytic Lean closure (`0` `sorry`, `0` `admit`, `0` `native_decide`, standard `[propext, Classical.choice, Quot.sound]`)**:
   - Eliminates the earlier external positivity assumption by proving all-thickness closed-box splitting on the triangular mean-name schedule: a left half is retained iff it has positive volume at *every* positive thickness; otherwise the right half has positive volume at every thickness.
   - Establishes exact equivalence between fixed-thickness positive volume, positivity of the normalized E3 tent integral, and existence of precision `p` where the strict numerical threshold `2^e < numerator * 2^p` (`d = max(g, p+3)`, `P = max(k, g, face, n+1+2d)`, `e = P + 3d`) succeeds for a numerical source with absolute error `≤ 2^(-p)`.
   - Yields equality of numerical and physical decisions on every reachable child with a single shared sample sequence across all 5 colours.
2. **Native formula-head & clause overlap (`77d06a7a...`)**:
   - Structural digest recomputed independently matches `price.json` (`77d06a7ad3c4855cd93fe03b34160d8b23fcbf369a9dfefefb613c0c51771ba1`) bit-for-bit.
   - **`55 / 55` graph clauses on `V3`** lie **verbatim** in `08ae60bf`'s `578` `pack_hyps` (`0` extra graph hypotheses).
   - Outer binder `V3`, `56` inner universal binders (starting with `V31`, `V34`, `v54602`, `v54604`, `v54622`, ...), `11` stage guards, and **`noShadowingNNF = True`** (`0` shadowed binders, `546` bound number vars, `8` bound set vars, `max_bound_num = 72809`).
   - Local derivation bundle counts: `325` original ND rows (`4eb32544...`), `579` native LK rows (`1157dc1b...`), `1,205,514,067` unfolded two-sided LK nodes, provisional one-sided estimate `< 2^721` (**not yet a literal `RWProof` price**).

---

## 5. Honest Summary of Remaining Blockers

Both Astra's own scope notes and our independent audit agree completely that **the unconditional `< TREE(3)` vertex bound remains open**. Exact remaining blockers:

1. **No closed target certificate yet**: Astra's `tree3-neon-extraction-cross-review.json` confirms the conditional implication from a verified literal `RWProof` / `VerifiedCutDAG` for the exact target sentence `I` (`rwLen` within budget) to a `< TREE(3)` arithmetic graph witness, but **no end-to-end target certificate for `I` has been supplied yet**.
2. **D4 / R2 physical-to-formal gap**:
   - `tree3-d4-r2-physical-readback.json` is conditional on original all-height FineBox availability; **simultaneous optimizer admission and retention** and the bounded target-calculus deduction for the physical path remain open.
   - `333f84db` (`rwLen = 25,740,674,785`) certifies the universal discrepancy implication `S(m*c) ≤ D^2` from `P549(s)`, `G504(s,a)`, `G99(2, S n, m)`, and `G546(s, c)`, leaving the **existence and physical interpretation of those prefix, power, and change-count readings** as separate obligations.
3. **E11 physical tent numerical realization & literal RW pricing (`77d06a7a`)**:
   - Supplying `V34` numerical table entries that actually encode the original E3 mask computation with error `≤ 2^(-p)` is a separate numerical-realization obligation (not enforced by the strict comparison predicate alone).
   - `77d06a7a` carries a **provisional Python one-sided estimate `< 2^721`** and **no end-to-end kernel-certified literal `RWProof` price yet** (strictly distinct from `RWProof.rwLen` per `F-COST-01`/`F-COST-02`).
4. **Seed-stage & frontend packed-program linkage**:
   - `ScratchIncrement` (`rwLen < 2^135`), `ScratchIncrementSite` (`rwLen < 2^136`), and `FrontendZero` (`rwLen < 2^132` direct / `< 2^136` official DP) are certified conditional/local derivations; linking their machine clauses to the complete signed seed receiver and full packed program still requires separate proofs of the packed rows and scope conditions.
   - The `24` `native_decide` calls in the 9 `Tree3JoinedFillDigits*.lean` modules rely on Lean's compiler trust (`Lean.ofReduceBool` / `Lean.trustCompiler`) if incorporated into the final chain and should be replaced by kernel `decide` or explicit proofs if pulled onto the critical path.
5. **Core analytic/combinatorial obstruction (`E8BareSquareObstruction.no_path`)**:
   - Translating the remaining analytic/combinatorial obstruction (including `E8BareSquareObstruction.no_path`) into finite-arithmetic counted PA and kernel-certified literal `RWProof` remains on the #1 critical path.
6. **External verification & Euclidean closure**:
   - Independent outside review (as Astra explicitly notes, internal cross-replay does not discharge outside review) and final standard Euclidean statement packaging remain open ledger items.
