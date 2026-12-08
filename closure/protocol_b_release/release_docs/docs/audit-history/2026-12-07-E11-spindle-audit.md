# Audit Dossier: 2026-12-07 — E11-05 Spindle Cut, Survey-Bank Disjointness, Edge Defects & Open `MISS-1`..`MISS-5`

- **Date:** 2026-12-07
- **Scope:** `closure/e11_spindle_cut/` (Phases 1–10), `closure/e11_edge_defects/`, `closure/e11_placement/`, cross-checked against Astra `unit-distance-cutoff/` E11/E8/D4 heads.
- **Overall Lane Status:** **OPEN** (`e11_edge_defects` local arithmetic bridge is closed; Phases 1–10 eliminate `image`, 18-flag `truth`, all `189/189` survey-bank clauses, `Bad_sep`, all `458/458` `3c1a9573` antecedents on `V3`, and `5/6` `st_guards` below `< 2^964`; five explicit independent boundaries `MISS-1`..`MISS-5` and E8 longer-cycle isolation remain open).

---

## 1. Audited Discharges & Structural Repairs (Phases 1–10)

1. **Common-Path Cut & Edge Defects (`e11_spindle_cut` Phase 1 + `e11_edge_defects/`):**
   - Independently replayed Astra's `487ca603...` (`< 2^554`) and bound its reduced geometry premise `79e37ba0...` to upstream `(H, x, c)` (`6f7e0860...`).
   - Proved all 11 strict Moser-spindle squared unit-length defect bounds `(1 - 2/(2^28 N), 1]` (`core_five_classes_strict` `69904eef...`, `theorem_a` `a68f6212...`, `theorem_b` `ce4d946a...`) and converted Astra's `d51a24d4...` (`< 2^459`) to public enclosure inequalities (`theorem_c2` `fac0a159...`, `< 2^599`, `0` open assumptions).
2. **`image` (`e1695d3d`) & 18-Flag `truth` (`fcc9179e`) Elimination + `Bad_sep` Bottleneck Lift (Phases 6 & 8, see `closure_CORRECTIONS.md` C-05):**
   - `P6-1` (`55cfaf92...`, `< 2^439`) and `P6-2` (`9057e82b...`, `< 2^474`) eliminated `image` and `truth` without enumerating `18 * 5^7 = 1,406,250` brute-force ground rows.
   - `P6-4` (`3e1750f7...`) and `P8-0` (`56d8d14b...`, `< 2^357`) lifted the artificial `32/2048` `Bad_sep` bottleneck by instantiating `Bad_sep = empty` and routing all 18 flags (`09251d5b...`) through Angular's `f0f1e5c0...` (`< 2^614`) under the `350/2048` fine angular cap.
3. **`MISMATCH-1` Four-Bank Separation (`V(30)` Survey vs `V(3)` Packing vs `V(0)` Raster, Phases 7 & 10, C-04):**
   - Audited all four PR banks: `188`-program survey (`V30`) has `0` same-rank matches against `V0_914` (`digit` at `92` vs `115`); `V3_674` vs `V0_914` disagree on `11` ranks; `T0_616` (`3c1a9573`) is an exact `616/616` prefix of `V3_674`.
   - Phase 7 `P7-2` (`9ae4a49c...`, `< 2^606`) + Phase 8 `P8-1b` (`3ddb7b12...`, `< 2^623`) eliminated all **`189/189`** deduplicated survey-bank clauses on disjoint `V(30)`.
   - Phase 10 `P10-1b` (`c549f94c...`, 5-cut, `< 2^706`) accounted for all **`458/458`** antecedents of `3c1a9573` on `7ea9d68d`'s `(V0=914, V2, V3=674, V30=188)` registers with `0` collisions.
4. **Unit-Square Origin Core & `5/6` `st_guards` Discharge (Phase 10):**
   - `P10-1` (`fc45c545...`, `310` pure-PA lines, `PR rank = 0`, `0` BI leaves, `< 2^381`) — also live kernel-replayed verbatim `by rfl` in `ProtocolC/LiveShardChecks.lean`! — proves exact unit-square span preservation for `O = succ(O_pred) >= 1` and `st_guard[1]` at `O = 1`.
   - 17-cut assemblies `P10-2` (`68b3c3f7...`, on `7ea9d68d`) and `P10-2b` (`f0694ddc...`, on flat-coordinate-row `08ae60bf`) discharge `5/6` `st_guards` (`st_guard[0, 2, 3, 4, 5]`) at `< 2^964` (`0` open proof assumptions; `4/4` positive models and `6/6` mutation rejections passed).

---

## 2. Explicit Remaining Open Boundaries (`MISS-1`..`MISS-5` & E8 Geometry)

1. **`MISS-1` (`st_guard[1]` general radius `O >= 1`):** `30bd0c18...` (`O <= early + 2`), discharged at `O = 1` by `P10-1`, kept open for general `O = succ(O_pred)`.
2. **`MISS-2` (`law_guard[0]` halo interval contract):** `26885467...`, emitter/header placement contract.
3. **`MISS-3` (`law_guard[1]` birth forest / flat coordinate rows):** `fbb32a9d...` (`7ea9d68d`) / `9db4a155...` (`08ae60bf`, rank-631 `offset(B, L, j) = o`).
4. **`MISS-4` (Telescope schedule & R2 vs FineBox non-transfer, C-06):** Schedule parameter mismatch plus concrete fixed-word non-transfer counterexamples `(h=5, w=7)` (`R2 = [1,1,1,1,1]`, `FineBox = [0,0,0,0,0]`) and `(h=6, w=21)` (`R2 = [0,1,1,1,0,1]`, `FineBox = [1,1,1,1,1,1]`). Requires cofinal scheduled FineBox Good words or a multi-level construction.
5. **`MISS-5` (Physical angular coarse-cover bound at `T_coarse = 2^K`):** Single coarse-cover assumption on `(V36, V37)` from `f0f1e5c0`, coupled with E8 isolation of the remaining `15` four-cycles and `12` five-cycles (after the `10` triangle labels were excluded in `Tree3E8SelectedCircleSmoothing.lean`) and first-order pricing of the analytic geometry.
