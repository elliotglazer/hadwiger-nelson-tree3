# `REL-DOCS` Staging Report — `diophantine-z-q`-Style Public Repository Documentation Package

- **Date:** 2026-12-07
- **Governance Standard:** Modeled on `https://github.com/elliotglazer/diophantine-z-q` + Edition 2 Protocol B and Protocol C (`https://github.com/elliotglazer/protocols`).
- **Ownership Hygiene:** Staged strictly inside `release_docs/` under the Neon-owned release staging tree. Root `README.md`, `RESEARCH_STATUS.md`, and Astra's `unit-distance-cutoff/` were treated strictly read-only (`0` writes, `0` `__pycache__`).
- **Status Honesty Check:** Every file states explicitly that the unconditional `TREE(3)` vertex bound remains **OPEN** (`R1` and `R3` closed; `R2`, `E11-05`, and full unconditional `Protocol C` formalization open). All Protocol C Lean modules are reported strictly as *Protocol C formal verification relative to the two listed peer-reviewed published-theorem assumptions* (`PA-01` Kruskal 1960, `PA-02` Friedman 2001 JCT-A 95) and explicit conditional contracts.
- **Mailbox Exclusion Check:** Zero literal Astra–Neon mailbox transcripts or internal relay paths included; every substantive mathematical counterexample and repair is preserved purely as reproducible mathematical audit documentation.

---

## 1. Staged Deliverables Inventory (13 Public Docs + This Report = 14 Files)

| File (Relative to `release_docs/`) | Bytes | SHA-256 | Role |
|---|---:|---|---|
| `closure_ARTIFACT-INDEX.md` | 22,230 | `9b7461327acf6eca27b776d431c53bd47fd4da0a032f93a0efb50dc1d9a45aa7` | Complete artifact index across all 12 `closure/` shards (`r1_replay`, `r2_b6_cap_rows` Phases 1–17, `r2_swap_contraction`, `r2_compiled_successor` Phases 1–5, `r2_compiled_rect`, `r2_evaluator_induction`, `r2_joining_pairing`, `r2_clipping`, `e11_spindle_cut` Phases 1–10, `e11_edge_defects`, `e11_placement`, `protocol_c_lean`) with SHA-256s, RW bounds, and replay commands |
| `closure_DEPENDENCIES.md` | 12,958 | `bfbf818bbb596a33919d946392a04045af325807c4290ea7b404d9ac480f0944` | Exact machine-verified dependency graph (Mermaid + tables) across `closure/`, `unit-distance-cutoff/`, and `protocol_c_lean/`, plus explicit open upstream boundaries |
| `closure_CORRECTIONS.md` | 13,427 | `43e5fa9bdf22248b4790db490a198623967cd702709aae8db626e6de0710e740` | Permanent mathematical ledger of 8 substantive counterexamples & repairs (`Tree3SplitMassCounterexample`, `col 0 h=1->2` `sh' <= sh` catch & common-denominator repair, depth-2 cyclic `-96,796,672` vs `-405,682,688`, E11 `MISMATCH-1` `188` vs `914`, E11 `32/2048` `Bad_sep` bottleneck lift, R2 vs FineBox `(h=5, w=7)` & `(h=6, w=21)` non-transfer, `col 84` Field-5 totality-only catch, and Protocol C Clause 3 FOM #271–#273 exclusion) |
| `CONTRIBUTING.md` | 4,550 | `ef3b63a7e184add99ff088d8edfb467a28872265d1e3463fd32abe48a7be59b8` | Public contributor and review guide (`diophantine-z-q` style + Protocol B/C Edition 2) |
| `CITATION.bib` | 4,554 | `510beaf7dcd244a69fe714110b8edf876165f2ebe761f2a6dc75bfe12ee6bf9c` | BibTeX entries for the repository, Protocol B/C Edition 2, PA-01/PA-02, and final peer-reviewed background literature (incl. Aehlig–Beckmann 2010 APAL) |
| `CREDITS.md` | 4,096 | `c65a2f38c9ada9eda6bc907739dc097bb0bc89255928c5ab484c5058114e9cad` | Joint Elliot Glazer / Astra / Neon contributor provenance and non-overlapping lane attribution |
| `AGENTS.md` | 3,883 | `78819a428e7b37a6782cd81ed89ef41ca039126364f603d00c0175e1653c8bd3` | Agentic research, audit-integration, ownership, and Protocol B/C reporting rules |
| `docs/research-review/README.md` | 5,543 | `8696f48d85762eec85f79e6b1b0bcfdd0dc3c22911b7056f277c590b3423ebd7` | Protocol B (Edition 2) & Protocol C (Edition 2) review policy and PR checklist |
| `docs/audit-history/PROTOCOL.md` | 4,222 | `061c5d8bf9c9a9f81d7fba7aada810fcbbe1b56db37ec27a2d5a44d1d9d109d7` | Audit-integration protocol modeled on `diophantine-z-q/docs/audit-history/PROTOCOL.md` |
| `docs/audit-history/2026-12-06-R1-closure.md` | 4,203 | `17ca6133f787d1d094bac995bc97922b37ae790865da8f19e391935434a56922` | Dated audit dossier for closed R1 (`B1-03`, `71308ec2...`, `< 2^980`, PR rank `87`, `e_27` subtotal) |
| `docs/audit-history/2026-12-07-R2-b6-and-source-audit.md` | 5,735 | `cc102654a220debeff8889425fea4b5d267599e5fc7ce83b5ddc93e0edf5f729` | Dated audit dossier for R2 (`r2_b6_cap_rows` Phases 1–17, `r2_swap_contraction`, `r2_compiled_rect`, `r2_compiled_successor`) |
| `docs/audit-history/2026-12-07-E11-spindle-audit.md` | 4,547 | `2c6958fe647dfd8c27141ebac15fc63efeb9c33765af5e90dedb89483af10bdb` | Dated audit dossier for E11-05 (`e11_spindle_cut` Phases 1–10, `e11_edge_defects`, `MISS-1`..`MISS-5`) |
| `docs/audit-history/2026-12-07-Protocol-C-lean-audit.md` | 5,801 | `c93e665036cb7af5267edbf7442c0f6d09cfb49020cb03e5f4b9951821f2f6a2` | Dated audit dossier for Protocol C Lean `v4.30.0-rc2` formalization (`PC-2`..`PC-5`, `#print axioms`, Clause 3) |

---

## 2. Automated Hygiene & Portability Audit Summary

- **Hardcoded path regex (local file-URI schemes, Windows drive paths, user-home dirs, internal scratch dirs):** **`0`** hits across all 14 files.
- **Mailbox / relay leak regex:** **`0`** hits across all 14 files.
- **Relative Markdown link integrity:** **`0`** broken links across all 14 files.
- **Peak memory during inspection & audit:** `< 100 MB` RSS (`< 200 MB` budget).
- **Recommended merge placement in public `elliotglazer/hadwiger`:**
  - `closure_ARTIFACT-INDEX.md`, `closure_DEPENDENCIES.md`, `closure_CORRECTIONS.md` $\to$ `closure/ARTIFACT-INDEX.md`, `closure/DEPENDENCIES.md`, `closure/CORRECTIONS.md` (or kept with `closure_` prefix if placed at top level after maintainer approval).
  - `CONTRIBUTING.md`, `CITATION.bib`, `CREDITS.md`, `AGENTS.md`, `docs/research-review/README.md`, `docs/audit-history/*` $\to$ repository root / `docs/` during coordinated release PR.
