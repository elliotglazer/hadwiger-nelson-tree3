# Protocol C — `PC-CANON-SHARDS` Report: Computable `checkDomain`-Certified `RWProof` Bidirectional Bridges (`Live Shards` & `exists_u_I_form` ↔ `canonAlphaNormNNF`)

- **Module:** `ProtocolC/CertifiedCanonBridgeShards.lean` (`326` lines, `19,392` bytes, `0` errors, `0` warnings)
- **Toolchain:** Lean `v4.30.0-rc2` (`Init` + `ProtocolC.{TargetCalculus, TargetIFormula, LiveShardChecks, RealShardReplay, AlphaNormalizationNoShadow, AlphaNormProofLifting, CanonicalBinderCompression, TargetFormulaAdmissibilityCert, LiveShardAdmissibilityAudit}` ONLY — **ZERO Mathlib**)
- **Build Command:** `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/CertifiedCanonBridgeShards.olean ProtocolC/CertifiedCanonBridgeShards.lean`
- **Build Time (`-j 1`):** **`5.421 s`**
- **Peak RSS (`-j 1`):** **`445.36 MB`** (strictly `< 500 MB` budget!)
- **Trust Boundary (`#print axioms` on all 25 exported declarations):** strictly `⊆ {propext, Classical.choice, Quot.sound}` (`live_shards_canon_compression_table` uses **0 axioms**; `exists_u_I_canon_metrics` uses `[propext, Quot.sound]`; all computable `RWProof` bridges use `[propext, Classical.choice, Quot.sound]`).
- **Lexical Audit (`audit_lean_axioms_and_native_decide.py`):** `0` `native_decide`, `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `unsafe`, `0` `implemented_by`, `0` `extern`, `0` `ofReduceBool`, `0` `trustCompiler`.

---

## Reusable Single-Cut Bidirectional Combinators

For ANY shadowing-free formula `φ : NNFForm` (`hns : noShadowingNNF [] [] φ = true`):
1. `canonBridgeTo φ hns : { p : RWProof [dualNNF φ, canonAlphaNormNNF φ] // checkDomain p }`
2. `canonBridgeFrom φ hns : { p : RWProof [dualNNF (canonAlphaNormNNF φ), φ] // checkDomain p }`
3. `canon_roundtrip_rwProof φ hns`: bundles both computable `checkDomain`-certified bridges.
4. `transfer_from_canon_single_cut` / `transfer_to_canon_single_cut`: transfers ANY `checkDomain`-certified proof `q : RWProof [canonAlphaNormNNF φ]` back to `RWProof [φ]` (or vice versa) in **1 single `RWProof.cut`** (with zero-cost `.wk` — exact `rwLen` proved in `transfer_from_canon_single_cut_rwLen` / `transfer_to_canon_single_cut_rwLen`).

---

## Live Shard & `exists_u_I_form` Compression + Computable Bridge Measurements

> **Scope Discipline:** Every `#eval rwLen` figure below is an **isolated bidirectional α-conversion shard-bridge measurement** (`[dualNNF φ, canonAlphaNormNNF φ]` / `[dualNNF (canonAlphaNormNNF φ), φ]`), strictly separate from any end-to-end `TREE(3)` proof-length bound.

| Formula / Shard | Source Module | Raw `nnfLen` | `canonAlphaNormNNF` `nnfLen` | Compression Ratio | Kernel Proof of `nnfLen` | Live `#eval rwLen` (`to_canon`) | Live `#eval rwLen` (`from_canon`) | `checkDomain` |
|---|---|---:|---:|---:|---|---:|---:|:---:|
| `arith_comm_assoc_target` (`72L`) | `LiveShardChecks` | `221` | `89` | **`2.48×` smaller** | `by rfl` | `6,344` | `5,816` | **TRUE** |
| `p10_1_target` (`310L`) | `LiveShardChecks` | `78,767` | `105` | **`750.2×` smaller!** | `by rfl` | `1,814,728` | `1,814,224` | **TRUE** |
| `p10_1_downstream_target` (3-node bridge) | `LiveShardChecks` | `78,655` | `63` | **`1,248.5×` smaller!** | `by rfl` | `906,095` | `905,795` | **TRUE** |
| `f1_99_root_formula` (104-node root) | `LiveShardChecks` | `463` | `463` | `1.00×` (0 binders, `= id`) | `by rfl` | `1,402` | `1,402` | **TRUE** |
| `m1d_pow2_total_unique_target` (`81L`) | `RealShardReplay` | `4,760` | `1,156` | **`4.12×` smaller** | `by rfl` | `288,758` | `292,716` | **TRUE** |
| `p9_1_row_major_and_side_match_target` (`620L`) | `RealShardReplay` | `37,757` | `1,641` | **`23.0×` smaller!** | `by rfl` | `2,929,999` | `2,738,085` | **TRUE** |
| **`exists_u_I_form`** (`628023bb...` / `3d7ade98...`) | `TargetIFormula` | `22,991` | `62,462` (`< 2¹⁶`) | `2.72×` expansion *(see note)* | `by rfl` | `38,335,833` (`< 2²⁶`) | `40,183,247` (`< 2²⁶`) | **TRUE** |

### Honest Architectural Note on `exists_u_I_form` (`628023bb...` / `3d7ade98...`)
- Unlike sparse-ID shards (`p10_1`, `p9_1`, `P3-1c`) that use high variable IDs (`v6034`, etc.), our final target sentence `exists_u_I_pos_nnf` is **already shadowing-free** (`noShadowingNNF [] [] = true`) AND **already tightly packed** with low sibling variable IDs (`maxNumVarNNF = 41` reused safely across `186` non-nested sibling quantifiers).
- Globally assigning unique binder IDs `1..186` via `canonAlphaNormNNF` therefore gives `nnfLen = 62,462` (`2.72×` the raw `22,991` bytes, still `< 2¹⁶` and `8.8×` below the `CanonicalBinderCompression` universal ceiling `(186 + 0 + 4) * 2895 = 550,050`).
- Operationally, we get the **best of both worlds**:
  1. Direct endpoint use keeps `alphaNormIfShadowed exists_u_I_pos_nnf = exists_u_I_pos_nnf` (`0` overhead, exact `22,991` B);
  2. Any upstream canonical proof of `[canonAlphaNormNNF exists_u_I_pos_nnf]` pulls back to the literal `22,991`-byte raw target `[exists_u_I_pos_nnf]` in **1 single `RWProof.cut`** via `exists_u_I_transfer_from_canon` using our computable `checkDomain`-certified `exists_u_I_bridge_from_canon` (`rwLen = 40,183,247 < 2²⁶`, executed live in Lean 4!).
