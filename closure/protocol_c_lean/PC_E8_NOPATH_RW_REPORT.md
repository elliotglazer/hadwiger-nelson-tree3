# Protocol C Report (`CP-E8-NO-PATH-RW`): `ProtocolC/E8BareSquareNoPathRW.lean`

## 1. Executive Summary

`ProtocolC/E8BareSquareNoPathRW.lean` translates the finite-arithmetic combinatorial and algebraic obstruction chain of `Tree3E8BareSquareObstruction.no_path` (`8bbcd7c6`) into **both**:

1. **Five kernel-checked, closed, zero-assumption `VerifiedReplay.DedDAG` shards** (`430` total deduction steps), each checked inside Lean 4's kernel by `rfl` via `VerifiedReplay.checkDed`; and
2. **One single closed, zero-hypothesis, literal `checkDomain`-certified `TargetCalculus.RWProof`** (`certE8BareSquareNoPath : CertRW [e8BareSquareNoPathForm]`) conjoining all four obstruction pillars (5-color bare-square diagonal dichotomy, diagonal cover & $60^\circ$ companion certification, full Peano multiplicative cancellation & 2D Cramer transversality from Peano's axioms, and the master `no_path` closure), with exact unshared serialized byte length **`5,827,808` bytes ($\approx 5.56\text{ MiB}$)** and kernel-proved ceiling **`< 2^27 ≤ tower 5 < tower 1000`**.

All proofs are written in **pure Lean 4 (`v4.30.0-rc2`)** using **`Init` + six stable `ProtocolC.*` modules ONLY** (`TargetCalculus`, `VerifiedReplay`, `ReceiptComposition`, `RWProofCombinatorLibrary`, `Phase19DistinctnessAndPAAxiomsRW`, `PASemiringLawsRW`) — **zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings, zero UTF-8 BOMs, zero hardcoded local paths**.

---

## 2. Build & Resource Verification

- **Compiler:** Lean `v4.30.0-rc2` standalone `lean.exe -j 1 -R . -D Elab.async=false -o .lake/build/lib/lean/ProtocolC/E8BareSquareNoPathRW.olean ProtocolC/E8BareSquareNoPathRW.lean`
- **Exit Code:** `0` (`0` errors, `0` warnings)
- **Wall Time:** `48.32 s`
- **Peak RSS:** `1,173.8 MB` (live audit script: `2.20 s`, `272.6 MB` peak RSS)
- **Output `.olean` Size:** `17.08 MB`
- **Source Metrics:** `3,587` lines, **`47` public `theorem`s** (+ `51` `private theorem`s = **`98` verified theorems total**), `54` public `def`s, `22` `private def`s.

> **Kernel Optimization Note:** Eliminating definitional `rfl`-rewrites from `certWk_rwLen` (via non-`rfl` `certWk_rwLen_eq`) and shielding large `rwLen` subterms behind opaque `hideStep` + non-`rfl` `packOrLeft_rwLen` / `rwLen_allNum_eq` / `rwLen_exNum_eq` prevented Lean 4's kernel from eagerly reducing `Nat.add _ (rwLen certBig.1)` inside `isDefEq`, cutting build time from `106.97 s` (`1,785 MB`) down to `48.32 s` (`1,173.8 MB`, exiting at `~334 MB` WS).

---

## 3. Five Kernel-Checked `VerifiedReplay.DedDAG` Shards (`430` Steps, All `rfl`)

| # | `DedDAG` Shard | Steps | Kernel Check Theorem | Target `VerifiedReplay.Formula` |
|---:|---|---:|---|---|
| 1 | `e8BareSquareTableDed` | `62` | `e8BareSquareTableDed_check := rfl` | `e8BareSquareTableVRForm` (`E8BareSquareDiagonals.table`) |
| 2 | `e8DiagonalCoverAndCompanionDed` | `54` | `e8DiagonalCoverAndCompanionDed_check := rfl` | `e8DiagonalCoverAndCompanionVRForm` (`cover` + `actual_endpoints`) |
| 3 | `mulCancelFromSemiringDed` | `76` | `mulCancelFromSemiringDed_check := rfl` | `.imp pa5CancelVRForm vrMulCancelRight` (PA induction step) |
| 4 | `cramerFromMulCancelDed` | `120` | `cramerFromMulCancelDed_check := rfl` | `.imp pa3CramerVRForm cramerTransversalVRForm` (`endpoint_choice`) |
| 5 | `e8NoPathClosureDed` | `118` | `e8NoPathClosureDed_check := rfl` | `.imp cramerTransversalVRForm e8NoPathMasterVRForm` (`no_path`) |
| **Total** | **5 closed shards** | **`430`** | **5/5 `rfl` (`[propext]` only)** | **Full E8 bare-square obstruction chain** |

All four closed target formulas are also kernel-verified closed (`isClosed = true := rfl`) and binder-shadowing-free (`noShadowingNNF [] [] = true := rfl`).

---

## 4. Literal `checkDomain`-Certified `TargetCalculus.RWProof` Certificates & Exact `rwLen`

| Certificate (`CertRW`) | Role / Correspondence | Live `#eval rwLen` (bytes) | Proved Symbolic Bound Theorem |
|---|---|---:|---|
| `certE8BareSquareTable` | Pillar 1: 5-color bare-square dichotomy (`E8BareSquareDiagonals.table`, 100% cut-free) | **`8,737`** | `certE8BareSquareTable_rwLen_lt` (`< 2^15 = 32,768`) |
| `certE8DiagonalCoverAndCompanion` | Pillar 2: diagonal cover + $60^\circ$ opposite-diagonal companion (`cover` + `actual_endpoints`) | **`20,475`** | `certE8DiagonalCoverAndCompanion_rwLen_lt` (`< 2^16 = 65,536`) |
| `certMulCancelRight` | Internal PA Lemma: $\forall c\,a\,b,\; c = 0 \lor a \cdot c \neq b \cdot c \lor a = b$ via `certArithInd` (`RWProof.ca` + `RWProof.ia`) | **`597,304`** | `certMulCancelRight_rwLen_lt` (`< 2^23 = 8,388,608`) |
| `certCramerTransversal` | Pillar 3: PA 2D Cramer transversality (`E8EndpointCompanions.endpoint_choice`) discharged from Peano's axioms | **`2,627,235`** | `certCramerTransversal_rwLen_lt` (`< 2^25 = 33,554,432`) |
| `certE8NoPathMaster` | Pillar 4: full `no_path` closure with Cramer transversality discharged internally | **`3,151,687`** | `certE8NoPathMaster_rwLen_lt` (`< 2^26 = 67,108,864`) |
| **`certE8BareSquareNoPath`** | **Master Closed Certificate: all 4 zero-hypothesis pillars conjoined into one `TargetCalculus.RWProof`** | **`5,827,808`** | **`certE8BareSquareNoPath_rwLen_lt_pow27` (`< 2^27`), `_le_tower_5`, `_lt_tower_1000`** |

- `certE8BareSquareNoPath_checkDomain : checkDomain certE8BareSquareNoPath.1`
- `certE8BareSquareNoPath_noShadowing : noShadowingNNF [] [] e8BareSquareNoPathForm = true := rfl`
- `certE8BareSquareNoPath_sound : ∀ env, holdsNNF env e8BareSquareNoPathForm`

---

## 5. Semantic Extraction & Exact Correspondence to `Tree3E8BareSquareObstruction.no_path`

| Upstream Semantic Obligation | Formalized in `E8BareSquareNoPathRW.lean` |
|---|---|
| `E8BareSquareDiagonals.table` (`Fin 5` 4-edge bare-square dichotomy) | `e8BareSquareTable_fin5_exact` (extracted from `certE8BareSquareNoPath_sound`) |
| `E8BareSquareDiagonals.cover` (`Fin 5` two-diagonal cover of $\{0,1,2,3\}$) | `e8DiagonalCover_fin5_exact` (extracted from `certE8BareSquareNoPath_sound`) |
| `E8EndpointCompanions.actual_endpoints` ($60^\circ$ opposite-diagonal companion choice) | `certCompanionCore` + `e8BareSquareNoPath_extract_all.2.2.1` |
| `E8EndpointCompanions.endpoint_choice` (2D linear-independence / Cramer choice) | `certCramerTransversal` (`Nat` PA proof) + `e8CramerTransversal_int_plane_exact` ($\mathbb{Z}^2$ signed plane) |
| `E8BareSquareObstruction.no_path` (`selected` + `no_pentagon` + `criterion` $\Rightarrow \neg\text{Step}$) | `certE8NoPathMaster` + `e8NoPath_extract_no_path` |

---

## 6. Static Hygiene Audit

| Check | `ProtocolC/E8BareSquareNoPathRW.lean` |
|---|---:|
| UTF-8 BOM present | `False` |
| `\bsorry\b` | `0` |
| `\badmit\b` | `0` |
| `native_decide` | `0` |
| `^axiom\s` | `0` |
| `\bunsafe\b` | `0` |
| `Mathlib` | `0` |
| Local username / Windows drive / staging path leaks | `0` |

---

## 7. Exhaustive `#print axioms` Transcript (`47/47` Public Theorems)

Every single public theorem depends strictly on a subset of `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms):

```text
'ProtocolC.E8BareSquareNoPathRW.substSetNNF_self' depends on axioms: [propext, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.freeForSetNNF_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certAllSetIntro_rwLen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certPackOr3_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certUnpackOr3_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certArithInd_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.e8BareSquareTableVRForm_closed' does not depend on any axioms
'ProtocolC.E8BareSquareNoPathRW.e8BareSquareTableForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.e8DiagonalCoverAndCompanionVRForm_closed' does not depend on any axioms
'ProtocolC.E8BareSquareNoPathRW.e8DiagonalCoverAndCompanionForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.cramerTransversalVRForm_closed' does not depend on any axioms
'ProtocolC.E8BareSquareNoPathRW.cramerTransversalForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.e8NoPathMasterVRForm_closed' does not depend on any axioms
'ProtocolC.E8BareSquareNoPathRW.e8NoPathMasterForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.e8BareSquareNoPathForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.e8BareSquareTableDed_check' depends on axioms: [propext]
'ProtocolC.E8BareSquareNoPathRW.e8DiagonalCoverAndCompanionDed_check' depends on axioms: [propext]
'ProtocolC.E8BareSquareNoPathRW.mulCancelFromSemiringDed_check' depends on axioms: [propext]
'ProtocolC.E8BareSquareNoPathRW.cramerFromMulCancelDed_check' depends on axioms: [propext]
'ProtocolC.E8BareSquareNoPathRW.e8NoPathClosureDed_check' depends on axioms: [propext]
'ProtocolC.E8BareSquareNoPathRW.certE8BareSquareTable_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certCompanionCore_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certE8DiagonalCoverAndCompanion_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certMulAssocAt_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certMulZeroLeftAt_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certAddEqZeroLeftAt_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certAddCancelRightAt_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certSuccMulNeZero_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certNatZeroOrSuccV7_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.mulCancelRightForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certMulCancelRight_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certMulCancelRightAt_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certCrossCancel_rwLen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certCramerTransversal_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certE8NoPathMaster_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certE8BareSquareNoPath_checkDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certE8BareSquareNoPath_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certE8BareSquareNoPath_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.le_tower_5_of_le_pow2' depends on axioms: [propext]
'ProtocolC.E8BareSquareNoPathRW.certE8BareSquareNoPath_rwLen_lt_pow27' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certE8BareSquareNoPath_rwLen_le_tower_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.certE8BareSquareNoPath_rwLen_lt_tower_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.e8BareSquareNoPath_extract_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.e8BareSquareTable_fin5_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.e8DiagonalCover_fin5_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.e8CramerTransversal_int_plane_exact' depends on axioms: [propext, Quot.sound]
'ProtocolC.E8BareSquareNoPathRW.e8NoPath_extract_no_path' depends on axioms: [propext, Classical.choice, Quot.sound]
```
