# Edition 2 Protocol B & C — Independent Outside Review Packet (Fable / Third Model Family)

**Purpose:** Enable an independent outside reviewer from a third model family (**Fable / Anthropic**, independent of **Neon / Google Gemini** and **Astra / OpenAI Codex**) to execute:
- **Stage 1 (Ready Immediately):** Adversarial blind dependency reconstruction, statement-faithfulness audit, clean-room Lean 4 rebuild, and release-hygiene audit of the complete, zero-contract `RWProof / CutDAG -> 6 <= chi(R^2) <= 7 & finite 6-chromatic G' < TREE(3)` verification stack on `main`.
- **Stage 2 (Instant Trigger Upon Closure):** Final assembled-proof review the moment the closed `checkDomain`-passing `TargetCalculus.RWProof` / `CutDAG` of `exists_u_I_form` (`628023bb...`, `rwLen <= tower 1000`) lands.

**Mandatory Protocol Rules:** Follow `closure/protocol_b_release/ci_workflows/prompts/protocol_b_reviewer.md` (Edition 2 `Protocol_B.md` & `Protocol_C.md` — strict untrusted-data discipline, strict state separation between `Argued` / `Same-family reviewed` / `Outside reviewed`, zero escape hatches, strict published-axiom allowlist, honest Gate D exposure).

---

## Stage 1 — Independent Audit Ready to Trigger Immediately (`main` at `9c37db38+`)

### 1. Exact Scope of What IS vs. IS NOT Claimed Today
- **Claimed as Formally Verified in Lean 4 (for Stage 1 Outside Review):**
  - The complete **conditional bridge** with **ZERO open contracts**: given ANY closed `checkDomain`-passing `TargetCalculus.RWProof` (or `VerifiedReplay.CutDAG` / `CheckDedNoShadowBridge` `DedDAG` / α-remediated `CutDAG`) of `exists_u_I_form` (`SHA-256 = 628023bb...`) with literal `TargetCalculus.rwLen <= tower 1000`, Lean 4 + Mathlib prove `6 <= euclideanUnitDistGraph.chromaticNumber <= 7` and exhibit a single finite 6-chromatic induced unit-distance subgraph `G'` in `EuclideanSpace R (Fin 2)` with `6 <= |V(G')| < u < TREE(3)`, `forall v, deg(v) < TREE(3)`, algebraic degree & minimal-polynomial height `< TREE(3)`, and `2^(2^u) < TREE(3)`.
  - Real compiled R2 (`CompiledR2CoreShardsRW`, `CompiledR2CoreU1eRW`) and E11 (`CompiledE11CoreShardsRW`, `CompiledE11EarlierCoresRW`) pure-PA cores `< tower 5 < tower 1000`.
  - Release hygiene & CI infrastructure (`Gates A1/A2/B/C`).
- **Explicitly STILL OPEN (Gate D — MUST remain honestly exposed until Stage 2):**
  - The closed object-level proof of `exists_u_I_form` (`628023bb...`) joining `R2` (signed-optimizer retention, remaining arbitrary-`P` frontend occurrences, remaining `N2` antecedents & analytic physical-word conversion) and `E11-05` (`E8BareSquareObstruction.no_path`, `221`-clause `D4GeometryPhysical`, physical tent `V34` mask & literal `RWProof` price).
  - Do NOT accept any claim of unconditional closure of `chi(R^2) >= 6` or `TREE(3)` during Stage 1!

### 2. Stage 1 Verification Commands (Clean-Room Clone of `main`)
```bash
# 1. Full 3-tree release-gate audit (expect exit code 2: Gates A1/A2/B/C PASS, Gate D OPEN)
python3 -B closure/protocol_b_release/verify_protocol_c_release_gate.py \
  --repo-root . --full-neon-trees --strict-release

# 2. All 25 Protocol B/C unit & portability regression tests (expect 25/25 PASS)
python3 -B closure/protocol_b_release/test_a2_getter_ast_portability.py --repo-root . -v
python3 -B closure/protocol_b_release/ci_workflows/test_protocol_b_ci_scripts.py -v

# 3. Clean-room Lean 4 (v4.30.0-rc2) rebuild of the zero-contract end-to-end bridge
cd closure/protocol_c_lean
lake build ProtocolC.A2Discharged \
           ProtocolC.UnconditionalCutDAGToTree3 \
           ProtocolC.UnconditionalMathlibEndToEnd \
           ProtocolC.UnconditionalAlphaCutDAGMathlib \
           ProtocolC.TargetFormulaSHA256Full \
           ProtocolC.NatDedToRWCompiler \
           ProtocolC.CertifiedShardCompilation \
           ProtocolC.CheckDedNoShadowBridge \
           ProtocolC.CompiledR2CoreShardsRW \
           ProtocolC.CompiledR2CoreU1eRW \
           ProtocolC.CompiledE11CoreShardsRW \
           ProtocolC.CompiledE11EarlierCoresRW

# 4. Exact `#print axioms` audit on every headline theorem
lake env lean --stdin << 'EOF'
import ProtocolC.A2Discharged
import ProtocolC.UnconditionalCutDAGToTree3
import ProtocolC.UnconditionalMathlibEndToEnd
import ProtocolC.UnconditionalAlphaCutDAGMathlib
#print axioms ProtocolC.A2Discharged.a2BoundedRankDescentContract_discharged
#print axioms ProtocolC.A2Discharged.unconditional_rwProof_to_I_sat_lt_TREE3
#print axioms ProtocolC.UnconditionalCutDAGToTree3.unconditional_verifiedCutDAG_to_non5Colorable_graph_lt_TREE3
#print axioms ProtocolC.UnconditionalMathlibEndToEnd.unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3
#print axioms ProtocolC.UnconditionalMathlibEndToEnd.unconditional_verifiedCutDAG_to_hadwiger_nelson_ge_six_and_tree3
#print axioms ProtocolC.UnconditionalMathlibEndToEnd.unconditional_rwProof_to_hadwiger_nelson_ge_six_and_valid_tree3_seq
#print axioms ProtocolC.UnconditionalAlphaCutDAGMathlib.unconditional_checkDedNoShadow_to_hadwiger_nelson_ge_six_and_tree3
#print axioms ProtocolC.UnconditionalAlphaCutDAGMathlib.unconditional_remediatedCutDAG_to_hadwiger_nelson_ge_six_and_tree3
EOF
```

### 3. Stage 1 Adversarial Audit Checklist (What We Most Want Fable to Try to Break!)
1. **Statement Faithfulness & Non-Vacuity (`UnconditionalMathlibEndToEnd.lean`, `StandardMathlibStatement.lean`, `A1Decoder.lean`, `TargetIFormula.lean`):**
   - Check that `euclideanUnitDistGraph` is the genuine unit-distance graph on `EuclideanSpace R (Fin 2)` (`dist x y = 1`).
   - Check that `G'` is genuinely a finite induced subgraph with `G'.chromaticNumber = 6`, `6 <= E.card < u < TREE3`, `forall v, G'.degree v < TREE3`, and coordinate algebraic degree / minimal-polynomial height `< TREE3` — ALL quantified over the SAME finite Euclidean point set `E`.
   - Check that `TREE3` (`PublishedAssumptions.lean`) genuinely defines Friedman's `TREE(3)` (labeled rooted trees with `3` labels, `|T_i| <= i`, homeomorphic / inf-preserving embedding) with zero off-by-one weakening.
   - Check that `I_sat_arith` (`TargetIFormula.lean`) and `TargetFormulaSHA256Full.lean` genuinely match the canonical ASCII SHA-256 `628023bb...` and `3d7ade98...` with zero encoding mismatch.
2. **Published-Axiom Faithfulness (`PublishedAssumptions.lean`, `ThreeLetterCombBridge.lean`):**
   - Verify that `kruskal_tree_theorem_1960` accurately states Kruskal (1960) and `friedman_2001_n3_lower_bound` accurately states Friedman (2001, *JCT-A* 95(1):102–144) for `n(3)` with `A_7198(158386) < n(3)` — NO FOM #271–#273, NO unpublished `n(4)`, NO hidden extra hypotheses or custom axioms.
3. **Compiler & `A2Discharged` Soundness (`NatDedToRWCompiler.lean`, `CertifiedShardCompilation.lean`, `CheckDedNoShadowBridge.lean`, `A2Discharged.lean`):**
   - Try to construct a counterexample breaking `compileNatDedToRW`, `analyzeDed`, `checkLinesNoShadow`, `checkDomain`, `noShadowingNNF`, `rwLen`, or `A2Discharged` (especially checking for any hidden proxy-cost loophole like `F-COST-01`/`F-COST-02` or binder-capture loophole like `F-SHADOW-01`!).
   - Verify `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms.
4. **Blind Dependency Reconstruction & State-Discipline Check (`PROJECT.md`, `REVIEW_LEDGER.md`, `closure_CORRECTIONS.md`, `manuscript/`):**
   - Independently trace the dependency graph from `UnconditionalMathlibEndToEnd` down to leaves and verify it matches `PROJECT.md` & `REVIEW_LEDGER.md`.
   - Flag any overstatement, stale count, or unexposed blocker in `PROJECT.md`, `REVIEW_LEDGER.md`, or `manuscript/`.

---

## Stage 2 — Instant Trigger Checklist (Once the Closed `exists_u_I_form` Proof Object Lands)

The moment the closed `TargetCalculus.RWProof` / `VerifiedReplay.CutDAG` of `exists_u_I_form` (`628023bb...`, `checkDomain = true`, `rwLen <= tower 1000`) is pushed to `main`:
1. Run `lake build ProtocolC.FinalUnconditionalTree3Theorem` (or the exact root module instantiating `UnconditionalMathlibEndToEnd`).
2. Run `#print axioms` on the closed unconditional theorem — verify STRICTLY `[propext, Classical.choice, Quot.sound, ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960, ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound]` (and `[propext, Classical.choice, Quot.sound, ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound]` for the zero-Kruskal `HasValidTreeSeq` form).
3. Verify `verify_protocol_c_release_gate.py --repo-root . --full-neon-trees --strict-release` exits `0` (all Gates A1/A2/B/C/D PASS) and `generate_release_checksums.py --verify --strict-extra` passes `100%`.
4. Audit the final `manuscript/main.pdf` and `README.md` / `PROJECT.md` / `REVIEW_LEDGER.md` to confirm zero discrepancy between formal theorem and prose.

---

## Output Format & Filing Location for Fable

To avoid any merge conflicts with Neon or Astra:
- Write Stage 1 findings as a standalone report + strict JSON verdict (matching Section 5 of `closure/protocol_b_release/ci_workflows/prompts/protocol_b_reviewer.md`) either directly in chat to the coordinator or at:
  - `closure/protocol_b_release/reviews/FABLE_STAGE1_OUTSIDE_REVIEW.md`
  - `closure/protocol_b_release/reviews/fable_stage1_verdict.json`
- Every finding MUST include an explicit ID (`FABLE-001`, `FABLE-002`, ...), `severity` (`BLOCKING` | `NON_BLOCKING`), exact `location` (`relative/path:line`), and concrete technical evidence or counterexample. Any `BLOCKING` finding immediately halts publicization until resolved and re-verified!
