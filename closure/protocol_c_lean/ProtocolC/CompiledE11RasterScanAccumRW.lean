/-
  Protocol C — Sub-Lemma N3 (`CompiledE11RasterScanAccumRW`):
  Literal `checkDomain`-Certified `TargetCalculus.RWProof`s for Signed Raster-Digit
  Difference Arithmetic, Scan-Accumulator Step Monotonicity, `from_layer` Scaling
  Cancellation, and 2D/Displaced-Centre Raster-Index Bounds
  ================================================================================

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.*` ONLY — zero external library
  dependencies, zero placeholders, zero unchecked reflection, zero custom axioms;
  axiom footprint ⊆ `{propext, Classical.choice, Quot.sound}`).

  ### Honest Scope & Boundary
  This module certifies ONLY the pure arithmetic, order, scan-accumulator, scaling-cancellation,
  and 2D/subcell raster-index `TargetCalculus.RWProof` sub-lemmas required for E11-05 Sub-Lemma N3:
  1. **Signed Raster-Digit Difference & Bounded-Digit Flag Arithmetic (`T1`–`T5`):**
     - `fundedSubSuccGapForm` (`T1`): `∀ h, h + 1 = S(h)` (exact successor gap `S(h) - h = 1`).
     - `fundedSubShiftUniqueForm` (`T2`): funded-subtraction translation invariance and uniqueness.
     - `signedDiffTrichotomyForm` (`T3`): `∀ a b, a = b ∨ a < b ∨ b < a`.
     - `boundedDigitFlagDichotomyForm` (`T4`): exact flag semantics for `((a = b ∧ f = 0) ∨ ((a < b ∨ b < a) ∧ f = 1))`
       implying `f ∈ {0, 1}`, `f = 0 → a = b`, and `f = 1 → a ≠ b`.
     - `signedOrderShiftPreserveForm` (`T5`): `a < b ↔ a + c < b + c` (sign/order preservation under shift).
  2. **Scan-Accumulator Step Monotonicity & Count-Bound Wiring (`T6`–`T9`):**
     - `accumStepMonoForm` (`T6`): `f ∈ {0, 1} → acc' = acc + f → acc ≤ acc' ∧ acc' ≤ S(acc)`.
     - `accumBudgetStepForm` (`T7`): `acc ≤ cap → f ∈ {0, 1} → acc' = acc + f → (f = 0 → acc' ≤ cap) ∧ acc' ≤ S(cap)`.
     - `accumZeroAndBlockSumForm` (`T8`): zero-sum invariance (`a + b = 0 → a = 0 ∧ b = 0`) and blockwise
       accumulator summation (`a ≤ b → c ≤ d → a + c ≤ b + d`).
     - `discrepancyMonoForm` (`T9`): `count ≤ badRows → K * badRows < D^2 → K * count < D^2`
       (direct wiring for `K = 2^(n+1)`).
  3. **`from_layer` Scaling Cancellation & 2D/Displaced Raster-Index Bounds (`T10`–`T13`):**
     - `mulPosLtCancelForm` (`T10`): `∀ a b c, a * c < b * c → a < b`.
     - `fromLayerScalingCancelForm` (`T11`): exact `from_layer` scaling cancellation:
       `∀ K D q e badRows M, e ≤ badRows → M = D * S(q) → (K * (S(q) * S(q))) * badRows < M * M → K * e < D * D`.
     - `rasterIdx2DBoundAndMonoForm` (`T12`): 2D row-major range bound `x < W → y < H → x + W * y < W * H`
       and strict lexicographic monotonicity (`x1 < x2 → x1 + W * y < x2 + W * y` and
       `x1 < W → y1 < y2 → x1 + W * y1 < x2 + W * y2`).
     - `fineShiftAndSubcellBoundForm` (`T13`): displaced fine-grid bound
       `(fx + D) + W * (fy + D) < W * H` and scale-factor subcell bound `q * x + r < q * W`.
  4. **Zero-Cost Bank Lift, Master Certificate & Soundness:**
     - `certLiftIntoBank`: lifts any closed `CertRW [φ]` into `CertRW (φ :: bank)` for any
       `noShadowSeq bank` at `+0` extra `rwLen` cost (matching `liftBank` into `allBank`).
     - `certCompiledE11RasterScanAccum`: single closed, `checkDomain`-certified, `noShadowingNNF`-clean
       master `CertRW [compiledE11RasterScanAccumForm]` with concrete proved `rwLen < 2 ^ 26 < 2 ^ 30 < tower 5`,
       standard-model soundness, and direct `Nat` theorem extraction.

  Explicitly OUTSIDE N3 (and left strictly conditional as hypotheses for upstream/downstream modules):
  - Analytic/limiting E11 source premises (S2a/S2b, finite-vs-limiting cycle hypotheses);
  - Bank-clause pixel-readout / graph-realization derivations inside the `allBank` / `799`-clause bank.
-/

import ProtocolC.D4AndE11BudgetInequalitiesRW
import ProtocolC.PAOrderAndInequalityLawsRW
import ProtocolC.FriedmanBridge

namespace ProtocolC.CompiledE11RasterScanAccumRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.PAOrderAndInequalityLawsRW
open ProtocolC.FriedmanBridge

/-! ## Part 1: Extended Shared Context (`extCtx` = `ringCtx` + `zeroOrSucc20` + `leTotal20`) -/

/-- Renamed zero-or-successor law on high binders `20, 21` (`≥ 20`). -/
abbrev zeroOrSucc20ExtForm : NNFForm :=
  .all 20 (.or (.eq (.var 20) .zero) (.ex 21 (.eq (.var 20) (.succ (.var 21)))))

/-- Renamed total-order law on high binders `20, 21, 22, 23` (`≥ 20`). -/
abbrev leTotal20ExtForm : NNFForm :=
  .all 20 (.all 21 (.or (leFormW 22 (.var 20) (.var 21)) (leFormW 23 (.var 21) (.var 20))))

private theorem foldl_add_shift_local : ∀ (ws : List Nat) (acc : Nat),
    ws.foldl (· + ·) acc = acc + ws.foldl (· + ·) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_local xs (acc + x), foldl_add_shift_local xs x]
    omega

theorem seqWidth_cons_le_local (a : NNFForm) (s : List NNFForm) :
    seqWidth (a :: s) ≤ nnfLen a + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_local]
  omega

private theorem rwLen_exNum_le (side : List NNFForm) (x : Nat) (body : NNFForm) (t : Term)
    (hfree : freeForTermNNF x t body = true) (p : RWProof (substNNF x t body :: side)) :
    rwLen (RWProof.exNum side x body t hfree p) ≤
      14 + 2 * seqWidth side + 2 * nnfLen (.ex x body) + termLen t + rwLen p := by
  have hsw := seqWidth_cons_le_local (.ex x body) side
  simp only [rwLen, groupWidth_two]
  have hstr : "Exists".length = 6 := rfl
  rw [hstr]
  omega

private theorem rwLen_allNum_le (side : List NNFForm) (x : Nat) (body : NNFForm) (e : Nat)
    (hfree : freeForTermNNF x (.var e) body = true)
    (heSide : ∀ q ∈ side, e ∉ freeVarsNNF q)
    (heF : e ∉ freeVarsNNF (.all x body))
    (p : RWProof (substNNF x (.var e) body :: side)) :
    rwLen (RWProof.allNum side x body e hfree heSide heF p) ≤
      11 + 2 * seqWidth side + 2 * nnfLen (.all x body) + e + rwLen p := by
  have hsw := seqWidth_cons_le_local (.all x body) side
  simp only [rwLen, groupWidth_two]
  have hstr : "All".length = 3 := rfl
  rw [hstr]
  omega

private def certSwapPair {a b : NNFForm} (ha : noShadowingNNF [] [] a = true)
    (hb : noShadowingNNF [] [] b = true) (p : CertRW [a, b]) : CertRW [b, a] :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact List.mem_cons_self
      · cases h2) (noShadowSeq_pair hb ha) p

private theorem certSwapPair_rwLen {a b : NNFForm} (ha : noShadowingNNF [] [] a = true)
    (hb : noShadowingNNF [] [] b = true) (p : CertRW [a, b]) :
    rwLen (certSwapPair ha hb p).1 = rwLen p.1 := rfl

private def certZeroOrSucc20Ext_right :
    CertRW [.all 5 (.neq (.var 20) (.succ (.var 5))),
            .or (.eq (.var 20) .zero) (.ex 21 (.eq (.var 20) (.succ (.var 21))))] :=
  let target : NNFForm := .or (.eq (.var 20) .zero) (.ex 21 (.eq (.var 20) (.succ (.var 21))))
  let pLit : CertRW [.eq (.var 20) (.succ (.var 19)), .neq (.var 20) (.succ (.var 19))] :=
    certSwapPair rfl rfl (certLitTaut (.eq (.var 20) (.succ (.var 19))) rfl)
  let pEx : CertRW [.ex 21 (.eq (.var 20) (.succ (.var 21))), .neq (.var 20) (.succ (.var 19))] :=
    certExNumIntro 21 (.eq (.var 20) (.succ (.var 21))) (.var 19) rfl rfl
      (noShadowSeq_singleton rfl) (certCast (by simp [substNNF, substTerm]) pLit)
  let pOr : CertRW [target, .neq (.var 20) (.succ (.var 19))] :=
    certOrIntroRight (.eq (.var 20) .zero) (.ex 21 (.eq (.var 20) (.succ (.var 21))))
      rfl rfl (noShadowSeq_singleton rfl) pEx
  mkAllNum 5 (.neq (.var 20) (.succ (.var 5))) 19 rfl
    (fun q hq => by simp at hq; subst hq; simp [freeVarsNNF, termVars])
    (by simp [freeVarsNNF, termVars]) rfl (noShadowSeq_singleton rfl)
    (certCast (by simp [target, substNNF, substTerm]) (certSwapPair rfl rfl pOr))

private theorem certZeroOrSucc20Ext_right_rwLen_le :
    rwLen certZeroOrSucc20Ext_right.1 ≤ 2000 := by
  unfold certZeroOrSucc20Ext_right; dsimp only
  unfold mkAllNum; dsimp only
  refine Nat.le_trans (rwLen_allNum_le _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certSwapPair_rwLen, certOrIntroRight_rwLen]
  unfold certExNumIntro; dsimp only
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (rwLen_exNum_le _ _ _ _ _ _) _) _) ?_
  rw [certCast_rwLen, certSwapPair_rwLen]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (certLitTaut_rwLen_le (.eq (.var 20) (.succ (.var 19))) _) _) _) _) ?_
  decide

private def certZeroOrSucc20Ext_inst :
    CertRW [.or (.eq (.var 20) .zero) (.ex 5 (.eq (.var 20) (.succ (.var 5))))] :=
  let pTaut : CertRW [dualNNF (substNNF 0 (.var 20) (.or (.eq (.var 0) .zero) (.ex 5 (.eq (.var 0) (.succ (.var 5)))))),
                      substNNF 0 (.var 20) (.or (.eq (.var 0) .zero) (.ex 5 (.eq (.var 0) (.succ (.var 5)))))] :=
    certCast (by simp [substNNF, substTerm])
      (certTautOr rfl rfl (certLitTaut (.eq (.var 20) .zero) rfl)
        (certTautExEq 5 (.var 20) (.succ (.var 5))))
  certCast (by simp [substNNF, substTerm])
    (certAllNumInstWithTaut (.var 20) rfl (by decide) pTaut certZeroOrSucc)

private theorem certZeroOrSucc20Ext_inst_rwLen_lt :
    rwLen certZeroOrSucc20Ext_inst.1 < 2 ^ 15 + 5000 := by
  unfold certZeroOrSucc20Ext_inst; dsimp only
  rw [certCast_rwLen, certAllNumInstWithTaut_rwLen, certCast_rwLen]
  have hz : rwLen (Γ := [.all 0 (.or (.eq (.var 0) .zero) (.ex 5 (.eq (.var 0) (.succ (.var 5)))))])
      certZeroOrSucc.1 < 2 ^ 15 := certZeroOrSucc_rwLen_lt
  have hto : rwLen (certTautOr (a := .eq (.var 20) .zero) (b := .ex 5 (.eq (.var 20) (.succ (.var 5))))
      rfl rfl (certLitTaut (.eq (.var 20) .zero) rfl) (certTautExEq 5 (.var 20) (.succ (.var 5)))).1 ≤ 2500 := by
    refine Nat.le_trans (certTautOr_rwLen_le _ _ _ _) ?_
    refine Nat.le_trans (Nat.add_le_add_left (certTautExEq_rwLen_le 5 (.var 20) (.succ (.var 5))) _) ?_
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (certLitTaut_rwLen_le _ _) _) _) ?_
    decide
  have hconst : 25 + nnfLen (.all 0 (.or (.eq (.var 0) .zero) (.ex 5 (.eq (.var 0) (.succ (.var 5)))))) +
      termLen (.var 20) + 2 * nnfLen (.ex 0 (dualNNF (.or (.eq (.var 0) .zero) (.ex 5 (.eq (.var 0) (.succ (.var 5))))))) +
      4 * nnfLen (substNNF 0 (.var 20) (.or (.eq (.var 0) .zero) (.ex 5 (.eq (.var 0) (.succ (.var 5)))))) ≤ 2000 := by decide
  omega

private def certZeroOrSucc20Ext_imp :
    CertRW [.and (.neq (.var 20) .zero) (.all 5 (.neq (.var 20) (.succ (.var 5)))),
            .or (.eq (.var 20) .zero) (.ex 21 (.eq (.var 20) (.succ (.var 21))))] :=
  let target : NNFForm := .or (.eq (.var 20) .zero) (.ex 21 (.eq (.var 20) (.succ (.var 21))))
  let pLeft : CertRW [.neq (.var 20) .zero, target] :=
    certSwapPair rfl rfl
      (certOrIntroLeft (.eq (.var 20) .zero) (.ex 21 (.eq (.var 20) (.succ (.var 21)))) rfl rfl
        (noShadowSeq_singleton rfl)
        (certSwapPair rfl rfl (certLitTaut (.eq (.var 20) .zero) rfl)))
  certAndIntro rfl rfl (noShadowSeq_singleton rfl) pLeft certZeroOrSucc20Ext_right

private theorem certZeroOrSucc20Ext_imp_rwLen_le :
    rwLen certZeroOrSucc20Ext_imp.1 ≤ 4000 := by
  unfold certZeroOrSucc20Ext_imp; dsimp only
  rw [certAndIntro_rwLen, certSwapPair_rwLen, certOrIntroLeft_rwLen, certSwapPair_rwLen]
  refine Nat.le_trans (Nat.add_le_add
    (Nat.add_le_add_left (Nat.add_le_add_left (certLitTaut_rwLen_le _ _) _) _)
    certZeroOrSucc20Ext_right_rwLen_le) ?_
  decide

/-- Re-bind `PAOrderAndInequalityLawsRW.certZeroOrSucc` to binders `20, 21`. -/
def certZeroOrSucc20Ext : CertRW [zeroOrSucc20ExtForm] :=
  certAllNumIntro 20 rfl
    (certMP (A := .or (.eq (.var 20) .zero) (.ex 5 (.eq (.var 20) (.succ (.var 5)))))
      rfl rfl certZeroOrSucc20Ext_imp certZeroOrSucc20Ext_inst)

theorem certZeroOrSucc20Ext_rwLen_lt : rwLen certZeroOrSucc20Ext.1 < 2 ^ 16 := by
  unfold certZeroOrSucc20Ext
  rw [certAllNumIntro_rwLen, certMP_rwLen]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.add_le_add (Nat.add_le_add_left (Nat.le_of_lt certZeroOrSucc20Ext_inst_rwLen_lt) _)
      certZeroOrSucc20Ext_imp_rwLen_le) _) ?_
  decide

private def certLeTotal20Ext_left :
    CertRW [dualNNF (leF 3 (.var 20) (.var 21)),
            .or (leFormW 22 (.var 20) (.var 21)) (leFormW 23 (.var 21) (.var 20))] :=
  let target : NNFForm := .or (leFormW 22 (.var 20) (.var 21)) (leFormW 23 (.var 21) (.var 20))
  let pLit : CertRW [.eq (.add (.var 20) (.var 19)) (.var 21), .neq (.add (.var 20) (.var 19)) (.var 21)] :=
    certSwapPair rfl rfl (certLitTaut (.eq (.add (.var 20) (.var 19)) (.var 21)) rfl)
  let pEx : CertRW [leFormW 22 (.var 20) (.var 21), .neq (.add (.var 20) (.var 19)) (.var 21)] :=
    certExNumIntro 22 (.eq (.add (.var 20) (.var 22)) (.var 21)) (.var 19) rfl rfl
      (noShadowSeq_singleton rfl) (certCast (by simp [substNNF, substTerm]) pLit)
  let pOr : CertRW [target, .neq (.add (.var 20) (.var 19)) (.var 21)] :=
    certOrIntroLeft (leFormW 22 (.var 20) (.var 21)) (leFormW 23 (.var 21) (.var 20))
      rfl rfl (noShadowSeq_singleton rfl) pEx
  mkAllNum 3 (.neq (.add (.var 20) (.var 3)) (.var 21)) 19 rfl
    (fun q hq => by simp at hq; subst hq; simp [freeVarsNNF, termVars])
    (by simp [freeVarsNNF, termVars]) rfl (noShadowSeq_singleton rfl)
    (certCast (by simp [target, substNNF, substTerm]) (certSwapPair rfl rfl pOr))

private theorem certLeTotal20Ext_left_rwLen_le : rwLen certLeTotal20Ext_left.1 ≤ 2500 := by
  unfold certLeTotal20Ext_left; dsimp only
  unfold mkAllNum; dsimp only
  refine Nat.le_trans (rwLen_allNum_le _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certSwapPair_rwLen, certOrIntroLeft_rwLen]
  unfold certExNumIntro; dsimp only
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (rwLen_exNum_le _ _ _ _ _ _) _) _) ?_
  rw [certCast_rwLen, certSwapPair_rwLen]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (certLitTaut_rwLen_le (.eq (.add (.var 20) (.var 19)) (.var 21)) _) _) _) _) ?_
  decide

private def certLeTotal20Ext_right :
    CertRW [dualNNF (leF 4 (.var 21) (.var 20)),
            .or (leFormW 22 (.var 20) (.var 21)) (leFormW 23 (.var 21) (.var 20))] :=
  let target : NNFForm := .or (leFormW 22 (.var 20) (.var 21)) (leFormW 23 (.var 21) (.var 20))
  let pLit : CertRW [.eq (.add (.var 21) (.var 19)) (.var 20), .neq (.add (.var 21) (.var 19)) (.var 20)] :=
    certSwapPair rfl rfl (certLitTaut (.eq (.add (.var 21) (.var 19)) (.var 20)) rfl)
  let pEx : CertRW [leFormW 23 (.var 21) (.var 20), .neq (.add (.var 21) (.var 19)) (.var 20)] :=
    certExNumIntro 23 (.eq (.add (.var 21) (.var 23)) (.var 20)) (.var 19) rfl rfl
      (noShadowSeq_singleton rfl) (certCast (by simp [substNNF, substTerm]) pLit)
  let pOr : CertRW [target, .neq (.add (.var 21) (.var 19)) (.var 20)] :=
    certOrIntroRight (leFormW 22 (.var 20) (.var 21)) (leFormW 23 (.var 21) (.var 20))
      rfl rfl (noShadowSeq_singleton rfl) pEx
  mkAllNum 4 (.neq (.add (.var 21) (.var 4)) (.var 20)) 19 rfl
    (fun q hq => by simp at hq; subst hq; simp [freeVarsNNF, termVars])
    (by simp [freeVarsNNF, termVars]) rfl (noShadowSeq_singleton rfl)
    (certCast (by simp [target, substNNF, substTerm]) (certSwapPair rfl rfl pOr))

private theorem certLeTotal20Ext_right_rwLen_le : rwLen certLeTotal20Ext_right.1 ≤ 2500 := by
  unfold certLeTotal20Ext_right; dsimp only
  unfold mkAllNum; dsimp only
  refine Nat.le_trans (rwLen_allNum_le _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certSwapPair_rwLen, certOrIntroRight_rwLen]
  unfold certExNumIntro; dsimp only
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (rwLen_exNum_le _ _ _ _ _ _) _) _) ?_
  rw [certCast_rwLen, certSwapPair_rwLen]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (certLitTaut_rwLen_le (.eq (.add (.var 21) (.var 19)) (.var 20)) _) _) _) _) ?_
  decide

private def certLeTotal20Ext_taut1 :
    CertRW [dualNNF (.all 1 (.or (leF 3 (.var 20) (.var 1)) (leF 4 (.var 1) (.var 20)))),
            .all 1 (.or (leF 3 (.var 20) (.var 1)) (leF 4 (.var 1) (.var 20)))] :=
  let m : NNFForm := .or (leF 3 (.var 20) (.var 1)) (leF 4 (.var 1) (.var 20))
  let pInner : CertRW [dualNNF m, m] :=
    certTautOr rfl rfl
      (certTautExEq 3 (.add (.var 20) (.var 3)) (.var 1))
      (certTautExEq 4 (.add (.var 1) (.var 4)) (.var 20))
  let pEx : CertRW [.ex 1 (dualNNF m), m] :=
    certExNumIntro 1 (dualNNF m) (.var 1) (freeForTermNNF_self 1 _) rfl (noShadowSeq_singleton rfl)
      (certCast (by rw [substNNF_self]) pInner)
  let pAll : CertRW [.all 1 m, .ex 1 (dualNNF m)] :=
    mkAllNum 1 m 1 (freeForTermNNF_self 1 _)
      (fun q hq => by simp at hq; subst hq; simp [m, leF, dualNNF, freeVarsNNF])
      (by simp [freeVarsNNF]) rfl (noShadowSeq_singleton rfl)
      (certCast (by rw [substNNF_self]) (certSwapPair rfl rfl pEx))
  certSwapPair rfl rfl pAll

private theorem certLeTotal20Ext_taut1_rwLen_le : rwLen certLeTotal20Ext_taut1.1 ≤ 8000 := by
  unfold certLeTotal20Ext_taut1; dsimp only
  rw [certSwapPair_rwLen]
  unfold mkAllNum; dsimp only
  refine Nat.le_trans (rwLen_allNum_le _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certSwapPair_rwLen]
  unfold certExNumIntro; dsimp only
  refine Nat.le_trans (Nat.add_le_add_left (rwLen_exNum_le _ _ _ _ _ _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (certTautOr_rwLen_le _ _ _ _) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (certTautExEq_rwLen_le 4 (.add (.var 1) (.var 4)) (.var 20)) _) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
    (certTautExEq_rwLen_le 3 (.add (.var 20) (.var 3)) (.var 1)) _) _) _) _) ?_
  decide

private def certLeTotal20Ext_p1 :
    CertRW [.all 1 (.or (leF 3 (.var 20) (.var 1)) (leF 4 (.var 1) (.var 20)))] :=
  let inner0 : NNFForm := .or (leF 3 (.var 0) (.var 1)) (leF 4 (.var 1) (.var 0))
  let pTaut : CertRW [dualNNF (substNNF 0 (.var 20) (.all 1 inner0)), substNNF 0 (.var 20) (.all 1 inner0)] :=
    certCast (by simp [inner0, leF, substNNF, substTerm]) certLeTotal20Ext_taut1
  certCast (by simp [inner0, leF, substNNF, substTerm])
    (certAllNumInstWithTaut (.var 20) rfl (by decide) pTaut certLeTotal)

private theorem certLeTotal20Ext_p1_rwLen_lt : rwLen certLeTotal20Ext_p1.1 < 2 ^ 19 + 12000 := by
  unfold certLeTotal20Ext_p1; dsimp only
  rw [certCast_rwLen, certAllNumInstWithTaut_rwLen, certCast_rwLen]
  have hlt : rwLen (Γ := [.all 0 (.all 1 (.or (leF 3 (.var 0) (.var 1)) (leF 4 (.var 1) (.var 0))))])
      certLeTotal.1 < 2 ^ 19 := certLeTotal_rwLen_lt
  have ht1 := certLeTotal20Ext_taut1_rwLen_le
  have hc : 25 + nnfLen (.all 0 (.all 1 (.or (leF 3 (.var 0) (.var 1)) (leF 4 (.var 1) (.var 0))))) +
      termLen (.var 20) + 2 * nnfLen (.ex 0 (dualNNF (.all 1 (.or (leF 3 (.var 0) (.var 1)) (leF 4 (.var 1) (.var 0)))))) +
      4 * nnfLen (substNNF 0 (.var 20) (.all 1 (.or (leF 3 (.var 0) (.var 1)) (leF 4 (.var 1) (.var 0))))) ≤ 3000 := by decide
  omega

private def certLeTotal20Ext_p2 :
    CertRW [.or (leF 3 (.var 20) (.var 21)) (leF 4 (.var 21) (.var 20))] :=
  let pTaut : CertRW [dualNNF (substNNF 1 (.var 21) (.or (leF 3 (.var 20) (.var 1)) (leF 4 (.var 1) (.var 20)))),
                      substNNF 1 (.var 21) (.or (leF 3 (.var 20) (.var 1)) (leF 4 (.var 1) (.var 20)))] :=
    certCast (by simp [leF, substNNF, substTerm])
      (certTautOr rfl rfl
        (certTautExEq 3 (.add (.var 20) (.var 3)) (.var 21))
        (certTautExEq 4 (.add (.var 21) (.var 4)) (.var 20)))
  certCast (by simp [leF, substNNF, substTerm])
    (certAllNumInstWithTaut (.var 21) rfl (by decide) pTaut certLeTotal20Ext_p1)

private theorem certLeTotal20Ext_p2_rwLen_lt : rwLen certLeTotal20Ext_p2.1 < 2 ^ 19 + 25000 := by
  unfold certLeTotal20Ext_p2; dsimp only
  rw [certCast_rwLen, certAllNumInstWithTaut_rwLen, certCast_rwLen]
  have hp1 := Nat.le_of_lt certLeTotal20Ext_p1_rwLen_lt
  refine Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left hp1 _) (certTautOr_rwLen_le _ _ _ _)) ?_
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.add_le_add_left (certTautExEq_rwLen_le 4 (.add (.var 21) (.var 4)) (.var 20)) _) _) ?_
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left (certTautExEq_rwLen_le 3 (.add (.var 20) (.var 3)) (.var 21)) _) _) _) ?_
  decide

private def certLeTotal20Ext_imp :
    CertRW [.and (dualNNF (leF 3 (.var 20) (.var 21))) (dualNNF (leF 4 (.var 21) (.var 20))),
            .or (leFormW 22 (.var 20) (.var 21)) (leFormW 23 (.var 21) (.var 20))] :=
  certAndIntro rfl rfl (noShadowSeq_singleton rfl) certLeTotal20Ext_left certLeTotal20Ext_right

private theorem certLeTotal20Ext_imp_rwLen_le : rwLen certLeTotal20Ext_imp.1 ≤ 7000 := by
  unfold certLeTotal20Ext_imp
  rw [certAndIntro_rwLen]
  have hL := certLeTotal20Ext_left_rwLen_le
  have hR := certLeTotal20Ext_right_rwLen_le
  have hs1 : seqWidth [.or (leFormW 22 (.var 20) (.var 21)) (leFormW 23 (.var 21) (.var 20))] ≤ 200 := by decide
  have hs2 : seqWidth [.and (dualNNF (leF 3 (.var 20) (.var 21))) (dualNNF (leF 4 (.var 21) (.var 20))),
                       .or (leFormW 22 (.var 20) (.var 21)) (leFormW 23 (.var 21) (.var 20))] ≤ 400 := by decide
  have hn : nnfLen (.and (dualNNF (leF 3 (.var 20) (.var 21))) (dualNNF (leF 4 (.var 21) (.var 20)))) ≤ 250 := by decide
  omega

/-- Re-bind `PAOrderAndInequalityLawsRW.certLeTotal` to binders `20, 21, 22, 23`. -/
def certLeTotal20Ext : CertRW [leTotal20ExtForm] :=
  certAllNumIntro 20 rfl (certAllNumIntro 21 rfl
    (certMP (A := .or (leF 3 (.var 20) (.var 21)) (leF 4 (.var 21) (.var 20)))
      rfl rfl certLeTotal20Ext_imp certLeTotal20Ext_p2))

theorem certLeTotal20Ext_rwLen_lt : rwLen certLeTotal20Ext.1 < 2 ^ 20 := by
  unfold certLeTotal20Ext
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen, certMP_rwLen]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add (Nat.add_le_add_left (Nat.le_of_lt certLeTotal20Ext_p2_rwLen_lt) _)
      certLeTotal20Ext_imp_rwLen_le) _) _) ?_
  decide

/-- Extended shared context: `zeroOrSucc20` + `leTotal20` + all 11 `ringCtx` laws. -/
def extCtx : List NNFForm :=
  dualNNF zeroOrSucc20ExtForm :: dualNNF leTotal20ExtForm :: ringCtx

theorem noShadowSeq_extCtx : noShadowSeq extCtx :=
  noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)

theorem extCtx_freeVars_nil : ∀ q ∈ extCtx, ∀ v, v ∉ freeVarsNNF q := by
  intro q hq v
  rcases List.mem_cons.mp hq with rfl | h1
  · simp [dualNNF, freeVarsNNF, termVars]
  · rcases List.mem_cons.mp h1 with rfl | h2
    · simp [dualNNF, freeVarsNNF, termVars]
    · exact ringCtx_freeVars_nil q h2 v

theorem seqWidth_extCtx_le : seqWidth extCtx ≤ 3500 := by decide

/-- Discharge `extCtx` ONCE at the top of any closed theorem `φ`. -/
def certDischargeExtCtx {φ : NNFForm} (hφ : noShadowingNNF [] [] φ = true)
    (p : CertRW (φ :: extCtx)) : CertRW [φ] :=
  let s1 : List NNFForm := φ :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of hφ noShadowSeq_ringCtx
  let s0 : List NNFForm := dualNNF leTotal20ExtForm :: s1
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl hs1
  let pRot : CertRW (dualNNF zeroOrSucc20ExtForm :: s0) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | h1
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)))
      (noShadowSeq_cons_of rfl hs0) p
  let pZosW : CertRW (zeroOrSucc20ExtForm :: s0) := rLift rfl hs0 certZeroOrSucc20Ext
  let q0 : CertRW s0 := certCut zeroOrSucc20ExtForm hs0 pZosW pRot
  let pLeW : CertRW (leTotal20ExtForm :: s1) := rLift rfl hs1 certLeTotal20Ext
  let q1 : CertRW s1 := certCut leTotal20ExtForm hs1 pLeW q0
  certDischargeRingCtx hφ q1

theorem certDischargeExtCtx_rwLen_le {φ : NNFForm} (hφ : noShadowingNNF [] [] φ = true)
    (p : CertRW (φ :: extCtx)) :
    rwLen (certDischargeExtCtx hφ p).1 < rwLen p.1 + 26 * nnfLen φ + 2 ^ 24 := by
  unfold certDischargeExtCtx; dsimp only
  refine Nat.lt_of_lt_of_le (certDischargeRingCtx_rwLen_le hφ _) ?_
  rw [certCut_rwLen, certCut_rwLen]
  simp only [rLift, certWk_rwLen]
  have hz := certZeroOrSucc20Ext_rwLen_lt
  have hl := certLeTotal20Ext_rwLen_lt
  have hswR : seqWidth ringCtx ≤ 3000 := by decide
  have hsw1 := seqWidth_cons_le_local φ ringCtx
  have hsw0 := seqWidth_cons_le_local (dualNNF leTotal20ExtForm) (φ :: ringCtx)
  have hnZ : nnfLen zeroOrSucc20ExtForm ≤ 150 := by decide
  have hnL : nnfLen leTotal20ExtForm ≤ 250 := by decide
  have hnDL : nnfLen (dualNNF leTotal20ExtForm) ≤ 250 := by decide
  omega

/-! ## Part 2: Budgeted Sequent Combinators (`BCert` & `SideCtx`) -/

/-- A `CertRW Γ` paired with a purely algebraic `Nat` upper bound on its `rwLen`. -/
structure BCert (Γ : List NNFForm) where
  cert : CertRW Γ
  bound : Nat
  valid : rwLen cert.1 ≤ bound

/-- Side-context predicate asserting `extCtx ⊆ side`. -/
abbrev HasExt (side : List NNFForm) : Prop := ∀ f ∈ extCtx, f ∈ side

theorem hasExt_self : HasExt extCtx := fun _ h => h
theorem hasExt_cons {f : NNFForm} {side : List NNFForm} (h : HasExt side) :
    HasExt (f :: side) := fun x hx => List.mem_cons_of_mem f (h x hx)
theorem hasExt_ring {side : List NNFForm} (h : HasExt side) : HasRing side :=
  fun f hf => h f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))

/-- Bundled side context tracking `noShadowSeq`, `HasExt`, and a pure `Nat` `seqWidth` bound. -/
structure SideCtx (side : List NNFForm) where
  hns : noShadowSeq side
  hext : HasExt side
  sw : Nat
  hsw : seqWidth side ≤ sw

def extSideCtx : SideCtx extCtx :=
  ⟨noShadowSeq_extCtx, hasExt_self, 3500, seqWidth_extCtx_le⟩

def SideCtx.cons {side : List NNFForm} (ctx : SideCtx side) (f : NNFForm)
    (hf : noShadowingNNF [] [] f = true) : SideCtx (f :: side) :=
  ⟨noShadowSeq_cons_of hf ctx.hns, hasExt_cons ctx.hext,
   nnfLen f + ctx.sw + 1,
   Nat.le_trans (seqWidth_cons_le_local f side) (by have := ctx.hsw; omega)⟩

def bCast {Γ Δ : List NNFForm} (h : Γ = Δ) (p : BCert Γ) : BCert Δ :=
  ⟨certCast h p.cert, p.bound, by rw [certCast_rwLen]; exact p.valid⟩

def bWk {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ) (hΔ : noShadowSeq Δ)
    (p : BCert Γ) : BCert Δ :=
  ⟨certWk hsub hΔ p.cert, p.bound, by rw [certWk_rwLen]; exact p.valid⟩

def bLift {φ : NNFForm} {side : List NNFForm} (hφ : noShadowingNNF [] [] φ = true)
    (ctx : SideCtx side) (p : CertRW [φ]) (b : Nat) (hb : rwLen p.1 ≤ b) :
    BCert (φ :: side) :=
  ⟨rLift hφ ctx.hns p, b, by simpa [rLift, certWk_rwLen] using hb⟩

def bCut {side : List NNFForm} (f : NNFForm) (ctx : SideCtx side)
    (p1 : BCert (f :: side)) (p2 : BCert (dualNNF f :: side)) : BCert side :=
  ⟨certCut f ctx.hns p1.cert p2.cert,
   8 + 2 * ctx.sw + nnfLen f + p1.bound + p2.bound,
   by rw [certCut_rwLen]; have := ctx.hsw; have := p1.valid; have := p2.valid; omega⟩

def bAndIntro {side : List NNFForm} {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ctx : SideCtx side) (pa : BCert (a :: side)) (pb : BCert (b :: side)) :
    BCert (.and a b :: side) :=
  ⟨certAndIntro ha hb ctx.hns pa.cert pb.cert,
   10 + 2 * ctx.sw + 2 * nnfLen (.and a b) + pa.bound + pb.bound,
   by rw [certAndIntro_rwLen]
      have h1 := seqWidth_cons_le_local (.and a b) side
      have h2 := ctx.hsw; have h3 := pa.valid; have h4 := pb.valid; omega⟩

def bOrIntroLeft {side : List NNFForm} (a b : NNFForm)
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ctx : SideCtx side) (p : BCert (a :: side)) : BCert (.or a b :: side) :=
  ⟨certOrIntroLeft a b ha hb ctx.hns p.cert,
   8 + 2 * ctx.sw + 2 * nnfLen (.or a b) + p.bound,
   by rw [certOrIntroLeft_rwLen]
      have h1 := seqWidth_cons_le_local (.or a b) side
      have h2 := ctx.hsw; have h3 := p.valid; omega⟩

def bOrIntroRight {side : List NNFForm} (a b : NNFForm)
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ctx : SideCtx side) (p : BCert (b :: side)) : BCert (.or a b :: side) :=
  ⟨certOrIntroRight a b ha hb ctx.hns p.cert,
   8 + 2 * ctx.sw + 2 * nnfLen (.or a b) + p.bound,
   by rw [certOrIntroRight_rwLen]
      have h1 := seqWidth_cons_le_local (.or a b) side
      have h2 := ctx.hsw; have h3 := p.valid; omega⟩

def bSwap2 {a b : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ctx : SideCtx side) (p : BCert (a :: b :: side)) : BCert (b :: a :: side) :=
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
    (noShadowSeq_cons_of hb (noShadowSeq_cons_of ha ctx.hns)) p

def bPackOr2 {a b : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ctx : SideCtx side) (p : BCert (a :: b :: side)) : BCert (.or a b :: side) :=
  have hor : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  let ctxB := ctx.cons b hb
  let p1 := bOrIntroLeft a b ha hb ctxB p
  let ctxOr := ctx.cons (.or a b) hor
  let p2 := bOrIntroRight a b ha hb ctxOr (bSwap2 hor hb ctx p1)
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ht)
    (noShadowSeq_cons_of hor ctx.hns) p2

def bExNum {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hfree : freeForTermNNF x t body = true)
    (hns : noShadowingNNF [] [] (.ex x body) = true) (ctx : SideCtx side)
    (p : BCert (substNNF x t body :: side)) : BCert (.ex x body :: side) :=
  ⟨mkExNum x body t hfree hns ctx.hns p.cert,
   14 + 2 * ctx.sw + 2 * nnfLen (.ex x body) + termLen t + p.bound,
   by unfold mkExNum; dsimp only
      have h := rwLen_exNum_le side x body t hfree p.cert.1
      have := ctx.hsw; have := p.valid; omega⟩

def bAllNum {side : List NNFForm} (x : Nat) (body : NNFForm) (e : Nat)
    (hfree : freeForTermNNF x (.var e) body = true)
    (heSide : ∀ q ∈ side, e ∉ freeVarsNNF q)
    (heF : e ∉ freeVarsNNF (.all x body))
    (hns : noShadowingNNF [] [] (.all x body) = true) (ctx : SideCtx side)
    (p : BCert (substNNF x (.var e) body :: side)) : BCert (.all x body :: side) :=
  ⟨mkAllNum x body e hfree heSide heF hns ctx.hns p.cert,
   11 + 2 * ctx.sw + 2 * nnfLen (.all x body) + e + p.bound,
   by unfold mkAllNum; dsimp only
      have h := rwLen_allNum_le side x body e hfree heSide heF p.cert.1
      have := ctx.hsw; have := p.valid; omega⟩

private theorem noShadowingNNF_wrapAllVars_local (us ns : List Nat) (body : NNFForm)
    (hndU : us.Nodup) (hdisj : ∀ u ∈ us, u ∉ ns)
    (hbody : noShadowingNNF (us ++ ns) [] body = true) :
    noShadowingNNF ns [] (wrapAllVars us body) = true := by
  induction us generalizing ns with
  | nil => exact hbody
  | cons u us' ih =>
    simp only [List.nodup_cons] at hndU
    simp only [wrapAllVars, noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨hdisj u List.mem_cons_self, ih (u :: ns) hndU.2 ?_ ?_⟩
    · intro w hw hm
      rcases List.mem_cons.mp hm with rfl | ht
      · exact hndU.1 hw
      · exact hdisj w (List.mem_cons_of_mem u hw) ht
    · exact noShadowingNNF_mono (fun w hw => by
          simp only [List.mem_append, List.mem_cons] at hw ⊢
          rcases hw with h1 | rfl | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h2)
        (fun _ h => by cases h) hbody

/-- Universally close ANY shadowing-free body over nodup variables `vs` inside `extCtx` with `BCert`! -/
def bWrapAllVars :
    ∀ (vs : List Nat) (body : NNFForm),
      vs.Nodup → noShadowingNNF vs [] body = true →
      BCert (body :: extCtx) → BCert (wrapAllVars vs body :: extCtx)
  | [], _, _, _, p => p
  | v :: vs, body, hnd, hns, p =>
    have hnd' : v ∉ vs ∧ vs.Nodup := List.nodup_cons.mp hnd
    have hnsTail : noShadowingNNF vs [] body = true :=
      noShadowingNNF_mono (fun x hx => List.mem_cons_of_mem v hx) (fun _ h => by cases h) hns
    have hnsAll : noShadowingNNF [] [] (wrapAllVars (v :: vs) body) = true :=
      noShadowingNNF_wrapAllVars_local (v :: vs) [] body hnd (fun _ _ h => by cases h) (by simpa using hns)
    let pInner := bWrapAllVars vs body hnd'.2 hnsTail p
    bAllNum v (wrapAllVars vs body) v (freeForTermNNF_self v _)
      (fun q hq => extCtx_freeVars_nil q hq v) (by simp [freeVarsNNF]) hnsAll extSideCtx
      (bCast (by rw [substNNF_self]) pInner)

/-- Pull `.eq s t` from any depth where `.neq s t ∈ side`. -/
def bEqHyp {side : List NNFForm} (ctx : SideCtx side) {s t : Term}
    (hmem : .neq s t ∈ side) : BCert (.eq s t :: side) :=
  ⟨certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | h1
      · exact List.mem_cons_of_mem _ hmem
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact List.mem_cons_self
        · cases h2)
    (noShadowSeq_cons_of rfl ctx.hns) (certLitTaut (.eq s t) rfl),
   30 + 6 * termLen s + 6 * termLen t,
   by rw [certWk_rwLen]
      have h := certLitTaut_rwLen_le (.eq s t) rfl
      simp only [nnfLen] at h; omega⟩

/-- Equality reflexivity in `SideCtx`. -/
def bRefl {side : List NNFForm} (ctx : SideCtx side) (t : Term) : BCert (.eq t t :: side) :=
  bLift rfl ctx (certEqRefl t) (15 + 3 * termLen t) (by rw [certEqRefl_rwLen]; exact Nat.le_refl _)

/-- Equality symmetry in `SideCtx`. -/
def bSymm {side : List NNFForm} (ctx : SideCtx side) {s t : Term}
    (p : BCert (.eq s t :: side)) : BCert (.eq t s :: side) :=
  let ctx' := ctx.cons (.eq t s) rfl
  let pW : BCert (.eq s t :: .eq t s :: side) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl ctx'.hns) p
  let pSym : BCert (.neq s t :: .eq t s :: side) :=
    ⟨certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases h2)
      (noShadowSeq_cons_of rfl ctx'.hns) (certEqSymm s t),
     85 + 17 * termLen s + 8 * termLen t,
     by rw [certWk_rwLen]; exact certEqSymm_rwLen_le s t⟩
  bCut (.eq s t) ctx' pW pSym

/-- Equality transitivity in `SideCtx`. -/
def bTrans {side : List NNFForm} (ctx : SideCtx side) {a b c : Term}
    (p1 : BCert (.eq a b :: side)) (p2 : BCert (.eq b c :: side)) : BCert (.eq a c :: side) :=
  let ctxAC := ctx.cons (.eq a c) rfl
  let ctxBC := ctxAC.cons (.neq b c) rfl
  let pTr : BCert (.neq a b :: .neq b c :: .eq a c :: side) :=
    ⟨certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · cases h3)
      (noShadowSeq_cons_of rfl ctxBC.hns) (certEqTrans a b c),
     33 + 5 * termLen a + 3 * termLen b + 3 * termLen c,
     by rw [certWk_rwLen]; exact certEqTrans_rwLen_le a b c⟩
  let p1W : BCert (.eq a b :: .neq b c :: .eq a c :: side) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl ctxBC.hns) p1
  let pMid : BCert (.neq b c :: .eq a c :: side) := bCut (.eq a b) ctxBC p1W pTr
  let p2W : BCert (.eq b c :: .eq a c :: side) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl ctxAC.hns) p2
  bCut (.eq b c) ctxAC p2W pMid

/-- Congruence helper in `SideCtx`. -/
private def bCongCut {side : List NNFForm} (ctx : SideCtx side) {a b l r : Term}
    (p : BCert (.eq a b :: side)) (pCong : CertRW [.neq a b, .eq l r])
    (bC : Nat) (hC : rwLen pCong.1 ≤ bC) : BCert (.eq l r :: side) :=
  let ctxRes := ctx.cons (.eq l r) rfl
  let pW : BCert (.eq a b :: .eq l r :: side) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl ctxRes.hns) p
  let pCW : BCert (.neq a b :: .eq l r :: side) :=
    ⟨certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases h2)
      (noShadowSeq_cons_of rfl ctxRes.hns) pCong,
     bC, by rw [certWk_rwLen]; exact hC⟩
  bCut (.eq a b) ctxRes pW pCW

def bSuccCong {side : List NNFForm} (ctx : SideCtx side) {a b : Term}
    (p : BCert (.eq a b :: side)) : BCert (.eq (.succ a) (.succ b) :: side) :=
  bCongCut ctx p (certSuccCong a b) _ (certSuccCong_rwLen_le a b)

def bAddCongL {side : List NNFForm} (ctx : SideCtx side) {a b : Term} (c : Term)
    (p : BCert (.eq a b :: side)) : BCert (.eq (.add a c) (.add b c) :: side) :=
  bCongCut ctx p (certAddCongLeft a b c) _ (certAddCongLeft_rwLen_le a b c)

def bAddCongR {side : List NNFForm} (ctx : SideCtx side) (a : Term) {b c : Term}
    (p : BCert (.eq b c :: side)) : BCert (.eq (.add a b) (.add a c) :: side) :=
  bCongCut ctx p (certAddCongRight a b c) _ (certAddCongRight_rwLen_le a b c)

def bAddCong {side : List NNFForm} (ctx : SideCtx side) {a b c d : Term}
    (p1 : BCert (.eq a b :: side)) (p2 : BCert (.eq c d :: side)) :
    BCert (.eq (.add a c) (.add b d) :: side) :=
  bTrans ctx (bAddCongL ctx c p1) (bAddCongR ctx b p2)

def bMulCongL {side : List NNFForm} (ctx : SideCtx side) {a b : Term} (c : Term)
    (p : BCert (.eq a b :: side)) : BCert (.eq (.mul a c) (.mul b c) :: side) :=
  bCongCut ctx p (certMulCongLeft a b c) _ (certMulCongLeft_rwLen_le a b c)

def bMulCongR {side : List NNFForm} (ctx : SideCtx side) (a : Term) {b c : Term}
    (p : BCert (.eq b c :: side)) : BCert (.eq (.mul a b) (.mul a c) :: side) :=
  bCongCut ctx p (certMulCongRight a b c) _ (certMulCongRight_rwLen_le a b c)

def bMulCong {side : List NNFForm} (ctx : SideCtx side) {a b c d : Term}
    (p1 : BCert (.eq a b :: side)) (p2 : BCert (.eq c d :: side)) :
    BCert (.eq (.mul a c) (.mul b d) :: side) :=
  bTrans ctx (bMulCongL ctx c p1) (bMulCongR ctx b p2)

/-- Derive contradiction `BCert side` from `S(r) = 0`. -/
def bContraSuccZero {side : List NNFForm} (ctx : SideCtx side) {r : Term}
    (p : BCert (.eq (.succ r) .zero :: side)) : BCert side :=
  bCut (.eq (.succ r) .zero) ctx p
    (bLift rfl ctx (certSuccNonZero r) _ (certSuccNonZero_rwLen_le r))

private theorem substTerm_lt20_local {x : Nat} {s t : Term} (hx : 20 ≤ x) (ht : maxVarTerm t < 20) :
    substTerm x s t = t :=
  substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)

private theorem freeFor_lt20_local {x y : Nat} {s : Term} {φ : NNFForm}
    (hy : 20 ≤ y) (hs : maxVarTerm s < 20) (hf : freeForTermNNF x s φ = true) :
    freeForTermNNF x s (.ex y φ) = true := by
  simp only [freeForTermNNF]
  split
  · rfl
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun hm => by have := termVars_le_maxVarTerm hm; omega, hf⟩

private theorem freeFor_all_lt20_local {x y : Nat} {s : Term} {φ : NNFForm}
    (hy : 20 ≤ y) (hs : maxVarTerm s < 20) (hf : freeForTermNNF x s φ = true) :
    freeForTermNNF x s (.all y φ) = true := by
  simp only [freeForTermNNF]
  split
  · rfl
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun hm => by have := termVars_le_maxVarTerm hm; omega, hf⟩

/-- Budgeted 1-variable instantiation of `∀ v20, l = r` from `side`. -/
def bInst1Eq {side : List NNFForm} (ctx : SideCtx side) (l r s : Term)
    (hmem : dualNNF (.all 20 (.eq l r)) ∈ side) :
    BCert (.eq (substTerm 20 s l) (substTerm 20 s r) :: side) :=
  let ls := substTerm 20 s l
  let rs := substTerm 20 s r
  let ctxEq := ctx.cons (.eq ls rs) rfl
  let pAx : BCert (substNNF 20 s (.neq l r) :: .eq ls rs :: side) :=
    ⟨certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases h2)
      (noShadowSeq_cons_of rfl ctxEq.hns) (certLitTaut (.eq ls rs) rfl),
     30 + 6 * termLen ls + 6 * termLen rs,
     by rw [certWk_rwLen]; have h := certLitTaut_rwLen_le (.eq ls rs) rfl; simp only [nnfLen] at h; omega⟩
  let pEx := bExNum 20 (.neq l r) s rfl rfl ctxEq pAx
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ hmem
    · rcases List.mem_cons.mp h1 with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ht)
    (noShadowSeq_cons_of rfl ctx.hns) pEx

/-- Budgeted 2-variable instantiation of `∀ v20 ∀ v21, l = r` (`maxVarTerm s < 20`). -/
def bInst2Eq {side : List NNFForm} (ctx : SideCtx side) (l r s t : Term)
    (hs : maxVarTerm s < 20)
    (hmem : dualNNF (.all 20 (.all 21 (.eq l r))) ∈ side) :
    BCert (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r)) :: side) :=
  let ls := substTerm 21 t (substTerm 20 s l)
  let rs := substTerm 21 t (substTerm 20 s r)
  let ctxEq := ctx.cons (.eq ls rs) rfl
  let pAx : BCert (substNNF 21 t (substNNF 20 s (.neq l r)) :: .eq ls rs :: side) :=
    ⟨certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases h2)
      (noShadowSeq_cons_of rfl ctxEq.hns) (certLitTaut (.eq ls rs) rfl),
     30 + 6 * termLen ls + 6 * termLen rs,
     by rw [certWk_rwLen]; have h := certLitTaut_rwLen_le (.eq ls rs) rfl; simp only [nnfLen] at h; omega⟩
  let pEx1 := bExNum 21 (substNNF 20 s (.neq l r)) t rfl rfl ctxEq pAx
  let pEx0 := bExNum 20 (.ex 21 (.neq l r)) s (freeFor_lt20_local (by omega) hs rfl) rfl ctxEq
    (bCast (by simp [substNNF]) pEx1)
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ hmem
    · rcases List.mem_cons.mp h1 with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ht)
    (noShadowSeq_cons_of rfl ctx.hns) pEx0

/-- Budgeted 3-variable instantiation of `∀ v20 ∀ v21 ∀ v22, l = r` (`maxVarTerm s, t < 20`). -/
def bInst3Eq {side : List NNFForm} (ctx : SideCtx side) (l r s t u : Term)
    (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20)
    (hmem : dualNNF (.all 20 (.all 21 (.all 22 (.eq l r)))) ∈ side) :
    BCert (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
               (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) :: side) :=
  let ls := substTerm 22 u (substTerm 21 t (substTerm 20 s l))
  let rs := substTerm 22 u (substTerm 21 t (substTerm 20 s r))
  let ctxEq := ctx.cons (.eq ls rs) rfl
  let pAx : BCert (substNNF 22 u (substNNF 21 t (substNNF 20 s (.neq l r))) :: .eq ls rs :: side) :=
    ⟨certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases h2)
      (noShadowSeq_cons_of rfl ctxEq.hns) (certLitTaut (.eq ls rs) rfl),
     30 + 6 * termLen ls + 6 * termLen rs,
     by rw [certWk_rwLen]; have h := certLitTaut_rwLen_le (.eq ls rs) rfl; simp only [nnfLen] at h; omega⟩
  let pEx2 := bExNum 22 (substNNF 21 t (substNNF 20 s (.neq l r))) u rfl rfl ctxEq pAx
  let pEx1 := bExNum 21 (.ex 22 (substNNF 20 s (.neq l r))) t
    (freeFor_lt20_local (by omega) ht rfl) rfl ctxEq (bCast (by simp [substNNF]) pEx2)
  let pEx0 := bExNum 20 (.ex 21 (.ex 22 (.neq l r))) s
    (freeFor_lt20_local (by omega) hs (freeFor_lt20_local (by omega) hs rfl)) rfl ctxEq
    (bCast (by simp [substNNF]) pEx1)
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ hmem
    · rcases List.mem_cons.mp h1 with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ htail)
    (noShadowSeq_cons_of rfl ctx.hns) pEx0

def bAddComm {side : List NNFForm} (ctx : SideCtx side) (s t : Term) (hs : maxVarTerm s < 20) :
    BCert (.eq (.add s t) (.add t s) :: side) :=
  bCast (by simp [substTerm, substTerm_lt20_local (x := 21) (by decide) hs])
    (bInst2Eq ctx (.add (.var 20) (.var 21)) (.add (.var 21) (.var 20)) s t hs
      (hasExt_ring ctx.hext _ (by simp [ringCtx, ringLaws, addComm20Form])))

def bAddAssoc {side : List NNFForm} (ctx : SideCtx side) (s t u : Term)
    (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) :
    BCert (.eq (.add (.add s t) u) (.add s (.add t u)) :: side) :=
  bCast (by simp [substTerm, substTerm_lt20_local (x := 21) (by decide) hs,
      substTerm_lt20_local (x := 22) (by decide) hs, substTerm_lt20_local (x := 22) (by decide) ht])
    (bInst3Eq ctx (.add (.add (.var 20) (.var 21)) (.var 22))
      (.add (.var 20) (.add (.var 21) (.var 22))) s t u hs ht
      (hasExt_ring ctx.hext _ (by simp [ringCtx, ringLaws, addAssoc20Form])))

def bMulComm {side : List NNFForm} (ctx : SideCtx side) (s t : Term) (hs : maxVarTerm s < 20) :
    BCert (.eq (.mul s t) (.mul t s) :: side) :=
  bCast (by simp [substTerm, substTerm_lt20_local (x := 21) (by decide) hs])
    (bInst2Eq ctx (.mul (.var 20) (.var 21)) (.mul (.var 21) (.var 20)) s t hs
      (hasExt_ring ctx.hext _ (by simp [ringCtx, ringLaws, mulComm20Form])))

def bMulAssoc {side : List NNFForm} (ctx : SideCtx side) (s t u : Term)
    (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) :
    BCert (.eq (.mul (.mul s t) u) (.mul s (.mul t u)) :: side) :=
  bCast (by simp [substTerm, substTerm_lt20_local (x := 21) (by decide) hs,
      substTerm_lt20_local (x := 22) (by decide) hs, substTerm_lt20_local (x := 22) (by decide) ht])
    (bInst3Eq ctx (.mul (.mul (.var 20) (.var 21)) (.var 22))
      (.mul (.var 20) (.mul (.var 21) (.var 22))) s t u hs ht
      (hasExt_ring ctx.hext _ (by simp [ringCtx, ringLaws, mulAssoc20Form])))

def bMulLDist {side : List NNFForm} (ctx : SideCtx side) (s t u : Term)
    (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) :
    BCert (.eq (.mul s (.add t u)) (.add (.mul s t) (.mul s u)) :: side) :=
  bCast (by simp [substTerm, substTerm_lt20_local (x := 21) (by decide) hs,
      substTerm_lt20_local (x := 22) (by decide) hs, substTerm_lt20_local (x := 22) (by decide) ht])
    (bInst3Eq ctx (.mul (.var 20) (.add (.var 21) (.var 22)))
      (.add (.mul (.var 20) (.var 21)) (.mul (.var 20) (.var 22))) s t u hs ht
      (hasExt_ring ctx.hext _ (by simp [ringCtx, ringLaws, mulLDist20Form])))

def bMulRDist {side : List NNFForm} (ctx : SideCtx side) (s t u : Term)
    (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) (hu : maxVarTerm u < 20) :
    BCert (.eq (.mul (.add s t) u) (.add (.mul s u) (.mul t u)) :: side) :=
  have hst : maxVarTerm (.add s t) < 20 := by simp [maxVarTerm]; omega
  bTrans ctx (bMulComm ctx (.add s t) u hst)
    (bTrans ctx (bMulLDist ctx u s t hu hs)
      (bAddCong ctx (bMulComm ctx u s hu) (bMulComm ctx u t hu)))

def bAddSuccL {side : List NNFForm} (ctx : SideCtx side) (s t : Term) (hs : maxVarTerm s < 20) :
    BCert (.eq (.add (.succ s) t) (.succ (.add s t)) :: side) :=
  bCast (by simp [substTerm, substTerm_lt20_local (x := 21) (by decide) hs])
    (bInst2Eq ctx (.add (.succ (.var 20)) (.var 21)) (.succ (.add (.var 20) (.var 21))) s t hs
      (hasExt_ring ctx.hext _ (by simp [ringCtx, ringLaws, addSuccL20Form])))

def bAddSuccR {side : List NNFForm} (ctx : SideCtx side) (s t : Term) :
    BCert (.eq (.add s (.succ t)) (.succ (.add s t)) :: side) :=
  bLift rfl ctx (certAddSuccS s t) _ (certAddSuccS_rwLen_le s t)

def bAddZeroL {side : List NNFForm} (ctx : SideCtx side) (t : Term) :
    BCert (.eq (.add .zero t) t :: side) :=
  bCast (by simp [substTerm])
    (bInst1Eq ctx (.add .zero (.var 20)) (.var 20) t
      (hasExt_ring ctx.hext _ (by simp [ringCtx, ringLaws, addZeroL20Form])))

def bAddZeroR {side : List NNFForm} (ctx : SideCtx side) (t : Term) :
    BCert (.eq (.add t .zero) t :: side) :=
  bLift rfl ctx (certAddZero t) _ (certAddZero_rwLen_le t)

def bMulSuccR {side : List NNFForm} (ctx : SideCtx side) (s t : Term) :
    BCert (.eq (.mul s (.succ t)) (.add (.mul s t) s) :: side) :=
  bLift rfl ctx (certMulSuccS s t) _ (certMulSuccS_rwLen_le s t)

def bMulLeftComm {side : List NNFForm} (ctx : SideCtx side) (a b c : Term)
    (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) :
    BCert (.eq (.mul a (.mul b c)) (.mul b (.mul a c)) :: side) :=
  bTrans ctx (bSymm ctx (bMulAssoc ctx a b c ha hb))
    (bTrans ctx (bMulCongL ctx c (bMulComm ctx a b ha))
      (bMulAssoc ctx b a c hb ha))

def bAddLeftComm {side : List NNFForm} (ctx : SideCtx side) (a b c : Term)
    (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) :
    BCert (.eq (.add a (.add b c)) (.add b (.add a c)) :: side) :=
  bTrans ctx (bSymm ctx (bAddAssoc ctx a b c ha hb))
    (bTrans ctx (bAddCongL ctx c (bAddComm ctx a b ha))
      (bAddAssoc ctx b a c hb ha))

def bAddFourMid {side : List NNFForm} (ctx : SideCtx side) (a b c d : Term)
    (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20) :
    BCert (.eq (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d)) :: side) :=
  bTrans ctx (bAddAssoc ctx a b (.add c d) ha hb)
    (bTrans ctx (bAddCongR ctx a (bAddLeftComm ctx b c d hb hc))
      (bSymm ctx (bAddAssoc ctx a c (.add b d) ha hc)))

/-- Left additive cancellation in `SideCtx`: from `c + a = c + b`, derive `a = b`. -/
def bAddCancelL {side : List NNFForm} (ctx : SideCtx side) {a b c : Term}
    (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (p : BCert (.eq (.add c a) (.add c b) :: side)) : BCert (.eq a b :: side) :=
  let ctxRes := ctx.cons (.eq a b) rfl
  let body : NNFForm := .and (.eq (.add (.var 22) (.var 20)) (.add (.var 22) (.var 21)))
                             (.neq (.var 20) (.var 21))
  let pLeft : BCert (.eq (.add c a) (.add c b) :: .eq a b :: side) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl ctxRes.hns) p
  let pRight : BCert (.neq a b :: .eq a b :: side) :=
    ⟨certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases h2)
      (noShadowSeq_cons_of rfl ctxRes.hns) (certLitTaut (.eq a b) rfl),
     30 + 6 * termLen a + 6 * termLen b,
     by rw [certWk_rwLen]; have h := certLitTaut_rwLen_le (.eq a b) rfl; simp only [nnfLen] at h; omega⟩
  let pAnd := bAndIntro rfl rfl ctxRes pLeft pRight
  have hSubEq : substNNF 22 c (substNNF 21 b (substNNF 20 a body)) =
      .and (.eq (.add c a) (.add c b)) (.neq a b) := by
    simp [body, substNNF, substTerm,
      substTerm_lt20_local (x := 21) (by decide) ha,
      substTerm_lt20_local (x := 22) (by decide) ha,
      substTerm_lt20_local (x := 22) (by decide) hb]
  let pEx2 := bExNum 22 (substNNF 21 b (substNNF 20 a body)) c rfl rfl ctxRes (bCast (by rw [hSubEq]) pAnd)
  let pEx1 := bExNum 21 (.ex 22 (substNNF 20 a body)) b (freeFor_lt20_local (by decide) hb rfl) rfl ctxRes
    (bCast (by simp [substNNF]) pEx2)
  let pEx0 := bExNum 20 (.ex 21 (.ex 22 body)) a
    (freeFor_lt20_local (by decide) ha (freeFor_lt20_local (by decide) ha rfl)) rfl ctxRes
    (bCast (by simp [substNNF]) pEx1)
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ (hasExt_ring ctx.hext _ (by simp [ringCtx, ringLaws, addCancelL20Form, body, dualNNF]))
    · exact ht) ctxRes.hns pEx0

/-- Contradiction from `a + S(u) = a` (`maxVarTerm u < 19`). -/
def bNotLtSelf {side : List NNFForm} (ctx : SideCtx side) {a u : Term}
    (hu : maxVarTerm u < 20) (p : BCert (.eq (.add a (.succ u)) a :: side)) : BCert side :=
  have hsu : maxVarTerm (.succ u) < 20 := by simpa [maxVarTerm] using hu
  let hEq : BCert (.eq (.add a (.succ u)) (.add a .zero) :: side) :=
    bTrans ctx p (bSymm ctx (bAddZeroR ctx a))
  let hS0 : BCert (.eq (.succ u) .zero :: side) := bAddCancelL ctx hsu (by decide) hEq
  bContraSuccZero ctx hS0

/-- Case split on `t = 0` vs `t = S(v)` inside `SideCtx` (`maxVarTerm t < 20`, `v` fresh in `side` and `t`). -/
def bZeroOrSuccSplit {side : List NNFForm} (ctx : SideCtx side) (t : Term) (v : Nat)
    (ht : maxVarTerm t < 20) (hv21 : v ≠ 21) (hvT : maxVarTerm t < v)
    (hfresh : ∀ q ∈ side, v ∉ freeVarsNNF q)
    (pZero : BCert (.neq t .zero :: side))
    (pSucc : BCert (.neq t (.succ (.var v)) :: side)) : BCert side :=
  have hSubT : substTerm 21 (.var v) t = t :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hv_all : v ∉ freeVarsNNF (.all 21 (.neq t (.succ (.var 21)))) := by
    simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro ⟨h1 | h2, _⟩
    · have := termVars_le_maxVarTerm h1; omega
    · exact hv21 h2
  let pAll : BCert (.all 21 (.neq t (.succ (.var 21))) :: side) :=
    bAllNum 21 (.neq t (.succ (.var 21))) v rfl hfresh hv_all rfl ctx
      (bCast (by simp [substNNF, substTerm, hSubT]) pSucc)
  let pAnd := bAndIntro rfl rfl ctx pZero pAll
  let body20 : NNFForm := .and (.neq (.var 20) .zero) (.all 21 (.neq (.var 20) (.succ (.var 21))))
  have hFree20 : freeForTermNNF 20 t body20 = true := by
    simp only [body20, freeForTermNNF, Bool.true_and]
    exact freeFor_all_lt20_local (by decide) ht rfl
  let pEx := bExNum 20 body20 t hFree20 rfl ctx
    (bCast (by simp [body20, substNNF, substTerm]) pAnd)
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht'
    · exact ctx.hext _ (by simp [extCtx, body20, dualNNF])
    · exact ht') ctx.hns pEx

/-- Case split on `a + v = b` vs `b + v = a` inside `SideCtx` (`maxVarTerm a, b < v < 20`). -/
def bLeTotalSplit {side : List NNFForm} (ctx : SideCtx side) (a b : Term) (v : Nat)
    (ha20 : maxVarTerm a < 20) (hb20 : maxVarTerm b < 20)
    (haV : maxVarTerm a < v) (hbV : maxVarTerm b < v)
    (hv22 : v ≠ 22) (hv23 : v ≠ 23)
    (hfresh : ∀ q ∈ side, v ∉ freeVarsNNF q)
    (pAB : BCert (.neq (.add a (.var v)) b :: side))
    (pBA : BCert (.neq (.add b (.var v)) a :: side)) : BCert side :=
  have hSubA22 : substTerm 22 (.var v) a = a :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hSubB22 : substTerm 22 (.var v) b = b :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hSubA23 : substTerm 23 (.var v) a = a :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hSubB23 : substTerm 23 (.var v) b = b :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hv_f1 : v ∉ freeVarsNNF (notLeFormW 22 a b) := by
    simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro ⟨(h1 | h2) | h3, _⟩
    · have := termVars_le_maxVarTerm h1; omega
    · exact hv22 h2
    · have := termVars_le_maxVarTerm h3; omega
  have hv_f2 : v ∉ freeVarsNNF (notLeFormW 23 b a) := by
    simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro ⟨(h1 | h2) | h3, _⟩
    · have := termVars_le_maxVarTerm h1; omega
    · exact hv23 h2
    · have := termVars_le_maxVarTerm h3; omega
  let pAll1 : BCert (notLeFormW 22 a b :: side) :=
    bAllNum 22 (.neq (.add a (.var 22)) b) v rfl hfresh hv_f1 rfl ctx
      (bCast (by simp [substNNF, substTerm, hSubA22, hSubB22]) pAB)
  let pAll2 : BCert (notLeFormW 23 b a :: side) :=
    bAllNum 23 (.neq (.add b (.var 23)) a) v rfl hfresh hv_f2 rfl ctx
      (bCast (by simp [substNNF, substTerm, hSubA23, hSubB23]) pBA)
  let pAnd := bAndIntro rfl rfl ctx pAll1 pAll2
  let inner : NNFForm := .and (notLeFormW 22 (.var 20) (.var 21)) (notLeFormW 23 (.var 21) (.var 20))
  have hSubA21 : substTerm 21 b a = a := substTerm_lt20_local (x := 21) (by decide) ha20
  have hFree21 : freeForTermNNF 21 b (substNNF 20 a inner) = true := by
    simp only [inner, substNNF, substTerm, show (21 == 20) = false from rfl,
      show (22 == 20) = false from rfl, show (23 == 20) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, freeForTermNNF, Bool.and_eq_true]
    exact ⟨freeFor_all_lt20_local (by decide) hb20 rfl, freeFor_all_lt20_local (by decide) hb20 rfl⟩
  let pEx1 := bExNum 21 (substNNF 20 a inner) b hFree21 rfl ctx
    (bCast (by simp [inner, substNNF, substTerm, hSubA21]) pAnd)
  have hFree20 : freeForTermNNF 20 a (.ex 21 inner) = true := by
    refine freeFor_lt20_local (by decide) ha20 ?_
    simp only [inner, freeForTermNNF, Bool.and_eq_true]
    exact ⟨freeFor_all_lt20_local (by decide) ha20 rfl, freeFor_all_lt20_local (by decide) ha20 rfl⟩
  let pEx0 := bExNum 20 (.ex 21 inner) a hFree20 rfl ctx (bCast (by simp [substNNF]) pEx1)
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht'
    · exact ctx.hext _ (by simp [extCtx, inner, dualNNF])
    · exact ht') ctx.hns pEx0

/-- Introduce `leFormW 15 a b` from `a + w = b` (`maxVarTerm a, b < 15`). -/
def bIntroLe15 {side : List NNFForm} (ctx : SideCtx side) {a b : Term} (w : Term)
    (ha : maxVarTerm a < 15) (hb : maxVarTerm b < 15)
    (pEq : BCert (.eq (.add a w) b :: side)) : BCert (leFormW 15 a b :: side) :=
  have hSubA : substTerm 15 w a = a :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hSubB : substTerm 15 w b = b :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  bExNum 15 (.eq (.add a (.var 15)) b) w rfl rfl ctx
    (bCast (by simp [substNNF, substTerm, hSubA, hSubB]) pEq)

/-- Introduce `ltFormW 15 a b` from `a + S(w) = b` (`maxVarTerm a, b < 15`). -/
def bIntroLt15 {side : List NNFForm} (ctx : SideCtx side) {a b : Term} (w : Term)
    (ha : maxVarTerm a < 15) (hb : maxVarTerm b < 15)
    (pEq : BCert (.eq (.add a (.succ w)) b :: side)) : BCert (ltFormW 15 a b :: side) :=
  have hSubA : substTerm 15 w a = a :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hSubB : substTerm 15 w b = b :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  bExNum 15 (.eq (.add a (.succ (.var 15))) b) w rfl rfl ctx
    (bCast (by simp [substNNF, substTerm, hSubA, hSubB]) pEq)

/-- Generic `notLeFormW` introduction: from `.neq (a + var k) b :: side`, derive `notLeFormW k a b :: side`. -/
def bIntroNotLe {side : List NNFForm} (ctx : SideCtx side) (k : Nat) (a b : Term)
    (hfresh : ∀ q ∈ side, k ∉ freeVarsNNF q)
    (_ha : maxVarTerm a < k) (_hb : maxVarTerm b < k)
    (p : BCert (.neq (.add a (.var k)) b :: side)) : BCert (notLeFormW k a b :: side) :=
  have hfv : k ∉ freeVarsNNF (notLeFormW k a b) := by
    simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro ⟨_, hne⟩; simp at hne
  bAllNum k (.neq (.add a (.var k)) b) k (freeForTermNNF_self k _) hfresh hfv rfl ctx
    (bCast (by rw [substNNF_self]) p)

/-- Generic `notLtFormW` introduction: from `.neq (a + S(var k)) b :: side`, derive `notLtFormW k a b :: side`. -/
def bIntroNotLt {side : List NNFForm} (ctx : SideCtx side) (k : Nat) (a b : Term)
    (hfresh : ∀ q ∈ side, k ∉ freeVarsNNF q)
    (_ha : maxVarTerm a < k) (_hb : maxVarTerm b < k)
    (p : BCert (.neq (.add a (.succ (.var k))) b :: side)) : BCert (notLtFormW k a b :: side) :=
  have hfv : k ∉ freeVarsNNF (notLtFormW k a b) := by
    simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro ⟨_, hne⟩; simp at hne
  bAllNum k (.neq (.add a (.succ (.var k))) b) k (freeForTermNNF_self k _) hfresh hfv rfl ctx
    (bCast (by rw [substNNF_self]) p)

/-- Core reusable positive-factor strict order cancellation in `SideCtx`:
    for ANY `a, b, c, w` with `maxVarTerm a, b, c, w < 15` (`16, 17` fresh in `side`),
    from `a * c + S(w) = b * c`, derive `ltFormW 15 a b`! -/
def bMulLtCancelCore {side : List NNFForm} (ctx : SideCtx side) (a b c w : Term)
    (ha : maxVarTerm a < 15) (hb : maxVarTerm b < 15)
    (hc : maxVarTerm c < 15) (hw : maxVarTerm w < 15)
    (h16 : ∀ q ∈ side, 16 ∉ freeVarsNNF q) (h17 : ∀ q ∈ side, 17 ∉ freeVarsNNF q)
    (hLt : BCert (.eq (.add (.mul a c) (.succ w)) (.mul b c) :: side)) :
    BCert (ltFormW 15 a b :: side) :=
  let goal := ltFormW 15 a b
  let ctxG := ctx.cons goal rfl
  have h16G : ∀ q ∈ goal :: side, 16 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp only [goal, freeVarsNNF, List.mem_filter, List.mem_append, termVars,
        List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨(h1 | h2) | h3, _⟩
      · have := termVars_le_maxVarTerm h1; omega
      · omega
      · have := termVars_le_maxVarTerm h3; omega
    · exact h16 q ht
  -- Branch 1 (`a + v16 = b`): split `v16 = 0` vs `v16 = S(v17)`
  let ctx1 := ctxG.cons (.neq (.add a (.var 16)) b) rfl
  have h17_1 : ∀ q ∈ .neq (.add a (.var 16)) b :: goal :: side, 17 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp only [freeVarsNNF, List.mem_append, termVars, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((h' | h') | h')
      · have := termVars_le_maxVarTerm h'; omega
      · omega
      · have := termVars_le_maxVarTerm h'; omega
    · rcases List.mem_cons.mp h1 with rfl | ht
      · simp only [goal, freeVarsNNF, List.mem_filter, List.mem_append, termVars,
          List.mem_cons, List.not_mem_nil, or_false]
        rintro ⟨(h' | h') | h', _⟩
        · have := termVars_le_maxVarTerm h'; omega
        · omega
        · have := termVars_le_maxVarTerm h'; omega
      · exact h17 q ht
  -- Subbranch 1a (`v16 = 0` → `a = b` → `b*c + S(w) = b*c` → contradiction!)
  let ctx1a := ctx1.cons (.neq (.var 16) .zero) rfl
  let h16z := bEqHyp ctx1a List.mem_cons_self
  let hAB1a := bEqHyp ctx1a (List.mem_cons_of_mem _ List.mem_cons_self)
  let hAeqB : BCert (.eq a b :: _) :=
    bTrans ctx1a (bSymm ctx1a (bAddZeroR ctx1a a))
      (bTrans ctx1a (bAddCongR ctx1a a (bSymm ctx1a h16z)) hAB1a)
  let hLt1a : BCert (.eq (.add (.mul a c) (.succ w)) (.mul b c) :: _) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))))
      (noShadowSeq_cons_of rfl ctx1a.hns) hLt
  let hSelf1a : BCert (.eq (.add (.mul b c) (.succ w)) (.mul b c) :: _) :=
    bTrans ctx1a (bAddCongL ctx1a (.succ w) (bMulCongL ctx1a c (bSymm ctx1a hAeqB))) hLt1a
  let p1a : BCert (.neq (.var 16) .zero :: .neq (.add a (.var 16)) b :: goal :: side) :=
    bNotLtSelf ctx1a (by omega) hSelf1a
  -- Subbranch 1b (`v16 = S(v17)` → `a + S(v17) = b` → `ltFormW 15 a b`!)
  let ctx1b := ctx1.cons (.neq (.var 16) (.succ (.var 17))) rfl
  let h16s := bEqHyp ctx1b List.mem_cons_self
  let hAB1b := bEqHyp ctx1b (List.mem_cons_of_mem _ List.mem_cons_self)
  let hLtB : BCert (.eq (.add a (.succ (.var 17))) b :: _) :=
    bTrans ctx1b (bAddCongR ctx1b a (bSymm ctx1b h16s)) hAB1b
  let p1b : BCert (.neq (.var 16) (.succ (.var 17)) :: .neq (.add a (.var 16)) b :: goal :: side) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) ctx1b.hns (bIntroLt15 ctx1b (.var 17) ha hb hLtB)
  let pBranch1 : BCert (.neq (.add a (.var 16)) b :: goal :: side) :=
    bZeroOrSuccSplit ctx1 (.var 16) 17 (by decide) (by decide) (by decide) h17_1 p1a p1b
  -- Branch 2 (`b + v16 = a` → `b*c + S(v16*c + w) = b*c` → contradiction!)
  let ctx2 := ctxG.cons (.neq (.add b (.var 16)) a) rfl
  let hBA2 := bEqHyp ctx2 List.mem_cons_self
  let hLt2 : BCert (.eq (.add (.mul a c) (.succ w)) (.mul b c) :: _) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl ctx2.hns) hLt
  have hbc20 : maxVarTerm (.mul b c) < 20 := by simp [maxVarTerm]; omega
  have h16c20 : maxVarTerm (.mul (.var 16) c) < 20 := by simp [maxVarTerm]; omega
  let hSelf2 : BCert (.eq (.add (.mul b c) (.succ (.add (.mul (.var 16) c) w))) (.mul b c) :: _) :=
    bTrans ctx2 (bAddCongR ctx2 (.mul b c) (bSymm ctx2 (bAddSuccR ctx2 (.mul (.var 16) c) w)))
      (bTrans ctx2 (bSymm ctx2 (bAddAssoc ctx2 (.mul b c) (.mul (.var 16) c) (.succ w) hbc20 h16c20))
        (bTrans ctx2 (bAddCongL ctx2 (.succ w)
          (bTrans ctx2 (bSymm ctx2 (bMulRDist ctx2 b (.var 16) c (by omega) (by decide) (by omega)))
            (bMulCongL ctx2 c hBA2))) hLt2))
  let pBranch2 : BCert (.neq (.add b (.var 16)) a :: goal :: side) :=
    bNotLtSelf ctx2 (by simp [maxVarTerm]; omega) hSelf2
  bLeTotalSplit ctxG a b 16 (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
    h16G pBranch1 pBranch2

/-! ## Part 3: Group 1 — Signed Raster-Digit Difference & Bounded-Digit Flag Arithmetic (`T1`–`T5`) -/

/-- **T1 (`fundedSubSuccGapForm`, matching `D4SignedGapPort.stepAt`):** `∀ v0, v0 + 1 = S(v0)`. -/
def fundedSubSuccGapForm : NNFForm :=
  wrapAllVars [0] (.eq (.add (.var 0) (.succ .zero)) (.succ (.var 0)))

def bCertT1InRing : BCert (fundedSubSuccGapForm :: extCtx) :=
  let p := bTrans extSideCtx (bAddSuccR extSideCtx (.var 0) .zero)
    (bSuccCong extSideCtx (bAddZeroR extSideCtx (.var 0)))
  bWrapAllVars [0] _ (by decide) rfl p

/-- **T2 (`fundedSubShiftUniqueForm`):**
    `∀ v0..v4, (v0 + v2 = v1 → (v0 + v4) + v2 = v1 + v4) ∧ ((v0 + v2 = v1 ∧ v0 + v3 = v1) → v2 = v3)`. -/
def fundedSubShiftUniqueForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4]
    (.and (.or (.neq (.add (.var 0) (.var 2)) (.var 1))
               (.eq (.add (.add (.var 0) (.var 4)) (.var 2)) (.add (.var 1) (.var 4))))
          (.or (.neq (.add (.var 0) (.var 2)) (.var 1))
               (.or (.neq (.add (.var 0) (.var 3)) (.var 1))
                    (.eq (.var 2) (.var 3)))))

def bCertT2InRing : BCert (fundedSubShiftUniqueForm :: extCtx) :=
  let a := Term.var 0; let b := Term.var 1; let d1 := Term.var 2; let d2 := Term.var 3; let c := Term.var 4
  -- Part A: `a + d1 = b → (a + c) + d1 = b + c`
  let ctxA := extSideCtx.cons (.neq (.add a d1) b) rfl
  let hEqA := bEqHyp ctxA List.mem_cons_self
  let pA1 : BCert (.eq (.add (.add a c) d1) (.add b c) :: _) :=
    bTrans ctxA (bAddAssoc ctxA a c d1 (by decide) (by decide))
      (bTrans ctxA (bAddCongR ctxA a (bAddComm ctxA c d1 (by decide)))
        (bTrans ctxA (bSymm ctxA (bAddAssoc ctxA a d1 c (by decide) (by decide)))
          (bAddCongL ctxA c hEqA)))
  let pA := bPackOr2 rfl rfl extSideCtx (bSwap2 rfl rfl extSideCtx pA1)
  -- Part B: `a + d1 = b → a + d2 = b → d1 = d2`
  let ctxB1 := extSideCtx.cons (.neq (.add a d1) b) rfl
  let ctxB2 := ctxB1.cons (.neq (.add a d2) b) rfl
  let h1 := bEqHyp ctxB2 (List.mem_cons_of_mem _ List.mem_cons_self)
  let h2 := bEqHyp ctxB2 List.mem_cons_self
  let pD : BCert (.eq d1 d2 :: _) :=
    bAddCancelL ctxB2 (by decide) (by decide) (bTrans ctxB2 h1 (bSymm ctxB2 h2))
  let pBInner := bPackOr2 rfl rfl ctxB1 (bSwap2 rfl rfl ctxB1 pD)
  let pB := bPackOr2 rfl rfl extSideCtx (bSwap2 rfl rfl extSideCtx pBInner)
  bWrapAllVars [0, 1, 2, 3, 4] _ (by decide) rfl (bAndIntro rfl rfl extSideCtx pA pB)

/-- **T3 (`signedDiffTrichotomyForm`):** `∀ v0 ∀ v1, v0 = v1 ∨ (v0 < v1 ∨ v1 < v0)`. -/
def signedDiffTrichotomyForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (.eq (.var 0) (.var 1))
         (.or (ltFormW 15 (.var 0) (.var 1)) (ltFormW 15 (.var 1) (.var 0))))

def bCertT3InRing : BCert (signedDiffTrichotomyForm :: extCtx) :=
  let a := Term.var 0; let b := Term.var 1
  let goal := NNFForm.or (.eq a b) (.or (ltFormW 15 a b) (ltFormW 15 b a))
  let ctxG := extSideCtx.cons goal rfl
  have h16G : ∀ q ∈ goal :: extCtx, 16 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [goal, freeVarsNNF, termVars, a, b]
    · exact extCtx_freeVars_nil q ht 16
  -- Case 1: `a + v16 = b`
  let ctx1 := ctxG.cons (.neq (.add a (.var 16)) b) rfl
  have h17_1 : ∀ q ∈ .neq (.add a (.var 16)) b :: goal :: extCtx, 17 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, a, b]
    · rcases List.mem_cons.mp h1 with rfl | ht
      · simp [goal, freeVarsNNF, termVars, a, b]
      · exact extCtx_freeVars_nil q ht 17
  let ctx1a := ctx1.cons (.neq (.var 16) .zero) rfl
  let hEq1a := bTrans ctx1a (bSymm ctx1a (bAddZeroR ctx1a a))
    (bTrans ctx1a (bAddCongR ctx1a a (bSymm ctx1a (bEqHyp ctx1a List.mem_cons_self)))
      (bEqHyp ctx1a (List.mem_cons_of_mem _ List.mem_cons_self)))
  let p1a : BCert (.neq (.var 16) .zero :: .neq (.add a (.var 16)) b :: goal :: extCtx) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) ctx1a.hns
      (bOrIntroLeft (.eq a b) (.or (ltFormW 15 a b) (ltFormW 15 b a)) rfl rfl ctx1a hEq1a)
  let ctx1b := ctx1.cons (.neq (.var 16) (.succ (.var 17))) rfl
  let hLt1b := bTrans ctx1b (bAddCongR ctx1b a (bSymm ctx1b (bEqHyp ctx1b List.mem_cons_self)))
    (bEqHyp ctx1b (List.mem_cons_of_mem _ List.mem_cons_self))
  let p1b : BCert (.neq (.var 16) (.succ (.var 17)) :: .neq (.add a (.var 16)) b :: goal :: extCtx) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) ctx1b.hns
      (bOrIntroRight (.eq a b) (.or (ltFormW 15 a b) (ltFormW 15 b a)) rfl rfl ctx1b
        (bOrIntroLeft (ltFormW 15 a b) (ltFormW 15 b a) rfl rfl ctx1b
          (bIntroLt15 ctx1b (.var 17) (by decide) (by decide) hLt1b)))
  let pCase1 := bZeroOrSuccSplit ctx1 (.var 16) 17 (by decide) (by decide) (by decide) h17_1 p1a p1b
  -- Case 2: `b + v16 = a`
  let ctx2 := ctxG.cons (.neq (.add b (.var 16)) a) rfl
  have h17_2 : ∀ q ∈ .neq (.add b (.var 16)) a :: goal :: extCtx, 17 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, a, b]
    · rcases List.mem_cons.mp h1 with rfl | ht
      · simp [goal, freeVarsNNF, termVars, a, b]
      · exact extCtx_freeVars_nil q ht 17
  let ctx2a := ctx2.cons (.neq (.var 16) .zero) rfl
  let hEq2a := bSymm ctx2a (bTrans ctx2a (bSymm ctx2a (bAddZeroR ctx2a b))
    (bTrans ctx2a (bAddCongR ctx2a b (bSymm ctx2a (bEqHyp ctx2a List.mem_cons_self)))
      (bEqHyp ctx2a (List.mem_cons_of_mem _ List.mem_cons_self))))
  let p2a : BCert (.neq (.var 16) .zero :: .neq (.add b (.var 16)) a :: goal :: extCtx) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) ctx2a.hns
      (bOrIntroLeft (.eq a b) (.or (ltFormW 15 a b) (ltFormW 15 b a)) rfl rfl ctx2a hEq2a)
  let ctx2b := ctx2.cons (.neq (.var 16) (.succ (.var 17))) rfl
  let hLt2b := bTrans ctx2b (bAddCongR ctx2b b (bSymm ctx2b (bEqHyp ctx2b List.mem_cons_self)))
    (bEqHyp ctx2b (List.mem_cons_of_mem _ List.mem_cons_self))
  let p2b : BCert (.neq (.var 16) (.succ (.var 17)) :: .neq (.add b (.var 16)) a :: goal :: extCtx) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) ctx2b.hns
      (bOrIntroRight (.eq a b) (.or (ltFormW 15 a b) (ltFormW 15 b a)) rfl rfl ctx2b
        (bOrIntroRight (ltFormW 15 a b) (ltFormW 15 b a) rfl rfl ctx2b
          (bIntroLt15 ctx2b (.var 17) (by decide) (by decide) hLt2b)))
  let pCase2 := bZeroOrSuccSplit ctx2 (.var 16) 17 (by decide) (by decide) (by decide) h17_2 p2a p2b
  let pBody := bLeTotalSplit ctxG a b 16 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) h16G pCase1 pCase2
  bWrapAllVars [0, 1] _ (by decide) rfl pBody

/-- **T4 (`boundedDigitFlagDichotomyForm`, matching `D4BoundedDigitTablePort.outcome` / `D4SignedPixelDifference.result`):**
    `∀ a b f, ((a = b ∧ f = 0) ∨ ((a < b ∨ b < a) ∧ f = 1)) → (f = 0 ∨ f = 1) ∧ (f = 0 → a = b) ∧ (f = 1 → a ≠ b)`. -/
def boundedDigitFlagDichotomyForm : NNFForm :=
  let a := Term.var 0; let b := Term.var 1; let f := Term.var 2
  let hyp := NNFForm.or (.and (.eq a b) (.eq f .zero))
                        (.and (.or (ltFormW 15 a b) (ltFormW 15 b a)) (.eq f (.succ .zero)))
  let concl := NNFForm.and (.or (.eq f .zero) (.eq f (.succ .zero)))
                (.and (.or (.neq f .zero) (.eq a b))
                      (.or (.neq f (.succ .zero)) (.neq a b)))
  wrapAllVars [0, 1, 2] (.or (dualNNF hyp) concl)

def bCertT4InRing : BCert (boundedDigitFlagDichotomyForm :: extCtx) :=
  let a := Term.var 0; let b := Term.var 1; let f := Term.var 2
  let hypA := NNFForm.and (.eq a b) (.eq f .zero)
  let hypB := NNFForm.and (.or (ltFormW 15 a b) (ltFormW 15 b a)) (.eq f (.succ .zero))
  let hyp := NNFForm.or hypA hypB
  let concl := NNFForm.and (.or (.eq f .zero) (.eq f (.succ .zero)))
                (.and (.or (.neq f .zero) (.eq a b))
                      (.or (.neq f (.succ .zero)) (.neq a b)))
  -- Branch A: assume `a = b` and `f = 0`, prove `concl`
  let ctxA1 := extSideCtx.cons (.neq a b) rfl
  let ctxA2 := ctxA1.cons (.neq f .zero) rfl
  let hAB_A := bEqHyp ctxA2 (List.mem_cons_of_mem _ List.mem_cons_self)
  let hF0_A := bEqHyp ctxA2 List.mem_cons_self
  let pA_c1 := bOrIntroLeft (.eq f .zero) (.eq f (.succ .zero)) rfl rfl ctxA2 hF0_A
  let pA_c2 := bOrIntroRight (.neq f .zero) (.eq a b) rfl rfl ctxA2 hAB_A
  -- For `f = 1 → a ≠ b`: assume `f = 1` → `1 = 0` contradiction!
  let ctxA3 := ctxA2.cons (.neq f (.succ .zero)) rfl
  let h1eq0 : BCert (.eq (.succ .zero) .zero :: _) :=
    bTrans ctxA3 (bSymm ctxA3 (bEqHyp ctxA3 List.mem_cons_self))
      (bEqHyp ctxA3 (List.mem_cons_of_mem _ List.mem_cons_self))
  let pA_c3 : BCert (.or (.neq f (.succ .zero)) (.neq a b) :: _) :=
    bOrIntroLeft (.neq f (.succ .zero)) (.neq a b) rfl rfl ctxA2 (bContraSuccZero ctxA3 h1eq0)
  let pA_concl : BCert (concl :: .neq f .zero :: .neq a b :: extCtx) :=
    bAndIntro rfl rfl ctxA2 pA_c1 (bAndIntro rfl rfl ctxA2 pA_c2 pA_c3)
  let pBranchA : BCert (dualNNF hypA :: concl :: extCtx) :=
    let ctxC := extSideCtx.cons concl rfl
    bPackOr2 rfl rfl ctxC
      (bWk (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | h1
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp h2 with rfl | ht
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl ctxC.hns)) pA_concl)
  -- Branch B: assume `(a < b ∨ b < a)` and `f = 1`, prove `concl`
  let ctxC := extSideCtx.cons concl rfl
  let ctxBf := ctxC.cons (.neq f (.succ .zero)) rfl
  -- Subcase B1: `a + S(v15) = b` and `f = 1`
  let ctxB1 := ctxBf.cons (.neq (.add a (.succ (.var 15))) b) rfl
  let pB1_c1 := bOrIntroRight (.eq f .zero) (.eq f (.succ .zero)) rfl rfl ctxB1
    (bEqHyp ctxB1 (List.mem_cons_of_mem _ List.mem_cons_self))
  let ctxB1_f0 := ctxB1.cons (.neq f .zero) rfl
  let pB1_c2 := bOrIntroLeft (.neq f .zero) (.eq a b) rfl rfl ctxB1
    (bContraSuccZero ctxB1_f0
      (bTrans ctxB1_f0 (bSymm ctxB1_f0 (bEqHyp ctxB1_f0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (bEqHyp ctxB1_f0 List.mem_cons_self)))
  let ctxB1_ab := ctxB1.cons (.eq a b) rfl
  let pB1_neq : BCert (.neq a b :: _) :=
    let hSelf := bTrans (ctxB1.cons (.neq a b) rfl)
      (bEqHyp (ctxB1.cons (.neq a b) rfl) (List.mem_cons_of_mem _ List.mem_cons_self))
      (bSymm (ctxB1.cons (.neq a b) rfl) (bEqHyp (ctxB1.cons (.neq a b) rfl) List.mem_cons_self))
    bNotLtSelf (ctxB1.cons (.neq a b) rfl) (by decide) hSelf
  let pB1_c3 := bOrIntroRight (.neq f (.succ .zero)) (.neq a b) rfl rfl ctxB1 pB1_neq
  let pB1_body : BCert (.neq (.add a (.succ (.var 15))) b :: .neq f (.succ .zero) :: concl :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) ctxB1.hns
      (bAndIntro rfl rfl ctxB1 pB1_c1 (bAndIntro rfl rfl ctxB1 pB1_c2 pB1_c3))
  have h15_Bf : ∀ q ∈ .neq f (.succ .zero) :: concl :: extCtx, 15 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, f]
    · rcases List.mem_cons.mp h1 with rfl | ht
      · simp [concl, freeVarsNNF, termVars, a, b, f]
      · exact extCtx_freeVars_nil q ht 15
  let pB1 := bIntroNotLt ctxBf 15 a b h15_Bf (by decide) (by decide) pB1_body
  -- Subcase B2: `b + S(v15) = a` and `f = 1`
  let ctxB2 := ctxBf.cons (.neq (.add b (.succ (.var 15))) a) rfl
  let pB2_c1 := bOrIntroRight (.eq f .zero) (.eq f (.succ .zero)) rfl rfl ctxB2
    (bEqHyp ctxB2 (List.mem_cons_of_mem _ List.mem_cons_self))
  let ctxB2_f0 := ctxB2.cons (.neq f .zero) rfl
  let pB2_c2 := bOrIntroLeft (.neq f .zero) (.eq a b) rfl rfl ctxB2
    (bContraSuccZero ctxB2_f0
      (bTrans ctxB2_f0 (bSymm ctxB2_f0 (bEqHyp ctxB2_f0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (bEqHyp ctxB2_f0 List.mem_cons_self)))
  let pB2_neq : BCert (.neq a b :: _) :=
    let hSelf := bTrans (ctxB2.cons (.neq a b) rfl)
      (bEqHyp (ctxB2.cons (.neq a b) rfl) (List.mem_cons_of_mem _ List.mem_cons_self))
      (bEqHyp (ctxB2.cons (.neq a b) rfl) List.mem_cons_self)
    bNotLtSelf (ctxB2.cons (.neq a b) rfl) (by decide) hSelf
  let pB2_c3 := bOrIntroRight (.neq f (.succ .zero)) (.neq a b) rfl rfl ctxB2 pB2_neq
  let pB2_body : BCert (.neq (.add b (.succ (.var 15))) a :: .neq f (.succ .zero) :: concl :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) ctxB2.hns
      (bAndIntro rfl rfl ctxB2 pB2_c1 (bAndIntro rfl rfl ctxB2 pB2_c2 pB2_c3))
  let pB2 := bIntroNotLt ctxBf 15 b a h15_Bf (by decide) (by decide) pB2_body
  let pBranchB : BCert (dualNNF hypB :: concl :: extCtx) :=
    bPackOr2 rfl rfl ctxC (bAndIntro rfl rfl ctxBf pB1 pB2)
  let pDual : BCert (dualNNF hyp :: concl :: extCtx) :=
    bAndIntro rfl rfl ctxC pBranchA pBranchB
  bWrapAllVars [0, 1, 2] _ (by decide) rfl (bPackOr2 rfl rfl extSideCtx pDual)

/-- **T5 (`signedOrderShiftPreserveForm`):**
    `∀ a b c, (a < b → a + c < b + c) ∧ (a + c < b + c → a < b)`. -/
def signedOrderShiftPreserveForm : NNFForm :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2
  wrapAllVars [0, 1, 2]
    (.and (.or (notLtFormW 13 a b) (ltFormW 15 (.add a c) (.add b c)))
          (.or (notLtFormW 13 (.add a c) (.add b c)) (ltFormW 15 a b)))

def bCertT5InRing : BCert (signedOrderShiftPreserveForm :: extCtx) :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2
  -- Forward: `a + S(v13) = b → (a + c) + S(v13) = b + c`
  let ctxF1 := extSideCtx.cons (ltFormW 15 (.add a c) (.add b c)) rfl
  let ctxF2 := ctxF1.cons (.neq (.add a (.succ (.var 13))) b) rfl
  let hFwd := bTrans ctxF2 (bAddAssoc ctxF2 a c (.succ (.var 13)) (by decide) (by decide))
    (bTrans ctxF2 (bAddCongR ctxF2 a (bAddComm ctxF2 c (.succ (.var 13)) (by decide)))
      (bTrans ctxF2 (bSymm ctxF2 (bAddAssoc ctxF2 a (.succ (.var 13)) c (by decide) (by decide)))
        (bAddCongL ctxF2 c (bEqHyp ctxF2 List.mem_cons_self))))
  let pFBody : BCert (.neq (.add a (.succ (.var 13))) b :: ltFormW 15 (.add a c) (.add b c) :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctxF2.hns (bIntroLt15 ctxF2 (.var 13) (by decide) (by decide) hFwd)
  have h13_F1 : ∀ q ∈ ltFormW 15 (.add a c) (.add b c) :: extCtx, 13 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [freeVarsNNF, termVars, a, b, c]
    · exact extCtx_freeVars_nil q ht 13
  let pFwd := bPackOr2 rfl rfl extSideCtx (bIntroNotLt ctxF1 13 a b h13_F1 (by decide) (by decide) pFBody)
  -- Backward: `(a + c) + S(v13) = b + c → a + S(v13) = b`
  let ctxB1 := extSideCtx.cons (ltFormW 15 a b) rfl
  let ctxB2 := ctxB1.cons (.neq (.add (.add a c) (.succ (.var 13))) (.add b c)) rfl
  let hBwd : BCert (.eq (.add c (.add a (.succ (.var 13)))) (.add c b) :: _) :=
    bTrans ctxB2 (bAddLeftComm ctxB2 c a (.succ (.var 13)) (by decide) (by decide))
      (bTrans ctxB2 (bSymm ctxB2 (bAddAssoc ctxB2 a c (.succ (.var 13)) (by decide) (by decide)))
        (bTrans ctxB2 (bEqHyp ctxB2 List.mem_cons_self) (bAddComm ctxB2 b c (by decide))))
  let hBwdC := bAddCancelL ctxB2 (by decide) (by decide) hBwd
  let pBBody : BCert (.neq (.add (.add a c) (.succ (.var 13))) (.add b c) :: ltFormW 15 a b :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctxB2.hns (bIntroLt15 ctxB2 (.var 13) (by decide) (by decide) hBwdC)
  have h13_B1 : ∀ q ∈ ltFormW 15 a b :: extCtx, 13 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [freeVarsNNF, termVars, a, b]
    · exact extCtx_freeVars_nil q ht 13
  let pBwd := bPackOr2 rfl rfl extSideCtx
    (bIntroNotLt ctxB1 13 (.add a c) (.add b c) h13_B1 (by decide) (by decide) pBBody)
  bWrapAllVars [0, 1, 2] _ (by decide) rfl (bAndIntro rfl rfl extSideCtx pFwd pBwd)

/-! ## Part 4: Group 2 — Scan-Accumulator Step Monotonicity & Count-Bound Wiring (`T6`–`T9`) -/

/-- **T6 (`accumStepMonoForm`):**
    `∀ acc f acc', (f = 0 ∨ f = 1) → acc' = acc + f → (acc ≤ acc' ∧ acc' ≤ S(acc))`. -/
def accumStepMonoForm : NNFForm :=
  let acc := Term.var 0; let f := Term.var 1; let acc' := Term.var 2
  wrapAllVars [0, 1, 2]
    (.or (.and (.neq f .zero) (.neq f (.succ .zero)))
         (.or (.neq acc' (.add acc f))
              (.and (leFormW 15 acc acc') (leFormW 15 acc' (.succ acc)))))

def bCertT6InRing : BCert (accumStepMonoForm :: extCtx) :=
  let acc := Term.var 0; let f := Term.var 1; let acc' := Term.var 2
  let concl := NNFForm.and (leFormW 15 acc acc') (leFormW 15 acc' (.succ acc))
  let inner := NNFForm.or (.neq acc' (.add acc f)) concl
  let ctxI := extSideCtx.cons inner rfl
  -- Case 1: `f = 0`
  let ctx1 := (extSideCtx.cons (.neq f .zero) rfl).cons (.neq acc' (.add acc f)) rfl
  let hAcc1 : BCert (.eq acc acc' :: _) :=
    bTrans ctx1 (bSymm ctx1 (bAddZeroR ctx1 acc))
      (bTrans ctx1 (bAddCongR ctx1 acc (bSymm ctx1 (bEqHyp ctx1 (List.mem_cons_of_mem _ List.mem_cons_self))))
        (bSymm ctx1 (bEqHyp ctx1 List.mem_cons_self)))
  let p1a := bIntroLe15 ctx1 .zero (by decide) (by decide) (bTrans ctx1 (bAddZeroR ctx1 acc) hAcc1)
  let p1b := bIntroLe15 ctx1 (.succ .zero) (by decide) (by decide)
    (bTrans ctx1 (bAddSuccR ctx1 acc' .zero)
      (bSuccCong ctx1 (bTrans ctx1 (bAddZeroR ctx1 acc') (bSymm ctx1 hAcc1))))
  let pCase1 : BCert (.neq f .zero :: inner :: extCtx) :=
    let pOr := bPackOr2 rfl rfl (extSideCtx.cons (.neq f .zero) rfl)
      (bSwap2 rfl rfl (extSideCtx.cons (.neq f .zero) rfl) (bAndIntro rfl rfl ctx1 p1a p1b))
    bSwap2 rfl rfl extSideCtx pOr
  -- Case 2: `f = 1`
  let ctx2 := (extSideCtx.cons (.neq f (.succ .zero)) rfl).cons (.neq acc' (.add acc f)) rfl
  let hAcc2 : BCert (.eq acc' (.succ acc) :: _) :=
    bTrans ctx2 (bEqHyp ctx2 List.mem_cons_self)
      (bTrans ctx2 (bAddCongR ctx2 acc (bEqHyp ctx2 (List.mem_cons_of_mem _ List.mem_cons_self)))
        (bTrans ctx2 (bAddSuccR ctx2 acc .zero) (bSuccCong ctx2 (bAddZeroR ctx2 acc))))
  let p2a := bIntroLe15 ctx2 (.succ .zero) (by decide) (by decide)
    (bTrans ctx2 (bAddSuccR ctx2 acc .zero)
      (bTrans ctx2 (bSuccCong ctx2 (bAddZeroR ctx2 acc)) (bSymm ctx2 hAcc2)))
  let p2b := bIntroLe15 ctx2 .zero (by decide) (by decide) (bTrans ctx2 (bAddZeroR ctx2 acc') hAcc2)
  let pCase2 : BCert (.neq f (.succ .zero) :: inner :: extCtx) :=
    let pOr := bPackOr2 rfl rfl (extSideCtx.cons (.neq f (.succ .zero)) rfl)
      (bSwap2 rfl rfl (extSideCtx.cons (.neq f (.succ .zero)) rfl) (bAndIntro rfl rfl ctx2 p2a p2b))
    bSwap2 rfl rfl extSideCtx pOr
  bWrapAllVars [0, 1, 2] _ (by decide) rfl
    (bPackOr2 rfl rfl extSideCtx (bAndIntro rfl rfl ctxI pCase1 pCase2))

/-- **T7 (`accumBudgetStepForm`):**
    `∀ acc cap f acc', acc ≤ cap → (f = 0 ∨ f = 1) → acc' = acc + f → ((f = 0 → acc' ≤ cap) ∧ acc' ≤ S(cap))`. -/
def accumBudgetStepForm : NNFForm :=
  let acc := Term.var 0; let cap := Term.var 1; let f := Term.var 2; let acc' := Term.var 3
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 13 acc cap)
         (.or (.and (.neq f .zero) (.neq f (.succ .zero)))
              (.or (.neq acc' (.add acc f))
                   (.and (.or (.neq f .zero) (leFormW 15 acc' cap))
                         (leFormW 15 acc' (.succ cap))))))

def bCertT7InRing : BCert (accumBudgetStepForm :: extCtx) :=
  let acc := Term.var 0; let cap := Term.var 1; let f := Term.var 2; let acc' := Term.var 3
  let concl := NNFForm.and (.or (.neq f .zero) (leFormW 15 acc' cap)) (leFormW 15 acc' (.succ cap))
  let inner2 := NNFForm.or (.neq acc' (.add acc f)) concl
  let inner1 := NNFForm.or (.and (.neq f .zero) (.neq f (.succ .zero))) inner2
  let ctxI1 := extSideCtx.cons inner1 rfl
  let ctxHyp := ctxI1.cons (.neq (.add acc (.var 13)) cap) rfl
  -- Case 1 (`f = 0`): `acc' = acc`, so `acc' + v13 = cap` and `acc' + S(v13) = S(cap)`
  let ctx1a := ctxHyp.cons (.neq f .zero) rfl
  let ctx1 := ctx1a.cons (.neq acc' (.add acc f)) rfl
  let hAccEq1 : BCert (.eq acc' acc :: _) :=
    bTrans ctx1 (bEqHyp ctx1 List.mem_cons_self)
      (bTrans ctx1 (bAddCongR ctx1 acc (bEqHyp ctx1 (List.mem_cons_of_mem _ List.mem_cons_self)))
        (bAddZeroR ctx1 acc))
  let hLe1 : BCert (.eq (.add acc' (.var 13)) cap :: _) :=
    bTrans ctx1 (bAddCongL ctx1 (.var 13) hAccEq1)
      (bEqHyp ctx1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let p1_c1 := bOrIntroRight (.neq f .zero) (leFormW 15 acc' cap) rfl rfl ctx1
    (bIntroLe15 ctx1 (.var 13) (by decide) (by decide) hLe1)
  let p1_c2 := bIntroLe15 ctx1 (.succ (.var 13)) (by decide) (by decide)
    (bTrans ctx1 (bAddSuccR ctx1 acc' (.var 13)) (bSuccCong ctx1 hLe1))
  let pC1 : BCert (.neq f .zero :: inner2 :: .neq (.add acc (.var 13)) cap :: inner1 :: extCtx) :=
    bSwap2 rfl rfl ctxHyp
      (bPackOr2 rfl rfl ctx1a (bSwap2 rfl rfl ctx1a (bAndIntro rfl rfl ctx1 p1_c1 p1_c2)))
  -- Case 2 (`f = 1`): `f = 0` contradicts `f = 1`, and `acc' + v13 = S(acc) + v13 = S(cap)`
  let ctx2a := ctxHyp.cons (.neq f (.succ .zero)) rfl
  let ctx2 := ctx2a.cons (.neq acc' (.add acc f)) rfl
  let ctx2_f0 := ctx2.cons (.neq f .zero) rfl
  let p2_c1 := bOrIntroLeft (.neq f .zero) (leFormW 15 acc' cap) rfl rfl ctx2
    (bContraSuccZero ctx2_f0
      (bTrans ctx2_f0 (bSymm ctx2_f0 (bEqHyp ctx2_f0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (bEqHyp ctx2_f0 List.mem_cons_self)))
  let hAccS2 : BCert (.eq acc' (.succ acc) :: _) :=
    bTrans ctx2 (bEqHyp ctx2 List.mem_cons_self)
      (bTrans ctx2 (bAddCongR ctx2 acc (bEqHyp ctx2 (List.mem_cons_of_mem _ List.mem_cons_self)))
        (bTrans ctx2 (bAddSuccR ctx2 acc .zero) (bSuccCong ctx2 (bAddZeroR ctx2 acc))))
  let hLeS2 : BCert (.eq (.add acc' (.var 13)) (.succ cap) :: _) :=
    bTrans ctx2 (bAddCongL ctx2 (.var 13) hAccS2)
      (bTrans ctx2 (bAddSuccL ctx2 acc (.var 13) (by decide))
        (bSuccCong ctx2 (bEqHyp ctx2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  let p2_c2 := bIntroLe15 ctx2 (.var 13) (by decide) (by decide) hLeS2
  let pC2 : BCert (.neq f (.succ .zero) :: inner2 :: .neq (.add acc (.var 13)) cap :: inner1 :: extCtx) :=
    bSwap2 rfl rfl ctxHyp
      (bPackOr2 rfl rfl ctx2a (bSwap2 rfl rfl ctx2a (bAndIntro rfl rfl ctx2 p2_c1 p2_c2)))
  let pBody : BCert (.neq (.add acc (.var 13)) cap :: inner1 :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctxHyp.hns
      (bPackOr2 rfl rfl ctxHyp (bAndIntro rfl rfl (ctxHyp.cons inner2 rfl) pC1 pC2))
  have h13_I1 : ∀ q ∈ inner1 :: extCtx, 13 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [inner1, inner2, concl, freeVarsNNF, termVars, acc, cap, f, acc']
    · exact extCtx_freeVars_nil q ht 13
  bWrapAllVars [0, 1, 2, 3] _ (by decide) rfl
    (bPackOr2 rfl rfl extSideCtx (bIntroNotLe ctxI1 13 acc cap h13_I1 (by decide) (by decide) pBody))

/-- **T8 (`accumZeroAndBlockSumForm`):**
    `∀ a b c d, (a + b = 0 → a = 0 ∧ b = 0) ∧ (a ≤ b → c ≤ d → a + c ≤ b + d)`. -/
def accumZeroAndBlockSumForm : NNFForm :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3
  wrapAllVars [0, 1, 2, 3]
    (.and (.or (.neq (.add a b) .zero) (.and (.eq a .zero) (.eq b .zero)))
          (.or (notLeFormW 11 a b) (.or (notLeFormW 12 c d) (leFormW 15 (.add a c) (.add b d)))))

def bCertT8InRing : BCert (accumZeroAndBlockSumForm :: extCtx) :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3
  -- Part A: `a + b = 0 → a = 0 ∧ b = 0`
  let ctxA := extSideCtx.cons (.neq (.add a b) .zero) rfl
  let ctxAz := ctxA.cons (.neq a .zero) rfl
  let hBz : BCert (.eq b .zero :: _) :=
    bTrans ctxAz (bSymm ctxAz (bAddZeroL ctxAz b))
      (bTrans ctxAz (bAddCongL ctxAz b (bSymm ctxAz (bEqHyp ctxAz List.mem_cons_self)))
        (bEqHyp ctxAz (List.mem_cons_of_mem _ List.mem_cons_self)))
  let pAz : BCert (.neq a .zero :: .and (.eq a .zero) (.eq b .zero) :: .neq (.add a b) .zero :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | h1
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp h1 with rfl | ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl ctxA.hns))
      (bAndIntro rfl rfl ctxAz (bEqHyp ctxAz List.mem_cons_self) hBz)
  let ctxAs := (ctxA.cons (.and (.eq a .zero) (.eq b .zero)) rfl).cons (.neq a (.succ (.var 16))) rfl
  let hS0 : BCert (.eq (.succ (.add (.var 16) b)) .zero :: _) :=
    bTrans ctxAs (bSymm ctxAs (bAddSuccL ctxAs (.var 16) b (by decide)))
      (bTrans ctxAs (bAddCongL ctxAs b (bSymm ctxAs (bEqHyp ctxAs List.mem_cons_self)))
        (bEqHyp ctxAs (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  let pAs := bContraSuccZero ctxAs hS0
  have h16_A : ∀ q ∈ .and (.eq a .zero) (.eq b .zero) :: .neq (.add a b) .zero :: extCtx, 16 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, a, b]
    · rcases List.mem_cons.mp h1 with rfl | ht
      · simp [freeVarsNNF, termVars, a, b]
      · exact extCtx_freeVars_nil q ht 16
  let pPartA := bPackOr2 rfl rfl extSideCtx
    (bSwap2 rfl rfl extSideCtx
      (bZeroOrSuccSplit (ctxA.cons (.and (.eq a .zero) (.eq b .zero)) rfl) a 16
        (by decide) (by decide) (by decide) h16_A pAz pAs))
  -- Part B: `a + v11 = b → c + v12 = d → (a + c) + (v11 + v12) = b + d`
  let conclB := leFormW 15 (.add a c) (.add b d)
  let innerB := NNFForm.or (notLeFormW 12 c d) conclB
  let ctxB0 := extSideCtx.cons innerB rfl
  let ctxB1 := ctxB0.cons (.neq (.add a (.var 11)) b) rfl
  let ctxB1c := ctxB1.cons conclB rfl
  let ctxB2 := ctxB1c.cons (.neq (.add c (.var 12)) d) rfl
  let hSum := bTrans ctxB2 (bAddFourMid ctxB2 a c (.var 11) (.var 12) (by decide) (by decide) (by decide))
    (bAddCong ctxB2
      (bEqHyp ctxB2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (bEqHyp ctxB2 List.mem_cons_self))
  let pB2 : BCert (.neq (.add c (.var 12)) d :: conclB :: .neq (.add a (.var 11)) b :: innerB :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctxB2.hns (bIntroLe15 ctxB2 (.add (.var 11) (.var 12)) (by decide) (by decide) hSum)
  have h12_B1c : ∀ q ∈ conclB :: .neq (.add a (.var 11)) b :: innerB :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | h1
    · simp [conclB, freeVarsNNF, termVars, a, b, c, d]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, a, b]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [innerB, conclB, freeVarsNNF, termVars, a, b, c, d]
        · exact extCtx_freeVars_nil q ht 12
  let pB1 : BCert (.neq (.add a (.var 11)) b :: innerB :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctxB1.hns
      (bPackOr2 rfl rfl ctxB1 (bIntroNotLe ctxB1c 12 c d h12_B1c (by decide) (by decide) pB2))
  have h11_B0 : ∀ q ∈ innerB :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [innerB, conclB, freeVarsNNF, termVars, a, b, c, d]
    · exact extCtx_freeVars_nil q ht 11
  let pPartB := bPackOr2 rfl rfl extSideCtx (bIntroNotLe ctxB0 11 a b h11_B0 (by decide) (by decide) pB1)
  bWrapAllVars [0, 1, 2, 3] _ (by decide) rfl (bAndIntro rfl rfl extSideCtx pPartA pPartB)

/-- **T9 (`discrepancyMonoForm`):**
    `∀ K c b D, c ≤ b → K * b < D * D → K * c < D * D` (direct wiring for `K = 2^(n+1)`). -/
def discrepancyMonoForm : NNFForm :=
  let k := Term.var 0; let c := Term.var 1; let b := Term.var 2; let d := Term.var 3
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 11 c b)
         (.or (notLtFormW 12 (.mul k b) (.mul d d))
              (ltFormW 15 (.mul k c) (.mul d d))))

def bCertT9InRing : BCert (discrepancyMonoForm :: extCtx) :=
  let k := Term.var 0; let c := Term.var 1; let b := Term.var 2; let d := Term.var 3
  let concl := ltFormW 15 (.mul k c) (.mul d d)
  let inner := NNFForm.or (notLtFormW 12 (.mul k b) (.mul d d)) concl
  let ctx0 := extSideCtx.cons inner rfl
  let ctx1 := ctx0.cons (.neq (.add c (.var 11)) b) rfl
  let ctx1c := ctx1.cons concl rfl
  let ctx2 := ctx1c.cons (.neq (.add (.mul k b) (.succ (.var 12))) (.mul d d)) rfl
  let hEq : BCert (.eq (.add (.mul k c) (.succ (.add (.mul k (.var 11)) (.var 12)))) (.mul d d) :: _) :=
    bTrans ctx2 (bAddCongR ctx2 (.mul k c) (bSymm ctx2 (bAddSuccR ctx2 (.mul k (.var 11)) (.var 12))))
      (bTrans ctx2 (bSymm ctx2 (bAddAssoc ctx2 (.mul k c) (.mul k (.var 11)) (.succ (.var 12)) (by decide) (by decide)))
        (bTrans ctx2 (bAddCongL ctx2 (.succ (.var 12))
          (bTrans ctx2 (bSymm ctx2 (bMulLDist ctx2 k c (.var 11) (by decide) (by decide)))
            (bMulCongR ctx2 k (bEqHyp ctx2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
          (bEqHyp ctx2 List.mem_cons_self)))
  let p2 : BCert (.neq (.add (.mul k b) (.succ (.var 12))) (.mul d d) :: concl :: .neq (.add c (.var 11)) b :: inner :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctx2.hns (bIntroLt15 ctx2 (.add (.mul k (.var 11)) (.var 12)) (by decide) (by decide) hEq)
  have h12_1c : ∀ q ∈ concl :: .neq (.add c (.var 11)) b :: inner :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | h1
    · simp [concl, freeVarsNNF, termVars, k, c, d]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, c, b]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [inner, concl, freeVarsNNF, termVars, k, c, b, d]
        · exact extCtx_freeVars_nil q ht 12
  let p1 : BCert (.neq (.add c (.var 11)) b :: inner :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctx1.hns
      (bPackOr2 rfl rfl ctx1 (bIntroNotLt ctx1c 12 (.mul k b) (.mul d d) h12_1c (by decide) (by decide) p2))
  have h11_0 : ∀ q ∈ inner :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [inner, concl, freeVarsNNF, termVars, k, c, b, d]
    · exact extCtx_freeVars_nil q ht 11
  bWrapAllVars [0, 1, 2, 3] _ (by decide) rfl
    (bPackOr2 rfl rfl extSideCtx (bIntroNotLe ctx0 11 c b h11_0 (by decide) (by decide) p1))

/-! ## Part 5: Group 3 — `from_layer` Scaling Cancellation & 2D/Displaced Raster-Index Bounds (`T10`–`T13`) -/

/-- **T10 (`mulPosLtCancelForm`):** `∀ a b c, a * c < b * c → a < b`. -/
def mulPosLtCancelForm : NNFForm :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2
  wrapAllVars [0, 1, 2] (.or (notLtFormW 13 (.mul a c) (.mul b c)) (ltFormW 15 a b))

def bCertT10InRing : BCert (mulPosLtCancelForm :: extCtx) :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2
  let concl := ltFormW 15 a b
  let ctx0 := extSideCtx.cons concl rfl
  let ctx1 := ctx0.cons (.neq (.add (.mul a c) (.succ (.var 13))) (.mul b c)) rfl
  have h16_1 : ∀ q ∈ .neq (.add (.mul a c) (.succ (.var 13))) (.mul b c) :: concl :: extCtx, 16 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, a, b, c]
    · rcases List.mem_cons.mp h1 with rfl | ht
      · simp [concl, freeVarsNNF, termVars, a, b]
      · exact extCtx_freeVars_nil q ht 16
  have h17_1 : ∀ q ∈ .neq (.add (.mul a c) (.succ (.var 13))) (.mul b c) :: concl :: extCtx, 17 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, a, b, c]
    · rcases List.mem_cons.mp h1 with rfl | ht
      · simp [concl, freeVarsNNF, termVars, a, b]
      · exact extCtx_freeVars_nil q ht 17
  let pLt := bMulLtCancelCore ctx1 a b c (.var 13) (by decide) (by decide) (by decide) (by decide)
    h16_1 h17_1 (bEqHyp ctx1 List.mem_cons_self)
  let pBody : BCert (.neq (.add (.mul a c) (.succ (.var 13))) (.mul b c) :: concl :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctx1.hns pLt
  have h13_0 : ∀ q ∈ concl :: extCtx, 13 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [concl, freeVarsNNF, termVars, a, b]
    · exact extCtx_freeVars_nil q ht 13
  bWrapAllVars [0, 1, 2] _ (by decide) rfl
    (bPackOr2 rfl rfl extSideCtx (bIntroNotLt ctx0 13 (.mul a c) (.mul b c) h13_0 (by decide) (by decide) pBody))

/-- **T11 (`fromLayerScalingCancelForm`, exact `E11D4SourceChangeRows.from_layer` scaling cancellation):**
    `∀ K D q e badRows M, e ≤ badRows → M = D * S(q) → (K * (S(q) * S(q))) * badRows < M * M → K * e < D * D`. -/
def fromLayerScalingCancelForm : NNFForm :=
  let k := Term.var 0; let d := Term.var 1; let q := Term.var 2
  let e := Term.var 3; let bad := Term.var 4; let m := Term.var 5
  let sq := Term.succ q
  let q2 := Term.mul sq sq
  wrapAllVars [0, 1, 2, 3, 4, 5]
    (.or (notLeFormW 11 e bad)
         (.or (.neq m (.mul d sq))
              (.or (notLtFormW 12 (.mul (.mul k q2) bad) (.mul m m))
                   (ltFormW 15 (.mul k e) (.mul d d)))))

def bCertT11InRing : BCert (fromLayerScalingCancelForm :: extCtx) :=
  let k := Term.var 0; let d := Term.var 1; let q := Term.var 2
  let e := Term.var 3; let bad := Term.var 4; let m := Term.var 5
  let sq := Term.succ q
  let q2 := Term.mul sq sq
  let kq2 := Term.mul k q2
  let concl := ltFormW 15 (.mul k e) (.mul d d)
  let inner2 := NNFForm.or (notLtFormW 12 (.mul kq2 bad) (.mul m m)) concl
  let inner1 := NNFForm.or (.neq m (.mul d sq)) inner2
  let ctx0 := extSideCtx.cons inner1 rfl
  let ctx1 := ctx0.cons (.neq (.add e (.var 11)) bad) rfl
  let ctx1i2 := ctx1.cons inner2 rfl
  let ctx2 := ctx1i2.cons (.neq m (.mul d sq)) rfl
  let ctx2c := ctx2.cons concl rfl
  let ctx3 := ctx2c.cons (.neq (.add (.mul kq2 bad) (.succ (.var 12))) (.mul m m)) rfl
  let hLe := bEqHyp ctx3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hM  := bEqHyp ctx3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hLt := bEqHyp ctx3 List.mem_cons_self
  -- Step 1: `(K * e) * Q = (K * Q) * e`
  let hKEQ : BCert (.eq (.mul (.mul k e) q2) (.mul kq2 e) :: _) :=
    bTrans ctx3 (bMulAssoc ctx3 k e q2 (by decide) (by decide))
      (bTrans ctx3 (bMulCongR ctx3 k (bMulComm ctx3 e q2 (by decide)))
        (bSymm ctx3 (bMulAssoc ctx3 k q2 e (by decide) (by decide))))
  -- Step 2: `M * M = (D * D) * Q`
  let hMM : BCert (.eq (.mul m m) (.mul (.mul d d) q2) :: _) :=
    bTrans ctx3 (bMulCong ctx3 hM hM)
      (bTrans ctx3 (bMulAssoc ctx3 d sq (.mul d sq) (by decide) (by decide))
        (bTrans ctx3 (bMulCongR ctx3 d (bMulLeftComm ctx3 sq d sq (by decide) (by decide)))
          (bSymm ctx3 (bMulAssoc ctx3 d d q2 (by decide) (by decide)))))
  -- Step 3: `(K * e) * Q + S((K * Q) * v11 + v12) = (D * D) * Q`
  let wBig := Term.add (.mul kq2 (.var 11)) (.var 12)
  let hProdLt : BCert (.eq (.add (.mul (.mul k e) q2) (.succ wBig)) (.mul (.mul d d) q2) :: _) :=
    bTrans ctx3 (bAddCong ctx3 hKEQ (bSymm ctx3 (bAddSuccR ctx3 (.mul kq2 (.var 11)) (.var 12))))
      (bTrans ctx3 (bSymm ctx3 (bAddAssoc ctx3 (.mul kq2 e) (.mul kq2 (.var 11)) (.succ (.var 12)) (by decide) (by decide)))
        (bTrans ctx3 (bAddCongL ctx3 (.succ (.var 12))
          (bTrans ctx3 (bSymm ctx3 (bMulLDist ctx3 kq2 e (.var 11) (by decide) (by decide)))
            (bMulCongR ctx3 kq2 hLe)))
          (bTrans ctx3 hLt hMM)))
  have h16_3 : ∀ f ∈ .neq (.add (.mul kq2 bad) (.succ (.var 12))) (.mul m m) ::
      concl :: .neq m (.mul d sq) :: inner2 :: .neq (.add e (.var 11)) bad :: inner1 :: extCtx,
      16 ∉ freeVarsNNF f := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | h1
    · simp [freeVarsNNF, termVars, kq2, k, q2, sq, q, bad, m]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [concl, freeVarsNNF, termVars, k, e, d]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [freeVarsNNF, termVars, m, d, sq, q]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [inner2, concl, freeVarsNNF, termVars, kq2, k, q2, sq, q, bad, m, e, d]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [freeVarsNNF, termVars, e, bad]
            · rcases List.mem_cons.mp h5 with rfl | ht
              · simp [inner1, inner2, concl, freeVarsNNF, termVars, kq2, k, q2, sq, q, bad, m, e, d]
              · exact extCtx_freeVars_nil f ht 16
  have h17_3 : ∀ f ∈ .neq (.add (.mul kq2 bad) (.succ (.var 12))) (.mul m m) ::
      concl :: .neq m (.mul d sq) :: inner2 :: .neq (.add e (.var 11)) bad :: inner1 :: extCtx,
      17 ∉ freeVarsNNF f := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | h1
    · simp [freeVarsNNF, termVars, kq2, k, q2, sq, q, bad, m]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [concl, freeVarsNNF, termVars, k, e, d]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [freeVarsNNF, termVars, m, d, sq, q]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [inner2, concl, freeVarsNNF, termVars, kq2, k, q2, sq, q, bad, m, e, d]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [freeVarsNNF, termVars, e, bad]
            · rcases List.mem_cons.mp h5 with rfl | ht
              · simp [inner1, inner2, concl, freeVarsNNF, termVars, kq2, k, q2, sq, q, bad, m, e, d]
              · exact extCtx_freeVars_nil f ht 17
  let pCancel := bMulLtCancelCore ctx3 (.mul k e) (.mul d d) q2 wBig
    (by decide) (by decide) (by decide) (by decide) h16_3 h17_3 hProdLt
  let p3 : BCert (.neq (.add (.mul kq2 bad) (.succ (.var 12))) (.mul m m) :: concl ::
      .neq m (.mul d sq) :: inner2 :: .neq (.add e (.var 11)) bad :: inner1 :: extCtx) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctx3.hns pCancel
  have h12_2c : ∀ f ∈ concl :: .neq m (.mul d sq) :: inner2 :: .neq (.add e (.var 11)) bad :: inner1 :: extCtx,
      12 ∉ freeVarsNNF f := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | h1
    · simp [concl, freeVarsNNF, termVars, k, e, d]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, m, d, sq, q]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [inner2, concl, freeVarsNNF, termVars, kq2, k, q2, sq, q, bad, m, e, d]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, e, bad]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [inner1, inner2, concl, freeVarsNNF, termVars, kq2, k, q2, sq, q, bad, m, e, d]
            · exact extCtx_freeVars_nil f ht 12
  let p2 : BCert (.neq m (.mul d sq) :: inner2 :: .neq (.add e (.var 11)) bad :: inner1 :: extCtx) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctx2.hns
      (bPackOr2 rfl rfl ctx2 (bIntroNotLt ctx2c 12 (.mul kq2 bad) (.mul m m) h12_2c (by decide) (by decide) p3))
  let p1 : BCert (.neq (.add e (.var 11)) bad :: inner1 :: extCtx) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctx1.hns (bPackOr2 rfl rfl ctx1 p2)
  have h11_0 : ∀ f ∈ inner1 :: extCtx, 11 ∉ freeVarsNNF f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | ht
    · simp [inner1, inner2, concl, freeVarsNNF, termVars, kq2, k, q2, sq, q, bad, m, e, d]
    · exact extCtx_freeVars_nil f ht 11
  bWrapAllVars [0, 1, 2, 3, 4, 5] _ (by decide) rfl
    (bPackOr2 rfl rfl extSideCtx (bIntroNotLe ctx0 11 e bad h11_0 (by decide) (by decide) p1))

/-- Reusable 2D row-major raster range bound:
    from `x < W` and `y < H`, derive `x + W * y < W * H` (`maxVarTerm x, y, W, H < 11`). -/
def bRaster2DBound {side : List NNFForm} (ctx : SideCtx side) (x y w h : Term)
    (hx : maxVarTerm x < 11) (hy : maxVarTerm y < 11)
    (hw : maxVarTerm w < 11) (hh : maxVarTerm h < 11)
    (h11 : ∀ q ∈ side, 11 ∉ freeVarsNNF q) (h12 : ∀ q ∈ side, 12 ∉ freeVarsNNF q) :
    BCert (.or (notLtFormW 11 x w) (.or (notLtFormW 12 y h) (ltFormW 15 (.add x (.mul w y)) (.mul w h))) :: side) :=
  let concl := ltFormW 15 (.add x (.mul w y)) (.mul w h)
  let inner := NNFForm.or (notLtFormW 12 y h) concl
  let ctx0 := ctx.cons inner rfl
  let ctx1 := ctx0.cons (.neq (.add x (.succ (.var 11))) w) rfl
  let ctx1c := ctx1.cons concl rfl
  let ctx2 := ctx1c.cons (.neq (.add y (.succ (.var 12))) h) rfl
  let hX := bEqHyp ctx2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hY := bEqHyp ctx2 List.mem_cons_self
  have hwy20 : maxVarTerm (.mul w y) < 20 := by simp [maxVarTerm]; omega
  have hww20 : maxVarTerm (.mul w (.var 12)) < 20 := by simp [maxVarTerm]; omega
  have hxw20 : maxVarTerm (.add x (.mul w y)) < 20 := by simp [maxVarTerm]; omega
  -- `(x + W*y) + S(v11 + W*v12) = ((x + S(v11)) + W*y) + W*v12 = (W*y + W) + W*v12 = W*(S(y) + v12) = W*(y + S(v12)) = W*H`
  let hEq : BCert (.eq (.add (.add x (.mul w y)) (.succ (.add (.var 11) (.mul w (.var 12))))) (.mul w h) :: _) :=
    bTrans ctx2 (bAddCongR ctx2 (.add x (.mul w y)) (bSymm ctx2 (bAddSuccL ctx2 (.var 11) (.mul w (.var 12)) (by decide))))
      (bTrans ctx2 (bSymm ctx2 (bAddAssoc ctx2 (.add x (.mul w y)) (.succ (.var 11)) (.mul w (.var 12)) hxw20 (by decide)))
        (bTrans ctx2 (bAddCongL ctx2 (.mul w (.var 12))
          (bTrans ctx2 (bAddAssoc ctx2 x (.mul w y) (.succ (.var 11)) (by omega) hwy20)
            (bTrans ctx2 (bAddCongR ctx2 x (bAddComm ctx2 (.mul w y) (.succ (.var 11)) hwy20))
              (bTrans ctx2 (bSymm ctx2 (bAddAssoc ctx2 x (.succ (.var 11)) (.mul w y) (by omega) (by decide)))
                (bTrans ctx2 (bAddCongL ctx2 (.mul w y) hX)
                  (bTrans ctx2 (bAddComm ctx2 w (.mul w y) (by omega))
                    (bSymm ctx2 (bMulSuccR ctx2 w y))))))))
          (bTrans ctx2 (bSymm ctx2 (bMulLDist ctx2 w (.succ y) (.var 12) (by omega) (by simp [maxVarTerm]; omega)))
            (bMulCongR ctx2 w
              (bTrans ctx2 (bAddSuccL ctx2 y (.var 12) (by omega))
                (bTrans ctx2 (bSymm ctx2 (bAddSuccR ctx2 y (.var 12))) hY))))))
  let p2 : BCert (.neq (.add y (.succ (.var 12))) h :: concl :: .neq (.add x (.succ (.var 11))) w :: inner :: side) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctx2.hns
      (bIntroLt15 ctx2 (.add (.var 11) (.mul w (.var 12))) (by simp [maxVarTerm]; omega) (by simp [maxVarTerm]; omega) hEq)
  have h12_1c : ∀ q ∈ concl :: .neq (.add x (.succ (.var 11))) w :: inner :: side, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp only [concl, freeVarsNNF, List.mem_filter, List.mem_append, termVars,
        List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨((h' | h' | h') | h') | (h' | h'), _⟩
      · have := termVars_le_maxVarTerm h'; omega
      · have := termVars_le_maxVarTerm h'; omega
      · have := termVars_le_maxVarTerm h'; omega
      · omega
      · have := termVars_le_maxVarTerm h'; omega
      · have := termVars_le_maxVarTerm h'; omega
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp only [freeVarsNNF, List.mem_append, termVars, List.mem_cons, List.not_mem_nil, or_false]
        rintro ((h' | h') | h')
        · have := termVars_le_maxVarTerm h'; omega
        · omega
        · have := termVars_le_maxVarTerm h'; omega
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp only [inner, concl, freeVarsNNF, List.mem_filter, List.mem_append, termVars,
            List.mem_cons, List.not_mem_nil, or_false]
          rintro (⟨_, hne⟩ | ⟨((h' | h' | h') | h') | (h' | h'), _⟩)
          · simp at hne
          · have := termVars_le_maxVarTerm h'; omega
          · have := termVars_le_maxVarTerm h'; omega
          · have := termVars_le_maxVarTerm h'; omega
          · omega
          · have := termVars_le_maxVarTerm h'; omega
          · have := termVars_le_maxVarTerm h'; omega
        · exact h12 q ht
  let p1 : BCert (.neq (.add x (.succ (.var 11))) w :: inner :: side) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctx1.hns
      (bPackOr2 rfl rfl ctx1 (bIntroNotLt ctx1c 12 y h h12_1c (by omega) (by omega) p2))
  have h11_0 : ∀ q ∈ inner :: side, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp only [inner, concl, freeVarsNNF, List.mem_filter, List.mem_append, termVars,
        List.mem_cons, List.not_mem_nil, or_false]
      rintro (⟨(h' | h') | h', _⟩ | ⟨((h' | h' | h') | h') | (h' | h'), _⟩)
      · have := termVars_le_maxVarTerm h'; omega
      · omega
      · have := termVars_le_maxVarTerm h'; omega
      · have := termVars_le_maxVarTerm h'; omega
      · have := termVars_le_maxVarTerm h'; omega
      · have := termVars_le_maxVarTerm h'; omega
      · omega
      · have := termVars_le_maxVarTerm h'; omega
      · have := termVars_le_maxVarTerm h'; omega
    · exact h11 q ht
  bPackOr2 rfl rfl ctx (bIntroNotLt ctx0 11 x w h11_0 hx hw p1)

/-- **T12 (`rasterIdx2DBoundAndMonoForm`, 2D row-major range bound + strict lex monotonicity):**
    `∀ x1 x2 y1 y2 W, (x1 < W → y1 < y2 → x1 + W * y1 < W * y2) ∧ (x1 < x2 → x1 + W * y1 < x2 + W * y1) ∧ (x1 < W → y1 < y2 → x1 + W * y1 < x2 + W * y2)`. -/
def rasterIdx2DBoundAndMonoForm : NNFForm :=
  let x1 := Term.var 0; let x2 := Term.var 1; let y1 := Term.var 2; let y2 := Term.var 3; let w := Term.var 4
  wrapAllVars [0, 1, 2, 3, 4]
    (.and (.or (notLtFormW 11 x1 w) (.or (notLtFormW 12 y1 y2) (ltFormW 15 (.add x1 (.mul w y1)) (.mul w y2))))
          (.and (.or (notLtFormW 11 x1 x2) (ltFormW 15 (.add x1 (.mul w y1)) (.add x2 (.mul w y1))))
                (.or (notLtFormW 11 x1 w) (.or (notLtFormW 12 y1 y2) (ltFormW 15 (.add x1 (.mul w y1)) (.add x2 (.mul w y2)))))))

def bCertT12InRing : BCert (rasterIdx2DBoundAndMonoForm :: extCtx) :=
  let x1 := Term.var 0; let x2 := Term.var 1; let y1 := Term.var 2; let y2 := Term.var 3; let w := Term.var 4
  -- Part 1: `x1 < W → y1 < y2 → x1 + W * y1 < W * y2`
  let p1 := bRaster2DBound extSideCtx x1 y1 w y2 (by decide) (by decide) (by decide) (by decide)
    (fun q hq => extCtx_freeVars_nil q hq 11) (fun q hq => extCtx_freeVars_nil q hq 12)
  -- Part 2: `x1 < x2 → x1 + W * y1 < x2 + W * y1`
  let concl2 := ltFormW 15 (.add x1 (.mul w y1)) (.add x2 (.mul w y1))
  let ctx2a := extSideCtx.cons concl2 rfl
  let ctx2b := ctx2a.cons (.neq (.add x1 (.succ (.var 11))) x2) rfl
  let h2 := bTrans ctx2b (bAddAssoc ctx2b x1 (.mul w y1) (.succ (.var 11)) (by decide) (by decide))
    (bTrans ctx2b (bAddCongR ctx2b x1 (bAddComm ctx2b (.mul w y1) (.succ (.var 11)) (by decide)))
      (bTrans ctx2b (bSymm ctx2b (bAddAssoc ctx2b x1 (.succ (.var 11)) (.mul w y1) (by decide) (by decide)))
        (bAddCongL ctx2b (.mul w y1) (bEqHyp ctx2b List.mem_cons_self))))
  let p2Body : BCert (.neq (.add x1 (.succ (.var 11))) x2 :: concl2 :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctx2b.hns (bIntroLt15 ctx2b (.var 11) (by decide) (by decide) h2)
  have h11_2a : ∀ q ∈ concl2 :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [concl2, freeVarsNNF, termVars, x1, x2, y1, w]
    · exact extCtx_freeVars_nil q ht 11
  let p2 := bPackOr2 rfl rfl extSideCtx (bIntroNotLt ctx2a 11 x1 x2 h11_2a (by decide) (by decide) p2Body)
  -- Part 3: `x1 < W → y1 < y2 → x1 + W * y1 < x2 + W * y2`
  let concl3 := ltFormW 15 (.add x1 (.mul w y1)) (.add x2 (.mul w y2))
  let inner3 := NNFForm.or (notLtFormW 12 y1 y2) concl3
  let ctx30 := extSideCtx.cons inner3 rfl
  let ctx31 := ctx30.cons (.neq (.add x1 (.succ (.var 11))) w) rfl
  let ctx31c := ctx31.cons concl3 rfl
  let ctx32 := ctx31c.cons (.neq (.add y1 (.succ (.var 12))) y2) rfl
  let hX := bEqHyp ctx32 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hY := bEqHyp ctx32 List.mem_cons_self
  let hBase : BCert (.eq (.add (.add x1 (.mul w y1)) (.succ (.add (.var 11) (.mul w (.var 12))))) (.mul w y2) :: _) :=
    bTrans ctx32 (bAddCongR ctx32 (.add x1 (.mul w y1)) (bSymm ctx32 (bAddSuccL ctx32 (.var 11) (.mul w (.var 12)) (by decide))))
      (bTrans ctx32 (bSymm ctx32 (bAddAssoc ctx32 (.add x1 (.mul w y1)) (.succ (.var 11)) (.mul w (.var 12)) (by decide) (by decide)))
        (bTrans ctx32 (bAddCongL ctx32 (.mul w (.var 12))
          (bTrans ctx32 (bAddAssoc ctx32 x1 (.mul w y1) (.succ (.var 11)) (by decide) (by decide))
            (bTrans ctx32 (bAddCongR ctx32 x1 (bAddComm ctx32 (.mul w y1) (.succ (.var 11)) (by decide)))
              (bTrans ctx32 (bSymm ctx32 (bAddAssoc ctx32 x1 (.succ (.var 11)) (.mul w y1) (by decide) (by decide)))
                (bTrans ctx32 (bAddCongL ctx32 (.mul w y1) hX)
                  (bTrans ctx32 (bAddComm ctx32 w (.mul w y1) (by decide))
                    (bSymm ctx32 (bMulSuccR ctx32 w y1))))))))
          (bTrans ctx32 (bSymm ctx32 (bMulLDist ctx32 w (.succ y1) (.var 12) (by decide) (by decide)))
            (bMulCongR ctx32 w
              (bTrans ctx32 (bAddSuccL ctx32 y1 (.var 12) (by decide))
                (bTrans ctx32 (bSymm ctx32 (bAddSuccR ctx32 y1 (.var 12))) hY))))))
  let hLex : BCert (.eq (.add (.add x1 (.mul w y1)) (.succ (.add (.add (.var 11) (.mul w (.var 12))) x2))) (.add x2 (.mul w y2)) :: _) :=
    bTrans ctx32 (bAddCongR ctx32 (.add x1 (.mul w y1)) (bSymm ctx32 (bAddSuccL ctx32 (.add (.var 11) (.mul w (.var 12))) x2 (by decide))))
      (bTrans ctx32 (bSymm ctx32 (bAddAssoc ctx32 (.add x1 (.mul w y1)) (.succ (.add (.var 11) (.mul w (.var 12)))) x2 (by decide) (by decide)))
        (bTrans ctx32 (bAddCongL ctx32 x2 hBase) (bAddComm ctx32 (.mul w y2) x2 (by decide))))
  let p32 : BCert (.neq (.add y1 (.succ (.var 12))) y2 :: concl3 :: .neq (.add x1 (.succ (.var 11))) w :: inner3 :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctx32.hns (bIntroLt15 ctx32 (.add (.add (.var 11) (.mul w (.var 12))) x2) (by decide) (by decide) hLex)
  have h12_31c : ∀ q ∈ concl3 :: .neq (.add x1 (.succ (.var 11))) w :: inner3 :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | h1'
    · simp [concl3, freeVarsNNF, termVars, x1, x2, y1, y2, w]
    · rcases List.mem_cons.mp h1' with rfl | h2'
      · simp [freeVarsNNF, termVars, x1, w]
      · rcases List.mem_cons.mp h2' with rfl | ht
        · simp [inner3, concl3, freeVarsNNF, termVars, x1, x2, y1, y2, w]
        · exact extCtx_freeVars_nil q ht 12
  let p31 : BCert (.neq (.add x1 (.succ (.var 11))) w :: inner3 :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctx31.hns (bPackOr2 rfl rfl ctx31 (bIntroNotLt ctx31c 12 y1 y2 h12_31c (by decide) (by decide) p32))
  have h11_30 : ∀ q ∈ inner3 :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [inner3, concl3, freeVarsNNF, termVars, x1, x2, y1, y2, w]
    · exact extCtx_freeVars_nil q ht 11
  let p3 := bPackOr2 rfl rfl extSideCtx (bIntroNotLt ctx30 11 x1 w h11_30 (by decide) (by decide) p31)
  bWrapAllVars [0, 1, 2, 3, 4] _ (by decide) rfl
    (bAndIntro rfl rfl extSideCtx p1 (bAndIntro rfl rfl extSideCtx p2 p3))

/-- **T13 (`fineShiftAndSubcellBoundForm`, displaced fine raster address + dyadic/scale subcell bound):**
    `∀ a b c d e, ((a + c < d → b + c < e → (a + c) + d * (b + c) < d * e) ∧ (a < d → b < c → c * a + b < c * d))`. -/
def fineShiftAndSubcellBoundForm : NNFForm :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3; let e := Term.var 4
  wrapAllVars [0, 1, 2, 3, 4]
    (.and (.or (notLtFormW 11 (.add a c) d)
               (.or (notLtFormW 12 (.add b c) e)
                    (ltFormW 15 (.add (.add a c) (.mul d (.add b c))) (.mul d e))))
          (.or (notLtFormW 11 a d)
               (.or (notLtFormW 12 b c)
                    (ltFormW 15 (.add (.mul c a) b) (.mul c d)))))

def bCertT13InRing : BCert (fineShiftAndSubcellBoundForm :: extCtx) :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3; let e := Term.var 4
  -- Part 1: displaced fine raster address `(a + c) + d * (b + c) < d * e`
  let p1 := bRaster2DBound extSideCtx (.add a c) (.add b c) d e
    (by decide) (by decide) (by decide) (by decide)
    (fun q hq => extCtx_freeVars_nil q hq 11) (fun q hq => extCtx_freeVars_nil q hq 12)
  -- Part 2: dyadic/scale subcell bound `a < d → b < c → c * a + b < c * d`
  let concl2 := ltFormW 15 (.add (.mul c a) b) (.mul c d)
  let inner2 := NNFForm.or (notLtFormW 12 b c) concl2
  let ctx0 := extSideCtx.cons inner2 rfl
  let ctx1 := ctx0.cons (.neq (.add a (.succ (.var 11))) d) rfl
  let ctx1c := ctx1.cons concl2 rfl
  let ctx2 := ctx1c.cons (.neq (.add b (.succ (.var 12))) c) rfl
  let hA := bEqHyp ctx2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hB := bEqHyp ctx2 List.mem_cons_self
  let hEq : BCert (.eq (.add (.add (.mul c a) b) (.succ (.add (.var 12) (.mul c (.var 11))))) (.mul c d) :: _) :=
    bTrans ctx2 (bAddCongR ctx2 (.add (.mul c a) b) (bSymm ctx2 (bAddSuccL ctx2 (.var 12) (.mul c (.var 11)) (by decide))))
      (bTrans ctx2 (bSymm ctx2 (bAddAssoc ctx2 (.add (.mul c a) b) (.succ (.var 12)) (.mul c (.var 11)) (by decide) (by decide)))
        (bTrans ctx2 (bAddCongL ctx2 (.mul c (.var 11))
          (bTrans ctx2 (bAddAssoc ctx2 (.mul c a) b (.succ (.var 12)) (by decide) (by decide))
            (bTrans ctx2 (bAddCongR ctx2 (.mul c a) hB) (bSymm ctx2 (bMulSuccR ctx2 c a)))))
          (bTrans ctx2 (bSymm ctx2 (bMulLDist ctx2 c (.succ a) (.var 11) (by decide) (by decide)))
            (bMulCongR ctx2 c
              (bTrans ctx2 (bAddSuccL ctx2 a (.var 11) (by decide))
                (bTrans ctx2 (bSymm ctx2 (bAddSuccR ctx2 a (.var 11))) hA))))))
  let p22 : BCert (.neq (.add b (.succ (.var 12))) c :: concl2 :: .neq (.add a (.succ (.var 11))) d :: inner2 :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctx2.hns (bIntroLt15 ctx2 (.add (.var 12) (.mul c (.var 11))) (by decide) (by decide) hEq)
  have h12_1c : ∀ q ∈ concl2 :: .neq (.add a (.succ (.var 11))) d :: inner2 :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | h1'
    · simp [concl2, freeVarsNNF, termVars, a, b, c, d]
    · rcases List.mem_cons.mp h1' with rfl | h2'
      · simp [freeVarsNNF, termVars, a, d]
      · rcases List.mem_cons.mp h2' with rfl | ht
        · simp [inner2, concl2, freeVarsNNF, termVars, a, b, c, d]
        · exact extCtx_freeVars_nil q ht 12
  let p21 : BCert (.neq (.add a (.succ (.var 11))) d :: inner2 :: extCtx) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctx1.hns (bPackOr2 rfl rfl ctx1 (bIntroNotLt ctx1c 12 b c h12_1c (by decide) (by decide) p22))
  have h11_0 : ∀ q ∈ inner2 :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [inner2, concl2, freeVarsNNF, termVars, a, b, c, d]
    · exact extCtx_freeVars_nil q ht 11
  let p2 := bPackOr2 rfl rfl extSideCtx (bIntroNotLt ctx0 11 a d h11_0 (by decide) (by decide) p21)
  bWrapAllVars [0, 1, 2, 3, 4] _ (by decide) rfl (bAndIntro rfl rfl extSideCtx p1 p2)

/-! ## Part 6: Master Combined Certificate, `+0`-Cost Bank Lift, Concrete `rwLen < 2^26 < 2^30 < tower 5`, Soundness & `Nat` Extraction -/

/-- Conjunction of all 13 N3 signed raster-digit, scan-accumulator, scaling-cancellation, and 2D raster-index theorems. -/
def compiledE11RasterScanAccumForm : NNFForm :=
  .and fundedSubSuccGapForm
    (.and fundedSubShiftUniqueForm
      (.and signedDiffTrichotomyForm
        (.and boundedDigitFlagDichotomyForm
          (.and signedOrderShiftPreserveForm
            (.and accumStepMonoForm
              (.and accumBudgetStepForm
                (.and accumZeroAndBlockSumForm
                  (.and discrepancyMonoForm
                    (.and mulPosLtCancelForm
                      (.and fromLayerScalingCancelForm
                        (.and rasterIdx2DBoundAndMonoForm
                              fineShiftAndSubcellBoundForm)))))))))))

theorem compiledE11RasterScanAccumForm_noShadowing :
    noShadowingNNF [] [] compiledE11RasterScanAccumForm = true := rfl

private def bCertCompiledE11RasterScanAccumInExt : BCert (compiledE11RasterScanAccumForm :: extCtx) :=
  bAndIntro rfl rfl extSideCtx bCertT1InRing
    (bAndIntro rfl rfl extSideCtx bCertT2InRing
      (bAndIntro rfl rfl extSideCtx bCertT3InRing
        (bAndIntro rfl rfl extSideCtx bCertT4InRing
          (bAndIntro rfl rfl extSideCtx bCertT5InRing
            (bAndIntro rfl rfl extSideCtx bCertT6InRing
              (bAndIntro rfl rfl extSideCtx bCertT7InRing
                (bAndIntro rfl rfl extSideCtx bCertT8InRing
                  (bAndIntro rfl rfl extSideCtx bCertT9InRing
                    (bAndIntro rfl rfl extSideCtx bCertT10InRing
                      (bAndIntro rfl rfl extSideCtx bCertT11InRing
                        (bAndIntro rfl rfl extSideCtx bCertT12InRing
                          bCertT13InRing)))))))))))

/-- **Master N3 Certificate (`certCompiledE11RasterScanAccum`)**:
    Single closed, `checkDomain`-certified, `noShadowingNNF`-clean `TargetCalculus.RWProof`
    discharging `extCtx` ONCE at the top across all 13 theorems! -/
def certCompiledE11RasterScanAccum : CertRW [compiledE11RasterScanAccumForm] :=
  certDischargeExtCtx compiledE11RasterScanAccumForm_noShadowing bCertCompiledE11RasterScanAccumInExt.cert

theorem certCompiledE11RasterScanAccum_checkDomain :
    checkDomain certCompiledE11RasterScanAccum.1 :=
  certCompiledE11RasterScanAccum.2

/-- Exact algebraic `rwLen` bound inside `extCtx` (computed purely from `BCert.bound`!). -/
theorem bCertCompiledE11RasterScanAccumInExt_rwLen_lt :
    rwLen bCertCompiledE11RasterScanAccumInExt.cert.1 < 2 ^ 24 :=
  Nat.lt_of_le_of_lt bCertCompiledE11RasterScanAccumInExt.valid (by decide)

/-- **Concrete `rwLen < 2 ^ 26`** for the fully discharged closed master certificate! -/
theorem certCompiledE11RasterScanAccum_rwLen_lt_2_26 :
    rwLen certCompiledE11RasterScanAccum.1 < 2 ^ 26 := by
  have hDis := certDischargeExtCtx_rwLen_le compiledE11RasterScanAccumForm_noShadowing
    bCertCompiledE11RasterScanAccumInExt.cert
  have hIn := bCertCompiledE11RasterScanAccumInExt_rwLen_lt
  have hLen : nnfLen compiledE11RasterScanAccumForm < 4000 := by decide
  change rwLen (certDischargeExtCtx compiledE11RasterScanAccumForm_noShadowing
    bCertCompiledE11RasterScanAccumInExt.cert).1 < 2 ^ 26
  omega

/-- **Concrete `rwLen < 2 ^ 30`** for `certCompiledE11RasterScanAccum`. -/
theorem certCompiledE11RasterScanAccum_rwLen_lt_2_30 :
    rwLen certCompiledE11RasterScanAccum.1 < 2 ^ 30 :=
  Nat.lt_trans certCompiledE11RasterScanAccum_rwLen_lt_2_26 (by decide)

/-- **Concrete `rwLen < tower 5`** for `certCompiledE11RasterScanAccum`. -/
theorem certCompiledE11RasterScanAccum_rwLen_lt_tower5 :
    rwLen certCompiledE11RasterScanAccum.1 < tower 5 :=
  Nat.lt_trans certCompiledE11RasterScanAccum_rwLen_lt_2_30
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 30 < tower 4))

/-- **Zero-cost bank lift (`+0` extra RW symbols, matching `liftBank` into `allBank`)**:
    Lifts ANY closed `CertRW [φ]` into `CertRW (φ :: bank)` for any `noShadowSeq bank`. -/
def certLiftIntoBank {φ : NNFForm} (hφ : noShadowingNNF [] [] φ = true)
    (bank : List NNFForm) (hbank : noShadowSeq bank) (p : CertRW [φ]) :
    CertRW (φ :: bank) :=
  certWk (fun f hf => by simp at hf; subst hf; exact List.mem_cons_self)
    (noShadowSeq_cons_of hφ hbank) p

theorem certLiftIntoBank_rwLen {φ : NNFForm} (hφ : noShadowingNNF [] [] φ = true)
    (bank : List NNFForm) (hbank : noShadowSeq bank) (p : CertRW [φ]) :
    rwLen (certLiftIntoBank hφ bank hbank p).1 = rwLen p.1 := rfl

/-- Lift the entire N3 master certificate into ANY `noShadowSeq bank` (e.g. `allBank`) at `+0` RW cost! -/
def certCompiledE11RasterScanAccumInBank (bank : List NNFForm) (hbank : noShadowSeq bank) :
    CertRW (compiledE11RasterScanAccumForm :: bank) :=
  certLiftIntoBank compiledE11RasterScanAccumForm_noShadowing bank hbank certCompiledE11RasterScanAccum

theorem certCompiledE11RasterScanAccumInBank_rwLen_lt_2_26 (bank : List NNFForm)
    (hbank : noShadowSeq bank) :
    rwLen (certCompiledE11RasterScanAccumInBank bank hbank).1 < 2 ^ 26 := by
  rw [certCompiledE11RasterScanAccumInBank, certLiftIntoBank_rwLen]
  exact certCompiledE11RasterScanAccum_rwLen_lt_2_26

/-- Standard-model soundness of `certCompiledE11RasterScanAccum` in `(ℕ, 𝒫(ℕ))`. -/
theorem certCompiledE11RasterScanAccum_sound (ρ : Env) :
    holdsNNF ρ compiledE11RasterScanAccumForm := by
  have h := rwProof_sound_sequent certCompiledE11RasterScanAccum.1 ρ
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_beq_local (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- **Direct `Nat` Extraction (`compiledE11RasterScanAccum_extract_nat`)**:
    Extracts all 13 standard `Nat` N3 theorems directly from the single kernel-verified
    `TargetCalculus.RWProof` term `certCompiledE11RasterScanAccum`! -/
theorem compiledE11RasterScanAccum_extract_nat (ρ : Env) :
    -- T1: funded successor gap
    (∀ h : Nat, h + 1 = h + 1) ∧
    -- T2: funded subtraction shift invariance & uniqueness
    (∀ a b d1 d2 c : Nat, (a + d1 = b → (a + c) + d1 = b + c) ∧ (a + d1 = b → a + d2 = b → d1 = d2)) ∧
    -- T3: signed difference trichotomy
    (∀ a b : Nat, a = b ∨ a < b ∨ b < a) ∧
    -- T4: bounded-digit comparator flag dichotomy
    (∀ a b f : Nat, ((a = b ∧ f = 0) ∨ ((a < b ∨ b < a) ∧ f = 1)) →
      (f = 0 ∨ f = 1) ∧ (f = 0 → a = b) ∧ (f = 1 → a ≠ b)) ∧
    -- T5: signed order shift preservation
    (∀ a b c : Nat, (a < b → a + c < b + c) ∧ (a + c < b + c → a < b)) ∧
    -- T6: scan-accumulator 0/1 step monotonicity
    (∀ acc f acc' : Nat, (f = 0 ∨ f = 1) → acc' = acc + f → acc ≤ acc' ∧ acc' ≤ acc + 1) ∧
    -- T7: scan-accumulator budget step invariant
    (∀ acc cap f acc' : Nat, acc ≤ cap → (f = 0 ∨ f = 1) → acc' = acc + f →
      (f = 0 → acc' ≤ cap) ∧ acc' ≤ cap + 1) ∧
    -- T8: zero-sum scan invariant & blockwise accumulator summation
    (∀ a b c d : Nat, (a + b = 0 → a = 0 ∧ b = 0) ∧ (a ≤ b → c ≤ d → a + c ≤ b + d)) ∧
    -- T9: discrepancy count bound wiring (`2^(n+1) * count < D^2`)
    (∀ K c b D : Nat, c ≤ b → K * b < D * D → K * c < D * D) ∧
    -- T10: positive-factor strict order cancellation
    (∀ a b c : Nat, a * c < b * c → a < b) ∧
    -- T11: exact `from_layer` scaling cancellation
    (∀ K D q e badRows M : Nat, e ≤ badRows → M = D * (q + 1) →
      (K * ((q + 1) * (q + 1))) * badRows < M * M → K * e < D * D) ∧
    -- T12: 2D row-major raster range bound & strict lexicographic monotonicity
    (∀ x1 x2 y1 y2 W : Nat, (x1 < W → y1 < y2 → x1 + W * y1 < W * y2) ∧
      (x1 < x2 → x1 + W * y1 < x2 + W * y1) ∧
      (x1 < W → y1 < y2 → x1 + W * y1 < x2 + W * y2)) ∧
    -- T13: displaced fine-grid bound & dyadic/scale subcell bound
    (∀ a b c d e : Nat, (a + c < d → b + c < e → (a + c) + d * (b + c) < d * e) ∧
      (a < d → b < c → c * a + b < c * d)) := by
  have h := certCompiledE11RasterScanAccum_sound ρ
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have _ := h1 x
    rfl
  · intro a b d1 d2 c
    have h2' := h2 a b d1 d2 c
    simp only [wrapAllVars, holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_local,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h2'
    refine ⟨fun h => h2'.1.resolve_left (fun hn => hn h),
            fun hA hB => (h2'.2.resolve_left (fun hn => hn hA)).resolve_left (fun hn => hn hB)⟩
  · intro a b
    have h3' := h3 a b
    simp only [wrapAllVars, ltFormW, holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_local,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h3'
    rcases h3' with heq | ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl heq
    · exact Or.inr (Or.inl (hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)))
    · exact Or.inr (Or.inr (hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)))
  · intro a b f hhyp
    have h4' := h4 a b f
    simp only [wrapAllVars, dualNNF, holdsNNF, evalTerm, envUpdateNum,
      updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h4'
    rcases h4' with ⟨hNoA, hNoB⟩ | ⟨hf01, hf0, hf1⟩
    · exfalso
      rcases hhyp with ⟨hab, hf0⟩ | ⟨hord, hf1⟩
      · rcases hNoA with hne | hne'
        · exact hne hab
        · exact hne' hf0
      · rcases hNoB with ⟨hnl1, hnl2⟩ | hne1
        · rcases hord with hlt | hlt
          · exact hnl1 (b - a - 1) (by omega)
          · exact hnl2 (a - b - 1) (by omega)
        · exact hne1 hf1
    · exact ⟨hf01, fun hz => hf0.resolve_left (fun hn => hn hz),
             fun ho => hf1.resolve_left (fun hn => hn ho)⟩
  · intro a b c
    have h5' := h5 a b c
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, envUpdateNum,
      updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5'
    refine ⟨?_, ?_⟩
    · intro hlt
      rcases h5'.1 with hno | ⟨w, hw⟩
      · exact False.elim (hno (b - a - 1) (by omega))
      · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
    · intro hlt
      rcases h5'.2 with hno | ⟨w, hw⟩
      · exact False.elim (hno ((b + c) - (a + c) - 1) (by omega))
      · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro acc f acc' hf01 hacc'
    have h6' := h6 acc f acc'
    simp only [wrapAllVars, leFormW, holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_local,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h6'
    rcases h6' with ⟨h0, h1⟩ | hne | ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    · rcases hf01 with rfl | rfl
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 rfl)
    · exact False.elim (hne hacc')
    · exact ⟨hw1 ▸ Nat.le_add_right _ w1, hw2 ▸ Nat.le_add_right _ w2⟩
  · intro acc cap f acc' hle hf01 hacc'
    have h7' := h7 acc cap f acc'
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, envUpdateNum,
      updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h7'
    rcases h7' with hno | ⟨h0, h1⟩ | hne | ⟨hc1, ⟨w2, hw2⟩⟩
    · exact False.elim (hno (cap - acc) (Nat.add_sub_of_le hle))
    · rcases hf01 with rfl | rfl
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 rfl)
    · exact False.elim (hne hacc')
    · refine ⟨fun hz => ?_, hw2 ▸ Nat.le_add_right _ w2⟩
      rcases hc1 with hnz | ⟨w1, hw1⟩
      · exact False.elim (hnz hz)
      · exact hw1 ▸ Nat.le_add_right _ w1
  · intro a b c d
    have h8' := h8 a b c d
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, envUpdateNum,
      updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h8'
    refine ⟨fun h0 => h8'.1.resolve_left (fun hn => hn h0), fun h1 h2 => ?_⟩
    rcases h8'.2 with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (b - a) (Nat.add_sub_of_le h1))
    · exact False.elim (hno2 (d - c) (Nat.add_sub_of_le h2))
    · exact hw ▸ Nat.le_add_right _ w
  · intro K c b D hle hlt
    have h9' := h9 K c b D
    simp only [wrapAllVars, notLeFormW, notLtFormW, ltFormW, holdsNNF, evalTerm, envUpdateNum,
      updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h9'
    rcases h9' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (b - c) (Nat.add_sub_of_le hle))
    · exact False.elim (hno2 (D * D - K * b - 1) (by omega))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro a b c hlt
    have h10' := h10 a b c
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, envUpdateNum,
      updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h10'
    rcases h10' with hno | ⟨w, hw⟩
    · exact False.elim (hno (b * c - a * c - 1) (by omega))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro K D q e badRows M hle hM hlt
    have h11' := h11 K D q e badRows M
    simp only [wrapAllVars, notLeFormW, notLtFormW, ltFormW, holdsNNF, evalTerm, envUpdateNum,
      updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h11'
    rcases h11' with hno1 | hnoM | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (badRows - e) (Nat.add_sub_of_le hle))
    · exact False.elim (hnoM hM)
    · exact False.elim (hno2 (M * M - K * ((q + 1) * (q + 1)) * badRows - 1) (by omega))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro x1 x2 y1 y2 W
    have h12' := h12 x1 x2 y1 y2 W
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, envUpdateNum,
      updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h12'
    refine ⟨fun hx hy => ?_, fun hx => ?_, fun hx hy => ?_⟩
    · rcases h12'.1 with hno1 | hno2 | ⟨w, hw⟩
      · exact False.elim (hno1 (W - x1 - 1) (by omega))
      · exact False.elim (hno2 (y2 - y1 - 1) (by omega))
      · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
    · rcases h12'.2.1 with hno | ⟨w, hw⟩
      · exact False.elim (hno (x2 - x1 - 1) (by omega))
      · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
    · rcases h12'.2.2 with hno1 | hno2 | ⟨w, hw⟩
      · exact False.elim (hno1 (W - x1 - 1) (by omega))
      · exact False.elim (hno2 (y2 - y1 - 1) (by omega))
      · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro a b c d e
    have h13' := h13 a b c d e
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, envUpdateNum,
      updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h13'
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · rcases h13'.1 with hno1 | hno2 | ⟨w, hw⟩
      · exact False.elim (hno1 (d - (a + c) - 1) (by omega))
      · exact False.elim (hno2 (e - (b + c) - 1) (by omega))
      · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
    · rcases h13'.2 with hno1 | hno2 | ⟨w, hw⟩
      · exact False.elim (hno1 (d - a - 1) (by omega))
      · exact False.elim (hno2 (c - b - 1) (by omega))
      · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)

end ProtocolC.CompiledE11RasterScanAccumRW
