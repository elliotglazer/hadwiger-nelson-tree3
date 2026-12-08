/-
  Protocol C — R2 C6 Spectral Wild PR-Graph, 2-Stage ID1 Operator, Weight-L1 &
  `good_for` No-Shadowing Bridge (`R2C6SpectralWildGraphAndID1BridgeRW`)
  =============================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus,
  RWProofCombinatorLibrary, PASemiringLawsRW, PrimitiveRecursiveEvalRW,
  DivModPow2AndBitOpsRW, ReceiptComposition, R2C6SpectralWildTestReaderRW}` ONLY —
  standalone pure-kernel proofs with zero external libraries, zero placeholders,
  zero compiler-trust reductions, zero custom axioms, and zero hardcoded paths).

  Directly discharges the target-calculus side of all four interface premises
  isolated in `R2C6SpectralWildTestReaderRW`:

  1. **`PREMISE_PR_GRAPH_ENCODING` (Part 1):**
     - Universal subtraction-free PA `CertRW` graph-unfolding & fold-step laws for
       `spectral_wild_test.py`'s core PR combinators:
       * `certTrialsGraphUnfoldRW` (`trials(m) = m * (m + 1)^3`),
       * `certPrecisionGraphUnfoldRW` (`precision(k, m, n) = (k + 3) + m * n`),
       * `certSumWordsFoldStepRW` (`sum_words` signed-pair fold invariant preservation
         across `sadd(acc, smul(weight, entry))`);
     - Computable ground `CertRW` PR graph evaluators: `certEvalTrialsGraph`,
       `certEvalWordCountGraph`, `certEvalPosPairGraph` (`signed_truth.pair`),
       and `certEvalSumWordsTrace` via `PrimitiveRecursiveEvalRW.certPRBoundedRecChain`
       with exact linear `rwLen` bound!

  2. **`PREMISE_ID1_OPERATOR_TRANSLATION` (Part 2):**
     - Exact translation of `spectral_wild_test.py:79`'s 2-stage positive inductive
       operator atom `("i", body, numeral(1), d)` (`signed_truth.combined`) into
       `TargetCalculus.Form` / `TargetCalculus.NNFForm` `Π^1_1` closure formulas:
       `idClosedForm` / `idClosedNNF`, `idStageForm` / `idStageNNF` (`nnf_idStageForm_pos`),
       `isLfpAtForm` / `isLfpAtNNF`, and `id1Stage2Form` / `id1Stage2NNF`
       (`nnf_id1Stage2Form_pos`);
     - Exact `noShadowingNNF` preservation theorems (`idStageNNF_noShadowing`,
       `id1Stage2NNF_noShadowing`);
     - Literal `TargetCalculus.RWProof` (`CertRW`) induction/closure eliminators
       (`certID1ElimRW`, `certID1ClosureStepRW`, `certID1Stage2ElimRW`) with
       standard-model Knaster–Tarski soundness (`idStageNNF_sound_iff`,
       `certID1ElimRW_sound`, `certID1Stage2ElimRW_sound`) and a live concrete
       second-order `CertRW` benchmark (`bench_id1_elim_nat_2`)!

  3. **`PREMISE_WEIGHT_L1_NORM_BOUND` — Finite Arithmetic Core (Part 3):**
     - Aligned directly with Astra's `Tree3D4C6TrialVariation.words` (`∑ |weight| ≤ 8^(m*d)`)
       and `±2` dyadic numerator rounding error:
       * `two_mul_factor_mul_two_eight_pow_eq_unit`:
         `2 * (factorNat k * (2 * 8^(m * d))) = unitNat m d (precisionNat k m d)`
         (showing that even with `±2` numerator error per word, `factor * (2 * 8^(m*d)) = unit / 2`),
       * `sumWords_dyadic_pm2_error_halving`:
         `Pe + Na ≤ Pa + Ne + 2 * E → E ≤ 8^(m * d) → small(k, m, d, precision) → 2^k * (Pe - Ne) < unit`;
     - 100%-constructive discrete `absSignedNat` multiplicativity
       (`absSignedNat_smulNat`), triangle inequality (`absSignedNat_saddNat_le`),
       coordinate-axis tensor product bound (`sumTensorAbs_le_pow`), single-step
       `|c| ≤ 8` telescoping (`listProd_le_pow8`), and `±1`/`±2` error halving;
     - Universal literal `CertRW` laws:
       * `certWeightStepBound8RW` (`W ≤ B ∧ c ≤ 8 → W * c ≤ B * 8`),
       * `certSignedErrorSumStepRW` (additive signed rounding-error accumulation
         across `sum_words`),
       * `certErrorMonotoneBridgeRW` (coupling `E ≤ B` directly into
         `R2C6SpectralWildTestReaderRW.certSignedErrorTransferRW`!);
     - Computable `k`-step `L^1` telescoping `CertRW` generator
       (`certEvalWeightL1Telescoping`) + conjoined 6-law master bridge certificate
       `certR2C6GraphAndL1BridgeFull` (`rwLen < 2^27 < tower 5 < tower 1000`,
       `checkDomain = true`, `noShadowingNNF = true`, `rwProof_sound_sequent`,
       and direct `Nat` law extraction)!

  4. **`PREMISE_GOOD_FOR_GUARD_NOSHADOW` (Part 4):**
     - Exact necessary & sufficient `noShadowingNNF` guard criterion
       (`goodForNNF_noShadowing_iff`):
       `noShadowingNNF [] [] (goodForNNF h guard wild) = true ↔`
       `noShadowingNNF [] [] guard = true ∧ hasBoundNumVarNNF h guard = false ∧`
       `noShadowingNNF [] [] wild = true ∧ hasBoundNumVarNNF h wild = false`;
     - Formal positive certification (`goodForNNF_admissible_template_noShadow`),
       formal counterexample rejection (`goodForNNF_shadowed_v4210_rejected`),
       and universal fresh-binder repair theorem (`goodForNNF_fresh_h_noShadow`)!
-/
import ProtocolC.TargetCalculus
import ProtocolC.RWProofCombinatorLibrary
import ProtocolC.PASemiringLawsRW
import ProtocolC.PrimitiveRecursiveEvalRW
import ProtocolC.DivModPow2AndBitOpsRW
import ProtocolC.ReceiptComposition
import ProtocolC.R2C6SpectralWildTestReaderRW

namespace ProtocolC.R2C6SpectralWildGraphAndID1BridgeRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.PrimitiveRecursiveEvalRW
open ProtocolC.DivModPow2AndBitOpsRW
open ProtocolC.ReceiptComposition
open ProtocolC.R2C6SpectralWildTestReaderRW

private theorem strLen_Exists_b : "Exists".length = 6 := rfl

/-! ## Part 1: `PREMISE_PR_GRAPH_ENCODING` — Universal PA Unfolding Laws & Ground PR Graph `CertRW` -/

/-! ### 1A. Local Structural `CertRW` Combinators -/

/-- Pack a 4-formula sequent `[A, B, C, D]` into `[A ∨ (B ∨ (C ∨ D))]`. -/
def certPackOr4B {A B C D : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    (hD : noShadowingNNF [] [] D = true)
    (p : CertRW [A, B, C, D]) : CertRW [.or A (.or B (.or C D))] :=
  have hCD : noShadowingNNF [] [] (.or C D) = true := by simp [noShadowingNNF, hC, hD]
  let p1 : CertRW [C, A, B, D] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of hC (noShadowSeq_triple hA hB hD)) p
  let p2 : CertRW [.or C D, A, B, D] :=
    certOrIntroLeft C D hC hD (noShadowSeq_triple hA hB hD) p1
  let p3 : CertRW [D, A, B, .or C D] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of hD (noShadowSeq_triple hA hB hCD)) p2
  let p4 : CertRW [.or C D, A, B, .or C D] :=
    certOrIntroRight C D hC hD (noShadowSeq_triple hA hB hCD) p3
  let p5 : CertRW [A, B, .or C D] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple hA hB hCD) p4
  certPackOr3R hA hB hCD p5

/-- Pack a 5-formula sequent `[A, B, C, D, E]` into `[A ∨ (B ∨ (C ∨ (D ∨ E)))]`. -/
def certPackOr5B {A B C D E : NNFForm}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true) (hD : noShadowingNNF [] [] D = true)
    (hE : noShadowingNNF [] [] E = true)
    (p : CertRW [A, B, C, D, E]) : CertRW [.or A (.or B (.or C (.or D E)))] :=
  have hDE : noShadowingNNF [] [] (.or D E) = true := by simp [noShadowingNNF, hD, hE]
  let p1 : CertRW [D, A, B, C, E] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of hD (noShadowSeq_cons_of hA (noShadowSeq_triple hB hC hE))) p
  let p2 : CertRW [.or D E, A, B, C, E] :=
    certOrIntroLeft D E hD hE (noShadowSeq_cons_of hA (noShadowSeq_triple hB hC hE)) p1
  let p3 : CertRW [E, A, B, C, .or D E] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of hE (noShadowSeq_cons_of hA (noShadowSeq_triple hB hC hDE))) p2
  let p4 : CertRW [.or D E, A, B, C, .or D E] :=
    certOrIntroRight D E hD hE (noShadowSeq_cons_of hA (noShadowSeq_triple hB hC hDE)) p3
  let p5 : CertRW [A, B, C, .or D E] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of hA (noShadowSeq_triple hB hC hDE)) p4
  certPackOr4B hA hB hC hDE p5

/-- Existential witness introduction in the fourth slot: `[A, B, C, φ[w/x]] → [A, B, C, ∃x φ]`. -/
def certExInFourthB {A B C φ : NNFForm} {x : Nat} (w : Term)
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    (hEx : noShadowingNNF [] [] (.ex x φ) = true)
    (hfree : freeForTermNNF x w φ = true)
    (p : CertRW [A, B, C, substNNF x w φ]) : CertRW [A, B, C, .ex x φ] :=
  have hsub : noShadowingNNF [] [] (substNNF x w φ) = true := by
    have hφ : noShadowingNNF [] [] φ = true := by
      simp only [noShadowingNNF, Bool.and_eq_true] at hEx
      exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hEx.2
    rw [noShadowingNNF_substNNF]; exact hφ
  let pSw : CertRW [substNNF x w φ, A, B, C] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of hsub (noShadowSeq_triple hA hB hC)) p
  let pEx : CertRW [.ex x φ, A, B, C] :=
    ⟨.exNum [A, B, C] x φ w hfree pSw.1, ⟨noShadowSeq_cons_of hEx (noShadowSeq_triple hA hB hC), pSw.2⟩⟩
  certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
    (noShadowSeq_cons_of hA (noShadowSeq_triple hB hC hEx)) pEx

/-! ### 1B. Universal PR Graph-Unfolding & Fold-Step `CertRW` Laws -/

/-- Law B1 (`trials` PR composition unfolding, `spectral_wild_test.py:16`):
    `∀ m m1 q1 q2 y, m1 = S(m) → q1 = m1 * m1 → q2 = q1 * m1 → y = m * q2 →`
    `y = m * ((S(m) * S(m)) * S(m))`. -/
def trialsGraphUnfoldForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14
    (.or (.neq (.var 11) (.succ (.var 10)))
      (.or (.neq (.var 12) (.mul (.var 11) (.var 11)))
        (.or (.neq (.var 13) (.mul (.var 12) (.var 11)))
          (.or (.neq (.var 14) (.mul (.var 10) (.var 13)))
               (.eq (.var 14) (.mul (.var 10) (.mul (.mul (.succ (.var 10)) (.succ (.var 10)))
                                                    (.succ (.var 10)))))))))))))

theorem trialsGraphUnfoldForm_noShadowing :
    noShadowingNNF [] [] trialsGraphUnfoldForm = true := rfl

/-- **Universal Literal `CertRW` Law B1 (`certTrialsGraphUnfoldRW`):**
    Discharges PR composition graph unfolding for `trials(m) = m * (m + 1)^3`! -/
def certTrialsGraphUnfoldRW : CertRW [trialsGraphUnfoldForm] :=
  let m : Term := .var 10
  let m1 : Term := .var 11
  let q1 : Term := .var 12
  let q2 : Term := .var 13
  let y : Term := .var 14
  let sm : Term := .succ m
  let A : NNFForm := .neq m1 sm
  let B : NNFForm := .neq q1 (.mul m1 m1)
  let C : NNFForm := .neq q2 (.mul q1 m1)
  let D : NNFForm := .neq y (.mul m q2)
  let pSq1 : CertRW [A, .eq (.mul m1 m1) (.mul sm m1)] := certMulCongLeft m1 sm m1
  let pSq2 : CertRW [A, .eq (.mul sm m1) (.mul sm sm)] := certMulCongRight sm m1 sm
  let pSq2W : CertRW [A, A, .eq (.mul m1 m1) (.mul sm sm)] := certEqTransImp2R rfl rfl pSq1 pSq2
  let pSq : CertRW [A, .eq (.mul m1 m1) (.mul sm sm)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_pair rfl rfl) pSq2W
  let bTaut : CertRW [B, .eq q1 (.mul m1 m1)] := certLitTaut (.eq q1 (.mul m1 m1)) rfl
  let pQ1 : CertRW [B, A, .eq q1 (.mul sm sm)] := certEqTransImp2R rfl rfl bTaut pSq
  let pCu1 : CertRW [B, A, .eq (.mul q1 m1) (.mul (.mul sm sm) m1)] :=
    certImpCong2R rfl rfl pQ1 (certMulCongLeft q1 (.mul sm sm) m1)
  let pCu2 : CertRW [A, .eq (.mul (.mul sm sm) m1) (.mul (.mul sm sm) sm)] :=
    certMulCongRight (.mul sm sm) m1 sm
  let pCu3 : CertRW [B, A, A, .eq (.mul q1 m1) (.mul (.mul sm sm) sm)] :=
    certEqTransImp21R rfl rfl rfl pCu1 pCu2
  let pCu : CertRW [B, A, .eq (.mul q1 m1) (.mul (.mul sm sm) sm)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pCu3
  let cTaut : CertRW [C, .eq q2 (.mul q1 m1)] := certLitTaut (.eq q2 (.mul q1 m1)) rfl
  let trQ2 : CertRW [.neq q2 (.mul q1 m1), .neq (.mul q1 m1) (.mul (.mul sm sm) sm),
                     .eq q2 (.mul (.mul sm sm) sm)] :=
    certEqTrans q2 (.mul q1 m1) (.mul (.mul sm sm) sm)
  let cTautW : CertRW [.eq q2 (.mul q1 m1), .neq (.mul q1 m1) (.mul (.mul sm sm) sm), C,
                       .eq q2 (.mul (.mul sm sm) sm)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) cTaut
  let trQ2W : CertRW [.neq q2 (.mul q1 m1), .neq (.mul q1 m1) (.mul (.mul sm sm) sm), C,
                      .eq q2 (.mul (.mul sm sm) sm)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) trQ2
  let pQ2Mid : CertRW [.neq (.mul q1 m1) (.mul (.mul sm sm) sm), C,
                       .eq q2 (.mul (.mul sm sm) sm)] :=
    certCut (.eq q2 (.mul q1 m1)) (noShadowSeq_triple rfl rfl rfl) cTautW trQ2W
  let pQ2MidW : CertRW [.neq (.mul q1 m1) (.mul (.mul sm sm) sm), B, A, C,
                        .eq q2 (.mul (.mul sm sm) sm)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pQ2Mid
  let pCuW : CertRW [.eq (.mul q1 m1) (.mul (.mul sm sm) sm), B, A, C,
                     .eq q2 (.mul (.mul sm sm) sm)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pCu
  let pQ2 : CertRW [B, A, C, .eq q2 (.mul (.mul sm sm) sm)] :=
    certCut (.eq (.mul q1 m1) (.mul (.mul sm sm) sm))
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pCuW pQ2MidW
  let pMQ2 : CertRW [B, A, C, .eq (.mul m q2) (.mul m (.mul (.mul sm sm) sm))] :=
    certImpCong3R rfl rfl rfl pQ2 (certMulCongRight m q2 (.mul (.mul sm sm) sm))
  let dTaut : CertRW [D, .eq y (.mul m q2)] := certLitTaut (.eq y (.mul m q2)) rfl
  let trY : CertRW [.neq y (.mul m q2), .neq (.mul m q2) (.mul m (.mul (.mul sm sm) sm)),
                    .eq y (.mul m (.mul (.mul sm sm) sm))] :=
    certEqTrans y (.mul m q2) (.mul m (.mul (.mul sm sm) sm))
  let dTautW : CertRW [.eq y (.mul m q2), .neq (.mul m q2) (.mul m (.mul (.mul sm sm) sm)), D,
                       .eq y (.mul m (.mul (.mul sm sm) sm))] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) dTaut
  let trYW : CertRW [.neq y (.mul m q2), .neq (.mul m q2) (.mul m (.mul (.mul sm sm) sm)), D,
                     .eq y (.mul m (.mul (.mul sm sm) sm))] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) trY
  let pYMid : CertRW [.neq (.mul m q2) (.mul m (.mul (.mul sm sm) sm)), D,
                      .eq y (.mul m (.mul (.mul sm sm) sm))] :=
    certCut (.eq y (.mul m q2)) (noShadowSeq_triple rfl rfl rfl) dTautW trYW
  let pYMidW : CertRW [.neq (.mul m q2) (.mul m (.mul (.mul sm sm) sm)), A, B, C, D,
                       .eq y (.mul m (.mul (.mul sm sm) sm))] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)))) pYMid
  let pMQ2W : CertRW [.eq (.mul m q2) (.mul m (.mul (.mul sm sm) sm)), A, B, C, D,
                      .eq y (.mul m (.mul (.mul sm sm) sm))] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)))) pMQ2
  let pFinal : CertRW [A, B, C, D, .eq y (.mul m (.mul (.mul sm sm) sm))] :=
    certCut (.eq (.mul m q2) (.mul m (.mul (.mul sm sm) sm)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pMQ2W pYMidW
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certPackOr5B rfl rfl rfl rfl rfl pFinal)))))

/-- Law B2 (`precision` PR composition unfolding, `spectral_wild_test.py:17`):
    `∀ k m n a b y, a = k + 3 → b = m * n → y = a + b → y = (k + 3) + m * n`. -/
def precisionGraphUnfoldForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14 (.all 15
    (.or (.neq (.var 13) (.add (.var 10) (numTerm 3)))
      (.or (.neq (.var 14) (.mul (.var 11) (.var 12)))
        (.or (.neq (.var 15) (.add (.var 13) (.var 14)))
             (.eq (.var 15) (precTerm (.var 10) (.var 11) (.var 12)))))))))))

theorem precisionGraphUnfoldForm_noShadowing :
    noShadowingNNF [] [] precisionGraphUnfoldForm = true := rfl

/-- **Universal Literal `CertRW` Law B2 (`certPrecisionGraphUnfoldRW`):**
    Discharges PR composition graph unfolding for `precision(k, m, n) = (k + 3) + m * n`! -/
def certPrecisionGraphUnfoldRW : CertRW [precisionGraphUnfoldForm] :=
  let k : Term := .var 10
  let m : Term := .var 11
  let n : Term := .var 12
  let a : Term := .var 13
  let b : Term := .var 14
  let y : Term := .var 15
  let k3 : Term := .add k (numTerm 3)
  let mn : Term := .mul m n
  let A : NNFForm := .neq a k3
  let B : NNFForm := .neq b mn
  let C : NNFForm := .neq y (.add a b)
  let p1 : CertRW [A, .eq (.add a b) (.add k3 b)] := certAddCongLeft a k3 b
  let p2 : CertRW [B, .eq (.add k3 b) (.add k3 mn)] := certAddCongRight k3 b mn
  let cTaut : CertRW [C, .eq y (.add a b)] := certLitTaut (.eq y (.add a b)) rfl
  let pC : CertRW [C, A, .eq y (.add k3 b)] := certEqTransImp2R rfl rfl cTaut p1
  let p123 : CertRW [C, A, B, .eq y (.add k3 mn)] := certEqTransImp21R rfl rfl rfl pC p2
  let pOrd : CertRW [A, B, C, .eq y (precTerm k m n)] :=
    certWk (fun f hf => by simp [precTerm, k3, mn] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p123
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certAllNumIntro 15 rfl
      (certPackOr4B rfl rfl rfl rfl pOrd))))))

/-- Law B3 (`sum_words` signed-pair fold step invariant preservation, `spectral_wild_test.py:52-53`):
    If `(Pa, Na)` represents `(Pe1, Ne1)`, `(Pt, Nt)` represents `(Pe2, Ne2)`, and `(Pn, Nn)` is
    `sadd`-normalized (`Pn + (Na + Nt) = Nn + (Pa + Pt)`), then
    `Pn + (Ne1 + Ne2) = Nn + (Pe1 + Pe2)`! -/
def sumWordsFoldStepForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14 (.all 15 (.all 16 (.all 17 (.all 18 (.all 19
    (.or (.neq (.add (.var 10) (.var 17)) (.add (.var 11) (.var 16)))
      (.or (.neq (.add (.var 12) (.var 19)) (.add (.var 13) (.var 18)))
        (.or (.neq (.add (.var 14) (.add (.var 11) (.var 13)))
                   (.add (.var 15) (.add (.var 10) (.var 12))))
             (.eq (.add (.var 14) (.add (.var 17) (.var 19)))
                  (.add (.var 15) (.add (.var 16) (.var 18))))))))))))))))

theorem sumWordsFoldStepForm_noShadowing :
    noShadowingNNF [] [] sumWordsFoldStepForm = true := rfl

/-- **Universal Literal `CertRW` Law B3 (`certSumWordsFoldStepRW`):**
    Proves in pure PA `TargetCalculus.RWProof` that the signed-difference fold invariant
    of `sum_words` is preserved inductively at every `sadd` step! -/
def certSumWordsFoldStepRW : CertRW [sumWordsFoldStepForm] :=
  let Pa : Term := .var 10
  let Na : Term := .var 11
  let Pt : Term := .var 12
  let Nt : Term := .var 13
  let Pn : Term := .var 14
  let Nn : Term := .var 15
  let Pe1 : Term := .var 16
  let Ne1 : Term := .var 17
  let Pe2 : Term := .var 18
  let Ne2 : Term := .var 19
  let A : NNFForm := .neq (.add Pa Ne1) (.add Na Pe1)
  let B : NNFForm := .neq (.add Pt Ne2) (.add Nt Pe2)
  let C : NNFForm := .neq (.add Pn (.add Na Nt)) (.add Nn (.add Pa Pt))
  let pA : CertRW [A, .eq (.add (.add Pa Ne1) (.add Pt Ne2)) (.add (.add Na Pe1) (.add Pt Ne2))] :=
    certAddCongLeft (.add Pa Ne1) (.add Na Pe1) (.add Pt Ne2)
  let pB : CertRW [B, .eq (.add (.add Na Pe1) (.add Pt Ne2)) (.add (.add Na Pe1) (.add Nt Pe2))] :=
    certAddCongRight (.add Na Pe1) (.add Pt Ne2) (.add Nt Pe2)
  let pAB : CertRW [A, B, .eq (.add (.add Pa Ne1) (.add Pt Ne2)) (.add (.add Na Pe1) (.add Nt Pe2))] :=
    certEqTransImp2R rfl rfl pA pB
  let pSum : CertRW [A, B, .eq (.add (.add Pa Pt) (.add Ne1 Ne2)) (.add (.add Na Nt) (.add Pe1 Pe2))] :=
    certEqStepPost2R rfl rfl
      (certEqStepPre2R rfl rfl (certAddFourSwapAt Pa Pt Ne1 Ne2) pAB)
      (certAddFourSwapAt Na Pe1 Nt Pe2)
  let pNn1 : CertRW [A, B, .eq (.add Nn (.add (.add Pa Pt) (.add Ne1 Ne2)))
                               (.add Nn (.add (.add Na Nt) (.add Pe1 Pe2)))] :=
    certImpCong2R rfl rfl pSum (certAddCongRight Nn _ _)
  let pNn : CertRW [A, B, .eq (.add (.add Nn (.add Pa Pt)) (.add Ne1 Ne2))
                              (.add (.add Nn (.add Na Nt)) (.add Pe1 Pe2))] :=
    certEqStepPost2R rfl rfl
      (certEqStepPre2R rfl rfl (certAddAssocAt Nn (.add Pa Pt) (.add Ne1 Ne2)) pNn1)
      (certEqSymmApply (certAddAssocAt Nn (.add Na Nt) (.add Pe1 Pe2)))
  let pC : CertRW [C, .eq (.add (.add Pn (.add Na Nt)) (.add Ne1 Ne2))
                          (.add (.add Nn (.add Pa Pt)) (.add Ne1 Ne2))] :=
    certAddCongLeft (.add Pn (.add Na Nt)) (.add Nn (.add Pa Pt)) (.add Ne1 Ne2)
  let pNnSym : CertRW [A, B, .eq (.add (.add Nn (.add Na Nt)) (.add Pe1 Pe2))
                                 (.add (.add Nn (.add Pa Pt)) (.add Ne1 Ne2))] :=
    certImpCong2R rfl rfl pNn (certEqSymm _ _)
  let pCSym : CertRW [C, .eq (.add (.add Nn (.add Pa Pt)) (.add Ne1 Ne2))
                             (.add (.add Pn (.add Na Nt)) (.add Ne1 Ne2))] :=
    certImpCongR rfl pC (certEqSymm _ _)
  let pCh : CertRW [A, B, C, .eq (.add (.add Nn (.add Na Nt)) (.add Pe1 Pe2))
                                 (.add (.add Pn (.add Na Nt)) (.add Ne1 Ne2))] :=
    certEqTransImp21R rfl rfl rfl pNnSym pCSym
  let pullR : CertRW [.eq (.add (.add Pn (.add Na Nt)) (.add Ne1 Ne2))
                          (.add (.add Na Nt) (.add Pn (.add Ne1 Ne2)))] :=
    certEqTransApply
      (certAddCongLeftApply (certAddCommAt Pn (.add Na Nt)) (.add Ne1 Ne2))
      (certAddAssocAt (.add Na Nt) Pn (.add Ne1 Ne2))
  let pullL : CertRW [.eq (.add (.add Na Nt) (.add Nn (.add Pe1 Pe2)))
                          (.add (.add Nn (.add Na Nt)) (.add Pe1 Pe2))] :=
    certEqTransApply
      (certEqSymmApply (certAddAssocAt (.add Na Nt) Nn (.add Pe1 Pe2)))
      (certAddCongLeftApply (certAddCommAt (.add Na Nt) Nn) (.add Pe1 Pe2))
  let pAligned : CertRW [A, B, C, .eq (.add (.add Na Nt) (.add Nn (.add Pe1 Pe2)))
                                      (.add (.add Na Nt) (.add Pn (.add Ne1 Ne2)))] :=
    certEqStepPost3R rfl rfl rfl (certEqStepPre3R rfl rfl rfl pullL pCh) pullR
  let can : CertRW [.neq (.add (.add Na Nt) (.add Nn (.add Pe1 Pe2)))
                         (.add (.add Na Nt) (.add Pn (.add Ne1 Ne2))),
                    .eq (.add Nn (.add Pe1 Pe2)) (.add Pn (.add Ne1 Ne2))] :=
    certAddCancelLeftAtR (.add Nn (.add Pe1 Pe2)) (.add Pn (.add Ne1 Ne2)) (.add Na Nt)
      (by decide) (by decide) (by decide)
  let pRes1 : CertRW [A, B, C, .eq (.add Nn (.add Pe1 Pe2)) (.add Pn (.add Ne1 Ne2))] :=
    certImpCong3R rfl rfl rfl pAligned can
  let pRes : CertRW [A, B, C, .eq (.add Pn (.add Ne1 Ne2)) (.add Nn (.add Pe1 Pe2))] :=
    certImpCong3R rfl rfl rfl pRes1 (certEqSymm _ _)
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certAllNumIntro 15 rfl
      (certAllNumIntro 16 rfl (certAllNumIntro 17 rfl (certAllNumIntro 18 rfl
        (certAllNumIntro 19 rfl (certPackOr4B rfl rfl rfl rfl pRes))))))))))

/-! ### 1C. Computable Ground PR Graph-Evaluation `CertRW` Generators -/

/-- Positive Cantor pair `posPairNat a b = cantorPair a b + 1` matching `signed_truth.py:11`
    (`pair(a, b) = succ(add(triangle(add(a, b)), b))`), powering `pack_list` & `address`! -/
def posPairNat (a b : Nat) : Nat := cantorPair a b + 1

/-- Ground PR graph specification for `trials(m) = m * (m + 1)^3` (`spectral_wild_test.py:16`). -/
abbrev trialsGraphSpecForm (m : Nat) : NNFForm :=
  .and (.eq (powTerm (m + 1) 3) (numTerm ((m + 1) ^ 3)))
       (.eq (.mul (numTerm m) (numTerm ((m + 1) ^ 3))) (numTerm (trialsNat m)))

theorem trialsGraphSpecForm_noShadowing (m : Nat) :
    noShadowingNNF [] [] (trialsGraphSpecForm m) = true := rfl

/-- **Certified Ground `trials` Graph Evaluation (`certEvalTrialsGraph`):**
    Computably builds a literal `CertRW` certifying `trials(m) = m * (m + 1)^3`! -/
def certEvalTrialsGraph (m : Nat) : CertRW [trialsGraphSpecForm m] :=
  certAndIntro rfl rfl noShadowSeq_nil (certEvalPow (m + 1) 3) (certEvalMul m ((m + 1) ^ 3))

/-- Ground PR graph specification for `word_count(m, n) = (2 * n + 1)^m` (`spectral_wild_test.py:49`). -/
abbrev wordCountGraphSpecForm (m n : Nat) : NNFForm :=
  .and (.eq (.succ (.mul (numTerm 2) (numTerm n))) (numTerm (2 * n + 1)))
       (.eq (powTerm (2 * n + 1) m) (numTerm (wordCountNat m n)))

theorem wordCountGraphSpecForm_noShadowing (m n : Nat) :
    noShadowingNNF [] [] (wordCountGraphSpecForm m n) = true := rfl

/-- **Certified Ground `word_count` Graph Evaluation (`certEvalWordCountGraph`):**
    Computably builds a literal `CertRW` certifying `word_count(m, n) = (2 * n + 1)^m`! -/
def certEvalWordCountGraph (m n : Nat) : CertRW [wordCountGraphSpecForm m n] :=
  certAndIntro rfl rfl noShadowSeq_nil
    (certSuccCongApply (certEvalMul 2 n)) (certEvalPow (2 * n + 1) m)

/-- Ground PR graph specification for positive Cantor pair `pair(a, b)` (`signed_truth.py:11`),
    the exact primitive underlying `pack_list` & `address` (`spectral_wild_test.py:66-67`). -/
abbrev posPairGraphSpecForm (a b : Nat) : NNFForm :=
  .and (.eq (cantorPairLhsTerm a b) (cantorPairRhsTerm (cantorPair a b)))
       (.eq (.succ (numTerm (cantorPair a b))) (numTerm (posPairNat a b)))

theorem posPairGraphSpecForm_noShadowing (a b : Nat) :
    noShadowingNNF [] [] (posPairGraphSpecForm a b) = true := rfl

/-- **Certified Ground Positive Cantor Pair Evaluation (`certEvalPosPairGraph`):**
    Computably builds a literal `CertRW` certifying `signed_truth.pair(a, b)`! -/
def certEvalPosPairGraph (a b : Nat) : CertRW [posPairGraphSpecForm a b] :=
  certAndIntro rfl rfl noShadowSeq_nil
    (certEvalCantorPair a b) (certEqRefl (numTerm (posPairNat a b)))

/-- Ground state formula for a `sum_words` bounded-recursion trace:
    after `i` signed steps, `(accPos i, accNeg i)` satisfies `accPos i + exactNeg i = accNeg i + exactPos i`. -/
abbrev sumWordsTraceState (accP accN exP exN : Nat → Nat) (i : Nat) : NNFForm :=
  .eq (.add (numTerm (accP i)) (numTerm (exN i)))
      (.add (numTerm (accN i)) (numTerm (exP i)))

theorem sumWordsTraceState_noShadowing (accP accN exP exN : Nat → Nat) (i : Nat) :
    noShadowingNNF [] [] (sumWordsTraceState accP accN exP exN i) = true := rfl

/-- **Certified Bounded-Recursion Trace of `sum_words` (`certEvalSumWordsTrace`):**
    Uses `PrimitiveRecursiveEvalRW.certPRBoundedRecChain` to assemble a literal `k`-step
    `CertRW` trace of `sum_words` from `0` to `k`, with exact linear `rwLen` bound! -/
def certEvalSumWordsTrace (accP accN exP exN : Nat → Nat)
    (hInv : ∀ i, accP i + exN i = accN i + exP i) (k : Nat) :
    CertRW [sumWordsTraceState accP accN exP exN k] :=
  let mkEq (i : Nat) : CertRW [sumWordsTraceState accP accN exP exN i] :=
    let pL := certEvalAdd (accP i) (exN i)
    let pR := certEvalAdd (accN i) (exP i)
    let pRCast : CertRW [.eq (numTerm (accP i + exN i))
                             (.add (numTerm (accN i)) (numTerm (exP i)))] :=
      certCast (by rw [hInv i]) (certEqSymmApply pR)
    certEqTransApply pL pRCast
  let step (i : Nat) :
      CertRW [dualNNF (sumWordsTraceState accP accN exP exN i),
              sumWordsTraceState accP accN exP exN (i + 1)] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inr hf) (noShadowSeq_pair rfl rfl) (mkEq (i + 1))
  certPRBoundedRecChain (sumWordsTraceState accP accN exP exN)
    (sumWordsTraceState_noShadowing accP accN exP exN) (mkEq 0) step k

/-! ## Part 2: `PREMISE_ID1_OPERATOR_TRANSLATION` — 2-Stage Positive Operator Translation & `CertRW` Elimination -/

/-- Single-stage inductive closure condition in `TargetCalculus.Form`:
    `Closed(Φ, X) := ∀ x, Φ(x, X) → x ∈ X`. -/
def idClosedForm (x X : Nat) (Φ : NNFForm) : Form :=
  .all x (.imp (nnfToForm Φ) (.mem (.var x) X))

/-- Single-stage inductive closure condition in `TargetCalculus.NNFForm`:
    `∀ x, dualNNF Φ ∨ x ∈ X`. -/
def idClosedNNF (x X : Nat) (Φ : NNFForm) : NNFForm :=
  .all x (.or (dualNNF Φ) (.mem (.var x) X))

/-- Exact `Π^1_1` translation of a single-stage inductive atom `I(Φ, t)` in `TargetCalculus.Form`:
    `∀ X, (∀ x, Φ(x, X) → x ∈ X) → t ∈ X`. -/
def idStageForm (x X : Nat) (Φ : NNFForm) (t : Term) : Form :=
  .allSet X (.imp (idClosedForm x X Φ) (.mem t X))

/-- Exact NNF translation of `idStageForm`:
    `∀ X, (∃ x, Φ ∧ x ∉ X) ∨ t ∈ X`. -/
def idStageNNF (x X : Nat) (Φ : NNFForm) (t : Term) : NNFForm :=
  .allSet X (.or (dualNNF (idClosedNNF x X Φ)) (.mem t X))

theorem noShadowingNNF_dual_eq (ns ss : List Nat) (f : NNFForm) :
    noShadowingNNF ns ss (dualNNF f) = noShadowingNNF ns ss f := by
  induction f generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, noShadowingNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, noShadowingNNF, ih]

theorem nnf_idClosedForm_pos (x X : Nat) (Φ : NNFForm) :
    nnf (idClosedForm x X Φ) .pos = idClosedNNF x X Φ := by
  simp only [idClosedForm, idClosedNNF, nnf]
  have h : nnf (nnfToForm Φ) .neg = dualNNF Φ := by
    rw [show Polarity.neg = Polarity.pos.flip from rfl, ← dualNNF_nnf, nnf_nnfToForm_pos]
  rw [h]

theorem nnf_idStageForm_pos (x X : Nat) (Φ : NNFForm) (t : Term) :
    nnf (idStageForm x X Φ t) .pos = idStageNNF x X Φ t := by
  simp only [idStageForm, idStageNNF, nnf]
  have h : nnf (idClosedForm x X Φ) .neg = dualNNF (idClosedNNF x X Φ) := by
    rw [show Polarity.neg = Polarity.pos.flip from rfl, ← dualNNF_nnf, nnf_idClosedForm_pos]
  rw [h]

/-- Exact `noShadowingNNF` preservation for `idClosedNNF`. -/
theorem idClosedNNF_noShadowing (x X : Nat) (Φ : NNFForm)
    (hΦ : noShadowingNNF [x] [X] Φ = true) :
    noShadowingNNF [] [X] (idClosedNNF x X Φ) = true := by
  simp only [idClosedNNF, noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
    Bool.true_and, Bool.and_true]
  rw [noShadowingNNF_dual_eq]
  exact hΦ

/-- Exact `noShadowingNNF` preservation for `idStageNNF` (`Π^1_1` translation of `I(Φ, t)`). -/
theorem idStageNNF_noShadowing (x X : Nat) (Φ : NNFForm) (t : Term)
    (hΦ : noShadowingNNF [x] [X] Φ = true) :
    noShadowingNNF [] [] (idStageNNF x X Φ t) = true := by
  simp only [idStageNNF, noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
    Bool.true_and, Bool.and_true]
  rw [noShadowingNNF_dual_eq]
  exact idClosedNNF_noShadowing x X Φ hΦ

/-- Exact Knaster–Tarski standard-model semantics of `idStageNNF` in `(ℕ, 𝒫(ℕ))`! -/
theorem idStageNNF_sound_iff (env : Env) (x X : Nat) (Φ : NNFForm) (t : Term) :
    holdsNNF env (idStageNNF x X Φ t) ↔
      ∀ S : Nat → Prop,
        (∀ n : Nat, holdsNNF (envUpdateNum (envUpdateSet env X S) x n) Φ → S n) →
        S (evalTerm env.1 t) := by
  simp only [idStageNNF, idClosedNNF, dualNNF, dualNNF_involutive, holdsNNF,
    envUpdateSet, envUpdateNum, updateSet, evalTerm, updateNum, ↓reduceIte]
  constructor
  · intro h S hClosed
    cases h S with
    | inl hex =>
      rcases hex with ⟨n, hPhi, hns⟩
      exact False.elim (hns (hClosed n hPhi))
    | inr hmem => exact hmem
  · intro h S
    cases Classical.em (S (evalTerm env.1 t)) with
    | inl hmem => exact Or.inr hmem
    | inr hnmem =>
      apply Or.inl
      cases Classical.em (∃ n, holdsNNF (updateNum env.1 x n, updateSet env.2 X S) Φ ∧ ¬ S n) with
      | inl hex => exact hex
      | inr hnex =>
        exfalso
        apply hnmem
        apply h S
        intro n hPhi
        cases Classical.em (S n) with
        | inl hs => exact hs
        | inr hns => exact False.elim (hnex ⟨n, hPhi, hns⟩)

/-- **Literal `TargetCalculus.RWProof` (`CertRW`) ID1 Induction / Elimination Rule (`certID1ElimRW`):**
    From ANY shadowing-free `pI : CertRW [idStageNNF x X Φ t]` (`⊢ ∀ X, Closed(Φ, X) → t ∈ X`)
    and ANY closure proof `pClosed : CertRW [idClosedNNF x U (substSetNNF X U Φ)]`
    (`⊢ ∀ x, Φ(x, U) → x ∈ U`), computably derives **`CertRW [.mem t U]`** (`⊢ t ∈ U`)
    with `checkDomain = true`! -/
def certID1ElimRW {x X U : Nat} {Φ : NNFForm} {t : Term}
    (hΦ : noShadowingNNF [x] [X] Φ = true)
    (hfree : freeForSetNNF X U Φ = true)
    (pI : CertRW [idStageNNF x X Φ t])
    (pClosed : CertRW [idClosedNNF x U (substSetNNF X U Φ)]) :
    CertRW [.mem t U] :=
  have hnsI : noShadowingNNF [] [] (idStageNNF x X Φ t) = true :=
    idStageNNF_noShadowing x X Φ t hΦ
  have hfreeBody : freeForSetNNF X U (.or (dualNNF (idClosedNNF x X Φ)) (.mem t X)) = true := by
    simp only [freeForSetNNF, freeForSetNNF_dualNNF, idClosedNNF, Bool.and_true]
    exact hfree
  let pInst : CertRW [substSetNNF X U (.or (dualNNF (idClosedNNF x X Φ)) (.mem t X))] :=
    certAllSetInst U hnsI hfreeBody pI
  have hSubEq : substSetNNF X U (.or (dualNNF (idClosedNNF x X Φ)) (.mem t X)) =
      .or (dualNNF (idClosedNNF x U (substSetNNF X U Φ))) (.mem t U) := by
    simp only [substSetNNF, ← substSetNNF_dualNNF, idClosedNNF, beq_self_eq_true, ↓reduceIte]
  let pOr : CertRW [.or (dualNNF (idClosedNNF x U (substSetNNF X U Φ))) (.mem t U)] :=
    certCast (congrArg (· :: []) hSubEq) pInst
  have hnsCl : noShadowingNNF [] [] (idClosedNNF x U (substSetNNF X U Φ)) = true := by
    simp only [idClosedNNF, noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_true]
    rw [noShadowingNNF_dual_eq, noShadowingNNF_substSetNNF]
    exact noShadowingNNF_mono (fun _ h => h) (fun _ h => by cases h) hΦ
  let pUnpack : CertRW [dualNNF (idClosedNNF x U (substSetNNF X U Φ)), .mem t U] :=
    certOrElim (noShadowing_dual hnsCl) rfl pOr
  certMP hnsCl rfl pUnpack pClosed

/-- **Literal `TargetCalculus.RWProof` (`CertRW`) ID1 Closure-Step Rule (`certID1ClosureStepRW`):**
    From `pClosed : CertRW [idClosedNNF x U Ψ]` (`⊢ ∀ x, Ψ(x, U) → x ∈ U`) and
    `pPrem : CertRW [substNNF x t Ψ]`, derives `CertRW [.mem t U]` in one instantiation + cut! -/
def certID1ClosureStepRW {x U : Nat} {Ψ : NNFForm} {t : Term}
    (hΨ : noShadowingNNF [x] [] Ψ = true)
    (hfree : freeForTermNNF x t Ψ = true)
    (pClosed : CertRW [idClosedNNF x U Ψ])
    (pPrem : CertRW [substNNF x t Ψ]) :
    CertRW [.mem t U] :=
  have hnsCl : noShadowingNNF [] [] (idClosedNNF x U Ψ) = true := by
    simp only [idClosedNNF, noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_true]
    rw [noShadowingNNF_dual_eq]; exact hΨ
  have hfreeBody : freeForTermNNF x t (.or (dualNNF Ψ) (.mem (.var x) U)) = true := by
    simp only [freeForTermNNF, freeForTermNNF_dualNNF, Bool.and_true]
    exact hfree
  let pInst : CertRW [substNNF x t (.or (dualNNF Ψ) (.mem (.var x) U))] :=
    certAllNumInst t hnsCl hfreeBody pClosed
  have hSubEq : substNNF x t (.or (dualNNF Ψ) (.mem (.var x) U)) =
      .or (dualNNF (substNNF x t Ψ)) (.mem t U) := by
    simp only [substNNF, substNNF_dualNNF, substTerm, beq_self_eq_true, ↓reduceIte]
  let pOr : CertRW [.or (dualNNF (substNNF x t Ψ)) (.mem t U)] :=
    certCast (congrArg (· :: []) hSubEq) pInst
  have hnsSub : noShadowingNNF [] [] (substNNF x t Ψ) = true := by
    rw [noShadowingNNF_substNNF]
    exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hΨ
  let pImp : CertRW [dualNNF (substNNF x t Ψ), .mem t U] :=
    certOrElim (noShadowing_dual hnsSub) rfl pOr
  certMP hnsSub rfl pImp pPrem

/-- Standard-model soundness of `certID1ElimRW` via `TargetCalculus.rwProof_sound_sequent`. -/
theorem certID1ElimRW_sound {x X U : Nat} {Φ : NNFForm} {t : Term}
    (hΦ : noShadowingNNF [x] [X] Φ = true) (hfree : freeForSetNNF X U Φ = true)
    (pI : CertRW [idStageNNF x X Φ t]) (pClosed : CertRW [idClosedNNF x U (substSetNNF X U Φ)])
    (env : Env) :
    env.2 U (evalTerm env.1 t) := by
  have h := rwProof_sound_sequent (certID1ElimRW hΦ hfree pI pClosed).1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-- Exact Stage-0 Least-Fixed-Point characterization in `TargetCalculus.Form`:
    `IsLFP(Φ0Y, Φ0Z, Y) := Closed(Φ0Y, Y) ∧ ∀ Z, Closed(Φ0Z, Z) → ∀ u, u ∈ Y → u ∈ Z`
    (where `Φ0Z = substSetNNF Y Z Φ0Y` has `Y ∉ freeSetVarsNNF Φ0Z`, uniquely pinning `Y = I_0`
    so `signed_truth.py:74`'s bipolar `y(0, b)` / `!y(0, b)` is completely determined!). -/
def isLfpAtForm (x0 u Y Z : Nat) (Φ0Y Φ0Z : NNFForm) : Form :=
  .and (idClosedForm x0 Y Φ0Y)
       (.allSet Z (.imp (idClosedForm x0 Z Φ0Z)
                        (.all u (.imp (.mem (.var u) Y) (.mem (.var u) Z)))))

/-- Exact NNF of `isLfpAtForm`. -/
def isLfpAtNNF (x0 u Y Z : Nat) (Φ0Y Φ0Z : NNFForm) : NNFForm :=
  .and (idClosedNNF x0 Y Φ0Y)
       (.allSet Z (.or (dualNNF (idClosedNNF x0 Z Φ0Z))
                       (.all u (.or (.nmem (.var u) Y) (.mem (.var u) Z)))))

theorem nnf_isLfpAtForm_pos (x0 u Y Z : Nat) (Φ0Y Φ0Z : NNFForm) :
    nnf (isLfpAtForm x0 u Y Z Φ0Y Φ0Z) .pos = isLfpAtNNF x0 u Y Z Φ0Y Φ0Z := by
  simp only [isLfpAtForm, isLfpAtNNF, nnf, nnf_idClosedForm_pos]
  have h : nnf (idClosedForm x0 Z Φ0Z) .neg = dualNNF (idClosedNNF x0 Z Φ0Z) := by
    rw [show Polarity.neg = Polarity.pos.flip from rfl, ← dualNNF_nnf, nnf_idClosedForm_pos]
  rw [h]

/-- **Exact 2-Stage Inductive Operator Translation (`("i", combined(first), numeral(1), d)` at
    `spectral_wild_test.py:79`) in `TargetCalculus.Form`:**
    `∀ Y, IsLFP(Φ0, Y) → ∀ X, Closed(Φ1(·, X, Y), X) → t ∈ X`. -/
def id1Stage2Form (x0 x1 u X Y Z : Nat) (Φ0Y Φ0Z Φ1 : NNFForm) (t : Term) : Form :=
  .allSet Y (.imp (isLfpAtForm x0 u Y Z Φ0Y Φ0Z) (idStageForm x1 X Φ1 t))

/-- Exact NNF of `id1Stage2Form`. -/
def id1Stage2NNF (x0 x1 u X Y Z : Nat) (Φ0Y Φ0Z Φ1 : NNFForm) (t : Term) : NNFForm :=
  .allSet Y (.or (dualNNF (isLfpAtNNF x0 u Y Z Φ0Y Φ0Z)) (idStageNNF x1 X Φ1 t))

theorem nnf_id1Stage2Form_pos (x0 x1 u X Y Z : Nat) (Φ0Y Φ0Z Φ1 : NNFForm) (t : Term) :
    nnf (id1Stage2Form x0 x1 u X Y Z Φ0Y Φ0Z Φ1 t) .pos =
      id1Stage2NNF x0 x1 u X Y Z Φ0Y Φ0Z Φ1 t := by
  simp only [id1Stage2Form, id1Stage2NNF, nnf, nnf_idStageForm_pos]
  have h : nnf (isLfpAtForm x0 u Y Z Φ0Y Φ0Z) .neg = dualNNF (isLfpAtNNF x0 u Y Z Φ0Y Φ0Z) := by
    rw [show Polarity.neg = Polarity.pos.flip from rfl, ← dualNNF_nnf, nnf_isLfpAtForm_pos]
  rw [h]

/-- Exact `noShadowingNNF` preservation for the 2-stage translation `id1Stage2NNF`! -/
theorem id1Stage2NNF_noShadowing (x0 x1 u X Y Z : Nat) (Φ0Y Φ0Z Φ1 : NNFForm) (t : Term)
    (hXY : X ≠ Y) (hZY : Z ≠ Y)
    (hΦ0Y : noShadowingNNF [x0] [Y] Φ0Y = true)
    (hΦ0Z : noShadowingNNF [x0] [Z, Y] Φ0Z = true)
    (hΦ1 : noShadowingNNF [x1] [X, Y] Φ1 = true) :
    noShadowingNNF [] [] (id1Stage2NNF x0 x1 u X Y Z Φ0Y Φ0Z Φ1 t) = true := by
  simp only [id1Stage2NNF, idStageNNF, idClosedNNF, isLfpAtNNF, noShadowingNNF,
    List.not_mem_nil, decide_false, Bool.not_false, Bool.true_and, Bool.and_true,
    Bool.and_eq_true, List.mem_singleton]
  rw [noShadowingNNF_dual_eq]
  simp only [noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
    Bool.true_and, Bool.and_true, Bool.and_eq_true, List.mem_singleton]
  refine ⟨⟨?_, ⟨by simp [hZY], ?_⟩⟩, ⟨by simp [hXY], ?_⟩⟩
  · rw [noShadowingNNF_dual_eq]; exact hΦ0Y
  · rw [noShadowingNNF_dual_eq]
    simp only [noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_true]
    rw [noShadowingNNF_dual_eq]; exact hΦ0Z
  · rw [noShadowingNNF_dual_eq]
    simp only [noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_true]
    rw [noShadowingNNF_dual_eq]; exact hΦ1

/-- **Literal `TargetCalculus.RWProof` (`CertRW`) 2-Stage ID1 Elimination Rule (`certID1Stage2ElimRW`):**
    Given:
    - `pI1 : CertRW [id1Stage2NNF x0 x1 u X Y Z Φ0Y Φ0Z Φ1 t]` (`⊢ I_1(t)`),
    - `pLfp : CertRW [isLfpAtNNF x0 u Y0 Z (substSetNNF Y Y0 Φ0Y) Φ0Z]` (`⊢ IsLFP(Φ0, Y0)`),
    - `pCl1 : CertRW [idClosedNNF x1 U (substSetNNF X U (substSetNNF Y Y0 Φ1))]` (`⊢ Closed(Φ1(·, U, Y0), U)`),
    computably derives **`CertRW [.mem t U]`** (`⊢ t ∈ U`) with `checkDomain = true`! -/
def certID1Stage2ElimRW {x0 x1 u X Y Z Y0 U : Nat} {Φ0Y Φ0Z Φ1 : NNFForm} {t : Term}
    (hXY : X ≠ Y) (hZY : Z ≠ Y) (hY0Z : Y0 ≠ Z) (hY0X : Y0 ≠ X)
    (hYNot0Z : Y ∉ freeSetVarsNNF Φ0Z)
    (hΦ0Y : noShadowingNNF [x0] [Y] Φ0Y = true)
    (hΦ0Z : noShadowingNNF [x0] [Z, Y] Φ0Z = true)
    (hΦ1 : noShadowingNNF [x1] [X, Y] Φ1 = true)
    (hfree0Y : freeForSetNNF Y Y0 Φ0Y = true)
    (hfree0Z : freeForSetNNF Y Y0 Φ0Z = true)
    (hfree1Y : freeForSetNNF Y Y0 Φ1 = true)
    (hfree1X : freeForSetNNF X U (substSetNNF Y Y0 Φ1) = true)
    (pI1 : CertRW [id1Stage2NNF x0 x1 u X Y Z Φ0Y Φ0Z Φ1 t])
    (pLfp : CertRW [isLfpAtNNF x0 u Y0 Z (substSetNNF Y Y0 Φ0Y) Φ0Z])
    (pCl1 : CertRW [idClosedNNF x1 U (substSetNNF X U (substSetNNF Y Y0 Φ1))]) :
    CertRW [.mem t U] :=
  have hnsI1 : noShadowingNNF [] [] (id1Stage2NNF x0 x1 u X Y Z Φ0Y Φ0Z Φ1 t) = true :=
    id1Stage2NNF_noShadowing x0 x1 u X Y Z Φ0Y Φ0Z Φ1 t hXY hZY hΦ0Y hΦ0Z hΦ1
  have hZYb : (Z == Y) = false := beq_false_of_ne hZY
  have hXYb : (X == Y) = false := beq_false_of_ne hXY
  have hZY0b : (Z != Y0) = true := bne_iff_ne.mpr (Ne.symm hY0Z)
  have hXY0b : (X != Y0) = true := bne_iff_ne.mpr (Ne.symm hY0X)
  have hfreeBody : freeForSetNNF Y Y0 (.or (dualNNF (isLfpAtNNF x0 u Y Z Φ0Y Φ0Z))
                                           (idStageNNF x1 X Φ1 t)) = true := by
    simp only [freeForSetNNF, freeForSetNNF_dualNNF, isLfpAtNNF, idStageNNF, idClosedNNF,
      hZYb, hXYb, Bool.false_or, Bool.and_true, Bool.and_eq_true]
    refine ⟨⟨hfree0Y, ?_⟩, ?_⟩
    · split
      · rfl
      · simp only [hZY0b, Bool.true_and]
        exact hfree0Z
    · split
      · rfl
      · simp only [hXY0b, Bool.true_and]
        exact hfree1Y
  let pInstY : CertRW [substSetNNF Y Y0 (.or (dualNNF (isLfpAtNNF x0 u Y Z Φ0Y Φ0Z))
                                             (idStageNNF x1 X Φ1 t))] :=
    certAllSetInst Y0 hnsI1 hfreeBody pI1
  have hSub0Z : substSetNNF Y Y0 Φ0Z = Φ0Z := substSetNNF_of_not_mem hYNot0Z
  have hSubLfp : substSetNNF Y Y0 (isLfpAtNNF x0 u Y Z Φ0Y Φ0Z) =
      isLfpAtNNF x0 u Y0 Z (substSetNNF Y Y0 Φ0Y) Φ0Z := by
    simp only [isLfpAtNNF, idClosedNNF, substSetNNF, ← substSetNNF_dualNNF, hSub0Z, hZYb,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have hSubSt1 : substSetNNF Y Y0 (idStageNNF x1 X Φ1 t) =
      idStageNNF x1 X (substSetNNF Y Y0 Φ1) t := by
    simp only [idStageNNF, idClosedNNF, substSetNNF, ← substSetNNF_dualNNF, hXYb,
      Bool.false_eq_true, ↓reduceIte]
  have hSubEq : substSetNNF Y Y0 (.or (dualNNF (isLfpAtNNF x0 u Y Z Φ0Y Φ0Z))
                                      (idStageNNF x1 X Φ1 t)) =
      .or (dualNNF (isLfpAtNNF x0 u Y0 Z (substSetNNF Y Y0 Φ0Y) Φ0Z))
          (idStageNNF x1 X (substSetNNF Y Y0 Φ1) t) := by
    simp only [substSetNNF, ← substSetNNF_dualNNF, hSubLfp, hSubSt1]
  let pOrY : CertRW [.or (dualNNF (isLfpAtNNF x0 u Y0 Z (substSetNNF Y Y0 Φ0Y) Φ0Z))
                         (idStageNNF x1 X (substSetNNF Y Y0 Φ1) t)] :=
    certCast (congrArg (· :: []) hSubEq) pInstY
  have hnsLfp : noShadowingNNF [] [] (isLfpAtNNF x0 u Y0 Z (substSetNNF Y Y0 Φ0Y) Φ0Z) = true := by
    simp only [isLfpAtNNF, idClosedNNF, noShadowingNNF, List.not_mem_nil, decide_false,
      Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [noShadowingNNF_dual_eq, noShadowingNNF_substSetNNF]
      exact noShadowingNNF_mono (fun _ h => h) (fun _ h => by cases h) hΦ0Y
    · rw [noShadowingNNF_dual_eq]
      simp only [noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
        Bool.true_and, Bool.and_true]
      rw [noShadowingNNF_dual_eq]
      exact noShadowingNNF_mono (fun _ h => h) (fun v hv => by simp at hv ⊢; exact Or.inl hv) hΦ0Z
  have hΦ1Sub : noShadowingNNF [x1] [X] (substSetNNF Y Y0 Φ1) = true := by
    rw [noShadowingNNF_substSetNNF]
    exact noShadowingNNF_mono (fun _ h => h) (fun v hv => by simp at hv ⊢; exact Or.inl hv) hΦ1
  have hnsStage1 : noShadowingNNF [] [] (idStageNNF x1 X (substSetNNF Y Y0 Φ1) t) = true :=
    idStageNNF_noShadowing x1 X (substSetNNF Y Y0 Φ1) t hΦ1Sub
  let pImpY : CertRW [dualNNF (isLfpAtNNF x0 u Y0 Z (substSetNNF Y Y0 Φ0Y) Φ0Z),
                      idStageNNF x1 X (substSetNNF Y Y0 Φ1) t] :=
    certOrElim (noShadowing_dual hnsLfp) hnsStage1 pOrY
  let pStage1 : CertRW [idStageNNF x1 X (substSetNNF Y Y0 Φ1) t] :=
    certMP hnsLfp hnsStage1 pImpY pLfp
  certID1ElimRW hΦ1Sub hfree1X pStage1 pCl1

/-- Standard-model soundness of `certID1Stage2ElimRW` via `TargetCalculus.rwProof_sound_sequent`. -/
theorem certID1Stage2ElimRW_sound {x0 x1 u X Y Z Y0 U : Nat} {Φ0Y Φ0Z Φ1 : NNFForm} {t : Term}
    (hXY : X ≠ Y) (hZY : Z ≠ Y) (hY0Z : Y0 ≠ Z) (hY0X : Y0 ≠ X)
    (hYNot0Z : Y ∉ freeSetVarsNNF Φ0Z)
    (hΦ0Y : noShadowingNNF [x0] [Y] Φ0Y = true)
    (hΦ0Z : noShadowingNNF [x0] [Z, Y] Φ0Z = true)
    (hΦ1 : noShadowingNNF [x1] [X, Y] Φ1 = true)
    (hfree0Y : freeForSetNNF Y Y0 Φ0Y = true)
    (hfree0Z : freeForSetNNF Y Y0 Φ0Z = true)
    (hfree1Y : freeForSetNNF Y Y0 Φ1 = true)
    (hfree1X : freeForSetNNF X U (substSetNNF Y Y0 Φ1) = true)
    (pI1 : CertRW [id1Stage2NNF x0 x1 u X Y Z Φ0Y Φ0Z Φ1 t])
    (pLfp : CertRW [isLfpAtNNF x0 u Y0 Z (substSetNNF Y Y0 Φ0Y) Φ0Z])
    (pCl1 : CertRW [idClosedNNF x1 U (substSetNNF X U (substSetNNF Y Y0 Φ1))])
    (env : Env) :
    env.2 U (evalTerm env.1 t) := by
  have h := rwProof_sound_sequent
    (certID1Stage2ElimRW hXY hZY hY0Z hY0X hYNot0Z hΦ0Y hΦ0Z hΦ1 hfree0Y hfree0Z hfree1Y hfree1X
      pI1 pLfp pCl1).1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-! ## Part 3: `PREMISE_WEIGHT_L1_NORM_BOUND` — Constructive Core & Literal `CertRW` Bridge -/

/-! ### 3A. 100%-Constructive Discrete Weight `L^1`-Norm & Signed Error Accumulation -/

/-- Exact magnitude `|dec(x)| = pospart(x) + negpart(x)` of a zigzag signed integer. -/
def absSignedNat (x : Nat) : Nat := pospartNat x + negpartNat x

theorem absSignedNat_sintNat_le (p n : Nat) : absSignedNat (sintNat p n) ≤ p + n := by
  unfold absSignedNat sintNat pospartNat negpartNat
  by_cases h : n ≤ p
  · simp only [h, ↓reduceIte]; split <;> split <;> omega
  · simp only [h, ↓reduceIte]; split <;> split <;> omega

theorem absSignedNat_sintNat_eq_of_zero_right (p : Nat) : absSignedNat (sintNat p 0) = p := by
  unfold absSignedNat sintNat pospartNat negpartNat
  simp only [Nat.zero_le, Nat.sub_zero, ↓reduceIte]
  split <;> split <;> omega

theorem absSignedNat_sintNat_eq_of_zero_left (n : Nat) : absSignedNat (sintNat 0 n) = n := by
  unfold absSignedNat sintNat pospartNat negpartNat
  by_cases h : n = 0
  · subst h; decide
  · simp only [show ¬ (n ≤ 0) by omega, Nat.sub_zero, ↓reduceIte]
    split <;> split <;> omega

/-- Exact triangle inequality for zigzag signed addition `saddNat`. -/
theorem absSignedNat_saddNat_le (x y : Nat) :
    absSignedNat (saddNat x y) ≤ absSignedNat x + absSignedNat y := by
  have h := absSignedNat_sintNat_le (pospartNat x + pospartNat y) (negpartNat x + negpartNat y)
  unfold absSignedNat at h ⊢
  unfold saddNat
  omega

/-- Exact multiplicativity `|dec(smul x y)| = |dec x| * |dec y|` for zigzag signed multiplication! -/
theorem absSignedNat_smulNat (x y : Nat) :
    absSignedNat (smulNat x y) = absSignedNat x * absSignedNat y := by
  unfold smulNat absSignedNat
  cases pospart_or_negpart_zero x with
  | inl hpx =>
    cases pospart_or_negpart_zero y with
    | inl hpy =>
      simp only [hpx, hpy, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      exact absSignedNat_sintNat_eq_of_zero_right (negpartNat x * negpartNat y)
    | inr hny =>
      simp only [hpx, hny, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      exact absSignedNat_sintNat_eq_of_zero_left (negpartNat x * pospartNat y)
  | inr hnx =>
    cases pospart_or_negpart_zero y with
    | inl hpy =>
      simp only [hnx, hpy, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      exact absSignedNat_sintNat_eq_of_zero_left (pospartNat x * negpartNat y)
    | inr hny =>
      simp only [hnx, hny, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
      exact absSignedNat_sintNat_eq_of_zero_right (pospartNat x * pospartNat y)

/-- Sum of nonnegative list entries. -/
def listSumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSumNat xs

/-- Product of nonnegative list entries. -/
def listProdNat : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProdNat xs

/-- Tensor-product `L^1`-norm sum over a list of coordinate-axis coefficient magnitudes. -/
def sumTensorAbs : List (List Nat) → Nat
  | [] => 1
  | axis :: rest => listSumNat axis * sumTensorAbs rest

/-- **Constructive Single-Step `|c| ≤ 8` Telescoping Bound (`listProd_le_pow8`):**
    Multiplying `k` factors each `≤ 8` stays `≤ 8 ^ k`! -/
theorem listProd_le_pow8 (cs : List Nat) (h : ∀ c ∈ cs, c ≤ 8) :
    listProdNat cs ≤ 8 ^ cs.length := by
  induction cs with
  | nil => simp [listProdNat]
  | cons c cs ih =>
    simp only [listProdNat, List.length_cons, Nat.pow_succ]
    have hc : c ≤ 8 := h c (List.mem_cons_self)
    have hrest : listProdNat cs ≤ 8 ^ cs.length :=
      ih (fun x hx => h x (List.mem_cons_of_mem c hx))
    have h1 : c * listProdNat cs ≤ 8 * listProdNat cs := Nat.mul_le_mul_right _ hc
    have h2 : 8 * listProdNat cs ≤ 8 * 8 ^ cs.length := Nat.mul_le_mul_left 8 hrest
    rw [Nat.mul_comm (8 ^ cs.length) 8]
    exact Nat.le_trans h1 h2

/-- **Constructive Coordinate-Axis Tensor `L^1` Bound (`sumTensorAbs_le_pow`):**
    If every axis `j < m` has `∑_l |coeff(n, h_j, l)| ≤ B` (e.g. `B = 8^n`), then the
    full `m`-axis product weight satisfies `∑_{w < (2n+1)^m} |weight(w)| ≤ B ^ m`! -/
theorem sumTensorAbs_le_pow (B : Nat) (axes : List (List Nat))
    (h : ∀ ax ∈ axes, listSumNat ax ≤ B) :
    sumTensorAbs axes ≤ B ^ axes.length := by
  induction axes with
  | nil => simp [sumTensorAbs]
  | cons ax rest ih =>
    simp only [sumTensorAbs, List.length_cons, Nat.pow_succ]
    have hax : listSumNat ax ≤ B := h ax List.mem_cons_self
    have hrest : sumTensorAbs rest ≤ B ^ rest.length :=
      ih (fun a ha => h a (List.mem_cons_of_mem ax ha))
    have h1 : listSumNat ax * sumTensorAbs rest ≤ B * sumTensorAbs rest :=
      Nat.mul_le_mul_right _ hax
    have h2 : B * sumTensorAbs rest ≤ B * B ^ rest.length := Nat.mul_le_mul_left B hrest
    rw [Nat.mul_comm (B ^ rest.length) B]
    exact Nat.le_trans h1 h2

/-- **Exact `±2` Dyadic Numerator Error Budget Identity (`Tree3D4C6TrialVariation.words` interface):**
    Even with `±2` dyadic numerator rounding error per word (`E ≤ 2 * 8^(m * d)`),
    `2 * (factor(k) * (2 * 8^(m * d))) = unit(m, d, precision(k, m, d))`, so the total
    scaled rounding perturbation is at most `unit / 2`! -/
theorem two_mul_factor_mul_two_eight_pow_eq_unit (k m d : Nat) :
    2 * (factorNat k * (2 * 8 ^ (m * d))) = unitNat m d (precisionNat k m d) := by
  have h := unitNat_eq_four_mul_factor_mul_eight_pow k m d
  have hEq : 2 * (factorNat k * (2 * 8 ^ (m * d))) = 4 * (factorNat k * 8 ^ (m * d)) := by
    rw [Nat.mul_left_comm (factorNat k) 2 (8 ^ (m * d)), ← Nat.mul_assoc 2 2]
  rw [hEq, h]

/-- **Constructive `±2` Dyadic Numerator Error Halving (`sumWords_dyadic_pm2_error_halving`):**
    Aligns directly with Astra's `Tree3D4C6TrialVariation.words` (`∑ |weight| ≤ 8^(m * d)`)
    and `±2` dyadic numerator error: if `Pe + Na ≤ Pa + Ne + 2 * E`, `E ≤ 8^(m * d)`, and
    `(Pa, Na)` passes `small` at `precision(k, m, d) = (k + 3) + m * d`, then the exact
    Fourier sum `(Pe, Ne)` still satisfies `2^k * (Pe - Ne) < unit` (strictly `< 1 / 2^k`)! -/
theorem sumWords_dyadic_pm2_error_halving {k m d Pe Ne Pa Na E : Nat}
    (hWordErr : Pe + Na ≤ Pa + Ne + 2 * E)
    (hL1 : E ≤ 8 ^ (m * d))
    (hPass : strictCmpNat (factorNat k) (unitNat m d (precisionNat k m d)) Pa Na) :
    strictCmpNat (2 ^ k) (unitNat m d (precisionNat k m d)) Pe Ne := by
  have hErr2 : Pe + Na ≤ Pa + Ne + 2 * 8 ^ (m * d) := Nat.le_trans hWordErr (by omega)
  have hTr := strictCmpNat_error_transfer hErr2 hPass
  have hBud := two_mul_factor_mul_two_eight_pow_eq_unit k m d
  unfold strictCmpNat at hTr ⊢
  unfold factorNat at hTr hBud
  rw [Nat.pow_succ] at hTr hBud
  have hP : 2 ^ k * 2 * Pe = 2 * (2 ^ k * Pe) := by rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
  have hN : 2 ^ k * 2 * Ne = 2 * (2 ^ k * Ne) := by rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
  rw [hP, hN] at hTr
  omega

/-- **Constructive Signed Word-Sum Error Accumulation (`sumWords_error_le_l1`):**
    Specialization for `±1` per-word rounding error (`Pe + Na ≤ Pa + Ne + E`, `E ≤ 8^(m * d)`). -/
theorem sumWords_error_le_l1 {k m n Pe Ne Pa Na E : Nat}
    (hWordErr : Pe + Na ≤ Pa + Ne + E)
    (hL1 : E ≤ 8 ^ (m * n))
    (hPass : strictCmpNat (factorNat k) (unitNat m n (precisionNat k m n)) Pa Na) :
    strictCmpNat (2 ^ k) (unitNat m n (precisionNat k m n)) Pe Ne :=
  strictSum_precision_error_halving (Nat.le_trans hWordErr (by omega)) hPass

/-! ### 3B. Universal Literal `CertRW` Laws for `PREMISE_WEIGHT_L1_NORM_BOUND` -/

/-- Law B4 (Single-step `|c| ≤ 8` multiplicative bound in PA):
    `∀ W B c s1 s2, W + s1 = B → c + s2 = 8 → ∃ w, W * c + w = B * 8`. -/
def weightStepBound8Form : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14
    (.or (.neq (.add (.var 10) (.var 13)) (.var 11))
      (.or (.neq (.add (.var 12) (.var 14)) (numTerm 8))
           (.ex 15 (.eq (.add (.mul (.var 10) (.var 12)) (.var 15))
                        (.mul (.var 11) (numTerm 8))))))))))

theorem weightStepBound8Form_noShadowing :
    noShadowingNNF [] [] weightStepBound8Form = true := rfl

/-- **Universal Literal `CertRW` Law B4 (`certWeightStepBound8RW`):**
    Proves `W ≤ B ∧ c ≤ 8 → W * c ≤ B * 8` universally in `TargetCalculus.RWProof`
    with explicit witness `w := W * s2 + s1 * 8`! -/
def certWeightStepBound8RW : CertRW [weightStepBound8Form] :=
  let W : Term := .var 10
  let B : Term := .var 11
  let c : Term := .var 12
  let s1 : Term := .var 13
  let s2 : Term := .var 14
  let c8 : Term := numTerm 8
  let w : Term := .add (.mul W s2) (.mul s1 c8)
  let H1 : NNFForm := .neq (.add W s1) B
  let H2 : NNFForm := .neq (.add c s2) c8
  -- From `H2` (`c + s2 = 8`): `W * (c + s2) = W * 8`, so `(W * c + W * s2) + s1 * 8 = W * 8 + s1 * 8`
  let q1 : CertRW [H2, .eq (.mul W (.add c s2)) (.mul W c8)] := certMulCongRight W (.add c s2) c8
  let q2 : CertRW [H2, .eq (.add (.mul W c) (.mul W s2)) (.mul W c8)] :=
    certEqStepPre rfl (certEqSymmApply (certMulLeftDistribAt W c s2)) q1
  let q3 : CertRW [H2, .eq (.add (.add (.mul W c) (.mul W s2)) (.mul s1 c8))
                           (.add (.mul W c8) (.mul s1 c8))] :=
    certImpCongR rfl q2 (certAddCongLeft _ _ (.mul s1 c8))
  -- From `H1` (`W + s1 = B`): `(W + s1) * 8 = B * 8`, so `W * 8 + s1 * 8 = B * 8`
  let p1 : CertRW [H1, .eq (.mul (.add W s1) c8) (.mul B c8)] := certMulCongLeft (.add W s1) B c8
  let p2 : CertRW [H1, .eq (.add (.mul W c8) (.mul s1 c8)) (.mul B c8)] :=
    certEqStepPre rfl (certEqSymmApply (certMulRightDistribAtR W s1 c8 (by decide) (by decide) (by decide))) p1
  -- Chain `q3` and `p2`: `[H2, H1, (W * c + W * s2) + s1 * 8 = B * 8]`
  let ch : CertRW [H2, H1, .eq (.add (.add (.mul W c) (.mul W s2)) (.mul s1 c8)) (.mul B c8)] :=
    certEqTransImp2R rfl rfl q3 p2
  let chOrd : CertRW [H1, H2, .eq (.add (.add (.mul W c) (.mul W s2)) (.mul s1 c8)) (.mul B c8)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) ch
  -- Reassociate LHS: `W * c + (W * s2 + s1 * 8) = (W * c + W * s2) + s1 * 8`
  let pWit : CertRW [H1, H2, .eq (.add (.mul W c) w) (.mul B c8)] :=
    certEqStepPre2R rfl rfl (certEqSymmApply (certAddAssocAt (.mul W c) (.mul W s2) (.mul s1 c8))) chOrd
  let bodyEx : NNFForm := .eq (.add (.mul W c) (.var 15)) (.mul B c8)
  let pCast : CertRW [H1, H2, substNNF 15 w bodyEx] :=
    certCast (by simp [bodyEx, W, B, c, s1, s2, c8, w, substNNF, substTerm, numeral]) pWit
  let pEx : CertRW [H1, H2, .ex 15 bodyEx] :=
    certExInThirdR w rfl rfl rfl (by simp [bodyEx, freeForTermNNF]) pCast
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certPackOr3R rfl rfl rfl pEx)))))

/-- Law B5 (Additive signed rounding-error accumulation across `sum_words`):
    `∀ Pe1 Ne1 Pa1 Na1 E1 Pe2 Ne2 Pa2 Na2 E2 s1 s2,`
    `((Pe1 + Na1) + s1 = (Pa1 + Ne1) + E1) → ((Pe2 + Na2) + s2 = (Pa2 + Ne2) + E2) →`
    `∃ w, ((Pe1 + Pe2) + (Na1 + Na2)) + w = ((Pa1 + Pa2) + (Ne1 + Ne2)) + (E1 + E2)`. -/
def signedErrorSumStepForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14 (.all 15 (.all 16 (.all 17 (.all 18 (.all 19
    (.all 20 (.all 21
      (.or (.neq (.add (.add (.var 10) (.var 13)) (.var 20))
                 (.add (.add (.var 12) (.var 11)) (.var 14)))
        (.or (.neq (.add (.add (.var 15) (.var 18)) (.var 21))
                   (.add (.add (.var 17) (.var 16)) (.var 19)))
             (.ex 22 (.eq (.add (.add (.add (.var 10) (.var 15)) (.add (.var 13) (.var 18))) (.var 22))
                          (.add (.add (.add (.var 12) (.var 17)) (.add (.var 11) (.var 16)))
                                (.add (.var 14) (.var 19))))))))))))))))))

theorem signedErrorSumStepForm_noShadowing :
    noShadowingNNF [] [] signedErrorSumStepForm = true := rfl

/-- **Universal Literal `CertRW` Law B5 (`certSignedErrorSumStepRW`):**
    Proves additive signed rounding-error accumulation across `sum_words` with witness `w := s1 + s2`! -/
def certSignedErrorSumStepRW : CertRW [signedErrorSumStepForm] :=
  let Pe1 : Term := .var 10
  let Ne1 : Term := .var 11
  let Pa1 : Term := .var 12
  let Na1 : Term := .var 13
  let E1 : Term := .var 14
  let Pe2 : Term := .var 15
  let Ne2 : Term := .var 16
  let Pa2 : Term := .var 17
  let Na2 : Term := .var 18
  let E2 : Term := .var 19
  let s1 : Term := .var 20
  let s2 : Term := .var 21
  let w : Term := .add s1 s2
  let L1 : Term := .add Pe1 Na1
  let R1 : Term := .add Pa1 Ne1
  let L2 : Term := .add Pe2 Na2
  let R2 : Term := .add Pa2 Ne2
  let H1 : NNFForm := .neq (.add L1 s1) (.add R1 E1)
  let H2 : NNFForm := .neq (.add L2 s2) (.add R2 E2)
  -- Sum `H1` and `H2`: `(L1 + s1) + (L2 + s2) = (R1 + E1) + (R2 + E2)`
  let p1 : CertRW [H1, .eq (.add (.add L1 s1) (.add L2 s2)) (.add (.add R1 E1) (.add L2 s2))] :=
    certAddCongLeft (.add L1 s1) (.add R1 E1) (.add L2 s2)
  let p2 : CertRW [H2, .eq (.add (.add R1 E1) (.add L2 s2)) (.add (.add R1 E1) (.add R2 E2))] :=
    certAddCongRight (.add R1 E1) (.add L2 s2) (.add R2 E2)
  let p12 : CertRW [H1, H2, .eq (.add (.add L1 s1) (.add L2 s2)) (.add (.add R1 E1) (.add R2 E2))] :=
    certEqTransImp2R rfl rfl p1 p2
  -- Interchange LHS & RHS via `certAddFourSwapAt`
  let eqL : CertRW [.eq (.add (.add (.add Pe1 Pe2) (.add Na1 Na2)) w)
                        (.add (.add L1 s1) (.add L2 s2))] :=
    certEqTransApply
      (certAddCongLeftApply (certAddFourSwapAt Pe1 Pe2 Na1 Na2) w)
      (certAddFourSwapAt L1 L2 s1 s2)
  let eqR : CertRW [.eq (.add (.add R1 E1) (.add R2 E2))
                        (.add (.add (.add Pa1 Pa2) (.add Ne1 Ne2)) (.add E1 E2))] :=
    certEqTransApply
      (certAddFourSwapAt R1 E1 R2 E2)
      (certAddCongLeftApply (certAddFourSwapAt Pa1 Ne1 Pa2 Ne2) (.add E1 E2))
  let pWit : CertRW [H1, H2, .eq (.add (.add (.add Pe1 Pe2) (.add Na1 Na2)) w)
                                 (.add (.add (.add Pa1 Pa2) (.add Ne1 Ne2)) (.add E1 E2))] :=
    certEqStepPost2R rfl rfl (certEqStepPre2R rfl rfl eqL p12) eqR
  let bodyEx : NNFForm :=
    .eq (.add (.add (.add Pe1 Pe2) (.add Na1 Na2)) (.var 22))
        (.add (.add (.add Pa1 Pa2) (.add Ne1 Ne2)) (.add E1 E2))
  let pCast : CertRW [H1, H2, substNNF 22 w bodyEx] :=
    certCast (by simp [bodyEx, Pe1, Ne1, Pa1, Na1, E1, Pe2, Ne2, Pa2, Na2, E2, s1, s2, w, substNNF, substTerm]) pWit
  let pEx : CertRW [H1, H2, .ex 22 bodyEx] :=
    certExInThirdR w rfl rfl rfl (by simp [bodyEx, freeForTermNNF]) pCast
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certAllNumIntro 15 rfl
      (certAllNumIntro 16 rfl (certAllNumIntro 17 rfl (certAllNumIntro 18 rfl
        (certAllNumIntro 19 rfl (certAllNumIntro 20 rfl (certAllNumIntro 21 rfl
          (certPackOr3R rfl rfl rfl pEx))))))))))))

/-- Law B6 (Monotone `L^1`-bound bridge directly into `certSignedErrorTransferRW`!):
    `∀ F Pe Ne Pa Na E B U s1 s2 s3,`
    `(Pe + Na) + s1 = (Pa + Ne) + E → E + s2 = B → F * Pa + S(s3) = U + F * Na →`
    `∃ w, F * Pe + S(w) = (U + F * B) + F * Ne`. -/
def errorMonotoneBridgeForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14 (.all 15 (.all 16 (.all 17 (.all 18 (.all 19 (.all 20
    (.or (.neq (.add (.add (.var 11) (.var 14)) (.var 18))
               (.add (.add (.var 13) (.var 12)) (.var 15)))
      (.or (.neq (.add (.var 15) (.var 19)) (.var 16))
        (.or (.neq (.add (.mul (.var 10) (.var 13)) (.succ (.var 20)))
                   (.add (.var 17) (.mul (.var 10) (.var 14))))
             (.ex 21 (.eq (.add (.mul (.var 10) (.var 11)) (.succ (.var 21)))
                          (.add (.add (.var 17) (.mul (.var 10) (.var 16)))
                                (.mul (.var 10) (.var 12))))))))))))))))))

theorem errorMonotoneBridgeForm_noShadowing :
    noShadowingNNF [] [] errorMonotoneBridgeForm = true := rfl

/-- **Universal Literal `CertRW` Law B6 (`certErrorMonotoneBridgeRW`):**
    Couples an `L^1` upper bound `E ≤ B` (such as `∑ |weight| ≤ 8^(m*n)`) directly into
    the strict-sum rounding-error transfer `F * Pe < (U + F * B) + F * Ne`, with witness
    `w := F * (s1 + s2) + s3`! -/
def certErrorMonotoneBridgeRW : CertRW [errorMonotoneBridgeForm] :=
  let F : Term := .var 10
  let Pe : Term := .var 11
  let Ne : Term := .var 12
  let Pa : Term := .var 13
  let Na : Term := .var 14
  let E : Term := .var 15
  let B : Term := .var 16
  let U : Term := .var 17
  let s1 : Term := .var 18
  let s2 : Term := .var 19
  let s3 : Term := .var 20
  let s12 : Term := .add s1 s2
  let ss3 : Term := .succ s3
  let FPe : Term := .mul F Pe
  let FNe : Term := .mul F Ne
  let FPa : Term := .mul F Pa
  let FNa : Term := .mul F Na
  let FB : Term := .mul F B
  let Fs12 : Term := .mul F s12
  let w : Term := .add Fs12 s3
  let H1 : NNFForm := .neq (.add (.add Pe Na) s1) (.add (.add Pa Ne) E)
  let H2 : NNFForm := .neq (.add E s2) B
  let H3 : NNFForm := .neq (.add FPa ss3) (.add U FNa)
  -- Step 1: Combine `H1` and `H2` into `[H1, H2, (Pe + Na) + (s1 + s2) = (Pa + Ne) + B]`
  let c1 : CertRW [H1, .eq (.add (.add (.add Pe Na) s1) s2) (.add (.add (.add Pa Ne) E) s2)] :=
    certAddCongLeft (.add (.add Pe Na) s1) (.add (.add Pa Ne) E) s2
  let c2 : CertRW [H2, .eq (.add (.add Pa Ne) (.add E s2)) (.add (.add Pa Ne) B)] :=
    certAddCongRight (.add Pa Ne) (.add E s2) B
  let c1' : CertRW [H1, .eq (.add (.add Pe Na) s12) (.add (.add Pa Ne) (.add E s2))] :=
    certEqStepPost rfl (certEqStepPre rfl (certEqSymmApply (certAddAssocAt (.add Pe Na) s1 s2)) c1)
      (certAddAssocAt (.add Pa Ne) E s2)
  let pErr : CertRW [H1, H2, .eq (.add (.add Pe Na) s12) (.add (.add Pa Ne) B)] :=
    certEqTransImp2R rfl rfl c1' c2
  -- Step 2: Multiply `pErr` by `F` and distribute!
  let pM1 : CertRW [H1, H2, .eq (.mul F (.add (.add Pe Na) s12)) (.mul F (.add (.add Pa Ne) B))] :=
    certImpCong2R rfl rfl pErr (certMulCongRight F _ _)
  let dL : CertRW [.eq (.add (.add FPe FNa) Fs12) (.mul F (.add (.add Pe Na) s12))] :=
    certEqTransApply
      (certAddCongLeftApply (certEqSymmApply (certMulLeftDistribAt F Pe Na)) Fs12)
      (certEqSymmApply (certMulLeftDistribAt F (.add Pe Na) s12))
  let dR : CertRW [.eq (.mul F (.add (.add Pa Ne) B)) (.add (.add FPa FNe) FB)] :=
    certEqTransApply
      (certMulLeftDistribAt F (.add Pa Ne) B)
      (certAddCongLeftApply (certMulLeftDistribAt F Pa Ne) FB)
  let pM2 : CertRW [H1, H2, .eq (.add (.add FPe FNa) Fs12) (.add (.add FPa FNe) FB)] :=
    certEqStepPost2R rfl rfl (certEqStepPre2R rfl rfl dL pM1) dR
  -- Step 3: Add `S(s3)` to both sides & rearrange RHS to `(FPa + S(s3)) + (FB + FNe)`
  let pM3 : CertRW [H1, H2, .eq (.add (.add (.add FPe FNa) Fs12) ss3)
                                (.add (.add (.add FPa FNe) FB) ss3)] :=
    certImpCong2R rfl rfl pM2 (certAddCongLeft _ _ ss3)
  let rA := certEqTransApply (certAddRightCommAt (.add FPa FNe) FB ss3)
    (certEqTransApply (certAddCongLeftApply (certAddRightCommAt FPa FNe ss3) FB)
      (certEqTransApply (certAddAssocAt (.add FPa ss3) FNe FB)
        (certAddCongRightApply (.add FPa ss3) (certAddCommAt FNe FB))))
  let pM3' : CertRW [H1, H2, .eq (.add (.add (.add FPe FNa) Fs12) ss3)
                                 (.add (.add FPa ss3) (.add FB FNe))] :=
    certEqStepPost2R rfl rfl pM3 rA
  -- Step 4: Chain with `H3` (`FPa + S(s3) = U + FNa`) -> `[H1, H2, H3, ...]`
  let q3 : CertRW [H3, .eq (.add (.add FPa ss3) (.add FB FNe))
                           (.add (.add U FNa) (.add FB FNe))] :=
    certAddCongLeft (.add FPa ss3) (.add U FNa) (.add FB FNe)
  let ch : CertRW [H1, H2, H3, .eq (.add (.add (.add FPe FNa) Fs12) ss3)
                                   (.add (.add U FNa) (.add FB FNe))] :=
    certEqTransImp21R rfl rfl rfl pM3' q3
  -- Step 5: Align LHS to `FNa + (FPe + S(Fs12 + s3))` and RHS to `FNa + ((U + FB) + FNe)`
  let lhsEq : CertRW [.eq (.add FNa (.add FPe (.succ w)))
                          (.add (.add (.add FPe FNa) Fs12) ss3)] :=
    certEqTransApply
      (certAddCongRightApply FNa (certAddCongRightApply FPe (certEqSymmApply (certAddSuccS Fs12 s3))))
      (certEqTransApply (certEqSymmApply (certAddAssocAt FNa FPe (.add Fs12 ss3)))
        (certEqTransApply (certAddCongLeftApply (certAddCommAt FNa FPe) (.add Fs12 ss3))
          (certEqSymmApply (certAddAssocAt (.add FPe FNa) Fs12 ss3))))
  let rhsEq : CertRW [.eq (.add (.add U FNa) (.add FB FNe))
                          (.add FNa (.add (.add U FB) FNe))] :=
    certEqTransApply (certAddFourSwapAt U FNa FB FNe)
      (certEqTransApply (certEqSymmApply (certAddAssocAt (.add U FB) FNa FNe))
        (certEqTransApply (certAddCongLeftApply (certAddCommAt (.add U FB) FNa) FNe)
          (certAddAssocAt FNa (.add U FB) FNe)))
  let aligned : CertRW [H1, H2, H3, .eq (.add FNa (.add FPe (.succ w)))
                                        (.add FNa (.add (.add U FB) FNe))] :=
    certEqStepPost3R rfl rfl rfl (certEqStepPre3R rfl rfl rfl lhsEq ch) rhsEq
  -- Step 6: Cancel `FNa`!
  let can : CertRW [.neq (.add FNa (.add FPe (.succ w))) (.add FNa (.add (.add U FB) FNe)),
                    .eq (.add FPe (.succ w)) (.add (.add U FB) FNe)] :=
    certAddCancelLeftAtR (.add FPe (.succ w)) (.add (.add U FB) FNe) FNa
      (by decide) (by decide) (by decide)
  let pWit : CertRW [H1, H2, H3, .eq (.add FPe (.succ w)) (.add (.add U FB) FNe)] :=
    certImpCong3R rfl rfl rfl aligned can
  let bodyEx : NNFForm := .eq (.add FPe (.succ (.var 21))) (.add (.add U FB) FNe)
  let pCast : CertRW [H1, H2, H3, substNNF 21 w bodyEx] :=
    certCast (by simp [bodyEx, F, Pe, Ne, B, U, s1, s2, s3, s12, FPe, FNe, FB, Fs12, w, substNNF, substTerm]) pWit
  let pEx : CertRW [H1, H2, H3, .ex 21 bodyEx] :=
    certExInFourthB w rfl rfl rfl rfl (by simp [bodyEx, freeForTermNNF]) pCast
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certAllNumIntro 15 rfl
      (certAllNumIntro 16 rfl (certAllNumIntro 17 rfl (certAllNumIntro 18 rfl
        (certAllNumIntro 19 rfl (certAllNumIntro 20 rfl
          (certPackOr4B rfl rfl rfl rfl pEx)))))))))))

/-! ### 3C. Computable `k`-Step `L^1` Telescoping `CertRW` Generator -/

/-- Ground specification for `k`-step `|c| ≤ 8` telescoping:
    `powTerm 8 cs.length = 8 ^ cs.length ∧ listProdNat cs ≤ 8 ^ cs.length`. -/
abbrev weightL1TelescopingSpecForm (cs : List Nat) : NNFForm :=
  .and (.eq (powTerm 8 cs.length) (numTerm (8 ^ cs.length)))
       (leWitnessForm (listProdNat cs) (8 ^ cs.length))

theorem weightL1TelescopingSpecForm_noShadowing (cs : List Nat) :
    noShadowingNNF [] [] (weightL1TelescopingSpecForm cs) = true := rfl

/-- **Certified Ground `k`-Step `|c| ≤ 8` Telescoping (`certEvalWeightL1Telescoping`):**
    For ANY coefficient-magnitude list `cs` with `∀ c ∈ cs, c ≤ 8`, computably builds a
    literal `CertRW` certifying `8 ^ cs.length` and `listProdNat cs ≤ 8 ^ cs.length`! -/
def certEvalWeightL1Telescoping (cs : List Nat) (h : ∀ c ∈ cs, c ≤ 8) :
    CertRW [weightL1TelescopingSpecForm cs] :=
  certAndIntro rfl rfl noShadowSeq_nil
    (certEvalPow 8 cs.length)
    (certEvalLe (listProdNat cs) (8 ^ cs.length) (listProd_le_pow8 cs h))

/-! ### 3D. Master Conjoined 6-Law Bridge Certificate (`certR2C6GraphAndL1BridgeFull`) & `rwLen < tower 5` -/

/-- Master conjunction of all 6 universally quantified PR-graph, fold-step & weight-`L^1` PA laws. -/
def r2C6GraphAndL1BridgeFullForm : NNFForm :=
  .and trialsGraphUnfoldForm
    (.and precisionGraphUnfoldForm
      (.and sumWordsFoldStepForm
        (.and weightStepBound8Form
          (.and signedErrorSumStepForm errorMonotoneBridgeForm))))

theorem r2C6GraphAndL1BridgeFullForm_noShadowing :
    noShadowingNNF [] [] r2C6GraphAndL1BridgeFullForm = true := rfl

/-- **Master Conjoined Literal `CertRW` Bridge (`certR2C6GraphAndL1BridgeFull`):**
    Packs all 6 universal PR-graph & weight-`L^1` bridge PA laws into a single
    `checkDomain`-certified, zero-shadowing `TargetCalculus.RWProof`! -/
def certR2C6GraphAndL1BridgeFull : CertRW [r2C6GraphAndL1BridgeFullForm] :=
  certAndIntro rfl rfl noShadowSeq_nil certTrialsGraphUnfoldRW
    (certAndIntro rfl rfl noShadowSeq_nil certPrecisionGraphUnfoldRW
      (certAndIntro rfl rfl noShadowSeq_nil certSumWordsFoldStepRW
        (certAndIntro rfl rfl noShadowSeq_nil certWeightStepBound8RW
          (certAndIntro rfl rfl noShadowSeq_nil certSignedErrorSumStepRW
            certErrorMonotoneBridgeRW))))

theorem certR2C6GraphAndL1BridgeFull_checkDomain :
    checkDomain certR2C6GraphAndL1BridgeFull.1 :=
  certR2C6GraphAndL1BridgeFull.2

/-- Standard-model soundness of `certR2C6GraphAndL1BridgeFull` via `rwProof_sound_sequent`. -/
theorem certR2C6GraphAndL1BridgeFull_sound (env : Env) :
    holdsNNF env r2C6GraphAndL1BridgeFullForm := by
  have h := rwProof_sound_sequent certR2C6GraphAndL1BridgeFull.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-- Direct extraction of all 6 standard `Nat` bridge laws from the kernel-checked `RWProof`! -/
theorem certR2C6GraphAndL1BridgeFull_extract_laws (env : Env) :
    (∀ m m1 q1 q2 y : Nat, m1 = m + 1 → q1 = m1 * m1 → q2 = q1 * m1 → y = m * q2 →
      y = m * (((m + 1) * (m + 1)) * (m + 1))) ∧
    (∀ k m n a b y : Nat, a = k + 3 → b = m * n → y = a + b → y = (k + 3) + m * n) ∧
    (∀ Pa Na Pt Nt Pn Nn Pe1 Ne1 Pe2 Ne2 : Nat,
      Pa + Ne1 = Na + Pe1 → Pt + Ne2 = Nt + Pe2 → Pn + (Na + Nt) = Nn + (Pa + Pt) →
      Pn + (Ne1 + Ne2) = Nn + (Pe1 + Pe2)) ∧
    (∀ W B c s1 s2 : Nat, W + s1 = B → c + s2 = 8 → ∃ w : Nat, W * c + w = B * 8) ∧
    (∀ Pe1 Ne1 Pa1 Na1 E1 Pe2 Ne2 Pa2 Na2 E2 s1 s2 : Nat,
      (Pe1 + Na1) + s1 = (Pa1 + Ne1) + E1 → (Pe2 + Na2) + s2 = (Pa2 + Ne2) + E2 →
      ∃ w : Nat, ((Pe1 + Pe2) + (Na1 + Na2)) + w = ((Pa1 + Pa2) + (Ne1 + Ne2)) + (E1 + E2)) ∧
    (∀ F Pe Ne Pa Na E B U s1 s2 s3 : Nat,
      (Pe + Na) + s1 = (Pa + Ne) + E → E + s2 = B → F * Pa + (s3 + 1) = U + F * Na →
      ∃ w : Nat, F * Pe + (w + 1) = (U + F * B) + F * Ne) := by
  have h := certR2C6GraphAndL1BridgeFull_sound env
  simp only [r2C6GraphAndL1BridgeFullForm, trialsGraphUnfoldForm, precisionGraphUnfoldForm,
    sumWordsFoldStepForm, weightStepBound8Form, signedErrorSumStepForm, errorMonotoneBridgeForm,
    precTerm, numTerm, numeral, holdsNNF, evalTerm, envUpdateNum, updateNum, ↓reduceIte,
    show (10 : Nat) ≠ 11 by decide, show (10 : Nat) ≠ 12 by decide, show (10 : Nat) ≠ 13 by decide,
    show (10 : Nat) ≠ 14 by decide, show (10 : Nat) ≠ 15 by decide, show (10 : Nat) ≠ 16 by decide,
    show (10 : Nat) ≠ 17 by decide, show (10 : Nat) ≠ 18 by decide, show (10 : Nat) ≠ 19 by decide,
    show (10 : Nat) ≠ 20 by decide, show (10 : Nat) ≠ 21 by decide, show (10 : Nat) ≠ 22 by decide,
    show (11 : Nat) ≠ 12 by decide, show (11 : Nat) ≠ 13 by decide, show (11 : Nat) ≠ 14 by decide,
    show (11 : Nat) ≠ 15 by decide, show (11 : Nat) ≠ 16 by decide, show (11 : Nat) ≠ 17 by decide,
    show (11 : Nat) ≠ 18 by decide, show (11 : Nat) ≠ 19 by decide, show (11 : Nat) ≠ 20 by decide,
    show (11 : Nat) ≠ 21 by decide, show (11 : Nat) ≠ 22 by decide,
    show (12 : Nat) ≠ 13 by decide, show (12 : Nat) ≠ 14 by decide, show (12 : Nat) ≠ 15 by decide,
    show (12 : Nat) ≠ 16 by decide, show (12 : Nat) ≠ 17 by decide, show (12 : Nat) ≠ 18 by decide,
    show (12 : Nat) ≠ 19 by decide, show (12 : Nat) ≠ 20 by decide, show (12 : Nat) ≠ 21 by decide,
    show (12 : Nat) ≠ 22 by decide,
    show (13 : Nat) ≠ 14 by decide, show (13 : Nat) ≠ 15 by decide, show (13 : Nat) ≠ 16 by decide,
    show (13 : Nat) ≠ 17 by decide, show (13 : Nat) ≠ 18 by decide, show (13 : Nat) ≠ 19 by decide,
    show (13 : Nat) ≠ 20 by decide, show (13 : Nat) ≠ 21 by decide, show (13 : Nat) ≠ 22 by decide,
    show (14 : Nat) ≠ 15 by decide, show (14 : Nat) ≠ 16 by decide, show (14 : Nat) ≠ 17 by decide,
    show (14 : Nat) ≠ 18 by decide, show (14 : Nat) ≠ 19 by decide, show (14 : Nat) ≠ 20 by decide,
    show (14 : Nat) ≠ 21 by decide, show (14 : Nat) ≠ 22 by decide,
    show (15 : Nat) ≠ 16 by decide, show (15 : Nat) ≠ 17 by decide, show (15 : Nat) ≠ 18 by decide,
    show (15 : Nat) ≠ 19 by decide, show (15 : Nat) ≠ 20 by decide, show (15 : Nat) ≠ 21 by decide,
    show (15 : Nat) ≠ 22 by decide,
    show (16 : Nat) ≠ 17 by decide, show (16 : Nat) ≠ 18 by decide, show (16 : Nat) ≠ 19 by decide,
    show (16 : Nat) ≠ 20 by decide, show (16 : Nat) ≠ 21 by decide, show (16 : Nat) ≠ 22 by decide,
    show (17 : Nat) ≠ 18 by decide, show (17 : Nat) ≠ 19 by decide, show (17 : Nat) ≠ 20 by decide,
    show (17 : Nat) ≠ 21 by decide, show (17 : Nat) ≠ 22 by decide,
    show (18 : Nat) ≠ 19 by decide, show (18 : Nat) ≠ 20 by decide, show (18 : Nat) ≠ 21 by decide,
    show (18 : Nat) ≠ 22 by decide,
    show (19 : Nat) ≠ 20 by decide, show (19 : Nat) ≠ 21 by decide, show (19 : Nat) ≠ 22 by decide,
    show (20 : Nat) ≠ 21 by decide] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m m1 q1 q2 y e1 e2 e3 e4
    rcases h1 m m1 q1 q2 y with n1 | n2 | n3 | n4 | eq
    · exact False.elim (n1 e1)
    · exact False.elim (n2 e2)
    · exact False.elim (n3 e3)
    · exact False.elim (n4 e4)
    · exact eq
  · intro k m n a b y e1 e2 e3
    rcases h2 k m n a b y with n1 | n2 | n3 | eq
    · exact False.elim (n1 e1)
    · exact False.elim (n2 e2)
    · exact False.elim (n3 e3)
    · exact eq
  · intro Pa Na Pt Nt Pn Nn Pe1 Ne1 Pe2 Ne2 e1 e2 e3
    rcases h3 Pa Na Pt Nt Pn Nn Pe1 Ne1 Pe2 Ne2 with n1 | n2 | n3 | eq
    · exact False.elim (n1 e1)
    · exact False.elim (n2 e2)
    · exact False.elim (n3 e3)
    · exact eq
  · intro W B c s1 s2 e1 e2
    rcases h4 W B c s1 s2 with n1 | n2 | hex
    · exact False.elim (n1 e1)
    · exact False.elim (n2 e2)
    · exact hex
  · intro Pe1 Ne1 Pa1 Na1 E1 Pe2 Ne2 Pa2 Na2 E2 s1 s2 e1 e2
    rcases h5 Pe1 Ne1 Pa1 Na1 E1 Pe2 Ne2 Pa2 Na2 E2 s1 s2 with n1 | n2 | hex
    · exact False.elim (n1 e1)
    · exact False.elim (n2 e2)
    · exact hex
  · intro F Pe Ne Pa Na E B U s1 s2 s3 e1 e2 e3
    rcases h6 F Pe Ne Pa Na E B U s1 s2 s3 with n1 | n2 | n3 | hex
    · exact False.elim (n1 e1)
    · exact False.elim (n2 e2)
    · exact False.elim (n3 e3)
    · exact hex

/-! ### 3E. Constructive `rwLen` Upper Bounds (`< 2^27 < tower 5 < tower 1000`) -/

private theorem certCast_lt_b {Γ Δ : List NNFForm} (h : Γ = Δ) {p : CertRW Γ} {B : Nat}
    (hp : rwLen p.1 < B) : rwLen (certCast h p).1 < B := by
  rw [certCast_rwLen]; exact hp

private theorem certWk_lt_b {Γ Δ : List NNFForm} (hsub : ∀ f, f ∈ Γ → f ∈ Δ)
    (hns : noShadowSeq Δ) {p : CertRW Γ} {Bp C : Nat}
    (hp : rwLen p.1 < Bp) (hC : 2 + seqWidth Δ + Bp ≤ C) :
    rwLen (certWk hsub hns p).1 < C := by
  rw [certWk_rwLen]; omega

private theorem certCut_lt_b {Γ : List NNFForm} (A : NNFForm) (hns : noShadowSeq Γ)
    {p1 : CertRW (A :: Γ)} {p2 : CertRW (dualNNF A :: Γ)} {B1 B2 C : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2)
    (hC : 8 + 2 * seqWidth Γ + nnfLen A + B1 + B2 ≤ C) :
    rwLen (certCut A hns p1 p2).1 < C := by
  rw [certCut_rwLen]; omega

private theorem certAllNumIntro_lt_b (x : Nat) {φ : NNFForm}
    (hns : noShadowingNNF [] [] (.all x φ) = true) {p : CertRW [φ]} {B C : Nat}
    (hp : rwLen p.1 < B) (hC : 20 + 3 * x + 2 * nnfLen φ + B ≤ C) :
    rwLen (certAllNumIntro x hns p).1 < C := by
  rw [certAllNumIntro_rwLen]; simp only [nnfLen]; omega

private theorem certPackOr3R_lt_b {A B C : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    {p : CertRW [A, B, C]} {Bp D : Nat}
    (hp : rwLen p.1 < Bp)
    (hD : 80 + 16 * nnfLen A + 20 * nnfLen B + 20 * nnfLen C + Bp ≤ D) :
    rwLen (certPackOr3R hA hB hC p).1 < D := by
  unfold certPackOr3R; dsimp only
  simp only [certPackOr_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen, certWk_rwLen,
    seqWidth_two, seqWidth_three, nnfLen]
  omega

private theorem certPackOr4B_lt {A B C D : NNFForm}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true) (hD : noShadowingNNF [] [] D = true)
    {p : CertRW [A, B, C, D]} {Bp M : Nat}
    (hp : rwLen p.1 < Bp)
    (hM : 200 + 30 * nnfLen A + 30 * nnfLen B + 35 * nnfLen C + 35 * nnfLen D + Bp ≤ M) :
    rwLen (certPackOr4B hA hB hC hD p).1 < M := by
  unfold certPackOr4B; dsimp only
  have hCD : noShadowingNNF [] [] (.or C D) = true := by simp [noShadowingNNF, hC, hD]
  refine certPackOr3R_lt_b hA hB hCD (Bp := Bp + 40 + 8 * nnfLen A + 8 * nnfLen B + 10 * nnfLen C + 10 * nnfLen D) ?_ ?_
  · simp only [certWk_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen,
      seqWidth, List.map, groupWidth, List.foldl, List.length, nnfLen]
    omega
  · simp only [nnfLen]; omega

private theorem certPackOr5B_lt {A B C D E : NNFForm}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true) (hD : noShadowingNNF [] [] D = true)
    (hE : noShadowingNNF [] [] E = true)
    {p : CertRW [A, B, C, D, E]} {Bp M : Nat}
    (hp : rwLen p.1 < Bp)
    (hM : 400 + 50 * nnfLen A + 50 * nnfLen B + 50 * nnfLen C + 60 * nnfLen D + 60 * nnfLen E + Bp ≤ M) :
    rwLen (certPackOr5B hA hB hC hD hE p).1 < M := by
  unfold certPackOr5B; dsimp only
  have hDE : noShadowingNNF [] [] (.or D E) = true := by simp [noShadowingNNF, hD, hE]
  refine certPackOr4B_lt hA hB hC hDE (Bp := Bp + 60 + 10 * nnfLen A + 10 * nnfLen B + 10 * nnfLen C + 12 * nnfLen D + 12 * nnfLen E) ?_ ?_
  · simp only [certWk_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen,
      seqWidth, List.map, groupWidth, List.foldl, List.length, nnfLen]
    omega
  · simp only [nnfLen]; omega

private theorem certExInThirdR_lt_b {A B φ : NNFForm} {x : Nat} (w : Term)
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hEx : noShadowingNNF [] [] (.ex x φ) = true) (hfree : freeForTermNNF x w φ = true)
    {p : CertRW [A, B, substNNF x w φ]} {Bp C : Nat} (hp : rwLen p.1 < Bp)
    (hC : 40 + 2 * x + 2 * nnfLen A + 2 * nnfLen B + 2 * nnfLen φ + 2 * termLen w + Bp ≤ C) :
    rwLen (certExInThirdR w hA hB hEx hfree p).1 < C := by
  unfold certExInThirdR; dsimp only
  simp only [rwLen, strLen_Exists_b, certWk_rwLen, seqWidth_two, seqWidth_three, groupWidth_two, nnfLen]
  omega

private theorem certExInFourthB_lt {A B C φ : NNFForm} {x : Nat} (w : Term)
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true) (hEx : noShadowingNNF [] [] (.ex x φ) = true)
    (hfree : freeForTermNNF x w φ = true) {p : CertRW [A, B, C, substNNF x w φ]} {Bp M : Nat}
    (hp : rwLen p.1 < Bp)
    (hM : 50 + 2 * x + 2 * nnfLen A + 2 * nnfLen B + 2 * nnfLen C + 2 * nnfLen φ + 2 * termLen w + Bp ≤ M) :
    rwLen (certExInFourthB w hA hB hC hEx hfree p).1 < M := by
  unfold certExInFourthB; dsimp only
  simp only [rwLen, strLen_Exists_b, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length, nnfLen]
  omega

private theorem certEqTransApply_lt_b {r s t : Term}
    {p1 : CertRW [.eq r s]} {p2 : CertRW [.eq s t]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) :
    rwLen (certEqTransApply p1 p2).1 <
      80 + 10 * termLen r + 10 * termLen s + 10 * termLen t + B1 + B2 := by
  have h := certEqTransApply_rwLen_le p1 p2; omega

private theorem certEqSymmApply_lt_b {s t : Term} {p : CertRW [.eq s t]} {B : Nat}
    (h : rwLen p.1 < B) :
    rwLen (certEqSymmApply p).1 < 110 + 20 * termLen s + 12 * termLen t + B := by
  have hle := certEqSymmApply_rwLen_le_s p; omega

private theorem certAddCongRightApply_lt_b (u : Term) {s t : Term} {p : CertRW [.eq s t]} {B : Nat}
    (h : rwLen p.1 < B) :
    rwLen (certAddCongRightApply u p).1 < 150 + 26 * termLen s + 16 * termLen t + 26 * termLen u + B := by
  have hle := certAddCongRightApply_rwLen_le u p; omega

private theorem certAddCongLeftApply_lt_b {s t : Term} {p : CertRW [.eq s t]} {B : Nat}
    (h : rwLen p.1 < B) (u : Term) :
    rwLen (certAddCongLeftApply p u).1 < 150 + 26 * termLen s + 16 * termLen t + 26 * termLen u + B := by
  have hle := certAddCongLeftApply_rwLen_le p u; omega

private theorem certEqStepPre_lt_b {r s t : Term} {A : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    {pEq : CertRW [.eq r s]} {pImp : CertRW [A, .eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pEq.1 < B1) (h2 : rwLen pImp.1 < B2) :
    rwLen (certEqStepPre hA pEq pImp).1 <
      75 + 2 * nnfLen A + 10 * termLen r + 10 * termLen s + 10 * termLen t + B1 + B2 := by
  have hle := certEqStepPre_rwLen_le_s hA pEq pImp; omega

private theorem certEqStepPost_lt_b {r s t : Term} {A : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    {pImp : CertRW [A, .eq r s]} {pEq : CertRW [.eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pImp.1 < B1) (h2 : rwLen pEq.1 < B2) :
    rwLen (certEqStepPost hA pImp pEq).1 <
      85 + 2 * nnfLen A + 12 * termLen r + 12 * termLen s + 12 * termLen t + B1 + B2 := by
  have hle := certEqStepPost_rwLen_le_s hA pImp pEq; omega

private theorem certImpCongR_lt_b {A : NNFForm} {s t u v : Term}
    (hA : noShadowingNNF [] [] A = true)
    {p1 : CertRW [A, .eq s t]} {p2 : CertRW [.neq s t, .eq u v]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) :
    rwLen (certImpCongR hA p1 p2).1 <
      50 + 6 * nnfLen A + 6 * termLen s + 6 * termLen t + 6 * termLen u + 6 * termLen v + B1 + B2 := by
  unfold certImpCongR; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_two, nnfLen]
  omega

private theorem certImpCong2R_lt_b {A B : NNFForm} {s t u v : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    {p1 : CertRW [A, B, .eq s t]} {p2 : CertRW [.neq s t, .eq u v]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) :
    rwLen (certImpCong2R hA hB p1 p2).1 <
      80 + 8 * nnfLen A + 8 * nnfLen B + 8 * termLen s + 8 * termLen t + 8 * termLen u + 8 * termLen v + B1 + B2 := by
  unfold certImpCong2R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length, nnfLen]
  omega

private theorem certImpCong3R_lt_b {A B C : NNFForm} {s t u v : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    {p1 : CertRW [A, B, C, .eq s t]} {p2 : CertRW [.neq s t, .eq u v]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) :
    rwLen (certImpCong3R hA hB hC p1 p2).1 <
      100 + 8 * nnfLen A + 8 * nnfLen B + 8 * nnfLen C +
        8 * termLen s + 8 * termLen t + 8 * termLen u + 8 * termLen v + B1 + B2 := by
  unfold certImpCong3R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length, nnfLen]
  omega

private theorem certEqTransImp2R_lt_b {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    {p1 : CertRW [A, .eq r s]} {p2 : CertRW [B, .eq s t]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) :
    rwLen (certEqTransImp2R hA hB p1 p2).1 <
      200 + 8 * nnfLen A + 8 * nnfLen B + 20 * termLen r + 20 * termLen s + 20 * termLen t + B1 + B2 := by
  unfold certEqTransImp2R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at htr ⊢
  omega

private theorem certEqTransImp21R_lt_b {A B C : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    {p1 : CertRW [A, B, .eq r s]} {p2 : CertRW [C, .eq s t]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) :
    rwLen (certEqTransImp21R hA hB hC p1 p2).1 <
      250 + 10 * nnfLen A + 10 * nnfLen B + 10 * nnfLen C +
        24 * termLen r + 24 * termLen s + 24 * termLen t + B1 + B2 := by
  unfold certEqTransImp21R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at htr ⊢
  omega

private theorem certEqStepPre2R_lt_b {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    {pEq : CertRW [.eq r s]} {pImp : CertRW [A, B, .eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pEq.1 < B1) (h2 : rwLen pImp.1 < B2) :
    rwLen (certEqStepPre2R hA hB pEq pImp).1 <
      140 + 6 * nnfLen A + 6 * nnfLen B + 18 * termLen r + 18 * termLen s + 18 * termLen t + B1 + B2 := by
  unfold certEqStepPre2R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at htr ⊢
  omega

private theorem certEqStepPost2R_lt_b {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    {pImp : CertRW [A, B, .eq r s]} {pEq : CertRW [.eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pImp.1 < B1) (h2 : rwLen pEq.1 < B2) :
    rwLen (certEqStepPost2R hA hB pImp pEq).1 <
      140 + 6 * nnfLen A + 6 * nnfLen B + 18 * termLen r + 18 * termLen s + 18 * termLen t + B1 + B2 := by
  unfold certEqStepPost2R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at htr ⊢
  omega

private theorem certEqStepPre3R_lt_b {A B C : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    {pEq : CertRW [.eq r s]} {pImp : CertRW [A, B, C, .eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pEq.1 < B1) (h2 : rwLen pImp.1 < B2) :
    rwLen (certEqStepPre3R hA hB hC pEq pImp).1 <
      250 + 8 * nnfLen A + 8 * nnfLen B + 8 * nnfLen C +
        30 * termLen r + 30 * termLen s + 30 * termLen t + B1 + B2 := by
  unfold certEqStepPre3R; dsimp only
  have hMid : rwLen (certCut (.eq r s) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pEq)
      (certEqTrans r s t)).1 < 80 + 12 * termLen r + 12 * termLen s + 12 * termLen t + B1 := by
    simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_two]
    have htr := certEqTrans_rwLen_le r s t
    simp only [nnfLen] at htr ⊢
    omega
  have hMain := certImpCong3R_lt_b hA hB hC h2 hMid
  omega

private theorem certEqStepPost3R_lt_b {A B C : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    {pImp : CertRW [A, B, C, .eq r s]} {pEq : CertRW [.eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pImp.1 < B1) (h2 : rwLen pEq.1 < B2) :
    rwLen (certEqStepPost3R hA hB hC pImp pEq).1 <
      260 + 8 * nnfLen A + 8 * nnfLen B + 8 * nnfLen C +
        32 * termLen r + 32 * termLen s + 32 * termLen t + B1 + B2 := by
  unfold certEqStepPost3R; dsimp only
  let tr : CertRW [.neq r s, .neq s t, .eq r t] := certEqTrans r s t
  let trW : CertRW [.neq s t, .neq r s, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) tr
  let pEqW : CertRW [.eq s t, .neq r s, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pEq
  have hMid : rwLen (certCut (.eq s t) (noShadowSeq_pair rfl rfl) pEqW trW).1 <
      100 + 16 * termLen r + 16 * termLen s + 16 * termLen t + B2 := by
    simp only [trW, pEqW, tr, certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_two]
    have htr := certEqTrans_rwLen_le r s t
    simp only [nnfLen] at htr ⊢
    omega
  have hMain := certImpCong3R_lt_b hA hB hC h1 hMid
  change rwLen (certImpCong3R hA hB hC pImp (certCut (.eq s t) (noShadowSeq_pair rfl rfl) pEqW trW)).1 < _
  omega

private theorem certAddCommAt_lt_b (s t : Term) :
    rwLen (certAddCommAt s t).1 < 2 ^ 18 + 2000 + 300 * termLen s + 300 * termLen t := by
  have h1 := certAddCommAt_rwLen_le s t
  have h2 := certAddComm_rwLen_lt; omega

private theorem certAddAssocAt_lt_b (a b c : Term) :
    rwLen (certAddAssocAt a b c).1 < 2 ^ 16 + 6000 + 900 * termLen a + 900 * termLen b + 900 * termLen c := by
  have h1 := certAddAssocAt_rwLen_le a b c
  have h2 := certAddAssoc_rwLen_lt; omega

private theorem certMulLeftDistribAt_lt_b (a b c : Term) :
    rwLen (certMulLeftDistribAt a b c).1 <
      2 ^ 18 + 6000 + 900 * termLen a + 900 * termLen b + 900 * termLen c := by
  have h1 := certMulLeftDistribAt_rwLen_le a b c
  have h2 := certMulLeftDistrib_rwLen_lt; omega

private theorem certAddSuccS_lt_b (s t : Term) :
    rwLen (certAddSuccS s t).1 < 1201 + 280 * termLen s + 40 * termLen t := by
  have h := certAddSuccS_rwLen_le s t; omega

private theorem certAddCongLeft_lt_b (s t u : Term) :
    rwLen (certAddCongLeft s t u).1 < 91 + 18 * termLen s + 7 * termLen t + 18 * termLen u := by
  have h := certAddCongLeft_rwLen_le s t u; omega

private theorem certAddCongRight_lt_b (u s t : Term) :
    rwLen (certAddCongRight u s t).1 < 91 + 18 * termLen s + 7 * termLen t + 18 * termLen u := by
  have h := certAddCongRight_rwLen_le u s t; omega

private theorem certMulCongLeft_lt_b (s t u : Term) :
    rwLen (certMulCongLeft s t u).1 < 91 + 18 * termLen s + 7 * termLen t + 18 * termLen u := by
  have h := certMulCongLeft_rwLen_le s t u; omega

private theorem certMulCongRight_lt_b (u s t : Term) :
    rwLen (certMulCongRight u s t).1 < 91 + 18 * termLen s + 7 * termLen t + 18 * termLen u := by
  have h := certMulCongRight_rwLen_le u s t; omega

private theorem certEqSymm_lt_b (s t : Term) :
    rwLen (certEqSymm s t).1 < 90 + 18 * termLen s + 10 * termLen t := by
  have h := certEqSymm_rwLen_le s t; omega

private theorem certLitTaut_lt_b (f : NNFForm) (hf : isLiteralNNF f = true) :
    rwLen (certLitTaut f hf).1 < 14 + 3 * nnfLen f := by
  have h := certLitTaut_rwLen_le f hf; omega

private theorem certEqTrans_lt_b (r s t : Term) :
    rwLen (certEqTrans r s t).1 < 100 + 20 * termLen r + 20 * termLen s + 20 * termLen t := by
  have h := certEqTrans_rwLen_le r s t; omega

private theorem certAddRightCommAt_lt_b (a b c : Term)
    (ha : termLen a ≤ 90) (hb : termLen b ≤ 90) (hc : termLen c ≤ 90) :
    rwLen (certAddRightCommAt a b c).1 < 1050000 := by
  unfold certAddRightCommAt; dsimp only
  have h1 := certAddAssocAt_lt_b a b c
  have h2 := certAddCongRightApply_lt_b a (certAddCommAt_lt_b b c)
  have h3 := certEqSymmApply_lt_b (certAddAssocAt_lt_b a c b)
  have h23 := certEqTransApply_lt_b h2 h3
  have h123 := certEqTransApply_lt_b h1 h23
  simp only [termLen] at h123
  omega

private theorem certAddFourSwapAt_lt_b (a b c d : Term)
    (ha : termLen a ≤ 70) (hb : termLen b ≤ 70) (hc : termLen c ≤ 70) (hd : termLen d ≤ 70) :
    rwLen (certAddFourSwapAt a b c d).1 < 1800000 := by
  unfold certAddFourSwapAt; dsimp only
  have h1 := certEqSymmApply_lt_b (certAddAssocAt_lt_b (.add a b) c d)
  have h2 := certAddCongLeftApply_lt_b (certAddRightCommAt_lt_b a b c (by omega) (by omega) (by omega)) d
  have h3 := certAddAssocAt_lt_b (.add a c) b d
  have h23 := certEqTransApply_lt_b h2 h3
  have h123 := certEqTransApply_lt_b h1 h23
  simp only [termLen] at h123
  omega

private theorem max_le_k_b {x y k : Nat} (hx : x ≤ k) (hy : y ≤ k) : max x y ≤ k := by omega
private theorem le_max_r_of_b {x y k : Nat} (hy : k ≤ y) : k ≤ max x y := by omega
private theorem le_max_l_of_b {x y k : Nat} (hx : k ≤ x) : k ≤ max x y := by omega

private theorem certAllNumInstWithTaut_lt_b {x : Nat} {φ : NNFForm} {t : Term}
    (hns : noShadowingNNF [] [] (.all x φ) = true) (hfree : freeForTermNNF x t φ = true)
    {taut : CertRW [dualNNF (substNNF x t φ), substNNF x t φ]}
    {p : CertRW [.all x φ]} {Bt Bp : Nat}
    (htaut : rwLen taut.1 < Bt) (hp : rwLen p.1 < Bp) :
    rwLen (certAllNumInstWithTaut t hns hfree taut p).1 <
      30 + 2 * x + 4 * nnfLen (.all x φ) + 2 * nnfLen (dualNNF (.all x φ)) +
        4 * nnfLen (substNNF x t φ) + termLen t + Bt + Bp := by
  rw [certAllNumInstWithTaut_rwLen]; dsimp only [dualNNF]; omega

private theorem certOrElimLit_lt_b {a b : NNFForm}
    (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true)
    {p : CertRW [.or a b]} {B : Nat} (hp : rwLen p.1 < B) :
    rwLen (certOrElimLit ha hb p).1 < 64 + 10 * nnfLen a + 10 * nnfLen b + B := by
  have h := certOrElimLit_rwLen_le ha hb p; omega

private theorem certAllEqInst_lt_b {x : Nat} {l r : Term} {p : CertRW [.all x (.eq l r)]}
    (t : Term) {B : Nat} (hp : rwLen p.1 < B) :
    rwLen (certAllEqInst p t).1 <
      80 + 5 * x + 4 * termLen l + 4 * termLen r + 8 * termLen (substTerm x t l) +
        8 * termLen (substTerm x t r) + termLen t + B := by
  have h := certAllEqInst_rwLen_le_s p t; omega

private theorem certMulRightDistribAtR_lt_b (a b c : Term)
    (h1a : 1 ∉ termVars a) (h2a : 2 ∉ termVars a) (h2b : 2 ∉ termVars b)
    (ha : termLen a ≤ 35) (hb : termLen b ≤ 35) (hc : termLen c ≤ 35)
    (hma : maxVarTerm a ≤ 20) (hmb : maxVarTerm b ≤ 20) :
    rwLen (certMulRightDistribAtR a b c h1a h2a h2b).1 < 2 ^ 23 + 250000 := by
  unfold certMulRightDistribAtR certInst012Eq; dsimp only
  have h1a' : substTerm 1 b a = a := substTerm_of_not_mem h1a
  have h2a' : substTerm 2 c a = a := substTerm_of_not_mem h2a
  have h2b' : substTerm 2 c b = b := substTerm_of_not_mem h2b
  have h1a_v : ∀ z, substTerm 1 (.var z) a = a := fun _ => substTerm_of_not_mem h1a
  have h2a_v : ∀ z, substTerm 2 (.var z) a = a := fun _ => substTerm_of_not_mem h2a
  have h2b_v : ∀ z, substTerm 2 (.var z) b = b := fun _ => substTerm_of_not_mem h2b
  have ht0 : rwLen (certTautAll2EqS 1 2 rfl
      (substTerm 0 a (.mul (.add (.var 0) (.var 1)) (.var 2)))
      (substTerm 0 a (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))))).1 < 100000 := by
    refine Nat.lt_of_le_of_lt (certTautAll2EqS_rwLen_le _ _ _ _ _) ?_
    simp only [substTerm, maxNumVarNNF, maxVarTerm, termLen, h1a_v, h2a_v,
      show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    generalize hM1 : max 1 (max 2 (max (max (max (maxVarTerm a) 1) 2) (max (max (maxVarTerm a) 2) (max 1 2)))) = M1
    have hM1_ge2 : 2 ≤ M1 := by rw [← hM1]; exact le_max_r_of_b (le_max_l_of_b (Nat.le_refl 2))
    have hM1_le : M1 ≤ 20 := by
      rw [← hM1]
      exact max_le_k_b (by decide) (max_le_k_b (by decide) (max_le_k_b
        (max_le_k_b (max_le_k_b hma (by decide)) (by decide))
        (max_le_k_b (max_le_k_b hma (by decide)) (by decide))))
    have hgt : (M1 + 1 == 2) = false := beq_false_of_ne (by omega)
    simp only [hgt, Bool.false_eq_true, ↓reduceIte, termLen]
    generalize hM3 : max 2 (max (max (max (maxVarTerm a) (M1 + 1)) 2) (max (max (maxVarTerm a) 2) (max (M1 + 1) 2))) = M3
    have hM3_le : M3 ≤ 21 := by
      rw [← hM3]
      exact max_le_k_b (by decide) (max_le_k_b
        (max_le_k_b (max_le_k_b (by omega) (by omega)) (by decide))
        (max_le_k_b (max_le_k_b (by omega) (by decide)) (max_le_k_b (by omega) (by decide))))
    omega
  have ht1 : rwLen (certTautAllEqS 2
      (substTerm 1 b (substTerm 0 a (.mul (.add (.var 0) (.var 1)) (.var 2))))
      (substTerm 1 b (substTerm 0 a (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))))).1 < 60000 := by
    refine Nat.lt_of_le_of_lt (certTautAllEqS_rwLen_le _ _ _) ?_
    simp only [substTerm, maxNumVarNNF, maxVarTerm, termLen, h1a', h2a_v, h2b_v,
      show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    generalize hM2 : max 2 (max (max (max (maxVarTerm a) (maxVarTerm b)) 2) (max (max (maxVarTerm a) 2) (max (maxVarTerm b) 2))) = M2
    have hM2_le : M2 ≤ 20 := by
      rw [← hM2]
      exact max_le_k_b (by decide) (max_le_k_b
        (max_le_k_b (max_le_k_b hma hmb) (by decide))
        (max_le_k_b (max_le_k_b hma (by decide)) (max_le_k_b hmb (by decide))))
    omega
  refine certCast_lt_b _ ?_
  refine Nat.lt_of_lt_of_le (certAllEqInst_lt_b c (certCast_lt_b _
    (certAllNumInstWithTaut_lt_b _ _ (certCast_lt_b _ ht1)
      (certCast_lt_b _ (certAllNumInstWithTaut_lt_b _ _ (certCast_lt_b _ ht0) certMulRightDistrib_rwLen_lt))))) ?_
  simp only [substNNF, substTerm, dualNNF, h1a', h2a', h2b',
    show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, nnfLen, termLen]
  omega

private theorem certAddCancelLeftAtR_lt_b (r s t : Term)
    (h1r : 1 ∉ termVars r) (h2r : 2 ∉ termVars r) (h2s : 2 ∉ termVars s)
    (hr : termLen r ≤ 150) (hs : termLen s ≤ 150) (ht : termLen t ≤ 150)
    (hmr : maxVarTerm r ≤ 25) (hms : maxVarTerm s ≤ 25) :
    rwLen (certAddCancelLeftAtR r s t h1r h2r h2s).1 < 2 ^ 21 := by
  unfold certAddCancelLeftAtR certInst012OrLitR; dsimp only
  let a : NNFForm := .neq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))
  let b : NNFForm := .eq (.var 0) (.var 1)
  have h1r' : substTerm 1 s r = r := substTerm_of_not_mem h1r
  have h2r' : substTerm 2 t r = r := substTerm_of_not_mem h2r
  have h2s' : substTerm 2 t s = s := substTerm_of_not_mem h2s
  have h1r_var : ∀ z, substTerm 1 (.var z) r = r := fun _ => substTerm_of_not_mem h1r
  have h2r_var : ∀ z, substTerm 2 (.var z) r = r := fun _ => substTerm_of_not_mem h2r
  have h2s_var : ∀ z, substTerm 2 (.var z) s = s := fun _ => substTerm_of_not_mem h2s
  have ht0 : rwLen (certTautAll2OrLitS 1 2 rfl (substNNF 0 r a) (substNNF 0 r b) rfl rfl).1 < 140000 := by
    refine Nat.lt_of_le_of_lt (certTautAll2OrLitS_rwLen_le 1 2 rfl (substNNF 0 r a) (substNNF 0 r b) rfl rfl) ?_
    simp only [a, b, substNNF, substTerm, maxNumVarNNF, maxVarTerm, nnfLen, termLen,
      h1r_var, h2r_var, show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
      show (2 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    generalize hM1 : max 1 (max 2 (max (max (max 2 (maxVarTerm r)) (max 2 1)) (max (maxVarTerm r) 1))) = M1
    have hM1_ge2 : 2 ≤ M1 := by rw [← hM1]; exact le_max_r_of_b (le_max_l_of_b (Nat.le_refl 2))
    have hM1_le : M1 ≤ 25 := by
      rw [← hM1]
      exact max_le_k_b (by decide) (max_le_k_b (by decide) (max_le_k_b
        (max_le_k_b (max_le_k_b (by decide) hmr) (by decide))
        (max_le_k_b hmr (by decide))))
    have hgt2 : (M1 + 1 == 2) = false := beq_false_of_ne (by omega)
    simp only [hgt2, Bool.false_eq_true, ↓reduceIte, termLen]
    generalize hM3 : max 2 (max (max (max 2 (maxVarTerm r)) (max 2 (M1 + 1))) (max (maxVarTerm r) (M1 + 1))) = M3
    have hM3_le : M3 ≤ 26 := by
      rw [← hM3]
      exact max_le_k_b (by decide) (max_le_k_b
        (max_le_k_b (max_le_k_b (by decide) (by omega)) (max_le_k_b (by decide) (by omega)))
        (max_le_k_b (by omega) (by omega)))
    omega
  have ht1 : rwLen (certTautAllOrLitS 2 (substNNF 1 s (substNNF 0 r a)) (substNNF 1 s (substNNF 0 r b)) rfl rfl).1 < 70000 := by
    refine Nat.lt_of_le_of_lt (certTautAllOrLitS_rwLen_le 2 _ _ rfl rfl) ?_
    simp only [a, b, substNNF, substTerm, maxNumVarNNF, maxVarTerm, nnfLen, termLen,
      h1r', h2r_var, h2s_var, show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
      show (2 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    generalize hM2 : max 2 (max (max (max 2 (maxVarTerm r)) (max 2 (maxVarTerm s))) (max (maxVarTerm r) (maxVarTerm s))) = M2
    have hM2_le : M2 ≤ 25 := by
      rw [← hM2]
      exact max_le_k_b (by decide) (max_le_k_b
        (max_le_k_b (max_le_k_b (by decide) hmr) (max_le_k_b (by decide) hms))
        (max_le_k_b hmr hms))
    omega
  have ht2 : rwLen (certTautOrLit (substNNF 2 t (substNNF 1 s (substNNF 0 r a)))
      (substNNF 2 t (substNNF 1 s (substNNF 0 r b))) rfl rfl).1 < 35000 := by
    refine Nat.lt_of_le_of_lt (certTautOrLit_rwLen_le _ _ rfl rfl) ?_
    simp only [a, b, substNNF, substTerm, nnfLen, termLen, h1r', h2r', h2s',
      show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    omega
  refine certCast_lt_b _ ?_
  refine Nat.lt_of_lt_of_le (certOrElimLit_lt_b _ _
    (certCast_lt_b _ (certAllNumInstWithTaut_lt_b _ _ (certCast_lt_b _ ht2)
      (certCast_lt_b _ (certAllNumInstWithTaut_lt_b _ _ (certCast_lt_b _ ht1)
        (certCast_lt_b _ (certAllNumInstWithTaut_lt_b _ _ (certCast_lt_b _ ht0) certAddCancelLeft_rwLen_lt))))))) ?_
  simp only [substNNF, substTerm, dualNNF, nnfLen, termLen, h1r', h2r', h2s',
    show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  omega

/-- Proved explicit upper bound: `rwLen certTrialsGraphUnfoldRW.1 < 2 ^ 18`. -/
theorem certTrialsGraphUnfoldRW_rwLen_lt : rwLen certTrialsGraphUnfoldRW.1 < 2 ^ 18 := by
  unfold certTrialsGraphUnfoldRW trialsGraphUnfoldForm; dsimp only
  refine certAllNumIntro_lt_b 10 _ (B := 250000) ?_ (by decide)
  refine certAllNumIntro_lt_b 11 _ (B := 245000) ?_ (by decide)
  refine certAllNumIntro_lt_b 12 _ (B := 240000) ?_ (by decide)
  refine certAllNumIntro_lt_b 13 _ (B := 235000) ?_ (by decide)
  refine certAllNumIntro_lt_b 14 _ (B := 230000) ?_ (by decide)
  refine certPackOr5B_lt _ _ _ _ _ (Bp := 180000) ?_ (by decide)
  refine certCut_lt_b _ _ (B1 := 140000) (B2 := 25000) ?_ ?_ (by decide)
  · refine certWk_lt_b _ _ (Bp := 135000) ?_ (by decide)
    refine Nat.lt_of_lt_of_le (certImpCong3R_lt_b (B1 := 120000) (B2 := 5000) _ _ _ ?_ ?_) (by decide)
    · refine certCut_lt_b _ _ (B1 := 80000) (B2 := 25000) ?_ ?_ (by decide)
      · refine certWk_lt_b _ _ (Bp := 75000) ?_ (by decide)
        refine certWk_lt_b _ _ (Bp := 70000) ?_ (by decide)
        refine Nat.lt_of_lt_of_le (certEqTransImp21R_lt_b (B1 := 50000) (B2 := 5000) _ _ _ ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certImpCong2R_lt_b (B1 := 35000) (B2 := 5000) _ _ ?_ ?_) (by decide)
          · refine Nat.lt_of_lt_of_le (certEqTransImp2R_lt_b (B1 := 5000) (B2 := 20000) _ _ ?_ ?_) (by decide)
            · exact Nat.lt_of_lt_of_le (certLitTaut_lt_b _ _) (by decide)
            · refine certWk_lt_b _ _ (Bp := 18000) ?_ (by decide)
              refine Nat.lt_of_lt_of_le (certEqTransImp2R_lt_b (B1 := 5000) (B2 := 5000) _ _ ?_ ?_) (by decide)
              · exact Nat.lt_of_lt_of_le (certMulCongLeft_lt_b _ _ _) (by decide)
              · exact Nat.lt_of_lt_of_le (certMulCongRight_lt_b _ _ _) (by decide)
          · exact Nat.lt_of_lt_of_le (certMulCongLeft_lt_b _ _ _) (by decide)
        · exact Nat.lt_of_lt_of_le (certMulCongRight_lt_b _ _ _) (by decide)
      · refine certWk_lt_b _ _ (Bp := 20000) ?_ (by decide)
        refine certCut_lt_b _ _ (B1 := 5000) (B2 := 10000) ?_ ?_ (by decide)
        · refine certWk_lt_b _ _ (Bp := 3000) ?_ (by decide)
          exact Nat.lt_of_lt_of_le (certLitTaut_lt_b _ _) (by decide)
        · refine certWk_lt_b _ _ (Bp := 8000) ?_ (by decide)
          exact Nat.lt_of_lt_of_le (certEqTrans_lt_b _ _ _) (by decide)
    · exact Nat.lt_of_lt_of_le (certMulCongRight_lt_b _ _ _) (by decide)
  · refine certWk_lt_b _ _ (Bp := 20000) ?_ (by decide)
    refine certCut_lt_b _ _ (B1 := 5000) (B2 := 10000) ?_ ?_ (by decide)
    · refine certWk_lt_b _ _ (Bp := 3000) ?_ (by decide)
      exact Nat.lt_of_lt_of_le (certLitTaut_lt_b _ _) (by decide)
    · refine certWk_lt_b _ _ (Bp := 8000) ?_ (by decide)
      exact Nat.lt_of_lt_of_le (certEqTrans_lt_b _ _ _) (by decide)

/-- Proved explicit upper bound: `rwLen certPrecisionGraphUnfoldRW.1 < 2 ^ 16`. -/
theorem certPrecisionGraphUnfoldRW_rwLen_lt : rwLen certPrecisionGraphUnfoldRW.1 < 2 ^ 16 := by
  unfold certPrecisionGraphUnfoldRW precisionGraphUnfoldForm; dsimp only
  refine certAllNumIntro_lt_b 10 _ (B := 64000) ?_ (by decide)
  refine certAllNumIntro_lt_b 11 _ (B := 63000) ?_ (by decide)
  refine certAllNumIntro_lt_b 12 _ (B := 62000) ?_ (by decide)
  refine certAllNumIntro_lt_b 13 _ (B := 61000) ?_ (by decide)
  refine certAllNumIntro_lt_b 14 _ (B := 60000) ?_ (by decide)
  refine certAllNumIntro_lt_b 15 _ (B := 59000) ?_ (by decide)
  refine certPackOr4B_lt _ _ _ _ (Bp := 50000) ?_ (by decide)
  refine certWk_lt_b _ _ (Bp := 48000) ?_ (by decide)
  refine Nat.lt_of_lt_of_le (certEqTransImp21R_lt_b (B1 := 30000) (B2 := 5000) _ _ _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqTransImp2R_lt_b (B1 := 5000) (B2 := 5000) _ _ ?_ ?_) (by decide)
    · exact Nat.lt_of_lt_of_le (certLitTaut_lt_b _ _) (by decide)
    · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt_b _ _ _) (by decide)
  · exact Nat.lt_of_lt_of_le (certAddCongRight_lt_b _ _ _) (by decide)

/-- Proved explicit upper bound: `rwLen certSumWordsFoldStepRW.1 < 2 ^ 24`. -/
theorem certSumWordsFoldStepRW_rwLen_lt : rwLen certSumWordsFoldStepRW.1 < 2 ^ 24 := by
  unfold certSumWordsFoldStepRW sumWordsFoldStepForm; dsimp only
  refine certAllNumIntro_lt_b 10 _ (B := 16000000) ?_ (by decide)
  refine certAllNumIntro_lt_b 11 _ (B := 15980000) ?_ (by decide)
  refine certAllNumIntro_lt_b 12 _ (B := 15960000) ?_ (by decide)
  refine certAllNumIntro_lt_b 13 _ (B := 15940000) ?_ (by decide)
  refine certAllNumIntro_lt_b 14 _ (B := 15920000) ?_ (by decide)
  refine certAllNumIntro_lt_b 15 _ (B := 15900000) ?_ (by decide)
  refine certAllNumIntro_lt_b 16 _ (B := 15880000) ?_ (by decide)
  refine certAllNumIntro_lt_b 17 _ (B := 15860000) ?_ (by decide)
  refine certAllNumIntro_lt_b 18 _ (B := 15840000) ?_ (by decide)
  refine certAllNumIntro_lt_b 19 _ (B := 15820000) ?_ (by decide)
  refine certPackOr4B_lt _ _ _ _ (Bp := 15500000) ?_ (by decide)
  refine Nat.lt_of_lt_of_le (certImpCong3R_lt_b (B1 := 15400000) (B2 := 20000) _ _ _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certImpCong3R_lt_b (B1 := 13000000) (B2 := 2200000) _ _ _ ?_ ?_) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqStepPost3R_lt_b (B1 := 10000000) (B2 := 1000000) _ _ _ ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqStepPre3R_lt_b (B1 := 1000000) (B2 := 8500000) _ _ _ ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 300000) (B2 := 500000) ?_ ?_) (by decide)
          · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt_b (B := 250000) ?_) (by decide)
            exact Nat.lt_of_lt_of_le (certAddAssocAt_lt_b _ _ _) (by decide)
          · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt_b (B := 400000) ?_ _) (by decide)
            exact Nat.lt_of_lt_of_le (certAddCommAt_lt_b _ _) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqTransImp21R_lt_b (B1 := 8000000) (B2 := 30000) _ _ _ ?_ ?_) (by decide)
          · refine Nat.lt_of_lt_of_le (certImpCong2R_lt_b (B1 := 7900000) (B2 := 20000) _ _ ?_ ?_) (by decide)
            · refine Nat.lt_of_lt_of_le (certEqStepPost2R_lt_b (B1 := 7000000) (B2 := 400000) _ _ ?_ ?_) (by decide)
              · refine Nat.lt_of_lt_of_le (certEqStepPre2R_lt_b (B1 := 400000) (B2 := 6200000) _ _ ?_ ?_) (by decide)
                · exact Nat.lt_of_lt_of_le (certAddAssocAt_lt_b _ _ _) (by decide)
                · refine Nat.lt_of_lt_of_le (certImpCong2R_lt_b (B1 := 6000000) (B2 := 20000) _ _ ?_ ?_) (by decide)
                  · refine Nat.lt_of_lt_of_le (certEqStepPost2R_lt_b (B1 := 3000000) (B2 := 2000000) _ _ ?_ ?_) (by decide)
                    · refine Nat.lt_of_lt_of_le (certEqStepPre2R_lt_b (B1 := 2000000) (B2 := 50000) _ _ ?_ ?_) (by decide)
                      · exact Nat.lt_of_lt_of_le (certAddFourSwapAt_lt_b _ _ _ _ (by decide) (by decide) (by decide) (by decide)) (by decide)
                      · refine Nat.lt_of_lt_of_le (certEqTransImp2R_lt_b (B1 := 10000) (B2 := 10000) _ _ ?_ ?_) (by decide)
                        · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt_b _ _ _) (by decide)
                        · exact Nat.lt_of_lt_of_le (certAddCongRight_lt_b _ _ _) (by decide)
                    · exact Nat.lt_of_lt_of_le (certAddFourSwapAt_lt_b _ _ _ _ (by decide) (by decide) (by decide) (by decide)) (by decide)
                  · exact Nat.lt_of_lt_of_le (certAddCongRight_lt_b _ _ _) (by decide)
              · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt_b (B := 300000) ?_) (by decide)
                exact Nat.lt_of_lt_of_le (certAddAssocAt_lt_b _ _ _) (by decide)
            · exact Nat.lt_of_lt_of_le (certEqSymm_lt_b _ _) (by decide)
          · refine Nat.lt_of_lt_of_le (certImpCongR_lt_b (B1 := 10000) (B2 := 10000) _ ?_ ?_) (by decide)
            · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt_b _ _ _) (by decide)
            · exact Nat.lt_of_lt_of_le (certEqSymm_lt_b _ _) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 500000) (B2 := 300000) ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt_b (B := 400000) ?_ _) (by decide)
          exact Nat.lt_of_lt_of_le (certAddCommAt_lt_b _ _) (by decide)
        · exact Nat.lt_of_lt_of_le (certAddAssocAt_lt_b _ _ _) (by decide)
    · exact Nat.lt_of_lt_of_le (certAddCancelLeftAtR_lt_b _ _ _ _ _ _
        (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact Nat.lt_of_lt_of_le (certEqSymm_lt_b _ _) (by decide)

/-- Proved explicit upper bound: `rwLen certWeightStepBound8RW.1 < 2 ^ 24`. -/
theorem certWeightStepBound8RW_rwLen_lt : rwLen certWeightStepBound8RW.1 < 2 ^ 24 := by
  unfold certWeightStepBound8RW weightStepBound8Form; dsimp only
  refine certAllNumIntro_lt_b 10 _ (B := 16000000) ?_ (by decide)
  refine certAllNumIntro_lt_b 11 _ (B := 15980000) ?_ (by decide)
  refine certAllNumIntro_lt_b 12 _ (B := 15960000) ?_ (by decide)
  refine certAllNumIntro_lt_b 13 _ (B := 15940000) ?_ (by decide)
  refine certAllNumIntro_lt_b 14 _ (B := 15920000) ?_ (by decide)
  refine certPackOr3R_lt_b _ _ _ (Bp := 15800000) ?_ (by decide)
  refine certExInThirdR_lt_b _ _ _ _ _ (Bp := 15700000) ?_ (by decide)
  refine certCast_lt_b _ ?_
  refine Nat.lt_of_lt_of_le (certEqStepPre2R_lt_b (B1 := 400000) (B2 := 15000000) _ _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt_b (B := 300000) ?_) (by decide)
    exact Nat.lt_of_lt_of_le (certAddAssocAt_lt_b _ _ _) (by decide)
  · refine certWk_lt_b _ _ (Bp := 14800000) ?_ (by decide)
    refine Nat.lt_of_lt_of_le (certEqTransImp2R_lt_b (B1 := 1000000) (B2 := 13000000) _ _ ?_ ?_) (by decide)
    · refine Nat.lt_of_lt_of_le (certImpCongR_lt_b (B1 := 800000) (B2 := 20000) _ ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqStepPre_lt_b (B1 := 500000) (B2 := 20000) _ ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt_b (B := 450000) ?_) (by decide)
          exact Nat.lt_of_lt_of_le (certMulLeftDistribAt_lt_b _ _ _) (by decide)
        · exact Nat.lt_of_lt_of_le (certMulCongRight_lt_b _ _ _) (by decide)
      · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt_b _ _ _) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqStepPre_lt_b (B1 := 12000000) (B2 := 20000) _ ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt_b (B := 11000000) ?_) (by decide)
        exact Nat.lt_of_lt_of_le (certMulRightDistribAtR_lt_b _ _ _ _ _ _
          (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
      · exact Nat.lt_of_lt_of_le (certMulCongLeft_lt_b _ _ _) (by decide)

/-- Proved explicit upper bound: `rwLen certSignedErrorSumStepRW.1 < 2 ^ 24`. -/
theorem certSignedErrorSumStepRW_rwLen_lt : rwLen certSignedErrorSumStepRW.1 < 2 ^ 24 := by
  unfold certSignedErrorSumStepRW signedErrorSumStepForm; dsimp only
  refine certAllNumIntro_lt_b 10 _ (B := 16000000) ?_ (by decide)
  refine certAllNumIntro_lt_b 11 _ (B := 15980000) ?_ (by decide)
  refine certAllNumIntro_lt_b 12 _ (B := 15960000) ?_ (by decide)
  refine certAllNumIntro_lt_b 13 _ (B := 15940000) ?_ (by decide)
  refine certAllNumIntro_lt_b 14 _ (B := 15920000) ?_ (by decide)
  refine certAllNumIntro_lt_b 15 _ (B := 15900000) ?_ (by decide)
  refine certAllNumIntro_lt_b 16 _ (B := 15880000) ?_ (by decide)
  refine certAllNumIntro_lt_b 17 _ (B := 15860000) ?_ (by decide)
  refine certAllNumIntro_lt_b 18 _ (B := 15840000) ?_ (by decide)
  refine certAllNumIntro_lt_b 19 _ (B := 15820000) ?_ (by decide)
  refine certAllNumIntro_lt_b 20 _ (B := 15800000) ?_ (by decide)
  refine certAllNumIntro_lt_b 21 _ (B := 15780000) ?_ (by decide)
  refine certPackOr3R_lt_b _ _ _ (Bp := 15600000) ?_ (by decide)
  refine certExInThirdR_lt_b _ _ _ _ _ (Bp := 15500000) ?_ (by decide)
  refine certCast_lt_b _ ?_
  refine Nat.lt_of_lt_of_le (certEqStepPost2R_lt_b (B1 := 8000000) (B2 := 6000000) _ _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqStepPre2R_lt_b (B1 := 6000000) (B2 := 50000) _ _ ?_ ?_) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 2500000) (B2 := 2500000) ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt_b (B := 2000000) ?_ _) (by decide)
        exact Nat.lt_of_lt_of_le (certAddFourSwapAt_lt_b _ _ _ _ (by decide) (by decide) (by decide) (by decide)) (by decide)
      · exact Nat.lt_of_lt_of_le (certAddFourSwapAt_lt_b _ _ _ _ (by decide) (by decide) (by decide) (by decide)) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqTransImp2R_lt_b (B1 := 10000) (B2 := 10000) _ _ ?_ ?_) (by decide)
      · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt_b _ _ _) (by decide)
      · exact Nat.lt_of_lt_of_le (certAddCongRight_lt_b _ _ _) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 2500000) (B2 := 2500000) ?_ ?_) (by decide)
    · exact Nat.lt_of_lt_of_le (certAddFourSwapAt_lt_b _ _ _ _ (by decide) (by decide) (by decide) (by decide)) (by decide)
    · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt_b (B := 2000000) ?_ _) (by decide)
      exact Nat.lt_of_lt_of_le (certAddFourSwapAt_lt_b _ _ _ _ (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- Proved explicit upper bound: `rwLen certErrorMonotoneBridgeRW.1 < 2 ^ 25`. -/
theorem certErrorMonotoneBridgeRW_rwLen_lt : rwLen certErrorMonotoneBridgeRW.1 < 2 ^ 25 := by
  unfold certErrorMonotoneBridgeRW errorMonotoneBridgeForm; dsimp only
  refine certAllNumIntro_lt_b 10 _ (B := 32000000) ?_ (by decide)
  refine certAllNumIntro_lt_b 11 _ (B := 31980000) ?_ (by decide)
  refine certAllNumIntro_lt_b 12 _ (B := 31960000) ?_ (by decide)
  refine certAllNumIntro_lt_b 13 _ (B := 31940000) ?_ (by decide)
  refine certAllNumIntro_lt_b 14 _ (B := 31920000) ?_ (by decide)
  refine certAllNumIntro_lt_b 15 _ (B := 31900000) ?_ (by decide)
  refine certAllNumIntro_lt_b 16 _ (B := 31880000) ?_ (by decide)
  refine certAllNumIntro_lt_b 17 _ (B := 31860000) ?_ (by decide)
  refine certAllNumIntro_lt_b 18 _ (B := 31840000) ?_ (by decide)
  refine certAllNumIntro_lt_b 19 _ (B := 31820000) ?_ (by decide)
  refine certAllNumIntro_lt_b 20 _ (B := 31800000) ?_ (by decide)
  refine certPackOr4B_lt _ _ _ _ (Bp := 31000000) ?_ (by decide)
  refine certExInFourthB_lt _ _ _ _ _ _ (Bp := 30800000) ?_ (by decide)
  refine certCast_lt_b _ ?_
  refine Nat.lt_of_lt_of_le (certImpCong3R_lt_b (B1 := 28000000) (B2 := 2300000) _ _ _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqStepPost3R_lt_b (B1 := 22000000) (B2 := 3500000) _ _ _ ?_ ?_) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqStepPre3R_lt_b (B1 := 2000000) (B2 := 18000000) _ _ _ ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 150000) (B2 := 1500000) ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt_b _ (B := 100000) ?_) (by decide)
          refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt_b _ (B := 60000) ?_) (by decide)
          refine Nat.lt_of_lt_of_le (certEqSymmApply_lt_b (B := 30000) ?_) (by decide)
          exact Nat.lt_of_lt_of_le (certAddSuccS_lt_b _ _) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 300000) (B2 := 1000000) ?_ ?_) (by decide)
          · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt_b (B := 250000) ?_) (by decide)
            exact Nat.lt_of_lt_of_le (certAddAssocAt_lt_b _ _ _) (by decide)
          · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 500000) (B2 := 350000) ?_ ?_) (by decide)
            · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt_b (B := 400000) ?_ _) (by decide)
              exact Nat.lt_of_lt_of_le (certAddCommAt_lt_b _ _) (by decide)
            · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt_b (B := 300000) ?_) (by decide)
              exact Nat.lt_of_lt_of_le (certAddAssocAt_lt_b _ _ _) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqTransImp21R_lt_b (B1 := 17000000) (B2 := 30000) _ _ _ ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqStepPost2R_lt_b (B1 := 10000000) (B2 := 5000000) _ _ ?_ ?_) (by decide)
          · refine Nat.lt_of_lt_of_le (certImpCong2R_lt_b (B1 := 9500000) (B2 := 30000) _ _ ?_ ?_) (by decide)
            · refine Nat.lt_of_lt_of_le (certEqStepPost2R_lt_b (B1 := 6000000) (B2 := 2000000) _ _ ?_ ?_) (by decide)
              · refine Nat.lt_of_lt_of_le (certEqStepPre2R_lt_b (B1 := 2000000) (B2 := 3000000) _ _ ?_ ?_) (by decide)
                · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 800000) (B2 := 800000) ?_ ?_) (by decide)
                  · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt_b (B := 700000) ?_ _) (by decide)
                    refine Nat.lt_of_lt_of_le (certEqSymmApply_lt_b (B := 600000) ?_) (by decide)
                    exact Nat.lt_of_lt_of_le (certMulLeftDistribAt_lt_b _ _ _) (by decide)
                  · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt_b (B := 600000) ?_) (by decide)
                    exact Nat.lt_of_lt_of_le (certMulLeftDistribAt_lt_b _ _ _) (by decide)
                · refine Nat.lt_of_lt_of_le (certImpCong2R_lt_b (B1 := 2500000) (B2 := 30000) _ _ ?_ ?_) (by decide)
                  · refine Nat.lt_of_lt_of_le (certEqTransImp2R_lt_b (B1 := 2000000) (B2 := 20000) _ _ ?_ ?_) (by decide)
                    · refine Nat.lt_of_lt_of_le (certEqStepPost_lt_b (B1 := 1000000) (B2 := 500000) _ ?_ ?_) (by decide)
                      · refine Nat.lt_of_lt_of_le (certEqStepPre_lt_b (B1 := 500000) (B2 := 20000) _ ?_ ?_) (by decide)
                        · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt_b (B := 400000) ?_) (by decide)
                          exact Nat.lt_of_lt_of_le (certAddAssocAt_lt_b _ _ _) (by decide)
                        · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt_b _ _ _) (by decide)
                      · exact Nat.lt_of_lt_of_le (certAddAssocAt_lt_b _ _ _) (by decide)
                    · exact Nat.lt_of_lt_of_le (certAddCongRight_lt_b _ _ _) (by decide)
                  · exact Nat.lt_of_lt_of_le (certMulCongRight_lt_b _ _ _) (by decide)
              · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 700000) (B2 := 700000) ?_ ?_) (by decide)
                · exact Nat.lt_of_lt_of_le (certMulLeftDistribAt_lt_b _ _ _) (by decide)
                · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt_b (B := 600000) ?_ _) (by decide)
                  exact Nat.lt_of_lt_of_le (certMulLeftDistribAt_lt_b _ _ _) (by decide)
            · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt_b _ _ _) (by decide)
          · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 1200000) (B2 := 3500000) ?_ ?_) (by decide)
            · exact Nat.lt_of_lt_of_le (certAddRightCommAt_lt_b _ _ _ (by decide) (by decide) (by decide)) (by decide)
            · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 1300000) (B2 := 1600000) ?_ ?_) (by decide)
              · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt_b (B := 1150000) ?_ _) (by decide)
                exact Nat.lt_of_lt_of_le (certAddRightCommAt_lt_b _ _ _ (by decide) (by decide) (by decide)) (by decide)
              · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 450000) (B2 := 600000) ?_ ?_) (by decide)
                · exact Nat.lt_of_lt_of_le (certAddAssocAt_lt_b _ _ _) (by decide)
                · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt_b _ (B := 450000) ?_) (by decide)
                  exact Nat.lt_of_lt_of_le (certAddCommAt_lt_b _ _) (by decide)
        · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt_b _ _ _) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 1900000) (B2 := 1300000) ?_ ?_) (by decide)
      · exact Nat.lt_of_lt_of_le (certAddFourSwapAt_lt_b _ _ _ _ (by decide) (by decide) (by decide) (by decide)) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 300000) (B2 := 850000) ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt_b (B := 250000) ?_) (by decide)
          exact Nat.lt_of_lt_of_le (certAddAssocAt_lt_b _ _ _) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqTransApply_lt_b (B1 := 500000) (B2 := 300000) ?_ ?_) (by decide)
          · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt_b (B := 400000) ?_ _) (by decide)
            exact Nat.lt_of_lt_of_le (certAddCommAt_lt_b _ _) (by decide)
          · exact Nat.lt_of_lt_of_le (certAddAssocAt_lt_b _ _ _) (by decide)
  · exact Nat.lt_of_lt_of_le (certAddCancelLeftAtR_lt_b _ _ _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

private theorem certAndNil_rwLen_lt_b {φ ψ : NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hψ : noShadowingNNF [] [] ψ = true)
    (p : CertRW [φ]) (q : CertRW [ψ]) {bp bq bl : Nat}
    (hp : rwLen p.1 < bp) (hq : rwLen q.1 < bq) (hl : nnfLen (.and φ ψ) < bl) :
    rwLen (certAndIntro hφ hψ noShadowSeq_nil p q).1 < 20 + 2 * bl + bp + bq := by
  rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  omega

/-- **Proved Explicit Upper Bound for the 6-Law Master Bridge Certificate:**
    `rwLen certR2C6GraphAndL1BridgeFull.1 < 2 ^ 27` (`134,217,728`)! -/
theorem certR2C6GraphAndL1BridgeFull_rwLen_bound :
    rwLen certR2C6GraphAndL1BridgeFull.1 < 2 ^ 27 := by
  have h4 := certAndNil_rwLen_lt_b rfl rfl certSignedErrorSumStepRW certErrorMonotoneBridgeRW
    certSignedErrorSumStepRW_rwLen_lt certErrorMonotoneBridgeRW_rwLen_lt (bl := 4000) (by decide)
  have h3 := certAndNil_rwLen_lt_b rfl rfl certWeightStepBound8RW _
    certWeightStepBound8RW_rwLen_lt h4 (bl := 4000) (by decide)
  have h2 := certAndNil_rwLen_lt_b rfl rfl certSumWordsFoldStepRW _
    certSumWordsFoldStepRW_rwLen_lt h3 (bl := 4000) (by decide)
  have h1 := certAndNil_rwLen_lt_b rfl rfl certPrecisionGraphUnfoldRW _
    certPrecisionGraphUnfoldRW_rwLen_lt h2 (bl := 4000) (by decide)
  have h0 := certAndNil_rwLen_lt_b rfl rfl certTrialsGraphUnfoldRW _
    certTrialsGraphUnfoldRW_rwLen_lt h1 (bl := 4000) (by decide)
  exact Nat.lt_trans h0 (by decide)

/-- **Kernel-Certified `< tower 5 < tower 1000` Ceiling on `certR2C6GraphAndL1BridgeFull`!** -/
theorem certR2C6GraphAndL1BridgeFull_rwLen_lt_tower_5 :
    rwLen certR2C6GraphAndL1BridgeFull.1 < tower 5 :=
  lt_tower_5_of_lt_pow2 certR2C6GraphAndL1BridgeFull_rwLen_bound (by decide)

theorem certR2C6GraphAndL1BridgeFull_rwLen_lt_tower_1000 :
    rwLen certR2C6GraphAndL1BridgeFull.1 < tower 1000 :=
  Nat.lt_trans certR2C6GraphAndL1BridgeFull_rwLen_lt_tower_5 (tower_strictMono (by decide : 5 < 1000))

/-! ## Part 4: `PREMISE_GOOD_FOR_GUARD_NOSHADOW` — Formal Exact `noShadowingNNF` Criterion -/

/-- Exact reflected predicate checking whether number binder `x` appears anywhere as a
    bound quantifier (`.all x` or `.ex x`) inside an `NNFForm`. -/
def hasBoundNumVarNNF (x : Nat) : NNFForm → Bool
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => false
  | .and a b | .or a b => hasBoundNumVarNNF x a || hasBoundNumVarNNF x b
  | .all y f | .ex y f => (y == x) || hasBoundNumVarNNF x f
  | .allSet _ f | .exSet _ f => hasBoundNumVarNNF x f

/-- Exact NNF representation of `spectral_wild_test.good_for` (`spectral_wild_test.py:99`):
    `("a", h, under([guard], wild))` = `∀ h, dualNNF guard ∨ wild`. -/
def goodForNNF (h : Nat) (guard wild : NNFForm) : NNFForm :=
  .all h (.or (dualNNF guard) wild)

theorem hasBoundNumVarNNF_dual (x : Nat) (f : NNFForm) :
    hasBoundNumVarNNF x (dualNNF f) = hasBoundNumVarNNF x f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, hasBoundNumVarNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, hasBoundNumVarNNF, ih]

theorem noShadowingNNF_cons_num_iff (x : Nat) (ns ss : List Nat) (f : NNFForm) :
    noShadowingNNF (x :: ns) ss f = true ↔
      noShadowingNNF ns ss f = true ∧ hasBoundNumVarNNF x f = false := by
  induction f generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => simp [noShadowingNNF, hasBoundNumVarNNF]
  | and a b iha ihb | or a b iha ihb =>
    simp only [noShadowingNNF, hasBoundNumVarNNF, Bool.and_eq_true, Bool.or_eq_false_iff, iha, ihb]
    constructor
    · intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
    · intro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  | all y body ih | ex y body ih =>
    simp only [noShadowingNNF, hasBoundNumVarNNF, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff, List.mem_cons, decide_eq_false_iff_not, not_or]
    have hSwap : noShadowingNNF (y :: x :: ns) ss body = noShadowingNNF (x :: y :: ns) ss body := by
      cases h1 : noShadowingNNF (y :: x :: ns) ss body
      · cases h2 : noShadowingNNF (x :: y :: ns) ss body
        · rfl
        · have hm := noShadowingNNF_mono_subset (y :: x :: ns) (x :: y :: ns) ss ss body
            (fun v hv => by
              simp only [List.mem_cons] at hv ⊢
              rcases hv with rfl | rfl | hm'
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hm'))
            (fun _ h => h) h2
          rw [h1] at hm; cases hm
      · cases h2 : noShadowingNNF (x :: y :: ns) ss body
        · have hm := noShadowingNNF_mono_subset (x :: y :: ns) (y :: x :: ns) ss ss body
            (fun v hv => by
              simp only [List.mem_cons] at hv ⊢
              rcases hv with rfl | rfl | hm'
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hm'))
            (fun _ h => h) h1
          rw [h2] at hm; cases hm
        · rfl
    rw [hSwap, ih (y :: ns) ss]
    constructor
    · intro ⟨⟨hneq, hnotmem⟩, ⟨hbody, hnb⟩⟩
      exact ⟨⟨hnotmem, hbody⟩, ⟨beq_false_of_ne hneq, hnb⟩⟩
    · intro ⟨⟨hnotmem, hbody⟩, ⟨hbeq, hnb⟩⟩
      have hneq : y ≠ x := fun heq => by subst heq; simp at hbeq
      exact ⟨⟨hneq, hnotmem⟩, ⟨hbody, hnb⟩⟩
  | allSet X body ih | exSet X body ih =>
    simp only [noShadowingNNF, hasBoundNumVarNNF, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h1, ⟨h2, h3⟩⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, ⟨h2, h3⟩⟩

/-- **Exact Necessary & Sufficient `noShadowingNNF` Criterion for `spectral_wild_test.good_for`:**
    `goodForNNF h guard wild` (`∀ h, dualNNF guard ∨ wild`) satisfies `noShadowingNNF [] [] = true`
    if and only if BOTH `guard` and `wild` are individually shadowing-free AND neither binds `h`! -/
theorem goodForNNF_noShadowing_iff (h : Nat) (guard wild : NNFForm) :
    noShadowingNNF [] [] (goodForNNF h guard wild) = true ↔
      noShadowingNNF [] [] guard = true ∧
      hasBoundNumVarNNF h guard = false ∧
      noShadowingNNF [] [] wild = true ∧
      hasBoundNumVarNNF h wild = false := by
  simp only [goodForNNF, noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
    Bool.true_and, Bool.and_eq_true]
  rw [noShadowingNNF_cons_num_iff, noShadowingNNF_cons_num_iff, noShadowingNNF_dual_eq,
    hasBoundNumVarNNF_dual]
  constructor
  · intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨h1, h2, h3, h4⟩
  · intro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

theorem hasBoundNumVarNNF_of_gt_max (x : Nat) (f : NNFForm) (h : maxNumVarNNF f < x) :
    hasBoundNumVarNNF x f = false := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and a b iha ihb | or a b iha ihb =>
    simp only [maxNumVarNNF] at h
    simp only [hasBoundNumVarNNF, Bool.or_eq_false_iff]
    exact ⟨iha (by omega), ihb (by omega)⟩
  | all y body ih | ex y body ih =>
    simp only [maxNumVarNNF] at h
    simp only [hasBoundNumVarNNF, Bool.or_eq_false_iff]
    exact ⟨beq_false_of_ne (by omega), ih (by omega)⟩
  | allSet _ body ih | exSet _ body ih =>
    simp only [maxNumVarNNF] at h
    exact ih h

/-- **Universal Fresh-Binder Repair Corollary (`goodForNNF_fresh_h_noShadow`):**
    Choosing `h := max (maxNumVarNNF guard) (maxNumVarNNF wild) + 1` guarantees
    `noShadowingNNF [] [] (goodForNNF h guard wild) = true` for ANY shadowing-free `guard` & `wild`! -/
theorem goodForNNF_fresh_h_noShadow (guard wild : NNFForm)
    (hg : noShadowingNNF [] [] guard = true) (hw : noShadowingNNF [] [] wild = true) :
    noShadowingNNF [] [] (goodForNNF (max (maxNumVarNNF guard) (maxNumVarNNF wild) + 1) guard wild) = true := by
  rw [goodForNNF_noShadowing_iff]
  refine ⟨hg, hasBoundNumVarNNF_of_gt_max _ guard (by omega),
          hw, hasBoundNumVarNNF_of_gt_max _ wild (by omega)⟩

/-- Positive Certification (`admissibility_template.admissible_for`-style binder `v4240` under `h = v4210`):
    `noShadowingNNF = true`! -/
theorem goodForNNF_admissible_template_noShadow :
    noShadowingNNF [] []
      (goodForNNF 4210
        (.ex 4240 (.eq (.var 4240) (.var 4210)))
        (.all 4220 (.all 4221 (.ex 4230 (.eq (.var 4230) (.var 4220)))))) = true := rfl

/-- Negative Rejection (Counterexample guard binding `v4210` under `h = v4210` despite
    passing `free(guard) ⊆ {4210}` at `spectral_wild_test.py:97`): `noShadowingNNF = false`! -/
theorem goodForNNF_shadowed_v4210_rejected :
    noShadowingNNF [] []
      (goodForNNF 4210
        (.ex 4210 (.eq (.var 4210) (.var 4210)))
        (.all 4220 (.all 4221 (.ex 4230 (.eq (.var 4230) (.var 4220)))))) = false := rfl

/-! ## Part 5: Concrete Live Kernel Benchmarks Across All 4 Discharged Premises -/

/-- Benchmark 1 (`PREMISE_PR_GRAPH_ENCODING`): `trials(1) = 8` (`spectral_wild_test.py:16`). -/
def bench_trials_graph_1 : CertRW [trialsGraphSpecForm 1] :=
  certEvalTrialsGraph 1

/-- Benchmark 2 (`PREMISE_PR_GRAPH_ENCODING`): `word_count(2, 1) = 9` (`(2*1+1)^2`). -/
def bench_word_count_graph_2_1 : CertRW [wordCountGraphSpecForm 2 1] :=
  certEvalWordCountGraph 2 1

/-- Benchmark 3 (`PREMISE_PR_GRAPH_ENCODING`): `signed_truth.pair(2, 3) = 19` (`cantorPair 2 3 + 1`). -/
def bench_pos_pair_graph_2_3 : CertRW [posPairGraphSpecForm 2 3] :=
  certEvalPosPairGraph 2 3

/-- Benchmark 4 (`PREMISE_PR_GRAPH_ENCODING`): 3-step `sum_words` bounded-recursion trace
    via `PrimitiveRecursiveEvalRW.certPRBoundedRecChain`! -/
def bench_sum_words_rec_chain_3 :
    CertRW [sumWordsTraceState (fun i => 2 * i) (fun i => i) (fun i => i) (fun _ => 0) 3] :=
  certEvalSumWordsTrace (fun i => 2 * i) (fun i => i) (fun i => i) (fun _ => 0) (fun i => by dsimp; omega) 3

/-- Concrete positive operator for Benchmark 5 (`PREMISE_ID1_OPERATOR_TRANSLATION`):
    `Φ_nat(x, X) := (x = 0) ∨ (∃ y, x = S(y) ∧ y ∈ X)` with binders `x = 10, y = 11, X = 0`. -/
def natStepOpNNF : NNFForm :=
  .or (.eq (.var 10) .zero)
      (.ex 11 (.and (.eq (.var 10) (.succ (.var 11))) (.mem (.var 11) 0)))

/-- Benchmark 5 (`PREMISE_ID1_OPERATOR_TRANSLATION`):
    Literal second-order `TargetCalculus.RWProof` (`CertRW`) deriving
    `⊢ idStageNNF 10 0 natStepOpNNF (numTerm 2)` (that `2` lies in EVERY `Φ_nat`-closed set `X`!)
    directly via `RWProof.allSet` + `RWProof.exNum`! -/
def bench_id1_intro_nat_2 : CertRW [idStageNNF 10 0 natStepOpNNF (numTerm 2)] :=
  let Cl : NNFForm := idClosedNNF 10 0 natStepOpNNF
  have hOpNS : noShadowingNNF [10] [0] natStepOpNNF = true := rfl
  have hClNS : noShadowingNNF [] [] Cl = true := by
    simp only [Cl, idClosedNNF, natStepOpNNF, noShadowingNNF, dualNNF]; rfl
  -- Step 0: `[dual Cl, 0 ∈ V0]`
  let p0Eq : CertRW [.eq .zero .zero] := certEqRefl .zero
  let p0Or : CertRW [substNNF 10 .zero natStepOpNNF] :=
    certOrIntroLeft (.eq .zero .zero)
      (.ex 11 (.and (.eq .zero (.succ (.var 11))) (.mem (.var 11) 0)))
      rfl rfl noShadowSeq_nil p0Eq
  let p0Nmem : CertRW [.nmem .zero 0, .mem .zero 0] :=
    certLitTaut (.mem .zero 0) rfl
  let p0And : CertRW [.and (substNNF 10 .zero natStepOpNNF) (.nmem .zero 0), .mem .zero 0] :=
    certAndIntro rfl rfl (noShadowSeq_singleton rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_pair rfl rfl) p0Or)
      p0Nmem
  let p0Cast : CertRW [substNNF 10 .zero (.and natStepOpNNF (.nmem (.var 10) 0)), .mem .zero 0] :=
    certCast (by simp [natStepOpNNF, substNNF, substTerm]) p0And
  let p0Ex : CertRW [dualNNF Cl, .mem .zero 0] :=
    ⟨.exNum [.mem .zero 0] 10 (.and natStepOpNNF (.nmem (.var 10) 0)) .zero (by decide) p0Cast.1,
     by exact ⟨noShadowSeq_pair (noShadowing_dual hClNS) rfl, p0Cast.2⟩⟩
  -- Step 1: `[dual Cl, 1 ∈ V0]`
  let p1Eq : CertRW [.eq (numTerm 1) (.succ .zero)] := certEqRefl (numTerm 1)
  let p1And : CertRW [.and (.eq (numTerm 1) (.succ .zero)) (.mem .zero 0), dualNNF Cl] :=
    certAndIntro rfl rfl (noShadowSeq_singleton (noShadowing_dual hClNS))
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
        (noShadowSeq_pair rfl (noShadowing_dual hClNS)) p1Eq)
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
        (noShadowSeq_pair rfl (noShadowing_dual hClNS)) p0Ex)
  let p1AndCast : CertRW [substNNF 11 .zero (.and (.eq (numTerm 1) (.succ (.var 11))) (.mem (.var 11) 0)), dualNNF Cl] :=
    certCast (by simp [substNNF, substTerm, numTerm, numeral]) p1And
  let p1ExY : CertRW [.ex 11 (.and (.eq (numTerm 1) (.succ (.var 11))) (.mem (.var 11) 0)), dualNNF Cl] :=
    ⟨.exNum [dualNNF Cl] 11 (.and (.eq (numTerm 1) (.succ (.var 11))) (.mem (.var 11) 0)) .zero
       (by decide) p1AndCast.1,
     by exact ⟨noShadowSeq_pair rfl (noShadowing_dual hClNS), p1AndCast.2⟩⟩
  let p1Or : CertRW [substNNF 10 (numTerm 1) natStepOpNNF, dualNNF Cl] :=
    certCast (by simp [natStepOpNNF, substNNF, substTerm, numTerm, numeral])
      (certOrIntroRight (.eq (numTerm 1) .zero)
        (.ex 11 (.and (.eq (numTerm 1) (.succ (.var 11))) (.mem (.var 11) 0)))
        rfl rfl (noShadowSeq_singleton (noShadowing_dual hClNS)) p1ExY)
  let p1And2 : CertRW [.and (substNNF 10 (numTerm 1) natStepOpNNF) (.nmem (numTerm 1) 0),
                       dualNNF Cl, .mem (numTerm 1) 0] :=
    certAndIntro rfl rfl (noShadowSeq_pair (noShadowing_dual hClNS) rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple rfl (noShadowing_dual hClNS) rfl) p1Or)
      (certWk (fun f hf => by simp [dualNNF] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple rfl (noShadowing_dual hClNS) rfl) (certLitTaut (.mem (numTerm 1) 0) rfl))
  let p1And2Cast : CertRW [substNNF 10 (numTerm 1) (.and natStepOpNNF (.nmem (.var 10) 0)),
                           dualNNF Cl, .mem (numTerm 1) 0] :=
    certCast (by simp [natStepOpNNF, substNNF, substTerm, numTerm, numeral]) p1And2
  let p1ExRaw : CertRW [dualNNF Cl, dualNNF Cl, .mem (numTerm 1) 0] :=
    ⟨.exNum [dualNNF Cl, .mem (numTerm 1) 0] 10 (.and natStepOpNNF (.nmem (.var 10) 0)) (numTerm 1)
       (by decide) p1And2Cast.1,
     by exact ⟨noShadowSeq_triple (noShadowing_dual hClNS) (noShadowing_dual hClNS) rfl, p1And2Cast.2⟩⟩
  let p1Ex : CertRW [dualNNF Cl, .mem (numTerm 1) 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_pair (noShadowing_dual hClNS) rfl) p1ExRaw
  -- Step 2: `[dual Cl, 2 ∈ V0]`
  let p2Eq : CertRW [.eq (numTerm 2) (.succ (numTerm 1))] := certEqRefl (numTerm 2)
  let p2And : CertRW [.and (.eq (numTerm 2) (.succ (numTerm 1))) (.mem (numTerm 1) 0), dualNNF Cl] :=
    certAndIntro rfl rfl (noShadowSeq_singleton (noShadowing_dual hClNS))
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
        (noShadowSeq_pair rfl (noShadowing_dual hClNS)) p2Eq)
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
        (noShadowSeq_pair rfl (noShadowing_dual hClNS)) p1Ex)
  let p2AndCast : CertRW [substNNF 11 (numTerm 1) (.and (.eq (numTerm 2) (.succ (.var 11))) (.mem (.var 11) 0)), dualNNF Cl] :=
    certCast (by simp [substNNF, substTerm, numTerm, numeral]) p2And
  let p2ExY : CertRW [.ex 11 (.and (.eq (numTerm 2) (.succ (.var 11))) (.mem (.var 11) 0)), dualNNF Cl] :=
    ⟨.exNum [dualNNF Cl] 11 (.and (.eq (numTerm 2) (.succ (.var 11))) (.mem (.var 11) 0)) (numTerm 1)
       (by decide) p2AndCast.1,
     by exact ⟨noShadowSeq_pair rfl (noShadowing_dual hClNS), p2AndCast.2⟩⟩
  let p2Or : CertRW [substNNF 10 (numTerm 2) natStepOpNNF, dualNNF Cl] :=
    certCast (by simp [natStepOpNNF, substNNF, substTerm, numTerm, numeral])
      (certOrIntroRight (.eq (numTerm 2) .zero)
        (.ex 11 (.and (.eq (numTerm 2) (.succ (.var 11))) (.mem (.var 11) 0)))
        rfl rfl (noShadowSeq_singleton (noShadowing_dual hClNS)) p2ExY)
  let p2And2 : CertRW [.and (substNNF 10 (numTerm 2) natStepOpNNF) (.nmem (numTerm 2) 0),
                       dualNNF Cl, .mem (numTerm 2) 0] :=
    certAndIntro rfl rfl (noShadowSeq_pair (noShadowing_dual hClNS) rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple rfl (noShadowing_dual hClNS) rfl) p2Or)
      (certWk (fun f hf => by simp [dualNNF] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple rfl (noShadowing_dual hClNS) rfl) (certLitTaut (.mem (numTerm 2) 0) rfl))
  let p2And2Cast : CertRW [substNNF 10 (numTerm 2) (.and natStepOpNNF (.nmem (.var 10) 0)),
                           dualNNF Cl, .mem (numTerm 2) 0] :=
    certCast (by simp [natStepOpNNF, substNNF, substTerm, numTerm, numeral]) p2And2
  let p2ExRaw : CertRW [dualNNF Cl, dualNNF Cl, .mem (numTerm 2) 0] :=
    ⟨.exNum [dualNNF Cl, .mem (numTerm 2) 0] 10 (.and natStepOpNNF (.nmem (.var 10) 0)) (numTerm 2)
       (by decide) p2And2Cast.1,
     by exact ⟨noShadowSeq_triple (noShadowing_dual hClNS) (noShadowing_dual hClNS) rfl, p2And2Cast.2⟩⟩
  let p2Ex : CertRW [dualNNF Cl, .mem (numTerm 2) 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_pair (noShadowing_dual hClNS) rfl) p2ExRaw
  let pOr : CertRW [.or (dualNNF Cl) (.mem (numTerm 2) 0)] :=
    certPackOr (noShadowing_dual hClNS) rfl p2Ex
  let pOrCast : CertRW [substSetNNF 0 0 (.or (dualNNF Cl) (.mem (numTerm 2) 0))] :=
    certCast (by simp [Cl, idClosedNNF, natStepOpNNF, dualNNF, substSetNNF]) pOr
  ⟨.allSet [] 0 (.or (dualNNF Cl) (.mem (numTerm 2) 0)) 0
     (by decide)
     (fun _ h => by cases h)
     (by decide)
     pOrCast.1,
   by exact ⟨noShadowSeq_singleton (idStageNNF_noShadowing 10 0 natStepOpNNF (numTerm 2) hOpNS), pOrCast.2⟩⟩

/-- Benchmark 6 (`PREMISE_WEIGHT_L1_NORM_BOUND`): 3-factor `|c| ≤ 8` telescoping
    `[6, 7, 5]` → `listProdNat [6, 7, 5] = 210 ≤ 8^3 = 512`! -/
def bench_weight_l1_telescoping_3 : CertRW [weightL1TelescopingSpecForm [6, 7, 5]] :=
  certEvalWeightL1Telescoping [6, 7, 5] (fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide)

/-- **Unified Certification Theorem (`all_r2_c6_graph_and_id1_bridge_certified`):**
    Simultaneously certifies `checkDomain`, `noShadowingNNF = true`, and `< tower 5` across
    the 6-law master bridge certificate, all 6 live ground/second-order benchmarks, and the
    `good_for` positive/negative no-shadowing verdicts! -/
theorem all_r2_c6_graph_and_id1_bridge_certified :
    checkDomain certR2C6GraphAndL1BridgeFull.1 ∧
    noShadowingNNF [] [] r2C6GraphAndL1BridgeFullForm = true ∧
    rwLen certR2C6GraphAndL1BridgeFull.1 < tower 5 ∧
    checkDomain bench_trials_graph_1.1 ∧
    checkDomain bench_word_count_graph_2_1.1 ∧
    checkDomain bench_pos_pair_graph_2_3.1 ∧
    checkDomain bench_sum_words_rec_chain_3.1 ∧
    checkDomain bench_id1_intro_nat_2.1 ∧
    checkDomain bench_weight_l1_telescoping_3.1 ∧
    noShadowingNNF [] []
      (goodForNNF 4210
        (.ex 4240 (.eq (.var 4240) (.var 4210)))
        (.all 4220 (.all 4221 (.ex 4230 (.eq (.var 4230) (.var 4220)))))) = true ∧
    noShadowingNNF [] []
      (goodForNNF 4210
        (.ex 4210 (.eq (.var 4210) (.var 4210)))
        (.all 4220 (.all 4221 (.ex 4230 (.eq (.var 4230) (.var 4220)))))) = false :=
  ⟨certR2C6GraphAndL1BridgeFull.2,
   r2C6GraphAndL1BridgeFullForm_noShadowing,
   certR2C6GraphAndL1BridgeFull_rwLen_lt_tower_5,
   bench_trials_graph_1.2,
   bench_word_count_graph_2_1.2,
   bench_pos_pair_graph_2_3.2,
   bench_sum_words_rec_chain_3.2,
   bench_id1_intro_nat_2.2,
   bench_weight_l1_telescoping_3.2,
   goodForNNF_admissible_template_noShadow,
   goodForNNF_shadowed_v4210_rejected⟩

end ProtocolC.R2C6SpectralWildGraphAndID1BridgeRW
