/-
  Protocol C — Agent `PC-SHARD-ADMISS`: Proactive Kernel Admissibility & `F-SHADOW-01`
  Audit Across All Embedded Live Proof Shard Formulas
  ======================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus, LiveShardChecks,
  RealShardReplay, AlphaNormalizationNoShadow, AlphaNormProofLifting}` ONLY — ZERO Mathlib,
  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Proactively kernel-audits ALL 8 embedded live shard target formulas across
  `ProtocolC.LiveShardChecks` (4 formulas + the full parametric `f1Formula k` family) and
  `ProtocolC.RealShardReplay` (4 formulas) under the exact 1-to-1 structural translation
  `VerifiedReplay.Formula → TargetCalculus.Form → TargetCalculus.NNFForm` (both `.pos` and
  `.neg` polarities):

  - **6 of 8 live shard targets are 100% CLEAN (`noShadowingNNF = true` on BOTH polarities,
    `alphaNormIfShadowed = id` with ZERO `nnfLen` overhead):**
      1. `arith_comm_assoc_target` (`LiveShardChecks`, 72L): clean, closed, arithmetic, `ast=24`, `nnfLen=(221, 223)`
      2. `p10_1_target` (`LiveShardChecks`, 310L): clean, closed, arithmetic, `ast=42`, `nnfLen=(78767, 78768)`
      3. `p10_1_downstream_target` (`LiveShardChecks`, 3-node bridge): clean, closed, arithmetic, `ast=45`, `nnfLen=(78655, 78658)`
      4. `f1_99_root_formula` (`LiveShardChecks`, 104-node root + universal `∀ k, f1Formula k`): clean, closed, arithmetic, `ast=463`, `nnfLen=(463, 464)`
      5. `m1d_pow2_total_unique_target` (`RealShardReplay`, 81L): clean, closed, second-order (`isArithmetic=false`), `ast=240`, `nnfLen=(4760, 4760)`
      6. `p9_1_row_major_and_side_match_target` (`RealShardReplay`, 620L): clean, closed, arithmetic, `ast=175`, `nnfLen=(37757, 37767)`

  - **2 of 8 live shard targets GENUINELY FAIL `noShadowingNNF [] []` (`= false` on BOTH
    polarities) — REAL PROACTIVE `F-SHADOW-01` CATCH!**
      7. `p3_1c_finite_grid_pigeonhole_target` (`RealShardReplay`, E11 P3-1c, 169L):
         - Outer `∀ v52` (`rs_f30`) is shadowed TWICE inside its body (`rs_f19` and `rs_f20`),
           giving exact constructive witness `findShadowedBinders [] [] = [("num", 52), ("num", 52)]`.
         - Remediated cleanly by `canonAlphaNormNNF`: `noShadowingNNF = true` on BOTH polarities,
           exact `(ℕ, 𝒫(ℕ))` semantic preservation (`canonAlphaNormNNF_holds_iff`), exact
           `dualNNF` cut-commutation (`canonAlphaNormNNF_dualNNF`), exact `nnfAstSize = 101`,
           and unary `nnfLen` shrinks `33.7×` (`14,579 → 433`)!
      8. `e11_r2_cross_cut_target` (`RealShardReplay`, E11+R2 cross-cut `M1d ∧ P3-1c`):
         - Inherits the exact same 2 shadowed `v52` occurrences from `P3-1c`, giving
           `findShadowedBinders [] [] = [("num", 52), ("num", 52)]`.
         - Remediated cleanly by `canonAlphaNormNNF`: `noShadowingNNF = true` on BOTH polarities,
           exact `(ℕ, 𝒫(ℕ))` semantic preservation, exact `dualNNF` cut-commutation, exact
           `nnfAstSize = 342`, and unary `nnfLen` shrinks `8.5×` (`19,340 → 2,274`)!

  - **All 8 of 8** live shard targets are 100% closed (`freeVarsNNF = []` and
    `freeSetVarsNNF = []` on both polarities).
-/
import ProtocolC.TargetCalculus
import ProtocolC.LiveShardChecks
import ProtocolC.RealShardReplay
import ProtocolC.AlphaNormalizationNoShadow
import ProtocolC.AlphaNormProofLifting

namespace ProtocolC.LiveShardAdmissibilityAudit

open ProtocolC.TargetCalculus
open ProtocolC.LiveShardChecks
open ProtocolC.RealShardReplay
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting

/-! ## Part 1: 1-to-1 Formula Bridge (`VerifiedReplay.Formula → TargetCalculus.Form`)
    & Sound-and-Complete Shadowing Witness (`findShadowedBinders`) -/

/-- Exact 1-to-1 structural translation from `VerifiedReplay.Term` to `TargetCalculus.Term`. -/
def vrToTCTerm : ProtocolC.VerifiedReplay.Term → Term
  | .zero => .zero
  | .var k => .var k
  | .succ t => .succ (vrToTCTerm t)
  | .add t1 t2 => .add (vrToTCTerm t1) (vrToTCTerm t2)
  | .mul t1 t2 => .mul (vrToTCTerm t1) (vrToTCTerm t2)

/-- Exact 1-to-1 structural translation from `VerifiedReplay.Formula` to `TargetCalculus.Form`. -/
def vrToTCForm : ProtocolC.VerifiedReplay.Formula → Form
  | .eq t1 t2 => .eq (vrToTCTerm t1) (vrToTCTerm t2)
  | .mem t X => .mem (vrToTCTerm t) X
  | .not f => .neg (vrToTCForm f)
  | .and f1 f2 => .and (vrToTCForm f1) (vrToTCForm f2)
  | .or f1 f2 => .or (vrToTCForm f1) (vrToTCForm f2)
  | .imp f1 f2 => .imp (vrToTCForm f1) (vrToTCForm f2)
  | .allN x f => .all x (vrToTCForm f)
  | .exN x f => .ex x (vrToTCForm f)
  | .allS X f => .allSet X (vrToTCForm f)
  | .exS X f => .exSet X (vrToTCForm f)

/-- Positive-polarity NNF of an embedded `VerifiedReplay.Formula`. -/
abbrev shardPosNNF (f : ProtocolC.VerifiedReplay.Formula) : NNFForm :=
  nnf (vrToTCForm f) .pos

/-- Negative-polarity NNF of an embedded `VerifiedReplay.Formula`. -/
abbrev shardNegNNF (f : ProtocolC.VerifiedReplay.Formula) : NNFForm :=
  nnf (vrToTCForm f) .neg

theorem shardNegNNF_eq_dual (f : ProtocolC.VerifiedReplay.Formula) :
    shardNegNNF f = dualNNF (shardPosNNF f) := by
  simp only [shardNegNNF, shardPosNNF, dualNNF_nnf, Polarity.flip]

/-- Constructive shadowing witness collector: returns every shadowed binder occurrence
    `("num", x)` or `("set", X)` in traversal order. -/
def findShadowedBinders (ns ss : List Nat) : NNFForm → List (String × Nat)
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => []
  | .and a b | .or a b => findShadowedBinders ns ss a ++ findShadowedBinders ns ss b
  | .all x a | .ex x a =>
    (if x ∈ ns then [("num", x)] else []) ++ findShadowedBinders (x :: ns) ss a
  | .allSet X a | .exSet X a =>
    (if X ∈ ss then [("set", X)] else []) ++ findShadowedBinders ns (X :: ss) a

private theorem list_append_isEmpty {α : Type} (l1 l2 : List α) :
    (l1 ++ l2).isEmpty = (l1.isEmpty && l2.isEmpty) := by
  cases l1 <;> rfl

/-- Exact soundness and completeness of `findShadowedBinders`:
    `noShadowingNNF ns ss φ = true` iff `findShadowedBinders ns ss φ` is empty! -/
theorem noShadowingNNF_eq_findShadowedBinders_isEmpty (ns ss : List Nat) (φ : NNFForm) :
    noShadowingNNF ns ss φ = (findShadowedBinders ns ss φ).isEmpty := by
  induction φ generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and a b iha ihb | or a b iha ihb =>
    simp only [noShadowingNNF, findShadowedBinders, list_append_isEmpty, iha, ihb]
  | all x a ih | ex x a ih =>
    simp only [noShadowingNNF, findShadowedBinders, list_append_isEmpty]
    by_cases hx : x ∈ ns
    · simp [hx]
    · simp [hx, ih]
  | allSet X a ih | exSet X a ih =>
    simp only [noShadowingNNF, findShadowedBinders, list_append_isEmpty]
    by_cases hX : X ∈ ss
    · simp [hX]
    · simp [hX, ih]

/-- Exact duality of `findShadowedBinders`: negating an NNF preserves the exact list of
    shadowed binder occurrences. -/
theorem findShadowedBinders_dualNNF (ns ss : List Nat) (φ : NNFForm) :
    findShadowedBinders ns ss (dualNNF φ) = findShadowedBinders ns ss φ := by
  induction φ generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and a b iha ihb | or a b iha ihb =>
    simp only [dualNNF, findShadowedBinders, iha, ihb]
  | all x a ih | ex x a ih =>
    simp only [dualNNF, findShadowedBinders, ih]
  | allSet X a ih | exSet X a ih =>
    simp only [dualNNF, findShadowedBinders, ih]

/-- Helper: negative-polarity numeric closedness follows in `O(1)` from positive closedness. -/
theorem freeVarsNNF_dual_nil {φ : NNFForm} (h : freeVarsNNF φ = []) :
    freeVarsNNF (dualNNF φ) = [] := by
  cases h' : freeVarsNNF (dualNNF φ) with
  | nil => rfl
  | cons x xs =>
    have hmem : x ∈ freeVarsNNF (dualNNF φ) := by rw [h']; exact List.mem_cons_self
    rw [mem_freeVarsNNF_dual, h] at hmem
    cases hmem

/-- Helper: negative-polarity set closedness follows in `O(1)` from positive closedness. -/
theorem freeSetVarsNNF_dual_nil {φ : NNFForm} (h : freeSetVarsNNF φ = []) :
    freeSetVarsNNF (dualNNF φ) = [] := by
  cases h' : freeSetVarsNNF (dualNNF φ) with
  | nil => rfl
  | cons X Xs =>
    have hmem : X ∈ freeSetVarsNNF (dualNNF φ) := by rw [h']; exact List.mem_cons_self
    rw [mem_freeSetVarsNNF_dual, h] at hmem
    cases hmem

/-- Helper: `isArithmeticNNF` is invariant under `dualNNF`. -/
theorem isArithmeticNNF_dualNNF (φ : NNFForm) :
    isArithmeticNNF (dualNNF φ) = isArithmeticNNF φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and a b iha ihb | or a b iha ihb => simp only [dualNNF, isArithmeticNNF, iha, ihb]
  | all _ _ ih | ex _ _ ih => simp only [dualNNF, isArithmeticNNF, ih]
  | allSet _ _ _ | exSet _ _ _ => rfl

/-- Helper: `nnfAstSize` is invariant under `dualNNF`. -/
theorem nnfAstSize_dualNNF (φ : NNFForm) :
    nnfAstSize (dualNNF φ) = nnfAstSize φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and a b iha ihb | or a b iha ihb => simp only [dualNNF, nnfAstSize, iha, ihb]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp only [dualNNF, nnfAstSize, ih]

/-- Universal cleanliness of EVERY node in the `f1Formula k` 104-node chain (`LiveShardChecks`):
    quantifier-free closed ground arithmetic equation, hence zero shadowing on both polarities! -/
theorem f1TermAux_vars_nil (fuel k : Nat) : termVars (vrToTCTerm (f1TermAux fuel k)) = [] := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    unfold f1TermAux
    split
    · rfl
    · split
      · rfl
      · split
        · simp [vrToTCTerm, termVars, ih]
        · simp [vrToTCTerm, termVars, ih]

theorem f1Term_vars_nil (k : Nat) : termVars (vrToTCTerm (f1Term k)) = [] :=
  f1TermAux_vars_nil 12 k

theorem f1Formula_admissible_all (k : Nat) :
    noShadowingNNF [] [] (shardPosNNF (f1Formula k)) = true ∧
    noShadowingNNF [] [] (shardNegNNF (f1Formula k)) = true ∧
    freeVarsNNF (shardPosNNF (f1Formula k)) = [] ∧
    freeSetVarsNNF (shardPosNNF (f1Formula k)) = [] ∧
    isArithmeticNNF (shardPosNNF (f1Formula k)) = true := by
  simp [shardPosNNF, shardNegNNF, f1Formula, vrToTCForm, vrToTCTerm, nnf,
    noShadowingNNF, freeVarsNNF, freeSetVarsNNF, isArithmeticNNF, termVars, f1Term_vars_nil]

section LiveShardChecksAudit

set_option Elab.async false
set_option maxRecDepth 262144
set_option maxHeartbeats 1200000

/-! ## Part 2: Complete Admissibility Certificates for the 6 CLEAN Live Shard Targets -/

/-- **Shard 1 (`arith_comm_assoc_target`, `LiveShardChecks`, 72L)**:
    100% CLEAN (`noShadowingNNF = true` on BOTH polarities, `alphaNormIfShadowed = id`),
    closed, pure first-order arithmetic, `ast = 24`, `nnfLen = (221, 223)`. -/
theorem shard1_arith_comm_assoc_clean :
    noShadowingNNF [] [] (shardPosNNF arith_comm_assoc_target) = true ∧
    noShadowingNNF [] [] (shardNegNNF arith_comm_assoc_target) = true ∧
    alphaNormIfShadowed (shardPosNNF arith_comm_assoc_target) = shardPosNNF arith_comm_assoc_target ∧
    alphaNormIfShadowed (shardNegNNF arith_comm_assoc_target) = shardNegNNF arith_comm_assoc_target ∧
    freeVarsNNF (shardPosNNF arith_comm_assoc_target) = [] ∧
    freeSetVarsNNF (shardPosNNF arith_comm_assoc_target) = [] ∧
    freeVarsNNF (shardNegNNF arith_comm_assoc_target) = [] ∧
    freeSetVarsNNF (shardNegNNF arith_comm_assoc_target) = [] ∧
    isArithmeticNNF (shardPosNNF arith_comm_assoc_target) = true ∧
    nnfAstSize (shardPosNNF arith_comm_assoc_target) = 24 ∧
    nnfLen (shardPosNNF arith_comm_assoc_target) = 221 ∧
    nnfLen (shardNegNNF arith_comm_assoc_target) = 223 := by
  have hpos : noShadowingNNF [] [] (shardPosNNF arith_comm_assoc_target) = true := rfl
  have hneg : noShadowingNNF [] [] (shardNegNNF arith_comm_assoc_target) = true := by
    rw [shardNegNNF_eq_dual, noShadowingNNF_dualNNF]; exact hpos
  have hfv : freeVarsNNF (shardPosNNF arith_comm_assoc_target) = [] := rfl
  have hfsv : freeSetVarsNNF (shardPosNNF arith_comm_assoc_target) = [] := rfl
  exact ⟨hpos, hneg,
    alphaNormIfShadowed_eq_self_of_noShadow hpos,
    alphaNormIfShadowed_eq_self_of_noShadow hneg,
    hfv, hfsv,
    shardNegNNF_eq_dual _ ▸ freeVarsNNF_dual_nil hfv,
    shardNegNNF_eq_dual _ ▸ freeSetVarsNNF_dual_nil hfsv,
    rfl, rfl, rfl, rfl⟩

/-- **Shard 2 (`p10_1_target`, `LiveShardChecks`, 310L)**:
    100% CLEAN (`noShadowingNNF = true` on BOTH polarities, `alphaNormIfShadowed = id`),
    closed, pure first-order arithmetic, `ast = 42`, `nnfLen = (78767, 78768)`. -/
theorem shard2_p10_1_clean :
    noShadowingNNF [] [] (shardPosNNF p10_1_target) = true ∧
    noShadowingNNF [] [] (shardNegNNF p10_1_target) = true ∧
    alphaNormIfShadowed (shardPosNNF p10_1_target) = shardPosNNF p10_1_target ∧
    alphaNormIfShadowed (shardNegNNF p10_1_target) = shardNegNNF p10_1_target ∧
    freeVarsNNF (shardPosNNF p10_1_target) = [] ∧
    freeSetVarsNNF (shardPosNNF p10_1_target) = [] ∧
    freeVarsNNF (shardNegNNF p10_1_target) = [] ∧
    freeSetVarsNNF (shardNegNNF p10_1_target) = [] ∧
    isArithmeticNNF (shardPosNNF p10_1_target) = true ∧
    nnfAstSize (shardPosNNF p10_1_target) = 42 ∧
    nnfLen (shardPosNNF p10_1_target) = 78767 ∧
    nnfLen (shardNegNNF p10_1_target) = 78768 := by
  have hpos : noShadowingNNF [] [] (shardPosNNF p10_1_target) = true := rfl
  have hneg : noShadowingNNF [] [] (shardNegNNF p10_1_target) = true := by
    rw [shardNegNNF_eq_dual, noShadowingNNF_dualNNF]; exact hpos
  have hfv : freeVarsNNF (shardPosNNF p10_1_target) = [] := rfl
  have hfsv : freeSetVarsNNF (shardPosNNF p10_1_target) = [] := rfl
  exact ⟨hpos, hneg,
    alphaNormIfShadowed_eq_self_of_noShadow hpos,
    alphaNormIfShadowed_eq_self_of_noShadow hneg,
    hfv, hfsv,
    shardNegNNF_eq_dual _ ▸ freeVarsNNF_dual_nil hfv,
    shardNegNNF_eq_dual _ ▸ freeSetVarsNNF_dual_nil hfsv,
    rfl, rfl, rfl, rfl⟩

/-- **Shard 3 (`p10_1_downstream_target`, `LiveShardChecks`, 3-node bridge)**:
    100% CLEAN (`noShadowingNNF = true` on BOTH polarities, `alphaNormIfShadowed = id`),
    closed, pure first-order arithmetic, `ast = 45`, `nnfLen = (78655, 78658)`. -/
theorem shard3_p10_1_downstream_clean :
    noShadowingNNF [] [] (shardPosNNF p10_1_downstream_target) = true ∧
    noShadowingNNF [] [] (shardNegNNF p10_1_downstream_target) = true ∧
    alphaNormIfShadowed (shardPosNNF p10_1_downstream_target) = shardPosNNF p10_1_downstream_target ∧
    alphaNormIfShadowed (shardNegNNF p10_1_downstream_target) = shardNegNNF p10_1_downstream_target ∧
    freeVarsNNF (shardPosNNF p10_1_downstream_target) = [] ∧
    freeSetVarsNNF (shardPosNNF p10_1_downstream_target) = [] ∧
    freeVarsNNF (shardNegNNF p10_1_downstream_target) = [] ∧
    freeSetVarsNNF (shardNegNNF p10_1_downstream_target) = [] ∧
    isArithmeticNNF (shardPosNNF p10_1_downstream_target) = true ∧
    nnfAstSize (shardPosNNF p10_1_downstream_target) = 45 ∧
    nnfLen (shardPosNNF p10_1_downstream_target) = 78655 ∧
    nnfLen (shardNegNNF p10_1_downstream_target) = 78658 := by
  have hpos : noShadowingNNF [] [] (shardPosNNF p10_1_downstream_target) = true := rfl
  have hneg : noShadowingNNF [] [] (shardNegNNF p10_1_downstream_target) = true := by
    rw [shardNegNNF_eq_dual, noShadowingNNF_dualNNF]; exact hpos
  have hfv : freeVarsNNF (shardPosNNF p10_1_downstream_target) = [] := rfl
  have hfsv : freeSetVarsNNF (shardPosNNF p10_1_downstream_target) = [] := rfl
  exact ⟨hpos, hneg,
    alphaNormIfShadowed_eq_self_of_noShadow hpos,
    alphaNormIfShadowed_eq_self_of_noShadow hneg,
    hfv, hfsv,
    shardNegNNF_eq_dual _ ▸ freeVarsNNF_dual_nil hfv,
    shardNegNNF_eq_dual _ ▸ freeSetVarsNNF_dual_nil hfsv,
    rfl, rfl, rfl, rfl⟩

/-- **Shard 4 (`f1_99_root_formula`, `LiveShardChecks`, 104-node root)**:
    100% CLEAN (`noShadowingNNF = true` on BOTH polarities, `alphaNormIfShadowed = id`),
    closed, pure first-order arithmetic, `ast = 463`, `nnfLen = (463, 464)`. -/
theorem shard4_f1_99_root_clean :
    noShadowingNNF [] [] (shardPosNNF f1_99_root_formula) = true ∧
    noShadowingNNF [] [] (shardNegNNF f1_99_root_formula) = true ∧
    alphaNormIfShadowed (shardPosNNF f1_99_root_formula) = shardPosNNF f1_99_root_formula ∧
    alphaNormIfShadowed (shardNegNNF f1_99_root_formula) = shardNegNNF f1_99_root_formula ∧
    freeVarsNNF (shardPosNNF f1_99_root_formula) = [] ∧
    freeSetVarsNNF (shardPosNNF f1_99_root_formula) = [] ∧
    freeVarsNNF (shardNegNNF f1_99_root_formula) = [] ∧
    freeSetVarsNNF (shardNegNNF f1_99_root_formula) = [] ∧
    isArithmeticNNF (shardPosNNF f1_99_root_formula) = true ∧
    nnfAstSize (shardPosNNF f1_99_root_formula) = 463 ∧
    nnfLen (shardPosNNF f1_99_root_formula) = 463 ∧
    nnfLen (shardNegNNF f1_99_root_formula) = 464 := by
  have hpos : noShadowingNNF [] [] (shardPosNNF f1_99_root_formula) = true := rfl
  have hneg : noShadowingNNF [] [] (shardNegNNF f1_99_root_formula) = true := by
    rw [shardNegNNF_eq_dual, noShadowingNNF_dualNNF]; exact hpos
  have hfv : freeVarsNNF (shardPosNNF f1_99_root_formula) = [] := rfl
  have hfsv : freeSetVarsNNF (shardPosNNF f1_99_root_formula) = [] := rfl
  exact ⟨hpos, hneg,
    alphaNormIfShadowed_eq_self_of_noShadow hpos,
    alphaNormIfShadowed_eq_self_of_noShadow hneg,
    hfv, hfsv,
    shardNegNNF_eq_dual _ ▸ freeVarsNNF_dual_nil hfv,
    shardNegNNF_eq_dual _ ▸ freeSetVarsNNF_dual_nil hfsv,
    rfl, rfl, rfl, rfl⟩

/-- **Shard 5 (`m1d_pow2_total_unique_target`, `RealShardReplay`, 81L)**:
    100% CLEAN (`noShadowingNNF = true` on BOTH polarities, `alphaNormIfShadowed = id`),
    closed, second-order (`∀ X1`, `isArithmeticNNF = false`), `ast = 240`, `nnfLen = (4760, 4760)`. -/
theorem shard5_m1d_pow2_clean :
    noShadowingNNF [] [] (shardPosNNF m1d_pow2_total_unique_target) = true ∧
    noShadowingNNF [] [] (shardNegNNF m1d_pow2_total_unique_target) = true ∧
    alphaNormIfShadowed (shardPosNNF m1d_pow2_total_unique_target) = shardPosNNF m1d_pow2_total_unique_target ∧
    alphaNormIfShadowed (shardNegNNF m1d_pow2_total_unique_target) = shardNegNNF m1d_pow2_total_unique_target ∧
    freeVarsNNF (shardPosNNF m1d_pow2_total_unique_target) = [] ∧
    freeSetVarsNNF (shardPosNNF m1d_pow2_total_unique_target) = [] ∧
    freeVarsNNF (shardNegNNF m1d_pow2_total_unique_target) = [] ∧
    freeSetVarsNNF (shardNegNNF m1d_pow2_total_unique_target) = [] ∧
    isArithmeticNNF (shardPosNNF m1d_pow2_total_unique_target) = false ∧
    nnfAstSize (shardPosNNF m1d_pow2_total_unique_target) = 240 ∧
    nnfLen (shardPosNNF m1d_pow2_total_unique_target) = 4760 ∧
    nnfLen (shardNegNNF m1d_pow2_total_unique_target) = 4760 := by
  have hpos : noShadowingNNF [] [] (shardPosNNF m1d_pow2_total_unique_target) = true := rfl
  have hneg : noShadowingNNF [] [] (shardNegNNF m1d_pow2_total_unique_target) = true := by
    rw [shardNegNNF_eq_dual, noShadowingNNF_dualNNF]; exact hpos
  have hfv : freeVarsNNF (shardPosNNF m1d_pow2_total_unique_target) = [] := rfl
  have hfsv : freeSetVarsNNF (shardPosNNF m1d_pow2_total_unique_target) = [] := rfl
  exact ⟨hpos, hneg,
    alphaNormIfShadowed_eq_self_of_noShadow hpos,
    alphaNormIfShadowed_eq_self_of_noShadow hneg,
    hfv, hfsv,
    shardNegNNF_eq_dual _ ▸ freeVarsNNF_dual_nil hfv,
    shardNegNNF_eq_dual _ ▸ freeSetVarsNNF_dual_nil hfsv,
    rfl, rfl, rfl, rfl⟩

/-- **Shard 7 (`p9_1_row_major_and_side_match_target`, `RealShardReplay`, 620L)**:
    100% CLEAN (`noShadowingNNF = true` on BOTH polarities, `alphaNormIfShadowed = id`),
    closed, pure first-order arithmetic, `ast = 175`, `nnfLen = (37757, 37767)`. -/
theorem shard7_p9_1_row_major_clean :
    noShadowingNNF [] [] (shardPosNNF p9_1_row_major_and_side_match_target) = true ∧
    noShadowingNNF [] [] (shardNegNNF p9_1_row_major_and_side_match_target) = true ∧
    alphaNormIfShadowed (shardPosNNF p9_1_row_major_and_side_match_target) =
      shardPosNNF p9_1_row_major_and_side_match_target ∧
    alphaNormIfShadowed (shardNegNNF p9_1_row_major_and_side_match_target) =
      shardNegNNF p9_1_row_major_and_side_match_target ∧
    freeVarsNNF (shardPosNNF p9_1_row_major_and_side_match_target) = [] ∧
    freeSetVarsNNF (shardPosNNF p9_1_row_major_and_side_match_target) = [] ∧
    freeVarsNNF (shardNegNNF p9_1_row_major_and_side_match_target) = [] ∧
    freeSetVarsNNF (shardNegNNF p9_1_row_major_and_side_match_target) = [] ∧
    isArithmeticNNF (shardPosNNF p9_1_row_major_and_side_match_target) = true ∧
    nnfAstSize (shardPosNNF p9_1_row_major_and_side_match_target) = 175 ∧
    nnfLen (shardPosNNF p9_1_row_major_and_side_match_target) = 37757 ∧
    nnfLen (shardNegNNF p9_1_row_major_and_side_match_target) = 37767 := by
  have hpos : noShadowingNNF [] [] (shardPosNNF p9_1_row_major_and_side_match_target) = true := rfl
  have hneg : noShadowingNNF [] [] (shardNegNNF p9_1_row_major_and_side_match_target) = true := by
    rw [shardNegNNF_eq_dual, noShadowingNNF_dualNNF]; exact hpos
  have hfv : freeVarsNNF (shardPosNNF p9_1_row_major_and_side_match_target) = [] := rfl
  have hfsv : freeSetVarsNNF (shardPosNNF p9_1_row_major_and_side_match_target) = [] := rfl
  exact ⟨hpos, hneg,
    alphaNormIfShadowed_eq_self_of_noShadow hpos,
    alphaNormIfShadowed_eq_self_of_noShadow hneg,
    hfv, hfsv,
    shardNegNNF_eq_dual _ ▸ freeVarsNNF_dual_nil hfv,
    shardNegNNF_eq_dual _ ▸ freeSetVarsNNF_dual_nil hfsv,
    rfl, rfl, rfl, rfl⟩

/-! ## Part 3: Honest `F-SHADOW-01` Catches & Complete `canonAlphaNormNNF` Remediation
    on `p3_1c_finite_grid_pigeonhole_target` (Shard 6) & `e11_r2_cross_cut_target` (Shard 8) -/

/-- **Shard 6 (`p3_1c_finite_grid_pigeonhole_target`, `RealShardReplay`, E11 P3-1c, 169L) —
    HONEST SHADOWING CATCH + FULL `canonAlphaNormNNF` REMEDIATION**:
    - BEFORE normalization: `noShadowingNNF [] [] = false` on BOTH `.pos` and `.neg`, with exact
      constructive shadowing witness `[("num", 52), ("num", 52)]` (outer `∀ v52` in `rs_f30`
      shadowed inside `rs_f19` and `rs_f20`)!
    - Closed (`freeVarsNNF = []`, `freeSetVarsNNF = []` on both polarities), second-order
      (`∀ X20 ∀ X21`, `isArithmeticNNF = false`), `nnfAstSize = 101`, `nnfLen = (14579, 14574)`.
    - AFTER `canonAlphaNormNNF` remediation:
      * `noShadowingNNF [] [] = true` on BOTH polarities,
      * Exact `(ℕ, 𝒫(ℕ))` semantic preservation (`canonAlphaNormNNF_holds_iff`),
      * Exact cut-polarity commutation (`canonAlphaNormNNF (dualNNF φ) = dualNNF (canonAlphaNormNNF φ)`),
      * Exact `nnfAstSize = 101` preserved,
      * Unary `nnfLen` shrinks `33.7×` from `14,579` to `433`! -/
theorem shard6_p3_1c_shadowed_v52_and_remediated :
    noShadowingNNF [] [] (shardPosNNF p3_1c_finite_grid_pigeonhole_target) = false ∧
    noShadowingNNF [] [] (shardNegNNF p3_1c_finite_grid_pigeonhole_target) = false ∧
    findShadowedBinders [] [] (shardPosNNF p3_1c_finite_grid_pigeonhole_target) =
      [("num", 52), ("num", 52)] ∧
    findShadowedBinders [] [] (shardNegNNF p3_1c_finite_grid_pigeonhole_target) =
      [("num", 52), ("num", 52)] ∧
    freeVarsNNF (shardPosNNF p3_1c_finite_grid_pigeonhole_target) = [] ∧
    freeSetVarsNNF (shardPosNNF p3_1c_finite_grid_pigeonhole_target) = [] ∧
    freeVarsNNF (shardNegNNF p3_1c_finite_grid_pigeonhole_target) = [] ∧
    freeSetVarsNNF (shardNegNNF p3_1c_finite_grid_pigeonhole_target) = [] ∧
    isArithmeticNNF (shardPosNNF p3_1c_finite_grid_pigeonhole_target) = false ∧
    nnfAstSize (shardPosNNF p3_1c_finite_grid_pigeonhole_target) = 101 ∧
    nnfLen (shardPosNNF p3_1c_finite_grid_pigeonhole_target) = 14579 ∧
    nnfLen (shardNegNNF p3_1c_finite_grid_pigeonhole_target) = 14574 ∧
    noShadowingNNF [] [] (canonAlphaNormNNF (shardPosNNF p3_1c_finite_grid_pigeonhole_target)) = true ∧
    noShadowingNNF [] [] (canonAlphaNormNNF (shardNegNNF p3_1c_finite_grid_pigeonhole_target)) = true ∧
    (∀ env : Env,
      holdsNNF env (canonAlphaNormNNF (shardPosNNF p3_1c_finite_grid_pigeonhole_target)) ↔
        holdsNNF env (shardPosNNF p3_1c_finite_grid_pigeonhole_target)) ∧
    canonAlphaNormNNF (shardNegNNF p3_1c_finite_grid_pigeonhole_target) =
      dualNNF (canonAlphaNormNNF (shardPosNNF p3_1c_finite_grid_pigeonhole_target)) ∧
    nnfAstSize (canonAlphaNormNNF (shardPosNNF p3_1c_finite_grid_pigeonhole_target)) = 101 ∧
    nnfLen (canonAlphaNormNNF (shardPosNNF p3_1c_finite_grid_pigeonhole_target)) = 433 := by
  have hpos : noShadowingNNF [] [] (shardPosNNF p3_1c_finite_grid_pigeonhole_target) = false := rfl
  have hneg : noShadowingNNF [] [] (shardNegNNF p3_1c_finite_grid_pigeonhole_target) = false := by
    rw [shardNegNNF_eq_dual, noShadowingNNF_dualNNF]; exact hpos
  have hwit : findShadowedBinders [] [] (shardPosNNF p3_1c_finite_grid_pigeonhole_target) =
      [("num", 52), ("num", 52)] := rfl
  have hwitN : findShadowedBinders [] [] (shardNegNNF p3_1c_finite_grid_pigeonhole_target) =
      [("num", 52), ("num", 52)] := by
    rw [shardNegNNF_eq_dual, findShadowedBinders_dualNNF]; exact hwit
  have hfv : freeVarsNNF (shardPosNNF p3_1c_finite_grid_pigeonhole_target) = [] := rfl
  have hfsv : freeSetVarsNNF (shardPosNNF p3_1c_finite_grid_pigeonhole_target) = [] := rfl
  have hdual : canonAlphaNormNNF (shardNegNNF p3_1c_finite_grid_pigeonhole_target) =
      dualNNF (canonAlphaNormNNF (shardPosNNF p3_1c_finite_grid_pigeonhole_target)) := by
    rw [shardNegNNF_eq_dual, canonAlphaNormNNF_dualNNF]
  have hast : nnfAstSize (canonAlphaNormNNF (shardPosNNF p3_1c_finite_grid_pigeonhole_target)) = 101 := by
    rw [canonAlphaNormNNF_astSize_eq]; rfl
  exact ⟨hpos, hneg, hwit, hwitN,
    hfv, hfsv,
    shardNegNNF_eq_dual _ ▸ freeVarsNNF_dual_nil hfv,
    shardNegNNF_eq_dual _ ▸ freeSetVarsNNF_dual_nil hfsv,
    rfl, rfl, rfl, rfl,
    canonAlphaNormNNF_noShadowing _,
    canonAlphaNormNNF_noShadowing _,
    fun env => canonAlphaNormNNF_holds_iff env _,
    hdual, hast, rfl⟩

/-- **Shard 8 (`e11_r2_cross_cut_target`, `RealShardReplay`, E11+R2 cross-cut `M1d ∧ P3-1c`) —
    HONEST SHADOWING CATCH + FULL `canonAlphaNormNNF` REMEDIATION**:
    - BEFORE normalization: `noShadowingNNF [] [] = false` on BOTH `.pos` and `.neg`, inheriting
      the exact same 2 shadowed `v52` occurrences `[("num", 52), ("num", 52)]` from `P3-1c`!
    - Closed (`freeVarsNNF = []`, `freeSetVarsNNF = []` on both polarities), second-order
      (`isArithmeticNNF = false`), `nnfAstSize = 342`, `nnfLen = (19340, 19335)`.
    - AFTER `canonAlphaNormNNF` remediation:
      * `noShadowingNNF [] [] = true` on BOTH polarities,
      * Exact `(ℕ, 𝒫(ℕ))` semantic preservation (`canonAlphaNormNNF_holds_iff`),
      * Exact cut-polarity commutation (`canonAlphaNormNNF (dualNNF φ) = dualNNF (canonAlphaNormNNF φ)`),
      * Exact `nnfAstSize = 342` preserved,
      * Unary `nnfLen` shrinks `8.5×` from `19,340` to `2,274`! -/
theorem shard8_e11_r2_cross_cut_shadowed_v52_and_remediated :
    noShadowingNNF [] [] (shardPosNNF e11_r2_cross_cut_target) = false ∧
    noShadowingNNF [] [] (shardNegNNF e11_r2_cross_cut_target) = false ∧
    findShadowedBinders [] [] (shardPosNNF e11_r2_cross_cut_target) =
      [("num", 52), ("num", 52)] ∧
    findShadowedBinders [] [] (shardNegNNF e11_r2_cross_cut_target) =
      [("num", 52), ("num", 52)] ∧
    freeVarsNNF (shardPosNNF e11_r2_cross_cut_target) = [] ∧
    freeSetVarsNNF (shardPosNNF e11_r2_cross_cut_target) = [] ∧
    freeVarsNNF (shardNegNNF e11_r2_cross_cut_target) = [] ∧
    freeSetVarsNNF (shardNegNNF e11_r2_cross_cut_target) = [] ∧
    isArithmeticNNF (shardPosNNF e11_r2_cross_cut_target) = false ∧
    nnfAstSize (shardPosNNF e11_r2_cross_cut_target) = 342 ∧
    nnfLen (shardPosNNF e11_r2_cross_cut_target) = 19340 ∧
    nnfLen (shardNegNNF e11_r2_cross_cut_target) = 19335 ∧
    noShadowingNNF [] [] (canonAlphaNormNNF (shardPosNNF e11_r2_cross_cut_target)) = true ∧
    noShadowingNNF [] [] (canonAlphaNormNNF (shardNegNNF e11_r2_cross_cut_target)) = true ∧
    (∀ env : Env,
      holdsNNF env (canonAlphaNormNNF (shardPosNNF e11_r2_cross_cut_target)) ↔
        holdsNNF env (shardPosNNF e11_r2_cross_cut_target)) ∧
    canonAlphaNormNNF (shardNegNNF e11_r2_cross_cut_target) =
      dualNNF (canonAlphaNormNNF (shardPosNNF e11_r2_cross_cut_target)) ∧
    nnfAstSize (canonAlphaNormNNF (shardPosNNF e11_r2_cross_cut_target)) = 342 ∧
    nnfLen (canonAlphaNormNNF (shardPosNNF e11_r2_cross_cut_target)) = 2274 := by
  have hpos : noShadowingNNF [] [] (shardPosNNF e11_r2_cross_cut_target) = false := rfl
  have hneg : noShadowingNNF [] [] (shardNegNNF e11_r2_cross_cut_target) = false := by
    rw [shardNegNNF_eq_dual, noShadowingNNF_dualNNF]; exact hpos
  have hwit : findShadowedBinders [] [] (shardPosNNF e11_r2_cross_cut_target) =
      [("num", 52), ("num", 52)] := rfl
  have hwitN : findShadowedBinders [] [] (shardNegNNF e11_r2_cross_cut_target) =
      [("num", 52), ("num", 52)] := by
    rw [shardNegNNF_eq_dual, findShadowedBinders_dualNNF]; exact hwit
  have hfv : freeVarsNNF (shardPosNNF e11_r2_cross_cut_target) = [] := rfl
  have hfsv : freeSetVarsNNF (shardPosNNF e11_r2_cross_cut_target) = [] := rfl
  have hdual : canonAlphaNormNNF (shardNegNNF e11_r2_cross_cut_target) =
      dualNNF (canonAlphaNormNNF (shardPosNNF e11_r2_cross_cut_target)) := by
    rw [shardNegNNF_eq_dual, canonAlphaNormNNF_dualNNF]
  have hast : nnfAstSize (canonAlphaNormNNF (shardPosNNF e11_r2_cross_cut_target)) = 342 := by
    rw [canonAlphaNormNNF_astSize_eq]; rfl
  exact ⟨hpos, hneg, hwit, hwitN,
    hfv, hfsv,
    shardNegNNF_eq_dual _ ▸ freeVarsNNF_dual_nil hfv,
    shardNegNNF_eq_dual _ ▸ freeSetVarsNNF_dual_nil hfsv,
    rfl, rfl, rfl, rfl,
    canonAlphaNormNNF_noShadowing _,
    canonAlphaNormNNF_noShadowing _,
    fun env => canonAlphaNormNNF_holds_iff env _,
    hdual, hast, rfl⟩

/-! ## Part 4: Unified Headline Certificate Across All 8 Embedded Live Shard Formulas -/

/-- **Headline Proactive Live-Shard Admissibility Certificate**:
    Combines all 8 embedded live shard verdicts (`LiveShardChecks` + `RealShardReplay`):
    - **6 clean shards** (`arith_comm_assoc`, `p10_1`, `p10_1_downstream`, `f1_99_root` +
      universal `∀ k, f1Formula k`, `m1d_pow2_total_unique`, `p9_1_row_major`):
      `noShadowingNNF [] [] = true` on BOTH polarities, `alphaNormIfShadowed = id`, closed!
    - **2 shadowed shards** (`p3_1c_finite_grid_pigeonhole_target`, `e11_r2_cross_cut_target`):
      `noShadowingNNF [] [] = false` due exclusively to 2 shadowed `v52` binders, closed,
      AND fully remediated by `canonAlphaNormNNF` (`noShadowingNNF = true` on BOTH polarities,
      exact `(ℕ, 𝒫(ℕ))` semantics, exact `dualNNF` cut-commutation, `33.7×` / `8.5×` smaller
      unary `nnfLen`!). -/
theorem all_live_shards_admissibility_report :
    -- 6 clean shards: zero shadowing on both polarities + alphaNormIfShadowed = id
    (noShadowingNNF [] [] (shardPosNNF arith_comm_assoc_target) = true ∧
     noShadowingNNF [] [] (shardNegNNF arith_comm_assoc_target) = true) ∧
    (noShadowingNNF [] [] (shardPosNNF p10_1_target) = true ∧
     noShadowingNNF [] [] (shardNegNNF p10_1_target) = true) ∧
    (noShadowingNNF [] [] (shardPosNNF p10_1_downstream_target) = true ∧
     noShadowingNNF [] [] (shardNegNNF p10_1_downstream_target) = true) ∧
    (∀ k : Nat, noShadowingNNF [] [] (shardPosNNF (f1Formula k)) = true ∧
                noShadowingNNF [] [] (shardNegNNF (f1Formula k)) = true) ∧
    (noShadowingNNF [] [] (shardPosNNF m1d_pow2_total_unique_target) = true ∧
     noShadowingNNF [] [] (shardNegNNF m1d_pow2_total_unique_target) = true) ∧
    (noShadowingNNF [] [] (shardPosNNF p9_1_row_major_and_side_match_target) = true ∧
     noShadowingNNF [] [] (shardNegNNF p9_1_row_major_and_side_match_target) = true) ∧
    -- 2 shadowed shards (P3-1c & E11+R2 cross-cut): exact v52 catch + canonAlphaNormNNF remediation
    (noShadowingNNF [] [] (shardPosNNF p3_1c_finite_grid_pigeonhole_target) = false ∧
     findShadowedBinders [] [] (shardPosNNF p3_1c_finite_grid_pigeonhole_target) =
       [("num", 52), ("num", 52)] ∧
     noShadowingNNF [] [] (canonAlphaNormNNF (shardPosNNF p3_1c_finite_grid_pigeonhole_target)) = true ∧
     noShadowingNNF [] [] (canonAlphaNormNNF (shardNegNNF p3_1c_finite_grid_pigeonhole_target)) = true ∧
     nnfLen (canonAlphaNormNNF (shardPosNNF p3_1c_finite_grid_pigeonhole_target)) = 433) ∧
    (noShadowingNNF [] [] (shardPosNNF e11_r2_cross_cut_target) = false ∧
     findShadowedBinders [] [] (shardPosNNF e11_r2_cross_cut_target) =
       [("num", 52), ("num", 52)] ∧
     noShadowingNNF [] [] (canonAlphaNormNNF (shardPosNNF e11_r2_cross_cut_target)) = true ∧
     noShadowingNNF [] [] (canonAlphaNormNNF (shardNegNNF e11_r2_cross_cut_target)) = true ∧
     nnfLen (canonAlphaNormNNF (shardPosNNF e11_r2_cross_cut_target)) = 2274) :=
  ⟨⟨shard1_arith_comm_assoc_clean.1, shard1_arith_comm_assoc_clean.2.1⟩,
   ⟨shard2_p10_1_clean.1, shard2_p10_1_clean.2.1⟩,
   ⟨shard3_p10_1_downstream_clean.1, shard3_p10_1_downstream_clean.2.1⟩,
   fun k => ⟨(f1Formula_admissible_all k).1, (f1Formula_admissible_all k).2.1⟩,
   ⟨shard5_m1d_pow2_clean.1, shard5_m1d_pow2_clean.2.1⟩,
   ⟨shard7_p9_1_row_major_clean.1, shard7_p9_1_row_major_clean.2.1⟩,
   ⟨shard6_p3_1c_shadowed_v52_and_remediated.1,
    shard6_p3_1c_shadowed_v52_and_remediated.2.2.1,
    shard6_p3_1c_shadowed_v52_and_remediated.2.2.2.2.2.2.2.2.2.2.2.2.1,
    shard6_p3_1c_shadowed_v52_and_remediated.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    shard6_p3_1c_shadowed_v52_and_remediated.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
   ⟨shard8_e11_r2_cross_cut_shadowed_v52_and_remediated.1,
    shard8_e11_r2_cross_cut_shadowed_v52_and_remediated.2.2.1,
    shard8_e11_r2_cross_cut_shadowed_v52_and_remediated.2.2.2.2.2.2.2.2.2.2.2.2.1,
    shard8_e11_r2_cross_cut_shadowed_v52_and_remediated.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    shard8_e11_r2_cross_cut_shadowed_v52_and_remediated.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

end LiveShardChecksAudit

end ProtocolC.LiveShardAdmissibilityAudit
