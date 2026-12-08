/-
  Protocol C — S2b Common-Centre & Window-Charge Compilation
  (`CompiledE11CommonCentreWindowChargeRW`):
  Literal `checkDomain`-Certified `TargetCalculus.RWProof`s for Fixed-Bin Limits,
  Finite Fixed-Bin Obstructions, Committed Baseline / Arc / Radial-Tube / Angular-Charge
  Bounds, Compact & Linear Transition Mass, Window Barycentre, Transfer Margin, and
  Two-Centre Transport Budgets
  ================================================================================

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.*` ONLY — zero external library
  dependencies, zero placeholders, zero unchecked reflection, zero custom axioms;
  all verified declarations stay within `{propext, Classical.choice, Quot.sound}`).

  ### Honest Scope & Boundary
  This module certifies ONLY the pure subtraction-free Peano-arithmetic, dyadic-charge,
  order, and finite-measure budget `TargetCalculus.RWProof` (`CertRW`) laws backing the
  ten S2b common-centre & window-charge modules (`FixedBinLimit`, `FiniteFixedBinObstruction`,
  `CommittedBaseline`, `CommittedArcGeometry`, `CommittedRadialTube`, `CommittedAngularCharge`,
  `CompactTransitionMass`, `LinearTransitionCharge`, `WindowBarycentre`, `SelectedWindowNames`)
  and the two accompanying S2b / two-centre notes:

  1. **Fixed-Bin Limit & Finite Fixed-Bin Obstruction (`C1`–`C2`):**
     - `fixedBinSimultaneousCoverageForm` (`C1`, `FixedBinLimit.simultaneous`):
       `511 * L ≤ 512 * I → 511 * L ≤ 512 * J → U ≤ L → U + K = I + J → 255 * L ≤ 256 * K`.
     - `finiteFixedBinObstructionForm` (`C2`, `FiniteFixedBinObstruction.fails`):
       `0 < L → ei + ej ≤ L → 511 * L ≤ 512 * ei → 512 * ej < 511 * L` (hence `¬(511 * L ≤ 512 * ej)`).
  2. **Committed Baseline, Arc Geometry, Radial Tube & Angular Charge (`C3`–`C7`):**
     - `committedBaselineResidualForm` (`C3`, `CommittedBaseline.residual`):
       `0 < d → K * d = 8 → (20 * K) * (1026 * d^3) < 262144 * d^2`.
     - `committedBaselineCollarReserveForm` (`C4`, `CommittedBaseline.reference`):
       `J ≤ V + B → B ≤ e1 + e2 → e1 ≤ e → e2 ≤ e → 1026 * e < J → 1024 * e < V`.
     - `committedArcCollarAreaForm` (`C5`, `CommittedArcGeometry.collarArea`):
       `D ≤ Pc → (32768 * Pc) * Pk ≤ Pg → ((1088 * D) * 16) * Pk ≤ Pg`.
     - `committedArcAndRadialTubeLipschitzForm` (`C6`, `CommittedArcGeometry.slot` & `CommittedRadialTube.slot`):
       `r ≤ 2 * U → pi ≤ 4 * U → s ≤ e → dr ≤ e → (r * (2 * pi * s) ≤ 16 * U^2 * e) ∧ (dr * U + 2 * pi * s ≤ 16 * U * e)`.
     - `committedAngularChargeMarkovRetainForm` (`C7`, `CommittedAngularCharge.retain`):
       `(0 < η → 512 * η = A → 1024 * e < V → I ≤ 2 * (e * A) → I < η * V) ∧ (cut + η = A → A ≤ S + f → f < η → cut < S)`.
  3. **Compact/Linear Transition Mass, Window Barycentre, Transfer Margin & Two-Centre Transport (`C8`–`C12`):**
     - `compactTransitionMassPigeonholeForm` (`C8`, `CompactTransitionMass.local_`):
       `(0 < t → S(N) * t = a → M ≤ N * t → M < a) ∧ (m ≤ r1 + r2 → s * r1 ≤ b1 → s * r2 ≤ b2 → s * m ≤ b1 + b2)`.
     - `linearTransitionChargePigeonholeForm` (`C9`, `LinearTransitionCharge.charge`):
       `(0 < U → (40 * K) * e = U → (20 * K) * e < U) ∧ (0 < K → (40 * K) * e = U → e < T → U < 40 * (K * T))`.
     - `windowBarycentreAndSelectedMarginForm` (`C10`, `WindowBarycentre.lower` & `SelectedWindowNames.horizontal`):
       `(a ≤ b → c ≤ d → b * d ≤ e → a * c ≤ e) ∧ ((20 * a) * b + c < d → (20 * a) * b < d)`.
     - `finiteTransferMargin2EpsForm` (`C11`, S2b finite transfer margin `2ε < min_e M_e`):
       `Me ≤ R + (L1 + L2) → L1 ≤ eps → L2 ≤ eps → m ≤ Me → 2 * eps < m → 0 < R`.
     - `finiteTwoCentreTransportBudgetForm` (`C12`, `FiniteTwoCentreTransport.clean` & `ContactBudget`):
       `0 < U → a ≤ 16777216 * U → b + 2 * d ≤ U → a + 5 * (16777216 * U) + 32 * ((1296 * 169) * (b + 2 * d)) < 32 * (16777216 * U)`.
  4. **Master Certificate, `+0`-Cost Bank Lift, Concrete `rwLen < 2 ^ 27 < tower 5` & `Nat` Extraction:**
     - Discharges `extCtx` ONCE across all 12 theorems (`certCompiledE11CommonCentreWindowCharge`),
       lifts into ANY `noShadowSeq bank` at `+0` extra `rwLen` cost via `certLiftIntoBank`,
       proves concrete `rwLen < 2 ^ 27 < tower 5`, standard-model soundness, and direct `Nat` extraction.

  Explicitly OUTSIDE this module (and left strictly conditional as hypotheses):
  - Analytic / measure-theoretic / compactness premises (E1 common-null properness, Radon-Nikodym
    density transport, infinite-path `Step d w`, shrinking-window common-centre/fixed-bin hypotheses);
  - Bank-clause pixel-readout / graph-realization derivations inside the `799`-clause bank.
-/

import ProtocolC.CompiledE11RasterScanAccumRW

namespace ProtocolC.CompiledE11CommonCentreWindowChargeRW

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
open ProtocolC.CompiledE11RasterScanAccumRW

/-! ## Part 1: Budgeted Semiring Extensions, `O((log n)^2)` Binary Numeral Engine & Order Helpers -/

private theorem substTerm_lt20_c {x : Nat} {s t : Term} (hx : 20 ≤ x) (ht : maxVarTerm t < 20) :
    substTerm x s t = t :=
  substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)

def bMulSuccL {side : List NNFForm} (ctx : SideCtx side) (s t : Term) (hs : maxVarTerm s < 20) :
    BCert (.eq (.mul (.succ s) t) (.add (.mul s t) t) :: side) :=
  bCast (by simp [substTerm, substTerm_lt20_c (x := 21) (by decide) hs])
    (bInst2Eq ctx (.mul (.succ (.var 20)) (.var 21)) (.add (.mul (.var 20) (.var 21)) (.var 21)) s t hs
      (hasExt_ring ctx.hext _ (by simp [ringCtx, ringLaws, mulSuccL20Form])))

def bMulZeroL {side : List NNFForm} (ctx : SideCtx side) (t : Term) :
    BCert (.eq (.mul .zero t) .zero :: side) :=
  bCast (by simp [substTerm])
    (bInst1Eq ctx (.mul .zero (.var 20)) .zero t
      (hasExt_ring ctx.hext _ (by simp [ringCtx, ringLaws, mulZeroL20Form])))

def bMulZeroR {side : List NNFForm} (ctx : SideCtx side) (t : Term) :
    BCert (.eq (.mul t .zero) .zero :: side) :=
  bLift rfl ctx (certMulZero t) _ (certMulZero_rwLen_le t)

def bMulOneL {side : List NNFForm} (ctx : SideCtx side) (t : Term) :
    BCert (.eq (.mul (.succ .zero) t) t :: side) :=
  bCast (by simp [substTerm])
    (bInst1Eq ctx (.mul (.succ .zero) (.var 20)) (.var 20) t
      (hasExt_ring ctx.hext _ (by simp [ringCtx, ringLaws, mulOneL20Form])))

def bMulOneR {side : List NNFForm} (ctx : SideCtx side) (t : Term) (ht : maxVarTerm t < 20) :
    BCert (.eq (.mul t (.succ .zero)) t :: side) :=
  bTrans ctx (bMulComm ctx t (.succ .zero) ht) (bMulOneL ctx t)

def bTwoMulEqAdd {side : List NNFForm} (ctx : SideCtx side) (t : Term) :
    BCert (.eq (.mul (binTerm 2) t) (.add t t) :: side) :=
  bTrans ctx (bMulCongL ctx t (bMulOneR ctx (.succ (.succ .zero)) (by decide)))
    (bTrans ctx (bMulSuccL ctx (.succ .zero) t (by decide))
      (bAddCongL ctx t (bMulOneL ctx t)))

private def bCongCutLocal {side : List NNFForm} (ctx : SideCtx side) {a b l r : Term}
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

private def bSuccCongL {side : List NNFForm} (ctx : SideCtx side) {a b : Term}
    (p : BCert (.eq a b :: side)) : BCert (.eq (.succ a) (.succ b) :: side) :=
  bCongCutLocal ctx p (certSuccCong a b) _ (certSuccCong_rwLen_le a b)

private def bMulCongRL {side : List NNFForm} (ctx : SideCtx side) (a : Term) {b c : Term}
    (p : BCert (.eq b c :: side)) : BCert (.eq (.mul a b) (.mul a c) :: side) :=
  bCongCutLocal ctx p (certMulCongRight a b c) _ (certMulCongRight_rwLen_le a b c)

/-- Budgeted non-recursive step for binary successor `S(binTerm n) = binTerm (n + 1)`. -/
private def bBinSuccStep {side : List NNFForm} (ctx : SideCtx side) (n : Nat)
    (pRec : BCert (.eq (.succ (binTerm ((n + 2) / 2))) (binTerm ((n + 2) / 2 + 1)) :: side)) :
    BCert (.eq (.succ (binTerm (n + 2))) (binTerm (n + 3)) :: side) :=
  if hev : (n + 2) % 2 = 0 then
    have hne : ((n + 3) % 2 == 0) = false := beq_false_of_ne (by omega)
    have hdiv : (n + 3) / 2 = (n + 2) / 2 := by omega
    bCast (by
      congr 1
      rw [binTerm_step n, binTerm_step (n + 1)]
      simp only [hev, beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true, hdiv])
      (bRefl ctx (.succ (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2)))))
  else
    have hne : ((n + 2) % 2 == 0) = false := beq_false_of_ne hev
    have hev' : (n + 3) % 2 = 0 := by omega
    have hdiv' : (n + 3) / 2 = (n + 2) / 2 + 1 := by omega
    let q := (n + 2) / 2
    let t2 : Term := .succ (.succ .zero)
    let p1 := bTrans ctx (bMulSuccR ctx t2 (binTerm q))
      (bTrans ctx (bAddSuccR ctx (.mul t2 (binTerm q)) (.succ .zero))
        (bSuccCongL ctx (bTrans ctx (bAddSuccR ctx (.mul t2 (binTerm q)) .zero)
          (bSuccCongL ctx (bAddZeroR ctx (.mul t2 (binTerm q)))))))
    let p2 := bTrans ctx (bSymm ctx p1) (bMulCongRL ctx t2 pRec)
    bCast (by
      congr 1
      have hL : binTerm (n + 2) = .succ (.mul t2 (binTerm q)) := by rw [binTerm_step n, hne]; rfl
      have hR : binTerm (n + 3) = .mul t2 (binTerm (q + 1)) := by
        rw [binTerm_step (n + 1), beq_iff_eq.mpr hev', hdiv']; rfl
      rw [hL, hR]) p2

private def bBinSuccAux {side : List NNFForm} (ctx : SideCtx side) :
    (fuel n : Nat) → n < fuel → BCert (.eq (.succ (binTerm n)) (binTerm (n + 1)) :: side)
  | 0, _, hfuel => False.elim (by omega)
  | _ + 1, 0, _ => bRefl ctx (.succ .zero)
  | _ + 1, 1, _ => bCast (by rfl) (bSymm ctx (bMulOneR ctx (.succ (.succ .zero)) (by decide)))
  | fuel + 1, n + 2, hfuel =>
    bBinSuccStep ctx n (bBinSuccAux ctx fuel ((n + 2) / 2) (by omega))

/-- Budgeted `O(log n)` binary successor: `S(binTerm n) = binTerm (n + 1)`. -/
def bBinSucc {side : List NNFForm} (ctx : SideCtx side) (n : Nat) :
    BCert (.eq (.succ (binTerm n)) (binTerm (n + 1)) :: side) :=
  bBinSuccAux ctx (n + 1) n (Nat.lt_succ_self n)

private def bBinAddStep {side : List NNFForm} (ctx : SideCtx side) (a b : Nat)
    (pRec : BCert (.eq (.add (binTerm ((a + 2) / 2)) (binTerm ((b + 2) / 2)))
                       (binTerm ((a + 2) / 2 + (b + 2) / 2)) :: side)) :
    BCert (.eq (.add (binTerm (a + 2)) (binTerm (b + 2))) (binTerm ((a + 2) + (b + 2))) :: side) :=
  let qa := (a + 2) / 2
  let qb := (b + 2) / 2
  let t2 : Term := .succ (.succ .zero)
  have h2 : maxVarTerm t2 < 20 := by decide
  have hqa : maxVarTerm (binTerm qa) < 20 := by rw [maxVarTerm_binTerm]; omega
  let pEven := bTrans ctx (bSymm ctx (bMulLDist ctx t2 (binTerm qa) (binTerm qb) h2 hqa))
    (bMulCongRL ctx t2 pRec)
  if ha : (a + 2) % 2 = 0 then
    if hb : (b + 2) % 2 = 0 then
      have hab : ((a + 2) + (b + 2)) % 2 = 0 := by omega
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb := by omega
      bCast (by
        congr 1
        have hA : binTerm (a + 2) = .mul t2 (binTerm qa) := by rw [binTerm_step]; simp [ha, qa, t2]
        have hB : binTerm (b + 2) = .mul t2 (binTerm qb) := by rw [binTerm_step]; simp [hb, qb, t2]
        have hS : binTerm ((a + 2) + (b + 2)) = .mul t2 (binTerm (qa + qb)) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step]; simp [← hk, hab, hdiv, t2]
        rw [hA, hB, hS]) pEven
    else
      have hbn : ((b + 2) % 2 == 0) = false := beq_false_of_ne hb
      have hab : (((a + 2) + (b + 2)) % 2 == 0) = false := beq_false_of_ne (by omega)
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb := by omega
      let p := bTrans ctx (bAddSuccR ctx (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb))) (bSuccCongL ctx pEven)
      bCast (by
        congr 1
        have hA : binTerm (a + 2) = .mul t2 (binTerm qa) := by rw [binTerm_step a, beq_iff_eq.mpr ha]; rfl
        have hB : binTerm (b + 2) = .succ (.mul t2 (binTerm qb)) := by rw [binTerm_step b, hbn]; rfl
        have hS : binTerm ((a + 2) + (b + 2)) = .succ (.mul t2 (binTerm (qa + qb))) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step, ← hk, hab, hdiv]; rfl
        rw [hA, hB, hS]) p
  else
    have han : ((a + 2) % 2 == 0) = false := beq_false_of_ne ha
    have h2qa : maxVarTerm (.mul t2 (binTerm qa)) < 20 := by simp [maxVarTerm, t2, maxVarTerm_binTerm]
    if hb : (b + 2) % 2 = 0 then
      have hab : (((a + 2) + (b + 2)) % 2 == 0) = false := beq_false_of_ne (by omega)
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb := by omega
      let p := bTrans ctx (bAddSuccL ctx (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb)) h2qa) (bSuccCongL ctx pEven)
      bCast (by
        congr 1
        have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm qa)) := by rw [binTerm_step a, han]; rfl
        have hB : binTerm (b + 2) = .mul t2 (binTerm qb) := by rw [binTerm_step b, beq_iff_eq.mpr hb]; rfl
        have hS : binTerm ((a + 2) + (b + 2)) = .succ (.mul t2 (binTerm (qa + qb))) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step, ← hk, hab, hdiv]; rfl
        rw [hA, hB, hS]) p
    else
      have hbn : ((b + 2) % 2 == 0) = false := beq_false_of_ne hb
      have hab : ((a + 2) + (b + 2)) % 2 = 0 := by omega
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb + 1 := by omega
      let p1 := bTrans ctx (bAddSuccR ctx (.succ (.mul t2 (binTerm qa))) (.mul t2 (binTerm qb)))
        (bSuccCongL ctx (bTrans ctx (bAddSuccL ctx (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb)) h2qa)
          (bSuccCongL ctx pEven)))
      let p2 := bTrans ctx (bMulSuccR ctx t2 (binTerm (qa + qb)))
        (bTrans ctx (bAddSuccR ctx (.mul t2 (binTerm (qa + qb))) (.succ .zero))
          (bSuccCongL ctx (bTrans ctx (bAddSuccR ctx (.mul t2 (binTerm (qa + qb))) .zero)
            (bSuccCongL ctx (bAddZeroR ctx (.mul t2 (binTerm (qa + qb))))))))
      let p := bTrans ctx p1 (bTrans ctx (bSymm ctx p2) (bMulCongRL ctx t2 (bBinSucc ctx (qa + qb))))
      bCast (by
        congr 1
        have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm qa)) := by rw [binTerm_step a, han]; rfl
        have hB : binTerm (b + 2) = .succ (.mul t2 (binTerm qb)) := by rw [binTerm_step b, hbn]; rfl
        have hS : binTerm ((a + 2) + (b + 2)) = .mul t2 (binTerm (qa + qb + 1)) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step, ← hk, beq_iff_eq.mpr hab, hdiv]; rfl
        rw [hA, hB, hS]) p

private def bBinAddAux {side : List NNFForm} (ctx : SideCtx side) :
    (fuel a b : Nat) → a + b < fuel → BCert (.eq (.add (binTerm a) (binTerm b)) (binTerm (a + b)) :: side)
  | 0, _, _, hfuel => False.elim (by omega)
  | _ + 1, 0, b, _ => bCast (by rw [Nat.zero_add]; rfl) (bAddZeroL ctx (binTerm b))
  | _ + 1, a + 1, 0, _ => bCast (by rw [Nat.add_zero]; rfl) (bAddZeroR ctx (binTerm (a + 1)))
  | _ + 1, 1, b + 1, _ =>
    let p := bTrans ctx (bAddSuccL ctx .zero (binTerm (b + 1)) (by decide))
      (bTrans ctx (bSuccCongL ctx (bAddZeroL ctx (binTerm (b + 1)))) (bBinSucc ctx (b + 1)))
    bCast (by rw [Nat.add_comm 1 (b + 1)]; rfl) p
  | _ + 1, a + 2, 1, _ =>
    let p := bTrans ctx (bAddSuccR ctx (binTerm (a + 2)) .zero)
      (bTrans ctx (bSuccCongL ctx (bAddZeroR ctx (binTerm (a + 2)))) (bBinSucc ctx (a + 2)))
    bCast (by rfl) p
  | fuel + 1, a + 2, b + 2, hfuel =>
    bBinAddStep ctx a b (bBinAddAux ctx fuel ((a + 2) / 2) ((b + 2) / 2) (by omega))

/-- Budgeted `O(log(a + b))` binary addition: `binTerm a + binTerm b = binTerm (a + b)`. -/
def bBinAdd {side : List NNFForm} (ctx : SideCtx side) (a b : Nat) :
    BCert (.eq (.add (binTerm a) (binTerm b)) (binTerm (a + b)) :: side) :=
  bBinAddAux ctx (a + b + 1) a b (Nat.lt_succ_self (a + b))

private def bBinMulStep {side : List NNFForm} (ctx : SideCtx side) (a b : Nat) (hb0 : b ≠ 0)
    (pRec : BCert (.eq (.mul (binTerm ((a + 2) / 2)) (binTerm b)) (binTerm (((a + 2) / 2) * b)) :: side)) :
    BCert (.eq (.mul (binTerm (a + 2)) (binTerm b)) (binTerm ((a + 2) * b)) :: side) :=
  let q := (a + 2) / 2
  let t2 : Term := .succ (.succ .zero)
  have h2 : maxVarTerm t2 < 20 := by decide
  have hq : maxVarTerm (binTerm q) < 20 := by rw [maxVarTerm_binTerm]; omega
  have hqb_pos : 1 ≤ q * b := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hb0)
  let pEvenProd : BCert (.eq (.mul (.mul t2 (binTerm q)) (binTerm b)) (binTerm (2 * (q * b))) :: side) :=
    let p1 := bTrans ctx (bMulAssoc ctx t2 (binTerm q) (binTerm b) h2 hq) (bMulCongRL ctx t2 pRec)
    bCast (by
      congr 1
      have hk : 2 * (q * b) = (2 * (q * b) - 2) + 2 := by omega
      have hev : (2 * (q * b)) % 2 = 0 := by omega
      have hdiv : (2 * (q * b)) / 2 = q * b := by omega
      rw [hk, binTerm_step, ← hk, beq_iff_eq.mpr hev, hdiv]; rfl) p1
  if ha : (a + 2) % 2 = 0 then
    have hmul : (a + 2) * b = 2 * (q * b) := by
      have : a + 2 = 2 * q := by omega
      rw [this, Nat.mul_assoc]
    bCast (by
      congr 1
      have hA : binTerm (a + 2) = .mul t2 (binTerm q) := by rw [binTerm_step]; simp [ha, q, t2]
      rw [hA, hmul]) pEvenProd
  else
    have han : ((a + 2) % 2 == 0) = false := beq_false_of_ne ha
    have hmul : (a + 2) * b = 2 * (q * b) + b := by
      have : a + 2 = 2 * q + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have h2q : maxVarTerm (.mul t2 (binTerm q)) < 20 := by simp [maxVarTerm, t2, maxVarTerm_binTerm]
    let p := bTrans ctx (bMulSuccL ctx (.mul t2 (binTerm q)) (binTerm b) h2q)
      (bTrans ctx (bAddCongL ctx (binTerm b) pEvenProd) (bBinAdd ctx (2 * (q * b)) b))
    bCast (by
      congr 1
      have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm q)) := by rw [binTerm_step a, han]; rfl
      rw [hA, hmul]) p

private def bBinMulAux {side : List NNFForm} (ctx : SideCtx side) :
    (fuel a b : Nat) → a < fuel → BCert (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side)
  | 0, _, _, hfuel => False.elim (by omega)
  | _ + 1, 0, b, _ => bCast (by rw [Nat.zero_mul]; rfl) (bMulZeroL ctx (binTerm b))
  | _ + 1, 1, b, _ => bCast (by rw [Nat.one_mul]; rfl) (bMulOneL ctx (binTerm b))
  | fuel + 1, a + 2, b, hfuel =>
    if hb0 : b = 0 then
      bCast (by subst hb0; rw [Nat.mul_zero]; rfl) (bMulZeroR ctx (binTerm (a + 2)))
    else
      bBinMulStep ctx a b hb0 (bBinMulAux ctx fuel ((a + 2) / 2) b (by omega))

/-- Budgeted `O((log n)^2)` binary multiplication: `binTerm a * binTerm b = binTerm (a * b)`. -/
def bBinMul {side : List NNFForm} (ctx : SideCtx side) (a b : Nat) :
    BCert (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side) :=
  bBinMulAux ctx (a + 1) a b (Nat.lt_succ_self a)

/-- Algebraic term-length bound for `binTerm n`: `termLen (binTerm n) ≤ 5 * k + 2` for `n < 2 ^ k`. -/
private theorem termLen_binTerm_le (k n : Nat) (h : n < 2 ^ k) :
    termLen (binTerm n) ≤ 5 * k + 2 := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simp at h; omega
    subst hn; decide
  | succ k ih =>
    match n with
    | 0 => simp [binTerm, binTermAux, termLen]
    | 1 => simp [binTerm, binTermAux, termLen]
    | n + 2 =>
      rw [binTerm_step]
      have hq : (n + 2) / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
      have hih := ih ((n + 2) / 2) hq
      split <;> simp only [termLen] <;> omega

private theorem bSymm_bound_ext {s t : Term} (hs : termLen s ≤ 300) (ht : termLen t ≤ 300)
    (p : BCert (.eq s t :: extCtx)) : (bSymm extSideCtx p).bound ≤ p.bound + 18000 := by
  simp only [bSymm, bCut, bWk, SideCtx.cons, extSideCtx, nnfLen]
  omega

private theorem bTrans_bound_ext {a b c : Term} (ha : termLen a ≤ 300) (hb : termLen b ≤ 300)
    (hc : termLen c ≤ 300) (p1 : BCert (.eq a b :: extCtx)) (p2 : BCert (.eq b c :: extCtx)) :
    (bTrans extSideCtx p1 p2).bound ≤ p1.bound + p2.bound + 28000 := by
  simp only [bTrans, bCut, bWk, SideCtx.cons, extSideCtx, nnfLen]
  omega

private theorem bSuccCongL_bound_ext {a b : Term} (ha : termLen a ≤ 300) (hb : termLen b ≤ 300)
    (p : BCert (.eq a b :: extCtx)) : (bSuccCongL extSideCtx p).bound ≤ p.bound + 18000 := by
  simp only [bSuccCongL, bCongCutLocal, bCut, bWk, SideCtx.cons, extSideCtx, nnfLen, termLen]
  omega

private theorem bMulCongRL_bound_ext (a : Term) {b c : Term} (ha : termLen a ≤ 300)
    (hb : termLen b ≤ 300) (hc : termLen c ≤ 300) (p : BCert (.eq b c :: extCtx)) :
    (bMulCongRL extSideCtx a p).bound ≤ p.bound + 26000 := by
  simp only [bMulCongRL, bCongCutLocal, bCut, bWk, SideCtx.cons, extSideCtx, nnfLen, termLen]
  omega

private theorem bAddSuccL_bound_ext (s t : Term) (hs : maxVarTerm s < 20)
    (hls : termLen s ≤ 200) (hlt : termLen t ≤ 200) :
    (bAddSuccL extSideCtx s t hs).bound ≤ 36000 := by
  have hst : substTerm 21 t s = s := substTerm_lt20_c (by decide) hs
  simp only [bAddSuccL, bCast, bInst2Eq, bExNum, bWk, SideCtx.cons, extSideCtx,
    substNNF, substTerm, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hst, nnfLen, termLen]
  omega

private theorem bMulLDist_bound_ext (s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20)
    (hls : termLen s ≤ 10) (hlt : termLen t ≤ 150) (hlu : termLen u ≤ 150) :
    (bMulLDist extSideCtx s t u hs ht).bound ≤ 55000 := by
  have hs1 : substTerm 21 t s = s := substTerm_lt20_c (by decide) hs
  have hs2 : substTerm 22 u s = s := substTerm_lt20_c (by decide) hs
  have ht2 : substTerm 22 u t = t := substTerm_lt20_c (by decide) ht
  simp only [bMulLDist, bCast, bInst3Eq, bExNum, bWk, SideCtx.cons, extSideCtx,
    substNNF, substTerm, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hs1, hs2, ht2, nnfLen, termLen]
  omega

private theorem bMulAssoc_bound_ext (s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20)
    (hls : termLen s ≤ 10) (hlt : termLen t ≤ 150) (hlu : termLen u ≤ 150) :
    (bMulAssoc extSideCtx s t u hs ht).bound ≤ 55000 := by
  have hs1 : substTerm 21 t s = s := substTerm_lt20_c (by decide) hs
  have hs2 : substTerm 22 u s = s := substTerm_lt20_c (by decide) hs
  have ht2 : substTerm 22 u t = t := substTerm_lt20_c (by decide) ht
  simp only [bMulAssoc, bCast, bInst3Eq, bExNum, bWk, SideCtx.cons, extSideCtx,
    substNNF, substTerm, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hs1, hs2, ht2, nnfLen, termLen]
  omega

private theorem bBinSuccStep_bound_ext (n : Nat) (hq : (n + 2) / 2 < 2 ^ 25)
    (pRec : BCert (.eq (.succ (binTerm ((n + 2) / 2))) (binTerm ((n + 2) / 2 + 1)) :: extCtx)) :
    (bBinSuccStep extSideCtx n pRec).bound ≤ pRec.bound + 295000 := by
  unfold bBinSuccStep
  split
  · simp only [bCast, bRefl, bLift, termLen]
    have h1 := termLen_binTerm_le 25 ((n + 2) / 2) hq
    omega
  · dsimp only
    have h1 := termLen_binTerm_le 25 ((n + 2) / 2) hq
    have h2 : termLen (binTerm ((n + 2) / 2 + 1)) ≤ 5 * 26 + 2 :=
      termLen_binTerm_le 26 ((n + 2) / 2 + 1) (by rw [Nat.pow_succ]; omega)
    have ht2 : termLen (.succ (.succ .zero)) = 3 := rfl
    have hm : termLen (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) ≤ 135 := by
      simp only [termLen]; omega
    have hms : termLen (.mul (.succ (.succ .zero)) (.succ (binTerm ((n + 2) / 2)))) ≤ 136 := by
      simp only [termLen]; omega
    have hmr : termLen (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2 + 1))) ≤ 140 := by
      simp only [termLen]; omega
    have hp_az : (bAddZeroR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2)))).bound ≤ 3000 := by
      simp only [bAddZeroR, bLift]; omega
    have hp_sc1 := bSuccCongL_bound_ext (a := .add (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) .zero)
      (b := .mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) (by simp only [termLen]; omega) (by omega)
      (bAddZeroR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))))
    have hp_as0 : (bAddSuccR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) .zero).bound ≤ 40000 := by
      simp only [bAddSuccR, bLift, termLen]; omega
    have hp_tr0 := bTrans_bound_ext (by simp only [termLen]; omega) (by simp only [termLen]; omega) (by simp only [termLen]; omega)
      (bAddSuccR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) .zero)
      (bSuccCongL extSideCtx (bAddZeroR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2)))))
    have hp_sc2 := bSuccCongL_bound_ext (by simp only [termLen]; omega) (by simp only [termLen]; omega)
      (bTrans extSideCtx (bAddSuccR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) .zero)
        (bSuccCongL extSideCtx (bAddZeroR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))))))
    have hp_as1 : (bAddSuccR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) (.succ .zero)).bound ≤ 40000 := by
      simp only [bAddSuccR, bLift, termLen]; omega
    have hp_tr1 := bTrans_bound_ext (by simp only [termLen]; omega) (by simp only [termLen]; omega) (by simp only [termLen]; omega)
      (bAddSuccR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) (.succ .zero))
      (bSuccCongL extSideCtx (bTrans extSideCtx
        (bAddSuccR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) .zero)
        (bSuccCongL extSideCtx (bAddZeroR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2)))))))
    have hp_ms : (bMulSuccR extSideCtx (.succ (.succ .zero)) (binTerm ((n + 2) / 2))).bound ≤ 9000 := by
      simp only [bMulSuccR, bLift, termLen]; omega
    have hp_p1 := bTrans_bound_ext (by omega) (by simp only [termLen]; omega) (by simp only [termLen]; omega)
      (bMulSuccR extSideCtx (.succ (.succ .zero)) (binTerm ((n + 2) / 2)))
      (bTrans extSideCtx (bAddSuccR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) (.succ .zero))
        (bSuccCongL extSideCtx (bTrans extSideCtx
          (bAddSuccR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) .zero)
          (bSuccCongL extSideCtx (bAddZeroR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))))))))
    have hp_sym := bSymm_bound_ext (by omega) (by simp only [termLen]; omega)
      (bTrans extSideCtx (bMulSuccR extSideCtx (.succ (.succ .zero)) (binTerm ((n + 2) / 2)))
        (bTrans extSideCtx (bAddSuccR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) (.succ .zero))
          (bSuccCongL extSideCtx (bTrans extSideCtx
            (bAddSuccR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) .zero)
            (bSuccCongL extSideCtx (bAddZeroR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2)))))))))
    have hp_mc := bMulCongRL_bound_ext (.succ (.succ .zero)) (by omega) (by simp only [termLen]; omega) (by omega) pRec
    have hp_p2 := bTrans_bound_ext (by simp only [termLen]; omega) (by omega) (by omega)
      (bSymm extSideCtx (bTrans extSideCtx (bMulSuccR extSideCtx (.succ (.succ .zero)) (binTerm ((n + 2) / 2)))
        (bTrans extSideCtx (bAddSuccR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) (.succ .zero))
          (bSuccCongL extSideCtx (bTrans extSideCtx
            (bAddSuccR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) .zero)
            (bSuccCongL extSideCtx (bAddZeroR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))))))))))
      (bMulCongRL extSideCtx (.succ (.succ .zero)) pRec)
    simp only [bCast]
    omega

private theorem bBinSuccAux_bound_ext (k fuel n : Nat) (hf : n < fuel) (hk : k ≤ 25) (hn : n < 2 ^ k) :
    (bBinSuccAux extSideCtx fuel n hf).bound ≤ k * 295000 + 80000 := by
  induction k generalizing fuel n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [bBinSuccAux, bRefl, bLift, termLen]
      omega
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      match n with
      | 0 =>
        simp only [bBinSuccAux, bRefl, bLift, termLen]; omega
      | 1 =>
        have hb : (bCast (by rfl) (bSymm extSideCtx (bMulOneR extSideCtx (.succ (.succ .zero)) (by decide)))).bound ≤ 80000 := by
          decide
        simpa [bBinSuccAux] using Nat.le_trans hb (by omega)
      | n + 2 =>
        have hq : (n + 2) / 2 < 2 ^ k := by rw [Nat.pow_succ] at hn; omega
        have hq25 : (n + 2) / 2 < 2 ^ 25 :=
          Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide) (by omega))
        have hrec := ih fuel' ((n + 2) / 2) (by omega) (by omega) hq
        have hstep := bBinSuccStep_bound_ext n hq25 (bBinSuccAux extSideCtx fuel' ((n + 2) / 2) (by omega))
        simpa [bBinSuccAux] using Nat.le_trans hstep (by omega)

private theorem bBinSucc_bound_ext (k n : Nat) (hk : k ≤ 25) (hn : n < 2 ^ k) :
    (bBinSucc extSideCtx n).bound ≤ k * 295000 + 80000 :=
  bBinSuccAux_bound_ext k (n + 1) n (Nat.lt_succ_self n) hk hn

private def disjointBits : Nat → Nat → Nat → Bool
  | 0, a, b => (a == 0) && (b == 0)
  | k + 1, a, b => !((a % 2 == 1) && (b % 2 == 1)) && disjointBits k (a / 2) (b / 2)

private theorem bBinAddStep_disjoint_bound_ext (a b : Nat)
    (hdisj : ¬((a + 2) % 2 = 1 ∧ (b + 2) % 2 = 1))
    (ha : (a + 2) / 2 < 2 ^ 16) (hb : (b + 2) / 2 < 2 ^ 16)
    (pRec : BCert (.eq (.add (binTerm ((a + 2) / 2)) (binTerm ((b + 2) / 2)))
                       (binTerm ((a + 2) / 2 + (b + 2) / 2)) :: extCtx)) :
    (bBinAddStep extSideCtx a b pRec).bound ≤ pRec.bound + 240000 := by
  have hla := termLen_binTerm_le 16 ((a + 2) / 2) ha
  have hlb := termLen_binTerm_le 16 ((b + 2) / 2) hb
  have hls := termLen_binTerm_le 17 ((a + 2) / 2 + (b + 2) / 2) (by rw [Nat.pow_succ]; omega)
  have hml := bMulLDist_bound_ext (.succ (.succ .zero)) (binTerm ((a + 2) / 2)) (binTerm ((b + 2) / 2))
    (by decide) (by rw [maxVarTerm_binTerm]; omega) (by decide) (by omega) (by omega)
  have hsym := bSymm_bound_ext (by simp only [termLen]; omega) (by simp only [termLen]; omega)
    (bMulLDist extSideCtx (.succ (.succ .zero)) (binTerm ((a + 2) / 2)) (binTerm ((b + 2) / 2))
      (by decide) (by rw [maxVarTerm_binTerm]; omega))
  have hmc := bMulCongRL_bound_ext (.succ (.succ .zero)) (by decide)
    (by simp only [termLen]; omega) (by omega) pRec
  have hpe := bTrans_bound_ext (by simp only [termLen]; omega) (by simp only [termLen]; omega)
    (by simp only [termLen]; omega)
    (bSymm extSideCtx (bMulLDist extSideCtx (.succ (.succ .zero)) (binTerm ((a + 2) / 2))
      (binTerm ((b + 2) / 2)) (by decide) (by rw [maxVarTerm_binTerm]; omega)))
    (bMulCongRL extSideCtx (.succ (.succ .zero)) pRec)
  unfold bBinAddStep
  dsimp only
  split
  · split
    · simp only [bCast]; omega
    · have hasr : (bAddSuccR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((a + 2) / 2)))
          (.mul (.succ (.succ .zero)) (binTerm ((b + 2) / 2)))).bound ≤ 35000 := by
        simp only [bAddSuccR, bLift, termLen]; omega
      have hsc := bSuccCongL_bound_ext (by simp only [termLen]; omega) (by simp only [termLen]; omega)
        (bTrans extSideCtx (bSymm extSideCtx (bMulLDist extSideCtx (.succ (.succ .zero))
          (binTerm ((a + 2) / 2)) (binTerm ((b + 2) / 2)) (by decide) (by rw [maxVarTerm_binTerm]; omega)))
          (bMulCongRL extSideCtx (.succ (.succ .zero)) pRec))
      have htr := bTrans_bound_ext (by simp only [termLen]; omega) (by simp only [termLen]; omega)
        (by simp only [termLen]; omega)
        (bAddSuccR extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((a + 2) / 2)))
          (.mul (.succ (.succ .zero)) (binTerm ((b + 2) / 2))))
        (bSuccCongL extSideCtx (bTrans extSideCtx (bSymm extSideCtx (bMulLDist extSideCtx (.succ (.succ .zero))
          (binTerm ((a + 2) / 2)) (binTerm ((b + 2) / 2)) (by decide) (by rw [maxVarTerm_binTerm]; omega)))
          (bMulCongRL extSideCtx (.succ (.succ .zero)) pRec)))
      simp only [bCast]; omega
  · split
    · have hasl := bAddSuccL_bound_ext (.mul (.succ (.succ .zero)) (binTerm ((a + 2) / 2)))
        (.mul (.succ (.succ .zero)) (binTerm ((b + 2) / 2)))
        (by simp [maxVarTerm, maxVarTerm_binTerm]) (by simp only [termLen]; omega) (by simp only [termLen]; omega)
      have hsc := bSuccCongL_bound_ext (by simp only [termLen]; omega) (by simp only [termLen]; omega)
        (bTrans extSideCtx (bSymm extSideCtx (bMulLDist extSideCtx (.succ (.succ .zero))
          (binTerm ((a + 2) / 2)) (binTerm ((b + 2) / 2)) (by decide) (by rw [maxVarTerm_binTerm]; omega)))
          (bMulCongRL extSideCtx (.succ (.succ .zero)) pRec))
      have htr := bTrans_bound_ext (by simp only [termLen]; omega) (by simp only [termLen]; omega)
        (by simp only [termLen]; omega)
        (bAddSuccL extSideCtx (.mul (.succ (.succ .zero)) (binTerm ((a + 2) / 2)))
          (.mul (.succ (.succ .zero)) (binTerm ((b + 2) / 2)))
          (by simp [maxVarTerm, maxVarTerm_binTerm]))
        (bSuccCongL extSideCtx (bTrans extSideCtx (bSymm extSideCtx (bMulLDist extSideCtx (.succ (.succ .zero))
          (binTerm ((a + 2) / 2)) (binTerm ((b + 2) / 2)) (by decide) (by rw [maxVarTerm_binTerm]; omega)))
          (bMulCongRL extSideCtx (.succ (.succ .zero)) pRec)))
      simp only [bCast]; omega
    · exfalso; exact hdisj ⟨by omega, by omega⟩

private theorem bBinAddAux_disjoint_bound_ext (k fuel a b : Nat) (hf : a + b < fuel) (hk : k ≤ 16)
    (ha : a < 2 ^ k) (hb : b < 2 ^ k) (hdisj : disjointBits k a b = true) :
    (bBinAddAux extSideCtx fuel a b hf).bound ≤ k * 240000 + 400000 := by
  induction k generalizing fuel a b with
  | zero =>
    have ha0 : a = 0 := by simp at ha; omega
    have hb0 : b = 0 := by simp at hb; omega
    subst ha0; subst hb0
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have h0 : (bAddZeroL extSideCtx (binTerm 0)).bound ≤ 400000 := by decide
      simpa [bBinAddAux, bCast] using h0
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [disjointBits, Bool.and_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hdisj
      have hno : ¬(a % 2 = 1 ∧ b % 2 = 1) := by
        rintro ⟨h1, h2⟩
        rcases hdisj.1 with h | h
        · exact h h1
        · exact h h2
      match a, b with
      | 0, b =>
        have hlb := termLen_binTerm_le (k + 1) b hb
        have h0 : (bAddZeroL extSideCtx (binTerm b)).bound ≤ 400000 := by
          simp only [bAddZeroL, bCast, bInst1Eq, bExNum, bWk, SideCtx.cons, extSideCtx,
            substNNF, substTerm, Nat.reduceBEq, ↓reduceIte, nnfLen, termLen]
          omega
        simpa [bBinAddAux, bCast] using Nat.le_trans h0 (by omega)
      | a + 1, 0 =>
        have hla := termLen_binTerm_le (k + 1) (a + 1) ha
        have h0 : (bAddZeroR extSideCtx (binTerm (a + 1))).bound ≤ 400000 := by
          simp only [bAddZeroR, bLift]; omega
        simpa [bBinAddAux, bCast] using Nat.le_trans h0 (by omega)
      | 1, b + 1 =>
        have hev : (b + 1) % 2 = 0 := by omega
        have hlb := termLen_binTerm_le (k + 1) (b + 1) hb
        have hlb2 : termLen (binTerm (b + 1 + 1)) ≤ 5 * (k + 2) + 2 :=
          termLen_binTerm_le (k + 2) (b + 1 + 1) (by
            have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
            rw [Nat.pow_succ]; omega)
        have hSucc0 : (bBinSucc extSideCtx (b + 1)).bound ≤ 40000 := by
          match b with
          | 0 => omega
          | b' + 1 =>
            have hstep : (bBinSuccAux extSideCtx (b' + 3) (b' + 2) (Nat.lt_succ_self (b' + 2))).bound ≤ 40000 := by
              simp only [bBinSuccAux, bBinSuccStep, hev, ↓reduceDIte, bCast, bRefl, bLift, termLen]
              have hq := termLen_binTerm_le k ((b' + 2) / 2) (by rw [Nat.pow_succ] at hb; omega)
              omega
            exact hstep
        have haz : (bAddZeroL extSideCtx (binTerm (b + 1))).bound ≤ 20000 := by
          simp only [bAddZeroL, bCast, bInst1Eq, bExNum, bWk, SideCtx.cons, extSideCtx,
            substNNF, substTerm, Nat.reduceBEq, ↓reduceIte, nnfLen, termLen]
          omega
        have hasl := bAddSuccL_bound_ext .zero (binTerm (b + 1)) (by decide) (by decide) (by omega)
        have hsc := bSuccCongL_bound_ext (by simp only [termLen]; omega) (by omega)
          (bAddZeroL extSideCtx (binTerm (b + 1)))
        have htr1 := bTrans_bound_ext (by simp only [termLen]; omega) (by simp only [termLen]; omega)
          (by omega)
          (bSuccCongL extSideCtx (bAddZeroL extSideCtx (binTerm (b + 1))))
          (bBinSucc extSideCtx (b + 1))
        have htr2 := bTrans_bound_ext (by simp only [termLen]; omega) (by simp only [termLen]; omega)
          (by omega)
          (bAddSuccL extSideCtx .zero (binTerm (b + 1)) (by decide))
          (bTrans extSideCtx (bSuccCongL extSideCtx (bAddZeroL extSideCtx (binTerm (b + 1))))
            (bBinSucc extSideCtx (b + 1)))
        simp only [bBinAddAux, bCast]; omega
      | a + 2, 1 =>
        have hev : (a + 2) % 2 = 0 := by omega
        have hla := termLen_binTerm_le (k + 1) (a + 2) ha
        have hla3 : termLen (binTerm (a + 2 + 1)) ≤ 5 * (k + 2) + 2 :=
          termLen_binTerm_le (k + 2) (a + 2 + 1) (by
            have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
            rw [Nat.pow_succ]; omega)
        have hSucc0 : (bBinSucc extSideCtx (a + 2)).bound ≤ 40000 := by
          simp only [bBinSucc, bBinSuccAux, bBinSuccStep, hev, ↓reduceDIte, bCast, bRefl, bLift, termLen]
          have hq := termLen_binTerm_le k ((a + 2) / 2) (by rw [Nat.pow_succ] at ha; omega)
          omega
        have haz : (bAddZeroR extSideCtx (binTerm (a + 2))).bound ≤ 4000 := by
          simp only [bAddZeroR, bLift]; omega
        have hasr : (bAddSuccR extSideCtx (binTerm (a + 2)) .zero).bound ≤ 35000 := by
          simp only [bAddSuccR, bLift, termLen]; omega
        have hsc := bSuccCongL_bound_ext (by simp only [termLen]; omega) (by omega)
          (bAddZeroR extSideCtx (binTerm (a + 2)))
        have htr1 := bTrans_bound_ext (by simp only [termLen]; omega) (by simp only [termLen]; omega)
          (by omega)
          (bSuccCongL extSideCtx (bAddZeroR extSideCtx (binTerm (a + 2))))
          (bBinSucc extSideCtx (a + 2))
        have htr2 := bTrans_bound_ext (by simp only [termLen]; omega) (by simp only [termLen]; omega)
          (by omega)
          (bAddSuccR extSideCtx (binTerm (a + 2)) .zero)
          (bTrans extSideCtx (bSuccCongL extSideCtx (bAddZeroR extSideCtx (binTerm (a + 2))))
            (bBinSucc extSideCtx (a + 2)))
        simp only [bBinAddAux, bCast]; omega
      | a + 2, b + 2 =>
        have hqa : (a + 2) / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
        have hqb : (b + 2) / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
        have hqa16 : (a + 2) / 2 < 2 ^ 16 :=
          Nat.lt_of_lt_of_le hqa (Nat.pow_le_pow_right (by decide) (by omega))
        have hqb16 : (b + 2) / 2 < 2 ^ 16 :=
          Nat.lt_of_lt_of_le hqb (Nat.pow_le_pow_right (by decide) (by omega))
        have hrec := ih fuel' ((a + 2) / 2) ((b + 2) / 2) (by omega) (by omega) hqa hqb hdisj.2
        have hstep := bBinAddStep_disjoint_bound_ext a b hno hqa16 hqb16
          (bBinAddAux extSideCtx fuel' ((a + 2) / 2) ((b + 2) / 2) (by omega))
        simpa [bBinAddAux] using Nat.le_trans hstep (by omega)

private theorem bBinAdd_disjoint_bound_ext (k a b : Nat) (hk : k ≤ 16)
    (ha : a < 2 ^ k) (hb : b < 2 ^ k) (hdisj : disjointBits k a b = true) :
    (bBinAdd extSideCtx a b).bound ≤ k * 240000 + 400000 :=
  bBinAddAux_disjoint_bound_ext k (a + b + 1) a b (Nat.lt_succ_self (a + b)) hk ha hb hdisj

private theorem bBinMulAux_pow2_bound_ext (m fuel b : Nat) (hf : 2 ^ m < fuel)
    (hm : m ≤ 10) (hb0 : b ≠ 0) (hb : b < 2 ^ 16) :
    (bBinMulAux extSideCtx fuel (2 ^ m) b hf).bound ≤ m * 120000 + 40000 := by
  induction m generalizing fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hlb := termLen_binTerm_le 16 b hb
      have h1 : (bMulOneL extSideCtx (binTerm b)).bound ≤ 40000 := by
        simp only [bMulOneL, bCast, bInst1Eq, bExNum, bWk, SideCtx.cons, extSideCtx,
          substNNF, substTerm, Nat.reduceBEq, ↓reduceIte, nnfLen, termLen]
        omega
      simpa [bBinMulAux, bCast] using h1
  | succ m ih =>
    cases fuel with
    | zero =>
      have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
      omega
    | succ fuel' =>
      have hpow : 2 ^ (m + 1) = (2 ^ (m + 1) - 2) + 2 := by
        have : 2 ≤ 2 ^ (m + 1) := by
          have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
          rw [Nat.pow_succ]; omega
        omega
      have hev : (2 ^ (m + 1)) % 2 = 0 := by rw [Nat.pow_succ]; omega
      have hdiv : (2 ^ (m + 1)) / 2 = 2 ^ m := by rw [Nat.pow_succ]; omega
      have hrec := ih fuel' (by rw [Nat.pow_succ] at hf; omega) (by omega)
      have hlm := termLen_binTerm_le 10 (2 ^ m) (Nat.pow_lt_pow_right (by decide) (by omega))
      have hlb := termLen_binTerm_le 16 b hb
      have hlmb := termLen_binTerm_le 26 (2 ^ m * b) (by
        have h1 : 2 ^ m * b < 2 ^ m * 2 ^ 16 := Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos (by decide))
        have h2 : 2 ^ m * 2 ^ 16 = 2 ^ (m + 16) := (Nat.pow_add 2 m 16).symm
        have h3 : 2 ^ (m + 16) ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) (by omega)
        omega)
      have hma := bMulAssoc_bound_ext (.succ (.succ .zero)) (binTerm (2 ^ m)) (binTerm b)
        (by decide) (by rw [maxVarTerm_binTerm]; omega) (by decide) (by omega) (by omega)
      have hmc := bMulCongRL_bound_ext (.succ (.succ .zero)) (by decide)
        (by simp only [termLen]; omega) (by omega)
        (bBinMulAux extSideCtx fuel' (2 ^ m) b (by rw [Nat.pow_succ] at hf; omega))
      have htr := bTrans_bound_ext (by simp only [termLen]; omega) (by simp only [termLen]; omega)
        (by simp only [termLen]; omega)
        (bMulAssoc extSideCtx (.succ (.succ .zero)) (binTerm (2 ^ m)) (binTerm b)
          (by decide) (by rw [maxVarTerm_binTerm]; omega))
        (bMulCongRL extSideCtx (.succ (.succ .zero))
          (bBinMulAux extSideCtx fuel' (2 ^ m) b (by rw [Nat.pow_succ] at hf; omega)))
      have hstep : ∀ (q : Nat) (hqf : q < fuel') (hq : q = 2 ^ m),
          (bTrans extSideCtx
            (bMulAssoc extSideCtx (.succ (.succ .zero)) (binTerm q) (binTerm b)
              (by decide) (by rw [maxVarTerm_binTerm]; omega))
            (bMulCongRL extSideCtx (.succ (.succ .zero))
              (bBinMulAux extSideCtx fuel' q b hqf))).bound ≤ (m + 1) * 120000 + 40000 := by
        intro q hqf hq; subst hq; omega
      have haux : ∀ (x : Nat) (hxf : x < fuel' + 1) (hx : x = (2 ^ (m + 1) - 2) + 2),
          (bBinMulAux extSideCtx (fuel' + 1) x b hxf).bound ≤ (m + 1) * 120000 + 40000 := by
        intro x hxf hx; subst hx
        have heveq : ((2 ^ (m + 1) - 2) + 2) % 2 = 0 := by rw [← hpow, hev]
        have hqeq : ((2 ^ (m + 1) - 2) + 2) / 2 = 2 ^ m := by rw [← hpow, hdiv]
        simp only [bBinMulAux, hb0, ↓reduceDIte, bBinMulStep, heveq, bCast]
        exact hstep (((2 ^ (m + 1) - 2) + 2) / 2) (by omega) hqeq
      exact haux (2 ^ (m + 1)) hf hpow

private theorem bBinMul_pow2_bound_ext (m b : Nat) (hm : m ≤ 10) (hb0 : b ≠ 0) (hb : b < 2 ^ 16) :
    (bBinMul extSideCtx (2 ^ m) b).bound ≤ m * 120000 + 40000 :=
  bBinMulAux_pow2_bound_ext m (2 ^ m + 1) b (Nat.lt_succ_self (2 ^ m)) hm hb0 hb

private def bCap {Γ : List NNFForm} (cap : Nat) (p : BCert Γ) (h : p.bound ≤ cap) : BCert Γ :=
  ⟨p.cert, cap, Nat.le_trans p.valid h⟩

/-- Lift any `BCert (φ :: extCtx)` into ANY `SideCtx side` at `+0` extra `rwLen` cost! -/
def bLiftExt {φ : NNFForm} {side : List NNFForm} (hφ : noShadowingNNF [] [] φ = true)
    (ctx : SideCtx side) (p : BCert (φ :: extCtx)) : BCert (φ :: side) :=
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctx.hext f ht))
    (noShadowSeq_cons_of hφ ctx.hns) p

-- Pre-capped ground numeral equalities over `extSideCtx` (algebraically bounded, zero `decide` on `bBin*`!)
private def bEq_2_511 := bCap 160000 (bBinMul extSideCtx 2 511)
  (bBinMul_pow2_bound_ext 1 511 (by decide) (by decide) (by decide))
private def bEq_511_511_raw : BCert (.eq (.add (binTerm 511) (binTerm 511)) (binTerm 1022) :: extCtx) :=
  bTrans extSideCtx (bSymm extSideCtx (bTwoMulEqAdd extSideCtx (binTerm 511))) bEq_2_511
private def bEq_511_511 := bCap 500000 bEq_511_511_raw (by decide)
private def bEq_512_510 := bCap 2800000 (bBinAdd extSideCtx 512 510)
  (bBinAdd_disjoint_bound_ext 10 512 510 (by decide) (by decide) (by decide) (by decide))
private def bEq_2_255 := bCap 160000 (bBinMul extSideCtx 2 255)
  (bBinMul_pow2_bound_ext 1 255 (by decide) (by decide) (by decide))
private def bEq_2_256 := bCap 160000 (bBinMul extSideCtx 2 256)
  (bBinMul_pow2_bound_ext 1 256 (by decide) (by decide) (by decide))
private def bEq_4_1026 := bCap 280000 (bBinMul extSideCtx 4 1026)
  (bBinMul_pow2_bound_ext 2 1026 (by decide) (by decide) (by decide))
private def bEq_20_1026_raw := bBinMul extSideCtx 20 1026
private def bEq_20_1026 := bCap 2500000 bEq_20_1026_raw (by decide)
private def bEq_8_20520 := bCap 400000 (bBinMul extSideCtx 8 20520)
  (bBinMul_pow2_bound_ext 3 20520 (by decide) (by decide) (by decide))
private def bEq_S97983 := bCap 5095000 (bBinSucc extSideCtx 97983)
  (bBinSucc_bound_ext 17 97983 (by decide) (by decide))
private def bEq_64_2565 := bCap 760000 (bBinMul extSideCtx 64 2565)
  (bBinMul_pow2_bound_ext 6 2565 (by decide) (by decide) (by decide))
private def bEq_64_1531 := bCap 760000 (bBinMul extSideCtx 64 1531)
  (bBinMul_pow2_bound_ext 6 1531 (by decide) (by decide) (by decide))
private def bEq_64_4096 := bCap 760000 (bBinMul extSideCtx 64 4096)
  (bBinMul_pow2_bound_ext 6 4096 (by decide) (by decide) (by decide))
private def bEq_2565_1530 := bCap 3280000 (bBinAdd extSideCtx 2565 1530)
  (bBinAdd_disjoint_bound_ext 12 2565 1530 (by decide) (by decide) (by decide) (by decide))
private theorem bBinSucc_even_bound_ext (n : Nat) (hge : 2 ≤ n) (hev : n % 2 = 0) (hn : n < 2 ^ 25) :
    (bBinSucc extSideCtx n).bound ≤ 1000 := by
  match n with
  | 0 | 1 => omega
  | m + 2 =>
    have hq := termLen_binTerm_le 25 ((m + 2) / 2) (by omega)
    simp only [bBinSucc, bBinSuccAux, bBinSuccStep, hev, ↓reduceDIte, bCast, bRefl, bLift, termLen]
    omega

private def bEq_S1530 := bCap 1000 (bBinSucc extSideCtx 1530)
  (bBinSucc_even_bound_ext 1530 (by decide) (by decide) (by decide))
private def bEq_S4095 := bCap 3620000 (bBinSucc extSideCtx 4095)
  (bBinSucc_bound_ext 12 4095 (by decide) (by decide))
private def bEq_2565_1531_raw : BCert (.eq (.add (binTerm 2565) (binTerm 1531)) (binTerm 4096) :: extCtx) :=
  bTrans extSideCtx (bAddCongR extSideCtx (binTerm 2565) (bSymm extSideCtx bEq_S1530))
    (bTrans extSideCtx (bAddSuccR extSideCtx (binTerm 2565) (binTerm 1530))
      (bTrans extSideCtx (bSuccCong extSideCtx bEq_2565_1530) bEq_S4095))
private def bEq_2565_1531 := bCap 7200000 bEq_2565_1531_raw (by decide)
private def bEq_164160_97984_raw : BCert (.eq (.add (binTerm 164160) (binTerm 97984)) (binTerm 262144) :: extCtx) :=
  bTrans extSideCtx (bAddCong extSideCtx (bSymm extSideCtx bEq_64_2565) (bSymm extSideCtx bEq_64_1531))
    (bTrans extSideCtx (bSymm extSideCtx (bMulLDist extSideCtx (binTerm 64) (binTerm 2565) (binTerm 1531)
        (by rw [maxVarTerm_binTerm]; omega) (by rw [maxVarTerm_binTerm]; omega)))
      (bTrans extSideCtx (bMulCongR extSideCtx (binTerm 64) bEq_2565_1531) bEq_64_4096))
private def bEq_164160_97984 := bCap 10000000 bEq_164160_97984_raw (by decide)
private def bEq_16_1088 := bCap 520000 (bBinMul extSideCtx 16 1088)
  (bBinMul_pow2_bound_ext 4 1088 (by decide) (by decide) (by decide))
private def bEq_1024_17 := bCap 1240000 (bBinMul extSideCtx 1024 17)
  (bBinMul_pow2_bound_ext 10 17 (by decide) (by decide) (by decide))
private def bEq_1024_15 := bCap 1240000 (bBinMul extSideCtx 1024 15)
  (bBinMul_pow2_bound_ext 10 15 (by decide) (by decide) (by decide))
private def bEq_1024_32 := bCap 1240000 (bBinMul extSideCtx 1024 32)
  (bBinMul_pow2_bound_ext 10 32 (by decide) (by decide) (by decide))
private def bEq_17_14 := bCap 1600000 (bBinAdd extSideCtx 17 14)
  (bBinAdd_disjoint_bound_ext 5 17 14 (by decide) (by decide) (by decide) (by decide))
private def bEq_S14 := bCap 1000 (bBinSucc extSideCtx 14)
  (bBinSucc_even_bound_ext 14 (by decide) (by decide) (by decide))
private def bEq_S31 := bCap 1555000 (bBinSucc extSideCtx 31)
  (bBinSucc_bound_ext 5 31 (by decide) (by decide))
private def bEq_17_15_raw : BCert (.eq (.add (binTerm 17) (binTerm 15)) (binTerm 32) :: extCtx) :=
  bTrans extSideCtx (bAddCongR extSideCtx (binTerm 17) (bSymm extSideCtx bEq_S14))
    (bTrans extSideCtx (bAddSuccR extSideCtx (binTerm 17) (binTerm 14))
      (bTrans extSideCtx (bSuccCong extSideCtx bEq_17_14) bEq_S31))
private def bEq_17_15 := bCap 3400000 bEq_17_15_raw (by decide)
private def bEq_17408_15360_raw : BCert (.eq (.add (binTerm 17408) (binTerm 15360)) (binTerm 32768) :: extCtx) :=
  bTrans extSideCtx (bAddCong extSideCtx (bSymm extSideCtx bEq_1024_17) (bSymm extSideCtx bEq_1024_15))
    (bTrans extSideCtx (bSymm extSideCtx (bMulLDist extSideCtx (binTerm 1024) (binTerm 17) (binTerm 15)
        (by rw [maxVarTerm_binTerm]; omega) (by rw [maxVarTerm_binTerm]; omega)))
      (bTrans extSideCtx (bMulCongR extSideCtx (binTerm 1024) bEq_17_15) bEq_1024_32))
private def bEq_17408_15360 := bCap 7400000 bEq_17408_15360_raw (by decide)
private def bEq_16_81 := bCap 520000 (bBinMul extSideCtx 16 81)
  (bBinMul_pow2_bound_ext 4 81 (by decide) (by decide) (by decide))
private def bEq_81_169_raw := bBinMul extSideCtx 81 169
private def bEq_81_169 := bCap 3500000 bEq_81_169_raw (by decide)
private def bEq_16_13689 := bCap 520000 (bBinMul extSideCtx 16 13689)
  (bBinMul_pow2_bound_ext 4 13689 (by decide) (by decide) (by decide))
private def bEq_32_219024 := bCap 1000000 (bBinMul extSideCtx 32 219024) (by decide)
private def bEq_512_13689 := bCap 1120000 (bBinMul extSideCtx 512 13689)
  (bBinMul_pow2_bound_ext 9 13689 (by decide) (by decide) (by decide))
private def bEq_512_19079 := bCap 1120000 (bBinMul extSideCtx 512 19079)
  (bBinMul_pow2_bound_ext 9 19079 (by decide) (by decide) (by decide))
private def bEq_512_32768 := bCap 1120000 (bBinMul extSideCtx 512 32768)
  (bBinMul_pow2_bound_ext 9 32768 (by decide) (by decide) (by decide))
private def bEq_13689_19078 := bCap 4000000 (bBinAdd extSideCtx 13689 19078)
  (bBinAdd_disjoint_bound_ext 15 13689 19078 (by decide) (by decide) (by decide) (by decide))
private def bEq_S19078 := bCap 1000 (bBinSucc extSideCtx 19078)
  (bBinSucc_even_bound_ext 19078 (by decide) (by decide) (by decide))
private def bEq_S32767 := bCap 4505000 (bBinSucc extSideCtx 32767)
  (bBinSucc_bound_ext 15 32767 (by decide) (by decide))
private def bEq_13689_19079_raw : BCert (.eq (.add (binTerm 13689) (binTerm 19079)) (binTerm 32768) :: extCtx) :=
  bTrans extSideCtx
    (bAddCongR extSideCtx (binTerm 13689) (bSymm extSideCtx bEq_S19078))
    (bTrans extSideCtx (bAddSuccR extSideCtx (binTerm 13689) (binTerm 19078))
      (bTrans extSideCtx (bSuccCong extSideCtx bEq_13689_19078) bEq_S32767))
private def bEq_13689_19079 := bCap 8800000 bEq_13689_19079_raw (by decide)
private def bEq_7008768_9768448_raw : BCert (.eq (.add (binTerm 7008768) (binTerm 9768448)) (binTerm 16777216) :: extCtx) :=
  bTrans extSideCtx
    (bAddCong extSideCtx (bSymm extSideCtx bEq_512_13689) (bSymm extSideCtx bEq_512_19079))
    (bTrans extSideCtx (bSymm extSideCtx (bMulLDist extSideCtx (binTerm 512) (binTerm 13689) (binTerm 19079)
        (by rw [maxVarTerm_binTerm]; omega) (by rw [maxVarTerm_binTerm]; omega)))
      (bTrans extSideCtx (bMulCongR extSideCtx (binTerm 512) bEq_13689_19079) bEq_512_32768))
private def bEq_7008768_9768448 := bCap 12600000 bEq_7008768_9768448_raw (by decide)
private def bEq_S16777215 := bCap 7160000 (bBinSucc extSideCtx 16777215)
  (bBinSucc_bound_ext 24 16777215 (by decide) (by decide))

/-- Budgeted `2 * a ≤ 2 * b → a ≤ b` in `SideCtx` (from `(binTerm 2 * a) + w = binTerm 2 * b`). -/
def bLeCancelTwoMul {side : List NNFForm} (ctx : SideCtx side) (a b w : Term)
    (ha : maxVarTerm a < 15) (hb : maxVarTerm b < 15) (hw : maxVarTerm w < 15)
    (h16 : ∀ q ∈ side, 16 ∉ freeVarsNNF q) (h17 : ∀ q ∈ side, 17 ∉ freeVarsNNF q)
    (hLe : BCert (.eq (.add (.mul (binTerm 2) a) w) (.mul (binTerm 2) b) :: side)) :
    BCert (leFormW 15 a b :: side) :=
  let goal := leFormW 15 a b
  let ctxG := ctx.cons goal rfl
  have h16G : ∀ q ∈ goal :: side, 16 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp only [goal, freeVarsNNF, List.mem_filter, List.mem_append, termVars,
        List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨(h' | h') | h', _⟩
      · have := termVars_le_maxVarTerm h'; omega
      · omega
      · have := termVars_le_maxVarTerm h'; omega
    · exact h16 q ht
  -- Branch 1: `a + v16 = b` → `leFormW 15 a b` immediately!
  let ctx1 := ctxG.cons (.neq (.add a (.var 16)) b) rfl
  let p1 : BCert (.neq (.add a (.var 16)) b :: goal :: side) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) ctx1.hns (bIntroLe15 ctx1 (.var 16) ha hb (bEqHyp ctx1 List.mem_cons_self))
  -- Branch 2: `b + v16 = a`: split `v16 = 0` (`a = b` → `leFormW 15 a b`) vs `v16 = S(v17)` (contradiction!)
  let ctx2 := ctxG.cons (.neq (.add b (.var 16)) a) rfl
  have h17_2 : ∀ q ∈ .neq (.add b (.var 16)) a :: goal :: side, 17 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | h1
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
  let ctx2a := ctx2.cons (.neq (.var 16) .zero) rfl
  let hBA0 : BCert (.eq a b :: _) :=
    bSymm ctx2a (bTrans ctx2a (bSymm ctx2a (bAddZeroR ctx2a b))
      (bTrans ctx2a (bAddCongR ctx2a b (bSymm ctx2a (bEqHyp ctx2a List.mem_cons_self)))
        (bEqHyp ctx2a (List.mem_cons_of_mem _ List.mem_cons_self))))
  let p2a : BCert (.neq (.var 16) .zero :: .neq (.add b (.var 16)) a :: goal :: side) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) ctx2a.hns (bIntroLe15 ctx2a .zero ha hb (bTrans ctx2a (bAddZeroR ctx2a a) hBA0))
  let ctx2b := ctx2.cons (.neq (.var 16) (.succ (.var 17))) rfl
  let hBA_S : BCert (.eq (.add b (.succ (.var 17))) a :: _) :=
    bTrans ctx2b (bAddCongR ctx2b b (bSymm ctx2b (bEqHyp ctx2b List.mem_cons_self)))
      (bEqHyp ctx2b (List.mem_cons_of_mem _ List.mem_cons_self))
  let hLe2b : BCert (.eq (.add (.mul (binTerm 2) a) w) (.mul (binTerm 2) b) :: _) :=
    bWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))))
      (noShadowSeq_cons_of rfl ctx2b.hns) hLe
  let t2 := binTerm 2
  have ht2 : maxVarTerm t2 < 20 := by rw [maxVarTerm_binTerm]; omega
  let hSelf2 : BCert (.eq (.add (.mul t2 b) (.succ (.add (.add (.mul t2 (.var 17)) (.succ .zero)) w))) (.mul t2 b) :: _) :=
    -- `t2 * S(v17) = t2 * v17 + 2 = S(t2 * v17 + 1)`
    let h2S : BCert (.eq (.mul t2 (.succ (.var 17))) (.succ (.add (.mul t2 (.var 17)) (.succ .zero))) :: _) :=
      bTrans ctx2b (bMulSuccR ctx2b t2 (.var 17))
        (bTrans ctx2b (bAddCongR ctx2b (.mul t2 (.var 17)) (bSymm ctx2b (bBinSucc ctx2b 1)))
          (bAddSuccR ctx2b (.mul t2 (.var 17)) (.succ .zero)))
    bTrans ctx2b (bAddCongR ctx2b (.mul t2 b)
        (bSymm ctx2b (bAddSuccL ctx2b (.add (.mul t2 (.var 17)) (.succ .zero)) w (by simp [maxVarTerm, t2, maxVarTerm_binTerm]))))
      (bTrans ctx2b (bSymm ctx2b (bAddAssoc ctx2b (.mul t2 b) (.succ (.add (.mul t2 (.var 17)) (.succ .zero))) w
          (by simp [maxVarTerm, t2, maxVarTerm_binTerm]; omega)
          (by simp [maxVarTerm, t2, maxVarTerm_binTerm])))
        (bTrans ctx2b (bAddCongL ctx2b w
          (bTrans ctx2b (bAddCongR ctx2b (.mul t2 b) (bSymm ctx2b h2S))
            (bTrans ctx2b (bSymm ctx2b (bMulLDist ctx2b t2 b (.succ (.var 17)) ht2 (by omega)))
              (bMulCongR ctx2b t2 hBA_S)))) hLe2b))
  let p2b := bNotLtSelf ctx2b (by simp [maxVarTerm, t2, maxVarTerm_binTerm]; omega) hSelf2
  let p2 := bZeroOrSuccSplit ctx2 (.var 16) 17 (by decide) (by decide) (by decide) h17_2 p2a p2b
  bLeTotalSplit ctxG a b 16 (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) h16G p1 p2

/-- Reusable `notLe` + `notLe` → `notLe` helper: given `a ≤ b` and `b ≤ c`, prove `a ≤ c`. -/
private def bLeTransEq {side : List NNFForm} (ctx : SideCtx side) {a b c w1 w2 : Term}
    (ha : maxVarTerm a < 20) (hw1 : maxVarTerm w1 < 20)
    (p1 : BCert (.eq (.add a w1) b :: side)) (p2 : BCert (.eq (.add b w2) c :: side)) :
    BCert (.eq (.add a (.add w1 w2)) c :: side) :=
  bTrans ctx (bSymm ctx (bAddAssoc ctx a w1 w2 ha hw1)) (bTrans ctx (bAddCongL ctx w2 p1) p2)

/-- Reusable `a ≤ b` and `c ≤ d` → `a * c ≤ b * d` equality witness helper. -/
private def bMulLeEq {side : List NNFForm} (ctx : SideCtx side) {a b c d w1 w2 : Term}
    (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20)
    (hw1 : maxVarTerm w1 < 20) (_hw2 : maxVarTerm w2 < 20)
    (p1 : BCert (.eq (.add a w1) b :: side)) (p2 : BCert (.eq (.add c w2) d :: side)) :
    BCert (.eq (.add (.mul a c) (.add (.mul w1 c) (.mul b w2))) (.mul b d) :: side) :=
  bTrans ctx (bSymm ctx (bAddAssoc ctx (.mul a c) (.mul w1 c) (.mul b w2)
      (by simp [maxVarTerm]; omega) (by simp [maxVarTerm]; omega)))
    (bTrans ctx (bAddCongL ctx (.mul b w2)
        (bTrans ctx (bSymm ctx (bMulRDist ctx a w1 c ha hw1 hc)) (bMulCongL ctx c p1)))
      (bTrans ctx (bSymm ctx (bMulLDist ctx b c w2 hb hc)) (bMulCongR ctx b p2)))

/-! ## Part 2: Block A — Fixed-Bin Limit & Finite Fixed-Bin Obstruction (`C1`–`C2`) -/

/-- **C1 (`fixedBinSimultaneousCoverageForm`, exact arithmetic core of `E11D4FixedBinLimit.simultaneous`):**
    `∀ L I J U K, 511 * L ≤ 512 * I → 511 * L ≤ 512 * J → U ≤ L → U + K = I + J → 255 * L ≤ 256 * K`. -/
def fixedBinSimultaneousCoverageForm : NNFForm :=
  let l := Term.var 0; let i := Term.var 1; let j := Term.var 2; let u := Term.var 3; let k := Term.var 4
  wrapAllVars [0, 1, 2, 3, 4]
    (.or (notLeFormW 11 (.mul (binTerm 511) l) (.mul (binTerm 512) i))
         (.or (notLeFormW 12 (.mul (binTerm 511) l) (.mul (binTerm 512) j))
              (.or (notLeFormW 13 u l)
                   (.or (.neq (.add u k) (.add i j))
                        (leFormW 15 (.mul (binTerm 255) l) (.mul (binTerm 256) k))))))

private def bCertC1Core {side : List NNFForm} (ctx : SideCtx side)
    (h16 : ∀ q ∈ side, 16 ∉ freeVarsNNF q) (h17 : ∀ q ∈ side, 17 ∉ freeVarsNNF q)
    (hI : BCert (.eq (.add (.mul (binTerm 511) (.var 0)) (.var 11)) (.mul (binTerm 512) (.var 1)) :: side))
    (hJ : BCert (.eq (.add (.mul (binTerm 511) (.var 0)) (.var 12)) (.mul (binTerm 512) (.var 2)) :: side))
    (hU : BCert (.eq (.add (.var 3) (.var 13)) (.var 0) :: side))
    (hEq : BCert (.eq (.add (.var 3) (.var 4)) (.add (.var 1) (.var 2)) :: side)) :
    BCert (leFormW 15 (.mul (binTerm 255) (.var 0)) (.mul (binTerm 256) (.var 4)) :: side) :=
  let l := Term.var 0; let i := Term.var 1; let j := Term.var 2; let u := Term.var 3; let k := Term.var 4
  let t2 := binTerm 2; let t255 := binTerm 255; let t256 := binTerm 256
  let t510 := binTerm 510; let t511 := binTerm 511; let t512 := binTerm 512
  have ht511 : maxVarTerm t511 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht512 : maxVarTerm t512 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht510 : maxVarTerm t510 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht2 : maxVarTerm t2 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht255 : maxVarTerm t255 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht256 : maxVarTerm t256 < 20 := by rw [maxVarTerm_binTerm]; omega
  let h511_2 : BCert (.eq (.add (.mul t511 l) (.mul t511 l)) (.add (.mul t512 l) (.mul t510 l)) :: side) :=
    bTrans ctx (bSymm ctx (bMulRDist ctx t511 t511 l ht511 ht511 (by decide)))
      (bTrans ctx (bMulCongL ctx l (bTrans ctx (bLiftExt rfl ctx bEq_511_511) (bSymm ctx (bLiftExt rfl ctx bEq_512_510))))
        (bMulRDist ctx t512 t510 l ht512 ht510 (by decide)))
  let wSum := Term.add (.add (.var 11) (.var 12)) (.mul t512 (.var 13))
  have h510l : maxVarTerm (.mul t510 l) < 20 := by simp [maxVarTerm, t510, maxVarTerm_binTerm, l]
  have h512l : maxVarTerm (.mul t512 l) < 20 := by simp [maxVarTerm, t512, maxVarTerm_binTerm, l]
  have h511l : maxVarTerm (.mul t511 l) < 20 := by simp [maxVarTerm, t511, maxVarTerm_binTerm, l]
  let hSumIJ : BCert (.eq (.add (.add (.mul t511 l) (.mul t511 l)) (.add (.var 11) (.var 12)))
                          (.add (.mul t512 u) (.mul t512 k)) :: side) :=
    bTrans ctx (bAddFourMid ctx (.mul t511 l) (.mul t511 l) (.var 11) (.var 12) h511l h511l (by decide))
      (bTrans ctx (bAddCong ctx hI hJ)
        (bTrans ctx (bSymm ctx (bMulLDist ctx t512 i j ht512 (by decide)))
          (bTrans ctx (bMulCongR ctx t512 (bSymm ctx hEq))
            (bMulLDist ctx t512 u k ht512 (by decide)))))
  let hCancelArg : BCert (.eq (.add (.mul t512 l) (.add (.mul t510 l) wSum))
                              (.add (.mul t512 l) (.mul t512 k)) :: side) :=
    bTrans ctx (bSymm ctx (bAddAssoc ctx (.mul t512 l) (.mul t510 l) wSum h512l h510l))
      (bTrans ctx (bSymm ctx (bAddAssoc ctx (.add (.mul t512 l) (.mul t510 l)) (.add (.var 11) (.var 12)) (.mul t512 (.var 13))
          (by simp [maxVarTerm, t512, t510, maxVarTerm_binTerm, l]) (by decide)))
        (bTrans ctx (bAddCongL ctx (.mul t512 (.var 13))
          (bTrans ctx (bAddCongL ctx (.add (.var 11) (.var 12)) (bSymm ctx h511_2)) hSumIJ))
          (bTrans ctx (bAddAssoc ctx (.mul t512 u) (.mul t512 k) (.mul t512 (.var 13))
              (by simp [maxVarTerm, t512, maxVarTerm_binTerm, u]) (by simp [maxVarTerm, t512, maxVarTerm_binTerm, k]))
            (bTrans ctx (bAddCongR ctx (.mul t512 u) (bAddComm ctx (.mul t512 k) (.mul t512 (.var 13))
                (by simp [maxVarTerm, t512, maxVarTerm_binTerm, k])))
              (bTrans ctx (bSymm ctx (bAddAssoc ctx (.mul t512 u) (.mul t512 (.var 13)) (.mul t512 k)
                  (by simp [maxVarTerm, t512, maxVarTerm_binTerm, u]) (by simp [maxVarTerm, t512, maxVarTerm_binTerm])))
                (bAddCongL ctx (.mul t512 k)
                  (bTrans ctx (bSymm ctx (bMulLDist ctx t512 u (.var 13) ht512 (by decide)))
                    (bMulCongR ctx t512 hU))))))))
  let h510Le512 : BCert (.eq (.add (.mul t510 l) wSum) (.mul t512 k) :: side) :=
    bAddCancelL ctx (by simp [maxVarTerm, t510, t512, wSum, maxVarTerm_binTerm, l])
      (by simp [maxVarTerm, t512, maxVarTerm_binTerm, k]) hCancelArg
  let h2x : BCert (.eq (.add (.mul t2 (.mul t255 l)) wSum) (.mul t2 (.mul t256 k)) :: side) :=
    let hL2 : BCert (.eq (.mul t2 (.mul t255 l)) (.mul t510 l) :: side) :=
      bTrans ctx (bSymm ctx (bMulAssoc ctx t2 t255 l ht2 ht255))
        (bMulCongL ctx l (bLiftExt rfl ctx bEq_2_255))
    let hR2 : BCert (.eq (.mul t512 k) (.mul t2 (.mul t256 k)) :: side) :=
      bSymm ctx (bTrans ctx (bSymm ctx (bMulAssoc ctx t2 t256 k ht2 ht256))
        (bMulCongL ctx k (bLiftExt rfl ctx bEq_2_256)))
    bTrans ctx (bAddCongL ctx wSum hL2) (bTrans ctx h510Le512 hR2)
  bLeCancelTwoMul ctx (.mul t255 l) (.mul t256 k) wSum
    (by simp [maxVarTerm, t255, maxVarTerm_binTerm, l])
    (by simp [maxVarTerm, t256, maxVarTerm_binTerm, k])
    (by simp [maxVarTerm, wSum, t512, maxVarTerm_binTerm]) h16 h17 h2x

def bCertC1InRing : BCert (fixedBinSimultaneousCoverageForm :: extCtx) :=
  let l := Term.var 0; let i := Term.var 1; let j := Term.var 2; let u := Term.var 3; let k := Term.var 4
  let t255 := binTerm 255; let t256 := binTerm 256
  let t511 := binTerm 511; let t512 := binTerm 512
  let concl := leFormW 15 (.mul t255 l) (.mul t256 k)
  let in3 := NNFForm.or (.neq (.add u k) (.add i j)) concl
  let in2 := NNFForm.or (notLeFormW 13 u l) in3
  let in1 := NNFForm.or (notLeFormW 12 (.mul t511 l) (.mul t512 j)) in2
  let ctx0 := extSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add (.mul t511 l) (.var 11)) (.mul t512 i)) rfl
  let ctx1i := ctx1.cons in2 rfl
  let ctx2 := ctx1i.cons (.neq (.add (.mul t511 l) (.var 12)) (.mul t512 j)) rfl
  let ctx2i := ctx2.cons in3 rfl
  let ctx3 := ctx2i.cons (.neq (.add u (.var 13)) l) rfl
  let ctx3c := ctx3.cons concl rfl
  let ctx4 := ctx3c.cons (.neq (.add u k) (.add i j)) rfl
  let hI := bEqHyp ctx4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  let hJ := bEqHyp ctx4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hU := bEqHyp ctx4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hEq := bEqHyp ctx4 List.mem_cons_self
  have hfresh16 : ∀ q ∈ .neq (.add u k) (.add i j) :: concl :: .neq (.add u (.var 13)) l :: in3 ::
      .neq (.add (.mul t511 l) (.var 12)) (.mul t512 j) :: in2 ::
      .neq (.add (.mul t511 l) (.var 11)) (.mul t512 i) :: in1 :: extCtx, 16 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, u, k, i, j]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [concl, freeVarsNNF, termVars, t255, t256, l, k, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [freeVarsNNF, termVars, u, l]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [in3, concl, freeVarsNNF, termVars, u, k, i, j, t255, t256, l, termVars_binTerm]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [freeVarsNNF, termVars, t511, t512, l, j, termVars_binTerm]
            · rcases List.mem_cons.mp h5 with rfl | h6
              · simp [in2, in3, concl, freeVarsNNF, termVars, u, k, i, j, t255, t256, l, termVars_binTerm]
              · rcases List.mem_cons.mp h6 with rfl | h7
                · simp [freeVarsNNF, termVars, t511, t512, l, i, termVars_binTerm]
                · rcases List.mem_cons.mp h7 with rfl | ht
                  · simp [in1, in2, in3, concl, freeVarsNNF, termVars, u, k, i, j, t511, t512, t255, t256, l, termVars_binTerm]
                  · exact extCtx_freeVars_nil q ht 16
  have hfresh17 : ∀ q ∈ .neq (.add u k) (.add i j) :: concl :: .neq (.add u (.var 13)) l :: in3 ::
      .neq (.add (.mul t511 l) (.var 12)) (.mul t512 j) :: in2 ::
      .neq (.add (.mul t511 l) (.var 11)) (.mul t512 i) :: in1 :: extCtx, 17 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, u, k, i, j]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [concl, freeVarsNNF, termVars, t255, t256, l, k, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [freeVarsNNF, termVars, u, l]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [in3, concl, freeVarsNNF, termVars, u, k, i, j, t255, t256, l, termVars_binTerm]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [freeVarsNNF, termVars, t511, t512, l, j, termVars_binTerm]
            · rcases List.mem_cons.mp h5 with rfl | h6
              · simp [in2, in3, concl, freeVarsNNF, termVars, u, k, i, j, t255, t256, l, termVars_binTerm]
              · rcases List.mem_cons.mp h6 with rfl | h7
                · simp [freeVarsNNF, termVars, t511, t512, l, i, termVars_binTerm]
                · rcases List.mem_cons.mp h7 with rfl | ht
                  · simp [in1, in2, in3, concl, freeVarsNNF, termVars, u, k, i, j, t511, t512, t255, t256, l, termVars_binTerm]
                  · exact extCtx_freeVars_nil q ht 17
  let pConcl := bCertC1Core ctx4 hfresh16 hfresh17 hI hJ hU hEq
  let p4 : BCert (.neq (.add u k) (.add i j) :: concl :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx4.hns pConcl
  let p3 : BCert (.neq (.add u (.var 13)) l :: in3 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx3.hns (bPackOr2 rfl rfl ctx3 p4)
  have h13_2i : ∀ q ∈ in3 :: _ :: _ :: _ :: _ :: extCtx, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in3, concl, freeVarsNNF, termVars, u, k, i, j, t255, t256, l, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, t511, t512, l, j, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in2, in3, concl, freeVarsNNF, termVars, u, k, i, j, t255, t256, l, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, t511, t512, l, i, termVars_binTerm]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [in1, in2, in3, concl, freeVarsNNF, termVars, u, k, i, j, t511, t512, t255, t256, l, termVars_binTerm]
            · exact extCtx_freeVars_nil q ht 13
  let p2 : BCert (.neq (.add (.mul t511 l) (.var 12)) (.mul t512 j) :: in2 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (bPackOr2 rfl rfl ctx2 (bIntroNotLe ctx2i 13 u l h13_2i (by decide) (by decide) p3))
  have h12_1i : ∀ q ∈ in2 :: _ :: _ :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in2, in3, concl, freeVarsNNF, termVars, u, k, i, j, t255, t256, l, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, t511, t512, l, i, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [in1, in2, in3, concl, freeVarsNNF, termVars, u, k, i, j, t511, t512, t255, t256, l, termVars_binTerm]
        · exact extCtx_freeVars_nil q ht 12
  let p1 : BCert (.neq (.add (.mul t511 l) (.var 11)) (.mul t512 i) :: in1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (bPackOr2 rfl rfl ctx1 (bIntroNotLe ctx1i 12 (.mul t511 l) (.mul t512 j) h12_1i
        (by simp [maxVarTerm, t511, maxVarTerm_binTerm, l]) (by simp [maxVarTerm, t512, maxVarTerm_binTerm, j]) p2))
  have h11_0 : ∀ q ∈ in1 :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, in2, in3, concl, freeVarsNNF, termVars, u, k, i, j, t511, t512, t255, t256, l, termVars_binTerm]
    · exact extCtx_freeVars_nil q ht 11
  bWrapAllVars [0, 1, 2, 3, 4] _ (by decide) rfl
    (bPackOr2 rfl rfl extSideCtx (bIntroNotLe ctx0 11 (.mul t511 l) (.mul t512 i) h11_0
      (by simp [maxVarTerm, t511, maxVarTerm_binTerm, l]) (by simp [maxVarTerm, t512, maxVarTerm_binTerm, i]) p1))

/-- **C2 (`finiteFixedBinObstructionForm`, exact arithmetic core of `E11D4FiniteFixedBinObstruction.fails`):**
    `∀ L ei ej, 0 < L → ei + ej ≤ L → 511 * L ≤ 512 * ei → 512 * ej < 511 * L`. -/
def finiteFixedBinObstructionForm : NNFForm :=
  let l := Term.var 0; let ei := Term.var 1; let ej := Term.var 2
  wrapAllVars [0, 1, 2]
    (.or (notLtFormW 11 .zero l)
         (.or (notLeFormW 12 (.add ei ej) l)
              (.or (notLeFormW 13 (.mul (binTerm 511) l) (.mul (binTerm 512) ei))
                   (ltFormW 15 (.mul (binTerm 512) ej) (.mul (binTerm 511) l)))))

def bCertC2InRing : BCert (finiteFixedBinObstructionForm :: extCtx) :=
  let l := Term.var 0; let ei := Term.var 1; let ej := Term.var 2
  let t509 := binTerm 509; let t510 := binTerm 510; let t511 := binTerm 511; let t512 := binTerm 512
  let concl := ltFormW 15 (.mul t512 ej) (.mul t511 l)
  let in2 := NNFForm.or (notLeFormW 13 (.mul t511 l) (.mul t512 ei)) concl
  let in1 := NNFForm.or (notLeFormW 12 (.add ei ej) l) in2
  let ctx0 := extSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add .zero (.succ (.var 11))) l) rfl
  let ctx1i := ctx1.cons in2 rfl
  let ctx2 := ctx1i.cons (.neq (.add (.add ei ej) (.var 12)) l) rfl
  let ctx2c := ctx2.cons concl rfl
  let ctx3 := ctx2c.cons (.neq (.add (.mul t511 l) (.var 13)) (.mul t512 ei)) rfl
  let hPos := bEqHyp ctx3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hCap := bEqHyp ctx3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hEi := bEqHyp ctx3 List.mem_cons_self
  have ht510 : maxVarTerm t510 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht511 : maxVarTerm t511 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht512 : maxVarTerm t512 < 20 := by rw [maxVarTerm_binTerm]; omega
  -- `L = S(v11)`, so `510 * L = 510 * S(v11) = 510 * v11 + 510 = S(510 * v11 + 509)`
  let hLS : BCert (.eq (.succ (.var 11)) l :: _) :=
    bTrans ctx3 (bSymm ctx3 (bAddZeroL ctx3 (.succ (.var 11)))) hPos
  let h510S : BCert (.eq (.mul t510 l) (.succ (.add (.mul t510 (.var 11)) t509)) :: _) :=
    bTrans ctx3 (bMulCongR ctx3 t510 (bSymm ctx3 hLS))
      (bTrans ctx3 (bMulSuccR ctx3 t510 (.var 11))
        (bTrans ctx3 (bAddCongR ctx3 (.mul t510 (.var 11)) (bSymm ctx3 (bBinSucc ctx3 509)))
          (bAddSuccR ctx3 (.mul t510 (.var 11)) t509)))
  -- `L + (512*ej + (510*L + (v13 + 512*v12))) = 511*L + (512*ej + v13 + 512*v12) = 512*ei + 512*ej + 512*v12 = 512*L = L + 511*L`
  let wBase := Term.add (.var 13) (.mul t512 (.var 12))
  let wMid := Term.add (.mul t510 l) wBase
  let h511Eq : BCert (.eq (.add l (.mul t510 l)) (.mul t511 l) :: _) :=
    bTrans ctx3 (bAddCongL ctx3 (.mul t510 l) (bSymm ctx3 (bMulOneL ctx3 l)))
      (bTrans ctx3 (bSymm ctx3 (bMulRDist ctx3 (.succ .zero) t510 l (by decide) ht510 (by decide)))
        (bMulCongL ctx3 l (bBinAdd ctx3 1 510)))
  let h512Eq : BCert (.eq (.mul t512 l) (.add l (.mul t511 l)) :: _) :=
    bTrans ctx3 (bMulCongL ctx3 l (bSymm ctx3 (bBinAdd ctx3 1 511)))
      (bTrans ctx3 (bMulRDist ctx3 (.succ .zero) t511 l (by decide) ht511 (by decide))
        (bAddCongL ctx3 (.mul t511 l) (bMulOneL ctx3 l)))
  let hCancelArg : BCert (.eq (.add l (.add (.mul t512 ej) wMid)) (.add l (.mul t511 l)) :: _) :=
    have h512ej : maxVarTerm (.mul t512 ej) < 20 := by simp [maxVarTerm, t512, maxVarTerm_binTerm, ej]
    have h510l : maxVarTerm (.mul t510 l) < 20 := by simp [maxVarTerm, t510, maxVarTerm_binTerm, l]
    have h511l : maxVarTerm (.mul t511 l) < 20 := by simp [maxVarTerm, t511, maxVarTerm_binTerm, l]
    have h512ei : maxVarTerm (.mul t512 ei) < 20 := by simp [maxVarTerm, t512, maxVarTerm_binTerm, ei]
    bTrans ctx3 (bAddLeftComm ctx3 l (.mul t512 ej) wMid (by decide) h512ej)
      (bTrans ctx3 (bAddCongR ctx3 (.mul t512 ej)
          (bTrans ctx3 (bSymm ctx3 (bAddAssoc ctx3 l (.mul t510 l) wBase (by decide) h510l))
            (bTrans ctx3 (bAddCongL ctx3 wBase h511Eq)
              (bTrans ctx3 (bSymm ctx3 (bAddAssoc ctx3 (.mul t511 l) (.var 13) (.mul t512 (.var 12)) h511l (by decide)))
                (bAddCongL ctx3 (.mul t512 (.var 12)) hEi)))))
        (bTrans ctx3 (bSymm ctx3 (bAddAssoc ctx3 (.mul t512 ej) (.mul t512 ei) (.mul t512 (.var 12)) h512ej h512ei))
          (bTrans ctx3 (bAddCongL ctx3 (.mul t512 (.var 12))
            (bTrans ctx3 (bAddComm ctx3 (.mul t512 ej) (.mul t512 ei) h512ej)
              (bSymm ctx3 (bMulLDist ctx3 t512 ei ej ht512 (by decide)))))
            (bTrans ctx3 (bSymm ctx3 (bMulLDist ctx3 t512 (.add ei ej) (.var 12) ht512 (by decide)))
              (bTrans ctx3 (bMulCongR ctx3 t512 hCap) h512Eq)))))
  let hEjMid : BCert (.eq (.add (.mul t512 ej) wMid) (.mul t511 l) :: _) :=
    bAddCancelL ctx3 (by simp [maxVarTerm, wMid, wBase, t510, t512, maxVarTerm_binTerm, l, ej])
      (by simp [maxVarTerm, t511, maxVarTerm_binTerm, l]) hCancelArg
  let wFinal := Term.add (.add (.mul t510 (.var 11)) t509) wBase
  let hEjLt : BCert (.eq (.add (.mul t512 ej) (.succ wFinal)) (.mul t511 l) :: _) :=
    bTrans ctx3 (bAddCongR ctx3 (.mul t512 ej)
        (bTrans ctx3 (bSymm ctx3 (bAddSuccL ctx3 (.add (.mul t510 (.var 11)) t509) wBase
            (by simp [maxVarTerm, t510, t509, maxVarTerm_binTerm])))
          (bAddCongL ctx3 wBase (bSymm ctx3 h510S)))) hEjMid
  let p3 : BCert (.neq (.add (.mul t511 l) (.var 13)) (.mul t512 ei) :: concl :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx3.hns (bIntroLt15 ctx3 wFinal
        (by simp [maxVarTerm, t512, maxVarTerm_binTerm, ej])
        (by simp [maxVarTerm, t511, maxVarTerm_binTerm, l]) hEjLt)
  have h13_2c : ∀ q ∈ concl :: _ :: _ :: _ :: _ :: extCtx, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [concl, freeVarsNNF, termVars, t512, t511, ej, l, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, ei, ej, l]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in2, concl, freeVarsNNF, termVars, t511, t512, ei, ej, l, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, l]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [in1, in2, concl, freeVarsNNF, termVars, t511, t512, ei, ej, l, termVars_binTerm]
            · exact extCtx_freeVars_nil q ht 13
  let p2 : BCert (.neq (.add (.add ei ej) (.var 12)) l :: in2 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (bPackOr2 rfl rfl ctx2 (bIntroNotLe ctx2c 13 (.mul t511 l) (.mul t512 ei) h13_2c
        (by simp [maxVarTerm, t511, maxVarTerm_binTerm, l]) (by simp [maxVarTerm, t512, maxVarTerm_binTerm, ei]) p3))
  have h12_1i : ∀ q ∈ in2 :: _ :: _ :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in2, concl, freeVarsNNF, termVars, t511, t512, ei, ej, l, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, l]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [in1, in2, concl, freeVarsNNF, termVars, t511, t512, ei, ej, l, termVars_binTerm]
        · exact extCtx_freeVars_nil q ht 12
  let p1 : BCert (.neq (.add .zero (.succ (.var 11))) l :: in1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (bPackOr2 rfl rfl ctx1 (bIntroNotLe ctx1i 12 (.add ei ej) l h12_1i (by decide) (by decide) p2))
  have h11_0 : ∀ q ∈ in1 :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, in2, concl, freeVarsNNF, termVars, t511, t512, ei, ej, l, termVars_binTerm]
    · exact extCtx_freeVars_nil q ht 11
  bWrapAllVars [0, 1, 2] _ (by decide) rfl
    (bPackOr2 rfl rfl extSideCtx (bIntroNotLt ctx0 11 .zero l h11_0 (by decide) (by decide) p1))

/-! ## Part 3: Block B — Committed Baseline, Arc Geometry, Radial Tube & Angular Charge (`C3`–`C7`) -/

/-- **C3 (`committedBaselineResidualForm`, exact arithmetic core of `E11D4CommittedBaseline.residual`):**
    `∀ K d, 0 < d → K * d = 8 → (20 * K) * (1026 * (d * (d * d))) < 262144 * (d * d)`. -/
def committedBaselineResidualForm : NNFForm :=
  let k := Term.var 0; let d := Term.var 1
  wrapAllVars [0, 1]
    (.or (notLtFormW 11 .zero d)
         (.or (.neq (.mul k d) (binTerm 8))
              (ltFormW 15 (.mul (.mul (binTerm 20) k) (.mul (binTerm 1026) (.mul d (.mul d d))))
                          (.mul (binTerm 262144) (.mul d d)))))

def bCertC3InRing : BCert (committedBaselineResidualForm :: extCtx) :=
  let k := Term.var 0; let d := Term.var 1
  let t8 := binTerm 8; let t20 := binTerm 20; let t1026 := binTerm 1026
  let t164160 := binTerm 164160; let t97983 := binTerm 97983; let t97984 := binTerm 97984
  let t262144 := binTerm 262144
  let dd := Term.mul d d
  let concl := ltFormW 15 (.mul (.mul t20 k) (.mul t1026 (.mul d dd))) (.mul t262144 dd)
  let in1 := NNFForm.or (.neq (.mul k d) t8) concl
  let ctx0 := extSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add .zero (.succ (.var 11))) d) rfl
  let ctx1c := ctx1.cons concl rfl
  let ctx2 := ctx1c.cons (.neq (.mul k d) t8) rfl
  let hPos := bEqHyp ctx2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hKd := bEqHyp ctx2 List.mem_cons_self
  have ht20 : maxVarTerm t20 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht1026 : maxVarTerm t1026 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht8 : maxVarTerm t8 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht164160 : maxVarTerm t164160 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht97984 : maxVarTerm t97984 < 20 := by rw [maxVarTerm_binTerm]; omega
  -- LHS = (20 * 1026) * ((K * d) * dd) = (20520 * 8) * dd = 164160 * dd
  let hLHS : BCert (.eq (.mul (.mul t20 k) (.mul t1026 (.mul d dd))) (.mul t164160 dd) :: _) :=
    bTrans ctx2 (bMulAssoc ctx2 t20 k (.mul t1026 (.mul d dd)) ht20 (by decide))
      (bTrans ctx2 (bMulCongR ctx2 t20 (bMulLeftComm ctx2 k t1026 (.mul d dd) (by decide) ht1026))
        (bTrans ctx2 (bSymm ctx2 (bMulAssoc ctx2 t20 t1026 (.mul k (.mul d dd)) ht20 ht1026))
          (bTrans ctx2 (bMulCong ctx2 (bLiftExt rfl ctx2 bEq_20_1026)
              (bTrans ctx2 (bSymm ctx2 (bMulAssoc ctx2 k d dd (by decide) (by decide)))
                (bMulCongL ctx2 dd hKd)))
            (bTrans ctx2 (bSymm ctx2 (bMulAssoc ctx2 (binTerm 20520) t8 dd
                (by rw [maxVarTerm_binTerm]; omega) ht8))
              (bMulCongL ctx2 dd (bTrans ctx2 (bMulComm ctx2 (binTerm 20520) t8 (by rw [maxVarTerm_binTerm]; omega))
                (bLiftExt rfl ctx2 bEq_8_20520)))))))
  -- `dd = S(v11) * S(v11) = S(v11 * S(v11) + v11)`
  let hDS : BCert (.eq (.succ (.var 11)) d :: _) :=
    bTrans ctx2 (bSymm ctx2 (bAddZeroL ctx2 (.succ (.var 11)))) hPos
  let ddPred := Term.add (.mul (.var 11) (.succ (.var 11))) (.var 11)
  let hDDS : BCert (.eq dd (.succ ddPred) :: _) :=
    bTrans ctx2 (bMulCong ctx2 (bSymm ctx2 hDS) (bSymm ctx2 hDS))
      (bTrans ctx2 (bMulSuccL ctx2 (.var 11) (.succ (.var 11)) (by decide))
        (bAddSuccR ctx2 (.mul (.var 11) (.succ (.var 11))) (.var 11)))
  -- `97984 * dd = 97984 * S(ddPred) = S(97984 * ddPred + 97983)`
  let wGap := Term.add (.mul t97984 ddPred) t97983
  let hGapS : BCert (.eq (.succ wGap) (.mul t97984 dd) :: _) :=
    bSymm ctx2 (bTrans ctx2 (bMulCongR ctx2 t97984 hDDS)
      (bTrans ctx2 (bMulSuccR ctx2 t97984 ddPred)
        (bTrans ctx2 (bAddCongR ctx2 (.mul t97984 ddPred) (bSymm ctx2 (bLiftExt rfl ctx2 bEq_S97983)))
          (bAddSuccR ctx2 (.mul t97984 ddPred) t97983))))
  -- `LHS + S(wGap) = (164160 + 97984) * dd = 262144 * dd`
  let hEq : BCert (.eq (.add (.mul (.mul t20 k) (.mul t1026 (.mul d dd))) (.succ wGap)) (.mul t262144 dd) :: _) :=
    bTrans ctx2 (bAddCong ctx2 hLHS hGapS)
      (bTrans ctx2 (bSymm ctx2 (bMulRDist ctx2 t164160 t97984 dd ht164160 ht97984 (by decide)))
        (bMulCongL ctx2 dd (bLiftExt rfl ctx2 bEq_164160_97984)))
  let p2 : BCert (.neq (.mul k d) t8 :: concl :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (bIntroLt15 ctx2 wGap
        (by simp [maxVarTerm, t20, t1026, maxVarTerm_binTerm, k, d, dd])
        (by simp [maxVarTerm, t262144, maxVarTerm_binTerm, dd, d]) hEq)
  let p1 : BCert (.neq (.add .zero (.succ (.var 11))) d :: in1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (bPackOr2 rfl rfl ctx1 p2)
  have h11_0 : ∀ q ∈ in1 :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, concl, freeVarsNNF, termVars, t8, t20, t1026, t262144, k, d, dd, termVars_binTerm]
    · exact extCtx_freeVars_nil q ht 11
  bWrapAllVars [0, 1] _ (by decide) rfl
    (bPackOr2 rfl rfl extSideCtx (bIntroNotLt ctx0 11 .zero d h11_0 (by decide) (by decide) p1))

/-- **C4 (`committedBaselineCollarReserveForm`, exact arithmetic core of `E11D4CommittedBaseline.reference`):**
    `∀ J V B e1 e2 e, J ≤ V + B → B ≤ e1 + e2 → e1 ≤ e → e2 ≤ e → 1026 * e < J → 1024 * e < V`. -/
def committedBaselineCollarReserveForm : NNFForm :=
  let j := Term.var 0; let v := Term.var 1; let b := Term.var 2
  let e1 := Term.var 3; let e2 := Term.var 4; let e := Term.var 5
  wrapAllVars [0, 1, 2, 3, 4, 5]
    (.or (notLeFormW 10 j (.add v b))
         (.or (notLeFormW 11 b (.add e1 e2))
              (.or (notLeFormW 12 e1 e)
                   (.or (notLeFormW 13 e2 e)
                        (.or (notLtFormW 14 (.mul (binTerm 1026) e) j)
                             (ltFormW 15 (.mul (binTerm 1024) e) v))))))

def bCertC4InRing : BCert (committedBaselineCollarReserveForm :: extCtx) :=
  let j := Term.var 0; let v := Term.var 1; let b := Term.var 2
  let e1 := Term.var 3; let e2 := Term.var 4; let e := Term.var 5
  let t2 := binTerm 2; let t1024 := binTerm 1024; let t1026 := binTerm 1026
  let concl := ltFormW 15 (.mul t1024 e) v
  let in4 := NNFForm.or (notLtFormW 14 (.mul t1026 e) j) concl
  let in3 := NNFForm.or (notLeFormW 13 e2 e) in4
  let in2 := NNFForm.or (notLeFormW 12 e1 e) in3
  let in1 := NNFForm.or (notLeFormW 11 b (.add e1 e2)) in2
  let ctx0 := extSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add j (.var 10)) (.add v b)) rfl
  let ctx1i := ctx1.cons in2 rfl
  let ctx2 := ctx1i.cons (.neq (.add b (.var 11)) (.add e1 e2)) rfl
  let ctx2i := ctx2.cons in3 rfl
  let ctx3 := ctx2i.cons (.neq (.add e1 (.var 12)) e) rfl
  let ctx3i := ctx3.cons in4 rfl
  let ctx4 := ctx3i.cons (.neq (.add e2 (.var 13)) e) rfl
  let ctx4c := ctx4.cons concl rfl
  let ctx5 := ctx4c.cons (.neq (.add (.mul t1026 e) (.succ (.var 14))) j) rfl
  let hJV := bEqHyp ctx5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  let hB  := bEqHyp ctx5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  let hE1 := bEqHyp ctx5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hE2 := bEqHyp ctx5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hLt := bEqHyp ctx5 List.mem_cons_self
  have ht2 : maxVarTerm t2 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht1024 : maxVarTerm t1024 < 20 := by rw [maxVarTerm_binTerm]; omega
  -- `b + (v11 + (v12 + v13)) = 2 * e`
  let hB2e : BCert (.eq (.add b (.add (.var 11) (.add (.var 12) (.var 13)))) (.mul t2 e) :: _) :=
    bLeTransEq ctx5 (by decide) (by decide) hB
      (bTrans ctx5 (bAddFourMid ctx5 e1 e2 (.var 12) (.var 13) (by decide) (by decide) (by decide))
        (bTrans ctx5 (bAddCong ctx5 hE1 hE2) (bSymm ctx5 (bTwoMulEqAdd ctx5 e))))
  -- `j + (v10 + (v11 + (v12 + v13))) = v + 2*e`
  let wTail := Term.add (.var 10) (.add (.var 11) (.add (.var 12) (.var 13)))
  let hJ2e : BCert (.eq (.add j wTail) (.add v (.mul t2 e)) :: _) :=
    bTrans ctx5 (bSymm ctx5 (bAddAssoc ctx5 j (.var 10) (.add (.var 11) (.add (.var 12) (.var 13))) (by decide) (by decide)))
      (bTrans ctx5 (bAddCongL ctx5 (.add (.var 11) (.add (.var 12) (.var 13))) hJV)
        (bTrans ctx5 (bAddAssoc ctx5 v b (.add (.var 11) (.add (.var 12) (.var 13))) (by decide) (by decide))
          (bAddCongR ctx5 v hB2e)))
  -- `2*e + (1024*e + S(v14 + wTail)) = 2*e + v`
  let h1026 : BCert (.eq (.add (.mul t2 e) (.mul t1024 e)) (.mul t1026 e) :: _) :=
    bTrans ctx5 (bSymm ctx5 (bMulRDist ctx5 t2 t1024 e ht2 ht1024 (by decide)))
      (bMulCongL ctx5 e (bBinAdd ctx5 2 1024))
  let hCancelArg : BCert (.eq (.add (.mul t2 e) (.add (.mul t1024 e) (.succ (.add (.var 14) wTail))))
                              (.add (.mul t2 e) v) :: _) :=
    bTrans ctx5 (bSymm ctx5 (bAddAssoc ctx5 (.mul t2 e) (.mul t1024 e) (.succ (.add (.var 14) wTail))
        (by simp [maxVarTerm, t2, maxVarTerm_binTerm, e]) (by simp [maxVarTerm, t1024, maxVarTerm_binTerm, e])))
      (bTrans ctx5 (bAddCong ctx5 h1026 (bSymm ctx5 (bAddSuccL ctx5 (.var 14) wTail (by decide))))
        (bTrans ctx5 (bSymm ctx5 (bAddAssoc ctx5 (.mul t1026 e) (.succ (.var 14)) wTail
            (by simp [maxVarTerm, t1026, maxVarTerm_binTerm, e]) (by decide)))
          (bTrans ctx5 (bAddCongL ctx5 wTail hLt)
            (bTrans ctx5 hJ2e (bAddComm ctx5 v (.mul t2 e) (by decide))))))
  let hRes := bAddCancelL ctx5
    (by simp [maxVarTerm, t1024, wTail, maxVarTerm_binTerm, e]) (by decide) hCancelArg
  let p5 : BCert (.neq (.add (.mul t1026 e) (.succ (.var 14))) j :: concl :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx5.hns (bIntroLt15 ctx5 (.add (.var 14) wTail)
        (by simp [maxVarTerm, t1024, maxVarTerm_binTerm, e]) (by decide) hRes)
  have h14_4c : ∀ q ∈ concl :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: extCtx, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [concl, freeVarsNNF, termVars, t1024, e, v, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, e2, e]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in4, concl, freeVarsNNF, termVars, t1026, t1024, e, j, v, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, e1, e]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [in3, in4, concl, freeVarsNNF, termVars, t1026, t1024, e2, e, j, v, termVars_binTerm]
            · rcases List.mem_cons.mp h5 with rfl | h6
              · simp [freeVarsNNF, termVars, b, e1, e2]
              · rcases List.mem_cons.mp h6 with rfl | h7
                · simp [in2, in3, in4, concl, freeVarsNNF, termVars, t1026, t1024, e1, e2, e, j, v, termVars_binTerm]
                · rcases List.mem_cons.mp h7 with rfl | h8
                  · simp [freeVarsNNF, termVars, j, v, b]
                  · rcases List.mem_cons.mp h8 with rfl | ht
                    · simp [in1, in2, in3, in4, concl, freeVarsNNF, termVars, t1026, t1024, b, e1, e2, e, j, v, termVars_binTerm]
                    · exact extCtx_freeVars_nil q ht 14
  let p4 : BCert (.neq (.add e2 (.var 13)) e :: in4 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx4.hns (bPackOr2 rfl rfl ctx4 (bIntroNotLt ctx4c 14 (.mul t1026 e) j h14_4c
        (by simp [maxVarTerm, t1026, maxVarTerm_binTerm, e]) (by decide) p5))
  have h13_3i : ∀ q ∈ in4 :: _ :: _ :: _ :: _ :: _ :: _ :: extCtx, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in4, concl, freeVarsNNF, termVars, t1026, t1024, e, j, v, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, e1, e]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in3, in4, concl, freeVarsNNF, termVars, t1026, t1024, e2, e, j, v, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, b, e1, e2]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [in2, in3, in4, concl, freeVarsNNF, termVars, t1026, t1024, e1, e2, e, j, v, termVars_binTerm]
            · rcases List.mem_cons.mp h5 with rfl | h6
              · simp [freeVarsNNF, termVars, j, v, b]
              · rcases List.mem_cons.mp h6 with rfl | ht
                · simp [in1, in2, in3, in4, concl, freeVarsNNF, termVars, t1026, t1024, b, e1, e2, e, j, v, termVars_binTerm]
                · exact extCtx_freeVars_nil q ht 13
  let p3 : BCert (.neq (.add e1 (.var 12)) e :: in3 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx3.hns (bPackOr2 rfl rfl ctx3 (bIntroNotLe ctx3i 13 e2 e h13_3i (by decide) (by decide) p4))
  have h12_2i : ∀ q ∈ in3 :: _ :: _ :: _ :: _ :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in3, in4, concl, freeVarsNNF, termVars, t1026, t1024, e2, e, j, v, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, b, e1, e2]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in2, in3, in4, concl, freeVarsNNF, termVars, t1026, t1024, e1, e2, e, j, v, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, j, v, b]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [in1, in2, in3, in4, concl, freeVarsNNF, termVars, t1026, t1024, b, e1, e2, e, j, v, termVars_binTerm]
            · exact extCtx_freeVars_nil q ht 12
  let p2 : BCert (.neq (.add b (.var 11)) (.add e1 e2) :: in2 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (bPackOr2 rfl rfl ctx2 (bIntroNotLe ctx2i 12 e1 e h12_2i (by decide) (by decide) p3))
  have h11_1i : ∀ q ∈ in2 :: _ :: _ :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in2, in3, in4, concl, freeVarsNNF, termVars, t1026, t1024, e1, e2, e, j, v, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, j, v, b]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [in1, in2, in3, in4, concl, freeVarsNNF, termVars, t1026, t1024, b, e1, e2, e, j, v, termVars_binTerm]
        · exact extCtx_freeVars_nil q ht 11
  let p1 : BCert (.neq (.add j (.var 10)) (.add v b) :: in1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (bPackOr2 rfl rfl ctx1 (bIntroNotLe ctx1i 11 b (.add e1 e2) h11_1i (by decide) (by decide) p2))
  have h10_0 : ∀ q ∈ in1 :: extCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, in2, in3, in4, concl, freeVarsNNF, termVars, t1026, t1024, b, e1, e2, e, j, v, termVars_binTerm]
    · exact extCtx_freeVars_nil q ht 10
  bWrapAllVars [0, 1, 2, 3, 4, 5] _ (by decide) rfl
    (bPackOr2 rfl rfl extSideCtx (bIntroNotLe ctx0 10 j (.add v b) h10_0 (by decide) (by decide) p1))

/-- **C5 (`committedArcCollarAreaForm`, exact arithmetic core of `E11D4CommittedArcGeometry.collarArea`):**
    `∀ D Pc Pk Pg, D ≤ Pc → (32768 * Pc) * Pk ≤ Pg → ((1088 * D) * 16) * Pk ≤ Pg`. -/
def committedArcCollarAreaForm : NNFForm :=
  let d := Term.var 0; let pc := Term.var 1; let pk := Term.var 2; let pg := Term.var 3
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 11 d pc)
         (.or (notLeFormW 12 (.mul (.mul (binTerm 32768) pc) pk) pg)
              (leFormW 15 (.mul (.mul (.mul (binTerm 1088) d) (binTerm 16)) pk) pg)))

def bCertC5InRing : BCert (committedArcCollarAreaForm :: extCtx) :=
  let d := Term.var 0; let pc := Term.var 1; let pk := Term.var 2; let pg := Term.var 3
  let t1088 := binTerm 1088; let t16 := binTerm 16; let t17408 := binTerm 17408
  let t15360 := binTerm 15360; let t32768 := binTerm 32768
  let concl := leFormW 15 (.mul (.mul (.mul t1088 d) t16) pk) pg
  let in1 := NNFForm.or (notLeFormW 12 (.mul (.mul t32768 pc) pk) pg) concl
  let ctx0 := extSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add d (.var 11)) pc) rfl
  let ctx1c := ctx1.cons concl rfl
  let ctx2 := ctx1c.cons (.neq (.add (.mul (.mul t32768 pc) pk) (.var 12)) pg) rfl
  let hD := bEqHyp ctx2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hP := bEqHyp ctx2 List.mem_cons_self
  have ht1088 : maxVarTerm t1088 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht17408 : maxVarTerm t17408 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht15360 : maxVarTerm t15360 < 20 := by rw [maxVarTerm_binTerm]; omega
  -- `((1088 * d) * 16) = 17408 * d`
  let h17408 : BCert (.eq (.mul (.mul t1088 d) t16) (.mul t17408 d) :: _) :=
    bTrans ctx2 (bMulAssoc ctx2 t1088 d t16 ht1088 (by decide))
      (bTrans ctx2 (bMulCongR ctx2 t1088 (bMulComm ctx2 d t16 (by decide)))
        (bTrans ctx2 (bSymm ctx2 (bMulAssoc ctx2 t1088 t16 d ht1088 (by rw [maxVarTerm_binTerm]; omega)))
          (bMulCongL ctx2 d (bTrans ctx2 (bMulComm ctx2 t1088 t16 ht1088) (bLiftExt rfl ctx2 bEq_16_1088)))))
  -- `17408 * d + (17408 * v11 + 15360 * pc) = 32768 * pc`
  let wMid := Term.add (.mul t17408 (.var 11)) (.mul t15360 pc)
  let hStep : BCert (.eq (.add (.mul (.mul t1088 d) t16) wMid) (.mul t32768 pc) :: _) :=
    bTrans ctx2 (bAddCongL ctx2 wMid h17408)
      (bTrans ctx2 (bSymm ctx2 (bAddAssoc ctx2 (.mul t17408 d) (.mul t17408 (.var 11)) (.mul t15360 pc)
          (by simp [maxVarTerm, t17408, maxVarTerm_binTerm, d]) (by simp [maxVarTerm, t17408, maxVarTerm_binTerm])))
        (bTrans ctx2 (bAddCongL ctx2 (.mul t15360 pc)
            (bTrans ctx2 (bSymm ctx2 (bMulLDist ctx2 t17408 d (.var 11) ht17408 (by decide)))
              (bMulCongR ctx2 t17408 hD)))
          (bTrans ctx2 (bSymm ctx2 (bMulRDist ctx2 t17408 t15360 pc ht17408 ht15360 (by decide)))
            (bMulCongL ctx2 pc (bLiftExt rfl ctx2 bEq_17408_15360)))))
  let hFull : BCert (.eq (.add (.mul (.mul (.mul t1088 d) t16) pk) (.add (.mul wMid pk) (.var 12))) pg :: _) :=
    bLeTransEq ctx2 (by simp [maxVarTerm, t1088, t16, maxVarTerm_binTerm, d, pk])
      (by simp [maxVarTerm, wMid, t17408, t15360, maxVarTerm_binTerm, pc, pk])
      (bTrans ctx2 (bSymm ctx2 (bMulRDist ctx2 (.mul (.mul t1088 d) t16) wMid pk
          (by simp [maxVarTerm, t1088, t16, maxVarTerm_binTerm, d])
          (by simp [maxVarTerm, wMid, t17408, t15360, maxVarTerm_binTerm, pc]) (by decide)))
        (bMulCongL ctx2 pk hStep)) hP
  let p2 : BCert (.neq (.add (.mul (.mul t32768 pc) pk) (.var 12)) pg :: concl :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (bIntroLe15 ctx2 (.add (.mul wMid pk) (.var 12))
        (by simp [maxVarTerm, t1088, t16, maxVarTerm_binTerm, d, pk]) (by decide) hFull)
  have h12_1c : ∀ q ∈ concl :: _ :: _ :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [concl, freeVarsNNF, termVars, t1088, t16, d, pk, pg, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, d, pc]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [in1, concl, freeVarsNNF, termVars, t32768, t1088, t16, d, pc, pk, pg, termVars_binTerm]
        · exact extCtx_freeVars_nil q ht 12
  let p1 : BCert (.neq (.add d (.var 11)) pc :: in1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (bPackOr2 rfl rfl ctx1 (bIntroNotLe ctx1c 12 (.mul (.mul t32768 pc) pk) pg h12_1c
        (by simp [maxVarTerm, t32768, maxVarTerm_binTerm, pc, pk]) (by decide) p2))
  have h11_0 : ∀ q ∈ in1 :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, concl, freeVarsNNF, termVars, t32768, t1088, t16, d, pc, pk, pg, termVars_binTerm]
    · exact extCtx_freeVars_nil q ht 11
  bWrapAllVars [0, 1, 2, 3] _ (by decide) rfl
    (bPackOr2 rfl rfl extSideCtx (bIntroNotLe ctx0 11 d pc h11_0 (by decide) (by decide) p1))

/-- **C6 (`committedArcAndRadialTubeLipschitzForm`, exact arithmetic core of `CommittedArcGeometry.slot` & `CommittedRadialTube.slot`):**
    `∀ r pi s e U dr, r ≤ 2 * U → pi ≤ 4 * U → s ≤ e → dr ≤ e → (r * (2 * (pi * s)) ≤ 16 * ((U * U) * e)) ∧ (dr * U + 2 * (pi * s) ≤ 16 * (U * e))`. -/
def committedArcAndRadialTubeLipschitzForm : NNFForm :=
  let r := Term.var 0; let pi := Term.var 1; let s := Term.var 2
  let e := Term.var 3; let u := Term.var 4; let dr := Term.var 5
  wrapAllVars [0, 1, 2, 3, 4, 5]
    (.or (notLeFormW 10 r (.mul (binTerm 2) u))
         (.or (notLeFormW 11 pi (.mul (binTerm 4) u))
              (.or (notLeFormW 12 s e)
                   (.or (notLeFormW 13 dr e)
                        (.and (leFormW 15 (.mul r (.mul (binTerm 2) (.mul pi s)))
                                          (.mul (binTerm 16) (.mul (.mul u u) e)))
                              (leFormW 15 (.add (.mul dr u) (.mul (binTerm 2) (.mul pi s)))
                                          (.mul (binTerm 16) (.mul u e))))))))

def bCertC6InRing : BCert (committedArcAndRadialTubeLipschitzForm :: extCtx) :=
  let r := Term.var 0; let pi := Term.var 1; let s := Term.var 2
  let e := Term.var 3; let u := Term.var 4; let dr := Term.var 5
  let t2 := binTerm 2; let t4 := binTerm 4; let t7 := binTerm 7; let t8 := binTerm 8; let t9 := binTerm 9; let t16 := binTerm 16
  let concl := NNFForm.and (leFormW 15 (.mul r (.mul t2 (.mul pi s))) (.mul t16 (.mul (.mul u u) e)))
                           (leFormW 15 (.add (.mul dr u) (.mul t2 (.mul pi s))) (.mul t16 (.mul u e)))
  let in3 := NNFForm.or (notLeFormW 13 dr e) concl
  let in2 := NNFForm.or (notLeFormW 12 s e) in3
  let in1 := NNFForm.or (notLeFormW 11 pi (.mul t4 u)) in2
  let ctx0 := extSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add r (.var 10)) (.mul t2 u)) rfl
  let ctx1i := ctx1.cons in2 rfl
  let ctx2 := ctx1i.cons (.neq (.add pi (.var 11)) (.mul t4 u)) rfl
  let ctx2i := ctx2.cons in3 rfl
  let ctx3 := ctx2i.cons (.neq (.add s (.var 12)) e) rfl
  let ctx3c := ctx3.cons concl rfl
  let ctx4 := ctx3c.cons (.neq (.add dr (.var 13)) e) rfl
  let hR := bEqHyp ctx4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  let hPi := bEqHyp ctx4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hS := bEqHyp ctx4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hDr := bEqHyp ctx4 List.mem_cons_self
  have ht2 : maxVarTerm t2 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht4 : maxVarTerm t4 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht7 : maxVarTerm t7 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht8 : maxVarTerm t8 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht9 : maxVarTerm t9 < 20 := by rw [maxVarTerm_binTerm]; omega
  -- Shared: `pi * s + wPiS = (4 * u) * e`, hence `2 * (pi * s) + 2 * wPiS = 8 * (u * e)`
  let wPiS := Term.add (.mul (.var 11) s) (.mul (.mul t4 u) (.var 12))
  let hPiS : BCert (.eq (.add (.mul pi s) wPiS) (.mul (.mul t4 u) e) :: _) :=
    bMulLeEq ctx4 (by decide) (by simp [maxVarTerm, t4, maxVarTerm_binTerm, u]) (by decide)
      (by decide) (by decide) hPi hS
  let h2PiS : BCert (.eq (.add (.mul t2 (.mul pi s)) (.mul t2 wPiS)) (.mul t8 (.mul u e)) :: _) :=
    bTrans ctx4 (bSymm ctx4 (bMulLDist ctx4 t2 (.mul pi s) wPiS ht2 (by decide)))
      (bTrans ctx4 (bMulCongR ctx4 t2 hPiS)
        (bTrans ctx4 (bMulCongR ctx4 t2 (bMulAssoc ctx4 t4 u e ht4 (by decide)))
          (bTrans ctx4 (bSymm ctx4 (bMulAssoc ctx4 t2 t4 (.mul u e) ht2 ht4))
            (bMulCongL ctx4 (.mul u e) (bBinMul ctx4 2 4)))))
  -- Conjunct 1: `r * (2 * (pi * s)) ≤ (2 * u) * (8 * (u * e)) = 16 * ((u * u) * e)`
  let wC1 := Term.add (.mul (.var 10) (.mul t2 (.mul pi s))) (.mul (.mul t2 u) (.mul t2 wPiS))
  let hC1 : BCert (.eq (.add (.mul r (.mul t2 (.mul pi s))) wC1) (.mul t16 (.mul (.mul u u) e)) :: _) :=
    bTrans ctx4 (bMulLeEq ctx4 (by decide) (by simp [maxVarTerm, t2, maxVarTerm_binTerm, u])
        (by simp [maxVarTerm, t2, maxVarTerm_binTerm, pi, s]) (by decide)
        (by simp [maxVarTerm, t2, wPiS, t4, maxVarTerm_binTerm, s, u]) hR h2PiS)
      (bTrans ctx4 (bMulAssoc ctx4 t2 u (.mul t8 (.mul u e)) ht2 (by decide))
        (bTrans ctx4 (bMulCongR ctx4 t2 (bMulLeftComm ctx4 u t8 (.mul u e) (by decide) ht8))
          (bTrans ctx4 (bSymm ctx4 (bMulAssoc ctx4 t2 t8 (.mul u (.mul u e)) ht2 ht8))
            (bMulCong ctx4 (bBinMul ctx4 2 8) (bSymm ctx4 (bMulAssoc ctx4 u u e (by decide) (by decide)))))))
  let pC1 := bIntroLe15 ctx4 wC1
    (by simp [maxVarTerm, t2, maxVarTerm_binTerm, r, pi, s])
    (by simp [maxVarTerm, t16, maxVarTerm_binTerm, u, e]) hC1
  -- Conjunct 2: `dr * u + 2 * (pi * s) ≤ u * e + 8 * (u * e) = 9 * (u * e) ≤ 16 * (u * e)`
  let hDrU : BCert (.eq (.add (.mul dr u) (.mul (.var 13) u)) (.mul u e) :: _) :=
    bTrans ctx4 (bSymm ctx4 (bMulRDist ctx4 dr (.var 13) u (by decide) (by decide) (by decide)))
      (bTrans ctx4 (bMulCongL ctx4 u hDr) (bMulComm ctx4 e u (by decide)))
  let wC2a := Term.add (.mul (.var 13) u) (.mul t2 wPiS)
  let h9 : BCert (.eq (.add (.add (.mul dr u) (.mul t2 (.mul pi s))) wC2a) (.mul t9 (.mul u e)) :: _) :=
    bTrans ctx4 (bAddFourMid ctx4 (.mul dr u) (.mul t2 (.mul pi s)) (.mul (.var 13) u) (.mul t2 wPiS)
        (by decide) (by simp [maxVarTerm, t2, maxVarTerm_binTerm, pi, s]) (by decide))
      (bTrans ctx4 (bAddCong ctx4 hDrU h2PiS)
        (bTrans ctx4 (bAddCongL ctx4 (.mul t8 (.mul u e)) (bSymm ctx4 (bMulOneL ctx4 (.mul u e))))
          (bTrans ctx4 (bSymm ctx4 (bMulRDist ctx4 (.succ .zero) t8 (.mul u e) (by decide) ht8 (by decide)))
            (bMulCongL ctx4 (.mul u e) (bBinAdd ctx4 1 8)))))
  let hC2 : BCert (.eq (.add (.add (.mul dr u) (.mul t2 (.mul pi s))) (.add wC2a (.mul t7 (.mul u e))))
                       (.mul t16 (.mul u e)) :: _) :=
    bLeTransEq ctx4 (by simp [maxVarTerm, t2, maxVarTerm_binTerm, dr, u, pi, s])
      (by simp [maxVarTerm, wC2a, wPiS, t2, t4, maxVarTerm_binTerm, s, u]) h9
      (bTrans ctx4 (bSymm ctx4 (bMulRDist ctx4 t9 t7 (.mul u e) ht9 ht7 (by decide)))
        (bMulCongL ctx4 (.mul u e) (bBinAdd ctx4 9 7)))
  let pC2 := bIntroLe15 ctx4 (.add wC2a (.mul t7 (.mul u e)))
    (by simp [maxVarTerm, t2, maxVarTerm_binTerm, dr, u, pi, s])
    (by simp [maxVarTerm, t16, maxVarTerm_binTerm, u, e]) hC2
  let p4 : BCert (.neq (.add dr (.var 13)) e :: concl :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx4.hns (bAndIntro rfl rfl ctx4 pC1 pC2)
  have h13_3c : ∀ q ∈ concl :: _ :: _ :: _ :: _ :: _ :: _ :: extCtx, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [concl, freeVarsNNF, termVars, t2, t16, r, pi, s, e, u, dr, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, s, e]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in3, concl, freeVarsNNF, termVars, t2, t16, r, pi, s, e, u, dr, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, t4, pi, u, termVars_binTerm]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [in2, in3, concl, freeVarsNNF, termVars, t2, t16, r, pi, s, e, u, dr, termVars_binTerm]
            · rcases List.mem_cons.mp h5 with rfl | h6
              · simp [freeVarsNNF, termVars, t2, r, u, termVars_binTerm]
              · rcases List.mem_cons.mp h6 with rfl | ht
                · simp [in1, in2, in3, concl, freeVarsNNF, termVars, t2, t4, t16, r, pi, s, e, u, dr, termVars_binTerm]
                · exact extCtx_freeVars_nil q ht 13
  let p3 : BCert (.neq (.add s (.var 12)) e :: in3 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx3.hns (bPackOr2 rfl rfl ctx3 (bIntroNotLe ctx3c 13 dr e h13_3c (by decide) (by decide) p4))
  have h12_2i : ∀ q ∈ in3 :: _ :: _ :: _ :: _ :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in3, concl, freeVarsNNF, termVars, t2, t16, r, pi, s, e, u, dr, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, t4, pi, u, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in2, in3, concl, freeVarsNNF, termVars, t2, t16, r, pi, s, e, u, dr, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, t2, r, u, termVars_binTerm]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [in1, in2, in3, concl, freeVarsNNF, termVars, t2, t4, t16, r, pi, s, e, u, dr, termVars_binTerm]
            · exact extCtx_freeVars_nil q ht 12
  let p2 : BCert (.neq (.add pi (.var 11)) (.mul t4 u) :: in2 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (bPackOr2 rfl rfl ctx2 (bIntroNotLe ctx2i 12 s e h12_2i (by decide) (by decide) p3))
  have h11_1i : ∀ q ∈ in2 :: _ :: _ :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in2, in3, concl, freeVarsNNF, termVars, t2, t16, r, pi, s, e, u, dr, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, t2, r, u, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [in1, in2, in3, concl, freeVarsNNF, termVars, t2, t4, t16, r, pi, s, e, u, dr, termVars_binTerm]
        · exact extCtx_freeVars_nil q ht 11
  let p1 : BCert (.neq (.add r (.var 10)) (.mul t2 u) :: in1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (bPackOr2 rfl rfl ctx1 (bIntroNotLe ctx1i 11 pi (.mul t4 u) h11_1i (by decide)
        (by simp [maxVarTerm, t4, maxVarTerm_binTerm, u]) p2))
  have h10_0 : ∀ q ∈ in1 :: extCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, in2, in3, concl, freeVarsNNF, termVars, t2, t4, t16, r, pi, s, e, u, dr, termVars_binTerm]
    · exact extCtx_freeVars_nil q ht 10
  bWrapAllVars [0, 1, 2, 3, 4, 5] _ (by decide) rfl
    (bPackOr2 rfl rfl extSideCtx (bIntroNotLe ctx0 10 r (.mul t2 u) h10_0 (by decide)
      (by simp [maxVarTerm, t2, maxVarTerm_binTerm, u]) p1))

/-- **C7 (`committedAngularChargeMarkovRetainForm`, exact arithmetic core of `E11D4CommittedAngularCharge.retain`):**
    `∀ η A e V I cut S f, (0 < η → 512 * η = A → 1024 * e < V → I ≤ 2 * (e * A) → I < η * V) ∧ (cut + η = A → A ≤ S + f → f < η → cut < S)`. -/
def committedAngularChargeMarkovRetainForm : NNFForm :=
  let eta := Term.var 0; let a := Term.var 1; let e := Term.var 2; let v := Term.var 3
  let ii := Term.var 4; let cut := Term.var 5; let s := Term.var 6; let f := Term.var 7
  wrapAllVars [0, 1, 2, 3, 4, 5, 6, 7]
    (.and (.or (notLtFormW 11 .zero eta)
               (.or (.neq (.mul (binTerm 512) eta) a)
                    (.or (notLtFormW 12 (.mul (binTerm 1024) e) v)
                         (.or (notLeFormW 13 ii (.mul (binTerm 2) (.mul e a)))
                              (ltFormW 15 ii (.mul eta v))))))
          (.or (.neq (.add cut eta) a)
               (.or (notLeFormW 11 a (.add s f))
                    (.or (notLtFormW 12 f eta)
                         (ltFormW 15 cut s)))))

def bCertC7InRing : BCert (committedAngularChargeMarkovRetainForm :: extCtx) :=
  let eta := Term.var 0; let a := Term.var 1; let e := Term.var 2; let v := Term.var 3
  let ii := Term.var 4; let cut := Term.var 5; let s := Term.var 6; let f := Term.var 7
  let t2 := binTerm 2; let t512 := binTerm 512; let t1024 := binTerm 1024
  have ht2 : maxVarTerm t2 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht512 : maxVarTerm t512 < 20 := by rw [maxVarTerm_binTerm]; omega
  -- Part A: Markov step (`0 < η → 512*η = A → 1024*e < V → I ≤ 2*(e*A) → I < η*V`)
  let conclA := ltFormW 15 ii (.mul eta v)
  let inA3 := NNFForm.or (notLeFormW 13 ii (.mul t2 (.mul e a))) conclA
  let inA2 := NNFForm.or (notLtFormW 12 (.mul t1024 e) v) inA3
  let inA1 := NNFForm.or (.neq (.mul t512 eta) a) inA2
  let ctxA0 := extSideCtx.cons inA1 rfl
  let ctxA1 := ctxA0.cons (.neq (.add .zero (.succ (.var 11))) eta) rfl
  let ctxA1i := ctxA1.cons inA2 rfl
  let ctxA2 := ctxA1i.cons (.neq (.mul t512 eta) a) rfl
  let ctxA2i := ctxA2.cons inA3 rfl
  let ctxA3 := ctxA2i.cons (.neq (.add (.mul t1024 e) (.succ (.var 12))) v) rfl
  let ctxA3c := ctxA3.cons conclA rfl
  let ctxA4 := ctxA3c.cons (.neq (.add ii (.var 13)) (.mul t2 (.mul e a))) rfl
  let hEta := bEqHyp ctxA4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  let hA := bEqHyp ctxA4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hV := bEqHyp ctxA4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hI := bEqHyp ctxA4 List.mem_cons_self
  -- `2*(e*A) = η*(1024*e)`
  let h2eA : BCert (.eq (.mul t2 (.mul e a)) (.mul eta (.mul t1024 e)) :: _) :=
    bTrans ctxA4 (bMulCongR ctxA4 t2 (bMulCongR ctxA4 e (bSymm ctxA4 hA)))
      (bTrans ctxA4 (bMulCongR ctxA4 t2 (bMulLeftComm ctxA4 e t512 eta (by decide) ht512))
        (bTrans ctxA4 (bSymm ctxA4 (bMulAssoc ctxA4 t2 t512 (.mul e eta) ht2 ht512))
          (bTrans ctxA4 (bMulCongL ctxA4 (.mul e eta) (bBinMul ctxA4 2 512))
            (bTrans ctxA4 (bSymm ctxA4 (bMulAssoc ctxA4 t1024 e eta (by rw [maxVarTerm_binTerm]; omega) (by decide)))
              (bMulComm ctxA4 (.mul t1024 e) eta (by simp [maxVarTerm, t1024, maxVarTerm_binTerm, e]))))))
  -- `η = S(v11)` → `η * S(v12) = S(v11 * S(v12) + v12)`
  let hEtaS : BCert (.eq eta (.succ (.var 11)) :: _) :=
    bSymm ctxA4 (bTrans ctxA4 (bSymm ctxA4 (bAddZeroL ctxA4 (.succ (.var 11)))) hEta)
  let wEtaGap := Term.add (.mul (.var 11) (.succ (.var 12))) (.var 12)
  let hEtaMulS : BCert (.eq (.succ wEtaGap) (.mul eta (.succ (.var 12))) :: _) :=
    bSymm ctxA4 (bTrans ctxA4 (bMulCongL ctxA4 (.succ (.var 12)) hEtaS)
      (bTrans ctxA4 (bMulSuccL ctxA4 (.var 11) (.succ (.var 12)) (by decide))
        (bAddSuccR ctxA4 (.mul (.var 11) (.succ (.var 12))) (.var 12))))
  let hIlt : BCert (.eq (.add ii (.succ (.add (.var 13) wEtaGap))) (.mul eta v) :: _) :=
    bTrans ctxA4 (bAddCongR ctxA4 ii (bSymm ctxA4 (bAddSuccR ctxA4 (.var 13) wEtaGap)))
      (bTrans ctxA4 (bSymm ctxA4 (bAddAssoc ctxA4 ii (.var 13) (.succ wEtaGap) (by decide) (by decide)))
        (bTrans ctxA4 (bAddCong ctxA4 (bTrans ctxA4 hI h2eA) hEtaMulS)
          (bTrans ctxA4 (bSymm ctxA4 (bMulLDist ctxA4 eta (.mul t1024 e) (.succ (.var 12))
              (by decide) (by simp [maxVarTerm, t1024, maxVarTerm_binTerm, e])))
            (bMulCongR ctxA4 eta hV))))
  let pA4 : BCert (.neq (.add ii (.var 13)) (.mul t2 (.mul e a)) :: conclA :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxA4.hns (bIntroLt15 ctxA4 (.add (.var 13) wEtaGap) (by decide) (by decide) hIlt)
  have h13_A3c : ∀ q ∈ conclA :: _ :: _ :: _ :: _ :: _ :: _ :: extCtx, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [conclA, freeVarsNNF, termVars, ii, eta, v]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, t1024, e, v, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [inA3, conclA, freeVarsNNF, termVars, t2, ii, e, a, eta, v, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, t512, eta, a, termVars_binTerm]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [inA2, inA3, conclA, freeVarsNNF, termVars, t1024, t2, ii, e, a, eta, v, termVars_binTerm]
            · rcases List.mem_cons.mp h5 with rfl | h6
              · simp [freeVarsNNF, termVars, eta]
              · rcases List.mem_cons.mp h6 with rfl | ht
                · simp [inA1, inA2, inA3, conclA, freeVarsNNF, termVars, t512, t1024, t2, ii, e, a, eta, v, termVars_binTerm]
                · exact extCtx_freeVars_nil q ht 13
  let pA3 : BCert (.neq (.add (.mul t1024 e) (.succ (.var 12))) v :: inA3 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxA3.hns (bPackOr2 rfl rfl ctxA3 (bIntroNotLe ctxA3c 13 ii (.mul t2 (.mul e a)) h13_A3c
        (by decide) (by simp [maxVarTerm, t2, maxVarTerm_binTerm, e, a]) pA4))
  have h12_A2i : ∀ q ∈ inA3 :: _ :: _ :: _ :: _ :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [inA3, conclA, freeVarsNNF, termVars, t2, ii, e, a, eta, v, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, t512, eta, a, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [inA2, inA3, conclA, freeVarsNNF, termVars, t1024, t2, ii, e, a, eta, v, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, eta]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [inA1, inA2, inA3, conclA, freeVarsNNF, termVars, t512, t1024, t2, ii, e, a, eta, v, termVars_binTerm]
            · exact extCtx_freeVars_nil q ht 12
  let pA2 : BCert (.neq (.mul t512 eta) a :: inA2 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxA2.hns (bPackOr2 rfl rfl ctxA2 (bIntroNotLt ctxA2i 12 (.mul t1024 e) v h12_A2i
        (by simp [maxVarTerm, t1024, maxVarTerm_binTerm, e]) (by decide) pA3))
  let pA1 : BCert (.neq (.add .zero (.succ (.var 11))) eta :: inA1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxA1.hns (bPackOr2 rfl rfl ctxA1 pA2)
  have h11_A0 : ∀ q ∈ inA1 :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [inA1, inA2, inA3, conclA, freeVarsNNF, termVars, t512, t1024, t2, ii, e, a, eta, v, termVars_binTerm]
    · exact extCtx_freeVars_nil q ht 11
  let pPartA := bPackOr2 rfl rfl extSideCtx (bIntroNotLt ctxA0 11 .zero eta h11_A0 (by decide) (by decide) pA1)
  -- Part B: Complement retention (`cut + η = A → A ≤ S + f → f < η → cut < S`)
  let conclB := ltFormW 15 cut s
  let inB2 := NNFForm.or (notLtFormW 12 f eta) conclB
  let inB1 := NNFForm.or (notLeFormW 11 a (.add s f)) inB2
  let ctxB0 := extSideCtx.cons inB1 rfl
  let ctxB1 := ctxB0.cons (.neq (.add cut eta) a) rfl
  let ctxB1i := ctxB1.cons inB2 rfl
  let ctxB2 := ctxB1i.cons (.neq (.add a (.var 11)) (.add s f)) rfl
  let ctxB2c := ctxB2.cons conclB rfl
  let ctxB3 := ctxB2c.cons (.neq (.add f (.succ (.var 12))) eta) rfl
  let hCut := bEqHyp ctxB3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hAsf := bEqHyp ctxB3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hFlt := bEqHyp ctxB3 List.mem_cons_self
  -- `η + (cut + S(v11 + v12)) = (cut + η) + (v11 + S(v12)) = (A + v11) + S(v12) = (S + f) + S(v12) = S + η = η + S`
  let hCancelB : BCert (.eq (.add eta (.add cut (.succ (.add (.var 11) (.var 12))))) (.add eta s) :: _) :=
    bTrans ctxB3 (bAddLeftComm ctxB3 eta cut (.succ (.add (.var 11) (.var 12))) (by decide) (by decide))
      (bTrans ctxB3 (bSymm ctxB3 (bAddAssoc ctxB3 cut eta (.succ (.add (.var 11) (.var 12))) (by decide) (by decide)))
        (bTrans ctxB3 (bAddCong ctxB3 hCut (bSymm ctxB3 (bAddSuccR ctxB3 (.var 11) (.var 12))))
          (bTrans ctxB3 (bSymm ctxB3 (bAddAssoc ctxB3 a (.var 11) (.succ (.var 12)) (by decide) (by decide)))
            (bTrans ctxB3 (bAddCongL ctxB3 (.succ (.var 12)) hAsf)
              (bTrans ctxB3 (bAddAssoc ctxB3 s f (.succ (.var 12)) (by decide) (by decide))
                (bTrans ctxB3 (bAddCongR ctxB3 s hFlt) (bAddComm ctxB3 s eta (by decide))))))))
  let hCutLt := bAddCancelL ctxB3 (by decide) (by decide) hCancelB
  let pB3 : BCert (.neq (.add f (.succ (.var 12))) eta :: conclB :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB3.hns (bIntroLt15 ctxB3 (.add (.var 11) (.var 12)) (by decide) (by decide) hCutLt)
  have h12_B2c : ∀ q ∈ conclB :: _ :: _ :: _ :: _ :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [conclB, freeVarsNNF, termVars, cut, s]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, a, s, f]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [inB2, conclB, freeVarsNNF, termVars, f, eta, cut, s]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, cut, eta, a]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [inB1, inB2, conclB, freeVarsNNF, termVars, a, s, f, eta, cut]
            · exact extCtx_freeVars_nil q ht 12
  let pB2 : BCert (.neq (.add a (.var 11)) (.add s f) :: inB2 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB2.hns (bPackOr2 rfl rfl ctxB2 (bIntroNotLt ctxB2c 12 f eta h12_B2c (by decide) (by decide) pB3))
  have h11_B1i : ∀ q ∈ inB2 :: _ :: _ :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [inB2, conclB, freeVarsNNF, termVars, f, eta, cut, s]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, cut, eta, a]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [inB1, inB2, conclB, freeVarsNNF, termVars, a, s, f, eta, cut]
        · exact extCtx_freeVars_nil q ht 11
  let pB1 : BCert (.neq (.add cut eta) a :: inB1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB1.hns (bPackOr2 rfl rfl ctxB1 (bIntroNotLe ctxB1i 11 a (.add s f) h11_B1i (by decide) (by decide) pB2))
  let pPartB := bPackOr2 rfl rfl extSideCtx pB1
  bWrapAllVars [0, 1, 2, 3, 4, 5, 6, 7] _ (by decide) rfl (bAndIntro rfl rfl extSideCtx pPartA pPartB)

/-! ## Part 4: Block C — Compact/Linear Transition Mass, Window Barycentre, Transfer Margin & Two-Centre Transport (`C8`–`C12`) -/

/-- **C8 (`compactTransitionMassPigeonholeForm`, exact arithmetic core of `E11D4CompactTransitionMass.local_`):**
    `∀ v0..v5, (0 < v1 → S(v0) * v1 = v2 → v3 ≤ v0 * v1 → v3 < v2) ∧ (v1 ≤ v2 + v3 → v0 * v2 ≤ v4 → v0 * v3 ≤ v5 → v0 * v1 ≤ v4 + v5)`. -/
def compactTransitionMassPigeonholeForm : NNFForm :=
  let v0 := Term.var 0; let v1 := Term.var 1; let v2 := Term.var 2
  let v3 := Term.var 3; let v4 := Term.var 4; let v5 := Term.var 5
  wrapAllVars [0, 1, 2, 3, 4, 5]
    (.and (.or (notLtFormW 11 .zero v1)
               (.or (.neq (.mul (.succ v0) v1) v2)
                    (.or (notLeFormW 12 v3 (.mul v0 v1))
                         (ltFormW 15 v3 v2))))
          (.or (notLeFormW 11 v1 (.add v2 v3))
               (.or (notLeFormW 12 (.mul v0 v2) v4)
                    (.or (notLeFormW 13 (.mul v0 v3) v5)
                         (leFormW 15 (.mul v0 v1) (.add v4 v5))))))

def bCertC8InRing : BCert (compactTransitionMassPigeonholeForm :: extCtx) :=
  let v0 := Term.var 0; let v1 := Term.var 1; let v2 := Term.var 2
  let v3 := Term.var 3; let v4 := Term.var 4; let v5 := Term.var 5
  -- Part A: `0 < t → S(N) * t = a → M ≤ N * t → M < a`
  let conclA := ltFormW 15 v3 v2
  let inA2 := NNFForm.or (notLeFormW 12 v3 (.mul v0 v1)) conclA
  let inA1 := NNFForm.or (.neq (.mul (.succ v0) v1) v2) inA2
  let ctxA0 := extSideCtx.cons inA1 rfl
  let ctxA1 := ctxA0.cons (.neq (.add .zero (.succ (.var 11))) v1) rfl
  let ctxA1i := ctxA1.cons inA2 rfl
  let ctxA2 := ctxA1i.cons (.neq (.mul (.succ v0) v1) v2) rfl
  let ctxA2c := ctxA2.cons conclA rfl
  let ctxA3 := ctxA2c.cons (.neq (.add v3 (.var 12)) (.mul v0 v1)) rfl
  let hPos := bEqHyp ctxA3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hEqA := bEqHyp ctxA3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hLeM := bEqHyp ctxA3 List.mem_cons_self
  let hTS : BCert (.eq (.succ (.var 11)) v1 :: _) :=
    bTrans ctxA3 (bSymm ctxA3 (bAddZeroL ctxA3 (.succ (.var 11)))) hPos
  let hLtA : BCert (.eq (.add v3 (.succ (.add (.var 12) (.var 11)))) v2 :: _) :=
    bTrans ctxA3 (bAddCongR ctxA3 v3 (bSymm ctxA3 (bAddSuccR ctxA3 (.var 12) (.var 11))))
      (bTrans ctxA3 (bSymm ctxA3 (bAddAssoc ctxA3 v3 (.var 12) (.succ (.var 11)) (by decide) (by decide)))
        (bTrans ctxA3 (bAddCong ctxA3 hLeM hTS)
          (bTrans ctxA3 (bSymm ctxA3 (bMulSuccL ctxA3 v0 v1 (by decide))) hEqA)))
  let pA3 : BCert (.neq (.add v3 (.var 12)) (.mul v0 v1) :: conclA :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxA3.hns (bIntroLt15 ctxA3 (.add (.var 12) (.var 11)) (by decide) (by decide) hLtA)
  have h12_A2c : ∀ q ∈ conclA :: _ :: _ :: _ :: _ :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [conclA, freeVarsNNF, termVars, v3, v2]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, v0, v1, v2]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [inA2, conclA, freeVarsNNF, termVars, v0, v1, v2, v3]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, v1]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [inA1, inA2, conclA, freeVarsNNF, termVars, v0, v1, v2, v3]
            · exact extCtx_freeVars_nil q ht 12
  let pA2 : BCert (.neq (.mul (.succ v0) v1) v2 :: inA2 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxA2.hns (bPackOr2 rfl rfl ctxA2 (bIntroNotLe ctxA2c 12 v3 (.mul v0 v1) h12_A2c (by decide) (by decide) pA3))
  let pA1 : BCert (.neq (.add .zero (.succ (.var 11))) v1 :: inA1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxA1.hns (bPackOr2 rfl rfl ctxA1 pA2)
  have h11_A0 : ∀ q ∈ inA1 :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [inA1, inA2, conclA, freeVarsNNF, termVars, v0, v1, v2, v3]
    · exact extCtx_freeVars_nil q ht 11
  let pPartA := bPackOr2 rfl rfl extSideCtx (bIntroNotLt ctxA0 11 .zero v1 h11_A0 (by decide) (by decide) pA1)
  -- Part B: `m ≤ r1 + r2 → s * r1 ≤ b1 → s * r2 ≤ b2 → s * m ≤ b1 + b2`
  let conclB := leFormW 15 (.mul v0 v1) (.add v4 v5)
  let inB2 := NNFForm.or (notLeFormW 13 (.mul v0 v3) v5) conclB
  let inB1 := NNFForm.or (notLeFormW 12 (.mul v0 v2) v4) inB2
  let ctxB0 := extSideCtx.cons inB1 rfl
  let ctxB1 := ctxB0.cons (.neq (.add v1 (.var 11)) (.add v2 v3)) rfl
  let ctxB1i := ctxB1.cons inB2 rfl
  let ctxB2 := ctxB1i.cons (.neq (.add (.mul v0 v2) (.var 12)) v4) rfl
  let ctxB2c := ctxB2.cons conclB rfl
  let ctxB3 := ctxB2c.cons (.neq (.add (.mul v0 v3) (.var 13)) v5) rfl
  let hM := bEqHyp ctxB3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hR1 := bEqHyp ctxB3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hR2 := bEqHyp ctxB3 List.mem_cons_self
  let hSumB : BCert (.eq (.add (.mul v0 v1) (.add (.mul v0 (.var 11)) (.add (.var 12) (.var 13)))) (.add v4 v5) :: _) :=
    bLeTransEq ctxB3 (by decide) (by decide)
      (bTrans ctxB3 (bSymm ctxB3 (bMulLDist ctxB3 v0 v1 (.var 11) (by decide) (by decide)))
        (bTrans ctxB3 (bMulCongR ctxB3 v0 hM) (bMulLDist ctxB3 v0 v2 v3 (by decide) (by decide))))
      (bTrans ctxB3 (bAddFourMid ctxB3 (.mul v0 v2) (.mul v0 v3) (.var 12) (.var 13) (by decide) (by decide) (by decide))
        (bAddCong ctxB3 hR1 hR2))
  let pB3 : BCert (.neq (.add (.mul v0 v3) (.var 13)) v5 :: conclB :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB3.hns (bIntroLe15 ctxB3 (.add (.mul v0 (.var 11)) (.add (.var 12) (.var 13))) (by decide) (by decide) hSumB)
  have h13_B2c : ∀ q ∈ conclB :: _ :: _ :: _ :: _ :: extCtx, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [conclB, freeVarsNNF, termVars, v0, v1, v4, v5]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, v0, v2, v4]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [inB2, conclB, freeVarsNNF, termVars, v0, v1, v3, v4, v5]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, v1, v2, v3]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [inB1, inB2, conclB, freeVarsNNF, termVars, v0, v1, v2, v3, v4, v5]
            · exact extCtx_freeVars_nil q ht 13
  let pB2 : BCert (.neq (.add (.mul v0 v2) (.var 12)) v4 :: inB2 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB2.hns (bPackOr2 rfl rfl ctxB2 (bIntroNotLe ctxB2c 13 (.mul v0 v3) v5 h13_B2c (by decide) (by decide) pB3))
  have h12_B1i : ∀ q ∈ inB2 :: _ :: _ :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [inB2, conclB, freeVarsNNF, termVars, v0, v1, v3, v4, v5]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, v1, v2, v3]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [inB1, inB2, conclB, freeVarsNNF, termVars, v0, v1, v2, v3, v4, v5]
        · exact extCtx_freeVars_nil q ht 12
  let pB1 : BCert (.neq (.add v1 (.var 11)) (.add v2 v3) :: inB1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB1.hns (bPackOr2 rfl rfl ctxB1 (bIntroNotLe ctxB1i 12 (.mul v0 v2) v4 h12_B1i (by decide) (by decide) pB2))
  have h11_B0 : ∀ q ∈ inB1 :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [inB1, inB2, conclB, freeVarsNNF, termVars, v0, v1, v2, v3, v4, v5]
    · exact extCtx_freeVars_nil q ht 11
  let pPartB := bPackOr2 rfl rfl extSideCtx (bIntroNotLe ctxB0 11 v1 (.add v2 v3) h11_B0 (by decide) (by decide) pB1)
  bWrapAllVars [0, 1, 2, 3, 4, 5] _ (by decide) rfl (bAndIntro rfl rfl extSideCtx pPartA pPartB)

/-- **C9 (`linearTransitionChargePigeonholeForm`, exact arithmetic core of `E11D4LinearTransitionCharge.charge`):**
    `∀ K e U T, (0 < U → (40 * K) * e = U → (20 * K) * e < U) ∧ (0 < K → (40 * K) * e = U → e < T → U < 40 * (K * T))`. -/
def linearTransitionChargePigeonholeForm : NNFForm :=
  let k := Term.var 0; let e := Term.var 1; let u := Term.var 2; let t := Term.var 3
  wrapAllVars [0, 1, 2, 3]
    (.and (.or (notLtFormW 11 .zero u)
               (.or (.neq (.mul (.mul (binTerm 40) k) e) u)
                    (ltFormW 15 (.mul (.mul (binTerm 20) k) e) u)))
          (.or (notLtFormW 11 .zero k)
               (.or (.neq (.mul (.mul (binTerm 40) k) e) u)
                    (.or (notLtFormW 12 e t)
                         (ltFormW 15 u (.mul (binTerm 40) (.mul k t)))))))

def bCertC9InRing : BCert (linearTransitionChargePigeonholeForm :: extCtx) :=
  let k := Term.var 0; let e := Term.var 1; let u := Term.var 2; let t := Term.var 3
  let t20 := binTerm 20; let t40 := binTerm 40
  have ht20 : maxVarTerm t20 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht40 : maxVarTerm t40 < 20 := by rw [maxVarTerm_binTerm]; omega
  -- Part A: `0 < U → (40*K)*e = U → (20*K)*e < U`
  let conclA := ltFormW 15 (.mul (.mul t20 k) e) u
  let inA1 := NNFForm.or (.neq (.mul (.mul t40 k) e) u) conclA
  let ctxA0 := extSideCtx.cons inA1 rfl
  let ctxA1 := ctxA0.cons (.neq (.add .zero (.succ (.var 11))) u) rfl
  let ctxA1c := ctxA1.cons conclA rfl
  let ctxA2 := ctxA1c.cons (.neq (.mul (.mul t40 k) e) u) rfl
  let m20 := Term.mul (.mul t20 k) e
  have hm20 : maxVarTerm m20 < 20 := by simp [m20, maxVarTerm, t20, maxVarTerm_binTerm, k, e]
  -- `m20 + m20 = (40 * k) * e = u`
  let hDouble : BCert (.eq (.add m20 m20) u :: _) :=
    bTrans ctxA2 (bSymm ctxA2 (bMulRDist ctxA2 (.mul t20 k) (.mul t20 k) e
        (by simp [maxVarTerm, t20, maxVarTerm_binTerm, k]) (by simp [maxVarTerm, t20, maxVarTerm_binTerm, k]) (by decide)))
      (bTrans ctxA2 (bMulCongL ctxA2 e
          (bTrans ctxA2 (bSymm ctxA2 (bMulRDist ctxA2 t20 t20 k ht20 ht20 (by decide)))
            (bMulCongL ctxA2 k (bBinAdd ctxA2 20 20))))
        (bEqHyp ctxA2 List.mem_cons_self))
  -- Split `m20 = 0` (contradicts `0 < u`) vs `m20 = S(v16)` (gives `m20 + S(v16) = u`!)
  let ctxA2z := ctxA2.cons (.neq m20 .zero) rfl
  let hDoubleZ : BCert (.eq (.add m20 m20) u :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl ctxA2z.hns) hDouble
  let hU0 : BCert (.eq (.succ (.var 11)) .zero :: _) :=
    bTrans ctxA2z (bSymm ctxA2z (bAddZeroL ctxA2z (.succ (.var 11))))
      (bTrans ctxA2z (bEqHyp ctxA2z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (bTrans ctxA2z (bSymm ctxA2z hDoubleZ)
          (bTrans ctxA2z (bAddCong ctxA2z (bEqHyp ctxA2z List.mem_cons_self) (bEqHyp ctxA2z List.mem_cons_self))
            (bAddZeroR ctxA2z .zero))))
  let pA2z := bContraSuccZero ctxA2z hU0
  let ctxA2s := ctxA2.cons (.neq m20 (.succ (.var 16))) rfl
  let hDoubleS : BCert (.eq (.add m20 m20) u :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl ctxA2s.hns) hDouble
  let hMlt := bTrans ctxA2s (bAddCongR ctxA2s m20 (bSymm ctxA2s (bEqHyp ctxA2s List.mem_cons_self))) hDoubleS
  let pA2s : BCert (.neq m20 (.succ (.var 16)) :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self); exact ht)
      ctxA2s.hns (bIntroLt15 ctxA2s (.var 16) (by simp [m20, maxVarTerm, t20, maxVarTerm_binTerm, k, e]) (by decide) hMlt)
  have h16_A2 : ∀ q ∈ _ :: _ :: _ :: _ :: extCtx, 16 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, t40, k, e, u, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [conclA, freeVarsNNF, termVars, t20, k, e, u, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [freeVarsNNF, termVars, u]
        · rcases List.mem_cons.mp h3 with rfl | ht
          · simp [inA1, conclA, freeVarsNNF, termVars, t40, t20, k, e, u, termVars_binTerm]
          · exact extCtx_freeVars_nil q ht 16
  let pA2 : BCert (.neq (.mul (.mul t40 k) e) u :: conclA :: _) :=
    bZeroOrSuccSplit ctxA2 m20 16 hm20 (by decide) (by simp [m20, maxVarTerm, t20, maxVarTerm_binTerm, k, e]) h16_A2 pA2z pA2s
  let pA1 : BCert (.neq (.add .zero (.succ (.var 11))) u :: inA1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxA1.hns (bPackOr2 rfl rfl ctxA1 pA2)
  have h11_A0 : ∀ q ∈ inA1 :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [inA1, conclA, freeVarsNNF, termVars, t40, t20, k, e, u, termVars_binTerm]
    · exact extCtx_freeVars_nil q ht 11
  let pPartA := bPackOr2 rfl rfl extSideCtx (bIntroNotLt ctxA0 11 .zero u h11_A0 (by decide) (by decide) pA1)
  -- Part B: `0 < K → (40*K)*e = U → e < T → U < 40 * (K * T)`
  let conclB := ltFormW 15 u (.mul t40 (.mul k t))
  let inB2 := NNFForm.or (notLtFormW 12 e t) conclB
  let inB1 := NNFForm.or (.neq (.mul (.mul t40 k) e) u) inB2
  let ctxB0 := extSideCtx.cons inB1 rfl
  let ctxB1 := ctxB0.cons (.neq (.add .zero (.succ (.var 11))) k) rfl
  let ctxB1i := ctxB1.cons inB2 rfl
  let ctxB2 := ctxB1i.cons (.neq (.mul (.mul t40 k) e) u) rfl
  let ctxB2c := ctxB2.cons conclB rfl
  let ctxB3 := ctxB2c.cons (.neq (.add e (.succ (.var 12))) t) rfl
  let hKpos := bEqHyp ctxB3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hUeq := bEqHyp ctxB3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hElt := bEqHyp ctxB3 List.mem_cons_self
  let hKS : BCert (.eq k (.succ (.var 11)) :: _) :=
    bSymm ctxB3 (bTrans ctxB3 (bSymm ctxB3 (bAddZeroL ctxB3 (.succ (.var 11)))) hKpos)
  let t39 := binTerm 39
  let w40K := Term.add (.mul t40 (.var 11)) t39
  -- `40 * k = 40 * S(v11) = S(40 * v11 + 39)`
  let h40KS : BCert (.eq (.mul t40 k) (.succ w40K) :: _) :=
    bTrans ctxB3 (bMulCongR ctxB3 t40 hKS)
      (bTrans ctxB3 (bMulSuccR ctxB3 t40 (.var 11))
        (bTrans ctxB3 (bAddCongR ctxB3 (.mul t40 (.var 11)) (bSymm ctxB3 (bBinSucc ctxB3 39)))
          (bAddSuccR ctxB3 (.mul t40 (.var 11)) t39)))
  let wBig := Term.add (.mul w40K (.succ (.var 12))) (.var 12)
  let h40KmulS : BCert (.eq (.succ wBig) (.mul (.mul t40 k) (.succ (.var 12))) :: _) :=
    bSymm ctxB3 (bTrans ctxB3 (bMulCongL ctxB3 (.succ (.var 12)) h40KS)
      (bTrans ctxB3 (bMulSuccL ctxB3 w40K (.succ (.var 12)) (by simp [w40K, maxVarTerm, t40, t39, maxVarTerm_binTerm]))
        (bAddSuccR ctxB3 (.mul w40K (.succ (.var 12))) (.var 12))))
  let hB : BCert (.eq (.add u (.succ wBig)) (.mul t40 (.mul k t)) :: _) :=
    bTrans ctxB3 (bAddCong ctxB3 (bSymm ctxB3 hUeq) h40KmulS)
      (bTrans ctxB3 (bSymm ctxB3 (bMulLDist ctxB3 (.mul t40 k) e (.succ (.var 12))
          (by simp [maxVarTerm, t40, maxVarTerm_binTerm, k]) (by decide)))
        (bTrans ctxB3 (bMulCongR ctxB3 (.mul t40 k) hElt)
          (bMulAssoc ctxB3 t40 k t ht40 (by decide))))
  let pB3 : BCert (.neq (.add e (.succ (.var 12))) t :: conclB :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB3.hns (bIntroLt15 ctxB3 wBig (by decide) (by simp [maxVarTerm, t40, maxVarTerm_binTerm, k, t]) hB)
  have h12_B2c : ∀ q ∈ conclB :: _ :: _ :: _ :: _ :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [conclB, freeVarsNNF, termVars, t40, u, k, t, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, t40, k, e, u, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [inB2, conclB, freeVarsNNF, termVars, t40, e, t, u, k, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, k]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [inB1, inB2, conclB, freeVarsNNF, termVars, t40, e, t, u, k, termVars_binTerm]
            · exact extCtx_freeVars_nil q ht 12
  let pB2 : BCert (.neq (.mul (.mul t40 k) e) u :: inB2 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB2.hns (bPackOr2 rfl rfl ctxB2 (bIntroNotLt ctxB2c 12 e t h12_B2c (by decide) (by decide) pB3))
  let pB1 : BCert (.neq (.add .zero (.succ (.var 11))) k :: inB1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB1.hns (bPackOr2 rfl rfl ctxB1 pB2)
  have h11_B0 : ∀ q ∈ inB1 :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [inB1, inB2, conclB, freeVarsNNF, termVars, t40, e, t, u, k, termVars_binTerm]
    · exact extCtx_freeVars_nil q ht 11
  let pPartB := bPackOr2 rfl rfl extSideCtx (bIntroNotLt ctxB0 11 .zero k h11_B0 (by decide) (by decide) pB1)
  bWrapAllVars [0, 1, 2, 3] _ (by decide) rfl (bAndIntro rfl rfl extSideCtx pPartA pPartB)

/-- **C10 (`windowBarycentreAndSelectedMarginForm`, exact arithmetic core of `WindowBarycentre.lower` & `SelectedWindowNames.horizontal`):**
    `∀ a b c d e, (a ≤ b → c ≤ d → b * d ≤ e → a * c ≤ e) ∧ ((20 * a) * b + c < d → (20 * a) * b < d)`. -/
def windowBarycentreAndSelectedMarginForm : NNFForm :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3; let e := Term.var 4
  wrapAllVars [0, 1, 2, 3, 4]
    (.and (.or (notLeFormW 11 a b)
               (.or (notLeFormW 12 c d)
                    (.or (notLeFormW 13 (.mul b d) e)
                         (leFormW 15 (.mul a c) e))))
          (.or (notLtFormW 11 (.add (.mul (.mul (binTerm 20) a) b) c) d)
               (ltFormW 15 (.mul (.mul (binTerm 20) a) b) d)))

def bCertC10InRing : BCert (windowBarycentreAndSelectedMarginForm :: extCtx) :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3; let e := Term.var 4
  let t20 := binTerm 20
  -- Part A: `a ≤ b → c ≤ d → b * d ≤ e → a * c ≤ e`
  let conclA := leFormW 15 (.mul a c) e
  let inA2 := NNFForm.or (notLeFormW 13 (.mul b d) e) conclA
  let inA1 := NNFForm.or (notLeFormW 12 c d) inA2
  let ctxA0 := extSideCtx.cons inA1 rfl
  let ctxA1 := ctxA0.cons (.neq (.add a (.var 11)) b) rfl
  let ctxA1i := ctxA1.cons inA2 rfl
  let ctxA2 := ctxA1i.cons (.neq (.add c (.var 12)) d) rfl
  let ctxA2c := ctxA2.cons conclA rfl
  let ctxA3 := ctxA2c.cons (.neq (.add (.mul b d) (.var 13)) e) rfl
  let hAB := bEqHyp ctxA3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hCD := bEqHyp ctxA3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hBD := bEqHyp ctxA3 List.mem_cons_self
  let wMul := Term.add (.mul (.var 11) c) (.mul b (.var 12))
  let hACe := bLeTransEq ctxA3 (by decide) (by decide)
    (bMulLeEq ctxA3 (by decide) (by decide) (by decide) (by decide) (by decide) hAB hCD) hBD
  let pA3 : BCert (.neq (.add (.mul b d) (.var 13)) e :: conclA :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxA3.hns (bIntroLe15 ctxA3 (.add wMul (.var 13)) (by decide) (by decide) hACe)
  have h13_A2c : ∀ q ∈ conclA :: _ :: _ :: _ :: _ :: extCtx, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [conclA, freeVarsNNF, termVars, a, c, e]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, c, d]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [inA2, conclA, freeVarsNNF, termVars, a, b, c, d, e]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, a, b]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [inA1, inA2, conclA, freeVarsNNF, termVars, a, b, c, d, e]
            · exact extCtx_freeVars_nil q ht 13
  let pA2 : BCert (.neq (.add c (.var 12)) d :: inA2 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxA2.hns (bPackOr2 rfl rfl ctxA2 (bIntroNotLe ctxA2c 13 (.mul b d) e h13_A2c (by decide) (by decide) pA3))
  have h12_A1i : ∀ q ∈ inA2 :: _ :: _ :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [inA2, conclA, freeVarsNNF, termVars, a, b, c, d, e]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, a, b]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [inA1, inA2, conclA, freeVarsNNF, termVars, a, b, c, d, e]
        · exact extCtx_freeVars_nil q ht 12
  let pA1 : BCert (.neq (.add a (.var 11)) b :: inA1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxA1.hns (bPackOr2 rfl rfl ctxA1 (bIntroNotLe ctxA1i 12 c d h12_A1i (by decide) (by decide) pA2))
  have h11_A0 : ∀ q ∈ inA1 :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [inA1, inA2, conclA, freeVarsNNF, termVars, a, b, c, d, e]
    · exact extCtx_freeVars_nil q ht 11
  let pPartA := bPackOr2 rfl rfl extSideCtx (bIntroNotLe ctxA0 11 a b h11_A0 (by decide) (by decide) pA1)
  -- Part B: `(20 * a) * b + c < d → (20 * a) * b < d`
  let m20 := Term.mul (.mul t20 a) b
  let conclB := ltFormW 15 m20 d
  let ctxB0 := extSideCtx.cons conclB rfl
  let ctxB1 := ctxB0.cons (.neq (.add (.add m20 c) (.succ (.var 11))) d) rfl
  let hB : BCert (.eq (.add m20 (.succ (.add c (.var 11)))) d :: _) :=
    bTrans ctxB1 (bAddCongR ctxB1 m20 (bSymm ctxB1 (bAddSuccR ctxB1 c (.var 11))))
      (bTrans ctxB1 (bSymm ctxB1 (bAddAssoc ctxB1 m20 c (.succ (.var 11))
          (by simp [m20, maxVarTerm, t20, maxVarTerm_binTerm, a, b]) (by decide)))
        (bEqHyp ctxB1 List.mem_cons_self))
  let pB1 : BCert (.neq (.add (.add m20 c) (.succ (.var 11))) d :: conclB :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB1.hns (bIntroLt15 ctxB1 (.add c (.var 11))
        (by simp [m20, maxVarTerm, t20, maxVarTerm_binTerm, a, b]) (by decide) hB)
  have h11_B0 : ∀ q ∈ conclB :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [conclB, m20, freeVarsNNF, termVars, t20, a, b, d, termVars_binTerm]
    · exact extCtx_freeVars_nil q ht 11
  let pPartB := bPackOr2 rfl rfl extSideCtx
    (bIntroNotLt ctxB0 11 (.add m20 c) d h11_B0
      (by simp [m20, maxVarTerm, t20, maxVarTerm_binTerm, a, b, c]) (by decide) pB1)
  bWrapAllVars [0, 1, 2, 3, 4] _ (by decide) rfl (bAndIntro rfl rfl extSideCtx pPartA pPartB)

/-- **C11 (`finiteTransferMargin2EpsForm`, exact arithmetic core of S2b Section 4 `2ε < min_e M_e`):**
    `∀ Me R L1 L2 eps m, Me ≤ R + (L1 + L2) → L1 ≤ eps → L2 ≤ eps → m ≤ Me → 2 * eps < m → 0 < R`. -/
def finiteTransferMargin2EpsForm : NNFForm :=
  let me := Term.var 0; let r := Term.var 1; let l1 := Term.var 2
  let l2 := Term.var 3; let eps := Term.var 4; let m := Term.var 5
  wrapAllVars [0, 1, 2, 3, 4, 5]
    (.or (notLeFormW 10 me (.add r (.add l1 l2)))
         (.or (notLeFormW 11 l1 eps)
              (.or (notLeFormW 12 l2 eps)
                   (.or (notLeFormW 13 m me)
                        (.or (notLtFormW 14 (.mul (binTerm 2) eps) m)
                             (ltFormW 15 .zero r))))))

def bCertC11InRing : BCert (finiteTransferMargin2EpsForm :: extCtx) :=
  let me := Term.var 0; let r := Term.var 1; let l1 := Term.var 2
  let l2 := Term.var 3; let eps := Term.var 4; let m := Term.var 5
  let t2 := binTerm 2
  let concl := ltFormW 15 .zero r
  let in4 := NNFForm.or (notLtFormW 14 (.mul t2 eps) m) concl
  let in3 := NNFForm.or (notLeFormW 13 m me) in4
  let in2 := NNFForm.or (notLeFormW 12 l2 eps) in3
  let in1 := NNFForm.or (notLeFormW 11 l1 eps) in2
  let ctx0 := extSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add me (.var 10)) (.add r (.add l1 l2))) rfl
  let ctx1i := ctx1.cons in2 rfl
  let ctx2 := ctx1i.cons (.neq (.add l1 (.var 11)) eps) rfl
  let ctx2i := ctx2.cons in3 rfl
  let ctx3 := ctx2i.cons (.neq (.add l2 (.var 12)) eps) rfl
  let ctx3i := ctx3.cons in4 rfl
  let ctx4 := ctx3i.cons (.neq (.add m (.var 13)) me) rfl
  let ctx4c := ctx4.cons concl rfl
  let ctx5 := ctx4c.cons (.neq (.add (.mul t2 eps) (.succ (.var 14))) m) rfl
  let hMe := bEqHyp ctx5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  let hL1 := bEqHyp ctx5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  let hL2 := bEqHyp ctx5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hM := bEqHyp ctx5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hLt := bEqHyp ctx5 List.mem_cons_self
  -- `(L1 + L2) + (v11 + v12) = 2 * eps`
  let hL2e : BCert (.eq (.add (.add l1 l2) (.add (.var 11) (.var 12))) (.mul t2 eps) :: _) :=
    bTrans ctx5 (bAddFourMid ctx5 l1 l2 (.var 11) (.var 12) (by decide) (by decide) (by decide))
      (bTrans ctx5 (bAddCong ctx5 hL1 hL2) (bSymm ctx5 (bTwoMulEqAdd ctx5 eps)))
  -- `2*eps + S(v14 + (v13 + (v10 + (v11 + v12)))) = 2*eps + R`
  let wTail := Term.add (.var 13) (.add (.var 10) (.add (.var 11) (.var 12)))
  let hCancelArg : BCert (.eq (.add (.mul t2 eps) (.succ (.add (.var 14) wTail)))
                              (.add (.mul t2 eps) r) :: _) :=
    bTrans ctx5 (bAddCongR ctx5 (.mul t2 eps) (bSymm ctx5 (bAddSuccL ctx5 (.var 14) wTail (by decide))))
      (bTrans ctx5 (bSymm ctx5 (bAddAssoc ctx5 (.mul t2 eps) (.succ (.var 14)) wTail
          (by simp [maxVarTerm, t2, maxVarTerm_binTerm, eps]) (by decide)))
        (bTrans ctx5 (bAddCongL ctx5 wTail hLt)
          (bTrans ctx5 (bSymm ctx5 (bAddAssoc ctx5 m (.var 13) (.add (.var 10) (.add (.var 11) (.var 12))) (by decide) (by decide)))
            (bTrans ctx5 (bAddCongL ctx5 (.add (.var 10) (.add (.var 11) (.var 12))) hM)
              (bTrans ctx5 (bSymm ctx5 (bAddAssoc ctx5 me (.var 10) (.add (.var 11) (.var 12)) (by decide) (by decide)))
                (bTrans ctx5 (bAddCongL ctx5 (.add (.var 11) (.var 12)) hMe)
                  (bTrans ctx5 (bAddAssoc ctx5 r (.add l1 l2) (.add (.var 11) (.var 12)) (by decide) (by decide))
                    (bTrans ctx5 (bAddCongR ctx5 r hL2e) (bAddComm ctx5 r (.mul t2 eps) (by decide))))))))))
  let hRpos : BCert (.eq (.add .zero (.succ (.add (.var 14) wTail))) r :: _) :=
    bTrans ctx5 (bAddZeroL ctx5 (.succ (.add (.var 14) wTail)))
      (bAddCancelL ctx5 (by simp [maxVarTerm, wTail]) (by decide) hCancelArg)
  let p5 : BCert (.neq (.add (.mul t2 eps) (.succ (.var 14))) m :: concl :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx5.hns (bIntroLt15 ctx5 (.add (.var 14) wTail) (by decide) (by decide) hRpos)
  have h14_4c : ∀ q ∈ concl :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: extCtx, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [concl, freeVarsNNF, termVars, r]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, m, me]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in4, concl, freeVarsNNF, termVars, t2, eps, m, r, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, l2, eps]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [in3, in4, concl, freeVarsNNF, termVars, t2, m, me, eps, r, termVars_binTerm]
            · rcases List.mem_cons.mp h5 with rfl | h6
              · simp [freeVarsNNF, termVars, l1, eps]
              · rcases List.mem_cons.mp h6 with rfl | h7
                · simp [in2, in3, in4, concl, freeVarsNNF, termVars, t2, l2, m, me, eps, r, termVars_binTerm]
                · rcases List.mem_cons.mp h7 with rfl | h8
                  · simp [freeVarsNNF, termVars, me, r, l1, l2]
                  · rcases List.mem_cons.mp h8 with rfl | ht
                    · simp [in1, in2, in3, in4, concl, freeVarsNNF, termVars, t2, l1, l2, m, me, eps, r, termVars_binTerm]
                    · exact extCtx_freeVars_nil q ht 14
  let p4 : BCert (.neq (.add m (.var 13)) me :: in4 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx4.hns (bPackOr2 rfl rfl ctx4 (bIntroNotLt ctx4c 14 (.mul t2 eps) m h14_4c
        (by simp [maxVarTerm, t2, maxVarTerm_binTerm, eps]) (by decide) p5))
  have h13_3i : ∀ q ∈ in4 :: _ :: _ :: _ :: _ :: _ :: _ :: extCtx, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in4, concl, freeVarsNNF, termVars, t2, eps, m, r, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, l2, eps]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in3, in4, concl, freeVarsNNF, termVars, t2, m, me, eps, r, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, l1, eps]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [in2, in3, in4, concl, freeVarsNNF, termVars, t2, l2, m, me, eps, r, termVars_binTerm]
            · rcases List.mem_cons.mp h5 with rfl | h6
              · simp [freeVarsNNF, termVars, me, r, l1, l2]
              · rcases List.mem_cons.mp h6 with rfl | ht
                · simp [in1, in2, in3, in4, concl, freeVarsNNF, termVars, t2, l1, l2, m, me, eps, r, termVars_binTerm]
                · exact extCtx_freeVars_nil q ht 13
  let p3 : BCert (.neq (.add l2 (.var 12)) eps :: in3 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx3.hns (bPackOr2 rfl rfl ctx3 (bIntroNotLe ctx3i 13 m me h13_3i (by decide) (by decide) p4))
  have h12_2i : ∀ q ∈ in3 :: _ :: _ :: _ :: _ :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in3, in4, concl, freeVarsNNF, termVars, t2, m, me, eps, r, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, l1, eps]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in2, in3, in4, concl, freeVarsNNF, termVars, t2, l2, m, me, eps, r, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, me, r, l1, l2]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [in1, in2, in3, in4, concl, freeVarsNNF, termVars, t2, l1, l2, m, me, eps, r, termVars_binTerm]
            · exact extCtx_freeVars_nil q ht 12
  let p2 : BCert (.neq (.add l1 (.var 11)) eps :: in2 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (bPackOr2 rfl rfl ctx2 (bIntroNotLe ctx2i 12 l2 eps h12_2i (by decide) (by decide) p3))
  have h11_1i : ∀ q ∈ in2 :: _ :: _ :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in2, in3, in4, concl, freeVarsNNF, termVars, t2, l2, m, me, eps, r, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, me, r, l1, l2]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [in1, in2, in3, in4, concl, freeVarsNNF, termVars, t2, l1, l2, m, me, eps, r, termVars_binTerm]
        · exact extCtx_freeVars_nil q ht 11
  let p1 : BCert (.neq (.add me (.var 10)) (.add r (.add l1 l2)) :: in1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (bPackOr2 rfl rfl ctx1 (bIntroNotLe ctx1i 11 l1 eps h11_1i (by decide) (by decide) p2))
  have h10_0 : ∀ q ∈ in1 :: extCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, in2, in3, in4, concl, freeVarsNNF, termVars, t2, l1, l2, m, me, eps, r, termVars_binTerm]
    · exact extCtx_freeVars_nil q ht 10
  bWrapAllVars [0, 1, 2, 3, 4, 5] _ (by decide) rfl
    (bPackOr2 rfl rfl extSideCtx (bIntroNotLe ctx0 10 me (.add r (.add l1 l2)) h10_0 (by decide) (by decide) p1))

/-- **C12 (`finiteTwoCentreTransportBudgetForm`, exact arithmetic core of `E11D4FiniteTwoCentreTransport.clean` & `E11D4ContactBudget`):**
    `∀ a b d U, 0 < U → a ≤ 16777216 * U → b + 2 * d ≤ U → (a + 5 * (16777216 * U)) + 32 * ((1296 * 169) * (b + 2 * d)) < 32 * (16777216 * U)`. -/
def finiteTwoCentreTransportBudgetForm : NNFForm :=
  let a := Term.var 0; let b := Term.var 1; let d := Term.var 2; let u := Term.var 3
  let m24 := binTerm 16777216
  let b2d := Term.add b (.mul (binTerm 2) d)
  wrapAllVars [0, 1, 2, 3]
    (.or (notLtFormW 11 .zero u)
         (.or (notLeFormW 12 a (.mul m24 u))
              (.or (notLeFormW 13 b2d u)
                   (ltFormW 15 (.add (.add a (.mul (binTerm 5) (.mul m24 u)))
                                     (.mul (binTerm 32) (.mul (.mul (binTerm 1296) (binTerm 169)) b2d)))
                               (.mul (binTerm 32) (.mul m24 u))))))

def bCertC12InRing : BCert (finiteTwoCentreTransportBudgetForm :: extCtx) :=
  let a := Term.var 0; let b := Term.var 1; let d := Term.var 2; let u := Term.var 3
  let t2 := binTerm 2; let t5 := binTerm 5; let t6 := binTerm 6; let t7 := binTerm 7
  let t25 := binTerm 25; let t32 := binTerm 32
  let t1296 := binTerm 1296; let t169 := binTerm 169; let t219024 := binTerm 219024
  let t7008768 := binTerm 7008768; let t9768448 := binTerm 9768448
  let m24 := binTerm 16777216; let m24p := binTerm 16777215
  let b2d := Term.add b (.mul t2 d)
  let mu := Term.mul m24 u
  let lhs := Term.add (.add a (.mul t5 mu)) (.mul t32 (.mul (.mul t1296 t169) b2d))
  let concl := ltFormW 15 lhs (.mul t32 mu)
  let in2 := NNFForm.or (notLeFormW 13 b2d u) concl
  let in1 := NNFForm.or (notLeFormW 12 a mu) in2
  let ctx0 := extSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add .zero (.succ (.var 11))) u) rfl
  let ctx1i := ctx1.cons in2 rfl
  let ctx2 := ctx1i.cons (.neq (.add a (.var 12)) mu) rfl
  let ctx2c := ctx2.cons concl rfl
  let ctx3 := ctx2c.cons (.neq (.add b2d (.var 13)) u) rfl
  let hPos := bEqHyp ctx3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hA := bEqHyp ctx3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hB2d := bEqHyp ctx3 List.mem_cons_self
  have ht5 : maxVarTerm t5 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht6 : maxVarTerm t6 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht7 : maxVarTerm t7 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht25 : maxVarTerm t25 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht32 : maxVarTerm t32 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht1296 : maxVarTerm t1296 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht169 : maxVarTerm t169 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht7008768 : maxVarTerm t7008768 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht9768448 : maxVarTerm t9768448 < 20 := by rw [maxVarTerm_binTerm]; omega
  have hm24 : maxVarTerm m24 < 20 := by rw [maxVarTerm_binTerm]; omega
  have hmu : maxVarTerm mu < 20 := by simp [mu, maxVarTerm, m24, maxVarTerm_binTerm, u]
  -- Step 1: `(a + 5 * mu) + v12 = 6 * mu`
  let hPart1 : BCert (.eq (.add (.add a (.mul t5 mu)) (.var 12)) (.mul t6 mu) :: _) :=
    bTrans ctx3 (bAddAssoc ctx3 a (.mul t5 mu) (.var 12) (by decide) (by simp [maxVarTerm, t5, maxVarTerm_binTerm, mu, m24, u]))
      (bTrans ctx3 (bAddCongR ctx3 a (bAddComm ctx3 (.mul t5 mu) (.var 12) (by simp [maxVarTerm, t5, maxVarTerm_binTerm, mu, m24, u])))
        (bTrans ctx3 (bSymm ctx3 (bAddAssoc ctx3 a (.var 12) (.mul t5 mu) (by decide) (by decide)))
          (bTrans ctx3 (bAddCongL ctx3 (.mul t5 mu) hA)
            (bTrans ctx3 (bAddCongL ctx3 (.mul t5 mu) (bSymm ctx3 (bMulOneL ctx3 mu)))
              (bTrans ctx3 (bSymm ctx3 (bMulRDist ctx3 (.succ .zero) t5 mu (by decide) ht5 hmu))
                (bMulCongL ctx3 mu (bBinAdd ctx3 1 5)))))))
  -- Step 2: `32 * ((1296 * 169) * b2d) = 7008768 * b2d`
  -- Factor `1296 = 16 * 81` so all power-of-two factors hit ONLY the zero-add even branch!
  let h1296x169 : BCert (.eq (.mul t1296 t169) t219024 :: _) :=
    let t16 := binTerm 16; let t81 := binTerm 81
    have ht16 : maxVarTerm t16 < 20 := by rw [maxVarTerm_binTerm]; omega
    have ht81 : maxVarTerm t81 < 20 := by rw [maxVarTerm_binTerm]; omega
    bTrans ctx3 (bMulCongL ctx3 t169 (bSymm ctx3 (bLiftExt rfl ctx3 bEq_16_81)))
      (bTrans ctx3 (bMulAssoc ctx3 t16 t81 t169 ht16 ht81)
        (bTrans ctx3 (bMulCongR ctx3 t16 (bLiftExt rfl ctx3 bEq_81_169))
          (bLiftExt rfl ctx3 bEq_16_13689)))
  let hCoeff : BCert (.eq (.mul t32 (.mul (.mul t1296 t169) b2d)) (.mul t7008768 b2d) :: _) :=
    bTrans ctx3 (bSymm ctx3 (bMulAssoc ctx3 t32 (.mul t1296 t169) b2d ht32
        (by simp [maxVarTerm, t1296, t169, maxVarTerm_binTerm])))
      (bMulCongL ctx3 b2d (bTrans ctx3 (bMulCongR ctx3 t32 h1296x169) (bLiftExt rfl ctx3 bEq_32_219024)))
  -- Step 3: `7008768 * b2d + (7008768 * v13 + 9768448 * u) = m24 * u = mu`
  let w2 := Term.add (.mul t7008768 (.var 13)) (.mul t9768448 u)
  let hPart2 : BCert (.eq (.add (.mul t32 (.mul (.mul t1296 t169) b2d)) w2) mu :: _) :=
    bTrans ctx3 (bAddCongL ctx3 w2 hCoeff)
      (bTrans ctx3 (bSymm ctx3 (bAddAssoc ctx3 (.mul t7008768 b2d) (.mul t7008768 (.var 13)) (.mul t9768448 u)
          (by simp [maxVarTerm, t7008768, b2d, t2, maxVarTerm_binTerm, b, d])
          (by simp [maxVarTerm, t7008768, maxVarTerm_binTerm])))
        (bTrans ctx3 (bAddCongL ctx3 (.mul t9768448 u)
            (bTrans ctx3 (bSymm ctx3 (bMulLDist ctx3 t7008768 b2d (.var 13) ht7008768
                (by simp [b2d, maxVarTerm, t2, maxVarTerm_binTerm, b, d])))
              (bMulCongR ctx3 t7008768 hB2d)))
          (bTrans ctx3 (bSymm ctx3 (bMulRDist ctx3 t7008768 t9768448 u ht7008768 ht9768448 (by decide)))
            (bMulCongL ctx3 u (bLiftExt rfl ctx3 bEq_7008768_9768448)))))
  -- Step 4: `lhs + (v12 + w2) = 7 * mu`
  let h7 : BCert (.eq (.add lhs (.add (.var 12) w2)) (.mul t7 mu) :: _) :=
    bTrans ctx3 (bAddFourMid ctx3 (.add a (.mul t5 mu)) (.mul t32 (.mul (.mul t1296 t169) b2d)) (.var 12) w2
        (by simp [maxVarTerm, t5, mu, m24, maxVarTerm_binTerm, a, u])
        (by simp [maxVarTerm, t32, t1296, t169, b2d, t2, maxVarTerm_binTerm, b, d]) (by decide))
      (bTrans ctx3 (bAddCong ctx3 hPart1 hPart2)
        (bTrans ctx3 (bAddCongR ctx3 (.mul t6 mu) (bSymm ctx3 (bMulOneL ctx3 mu)))
          (bTrans ctx3 (bSymm ctx3 (bMulRDist ctx3 t6 (.succ .zero) mu ht6 (by decide) hmu))
            (bMulCongL ctx3 mu (bBinAdd ctx3 6 1)))))
  -- Step 5: `25 * mu = S(25 * (m24 * v11 + m24p) + 24)` (since `u = S(v11)`, `mu = S(m24 * v11 + m24p)`)
  let hUS : BCert (.eq u (.succ (.var 11)) :: _) :=
    bSymm ctx3 (bTrans ctx3 (bSymm ctx3 (bAddZeroL ctx3 (.succ (.var 11)))) hPos)
  let muPred := Term.add (.mul m24 (.var 11)) m24p
  let hMuS : BCert (.eq mu (.succ muPred) :: _) :=
    bTrans ctx3 (bMulCongR ctx3 m24 hUS)
      (bTrans ctx3 (bMulSuccR ctx3 m24 (.var 11))
        (bTrans ctx3 (bAddCongR ctx3 (.mul m24 (.var 11)) (bSymm ctx3 (bLiftExt rfl ctx3 bEq_S16777215)))
          (bAddSuccR ctx3 (.mul m24 (.var 11)) m24p)))
  let t24 := binTerm 24
  let w25 := Term.add (.mul t25 muPred) t24
  let h25S : BCert (.eq (.succ w25) (.mul t25 mu) :: _) :=
    bSymm ctx3 (bTrans ctx3 (bMulCongR ctx3 t25 hMuS)
      (bTrans ctx3 (bMulSuccR ctx3 t25 muPred)
        (bTrans ctx3 (bAddCongR ctx3 (.mul t25 muPred) (bSymm ctx3 (bBinSucc ctx3 24)))
          (bAddSuccR ctx3 (.mul t25 muPred) t24))))
  -- Step 6: `lhs + S((v12 + w2) + w25) = (7 + 25) * mu = 32 * mu`
  let wFin := Term.add (.add (.var 12) w2) w25
  let hFin : BCert (.eq (.add lhs (.succ wFin)) (.mul t32 mu) :: _) :=
    bTrans ctx3 (bAddCongR ctx3 lhs (bSymm ctx3 (bAddSuccR ctx3 (.add (.var 12) w2) w25)))
      (bTrans ctx3 (bSymm ctx3 (bAddAssoc ctx3 lhs (.add (.var 12) w2) (.succ w25)
          (by simp [lhs, maxVarTerm, t5, mu, m24, t32, t1296, t169, b2d, t2, maxVarTerm_binTerm, a, b, d, u])
          (by simp [maxVarTerm, w2, t7008768, t9768448, maxVarTerm_binTerm, u])))
        (bTrans ctx3 (bAddCong ctx3 h7 h25S)
          (bTrans ctx3 (bSymm ctx3 (bMulRDist ctx3 t7 t25 mu ht7 ht25 hmu))
            (bMulCongL ctx3 mu (bBinAdd ctx3 7 25)))))
  let p3 : BCert (.neq (.add b2d (.var 13)) u :: concl :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx3.hns (bIntroLt15 ctx3 wFin
        (by simp [lhs, maxVarTerm, t5, mu, m24, t32, t1296, t169, b2d, t2, maxVarTerm_binTerm, a, b, d, u])
        (by simp [maxVarTerm, t32, mu, m24, maxVarTerm_binTerm, u]) hFin)
  have h13_2c : ∀ q ∈ concl :: _ :: _ :: _ :: _ :: extCtx, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [concl, lhs, b2d, mu, freeVarsNNF, termVars, t2, t5, t32, t1296, t169, m24, a, b, d, u, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [mu, freeVarsNNF, termVars, m24, a, u, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in2, concl, lhs, b2d, mu, freeVarsNNF, termVars, t2, t5, t32, t1296, t169, m24, a, b, d, u, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, u]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [in1, in2, concl, lhs, b2d, mu, freeVarsNNF, termVars, t2, t5, t32, t1296, t169, m24, a, b, d, u, termVars_binTerm]
            · exact extCtx_freeVars_nil q ht 13
  let p2 : BCert (.neq (.add a (.var 12)) mu :: in2 :: _) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (bPackOr2 rfl rfl ctx2 (bIntroNotLe ctx2c 13 b2d u h13_2c
        (by simp [b2d, maxVarTerm, t2, maxVarTerm_binTerm, b, d]) (by decide) p3))
  have h12_1i : ∀ q ∈ in2 :: _ :: _ :: extCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in2, concl, lhs, b2d, mu, freeVarsNNF, termVars, t2, t5, t32, t1296, t169, m24, a, b, d, u, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, u]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [in1, in2, concl, lhs, b2d, mu, freeVarsNNF, termVars, t2, t5, t32, t1296, t169, m24, a, b, d, u, termVars_binTerm]
        · exact extCtx_freeVars_nil q ht 12
  let p1 : BCert (.neq (.add .zero (.succ (.var 11))) u :: in1 :: extCtx) :=
    bWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (bPackOr2 rfl rfl ctx1 (bIntroNotLe ctx1i 12 a mu h12_1i (by decide)
        (by simp [mu, maxVarTerm, m24, maxVarTerm_binTerm, u]) p2))
  have h11_0 : ∀ q ∈ in1 :: extCtx, 11 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, in2, concl, lhs, b2d, mu, freeVarsNNF, termVars, t2, t5, t32, t1296, t169, m24, a, b, d, u, termVars_binTerm]
    · exact extCtx_freeVars_nil q ht 11
  bWrapAllVars [0, 1, 2, 3] _ (by decide) rfl
    (bPackOr2 rfl rfl extSideCtx (bIntroNotLt ctx0 11 .zero u h11_0 (by decide) (by decide) p1))

/-! ## Part 5: Master Combined Certificate, `+0`-Cost Bank Lift, Concrete `rwLen < 2^27 < tower 5`, Soundness & `Nat` Extraction -/

/-- Conjunction of all 12 S2b common-centre, window-charge, transfer-margin & two-centre transport theorems. -/
def compiledE11CommonCentreWindowChargeForm : NNFForm :=
  .and fixedBinSimultaneousCoverageForm
    (.and finiteFixedBinObstructionForm
      (.and committedBaselineResidualForm
        (.and committedBaselineCollarReserveForm
          (.and committedArcCollarAreaForm
            (.and committedArcAndRadialTubeLipschitzForm
              (.and committedAngularChargeMarkovRetainForm
                (.and compactTransitionMassPigeonholeForm
                  (.and linearTransitionChargePigeonholeForm
                    (.and windowBarycentreAndSelectedMarginForm
                      (.and finiteTransferMargin2EpsForm
                            finiteTwoCentreTransportBudgetForm))))))))))

theorem compiledE11CommonCentreWindowChargeForm_noShadowing :
    noShadowingNNF [] [] compiledE11CommonCentreWindowChargeForm = true := rfl

private theorem bCertC1InRing_bound : bCertC1InRing.bound ≤ 2 ^ 23 := by decide
private theorem bCertC2InRing_bound : bCertC2InRing.bound ≤ 2 ^ 22 := by decide
private theorem bCertC3InRing_bound : bCertC3InRing.bound ≤ 21000000 := by decide
private theorem bCertC4InRing_bound : bCertC4InRing.bound ≤ 2 ^ 22 := by decide
private theorem bCertC5InRing_bound : bCertC5InRing.bound ≤ 10000000 := by decide
private theorem bCertC6InRing_bound : bCertC6InRing.bound ≤ 2 ^ 23 := by decide
private theorem bCertC7InRing_bound : bCertC7InRing.bound ≤ 2 ^ 22 := by decide
private theorem bCertC8InRing_bound : bCertC8InRing.bound ≤ 2 ^ 22 := by decide
private theorem bCertC9InRing_bound : bCertC9InRing.bound ≤ 2 ^ 22 := by decide
private theorem bCertC10InRing_bound : bCertC10InRing.bound ≤ 2 ^ 22 := by decide
private theorem bCertC11InRing_bound : bCertC11InRing.bound ≤ 2 ^ 22 := by decide
private theorem bCertC12InRing_bound : bCertC12InRing.bound ≤ 2 ^ 25 := by decide

private def bCertCompiledE11CommonCentreWindowChargeInExt :
    BCert (compiledE11CommonCentreWindowChargeForm :: extCtx) :=
  bAndIntro rfl rfl extSideCtx (bCap (2 ^ 23) bCertC1InRing bCertC1InRing_bound)
    (bAndIntro rfl rfl extSideCtx (bCap (2 ^ 22) bCertC2InRing bCertC2InRing_bound)
      (bAndIntro rfl rfl extSideCtx (bCap 21000000 bCertC3InRing bCertC3InRing_bound)
        (bAndIntro rfl rfl extSideCtx (bCap (2 ^ 22) bCertC4InRing bCertC4InRing_bound)
          (bAndIntro rfl rfl extSideCtx (bCap 10000000 bCertC5InRing bCertC5InRing_bound)
            (bAndIntro rfl rfl extSideCtx (bCap (2 ^ 23) bCertC6InRing bCertC6InRing_bound)
              (bAndIntro rfl rfl extSideCtx (bCap (2 ^ 22) bCertC7InRing bCertC7InRing_bound)
                (bAndIntro rfl rfl extSideCtx (bCap (2 ^ 22) bCertC8InRing bCertC8InRing_bound)
                  (bAndIntro rfl rfl extSideCtx (bCap (2 ^ 22) bCertC9InRing bCertC9InRing_bound)
                    (bAndIntro rfl rfl extSideCtx (bCap (2 ^ 22) bCertC10InRing bCertC10InRing_bound)
                      (bAndIntro rfl rfl extSideCtx (bCap (2 ^ 22) bCertC11InRing bCertC11InRing_bound)
                        (bCap (2 ^ 25) bCertC12InRing bCertC12InRing_bound)))))))))))

/-- **Master S2b Common-Centre & Window-Charge Certificate (`certCompiledE11CommonCentreWindowCharge`)**:
    Single closed, `checkDomain`-certified, `noShadowingNNF`-clean `TargetCalculus.RWProof`
    discharging `extCtx` ONCE across all 12 theorems! -/
def certCompiledE11CommonCentreWindowCharge :
    CertRW [compiledE11CommonCentreWindowChargeForm] :=
  certDischargeExtCtx compiledE11CommonCentreWindowChargeForm_noShadowing
    bCertCompiledE11CommonCentreWindowChargeInExt.cert

theorem certCompiledE11CommonCentreWindowCharge_checkDomain :
    checkDomain certCompiledE11CommonCentreWindowCharge.1 :=
  certCompiledE11CommonCentreWindowCharge.2

/-- Exact algebraic `rwLen` bound inside `extCtx` (computed purely from `BCert.bound`!). -/
theorem bCertCompiledE11CommonCentreWindowChargeInExt_rwLen_lt :
    rwLen bCertCompiledE11CommonCentreWindowChargeInExt.cert.1 < 116000000 :=
  Nat.lt_of_le_of_lt bCertCompiledE11CommonCentreWindowChargeInExt.valid (by decide)

/-- **Concrete `rwLen < 2 ^ 27`** for the fully discharged closed master certificate! -/
theorem certCompiledE11CommonCentreWindowCharge_rwLen_lt_2_27 :
    rwLen certCompiledE11CommonCentreWindowCharge.1 < 2 ^ 27 := by
  have hDis := certDischargeExtCtx_rwLen_le compiledE11CommonCentreWindowChargeForm_noShadowing
    bCertCompiledE11CommonCentreWindowChargeInExt.cert
  have hIn := bCertCompiledE11CommonCentreWindowChargeInExt_rwLen_lt
  have hLen : nnfLen compiledE11CommonCentreWindowChargeForm < 12000 := by decide
  change rwLen (certDischargeExtCtx compiledE11CommonCentreWindowChargeForm_noShadowing
    bCertCompiledE11CommonCentreWindowChargeInExt.cert).1 < 2 ^ 27
  omega

/-- **Concrete `rwLen < tower 5`** for `certCompiledE11CommonCentreWindowCharge`. -/
theorem certCompiledE11CommonCentreWindowCharge_rwLen_lt_tower5 :
    rwLen certCompiledE11CommonCentreWindowCharge.1 < tower 5 :=
  Nat.lt_trans certCompiledE11CommonCentreWindowCharge_rwLen_lt_2_27
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 27 < tower 4))

/-- Lift the entire S2b common-centre & window-charge master certificate into ANY
    `noShadowSeq bank` (e.g. `allBank`) at `+0` extra `rwLen` cost! -/
def certCompiledE11CommonCentreWindowChargeInBank (bank : List NNFForm) (hbank : noShadowSeq bank) :
    CertRW (compiledE11CommonCentreWindowChargeForm :: bank) :=
  certLiftIntoBank compiledE11CommonCentreWindowChargeForm_noShadowing bank hbank
    certCompiledE11CommonCentreWindowCharge

theorem certCompiledE11CommonCentreWindowChargeInBank_rwLen_lt_2_27 (bank : List NNFForm)
    (hbank : noShadowSeq bank) :
    rwLen (certCompiledE11CommonCentreWindowChargeInBank bank hbank).1 < 2 ^ 27 := by
  rw [certCompiledE11CommonCentreWindowChargeInBank, certLiftIntoBank_rwLen]
  exact certCompiledE11CommonCentreWindowCharge_rwLen_lt_2_27

/-- Standard-model soundness of `certCompiledE11CommonCentreWindowCharge` in `(ℕ, 𝒫(ℕ))`. -/
theorem certCompiledE11CommonCentreWindowCharge_sound (ρ : Env) :
    holdsNNF ρ compiledE11CommonCentreWindowChargeForm := by
  have h := rwProof_sound_sequent certCompiledE11CommonCentreWindowCharge.1 ρ
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_beq_c (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- **Direct `Nat` Extraction (`compiledE11CommonCentreWindowCharge_extract_nat`)**:
    Extracts all 12 standard `Nat` S2b common-centre, window-charge, transfer-margin, and
    two-centre transport laws directly from `certCompiledE11CommonCentreWindowCharge`! -/
theorem compiledE11CommonCentreWindowCharge_extract_nat (ρ : Env) :
    -- C1 (`FixedBinLimit.simultaneous`): 511/512 + 511/512 ⇒ 255/256 overlap
    (∀ L I J U K : Nat, 511 * L ≤ 512 * I → 511 * L ≤ 512 * J → U ≤ L → U + K = I + J →
      255 * L ≤ 256 * K) ∧
    -- C2 (`FiniteFixedBinObstruction.fails`): disjoint high cores impossible (512*ej < 511*L)
    (∀ L ei ej : Nat, 0 < L → ei + ej ≤ L → 511 * L ≤ 512 * ei → 512 * ej < 511 * L) ∧
    -- C3 (`CommittedBaseline.residual`): (20*K)*(1026*d^3) < 2^18 * d^2 when K*d = 8, d > 0
    (∀ K d : Nat, 0 < d → K * d = 8 → (20 * K) * (1026 * (d * (d * d))) < 262144 * (d * d)) ∧
    -- C4 (`CommittedBaseline.reference`): 1026*e < J, loss ≤ 2*e ⇒ 1024*e < V
    (∀ J V B e1 e2 e : Nat, J ≤ V + B → B ≤ e1 + e2 → e1 ≤ e → e2 ≤ e → 1026 * e < J →
      1024 * e < V) ∧
    -- C5 (`CommittedArcGeometry.collarArea`): 1088 * D * 16 * Pk ≤ Pg
    (∀ D Pc Pk Pg : Nat, D ≤ Pc → (32768 * Pc) * Pk ≤ Pg → ((1088 * D) * 16) * Pk ≤ Pg) ∧
    -- C6 (`CommittedArcGeometry.slot` & `CommittedRadialTube.slot`): arc & tube Lipschitz bounds
    (∀ r pi s e U dr : Nat, r ≤ 2 * U → pi ≤ 4 * U → s ≤ e → dr ≤ e →
      r * (2 * (pi * s)) ≤ 16 * ((U * U) * e) ∧ dr * U + 2 * (pi * s) ≤ 16 * (U * e)) ∧
    -- C7 (`CommittedAngularCharge.retain`): Markov step + complement 511/512 retention
    (∀ η A e V I cut S f : Nat,
      (0 < η → 512 * η = A → 1024 * e < V → I ≤ 2 * (e * A) → I < η * V) ∧
      (cut + η = A → A ≤ S + f → f < η → cut < S)) ∧
    -- C8 (`CompactTransitionMass.local_`): finite-subcover pigeonhole & scaled subadditivity
    (∀ v0 v1 v2 v3 v4 v5 : Nat,
      (0 < v1 → (v0 + 1) * v1 = v2 → v3 ≤ v0 * v1 → v3 < v2) ∧
      (v1 ≤ v2 + v3 → v0 * v2 ≤ v4 → v0 * v3 ≤ v5 → v0 * v1 ≤ v4 + v5)) ∧
    -- C9 (`LinearTransitionCharge.charge`): 20*K*(1/(40*K)) < 1 and 1/40 < K*T
    (∀ K e U T : Nat,
      (0 < U → (40 * K) * e = U → (20 * K) * e < U) ∧
      (0 < K → (40 * K) * e = U → e < T → U < 40 * (K * T))) ∧
    -- C10 (`WindowBarycentre.lower` & `SelectedWindowNames.horizontal`): density/margin monotonicity
    (∀ a b c d e : Nat,
      (a ≤ b → c ≤ d → b * d ≤ e → a * c ≤ e) ∧
      ((20 * a) * b + c < d → (20 * a) * b < d)) ∧
    -- C11 (S2b finite transfer margin `2ε < min_e M_e` ⇒ positive surviving roots)
    (∀ Me R L1 L2 eps m : Nat, Me ≤ R + (L1 + L2) → L1 ≤ eps → L2 ≤ eps → m ≤ Me →
      2 * eps < m → 0 < R) ∧
    -- C12 (`FiniteTwoCentreTransport.clean` & `ContactBudget`): exact 32 * 2^24 transport cap
    (∀ a b d U : Nat, 0 < U → a ≤ 16777216 * U → b + 2 * d ≤ U →
      (a + 5 * (16777216 * U)) + 32 * ((1296 * 169) * (b + 2 * d)) < 32 * (16777216 * U)) := by
  have h := certCompiledE11CommonCentreWindowCharge_sound ρ
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L I J U K hI hJ hU hEq
    have h1' := h1 L I J U K
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h1'
    rcases h1' with hno1 | hno2 | hno3 | hno4 | ⟨w, hw⟩
    · exact False.elim (hno1 (512 * I - 511 * L) (Nat.add_sub_of_le hI))
    · exact False.elim (hno2 (512 * J - 511 * L) (Nat.add_sub_of_le hJ))
    · exact False.elim (hno3 (L - U) (Nat.add_sub_of_le hU))
    · exact False.elim (hno4 hEq)
    · exact hw ▸ Nat.le_add_right _ w
  · intro L ei ej hPos hCap hEi
    have h2' := h2 L ei ej
    simp only [wrapAllVars, notLtFormW, notLeFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h2'
    rcases h2' with hno1 | hno2 | hno3 | ⟨w, hw⟩
    · exact False.elim (hno1 (L - 1) (by omega))
    · exact False.elim (hno2 (L - (ei + ej)) (Nat.add_sub_of_le hCap))
    · exact False.elim (hno3 (512 * ei - 511 * L) (Nat.add_sub_of_le hEi))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro K d hPos hKd
    have h3' := h3 K d
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h3'
    rcases h3' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (d - 1) (by omega))
    · exact False.elim (hno2 hKd)
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro J V B e1 e2 e hJV hB hE1 hE2 hLt
    have h4' := h4 J V B e1 e2 e
    simp only [wrapAllVars, notLeFormW, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h4'
    rcases h4' with hno1 | hno2 | hno3 | hno4 | hno5 | ⟨w, hw⟩
    · exact False.elim (hno1 (V + B - J) (Nat.add_sub_of_le hJV))
    · exact False.elim (hno2 (e1 + e2 - B) (Nat.add_sub_of_le hB))
    · exact False.elim (hno3 (e - e1) (Nat.add_sub_of_le hE1))
    · exact False.elim (hno4 (e - e2) (Nat.add_sub_of_le hE2))
    · exact False.elim (hno5 (J - 1026 * e - 1) (by omega))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro D Pc Pk Pg hD hP
    have h5' := h5 D Pc Pk Pg
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5'
    rcases h5' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (Pc - D) (Nat.add_sub_of_le hD))
    · exact False.elim (hno2 (Pg - 32768 * Pc * Pk) (Nat.add_sub_of_le hP))
    · exact hw ▸ Nat.le_add_right _ w
  · intro r pi s e U dr hR hPi hS hDr
    have h6' := h6 r pi s e U dr
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h6'
    rcases h6' with hno1 | hno2 | hno3 | hno4 | ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    · exact False.elim (hno1 (2 * U - r) (Nat.add_sub_of_le hR))
    · exact False.elim (hno2 (4 * U - pi) (Nat.add_sub_of_le hPi))
    · exact False.elim (hno3 (e - s) (Nat.add_sub_of_le hS))
    · exact False.elim (hno4 (e - dr) (Nat.add_sub_of_le hDr))
    · exact ⟨hw1 ▸ Nat.le_add_right _ w1, hw2 ▸ Nat.le_add_right _ w2⟩
  · intro η A e V I cut S f
    have h7' := h7 η A e V I cut S f
    simp only [wrapAllVars, notLtFormW, notLeFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h7'
    refine ⟨fun hEta hA hV hI => ?_, fun hCut hAsf hFlt => ?_⟩
    · rcases h7'.1 with hno1 | hno2 | hno3 | hno4 | ⟨w, hw⟩
      · exact False.elim (hno1 (η - 1) (by omega))
      · exact False.elim (hno2 hA)
      · exact False.elim (hno3 (V - 1024 * e - 1) (by omega))
      · exact False.elim (hno4 (2 * (e * A) - I) (Nat.add_sub_of_le hI))
      · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
    · rcases h7'.2 with hno1 | hno2 | hno3 | ⟨w, hw⟩
      · exact False.elim (hno1 hCut)
      · exact False.elim (hno2 (S + f - A) (Nat.add_sub_of_le hAsf))
      · exact False.elim (hno3 (η - f - 1) (by omega))
      · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro v0 v1 v2 v3 v4 v5
    have h8' := h8 v0 v1 v2 v3 v4 v5
    simp only [wrapAllVars, notLtFormW, notLeFormW, ltFormW, leFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h8'
    refine ⟨fun hPos hEq hLe => ?_, fun hM hR1 hR2 => ?_⟩
    · rcases h8'.1 with hno1 | hno2 | hno3 | ⟨w, hw⟩
      · exact False.elim (hno1 (v1 - 1) (by omega))
      · exact False.elim (hno2 hEq)
      · exact False.elim (hno3 (v0 * v1 - v3) (Nat.add_sub_of_le hLe))
      · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
    · rcases h8'.2 with hno1 | hno2 | hno3 | ⟨w, hw⟩
      · exact False.elim (hno1 (v2 + v3 - v1) (Nat.add_sub_of_le hM))
      · exact False.elim (hno2 (v4 - v0 * v2) (Nat.add_sub_of_le hR1))
      · exact False.elim (hno3 (v5 - v0 * v3) (Nat.add_sub_of_le hR2))
      · exact hw ▸ Nat.le_add_right _ w
  · intro K e U T
    have h9' := h9 K e U T
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h9'
    refine ⟨fun hPos hEq => ?_, fun hK hEq hElt => ?_⟩
    · rcases h9'.1 with hno1 | hno2 | ⟨w, hw⟩
      · exact False.elim (hno1 (U - 1) (by omega))
      · exact False.elim (hno2 hEq)
      · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
    · rcases h9'.2 with hno1 | hno2 | hno3 | ⟨w, hw⟩
      · exact False.elim (hno1 (K - 1) (by omega))
      · exact False.elim (hno2 hEq)
      · exact False.elim (hno3 (T - e - 1) (by omega))
      · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro a b c d e
    have h10' := h10 a b c d e
    simp only [wrapAllVars, notLeFormW, leFormW, notLtFormW, ltFormW, holdsNNF, evalTerm,
      evalTerm_binTerm, envUpdateNum, updateNum_eq_beq_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h10'
    refine ⟨fun hAB hCD hBD => ?_, fun hLt => ?_⟩
    · rcases h10'.1 with hno1 | hno2 | hno3 | ⟨w, hw⟩
      · exact False.elim (hno1 (b - a) (Nat.add_sub_of_le hAB))
      · exact False.elim (hno2 (d - c) (Nat.add_sub_of_le hCD))
      · exact False.elim (hno3 (e - b * d) (Nat.add_sub_of_le hBD))
      · exact hw ▸ Nat.le_add_right _ w
    · rcases h10'.2 with hno | ⟨w, hw⟩
      · exact False.elim (hno (d - ((20 * a) * b + c) - 1) (by omega))
      · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro Me R L1 L2 eps m hMe hL1 hL2 hM hLt
    have h11' := h11 Me R L1 L2 eps m
    simp only [wrapAllVars, notLeFormW, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h11'
    rcases h11' with hno1 | hno2 | hno3 | hno4 | hno5 | ⟨w, hw⟩
    · exact False.elim (hno1 (R + (L1 + L2) - Me) (Nat.add_sub_of_le hMe))
    · exact False.elim (hno2 (eps - L1) (Nat.add_sub_of_le hL1))
    · exact False.elim (hno3 (eps - L2) (Nat.add_sub_of_le hL2))
    · exact False.elim (hno4 (Me - m) (Nat.add_sub_of_le hM))
    · exact False.elim (hno5 (m - 2 * eps - 1) (by omega))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro a b d U hPos hA hB2d
    have h12' := h12 a b d U
    simp only [wrapAllVars, notLtFormW, notLeFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_c, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h12'
    rcases h12' with hno1 | hno2 | hno3 | ⟨w, hw⟩
    · exact False.elim (hno1 (U - 1) (by omega))
    · exact False.elim (hno2 (16777216 * U - a) (Nat.add_sub_of_le hA))
    · exact False.elim (hno3 (U - (b + 2 * d)) (Nat.add_sub_of_le hB2d))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)

end ProtocolC.CompiledE11CommonCentreWindowChargeRW
