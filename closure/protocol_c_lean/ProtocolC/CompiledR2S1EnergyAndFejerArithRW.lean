/-
  Protocol C — R2 Bottleneck B (S1) Pure-Arithmetic Energy, Cover, Residue-Tree,
  Collision, Fejer, and D1-Envelope Core (`N1`–`N6`):
  Literal, `checkDomain`-Certified `TargetCalculus.RWProof` Construction with
  Proved Explicit Concrete `rwLen` Upper Bounds (Zero Proxy Gap, Pure `Init` + `ProtocolC.*`):

  Aligned with `b3d7ff44` (`tree3-d4-original-seed-rotation-cover.json`,
  `Tree3D4C1OriginalRotationCover.sourced`, SHA-256 `764174ca3495d4c8...`;
  `Tree3D4C1PhysicalGramCover.cover`, SHA-256 `656fcf13ca14f66f...`;
  `Tree3D4C9ActualStageBoundary.first_bad`, SHA-256 `9c36f32a3c112455...`).

  Compiles all 6 pure-arithmetic subtraction-free PA targets (`N1`–`N6`, 13 theorems)
  into ONE single closed, zero-shadowing `CertRW` / `RWProof` term
  (`certR2S1EnergyAndFejerArithFull`) sharing `D4AndE11BudgetInequalitiesRW.ringCtx`
  (discharged ONCE at the top):

    N1 (C1 PSD Rejection & Rotation-Cover Cleared-Denominator Scaling):
      1. `c1PsdIdentityForm`:
           `∀ t n w d, n = 32 * (t * t) → w = 7 * t → d = 32 * n →
              16 * (n * d + (12 * (n * n) + (w * w) * d)) + 17 * (n * n) =
              16 * ((2 * (5 * 43)) * ((w * n) * t))`
      2. `c1CoverDenomForm`:
           `∀ q B a b, B = q * q → 1 ≤ q → a < b → ((4 * B) * (4 * B)) * a < (16 * (B * B)) * b`
      3. `c1CoverLt2BForm`:
           `∀ B m g, m < 2 * B → 2 * B ≤ g → m < g`

    N2 (C5 Polynomial Radial Identity & Two-Stage Subtraction Monotonicity):
      4. `c5RadialIdentityForm`:
           `∀ b d x y r2, x * x + y * y = r2 →
              (d * d) * (x * x) + ((d + 2 * b) * (d + 2 * b)) * (y * y) =
              (d * d) * r2 + (4 * ((b + d) * b)) * (y * y)`
      5. `c5TwoStageMonoForm`:
           `∀ pA pB mA mB mNext, pA ≤ mA → pB ≤ mB → mA * mB ≤ mNext → pA * pB ≤ mNext`

    N3 (Balanced Residue Tree `3n - 1` Exponent & `2 + 4d` Depth Accounting):
      6. `n3ResidueExpMergeForm`:
           `∀ n1 n2 e1 e2, e1 + 1 = 3 * n1 → e2 + 1 = 3 * n2 → ((e1 + e2) + 1) + 1 = 3 * (n1 + n2)`
      7. `n3ResidueDepthStepForm`:
           `∀ d, (2 + 4 * d) + 4 = 2 + 4 * (d + 1)`

    N4 (C8 Six-Bit Collision Refutation & Fejer-vs-Cauchy-Schwarz Contradiction):
      8. `c8SixBitCollisionRefuteForm`:
           `∀ a y z, ¬(55 ≤ a ∧ a ≤ y + 18 ∧ y ≤ z + 10 ∧ z ≤ 9)`
      9. `c8FejerVsCauchyRefuteForm`:
           `∀ Z D, 1 ≤ D → 8 * Z ≤ D → 13 * D ≤ 24 * Z → False`

    N5 (C8 Fejer Small-Arc Lower Bound & Cleared-Denominator Scaling):
     10. `c8FejerArcSquareForm`:
           `∀ N A, 7 * N ≤ 8 * A → 49 * (N * N) ≤ 64 * (A * A)`
     11. `c8FejerHalfStrictForm`:
           `∀ N S, 1 ≤ N → 49 * N ≤ 64 * S → 32 * N < 64 * S`

    N6 (`energy-tail` Monotone Grid Stationarity & D1 Tail-to-`pairs` Envelope):
     12. `energyTailGridGapForm`:
           `∀ En Em Rn Rm Sn Sm g, En + Rn = Sn → Em + Rm = Sm → Rn ≤ Rm → Sm < Sn + g → Em < En + g`
     13. `d1TailToPairsForm`:
           `∀ B Pk Δ r d, (B * Pk) * Δ ≤ (r * Pk) * d + B → (B * Pk) * Δ ≤ ((8 * r) * Pk) * d + 2 * B`

  Pure Lean 4 (`Init` + `ProtocolC.*` ONLY — ZERO Mathlib, 100% kernel-checked,
  standard Lean axioms only, 100% computable).
-/
import ProtocolC.TargetCalculus
import ProtocolC.AlphaNormalizationNoShadow
import ProtocolC.AlphaNormProofLifting
import ProtocolC.RWProofCombinatorLibrary
import ProtocolC.Phase19DistinctnessAndPAAxiomsRW
import ProtocolC.PASemiringLawsRW
import ProtocolC.PAOrderAndInequalityLawsRW
import ProtocolC.D4AndE11BudgetInequalitiesRW
import ProtocolC.CompiledR2Phase27ErgodicAndBandsRW

namespace ProtocolC.CompiledR2S1EnergyAndFejerArithRW

set_option Elab.async false
set_option maxRecDepth 2048

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.PAOrderAndInequalityLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.CompiledR2Phase27ErgodicAndBandsRW

/-! ## Part 1: Compact Local Helpers Reusing `CompiledR2Phase27ErgodicAndBandsRW.RWB` -/

private theorem not_mem_termVars_of_gt {v : Nat} {t : Term} (h : maxVarTerm t < v) :
    v ∉ termVars t :=
  fun hm => by have := termVars_le_maxVarTerm hm; omega

private theorem not_mem_fv_leW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (leFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt hb h2

private theorem not_mem_fv_notLeW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (notLeFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt hb h2

private theorem not_mem_fv_ltW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (ltFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt hb h2

private theorem not_mem_fv_notLtW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (notLtFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt hb h2

private theorem not_mem_fv_neq {v : Nat} {a b : Term}
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (.neq a b) := by
  simp only [freeVarsNNF, List.mem_append]
  rintro (h1 | h2)
  · exact not_mem_termVars_of_gt ha h1
  · exact not_mem_termVars_of_gt hb h2

private theorem substTerm_binTerm_any (x : Nat) (s : Term) (n : Nat) :
    substTerm x s (binTerm n) = binTerm n :=
  substTerm_of_not_mem (by rw [termVars_binTerm]; simp)

/-- Pull `.eq s t` from depth-3 `φ1 :: φ2 :: φ3 :: .neq s t :: side`. -/
private def bLitHyp3 {φ1 φ2 φ3 : NNFForm} {s t : Term} {side : List NNFForm}
    (h1 : noShadowingNNF [] [] φ1 = true) (h2 : noShadowingNNF [] [] φ2 = true)
    (h3 : noShadowingNNF [] [] φ3 = true) (hside : noShadowSeq side) :
    RWB (.eq s t :: φ1 :: φ2 :: φ3 :: .neq s t :: side) :=
  bWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of h1
      (noShadowSeq_cons_of h2 (noShadowSeq_cons_of h3 (noShadowSeq_cons_of rfl hside)))))
    (bLitTaut (.eq s t) rfl)

/-- Two-sided multiplication congruence. -/
private def bMulCong {side : List NNFForm} (hside : noShadowSeq side) {a b c d : Term}
    (p1 : RWB (.eq a b :: side)) (p2 : RWB (.eq c d :: side)) :
    RWB (.eq (.mul a c) (.mul b d) :: side) :=
  bTrans hside (bMulCongL hside c p1) (bMulCongR hside b p2)

/-- `a + (b + c) = b + (a + c)`. -/
private def bAddLeftComm {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) :
    RWB (.eq (.add a (.add b c)) (.add b (.add a c)) :: side) :=
  bTrans hside (bSymm hside (bAddAssoc hside hr a b c ha hb))
    (bTrans hside (bAddCongL hside c (bAddComm hside hr a b ha))
      (bAddAssoc hside hr b a c hb ha))

/-- `(a + b) + (c + d) = (a + c) + (b + d)`. -/
private def bAdd4Mid {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c d : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hc : maxVarTerm c < 20) :
    RWB (.eq (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d)) :: side) :=
  bTrans hside (bAddAssoc hside hr a b (.add c d) ha hb)
    (bTrans hside (bAddCongR hside a (bAddLeftComm hside hr b c d hb hc))
      (bSymm hside (bAddAssoc hside hr a c (.add b d) ha hc)))

/-- `(a * b) * (c * d) = (a * c) * (b * d)`. -/
private def bMul4Mid {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c d : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hc : maxVarTerm c < 20) :
    RWB (.eq (.mul (.mul a b) (.mul c d)) (.mul (.mul a c) (.mul b d)) :: side) :=
  bTrans hside (bMulAssoc hside hr a b (.mul c d) ha hb)
    (bTrans hside (bMulCongR hside a (bMulLeftComm hside hr b c d hb hc))
      (bSymm hside (bMulAssoc hside hr a c (.mul b d) ha hc)))

/-- `2 * t = t + t`. -/
private def bMulTwoL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (ht : maxVarTerm t < 20) :
    RWB (.eq (.mul (.succ (.succ .zero)) t) (.add t t) :: side) :=
  bTrans hside (bMulComm hside hr (.succ (.succ .zero)) t (by decide))
    (bTrans hside (bMulSuccR hside t (.succ .zero))
      (bAddCongL hside t (bMulOneR hside hr t ht)))

/-- `binTerm 2 * t = t + t`. -/
private def bMulTwoBinL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (ht : maxVarTerm t < 20) :
    RWB (.eq (.mul (binTerm 2) t) (.add t t) :: side) :=
  bTrans hside (bMulCongL hside t (bMulOneR hside hr (.succ (.succ .zero)) (by decide)))
    (bMulTwoL hside hr t ht)

/-- Small-constant binary multiplication `binTerm a * binTerm b = binTerm (a * b)` (`1 ≤ a`). -/
private def bBinMulAux {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    (fuel a b : Nat) → 1 ≤ a → a < fuel →
    RWB (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side)
  | 0, _, _, _, hf => False.elim (by omega)
  | _ + 1, 0, _, ha, _ => False.elim (by omega)
  | _ + 1, 1, b, _, _ =>
    bCast (by rw [Nat.one_mul]; rfl) (bMulOneL hside hr (binTerm b))
  | fuel + 1, a + 2, b, _, hf =>
    let q := (a + 2) / 2
    let t2 : Term := .succ (.succ .zero)
    have hq1 : 1 ≤ q := by omega
    have hqf : q < fuel := by omega
    have hb20 : maxVarTerm (binTerm b) < 20 := by rw [maxVarTerm_binTerm]; omega
    have hq20 : maxVarTerm (binTerm q) < 20 := by rw [maxVarTerm_binTerm]; omega
    have hqb20 : maxVarTerm (binTerm (q * b)) < 20 := by rw [maxVarTerm_binTerm]; omega
    let pRec := bBinMulAux hside hr fuel q b hq1 hqf
    let pEven : RWB (.eq (.mul (.mul t2 (binTerm q)) (binTerm b)) (binTerm (q * b + q * b)) :: side) :=
      bTrans hside (bMulAssoc hside hr t2 (binTerm q) (binTerm b) (by decide) hq20)
        (bTrans hside (bMulCongR hside t2 pRec)
          (bTrans hside (bMulTwoL hside hr (binTerm (q * b)) hqb20)
            (bBinAdd hside hr (q * b) (q * b))))
    if hev : (a + 2) % 2 = 0 then
      have hmul : q * b + q * b = (a + 2) * b := by
        have h2q : 2 * q = a + 2 := by omega
        calc q * b + q * b = (q + q) * b := (Nat.add_mul q q b).symm
          _ = (2 * q) * b := by rw [Nat.two_mul]
          _ = (a + 2) * b := by rw [h2q]
      bCast (by
        congr 1
        have hA : binTerm (a + 2) = .mul t2 (binTerm q) := by
          rw [binTerm_step a, beq_iff_eq.mpr hev]; rfl
        rw [hA, hmul]) pEven
    else
      have hne : ((a + 2) % 2 == 0) = false := beq_false_of_ne hev
      have h2q1 : 2 * q + 1 = a + 2 := by omega
      have hmul : (q * b + q * b) + b = (a + 2) * b := by
        calc (q * b + q * b) + b = (2 * q) * b + b := by rw [← Nat.add_mul, Nat.two_mul]
          _ = (2 * q + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
          _ = (a + 2) * b := by rw [h2q1]
      let pOdd : RWB (.eq (.mul (.succ (.mul t2 (binTerm q))) (binTerm b))
                          (binTerm ((q * b + q * b) + b)) :: side) :=
        bTrans hside (bMulComm hside hr (.succ (.mul t2 (binTerm q))) (binTerm b)
            (by simp [maxVarTerm, t2, maxVarTerm_binTerm]))
          (bTrans hside (bMulSuccR hside (binTerm b) (.mul t2 (binTerm q)))
            (bTrans hside (bAddCongL hside (binTerm b)
                (bTrans hside (bMulComm hside hr (binTerm b) (.mul t2 (binTerm q)) hb20) pEven))
              (bBinAdd hside hr (q * b + q * b) b)))
      bCast (by
        congr 1
        have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm q)) := by
          rw [binTerm_step a, hne]; rfl
        rw [hA, hmul]) pOdd

private def bBinMul {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Nat) (ha : 1 ≤ a) :
    RWB (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side) :=
  bBinMulAux hside hr (a + 1) a b ha (Nat.lt_succ_self a)

/-- From `1 + w1 = a` and `1 + w2 = b`, derive `1 + (w2 + w1 * b) = a * b`. -/
private def bPosMulPosLocal {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a b w1 w2 : Term} (hw1 : maxVarTerm w1 < 20) (hb : maxVarTerm b < 20) (hw2 : maxVarTerm w2 < 20)
    (pa : RWB (.eq (.add (.succ .zero) w1) a :: side))
    (pb : RWB (.eq (.add (.succ .zero) w2) b :: side)) :
    RWB (.eq (.add (.succ .zero) (.add w2 (.mul w1 b))) (.mul a b) :: side) :=
  let p1 := bSymm hside (bAddAssoc hside hr (.succ .zero) w2 (.mul w1 b) (by decide) hw2)
  let p2 := bAddCongL hside (.mul w1 b) pb
  let p3 := bAddCongL hside (.mul w1 b) (bSymm hside (bMulOneL hside hr b))
  let p4 := bSymm hside (bMulRDist hside hr (.succ .zero) w1 b (by decide) hw1 hb)
  let p5 := bMulCongL hside b pa
  bTrans hside p1 (bTrans hside p2 (bTrans hside p3 (bTrans hside p4 p5)))

/-- From `1 + k = ps` and `a + S(d) = b`, derive `ps * a + S(ps * d + k) = ps * b`. -/
private def bStrictScaleEqLocal {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {ps a b k d : Term} (hps : maxVarTerm ps < 20) (ha : maxVarTerm a < 20)
    (pPs : RWB (.eq (.add (.succ .zero) k) ps :: side))
    (pLt : RWB (.eq (.add a (.succ d)) b :: side)) :
    RWB (.eq (.add (.mul ps a) (.succ (.add (.mul ps d) k))) (.mul ps b) :: side) :=
  let pSkEqPs : RWB (.eq (.succ k) ps :: side) :=
    bTrans hside (bSuccCong hside (bSymm hside (bAddZeroL hside hr k)))
      (bTrans hside (bSymm hside (bAddSuccL hside hr .zero k (by decide))) pPs)
  let pS : RWB (.eq (.succ (.add (.mul ps d) k)) (.mul ps (.succ d)) :: side) :=
    bTrans hside (bSymm hside (bAddSuccR hside (.mul ps d) k))
      (bTrans hside (bAddCongR hside (.mul ps d) pSkEqPs)
        (bSymm hside (bMulSuccR hside ps d)))
  bTrans hside (bAddCongR hside (.mul ps a) pS)
    (bTrans hside (bSymm hside (bMulLDist hside hr ps a (.succ d) hps ha))
      (bMulCongR hside ps pLt))

/-- From `a + w1 = b` and `c + w2 = d`, derive `a * c + (a * w2 + w1 * d) = b * d`. -/
private def bLeMulLeEq {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a b c d w1 w2 : Term} (ha : maxVarTerm a < 20) (hc : maxVarTerm c < 20)
    (hw1 : maxVarTerm w1 < 20) (hw2 : maxVarTerm w2 < 20) (hd : maxVarTerm d < 20)
    (p1 : RWB (.eq (.add a w1) b :: side))
    (p2 : RWB (.eq (.add c w2) d :: side)) :
    RWB (.eq (.add (.mul a c) (.add (.mul a w2) (.mul w1 d))) (.mul b d) :: side) :=
  have hac : maxVarTerm (.mul a c) < 20 := by simp [maxVarTerm]; omega
  have haw2 : maxVarTerm (.mul a w2) < 20 := by simp [maxVarTerm]; omega
  let s1 := bSymm hside (bAddAssoc hside hr (.mul a c) (.mul a w2) (.mul w1 d) hac haw2)
  let s2 := bAddCongL hside (.mul w1 d) (bSymm hside (bMulLDist hside hr a c w2 ha hc))
  let s3 := bAddCongL hside (.mul w1 d) (bMulCongR hside a p2)
  let s4 := bSymm hside (bMulRDist hside hr a w1 d ha hw1 hd)
  let s5 := bMulCongL hside d p1
  bTrans hside s1 (bTrans hside s2 (bTrans hside s3 (bTrans hside s4 s5)))

/-! ## Part 2: N1 — C1 Integer PSD Rejection & Rotation-Cover Cleared-Denominator Inequalities -/

/-! ### Theorem 1 (N1a): C1 Integer Gram PSD Rejection Identity (`16(nd + 12n^2 + w^2 d) + 17n^2 = 16(430 wnt)`) -/

/-- `∀ t n w d, n = 32 * (t * t) → w = 7 * t → d = 32 * n →
       16 * (n * d + (12 * (n * n) + (w * w) * d)) + 17 * (n * n) =
       16 * ((2 * (5 * 43)) * ((w * n) * t))`. -/
def c1PsdIdentityForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (.neq (.var 1) (.mul (binTerm 32) (.mul (.var 0) (.var 0))))
      (.or (.neq (.var 2) (.mul (binTerm 7) (.var 0)))
        (.or (.neq (.var 3) (.mul (binTerm 32) (.var 1)))
             (.eq (.add (.mul (binTerm 16)
                          (.add (.mul (.var 1) (.var 3))
                            (.add (.mul (binTerm 12) (.mul (.var 1) (.var 1)))
                                  (.mul (.mul (.var 2) (.var 2)) (.var 3)))))
                        (.mul (binTerm 17) (.mul (.var 1) (.var 1))))
                  (.mul (binTerm 16)
                    (.mul (.mul (binTerm 2) (.mul (binTerm 5) (binTerm 43)))
                          (.mul (.mul (.var 2) (.var 1)) (.var 0)))))))))))

/-- Small-constant scalar lemma inside `ringCtx`:
    `16 * (32 + (12 + 49)) + 17 = (7 * 5) * 43` (every `binTerm` ≤ 56!). -/
private def bC1Scalar1505 {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    RWB (.eq (.add (.mul (binTerm 16) (.add (binTerm 32) (.add (binTerm 12) (binTerm 49)))) (binTerm 17))
             (.mul (.mul (binTerm 7) (binTerm 5)) (binTerm 43)) :: side) :=
  have hb : ∀ k : Nat, maxVarTerm (binTerm k) < 20 := fun k => by rw [maxVarTerm_binTerm]; omega
  let p49 : RWB (.eq (binTerm 49) (.add (binTerm 6) (binTerm 43)) :: side) :=
    bSymm hside (bBinAdd hside hr 6 43)
  let p93 : RWB (.eq (.add (binTerm 32) (.add (binTerm 12) (binTerm 49)))
                     (.add (.add (binTerm 43) (binTerm 7)) (binTerm 43)) :: side) :=
    bTrans hside (bAddCongR hside (binTerm 32)
        (bTrans hside (bAddCongR hside (binTerm 12) p49)
          (bTrans hside (bSymm hside (bAddAssoc hside hr (binTerm 12) (binTerm 6) (binTerm 43) (hb 12) (hb 6)))
            (bAddCongL hside (binTerm 43) (bBinAdd hside hr 12 6)))))
      (bTrans hside (bSymm hside (bAddAssoc hside hr (binTerm 32) (binTerm 18) (binTerm 43) (hb 32) (hb 18)))
        (bAddCongL hside (binTerm 43)
          (bTrans hside (bBinAdd hside hr 32 18) (bSymm hside (bBinAdd hside hr 43 7)))))
  let p16x7 : RWB (.eq (.mul (binTerm 16) (binTerm 7)) (binTerm 112) :: side) :=
    bTrans hside (bMulComm hside hr (binTerm 16) (binTerm 7) (hb 16))
      (bBinMul hside hr 7 16 (by decide))
  let p129 : RWB (.eq (.add (.mul (binTerm 16) (binTerm 7)) (binTerm 17))
                      (.mul (binTerm 3) (binTerm 43)) :: side) :=
    bTrans hside (bAddCongL hside (binTerm 17) p16x7)
      (bTrans hside (bBinAdd hside hr 112 17)
        (bSymm hside (bBinMul hside hr 3 43 (by decide))))
  let pDist := bTrans hside (bAddCongL hside (binTerm 17) (bMulCongR hside (binTerm 16) p93))
    (bTrans hside (bAddCongL hside (binTerm 17)
        (bTrans hside (bMulLDist hside hr (binTerm 16) (.add (binTerm 43) (binTerm 7)) (binTerm 43)
            (hb 16) (by simp [maxVarTerm, maxVarTerm_binTerm]))
          (bAddCongL hside (.mul (binTerm 16) (binTerm 43))
            (bMulLDist hside hr (binTerm 16) (binTerm 43) (binTerm 7) (hb 16) (hb 43)))))
      (bTrans hside (bAddCongL hside (binTerm 17)
          (bAddAssoc hside hr (.mul (binTerm 16) (binTerm 43)) (.mul (binTerm 16) (binTerm 7)) (.mul (binTerm 16) (binTerm 43))
            (by simp [maxVarTerm, maxVarTerm_binTerm]) (by simp [maxVarTerm, maxVarTerm_binTerm])))
        (bTrans hside (bAddAssoc hside hr (.mul (binTerm 16) (binTerm 43))
            (.add (.mul (binTerm 16) (binTerm 7)) (.mul (binTerm 16) (binTerm 43))) (binTerm 17)
            (by simp [maxVarTerm, maxVarTerm_binTerm]) (by simp [maxVarTerm, maxVarTerm_binTerm]))
          (bAddCongR hside (.mul (binTerm 16) (binTerm 43))
            (bTrans hside (bAddAssoc hside hr (.mul (binTerm 16) (binTerm 7)) (.mul (binTerm 16) (binTerm 43)) (binTerm 17)
                (by simp [maxVarTerm, maxVarTerm_binTerm]) (by simp [maxVarTerm, maxVarTerm_binTerm]))
              (bTrans hside (bAddCongR hside (.mul (binTerm 16) (binTerm 7))
                  (bAddComm hside hr (.mul (binTerm 16) (binTerm 43)) (binTerm 17)
                    (by simp [maxVarTerm, maxVarTerm_binTerm])))
                (bTrans hside (bSymm hside (bAddAssoc hside hr (.mul (binTerm 16) (binTerm 7)) (binTerm 17)
                    (.mul (binTerm 16) (binTerm 43)) (by simp [maxVarTerm, maxVarTerm_binTerm]) (hb 17)))
                  (bAddCongL hside (.mul (binTerm 16) (binTerm 43)) p129))))))))
  bTrans hside pDist
    (bTrans hside (bAddCongR hside (.mul (binTerm 16) (binTerm 43))
        (bTrans hside (bSymm hside (bMulRDist hside hr (binTerm 3) (binTerm 16) (binTerm 43) (hb 3) (hb 16) (hb 43)))
          (bMulCongL hside (binTerm 43) (bBinAdd hside hr 3 16))))
      (bTrans hside (bSymm hside (bMulRDist hside hr (binTerm 16) (binTerm 19) (binTerm 43) (hb 16) (hb 19) (hb 43)))
        (bMulCongL hside (binTerm 43)
          (bTrans hside (bBinAdd hside hr 16 19) (bSymm hside (bBinMul hside hr 7 5 (by decide)))))))

def bC1PsdIdentityInRing : RWB (c1PsdIdentityForm :: ringCtx) :=
  let t : Term := .var 0
  let n : Term := .var 1
  let w : Term := .var 2
  let d : Term := .var 3
  let t2 : Term := .mul t t
  let nn : Term := .mul n n
  let t5x43 : Term := .mul (binTerm 5) (binTerm 43)
  let hN : NNFForm := .neq n (.mul (binTerm 32) t2)
  let hW : NNFForm := .neq w (.mul (binTerm 7) t)
  let hD : NNFForm := .neq d (.mul (binTerm 32) n)
  let side : List NNFForm := hD :: hW :: hN :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  have hb : ∀ k : Nat, maxVarTerm (binTerm k) < 20 := fun k => by rw [maxVarTerm_binTerm]; omega
  have h5x43 : maxVarTerm t5x43 < 20 := by simp [maxVarTerm, t5x43, maxVarTerm_binTerm]
  let pN : RWB (.eq n (.mul (binTerm 32) t2) :: side) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let pW : RWB (.eq w (.mul (binTerm 7) t) :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pD : RWB (.eq d (.mul (binTerm 32) n) :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  -- 1. `n * d = 32 * (n * n)`
  let pND : RWB (.eq (.mul n d) (.mul (binTerm 32) nn) :: side) :=
    bTrans hside (bMulCongR hside n pD)
      (bMulLeftComm hside hr n (binTerm 32) n (by decide) (hb 32))
  -- 2. `(w * w) * d = 49 * (n * n)`
  let pWW : RWB (.eq (.mul w w) (.mul (binTerm 49) t2) :: side) :=
    bTrans hside (bMulCong hside pW pW)
      (bTrans hside (bMul4Mid hside hr (binTerm 7) t (binTerm 7) t (hb 7) (by decide) (hb 7))
        (bMulCongL hside t2 (bBinMul hside hr 7 7 (by decide))))
  let pWWD : RWB (.eq (.mul (.mul w w) d) (.mul (binTerm 49) nn) :: side) :=
    bTrans hside (bMulCong hside pWW pD)
      (bTrans hside (bMulAssoc hside hr (binTerm 49) t2 (.mul (binTerm 32) n) (hb 49) (by decide))
        (bMulCongR hside (binTerm 49)
          (bTrans hside (bMulLeftComm hside hr t2 (binTerm 32) n (by decide) (hb 32))
            (bTrans hside (bSymm hside (bMulAssoc hside hr (binTerm 32) t2 n (hb 32) (by decide)))
              (bMulCongL hside n (bSymm hside pN))))))
  -- 3. LHS `= ((7 * 5) * 43) * (n * n)`
  let pLHS : RWB (.eq (.add (.mul (binTerm 16)
                              (.add (.mul n d) (.add (.mul (binTerm 12) nn) (.mul (.mul w w) d))))
                            (.mul (binTerm 17) nn))
                      (.mul (.mul (.mul (binTerm 7) (binTerm 5)) (binTerm 43)) nn) :: side) :=
    bTrans hside
      (bAddCongL hside (.mul (binTerm 17) nn)
        (bMulCongR hside (binTerm 16)
          (bTrans hside (bAddCong hside pND
              (bTrans hside (bAddCongR hside (.mul (binTerm 12) nn) pWWD)
                (bSymm hside (bMulRDist hside hr (binTerm 12) (binTerm 49) nn (hb 12) (hb 49) (by decide)))))
            (bSymm hside (bMulRDist hside hr (binTerm 32) (.add (binTerm 12) (binTerm 49)) nn
              (hb 32) (by simp [maxVarTerm, maxVarTerm_binTerm]) (by decide))))))
      (bTrans hside
        (bAddCongL hside (.mul (binTerm 17) nn)
          (bSymm hside (bMulAssoc hside hr (binTerm 16) (.add (binTerm 32) (.add (binTerm 12) (binTerm 49))) nn
            (hb 16) (by simp [maxVarTerm, maxVarTerm_binTerm]))))
        (bTrans hside (bSymm hside (bMulRDist hside hr
            (.mul (binTerm 16) (.add (binTerm 32) (.add (binTerm 12) (binTerm 49))))
            (binTerm 17) nn (by simp [maxVarTerm, maxVarTerm_binTerm]) (hb 17) (by decide)))
          (bMulCongL hside nn (bC1Scalar1505 hside hr))))
  -- 4. RHS `= ((7 * 5) * 43) * (n * n)` in 4 clean steps
  let pWNT : RWB (.eq (.mul (.mul w n) t) (.mul (binTerm 7) (.mul t2 n)) :: side) :=
    bTrans hside (bMulCongL hside t (bMulCongL hside n pW))
      (bTrans hside (bMulCongL hside t (bMulAssoc hside hr (binTerm 7) t n (hb 7) (by decide)))
        (bTrans hside (bMulAssoc hside hr (binTerm 7) (.mul t n) t (hb 7) (by decide))
          (bMulCongR hside (binTerm 7)
            (bTrans hside (bMulAssoc hside hr t n t (by decide) (by decide))
              (bTrans hside (bMulCongR hside t (bMulComm hside hr n t (by decide)))
                (bSymm hside (bMulAssoc hside hr t t n (by decide) (by decide))))))))
  let p16x2 : RWB (.eq (.mul (binTerm 16) (binTerm 2)) (binTerm 32) :: side) :=
    bTrans hside (bMulComm hside hr (binTerm 16) (binTerm 2) (hb 16))
      (bBinMul hside hr 2 16 (by decide))
  let pLeftCoeff : RWB (.eq (.mul t5x43 (binTerm 7)) (.mul (.mul (binTerm 7) (binTerm 5)) (binTerm 43)) :: side) :=
    bTrans hside (bMulComm hside hr t5x43 (binTerm 7) h5x43)
      (bSymm hside (bMulAssoc hside hr (binTerm 7) (binTerm 5) (binTerm 43) (hb 7) (hb 5)))
  let pRightNN : RWB (.eq (.mul (binTerm 32) (.mul t2 n)) nn :: side) :=
    bTrans hside (bSymm hside (bMulAssoc hside hr (binTerm 32) t2 n (hb 32) (by decide)))
      (bMulCongL hside n (bSymm hside pN))
  let pRHS : RWB (.eq (.mul (binTerm 16) (.mul (.mul (binTerm 2) t5x43) (.mul (.mul w n) t)))
                      (.mul (.mul (.mul (binTerm 7) (binTerm 5)) (binTerm 43)) nn) :: side) :=
    bTrans hside (bMulCongR hside (binTerm 16) (bMulCongR hside (.mul (binTerm 2) t5x43) pWNT))
      (bTrans hside (bSymm hside (bMulAssoc hside hr (binTerm 16) (.mul (binTerm 2) t5x43)
          (.mul (binTerm 7) (.mul t2 n)) (hb 16) (by simp [maxVarTerm, t5x43, maxVarTerm_binTerm])))
        (bTrans hside (bMulCongL hside (.mul (binTerm 7) (.mul t2 n))
            (bTrans hside (bSymm hside (bMulAssoc hside hr (binTerm 16) (binTerm 2) t5x43 (hb 16) (hb 2)))
              (bTrans hside (bMulCongL hside t5x43 p16x2) (bMulComm hside hr (binTerm 32) t5x43 (hb 32)))))
          (bTrans hside (bMul4Mid hside hr t5x43 (binTerm 32) (binTerm 7) (.mul t2 n) h5x43 (hb 32) (hb 7))
            (bMulCong hside pLeftCoeff pRightNN))))
  let pEq := bTrans hside pLHS (bSymm hside pRHS)
  let pOr3 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
    (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pEq)
  let pOr2 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
    (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr3)
  let pOr1 := bPackOr2 rfl rfl noShadowSeq_ringCtx
    (bSwap2 rfl rfl noShadowSeq_ringCtx pOr2)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl pOr1)))

theorem bC1PsdIdentityInRing_bound_lt : bC1PsdIdentityInRing.bound < 2 ^ 24 := by decide

/-! ### Theorem 2 (N1b): C1 Rotation-Cover `(4B)^2 = 16 B^2` Strict Scaling (`B = q^2`) -/

/-- `∀ q B a b, B = q * q → 1 ≤ q → a < b → ((4 * B) * (4 * B)) * a < (16 * (B * B)) * b`. -/
def c1CoverDenomForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (.neq (.var 1) (.mul (.var 0) (.var 0)))
      (.or (notLeFormW 10 (.succ .zero) (.var 0))
        (.or (notLtFormW 11 (.var 2) (.var 3))
             (ltFormW 12 (.mul (.mul (.mul (binTerm 4) (.var 1)) (.mul (binTerm 4) (.var 1))) (.var 2))
                         (.mul (.mul (binTerm 16) (.mul (.var 1) (.var 1))) (.var 3)))))))))

def bC1CoverDenomInRing : RWB (c1CoverDenomForm :: ringCtx) :=
  let q : Term := .var 0
  let B : Term := .var 1
  let a : Term := .var 2
  let b : Term := .var 3
  let w0 : Term := .var 10
  let w1 : Term := .var 11
  let hB : NNFForm := .neq B (.mul q q)
  let hq : NNFForm := .neq (.add (.succ .zero) w0) q
  let hlt : NNFForm := .neq (.add a (.succ w1)) b
  let side : List NNFForm := hlt :: hq :: hB :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  have hb4 : maxVarTerm (binTerm 4) < 20 := by rw [maxVarTerm_binTerm]; omega
  have hb15 : maxVarTerm (binTerm 15) < 20 := by rw [maxVarTerm_binTerm]; omega
  let pBeq : RWB (.eq B (.mul q q) :: side) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let pQ1 : RWB (.eq (.add (.succ .zero) w0) q :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pLt : RWB (.eq (.add a (.succ w1)) b :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let wB : Term := .add w0 (.mul w0 q)
  let pB1 : RWB (.eq (.add (.succ .zero) wB) B :: side) :=
    bTrans hside (bPosMulPosLocal hside hr (by decide) (by decide) (by decide) pQ1 pQ1)
      (bSymm hside pBeq)
  let wBB : Term := .add wB (.mul wB B)
  let pBB1 : RWB (.eq (.add (.succ .zero) wBB) (.mul B B) :: side) :=
    bPosMulPosLocal hside hr (by decide) (by decide) (by decide) pB1 pB1
  let p16One : RWB (.eq (.add (.succ .zero) (binTerm 15)) (binTerm 16) :: side) :=
    bBinAdd hside hr 1 15
  let w16BB : Term := .add wBB (.mul (binTerm 15) (.mul B B))
  let D : Term := .mul (binTerm 16) (.mul B B)
  let pD1 : RWB (.eq (.add (.succ .zero) w16BB) D :: side) :=
    bPosMulPosLocal hside hr hb15 (by decide) (by decide) p16One pBB1
  have hD20 : maxVarTerm D < 20 := by simp [maxVarTerm, D, B, maxVarTerm_binTerm]
  let wOut : Term := .add (.mul D w1) w16BB
  let pScaled : RWB (.eq (.add (.mul D a) (.succ wOut)) (.mul D b) :: side) :=
    bStrictScaleEqLocal hside hr hD20 (by decide) pD1 pLt
  let L4 : Term := .mul (.mul (binTerm 4) B) (.mul (binTerm 4) B)
  let pL4D : RWB (.eq L4 D :: side) :=
    bTrans hside (bMul4Mid hside hr (binTerm 4) B (binTerm 4) B hb4 (by decide) hb4)
      (bMulCongL hside (.mul B B) (bBinMul hside hr 4 4 (by decide)))
  let pEq : RWB (.eq (.add (.mul L4 a) (.succ wOut)) (.mul D b) :: side) :=
    bTrans hside (bAddCongL hside (.succ wOut) (bMulCongL hside a pL4D)) pScaled
  let gGoal := ltFormW 12 (.mul L4 a) (.mul D b)
  let pSub : RWB (substNNF 12 wOut (.eq (.add (.mul L4 a) (.succ (.var 12))) (.mul D b)) :: side) :=
    bCast (by simp [substNNF, substTerm, L4, D, B, a, b, wOut, substTerm_binTerm_any]) pEq
  let pEx : RWB (gGoal :: side) :=
    bExNum 12 (.eq (.add (.mul L4 a) (.succ (.var 12))) (.mul D b)) wOut rfl rfl hside pSub
  let s11 := gGoal :: hq :: hB :: ringCtx
  have hs11 : noShadowSeq s11 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll11 : RWB (notLtFormW 11 a b :: s11) :=
    bAllNum 11 hlt 11 (freeForTermNNF_self 11 hlt)
      (fun f hf => by
        simp only [s11, List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | hrc
        · exact not_mem_fv_ltW (by decide)
            (by simp [maxVarTerm, L4, B, a, maxVarTerm_binTerm])
            (by simp [maxVarTerm, D, B, b, maxVarTerm_binTerm])
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 11)
      (by simp [hlt, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pEx))
  let g11 := NNFForm.or (notLtFormW 11 a b) gGoal
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll11
  let s10 := g11 :: hB :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll10 : RWB (notLeFormW 10 (.succ .zero) q :: s10) :=
    bAllNum 10 hq 10 (freeForTermNNF_self 10 hq)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · simp only [g11, freeVarsNNF, List.mem_append]
          rintro (h1 | h2)
          · exact not_mem_fv_notLtW (by decide) (by decide) (by decide) h1
          · exact not_mem_fv_ltW (by decide)
              (by simp [maxVarTerm, L4, B, a, maxVarTerm_binTerm])
              (by simp [maxVarTerm, D, B, b, maxVarTerm_binTerm]) h2
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [hq, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr11))
  let pOr10 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll10
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pOr10)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl pBody)))

theorem bC1CoverDenomInRing_bound_lt : bC1CoverDenomInRing.bound < 2 ^ 21 := by decide

/-! ### Theorem 3 (N1c): C1 Rotation-Cover `< 2 * B` Transitivity (`m < 2B → 2B ≤ g → m < g`) -/

/-- `∀ B m g, m < 2 * B → 2 * B ≤ g → m < g`. -/
def c1CoverLt2BForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLtFormW 10 (.var 1) (.mul (binTerm 2) (.var 0)))
      (.or (notLeFormW 11 (.mul (binTerm 2) (.var 0)) (.var 2))
           (ltFormW 12 (.var 1) (.var 2))))))

def bC1CoverLt2BInRing : RWB (c1CoverLt2BForm :: ringCtx) :=
  let B : Term := .var 0
  let m : Term := .var 1
  let g : Term := .var 2
  let t2B : Term := .mul (binTerm 2) B
  let w0 : Term := .var 10
  let w1 : Term := .var 11
  let h0 : NNFForm := .neq (.add m (.succ w0)) t2B
  let h1 : NNFForm := .neq (.add t2B w1) g
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let pEq : RWB (.eq (.add m (.succ (.add w0 w1))) g :: side) :=
    bTrans hside (bAddCongR hside m (bSymm hside (bAddSuccL hside hr w0 w1 (by decide))))
      (bTrans hside (bSymm hside (bAddAssoc hside hr m (.succ w0) w1 (by decide) (by decide)))
        (bTrans hside (bAddCongL hside w1 (bLitHyp1 rfl noShadowSeq_ringCtx))
          (bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))))
  let gGoal := ltFormW 12 m g
  let pSub : RWB (substNNF 12 (.add w0 w1) (.eq (.add m (.succ (.var 12))) g) :: side) :=
    bCast (by simp [substNNF, substTerm, m, g, w0, w1]) pEq
  let pEx := bExNum 12 (.eq (.add m (.succ (.var 12))) g) (.add w0 w1) rfl rfl hside pSub
  let s11 := gGoal :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 t2B g :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun f hf => by
        simp only [s11, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · exact not_mem_fv_ltW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by simp [maxVarTerm, t2B, B, maxVarTerm_binTerm])
        · exact ringCtx_freeVars_nil f hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let g11 := NNFForm.or (notLeFormW 11 t2B g) gGoal
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLtFormW 10 m t2B :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · simp only [g11, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide)
              (by simp [maxVarTerm, t2B, B, maxVarTerm_binTerm]) (by decide) ha
          · exact not_mem_fv_ltW (by decide) (by decide) (by decide) hb
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bC1CoverLt2BInRing_bound_lt : bC1CoverLt2BInRing.bound < 2 ^ 18 := by decide

/-! ## Part 3: N2 — C5 Polynomial Radial Identity & Two-Stage Subtraction Monotonicity -/

/-! ### Theorem 4 (N2a): C5 Scaled Radial Circle Identity (`(A-B)^2 x^2 + (A+B)^2 y^2 = (A-B)^2 r^2 + 4AB y^2`) -/

/-- `∀ b d x y r2, x * x + y * y = r2 →
       (d * d) * (x * x) + ((d + 2 * b) * (d + 2 * b)) * (y * y) =
       (d * d) * r2 + (4 * ((b + d) * b)) * (y * y)`. -/
def c5RadialIdentityForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4
    (.or (.neq (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.var 4))
         (.eq (.add (.mul (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2)))
                    (.mul (.mul (.add (.var 1) (.mul (binTerm 2) (.var 0)))
                                (.add (.var 1) (.mul (binTerm 2) (.var 0))))
                          (.mul (.var 3) (.var 3))))
              (.add (.mul (.mul (.var 1) (.var 1)) (.var 4))
                    (.mul (.mul (binTerm 4) (.mul (.add (.var 0) (.var 1)) (.var 0)))
                          (.mul (.var 3) (.var 3))))))))))

def bC5RadialIdentityInRing : RWB (c5RadialIdentityForm :: ringCtx) :=
  let b : Term := .var 0
  let d : Term := .var 1
  let x : Term := .var 2
  let y : Term := .var 3
  let r2 : Term := .var 4
  let x2 : Term := .mul x x
  let y2 : Term := .mul y y
  let d2 : Term := .mul d d
  let tb : Term := .mul (binTerm 2) b
  let S  : Term := .add d tb
  let Q  : Term := .mul (binTerm 4) (.mul (.add b d) b)
  let hyp : NNFForm := .neq (.add x2 y2) r2
  let side : List NNFForm := hyp :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  have hb2 : maxVarTerm (binTerm 2) < 20 := by rw [maxVarTerm_binTerm]; omega
  have hb4 : maxVarTerm (binTerm 4) < 20 := by rw [maxVarTerm_binTerm]; omega
  have htb : maxVarTerm tb < 20 := by simp [maxVarTerm, tb, b, maxVarTerm_binTerm]
  have hS  : maxVarTerm S < 20 := by simp [maxVarTerm, S, d, tb, b, maxVarTerm_binTerm]
  have hdt : maxVarTerm (.mul d tb) < 20 := by simp [maxVarTerm, d, tb, b, maxVarTerm_binTerm]
  have htd : maxVarTerm (.mul tb d) < 20 := by simp [maxVarTerm, d, tb, b, maxVarTerm_binTerm]
  have hQ  : maxVarTerm Q < 20 := by simp [maxVarTerm, Q, b, d, maxVarTerm_binTerm]
  let pCross : RWB (.eq (.add (.mul d tb) (.mul tb d)) (.mul (binTerm 4) (.mul d b)) :: side) :=
    bTrans hside (bAddCongL hside (.mul tb d) (bMulComm hside hr d tb (by decide)))
      (bTrans hside (bSymm hside (bMulTwoBinL hside hr (.mul tb d) htd))
        (bTrans hside (bSymm hside (bMulAssoc hside hr (binTerm 2) tb d hb2 htb))
          (bTrans hside (bMulCongL hside d
              (bTrans hside (bSymm hside (bMulAssoc hside hr (binTerm 2) (binTerm 2) b hb2 hb2))
                (bMulCongL hside b (bBinMul hside hr 2 2 (by decide)))))
            (bTrans hside (bMulAssoc hside hr (binTerm 4) b d hb4 (by decide))
              (bMulCongR hside (binTerm 4) (bMulComm hside hr b d (by decide)))))))
  let pSqB : RWB (.eq (.mul tb tb) (.mul (binTerm 4) (.mul b b)) :: side) :=
    bTrans hside (bMul4Mid hside hr (binTerm 2) b (binTerm 2) b hb2 (by decide) hb2)
      (bMulCongL hside (.mul b b) (bBinMul hside hr 2 2 (by decide)))
  let pTail : RWB (.eq (.add (.add (.mul d tb) (.mul tb d)) (.mul tb tb)) Q :: side) :=
    bTrans hside (bAddCong hside pCross pSqB)
      (bTrans hside (bSymm hside (bMulLDist hside hr (binTerm 4) (.mul d b) (.mul b b) hb4 (by decide)))
        (bMulCongR hside (binTerm 4)
          (bTrans hside (bAddComm hside hr (.mul d b) (.mul b b) (by decide))
            (bSymm hside (bMulRDist hside hr b d b (by decide) (by decide) (by decide))))))
  let pSS : RWB (.eq (.mul S S) (.add d2 Q) :: side) :=
    bTrans hside (bMulRDist hside hr d tb S (by decide) htb hS)
      (bTrans hside (bAddCong hside (bMulLDist hside hr d d tb (by decide) (by decide))
          (bMulLDist hside hr tb d tb htb (by decide)))
        (bTrans hside (bAddAssoc hside hr d2 (.mul d tb) (.add (.mul tb d) (.mul tb tb)) (by decide) hdt)
          (bAddCongR hside d2
            (bTrans hside (bSymm hside (bAddAssoc hside hr (.mul d tb) (.mul tb d) (.mul tb tb) hdt htd))
              pTail))))
  let pEq := bTrans hside
    (bAddCongR hside (.mul d2 x2)
      (bTrans hside (bMulCongL hside y2 pSS)
        (bMulRDist hside hr d2 Q y2 (by decide) hQ (by decide))))
    (bTrans hside (bSymm hside (bAddAssoc hside hr (.mul d2 x2) (.mul d2 y2) (.mul Q y2) (by decide) (by decide)))
      (bAddCongL hside (.mul Q y2)
        (bTrans hside (bSymm hside (bMulLDist hside hr d2 x2 y2 (by decide) (by decide)))
          (bMulCongR hside d2 (bLitHyp0 noShadowSeq_ringCtx)))))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pEq)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl pBody))))

theorem bC5RadialIdentityInRing_bound_lt : bC5RadialIdentityInRing.bound < 2 ^ 21 := by decide

/-! ### Theorem 5 (N2b): C5 Two-Stage Subtraction Monotonicity (`pA ≤ mA → pB ≤ mB → mA*mB ≤ mNext → pA*pB ≤ mNext`) -/

/-- `∀ pA pB mA mB mNext, pA ≤ mA → pB ≤ mB → mA * mB ≤ mNext → pA * pB ≤ mNext`. -/
def c5TwoStageMonoForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4
    (.or (notLeFormW 10 (.var 0) (.var 2))
      (.or (notLeFormW 11 (.var 1) (.var 3))
        (.or (notLeFormW 12 (.mul (.var 2) (.var 3)) (.var 4))
             (leFormW 13 (.mul (.var 0) (.var 1)) (.var 4)))))))))

def bC5TwoStageMonoInRing : RWB (c5TwoStageMonoForm :: ringCtx) :=
  let pA : Term := .var 0
  let pB : Term := .var 1
  let mA : Term := .var 2
  let mB : Term := .var 3
  let mN : Term := .var 4
  let w0 : Term := .var 10
  let w1 : Term := .var 11
  let w2 : Term := .var 12
  let h0 : NNFForm := .neq (.add pA w0) mA
  let h1 : NNFForm := .neq (.add pB w1) mB
  let h2 : NNFForm := .neq (.add (.mul mA mB) w2) mN
  let side : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let p0 : RWB (.eq (.add pA w0) mA :: side) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add pB w1) mB :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p2 : RWB (.eq (.add (.mul mA mB) w2) mN :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let wM : Term := .add (.mul pA w1) (.mul w0 mB)
  let pMul : RWB (.eq (.add (.mul pA pB) wM) (.mul mA mB) :: side) :=
    bLeMulLeEq hside hr (by decide) (by decide) (by decide) (by decide) (by decide) p0 p1
  let wOut : Term := .add wM w2
  let pEq : RWB (.eq (.add (.mul pA pB) wOut) mN :: side) :=
    bTrans hside (bSymm hside (bAddAssoc hside hr (.mul pA pB) wM w2 (by decide) (by decide)))
      (bTrans hside (bAddCongL hside w2 pMul) p2)
  let gGoal := leFormW 13 (.mul pA pB) mN
  let pSub : RWB (substNNF 13 wOut (.eq (.add (.mul pA pB) (.var 13)) mN) :: side) :=
    bCast (by simp [substNNF, substTerm, pA, pB, mN, wOut, wM]) pEq
  let pEx := bExNum 13 (.eq (.add (.mul pA pB) (.var 13)) mN) wOut rfl rfl hside pSub
  let s12 := gGoal :: h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll12 : RWB (notLeFormW 12 (.mul mA mB) mN :: s12) :=
    bAllNum 12 h2 12 (freeForTermNNF_self 12 h2)
      (fun f hf => by
        simp only [s12, List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 12)
      (by simp [h2, freeVarsNNF]) rfl hs12
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pEx))
  let g12 := NNFForm.or (notLeFormW 12 (.mul mA mB) mN) gGoal
  let pOr12 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll12
  let s11 := g12 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 pB mB :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun f hf => by
        simp only [s11, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · simp only [g12, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_leW (by decide) (by decide) (by decide) hb
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr12))
  let g11 := NNFForm.or (notLeFormW 11 pB mB) g12
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 pA mA :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · simp only [g11, g12, freeVarsNNF, List.mem_append]
          rintro (ha | hb | hc)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) hb
          · exact not_mem_fv_leW (by decide) (by decide) (by decide) hc
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl pBody))))

theorem bC5TwoStageMonoInRing_bound_lt : bC5TwoStageMonoInRing.bound < 2 ^ 19 := by decide

/-! ## Part 4: N3 — Balanced Residue Tree `3n - 1` Exponent & `2 + 4d` Depth Accounting -/

/-! ### Theorem 6 (N3a): Residue Tree `3n - 1` Exponent Merge (`e1+1 = 3*n1 → e2+1 = 3*n2 → ((e1+e2)+1)+1 = 3*(n1+n2)`) -/

/-- `∀ n1 n2 e1 e2, e1 + 1 = 3 * n1 → e2 + 1 = 3 * n2 → ((e1 + e2) + 1) + 1 = 3 * (n1 + n2)`. -/
def n3ResidueExpMergeForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (.neq (.add (.var 2) (.succ .zero)) (.mul (binTerm 3) (.var 0)))
      (.or (.neq (.add (.var 3) (.succ .zero)) (.mul (binTerm 3) (.var 1)))
           (.eq (.add (.add (.add (.var 2) (.var 3)) (.succ .zero)) (.succ .zero))
                (.mul (binTerm 3) (.add (.var 0) (.var 1)))))))))

def bN3ResidueExpMergeInRing : RWB (n3ResidueExpMergeForm :: ringCtx) :=
  let n1 : Term := .var 0
  let n2 : Term := .var 1
  let e1 : Term := .var 2
  let e2 : Term := .var 3
  let t1 : Term := .succ .zero
  let t3 : Term := binTerm 3
  let h0 : NNFForm := .neq (.add e1 t1) (.mul t3 n1)
  let h1 : NNFForm := .neq (.add e2 t1) (.mul t3 n2)
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  have hb3 : maxVarTerm t3 < 20 := by rw [maxVarTerm_binTerm]; omega
  let pEq := bTrans hside (bAddAssoc hside hr (.add e1 e2) t1 t1 (by decide) (by decide))
    (bTrans hside (bAdd4Mid hside hr e1 e2 t1 t1 (by decide) (by decide) (by decide))
      (bTrans hside (bAddCong hside (bLitHyp1 rfl noShadowSeq_ringCtx)
          (bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
        (bSymm hside (bMulLDist hside hr t3 n1 n2 hb3 (by decide)))))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
    (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEq)
  let pOr0 := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl pOr0)))

theorem bN3ResidueExpMergeInRing_bound_lt : bN3ResidueExpMergeInRing.bound < 2 ^ 18 := by decide

/-! ### Theorem 7 (N3b): Residue Tree Depth Step (`(2 + 4*d) + 4 = 2 + 4*(d + 1)`) -/

/-- `∀ d, (2 + 4 * d) + 4 = 2 + 4 * (d + 1)`. -/
def n3ResidueDepthStepForm : NNFForm :=
  .all 0 (.eq (.add (.add (binTerm 2) (.mul (binTerm 4) (.var 0))) (binTerm 4))
              (.add (binTerm 2) (.mul (binTerm 4) (.add (.var 0) (.succ .zero)))))

def bN3ResidueDepthStepInRing : RWB (n3ResidueDepthStepForm :: ringCtx) :=
  let d : Term := .var 0
  let t2 : Term := binTerm 2
  let t4 : Term := binTerm 4
  have hb2 : maxVarTerm t2 < 20 := by rw [maxVarTerm_binTerm]; omega
  have hb4 : maxVarTerm t4 < 20 := by rw [maxVarTerm_binTerm]; omega
  have h4d : maxVarTerm (.mul t4 d) < 20 := by simp [maxVarTerm, t4, d, maxVarTerm_binTerm]
  let pEq : RWB (.eq (.add (.add t2 (.mul t4 d)) t4)
                     (.add t2 (.mul t4 (.add d (.succ .zero)))) :: ringCtx) :=
    bTrans noShadowSeq_ringCtx (bAddAssoc noShadowSeq_ringCtx hasRing_self t2 (.mul t4 d) t4 hb2 h4d)
      (bAddCongR noShadowSeq_ringCtx t2
        (bTrans noShadowSeq_ringCtx
          (bAddCongR noShadowSeq_ringCtx (.mul t4 d) (bSymm noShadowSeq_ringCtx (bMulOneR noShadowSeq_ringCtx hasRing_self t4 hb4)))
          (bSymm noShadowSeq_ringCtx (bMulLDist noShadowSeq_ringCtx hasRing_self t4 d (.succ .zero) hb4 (by decide)))))
  bAllRing 0 rfl pEq

theorem bN3ResidueDepthStepInRing_bound_lt : bN3ResidueDepthStepInRing.bound < 2 ^ 17 := by decide

/-! ## Part 5: N4 — C8 Six-Bit Collision Refutation & Fejer-vs-Cauchy-Schwarz Contradiction -/

/-! ### Theorem 8 (N4a): C8 Six-Bit Collision Refutation (`55 ≤ a ≤ y+18 ≤ z+28 ≤ 37 → False`) -/

/-- `∀ a y z, ¬(55 ≤ a ∧ a ≤ y + 18 ∧ y ≤ z + 10 ∧ z ≤ 9)`. -/
def c8SixBitCollisionRefuteForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (binTerm 55) (.var 0))
      (.or (notLeFormW 11 (.var 0) (.add (.var 1) (binTerm 18)))
        (.or (notLeFormW 12 (.var 1) (.add (.var 2) (binTerm 10)))
             (notLeFormW 13 (.var 2) (binTerm 9)))))))

def bC8SixBitCollisionRefuteInRing : RWB (c8SixBitCollisionRefuteForm :: ringCtx) :=
  let a : Term := .var 0
  let y : Term := .var 1
  let z : Term := .var 2
  let w0 : Term := .var 10
  let w1 : Term := .var 11
  let w2 : Term := .var 12
  let w3 : Term := .var 13
  let h0 : NNFForm := .neq (.add (binTerm 55) w0) a
  let h1 : NNFForm := .neq (.add a w1) (.add y (binTerm 18))
  let h2 : NNFForm := .neq (.add y w2) (.add z (binTerm 10))
  let h3 : NNFForm := .neq (.add z w3) (binTerm 9)
  let side : List NNFForm := h3 :: h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  have hb : ∀ k : Nat, maxVarTerm (binTerm k) < 20 := fun k => by rw [maxVarTerm_binTerm]; omega
  let p0 : RWB (.eq (.add (binTerm 55) w0) a :: side) := bLitHyp3 rfl rfl rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add a w1) (.add y (binTerm 18)) :: side) :=
    bLitHyp2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p2 : RWB (.eq (.add y w2) (.add z (binTerm 10)) :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let p3 : RWB (.eq (.add z w3) (binTerm 9) :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  let pS1 : RWB (.eq (.add (binTerm 55) (.add w0 w1)) (.add y (binTerm 18)) :: side) :=
    bTrans hside (bSymm hside (bAddAssoc hside hr (binTerm 55) w0 w1 (hb 55) (by decide)))
      (bTrans hside (bAddCongL hside w1 p0) p1)
  let pS2 : RWB (.eq (.add (binTerm 55) (.add (.add w0 w1) w2)) (.add z (binTerm 28)) :: side) :=
    bTrans hside (bSymm hside (bAddAssoc hside hr (binTerm 55) (.add w0 w1) w2 (hb 55) (by decide)))
      (bTrans hside (bAddCongL hside w2 pS1)
        (bTrans hside (bAddAssoc hside hr y (binTerm 18) w2 (by decide) (hb 18))
          (bTrans hside (bAddCongR hside y (bAddComm hside hr (binTerm 18) w2 (hb 18)))
            (bTrans hside (bSymm hside (bAddAssoc hside hr y w2 (binTerm 18) (by decide) (by decide)))
              (bTrans hside (bAddCongL hside (binTerm 18) p2)
                (bTrans hside (bAddAssoc hside hr z (binTerm 10) (binTerm 18) (by decide) (hb 10))
                  (bAddCongR hside z (bBinAdd hside hr 10 18))))))))
  let wAll : Term := .add (.add (.add w0 w1) w2) w3
  let pS3 : RWB (.eq (.add (binTerm 55) wAll) (binTerm 37) :: side) :=
    bTrans hside (bSymm hside (bAddAssoc hside hr (binTerm 55) (.add (.add w0 w1) w2) w3 (hb 55) (by decide)))
      (bTrans hside (bAddCongL hside w3 pS2)
        (bTrans hside (bAddAssoc hside hr z (binTerm 28) w3 (by decide) (hb 28))
          (bTrans hside (bAddCongR hside z (bAddComm hside hr (binTerm 28) w3 (hb 28)))
            (bTrans hside (bSymm hside (bAddAssoc hside hr z w3 (binTerm 28) (by decide) (by decide)))
              (bTrans hside (bAddCongL hside (binTerm 28) p3) (bBinAdd hside hr 9 28))))))
  let p37 : RWB (.eq (.add (binTerm 37) (.add (binTerm 18) wAll)) (.add (binTerm 37) .zero) :: side) :=
    bTrans hside (bSymm hside (bAddAssoc hside hr (binTerm 37) (binTerm 18) wAll (hb 37) (hb 18)))
      (bTrans hside (bAddCongL hside wAll (bBinAdd hside hr 37 18))
        (bTrans hside pS3 (bSymm hside (bAddZeroR hside (binTerm 37)))))
  let pZero18 : RWB (.eq (.add (binTerm 18) wAll) .zero :: side) :=
    bAddCancelL hside hr (by simp [maxVarTerm, wAll, w0, w1, w2, w3, maxVarTerm_binTerm]) (by decide) p37
  let pSucc0 : RWB (.eq (.succ (.add (binTerm 17) wAll)) .zero :: side) :=
    bTrans hside (bSymm hside (bAddSuccL hside hr (binTerm 17) wAll (hb 17)))
      (bTrans hside (bAddCongL hside wAll (bBinSucc hside hr 17)) pZero18)
  let pContr : RWB side := bSuccEqZeroElim hside pSucc0
  let s13 := h2 :: h1 :: h0 :: ringCtx
  have hs13 : noShadowSeq s13 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll13 : RWB (notLeFormW 13 z (binTerm 9) :: s13) :=
    bAllNum 13 h3 13 (freeForTermNNF_self 13 h3)
      (fun f hf => by
        simp only [s13, List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | hrc
        · exact not_mem_fv_neq (by decide) (by simp [maxVarTerm, z, maxVarTerm_binTerm])
        · exact not_mem_fv_neq (by decide) (by simp [maxVarTerm, y, maxVarTerm_binTerm])
        · exact not_mem_fv_neq (by simp [maxVarTerm, w0, maxVarTerm_binTerm]) (by decide)
        · exact ringCtx_freeVars_nil f hrc 13)
      (by simp [h3, freeVarsNNF]) rfl hs13 (bCast (by rw [substNNF_self]) pContr)
  let g13 := notLeFormW 13 z (binTerm 9)
  let s12 := g13 :: h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll12 : RWB (notLeFormW 12 y (.add z (binTerm 10)) :: s12) :=
    bAllNum 12 h2 12 (freeForTermNNF_self 12 h2)
      (fun f hf => by
        simp only [s12, List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | hrc
        · exact not_mem_fv_notLeW (by decide) (by decide) (by rw [maxVarTerm_binTerm]; omega)
        · exact not_mem_fv_neq (by decide) (by simp [maxVarTerm, y, maxVarTerm_binTerm])
        · exact not_mem_fv_neq (by simp [maxVarTerm, w0, maxVarTerm_binTerm]) (by decide)
        · exact ringCtx_freeVars_nil f hrc 12)
      (by simp [h2, freeVarsNNF]) rfl hs12
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll13))
  let g12 := NNFForm.or (notLeFormW 12 y (.add z (binTerm 10))) g13
  let pOr12 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll12
  let s11 := g12 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 a (.add y (binTerm 18)) :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun f hf => by
        simp only [s11, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · simp only [g12, g13, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by simp [maxVarTerm, z, maxVarTerm_binTerm]) ha
          · exact not_mem_fv_notLeW (by decide) (by decide) (by rw [maxVarTerm_binTerm]; omega) hb
        · exact not_mem_fv_neq (by simp [maxVarTerm, w0, maxVarTerm_binTerm]) (by decide)
        · exact ringCtx_freeVars_nil f hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr12))
  let g11 := NNFForm.or (notLeFormW 11 a (.add y (binTerm 18))) g12
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (binTerm 55) a :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · simp only [g11, g12, g13, freeVarsNNF, List.mem_append]
          rintro (ha | hb | hc)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by simp [maxVarTerm, y, maxVarTerm_binTerm]) ha
          · exact not_mem_fv_notLeW (by decide) (by decide) (by simp [maxVarTerm, z, maxVarTerm_binTerm]) hb
          · exact not_mem_fv_notLeW (by decide) (by decide) (by rw [maxVarTerm_binTerm]; omega) hc
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bC8SixBitCollisionRefuteInRing_bound_lt :
    bC8SixBitCollisionRefuteInRing.bound < 2 ^ 21 := by decide

/-! ### Theorem 9 (N4b): C8 Fejer-vs-Cauchy-Schwarz Contradiction (`Z ≤ 1/8` vs `Z ≥ 13/24`, i.e., `3 < 13`) -/

/-- `∀ Z D, 1 ≤ D → 8 * Z ≤ D → 13 * D ≤ 24 * Z → False`. -/
def c8FejerVsCauchyRefuteForm : NNFForm :=
  .all 0 (.all 1
    (.or (notLeFormW 10 (.succ .zero) (.var 1))
      (.or (notLeFormW 11 (.mul (binTerm 8) (.var 0)) (.var 1))
           (notLeFormW 12 (.mul (binTerm 13) (.var 1)) (.mul (binTerm 24) (.var 0))))))

def bC8FejerVsCauchyRefuteInRing : RWB (c8FejerVsCauchyRefuteForm :: ringCtx) :=
  let Z : Term := .var 0
  let D : Term := .var 1
  let w0 : Term := .var 10
  let w1 : Term := .var 11
  let w2 : Term := .var 12
  let h0 : NNFForm := .neq (.add (.succ .zero) w0) D
  let h1 : NNFForm := .neq (.add (.mul (binTerm 8) Z) w1) D
  let h2 : NNFForm := .neq (.add (.mul (binTerm 13) D) w2) (.mul (binTerm 24) Z)
  let side : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  have hb : ∀ k : Nat, maxVarTerm (binTerm k) < 20 := fun k => by rw [maxVarTerm_binTerm]; omega
  let p0 : RWB (.eq (.add (.succ .zero) w0) D :: side) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add (.mul (binTerm 8) Z) w1) D :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p2 : RWB (.eq (.add (.mul (binTerm 13) D) w2) (.mul (binTerm 24) Z) :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let p24 : RWB (.eq (.add (.mul (binTerm 24) Z) (.mul (binTerm 3) w1)) (.mul (binTerm 3) D) :: side) :=
    bTrans hside
      (bAddCongL hside (.mul (binTerm 3) w1)
        (bTrans hside (bMulCongL hside Z (bSymm hside (bBinMul hside hr 3 8 (by decide))))
          (bMulAssoc hside hr (binTerm 3) (binTerm 8) Z (hb 3) (hb 8))))
      (bTrans hside (bSymm hside (bMulLDist hside hr (binTerm 3) (.mul (binTerm 8) Z) w1 (hb 3)
          (by simp [maxVarTerm, Z, maxVarTerm_binTerm])))
        (bMulCongR hside (binTerm 3) p1))
  let p3D : RWB (.eq (.add (.mul (binTerm 3) D) (.add (.mul (binTerm 10) D) (.add w2 (.mul (binTerm 3) w1))))
                     (.add (.mul (binTerm 3) D) .zero) :: side) :=
    bTrans hside
      (bSymm hside (bAddAssoc hside hr (.mul (binTerm 3) D) (.mul (binTerm 10) D) (.add w2 (.mul (binTerm 3) w1))
        (by simp [maxVarTerm, D, maxVarTerm_binTerm]) (by simp [maxVarTerm, D, maxVarTerm_binTerm])))
      (bTrans hside (bAddCongL hside (.add w2 (.mul (binTerm 3) w1))
          (bTrans hside (bSymm hside (bMulRDist hside hr (binTerm 3) (binTerm 10) D (hb 3) (hb 10) (by decide)))
            (bMulCongL hside D (bBinAdd hside hr 3 10))))
        (bTrans hside (bSymm hside (bAddAssoc hside hr (.mul (binTerm 13) D) w2 (.mul (binTerm 3) w1)
            (by simp [maxVarTerm, D, maxVarTerm_binTerm]) (by decide)))
          (bTrans hside (bAddCongL hside (.mul (binTerm 3) w1) p2)
            (bTrans hside p24 (bSymm hside (bAddZeroR hside (.mul (binTerm 3) D)))))))
  let p10Sum0 := bAddCancelL hside hr
    (by simp [maxVarTerm, D, w1, w2, maxVarTerm_binTerm]) (by decide) p3D
  let p10D0 : RWB (.eq (.mul (binTerm 10) D) .zero :: side) := bAddEqZeroLeft hside p10Sum0
  let pSucc0 : RWB (.eq (.succ (.add (binTerm 9) (.mul (binTerm 10) w0))) .zero :: side) :=
    bTrans hside (bSymm hside (bAddSuccL hside hr (binTerm 9) (.mul (binTerm 10) w0) (hb 9)))
      (bTrans hside (bAddCongL hside (.mul (binTerm 10) w0)
          (bTrans hside (bBinSucc hside hr 9) (bSymm hside (bMulOneR hside hr (binTerm 10) (hb 10)))))
        (bTrans hside (bSymm hside (bMulLDist hside hr (binTerm 10) (.succ .zero) w0 (hb 10) (by decide)))
          (bTrans hside (bMulCongR hside (binTerm 10) p0) p10D0)))
  let pContr : RWB side := bSuccEqZeroElim hside pSucc0
  let s12 := h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll12 : RWB (notLeFormW 12 (.mul (binTerm 13) D) (.mul (binTerm 24) Z) :: s12) :=
    bAllNum 12 h2 12 (freeForTermNNF_self 12 h2)
      (fun f hf => by
        simp only [s12, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · exact not_mem_fv_neq (by simp [maxVarTerm, Z, w1, maxVarTerm_binTerm]) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 12)
      (by simp [h2, freeVarsNNF]) rfl hs12 (bCast (by rw [substNNF_self]) pContr)
  let g12 := notLeFormW 12 (.mul (binTerm 13) D) (.mul (binTerm 24) Z)
  let s11 := g12 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 (.mul (binTerm 8) Z) D :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun f hf => by
        simp only [s11, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · exact not_mem_fv_notLeW (by decide)
            (by simp [maxVarTerm, D, maxVarTerm_binTerm]) (by simp [maxVarTerm, Z, maxVarTerm_binTerm])
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll12))
  let g11 := NNFForm.or (notLeFormW 11 (.mul (binTerm 8) Z) D) g12
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.succ .zero) D :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · simp only [g11, g12, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide) (by simp [maxVarTerm, Z, maxVarTerm_binTerm]) (by decide) ha
          · exact not_mem_fv_notLeW (by decide)
              (by simp [maxVarTerm, D, maxVarTerm_binTerm]) (by simp [maxVarTerm, Z, maxVarTerm_binTerm]) hb
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl pBody)

theorem bC8FejerVsCauchyRefuteInRing_bound_lt :
    bC8FejerVsCauchyRefuteInRing.bound < 2 ^ 21 := by decide

/-! ## Part 6: N5 — C8 Fejer Small-Arc Lower Bound (`49 * N ≤ 64 * S`) Cleared-Denominator Scaling -/

/-! ### Theorem 10 (N5a): Fejer Small-Arc Squaring (`7 * N ≤ 8 * A → 49 * (N * N) ≤ 64 * (A * A)`) -/

/-- `∀ N A, 7 * N ≤ 8 * A → 49 * (N * N) ≤ 64 * (A * A)`. -/
def c8FejerArcSquareForm : NNFForm :=
  .all 0 (.all 1
    (.or (notLeFormW 10 (.mul (binTerm 7) (.var 0)) (.mul (binTerm 8) (.var 1)))
         (leFormW 11 (.mul (binTerm 49) (.mul (.var 0) (.var 0)))
                     (.mul (binTerm 64) (.mul (.var 1) (.var 1))))))

def bC8FejerArcSquareInRing : RWB (c8FejerArcSquareForm :: ringCtx) :=
  let N : Term := .var 0
  let A : Term := .var 1
  let w0 : Term := .var 10
  let t7N : Term := .mul (binTerm 7) N
  let t8A : Term := .mul (binTerm 8) A
  let h0 : NNFForm := .neq (.add t7N w0) t8A
  let side : List NNFForm := h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  have hb : ∀ k : Nat, maxVarTerm (binTerm k) < 20 := fun k => by rw [maxVarTerm_binTerm]; omega
  have h7N : maxVarTerm t7N < 20 := by simp [maxVarTerm, t7N, N, maxVarTerm_binTerm]
  have h8A : maxVarTerm t8A < 20 := by simp [maxVarTerm, t8A, A, maxVarTerm_binTerm]
  let p0 : RWB (.eq (.add t7N w0) t8A :: side) := bLitHyp0 noShadowSeq_ringCtx
  let wOut : Term := .add (.mul t7N w0) (.mul w0 t8A)
  let pSq : RWB (.eq (.add (.mul t7N t7N) wOut) (.mul t8A t8A) :: side) :=
    bLeMulLeEq hside hr h7N h7N (by decide) (by decide) h8A p0 p0
  let p49 : RWB (.eq (.mul (binTerm 49) (.mul N N)) (.mul t7N t7N) :: side) :=
    bSymm hside (bTrans hside (bMul4Mid hside hr (binTerm 7) N (binTerm 7) N (hb 7) (by decide) (hb 7))
      (bMulCongL hside (.mul N N) (bBinMul hside hr 7 7 (by decide))))
  let p64 : RWB (.eq (.mul t8A t8A) (.mul (binTerm 64) (.mul A A)) :: side) :=
    bTrans hside (bMul4Mid hside hr (binTerm 8) A (binTerm 8) A (hb 8) (by decide) (hb 8))
      (bMulCongL hside (.mul A A) (bBinMul hside hr 8 8 (by decide)))
  let pEq := bTrans hside (bAddCongL hside wOut p49) (bTrans hside pSq p64)
  let gGoal := leFormW 11 (.mul (binTerm 49) (.mul N N)) (.mul (binTerm 64) (.mul A A))
  let pSub : RWB (substNNF 11 wOut (.eq (.add (.mul (binTerm 49) (.mul N N)) (.var 11))
      (.mul (binTerm 64) (.mul A A))) :: side) :=
    bCast (by simp [substNNF, substTerm, N, A, wOut, t7N, t8A, substTerm_binTerm_any]) pEq
  let pEx := bExNum 11 (.eq (.add (.mul (binTerm 49) (.mul N N)) (.var 11))
      (.mul (binTerm 64) (.mul A A))) wOut rfl rfl hside pSub
  let s10 := gGoal :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 t7N t8A :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · exact not_mem_fv_leW (by decide)
            (by simp [maxVarTerm, N, maxVarTerm_binTerm]) (by simp [maxVarTerm, A, maxVarTerm_binTerm])
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pEx))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl pBody)

theorem bC8FejerArcSquareInRing_bound_lt : bC8FejerArcSquareInRing.bound < 2 ^ 22 := by decide

/-! ### Theorem 11 (N5b): Fejer Strict Half-Threshold (`1 ≤ N → 49 * N ≤ 64 * S → 32 * N < 64 * S`) -/

/-- `∀ N S, 1 ≤ N → 49 * N ≤ 64 * S → 32 * N < 64 * S`. -/
def c8FejerHalfStrictForm : NNFForm :=
  .all 0 (.all 1
    (.or (notLeFormW 10 (.succ .zero) (.var 0))
      (.or (notLeFormW 11 (.mul (binTerm 49) (.var 0)) (.mul (binTerm 64) (.var 1)))
           (ltFormW 12 (.mul (binTerm 32) (.var 0)) (.mul (binTerm 64) (.var 1))))))

def bC8FejerHalfStrictInRing : RWB (c8FejerHalfStrictForm :: ringCtx) :=
  let N : Term := .var 0
  let S : Term := .var 1
  let w0 : Term := .var 10
  let w1 : Term := .var 11
  let h0 : NNFForm := .neq (.add (.succ .zero) w0) N
  let h1 : NNFForm := .neq (.add (.mul (binTerm 49) N) w1) (.mul (binTerm 64) S)
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  have hb : ∀ k : Nat, maxVarTerm (binTerm k) < 20 := fun k => by rw [maxVarTerm_binTerm]; omega
  let p0 : RWB (.eq (.add (.succ .zero) w0) N :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add (.mul (binTerm 49) N) w1) (.mul (binTerm 64) S) :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p17N : RWB (.eq (.succ (.add (binTerm 16) (.mul (binTerm 17) w0))) (.mul (binTerm 17) N) :: side) :=
    bTrans hside (bSymm hside (bAddSuccL hside hr (binTerm 16) (.mul (binTerm 17) w0) (hb 16)))
      (bTrans hside (bAddCongL hside (.mul (binTerm 17) w0)
          (bTrans hside (bBinSucc hside hr 16) (bSymm hside (bMulOneR hside hr (binTerm 17) (hb 17)))))
        (bTrans hside (bSymm hside (bMulLDist hside hr (binTerm 17) (.succ .zero) w0 (hb 17) (by decide)))
          (bMulCongR hside (binTerm 17) p0)))
  let wOut : Term := .add (.add (binTerm 16) (.mul (binTerm 17) w0)) w1
  let pEq : RWB (.eq (.add (.mul (binTerm 32) N) (.succ wOut)) (.mul (binTerm 64) S) :: side) :=
    bTrans hside
      (bAddCongR hside (.mul (binTerm 32) N)
        (bTrans hside (bSymm hside (bAddSuccL hside hr (.add (binTerm 16) (.mul (binTerm 17) w0)) w1
            (by simp [maxVarTerm, w0, maxVarTerm_binTerm])))
          (bAddCongL hside w1 p17N)))
      (bTrans hside (bSymm hside (bAddAssoc hside hr (.mul (binTerm 32) N) (.mul (binTerm 17) N) w1
          (by simp [maxVarTerm, N, maxVarTerm_binTerm]) (by simp [maxVarTerm, N, maxVarTerm_binTerm])))
        (bTrans hside (bAddCongL hside w1
            (bTrans hside (bSymm hside (bMulRDist hside hr (binTerm 32) (binTerm 17) N (hb 32) (hb 17) (by decide)))
              (bMulCongL hside N (bBinAdd hside hr 32 17))))
          p1))
  let gGoal := ltFormW 12 (.mul (binTerm 32) N) (.mul (binTerm 64) S)
  let pSub : RWB (substNNF 12 wOut (.eq (.add (.mul (binTerm 32) N) (.succ (.var 12)))
      (.mul (binTerm 64) S)) :: side) :=
    bCast (by simp [substNNF, substTerm, N, S, wOut, substTerm_binTerm_any]) pEq
  let pEx := bExNum 12 (.eq (.add (.mul (binTerm 32) N) (.succ (.var 12)))
      (.mul (binTerm 64) S)) wOut rfl rfl hside pSub
  let s11 := gGoal :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 (.mul (binTerm 49) N) (.mul (binTerm 64) S) :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun f hf => by
        simp only [s11, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · exact not_mem_fv_ltW (by decide)
            (by simp [maxVarTerm, N, maxVarTerm_binTerm]) (by simp [maxVarTerm, S, maxVarTerm_binTerm])
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let g11 := NNFForm.or (notLeFormW 11 (.mul (binTerm 49) N) (.mul (binTerm 64) S)) gGoal
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.succ .zero) N :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · simp only [g11, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide)
              (by simp [maxVarTerm, N, maxVarTerm_binTerm]) (by simp [maxVarTerm, S, maxVarTerm_binTerm]) ha
          · exact not_mem_fv_ltW (by decide)
              (by simp [maxVarTerm, N, maxVarTerm_binTerm]) (by simp [maxVarTerm, S, maxVarTerm_binTerm]) hb
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl pBody)

theorem bC8FejerHalfStrictInRing_bound_lt : bC8FejerHalfStrictInRing.bound < 2 ^ 19 := by decide

/-! ## Part 7: N6 — `energy-tail` Monotone Grid Stationarity & D1 Tail-to-`pairs` Envelope -/

/-! ### Theorem 12 (N6a): `energy-tail` Monotone Grid Stationarity (`E_s(m) - E_s(n) ≤ S(m) - S(n) < g`) -/

/-- `∀ En Em Rn Rm Sn Sm g, En + Rn = Sn → Em + Rm = Sm → Rn ≤ Rm → Sm < Sn + g → Em < En + g`. -/
def energyTailGridGapForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6
    (.or (.neq (.add (.var 0) (.var 2)) (.var 4))
      (.or (.neq (.add (.var 1) (.var 3)) (.var 5))
        (.or (notLeFormW 10 (.var 2) (.var 3))
          (.or (notLtFormW 11 (.var 5) (.add (.var 4) (.var 6)))
               (ltFormW 12 (.var 1) (.add (.var 0) (.var 6)))))))))))))

def bEnergyTailGridGapInRing : RWB (energyTailGridGapForm :: ringCtx) :=
  let En : Term := .var 0
  let Em : Term := .var 1
  let Rn : Term := .var 2
  let Rm : Term := .var 3
  let Sn : Term := .var 4
  let Sm : Term := .var 5
  let g  : Term := .var 6
  let wR : Term := .var 10
  let wg : Term := .var 11
  let h0 : NNFForm := .neq (.add En Rn) Sn
  let h1 : NNFForm := .neq (.add Em Rm) Sm
  let h2 : NNFForm := .neq (.add Rn wR) Rm
  let h3 : NNFForm := .neq (.add Sm (.succ wg)) (.add Sn g)
  let side : List NNFForm := h3 :: h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  let p0 : RWB (.eq (.add En Rn) Sn :: side) := bLitHyp3 rfl rfl rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add Em Rm) Sm :: side) :=
    bLitHyp2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p2 : RWB (.eq (.add Rn wR) Rm :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let p3 : RWB (.eq (.add Sm (.succ wg)) (.add Sn g) :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  let pL1 := bAddLeftComm hside hr Rn Em (.succ (.add wR wg)) (by decide) (by decide)
  let pL2 := bAddCongR hside Em
    (bTrans hside (bAddCongR hside Rn (bSymm hside (bAddSuccR hside wR wg)))
      (bSymm hside (bAddAssoc hside hr Rn wR (.succ wg) (by decide) (by decide))))
  let pL3 := bTrans hside (bSymm hside (bAddAssoc hside hr Em (.add Rn wR) (.succ wg) (by decide) (by decide)))
    (bAddCongL hside (.succ wg) (bTrans hside (bAddCongR hside Em p2) p1))
  let pR1 := bTrans hside p3
    (bTrans hside (bAddCongL hside g (bSymm hside p0))
      (bTrans hside (bAddCongL hside g (bAddComm hside hr En Rn (by decide)))
        (bAddAssoc hside hr Rn En g (by decide) (by decide))))
  let pBoth := bTrans hside pL1 (bTrans hside pL2 (bTrans hside pL3 pR1))
  let pEq : RWB (.eq (.add Em (.succ (.add wR wg))) (.add En g) :: side) :=
    bAddCancelL hside hr (by decide) (by decide) pBoth
  let gGoal := ltFormW 12 Em (.add En g)
  let pSub : RWB (substNNF 12 (.add wR wg) (.eq (.add Em (.succ (.var 12))) (.add En g)) :: side) :=
    bCast (by simp [substNNF, substTerm, Em, En, g, wR, wg]) pEq
  let pEx := bExNum 12 (.eq (.add Em (.succ (.var 12))) (.add En g)) (.add wR wg) rfl rfl hside pSub
  let s11 := gGoal :: h2 :: h1 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  let pAll11 : RWB (notLtFormW 11 Sm (.add Sn g) :: s11) :=
    bAllNum 11 h3 11 (freeForTermNNF_self 11 h3)
      (fun f hf => by
        simp only [s11, List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | rfl | hrc
        · exact not_mem_fv_ltW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 11)
      (by simp [h3, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pEx))
  let g11 := NNFForm.or (notLtFormW 11 Sm (.add Sn g)) gGoal
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pAll11
  let s10 := g11 :: h1 :: h0 :: ringCtx
  have hs10 : noShadowSeq s10 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll10 : RWB (notLeFormW 10 Rn Rm :: s10) :=
    bAllNum 10 h2 10 (freeForTermNNF_self 10 h2)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | hrc
        · simp only [g11, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLtW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_ltW (by decide) (by decide) (by decide) hb
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h2, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pOr11))
  let pOr10 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll10
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
    (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr10)
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl
    (bAllRing 4 rfl (bAllRing 5 rfl (bAllRing 6 rfl pBody))))))

theorem bEnergyTailGridGapInRing_bound_lt : bEnergyTailGridGapInRing.bound < 2 ^ 19 := by decide

/-! ### Theorem 13 (N6b): D1 Tail-to-`pairs` Lipschitz-Plus-Slack Envelope Monotonicity -/

/-- `∀ B Pk Δ r d, (B * Pk) * Δ ≤ (r * Pk) * d + B → (B * Pk) * Δ ≤ ((8 * r) * Pk) * d + 2 * B`. -/
def d1TailToPairsForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4
    (.or (notLeFormW 10 (.mul (.mul (.var 0) (.var 1)) (.var 2))
                        (.add (.mul (.mul (.var 3) (.var 1)) (.var 4)) (.var 0)))
         (leFormW 11 (.mul (.mul (.var 0) (.var 1)) (.var 2))
                     (.add (.mul (.mul (.mul (binTerm 8) (.var 3)) (.var 1)) (.var 4))
                           (.mul (binTerm 2) (.var 0)))))))))

def bD1TailToPairsInRing : RWB (d1TailToPairsForm :: ringCtx) :=
  let B  : Term := .var 0
  let Pk : Term := .var 1
  let Δ  : Term := .var 2
  let r  : Term := .var 3
  let d  : Term := .var 4
  let w0 : Term := .var 10
  let lhs : Term := .mul (.mul B Pk) Δ
  let rhs1 : Term := .add (.mul (.mul r Pk) d) B
  let rhs8 : Term := .add (.mul (.mul (.mul (binTerm 8) r) Pk) d) (.mul (binTerm 2) B)
  let add7 : Term := .add (.mul (.mul (.mul (binTerm 7) r) Pk) d) B
  let h0 : NNFForm := .neq (.add lhs w0) rhs1
  let side : List NNFForm := h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  have hb7 : maxVarTerm (binTerm 7) < 20 := by rw [maxVarTerm_binTerm]; omega
  have h7r : maxVarTerm (.mul (binTerm 7) r) < 20 := by simp [maxVarTerm, r, maxVarTerm_binTerm]
  have h7rPk : maxVarTerm (.mul (.mul (binTerm 7) r) Pk) < 20 := by
    simp [maxVarTerm, r, Pk, maxVarTerm_binTerm]
  have h7rPkd : maxVarTerm (.mul (.mul (.mul (binTerm 7) r) Pk) d) < 20 := by
    simp [maxVarTerm, r, Pk, d, maxVarTerm_binTerm]
  let p8r : RWB (.eq (.add (.mul (.mul r Pk) d) (.mul (.mul (.mul (binTerm 7) r) Pk) d))
                     (.mul (.mul (.mul (binTerm 8) r) Pk) d) :: side) :=
    bTrans hside
      (bSymm hside (bMulRDist hside hr (.mul r Pk) (.mul (.mul (binTerm 7) r) Pk) d (by decide) h7rPk (by decide)))
      (bMulCongL hside d
        (bTrans hside
          (bSymm hside (bMulRDist hside hr r (.mul (binTerm 7) r) Pk (by decide) h7r (by decide)))
          (bMulCongL hside Pk
            (bTrans hside (bAddCongL hside (.mul (binTerm 7) r) (bSymm hside (bMulOneL hside hr r)))
              (bTrans hside (bSymm hside (bMulRDist hside hr (.succ .zero) (binTerm 7) r (by decide) hb7 (by decide)))
                (bMulCongL hside r (bBinAdd hside hr 1 7)))))))
  let wOut : Term := .add w0 add7
  let pEq : RWB (.eq (.add lhs wOut) rhs8 :: side) :=
    bTrans hside (bSymm hside (bAddAssoc hside hr lhs w0 add7 (by decide) (by decide)))
      (bTrans hside (bAddCongL hside add7 (bLitHyp0 noShadowSeq_ringCtx))
        (bTrans hside (bAdd4Mid hside hr (.mul (.mul r Pk) d) B (.mul (.mul (.mul (binTerm 7) r) Pk) d) B
            (by decide) (by decide) h7rPkd)
          (bAddCong hside p8r (bSymm hside (bMulTwoBinL hside hr B (by decide))))))
  let gGoal := leFormW 11 lhs rhs8
  let pSub : RWB (substNNF 11 wOut (.eq (.add lhs (.var 11)) rhs8) :: side) :=
    bCast (by simp [substNNF, substTerm, lhs, rhs8, B, Pk, Δ, r, d, wOut, add7, substTerm_binTerm_any]) pEq
  let pEx := bExNum 11 (.eq (.add lhs (.var 11)) rhs8) wOut rfl rfl hside pSub
  let s10 := gGoal :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 lhs rhs1 :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide)
            (by simp [maxVarTerm, rhs8, B, Pk, r, d, maxVarTerm_binTerm])
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pEx))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl pBody))))

theorem bD1TailToPairsInRing_bound_lt : bD1TailToPairsInRing.bound < 2 ^ 20 := by decide

/-! ## Part 8: Master Conjoined R2 S1 `N1`–`N6` `CertRW` / `RWProof`, Concrete `rwLen`, & `Nat` Extraction -/

/-- Single closed NNF sentence conjoining ALL 13 R2 S1 (`N1`–`N6`) pure-arithmetic theorems. -/
def r2S1EnergyAndFejerArithFullForm : NNFForm :=
  .and c1PsdIdentityForm
    (.and c1CoverDenomForm
      (.and c1CoverLt2BForm
        (.and c5RadialIdentityForm
          (.and c5TwoStageMonoForm
            (.and n3ResidueExpMergeForm
              (.and n3ResidueDepthStepForm
                (.and c8SixBitCollisionRefuteForm
                  (.and c8FejerVsCauchyRefuteForm
                    (.and c8FejerArcSquareForm
                      (.and c8FejerHalfStrictForm
                        (.and energyTailGridGapForm d1TailToPairsForm)))))))))))

/-- Exact `100%` binder-shadowing certificate: `noShadowingNNF [] [] = true` by `rfl`. -/
theorem r2S1EnergyAndFejerArithFull_noShadowing :
    noShadowingNNF [] [] r2S1EnergyAndFejerArithFullForm = true := rfl

/-- All 13 theorems conjoined inside the shared `ringCtx` (zero semiring-law duplication). -/
def bR2S1EnergyAndFejerArithInRing : RWB (r2S1EnergyAndFejerArithFullForm :: ringCtx) :=
  bAndIntro rfl rfl noShadowSeq_ringCtx bC1PsdIdentityInRing
    (bAndIntro rfl rfl noShadowSeq_ringCtx bC1CoverDenomInRing
      (bAndIntro rfl rfl noShadowSeq_ringCtx bC1CoverLt2BInRing
        (bAndIntro rfl rfl noShadowSeq_ringCtx bC5RadialIdentityInRing
          (bAndIntro rfl rfl noShadowSeq_ringCtx bC5TwoStageMonoInRing
            (bAndIntro rfl rfl noShadowSeq_ringCtx bN3ResidueExpMergeInRing
              (bAndIntro rfl rfl noShadowSeq_ringCtx bN3ResidueDepthStepInRing
                (bAndIntro rfl rfl noShadowSeq_ringCtx bC8SixBitCollisionRefuteInRing
                  (bAndIntro rfl rfl noShadowSeq_ringCtx bC8FejerVsCauchyRefuteInRing
                    (bAndIntro rfl rfl noShadowSeq_ringCtx bC8FejerArcSquareInRing
                      (bAndIntro rfl rfl noShadowSeq_ringCtx bC8FejerHalfStrictInRing
                        (bAndIntro rfl rfl noShadowSeq_ringCtx bEnergyTailGridGapInRing
                          bD1TailToPairsInRing)))))))))))

private theorem seqWidth_cons_ringCtx (f : NNFForm) :
    seqWidth (f :: ringCtx) = 1 + nnfLen f + seqWidth ringCtx := by
  have hfold : ∀ (a : Nat) (l : List Nat), l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
    intro a l
    induction l generalizing a with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + x), ih x]
      omega
  have hrpos : 1 ≤ ringCtx.length := by decide
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.length_map,
    List.foldl_cons, Nat.zero_add]
  rw [hfold (nnfLen f)]
  omega

private theorem nnfLen_and (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl

private theorem bAndIntro_bound_lt {side : List NNFForm} {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (pa : RWB (a :: side)) (pb : RWB (b :: side))
    {ba bb : Nat} (hpa : pa.bound < ba) (hpb : pb.bound < bb) :
    (bAndIntro ha hb hside pa pb).bound <
      8 + seqWidth side + nnfLen (.and a b) + seqWidth (.and a b :: side) + ba + bb := by
  simp only [bAndIntro]; omega

private theorem bAndRing_lt {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : RWB (a :: ringCtx)) (pb : RWB (b :: ringCtx))
    {ba bb : Nat} (hpa : pa.bound < ba) (hpb : pb.bound < bb)
    (hl : nnfLen (.and a b) < 5000) :
    (bAndIntro ha hb noShadowSeq_ringCtx pa pb).bound < 16100 + ba + bb := by
  have h0 := bAndIntro_bound_lt ha hb noShadowSeq_ringCtx pa pb hpa hpb
  have hsw : seqWidth ringCtx < 3000 := by decide
  rw [seqWidth_cons_ringCtx] at h0
  omega

/-- Explicit concrete `rwLen` bound inside `ringCtx`: `< 34,000,000`. -/
theorem bR2S1EnergyAndFejerArithInRing_bound_lt :
    bR2S1EnergyAndFejerArithInRing.bound < 34000000 := by
  have l1  : nnfLen c1PsdIdentityForm < 600 := by decide
  have l2  : nnfLen c1CoverDenomForm < 400 := by decide
  have l3  : nnfLen c1CoverLt2BForm < 200 := by decide
  have l4  : nnfLen c5RadialIdentityForm < 400 := by decide
  have l5  : nnfLen c5TwoStageMonoForm < 250 := by decide
  have l6  : nnfLen n3ResidueExpMergeForm < 250 := by decide
  have l7  : nnfLen n3ResidueDepthStepForm < 150 := by decide
  have l8  : nnfLen c8SixBitCollisionRefuteForm < 300 := by decide
  have l9  : nnfLen c8FejerVsCauchyRefuteForm < 250 := by decide
  have l10 : nnfLen c8FejerArcSquareForm < 250 := by decide
  have l11 : nnfLen c8FejerHalfStrictForm < 250 := by decide
  have l12 : nnfLen energyTailGridGapForm < 300 := by decide
  have l13 : nnfLen d1TailToPairsForm < 300 := by decide
  have t12 := bAndRing_lt rfl rfl bEnergyTailGridGapInRing bD1TailToPairsInRing
    bEnergyTailGridGapInRing_bound_lt bD1TailToPairsInRing_bound_lt (by simp only [nnfLen_and]; omega)
  have t11 := bAndRing_lt rfl rfl bC8FejerHalfStrictInRing _ bC8FejerHalfStrictInRing_bound_lt t12
    (by simp only [nnfLen_and]; omega)
  have t10 := bAndRing_lt rfl rfl bC8FejerArcSquareInRing _ bC8FejerArcSquareInRing_bound_lt t11
    (by simp only [nnfLen_and]; omega)
  have t9 := bAndRing_lt rfl rfl bC8FejerVsCauchyRefuteInRing _ bC8FejerVsCauchyRefuteInRing_bound_lt t10
    (by simp only [nnfLen_and]; omega)
  have t8 := bAndRing_lt rfl rfl bC8SixBitCollisionRefuteInRing _ bC8SixBitCollisionRefuteInRing_bound_lt t9
    (by simp only [nnfLen_and]; omega)
  have t7 := bAndRing_lt rfl rfl bN3ResidueDepthStepInRing _ bN3ResidueDepthStepInRing_bound_lt t8
    (by simp only [nnfLen_and]; omega)
  have t6 := bAndRing_lt rfl rfl bN3ResidueExpMergeInRing _ bN3ResidueExpMergeInRing_bound_lt t7
    (by simp only [nnfLen_and]; omega)
  have t5 := bAndRing_lt rfl rfl bC5TwoStageMonoInRing _ bC5TwoStageMonoInRing_bound_lt t6
    (by simp only [nnfLen_and]; omega)
  have t4 := bAndRing_lt rfl rfl bC5RadialIdentityInRing _ bC5RadialIdentityInRing_bound_lt t5
    (by simp only [nnfLen_and]; omega)
  have t3 := bAndRing_lt rfl rfl bC1CoverLt2BInRing _ bC1CoverLt2BInRing_bound_lt t4
    (by simp only [nnfLen_and]; omega)
  have t2 := bAndRing_lt rfl rfl bC1CoverDenomInRing _ bC1CoverDenomInRing_bound_lt t3
    (by simp only [nnfLen_and]; omega)
  have t1 := bAndRing_lt rfl rfl bC1PsdIdentityInRing _ bC1PsdIdentityInRing_bound_lt t2
    (by simp only [nnfLen_and]; omega)
  exact Nat.lt_trans t1 (by decide)

/-- **Master Literal `checkDomain`-Certified `TargetCalculus.RWProof` Term** discharging
    `ringCtx` ONCE and proving ALL 13 R2 S1 (`N1`–`N6`) pure-arithmetic theorems! -/
def certR2S1EnergyAndFejerArithFull : CertRW [r2S1EnergyAndFejerArithFullForm] :=
  certDischargeRingCtx r2S1EnergyAndFejerArithFull_noShadowing bR2S1EnergyAndFejerArithInRing.cert

/-- Exact `checkDomain` witness for `certR2S1EnergyAndFejerArithFull`. -/
theorem certR2S1EnergyAndFejerArithFull_checkDomain :
    checkDomain certR2S1EnergyAndFejerArithFull.1 :=
  certR2S1EnergyAndFejerArithFull.2

/-- **Proved Explicit Concrete `rwLen` Upper Bound:** `< 2 ^ 26` (`67,108,864 < tower 5`)! -/
theorem certR2S1EnergyAndFejerArithFull_rwLen_lt_2pow26 :
    rwLen certR2S1EnergyAndFejerArithFull.1 < 2 ^ 26 := by
  have hDis := certDischargeRingCtx_rwLen_le r2S1EnergyAndFejerArithFull_noShadowing
    bR2S1EnergyAndFejerArithInRing.cert
  have hIn := Nat.lt_of_le_of_lt bR2S1EnergyAndFejerArithInRing.hle
    bR2S1EnergyAndFejerArithInRing_bound_lt
  have hLen : nnfLen r2S1EnergyAndFejerArithFullForm < 5000 := by decide
  change rwLen (certDischargeRingCtx r2S1EnergyAndFejerArithFull_noShadowing
    bR2S1EnergyAndFejerArithInRing.cert).1 < 2 ^ 26
  omega

/-- Explicit corollary: `rwLen < 2 ^ 40` (astronomically `< tower 5`). -/
theorem certR2S1EnergyAndFejerArithFull_rwLen_lt_2pow40 :
    rwLen certR2S1EnergyAndFejerArithFull.1 < 2 ^ 40 :=
  Nat.lt_trans certR2S1EnergyAndFejerArithFull_rwLen_lt_2pow26 (by decide)

/-- Standard-model soundness of `certR2S1EnergyAndFejerArithFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certR2S1EnergyAndFejerArithFull_sound (env : Env) :
    holdsNNF env r2S1EnergyAndFejerArithFullForm := by
  have h := rwProof_sound_sequent certR2S1EnergyAndFejerArithFull.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-- Extract ALL 13 standard `Nat` R2 S1 (`N1`–`N6`) theorems directly from the single
    kernel-verified `TargetCalculus.RWProof` term `certR2S1EnergyAndFejerArithFull`! -/
theorem certR2S1EnergyAndFejerArithFull_extract_nat (env : Env) :
    (∀ t n w d : Nat, n = 32 * (t * t) → w = 7 * t → d = 32 * n →
       16 * (n * d + (12 * (n * n) + (w * w) * d)) + 17 * (n * n) =
       16 * ((2 * (5 * 43)) * ((w * n) * t))) ∧
    (∀ q B a b : Nat, B = q * q → 1 ≤ q → a < b → ((4 * B) * (4 * B)) * a < (16 * (B * B)) * b) ∧
    (∀ B m g : Nat, m < 2 * B → 2 * B ≤ g → m < g) ∧
    (∀ b d x y r2 : Nat, x * x + y * y = r2 →
       (d * d) * (x * x) + ((d + 2 * b) * (d + 2 * b)) * (y * y) =
       (d * d) * r2 + (4 * ((b + d) * b)) * (y * y)) ∧
    (∀ pA pB mA mB mNext : Nat, pA ≤ mA → pB ≤ mB → mA * mB ≤ mNext → pA * pB ≤ mNext) ∧
    (∀ n1 n2 e1 e2 : Nat, e1 + 1 = 3 * n1 → e2 + 1 = 3 * n2 → ((e1 + e2) + 1) + 1 = 3 * (n1 + n2)) ∧
    (∀ d : Nat, (2 + 4 * d) + 4 = 2 + 4 * (d + 1)) ∧
    (∀ a y z : Nat, ¬(55 ≤ a ∧ a ≤ y + 18 ∧ y ≤ z + 10 ∧ z ≤ 9)) ∧
    (∀ Z D : Nat, 1 ≤ D → 8 * Z ≤ D → 13 * D ≤ 24 * Z → False) ∧
    (∀ N A : Nat, 7 * N ≤ 8 * A → 49 * (N * N) ≤ 64 * (A * A)) ∧
    (∀ N S : Nat, 1 ≤ N → 49 * N ≤ 64 * S → 32 * N < 64 * S) ∧
    (∀ En Em Rn Rm Sn Sm g : Nat, En + Rn = Sn → Em + Rm = Sm → Rn ≤ Rm → Sm < Sn + g → Em < En + g) ∧
    (∀ B Pk Δ r d : Nat, (B * Pk) * Δ ≤ (r * Pk) * d + B → (B * Pk) * Δ ≤ ((8 * r) * Pk) * d + 2 * B) := by
  have h := certR2S1EnergyAndFejerArithFull_sound env
  simp only [r2S1EnergyAndFejerArithFullForm,
    c1PsdIdentityForm, c1CoverDenomForm, c1CoverLt2BForm,
    c5RadialIdentityForm, c5TwoStageMonoForm,
    n3ResidueExpMergeForm, n3ResidueDepthStepForm,
    c8SixBitCollisionRefuteForm, c8FejerVsCauchyRefuteForm,
    c8FejerArcSquareForm, c8FejerHalfStrictForm,
    energyTailGridGapForm, d1TailToPairsForm,
    leFormW, notLeFormW, ltFormW, notLtFormW,
    holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum, ↓reduceIte,
    show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 3 by decide,
    show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 6 by decide,
    show (0 : Nat) ≠ 10 by decide, show (0 : Nat) ≠ 11 by decide, show (0 : Nat) ≠ 12 by decide,
    show (0 : Nat) ≠ 13 by decide,
    show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 4 by decide,
    show (1 : Nat) ≠ 5 by decide, show (1 : Nat) ≠ 6 by decide,
    show (1 : Nat) ≠ 10 by decide, show (1 : Nat) ≠ 11 by decide, show (1 : Nat) ≠ 12 by decide,
    show (1 : Nat) ≠ 13 by decide,
    show (2 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 5 by decide,
    show (2 : Nat) ≠ 6 by decide,
    show (2 : Nat) ≠ 10 by decide, show (2 : Nat) ≠ 11 by decide, show (2 : Nat) ≠ 12 by decide,
    show (2 : Nat) ≠ 13 by decide,
    show (3 : Nat) ≠ 4 by decide, show (3 : Nat) ≠ 5 by decide, show (3 : Nat) ≠ 6 by decide,
    show (3 : Nat) ≠ 10 by decide, show (3 : Nat) ≠ 11 by decide, show (3 : Nat) ≠ 12 by decide,
    show (4 : Nat) ≠ 5 by decide, show (4 : Nat) ≠ 6 by decide,
    show (4 : Nat) ≠ 10 by decide, show (4 : Nat) ≠ 11 by decide, show (4 : Nat) ≠ 12 by decide,
    show (4 : Nat) ≠ 13 by decide,
    show (5 : Nat) ≠ 6 by decide,
    show (5 : Nat) ≠ 11 by decide,
    show (6 : Nat) ≠ 11 by decide, show (6 : Nat) ≠ 12 by decide] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. N1a: C1 PSD identity
    intro t n w d hN hW hD
    rcases h1 t n w d with hne1 | hne2 | hne3 | heq
    · exact False.elim (hne1 hN)
    · exact False.elim (hne2 hW)
    · exact False.elim (hne3 hD)
    · exact heq
  · -- 2. N1b: C1 cover denom strict scaling
    intro q B a b hB hq hlt
    rcases h2 q B a b with hne | hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hne hB)
    · exact False.elim (hno1 (q - 1) (by omega))
    · exact False.elim (hno2 (b - a - 1) (by omega))
    · omega
  · -- 3. N1c: C1 `< 2 * B` transitivity
    intro B m g hlt hle
    rcases h3 B m g with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (2 * B - m - 1) (by omega))
    · exact False.elim (hno2 (g - 2 * B) (by omega))
    · omega
  · -- 4. N2a: C5 scaled radial circle identity
    intro b d x y r2 hr2
    rcases h4 b d x y r2 with hne | heq
    · exact False.elim (hne hr2)
    · exact heq
  · -- 5. N2b: C5 two-stage subtraction monotonicity
    intro pA pB mA mB mNext hA hB hM
    rcases h5 pA pB mA mB mNext with hno1 | hno2 | hno3 | ⟨w, hw⟩
    · exact False.elim (hno1 (mA - pA) (by omega))
    · exact False.elim (hno2 (mB - pB) (by omega))
    · exact False.elim (hno3 (mNext - mA * mB) (by omega))
    · omega
  · -- 6. N3a: Residue tree `3n - 1` exponent merge
    intro n1 n2 e1 e2 he1 he2
    rcases h6 n1 n2 e1 e2 with hne1 | hne2 | heq
    · exact False.elim (hne1 he1)
    · exact False.elim (hne2 he2)
    · exact heq
  · -- 7. N3b: Residue tree `2 + 4d` depth step
    exact h7
  · -- 8. N4a: C8 six-bit collision refutation
    intro a y z ⟨ha, hay, hyz, hz⟩
    rcases h8 a y z with hno1 | hno2 | hno3 | hno4
    · exact hno1 (a - 55) (by omega)
    · exact hno2 (y + 18 - a) (by omega)
    · exact hno3 (z + 10 - y) (by omega)
    · exact hno4 (9 - z) (by omega)
  · -- 9. N4b: C8 Fejer vs Cauchy-Schwarz contradiction
    intro Z D hD h8 h13
    rcases h9 Z D with hno1 | hno2 | hno3
    · exact hno1 (D - 1) (by omega)
    · exact hno2 (D - 8 * Z) (by omega)
    · exact hno3 (24 * Z - 13 * D) (by omega)
  · -- 10. N5a: C8 Fejer small-arc squaring
    intro N A hNA
    rcases h10 N A with hno | ⟨w, hw⟩
    · exact False.elim (hno (8 * A - 7 * N) (by omega))
    · omega
  · -- 11. N5b: C8 Fejer strict half-threshold
    intro N S hN h49
    rcases h11 N S with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (N - 1) (by omega))
    · exact False.elim (hno2 (64 * S - 49 * N) (by omega))
    · omega
  · -- 12. N6a: `energy-tail` monotone grid stationarity
    intro En Em Rn Rm Sn Sm g hSn hSm hR hlt
    rcases h12 En Em Rn Rm Sn Sm g with hne1 | hne2 | hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hne1 hSn)
    · exact False.elim (hne2 hSm)
    · exact False.elim (hno1 (Rm - Rn) (by omega))
    · exact False.elim (hno2 (Sn + g - Sm - 1) (by omega))
    · omega
  · -- 13. N6b: D1 tail-to-`pairs` envelope monotonicity
    intro B Pk Δ r d hle
    rcases h13 B Pk Δ r d with hno | ⟨w, hw⟩
    · exact False.elim (hno ((r * Pk) * d + B - (B * Pk) * Δ) (by omega))
    · omega

end ProtocolC.CompiledR2S1EnergyAndFejerArithRW
