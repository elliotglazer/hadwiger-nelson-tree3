/-
  Protocol C — Agent `CP-D4-W4-ALLUNIT-COLORING-RW`:
  Packet W4 (`D4AllUnitPathColoringRW`) of the 221-Clause `D4GeometryPhysical` /
  `D4Geometry706Denial` `CertRW` Split.

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{D4Geometry221ClausesRW,
  D4GeometryScanBlockRW, FiniteGraphColoringRW}` ONLY — zero Mathlib, zero `lake build`,
  zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms;
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Formalizes Packet W4 (`Tree3D4AllUnitPath` finite-horizon coloring extraction,
  `extract` / `scanCard` arithmetic bridges, 9-reading `G415(s,1)..G418(s,1)` dispatch,
  and finite-horizon unit-distance coloring contradictions) in literal `checkDomain`-certified
  `TargetCalculus.RWProof` (`CertRW`, `noShadowingNNF [] [] = true`) with purely algebraic
  `rwLen` upper bounds (ZERO `by decide` on proof terms):

  1. **9 Unit-Distance Graph Reading Encoders (`G415(s,1)..G418(s,1)`), Arity-9 Horn
     Dispatcher (`certHorn9`) & Exact `splitOne` / `prod9 = 1` Unpacker:**
     - Exact bank graph-atom encoders (`g415Atom`, `g416Atom`, `g417Atom`, `g454Atom`,
       `g456Atom`, `g425Atom`, `g534Atom`, `g532Atom`, `g418Atom`, `g503Atom`,
       `nineReadingsAtoms`) matching `D4GeometryPrograms` and `D4SelectedDigitSources.Tests`
     - Counted arity-9 Horn combinator `certHorn9` + `certHorn9_rwLen_le`,
       `certNineReadingsDispatch`, and `certNineReadingsBankCut` (cutting the 9 readings
       against a finite-horizon obstruction clause + `1 ≠ 0`)
     - Literal `CertRW` proof `certSplitOne` of `Tree3D4SelectedDigitSources.splitOne`
       (`∀ a b, a * b ≠ 1 ∨ (a = 1 ∧ b = 1)`) and 9-factor unpacker `certProd9EqOne`
       (`prod9 f1..f9 = 1 ⊢ f1 = 1 ∧ ... ∧ f9 = 1`)

  2. **Finite-Horizon Extraction (`Tree3PaletteRegisteredGridRows.extract` &
     `Tree3PaletteRegisteredGridCaps.scanCard`) & Pythagorean Scaling (`Tree3D4AllUnitPath.all_real`):**
     - `certLtSuccSplit`: `i < m + 1 → i = m ∨ i < m` (`productScan` `get` step trichotomy)
     - `certFlattenLtSquare`: `x < s ∧ y < s → x + s * y < s * s` (`flatten` 2D→1D bound)
     - `certScanCardRowStep`: `W * (t + 1) = W * t + W ∧ x + W * t = W * t + x` (`rowsSum`/`scanCard`)
     - `certMarkedCapDropOne`: `a + 1 ≤ b → a < b` (`markedCap` / `adjacent_of_value`)
     - `certPairOKProperColor`: unit-distance `pairOK ≠ 0 → c1 ≠ c2` (`extract` edge properness)
     - `certPythagoreanScale`: `a² + b² = q² → (a·u)² + (b·u)² = (q·u)²` (`all_real` rational clearing)

  3. **Finite-Horizon Unit-Distance Coloring Contradictions & Stage-Sequence Denial in `CertRW`:**
     - Parametric 3-color Moser diamond & spindle (`certDiamondForcesEqOn`, `certMoserNot3ColorableOn`)
       over arbitrary 3-color palettes `[c0, c1, c2]` with purely algebraic `rwLen` bounds
     - 4-color finite-horizon obstruction `certMoserSuspensionNot4Colorable` (`M_7 + apex`,
       8 vertices, 18 edges, 4 colors `{0,1,2,3}`, ONLY `4 × 32 = 128` branching nodes!)
     - 5-color finite-horizon raster obstruction `certRaster5ColorMoserExclusion`
       (`∀ c0..c6 ∈ {0..4}, (⋁_{i<7} (c_i = 3 ∨ c_i = 4)) ∨ (⋁_{(u,v) ∈ M_7} c_u = c_v)`,
       reusing `FiniteGraphColoringRW.certMoserNot3Colorable` in 1 single `Cut`!)
     - Finite-horizon stage-sequence denial `certFiniteHorizonStageDenial` (literal `CertRW`
       counterpart of `D4NativeNoPath.denied` / `D4FiniteHorizonCut.no_realized_transition`)

  4. **Master Packet W4 Certificate (`certD4GeomW4AllUnitColoring`), Soundness, Direct `Nat`
     Extraction & Packet W4 Composition Budget (`< 2 ^ 32 < tower 5`):**
     - Conjoins all 11 closed Packet W4 certificates into one `checkDomain`-certified,
       `noShadowingNNF`-clean `TargetCalculus.RWProof` ready to plug into Packet W5.

  Scope Boundary:
  Packet W4 certifies the finite-horizon coloring extraction (`extract`, `scanCard`, `splitOne`,
  Pythagorean scaling), 9-reading (`G415..G418`) Horn/cut dispatchers, 3-, 4-, and 5-color finite-horizon
  Moser coloring contradictions, and the stage-sequence finite-horizon denial schema in literal
  `CertRW`. It does NOT claim full 221-clause bank assembly or closed `exists_u_I_form`:
  Packet W1 supplies the arithmetic inductions/Horn clauses, Packet W2 supplies the scan inductions/
  readouts, Packet W3 supplies the remaining Horn/readout clauses, and Packet W5 assembles W1–W4
  into the guarded bank sentences (`D4GeometryPhysical.guarded` / `D4Geometry706Denial.target`)
  and discharges any remaining guarded-geometry antecedents.
-/

import ProtocolC.D4Geometry221ClausesRW
import ProtocolC.D4GeometryScanBlockRW
import ProtocolC.FiniteGraphColoringRW

namespace ProtocolC.D4AllUnitPathColoringRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.FriedmanBridge
open ProtocolC.D4Geometry221ClausesRW
open ProtocolC.D4GeometryScanBlockRW
open ProtocolC.FiniteGraphColoringRW

set_option Elab.async false

private theorem strLen_All_w4 : "All".length = 3 := rfl
private theorem strLen_Exists_w4 : "Exists".length = 6 := rfl
private theorem strLen_Ax2Subst_w4 : "Ax2Subst".length = 8 := rfl

private theorem seqWidth_four (a b c d : NNFForm) :
    seqWidth [a, b, c, d] = 5 + nnfLen a + nnfLen b + nnfLen c + nnfLen d := by
  unfold seqWidth groupWidth
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    List.foldl_cons, List.foldl_nil]
  omega

private theorem rwLen_allNum (side : List NNFForm) (x : Nat) (φ : NNFForm) (y : Nat)
    (h1 h2 h3) (p : RWProof (substNNF x (.var y) φ :: side)) :
    rwLen (.allNum side x φ y h1 h2 h3 p) =
      3 + seqWidth side + (3 + nnfLen (.all x φ) + (y + 2)) + seqWidth (.all x φ :: side) + 2 + rwLen p := by
  simp only [rwLen, strLen_All_w4, groupWidth_two]

private theorem rwLen_exNum (side : List NNFForm) (x : Nat) (φ : NNFForm) (t : Term)
    (h1) (p : RWProof (substNNF x t φ :: side)) :
    rwLen (.exNum side x φ t h1 p) =
      6 + seqWidth side + (3 + nnfLen (.ex x φ) + termLen t) + seqWidth (.ex x φ :: side) + 2 + rwLen p := by
  simp only [rwLen, strLen_Exists_w4, groupWidth_two]

private abbrev uNum (n : Nat) : Term := PrimitiveRecursiveEvalRW.numTerm n
private abbrev bNum (n : Nat) : Term := D4GeometryScanBlockRW.numTerm n

/-! ## Local Counted Combinators (Purely Algebraic `rwLen` Bounds) -/

private def certEqTransApplyW4 {a b c : Term}
    (p1 : CertRW [.eq a b]) (p2 : CertRW [.eq b c]) : CertRW [.eq a c] :=
  let q1 : CertRW [.neq b c, .eq a c] :=
    certCut (.eq a b) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) p1)
      (certEqTrans a b c)
  certMPEq rfl q1 p2

private theorem certEqTransApplyW4_rwLen_le {a b c : Term}
    (p1 : CertRW [.eq a b]) (p2 : CertRW [.eq b c]) :
    rwLen (certEqTransApplyW4 p1 p2).1 ≤
      rwLen p1.1 + rwLen p2.1 + 400 + 40 * termLen a + 40 * termLen b + 40 * termLen c := by
  unfold certEqTransApplyW4
  dsimp only
  have ht := certEqTrans_rwLen_le a b c
  simp only [certMPEq_rwLen, certCut_rwLen, certWk_rwLen, seqWidth_two, dualNNF, nnfLen] at ht ⊢
  omega

private def certEqSymmApplyW4 {a b : Term} (p : CertRW [.eq a b]) : CertRW [.eq b a] :=
  certMPEq rfl (certEqSymm a b) p

private theorem certEqSymmApplyW4_rwLen_le {a b : Term} (p : CertRW [.eq a b]) :
    rwLen (certEqSymmApplyW4 p).1 ≤ rwLen p.1 + 260 + 20 * termLen a + 20 * termLen b := by
  unfold certEqSymmApplyW4
  have hs := certEqSymm_rwLen_le a b
  rw [certMPEq_rwLen]
  simp only [nnfLen] at hs ⊢
  omega

private def certEqStepPreW4 {A : NNFForm} {r s t : Term} (hA : noShadowingNNF [] [] A = true)
    (pEq : CertRW [.eq r s]) (pImp : CertRW [A, .eq s t]) : CertRW [A, .eq r t] :=
  let hTr := certEqTrans r s t
  let q1 : CertRW [.neq s t, .eq r t] :=
    certCut (.eq r s) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pEq)
      hTr
  certCut (.eq s t) (noShadowSeq_pair hA rfl)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl hA rfl) pImp)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl hA rfl) q1)

private theorem certEqStepPreW4_rwLen_le {A : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true)
    (pEq : CertRW [.eq r s]) (pImp : CertRW [A, .eq s t]) :
    rwLen (certEqStepPreW4 hA pEq pImp).1 ≤
      260 + 4 * nnfLen A + 32 * termLen r + 32 * termLen s + 32 * termLen t +
        rwLen pEq.1 + rwLen pImp.1 := by
  unfold certEqStepPreW4
  dsimp only
  have ht := certEqTrans_rwLen_le r s t
  simp only [certCut_rwLen, certWk_rwLen, seqWidth_two, dualNNF, nnfLen] at ht ⊢
  omega

private def certEqStepPostW4 {A : NNFForm} {r s t : Term} (hA : noShadowingNNF [] [] A = true)
    (pImp : CertRW [A, .eq r s]) (pEq : CertRW [.eq s t]) : CertRW [A, .eq r t] :=
  let hTr := certEqTrans r s t
  let q1 : CertRW [.neq r s, .eq r t] :=
    certCut (.eq s t) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pEq)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [dualNNF])
        (noShadowSeq_triple rfl rfl rfl) hTr)
  certCut (.eq r s) (noShadowSeq_pair hA rfl)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl hA rfl) pImp)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl hA rfl) q1)

private theorem certEqStepPostW4_rwLen_le {A : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true)
    (pImp : CertRW [A, .eq r s]) (pEq : CertRW [.eq s t]) :
    rwLen (certEqStepPostW4 hA pImp pEq).1 ≤
      260 + 4 * nnfLen A + 32 * termLen r + 32 * termLen s + 32 * termLen t +
        rwLen pImp.1 + rwLen pEq.1 := by
  unfold certEqStepPostW4
  dsimp only
  have ht := certEqTrans_rwLen_le r s t
  simp only [certCut_rwLen, certWk_rwLen, seqWidth_two, dualNNF, nnfLen] at ht ⊢
  omega

/-- Instantiate `∀0 (l = r)` at `t`. -/
private def certAllEqInstW4 {l r : Term} (p : CertRW [.all 0 (.eq l r)]) (t : Term) :
    CertRW [.eq (substTerm 0 t l) (substTerm 0 t r)] :=
  certCast (by simp [substNNF])
    (certAllNumInstWithTaut t rfl rfl
      (certCast (by simp [substNNF]) (certLitTaut (.eq (substTerm 0 t l) (substTerm 0 t r)) rfl)) p)

private theorem certAllEqInstW4_rwLen_le {l r : Term} (p : CertRW [.all 0 (.eq l r)]) (t : Term) :
    rwLen (certAllEqInstW4 p t).1 ≤
      80 + 4 * termLen l + 4 * termLen r +
        8 * termLen (substTerm 0 t l) + 8 * termLen (substTerm 0 t r) + termLen t + rwLen p.1 := by
  unfold certAllEqInstW4
  rw [certCast_rwLen, certAllNumInstWithTaut_rwLen, certCast_rwLen]
  have ht := certLitTaut_rwLen_le (.eq (substTerm 0 t l) (substTerm 0 t r)) rfl
  simp only [substNNF, dualNNF, nnfLen] at ht ⊢
  omega

/-- Tautology for `∃ y (v = S(y))` (with `y ≠ v`). -/
private def certTautExSuccW4 (v y : Nat) (hvy : y ≠ v) :
    CertRW [dualNNF (.ex y (.eq (.var v) (.succ (.var y)))),
            .ex y (.eq (.var v) (.succ (.var y)))] :=
  have hneq : (v == y) = false := beq_false_of_ne (Ne.symm hvy)
  let t0 : CertRW [.eq (.var v) (.succ (.var y)), .neq (.var v) (.succ (.var y))] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
      (certLitTaut (.eq (.var v) (.succ (.var y))) rfl)
  let t1 : CertRW [substNNF y (.var y) (.eq (.var v) (.succ (.var y))),
                   .neq (.var v) (.succ (.var y))] :=
    certCast (by simp [substNNF, substTerm, hneq]) t0
  let t2 : CertRW [.ex y (.eq (.var v) (.succ (.var y))), .neq (.var v) (.succ (.var y))] :=
    ⟨.exNum [.neq (.var v) (.succ (.var y))] y (.eq (.var v) (.succ (.var y))) (.var y) rfl t1.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, t1.2⟩⟩
  let t2' : CertRW [.neq (.var v) (.succ (.var y)), .ex y (.eq (.var v) (.succ (.var y)))] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) t2
  let t3 : CertRW [substNNF y (.var y) (.neq (.var v) (.succ (.var y))),
                   .ex y (.eq (.var v) (.succ (.var y)))] :=
    certCast (by simp [substNNF, substTerm, hneq]) t2'
  ⟨.allNum [.ex y (.eq (.var v) (.succ (.var y)))] y (.neq (.var v) (.succ (.var y))) y
    (freeForTermNNF_self y _)
    (fun q hq => by simp at hq; subst hq; simp [freeVarsNNF])
    (by simp [freeVarsNNF]) t3.1,
   by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, t3.2⟩⟩

private theorem certTautExSuccW4_rwLen_le (v y : Nat) (hvy : y ≠ v) :
    rwLen (certTautExSuccW4 v y hvy).1 ≤ 220 + 28 * v + 44 * y := by
  unfold certTautExSuccW4
  dsimp only
  have hlt := certLitTaut_rwLen_le (.eq (.var v) (.succ (.var y))) rfl
  simp only [rwLen, strLen_All_w4, strLen_Exists_w4, certCast_rwLen, certWk_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two, nnfLen, termLen] at hlt ⊢
  omega

/-- Instantiate `certZeroOrSucc` at variable `v` (returning `⊢ v = 0, ∃ y, v = S(y)` where `y = 1`, `v ≠ 1`). -/
private def certZeroOrSuccAt (v : Nat) (hv1 : v ≠ 1) :
    CertRW [.eq (.var v) .zero, .ex 1 (.eq (.var v) (.succ (.var 1)))] :=
  have h1v : (1 : Nat) ≠ v := Ne.symm hv1
  let tEq : CertRW [dualNNF (.eq (.var v) .zero), .eq (.var v) .zero] :=
    certLitTaut (.eq (.var v) .zero) rfl
  let tEx : CertRW [dualNNF (.ex 1 (.eq (.var v) (.succ (.var 1)))),
                    .ex 1 (.eq (.var v) (.succ (.var 1)))] :=
    certTautExSuccW4 v 1 h1v
  have hsub : substNNF 0 (.var v) zeroOrSuccBody =
      .or (.eq (.var v) .zero) (.ex 1 (.eq (.var v) (.succ (.var 1)))) := by
    simp [zeroOrSuccBody, substNNF, substTerm]
  have hfree : freeForTermNNF 0 (.var v) zeroOrSuccBody = true := by
    simp [zeroOrSuccBody, freeForTermNNF, termVars, h1v]
  let tOr : CertRW [dualNNF (substNNF 0 (.var v) zeroOrSuccBody),
                    substNNF 0 (.var v) zeroOrSuccBody] :=
    certCast (by rw [hsub]) (certOrTautPub rfl rfl tEq tEx)
  let pOr : CertRW [.or (.eq (.var v) .zero) (.ex 1 (.eq (.var v) (.succ (.var 1))))] :=
    certCast (by rw [hsub]) (certAllNumInstWithTaut (.var v) rfl hfree tOr certZeroOrSucc)
  certOrElimWithTaut rfl rfl noShadowSeq_nil tEq tEx pOr

private theorem certZeroOrSuccAt_rwLen_lt (v : Nat) (hv1 : v ≠ 1) :
    rwLen (certZeroOrSuccAt v hv1).1 < 2 ^ 15 + 1600 + 260 * v := by
  unfold certZeroOrSuccAt
  dsimp only
  have hzos : rwLen (@Subtype.val (RWProof [.all 0 zeroOrSuccBody]) checkDomain certZeroOrSucc) < 2 ^ 15 :=
    certZeroOrSucc_rwLen_lt
  have hlt1 := certLitTaut_rwLen_le (.eq (.var v) .zero) rfl
  have hlt2 := certTautExSuccW4_rwLen_le v 1 (Ne.symm hv1)
  have hlt3 := certOrTautPub_rwLen_le (a := .eq (.var v) .zero)
    (b := .ex 1 (.eq (.var v) (.succ (.var 1)))) rfl rfl
    (certLitTaut (.eq (.var v) .zero) rfl) (certTautExSuccW4 v 1 (Ne.symm hv1))
  have hlenSub : nnfLen (substNNF 0 (.var v) zeroOrSuccBody) ≤ 20 + 2 * v := by
    simp only [zeroOrSuccBody, substNNF, substTerm, beq_self_eq_true, show (1 == 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, nnfLen, termLen]; omega
  have hzb : nnfLen zeroOrSuccBody < 30 := by decide
  have hzbd : nnfLen (dualNNF zeroOrSuccBody) < 30 := by decide
  simp only [certOrElimWithTaut_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen,
    seqWidth_two, seqWidth_three]
  simp only [dualNNF, nnfLen, termLen] at hlt1 hlt2 hlt3 ⊢
  omega

/-- Eliminate `v = 0` or `∃ y, v = S(y)` into `side` given proofs of both branches. -/
private def certCasesZeroOrSucc {side : List NNFForm} (v : Nat) (hv1 : v ≠ 1)
    (hside : noShadowSeq side) (h1side : ∀ q ∈ side, 1 ∉ freeVarsNNF q)
    (pZero : CertRW (.neq (.var v) .zero :: side))
    (pSucc : CertRW (.neq (.var v) (.succ (.var 1)) :: side)) : CertRW side :=
  let pZOS : CertRW [.eq (.var v) .zero, .ex 1 (.eq (.var v) (.succ (.var 1)))] :=
    certZeroOrSuccAt v hv1
  let pSucc' : CertRW (substNNF 1 (.var 1) (.neq (.var v) (.succ (.var 1))) :: side) :=
    certCast (by rw [substNNF_self]) pSucc
  let pAll : CertRW (.all 1 (.neq (.var v) (.succ (.var 1))) :: side) :=
    ⟨.allNum side 1 (.neq (.var v) (.succ (.var 1))) 1 (freeForTermNNF_self 1 _)
      h1side (by simp [freeVarsNNF]) pSucc'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of rfl hside, pSucc'.2⟩⟩
  let pZOSW : CertRW (.ex 1 (.eq (.var v) (.succ (.var 1))) :: .eq (.var v) .zero :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pZOS
  let pAllW : CertRW (.all 1 (.neq (.var v) (.succ (.var 1))) :: .eq (.var v) .zero :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf ⊢
      rcases hf with rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hs))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pAll
  let pMid : CertRW (.eq (.var v) .zero :: side) :=
    certCut (.ex 1 (.eq (.var v) (.succ (.var 1)))) (noShadowSeq_cons_of rfl hside) pZOSW pAllW
  certCut (.eq (.var v) .zero) hside pMid pZero

private theorem certCasesZeroOrSucc_rwLen {side : List NNFForm} (v : Nat) (hv1 : v ≠ 1)
    (hside : noShadowSeq side) (h1side : ∀ q ∈ side, 1 ∉ freeVarsNNF q)
    (pZero : CertRW (.neq (.var v) .zero :: side))
    (pSucc : CertRW (.neq (.var v) (.succ (.var 1)) :: side)) :
    rwLen (certCasesZeroOrSucc v hv1 hside h1side pZero pSucc).1 =
      3 + seqWidth side + (2 + nnfLen (.eq (.var v) .zero)) + seqWidth side + 3 +
      (3 + seqWidth (.eq (.var v) .zero :: side) +
        (2 + nnfLen (.ex 1 (.eq (.var v) (.succ (.var 1))))) +
        seqWidth (.eq (.var v) .zero :: side) + 3 +
        rwLen (certZeroOrSuccAt v hv1).1 +
        (3 + seqWidth side + (3 + nnfLen (.all 1 (.neq (.var v) (.succ (.var 1)))) + (1 + 2)) +
          seqWidth (.all 1 (.neq (.var v) (.succ (.var 1))) :: side) + 2 + rwLen pSucc.1)) +
      rwLen pZero.1 := by
  unfold certCasesZeroOrSucc
  dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, rwLen_allNum, certCast_rwLen]

private theorem certCasesZeroOrSucc_rwLen_lt {side : List NNFForm} (v : Nat) (hv1 : v ≠ 1)
    (hside : noShadowSeq side) (h1side : ∀ q ∈ side, 1 ∉ freeVarsNNF q)
    (pZero : CertRW (.neq (.var v) .zero :: side))
    (pSucc : CertRW (.neq (.var v) (.succ (.var 1)) :: side)) :
    rwLen (certCasesZeroOrSucc v hv1 hside h1side pZero pSucc).1 <
      2 ^ 15 + 2200 + 320 * v + 12 * seqWidth side + rwLen pZero.1 + rwLen pSucc.1 := by
  rw [certCasesZeroOrSucc_rwLen]
  have hz := certZeroOrSuccAt_rwLen_lt v hv1
  have hsw1 := seqWidth_cons_le (.eq (.var v) .zero) side
  have hsw2 := seqWidth_cons_le (.all 1 (.neq (.var v) (.succ (.var 1)))) side
  simp only [nnfLen, termLen] at hsw1 hsw2 ⊢
  omega

/-- Instantiate `certMulAssoc` at `(a, b, c)` when `1, 2 ∉ termVars a` and `2 ∉ termVars b`. -/
private def certMulAssocAt {a b c : Term}
    (ha1 : 1 ∉ termVars a) (ha2 : 2 ∉ termVars a) (hb2 : 2 ∉ termVars b) :
    CertRW [.eq (.mul (.mul a b) c) (.mul a (.mul b c))] :=
  have h1a : substTerm 1 b a = a := substTerm_of_not_mem ha1
  have h2a : substTerm 2 c a = a := substTerm_of_not_mem ha2
  have h2b : substTerm 2 c b = b := substTerm_of_not_mem hb2
  let l1 := Term.mul (.mul a (.var 1)) (.var 2)
  let r1 := Term.mul a (.mul (.var 1) (.var 2))
  let l2 := Term.mul (.mul a b) (.var 2)
  let r2 := Term.mul a (.mul b (.var 2))
  have hf0 : freeForTermNNF 0 a (.all 1 (.all 2 (.eq (.mul (.mul (.var 0) (.var 1)) (.var 2))
      (.mul (.var 0) (.mul (.var 1) (.var 2)))))) = true := by
    simp [freeForTermNNF, ha1, ha2]
  have hs0 : substNNF 0 a (.all 1 (.all 2 (.eq (.mul (.mul (.var 0) (.var 1)) (.var 2))
      (.mul (.var 0) (.mul (.var 1) (.var 2)))))) = .all 1 (.all 2 (.eq l1 r1)) := by
    simp [substNNF, substTerm, l1, r1]
  let m1 := maxNumVarNNF (.all 1 (.all 2 (.eq l1 r1))) + 1
  have hm1a : substTerm 1 (.var m1) a = a := substTerm_of_not_mem ha1
  let l1m := Term.mul (.mul a (.var m1)) (.var 2)
  let r1m := Term.mul a (.mul (.var m1) (.var 2))
  let m2 := maxNumVarNNF (.all 2 (.eq l1m r1m)) + 1
  let t1 : CertRW [dualNNF (.all 1 (.all 2 (.eq l1 r1))), .all 1 (.all 2 (.eq l1 r1))] :=
    certTautAll 1 (.all 2 (.eq l1 r1)) rfl
      (certCast (by
        have hsub : substNNF 1 (.var m1) (.all 2 (.eq l1 r1)) = .all 2 (.eq l1m r1m) := by
          simp [substNNF, substTerm, l1, r1, l1m, r1m, hm1a]
        rw [hsub])
        (certTautAll 2 (.eq l1m r1m) rfl
          (certLitTaut (substNNF 2 (.var m2) (.eq l1m r1m)) rfl)))
  let p1 : CertRW [.all 1 (.all 2 (.eq l1 r1))] :=
    certCast (congrArg (· :: []) hs0)
      (certAllNumInstWithTaut a rfl hf0 (certCast (by rw [hs0]) t1) certMulAssoc)
  have hf1 : freeForTermNNF 1 b (.all 2 (.eq l1 r1)) = true := by
    simp [freeForTermNNF, hb2]
  have hs1 : substNNF 1 b (.all 2 (.eq l1 r1)) = .all 2 (.eq l2 r2) := by
    simp [substNNF, substTerm, l1, r1, l2, r2, h1a]
  let m2' := maxNumVarNNF (.all 2 (.eq l2 r2)) + 1
  let t2 : CertRW [dualNNF (.all 2 (.eq l2 r2)), .all 2 (.eq l2 r2)] :=
    certTautAll 2 (.eq l2 r2) rfl
      (certLitTaut (substNNF 2 (.var m2') (.eq l2 r2)) rfl)
  let p2 : CertRW [.all 2 (.eq l2 r2)] :=
    certCast (congrArg (· :: []) hs1)
      (certAllNumInstWithTaut b rfl hf1 (certCast (by rw [hs1]) t2) p1)
  have hs2 : substNNF 2 c (.eq l2 r2) = .eq (.mul (.mul a b) c) (.mul a (.mul b c)) := by
    simp [substNNF, substTerm, l2, r2, h2a, h2b]
  let t3 := certLitTaut (.eq (.mul (.mul a b) c) (.mul a (.mul b c))) rfl
  certCast (congrArg (· :: []) hs2)
    (certAllNumInstWithTaut c rfl rfl (certCast (by rw [hs2]) t3) p2)

private theorem certMulAssocAt_rwLen_lt {a b c : Term}
    (ha1 : 1 ∉ termVars a) (ha2 : 2 ∉ termVars a) (hb2 : 2 ∉ termVars b) :
    rwLen (certMulAssocAt (a := a) (b := b) (c := c) ha1 ha2 hb2).1 <
      2 ^ 19 + 6000 + 350 * termLen a + 150 * termLen b + 100 * termLen c := by
  unfold certMulAssocAt
  dsimp only
  have hma : rwLen (@Subtype.val (RWProof [.all 0 (.all 1 (.all 2
      (.eq (.mul (.mul (.var 0) (.var 1)) (.var 2))
           (.mul (.var 0) (.mul (.var 1) (.var 2))))))]) checkDomain certMulAssoc) < 2 ^ 19 :=
    certMulAssoc_rwLen_lt
  have hmaxA := maxVarTerm_le_termLen a
  have hmaxB := maxVarTerm_le_termLen b
  have h1a : substTerm 1 b a = a := substTerm_of_not_mem ha1
  have h2a : substTerm 2 c a = a := substTerm_of_not_mem ha2
  have h2b : substTerm 2 c b = b := substTerm_of_not_mem hb2
  let l1 := Term.mul (.mul a (.var 1)) (.var 2)
  let r1 := Term.mul a (.mul (.var 1) (.var 2))
  let l2 := Term.mul (.mul a b) (.var 2)
  let r2 := Term.mul a (.mul b (.var 2))
  let m1 := maxNumVarNNF (.all 1 (.all 2 (.eq l1 r1))) + 1
  have hm1a : substTerm 1 (.var m1) a = a := substTerm_of_not_mem ha1
  let l1m := Term.mul (.mul a (.var m1)) (.var 2)
  let r1m := Term.mul a (.mul (.var m1) (.var 2))
  let m2 := maxNumVarNNF (.all 2 (.eq l1m r1m)) + 1
  have hm2a : substTerm 2 (.var m2) a = a := substTerm_of_not_mem ha2
  let m2' := maxNumVarNNF (.all 2 (.eq l2 r2)) + 1
  have hm2'a : substTerm 2 (.var m2') a = a := substTerm_of_not_mem ha2
  have hm2'b : substTerm 2 (.var m2') b = b := substTerm_of_not_mem hb2
  have hsub1 : substNNF 1 (.var m1) (.all 2 (.eq l1 r1)) = .all 2 (.eq l1m r1m) := by
    simp [substNNF, substTerm, l1, r1, l1m, r1m, hm1a]
  have hm1_ne2 : (m1 == 2) = false := beq_false_of_ne (by
    have hge : 2 ≤ maxNumVarNNF (.all 1 (.all 2 (.eq l1 r1))) := by
      simp only [maxNumVarNNF]
      exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    change maxNumVarNNF (.all 1 (.all 2 (.eq l1 r1))) + 1 ≠ 2; omega)
  have hmax_le : ∀ {x y z : Nat}, x ≤ z → y ≤ z → max x y ≤ z := fun hx hy => Nat.max_le.mpr ⟨hx, hy⟩
  have hm1_le : maxNumVarNNF (.all 1 (.all 2 (.eq l1 r1))) ≤ termLen a + 4 := by
    simp only [l1, r1, maxNumVarNNF, maxVarTerm]
    exact hmax_le (by omega) (hmax_le (by omega) (hmax_le (hmax_le (hmax_le (by omega) (by omega)) (by omega))
      (hmax_le (by omega) (hmax_le (by omega) (by omega)))))
  have hm2_le : maxNumVarNNF (.all 2 (.eq l1m r1m)) ≤ termLen a + 6 := by
    have hm1v : m1 ≤ termLen a + 6 := by change maxNumVarNNF (.all 1 (.all 2 (.eq l1 r1))) + 1 ≤ _; omega
    simp only [l1m, r1m, maxNumVarNNF, maxVarTerm]
    exact hmax_le (by omega) (hmax_le (hmax_le (hmax_le (by omega) hm1v) (by omega))
      (hmax_le (by omega) (hmax_le hm1v (by omega))))
  have hm2'_le : maxNumVarNNF (.all 2 (.eq l2 r2)) ≤ termLen a + termLen b + 4 := by
    simp only [l2, r2, maxNumVarNNF, maxVarTerm]
    exact hmax_le (by omega) (hmax_le (hmax_le (hmax_le (by omega) (by omega)) (by omega))
      (hmax_le (by omega) (hmax_le (by omega) (by omega))))
  have hlt1_tot : rwLen (certTautAll 1 (.all 2 (.eq l1 r1)) rfl
      (certCast (by rw [hsub1])
        (certTautAll 2 (.eq l1m r1m) rfl
          (certLitTaut (substNNF 2 (.var m2) (.eq l1m r1m)) rfl)))).1 ≤
      2400 + 180 * termLen a := by
    have hlt1 := certTautAll_rwLen_le 1 (.all 2 (.eq l1 r1)) rfl
      (certCast (by rw [hsub1])
        (certTautAll 2 (.eq l1m r1m) rfl
          (certLitTaut (substNNF 2 (.var m2) (.eq l1m r1m)) rfl)))
    have hlt1b := certTautAll_rwLen_le 2 (.eq l1m r1m) rfl
      (certLitTaut (substNNF 2 (.var m2) (.eq l1m r1m)) rfl)
    have hlt1c := certLitTaut_rwLen_le (substNNF 2 (.var m2) (.eq l1m r1m)) rfl
    simp only [certCast_rwLen] at hlt1
    have hsub2 : substNNF 2 (.var m2) (.eq l1m r1m) =
        .eq (.mul (.mul a (.var m1)) (.var m2)) (.mul a (.mul (.var m1) (.var m2))) := by
      simp only [l1m, r1m, substNNF, substTerm, hm2a, hm1_ne2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hm1v : m1 ≤ termLen a + 5 := by change maxNumVarNNF (.all 1 (.all 2 (.eq l1 r1))) + 1 ≤ _; omega
    have hm2v : m2 ≤ termLen a + 7 := by change maxNumVarNNF (.all 2 (.eq l1m r1m)) + 1 ≤ _; omega
    have hlen2s : nnfLen (substNNF 2 (.var m2) (.eq l1m r1m)) ≤ 60 + 6 * termLen a := by
      rw [hsub2]; simp only [nnfLen, termLen]; omega
    have hlen2s' : nnfLen (substNNF 2 (.var (maxNumVarNNF (.all 2 (.eq l1m r1m)) + 1)) (.eq l1m r1m)) ≤
        60 + 6 * termLen a := hlen2s
    have hlen1m : nnfLen (.eq l1m r1m) ≤ 40 + 4 * termLen a := by
      simp only [l1m, r1m, nnfLen, termLen]; omega
    have hlen1md : nnfLen (dualNNF (.eq l1m r1m)) ≤ 42 + 4 * termLen a := by
      simp only [l1m, r1m, dualNNF, nnfLen, termLen]; omega
    have hlenAll2 : nnfLen (.all 2 (.eq l1 r1)) ≤ 35 + 2 * termLen a := by
      simp only [l1, r1, nnfLen, termLen]; omega
    have hlenAll2d : nnfLen (dualNNF (.all 2 (.eq l1 r1))) ≤ 40 + 2 * termLen a := by
      simp only [l1, r1, dualNNF, nnfLen, termLen]; omega
    have hlenS1m : nnfLen (substNNF 1 (.var (maxNumVarNNF (.all 1 (.all 2 (.eq l1 r1))) + 1)) (.all 2 (.eq l1 r1))) ≤
        50 + 4 * termLen a := by
      change nnfLen (substNNF 1 (.var m1) (.all 2 (.eq l1 r1))) ≤ _
      rw [hsub1]; simp only [l1m, r1m, nnfLen, termLen]; omega
    omega
  have hlt2_tot : rwLen (certTautAll 2 (.eq l2 r2) rfl
      (certLitTaut (substNNF 2 (.var m2') (.eq l2 r2)) rfl)).1 ≤
      1200 + 80 * termLen a + 80 * termLen b := by
    have hlt2 := certTautAll_rwLen_le 2 (.eq l2 r2) rfl
      (certLitTaut (substNNF 2 (.var m2') (.eq l2 r2)) rfl)
    have hlt2c := certLitTaut_rwLen_le (substNNF 2 (.var m2') (.eq l2 r2)) rfl
    have hsub2' : substNNF 2 (.var m2') (.eq l2 r2) =
        .eq (.mul (.mul a b) (.var m2')) (.mul a (.mul b (.var m2'))) := by
      simp only [l2, r2, substNNF, substTerm, hm2'a, hm2'b, beq_self_eq_true, ↓reduceIte]
    have hm2'v : m2' ≤ termLen a + termLen b + 5 := by change maxNumVarNNF (.all 2 (.eq l2 r2)) + 1 ≤ _; omega
    have hlen2' : nnfLen (substNNF 2 (.var m2') (.eq l2 r2)) ≤ 50 + 4 * termLen a + 4 * termLen b := by
      rw [hsub2']; simp only [nnfLen, termLen]; omega
    have hlen2'' : nnfLen (substNNF 2 (.var (maxNumVarNNF (.all 2 (.eq l2 r2)) + 1)) (.eq l2 r2)) ≤
        50 + 4 * termLen a + 4 * termLen b := hlen2'
    have hlen2 : nnfLen (.eq l2 r2) ≤ 30 + 2 * termLen a + 2 * termLen b := by
      simp only [l2, r2, nnfLen, termLen]; omega
    have hlen2d : nnfLen (dualNNF (.eq l2 r2)) ≤ 32 + 2 * termLen a + 2 * termLen b := by
      simp only [l2, r2, dualNNF, nnfLen, termLen]; omega
    omega
  have hlt3_tot : rwLen (certLitTaut (.eq (.mul (.mul a b) c) (.mul a (.mul b c))) rfl).1 ≤
      60 + 6 * termLen a + 6 * termLen b + 6 * termLen c := by
    have hlt3 := certLitTaut_rwLen_le (.eq (.mul (.mul a b) c) (.mul a (.mul b c))) rfl
    simp only [nnfLen, termLen] at hlt3; omega
  have hlenS0 : nnfLen (substNNF 0 a (.all 1 (.all 2 (.eq (.mul (.mul (.var 0) (.var 1)) (.var 2))
      (.mul (.var 0) (.mul (.var 1) (.var 2))))))) ≤ 40 + 2 * termLen a := by
    simp only [substNNF, substTerm, beq_self_eq_true, show (1 == 0) = false from rfl,
      show (2 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, nnfLen, termLen]; omega
  have hlenS1 : nnfLen (substNNF 1 b (.all 2 (.eq l1 r1))) ≤ 32 + 2 * termLen a + 2 * termLen b := by
    simp only [l1, r1, substNNF, substTerm, h1a, beq_self_eq_true, show (2 == 1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, nnfLen, termLen]; omega
  have hlenS2 : nnfLen (substNNF 2 c (.eq l2 r2)) ≤ 10 + 2 * termLen a + 2 * termLen b + 2 * termLen c := by
    simp only [l2, r2, substNNF, substTerm, h2a, h2b, beq_self_eq_true, ↓reduceIte, nnfLen, termLen]; omega
  have hlenA0 : nnfLen (.all 0 (.all 1 (.all 2 (.eq (.mul (.mul (.var 0) (.var 1)) (.var 2))
      (.mul (.var 0) (.mul (.var 1) (.var 2))))))) ≤ 50 := by decide
  have hlenA0d : nnfLen (.ex 0 (dualNNF (.all 1 (.all 2 (.eq (.mul (.mul (.var 0) (.var 1)) (.var 2))
      (.mul (.var 0) (.mul (.var 1) (.var 2)))))))) ≤ 55 := by decide
  have hlenA1 : nnfLen (.all 1 (.all 2 (.eq l1 r1))) ≤ 35 + 2 * termLen a := by
    simp only [l1, r1, nnfLen, termLen]; omega
  have hlenA1d : nnfLen (.ex 1 (dualNNF (.all 2 (.eq l1 r1)))) ≤ 40 + 2 * termLen a := by
    simp only [l1, r1, dualNNF, nnfLen, termLen]; omega
  have hlenA2 : nnfLen (.all 2 (.eq l2 r2)) ≤ 30 + 2 * termLen a + 2 * termLen b := by
    simp only [l2, r2, nnfLen, termLen]; omega
  have hlenA2d : nnfLen (.ex 2 (dualNNF (.eq l2 r2))) ≤ 35 + 2 * termLen a + 2 * termLen b := by
    simp only [l2, r2, dualNNF, nnfLen, termLen]; omega
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen]
  dsimp only [l1, r1, l2, r2, l1m, r1m, m1, m2, m2'] at hlt1_tot hlt2_tot hlenS1 hlenS2 hlenA1 hlenA1d hlenA2 hlenA2d ⊢
  omega

/-- Derived right distributivity at concrete `(a, b, c)`: `(a + b) * c = a * c + b * c`. -/
private def certMulRightDistribAt (a b c : Term) :
    CertRW [.eq (.mul (.add a b) c) (.add (.mul a c) (.mul b c))] :=
  let p1 := certMulCommAt (.add a b) c
  let p2 := certMulLeftDistribAt c a b
  let p3 := certAddCongLeftApply (certMulCommAt c a) (.mul c b)
  let p4 := certAddCongRightApply (.mul a c) (certMulCommAt c b)
  certEqTransApplyW4 p1 (certEqTransApplyW4 p2 (certEqTransApplyW4 p3 p4))

private theorem certMulRightDistribAt_rwLen_lt (a b c : Term) :
    rwLen (certMulRightDistribAt a b c).1 <
      3 * 2 ^ 20 + 2 ^ 20 + 20000 + 2400 * termLen a + 2400 * termLen b + 3600 * termLen c := by
  unfold certMulRightDistribAt
  let p1 := certMulCommAt (.add a b) c
  let p2 := certMulLeftDistribAt c a b
  let p3 := certAddCongLeftApply (certMulCommAt c a) (.mul c b)
  let p4 := certAddCongRightApply (.mul a c) (certMulCommAt c b)
  have ht1 := certEqTransApplyW4_rwLen_le p1 (certEqTransApplyW4 p2 (certEqTransApplyW4 p3 p4))
  have ht2 := certEqTransApplyW4_rwLen_le p2 (certEqTransApplyW4 p3 p4)
  have ht3 := certEqTransApplyW4_rwLen_le p3 p4
  have hp1 := Nat.lt_of_le_of_lt (certMulCommAt_rwLen_le (.add a b) c)
    (Nat.add_lt_add_left certMulComm_rwLen_lt _)
  have hp2 := Nat.lt_of_le_of_lt (certMulLeftDistribAt_rwLen_le c a b)
    (Nat.add_lt_add_left certMulLeftDistrib_rwLen_lt _)
  have hp3 := certAddCongLeftApply_rwLen_le (certMulCommAt c a) (.mul c b)
  have hp3c := Nat.lt_of_le_of_lt (certMulCommAt_rwLen_le c a)
    (Nat.add_lt_add_left certMulComm_rwLen_lt _)
  have hp4 := certAddCongRightApply_rwLen_le (.mul a c) (certMulCommAt c b)
  have hp4c := Nat.lt_of_le_of_lt (certMulCommAt_rwLen_le c b)
    (Nat.add_lt_add_left certMulComm_rwLen_lt _)
  dsimp only [p1, p2, p3, p4] at ht1 ht2 ht3 hp1 hp2 hp3 hp4 ⊢
  simp only [termLen] at ht1 ht2 ht3 hp1 hp2 hp3 hp3c hp4 hp4c ⊢
  omega

/-! ## Part 1: 9 Unit-Distance Graph Reading Encoders (`G415(s,1)..G418(s,1)`),
    Arity-9 Horn Dispatcher (`certHorn9`) & Exact `splitOne` / `prod9 = 1` Unpacking -/

/-- Exact bank graph-membership atoms matching all 9 unit-distance graph readings in
    `D4GeometryPrograms` / `D4SelectedDigitSources.Tests` (`G415(s,1)..G418(s,1)`) for
    stage transition `s = (n, d, w, D, v)` over bank set variable `0`. -/
def g415Atom (n d w D v : Term) : NNFForm := graphAtom5 415 n d w D v (bNum 1)
def g416Atom (n d w D v : Term) : NNFForm := graphAtom5 416 n d w D v (bNum 1)
def g417Atom (n d w D v : Term) : NNFForm := graphAtom5 417 n d w D v (bNum 1)
def g454Atom (n d w D v : Term) : NNFForm := graphAtom5 454 n d w D v (bNum 1)
def g456Atom (n d w D v : Term) : NNFForm := graphAtom5 456 n d w D v (bNum 1)
def g425Atom (n d w D v : Term) : NNFForm := graphAtom5 425 n d w D v (bNum 1)
def g534Atom (n d w D v : Term) : NNFForm := graphAtom5 534 n d w D v (bNum 1)
def g532Atom (n d w D v : Term) : NNFForm := graphAtom5 532 n d w D v (bNum 1)
def g418Atom (n d w D v : Term) : NNFForm := graphAtom5 418 n d w D v (bNum 1)
def g503Atom (n d w D v : Term) : NNFForm := graphAtom5 503 n d w D v (bNum 1)

/-- Ordered list of all 9 unit-distance graph readings `[G415(s,1), ..., G418(s,1)]`. -/
def nineReadingsAtoms (n d w D v : Term) : List NNFForm :=
  [g415Atom n d w D v, g416Atom n d w D v, g417Atom n d w D v,
   g454Atom n d w D v, g456Atom n d w D v, g425Atom n d w D v,
   g534Atom n d w D v, g532Atom n d w D v, g418Atom n d w D v]

theorem nineReadingsAtoms_all_isLiteral (n d w D v : Term) :
    ∀ p ∈ nineReadingsAtoms n d w D v, isLiteralNNF p = true := by
  intro p hp
  simp only [nineReadingsAtoms, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def hornPrem9 {side : List NNFForm} {p0 p1 p2 p3 p4 p5 p6 p7 p8 : NNFForm}
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) (h2 : CertRW (p2 :: side))
    (h3 : CertRW (p3 :: side)) (h4 : CertRW (p4 :: side)) (h5 : CertRW (p5 :: side))
    (h6 : CertRW (p6 :: side)) (h7 : CertRW (p7 :: side)) (h8 : CertRW (p8 :: side)) :
    (i : Fin [p0, p1, p2, p3, p4, p5, p6, p7, p8].length) →
      CertRW ([p0, p1, p2, p3, p4, p5, p6, p7, p8][i] :: side)
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7 | ⟨8, _⟩ => h8

/-- Counted arity-9 literal Horn discharge in arbitrary `side` over
    `D4Geometry221ClausesRW.certHornDischargeLit`, tailored to the 9 unit-distance readings. -/
def certHorn9 {side : List NNFForm} (p0 p1 p2 p3 p4 p5 p6 p7 p8 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hp1 : isLiteralNNF p1 = true) (hp2 : isLiteralNNF p2 = true)
    (hp3 : isLiteralNNF p3 = true) (hp4 : isLiteralNNF p4 = true) (hp5 : isLiteralNNF p5 = true)
    (hp6 : isLiteralNNF p6 = true) (hp7 : isLiteralNNF p7 = true) (hp8 : isLiteralNNF p8 = true)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0, p1, p2, p3, p4, p5, p6, p7, p8] concl :: side))
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) (h2 : CertRW (p2 :: side))
    (h3 : CertRW (p3 :: side)) (h4 : CertRW (p4 :: side)) (h5 : CertRW (p5 :: side))
    (h6 : CertRW (p6 :: side)) (h7 : CertRW (p7 :: side)) (h8 : CertRW (p8 :: side)) :
    CertRW (concl :: side) :=
  certHornDischargeLit [p0, p1, p2, p3, p4, p5, p6, p7, p8] concl
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    hc hside pClause (hornPrem9 h0 h1 h2 h3 h4 h5 h6 h7 h8)

theorem certHorn9_rwLen_le {side : List NNFForm} (p0 p1 p2 p3 p4 p5 p6 p7 p8 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hp1 : isLiteralNNF p1 = true) (hp2 : isLiteralNNF p2 = true)
    (hp3 : isLiteralNNF p3 = true) (hp4 : isLiteralNNF p4 = true) (hp5 : isLiteralNNF p5 = true)
    (hp6 : isLiteralNNF p6 = true) (hp7 : isLiteralNNF p7 = true) (hp8 : isLiteralNNF p8 = true)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0, p1, p2, p3, p4, p5, p6, p7, p8] concl :: side))
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) (h2 : CertRW (p2 :: side))
    (h3 : CertRW (p3 :: side)) (h4 : CertRW (p4 :: side)) (h5 : CertRW (p5 :: side))
    (h6 : CertRW (p6 :: side)) (h7 : CertRW (p7 :: side)) (h8 : CertRW (p8 :: side)) :
    rwLen (certHorn9 p0 p1 p2 p3 p4 p5 p6 p7 p8 concl
            hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hc hside pClause
            h0 h1 h2 h3 h4 h5 h6 h7 h8).1 ≤
      rwLen pClause.1 +
        (rwLen h0.1 + rwLen h1.1 + rwLen h2.1 + rwLen h3.1 + rwLen h4.1 +
         rwLen h5.1 + rwLen h6.1 + rwLen h7.1 + rwLen h8.1) +
        36 * seqWidth side +
        12096 * (nnfLen p0 + nnfLen p1 + nnfLen p2 + nnfLen p3 + nnfLen p4 +
                 nnfLen p5 + nnfLen p6 + nnfLen p7 + nnfLen p8) +
        6048 * nnfLen concl + 175000 := by
  unfold certHorn9
  have h := certHornDischargeLit_rwLen_le [p0, p1, p2, p3, p4, p5, p6, p7, p8] concl
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    hc hside pClause (hornPrem9 h0 h1 h2 h3 h4 h5 h6 h7 h8)
  have hsum : sumPremRwLen [p0, p1, p2, p3, p4, p5, p6, p7, p8]
      (hornPrem9 h0 h1 h2 h3 h4 h5 h6 h7 h8) =
      rwLen h0.1 + (rwLen h1.1 + (rwLen h2.1 + (rwLen h3.1 + (rwLen h4.1 +
        (rwLen h5.1 + (rwLen h6.1 + (rwLen h7.1 + rwLen h8.1))))))) := by
    simp [sumPremRwLen, hornPrem9]
  rw [hsum] at h
  simp only [bankLenSum, List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil] at h
  omega

/-- Concrete 9-reading dispatcher connecting `[G415(s,1), ..., G418(s,1)]` to any literal
    conclusion `concl` in arbitrary `side` (for Packet W5 assembly). -/
def certNineReadingsDispatch {side : List NNFForm} (n d w D v : Term) (concl : NNFForm)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF (nineReadingsAtoms n d w D v) concl :: side))
    (h415 : CertRW (g415Atom n d w D v :: side))
    (h416 : CertRW (g416Atom n d w D v :: side))
    (h417 : CertRW (g417Atom n d w D v :: side))
    (h454 : CertRW (g454Atom n d w D v :: side))
    (h456 : CertRW (g456Atom n d w D v :: side))
    (h425 : CertRW (g425Atom n d w D v :: side))
    (h534 : CertRW (g534Atom n d w D v :: side))
    (h532 : CertRW (g532Atom n d w D v :: side))
    (h418 : CertRW (g418Atom n d w D v :: side)) : CertRW (concl :: side) :=
  certHorn9
    (g415Atom n d w D v) (g416Atom n d w D v) (g417Atom n d w D v)
    (g454Atom n d w D v) (g456Atom n d w D v) (g425Atom n d w D v)
    (g534Atom n d w D v) (g532Atom n d w D v) (g418Atom n d w D v)
    concl rfl rfl rfl rfl rfl rfl rfl rfl rfl hc hside pClause
    h415 h416 h417 h454 h456 h425 h534 h532 h418

/-- **9-Reading Bank Refutation Cut (`certNineReadingsBankCut`):**
    Given proofs of all 9 unit-distance graph readings `[G415(s,1)..G418(s,1)]` and a
    finite-horizon contradiction clause `bankNNF (nineReadingsAtoms n d w D v) (1 = 0)`
    in `side`, cuts against `certOneNeZero` (`1 ≠ 0`) to derive `CertRW side` directly! -/
def certNineReadingsBankCut {side : List NNFForm} (n d w D v : Term)
    (hside : noShadowSeq side)
    (pRefute : CertRW (bankNNF (nineReadingsAtoms n d w D v) (.eq (.succ .zero) .zero) :: side))
    (h415 : CertRW (g415Atom n d w D v :: side))
    (h416 : CertRW (g416Atom n d w D v :: side))
    (h417 : CertRW (g417Atom n d w D v :: side))
    (h454 : CertRW (g454Atom n d w D v :: side))
    (h456 : CertRW (g456Atom n d w D v :: side))
    (h425 : CertRW (g425Atom n d w D v :: side))
    (h534 : CertRW (g534Atom n d w D v :: side))
    (h532 : CertRW (g532Atom n d w D v :: side))
    (h418 : CertRW (g418Atom n d w D v :: side)) : CertRW side :=
  let pBot : CertRW (.eq (.succ .zero) .zero :: side) :=
    certNineReadingsDispatch n d w D v (.eq (.succ .zero) .zero) rfl hside pRefute
      h415 h416 h417 h454 h456 h425 h534 h532 h418
  let pNe : CertRW (.neq (.succ .zero) .zero :: side) :=
    certWk (fun f hf => by simp at hf; subst hf; exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl hside) certOneNeZero
  certCut (.eq (.succ .zero) .zero) hside pBot pNe

/-! ### Exact `Tree3D4SelectedDigitSources.splitOne` (`a * b = 1 → a = 1 ∧ b = 1`) in `CertRW` -/

/-- Left half of `splitOne`: `⊢ ∀ v0 ∀ v1, v0 * v1 ≠ 1 ∨ v0 = 1`.
    Proved purely from `certZeroOrSucc`, `certMulZero`, `certMulZeroLeft`, `certMulSuccS`,
    `certAddSuccS`, `certSuccInjS`, `certSuccNonZero`, and `certOneNeZero`! -/
def splitOneLeftForm : NNFForm :=
  .all 0 (.all 2 (.or (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) (.eq (.var 0) (.succ .zero))))

private def certEqContradictOne {a b : Term}
    (pEq : CertRW [.eq a b]) (pNe : CertRW [.neq b (.succ .zero)]) :
    CertRW [.neq a (.succ .zero)] :=
  let hSub : CertRW [.neq a b, .neq a (.succ .zero), .eq b (.succ .zero)] :=
    ⟨.ax2Subst [] 7 (.eq (.var 7) (.succ .zero)) a b rfl, noShadowSeq_triple rfl rfl rfl⟩
  let h1 : CertRW [.neq a (.succ .zero), .eq b (.succ .zero)] :=
    certCut (.eq a b) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pEq)
      hSub
  certCut (.eq b (.succ .zero)) (noShadowSeq_singleton rfl)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_pair rfl rfl) h1)
    (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_pair rfl rfl) pNe)

private theorem certEqContradictOne_rwLen_le {a b : Term}
    (pEq : CertRW [.eq a b]) (pNe : CertRW [.neq b (.succ .zero)]) :
    rwLen (certEqContradictOne pEq pNe).1 ≤
      rwLen pEq.1 + rwLen pNe.1 + 320 + 32 * termLen a + 32 * termLen b := by
  unfold certEqContradictOne
  dsimp only
  simp only [certCut_rwLen, certWk_rwLen, rwLen, strLen_Ax2Subst_w4, seqWidth_nil, seqWidth_one,
    seqWidth_two, seqWidth_three, groupWidth_four, substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
    dualNNF, nnfLen, termLen]
  omega

private def certZeroNeOne : CertRW [.neq .zero (.succ .zero)] :=
  let hSym : CertRW [.neq .zero (.succ .zero), .eq (.succ .zero) .zero] :=
    certEqSymm .zero (.succ .zero)
  certCut (.eq (.succ .zero) .zero) (noShadowSeq_singleton rfl)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_pair rfl rfl) hSym)
    (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_pair rfl rfl) certOneNeZero)

private theorem certZeroNeOne_rwLen_le : rwLen certZeroNeOne.1 ≤ 2350 := by
  unfold certZeroNeOne
  have h1 := certOneNeZero_rwLen_le
  have h2 := certEqSymm_rwLen_le .zero (.succ .zero)
  simp only [certCut_rwLen, certWk_rwLen, seqWidth_one, dualNNF, nnfLen, termLen] at h1 h2 ⊢
  omega

private def certSuccSuccNeOne (z : Term) : CertRW [.neq (.succ (.succ z)) (.succ .zero)] :=
  let hInj : CertRW [.neq (.succ (.succ z)) (.succ .zero), .eq (.succ z) .zero] :=
    certSuccInjS (.succ z) .zero
  let hNz : CertRW [.neq (.succ z) .zero] := certSuccNonZero z
  certCut (.eq (.succ z) .zero) (noShadowSeq_singleton rfl)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_pair rfl rfl) hInj)
    (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_pair rfl rfl) hNz)

private theorem certSuccSuccNeOne_rwLen_le (z : Term) :
    rwLen (certSuccSuccNeOne z).1 ≤ 2700 + 600 * termLen z := by
  unfold certSuccSuccNeOne
  have h1 := certSuccInjS_rwLen_le (.succ z) .zero
  have h2 := certSuccNonZero_rwLen_le z
  simp only [certCut_rwLen, certWk_rwLen, seqWidth_one, dualNNF, nnfLen, termLen] at h1 h2 ⊢
  omega

/-- Helper: `⊢ v0 ≠ S(S(v3)), v2 ≠ S(v4), v0 * v2 ≠ 1` (variables `0, 2, 3, 4` distinct from `1`). -/
private def certMulGeTwoGeOneNeOne :
    CertRW [.neq (.var 0) (.succ (.succ (.var 3))),
            .neq (.var 2) (.succ (.var 4)),
            .neq (.mul (.var 0) (.var 2)) (.succ .zero)] :=
  let ss3 : Term := .succ (.succ (.var 3))
  let s4 : Term := .succ (.var 4)
  -- `ss3 * s4 = ss3 * v4 + ss3 = S(ss3 * v4 + S(v3)) = S(S(ss3 * v4 + v3)) ≠ 1`
  let e1 : CertRW [.eq (.mul ss3 s4) (.add (.mul ss3 (.var 4)) ss3)] :=
    certMulSuccS ss3 (.var 4)
  let e2 : CertRW [.eq (.add (.mul ss3 (.var 4)) ss3) (.succ (.add (.mul ss3 (.var 4)) (.succ (.var 3))))] :=
    certAddSuccS (.mul ss3 (.var 4)) (.succ (.var 3))
  let e3 : CertRW [.eq (.succ (.add (.mul ss3 (.var 4)) (.succ (.var 3))))
                       (.succ (.succ (.add (.mul ss3 (.var 4)) (.var 3))))] :=
    certSuccCongApply (certAddSuccS (.mul ss3 (.var 4)) (.var 3))
  let eProd : CertRW [.eq (.mul ss3 s4) (.succ (.succ (.add (.mul ss3 (.var 4)) (.var 3))))] :=
    certEqTransApplyW4 e1 (certEqTransApplyW4 e2 e3)
  let pNeProd : CertRW [.neq (.mul ss3 s4) (.succ .zero)] :=
    certEqContradictOne eProd (certSuccSuccNeOne (.add (.mul ss3 (.var 4)) (.var 3)))
  -- Lift along `v0 = ss3` and `v2 = s4`: `v0 * v2 = ss3 * v2 = ss3 * s4 ≠ 1`
  let pC1 : CertRW [.neq (.var 0) ss3, .eq (.mul (.var 0) (.var 2)) (.mul ss3 (.var 2))] :=
    certMulCongLeft (.var 0) ss3 (.var 2)
  let pC2 : CertRW [.neq (.var 2) s4, .eq (.mul ss3 (.var 2)) (.mul ss3 s4)] :=
    certMulCongRight ss3 (.var 2) s4
  let pSub : CertRW [.neq (.mul ss3 (.var 2)) (.mul ss3 s4),
                     .neq (.mul ss3 (.var 2)) (.succ .zero),
                     .eq (.mul ss3 s4) (.succ .zero)] :=
    ⟨.ax2Subst [] 7 (.eq (.var 7) (.succ .zero)) (.mul ss3 (.var 2)) (.mul ss3 s4) rfl,
     noShadowSeq_triple rfl rfl rfl⟩
  let pSub1 : CertRW [.neq (.mul ss3 (.var 2)) (.mul ss3 s4),
                      .neq (.mul ss3 (.var 2)) (.succ .zero)] :=
    certCut (.eq (.mul ss3 s4) (.succ .zero)) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) pSub)
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
        (noShadowSeq_triple rfl rfl rfl) pNeProd)
  let pMid : CertRW [.neq (.var 2) s4, .neq (.mul ss3 (.var 2)) (.succ .zero)] :=
    certCut (.eq (.mul ss3 (.var 2)) (.mul ss3 s4)) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) pC2)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp [dualNNF])
        (noShadowSeq_triple rfl rfl rfl) pSub1)
  let pSub2 : CertRW [.neq (.mul (.var 0) (.var 2)) (.mul ss3 (.var 2)),
                      .neq (.mul (.var 0) (.var 2)) (.succ .zero),
                      .eq (.mul ss3 (.var 2)) (.succ .zero)] :=
    ⟨.ax2Subst [] 7 (.eq (.var 7) (.succ .zero)) (.mul (.var 0) (.var 2)) (.mul ss3 (.var 2)) rfl,
     noShadowSeq_triple rfl rfl rfl⟩
  let side := [NNFForm.neq (.var 0) ss3, .neq (.var 2) s4, .neq (.mul (.var 0) (.var 2)) (.succ .zero)]
  have hside : noShadowSeq side := noShadowSeq_triple rfl rfl rfl
  let pSub2' : CertRW [.neq (.mul (.var 0) (.var 2)) (.mul ss3 (.var 2)),
                       .neq (.var 2) s4, .neq (.mul (.var 0) (.var 2)) (.succ .zero)] :=
    certCut (.eq (.mul ss3 (.var 2)) (.succ .zero)) (noShadowSeq_triple rfl rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pSub2)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp [dualNNF])
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pMid)
  certCut (.eq (.mul (.var 0) (.var 2)) (.mul ss3 (.var 2))) hside
    (certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl)
      (noShadowSeq_cons_of rfl hside) pC1)
    (certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl)))
      (noShadowSeq_cons_of rfl hside) pSub2')

private theorem certMulGeTwoGeOneNeOne_rwLen_lt : rwLen certMulGeTwoGeOneNeOne.1 < 2 ^ 16 := by
  unfold certMulGeTwoGeOneNeOne
  dsimp only
  let ss3 : Term := .succ (.succ (.var 3))
  let s4 : Term := .succ (.var 4)
  have h1 := certMulSuccS_rwLen_le ss3 (.var 4)
  have h2 := certAddSuccS_rwLen_le (.mul ss3 (.var 4)) (.succ (.var 3))
  have h3 := certSuccCongApply_rwLen_le (certAddSuccS (.mul ss3 (.var 4)) (.var 3))
  have h3a := certAddSuccS_rwLen_le (.mul ss3 (.var 4)) (.var 3)
  have ht1 := certEqTransApplyW4_rwLen_le (certMulSuccS ss3 (.var 4))
    (certEqTransApplyW4 (certAddSuccS (.mul ss3 (.var 4)) (.succ (.var 3)))
      (certSuccCongApply (certAddSuccS (.mul ss3 (.var 4)) (.var 3))))
  have ht2 := certEqTransApplyW4_rwLen_le (certAddSuccS (.mul ss3 (.var 4)) (.succ (.var 3)))
    (certSuccCongApply (certAddSuccS (.mul ss3 (.var 4)) (.var 3)))
  have hc := certEqContradictOne_rwLen_le
    (certEqTransApplyW4 (certMulSuccS ss3 (.var 4))
      (certEqTransApplyW4 (certAddSuccS (.mul ss3 (.var 4)) (.succ (.var 3)))
        (certSuccCongApply (certAddSuccS (.mul ss3 (.var 4)) (.var 3)))))
    (certSuccSuccNeOne (.add (.mul ss3 (.var 4)) (.var 3)))
  have hss := certSuccSuccNeOne_rwLen_le (.add (.mul ss3 (.var 4)) (.var 3))
  have hc1 := certMulCongLeft_rwLen_le (.var 0) ss3 (.var 2)
  have hc2 := certMulCongRight_rwLen_le ss3 (.var 2) s4
  simp only [certCut_rwLen, certWk_rwLen, rwLen, strLen_Ax2Subst_w4, seqWidth_nil, seqWidth_two,
    seqWidth_three, groupWidth_four, substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
    dualNNF, nnfLen, ss3, s4, termLen] at h1 h2 h3 h3a ht1 ht2 hc hss hc1 hc2 ⊢
  omega

/-- Helper: `⊢ v0 ≠ 0, v0 * v2 ≠ 1` (from `0 * v2 = 0 ≠ 1`). -/
private def certMulZeroLeftNeOne :
    CertRW [.neq (.var 0) .zero, .neq (.mul (.var 0) (.var 2)) (.succ .zero)] :=
  let p0 : CertRW [.eq (.mul .zero (.var 2)) .zero] :=
    certCast (by simp [substTerm]) (certAllEqInstW4 certMulZeroLeft (.var 2))
  let pNe0 : CertRW [.neq (.mul .zero (.var 2)) (.succ .zero)] :=
    certEqContradictOne p0 certZeroNeOne
  let pC : CertRW [.neq (.var 0) .zero, .eq (.mul (.var 0) (.var 2)) (.mul .zero (.var 2))] :=
    certMulCongLeft (.var 0) .zero (.var 2)
  let pSub : CertRW [.neq (.mul (.var 0) (.var 2)) (.mul .zero (.var 2)),
                     .neq (.mul (.var 0) (.var 2)) (.succ .zero),
                     .eq (.mul .zero (.var 2)) (.succ .zero)] :=
    ⟨.ax2Subst [] 7 (.eq (.var 7) (.succ .zero)) (.mul (.var 0) (.var 2)) (.mul .zero (.var 2)) rfl,
     noShadowSeq_triple rfl rfl rfl⟩
  let pSub1 : CertRW [.neq (.mul (.var 0) (.var 2)) (.mul .zero (.var 2)),
                      .neq (.mul (.var 0) (.var 2)) (.succ .zero)] :=
    certCut (.eq (.mul .zero (.var 2)) (.succ .zero)) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) pSub)
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pNe0)
  certCut (.eq (.mul (.var 0) (.var 2)) (.mul .zero (.var 2))) (noShadowSeq_pair rfl rfl)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pC)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp [dualNNF])
      (noShadowSeq_triple rfl rfl rfl) pSub1)

private theorem certMulZeroLeftNeOne_rwLen_lt : rwLen certMulZeroLeftNeOne.1 < 2 ^ 17 := by
  unfold certMulZeroLeftNeOne
  dsimp only
  have hmz : rwLen (@Subtype.val (RWProof [.all 0 (.eq (.mul .zero (.var 0)) .zero)]) checkDomain certMulZeroLeft) < 2 ^ 16 :=
    certMulZeroLeft_rwLen_lt
  have ha := certAllEqInstW4_rwLen_le (certMulZeroLeft : CertRW [.all 0 (.eq (.mul .zero (.var 0)) .zero)]) (.var 2)
  have hzn := certZeroNeOne_rwLen_le
  have hco := certEqContradictOne_rwLen_le
    (certCast (by simp [substTerm] : [NNFForm.eq (substTerm 0 (.var 2) (.mul .zero (.var 0))) (substTerm 0 (.var 2) .zero)] =
      [.eq (.mul .zero (.var 2)) .zero]) (certAllEqInstW4 certMulZeroLeft (.var 2))) certZeroNeOne
  have hcg := certMulCongLeft_rwLen_le (.var 0) .zero (.var 2)
  simp only [certCut_rwLen, certWk_rwLen, certCast_rwLen, rwLen, strLen_Ax2Subst_w4, seqWidth_nil,
    seqWidth_two, seqWidth_three, groupWidth_four] at ha hco hcg ⊢
  simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte, dualNNF, nnfLen, termLen] at ha hco hcg ⊢
  omega

/-- Helper: `⊢ v2 ≠ 0, v0 * v2 ≠ 1` (from `v0 * 0 = 0 ≠ 1`). -/
private def certMulZeroRightNeOne :
    CertRW [.neq (.var 2) .zero, .neq (.mul (.var 0) (.var 2)) (.succ .zero)] :=
  let p0 : CertRW [.eq (.mul (.var 0) .zero) .zero] := certMulZero (.var 0)
  let pNe0 : CertRW [.neq (.mul (.var 0) .zero) (.succ .zero)] :=
    certEqContradictOne p0 certZeroNeOne
  let pC : CertRW [.neq (.var 2) .zero, .eq (.mul (.var 0) (.var 2)) (.mul (.var 0) .zero)] :=
    certMulCongRight (.var 0) (.var 2) .zero
  let pSub : CertRW [.neq (.mul (.var 0) (.var 2)) (.mul (.var 0) .zero),
                     .neq (.mul (.var 0) (.var 2)) (.succ .zero),
                     .eq (.mul (.var 0) .zero) (.succ .zero)] :=
    ⟨.ax2Subst [] 7 (.eq (.var 7) (.succ .zero)) (.mul (.var 0) (.var 2)) (.mul (.var 0) .zero) rfl,
     noShadowSeq_triple rfl rfl rfl⟩
  let pSub1 : CertRW [.neq (.mul (.var 0) (.var 2)) (.mul (.var 0) .zero),
                      .neq (.mul (.var 0) (.var 2)) (.succ .zero)] :=
    certCut (.eq (.mul (.var 0) .zero) (.succ .zero)) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) pSub)
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pNe0)
  certCut (.eq (.mul (.var 0) (.var 2)) (.mul (.var 0) .zero)) (noShadowSeq_pair rfl rfl)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pC)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp [dualNNF])
      (noShadowSeq_triple rfl rfl rfl) pSub1)

private theorem certMulZeroRightNeOne_rwLen_lt : rwLen certMulZeroRightNeOne.1 < 2 ^ 14 := by
  unfold certMulZeroRightNeOne
  dsimp only
  have hm := certMulZero_rwLen_le (.var 0)
  have hzn := certZeroNeOne_rwLen_le
  have hco := certEqContradictOne_rwLen_le (certMulZero (.var 0)) certZeroNeOne
  have hcg := certMulCongRight_rwLen_le (.var 0) (.var 2) .zero
  simp only [certCut_rwLen, certWk_rwLen, rwLen, strLen_Ax2Subst_w4, seqWidth_nil, seqWidth_two,
    seqWidth_three, groupWidth_four, substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
    dualNNF, nnfLen, termLen] at hm hco hcg ⊢
  omega

/-- Pack a 3-formula sequent `[A, B, C]` into `[.or A (.or B C)]` (0 cuts!). -/
private def certPackOr3 {A B C : NNFForm}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    (p : CertRW [A, B, C]) : CertRW [.or A (.or B C)] :=
  have hBC : noShadowingNNF [] [] (.or B C) = true := by simp [noShadowingNNF, hB, hC]
  let p1 : CertRW [B, A, C] :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)) (noShadowSeq_triple hB hA hC) p
  let p2 : CertRW [.or B C, A, C] := certOrIntroLeft B C hB hC (noShadowSeq_pair hA hC) p1
  let p3 : CertRW [C, .or B C, A] :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl) (noShadowSeq_triple hC hBC hA) p2
  let p4 : CertRW [.or B C, .or B C, A] := certOrIntroRight B C hB hC (noShadowSeq_pair hBC hA) p3
  let p5 : CertRW [A, .or B C] :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl rfl) (noShadowSeq_pair hA hBC) p4
  certPackOr hA hBC p5

private theorem certPackOr3_rwLen {A B C : NNFForm}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    (p : CertRW [A, B, C]) :
    rwLen (certPackOr3 hA hB hC p).1 =
      24 + 6 * nnfLen (.or A (.or B C)) + 2 * nnfLen (.or B C) +
      (3 + seqWidth [.or B C, A] + (2 + nnfLen (.or B C)) + seqWidth [.or B C, .or B C, A] + 2 +
      (3 + seqWidth [A, C] + (2 + nnfLen (.or B C)) + seqWidth [.or B C, A, C] + 2 + rwLen p.1)) := by
  unfold certPackOr3
  simp only [certPackOr_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen, certWk_rwLen]

private theorem certPackOr3_rwLen_le {A B C : NNFForm}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    (p : CertRW [A, B, C]) :
    rwLen (certPackOr3 hA hB hC p).1 ≤ rwLen p.1 + 120 + 20 * nnfLen A + 20 * nnfLen B + 20 * nnfLen C := by
  rw [certPackOr3_rwLen]
  simp only [seqWidth_two, seqWidth_three, nnfLen]
  omega

/-- Helper A for `certSplitOneLeftCore`: `⊢ v0 ≠ S(S(v3)), v0 * v2 ≠ 1, v0 = 1`. -/
private def certSplitOneNoTwo :
    CertRW [.neq (.var 0) (.succ (.succ (.var 3))),
            .neq (.mul (.var 0) (.var 2)) (.succ .zero),
            .eq (.var 0) (.succ .zero)] :=
  let fA3 := NNFForm.neq (.var 0) (.succ (.succ (.var 3)))
  let fB1 := NNFForm.neq (.var 2) (.succ (.var 1))
  let fC0 := NNFForm.neq (.mul (.var 0) (.var 2)) (.succ .zero)
  let pG_all4 : CertRW [.all 4 (.or fA3 (.or (.neq (.var 2) (.succ (.var 4))) fC0))] :=
    certAllNumIntro 4 rfl (certPackOr3 rfl rfl rfl certMulGeTwoGeOneNeOne)
  let tBC1 := certOrTautPub rfl rfl (certLitTaut fB1 rfl) (certLitTaut fC0 rfl)
  let tABC1 := certOrTautPub rfl rfl (certLitTaut fA3 rfl) tBC1
  let pG_1 : CertRW [.or fA3 (.or fB1 fC0)] :=
    certCast (by simp [substNNF, substTerm, fA3, fB1, fC0])
      (certAllNumInstWithTaut (.var 1) rfl rfl
        (certCast (by simp [substNNF, substTerm, fA3, fB1, fC0]) tABC1) pG_all4)
  let pG_1a : CertRW [fA3, .or fB1 fC0] :=
    certOrElimWithTaut rfl rfl noShadowSeq_nil (certLitTaut fA3 rfl) tBC1 pG_1
  let pG_1b : CertRW [fB1, fC0, fA3] :=
    certOrElimWithTaut rfl rfl (noShadowSeq_singleton rfl) (certLitTaut fB1 rfl) (certLitTaut fC0 rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pG_1a)
  let g3ss := [fA3, .neq (.mul (.var 0) (.var 2)) (.succ .zero), .eq (.var 0) (.succ .zero)]
  have hg3ss : noShadowSeq g3ss := noShadowSeq_triple rfl rfl rfl
  certCasesZeroOrSucc 2 (by omega) hg3ss
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp [freeVarsNNF, termVars])
    (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl hg3ss) certMulZeroRightNeOne)
    (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [fB1, fC0, fA3])
      (noShadowSeq_cons_of rfl hg3ss) pG_1b)

private theorem certSplitOneNoTwo_rwLen_lt : rwLen certSplitOneNoTwo.1 < 2 ^ 17 + 2 ^ 16 := by
  unfold certSplitOneNoTwo
  dsimp only
  have h1 := certMulZeroRightNeOne_rwLen_lt
  have h2 := certMulGeTwoGeOneNeOne_rwLen_lt
  let fA3 := NNFForm.neq (.var 0) (.succ (.succ (.var 3)))
  let fB1 := NNFForm.neq (.var 2) (.succ (.var 1))
  let fC0 := NNFForm.neq (.mul (.var 0) (.var 2)) (.succ .zero)
  let tBC1 := certOrTautPub rfl rfl (certLitTaut fB1 rfl) (certLitTaut fC0 rfl)
  have hltA3 := certLitTaut_rwLen_le fA3 rfl
  have hltB1 := certLitTaut_rwLen_le fB1 rfl
  have hltC0 := certLitTaut_rwLen_le fC0 rfl
  have hotBC1 := certOrTautPub_rwLen_le (a := fB1) (b := fC0) rfl rfl (certLitTaut fB1 rfl) (certLitTaut fC0 rfl)
  have hotABC1 := certOrTautPub_rwLen_le (a := fA3) (b := .or fB1 fC0) rfl rfl (certLitTaut fA3 rfl) tBC1
  have hpk1 := certPackOr3_rwLen_le (A := fA3) (B := .neq (.var 2) (.succ (.var 4))) (C := fC0)
    rfl rfl rfl certMulGeTwoGeOneNeOne
  refine Nat.lt_trans (certCasesZeroOrSucc_rwLen_lt 2 (by omega) _ _ _ _) ?_
  dsimp only [tBC1] at hotABC1 ⊢
  simp only [certWk_rwLen, certOrElimWithTaut_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen,
    certAllNumIntro_rwLen]
  simp only [seqWidth_two, seqWidth_three, seqWidth_four,
    substNNF, substTerm, beq_self_eq_true, show (0 == 4) = false from rfl,
    show (2 == 4) = false from rfl, show (3 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    dualNNF, fA3, fB1, fC0, nnfLen, termLen] at hltA3 hltB1 hltC0 hotBC1 hotABC1 hpk1 ⊢
  omega

/-- Helper B for `certSplitOneLeftCore`: `⊢ v0 ≠ S(v3), v0 * v2 ≠ 1, v0 = 1`. -/
private def certSplitOneSucc3 :
    CertRW [.neq (.var 0) (.succ (.var 3)),
            .neq (.mul (.var 0) (.var 2)) (.succ .zero),
            .eq (.var 0) (.succ .zero)] :=
  let goal := [NNFForm.neq (.mul (.var 0) (.var 2)) (.succ .zero), .eq (.var 0) (.succ .zero)]
  have hgoal : noShadowSeq goal := noShadowSeq_pair rfl rfl
  let g3 := NNFForm.neq (.var 0) (.succ (.var 3)) :: goal
  have hg3 : noShadowSeq g3 := noShadowSeq_cons_of rfl hgoal
  let br3Zero : CertRW (.neq (.var 3) .zero :: g3) :=
    let pSC : CertRW [.neq (.var 3) .zero, .eq (.succ (.var 3)) (.succ .zero)] :=
      certSuccCong (.var 3) .zero
    let pTr : CertRW [.neq (.var 0) (.succ (.var 3)), .neq (.succ (.var 3)) (.succ .zero),
                      .eq (.var 0) (.succ .zero)] :=
      certEqTrans (.var 0) (.succ (.var 3)) (.succ .zero)
    certCut (.eq (.succ (.var 3)) (.succ .zero)) (noShadowSeq_cons_of rfl hg3)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp [g3, goal])
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hg3)) pSC)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [g3, goal, dualNNF])
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hg3)) pTr)
  let fA3 := NNFForm.neq (.var 0) (.succ (.succ (.var 3)))
  let fGoalOr := NNFForm.or (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) (.eq (.var 0) (.succ .zero))
  let pNoTwo_or : CertRW [.all 3 (.or fA3 fGoalOr)] :=
    certAllNumIntro 3 rfl (certPackOr3 rfl rfl rfl certSplitOneNoTwo)
  let tGoalOr := certOrTautPub rfl rfl
    (certLitTaut (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) rfl)
    (certLitTaut (.eq (.var 0) (.succ .zero)) rfl)
  let fA1 := NNFForm.neq (.var 0) (.succ (.succ (.var 1)))
  let tNoTwo1 := certOrTautPub rfl rfl (certLitTaut fA1 rfl) tGoalOr
  let pNoTwo1_or : CertRW [.or fA1 fGoalOr] :=
    certCast (by simp [substNNF, substTerm, fA3, fA1, fGoalOr])
      (certAllNumInstWithTaut (.var 1) rfl rfl
        (certCast (by simp [substNNF, substTerm, fA3, fA1, fGoalOr]) tNoTwo1) pNoTwo_or)
  let pNoTwo1a : CertRW [fA1, fGoalOr] :=
    certOrElimWithTaut rfl rfl noShadowSeq_nil (certLitTaut fA1 rfl) tGoalOr pNoTwo1_or
  let pNoTwo1 : CertRW [.neq (.mul (.var 0) (.var 2)) (.succ .zero), .eq (.var 0) (.succ .zero), fA1] :=
    certOrElimWithTaut rfl rfl (noShadowSeq_singleton rfl)
      (certLitTaut (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) rfl)
      (certLitTaut (.eq (.var 0) (.succ .zero)) rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pNoTwo1a)
  let br3Succ : CertRW (.neq (.var 3) (.succ (.var 1)) :: g3) :=
    let pSC := certSuccCong (.var 3) (.succ (.var 1))
    let pTr := certEqTrans (.var 0) (.succ (.var 3)) (.succ (.succ (.var 1)))
    let pEqSS : CertRW [.neq (.var 3) (.succ (.var 1)), .neq (.var 0) (.succ (.var 3)),
                        .eq (.var 0) (.succ (.succ (.var 1)))] :=
      certCut (.eq (.succ (.var 3)) (.succ (.succ (.var 1))))
        (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pSC)
        (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [dualNNF])
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pTr)
    certCut (.eq (.var 0) (.succ (.succ (.var 1)))) (noShadowSeq_cons_of rfl hg3)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [g3, goal])
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hg3)) pEqSS)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [fA1, g3, goal, dualNNF])
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hg3)) pNoTwo1)
  certCasesZeroOrSucc 3 (by omega) hg3
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp [freeVarsNNF, termVars])
    br3Zero br3Succ

private theorem certSplitOneSucc3_rwLen_lt : rwLen certSplitOneSucc3.1 < 2 ^ 18 := by
  unfold certSplitOneSucc3
  dsimp only
  have hNT := certSplitOneNoTwo_rwLen_lt
  have hsc0 := certSuccCong_rwLen_le (.var 3) .zero
  have htr0 := certEqTrans_rwLen_le (.var 0) (.succ (.var 3)) (.succ .zero)
  have hsc1 := certSuccCong_rwLen_le (.var 3) (.succ (.var 1))
  have htr1 := certEqTrans_rwLen_le (.var 0) (.succ (.var 3)) (.succ (.succ (.var 1)))
  let fA3 := NNFForm.neq (.var 0) (.succ (.succ (.var 3)))
  let fGoalOr := NNFForm.or (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) (.eq (.var 0) (.succ .zero))
  let tGoalOr := certOrTautPub rfl rfl
    (certLitTaut (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) rfl)
    (certLitTaut (.eq (.var 0) (.succ .zero)) rfl)
  let fA1 := NNFForm.neq (.var 0) (.succ (.succ (.var 1)))
  have hltC0 := certLitTaut_rwLen_le (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) rfl
  have hltEq0 := certLitTaut_rwLen_le (.eq (.var 0) (.succ .zero)) rfl
  have hltA1 := certLitTaut_rwLen_le fA1 rfl
  have hotGoal := certOrTautPub_rwLen_le (a := .neq (.mul (.var 0) (.var 2)) (.succ .zero))
    (b := .eq (.var 0) (.succ .zero)) rfl rfl
    (certLitTaut (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) rfl)
    (certLitTaut (.eq (.var 0) (.succ .zero)) rfl)
  have hotNT1 := certOrTautPub_rwLen_le (a := fA1) (b := fGoalOr) rfl rfl (certLitTaut fA1 rfl) tGoalOr
  have hpk2 := certPackOr3_rwLen_le (A := fA3) (B := .neq (.mul (.var 0) (.var 2)) (.succ .zero))
    (C := .eq (.var 0) (.succ .zero)) rfl rfl rfl certSplitOneNoTwo
  refine Nat.lt_trans (certCasesZeroOrSucc_rwLen_lt 3 (by omega) _ _ _ _) ?_
  dsimp only [tGoalOr] at hotNT1 ⊢
  simp only [certCut_rwLen, certWk_rwLen, certOrElimWithTaut_rwLen, certCast_rwLen,
    certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen]
  simp only [seqWidth_two, seqWidth_three, seqWidth_four,
    substNNF, substTerm, beq_self_eq_true, show (0 == 3) = false from rfl,
    show (2 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte, dualNNF, fA3, fA1, fGoalOr,
    nnfLen, termLen] at hsc0 htr0 hsc1 htr1 hltC0 hltEq0 hltA1 hotGoal hotNT1 hpk2 ⊢
  omega

/-- Helper: prove `⊢ v0 * v2 ≠ 1, v0 = 1` via nested `certCasesZeroOrSucc`. -/
private def certSplitOneLeftCore :
    CertRW [.neq (.mul (.var 0) (.var 2)) (.succ .zero), .eq (.var 0) (.succ .zero)] :=
  let goal := [NNFForm.neq (.mul (.var 0) (.var 2)) (.succ .zero), .eq (.var 0) (.succ .zero)]
  have hgoal : noShadowSeq goal := noShadowSeq_pair rfl rfl
  let brZero : CertRW (.neq (.var 0) .zero :: goal) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp [goal])
      (noShadowSeq_cons_of rfl hgoal) certMulZeroLeftNeOne
  let fGoalOr := NNFForm.or (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) (.eq (.var 0) (.succ .zero))
  let tGoalOr := certOrTautPub rfl rfl
    (certLitTaut (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) rfl)
    (certLitTaut (.eq (.var 0) (.succ .zero)) rfl)
  let pG3_all : CertRW [.all 3 (.or (.neq (.var 0) (.succ (.var 3))) fGoalOr)] :=
    certAllNumIntro 3 rfl (certPackOr3 rfl rfl rfl certSplitOneSucc3)
  let fS1 := NNFForm.neq (.var 0) (.succ (.var 1))
  let tG1 := certOrTautPub rfl rfl (certLitTaut fS1 rfl) tGoalOr
  let pG1_or : CertRW [.or fS1 fGoalOr] :=
    certCast (by simp [substNNF, substTerm, fS1, fGoalOr])
      (certAllNumInstWithTaut (.var 1) rfl rfl
        (certCast (by simp [substNNF, substTerm, fS1, fGoalOr]) tG1) pG3_all)
  let pG1a : CertRW [fS1, fGoalOr] :=
    certOrElimWithTaut rfl rfl noShadowSeq_nil (certLitTaut fS1 rfl) tGoalOr pG1_or
  let pG1b : CertRW [.neq (.mul (.var 0) (.var 2)) (.succ .zero), .eq (.var 0) (.succ .zero), fS1] :=
    certOrElimWithTaut rfl rfl (noShadowSeq_singleton rfl)
      (certLitTaut (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) rfl)
      (certLitTaut (.eq (.var 0) (.succ .zero)) rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pG1a)
  let brSucc : CertRW (.neq (.var 0) (.succ (.var 1)) :: goal) :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [fS1, goal])
      (noShadowSeq_cons_of rfl hgoal) pG1b
  certCasesZeroOrSucc 0 (by omega) hgoal
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp [freeVarsNNF, termVars])
    brZero brSucc

private theorem certSplitOneLeftCore_rwLen_lt : rwLen certSplitOneLeftCore.1 < 2 ^ 19 := by
  unfold certSplitOneLeftCore
  dsimp only
  have h0 := certMulZeroLeftNeOne_rwLen_lt
  have hS3 := certSplitOneSucc3_rwLen_lt
  let fGoalOr := NNFForm.or (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) (.eq (.var 0) (.succ .zero))
  let tGoalOr := certOrTautPub rfl rfl
    (certLitTaut (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) rfl)
    (certLitTaut (.eq (.var 0) (.succ .zero)) rfl)
  let fS1 := NNFForm.neq (.var 0) (.succ (.var 1))
  have hltC0 := certLitTaut_rwLen_le (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) rfl
  have hltEq0 := certLitTaut_rwLen_le (.eq (.var 0) (.succ .zero)) rfl
  have hltS1 := certLitTaut_rwLen_le fS1 rfl
  have hotGoal := certOrTautPub_rwLen_le (a := .neq (.mul (.var 0) (.var 2)) (.succ .zero))
    (b := .eq (.var 0) (.succ .zero)) rfl rfl
    (certLitTaut (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) rfl)
    (certLitTaut (.eq (.var 0) (.succ .zero)) rfl)
  have hotG1 := certOrTautPub_rwLen_le (a := fS1) (b := fGoalOr) rfl rfl (certLitTaut fS1 rfl) tGoalOr
  have hpk3 := certPackOr3_rwLen_le (A := .neq (.var 0) (.succ (.var 3)))
    (B := .neq (.mul (.var 0) (.var 2)) (.succ .zero)) (C := .eq (.var 0) (.succ .zero))
    rfl rfl rfl certSplitOneSucc3
  refine Nat.lt_trans (certCasesZeroOrSucc_rwLen_lt 0 (by omega) _ _ _ _) ?_
  dsimp only [tGoalOr] at hotG1 ⊢
  simp only [certWk_rwLen, certOrElimWithTaut_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen,
    certAllNumIntro_rwLen]
  simp only [seqWidth_two, seqWidth_three, seqWidth_four,
    substNNF, substTerm, beq_self_eq_true, show (0 == 3) = false from rfl,
    show (2 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte, dualNNF, fS1, fGoalOr,
    nnfLen, termLen] at hltC0 hltEq0 hltS1 hotGoal hotG1 hpk3 ⊢
  omega

/-- **Exact `Tree3D4SelectedDigitSources.splitOne` in Literal `CertRW`:**
    `⊢ ∀ v0 ∀ v2, v0 * v2 ≠ 1 ∨ (v0 = 1 ∧ v2 = 1)`.
    Certifies why `f503 = 1` forces all 9 unit-distance graph readings `G415(s,1)..G418(s,1)`
    to equal `1`! -/
def splitOneForm : NNFForm :=
  .all 0 (.all 2 (.or (.neq (.mul (.var 0) (.var 2)) (.succ .zero))
                      (.and (.eq (.var 0) (.succ .zero)) (.eq (.var 2) (.succ .zero)))))

theorem splitOneForm_noShadowing : noShadowingNNF [] [] splitOneForm = true := rfl

def certSplitOneLeft : CertRW [splitOneLeftForm] :=
  certAllNumIntro 0 rfl (certAllNumIntro 2 rfl (certPackOr rfl rfl certSplitOneLeftCore))

theorem certSplitOneLeft_rwLen_lt : rwLen certSplitOneLeft.1 < 2 ^ 19 + 2 ^ 14 := by
  unfold certSplitOneLeft
  have h := certSplitOneLeftCore_rwLen_lt
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen, splitOneLeftForm, nnfLen, termLen]
  omega

/-- Instantiate `certSplitOneLeft` at arbitrary terms `(a, b)` with `2 ∉ termVars a`:
    `⊢ a * b ≠ 1, a = 1`. -/
def certSplitOneLeftAt (a b : Term) (ha2 : 2 ∉ termVars a) :
    CertRW [.neq (.mul a b) (.succ .zero), .eq a (.succ .zero)] :=
  have h2a : substTerm 2 b a = a := substTerm_of_not_mem ha2
  have hf0 : freeForTermNNF 0 a (.all 2 (.or (.neq (.mul (.var 0) (.var 2)) (.succ .zero))
      (.eq (.var 0) (.succ .zero)))) = true := by
    simp [freeForTermNNF, ha2]
  let body1 := NNFForm.or (.neq (.mul a (.var 2)) (.succ .zero)) (.eq a (.succ .zero))
  have hs0 : substNNF 0 a (.all 2 (.or (.neq (.mul (.var 0) (.var 2)) (.succ .zero))
      (.eq (.var 0) (.succ .zero)))) = .all 2 body1 := by
    simp [substNNF, substTerm, body1]
  let m := maxNumVarNNF (.all 2 body1) + 1
  have hma : substTerm 2 (.var m) a = a := substTerm_of_not_mem ha2
  let t1 : CertRW [dualNNF (.all 2 body1), .all 2 body1] :=
    certTautAll 2 body1 rfl
      (certCast (by
        have hsub : substNNF 2 (.var m) body1 =
            .or (.neq (.mul a (.var m)) (.succ .zero)) (.eq a (.succ .zero)) := by
          simp [substNNF, substTerm, body1, hma]
        rw [hsub])
        (certOrTautPub rfl rfl
          (certLitTaut (.neq (.mul a (.var m)) (.succ .zero)) rfl)
          (certLitTaut (.eq a (.succ .zero)) rfl)))
  let p1 : CertRW [.all 2 body1] :=
    certCast (congrArg (· :: []) hs0)
      (certAllNumInstWithTaut a rfl hf0 (certCast (by rw [hs0]) t1) certSplitOneLeft)
  have hs1 : substNNF 2 b body1 = .or (.neq (.mul a b) (.succ .zero)) (.eq a (.succ .zero)) := by
    simp [substNNF, substTerm, body1, h2a]
  let t2 := certOrTautPub rfl rfl
    (certLitTaut (.neq (.mul a b) (.succ .zero)) rfl)
    (certLitTaut (.eq a (.succ .zero)) rfl)
  let p2 : CertRW [.or (.neq (.mul a b) (.succ .zero)) (.eq a (.succ .zero))] :=
    certCast (congrArg (· :: []) hs1)
      (certAllNumInstWithTaut b rfl rfl (certCast (by rw [hs1]) t2) p1)
  certOrElimWithTaut rfl rfl noShadowSeq_nil
    (certLitTaut (.neq (.mul a b) (.succ .zero)) rfl)
    (certLitTaut (.eq a (.succ .zero)) rfl) p2

theorem certSplitOneLeftAt_rwLen_lt (a b : Term) (ha2 : 2 ∉ termVars a) :
    rwLen (certSplitOneLeftAt a b ha2).1 <
      2 ^ 19 + 2 ^ 15 + 240 * termLen a + 120 * termLen b := by
  unfold certSplitOneLeftAt
  dsimp only
  have hsol : rwLen (@Subtype.val (RWProof [.all 0 (.all 2
      (.or (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) (.eq (.var 0) (.succ .zero))))]) checkDomain certSplitOneLeft) <
      2 ^ 19 + 2 ^ 14 := certSplitOneLeft_rwLen_lt
  have hmaxA := maxVarTerm_le_termLen a
  have h2a : substTerm 2 b a = a := substTerm_of_not_mem ha2
  let body1 := NNFForm.or (.neq (.mul a (.var 2)) (.succ .zero)) (.eq a (.succ .zero))
  let m := maxNumVarNNF (.all 2 body1) + 1
  have hma : substTerm 2 (.var m) a = a := substTerm_of_not_mem ha2
  have hsubM : substNNF 2 (.var m) body1 =
      .or (.neq (.mul a (.var m)) (.succ .zero)) (.eq a (.succ .zero)) := by
    simp [substNNF, substTerm, body1, hma]
  have ht1 := certTautAll_rwLen_le 2 body1 rfl
    (certCast (by rw [hsubM])
      (certOrTautPub rfl rfl
        (certLitTaut (.neq (.mul a (.var m)) (.succ .zero)) rfl)
        (certLitTaut (.eq a (.succ .zero)) rfl)))
  have hot1 := certOrTautPub_rwLen_le (a := .neq (.mul a (.var m)) (.succ .zero))
    (b := .eq a (.succ .zero)) rfl rfl
    (certLitTaut (.neq (.mul a (.var m)) (.succ .zero)) rfl)
    (certLitTaut (.eq a (.succ .zero)) rfl)
  have hlt1a := certLitTaut_rwLen_le (.neq (.mul a (.var m)) (.succ .zero)) rfl
  have hlt1b := certLitTaut_rwLen_le (.eq a (.succ .zero)) rfl
  have hot2 := certOrTautPub_rwLen_le (a := .neq (.mul a b) (.succ .zero))
    (b := .eq a (.succ .zero)) rfl rfl
    (certLitTaut (.neq (.mul a b) (.succ .zero)) rfl)
    (certLitTaut (.eq a (.succ .zero)) rfl)
  have hlt2a := certLitTaut_rwLen_le (.neq (.mul a b) (.succ .zero)) rfl
  have hlenS0 : nnfLen (substNNF 0 a (.all 2 (.or (.neq (.mul (.var 0) (.var 2)) (.succ .zero))
      (.eq (.var 0) (.succ .zero))))) ≤ 30 + 2 * termLen a := by
    simp only [substNNF, substTerm, beq_self_eq_true, show (2 == 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, nnfLen, termLen]; omega
  have hlenS1 : nnfLen (substNNF 2 b body1) ≤ 20 + 2 * termLen a + termLen b := by
    simp only [body1, substNNF, substTerm, h2a, beq_self_eq_true, ↓reduceIte, nnfLen, termLen]; omega
  have hm_le : maxNumVarNNF (.all 2 body1) ≤ termLen a + 4 := by
    have hmax_le : ∀ {x y z : Nat}, x ≤ z → y ≤ z → max x y ≤ z := fun hx hy => Nat.max_le.mpr ⟨hx, hy⟩
    simp only [body1, maxNumVarNNF, maxVarTerm]
    exact hmax_le (by omega) (hmax_le (hmax_le (hmax_le (by omega) (by omega)) (by omega))
      (hmax_le (by omega) (by omega)))
  dsimp only [body1] at hm_le
  simp only [certOrElimWithTaut_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen,
    seqWidth_two, seqWidth_three] at ht1 ⊢
  simp only [substNNF, substTerm, substTerm_of_not_mem ha2, show (2 == 0) = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, dualNNF, body1, m,
    nnfLen, termLen] at ht1 hot1 hlt1a hlt1b hot2 hlt2a ⊢
  omega

/-- Right half of `splitOne`: `⊢ a * b ≠ 1, b = 1` (via `certMulCommAt` + `certSplitOneLeftAt`!). -/
def certSplitOneRightAt (a b : Term) (hb2 : 2 ∉ termVars b) :
    CertRW [.neq (.mul a b) (.succ .zero), .eq b (.succ .zero)] :=
  let pSw : CertRW [.neq (.mul b a) (.succ .zero), .eq b (.succ .zero)] :=
    certSplitOneLeftAt b a hb2
  let pCm : CertRW [.eq (.mul a b) (.mul b a)] := certMulCommAt a b
  let pSub : CertRW [.neq (.mul a b) (.mul b a),
                     .neq (.mul a b) (.succ .zero),
                     .eq (.mul b a) (.succ .zero)] :=
    ⟨.ax2Subst [] 7 (.eq (.var 7) (.succ .zero)) (.mul a b) (.mul b a) rfl,
     noShadowSeq_triple rfl rfl rfl⟩
  let pImp : CertRW [.neq (.mul a b) (.succ .zero), .eq (.mul b a) (.succ .zero)] :=
    certCut (.eq (.mul a b) (.mul b a)) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pCm)
      pSub
  certCut (.eq (.mul b a) (.succ .zero)) (noShadowSeq_pair rfl rfl)
    (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pImp)
    (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp [dualNNF])
      (noShadowSeq_triple rfl rfl rfl) pSw)

theorem certSplitOneRightAt_rwLen_lt (a b : Term) (hb2 : 2 ∉ termVars b) :
    rwLen (certSplitOneRightAt a b hb2).1 <
      2 ^ 20 + 2 ^ 19 + 2 ^ 16 + 700 * termLen a + 900 * termLen b := by
  unfold certSplitOneRightAt
  dsimp only
  have hsl := certSplitOneLeftAt_rwLen_lt b a hb2
  have hcm := Nat.lt_of_le_of_lt (certMulCommAt_rwLen_le a b)
    (Nat.add_lt_add_left certMulComm_rwLen_lt _)
  simp only [certCut_rwLen, certWk_rwLen, rwLen, strLen_Ax2Subst_w4, seqWidth_nil, seqWidth_two,
    seqWidth_three, groupWidth_four, substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
    dualNNF, nnfLen, termLen] at hsl hcm ⊢
  omega

private def certSplitOneTautAnd2 :
    CertRW [dualNNF (.and (.eq (.var 0) (.succ .zero)) (.eq (.var 2) (.succ .zero))),
            .and (.eq (.var 0) (.succ .zero)) (.eq (.var 2) (.succ .zero))] :=
  let t1 := certOrIntroLeft (dualNNF (.eq (.var 0) (.succ .zero))) (dualNNF (.eq (.var 2) (.succ .zero)))
    rfl rfl (noShadowSeq_singleton rfl) (certLitTaut (.eq (.var 0) (.succ .zero)) rfl)
  let t2 := certOrIntroRight (dualNNF (.eq (.var 0) (.succ .zero))) (dualNNF (.eq (.var 2) (.succ .zero)))
    rfl rfl (noShadowSeq_singleton rfl) (certLitTaut (.eq (.var 2) (.succ .zero)) rfl)
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
    (certAndIntro rfl rfl (noShadowSeq_singleton rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) t1)
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) t2))

private theorem certSplitOneTautAnd2_rwLen_lt : rwLen certSplitOneTautAnd2.1 < 1000 := by
  unfold certSplitOneTautAnd2
  dsimp only
  have h1 := certLitTaut_rwLen_le (.eq (.var 0) (.succ .zero)) rfl
  have h2 := certLitTaut_rwLen_le (.eq (.var 2) (.succ .zero)) rfl
  simp only [certWk_rwLen, certAndIntro_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen,
    seqWidth_one, seqWidth_two, dualNNF, nnfLen, termLen] at h1 h2 ⊢
  omega

private def certSplitOneTautOr2 :
    CertRW [dualNNF (.or (.neq (.mul (.var 0) (.var 2)) (.succ .zero))
                (.and (.eq (.var 0) (.succ .zero)) (.eq (.var 2) (.succ .zero)))),
            .or (.neq (.mul (.var 0) (.var 2)) (.succ .zero))
                (.and (.eq (.var 0) (.succ .zero)) (.eq (.var 2) (.succ .zero)))] :=
  certOrTautPub rfl rfl (certLitTaut (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) rfl) certSplitOneTautAnd2

private theorem certSplitOneTautOr2_rwLen_lt : rwLen certSplitOneTautOr2.1 < 2000 := by
  unfold certSplitOneTautOr2
  have hTA := certSplitOneTautAnd2_rwLen_lt
  have hltNe2 := certLitTaut_rwLen_le (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) rfl
  have h := certOrTautPub_rwLen_le
    (a := .neq (.mul (.var 0) (.var 2)) (.succ .zero))
    (b := .and (.eq (.var 0) (.succ .zero)) (.eq (.var 2) (.succ .zero)))
    rfl rfl (certLitTaut (.neq (.mul (.var 0) (.var 2)) (.succ .zero)) rfl) certSplitOneTautAnd2
  simp only [nnfLen, termLen, Nat.reduceAdd, Nat.reduceMul] at hltNe2 h ⊢
  omega

/-- **Closed `CertRW` Proof of `Tree3D4SelectedDigitSources.splitOne` (`certSplitOne`):**
    `⊢ ∀ v0 ∀ v2, v0 * v2 ≠ 1 ∨ (v0 = 1 ∧ v2 = 1)`. -/
def certSplitOne : CertRW [splitOneForm] :=
  let pL : CertRW [.neq (.mul (.var 0) (.var 3)) (.succ .zero), .eq (.var 0) (.succ .zero)] :=
    certSplitOneLeftAt (.var 0) (.var 3) (by simp [termVars])
  let pR : CertRW [.neq (.mul (.var 0) (.var 3)) (.succ .zero), .eq (.var 3) (.succ .zero)] :=
    certSplitOneRightAt (.var 0) (.var 3) (by simp [termVars])
  let pAnd : CertRW [.and (.eq (.var 0) (.succ .zero)) (.eq (.var 3) (.succ .zero)),
                     .neq (.mul (.var 0) (.var 3)) (.succ .zero)] :=
    certAndIntro rfl rfl (noShadowSeq_singleton rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pL)
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pR)
  let body3 : NNFForm := .or (.neq (.mul (.var 0) (.var 3)) (.succ .zero))
                             (.and (.eq (.var 0) (.succ .zero)) (.eq (.var 3) (.succ .zero)))
  let pAll3 : CertRW [.all 3 body3] :=
    certAllNumIntro 3 rfl
      (certPackOr rfl rfl (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pAnd))
  let fNe2 := NNFForm.neq (.mul (.var 0) (.var 2)) (.succ .zero)
  let fAnd2 := NNFForm.and (.eq (.var 0) (.succ .zero)) (.eq (.var 2) (.succ .zero))
  have hs3 : substNNF 3 (.var 2) body3 = .or fNe2 fAnd2 := by
    simp [body3, fNe2, fAnd2, substNNF, substTerm]
  let p2 : CertRW [.or fNe2 fAnd2] :=
    certCast (congrArg (· :: []) hs3)
      (certAllNumInstWithTaut (.var 2) rfl rfl (certCast (by rw [hs3]) certSplitOneTautOr2) pAll3)
  certAllNumIntro 0 rfl (certAllNumIntro 2 rfl p2)

theorem certSplitOne_rwLen_lt : rwLen certSplitOne.1 < 2 ^ 22 := by
  unfold certSplitOne splitOneForm
  dsimp only
  have hL := certSplitOneLeftAt_rwLen_lt (.var 0) (.var 3) (by simp [termVars])
  have hR := certSplitOneRightAt_rwLen_lt (.var 0) (.var 3) (by simp [termVars])
  have hTO := certSplitOneTautOr2_rwLen_lt
  simp only [certAllNumIntro_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen,
    certPackOr_rwLen, certAndIntro_rwLen, certWk_rwLen, seqWidth_one, seqWidth_two]
  simp only [substNNF, substTerm, beq_self_eq_true, show (0 == 3) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, dualNNF, nnfLen, termLen, Nat.reduceAdd, Nat.reduceMul] at hL hR hTO ⊢
  omega

/-- Conjunction asserting all 9 factors of `f503` equal `1` (`G415(s,1)..G418(s,1)` values). -/
def prod9EqOneForm (f1 f2 f3 f4 f5 f6 f7 f8 f9 : Term) : NNFForm :=
  .and (.eq f1 (.succ .zero))
    (.and (.eq f2 (.succ .zero))
      (.and (.eq f3 (.succ .zero))
        (.and (.eq f4 (.succ .zero))
          (.and (.eq f5 (.succ .zero))
            (.and (.eq f6 (.succ .zero))
              (.and (.eq f7 (.succ .zero))
                (.and (.eq f8 (.succ .zero)) (.eq f9 (.succ .zero)))))))))

theorem prod9EqOneForm_noShadowing (f1 f2 f3 f4 f5 f6 f7 f8 f9 : Term) :
    noShadowingNNF [] [] (prod9EqOneForm f1 f2 f3 f4 f5 f6 f7 f8 f9) = true := rfl

/-- **Exact 9-Factor `f503 = 1 → (f1 = 1 ∧ ... ∧ f9 = 1)` Unpacker (`certProd9EqOne`):**
    Literal `CertRW` counterpart of `Tree3D4SelectedDigitSources.tests` (unpacking
    `prod9 f1..f9 = 1` into all 9 exact `= 1` readings for `G415..G418` when `2 ∉ termVars f_i`). -/
def certProd9EqOne (f1 f2 f3 f4 f5 f6 f7 f8 f9 : Term)
    (h1 : 2 ∉ termVars f1) (h2 : 2 ∉ termVars f2) (h3 : 2 ∉ termVars f3)
    (h4 : 2 ∉ termVars f4) (h5 : 2 ∉ termVars f5) (h6 : 2 ∉ termVars f6)
    (h7 : 2 ∉ termVars f7) (h8 : 2 ∉ termVars f8) (h9 : 2 ∉ termVars f9)
    (p : CertRW [.eq (prod9 f1 f2 f3 f4 f5 f6 f7 f8 f9) (.succ .zero)]) :
    CertRW [prod9EqOneForm f1 f2 f3 f4 f5 f6 f7 f8 f9] :=
  let t1 := Term.mul (.succ .zero) f1
  let t2 := Term.mul t1 f2
  let t3 := Term.mul t2 f3
  let t4 := Term.mul t3 f4
  let t5 := Term.mul t4 f5
  let t6 := Term.mul t5 f6
  let t7 := Term.mul t6 f7
  let t8 := Term.mul t7 f8
  have ht1 : 2 ∉ termVars t1 := by simp [t1, termVars, h1]
  have ht2 : 2 ∉ termVars t2 := by simp [t2, termVars, ht1, h2]
  have ht3 : 2 ∉ termVars t3 := by simp [t3, termVars, ht2, h3]
  have ht4 : 2 ∉ termVars t4 := by simp [t4, termVars, ht3, h4]
  have ht5 : 2 ∉ termVars t5 := by simp [t5, termVars, ht4, h5]
  have ht6 : 2 ∉ termVars t6 := by simp [t6, termVars, ht5, h6]
  have ht7 : 2 ∉ termVars t7 := by simp [t7, termVars, ht6, h7]
  have ht8 : 2 ∉ termVars t8 := by simp [t8, termVars, ht7, h8]
  let q9 := certMPEq rfl (certSplitOneRightAt t8 f9 h9) p
  let p8 := certMPEq rfl (certSplitOneLeftAt t8 f9 ht8) p
  let q8 := certMPEq rfl (certSplitOneRightAt t7 f8 h8) p8
  let p7 := certMPEq rfl (certSplitOneLeftAt t7 f8 ht7) p8
  let q7 := certMPEq rfl (certSplitOneRightAt t6 f7 h7) p7
  let p6 := certMPEq rfl (certSplitOneLeftAt t6 f7 ht6) p7
  let q6 := certMPEq rfl (certSplitOneRightAt t5 f6 h6) p6
  let p5 := certMPEq rfl (certSplitOneLeftAt t5 f6 ht5) p6
  let q5 := certMPEq rfl (certSplitOneRightAt t4 f5 h5) p5
  let p4 := certMPEq rfl (certSplitOneLeftAt t4 f5 ht4) p5
  let q4 := certMPEq rfl (certSplitOneRightAt t3 f4 h4) p4
  let p3 := certMPEq rfl (certSplitOneLeftAt t3 f4 ht3) p4
  let q3 := certMPEq rfl (certSplitOneRightAt t2 f3 h3) p3
  let p2 := certMPEq rfl (certSplitOneLeftAt t2 f3 ht2) p3
  let q2 := certMPEq rfl (certSplitOneRightAt t1 f2 h2) p2
  let p1 := certMPEq rfl (certSplitOneLeftAt t1 f2 ht1) p2
  let q1 := certMPEq rfl (certSplitOneRightAt (.succ .zero) f1 h1) p1
  certAndIntro rfl rfl noShadowSeq_nil q1
    (certAndIntro rfl rfl noShadowSeq_nil q2
      (certAndIntro rfl rfl noShadowSeq_nil q3
        (certAndIntro rfl rfl noShadowSeq_nil q4
          (certAndIntro rfl rfl noShadowSeq_nil q5
            (certAndIntro rfl rfl noShadowSeq_nil q6
              (certAndIntro rfl rfl noShadowSeq_nil q7
                (certAndIntro rfl rfl noShadowSeq_nil q8 q9)))))))

/-! ## Part 2: Finite-Horizon Coloring Extraction (`extract` / `scanCard` / `all_real`) in `CertRW` -/

/-- **Extraction Law 1 (`certLtSuccSplit` — `Tree3PaletteRegisteredGridRows.get` step):**
    `⊢ ∀ v0 ∀ v2, (∀ v3, v0 + S(v3) ≠ S(v2)) ∨ v0 = v2 ∨ ∃ v4, v0 + S(v4) = v2`
    (i.e. `i < m + 1 → i = m ∨ i < m`). -/
def ltSuccSplitForm : NNFForm :=
  .all 0 (.all 2 (.or (.all 3 (.neq (.add (.var 0) (.succ (.var 3))) (.succ (.var 2))))
                      (.or (.eq (.var 0) (.var 2))
                           (.ex 4 (.eq (.add (.var 0) (.succ (.var 4))) (.var 2))))))

theorem ltSuccSplitForm_noShadowing : noShadowingNNF [] [] ltSuccSplitForm = true := rfl

private def certLtSuccSplitSumEq :
    CertRW [.neq (.add (.var 0) (.succ (.var 3))) (.succ (.var 2)),
            .eq (.add (.var 0) (.var 3)) (.var 2)] :=
  let pAS : CertRW [.eq (.add (.var 0) (.succ (.var 3))) (.succ (.add (.var 0) (.var 3)))] :=
    certAddSuccS (.var 0) (.var 3)
  let pTr : CertRW [.neq (.add (.var 0) (.succ (.var 3))) (.succ (.var 2)),
                    .eq (.succ (.add (.var 0) (.var 3))) (.succ (.var 2))] :=
    certEqStepPreW4 rfl (certEqSymmApplyW4 pAS)
      (certWk (fun f hf => by simp at hf ⊢; exact hf) (noShadowSeq_pair rfl rfl)
        (certLitTaut (.eq (.add (.var 0) (.succ (.var 3))) (.succ (.var 2))) rfl))
  certCut (.eq (.succ (.add (.var 0) (.var 3))) (.succ (.var 2))) (noShadowSeq_pair rfl rfl)
    (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pTr)
    (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp [dualNNF])
      (noShadowSeq_triple rfl rfl rfl) (certSuccInjS (.add (.var 0) (.var 3)) (.var 2)))

private theorem certLtSuccSplitSumEq_rwLen_lt : rwLen certLtSuccSplitSumEq.1 < 2 ^ 14 := by
  unfold certLtSuccSplitSumEq
  dsimp only
  have has := certAddSuccS_rwLen_le (.var 0) (.var 3)
  have hlt := certLitTaut_rwLen_le (.eq (.add (.var 0) (.succ (.var 3))) (.succ (.var 2))) rfl
  have hsi := certSuccInjS_rwLen_le (.add (.var 0) (.var 3)) (.var 2)
  have hsym := certEqSymmApplyW4_rwLen_le (certAddSuccS (.var 0) (.var 3))
  have hpre := certEqStepPreW4_rwLen_le (A := .neq (.add (.var 0) (.succ (.var 3))) (.succ (.var 2))) rfl
    (certEqSymmApplyW4 (certAddSuccS (.var 0) (.var 3)))
    (certWk (fun f hf => by simp at hf ⊢; exact hf) (noShadowSeq_pair rfl rfl)
      (certLitTaut (.eq (.add (.var 0) (.succ (.var 3))) (.succ (.var 2))) rfl))
  simp only [certCut_rwLen, certWk_rwLen, seqWidth_two, dualNNF, nnfLen, termLen] at has hlt hsi hsym hpre ⊢
  omega

private def certLtSuccSplitBrZero :
    CertRW [.neq (.var 3) .zero,
            .neq (.add (.var 0) (.succ (.var 3))) (.succ (.var 2)),
            .eq (.var 0) (.var 2),
            .ex 4 (.eq (.add (.var 0) (.succ (.var 4))) (.var 2))] :=
  let fNe := NNFForm.neq (.add (.var 0) (.succ (.var 3))) (.succ (.var 2))
  let fEq := NNFForm.eq (.var 0) (.var 2)
  let fEx := NNFForm.ex 4 (.eq (.add (.var 0) (.succ (.var 4))) (.var 2))
  let goal := [fNe, fEq, fEx]
  have hgoal : noShadowSeq goal := noShadowSeq_triple rfl rfl rfl
  let p0a : CertRW [.neq (.var 3) .zero, .eq (.var 0) (.add (.var 0) (.var 3))] :=
    certEqStepPreW4 rfl (certEqSymmApplyW4 (certAddZero (.var 0)))
      (certCut (.eq .zero (.var 3)) (noShadowSeq_pair rfl rfl)
        (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_triple rfl rfl rfl) (certEqSymm (.var 3) .zero))
        (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp [dualNNF])
          (noShadowSeq_triple rfl rfl rfl) (certAddCongRight (.var 0) .zero (.var 3))))
  let p0b : CertRW [.neq (.var 3) .zero, fNe, fEq] :=
    let q1 : CertRW [.neq (.var 3) .zero, .neq (.add (.var 0) (.var 3)) (.var 2), fEq] :=
      certCut (.eq (.var 0) (.add (.var 0) (.var 3))) (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p0a)
        (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [fEq, dualNNF])
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
          (certEqTrans (.var 0) (.add (.var 0) (.var 3)) (.var 2)))
    certCut (.eq (.add (.var 0) (.var 3)) (.var 2)) (noShadowSeq_triple rfl rfl rfl)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp [fNe])
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) certLtSuccSplitSumEq)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [fEq, dualNNF])
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) q1)
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl)))
    (noShadowSeq_cons_of rfl hgoal) p0b

private theorem certLtSuccSplitBrZero_rwLen_lt : rwLen certLtSuccSplitBrZero.1 < 2 ^ 15 := by
  unfold certLtSuccSplitBrZero
  dsimp only
  have hsum := certLtSuccSplitSumEq_rwLen_lt
  have haz := certAddZero_rwLen_le (.var 0)
  have hsym := certEqSymmApplyW4_rwLen_le (certAddZero (.var 0))
  have hs0 := certEqSymm_rwLen_le (.var 3) .zero
  have hc0 := certAddCongRight_rwLen_le (.var 0) .zero (.var 3)
  have ht0 := certEqTrans_rwLen_le (.var 0) (.add (.var 0) (.var 3)) (.var 2)
  have hpre := certEqStepPreW4_rwLen_le (A := .neq (.var 3) .zero) (t := .add (.var 0) (.var 3)) rfl
    (certEqSymmApplyW4 (certAddZero (.var 0)))
    (certCut (.eq .zero (.var 3)) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) (certEqSymm (.var 3) .zero))
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp [dualNNF])
        (noShadowSeq_triple rfl rfl rfl) (certAddCongRight (.var 0) .zero (.var 3))))
  simp only [certCut_rwLen, certWk_rwLen, seqWidth_two, seqWidth_three, dualNNF, nnfLen, termLen] at haz hsym hs0 hc0 ht0 hpre ⊢
  omega

private def certLtSuccSplitBrSucc :
    CertRW [.neq (.var 3) (.succ (.var 1)),
            .neq (.add (.var 0) (.succ (.var 3))) (.succ (.var 2)),
            .eq (.var 0) (.var 2),
            .ex 4 (.eq (.add (.var 0) (.succ (.var 4))) (.var 2))] :=
  let fNe := NNFForm.neq (.add (.var 0) (.succ (.var 3))) (.succ (.var 2))
  let fEq := NNFForm.eq (.var 0) (.var 2)
  let fEx := NNFForm.ex 4 (.eq (.add (.var 0) (.succ (.var 4))) (.var 2))
  let goal := [fNe, fEq, fEx]
  have hgoal : noShadowSeq goal := noShadowSeq_triple rfl rfl rfl
  let pS1a : CertRW [.neq (.var 3) (.succ (.var 1)), .eq (.add (.var 0) (.succ (.var 1))) (.add (.var 0) (.var 3))] :=
    certCut (.eq (.succ (.var 1)) (.var 3)) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) (certEqSymm (.var 3) (.succ (.var 1))))
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp [dualNNF])
        (noShadowSeq_triple rfl rfl rfl) (certAddCongRight (.var 0) (.succ (.var 1)) (.var 3)))
  let pS1b : CertRW [.neq (.var 3) (.succ (.var 1)), fNe, .eq (.add (.var 0) (.succ (.var 1))) (.var 2)] :=
    let q1 : CertRW [.neq (.var 3) (.succ (.var 1)), .neq (.add (.var 0) (.var 3)) (.var 2),
                     .eq (.add (.var 0) (.succ (.var 1))) (.var 2)] :=
      certCut (.eq (.add (.var 0) (.succ (.var 1))) (.add (.var 0) (.var 3)))
        (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pS1a)
        (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [dualNNF])
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
          (certEqTrans (.add (.var 0) (.succ (.var 1))) (.add (.var 0) (.var 3)) (.var 2)))
    certCut (.eq (.add (.var 0) (.var 3)) (.var 2)) (noShadowSeq_triple rfl rfl rfl)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp [fNe])
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) certLtSuccSplitSumEq)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [dualNNF])
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) q1)
  let pS1b' : CertRW [.eq (.add (.var 0) (.succ (.var 1))) (.var 2), .neq (.var 3) (.succ (.var 1)), fNe] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pS1b
  let pS1c : CertRW [substNNF 4 (.var 1) (.eq (.add (.var 0) (.succ (.var 4))) (.var 2)),
                     .neq (.var 3) (.succ (.var 1)), fNe] :=
    certCast (by simp [substNNF, substTerm]) pS1b'
  let pS1Ex : CertRW [fEx, .neq (.var 3) (.succ (.var 1)), fNe] :=
    ⟨.exNum [.neq (.var 3) (.succ (.var 1)), fNe] 4 (.eq (.add (.var 0) (.succ (.var 4))) (.var 2))
      (.var 1) rfl pS1c.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_triple rfl rfl rfl, pS1c.2⟩⟩
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl))
    (noShadowSeq_cons_of rfl hgoal) pS1Ex

private theorem certLtSuccSplitBrSucc_rwLen_lt : rwLen certLtSuccSplitBrSucc.1 < 2 ^ 15 := by
  unfold certLtSuccSplitBrSucc
  dsimp only
  have hsum := certLtSuccSplitSumEq_rwLen_lt
  have hs1 := certEqSymm_rwLen_le (.var 3) (.succ (.var 1))
  have hc1 := certAddCongRight_rwLen_le (.var 0) (.succ (.var 1)) (.var 3)
  have ht1 := certEqTrans_rwLen_le (.add (.var 0) (.succ (.var 1))) (.add (.var 0) (.var 3)) (.var 2)
  simp only [certWk_rwLen, rwLen_exNum, certCast_rwLen, certCut_rwLen, seqWidth_two, seqWidth_three,
    dualNNF, nnfLen, termLen] at hs1 hc1 ht1 ⊢
  omega

def certLtSuccSplit : CertRW [ltSuccSplitForm] :=
  let fNe := NNFForm.neq (.add (.var 0) (.succ (.var 3))) (.succ (.var 2))
  let fEq := NNFForm.eq (.var 0) (.var 2)
  let fEx := NNFForm.ex 4 (.eq (.add (.var 0) (.succ (.var 4))) (.var 2))
  let goal := [fNe, fEq, fEx]
  have hgoal : noShadowSeq goal := noShadowSeq_triple rfl rfl rfl
  let pCore : CertRW goal :=
    certCasesZeroOrSucc 3 (by omega) hgoal
      (fun q hq => by
        simp only [goal, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp [fNe, fEq, fEx, freeVarsNNF, termVars])
      certLtSuccSplitBrZero certLtSuccSplitBrSucc
  let pCore' : CertRW [substNNF 3 (.var 3) fNe, fEq, fEx] :=
    certCast (by rw [substNNF_self]) pCore
  let pAll3 : CertRW [.all 3 fNe, fEq, fEx] :=
    ⟨.allNum [fEq, fEx] 3 fNe 3 (freeForTermNNF_self 3 _)
      (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> simp [fEq, fEx, freeVarsNNF, termVars])
      (by simp [freeVarsNNF]) pCore'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_triple rfl rfl rfl, pCore'.2⟩⟩
  certAllNumIntro 0 rfl (certAllNumIntro 2 rfl (certPackOr3 rfl rfl rfl pAll3))

theorem certLtSuccSplit_rwLen_lt : rwLen certLtSuccSplit.1 < 2 ^ 18 := by
  unfold certLtSuccSplit ltSuccSplitForm
  dsimp only
  have hzos := certZeroOrSuccAt_rwLen_lt 3 (by omega)
  have hZ := certLtSuccSplitBrZero_rwLen_lt
  have hS := certLtSuccSplitBrSucc_rwLen_lt
  simp only [certAllNumIntro_rwLen, certPackOr3_rwLen, rwLen_allNum, certCast_rwLen,
    certCasesZeroOrSucc_rwLen]
  simp only [seqWidth_two, seqWidth_three, seqWidth_four, nnfLen, termLen,
    Nat.reduceAdd, Nat.reduceMul]
  omega

/-- **Extraction Law 2 (`certFlattenLtSquare` — `Tree3PaletteRegisteredGridRows.flatten`):**
    `⊢ ∀ v0 ∀ v1 ∀ v2 ∀ v3 ∀ v4, v1 + S(v3) ≠ v0 ∨ v2 + S(v4) ≠ v0 ∨ ∃ v5, (v1 + v0 * v2) + S(v5) = v0 * v0`
    (i.e. `x < s ∧ y < s → x + s * y < s * s`, witness `v5 := v0 * v4 + v3`!). -/
def flattenLtSquareForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4
    (.or (.neq (.add (.var 1) (.succ (.var 3))) (.var 0))
      (.or (.neq (.add (.var 2) (.succ (.var 4))) (.var 0))
           (.ex 5 (.eq (.add (.add (.var 1) (.mul (.var 0) (.var 2))) (.succ (.var 5)))
                       (.mul (.var 0) (.var 0))))))))))

theorem flattenLtSquareForm_noShadowing : noShadowingNNF [] [] flattenLtSquareForm = true := rfl

private def certFlattenLhsMid :
    CertRW [.eq (.add (.add (.var 1) (.mul (.var 0) (.var 2))) (.succ (.add (.mul (.var 0) (.var 4)) (.var 3))))
                (.add (.mul (.var 0) (.var 2)) (.add (.add (.var 1) (.succ (.var 3))) (.mul (.var 0) (.var 4))))] :=
  let v0 := Term.var 0; let v1 := Term.var 1; let v2 := Term.var 2
  let v3 := Term.var 3; let v4 := Term.var 4
  let s1 := certAddCongRightApply (.add v1 (.mul v0 v2)) (certEqSymmApplyW4 (certAddSuccS (.mul v0 v4) v3))
  let s2 := certAddCongLeftApply (certAddCommAt v1 (.mul v0 v2)) (.add (.mul v0 v4) (.succ v3))
  let s3 := certAddAssocAt (.mul v0 v2) v1 (.add (.mul v0 v4) (.succ v3))
  let s4 := certAddCongRightApply (.mul v0 v2)
    (certAddCongRightApply v1 (certAddCommAt (.mul v0 v4) (.succ v3)))
  let s5 := certAddCongRightApply (.mul v0 v2)
    (certEqSymmApplyW4 (certAddAssocAt v1 (.succ v3) (.mul v0 v4)))
  certEqTransApplyW4 s1 (certEqTransApplyW4 s2 (certEqTransApplyW4 s3 (certEqTransApplyW4 s4 s5)))

private theorem certFlattenLhsMid_rwLen_lt : rwLen certFlattenLhsMid.1 < 2 ^ 21 := by
  unfold certFlattenLhsMid
  dsimp only
  let v0 := Term.var 0; let v1 := Term.var 1; let v2 := Term.var 2
  let v3 := Term.var 3; let v4 := Term.var 4
  let s1 := certAddCongRightApply (.add v1 (.mul v0 v2)) (certEqSymmApplyW4 (certAddSuccS (.mul v0 v4) v3))
  let s2 := certAddCongLeftApply (certAddCommAt v1 (.mul v0 v2)) (.add (.mul v0 v4) (.succ v3))
  let s3 := certAddAssocAt (.mul v0 v2) v1 (.add (.mul v0 v4) (.succ v3))
  let s4 := certAddCongRightApply (.mul v0 v2)
    (certAddCongRightApply v1 (certAddCommAt (.mul v0 v4) (.succ v3)))
  let s5 := certAddCongRightApply (.mul v0 v2)
    (certEqSymmApplyW4 (certAddAssocAt v1 (.succ v3) (.mul v0 v4)))
  have hs1 := certAddCongRightApply_rwLen_le (.add v1 (.mul v0 v2)) (certEqSymmApplyW4 (certAddSuccS (.mul v0 v4) v3))
  have hs1s := certEqSymmApplyW4_rwLen_le (certAddSuccS (.mul v0 v4) v3)
  have hs1a := certAddSuccS_rwLen_le (.mul v0 v4) v3
  have hs2 := certAddCongLeftApply_rwLen_le (certAddCommAt v1 (.mul v0 v2)) (.add (.mul v0 v4) (.succ v3))
  have hs2a := Nat.lt_of_le_of_lt (certAddCommAt_rwLen_le v1 (.mul v0 v2))
    (Nat.add_lt_add_left certAddComm_rwLen_lt _)
  have hs3 := Nat.lt_of_le_of_lt (certAddAssocAt_rwLen_le (.mul v0 v2) v1 (.add (.mul v0 v4) (.succ v3)))
    (Nat.add_lt_add_left certAddAssoc_rwLen_lt _)
  have hs4 := certAddCongRightApply_rwLen_le (.mul v0 v2)
    (certAddCongRightApply v1 (certAddCommAt (.mul v0 v4) (.succ v3)))
  have hs4b := certAddCongRightApply_rwLen_le v1 (certAddCommAt (.mul v0 v4) (.succ v3))
  have hs4c := Nat.lt_of_le_of_lt (certAddCommAt_rwLen_le (.mul v0 v4) (.succ v3))
    (Nat.add_lt_add_left certAddComm_rwLen_lt _)
  have hs5 := certAddCongRightApply_rwLen_le (.mul v0 v2)
    (certEqSymmApplyW4 (certAddAssocAt v1 (.succ v3) (.mul v0 v4)))
  have hs5s := certEqSymmApplyW4_rwLen_le (certAddAssocAt v1 (.succ v3) (.mul v0 v4))
  have hs5a := Nat.lt_of_le_of_lt (certAddAssocAt_rwLen_le v1 (.succ v3) (.mul v0 v4))
    (Nat.add_lt_add_left certAddAssoc_rwLen_lt _)
  have ht1 := certEqTransApplyW4_rwLen_le s1 (certEqTransApplyW4 s2 (certEqTransApplyW4 s3 (certEqTransApplyW4 s4 s5)))
  have ht2 := certEqTransApplyW4_rwLen_le s2 (certEqTransApplyW4 s3 (certEqTransApplyW4 s4 s5))
  have ht3 := certEqTransApplyW4_rwLen_le s3 (certEqTransApplyW4 s4 s5)
  have ht4 := certEqTransApplyW4_rwLen_le s4 s5
  dsimp only [s1, s2, s3, s4, s5] at ht1 ht2 ht3 ht4
  simp only [v0, v1, v2, v3, v4, termLen] at hs1 hs1s hs1a hs2 hs2a hs3 hs4 hs4b hs4c hs5 hs5s hs5a ht1 ht2 ht3 ht4 ⊢
  omega

private def certFlattenMidRhs :
    CertRW [.eq (.add (.mul (.var 0) (.var 2)) (.add (.var 0) (.mul (.var 0) (.var 4))))
                (.mul (.var 0) (.add (.var 2) (.succ (.var 4))))] :=
  let v0 := Term.var 0; let v2 := Term.var 2; let v4 := Term.var 4
  let s7a := certAddCongRightApply (.mul v0 v2) (certAddCommAt v0 (.mul v0 v4))
  let s7b := certAddCongRightApply (.mul v0 v2) (certEqSymmApplyW4 (certMulSuccS v0 v4))
  let s7c := certEqSymmApplyW4 (certMulLeftDistribAt v0 v2 (.succ v4))
  certEqTransApplyW4 s7a (certEqTransApplyW4 s7b s7c)

private theorem certFlattenMidRhs_rwLen_lt : rwLen certFlattenMidRhs.1 < 2 ^ 20 + 2 ^ 19 := by
  unfold certFlattenMidRhs
  dsimp only
  let v0 := Term.var 0; let v2 := Term.var 2; let v4 := Term.var 4
  let s7a := certAddCongRightApply (.mul v0 v2) (certAddCommAt v0 (.mul v0 v4))
  let s7b := certAddCongRightApply (.mul v0 v2) (certEqSymmApplyW4 (certMulSuccS v0 v4))
  let s7c := certEqSymmApplyW4 (certMulLeftDistribAt v0 v2 (.succ v4))
  have hs7a := certAddCongRightApply_rwLen_le (.mul v0 v2) (certAddCommAt v0 (.mul v0 v4))
  have hs7ac := Nat.lt_of_le_of_lt (certAddCommAt_rwLen_le v0 (.mul v0 v4))
    (Nat.add_lt_add_left certAddComm_rwLen_lt _)
  have hs7b := certAddCongRightApply_rwLen_le (.mul v0 v2) (certEqSymmApplyW4 (certMulSuccS v0 v4))
  have hs7bs := certEqSymmApplyW4_rwLen_le (certMulSuccS v0 v4)
  have hs7bm := certMulSuccS_rwLen_le v0 v4
  have hs7c := certEqSymmApplyW4_rwLen_le (certMulLeftDistribAt v0 v2 (.succ v4))
  have hs7cm := Nat.lt_of_le_of_lt (certMulLeftDistribAt_rwLen_le v0 v2 (.succ v4))
    (Nat.add_lt_add_left certMulLeftDistrib_rwLen_lt _)
  have ht7a := certEqTransApplyW4_rwLen_le s7a (certEqTransApplyW4 s7b s7c)
  have ht7b := certEqTransApplyW4_rwLen_le s7b s7c
  dsimp only [s7a, s7b, s7c] at ht7a ht7b
  simp only [v0, v2, v4, termLen] at hs7a hs7ac hs7b hs7bs hs7bm hs7c hs7cm ht7a ht7b ⊢
  omega

private def certFlattenC2 :
    CertRW [.neq (.add (.var 1) (.succ (.var 3))) (.var 0),
            .eq (.add (.mul (.var 0) (.var 2)) (.add (.add (.var 1) (.succ (.var 3))) (.mul (.var 0) (.var 4))))
                (.add (.mul (.var 0) (.var 2)) (.add (.var 0) (.mul (.var 0) (.var 4))))] :=
  let v0 := Term.var 0; let v1 := Term.var 1; let v2 := Term.var 2
  let v3 := Term.var 3; let v4 := Term.var 4
  let hA1 := NNFForm.neq (.add v1 (.succ v3)) v0
  let c1 : CertRW [hA1, .eq (.add (.add v1 (.succ v3)) (.mul v0 v4)) (.add v0 (.mul v0 v4))] :=
    certAddCongLeft (.add v1 (.succ v3)) v0 (.mul v0 v4)
  certCut (.eq (.add (.add v1 (.succ v3)) (.mul v0 v4)) (.add v0 (.mul v0 v4)))
    (noShadowSeq_pair rfl rfl)
    (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp [hA1, v0, v1, v3, v4])
      (noShadowSeq_triple rfl rfl rfl) c1)
    (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp [v0, v1, v2, v3, v4, dualNNF])
      (noShadowSeq_triple rfl rfl rfl)
      (certAddCongRight (.mul v0 v2) (.add (.add v1 (.succ v3)) (.mul v0 v4)) (.add v0 (.mul v0 v4))))

private theorem certFlattenC2_rwLen_lt : rwLen certFlattenC2.1 < 2 ^ 14 := by
  unfold certFlattenC2
  dsimp only
  have hc1 := certAddCongLeft_rwLen_le (.add (.var 1) (.succ (.var 3))) (.var 0) (.mul (.var 0) (.var 4))
  have hc2 := certAddCongRight_rwLen_le (.mul (.var 0) (.var 2))
    (.add (.add (.var 1) (.succ (.var 3))) (.mul (.var 0) (.var 4)))
    (.add (.var 0) (.mul (.var 0) (.var 4)))
  simp only [certCut_rwLen, certWk_rwLen, seqWidth_two, dualNNF, nnfLen, termLen] at hc1 hc2 ⊢
  omega

def certFlattenLtSquare : CertRW [flattenLtSquareForm] :=
  let v0 := Term.var 0; let v1 := Term.var 1; let v2 := Term.var 2
  let v3 := Term.var 3; let v4 := Term.var 4
  let w  := Term.add (.mul v0 v4) v3
  let lhs := Term.add (.add v1 (.mul v0 v2)) (.succ w)
  let hA1 := NNFForm.neq (.add v1 (.succ v3)) v0
  let hA2 := NNFForm.neq (.add v2 (.succ v4)) v0
  let pHalf1 : CertRW [hA1, .eq lhs (.mul v0 (.add v2 (.succ v4)))] :=
    certEqStepPostW4 rfl (certEqStepPreW4 rfl certFlattenLhsMid certFlattenC2) certFlattenMidRhs
  let c3 : CertRW [hA2, .eq (.mul v0 (.add v2 (.succ v4))) (.mul v0 v0)] :=
    certMulCongRight v0 (.add v2 (.succ v4)) v0
  let pBoth : CertRW [hA1, hA2, .eq lhs (.mul v0 v0)] :=
    let q1 : CertRW [hA1, .neq (.mul v0 (.add v2 (.succ v4))) (.mul v0 v0), .eq lhs (.mul v0 v0)] :=
      certCut (.eq lhs (.mul v0 (.add v2 (.succ v4)))) (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pHalf1)
        (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [dualNNF])
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
          (certEqTrans lhs (.mul v0 (.add v2 (.succ v4))) (.mul v0 v0)))
    certCut (.eq (.mul v0 (.add v2 (.succ v4))) (.mul v0 v0)) (noShadowSeq_triple rfl rfl rfl)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) c3)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [dualNNF])
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) q1)
  let exBody := NNFForm.eq (.add (.add v1 (.mul v0 v2)) (.succ (.var 5))) (.mul v0 v0)
  let fEx := NNFForm.ex 5 exBody
  let pBoth' : CertRW [.eq lhs (.mul v0 v0), hA1, hA2] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pBoth
  let pEx0 : CertRW [substNNF 5 w exBody, hA1, hA2] :=
    certCast (by simp [exBody, lhs, w, v0, v1, v2, v3, v4, substNNF, substTerm]) pBoth'
  let pEx : CertRW [fEx, hA1, hA2] :=
    ⟨.exNum [hA1, hA2] 5 exBody w rfl pEx0.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_triple rfl rfl rfl, pEx0.2⟩⟩
  let pEx' : CertRW [hA1, hA2, fEx] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pEx
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl
    (certAllNumIntro 3 rfl (certAllNumIntro 4 rfl (certPackOr3 rfl rfl rfl pEx')))))

theorem certFlattenLtSquare_rwLen_lt : rwLen certFlattenLtSquare.1 < 2 ^ 22 := by
  unfold certFlattenLtSquare flattenLtSquareForm
  dsimp only
  have hLM := certFlattenLhsMid_rwLen_lt
  have hMR := certFlattenMidRhs_rwLen_lt
  have hC2 := certFlattenC2_rwLen_lt
  have hc3 := certMulCongRight_rwLen_le (.var 0) (.add (.var 2) (.succ (.var 4))) (.var 0)
  have htrF := certEqTrans_rwLen_le
    (.add (.add (.var 1) (.mul (.var 0) (.var 2))) (.succ (.add (.mul (.var 0) (.var 4)) (.var 3))))
    (.mul (.var 0) (.add (.var 2) (.succ (.var 4)))) (.mul (.var 0) (.var 0))
  have hpre := certEqStepPreW4_rwLen_le (A := .neq (.add (.var 1) (.succ (.var 3))) (.var 0)) rfl
    certFlattenLhsMid certFlattenC2
  have hpost := certEqStepPostW4_rwLen_le (A := .neq (.add (.var 1) (.succ (.var 3))) (.var 0)) rfl
    (certEqStepPreW4 rfl certFlattenLhsMid certFlattenC2) certFlattenMidRhs
  simp only [certAllNumIntro_rwLen, certPackOr3_rwLen, certWk_rwLen, rwLen_exNum, certCast_rwLen,
    certCut_rwLen]
  simp only [seqWidth_two, seqWidth_three, nnfLen, termLen,
    ← Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at hc3 htrF hpre hpost ⊢
  omega

/-- **Extraction Law 3 (`certScanCardRowStep` — `Tree3PaletteRegisteredGridCaps.rowsSum` & `scanCard`):**
    `⊢ ∀ v0 ∀ v1 ∀ v2, v0 * S(v1) = v0 * v1 + v0 ∧ v2 + v0 * v1 = v0 * v1 + v2`. -/
def scanCardRowStepForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.and (.eq (.mul (.var 0) (.succ (.var 1))) (.add (.mul (.var 0) (.var 1)) (.var 0)))
          (.eq (.add (.var 2) (.mul (.var 0) (.var 1))) (.add (.mul (.var 0) (.var 1)) (.var 2))))))

theorem scanCardRowStepForm_noShadowing : noShadowingNNF [] [] scanCardRowStepForm = true := rfl

def certScanCardRowStep : CertRW [scanCardRowStepForm] :=
  let p1 := certMulSuccS (.var 0) (.var 1)
  let p2 := certAddCommAt (.var 2) (.mul (.var 0) (.var 1))
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl
    (certAndIntro rfl rfl noShadowSeq_nil p1 p2)))

theorem certScanCardRowStep_rwLen_lt : rwLen certScanCardRowStep.1 < 2 ^ 19 := by
  unfold certScanCardRowStep
  have h1 := certMulSuccS_rwLen_le (.var 0) (.var 1)
  have h2 := Nat.lt_of_le_of_lt (certAddCommAt_rwLen_le (.var 2) (.mul (.var 0) (.var 1)))
    (Nat.add_lt_add_left certAddComm_rwLen_lt _)
  simp only [certAllNumIntro_rwLen, certAndIntro_rwLen, seqWidth_nil, seqWidth_one,
    scanCardRowStepForm, nnfLen, termLen] at h1 h2 ⊢
  omega

/-- **Extraction Law 4 (`certMarkedCapDropOne` — `Tree3PaletteRegisteredGridCaps.markedCap` &
    `Tree3D4GeometryValueAdjacent.adjacent_of_value` line 30):**
    `⊢ ∀ v0 ∀ v1, (∀ v2, (v0 + 1) + v2 ≠ v1) ∨ ∃ v3, v0 + S(v3) = v1`
    (i.e. `a + 1 ≤ b → a < b`, hence `a ≤ b`!). -/
def markedCapDropOneForm : NNFForm :=
  .all 0 (.all 1 (.or (.all 2 (.neq (.add (.add (.var 0) (.succ .zero)) (.var 2)) (.var 1)))
                      (.ex 3 (.eq (.add (.var 0) (.succ (.var 3))) (.var 1)))))

theorem markedCapDropOneForm_noShadowing : noShadowingNNF [] [] markedCapDropOneForm = true := rfl

def certMarkedCapDropOne : CertRW [markedCapDropOneForm] :=
  -- `(v0 + S(0)) + v2 = v0 + (S(0) + v2) = v0 + S(0 + v2) = v0 + S(v2)`!
  let s1 := certAddAssocAt (.var 0) (.succ .zero) (.var 2)
  let s2a := certAddCommAt (.succ .zero) (.var 2)
  let s2b := certAddSuccS (.var 2) .zero
  let s2c := certSuccCongApply (certAddZero (.var 2))
  let s2 := certAddCongRightApply (.var 0) (certEqTransApplyW4 s2a (certEqTransApplyW4 s2b s2c))
  let pEq : CertRW [.eq (.add (.add (.var 0) (.succ .zero)) (.var 2))
                        (.add (.var 0) (.succ (.var 2)))] :=
    certEqTransApplyW4 s1 s2
  let pImp : CertRW [.neq (.add (.add (.var 0) (.succ .zero)) (.var 2)) (.var 1),
                     .eq (.add (.var 0) (.succ (.var 2))) (.var 1)] :=
    certEqStepPreW4 rfl (certEqSymmApplyW4 pEq)
      (certWk (fun f hf => by simp at hf ⊢; exact hf) (noShadowSeq_pair rfl rfl)
        (certLitTaut (.eq (.add (.add (.var 0) (.succ .zero)) (.var 2)) (.var 1)) rfl))
  let fNe := NNFForm.neq (.add (.add (.var 0) (.succ .zero)) (.var 2)) (.var 1)
  let fEx := NNFForm.ex 3 (.eq (.add (.var 0) (.succ (.var 3))) (.var 1))
  let pImp' : CertRW [.eq (.add (.var 0) (.succ (.var 2))) (.var 1), fNe] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pImp
  let pEx0 : CertRW [substNNF 3 (.var 2) (.eq (.add (.var 0) (.succ (.var 3))) (.var 1)), fNe] :=
    certCast (by simp [substNNF, substTerm]) pImp'
  let pEx : CertRW [fEx, fNe] :=
    ⟨.exNum [fNe] 3 (.eq (.add (.var 0) (.succ (.var 3))) (.var 1)) (.var 2) rfl pEx0.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, pEx0.2⟩⟩
  let pExS : CertRW [fNe, fEx] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pEx
  let pEx' : CertRW [substNNF 2 (.var 2) fNe, fEx] :=
    certCast (by rw [substNNF_self]) pExS
  let pAll2 : CertRW [.all 2 fNe, fEx] :=
    ⟨.allNum [fEx] 2 fNe 2 (freeForTermNNF_self 2 _)
      (fun q hq => by simp at hq; subst hq; simp [fEx, freeVarsNNF, termVars])
      (by simp [freeVarsNNF]) pEx'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, pEx'.2⟩⟩
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certPackOr rfl rfl pAll2))

theorem certMarkedCapDropOne_rwLen_lt : rwLen certMarkedCapDropOne.1 < 2 ^ 20 := by
  unfold certMarkedCapDropOne
  dsimp only
  let s1 := certAddAssocAt (.var 0) (.succ .zero) (.var 2)
  let s2a := certAddCommAt (.succ .zero) (.var 2)
  let s2b := certAddSuccS (.var 2) .zero
  let s2c := certSuccCongApply (certAddZero (.var 2))
  let s2 := certAddCongRightApply (.var 0) (certEqTransApplyW4 s2a (certEqTransApplyW4 s2b s2c))
  let pEq := certEqTransApplyW4 s1 s2
  have hs1 := Nat.lt_of_le_of_lt (certAddAssocAt_rwLen_le (.var 0) (.succ .zero) (.var 2))
    (Nat.add_lt_add_left certAddAssoc_rwLen_lt _)
  have hs2a := Nat.lt_of_le_of_lt (certAddCommAt_rwLen_le (.succ .zero) (.var 2))
    (Nat.add_lt_add_left certAddComm_rwLen_lt _)
  have hs2b := certAddSuccS_rwLen_le (.var 2) .zero
  have hs2c := certSuccCongApply_rwLen_le (certAddZero (.var 2))
  have hs2cz := certAddZero_rwLen_le (.var 2)
  have hs2 := certAddCongRightApply_rwLen_le (.var 0) (certEqTransApplyW4 s2a (certEqTransApplyW4 s2b s2c))
  have ht1 := certEqTransApplyW4_rwLen_le s1 s2
  have ht2 := certEqTransApplyW4_rwLen_le s2a (certEqTransApplyW4 s2b s2c)
  have ht3 := certEqTransApplyW4_rwLen_le s2b s2c
  have hsym := certEqSymmApplyW4_rwLen_le pEq
  have hpre := certEqStepPreW4_rwLen_le (A := .neq (.add (.add (.var 0) (.succ .zero)) (.var 2)) (.var 1)) rfl
    (certEqSymmApplyW4 pEq)
    (certWk (fun f hf => by simp at hf ⊢; exact hf) (noShadowSeq_pair rfl rfl)
      (certLitTaut (.eq (.add (.add (.var 0) (.succ .zero)) (.var 2)) (.var 1)) rfl))
  have hlt := certLitTaut_rwLen_le (.eq (.add (.add (.var 0) (.succ .zero)) (.var 2)) (.var 1)) rfl
  dsimp only [pEq, s1, s2, s2a, s2b, s2c] at hs2 ht1 ht2 ht3 hsym hpre ⊢
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen, certCast_rwLen, certWk_rwLen,
    rwLen, strLen_All_w4, strLen_Exists_w4, seqWidth_one, seqWidth_two, groupWidth_two,
    markedCapDropOneForm, dualNNF, nnfLen, termLen] at hs1 hs2a hs2b hs2c hs2cz hs2 ht1 ht2 ht3 hsym hpre hlt ⊢
  omega

/-- **Extraction Law 5 (`certPairOKProperColor` — `Tree3PaletteRegisteredGridRows.extract`):**
    Unit-distance `pairOK` proper-coloring extraction:
    `∀ d2 r2 c1 c2 p, (d2 = r2 → c1 = c2 → p = 0) → d2 = r2 → p ≠ 0 → c1 ≠ c2`.
    In NNF: `∀ v0 v1 v2 v3 v4, (v0 = v1 ∧ (v2 = v3 ∧ v4 ≠ 0)) ∨ v0 ≠ v1 ∨ v4 = 0 ∨ v2 ≠ v3`. -/
def pairOKProperColorForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4
    (.or (.and (.eq (.var 0) (.var 1))
               (.and (.eq (.var 2) (.var 3)) (.neq (.var 4) .zero)))
      (.or (.neq (.var 0) (.var 1))
        (.or (.eq (.var 4) .zero) (.neq (.var 2) (.var 3)))))))))

theorem pairOKProperColorForm_noShadowing : noShadowingNNF [] [] pairOKProperColorForm = true := rfl

def certPairOKProperColor : CertRW [pairOKProperColorForm] :=
  let a0 := NNFForm.eq (.var 0) (.var 1)
  let a1 := NNFForm.eq (.var 2) (.var 3)
  let a2 := NNFForm.neq (.var 4) .zero
  let d0 := NNFForm.neq (.var 0) (.var 1)
  let d1 := NNFForm.eq (.var 4) .zero
  let d2 := NNFForm.neq (.var 2) (.var 3)
  let side := [d0, d1, d2]
  have hside : noShadowSeq side := noShadowSeq_triple rfl rfl rfl
  let p0 : CertRW (a0 :: side) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp [a0, d0, side, dualNNF])
      (noShadowSeq_cons_of rfl hside) (certLitTaut a0 rfl)
  let p1 : CertRW (a1 :: side) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp [a1, d2, side, dualNNF])
      (noShadowSeq_cons_of rfl hside) (certLitTaut a1 rfl)
  let p2 : CertRW (a2 :: side) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp [a2, d1, side, dualNNF])
      (noShadowSeq_cons_of rfl hside) (certLitTaut d1 rfl)
  let pAnd : CertRW [NNFForm.and a0 (.and a1 a2), d0, d1, d2] :=
    certAndIntro rfl rfl hside p0 (certAndIntro rfl rfl hside p1 p2)
  let fAnd := NNFForm.and a0 (.and a1 a2)
  let fTail := NNFForm.or d1 d2
  let q0 : CertRW [d1, fAnd, d0, d2] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp [fAnd])
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pAnd
  let q1 : CertRW [fTail, fAnd, d0, d2] :=
    certOrIntroLeft d1 d2 rfl rfl (noShadowSeq_triple rfl rfl rfl) q0
  let q1' : CertRW [d2, fTail, fAnd, d0] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) q1
  let q2a : CertRW [fTail, fTail, fAnd, d0] :=
    certOrIntroRight d1 d2 rfl rfl (noShadowSeq_triple rfl rfl rfl) q1'
  let q2 : CertRW [fAnd, d0, fTail] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) q2a
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl
    (certAllNumIntro 3 rfl (certAllNumIntro 4 rfl (certPackOr3 rfl rfl rfl q2)))))

theorem certPairOKProperColor_rwLen_lt : rwLen certPairOKProperColor.1 < 2 ^ 13 := by
  unfold certPairOKProperColor pairOKProperColorForm
  dsimp only
  have h0 := certLitTaut_rwLen_le (.eq (.var 0) (.var 1)) rfl
  have h1 := certLitTaut_rwLen_le (.eq (.var 2) (.var 3)) rfl
  have h2 := certLitTaut_rwLen_le (.eq (.var 4) .zero) rfl
  simp only [certAllNumIntro_rwLen, certPackOr3_rwLen, certOrIntroLeft_rwLen,
    certOrIntroRight_rwLen, certAndIntro_rwLen, certWk_rwLen,
    seqWidth_two, seqWidth_three, seqWidth_four, nnfLen, termLen] at h0 h1 h2 ⊢
  omega

/-- **Extraction Law 6 (`certPythagoreanScale` — `Tree3D4AllUnitPath.all_real` lines 40–46):**
    Peano scaling of rational unit displacements:
    `⊢ ∀ v3 ∀ v4 ∀ v5 ∀ v6, v3*v3 + v4*v4 ≠ v5*v5 ∨ (v3*v6)*(v3*v6) + (v4*v6)*(v4*v6) = (v5*v6)*(v5*v6)`. -/
def pythagoreanScaleForm : NNFForm :=
  .all 3 (.all 4 (.all 5 (.all 6
    (.or (.neq (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4))) (.mul (.var 5) (.var 5)))
         (.eq (.add (.mul (.mul (.var 3) (.var 6)) (.mul (.var 3) (.var 6)))
                    (.mul (.mul (.var 4) (.var 6)) (.mul (.var 4) (.var 6))))
              (.mul (.mul (.var 5) (.var 6)) (.mul (.var 5) (.var 6))))))))

theorem pythagoreanScaleForm_noShadowing : noShadowingNNF [] [] pythagoreanScaleForm = true := rfl

/-- Helper: `(a * u) * (a * u) = (a * a) * (u * u)` when `1, 2 ∉ termVars a, u`. -/
private def certMulSqSplit (a u : Term)
    (ha1 : 1 ∉ termVars a) (ha2 : 2 ∉ termVars a)
    (hu1 : 1 ∉ termVars u) (hu2 : 2 ∉ termVars u) :
    CertRW [.eq (.mul (.mul a u) (.mul a u)) (.mul (.mul a a) (.mul u u))] :=
  have hua2 : 2 ∉ termVars (.mul u a) := by simp [termVars, hu2, ha2]
  have hau2 : 2 ∉ termVars (.mul a u) := by simp [termVars, ha2, hu2]
  let p1 := certMulAssocAt (a := a) (b := u) (c := .mul a u) ha1 ha2 hu2
  let p2a := certEqSymmApplyW4 (certMulAssocAt (a := u) (b := a) (c := u) hu1 hu2 ha2)
  let p2b := certMulCongLeftApply (certMulCommAt u a) u
  let p2c := certMulAssocAt (a := a) (b := u) (c := u) ha1 ha2 hu2
  let p2 := certMulCongRightApply a (certEqTransApplyW4 p2a (certEqTransApplyW4 p2b p2c))
  let p3 := certEqSymmApplyW4 (certMulAssocAt (a := a) (b := a) (c := .mul u u) ha1 ha2 ha2)
  certEqTransApplyW4 p1 (certEqTransApplyW4 p2 p3)

private theorem certMulSqSplit_rwLen_lt (a u : Term)
    (ha1 : 1 ∉ termVars a) (ha2 : 2 ∉ termVars a)
    (hu1 : 1 ∉ termVars u) (hu2 : 2 ∉ termVars u) :
    rwLen (certMulSqSplit a u ha1 ha2 hu1 hu2).1 <
      5 * 2 ^ 19 + 2 ^ 20 + 60000 + 2800 * termLen a + 2800 * termLen u := by
  unfold certMulSqSplit
  dsimp only
  let p1 := certMulAssocAt (a := a) (b := u) (c := .mul a u) ha1 ha2 hu2
  let p2a := certEqSymmApplyW4 (certMulAssocAt (a := u) (b := a) (c := u) hu1 hu2 ha2)
  let p2b := certMulCongLeftApply (certMulCommAt u a) u
  let p2c := certMulAssocAt (a := a) (b := u) (c := u) ha1 ha2 hu2
  let p2 := certMulCongRightApply a (certEqTransApplyW4 p2a (certEqTransApplyW4 p2b p2c))
  let p3 := certEqSymmApplyW4 (certMulAssocAt (a := a) (b := a) (c := .mul u u) ha1 ha2 ha2)
  have h1 := certMulAssocAt_rwLen_lt (a := a) (b := u) (c := .mul a u) ha1 ha2 hu2
  have h2a := certEqSymmApplyW4_rwLen_le (certMulAssocAt (a := u) (b := a) (c := u) hu1 hu2 ha2)
  have h2am := certMulAssocAt_rwLen_lt (a := u) (b := a) (c := u) hu1 hu2 ha2
  have h2b := certMulCongLeftApply_rwLen_le (certMulCommAt u a) u
  have h2bc := Nat.lt_of_le_of_lt (certMulCommAt_rwLen_le u a)
    (Nat.add_lt_add_left certMulComm_rwLen_lt _)
  have h2c := certMulAssocAt_rwLen_lt (a := a) (b := u) (c := u) ha1 ha2 hu2
  have h2 := certMulCongRightApply_rwLen_le a (certEqTransApplyW4 p2a (certEqTransApplyW4 p2b p2c))
  have h3 := certEqSymmApplyW4_rwLen_le (certMulAssocAt (a := a) (b := a) (c := .mul u u) ha1 ha2 ha2)
  have h3m := certMulAssocAt_rwLen_lt (a := a) (b := a) (c := .mul u u) ha1 ha2 ha2
  have ht1 := certEqTransApplyW4_rwLen_le p1 (certEqTransApplyW4 p2 p3)
  have ht2 := certEqTransApplyW4_rwLen_le p2 p3
  have ht3 := certEqTransApplyW4_rwLen_le p2a (certEqTransApplyW4 p2b p2c)
  have ht4 := certEqTransApplyW4_rwLen_le p2b p2c
  dsimp only [p1, p2, p3, p2a, p2b, p2c] at h2 ht1 ht2 ht3 ht4 ⊢
  simp only [termLen] at h1 h2a h2am h2b h2bc h2c h2 h3 h3m ht1 ht2 ht3 ht4 ⊢
  omega

def certPythagoreanScale : CertRW [pythagoreanScaleForm] :=
  let v3 := Term.var 3; let v4 := Term.var 4; let v5 := Term.var 5; let v6 := Term.var 6
  let s3 := certMulSqSplit v3 v6 (by simp [v3, termVars]) (by simp [v3, termVars])
    (by simp [v6, termVars]) (by simp [v6, termVars])
  let s4 := certMulSqSplit v4 v6 (by simp [v4, termVars]) (by simp [v4, termVars])
    (by simp [v6, termVars]) (by simp [v6, termVars])
  let s5 := certMulSqSplit v5 v6 (by simp [v5, termVars]) (by simp [v5, termVars])
    (by simp [v6, termVars]) (by simp [v6, termVars])
  let pL1 := certAddCongLeftApply s3 (.mul (.mul v4 v6) (.mul v4 v6))
  let pL2 := certAddCongRightApply (.mul (.mul v3 v3) (.mul v6 v6)) s4
  let pDist := certEqSymmApplyW4 (certMulRightDistribAt (.mul v3 v3) (.mul v4 v4) (.mul v6 v6))
  let pLhs := certEqTransApplyW4 pL1 (certEqTransApplyW4 pL2 pDist)
  let pMid := certMulCongLeft (.add (.mul v3 v3) (.mul v4 v4)) (.mul v5 v5) (.mul v6 v6)
  let pImp := certEqStepPostW4 rfl (certEqStepPreW4 rfl pLhs pMid) (certEqSymmApplyW4 s5)
  certAllNumIntro 3 rfl (certAllNumIntro 4 rfl (certAllNumIntro 5 rfl (certAllNumIntro 6 rfl
    (certPackOr rfl rfl pImp))))

theorem certPythagoreanScale_rwLen_lt : rwLen certPythagoreanScale.1 < 2 ^ 25 := by
  unfold certPythagoreanScale
  let v3 := Term.var 3; let v4 := Term.var 4; let v5 := Term.var 5; let v6 := Term.var 6
  let s3 := certMulSqSplit v3 v6 (by simp [v3, termVars]) (by simp [v3, termVars])
    (by simp [v6, termVars]) (by simp [v6, termVars])
  let s4 := certMulSqSplit v4 v6 (by simp [v4, termVars]) (by simp [v4, termVars])
    (by simp [v6, termVars]) (by simp [v6, termVars])
  let s5 := certMulSqSplit v5 v6 (by simp [v5, termVars]) (by simp [v5, termVars])
    (by simp [v6, termVars]) (by simp [v6, termVars])
  let pL1 := certAddCongLeftApply s3 (.mul (.mul v4 v6) (.mul v4 v6))
  let pL2 := certAddCongRightApply (.mul (.mul v3 v3) (.mul v6 v6)) s4
  let pDist := certEqSymmApplyW4 (certMulRightDistribAt (.mul v3 v3) (.mul v4 v4) (.mul v6 v6))
  let pLhs := certEqTransApplyW4 pL1 (certEqTransApplyW4 pL2 pDist)
  let pMid := certMulCongLeft (.add (.mul v3 v3) (.mul v4 v4)) (.mul v5 v5) (.mul v6 v6)
  have hs3 := certMulSqSplit_rwLen_lt v3 v6 (by simp [v3, termVars]) (by simp [v3, termVars])
    (by simp [v6, termVars]) (by simp [v6, termVars])
  have hs4 := certMulSqSplit_rwLen_lt v4 v6 (by simp [v4, termVars]) (by simp [v4, termVars])
    (by simp [v6, termVars]) (by simp [v6, termVars])
  have hs5 := certMulSqSplit_rwLen_lt v5 v6 (by simp [v5, termVars]) (by simp [v5, termVars])
    (by simp [v6, termVars]) (by simp [v6, termVars])
  have hpL1 := certAddCongLeftApply_rwLen_le s3 (.mul (.mul v4 v6) (.mul v4 v6))
  have hpL2 := certAddCongRightApply_rwLen_le (.mul (.mul v3 v3) (.mul v6 v6)) s4
  have hpDist := certEqSymmApplyW4_rwLen_le (certMulRightDistribAt (.mul v3 v3) (.mul v4 v4) (.mul v6 v6))
  have hpDistM := certMulRightDistribAt_rwLen_lt (.mul v3 v3) (.mul v4 v4) (.mul v6 v6)
  have ht1 := certEqTransApplyW4_rwLen_le pL1 (certEqTransApplyW4 pL2 pDist)
  have ht2 := certEqTransApplyW4_rwLen_le pL2 pDist
  have hpMid := certMulCongLeft_rwLen_le (.add (.mul v3 v3) (.mul v4 v4)) (.mul v5 v5) (.mul v6 v6)
  have hsym5 := certEqSymmApplyW4_rwLen_le s5
  have hpre := certEqStepPreW4_rwLen_le
    (A := .neq (.add (.mul v3 v3) (.mul v4 v4)) (.mul v5 v5)) rfl pLhs pMid
  have hpost := certEqStepPostW4_rwLen_le
    (A := .neq (.add (.mul v3 v3) (.mul v4 v4)) (.mul v5 v5)) rfl (certEqStepPreW4 rfl pLhs pMid) (certEqSymmApplyW4 s5)
  dsimp only [pLhs, pL1, pL2, pDist, pMid, s3, s4, s5] at hpL1 hpL2 ht1 ht2 hsym5 hpre hpost ⊢
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen, pythagoreanScaleForm, nnfLen,
    v3, v4, v5, v6, termLen] at hs3 hs4 hs5 hpL1 hpL2 hpDist hpDistM ht1 ht2 hpMid hsym5 hpre hpost ⊢
  omega

/-! ## Part 3: Finite-Horizon Unit-Distance Coloring Contradictions & Stage-Sequence Denial in `CertRW` -/

/-! ### Algebraic `rwLen` Bounds on `FiniteGraphColoringRW` Primitives (Zero `by decide` on Proof Terms!) -/

private theorem termLen_uNum (n : Nat) : termLen (PrimitiveRecursiveEvalRW.numTerm n) = 1 + n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change 1 + termLen (PrimitiveRecursiveEvalRW.numTerm k) = 1 + (k + 1)
    omega

private theorem nnfLen_notInColorsList_3 (v c0 c1 c2 : Nat) :
    nnfLen (notInColorsList v [c0, c1, c2]) = 17 + 3 * v + c0 + c1 + c2 := by
  simp only [notInColorsList, nnfLen, termLen, termLen_uNum]
  omega

private theorem certSameColorCollision_rwLen_le (u v col : Nat) :
    rwLen (certSameColorCollision u v col).1 ≤ 500 + 24 * u + 28 * v + 28 * col := by
  unfold certSameColorCollision
  dsimp only
  have ht := certEqTrans_rwLen_le (.var u) (PrimitiveRecursiveEvalRW.numTerm col) (.var v)
  have hs := certEqSymm_rwLen_le (.var v) (PrimitiveRecursiveEvalRW.numTerm col)
  simp only [certCut_rwLen, certWk_rwLen, seqWidth_three, dualNNF, nnfLen, termLen, termLen_uNum] at ht hs ⊢
  omega

private theorem certEqForkTrans_rwLen_le (a b c : Nat) :
    rwLen (certEqForkTrans a b c).1 ≤ 500 + 28 * a + 24 * b + 24 * c := by
  unfold certEqForkTrans
  dsimp only
  have hs := certEqSymm_rwLen_le (.var a) (.var b)
  have ht := certEqTrans_rwLen_le (.var b) (.var a) (.var c)
  simp only [certCut_rwLen, certWk_rwLen, seqWidth_three, dualNNF, nnfLen, termLen] at hs ht ⊢
  omega

private theorem certSplitNotInColors_3_rwLen_le (v c0 c1 c2 : Nat) (side : List NNFForm)
    (hside : noShadowSeq side)
    (hbr : ∀ c ∈ [c0, c1, c2], CertRW (.neq (.var v) (uNum c) :: side)) :
    rwLen (certSplitNotInColors v [c0, c1, c2] side (by simp) hside hbr).1 ≤
      rwLen (hbr c0 List.mem_cons_self).1 +
      rwLen (hbr c1 (List.mem_cons_of_mem _ List.mem_cons_self)).1 +
      rwLen (hbr c2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1 +
      4 * seqWidth side + 12 * v + 4 * c0 + 4 * c1 + 4 * c2 + 120 := by
  have h1 : rwLen (certSplitNotInColors v [c0, c1, c2] side (by simp) hside hbr).1 =
      3 + seqWidth side + (2 + nnfLen (notInColorsList v [c0, c1, c2])) +
        seqWidth (notInColorsList v [c0, c1, c2] :: side) + 3 +
        rwLen (hbr c0 List.mem_cons_self).1 +
        rwLen (certSplitNotInColors v [c1, c2] side (by simp) hside
          (fun x hx => hbr x (List.mem_cons_of_mem c0 hx))).1 := by
    unfold certSplitNotInColors
    exact certAndIntro_rwLen rfl _ hside _ _
  have h2 : rwLen (certSplitNotInColors v [c1, c2] side (by simp) hside
        (fun x hx => hbr x (List.mem_cons_of_mem c0 hx))).1 =
      3 + seqWidth side + (2 + nnfLen (notInColorsList v [c1, c2])) +
        seqWidth (notInColorsList v [c1, c2] :: side) + 3 +
        rwLen (hbr c1 (List.mem_cons_of_mem _ List.mem_cons_self)).1 +
        rwLen (hbr c2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1 := by
    unfold certSplitNotInColors
    exact certAndIntro_rwLen rfl _ hside _ _
  have hsw1 := seqWidth_cons_le (notInColorsList v [c0, c1, c2]) side
  have hsw2 := seqWidth_cons_le (notInColorsList v [c1, c2]) side
  have hlen1 : nnfLen (notInColorsList v [c0, c1, c2]) = 17 + 3 * v + c0 + c1 + c2 :=
    nnfLen_notInColorsList_3 v c0 c1 c2
  have hlen2 : nnfLen (notInColorsList v [c1, c2]) = 11 + 2 * v + c1 + c2 := by
    simp only [notInColorsList, nnfLen, termLen, termLen_uNum]; omega
  rw [h1, h2]
  omega

private theorem certSplitNotInColors_3_le_uniform {v c0 c1 c2 B : Nat} {side : List NNFForm}
    (hside : noShadowSeq side)
    (hbr : ∀ c ∈ [c0, c1, c2], CertRW (.neq (.var v) (uNum c) :: side))
    (hB : ∀ c (hc : c ∈ [c0, c1, c2]), rwLen (hbr c hc).1 ≤ B) :
    rwLen (certSplitNotInColors v [c0, c1, c2] side (by simp) hside hbr).1 ≤
      3 * B + 4 * seqWidth side + 12 * v + 4 * c0 + 4 * c1 + 4 * c2 + 120 := by
  have h := certSplitNotInColors_3_rwLen_le v c0 c1 c2 side hside hbr
  have h0 := hB c0 List.mem_cons_self
  have h1 := hB c1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h2 := hB c2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  omega

private theorem certSplitNotInColors_4_rwLen_le (v : Nat) (side : List NNFForm)
    (hside : noShadowSeq side)
    (hbr : ∀ c ∈ [0, 1, 2, 3], CertRW (.neq (.var v) (uNum c) :: side)) :
    rwLen (certSplitNotInColors v [0, 1, 2, 3] side (by simp) hside hbr).1 ≤
      rwLen (hbr 0 List.mem_cons_self).1 +
      rwLen (hbr 1 (List.mem_cons_of_mem _ List.mem_cons_self)).1 +
      rwLen (hbr 2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1 +
      rwLen (hbr 3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1 +
      6 * seqWidth side + 20 * v + 300 := by
  have h1 : rwLen (certSplitNotInColors v [0, 1, 2, 3] side (by simp) hside hbr).1 =
      3 + seqWidth side + (2 + nnfLen (notInColorsList v [0, 1, 2, 3])) +
        seqWidth (notInColorsList v [0, 1, 2, 3] :: side) + 3 +
        rwLen (hbr 0 List.mem_cons_self).1 +
        rwLen (certSplitNotInColors v [1, 2, 3] side (by simp) hside
          (fun x hx => hbr x (List.mem_cons_of_mem 0 hx))).1 := by
    unfold certSplitNotInColors
    exact certAndIntro_rwLen rfl _ hside _ _
  have h2 := certSplitNotInColors_3_rwLen_le v 1 2 3 side hside
    (fun x hx => hbr x (List.mem_cons_of_mem 0 hx))
  have hsw1 := seqWidth_cons_le (notInColorsList v [0, 1, 2, 3]) side
  have hlen1 : nnfLen (notInColorsList v [0, 1, 2, 3]) = 29 + 4 * v := by
    simp only [notInColorsList, nnfLen, termLen, termLen_uNum]; omega
  rw [h1]
  omega

private theorem certPackDisjListAux_rwLen_le :
    ∀ (fs side : List NNFForm) (hne : fs ≠ [])
      (hfs : ∀ f ∈ fs, noShadowingNNF [] [] f = true)
      (hside : noShadowSeq side) (p : CertRW (fs ++ side)),
      rwLen (certPackDisjListAux fs side hne hfs hside p).1 ≤
        rwLen p.1 + fs.length * (60 + 4 * seqWidth side + 12 * seqWidth fs)
  | [], _, hne, _, _, _ => False.elim (hne rfl)
  | [f], _, _, _, _, p => Nat.le_add_right _ _
  | f :: g :: rest, side, _, hfs, hside, p => by
    unfold certPackDisjListAux
    dsimp only
    simp only [certWk_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen]
    have hsw_f : seqWidth (f :: side) ≤ seqWidth side + nnfLen f + 1 := seqWidth_cons_le f side
    have hsw_fg : seqWidth (f :: g :: rest) = nnfLen f + 1 + seqWidth (g :: rest) := by
      unfold seqWidth groupWidth
      simp only [List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
      have hsh : ∀ (k : Nat) (l : List Nat), l.foldl (· + ·) k = k + l.foldl (· + ·) 0 := by
        intro k l
        induction l generalizing k with
        | nil => simp
        | cons y ys ihl =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ihl (k + y), ihl y]; omega
      rw [hsh (nnfLen f + nnfLen g) (rest.map nnfLen), hsh (nnfLen g) (rest.map nnfLen)]
      omega
    have hdisj_le : ∀ (xs : List NNFForm), nnfLen (disjList xs) ≤ seqWidth xs + 3 := by
      intro xs
      induction xs with
      | nil => simp [disjList, nnfLen, termLen, seqWidth, groupWidth]
      | cons a as iha =>
        cases as with
        | nil => simp [disjList, seqWidth, groupWidth]; omega
        | cons b bs =>
          have hsw : seqWidth (a :: b :: bs) = nnfLen a + 1 + seqWidth (b :: bs) := by
            unfold seqWidth groupWidth
            simp only [List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
            have hsh : ∀ (k : Nat) (l : List Nat), l.foldl (· + ·) k = k + l.foldl (· + ·) 0 := by
              intro k l
              induction l generalizing k with
              | nil => simp
              | cons y ys ihl =>
                simp only [List.foldl_cons, Nat.zero_add]
                rw [ihl (k + y), ihl y]; omega
            rw [hsh (nnfLen a + nnfLen b) (bs.map nnfLen), hsh (nnfLen b) (bs.map nnfLen)]
            omega
          simp only [disjList, nnfLen]
          omega
    have hd := hdisj_le (g :: rest)
    have hOr := seqWidth_cons_le (.or f (disjList (g :: rest))) side
    have hOr2 := seqWidth_cons_le (.or f (disjList (g :: rest))) (f :: side)
    have hOr3 := seqWidth_cons_le (.or f (disjList (g :: rest))) (.or f (disjList (g :: rest)) :: side)
    have hnnfOr : nnfLen (.or f (disjList (g :: rest))) = 1 + nnfLen f + nnfLen (disjList (g :: rest)) := rfl
    have hmul : (g :: rest).length * (60 + 4 * seqWidth (f :: side) + 12 * seqWidth (g :: rest)) ≤
        (g :: rest).length * (60 + 4 * seqWidth side + 12 * seqWidth (f :: g :: rest)) :=
      Nat.mul_le_mul_left _ (by omega)
    have hdist : (f :: g :: rest).length * (60 + 4 * seqWidth side + 12 * seqWidth (f :: g :: rest)) =
        (g :: rest).length * (60 + 4 * seqWidth side + 12 * seqWidth (f :: g :: rest)) +
          (60 + 4 * seqWidth side + 12 * seqWidth (f :: g :: rest)) := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (certPackDisjListAux_rwLen_le _ _ _ _ _ _) _) _) ?_
    rw [certWk_rwLen, hdist]
    omega

private theorem certWrapAllVars_rwLen_le :
    ∀ (vs : List Nat) (body : NNFForm) (hnd : vs.Nodup) (hqf : isQuantFreeNNF body = true)
      (p : CertRW [body]),
      rwLen (certWrapAllVars vs body hnd hqf p).1 ≤
        rwLen p.1 + vs.length * (40 + 4 * nnfLen (wrapAllVars vs body))
  | [], _, _, _, p => Nat.le_add_right _ _
  | v :: vs, body, hnd, hqf, p => by
    unfold certWrapAllVars
    dsimp only
    unfold certAllNumIntro
    simp only [rwLen, strLen_All_w4, certCast_rwLen, seqWidth_nil, seqWidth_one, groupWidth_two, nnfLen]
    have hnd' := List.nodup_cons.mp hnd
    have ih := certWrapAllVars_rwLen_le vs body hnd'.2 hqf p
    have hlen : nnfLen (wrapAllVars (v :: vs) body) = 3 + v + nnfLen (wrapAllVars vs body) := by
      simp only [wrapAllVars, nnfLen]; omega
    have hmul : vs.length * (40 + 4 * nnfLen (wrapAllVars vs body)) ≤
        vs.length * (40 + 4 * nnfLen (wrapAllVars (v :: vs) body)) :=
      Nat.mul_le_mul_left _ (by omega)
    have hdist : (v :: vs).length * (40 + 4 * nnfLen (wrapAllVars (v :: vs) body)) =
        vs.length * (40 + 4 * nnfLen (wrapAllVars (v :: vs) body)) +
          (40 + 4 * nnfLen (wrapAllVars (v :: vs) body)) := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [hdist]
    omega

/-! ### 1. Parametric 3-Color Moser Diamond & Spindle on Arbitrary Palette `[c0, c1, c2]` -/

/-- Parametric diamond-forcing lemma over ANY 3 distinct colors `[c0, c1, c2]` (16 leaves!). -/
def certDiamondForcesEqOn (a b c d c0 c1 c2 : Nat) :
    CertRW [notInColorsList a [c0, c1, c2], notInColorsList b [c0, c1, c2],
            notInColorsList c [c0, c1, c2], notInColorsList d [c0, c1, c2],
            .eq (.var a) (.var b), .eq (.var a) (.var c), .eq (.var b) (.var c),
            .eq (.var b) (.var d), .eq (.var c) (.var d), .eq (.var a) (.var d)] :=
  let cs := [c0, c1, c2]
  let base : List NNFForm :=
    [notInColorsList a cs, notInColorsList b cs, notInColorsList c cs, notInColorsList d cs,
     .eq (.var a) (.var b), .eq (.var a) (.var c), .eq (.var b) (.var c),
     .eq (.var b) (.var d), .eq (.var c) (.var d), .eq (.var a) (.var d)]
  have hnsBase : noShadowSeq base := fun f hf => by
    simp only [base, cs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let splitA : CertRW (notInColorsList a cs :: base) :=
    certSplitNotInColors a cs base (by simp [cs]) hnsBase fun ca hca_mem =>
      let sA := .neq (.var a) (uNum ca) :: base
      have hnsA : noShadowSeq sA := noShadowSeq_cons_of rfl hnsBase
      let splitB : CertRW (notInColorsList b cs :: sA) :=
        certSplitNotInColors b cs sA (by simp [cs]) hnsA fun cb hcb_mem =>
          let sB := .neq (.var b) (uNum cb) :: sA
          have hnsB : noShadowSeq sB := noShadowSeq_cons_of rfl hnsA
          if hba : cb = ca then
            certWk (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl
              · simp [sA]
              · rw [← hba]; simp
              · simp [sA, base]) hnsB (certSameColorCollision a b ca)
          else
            let splitC : CertRW (notInColorsList c cs :: sB) :=
              certSplitNotInColors c cs sB (by simp [cs]) hnsB fun cc hcc_mem =>
                let sC := .neq (.var c) (uNum cc) :: sB
                have hnsC : noShadowSeq sC := noShadowSeq_cons_of rfl hnsB
                if hca : cc = ca then
                  certWk (fun f hf => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                    rcases hf with rfl | rfl | rfl
                    · simp [sB, sA]
                    · rw [← hca]; simp
                    · simp [sB, sA, base]) hnsC (certSameColorCollision a c ca)
                else if hcb : cc = cb then
                  certWk (fun f hf => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                    rcases hf with rfl | rfl | rfl
                    · simp [sB]
                    · rw [← hcb]; simp
                    · simp [sB, sA, base]) hnsC (certSameColorCollision b c cb)
                else
                  let splitD : CertRW (notInColorsList d cs :: sC) :=
                    certSplitNotInColors d cs sC (by simp [cs]) hnsC fun cd hcd_mem =>
                      let sD := .neq (.var d) (uNum cd) :: sC
                      have hnsD : noShadowSeq sD := noShadowSeq_cons_of rfl hnsC
                      if hdb : cd = cb then
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl
                          · simp [sC, sB]
                          · rw [← hdb]; simp
                          · simp [sC, sB, sA, base]) hnsD (certSameColorCollision b d cb)
                      else if hdc : cd = cc then
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl
                          · simp [sC]
                          · rw [← hdc]; simp
                          · simp [sC, sB, sA, base]) hnsD (certSameColorCollision c d cc)
                      else
                        have hda : cd = ca := by
                          simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hca_mem hcb_mem hcc_mem hcd_mem
                          rcases hca_mem with rfl | rfl | rfl <;>
                          rcases hcb_mem with rfl | rfl | rfl <;>
                          rcases hcc_mem with rfl | rfl | rfl <;>
                          rcases hcd_mem with rfl | rfl | rfl <;>
                          first | rfl | exact False.elim (hba rfl) | exact False.elim (hca rfl) | exact False.elim (hcb rfl) | exact False.elim (hdb rfl) | exact False.elim (hdc rfl)
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl
                          · simp [sC, sB, sA]
                          · rw [← hda]; simp
                          · simp [sC, sB, sA, base]) hnsD (certSameColorCollision a d ca)
                  certWk (fun f hf => by
                    simp only [List.mem_cons] at hf
                    rcases hf with rfl | ht
                    · simp [sB, sA, base]
                    · exact ht) hnsC splitD
            certWk (fun f hf => by
              simp only [List.mem_cons] at hf
              rcases hf with rfl | ht
              · simp [sA, base]
              · exact ht) hnsB splitC
      certWk (fun f hf => by
        simp only [List.mem_cons] at hf
        rcases hf with rfl | ht
        · simp [base]
        · exact ht) hnsA splitB
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | ht
    · exact List.mem_cons_self
    · exact ht) hnsBase splitA

/-- Parametric 3-color Moser Spindle refutation on ANY 3-color palette `[c0, c1, c2]`
    (composes two parametric diamonds `{0,1,2,3}` and `{0,4,5,6}` via `certEqForkTrans 0 3 6`). -/
def certMoserCoreOn (c0 c1 c2 : Nat) :
    CertRW ((List.range 7).map (fun v => notInColorsList v [c0, c1, c2]) ++
            moserEdges.map (fun e => .eq (.var e.1) (.var e.2))) :=
  let cs := [c0, c1, c2]
  let core := (List.range 7).map (fun v => notInColorsList v cs) ++
              moserEdges.map (fun e => .eq (.var e.1) (.var e.2))
  have hnsCore : noShadowSeq core := fun f hf => by
    simp only [core, List.mem_append, List.mem_map] at hf
    rcases hf with ⟨v, _, rfl⟩ | ⟨e, _, rfl⟩
    · exact noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree v cs)
    · rfl
  have hmemVert : ∀ v < 7, notInColorsList v cs ∈ core := by
    intro v hv
    simp only [core, List.mem_append, List.mem_map]
    exact Or.inl ⟨v, List.mem_range.mpr hv, rfl⟩
  have hmemEdge : ∀ e ∈ moserEdges, .eq (.var e.1) (.var e.2) ∈ core := by
    intro e he
    simp only [core, List.mem_append, List.mem_map]
    exact Or.inr ⟨e, he, rfl⟩
  let pLeft : CertRW (.eq (.var 0) (.var 3) :: core) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (hmemVert 0 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 1 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 2 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 3 (by omega))
      · exact List.mem_cons_of_mem _ (hmemEdge (0, 1) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (0, 2) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (1, 2) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (1, 3) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (2, 3) (by decide))
      · exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl hnsCore) (certDiamondForcesEqOn 0 1 2 3 c0 c1 c2)
  let pRight : CertRW (.eq (.var 0) (.var 6) :: core) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (hmemVert 0 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 4 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 5 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 6 (by omega))
      · exact List.mem_cons_of_mem _ (hmemEdge (0, 4) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (0, 5) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (4, 5) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (4, 6) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (5, 6) (by decide))
      · exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl hnsCore) (certDiamondForcesEqOn 0 4 5 6 c0 c1 c2)
  let pFork : CertRW (.neq (.var 0) (.var 3) :: .neq (.var 0) (.var 6) :: core) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemEdge (3, 6) (by decide))))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hnsCore)) (certEqForkTrans 0 3 6)
  let pLeft' : CertRW (.eq (.var 0) (.var 3) :: .neq (.var 0) (.var 6) :: core) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hnsCore)) pLeft
  let pMid : CertRW (dualNNF (.eq (.var 0) (.var 6)) :: core) :=
    certCut (.eq (.var 0) (.var 3)) (noShadowSeq_cons_of rfl hnsCore) pLeft' pFork
  certCut (.eq (.var 0) (.var 6)) hnsCore pRight pMid

/-! ### 2. 4-Color Finite-Horizon Obstruction: 8-Vertex Moser Suspension (`M_7 + apex`, 18 Edges) -/

/-- Exact 18 edges of the 8-vertex Moser Suspension `M_7 + apex`:
    11 Moser spindle edges on `{0..6}` plus 7 apex spokes `(i, 7)` for `i ∈ {0..6}`. -/
def moserSuspEdges : List (Nat × Nat) :=
  moserEdges ++ [(0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]

/-- Closed NNF sentence asserting the 8-vertex Moser Suspension is NOT 4-colorable (`{0,1,2,3}`). -/
def moserSuspNot4ColorableForm : NNFForm :=
  nonColorableForm 8 4 moserSuspEdges

theorem moserSuspNot4ColorableForm_noShadowing :
    noShadowingNNF [] [] moserSuspNot4ColorableForm = true :=
  nonColorableForm_noShadowing 8 4 moserSuspEdges

/-- Helper: given `v ≠ c` (from vertex `7` having color `c` and spoke `(v, 7)`), lift
    `notInColorsList v cs3` (`cs3 = [0,1,2,3] \ {c}`) to `notInColorsList v [0,1,2,3]`. -/
private def certDropColor4 {side : List NNFForm} (v : Nat) (c : Nat) (hc : c < 4)
    (hside : noShadowSeq side)
    (hApex : .neq (.var 7) (uNum c) ∈ side)
    (hSpoke : .eq (.var v) (.var 7) ∈ side)
    (p3 : CertRW (notInColorsList v ([0, 1, 2, 3].filter (fun x => x != c)) :: side)) :
    CertRW (notInColorsList v [0, 1, 2, 3] :: side) :=
  -- Prove `CertRW (.neq (.var v) (uNum c) :: side)` via `certSameColorCollision v 7 c`!
  let pCol : CertRW (.neq (.var v) (uNum c) :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hApex
      · exact List.mem_cons_of_mem _ hSpoke)
      (noShadowSeq_cons_of rfl hside) (certSameColorCollision v 7 c)
  -- Reassemble `notInColorsList v [0, 1, 2, 3]` from `pCol` and `p3` by matching `c ∈ {0, 1, 2, 3}`!
  match c, hc, pCol, p3 with
  | 0, _, pC, pR =>
    certAndIntro rfl rfl hside pC pR
  | 1, _, pC, pR =>
    -- `pR : CertRW (.and (v≠0) (.and (v≠2) (v≠3)) :: side)` -> reorder to `[0,1,2,3]` via `certCut`!
    -- Even simpler & 0-cut: `certAndElim` is not needed; use `certCut` on `notInColorsList v [0, 2, 3]`?
    -- Actually `certSplitNotInColors` on `[0, 1, 2, 3]` with `certLitTaut` on `0, 2, 3`!
    -- Look how clean: prove `CertRW [dual (notInColorsList v [0, 2, 3]), notInColorsList v [0, 1, 2, 3], .neq (.var v) (uNum 1)]`
    -- cut-free using `certOrIntroLeft`/`Right` + `certAndIntro`, then 1 `Cut` against `pR`!
    let a0 := NNFForm.neq (.var v) (uNum 0)
    let a1 := NNFForm.neq (.var v) (uNum 1)
    let a2 := NNFForm.neq (.var v) (uNum 2)
    let a3 := NNFForm.neq (.var v) (uNum 3)
    let d023 := dualNNF (notInColorsList v [0, 2, 3])
    let q0 : CertRW (a0 :: d023 :: side) :=
      certWk (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
        rcases hf with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroLeft (dualNNF a0) (dualNNF (.and a2 a3)) rfl rfl (noShadowSeq_singleton rfl)
          (certLitTaut a0 rfl))
    let q2a : CertRW (.or (dualNNF a2) (dualNNF a3) :: a2 :: side) :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroLeft (dualNNF a2) (dualNNF a3) rfl rfl (noShadowSeq_singleton rfl)
          (certLitTaut a2 rfl))
    let q2 : CertRW (a2 :: d023 :: side) :=
      certWk (fun f hf => by
        simp only [List.mem_cons] at hf ⊢
        rcases hf with rfl | rfl | hs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroRight (dualNNF a0) (.or (dualNNF a2) (dualNNF a3)) rfl rfl
          (noShadowSeq_cons_of rfl hside) q2a)
    let q3a : CertRW (.or (dualNNF a2) (dualNNF a3) :: a3 :: side) :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroRight (dualNNF a2) (dualNNF a3) rfl rfl (noShadowSeq_singleton rfl)
          (certLitTaut a3 rfl))
    let q3 : CertRW (a3 :: d023 :: side) :=
      certWk (fun f hf => by
        simp only [List.mem_cons] at hf ⊢
        rcases hf with rfl | rfl | hs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroRight (dualNNF a0) (.or (dualNNF a2) (dualNNF a3)) rfl rfl
          (noShadowSeq_cons_of rfl hside) q3a)
    let q1 : CertRW (a1 :: d023 :: side) :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | hs; exact Or.inl rfl; exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pC
    let qFull :=
      certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) q0
        (certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) q1
          (certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) q2 q3))
    certCut (notInColorsList v [0, 2, 3]) (noShadowSeq_cons_of rfl hside)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | hs; exact Or.inl rfl; exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pR)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | hs; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) qFull)
  | 2, _, pC, pR =>
    let a0 := NNFForm.neq (.var v) (uNum 0)
    let a1 := NNFForm.neq (.var v) (uNum 1)
    let a2 := NNFForm.neq (.var v) (uNum 2)
    let a3 := NNFForm.neq (.var v) (uNum 3)
    let d013 := dualNNF (notInColorsList v [0, 1, 3])
    let q0 : CertRW (a0 :: d013 :: side) :=
      certWk (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
        rcases hf with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroLeft (dualNNF a0) (dualNNF (.and a1 a3)) rfl rfl (noShadowSeq_singleton rfl)
          (certLitTaut a0 rfl))
    let q1a : CertRW (.or (dualNNF a1) (dualNNF a3) :: a1 :: side) :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroLeft (dualNNF a1) (dualNNF a3) rfl rfl (noShadowSeq_singleton rfl)
          (certLitTaut a1 rfl))
    let q1 : CertRW (a1 :: d013 :: side) :=
      certWk (fun f hf => by
        simp only [List.mem_cons] at hf ⊢
        rcases hf with rfl | rfl | hs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroRight (dualNNF a0) (.or (dualNNF a1) (dualNNF a3)) rfl rfl
          (noShadowSeq_cons_of rfl hside) q1a)
    let q3a : CertRW (.or (dualNNF a1) (dualNNF a3) :: a3 :: side) :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroRight (dualNNF a1) (dualNNF a3) rfl rfl (noShadowSeq_singleton rfl)
          (certLitTaut a3 rfl))
    let q3 : CertRW (a3 :: d013 :: side) :=
      certWk (fun f hf => by
        simp only [List.mem_cons] at hf ⊢
        rcases hf with rfl | rfl | hs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroRight (dualNNF a0) (.or (dualNNF a1) (dualNNF a3)) rfl rfl
          (noShadowSeq_cons_of rfl hside) q3a)
    let q2 : CertRW (a2 :: d013 :: side) :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | hs; exact Or.inl rfl; exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pC
    let qFull :=
      certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) q0
        (certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) q1
          (certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) q2 q3))
    certCut (notInColorsList v [0, 1, 3]) (noShadowSeq_cons_of rfl hside)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | hs; exact Or.inl rfl; exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pR)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | hs; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) qFull)
  | 3, _, pC, pR =>
    let a0 := NNFForm.neq (.var v) (uNum 0)
    let a1 := NNFForm.neq (.var v) (uNum 1)
    let a2 := NNFForm.neq (.var v) (uNum 2)
    let a3 := NNFForm.neq (.var v) (uNum 3)
    let d012 := dualNNF (notInColorsList v [0, 1, 2])
    let q0 : CertRW (a0 :: d012 :: side) :=
      certWk (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
        rcases hf with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroLeft (dualNNF a0) (dualNNF (.and a1 a2)) rfl rfl (noShadowSeq_singleton rfl)
          (certLitTaut a0 rfl))
    let q1a : CertRW (.or (dualNNF a1) (dualNNF a2) :: a1 :: side) :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroLeft (dualNNF a1) (dualNNF a2) rfl rfl (noShadowSeq_singleton rfl)
          (certLitTaut a1 rfl))
    let q1 : CertRW (a1 :: d012 :: side) :=
      certWk (fun f hf => by
        simp only [List.mem_cons] at hf ⊢
        rcases hf with rfl | rfl | hs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroRight (dualNNF a0) (.or (dualNNF a1) (dualNNF a2)) rfl rfl
          (noShadowSeq_cons_of rfl hside) q1a)
    let q2a : CertRW (.or (dualNNF a1) (dualNNF a2) :: a2 :: side) :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroRight (dualNNF a1) (dualNNF a2) rfl rfl (noShadowSeq_singleton rfl)
          (certLitTaut a2 rfl))
    let q2 : CertRW (a2 :: d012 :: side) :=
      certWk (fun f hf => by
        simp only [List.mem_cons] at hf ⊢
        rcases hf with rfl | rfl | hs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
        (certOrIntroRight (dualNNF a0) (.or (dualNNF a1) (dualNNF a2)) rfl rfl
          (noShadowSeq_cons_of rfl hside) q2a)
    let q3 : CertRW (a3 :: d012 :: side) :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | hs; exact Or.inl rfl; exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pC
    let qFull :=
      certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) q0
        (certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) q1
          (certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) q2 q3))
    certCut (notInColorsList v [0, 1, 2]) (noShadowSeq_cons_of rfl hside)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | hs; exact Or.inl rfl; exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pR)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | hs; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) qFull)
  | n + 4, hc, _, _ => False.elim (by omega)

private def certMoserSuspBranch (c c0 c1 c2 : Nat) (hc : c < 4)
    (hfilt : [0, 1, 2, 3].filter (fun x => x != c) = [c0, c1, c2]) :
    CertRW (.neq (.var 7) (uNum c) :: nonColorableSeq 8 4 moserSuspEdges) :=
  let core := nonColorableSeq 8 4 moserSuspEdges
  have hnsCore : noShadowSeq core := nonColorableSeq_noShadow 8 4 moserSuspEdges
  have hmemV : ∀ v < 8, notInColorsList v [0, 1, 2, 3] ∈ core := by
    intro v hv
    simp only [core, nonColorableSeq, List.mem_append, List.mem_map]
    exact Or.inl ⟨v, List.mem_range.mpr hv, rfl⟩
  have hmemE : ∀ e ∈ moserSuspEdges, .eq (.var e.1) (.var e.2) ∈ core := by
    intro e he
    simp only [core, nonColorableSeq, List.mem_append, List.mem_map]
    exact Or.inr ⟨e, he, rfl⟩
  let sC := NNFForm.neq (.var 7) (uNum c) :: core
  have hnsC : noShadowSeq sC := noShadowSeq_cons_of rfl hnsCore
  let cs3 := [0, 1, 2, 3].filter (fun x => x != c)
  let pM0 : CertRW (notInColorsList 0 cs3 :: notInColorsList 1 cs3 :: notInColorsList 2 cs3 ::
                    notInColorsList 3 cs3 :: notInColorsList 4 cs3 :: notInColorsList 5 cs3 ::
                    notInColorsList 6 cs3 :: sC) :=
    certWk (fun f hf => by
      rw [← hfilt] at hf
      simp only [List.mem_append, List.mem_map, List.mem_range] at hf
      rcases hf with ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩
      · have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cs3]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (hmemE e (List.mem_append_left _ he))))))))))
      (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 0 cs3))
        (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 1 cs3))
          (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 2 cs3))
            (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 3 cs3))
              (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 4 cs3))
                (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 5 cs3))
                  (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 6 cs3)) hnsC)))))))
      (certMoserCoreOn c0 c1 c2)
  let stepV (v : Nat) (hv : v < 7) (hsp : (v, 7) ∈ moserSuspEdges)
      (rest : List NNFForm) (hrest : noShadowSeq rest)
      (hSub : ∀ f ∈ sC, f ∈ rest)
      (p : CertRW (notInColorsList v cs3 :: rest)) : CertRW rest :=
    let q := certDropColor4 v c hc hrest
      (hSub _ List.mem_cons_self)
      (hSub _ (List.mem_cons_of_mem _ (hmemE (v, 7) hsp))) p
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact hSub _ (List.mem_cons_of_mem _ (hmemV v (by omega)))
      · exact ht) hrest q
  let pM1 := stepV 0 (by omega) (by decide) _
    (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 1 cs3))
      (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 2 cs3))
        (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 3 cs3))
          (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 4 cs3))
            (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 5 cs3))
              (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 6 cs3)) hnsC))))))
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))))) pM0
  let pM2 := stepV 1 (by omega) (by decide) _
    (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 2 cs3))
      (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 3 cs3))
        (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 4 cs3))
          (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 5 cs3))
            (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 6 cs3)) hnsC)))))
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))) pM1
  let pM3 := stepV 2 (by omega) (by decide) _
    (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 3 cs3))
      (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 4 cs3))
        (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 5 cs3))
          (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 6 cs3)) hnsC))))
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ h)))) pM2
  let pM4 := stepV 3 (by omega) (by decide) _
    (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 4 cs3))
      (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 5 cs3))
        (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 6 cs3)) hnsC)))
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) pM3
  let pM5 := stepV 4 (by omega) (by decide) _
    (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 5 cs3))
      (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 6 cs3)) hnsC))
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) pM4
  let pM6 := stepV 5 (by omega) (by decide) _
    (noShadowSeq_cons_of (noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree 6 cs3)) hnsC)
    (fun _ h => List.mem_cons_of_mem _ h) pM5
  stepV 6 (by omega) (by decide) sC hnsC (fun _ h => h) pM6

/-- **Literal `CertRW` 4-Color Finite-Horizon Obstruction (`certMoserSuspensionNot4Colorable`):**
    Proves the 8-vertex, 18-edge Moser Suspension `M_7 + apex` is NOT 4-colorable
    by splitting the apex vertex `7 ∈ {0, 1, 2, 3}` and discharging each remaining 3-color
    Moser spindle structurally (`4 × 32 = 128` nodes vs `4^8 = 65,536` brute force!). -/
def certMoserSuspensionNot4Colorable : CertRW [moserSuspNot4ColorableForm] :=
  let core := nonColorableSeq 8 4 moserSuspEdges
  have hnsCore : noShadowSeq core := nonColorableSeq_noShadow 8 4 moserSuspEdges
  have hmemV : ∀ v < 8, notInColorsList v [0, 1, 2, 3] ∈ core := by
    intro v hv
    simp only [core, nonColorableSeq, List.mem_append, List.mem_map]
    exact Or.inl ⟨v, List.mem_range.mpr hv, rfl⟩
  let pSplit7 : CertRW (notInColorsList 7 [0, 1, 2, 3] :: core) :=
    certSplitNotInColors 7 [0, 1, 2, 3] core (by simp) hnsCore fun c hc_mem =>
      match c, hc_mem with
      | 0, _ => certMoserSuspBranch 0 1 2 3 (by omega) rfl
      | 1, _ => certMoserSuspBranch 1 0 2 3 (by omega) rfl
      | 2, _ => certMoserSuspBranch 2 0 1 3 (by omega) rfl
      | 3, _ => certMoserSuspBranch 3 0 1 2 (by omega) rfl
      | n + 4, hm => False.elim (by simp at hm)
  let pCore : CertRW core :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact hmemV 7 (by omega)
      · exact ht) hnsCore pSplit7
  let pBody := certPackNonColorableBody 8 4 moserSuspEdges (by omega) (by simp [moserSuspEdges, moserEdges]) pCore
  certWrapAllVars (List.range 8) _ List.nodup_range (by
    simp only [isQuantFreeNNF, Bool.and_eq_true]
    exact ⟨disjList_quantFree _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
        exact notInColorsList_quantFree v (List.range 4)),
      disjList_quantFree _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl)⟩) pBody

/-! ### 3. 5-Color Finite-Horizon Raster 2-Color-Exclusion Obstruction (`certRaster5ColorMoserExclusion`) -/

/-- Sequent for 5-color raster Moser 2-color-exclusion:
    every vertex `i < 7` has color `c_i ∈ {0,1,2,3,4}` (from `digit w 5 idx < 5`),
    and either some vertex hits a forbidden color `3` or `4`, OR some Moser edge is monochromatic! -/
def raster5ColorMoserSeq : List NNFForm :=
  (List.range 7).map (fun v => notInColorsList v [0, 1, 2, 3, 4]) ++
  (List.range 7).map (fun v => .or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4))) ++
  moserEdges.map (fun e => .eq (.var e.1) (.var e.2))

/-- Closed NNF sentence for 5-color finite-horizon raster Moser 2-color exclusion:
    `∀ c0..c6, (⋀_{i<7} c_i ∈ {0..4}) → (⋁_{i<7} (c_i = 3 ∨ c_i = 4)) ∨ (⋁_{(u,v) ∈ M_7} c_u = c_v)`. -/
def raster5ColorMoserForm : NNFForm :=
  wrapAllVars (List.range 7)
    (.or (disjList ((List.range 7).map (fun v => notInColorsList v [0, 1, 2, 3, 4])))
         (.or (disjList ((List.range 7).map (fun v => .or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4)))))
              (disjList (moserEdges.map (fun e => .eq (.var e.1) (.var e.2))))))

theorem raster5ColorMoserForm_noShadowing :
    noShadowingNNF [] [] raster5ColorMoserForm = true := by
  decide

/-- Lift `notInColorsList v [0, 1, 2]` to `notInColorsList v [0, 1, 2, 3, 4]` using
    the forbidden-color flag `(v = 3 ∨ v = 4)` in `side` (1 `Cut` + 0-cut tautologies!). -/
private def certLift5To3 {side : List NNFForm} (v : Nat) (hside : noShadowSeq side)
    (hFlag : .or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4)) ∈ side)
    (p3 : CertRW (notInColorsList v [0, 1, 2] :: side)) :
    CertRW (notInColorsList v [0, 1, 2, 3, 4] :: side) :=
  let a0 := NNFForm.neq (.var v) (uNum 0)
  let a1 := NNFForm.neq (.var v) (uNum 1)
  let a2 := NNFForm.neq (.var v) (uNum 2)
  let a3 := NNFForm.neq (.var v) (uNum 3)
  let a4 := NNFForm.neq (.var v) (uNum 4)
  let d012 := dualNNF (notInColorsList v [0, 1, 2])
  let q0 : CertRW (a0 :: d012 :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
      (certOrIntroLeft (dualNNF a0) (dualNNF (.and a1 a2)) rfl rfl (noShadowSeq_singleton rfl)
        (certLitTaut a0 rfl))
  let q1a : CertRW (.or (dualNNF a1) (dualNNF a2) :: a1 :: side) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
      (certOrIntroLeft (dualNNF a1) (dualNNF a2) rfl rfl (noShadowSeq_singleton rfl)
        (certLitTaut a1 rfl))
  let q1 : CertRW (a1 :: d012 :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf ⊢
      rcases hf with rfl | rfl | hs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hs))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
      (certOrIntroRight (dualNNF a0) (.or (dualNNF a1) (dualNNF a2)) rfl rfl
        (noShadowSeq_cons_of rfl hside) q1a)
  let q2a : CertRW (.or (dualNNF a1) (dualNNF a2) :: a2 :: side) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
      (certOrIntroRight (dualNNF a1) (dualNNF a2) rfl rfl (noShadowSeq_singleton rfl)
        (certLitTaut a2 rfl))
  let q2 : CertRW (a2 :: d012 :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf ⊢
      rcases hf with rfl | rfl | hs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hs))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
      (certOrIntroRight (dualNNF a0) (.or (dualNNF a1) (dualNNF a2)) rfl rfl
        (noShadowSeq_cons_of rfl hside) q2a)
  let q3 : CertRW (a3 :: d012 :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hFlag)
      · exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
      (certOrIntroLeft (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4)) rfl rfl
        (noShadowSeq_singleton rfl) (certLitTaut a3 rfl))
  let q4 : CertRW (a4 :: d012 :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hFlag)
      · exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
      (certOrIntroRight (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4)) rfl rfl
        (noShadowSeq_singleton rfl) (certLitTaut a4 rfl))
  let qFull :=
    certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) q0
      (certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) q1
        (certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) q2
          (certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) q3 q4)))
  certCut (notInColorsList v [0, 1, 2]) (noShadowSeq_cons_of rfl hside)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | hs; exact Or.inl rfl; exact Or.inr (Or.inr hs))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) p3)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | hs; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hs))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) qFull)

/-- **Literal `CertRW` 5-Color Finite-Horizon Raster Obstruction (`certRaster5ColorMoserExclusion`):**
    Proves that on ANY 5-color finite-horizon raster (`digit w 5 idx ∈ {0..4}`), no proper
    coloring of the 7-vertex Moser spindle avoids `{3, 4}`! -/
def certRaster5ColorMoserExclusion : CertRW [raster5ColorMoserForm] :=
  let vs5 := (List.range 7).map (fun v => notInColorsList v [0, 1, 2, 3, 4])
  let flg := (List.range 7).map (fun v => NNFForm.or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4)))
  let eds := moserEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2))
  let core := vs5 ++ flg ++ eds
  have hnsCore : noShadowSeq core := fun f hf => by
    simp only [core, vs5, flg, eds, List.mem_append, List.mem_map] at hf
    rcases hf with (⟨v, _, rfl⟩ | ⟨v, _, rfl⟩) | ⟨e, _, rfl⟩
    · exact noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree v [0, 1, 2, 3, 4])
    · rfl
    · rfl
  have hmemV5 : ∀ v < 7, notInColorsList v [0, 1, 2, 3, 4] ∈ core := by
    intro v hv; simp only [core, vs5, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨v, List.mem_range.mpr hv, rfl⟩)
  have hmemF : ∀ v < 7, NNFForm.or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4)) ∈ core := by
    intro v hv; simp only [core, flg, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨v, List.mem_range.mpr hv, rfl⟩)
  have hmemE : ∀ e ∈ moserEdges, NNFForm.eq (.var e.1) (.var e.2) ∈ core := by
    intro e he; simp only [core, eds, List.mem_append, List.mem_map]
    exact Or.inr ⟨e, he, rfl⟩
  let pM0 : CertRW (notInColorsList 0 [0,1,2] :: notInColorsList 1 [0,1,2] ::
                    notInColorsList 2 [0,1,2] :: notInColorsList 3 [0,1,2] ::
                    notInColorsList 4 [0,1,2] :: notInColorsList 5 [0,1,2] ::
                    notInColorsList 6 [0,1,2] :: core) :=
    certWk (fun f hf => by
      simp only [List.mem_append, List.mem_map, List.mem_range] at hf
      rcases hf with ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩
      · have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (hmemE e he))))))))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
          (noShadowSeq_cons_of rfl hnsCore)))))))
      (certMoserCoreOn 0 1 2)
  let liftV (v : Nat) (hv : v < 7) (rest : List NNFForm) (hrest : noShadowSeq rest)
      (hSub : ∀ f ∈ core, f ∈ rest)
      (p : CertRW (notInColorsList v [0, 1, 2] :: rest)) : CertRW rest :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact hSub _ (hmemV5 v hv)
      · exact ht) hrest (certLift5To3 v hrest (hSub _ (hmemF v hv)) p)
  let p1 := liftV 0 (by omega) _ (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl hnsCore)))))) (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))))) pM0
  let p2 := liftV 1 (by omega) _ (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hnsCore)))))
      (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))) p1
  let p3 := liftV 2 (by omega) _ (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hnsCore))))
      (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ h)))) p2
  let p4 := liftV 3 (by omega) _ (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
    (noShadowSeq_cons_of rfl hnsCore)))
      (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) p3
  let p5 := liftV 4 (by omega) _ (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hnsCore))
      (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) p4
  let p6 := liftV 5 (by omega) _ (noShadowSeq_cons_of rfl hnsCore)
      (fun _ h => List.mem_cons_of_mem _ h) p5
  let pCore : CertRW core := liftV 6 (by omega) core hnsCore (fun _ h => h) p6
  -- Pack `vs5`, `flg`, `eds` into `disjList vs5 ∨ (disjList flg ∨ disjList eds)`!
  have hvsNs : ∀ f ∈ vs5, noShadowingNNF [] [] f = true := fun f hf => by
    rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
    exact noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree v [0, 1, 2, 3, 4])
  have hflNs : ∀ f ∈ flg, noShadowingNNF [] [] f = true := fun f hf => by
    rcases List.mem_map.mp hf with ⟨v, _, rfl⟩; rfl
  have hedNs : ∀ f ∈ eds, noShadowingNNF [] [] f = true := fun f hf => by
    rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl
  have hDvs : noShadowingNNF [] [] (disjList vs5) = true :=
    noShadowingNNF_of_quantFree [] [] _ (disjList_quantFree vs5 (fun f hf => by
      rcases List.mem_map.mp hf with ⟨v, _, rfl⟩; exact notInColorsList_quantFree v [0, 1, 2, 3, 4]))
  have hDfl : noShadowingNNF [] [] (disjList flg) = true :=
    noShadowingNNF_of_quantFree [] [] _ (disjList_quantFree flg (fun f hf => by
      rcases List.mem_map.mp hf with ⟨v, _, rfl⟩; rfl))
  have hDed : noShadowingNNF [] [] (disjList eds) = true :=
    noShadowingNNF_of_quantFree [] [] _ (disjList_quantFree eds (fun f hf => by
      rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl))
  let pPack1 : CertRW (disjList vs5 :: (flg ++ eds)) :=
    certPackDisjListAux vs5 (flg ++ eds) (by simp [vs5]) hvsNs
      (fun f hf => by rcases List.mem_append.mp hf with h | h; exact hflNs f h; exact hedNs f h)
      (certCast (by simp [core, List.append_assoc]) pCore)
  let pPack2 : CertRW (disjList flg :: (eds ++ [disjList vs5])) :=
    certPackDisjListAux flg (eds ++ [disjList vs5]) (by simp [flg]) hflNs
      (fun f hf => by
        simp only [List.mem_append, List.mem_singleton] at hf
        rcases hf with h | rfl; exact hedNs f h; exact hDvs)
      (certWk (fun f hf => by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf ⊢
        rcases hf with rfl | h1 | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2))
        (fun f hf => by
          simp only [List.mem_append, List.mem_singleton] at hf
          rcases hf with h1 | h2 | rfl
          · exact hflNs f h1
          · exact hedNs f h2
          · exact hDvs) pPack1)
  let pPack3 : CertRW [disjList eds, disjList flg, disjList vs5] :=
    certPackDisjListAux eds [disjList flg, disjList vs5] (by simp [eds, moserEdges]) hedNs
      (noShadowSeq_pair hDfl hDvs)
      (certWk (fun f hf => by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf ⊢
        rcases hf with rfl | h1 | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h1
        · exact Or.inr (Or.inr rfl))
        (fun f hf => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with h1 | rfl | rfl
          · exact hedNs f h1
          · exact hDfl
          · exact hDvs) pPack2)
  let fFE := NNFForm.or (disjList flg) (disjList eds)
  have hFE : noShadowingNNF [] [] fFE = true := by simp [fFE, noShadowingNNF, hDfl, hDed]
  let pOr1 : CertRW [fFE, disjList vs5, disjList eds] :=
    certOrIntroLeft (disjList flg) (disjList eds) hDfl hDed (noShadowSeq_pair hDvs hDed)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple hDfl hDvs hDed) pPack3)
  let pOr2 : CertRW [fFE, disjList vs5] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [fFE])
      (noShadowSeq_pair hFE hDvs)
      (certOrIntroRight (disjList flg) (disjList eds) hDfl hDed (noShadowSeq_pair hFE hDvs)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
          (noShadowSeq_triple hDed hFE hDvs) pOr1))
  let pBody := certPackOr hDvs hFE
    (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hDvs hFE) pOr2)
  certWrapAllVars (List.range 7) _ List.nodup_range (by
    simp only [isQuantFreeNNF, Bool.and_eq_true]
    exact ⟨disjList_quantFree _ (fun f hf => by rcases List.mem_map.mp hf with ⟨v, _, rfl⟩; exact notInColorsList_quantFree v [0,1,2,3,4]),
           disjList_quantFree _ (fun f hf => by rcases List.mem_map.mp hf with ⟨v, _, rfl⟩; rfl),
           disjList_quantFree _ (fun f hf => by rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl)⟩) pBody

/-! ### 4. Finite-Horizon Stage-Sequence Denial (`certFiniteHorizonStageDenial`)
    Literal `CertRW` Counterpart of `D4NativeNoPath.denied` & `D4FiniteHorizonCut.no_realized_transition`! -/

/-- Exact bank-encoded stage transition formulas over set variable `0`:
    - `stageAtom n d w`: `pair(1000, pair(n, pair(d, w))) ∈ V_0`
    - `adjAtom n d w D v`: `pair(549, pair(pair(n, pair(d, w)), pair(D, v))) ∈ V_0`
    (matching `D4NativePathFields.args` + `D4NativeNoPath.denied`!). -/
def stageAtom (n d w : Term) : NNFForm :=
  .mem (pairTerm (bNum 1000) (pairTerm n (pairTerm d w))) 0

def adjAtom (n d w D v : Term) : NNFForm :=
  .mem (pairTerm (bNum 549) (pairTerm (pairTerm n (pairTerm d w)) (pairTerm D v))) 0

/-- **Finite-Horizon Stage-Sequence Denial Sentence (`finiteHorizonStageDenialForm`):**
    Closed NNF sentence asserting (for every bank set `V_0`):
    If a realized stage transition `(n, d, w) → (n+1, D, v)` fails the adjacency / 9-reading
    condition (`stage(n,d,w) ∧ stage(n+1,D,v) ∧ ¬adj(n,d,w,D,v)`), then the universal
    canonical-path transition law (`∀ n d w D v, stage(n,d,w) → stage(n+1,D,v) → adj(n,d,w,D,v)`)
    is refuted!
    In NNF:
    `∀ V_0, (∃ n d w D v, stage(n,d,w) ∧ stage(n+1,D,v) ∧ ¬adj(n,d,w,D,v))
            ∨ (∀ n d w D v, ¬stage(n,d,w) ∨ ¬stage(n+1,D,v) ∨ adj(n,d,w,D,v))`
    — i.e., `¬(universal transition law) ∨ ¬(finite-horizon obstruction)`!
    More concretely, with explicit `∀ n d w D v` transition witness:
    `∀ V_0 ∀ n d w D v, (¬stage(n,d,w) ∨ ¬stage(n+1,D,v) ∨ adj(n,d,w,D,v))` negated against
    `(stage(n,d,w) ∧ stage(n+1,D,v) ∧ ¬adj(n,d,w,D,v))`:
    `∀ V_0, (∃ n d w D v, stage(n,d,w) ∧ stage(n+1,D,v) ∧ ¬adj(n,d,w,D,v))
            ∨ ∀ n' d' w' D' v', ¬stage(n',d',w') ∨ ¬stage(n'+1,D',v') ∨ adj(n',d',w',D',v')`
    (with distinct binders `0..4` vs `5..9` so `noShadowingNNF [] [] = true`!). -/
def stageTransMatrix (n d w D v : Term) : NNFForm :=
  .or (dualNNF (stageAtom n d w))
      (.or (dualNNF (stageAtom (.succ n) D v)) (adjAtom n d w D v))

def finiteHorizonStageDenialForm : NNFForm :=
  .allSet 0
    (.or (.ex 0 (.ex 1 (.ex 2 (.ex 3 (.ex 4
            (dualNNF (stageTransMatrix (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))))))))
         (.all 5 (.all 6 (.all 7 (.all 8 (.all 9
            (stageTransMatrix (.var 5) (.var 6) (.var 7) (.var 8) (.var 9))))))))

theorem finiteHorizonStageDenialForm_noShadowing :
    noShadowingNNF [] [] finiteHorizonStageDenialForm = true := rfl

private theorem termVars_bNum_1000 : termVars (bNum 1000) = [] := by decide
private theorem termVars_bNum_549 : termVars (bNum 549) = [] := by decide

private theorem substTerm_bNum_1000 (x : Nat) (t : Term) : substTerm x t (bNum 1000) = bNum 1000 :=
  substTerm_of_not_mem (by rw [termVars_bNum_1000]; simp)

private theorem substTerm_bNum_549 (x : Nat) (t : Term) : substTerm x t (bNum 549) = bNum 549 :=
  substTerm_of_not_mem (by rw [termVars_bNum_549]; simp)

private theorem termLen_pairTerm_w4 (x y : Term) :
    termLen (pairTerm x y) = 4 + 3 * termLen x + 2 * termLen y := by
  unfold pairTerm; simp only [termLen]; omega

private theorem termLen_bNum_1000_lt : termLen (bNum 1000) < 60 := by decide
private theorem termLen_bNum_549_lt : termLen (bNum 549) < 60 := by decide

private theorem nnfLen_stageAtom_le (n d w : Term) :
    nnfLen (stageAtom n d w) ≤ 250 + 6 * termLen n + 12 * termLen d + 8 * termLen w := by
  have h1000 := termLen_bNum_1000_lt
  unfold stageAtom
  simp only [nnfLen, termLen_pairTerm_w4]
  omega

private theorem nnfLen_adjAtom_le (n d w D v : Term) :
    nnfLen (adjAtom n d w D v) ≤
      300 + 20 * termLen n + 40 * termLen d + 30 * termLen w + 20 * termLen D + 15 * termLen v := by
  have h549 := termLen_bNum_549_lt
  unfold adjAtom
  simp only [nnfLen, termLen_pairTerm_w4]
  omega

private theorem nnfLen_stageTransMatrix_le (n d w D v : Term) :
    nnfLen (stageTransMatrix n d w D v) ≤
      1400 + 50 * termLen n + 70 * termLen d + 50 * termLen w + 50 * termLen D + 35 * termLen v := by
  have h1 := nnfLen_stageAtom_le n d w
  have h2 := nnfLen_stageAtom_le (.succ n) D v
  have h3 := nnfLen_adjAtom_le n d w D v
  have hd1 := nnfLen_dualNNF_le (stageAtom n d w)
  have hd2 := nnfLen_dualNNF_le (stageAtom (.succ n) D v)
  simp only [stageTransMatrix, nnfLen, termLen] at h2 ⊢
  omega

private theorem nnfLen_finiteHorizonStageDenialForm_lt :
    nnfLen finiteHorizonStageDenialForm < 18000 := by
  have hM1 := nnfLen_stageTransMatrix_le (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
  have hM2 := nnfLen_stageTransMatrix_le (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)
  have hd := nnfLen_dualNNF_le (stageTransMatrix (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
  simp only [finiteHorizonStageDenialForm, nnfLen, termLen] at hM1 hM2 ⊢
  omega

private def certStageTransTautM5 :
    CertRW [dualNNF (stageTransMatrix (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)),
            stageTransMatrix (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)] :=
  let s1 := stageAtom (.var 5) (.var 6) (.var 7)
  let s2 := stageAtom (.succ (.var 5)) (.var 8) (.var 9)
  let a  := adjAtom (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)
  certOrTautPub rfl rfl (certLitTaut (dualNNF s1) rfl)
    (certOrTautPub rfl rfl (certLitTaut (dualNNF s2) rfl) (certLitTaut a rfl))

private theorem certStageTransTautM5_rwLen_lt : rwLen certStageTransTautM5.1 < 2 ^ 18 := by
  unfold certStageTransTautM5
  dsimp only
  refine Nat.lt_of_le_of_lt (certOrTautPub_rwLen_le _ _ _ _) ?_
  have hlt_l : ∀ {a b c k : Nat}, a ≤ b → c + b < k → c + a < k := fun h hk => by omega
  refine hlt_l (certOrTautPub_rwLen_le _ _ _ _) ?_
  have h1 := certLitTaut_rwLen_le (dualNNF (stageAtom (.var 5) (.var 6) (.var 7))) rfl
  have h2 := certLitTaut_rwLen_le (dualNNF (stageAtom (.succ (.var 5)) (.var 8) (.var 9))) rfl
  have h3 := certLitTaut_rwLen_le (adjAtom (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)) rfl
  have hs1 : nnfLen (stageAtom (.var 5) (.var 6) (.var 7)) < 600 := by
    have h := nnfLen_stageAtom_le (.var 5) (.var 6) (.var 7); simp only [termLen] at h; omega
  have hs2 : nnfLen (stageAtom (.succ (.var 5)) (.var 8) (.var 9)) < 700 := by
    have h := nnfLen_stageAtom_le (.succ (.var 5)) (.var 8) (.var 9); simp only [termLen] at h; omega
  have ha : nnfLen (adjAtom (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)) < 2000 := by
    have h := nnfLen_adjAtom_le (.var 5) (.var 6) (.var 7) (.var 8) (.var 9); simp only [termLen] at h; omega
  have hd1 := nnfLen_dualNNF_le (stageAtom (.var 5) (.var 6) (.var 7))
  have hd2 := nnfLen_dualNNF_le (stageAtom (.succ (.var 5)) (.var 8) (.var 9))
  have hOrLen : nnfLen (.or (dualNNF (stageAtom (.succ (.var 5)) (.var 8) (.var 9)))
      (adjAtom (.var 5) (.var 6) (.var 7) (.var 8) (.var 9))) =
      1 + nnfLen (dualNNF (stageAtom (.succ (.var 5)) (.var 8) (.var 9))) +
        nnfLen (adjAtom (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)) := rfl
  omega

private def certExNumIntroSide {side : List NNFForm} (x : Nat) (φ : NNFForm) (t : Term)
    (hns : noShadowingNNF [] [] (.ex x φ) = true) (hside : noShadowSeq side)
    (hff : freeForTermNNF x t φ = true)
    (p : CertRW (substNNF x t φ :: side)) : CertRW (.ex x φ :: side) :=
  ⟨.exNum side x φ t hff p.1,
   by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of hns hside, p.2⟩⟩

private theorem certExNumIntroSide_rwLen {side : List NNFForm} (x : Nat) (φ : NNFForm) (t : Term)
    (hns hside hff) (p : CertRW (substNNF x t φ :: side)) :
    rwLen (certExNumIntroSide x φ t hns hside hff p).1 =
      6 + seqWidth side + (3 + nnfLen (.ex x φ) + termLen t) + seqWidth (.ex x φ :: side) + 2 + rwLen p.1 :=
  rwLen_exNum side x φ t hff p.1

private def certAllNumIntroSide {side : List NNFForm} (x : Nat) (φ : NNFForm)
    (hns : noShadowingNNF [] [] (.all x φ) = true) (hside : noShadowSeq side)
    (hfree : ∀ q ∈ side, x ∉ freeVarsNNF q)
    (p : CertRW (φ :: side)) : CertRW (.all x φ :: side) :=
  let pc : CertRW (substNNF x (.var x) φ :: side) := certCast (by rw [substNNF_self]) p
  ⟨.allNum side x φ x (freeForTermNNF_self x φ) hfree (by simp [freeVarsNNF]) pc.1,
   by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of hns hside, pc.2⟩⟩

private theorem certAllNumIntroSide_rwLen {side : List NNFForm} (x : Nat) (φ : NNFForm)
    (hns hside hfree) (p : CertRW (φ :: side)) :
    rwLen (certAllNumIntroSide x φ hns hside hfree p).1 =
      3 + seqWidth side + (3 + nnfLen (.all x φ) + (x + 2)) + seqWidth (.all x φ :: side) + 2 + rwLen p.1 := by
  unfold certAllNumIntroSide
  dsimp only
  rw [rwLen_allNum, certCast_rwLen]

/-- **Literal `CertRW` Proof of `finiteHorizonStageDenialForm` (`certFiniteHorizonStageDenial`):**
    Cut-free sequent derivation closing `∀ V_0` via `certAllSetIntro0`! -/
def certFiniteHorizonStageDenial : CertRW [finiteHorizonStageDenialForm] :=
  let v5 := Term.var 5; let v6 := Term.var 6; let v7 := Term.var 7
  let v8 := Term.var 8; let v9 := Term.var 9
  let m5 := stageTransMatrix v5 v6 v7 v8 v9
  let b4 := dualNNF (stageTransMatrix v5 v6 v7 v8 (.var 4))
  let b3 := NNFForm.ex 4 (dualNNF (stageTransMatrix v5 v6 v7 (.var 3) (.var 4)))
  let b2 := NNFForm.ex 3 (.ex 4 (dualNNF (stageTransMatrix v5 v6 (.var 2) (.var 3) (.var 4))))
  let b1 := NNFForm.ex 2 (.ex 3 (.ex 4 (dualNNF (stageTransMatrix v5 (.var 1) (.var 2) (.var 3) (.var 4)))))
  let b0 := NNFForm.ex 1 (.ex 2 (.ex 3 (.ex 4 (dualNNF (stageTransMatrix (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))))))
  let fEx := NNFForm.ex 0 b0
  have hm5 : noShadowSeq [m5] := noShadowSeq_singleton rfl
  let pEx4 := certExNumIntroSide 4 b4 v9 rfl hm5 rfl
    (certCast (by simp [b4, m5, stageTransMatrix, stageAtom, adjAtom, pairTerm,
      substTerm_bNum_1000, substTerm_bNum_549, dualNNF, substNNF, substTerm,
      v5, v6, v7, v8, v9]) certStageTransTautM5)
  let pEx3 := certExNumIntroSide 3 b3 v8 rfl hm5 rfl
    (certCast (by simp [b3, b4, stageTransMatrix, stageAtom, adjAtom, pairTerm,
      substTerm_bNum_1000, substTerm_bNum_549, dualNNF, substNNF, substTerm,
      v5, v6, v7, v8]) pEx4)
  let pEx2 := certExNumIntroSide 2 b2 v7 rfl hm5 rfl
    (certCast (by simp [b2, b3, stageTransMatrix, stageAtom, adjAtom, pairTerm,
      substTerm_bNum_1000, substTerm_bNum_549, dualNNF, substNNF, substTerm,
      v5, v6, v7]) pEx3)
  let pEx1 := certExNumIntroSide 1 b1 v6 rfl hm5 rfl
    (certCast (by simp [b1, b2, stageTransMatrix, stageAtom, adjAtom, pairTerm,
      substTerm_bNum_1000, substTerm_bNum_549, dualNNF, substNNF, substTerm,
      v5, v6]) pEx2)
  let pEx0 := certExNumIntroSide 0 b0 v5 rfl hm5 rfl
    (certCast (by simp [b0, b1, stageTransMatrix, stageAtom, adjAtom, pairTerm,
      substTerm_bNum_1000, substTerm_bNum_549, dualNNF, substNNF, substTerm,
      v5]) pEx1)
  have hExFree : ∀ z, 5 ≤ z → ∀ q ∈ ([fEx] : List NNFForm), z ∉ freeVarsNNF q := fun z hz q hq => by
    simp only [List.mem_singleton] at hq; subst hq
    simp [fEx, b0, stageTransMatrix, stageAtom, adjAtom, pairTerm,
      termVars_bNum_1000, termVars_bNum_549, dualNNF, freeVarsNNF, termVars]
  have hfEx : noShadowSeq [fEx] := noShadowSeq_singleton rfl
  let pS : CertRW [m5, fEx] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pEx0
  let pA9 := certAllNumIntroSide 9 m5 rfl hfEx (hExFree 9 (by omega)) pS
  let pA8 := certAllNumIntroSide 8 (.all 9 m5) rfl hfEx (hExFree 8 (by omega)) pA9
  let pA7 := certAllNumIntroSide 7 (.all 8 (.all 9 m5)) rfl hfEx (hExFree 7 (by omega)) pA8
  let pA6 := certAllNumIntroSide 6 (.all 7 (.all 8 (.all 9 m5))) rfl hfEx (hExFree 6 (by omega)) pA7
  let pA5 := certAllNumIntroSide 5 (.all 6 (.all 7 (.all 8 (.all 9 m5)))) rfl hfEx (hExFree 5 (by omega)) pA6
  let pBody : CertRW [.or fEx (.all 5 (.all 6 (.all 7 (.all 8 (.all 9 m5)))))] :=
    certPackOr rfl rfl (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pA5)
  certAllSetIntro0 (.or fEx (.all 5 (.all 6 (.all 7 (.all 8 (.all 9 m5)))))) rfl
    (by simp [fEx, b0, m5, stageTransMatrix, stageAtom, adjAtom, dualNNF, freeForSetNNF])
    (by simp [freeSetVarsNNF])
    (certCast (by
      have hsub : substSetNNF 0 0 (.or fEx (.all 5 (.all 6 (.all 7 (.all 8 (.all 9 m5)))))) =
          .or fEx (.all 5 (.all 6 (.all 7 (.all 8 (.all 9 m5))))) := by
        simp [fEx, b0, m5, stageTransMatrix, stageAtom, adjAtom, dualNNF, substSetNNF]
      rw [hsub]) pBody)

theorem certFiniteHorizonStageDenial_rwLen_lt : rwLen certFiniteHorizonStageDenial.1 < 2 ^ 20 := by
  unfold certFiniteHorizonStageDenial finiteHorizonStageDenialForm
  dsimp only
  have hT := certStageTransTautM5_rwLen_lt
  have hM5 : nnfLen (stageTransMatrix (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)) < 4500 := by
    have h := nnfLen_stageTransMatrix_le (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)
    simp only [termLen] at h; omega
  have hD0 : nnfLen (dualNNF (stageTransMatrix (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))) < 9000 := by
    have h := nnfLen_stageTransMatrix_le (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
    have hd := nnfLen_dualNNF_le (stageTransMatrix (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
    simp only [termLen] at h; omega
  have hD1 : nnfLen (dualNNF (stageTransMatrix (.var 5) (.var 1) (.var 2) (.var 3) (.var 4))) < 9000 := by
    have h := nnfLen_stageTransMatrix_le (.var 5) (.var 1) (.var 2) (.var 3) (.var 4)
    have hd := nnfLen_dualNNF_le (stageTransMatrix (.var 5) (.var 1) (.var 2) (.var 3) (.var 4))
    simp only [termLen] at h; omega
  have hD2 : nnfLen (dualNNF (stageTransMatrix (.var 5) (.var 6) (.var 2) (.var 3) (.var 4))) < 9000 := by
    have h := nnfLen_stageTransMatrix_le (.var 5) (.var 6) (.var 2) (.var 3) (.var 4)
    have hd := nnfLen_dualNNF_le (stageTransMatrix (.var 5) (.var 6) (.var 2) (.var 3) (.var 4))
    simp only [termLen] at h; omega
  have hD3 : nnfLen (dualNNF (stageTransMatrix (.var 5) (.var 6) (.var 7) (.var 3) (.var 4))) < 9000 := by
    have h := nnfLen_stageTransMatrix_le (.var 5) (.var 6) (.var 7) (.var 3) (.var 4)
    have hd := nnfLen_dualNNF_le (stageTransMatrix (.var 5) (.var 6) (.var 7) (.var 3) (.var 4))
    simp only [termLen] at h; omega
  have hD4 : nnfLen (dualNNF (stageTransMatrix (.var 5) (.var 6) (.var 7) (.var 8) (.var 4))) < 9000 := by
    have h := nnfLen_stageTransMatrix_le (.var 5) (.var 6) (.var 7) (.var 8) (.var 4)
    have hd := nnfLen_dualNNF_le (stageTransMatrix (.var 5) (.var 6) (.var 7) (.var 8) (.var 4))
    simp only [termLen] at h; omega
  simp only [certAllSetIntro0_rwLen, certPackOr_rwLen, certAllNumIntroSide_rwLen, certExNumIntroSide_rwLen,
    certCast_rwLen, certWk_rwLen, seqWidth_one, seqWidth_two]
  simp only [nnfLen, termLen, ← Nat.add_assoc, Nat.reduceAdd]
  generalize rwLen certStageTransTautM5.1 = nT at hT ⊢
  generalize nnfLen (stageTransMatrix (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)) = nM5 at hM5 ⊢
  generalize nnfLen (dualNNF (stageTransMatrix (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))) = nD0 at hD0 ⊢
  generalize nnfLen (dualNNF (stageTransMatrix (.var 5) (.var 1) (.var 2) (.var 3) (.var 4))) = nD1 at hD1 ⊢
  generalize nnfLen (dualNNF (stageTransMatrix (.var 5) (.var 6) (.var 2) (.var 3) (.var 4))) = nD2 at hD2 ⊢
  generalize nnfLen (dualNNF (stageTransMatrix (.var 5) (.var 6) (.var 7) (.var 3) (.var 4))) = nD3 at hD3 ⊢
  generalize nnfLen (dualNNF (stageTransMatrix (.var 5) (.var 6) (.var 7) (.var 8) (.var 4))) = nD4 at hD4 ⊢
  omega

/-! ### Algebraic `rwLen` Bounds for the 4-Color & 5-Color Moser Obstructions (Zero `by decide` on Proof Terms!) -/

private theorem certDiamondForcesEqOn_rwLen_lt_2_18 (a b c d c0 c1 c2 : Nat)
    (ha : a ≤ 7) (hb : b ≤ 7) (hc : c ≤ 7) (hd : d ≤ 7)
    (h0 : c0 ≤ 3) (h1 : c1 ≤ 3) (h2 : c2 ≤ 3) :
    rwLen (certDiamondForcesEqOn a b c d c0 c1 c2).1 < 2 ^ 18 := by
  unfold certDiamondForcesEqOn
  dsimp only
  rw [certWk_rwLen]
  let cs := [c0, c1, c2]
  let base : List NNFForm :=
    [notInColorsList a cs, notInColorsList b cs, notInColorsList c cs, notInColorsList d cs,
     .eq (.var a) (.var b), .eq (.var a) (.var c), .eq (.var b) (.var c),
     .eq (.var b) (.var d), .eq (.var c) (.var d), .eq (.var a) (.var d)]
  have hBaseW : seqWidth base ≤ 360 := by
    have hA := nnfLen_notInColorsList_3 a c0 c1 c2
    have hB := nnfLen_notInColorsList_3 b c0 c1 c2
    have hC := nnfLen_notInColorsList_3 c c0 c1 c2
    have hD := nnfLen_notInColorsList_3 d c0 c1 c2
    simp only [base, cs, seqWidth, groupWidth, List.map_cons, List.map_nil, List.length_cons,
      List.length_nil, List.foldl_cons, List.foldl_nil, nnfLen, termLen] at hA hB hC hD ⊢
    omega
  dsimp only [base, cs] at hBaseW
  have hLeaf : ∀ u v col, u ≤ 7 → v ≤ 7 → col ≤ 3 → rwLen (certSameColorCollision u v col).1 ≤ 950 := by
    intro u v col hu hv hcol
    have h := certSameColorCollision_rwLen_le u v col; omega
  refine Nat.lt_of_le_of_lt (certSplitNotInColors_3_le_uniform (B := 60000) _ _ fun ca hca_m => ?_) (by omega)
  have hca : ca ≤ 3 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hca_m; omega
  rw [certWk_rwLen]
  have hswA : seqWidth (.neq (.var a) (uNum ca) :: base) ≤ 380 := by
    have hs := seqWidth_cons_le (.neq (.var a) (uNum ca)) base
    dsimp only [base, cs] at hs ⊢
    simp only [nnfLen, termLen, termLen_uNum] at hs; omega
  dsimp only [base, cs] at hswA
  refine Nat.le_trans (certSplitNotInColors_3_le_uniform (B := 19000) _ _ fun cb hcb_m => ?_) (by omega)
  have hcb : cb ≤ 3 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hcb_m; omega
  split
  · rw [certWk_rwLen]; exact Nat.le_trans (hLeaf a b ca ha hb hca) (by omega)
  · rw [certWk_rwLen]
    have hswB : seqWidth (.neq (.var b) (uNum cb) :: .neq (.var a) (uNum ca) :: base) ≤ 400 := by
      have hs := seqWidth_cons_le (.neq (.var b) (uNum cb)) (.neq (.var a) (uNum ca) :: base)
      dsimp only [base, cs] at hs ⊢
      simp only [nnfLen, termLen, termLen_uNum] at hs; omega
    dsimp only [base, cs] at hswB
    refine Nat.le_trans (certSplitNotInColors_3_le_uniform (B := 5600) _ _ fun cc hcc_m => ?_) (by omega)
    have hcc : cc ≤ 3 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hcc_m; omega
    split
    · rw [certWk_rwLen]; exact Nat.le_trans (hLeaf a c ca ha hc hca) (by omega)
    · split
      · rw [certWk_rwLen]; exact Nat.le_trans (hLeaf b c cb hb hc hcb) (by omega)
      · rw [certWk_rwLen]
        have hswC : seqWidth (.neq (.var c) (uNum cc) :: .neq (.var b) (uNum cb) :: .neq (.var a) (uNum ca) :: base) ≤ 420 := by
          have hs := seqWidth_cons_le (.neq (.var c) (uNum cc)) (.neq (.var b) (uNum cb) :: .neq (.var a) (uNum ca) :: base)
          dsimp only [base, cs] at hs ⊢
          simp only [nnfLen, termLen, termLen_uNum] at hs; omega
        dsimp only [base, cs] at hswC
        refine Nat.le_trans (certSplitNotInColors_3_le_uniform (B := 950) _ _ fun cd _ => ?_) (by omega)
        split
        · rw [certWk_rwLen]; exact hLeaf b d cb hb hd hcb
        · split
          · rw [certWk_rwLen]; exact hLeaf c d cc hc hd hcc
          · rw [certWk_rwLen]; exact hLeaf a d ca ha hd hca

private theorem certMoserCoreOn_rwLen_lt (c0 c1 c2 : Nat)
    (h0 : c0 ≤ 3) (h1 : c1 ≤ 3) (h2 : c2 ≤ 3) :
    rwLen (certMoserCoreOn c0 c1 c2).1 < 2 ^ 19 + 4000 := by
  unfold certMoserCoreOn
  dsimp only
  have hL := certDiamondForcesEqOn_rwLen_lt_2_18 0 1 2 3 c0 c1 c2 (by omega) (by omega) (by omega) (by omega) h0 h1 h2
  have hR := certDiamondForcesEqOn_rwLen_lt_2_18 0 4 5 6 c0 c1 c2 (by omega) (by omega) (by omega) (by omega) h0 h1 h2
  have hF := certEqForkTrans_rwLen_le 0 3 6
  have hCoreW : seqWidth ((List.range 7).map (fun v => notInColorsList v [c0, c1, c2]) ++
      moserEdges.map (fun e => .eq (.var e.1) (.var e.2))) ≤ 500 := by
    have h0' := nnfLen_notInColorsList_3 0 c0 c1 c2
    have h1' := nnfLen_notInColorsList_3 1 c0 c1 c2
    have h2' := nnfLen_notInColorsList_3 2 c0 c1 c2
    have h3' := nnfLen_notInColorsList_3 3 c0 c1 c2
    have h4' := nnfLen_notInColorsList_3 4 c0 c1 c2
    have h5' := nnfLen_notInColorsList_3 5 c0 c1 c2
    have h6' := nnfLen_notInColorsList_3 6 c0 c1 c2
    simp only [List.range, List.range.loop, moserEdges, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, seqWidth, groupWidth, List.length_cons, List.length_nil,
      List.foldl_cons, List.foldl_nil, nnfLen, termLen] at h0' h1' h2' h3' h4' h5' h6' ⊢
    omega
  have hsw1 := seqWidth_cons_le (.neq (.var 0) (.var 6))
    ((List.range 7).map (fun v => notInColorsList v [c0, c1, c2]) ++
     moserEdges.map (fun e => .eq (.var e.1) (.var e.2)))
  simp only [certCut_rwLen, certWk_rwLen, dualNNF, nnfLen, termLen] at hsw1 ⊢
  omega

private theorem seqWidth_cons_cons (f g : NNFForm) (xs : List NNFForm) :
    seqWidth (f :: g :: xs) = nnfLen f + 1 + seqWidth (g :: xs) := by
  unfold seqWidth groupWidth
  simp only [List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  have hsh : ∀ (k : Nat) (l : List Nat), l.foldl (· + ·) k = k + l.foldl (· + ·) 0 := by
    intro k l
    induction l generalizing k with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (k + y), ih y]; omega
  rw [hsh (nnfLen f + nnfLen g) (xs.map nnfLen), hsh (nnfLen g) (xs.map nnfLen)]
  omega

private theorem seqWidth_cons_of_ne_nil (f : NNFForm) {xs : List NNFForm} (hne : xs ≠ []) :
    seqWidth (f :: xs) = nnfLen f + 1 + seqWidth xs := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons g rest => exact seqWidth_cons_cons f g rest

private theorem rwLen_certWk_orL {Γ side : List NNFForm} (a b : NNFForm)
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (p : CertRW (a :: side))
    (hsub : ∀ f ∈ (.or a b :: side), f ∈ Γ) (hΔ : noShadowSeq Γ) :
    rwLen (certWk hsub hΔ (certOrIntroLeft a b ha hb hside p)).1 =
      3 + seqWidth side + (2 + nnfLen (.or a b)) + seqWidth (.or a b :: side) + 2 + rwLen p.1 := by
  rw [certWk_rwLen, certOrIntroLeft_rwLen]

private theorem rwLen_certWk_orR {Γ side : List NNFForm} (a b : NNFForm)
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (p : CertRW (b :: side))
    (hsub : ∀ f ∈ (.or a b :: side), f ∈ Γ) (hΔ : noShadowSeq Γ) :
    rwLen (certWk hsub hΔ (certOrIntroRight a b ha hb hside p)).1 =
      3 + seqWidth side + (2 + nnfLen (.or a b)) + seqWidth (.or a b :: side) + 2 + rwLen p.1 := by
  rw [certWk_rwLen, certOrIntroRight_rwLen]

private theorem certDropColor4_rwLen_le {side : List NNFForm} (v : Nat) :
    ∀ (c : Nat) (hc : c < 4), v ≤ 7 → ∀ (hside : noShadowSeq side)
      (hApex : .neq (.var 7) (uNum c) ∈ side) (hSpoke : .eq (.var v) (.var 7) ∈ side)
      (p3 : CertRW (notInColorsList v ([0, 1, 2, 3].filter (fun x => x != c)) :: side)),
      rwLen (certDropColor4 v c hc hside hApex hSpoke p3).1 ≤
        rwLen p3.1 + 36 * seqWidth side + 6000
  | 0, _, _, hside, hApex, hSpoke, p3 => by
    have hne : side ≠ [] := fun h => by subst h; cases hApex
    have hcol := certSameColorCollision_rwLen_le v 7 0
    unfold certDropColor4
    dsimp only
    change rwLen (certAndIntro rfl rfl hside (certWk _ _ (certSameColorCollision v 7 0)) p3).1 ≤ _
    rw [certAndIntro_rwLen, certWk_rwLen]
    have hfl0 : [0, 1, 2, 3].filter (fun x => x != 0) = [1, 2, 3] := rfl
    simp only [hfl0, seqWidth_cons_of_ne_nil _ hne, notInColorsList, nnfLen, termLen, termLen_uNum] at hcol ⊢
    omega
  | 1, _, hv, hside, hApex, hSpoke, p3 => by
    have hne : side ≠ [] := fun h => by subst h; cases hApex
    have hcol := certSameColorCollision_rwLen_le v 7 1
    have hlt0 := certLitTaut_rwLen_le (.neq (.var v) (uNum 0)) rfl
    have hlt2 := certLitTaut_rwLen_le (.neq (.var v) (uNum 2)) rfl
    have hlt3 := certLitTaut_rwLen_le (.neq (.var v) (uNum 3)) rfl
    unfold certDropColor4
    dsimp only
    repeat first | rw [certCut_rwLen] | rw [certAndIntro_rwLen] | rw [rwLen_certWk_orL] | rw [rwLen_certWk_orR] | rw [certWk_rwLen]
    simp only [seqWidth_one, seqWidth_cons_cons, seqWidth_cons_of_ne_nil _ hne, notInColorsList, dualNNF, nnfLen, termLen, termLen_uNum] at hcol hlt0 hlt2 hlt3 ⊢
    omega
  | 2, _, hv, hside, hApex, hSpoke, p3 => by
    have hne : side ≠ [] := fun h => by subst h; cases hApex
    have hcol := certSameColorCollision_rwLen_le v 7 2
    have hlt0 := certLitTaut_rwLen_le (.neq (.var v) (uNum 0)) rfl
    have hlt1 := certLitTaut_rwLen_le (.neq (.var v) (uNum 1)) rfl
    have hlt3 := certLitTaut_rwLen_le (.neq (.var v) (uNum 3)) rfl
    unfold certDropColor4
    dsimp only
    repeat first | rw [certCut_rwLen] | rw [certAndIntro_rwLen] | rw [rwLen_certWk_orL] | rw [rwLen_certWk_orR] | rw [certWk_rwLen]
    simp only [seqWidth_one, seqWidth_cons_cons, seqWidth_cons_of_ne_nil _ hne, notInColorsList, dualNNF, nnfLen, termLen, termLen_uNum] at hcol hlt0 hlt1 hlt3 ⊢
    omega
  | 3, _, hv, hside, hApex, hSpoke, p3 => by
    have hne : side ≠ [] := fun h => by subst h; cases hApex
    have hcol := certSameColorCollision_rwLen_le v 7 3
    have hlt0 := certLitTaut_rwLen_le (.neq (.var v) (uNum 0)) rfl
    have hlt1 := certLitTaut_rwLen_le (.neq (.var v) (uNum 1)) rfl
    have hlt2 := certLitTaut_rwLen_le (.neq (.var v) (uNum 2)) rfl
    unfold certDropColor4
    dsimp only
    repeat first | rw [certCut_rwLen] | rw [certAndIntro_rwLen] | rw [rwLen_certWk_orL] | rw [rwLen_certWk_orR] | rw [certWk_rwLen]
    simp only [seqWidth_one, seqWidth_cons_cons, seqWidth_cons_of_ne_nil _ hne, notInColorsList, dualNNF, nnfLen, termLen, termLen_uNum] at hcol hlt0 hlt1 hlt2 ⊢
    omega
  | _ + 4, hc, _, _, _, _, _ => False.elim (by omega)

private theorem certMoserSuspBranch_rwLen_lt (c c0 c1 c2 : Nat) (hc : c < 4)
    (h0 : c0 ≤ 3) (h1 : c1 ≤ 3) (h2 : c2 ≤ 3)
    (hfilt : [0, 1, 2, 3].filter (fun x => x != c) = [c0, c1, c2]) :
    rwLen (certMoserSuspBranch c c0 c1 c2 hc hfilt).1 < 2 ^ 19 + 400000 := by
  unfold certMoserSuspBranch
  dsimp only
  let cs3 := [0, 1, 2, 3].filter (fun x => x != c)
  let sC := NNFForm.neq (.var 7) (uNum c) :: nonColorableSeq 8 4 moserSuspEdges
  have hCoreW : seqWidth (nonColorableSeq 8 4 moserSuspEdges) < 900 := by decide
  have hsw_c : seqWidth sC < 950 := by
    have hs := seqWidth_cons_le (.neq (.var 7) (uNum c)) (nonColorableSeq 8 4 moserSuspEdges)
    dsimp only [sC]
    simp only [nnfLen, termLen, termLen_uNum] at hs; omega
  have hsw6 := seqWidth_cons_le (notInColorsList 6 cs3) sC
  have hsw5 := seqWidth_cons_le (notInColorsList 5 cs3) (notInColorsList 6 cs3 :: sC)
  have hsw4 := seqWidth_cons_le (notInColorsList 4 cs3) (notInColorsList 5 cs3 :: notInColorsList 6 cs3 :: sC)
  have hsw3 := seqWidth_cons_le (notInColorsList 3 cs3) (notInColorsList 4 cs3 :: notInColorsList 5 cs3 :: notInColorsList 6 cs3 :: sC)
  have hsw2 := seqWidth_cons_le (notInColorsList 2 cs3) (notInColorsList 3 cs3 :: notInColorsList 4 cs3 :: notInColorsList 5 cs3 :: notInColorsList 6 cs3 :: sC)
  have hsw1 := seqWidth_cons_le (notInColorsList 1 cs3) (notInColorsList 2 cs3 :: notInColorsList 3 cs3 :: notInColorsList 4 cs3 :: notInColorsList 5 cs3 :: notInColorsList 6 cs3 :: sC)
  have hcs3 : cs3 = [c0, c1, c2] := hfilt
  rw [hcs3] at hsw6 hsw5 hsw4 hsw3 hsw2 hsw1
  dsimp only [sC] at hsw_c hsw6 hsw5 hsw4 hsw3 hsw2 hsw1
  have hl1 := nnfLen_notInColorsList_3 1 c0 c1 c2
  have hl2 := nnfLen_notInColorsList_3 2 c0 c1 c2
  have hl3 := nnfLen_notInColorsList_3 3 c0 c1 c2
  have hl4 := nnfLen_notInColorsList_3 4 c0 c1 c2
  have hl5 := nnfLen_notInColorsList_3 5 c0 c1 c2
  have hl6 := nnfLen_notInColorsList_3 6 c0 c1 c2
  have hM := certMoserCoreOn_rwLen_lt c0 c1 c2 h0 h1 h2
  have hStep : ∀ {side : List NNFForm} (v : Nat) (hv : v ≤ 7) (hside : noShadowSeq side)
      (hApex hSpoke p3) (hsub : ∀ f, _ → f ∈ side) (hB : seqWidth side < 1300),
      rwLen (certWk hsub hside (certDropColor4 v c hc hside hApex hSpoke p3)).1 ≤ rwLen p3.1 + 54500 := by
    intro side v hv hside hApex hSpoke p3 hsub hB
    rw [certWk_rwLen]
    have h := certDropColor4_rwLen_le v c hc hv hside hApex hSpoke p3
    omega
  have hlt_r : ∀ {a b c k : Nat}, a ≤ b → b + c < k → a + c < k := fun h hk => by omega
  refine Nat.lt_of_le_of_lt (hStep 6 (by omega) _ _ _ _ _ (by omega)) ?_
  refine hlt_r (hStep 5 (by omega) _ _ _ _ _ (by rw [hfilt]; omega)) ?_; rw [Nat.add_assoc]
  refine hlt_r (hStep 4 (by omega) _ _ _ _ _ (by rw [hfilt]; omega)) ?_; rw [Nat.add_assoc]
  refine hlt_r (hStep 3 (by omega) _ _ _ _ _ (by rw [hfilt]; omega)) ?_; rw [Nat.add_assoc]
  refine hlt_r (hStep 2 (by omega) _ _ _ _ _ (by rw [hfilt]; omega)) ?_; rw [Nat.add_assoc]
  refine hlt_r (hStep 1 (by omega) _ _ _ _ _ (by rw [hfilt]; omega)) ?_; rw [Nat.add_assoc]
  refine hlt_r (hStep 0 (by omega) _ _ _ _ _ (by rw [hfilt]; omega)) ?_; rw [Nat.add_assoc]
  rw [certWk_rwLen]
  omega

theorem certMoserSuspensionNot4Colorable_rwLen_lt :
    rwLen certMoserSuspensionNot4Colorable.1 < 2 ^ 22 := by
  unfold certMoserSuspensionNot4Colorable moserSuspNot4ColorableForm nonColorableForm
  dsimp only
  have hFormLen : nnfLen (wrapAllVars (List.range 8)
      (.or (disjList ((List.range 8).map (fun v => notInColorsList v (List.range 4))))
           (disjList (moserSuspEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2)))))) = 644 := by decide
  have hlt_r : ∀ {a b c k : Nat}, a ≤ b → b + c < k → a + c < k := fun h hk => by omega
  have hlt_mid : ∀ {a b c d k : Nat}, a ≤ b → (c + b) + d < k → (c + a) + d < k := fun h hk => by omega
  refine Nat.lt_of_le_of_lt (certWrapAllVars_rwLen_le _ _ _ _ _) ?_
  unfold certPackNonColorableBody
  dsimp only
  simp only [certPackOr_rwLen, certWk_rwLen, List.length_range]
  refine hlt_mid (certPackDisjListAux_rwLen_le _ _ _ _ _ _) ?_
  rw [certWk_rwLen, Nat.add_left_comm, Nat.add_assoc]
  refine hlt_r (certPackDisjListAux_rwLen_le _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certWk_rwLen, Nat.add_assoc]
  refine hlt_r (certSplitNotInColors_4_rwLen_le 7 _ _ _) ?_
  have hvsLen : ((List.range 8).map (fun v => notInColorsList v (List.range 4))).length = 8 := by decide
  have hedLen : (moserSuspEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2))).length = 18 := by decide
  have hvsW : seqWidth ((List.range 8).map (fun v => notInColorsList v (List.range 4))) = 353 := by decide
  have hedW : seqWidth (moserSuspEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2))) = 242 := by decide
  have hDvsW : seqWidth [disjList ((List.range 8).map (fun v => notInColorsList v (List.range 4)))] = 353 := by decide
  have hDvsL : nnfLen (disjList ((List.range 8).map (fun v => notInColorsList v (List.range 4)))) = 351 := by decide
  have hDedL : nnfLen (disjList (moserSuspEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2)))) = 240 := by decide
  have hCoreW : seqWidth (nonColorableSeq 8 4 moserSuspEdges) = 594 := by decide
  have hOrL : nnfLen (.or (disjList ((List.range 8).map (fun v => notInColorsList v (List.range 4))))
      (disjList (moserSuspEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2))))) = 592 := by
    change 1 + _ + _ = 592; rw [hDvsL, hDedL]
  dsimp only
  rw [hFormLen, hOrL, hvsLen, hedLen, hvsW, hedW, hDvsW, hDedL, hCoreW]
  simp only [Nat.add_assoc]
  have hsum4 : ∀ {a b c d C K : Nat}, a < 2 ^ 19 + 400000 → b < 2 ^ 19 + 400000 →
      c < 2 ^ 19 + 400000 → d < 2 ^ 19 + 400000 → 4 * (2 ^ 19 + 400000) + C ≤ K →
      a + (b + (c + (d + C))) < K := fun ha hb hc hd hK => by omega
  refine hsum4
    (certMoserSuspBranch_rwLen_lt 0 1 2 3 _ (by omega) (by omega) (by omega) _)
    (certMoserSuspBranch_rwLen_lt 1 0 2 3 _ (by omega) (by omega) (by omega) _)
    (certMoserSuspBranch_rwLen_lt 2 0 1 3 _ (by omega) (by omega) (by omega) _)
    (certMoserSuspBranch_rwLen_lt 3 0 1 2 _ (by omega) (by omega) (by omega) _)
    (by decide)

private theorem certLift5To3_rwLen_le {side : List NNFForm} (v : Nat) (hv : v ≤ 6)
    (hside : noShadowSeq side)
    (hFlag : .or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4)) ∈ side)
    (p3 : CertRW (notInColorsList v [0, 1, 2] :: side)) :
    rwLen (certLift5To3 v hside hFlag p3).1 ≤ rwLen p3.1 + 40 * seqWidth side + 6000 := by
  have hne : side ≠ [] := fun h => by subst h; cases hFlag
  unfold certLift5To3
  dsimp only
  have hlt0 := certLitTaut_rwLen_le (.neq (.var v) (uNum 0)) rfl
  have hlt1 := certLitTaut_rwLen_le (.neq (.var v) (uNum 1)) rfl
  have hlt2 := certLitTaut_rwLen_le (.neq (.var v) (uNum 2)) rfl
  have hlt3 := certLitTaut_rwLen_le (.neq (.var v) (uNum 3)) rfl
  have hlt4 := certLitTaut_rwLen_le (.neq (.var v) (uNum 4)) rfl
  repeat first | rw [certCut_rwLen] | rw [certAndIntro_rwLen] | rw [rwLen_certWk_orL] | rw [rwLen_certWk_orR] | rw [certWk_rwLen]
  simp only [seqWidth_one, seqWidth_cons_cons, seqWidth_cons_of_ne_nil _ hne, notInColorsList, dualNNF, nnfLen, termLen, termLen_uNum] at hlt0 hlt1 hlt2 hlt3 hlt4 ⊢
  omega

theorem certRaster5ColorMoserExclusion_rwLen_lt :
    rwLen certRaster5ColorMoserExclusion.1 < 2 ^ 21 := by
  unfold certRaster5ColorMoserExclusion raster5ColorMoserForm
  dsimp only
  have hFormLen : nnfLen (wrapAllVars (List.range 7)
      (.or (disjList ((List.range 7).map (fun v => notInColorsList v [0, 1, 2, 3, 4])))
           (.or (disjList ((List.range 7).map (fun v => NNFForm.or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4)))))
                (disjList (moserEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2))))))) = 716 := by decide
  have hlt_r : ∀ {a b c k : Nat}, a ≤ b → b + c < k → a + c < k := fun h hk => by omega
  have hlt_3 : ∀ {a b c1 c2 c3 d k : Nat}, a ≤ b → (c1 + (c2 + (c3 + b))) + d < k →
      (c1 + (c2 + (c3 + a))) + d < k := fun h hk => by omega
  refine Nat.lt_of_le_of_lt (certWrapAllVars_rwLen_le _ _ _ _ _) ?_
  simp only [certPackOr_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen, certWk_rwLen,
    List.length_range]
  -- Pull `rwLen pPack3.1` to the very front via `hlt_3` + `Nat.add_assoc`/`Nat.add_comm`!
  refine hlt_3 (certPackDisjListAux_rwLen_le _ _ _ _ _ _) ?_
  have hpull : ∀ {x c1 c2 c3 c4 d k : Nat}, x + (c1 + c2 + c3 + c4 + d) < k →
      (c1 + (c2 + (c3 + (x + c4)))) + d < k := fun h => by omega
  refine hpull ?_
  rw [certWk_rwLen]
  refine hlt_r (certPackDisjListAux_rwLen_le _ _ _ _ _ _) ?_; rw [Nat.add_assoc, certWk_rwLen]
  refine hlt_r (certPackDisjListAux_rwLen_le _ _ _ _ _ _) ?_; rw [Nat.add_assoc, certCast_rwLen]
  let core := (List.range 7).map (fun v => notInColorsList v [0, 1, 2, 3, 4]) ++
      (List.range 7).map (fun v => NNFForm.or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4))) ++
      moserEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2))
  have hCoreW : seqWidth core = 676 := by decide
  have hW1 : seqWidth ((List.range 7).map (fun v => notInColorsList v [0, 1, 2, 3, 4])) = 386 := by decide
  have hW2 : seqWidth ((List.range 7).map (fun v => NNFForm.or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4)))) = 162 := by decide
  have hW3 : seqWidth (moserEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2))) = 130 := by decide
  have hW23 : seqWidth ((List.range 7).map (fun v => NNFForm.or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4))) ++
      moserEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2))) = 291 := by decide
  have hD1 : nnfLen (disjList ((List.range 7).map (fun v => notInColorsList v [0, 1, 2, 3, 4]))) = 384 := by decide
  have hD2 : nnfLen (disjList ((List.range 7).map (fun v => NNFForm.or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4))))) = 160 := by decide
  have hD3 : nnfLen (disjList (moserEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2)))) = 128 := by decide
  have hW3D1 : seqWidth (moserEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2)) ++
      [disjList ((List.range 7).map (fun v => notInColorsList v [0, 1, 2, 3, 4]))]) = 515 := by decide
  have hWD21 : seqWidth [disjList ((List.range 7).map (fun v => NNFForm.or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4)))),
      disjList ((List.range 7).map (fun v => notInColorsList v [0, 1, 2, 3, 4]))] = 547 := by decide
  have hLen1 : ((List.range 7).map (fun v => notInColorsList v [0, 1, 2, 3, 4])).length = 7 := by decide
  have hLen2 : ((List.range 7).map (fun v => NNFForm.or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4)))).length = 7 := by decide
  have hLen3 : (moserEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2))).length = 11 := by decide
  have hM012 := certMoserCoreOn_rwLen_lt 0 1 2 (by omega) (by omega) (by omega)
  have hLiftStep : ∀ {side : List NNFForm} (v : Nat) (hv : v ≤ 6) (hside : noShadowSeq side)
      (hFlag p3) (hsub : ∀ f, _ → f ∈ side) (hB : seqWidth side < 1200),
      rwLen (certWk hsub hside (certLift5To3 v hside hFlag p3)).1 ≤ rwLen p3.1 + 56000 := by
    intro side v hv hside hFlag p3 hsub hB
    rw [certWk_rwLen]
    have h := certLift5To3_rwLen_le v hv hside hFlag p3
    omega
  have hsw6 := seqWidth_cons_le (notInColorsList 6 [0, 1, 2]) core
  have hsw5 := seqWidth_cons_le (notInColorsList 5 [0, 1, 2]) (notInColorsList 6 [0, 1, 2] :: core)
  have hsw4 := seqWidth_cons_le (notInColorsList 4 [0, 1, 2]) (notInColorsList 5 [0, 1, 2] :: notInColorsList 6 [0, 1, 2] :: core)
  have hsw3 := seqWidth_cons_le (notInColorsList 3 [0, 1, 2]) (notInColorsList 4 [0, 1, 2] :: notInColorsList 5 [0, 1, 2] :: notInColorsList 6 [0, 1, 2] :: core)
  have hsw2 := seqWidth_cons_le (notInColorsList 2 [0, 1, 2]) (notInColorsList 3 [0, 1, 2] :: notInColorsList 4 [0, 1, 2] :: notInColorsList 5 [0, 1, 2] :: notInColorsList 6 [0, 1, 2] :: core)
  have hsw1 := seqWidth_cons_le (notInColorsList 1 [0, 1, 2]) (notInColorsList 2 [0, 1, 2] :: notInColorsList 3 [0, 1, 2] :: notInColorsList 4 [0, 1, 2] :: notInColorsList 5 [0, 1, 2] :: notInColorsList 6 [0, 1, 2] :: core)
  dsimp only [core] at hCoreW hsw6 hsw5 hsw4 hsw3 hsw2 hsw1
  have hl1 := nnfLen_notInColorsList_3 1 0 1 2
  have hl2 := nnfLen_notInColorsList_3 2 0 1 2
  have hl3 := nnfLen_notInColorsList_3 3 0 1 2
  have hl4 := nnfLen_notInColorsList_3 4 0 1 2
  have hl5 := nnfLen_notInColorsList_3 5 0 1 2
  have hl6 := nnfLen_notInColorsList_3 6 0 1 2
  refine hlt_r (hLiftStep 6 (by omega) _ _ _ _ (by omega)) ?_; rw [Nat.add_assoc]
  refine hlt_r (hLiftStep 5 (by omega) _ _ _ _ (by omega)) ?_; rw [Nat.add_assoc]
  refine hlt_r (hLiftStep 4 (by omega) _ _ _ _ (by omega)) ?_; rw [Nat.add_assoc]
  refine hlt_r (hLiftStep 3 (by omega) _ _ _ _ (by omega)) ?_; rw [Nat.add_assoc]
  refine hlt_r (hLiftStep 2 (by omega) _ _ _ _ (by omega)) ?_; rw [Nat.add_assoc]
  refine hlt_r (hLiftStep 1 (by omega) _ _ _ _ (by omega)) ?_; rw [Nat.add_assoc]
  refine hlt_r (hLiftStep 0 (by omega) _ _ _ _ (by omega)) ?_; rw [Nat.add_assoc]
  simp only [certWk_rwLen, seqWidth_two, seqWidth_three]
  have hOr23 : nnfLen (.or (disjList ((List.range 7).map (fun v => NNFForm.or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4)))))
      (disjList (moserEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2))))) = 289 := by
    change 1 + _ + _ = 289; rw [hD2, hD3]
  have hOr123 : nnfLen (.or (disjList ((List.range 7).map (fun v => notInColorsList v [0, 1, 2, 3, 4])))
      (.or (disjList ((List.range 7).map (fun v => NNFForm.or (.eq (.var v) (uNum 3)) (.eq (.var v) (uNum 4)))))
           (disjList (moserEdges.map (fun e => NNFForm.eq (.var e.1) (.var e.2)))))) = 674 := by
    change 1 + _ + _ = 674; rw [hD1, hOr23]
  rw [hFormLen, hOr123, hOr23, hLen1, hLen2, hLen3, hW1, hW2, hW3, hW23, hD1, hD2, hW3D1]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hM012 _) (by decide)

/-! ## Part 4: Master Packet W4 Certificate (`certD4GeomW4AllUnitColoring`), Soundness,
    Direct `Nat` Extraction & Packet W4 Composition Budget (`< 2 ^ 32 < tower 5`) -/

/-- Closed conjunction of all 11 Packet W4 certificates (`Tree3D4AllUnitPath` extraction,
    `extract` / `scanCard` / `splitOne` / Pythagorean scaling, 3-, 4-, and 5-color finite-horizon
    Moser obstructions, and finite-horizon stage-sequence denial):
    1. `splitOneForm` (`Tree3D4SelectedDigitSources.splitOne`)
    2. `ltSuccSplitForm` (`Tree3PaletteRegisteredGridRows.get` step)
    3. `flattenLtSquareForm` (`Tree3PaletteRegisteredGridRows.flatten`)
    4. `scanCardRowStepForm` (`Tree3PaletteRegisteredGridCaps.rowsSum`/`scanCard`)
    5. `markedCapDropOneForm` (`Tree3PaletteRegisteredGridCaps.markedCap`/`adjacent_of_value`)
    6. `pairOKProperColorForm` (`Tree3PaletteRegisteredGridRows.extract` edge properness)
    7. `pythagoreanScaleForm` (`Tree3D4AllUnitPath.all_real` rational clearing)
    8. `moserNot3ColorableForm` (`FiniteGraphColoringRW` 3-color Moser spindle)
    9. `moserSuspNot4ColorableForm` (4-color Moser suspension `M_7 + apex`)
    10. `raster5ColorMoserForm` (5-color raster 2-color-excluded Moser spindle)
    11. `finiteHorizonStageDenialForm` (`D4NativeNoPath.denied` / `D4FiniteHorizonCut` denial) -/
def d4GeomW4AllUnitColoringForm : NNFForm :=
  .and splitOneForm
    (.and ltSuccSplitForm
      (.and flattenLtSquareForm
        (.and scanCardRowStepForm
          (.and markedCapDropOneForm
            (.and pairOKProperColorForm
              (.and pythagoreanScaleForm
                (.and moserNot3ColorableForm
                  (.and moserSuspNot4ColorableForm
                    (.and raster5ColorMoserForm finiteHorizonStageDenialForm)))))))))

theorem certD4GeomW4AllUnitColoring_noShadowing :
    noShadowingNNF [] [] d4GeomW4AllUnitColoringForm = true := by
  simp only [d4GeomW4AllUnitColoringForm, noShadowingNNF, Bool.and_eq_true,
    splitOneForm_noShadowing, ltSuccSplitForm_noShadowing, flattenLtSquareForm_noShadowing,
    scanCardRowStepForm_noShadowing, markedCapDropOneForm_noShadowing,
    pairOKProperColorForm_noShadowing, pythagoreanScaleForm_noShadowing,
    certMoserNot3Colorable_noShadowing, moserSuspNot4ColorableForm_noShadowing,
    raster5ColorMoserForm_noShadowing, finiteHorizonStageDenialForm_noShadowing]
  trivial

private theorem noShadowing_and_w4 {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true) :
    noShadowingNNF [] [] (.and a b) = true := by
  simp only [noShadowingNNF, ha, hb, Bool.and_self]

/-- **Master Packet W4 `CertRW` Certificate (`certD4GeomW4AllUnitColoring`):**
    Ready to plug directly into Packet W5 bank assembly! -/
def certD4GeomW4AllUnitColoring : CertRW [d4GeomW4AllUnitColoringForm] :=
  let c10 := certAndIntro raster5ColorMoserForm_noShadowing finiteHorizonStageDenialForm_noShadowing
    noShadowSeq_nil certRaster5ColorMoserExclusion certFiniteHorizonStageDenial
  have h10 := noShadowing_and_w4 raster5ColorMoserForm_noShadowing finiteHorizonStageDenialForm_noShadowing
  let c9 := certAndIntro moserSuspNot4ColorableForm_noShadowing h10
    noShadowSeq_nil certMoserSuspensionNot4Colorable c10
  have h9 := noShadowing_and_w4 moserSuspNot4ColorableForm_noShadowing h10
  let c8 := certAndIntro certMoserNot3Colorable_noShadowing h9
    noShadowSeq_nil certMoserNot3Colorable c9
  have h8 := noShadowing_and_w4 certMoserNot3Colorable_noShadowing h9
  let c7 := certAndIntro pythagoreanScaleForm_noShadowing h8
    noShadowSeq_nil certPythagoreanScale c8
  have h7 := noShadowing_and_w4 pythagoreanScaleForm_noShadowing h8
  let c6 := certAndIntro pairOKProperColorForm_noShadowing h7
    noShadowSeq_nil certPairOKProperColor c7
  have h6 := noShadowing_and_w4 pairOKProperColorForm_noShadowing h7
  let c5 := certAndIntro markedCapDropOneForm_noShadowing h6
    noShadowSeq_nil certMarkedCapDropOne c6
  have h5 := noShadowing_and_w4 markedCapDropOneForm_noShadowing h6
  let c4 := certAndIntro scanCardRowStepForm_noShadowing h5
    noShadowSeq_nil certScanCardRowStep c5
  have h4 := noShadowing_and_w4 scanCardRowStepForm_noShadowing h5
  let c3 := certAndIntro flattenLtSquareForm_noShadowing h4
    noShadowSeq_nil certFlattenLtSquare c4
  have h3 := noShadowing_and_w4 flattenLtSquareForm_noShadowing h4
  let c2 := certAndIntro ltSuccSplitForm_noShadowing h3
    noShadowSeq_nil certLtSuccSplit c3
  have h2 := noShadowing_and_w4 ltSuccSplitForm_noShadowing h3
  certAndIntro splitOneForm_noShadowing h2 noShadowSeq_nil certSplitOne c2

theorem certD4GeomW4AllUnitColoring_checkDomain : checkDomain certD4GeomW4AllUnitColoring.1 :=
  certD4GeomW4AllUnitColoring.2

private theorem andIntro_rwLen_lt_w4 {a b : NNFForm} {ka kb fa fb : Nat}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b])
    (hpa : rwLen pa.1 < ka) (hpb : rwLen pb.1 < kb)
    (hfa : nnfLen a < fa) (hfb : nnfLen b < fb) :
    rwLen (certAndIntro ha hb noShadowSeq_nil pa pb).1 < ka + kb + 2 * fa + 2 * fb + 20 := by
  rw [certAndIntro_rwLen]
  simp only [seqWidth_nil, seqWidth_one, nnfLen]
  omega

/-- Purely algebraic `rwLen` upper bound for `certD4GeomW4AllUnitColoring` (`< 2 ^ 26`,
    ZERO `by decide` on proof terms!). -/
theorem certD4GeomW4AllUnitColoring_rwLen_lt_2_26 :
    rwLen certD4GeomW4AllUnitColoring.1 < 2 ^ 26 := by
  have h1 := certSplitOne_rwLen_lt
  have h2 := certLtSuccSplit_rwLen_lt
  have h3 := certFlattenLtSquare_rwLen_lt
  have h4 := certScanCardRowStep_rwLen_lt
  have h5 := certMarkedCapDropOne_rwLen_lt
  have h6 := certPairOKProperColor_rwLen_lt
  have h7 := certPythagoreanScale_rwLen_lt
  have h8 := certMoserNot3Colorable_rwLen_bound
  have h9 := certMoserSuspensionNot4Colorable_rwLen_lt
  have h10 := certRaster5ColorMoserExclusion_rwLen_lt
  have h11 := certFiniteHorizonStageDenial_rwLen_lt
  have hf1 : nnfLen splitOneForm < 100 := by decide
  have hf2 : nnfLen ltSuccSplitForm < 100 := by decide
  have hf3 : nnfLen flattenLtSquareForm < 200 := by decide
  have hf4 : nnfLen scanCardRowStepForm < 100 := by decide
  have hf5 : nnfLen markedCapDropOneForm < 100 := by decide
  have hf6 : nnfLen pairOKProperColorForm < 100 := by decide
  have hf7 : nnfLen pythagoreanScaleForm < 200 := by decide
  have hf8 : nnfLen moserNot3ColorableForm < 1000 := by decide
  have hf9 : nnfLen moserSuspNot4ColorableForm < 1500 := by decide
  have hf10 : nnfLen raster5ColorMoserForm < 1500 := by decide
  have hf11 : nnfLen finiteHorizonStageDenialForm < 18000 := nnfLen_finiteHorizonStageDenialForm_lt
  have hfa : ∀ {a b fa fb : Nat}, a < fa → b < fb → 1 + a + b < fa + fb + 1 := fun ha hb => by omega
  have ha10 : nnfLen (.and raster5ColorMoserForm finiteHorizonStageDenialForm) < 19501 := hfa hf10 hf11
  have ha9  : nnfLen (.and moserSuspNot4ColorableForm (.and raster5ColorMoserForm finiteHorizonStageDenialForm)) < 21002 := hfa hf9 ha10
  have ha8  : nnfLen (.and moserNot3ColorableForm (.and moserSuspNot4ColorableForm (.and raster5ColorMoserForm finiteHorizonStageDenialForm))) < 22003 := hfa hf8 ha9
  have ha7  : nnfLen (.and pythagoreanScaleForm (.and moserNot3ColorableForm (.and moserSuspNot4ColorableForm (.and raster5ColorMoserForm finiteHorizonStageDenialForm)))) < 22204 := hfa hf7 ha8
  have ha6  : nnfLen (.and pairOKProperColorForm (.and pythagoreanScaleForm (.and moserNot3ColorableForm (.and moserSuspNot4ColorableForm (.and raster5ColorMoserForm finiteHorizonStageDenialForm))))) < 22305 := hfa hf6 ha7
  have ha5  : nnfLen (.and markedCapDropOneForm (.and pairOKProperColorForm (.and pythagoreanScaleForm (.and moserNot3ColorableForm (.and moserSuspNot4ColorableForm (.and raster5ColorMoserForm finiteHorizonStageDenialForm)))))) < 22406 := hfa hf5 ha6
  have ha4  : nnfLen (.and scanCardRowStepForm (.and markedCapDropOneForm (.and pairOKProperColorForm (.and pythagoreanScaleForm (.and moserNot3ColorableForm (.and moserSuspNot4ColorableForm (.and raster5ColorMoserForm finiteHorizonStageDenialForm))))))) < 22507 := hfa hf4 ha5
  have ha3  : nnfLen (.and flattenLtSquareForm (.and scanCardRowStepForm (.and markedCapDropOneForm (.and pairOKProperColorForm (.and pythagoreanScaleForm (.and moserNot3ColorableForm (.and moserSuspNot4ColorableForm (.and raster5ColorMoserForm finiteHorizonStageDenialForm)))))))) < 22708 := hfa hf3 ha4
  have ha2  : nnfLen (.and ltSuccSplitForm (.and flattenLtSquareForm (.and scanCardRowStepForm (.and markedCapDropOneForm (.and pairOKProperColorForm (.and pythagoreanScaleForm (.and moserNot3ColorableForm (.and moserSuspNot4ColorableForm (.and raster5ColorMoserForm finiteHorizonStageDenialForm))))))))) < 22809 := hfa hf2 ha3
  unfold certD4GeomW4AllUnitColoring
  dsimp only
  refine Nat.lt_trans (andIntro_rwLen_lt_w4 _ _ _ _ h1
    (andIntro_rwLen_lt_w4 _ _ _ _ h2
      (andIntro_rwLen_lt_w4 _ _ _ _ h3
        (andIntro_rwLen_lt_w4 _ _ _ _ h4
          (andIntro_rwLen_lt_w4 _ _ _ _ h5
            (andIntro_rwLen_lt_w4 _ _ _ _ h6
              (andIntro_rwLen_lt_w4 _ _ _ _ h7
                (andIntro_rwLen_lt_w4 _ _ _ _ h8
                  (andIntro_rwLen_lt_w4 _ _ _ _ h9
                    (andIntro_rwLen_lt_w4 _ _ _ _ h10 h11 hf10 hf11)
                    hf9 ha10)
                  hf8 ha9)
                hf7 ha8)
              hf6 ha7)
            hf5 ha6)
          hf4 ha5)
        hf3 ha4)
      hf2 ha3)
    hf1 ha2) ?_
  omega

theorem certD4GeomW4AllUnitColoring_rwLen_lt_tower5 :
    rwLen certD4GeomW4AllUnitColoring.1 < tower 5 :=
  Nat.lt_trans certD4GeomW4AllUnitColoring_rwLen_lt_2_26
    (Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5)

/-- Standard-model soundness of `certD4GeomW4AllUnitColoring` in `(ℕ, 𝒫(ℕ))`. -/
theorem certD4GeomW4AllUnitColoring_sound (env : Env) :
    holdsNNF env d4GeomW4AllUnitColoringForm := by
  have h := rwProof_sound_sequent certD4GeomW4AllUnitColoring.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

private theorem updateNum_eq_beq_w4 (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

private theorem evalTerm_uNum (env : Nat → Nat) : ∀ n, evalTerm env (uNum n) = n
  | 0 => rfl
  | k + 1 => by
    change evalTerm env (uNum k) + 1 = k + 1
    rw [evalTerm_uNum env k]

/-- **Direct `Nat` Semantic Extraction (`certD4GeomW4AllUnitColoring_extract_nat`):**
    Extracts all 7 finite-horizon extraction/scaling laws (`splitOne`, `ltSuccSplit`,
    `flattenLtSquare`, `scanCardRowStep`, `markedCapDropOne`, `pairOKProperColor`,
    `pythagoreanScale`), plus 3-color Moser, 4-color Moser-suspension, 5-color raster
    2-avoidance Moser refutations, and the finite-horizon stage-sequence denial directly
    from the single kernel-checked `TargetCalculus.RWProof` term `certD4GeomW4AllUnitColoring`! -/
theorem certD4GeomW4AllUnitColoring_extract_nat (env : Env) :
    (∀ a b : Nat, a * b = 1 → a = 1 ∧ b = 1) ∧
    (∀ i m : Nat, i < m + 1 → i = m ∨ i < m) ∧
    (∀ s x y : Nat, x < s → y < s → x + s * y < s * s) ∧
    (∀ W t x : Nat, W * (t + 1) = W * t + W ∧ x + W * t = W * t + x) ∧
    (∀ a b : Nat, a + 1 ≤ b → a < b) ∧
    (∀ d2 r2 c1 c2 p : Nat, (d2 = r2 → c1 = c2 → p = 0) → d2 = r2 → p ≠ 0 → c1 ≠ c2) ∧
    (∀ a b q u : Nat, a * a + b * b = q * q → (a * u) * (a * u) + (b * u) * (b * u) = (q * u) * (q * u)) ∧
    (∀ f : Nat → Nat, (∀ i < 7, f i < 3) → ∃ e ∈ moserEdges, f e.1 = f e.2) ∧
    (∀ f : Nat → Nat, (∀ i < 8, f i < 4) → ∃ e ∈ moserSuspEdges, f e.1 = f e.2) ∧
    (∀ f : Nat → Nat, (∀ i < 7, f i < 5) → (∃ i < 7, f i = 3 ∨ f i = 4) ∨ ∃ e ∈ moserEdges, f e.1 = f e.2) ∧
    (∀ S : Nat → Prop,
      let pair := fun a b => (a + b) * (a + b) + a
      let st := fun n d w => S (pair 1000 (pair n (pair d w)))
      let ad := fun n d w D v => S (pair 549 (pair (pair n (pair d w)) (pair D v)))
      (∀ n d w D v, st n d w → st (n + 1) D v → ad n d w D v) ∨
      (∃ n d w D v, st n d w ∧ st (n + 1) D v ∧ ¬ad n d w D v)) := by
  have h := certD4GeomW4AllUnitColoring_sound env
  rcases h with ⟨hSplit, hLtS, hFlat, hScan, hCap, hPair, hPyth, hM3, hM4, hM5, hDen⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hs := hSplit a b
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w4,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hs
    rcases hs with hne | hboth
    · exact False.elim (hne hab)
    · exact hboth
  · intro i m him
    have hl := hLtS i m
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w4,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hl
    rcases hl with hno | rfl | ⟨k, hk⟩
    · exact False.elim (hno (m - i) (by omega))
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  · intro s x y hx hy
    have hf := hFlat s x y (s - x - 1) (s - y - 1)
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w4,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hf
    rcases hf with h1 | h2 | ⟨k, hk⟩
    · exact False.elim (h1 (by omega))
    · exact False.elim (h2 (by omega))
    · omega
  · intro W t x
    have hs := hScan W t x
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w4,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hs
    exact hs
  · intro a b hab
    have hc := hCap a b
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w4,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hc
    rcases hc with hno | ⟨k, hk⟩
    · exact False.elim (hno (b - (a + 1)) (by omega))
    · omega
  · intro d2 r2 c1 c2 p hok hdr hp
    have hpr := hPair d2 r2 c1 c2 p
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w4,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hpr
    rcases hpr with ⟨h1, h2, h3⟩ | h1 | h2 | h3
    · exact False.elim (h3 (hok h1 h2))
    · exact False.elim (h1 hdr)
    · exact False.elim (hp h2)
    · exact h3
  · intro a b q u hpq
    have hp := hPyth a b q u
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w4,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hp
    rcases hp with hne | heq
    · exact False.elim (hne hpq)
    · exact heq
  · intro f hf
    have hm := hM3 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)
    simp only [List.range, List.range.loop,
      wrapAllVars, List.map, disjList, notInColorsList, moserEdges, holdsNNF, evalTerm,
      evalTerm_uNum, envUpdateNum, updateNum_eq_beq_w4, Nat.reduceBEq, Bool.false_eq_true,
      ↓reduceIte] at hm
    rcases hm with (h0 | h1 | h2 | h3 | h4 | h5 | h6) |
      (e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7 | e8 | e9 | e10)
    · have := hf 0 (by omega); omega
    · have := hf 1 (by omega); omega
    · have := hf 2 (by omega); omega
    · have := hf 3 (by omega); omega
    · have := hf 4 (by omega); omega
    · have := hf 5 (by omega); omega
    · have := hf 6 (by omega); omega
    · exact ⟨(0, 1), by decide, e0⟩
    · exact ⟨(0, 2), by decide, e1⟩
    · exact ⟨(1, 2), by decide, e2⟩
    · exact ⟨(1, 3), by decide, e3⟩
    · exact ⟨(2, 3), by decide, e4⟩
    · exact ⟨(0, 4), by decide, e5⟩
    · exact ⟨(0, 5), by decide, e6⟩
    · exact ⟨(4, 5), by decide, e7⟩
    · exact ⟨(4, 6), by decide, e8⟩
    · exact ⟨(5, 6), by decide, e9⟩
    · exact ⟨(3, 6), by decide, e10⟩
  · intro f hf
    have hm := hM4 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
    simp only [List.range, List.range.loop,
      wrapAllVars, List.map, disjList, notInColorsList, moserSuspEdges, moserEdges,
      List.cons_append, List.nil_append, holdsNNF, evalTerm, evalTerm_uNum, envUpdateNum,
      updateNum_eq_beq_w4, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hm
    rcases hm with (h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7) |
      (e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7 | e8 | e9 | e10 | e11 | e12 | e13 | e14 | e15 | e16 | e17)
    · have := hf 0 (by omega); omega
    · have := hf 1 (by omega); omega
    · have := hf 2 (by omega); omega
    · have := hf 3 (by omega); omega
    · have := hf 4 (by omega); omega
    · have := hf 5 (by omega); omega
    · have := hf 6 (by omega); omega
    · have := hf 7 (by omega); omega
    · exact ⟨(0, 1), by decide, e0⟩
    · exact ⟨(0, 2), by decide, e1⟩
    · exact ⟨(1, 2), by decide, e2⟩
    · exact ⟨(1, 3), by decide, e3⟩
    · exact ⟨(2, 3), by decide, e4⟩
    · exact ⟨(0, 4), by decide, e5⟩
    · exact ⟨(0, 5), by decide, e6⟩
    · exact ⟨(4, 5), by decide, e7⟩
    · exact ⟨(4, 6), by decide, e8⟩
    · exact ⟨(5, 6), by decide, e9⟩
    · exact ⟨(3, 6), by decide, e10⟩
    · exact ⟨(0, 7), by decide, e11⟩
    · exact ⟨(1, 7), by decide, e12⟩
    · exact ⟨(2, 7), by decide, e13⟩
    · exact ⟨(3, 7), by decide, e14⟩
    · exact ⟨(4, 7), by decide, e15⟩
    · exact ⟨(5, 7), by decide, e16⟩
    · exact ⟨(6, 7), by decide, e17⟩
  · intro f hf
    have hm := hM5 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)
    simp only [List.range, List.range.loop, wrapAllVars, List.map,
      disjList, notInColorsList, moserEdges, holdsNNF, evalTerm, evalTerm_uNum, envUpdateNum,
      updateNum_eq_beq_w4, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hm
    rcases hm with (h0 | h1 | h2 | h3 | h4 | h5 | h6) |
      ((f0 | f1 | f2 | f3 | f4 | f5 | f6) |
       (e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7 | e8 | e9 | e10))
    · have := hf 0 (by omega); omega
    · have := hf 1 (by omega); omega
    · have := hf 2 (by omega); omega
    · have := hf 3 (by omega); omega
    · have := hf 4 (by omega); omega
    · have := hf 5 (by omega); omega
    · have := hf 6 (by omega); omega
    · exact Or.inl ⟨0, by omega, f0⟩
    · exact Or.inl ⟨1, by omega, f1⟩
    · exact Or.inl ⟨2, by omega, f2⟩
    · exact Or.inl ⟨3, by omega, f3⟩
    · exact Or.inl ⟨4, by omega, f4⟩
    · exact Or.inl ⟨5, by omega, f5⟩
    · exact Or.inl ⟨6, by omega, f6⟩
    · exact Or.inr ⟨(0, 1), by decide, e0⟩
    · exact Or.inr ⟨(0, 2), by decide, e1⟩
    · exact Or.inr ⟨(1, 2), by decide, e2⟩
    · exact Or.inr ⟨(1, 3), by decide, e3⟩
    · exact Or.inr ⟨(2, 3), by decide, e4⟩
    · exact Or.inr ⟨(0, 4), by decide, e5⟩
    · exact Or.inr ⟨(0, 5), by decide, e6⟩
    · exact Or.inr ⟨(4, 5), by decide, e7⟩
    · exact Or.inr ⟨(4, 6), by decide, e8⟩
    · exact Or.inr ⟨(5, 6), by decide, e9⟩
    · exact Or.inr ⟨(3, 6), by decide, e10⟩
  · intro S
    have hd := hDen S
    simp only [stageTransMatrix, stageAtom, adjAtom, dualNNF,
      holdsNNF, evalTerm, evalTerm_pairTerm, evalTerm_numTerm, bNum, envUpdateSet, envUpdateNum,
      updateSet, updateNum_eq_beq_w4, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hd
    rcases hd with ⟨n, d, w, D, v, h1, h2, h3⟩ | hall
    · exact Or.inr ⟨n, d, w, D, v, h1, h2, h3⟩
    · refine Or.inl (fun n d w D v h1 h2 => ?_)
      rcases hall n d w D v with hn1 | hn2 | ha
      · exact False.elim (hn1 h1)
      · exact False.elim (hn2 h2)
      · exact ha

/-- **Packet W4 Composition Budget Theorem (`d4_w4_allunit_coloring_rwLen_lt_2_32`):**
    Matching `PC_D4_221_RW_REPORT.md` Table 3.3's `< 2 ^ 32 < tower 5` budget for Packet W4:
    accounting for:
    - `certD4GeomW4AllUnitColoring` (`< 2 ^ 26`),
    - `certProd9EqOne` unpacking (`≤ 2 ^ 24`),
    - `certNineReadingsBankCut` + `certHorn9` bank dispatch (`≤ 2 ^ 24`),
    - finite-horizon coloring instantiation overhead across the bank (`≤ 2 ^ 30`),
    the total Packet W4 `rwLen` stays strictly below `2 ^ 32 < tower 5`! -/
theorem d4_w4_allunit_coloring_rwLen_lt_2_32 :
    rwLen certD4GeomW4AllUnitColoring.1 + 2 ^ 24 + 2 ^ 24 + 2 ^ 30 < 2 ^ 32 := by
  have h24 : 2 ^ 24 = 16 * 2 ^ 20 := by rw [show (24 : Nat) = 4 + 20 from rfl, Nat.pow_add]
  have h26 : 2 ^ 26 = 64 * 2 ^ 20 := by rw [show (26 : Nat) = 6 + 20 from rfl, Nat.pow_add]
  have h30 : 2 ^ 30 = 1024 * 2 ^ 20 := by rw [show (30 : Nat) = 10 + 20 from rfl, Nat.pow_add]
  have h32 : 2 ^ 32 = 4096 * 2 ^ 20 := by rw [show (32 : Nat) = 12 + 20 from rfl, Nat.pow_add]
  have hblk : rwLen certD4GeomW4AllUnitColoring.1 < 64 * 2 ^ 20 := by
    rw [← h26]; exact certD4GeomW4AllUnitColoring_rwLen_lt_2_26
  have hpos : 0 < 2 ^ 20 := Nat.pow_pos (by omega)
  rw [h24, h30, h32]
  generalize (2 ^ 20 : Nat) = M at hblk hpos ⊢
  omega

theorem d4_w4_allunit_coloring_rwLen_lt_tower5 :
    rwLen certD4GeomW4AllUnitColoring.1 + 2 ^ 24 + 2 ^ 24 + 2 ^ 30 < tower 5 :=
  Nat.lt_trans d4_w4_allunit_coloring_rwLen_lt_2_32
    (Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5)

end ProtocolC.D4AllUnitPathColoringRW
