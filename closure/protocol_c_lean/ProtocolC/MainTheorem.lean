import ProtocolC.A1Decoder
import ProtocolC.PureIntegration
import ProtocolC.SemanticGlue

/-!
# Protocol C — Top-Level Master Theorem (`MainTheorem.lean`)

Snaps all five Protocol C modules together (`PC-1` through `PC-5` + `PC-INT` + `SemanticGlue`):
* `PC-1` (`ProtocolC.A1Decoder`): A1 direct-witness decoder soundness into a finite
  6-chromatic unit-distance graph in `(ℝ_alg)²` with exact vertex-count, degree,
  and primitive minimal-polynomial height bounds `< u`.
* `PC-2` (`ProtocolC.TargetCalculus`, `ProtocolC.TargetIFormula`): Pinned 12,934-char /
  22,991-char sentence `exists_u_I_form` and one-sided Rathjen–Weiermann calculus.
* `PC-3` (`ProtocolC.CalculusConversion`, `ProtocolC.ReceiptComposition`): Calculus
  conversion bounds and acyclic receipt-DAG headroom (`< tower 978 ≤ tower 1000`).
* `PC-4` (`ProtocolC.VerifiedReplay`): Reflective O(log n) kernel checker `checkDed`
  and multi-cut DAG checker `checkCutDAG` with standard-model soundness.
* `PC-5` (`ProtocolC.Tree3Def`, `ProtocolC.PublishedAssumptions`, `ProtocolC.FriedmanBridge`):
  Exact `TREE3` definition, startup/sentinel bounds, and extraction bridge `u < TREE3`.

## Main Exports
1. `hadwiger_nelson_tree3_from_tc_rw_proof` (and `_witness` / `_valid_tree3_seq`):
   Any closed `checkDomain`-valid `TargetCalculus.RWProof` of `exists_u_I_form` with
   `rwLen ≤ tower 1000` (under the explicit `A2ControlledDescentContract` and
   `CombStartupAndPaddingContract`) yields a finite 6-chromatic unit-distance graph
   `V : Finset (ℝ × ℝ)` with `|V| < u < TREE3` and every coordinate algebraic of
   degree `< u < TREE3` and primitive integer minimal-polynomial height `< u < TREE3`.
2. `hadwiger_nelson_tree3_from_verified_cut_dag` (and `_witness` / `_valid_tree3_seq`):
   Any `VerifiedReplay.CutDAG` accepted by `checkCutDAG` closing onto `exists_u_I_vr`
   with `cap ≤ tower 1000` yields the identical finite 6-chromatic unit-distance graph
   theorem in `(ℝ_alg)²` with `< u < TREE3` bounds.
3. `hadwiger_nelson_tree3_from_receipt_and_cut_dag`: Full 5-module (`PC-1`..`PC-5`)
   assembly from an acyclic `ValidReceiptDAG` (`< tower 978`) + `CutDAG`.
4. `hadwiger_nelson_unconditional_from_verified_cut_dag`: Unconditional (ZERO custom
   axioms — not even Kruskal or Friedman!) soundness from any `checkCutDAG`-verified
   derivation of `exists_u_I_vr` to a finite 6-chromatic unit-distance graph in `(ℝ_alg)²`.
-/

namespace ProtocolC.MainTheorem

open ProtocolC.A1Decoder
open ProtocolC.PureIntegration
open ProtocolC.SemanticGlue
open ProtocolC.PublishedAssumptions

/-- Monotonicity of `IsAlgebraicCoordBound` in the upper bound `u`. -/
theorem isAlgebraicCoordBound_mono {z : ℝ} {u w : ℕ}
    (h : IsAlgebraicCoordBound z u) (hle : u ≤ w) :
    IsAlgebraicCoordBound z w := by
  rcases h with ⟨halg, p, hprim, hlc, hroot, hmap, hdeq, hdeg, hht⟩
  exact ⟨halg, p, hprim, hlc, hroot, hmap, hdeq, lt_of_lt_of_le hdeg hle, lt_of_lt_of_le hht hle⟩

/-- **Bridge Lemma (`u < TREE3` + `I_sat_arith u` → finite 6-chromatic unit-distance graph)**:
    Converts any witness `u < TREE3` satisfying `TargetCalculus.I_sat_arith u` into a finite
    6-chromatic unit-distance graph `V ⊂ (ℝ_alg)²` with simultaneous `< u < TREE3` bounds on
    vertex count, algebraic degree, and primitive integer minimal-polynomial height. -/
theorem witness_lt_TREE3_implies_six_chromatic_graph
    {u : ℕ} (hu_lt : u < TREE3) (hu_sat : ProtocolC.TargetCalculus.I_sat_arith u) :
    ∃ (V : Finset (ℝ × ℝ)),
      V.card < u ∧
      V.card < TREE3 ∧
      (¬ HasProperColoring V 5) ∧
      HasProperColoring V 6 ∧
      (∀ p ∈ V,
        IsAlgebraicCoordBound p.1 u ∧ IsAlgebraicCoordBound p.2 u ∧
        IsAlgebraicCoordBound p.1 TREE3 ∧ IsAlgebraicCoordBound p.2 TREE3) := by
  have hI : I_sat u := (I_sat_arith_iff_I_sat u).mp hu_sat
  obtain ⟨V, hVcard, hnot5, h6, hcoords⟩ := a1_decoder_sound u hI
  refine ⟨V, hVcard, lt_trans hVcard hu_lt, hnot5, h6, ?_⟩
  intro p hp
  rcases hcoords p hp with ⟨hx, hy⟩
  exact ⟨hx, hy,
    isAlgebraicCoordBound_mono hx (le_of_lt hu_lt),
    isAlgebraicCoordBound_mono hy (le_of_lt hu_lt)⟩

/-! ## 1. Master Theorem from `TargetCalculus.RWProof` (`PC-2` → `PC-5` → `PC-1`) -/

/-- **Protocol C Master Theorem (Explicit Witness Form, from `TargetCalculus.RWProof`)**:
    From any closed `checkDomain`-valid `TargetCalculus.RWProof` of `exists_u_I_form`
    with `rwLen p ≤ FriedmanBridge.tower 1000` (under the explicit `A2ControlledDescentContract`
    and `CombStartupAndPaddingContract`), there exists `u < TREE3` and a finite unit-distance
    graph `V : Finset (ℝ × ℝ)` of exact chromatic number 6 with `|V| < u < TREE3` and every
    coordinate algebraic of degree `< u < TREE3` and primitive minimal-polynomial height
    `< u < TREE3`. -/
theorem hadwiger_nelson_tree3_from_tc_rw_proof_witness
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract targetCalculusRWSystem)
    (hPad : ProtocolC.FriedmanBridge.CombStartupAndPaddingContract)
    (p : ProtocolC.TargetCalculus.RWProof
          [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos])
    (hDom : ProtocolC.TargetCalculus.checkDomain p)
    (hLen : ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ∃ (u : ℕ) (V : Finset (ℝ × ℝ)),
      u < TREE3 ∧
      V.card < u ∧
      V.card < TREE3 ∧
      (¬ HasProperColoring V 5) ∧
      HasProperColoring V 6 ∧
      (∀ p ∈ V,
        IsAlgebraicCoordBound p.1 u ∧ IsAlgebraicCoordBound p.2 u ∧
        IsAlgebraicCoordBound p.1 TREE3 ∧ IsAlgebraicCoordBound p.2 TREE3) := by
  obtain ⟨u, hu_lt, hu_sat⟩ := tcRWProof_implies_witness_lt_TREE3 hA2 hPad p hDom hLen
  obtain ⟨V, hVu, hVT, hnot5, h6, hcoords⟩ :=
    witness_lt_TREE3_implies_six_chromatic_graph hu_lt hu_sat
  exact ⟨u, V, hu_lt, hVu, hVT, hnot5, h6, hcoords⟩

/-- **Protocol C Master Theorem (Top-Level Form, from `TargetCalculus.RWProof`)**:
    Yields a finite 6-chromatic unit-distance graph `V : Finset (ℝ × ℝ)` with
    `V.card < TREE3`, `¬ HasProperColoring V 5`, `HasProperColoring V 6`, and
    `IsAlgebraicCoordBound p.1 TREE3 ∧ IsAlgebraicCoordBound p.2 TREE3` for all `p ∈ V`. -/
theorem hadwiger_nelson_tree3_from_tc_rw_proof
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract targetCalculusRWSystem)
    (hPad : ProtocolC.FriedmanBridge.CombStartupAndPaddingContract)
    (p : ProtocolC.TargetCalculus.RWProof
          [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos])
    (hDom : ProtocolC.TargetCalculus.checkDomain p)
    (hLen : ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ∃ (V : Finset (ℝ × ℝ)),
      V.card < TREE3 ∧
      (¬ HasProperColoring V 5) ∧
      HasProperColoring V 6 ∧
      (∀ p ∈ V, IsAlgebraicCoordBound p.1 TREE3 ∧ IsAlgebraicCoordBound p.2 TREE3) := by
  obtain ⟨_, V, _, _, hVT, hnot5, h6, hcoords⟩ :=
    hadwiger_nelson_tree3_from_tc_rw_proof_witness hA2 hPad p hDom hLen
  exact ⟨V, hVT, hnot5, h6, fun p hp => ⟨(hcoords p hp).2.2.1, (hcoords p hp).2.2.2⟩⟩

/-- **Kruskal-Sequence Form (ZERO Kruskal Axiom, from `TargetCalculus.RWProof`)**:
    Avoids `kruskal_tree_theorem_1960` completely, yielding a valid 3-labeled Kruskal sequence
    of length `u + 1` together with a finite 6-chromatic unit-distance graph `V` bounded by `u`. -/
theorem hadwiger_nelson_valid_tree3_seq_from_tc_rw_proof
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract targetCalculusRWSystem)
    (hPad : ProtocolC.FriedmanBridge.CombStartupAndPaddingContract)
    (p : ProtocolC.TargetCalculus.RWProof
          [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos])
    (hDom : ProtocolC.TargetCalculus.checkDomain p)
    (hLen : ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ∃ (u : ℕ) (V : Finset (ℝ × ℝ)),
      ProtocolC.Tree3Def.HasValidTreeSeq 3 (u + 1) ∧
      V.card < u ∧
      (¬ HasProperColoring V 5) ∧
      HasProperColoring V 6 ∧
      (∀ p ∈ V, IsAlgebraicCoordBound p.1 u ∧ IsAlgebraicCoordBound p.2 u) := by
  obtain ⟨u, hseq, hu_sat⟩ := tcRWProof_implies_valid_tree3_seq_witness hA2 hPad p hDom hLen
  obtain ⟨V, hVu, hnot5, h6, hcoords⟩ :=
    a1_decoder_sound u ((I_sat_arith_iff_I_sat u).mp hu_sat)
  exact ⟨u, V, hseq, hVu, hnot5, h6, hcoords⟩

/-! ## 2. Master Theorem from `VerifiedReplay.CutDAG` (`PC-4` + `PC-2` → `PC-5` → `PC-1`) -/

/-- **Protocol C Master Theorem (Explicit Witness Form, from `VerifiedReplay.CutDAG`)**:
    From any multi-cut DAG `cd` accepted by the reflective kernel checker `checkCutDAG`
    closing onto `exists_u_I_vr` with `cap ≤ VerifiedReplay.tower 1000`, yields `u < TREE3`
    and a finite 6-chromatic unit-distance graph `V ⊂ (ℝ_alg)²` with simultaneous
    `< u < TREE3` bounds on vertex count, degree, and primitive minimal-polynomial height. -/
theorem hadwiger_nelson_tree3_from_verified_cut_dag_witness
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract verifiedReplayRWSystem)
    (hPad : ProtocolC.FriedmanBridge.CombStartupAndPaddingContract)
    (cd : ProtocolC.VerifiedReplay.CutDAG) (cap : ℕ)
    (hcheck : ProtocolC.VerifiedReplay.checkCutDAG cd = some (exists_u_I_vr, cap))
    (hcap : cap ≤ ProtocolC.VerifiedReplay.tower 1000) :
    ∃ (u : ℕ) (V : Finset (ℝ × ℝ)),
      u < TREE3 ∧
      V.card < u ∧
      V.card < TREE3 ∧
      (¬ HasProperColoring V 5) ∧
      HasProperColoring V 6 ∧
      (∀ p ∈ V,
        IsAlgebraicCoordBound p.1 u ∧ IsAlgebraicCoordBound p.2 u ∧
        IsAlgebraicCoordBound p.1 TREE3 ∧ IsAlgebraicCoordBound p.2 TREE3) := by
  obtain ⟨u, hu_lt, hu_sat⟩ := cutDAG_implies_witness_lt_TREE3 hA2 hPad cd cap hcheck hcap
  obtain ⟨V, hVu, hVT, hnot5, h6, hcoords⟩ :=
    witness_lt_TREE3_implies_six_chromatic_graph hu_lt hu_sat
  exact ⟨u, V, hu_lt, hVu, hVT, hnot5, h6, hcoords⟩

/-- **Protocol C Master Theorem (Top-Level Form, from `VerifiedReplay.CutDAG`)**:
    Yields a finite 6-chromatic unit-distance graph `V : Finset (ℝ × ℝ)` with
    `V.card < TREE3`, `¬ HasProperColoring V 5`, `HasProperColoring V 6`, and
    `IsAlgebraicCoordBound p.1 TREE3 ∧ IsAlgebraicCoordBound p.2 TREE3` for all `p ∈ V`. -/
theorem hadwiger_nelson_tree3_from_verified_cut_dag
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract verifiedReplayRWSystem)
    (hPad : ProtocolC.FriedmanBridge.CombStartupAndPaddingContract)
    (cd : ProtocolC.VerifiedReplay.CutDAG) (cap : ℕ)
    (hcheck : ProtocolC.VerifiedReplay.checkCutDAG cd = some (exists_u_I_vr, cap))
    (hcap : cap ≤ ProtocolC.VerifiedReplay.tower 1000) :
    ∃ (V : Finset (ℝ × ℝ)),
      V.card < TREE3 ∧
      (¬ HasProperColoring V 5) ∧
      HasProperColoring V 6 ∧
      (∀ p ∈ V, IsAlgebraicCoordBound p.1 TREE3 ∧ IsAlgebraicCoordBound p.2 TREE3) := by
  obtain ⟨_, V, _, _, hVT, hnot5, h6, hcoords⟩ :=
    hadwiger_nelson_tree3_from_verified_cut_dag_witness hA2 hPad cd cap hcheck hcap
  exact ⟨V, hVT, hnot5, h6, fun p hp => ⟨(hcoords p hp).2.2.1, (hcoords p hp).2.2.2⟩⟩

/-- **Kruskal-Sequence Form (ZERO Kruskal Axiom, from `VerifiedReplay.CutDAG`)**:
    Yields a valid 3-labeled Kruskal sequence of length `u + 1` together with a finite
    6-chromatic unit-distance graph `V` bounded by `u`. -/
theorem hadwiger_nelson_valid_tree3_seq_from_verified_cut_dag
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract verifiedReplayRWSystem)
    (hPad : ProtocolC.FriedmanBridge.CombStartupAndPaddingContract)
    (cd : ProtocolC.VerifiedReplay.CutDAG) (cap : ℕ)
    (hcheck : ProtocolC.VerifiedReplay.checkCutDAG cd = some (exists_u_I_vr, cap))
    (hcap : cap ≤ ProtocolC.VerifiedReplay.tower 1000) :
    ∃ (u : ℕ) (V : Finset (ℝ × ℝ)),
      ProtocolC.Tree3Def.HasValidTreeSeq 3 (u + 1) ∧
      V.card < u ∧
      (¬ HasProperColoring V 5) ∧
      HasProperColoring V 6 ∧
      (∀ p ∈ V, IsAlgebraicCoordBound p.1 u ∧ IsAlgebraicCoordBound p.2 u) := by
  obtain ⟨u, hseq, hu_sat⟩ := cutDAG_implies_valid_tree3_seq_witness hA2 hPad cd cap hcheck hcap
  obtain ⟨V, hVu, hnot5, h6, hcoords⟩ :=
    a1_decoder_sound u ((I_sat_arith_iff_I_sat u).mp hu_sat)
  exact ⟨u, V, hseq, hVu, hnot5, h6, hcoords⟩

/-! ## 3. Full 5-Module Assembly (`PC-1` + `PC-2` + `PC-3` + `PC-4` + `PC-5`) & Unconditional Soundness -/

/-- **Full 5-Module Assembly (`PC-1`..`PC-5`)**:
    Connects an acyclic `ReceiptComposition.ValidReceiptDAG` (`< tower 978`), a
    `VerifiedReplay.CutDAG` closing onto `exists_u_I_vr`, the Friedman `TREE3` extraction
    bridge, and the `A1Decoder` into a finite 6-chromatic unit-distance graph `V ⊂ (ℝ_alg)²`
    bounded strictly below `TREE3`. -/
theorem hadwiger_nelson_tree3_from_receipt_and_cut_dag
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract verifiedReplayRWSystem)
    (hPad : ProtocolC.FriedmanBridge.CombStartupAndPaddingContract)
    (G : ProtocolC.ReceiptComposition.ValidReceiptDAG)
    (i : ℕ) (hi : i < G.stages.length)
    (h978 : let r := ProtocolC.ReceiptComposition.dagReceipt G i hi
            ProtocolC.ReceiptComposition.oneSidedBound r.S r.C r.W
              < ProtocolC.ReceiptComposition.tower 978)
    (cd : ProtocolC.VerifiedReplay.CutDAG) (cap : ℕ)
    (hcheck : ProtocolC.VerifiedReplay.checkCutDAG cd = some (exists_u_I_vr, cap))
    (hcap_le : cap ≤ let d := (ProtocolC.ReceiptComposition.dag_composition_sound G i hi).deriv
                     ProtocolC.ReceiptComposition.oneSidedBound d.unshared d.maxCtx d.maxWidth) :
    ∃ (u : ℕ) (V : Finset (ℝ × ℝ)),
      u < TREE3 ∧
      V.card < u ∧
      V.card < TREE3 ∧
      (¬ HasProperColoring V 5) ∧
      HasProperColoring V 6 ∧
      (∀ p ∈ V,
        IsAlgebraicCoordBound p.1 u ∧ IsAlgebraicCoordBound p.2 u ∧
        IsAlgebraicCoordBound p.1 TREE3 ∧ IsAlgebraicCoordBound p.2 TREE3) := by
  obtain ⟨u, hu_lt, hu_sat⟩ :=
    receiptDAG_and_cutDAG_implies_witness_lt_TREE3 hA2 hPad G i hi h978 cd cap hcheck hcap_le
  obtain ⟨V, hVu, hVT, hnot5, h6, hcoords⟩ :=
    witness_lt_TREE3_implies_six_chromatic_graph hu_lt hu_sat
  exact ⟨u, V, hu_lt, hVu, hVT, hnot5, h6, hcoords⟩

/-- **Unconditional Soundness (ZERO Custom Axioms — not even Kruskal or Friedman)**:
    Any `VerifiedReplay.CutDAG` accepted by `checkCutDAG` closing onto `exists_u_I_vr`
    unconditionally yields a finite 6-chromatic unit-distance graph `V ⊂ (ℝ_alg)²` with
    explicit witness bound `u` on vertex count, algebraic degree, and primitive minimal-polynomial
    height. -/
theorem hadwiger_nelson_unconditional_from_verified_cut_dag
    (cd : ProtocolC.VerifiedReplay.CutDAG) (cap : ℕ)
    (hcheck : ProtocolC.VerifiedReplay.checkCutDAG cd = some (exists_u_I_vr, cap)) :
    ∃ (u : ℕ) (V : Finset (ℝ × ℝ)),
      V.card < u ∧
      (¬ HasProperColoring V 5) ∧
      HasProperColoring V 6 ∧
      (∀ p ∈ V, IsAlgebraicCoordBound p.1 u ∧ IsAlgebraicCoordBound p.2 u) := by
  obtain ⟨u, hu_sat⟩ := cutDAG_exists_u_I_implies_arith cd cap hcheck
  obtain ⟨V, hVu, hnot5, h6, hcoords⟩ :=
    a1_decoder_sound u ((I_sat_arith_iff_I_sat u).mp hu_sat)
  exact ⟨u, V, hVu, hnot5, h6, hcoords⟩

end ProtocolC.MainTheorem
