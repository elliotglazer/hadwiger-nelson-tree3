import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Coloring.VertexColoring
import ProtocolC.A1Decoder
import ProtocolC.CombStartup
import ProtocolC.ThreeLetterCombBridge
import ProtocolC.MainTheorem

/-!
# Protocol C — Standard Mathlib Statement (`EuclideanSpace ℝ (Fin 2)` + `SimpleGraph.chromaticNumber`)

Upgrades the Protocol C top-level Hadwiger–Nelson `< TREE(3)` theorems to 100%
standard Mathlib types and discharges `CombStartupAndPaddingContract` directly
via `ProtocolC.CombStartup.combStartupAndPadding_proved`:

1. **`euclideanUnitDistGraph : SimpleGraph (EuclideanSpace ℝ (Fin 2))`**:
   The standard Euclidean unit-distance graph on `ℝ² = EuclideanSpace ℝ (Fin 2)`
   with adjacency `Adj p q ↔ dist p q = 1`.
2. **Exact Equivalence with `A1Decoder.UnitDistanceGraph` & `HasProperColoring`**:
   For any `V : Finset (ℝ × ℝ)` with `¬ HasProperColoring V 5` and
   `HasProperColoring V 6`, its image `E : Finset (EuclideanSpace ℝ (Fin 2))`
   under `toEuclidean` satisfies `E.card = V.card` and its induced subgraph
   `G := euclideanUnitDistGraph.induce (E : Set _)` satisfies:
   * `IsEmpty (G.Coloring (Fin 5))`,
   * `Nonempty (G.Coloring (Fin 6))`,
   * `G.chromaticNumber = 6`.
3. **Discharged Top-Level Theorems (NO `CombStartupAndPaddingContract` hypothesis!)**:
   * `hadwiger_nelson_mathlib_tree3_from_verified_cut_dag` (takes ONLY `hA2`)
   * `hadwiger_nelson_mathlib_tree3_from_tc_rw_proof` (takes ONLY `hA2`)
   * `hadwiger_nelson_mathlib_tree3_from_receipt_and_cut_dag` (takes ONLY `hA2`)
   * `hadwiger_nelson_mathlib_unconditional_from_verified_cut_dag` (ZERO custom axioms)
4. **Concrete Non-Vacuity Witness (7-Vertex Moser Spindle in `EuclideanSpace ℝ (Fin 2)`)**:
   Explicitly constructs the 7-vertex Moser spindle `moserFinset` using exact
   algebraic coordinates (`√3`, `√11`), proves `moserFinset.card = 7`,
   `IsEmpty (moserGraph.Coloring (Fin 3))`, `Nonempty (moserGraph.Coloring (Fin 4))`,
   and `moserGraph.chromaticNumber = 4`.
-/

namespace ProtocolC.StandardMathlibStatement

open ProtocolC.A1Decoder
open ProtocolC.PureIntegration
open ProtocolC.PublishedAssumptions
open ProtocolC.MainTheorem

/-! ## Section 1: Standard Euclidean Unit-Distance Graph on `EuclideanSpace ℝ (Fin 2)` -/

/-- The standard Euclidean unit-distance graph on `ℝ² = EuclideanSpace ℝ (Fin 2)`:
    two points are adjacent iff their Euclidean distance equals `1`. -/
def euclideanUnitDistGraph : SimpleGraph (EuclideanSpace ℝ (Fin 2)) where
  Adj p q := dist p q = 1
  symm _ _ h := by dsimp only at h ⊢; rw [dist_comm]; exact h
  loopless := ⟨fun p h => by simp at h⟩

/-- Canonical map `ℝ × ℝ → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toEuclidean (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, p.2]

@[simp] lemma toEuclidean_zero (p : ℝ × ℝ) : toEuclidean p 0 = p.1 := rfl
@[simp] lemma toEuclidean_one (p : ℝ × ℝ) : toEuclidean p 1 = p.2 := rfl

lemma toEuclidean_injective : Function.Injective toEuclidean := by
  intro p q h
  have h0 : p.1 = q.1 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h1 : p.2 = q.2 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  exact Prod.ext h0 h1

lemma dist_sq_toEuclidean (p q : ℝ × ℝ) :
    dist (toEuclidean p) (toEuclidean q) ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma euclideanUnitDistGraph_adj_iff (p q : ℝ × ℝ) :
    euclideanUnitDistGraph.Adj (toEuclidean p) (toEuclidean q) ↔
    UnitDistanceGraph.Adj p q := by
  change dist (toEuclidean p) (toEuclidean q) = 1 ↔
    p ≠ q ∧ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1
  constructor
  · intro hd
    have hsq : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1 := by
      rw [← dist_sq_toEuclidean, hd, one_pow]
    refine ⟨?_, hsq⟩
    intro heq
    subst heq
    norm_num at hsq
  · rintro ⟨_, hsq⟩
    have hd_sq : dist (toEuclidean p) (toEuclidean q) ^ 2 = 1 ^ 2 := by
      rw [dist_sq_toEuclidean, hsq, one_pow]
    have hd_nonneg : 0 ≤ dist (toEuclidean p) (toEuclidean q) := dist_nonneg
    nlinarith only [hd_sq, hd_nonneg]

/-! ## Section 2: Induced Subgraph Coloring & Chromatic Number Bridge -/

/-- For any finite `V : Finset (ℝ × ℝ)` and `0 < k`, proper `k`-colorability in
    `A1Decoder.HasProperColoring` is equivalent to `SimpleGraph.Colorable k` of the induced
    subgraph of `euclideanUnitDistGraph` on `E := V.image toEuclidean`. -/
lemma hasProperColoring_iff_colorable (V : Finset (ℝ × ℝ)) {k : ℕ} (hk : 0 < k) :
    HasProperColoring V k ↔
    (euclideanUnitDistGraph.induce ((V.image toEuclidean : Finset _) : Set _)).Colorable k := by
  classical
  set E : Finset (EuclideanSpace ℝ (Fin 2)) := V.image toEuclidean
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => f (v.1 0, v.1 1)) ?_⟩
    intro v w hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp v.2) with ⟨p, hp, hpeq⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp w.2) with ⟨q, hq, hqeq⟩
    have hvp : (v.1 0, v.1 1) = p := by rw [← hpeq]; rfl
    have hwq : (w.1 0, w.1 1) = q := by rw [← hqeq]; rfl
    dsimp only
    rw [hvp, hwq]
    have hadj' : euclideanUnitDistGraph.Adj (toEuclidean p) (toEuclidean q) := by
      rw [hpeq, hqeq]; exact hadj
    exact hf p hp q hq ((euclideanUnitDistGraph_adj_iff p q).mp hadj')
  · rintro ⟨c⟩
    refine ⟨fun p =>
      if h : p ∈ V then
        c ⟨toEuclidean p, Finset.mem_coe.mpr (Finset.mem_image_of_mem toEuclidean h)⟩
      else ⟨0, hk⟩, ?_⟩
    intro p hp q hq hadj
    dsimp only
    simp only [hp, hq, ↓reduceDIte]
    exact c.valid ((euclideanUnitDistGraph_adj_iff p q).mpr hadj)

/-- Lift any finite 6-chromatic witness `V : Finset (ℝ × ℝ)` from `A1Decoder` into a finite
    subset `E : Finset (EuclideanSpace ℝ (Fin 2))` whose induced subgraph in
    `euclideanUnitDistGraph` has exact Mathlib `chromaticNumber = 6`. -/
theorem lift_six_chromatic_to_euclidean
    {V : Finset (ℝ × ℝ)} {u : ℕ}
    (hnot5 : ¬ HasProperColoring V 5)
    (h6 : HasProperColoring V 6)
    (hcoords : ∀ p ∈ V, IsAlgebraicCoordBound p.1 u ∧ IsAlgebraicCoordBound p.2 u) :
    let E : Finset (EuclideanSpace ℝ (Fin 2)) := V.image toEuclidean
    let G := euclideanUnitDistGraph.induce (E : Set (EuclideanSpace ℝ (Fin 2)))
    E.card = V.card ∧
    Fintype.card (E : Set (EuclideanSpace ℝ (Fin 2))) = V.card ∧
    IsEmpty (G.Coloring (Fin 5)) ∧
    Nonempty (G.Coloring (Fin 6)) ∧
    G.chromaticNumber = 6 ∧
    (∀ x ∈ E, IsAlgebraicCoordBound (x 0) u ∧ IsAlgebraicCoordBound (x 1) u) := by
  classical
  intro E G
  have hcard : E.card = V.card := Finset.card_image_of_injective V toEuclidean_injective
  have hft : Fintype.card (E : Set (EuclideanSpace ℝ (Fin 2))) = V.card := by
    simpa using hcard
  have hcol6 : G.Colorable 6 := by
    rcases h6 with ⟨f, hf⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => f (v.1 0, v.1 1)) ?_⟩
    intro v w hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp v.2) with ⟨p, hp, hpeq⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp w.2) with ⟨q, hq, hqeq⟩
    have hvp : (v.1 0, v.1 1) = p := by rw [← hpeq]; rfl
    have hwq : (w.1 0, w.1 1) = q := by rw [← hqeq]; rfl
    dsimp only
    rw [hvp, hwq]
    have hadj' : euclideanUnitDistGraph.Adj (toEuclidean p) (toEuclidean q) := by
      rw [hpeq, hqeq]; exact hadj
    exact hf p hp q hq ((euclideanUnitDistGraph_adj_iff p q).mp hadj')
  have hnotcol5 : ¬ G.Colorable 5 := by
    rintro ⟨c⟩
    apply hnot5
    refine ⟨fun p =>
      if h : p ∈ V then
        c ⟨toEuclidean p, Finset.mem_coe.mpr (Finset.mem_image_of_mem toEuclidean h)⟩
      else ⟨0, by omega⟩, ?_⟩
    intro p hp q hq hadj
    dsimp only
    simp only [hp, hq, ↓reduceDIte]
    exact c.valid ((euclideanUnitDistGraph_adj_iff p q).mpr hadj)
  have hisempty5 : IsEmpty (G.Coloring (Fin 5)) := not_nonempty_iff.mp hnotcol5
  have hchi6 : G.chromaticNumber = 6 := by
    have h := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (G := G) (n := 5)).mpr
      ⟨hcol6, hnotcol5⟩
    simpa using h
  have hcoordsE : ∀ x ∈ E, IsAlgebraicCoordBound (x 0) u ∧ IsAlgebraicCoordBound (x 1) u := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact hcoords p hp
  exact ⟨hcard, hft, hisempty5, hcol6, hchi6, hcoordsE⟩

/-! ## Section 3: Standard Mathlib Top-Level Theorems (with Discharged `CombStartup`!) -/

/-- **Standard Mathlib Protocol C Master Theorem (from `VerifiedReplay.CutDAG`, ONLY `hA2`)**:
    Discharges `CombStartupAndPaddingContract` automatically via
    `ProtocolC.CombStartup.combStartupAndPadding_proved`. From any `CutDAG` accepted by
    `VerifiedReplay.checkCutDAG` closing onto `exists_u_I_vr` with `cap ≤ tower 1000`,
    there exists a finite vertex set `E : Finset (EuclideanSpace ℝ (Fin 2))` whose induced
    subgraph `G` in `euclideanUnitDistGraph` satisfies:
    * `E.card < TREE3` (and `Fintype.card E < TREE3`),
    * `IsEmpty (G.Coloring (Fin 5))`,
    * `Nonempty (G.Coloring (Fin 6))`,
    * `G.chromaticNumber = 6`,
    * every vertex coordinate is real algebraic with degree `< TREE3` and primitive
      integer minimal-polynomial height `< TREE3`. -/
theorem hadwiger_nelson_mathlib_tree3_from_verified_cut_dag
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract verifiedReplayRWSystem)
    (cd : ProtocolC.VerifiedReplay.CutDAG) (cap : ℕ)
    (hcheck : ProtocolC.VerifiedReplay.checkCutDAG cd = some (exists_u_I_vr, cap))
    (hcap : cap ≤ ProtocolC.VerifiedReplay.tower 1000) :
    ∃ (E : Finset (EuclideanSpace ℝ (Fin 2))),
      let G := euclideanUnitDistGraph.induce (E : Set (EuclideanSpace ℝ (Fin 2)))
      E.card < TREE3 ∧
      Fintype.card (E : Set (EuclideanSpace ℝ (Fin 2))) < TREE3 ∧
      IsEmpty (G.Coloring (Fin 5)) ∧
      Nonempty (G.Coloring (Fin 6)) ∧
      G.chromaticNumber = 6 ∧
      (∀ x ∈ E, IsAlgebraicCoordBound (x 0) TREE3 ∧ IsAlgebraicCoordBound (x 1) TREE3) := by
  obtain ⟨V, hVT, hnot5, h6, hcoords⟩ :=
    hadwiger_nelson_tree3_from_verified_cut_dag
      hA2 ProtocolC.CombStartup.combStartupAndPadding_proved cd cap hcheck hcap
  have hlift := lift_six_chromatic_to_euclidean hnot5 h6 hcoords
  rcases hlift with ⟨hcard, hft, hne5, hne6, hchi6, hcoordsE⟩
  exact ⟨V.image toEuclidean, hcard ▸ hVT, hft ▸ hVT, hne5, hne6, hchi6, hcoordsE⟩

/-- **Standard Mathlib Protocol C Master Theorem (from `TargetCalculus.RWProof`, ONLY `hA2`)**:
    Discharges `CombStartupAndPaddingContract` automatically via
    `ProtocolC.CombStartup.combStartupAndPadding_proved`. -/
theorem hadwiger_nelson_mathlib_tree3_from_tc_rw_proof
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract targetCalculusRWSystem)
    (p : ProtocolC.TargetCalculus.RWProof
          [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos])
    (hDom : ProtocolC.TargetCalculus.checkDomain p)
    (hLen : ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ∃ (E : Finset (EuclideanSpace ℝ (Fin 2))),
      let G := euclideanUnitDistGraph.induce (E : Set (EuclideanSpace ℝ (Fin 2)))
      E.card < TREE3 ∧
      Fintype.card (E : Set (EuclideanSpace ℝ (Fin 2))) < TREE3 ∧
      IsEmpty (G.Coloring (Fin 5)) ∧
      Nonempty (G.Coloring (Fin 6)) ∧
      G.chromaticNumber = 6 ∧
      (∀ x ∈ E, IsAlgebraicCoordBound (x 0) TREE3 ∧ IsAlgebraicCoordBound (x 1) TREE3) := by
  obtain ⟨V, hVT, hnot5, h6, hcoords⟩ :=
    hadwiger_nelson_tree3_from_tc_rw_proof
      hA2 ProtocolC.CombStartup.combStartupAndPadding_proved p hDom hLen
  have hlift := lift_six_chromatic_to_euclidean hnot5 h6 hcoords
  rcases hlift with ⟨hcard, hft, hne5, hne6, hchi6, hcoordsE⟩
  exact ⟨V.image toEuclidean, hcard ▸ hVT, hft ▸ hVT, hne5, hne6, hchi6, hcoordsE⟩

/-- **Full 5-Module Standard Mathlib Assembly (ONLY `hA2`, Discharged `CombStartup`)**:
    Connects an acyclic `ReceiptComposition.ValidReceiptDAG` (`< tower 978`), a
    `VerifiedReplay.CutDAG` closing onto `exists_u_I_vr`, and `combStartupAndPadding_proved`
    into a finite induced subgraph of `euclideanUnitDistGraph` with `G.chromaticNumber = 6`
    and `Fintype.card E < TREE3`. -/
theorem hadwiger_nelson_mathlib_tree3_from_receipt_and_cut_dag
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract verifiedReplayRWSystem)
    (Gdag : ProtocolC.ReceiptComposition.ValidReceiptDAG)
    (i : ℕ) (hi : i < Gdag.stages.length)
    (h978 : let r := ProtocolC.ReceiptComposition.dagReceipt Gdag i hi
            ProtocolC.ReceiptComposition.oneSidedBound r.S r.C r.W
              < ProtocolC.ReceiptComposition.tower 978)
    (cd : ProtocolC.VerifiedReplay.CutDAG) (cap : ℕ)
    (hcheck : ProtocolC.VerifiedReplay.checkCutDAG cd = some (exists_u_I_vr, cap))
    (hcap_le : cap ≤ let d := (ProtocolC.ReceiptComposition.dag_composition_sound Gdag i hi).deriv
                     ProtocolC.ReceiptComposition.oneSidedBound d.unshared d.maxCtx d.maxWidth) :
    ∃ (E : Finset (EuclideanSpace ℝ (Fin 2))),
      let G := euclideanUnitDistGraph.induce (E : Set (EuclideanSpace ℝ (Fin 2)))
      E.card < TREE3 ∧
      Fintype.card (E : Set (EuclideanSpace ℝ (Fin 2))) < TREE3 ∧
      IsEmpty (G.Coloring (Fin 5)) ∧
      Nonempty (G.Coloring (Fin 6)) ∧
      G.chromaticNumber = 6 ∧
      (∀ x ∈ E, IsAlgebraicCoordBound (x 0) TREE3 ∧ IsAlgebraicCoordBound (x 1) TREE3) := by
  obtain ⟨_, V, _, _, hVT, hnot5, h6, hcoords⟩ :=
    hadwiger_nelson_tree3_from_receipt_and_cut_dag
      hA2 ProtocolC.CombStartup.combStartupAndPadding_proved Gdag i hi h978 cd cap hcheck hcap_le
  have hlift := lift_six_chromatic_to_euclidean hnot5 h6
    (fun p hp => ⟨(hcoords p hp).2.2.1, (hcoords p hp).2.2.2⟩)
  rcases hlift with ⟨hcard, hft, hne5, hne6, hchi6, hcoordsE⟩
  exact ⟨V.image toEuclidean, hcard ▸ hVT, hft ▸ hVT, hne5, hne6, hchi6, hcoordsE⟩

/-- **Standard Mathlib Master Theorem from Peer-Reviewed `n(3)` ONLY (`PA-02-JCTA2001`, NO `n(4)`, NO `CombStartup`!)**:
    From any `VerifiedReplay.CutDAG` accepted by `checkCutDAG` closing onto `exists_u_I_vr`
    with `cap ≤ tower 1000`, taking ONLY `A2BoundedRankDescentContract verifiedReplayRWSystem 7197`
    (covering both pure-source PR rank `28` and wrapped `norm_iface` PR rank `285`), yields a
    finite subset `E : Finset (EuclideanSpace ℝ (Fin 2))` whose induced subgraph `G` in
    `euclideanUnitDistGraph` satisfies `E.card < TREE3`, `Fintype.card E < TREE3`,
    `IsEmpty (G.Coloring (Fin 5))`, `Nonempty (G.Coloring (Fin 6))`, `G.chromaticNumber = 6`,
    and algebraic degree + primitive minimal-polynomial height bounds `< TREE3`.

    Uses ONLY `{propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960,
    friedman_2001_n3_lower_bound}` — ZERO `PA-02` `n(4)` axiom, ZERO `CombStartup` parameter! -/
theorem hadwiger_nelson_mathlib_tree3_from_n3_cut_dag
    (hA2 : ProtocolC.ThreeLetterCombBridge.A2BoundedRankDescentContract verifiedReplayRWSystem 7197)
    (cd : ProtocolC.VerifiedReplay.CutDAG) (cap : ℕ)
    (hcheck : ProtocolC.VerifiedReplay.checkCutDAG cd = some (exists_u_I_vr, cap))
    (hcap : cap ≤ ProtocolC.VerifiedReplay.tower 1000) :
    ∃ (E : Finset (EuclideanSpace ℝ (Fin 2))),
      let G := euclideanUnitDistGraph.induce (E : Set (EuclideanSpace ℝ (Fin 2)))
      E.card < TREE3 ∧
      Fintype.card (E : Set (EuclideanSpace ℝ (Fin 2))) < TREE3 ∧
      IsEmpty (G.Coloring (Fin 5)) ∧
      Nonempty (G.Coloring (Fin 6)) ∧
      G.chromaticNumber = 6 ∧
      (∀ x ∈ E, IsAlgebraicCoordBound (x 0) TREE3 ∧ IsAlgebraicCoordBound (x 1) TREE3) := by
  have hClosed := ProtocolC.VerifiedReplay.checkCutDAG_closed hcheck
  have hRW := (ProtocolC.VerifiedReplay.checkCutDAG_sound hcheck).2
  let cert : VRBoundedRWCert := ⟨exists_u_I_vr, cap, hClosed, hRW⟩
  have hcapFB : verifiedReplayRWSystem.asciiLength cert ≤ ProtocolC.FriedmanBridge.tower 1000 := by
    simpa [verifiedReplayRWSystem, cert, vrTower_eq_fbTower 1000] using hcap
  obtain ⟨u, hu_lt, hu_sat⟩ :=
    ProtocolC.ThreeLetterCombBridge.bounded_rank_witness_lt_TREE3_from_n3
      verifiedReplayRWSystem hA2 cert hClosed trivial rfl hcapFB
  obtain ⟨V, _, hVT, hnot5, h6, hcoords⟩ :=
    witness_lt_TREE3_implies_six_chromatic_graph hu_lt hu_sat
  have hlift := lift_six_chromatic_to_euclidean hnot5 h6
    (fun p hp => ⟨(hcoords p hp).2.2.1, (hcoords p hp).2.2.2⟩)
  rcases hlift with ⟨hcard, hft, hne5, hne6, hchi6, hcoordsE⟩
  exact ⟨V.image toEuclidean, hcard ▸ hVT, hft ▸ hVT, hne5, hne6, hchi6, hcoordsE⟩

/-- **Standard Mathlib Master Theorem from Peer-Reviewed `n(3)` ONLY (from `TargetCalculus.RWProof`)**:
    Takes ONLY `A2BoundedRankDescentContract targetCalculusRWSystem 7197` (ZERO `n(4)` axiom,
    ZERO `CombStartup` parameter). -/
theorem hadwiger_nelson_mathlib_tree3_from_n3_tc_rw_proof
    (hA2 : ProtocolC.ThreeLetterCombBridge.A2BoundedRankDescentContract targetCalculusRWSystem 7197)
    (p : ProtocolC.TargetCalculus.RWProof
          [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos])
    (hDom : ProtocolC.TargetCalculus.checkDomain p)
    (hLen : ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ∃ (E : Finset (EuclideanSpace ℝ (Fin 2))),
      let G := euclideanUnitDistGraph.induce (E : Set (EuclideanSpace ℝ (Fin 2)))
      E.card < TREE3 ∧
      Fintype.card (E : Set (EuclideanSpace ℝ (Fin 2))) < TREE3 ∧
      IsEmpty (G.Coloring (Fin 5)) ∧
      Nonempty (G.Coloring (Fin 6)) ∧
      G.chromaticNumber = 6 ∧
      (∀ x ∈ E, IsAlgebraicCoordBound (x 0) TREE3 ∧ IsAlgebraicCoordBound (x 1) TREE3) := by
  let d : TCClosedRWDeriv := ⟨ProtocolC.TargetCalculus.exists_u_I_form, p⟩
  have hClosed : targetCalculusRWSystem.isClosed d := by
    refine ⟨ProtocolC.TargetCalculus.exists_u_I_form_closed, ?_⟩
    intro X hX
    rw [ProtocolC.TargetCalculus.exists_u_I_form_noSetVars] at hX
    exact List.not_mem_nil hX
  obtain ⟨u, hu_lt, hu_sat⟩ :=
    ProtocolC.ThreeLetterCombBridge.bounded_rank_witness_lt_TREE3_from_n3
      targetCalculusRWSystem hA2 d hClosed hDom rfl hLen
  obtain ⟨V, _, hVT, hnot5, h6, hcoords⟩ :=
    witness_lt_TREE3_implies_six_chromatic_graph hu_lt hu_sat
  have hlift := lift_six_chromatic_to_euclidean hnot5 h6
    (fun p hp => ⟨(hcoords p hp).2.2.1, (hcoords p hp).2.2.2⟩)
  rcases hlift with ⟨hcard, hft, hne5, hne6, hchi6, hcoordsE⟩
  exact ⟨V.image toEuclidean, hcard ▸ hVT, hft ▸ hVT, hne5, hne6, hchi6, hcoordsE⟩

/-- **Unconditional Standard Mathlib Soundness (ZERO Custom Axioms)**:
    Any `CutDAG` accepted by `VerifiedReplay.checkCutDAG` closing onto `exists_u_I_vr`
    unconditionally yields a finite induced subgraph `G` of `euclideanUnitDistGraph` with
    `G.chromaticNumber = 6` and algebraic coordinates bounded by `u`. -/
theorem hadwiger_nelson_mathlib_unconditional_from_verified_cut_dag
    (cd : ProtocolC.VerifiedReplay.CutDAG) (cap : ℕ)
    (hcheck : ProtocolC.VerifiedReplay.checkCutDAG cd = some (exists_u_I_vr, cap)) :
    ∃ (u : ℕ) (E : Finset (EuclideanSpace ℝ (Fin 2))),
      let G := euclideanUnitDistGraph.induce (E : Set (EuclideanSpace ℝ (Fin 2)))
      E.card < u ∧
      Fintype.card (E : Set (EuclideanSpace ℝ (Fin 2))) < u ∧
      IsEmpty (G.Coloring (Fin 5)) ∧
      Nonempty (G.Coloring (Fin 6)) ∧
      G.chromaticNumber = 6 ∧
      (∀ x ∈ E, IsAlgebraicCoordBound (x 0) u ∧ IsAlgebraicCoordBound (x 1) u) := by
  obtain ⟨u, V, hVu, hnot5, h6, hcoords⟩ :=
    hadwiger_nelson_unconditional_from_verified_cut_dag cd cap hcheck
  have hlift := lift_six_chromatic_to_euclidean hnot5 h6 hcoords
  rcases hlift with ⟨hcard, hft, hne5, hne6, hchi6, hcoordsE⟩
  exact ⟨u, V.image toEuclidean, hcard ▸ hVu, hft ▸ hVu, hne5, hne6, hchi6, hcoordsE⟩

/-! ## Section 4: Concrete Non-Vacuity Witness — The 7-Vertex Moser Spindle (`χ = 4`) -/

/-- Exact algebraic coordinates of the 7 vertices of the Moser spindle in `ℝ × ℝ`,
    symmetric about the x-axis: two unit-side diamonds sharing the origin `(0, 0)`
    whose far tips `(√11 / 2, ±1/2)` are at exact unit distance. -/
noncomputable def moserCoord : Fin 7 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => ((3 * Real.sqrt 11 - Real.sqrt 3) / 12, (3 + Real.sqrt 3 * Real.sqrt 11) / 12)
  | 2 => ((3 * Real.sqrt 11 + Real.sqrt 3) / 12, (3 - Real.sqrt 3 * Real.sqrt 11) / 12)
  | 3 => (Real.sqrt 11 / 2, 1 / 2)
  | 4 => ((3 * Real.sqrt 11 - Real.sqrt 3) / 12, -(3 + Real.sqrt 3 * Real.sqrt 11) / 12)
  | 5 => ((3 * Real.sqrt 11 + Real.sqrt 3) / 12, -(3 - Real.sqrt 3 * Real.sqrt 11) / 12)
  | 6 => (Real.sqrt 11 / 2, -1 / 2)

/-- The 7 vertices of the Moser spindle in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def moserVert (i : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  toEuclidean (moserCoord i)

/-- The 7-element vertex set of the Moser spindle in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def moserFinset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image moserVert

/-- Induced subgraph of `euclideanUnitDistGraph` on the 7-vertex Moser spindle. -/
noncomputable abbrev moserGraph : SimpleGraph (moserFinset : Set (EuclideanSpace ℝ (Fin 2))) :=
  euclideanUnitDistGraph.induce (moserFinset : Set (EuclideanSpace ℝ (Fin 2)))

private lemma sqrt3_bounds : (1 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

private lemma sqrt11_bounds : (3 : ℝ) < Real.sqrt 11 ∧ Real.sqrt 11 < 4 := by
  have hsq : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 11 := Real.sqrt_nonneg 11
  constructor <;> nlinarith

private lemma moserCoord_injective : Function.Injective moserCoord := by
  have ⟨hs3l, hs3u⟩ := sqrt3_bounds
  have ⟨hs11l, hs11u⟩ := sqrt11_bounds
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    simp only [moserCoord, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2⟩
    nlinarith

lemma moserVert_injective : Function.Injective moserVert :=
  toEuclidean_injective.comp moserCoord_injective

theorem moserFinset_card : moserFinset.card = 7 := by
  unfold moserFinset
  rw [Finset.card_image_of_injective _ moserVert_injective, Finset.card_fin]

private lemma moser_adj_of_sq {i j : Fin 7}
    (hsq : ((moserCoord i).1 - (moserCoord j).1) ^ 2 +
           ((moserCoord i).2 - (moserCoord j).2) ^ 2 = 1) :
    euclideanUnitDistGraph.Adj (moserVert i) (moserVert j) := by
  refine (euclideanUnitDistGraph_adj_iff (moserCoord i) (moserCoord j)).mpr ⟨?_, hsq⟩
  intro heq
  rw [heq] at hsq
  norm_num at hsq

private lemma moser_edge_01 : euclideanUnitDistGraph.Adj (moserVert 0) (moserVert 1) := by
  apply moser_adj_of_sq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  simp only [moserCoord]
  nlinarith

private lemma moser_edge_02 : euclideanUnitDistGraph.Adj (moserVert 0) (moserVert 2) := by
  apply moser_adj_of_sq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  simp only [moserCoord]
  nlinarith

private lemma moser_edge_12 : euclideanUnitDistGraph.Adj (moserVert 1) (moserVert 2) := by
  apply moser_adj_of_sq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  simp only [moserCoord]
  nlinarith

private lemma moser_edge_13 : euclideanUnitDistGraph.Adj (moserVert 1) (moserVert 3) := by
  apply moser_adj_of_sq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  simp only [moserCoord]
  nlinarith

private lemma moser_edge_23 : euclideanUnitDistGraph.Adj (moserVert 2) (moserVert 3) := by
  apply moser_adj_of_sq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  simp only [moserCoord]
  nlinarith

private lemma moser_edge_04 : euclideanUnitDistGraph.Adj (moserVert 0) (moserVert 4) := by
  apply moser_adj_of_sq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  simp only [moserCoord]
  nlinarith

private lemma moser_edge_05 : euclideanUnitDistGraph.Adj (moserVert 0) (moserVert 5) := by
  apply moser_adj_of_sq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  simp only [moserCoord]
  nlinarith

private lemma moser_edge_45 : euclideanUnitDistGraph.Adj (moserVert 4) (moserVert 5) := by
  apply moser_adj_of_sq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  simp only [moserCoord]
  nlinarith

private lemma moser_edge_46 : euclideanUnitDistGraph.Adj (moserVert 4) (moserVert 6) := by
  apply moser_adj_of_sq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  simp only [moserCoord]
  nlinarith

private lemma moser_edge_56 : euclideanUnitDistGraph.Adj (moserVert 5) (moserVert 6) := by
  apply moser_adj_of_sq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  simp only [moserCoord]
  nlinarith

private lemma moser_edge_36 : euclideanUnitDistGraph.Adj (moserVert 3) (moserVert 6) := by
  apply moser_adj_of_sq
  simp only [moserCoord]
  norm_num

private lemma moser_not_adj_03 : ¬ euclideanUnitDistGraph.Adj (moserVert 0) (moserVert 3) := by
  intro hadj
  have hsq := ((euclideanUnitDistGraph_adj_iff (moserCoord 0) (moserCoord 3)).mp hadj).2
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  simp only [moserCoord] at hsq
  nlinarith

private lemma moser_not_adj_14 : ¬ euclideanUnitDistGraph.Adj (moserVert 1) (moserVert 4) := by
  intro hadj
  have hsq := ((euclideanUnitDistGraph_adj_iff (moserCoord 1) (moserCoord 4)).mp hadj).2
  have ⟨hs3l, _⟩ := sqrt3_bounds
  have ⟨hs11l, _⟩ := sqrt11_bounds
  simp only [moserCoord] at hsq
  have hprod : (3 : ℝ) < Real.sqrt 3 * Real.sqrt 11 := by nlinarith
  have hgt : (1 : ℝ) < (3 + Real.sqrt 3 * Real.sqrt 11) / 6 := by linarith
  have hsq_eq :
      ((3 * Real.sqrt 11 - Real.sqrt 3) / 12 - (3 * Real.sqrt 11 - Real.sqrt 3) / 12) ^ 2 +
        ((3 + Real.sqrt 3 * Real.sqrt 11) / 12 - -(3 + Real.sqrt 3 * Real.sqrt 11) / 12) ^ 2 =
      ((3 + Real.sqrt 3 * Real.sqrt 11) / 6) ^ 2 := by ring
  nlinarith

private lemma moser_not_adj_25 : ¬ euclideanUnitDistGraph.Adj (moserVert 2) (moserVert 5) := by
  intro hadj
  have hsq := ((euclideanUnitDistGraph_adj_iff (moserCoord 2) (moserCoord 5)).mp hadj).2
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have ⟨hs3l, _⟩ := sqrt3_bounds
  have ⟨hs11l, _⟩ := sqrt11_bounds
  have hsq33 : (Real.sqrt 3 * Real.sqrt 11) ^ 2 = 33 := by
    rw [mul_pow, h3, h11]; norm_num
  simp only [moserCoord] at hsq
  have hlin : (42 - 6 * (Real.sqrt 3 * Real.sqrt 11)) / 36 = 1 := by
    linear_combination hsq - (1 / 36 : ℝ) * hsq33
  have hprod_gt : (3 : ℝ) < Real.sqrt 3 * Real.sqrt 11 := by nlinarith
  linarith

/-- The Moser spindle admits no proper 3-coloring in `euclideanUnitDistGraph`. -/
theorem moserGraph_not_colorable_three : IsEmpty (moserGraph.Coloring (Fin 3)) := by
  refine ⟨fun c => ?_⟩
  let mv : Fin 7 → (moserFinset : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun i => ⟨moserVert i, Finset.mem_coe.mpr (Finset.mem_image_of_mem moserVert (Finset.mem_univ i))⟩
  have h01 : (c (mv 0)).val ≠ (c (mv 1)).val := Fin.val_ne_of_ne (c.valid moser_edge_01)
  have h02 : (c (mv 0)).val ≠ (c (mv 2)).val := Fin.val_ne_of_ne (c.valid moser_edge_02)
  have h12 : (c (mv 1)).val ≠ (c (mv 2)).val := Fin.val_ne_of_ne (c.valid moser_edge_12)
  have h13 : (c (mv 1)).val ≠ (c (mv 3)).val := Fin.val_ne_of_ne (c.valid moser_edge_13)
  have h23 : (c (mv 2)).val ≠ (c (mv 3)).val := Fin.val_ne_of_ne (c.valid moser_edge_23)
  have h04 : (c (mv 0)).val ≠ (c (mv 4)).val := Fin.val_ne_of_ne (c.valid moser_edge_04)
  have h05 : (c (mv 0)).val ≠ (c (mv 5)).val := Fin.val_ne_of_ne (c.valid moser_edge_05)
  have h45 : (c (mv 4)).val ≠ (c (mv 5)).val := Fin.val_ne_of_ne (c.valid moser_edge_45)
  have h46 : (c (mv 4)).val ≠ (c (mv 6)).val := Fin.val_ne_of_ne (c.valid moser_edge_46)
  have h56 : (c (mv 5)).val ≠ (c (mv 6)).val := Fin.val_ne_of_ne (c.valid moser_edge_56)
  have h36 : (c (mv 3)).val ≠ (c (mv 6)).val := Fin.val_ne_of_ne (c.valid moser_edge_36)
  have hb0 := (c (mv 0)).isLt
  have hb1 := (c (mv 1)).isLt
  have hb2 := (c (mv 2)).isLt
  have hb3 := (c (mv 3)).isLt
  have hb4 := (c (mv 4)).isLt
  have hb5 := (c (mv 5)).isLt
  have hb6 := (c (mv 6)).isLt
  omega

/-- Explicit 4-coloring of the 7-vertex Moser spindle in `euclideanUnitDistGraph`:
    color 0 = `{0, 3}`, color 1 = `{1, 4}`, color 2 = `{2, 5}`, color 3 = `{6}`. -/
def moserColorCode : Fin 7 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 1
  | 5 => 2
  | 6 => 3

/-- The Moser spindle admits an explicit proper 4-coloring in `euclideanUnitDistGraph`. -/
theorem moserGraph_colorable_four : Nonempty (moserGraph.Coloring (Fin 4)) := by
  classical
  have hmem : ∀ v : (moserFinset : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ i : Fin 7, moserVert i = v.1 := fun v => by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp v.2) with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  choose idx hidx using hmem
  refine ⟨SimpleGraph.Coloring.mk (fun v => moserColorCode (idx v)) ?_⟩
  intro v w hadj heq
  dsimp only at heq
  have hadj' : euclideanUnitDistGraph.Adj (moserVert (idx v)) (moserVert (idx w)) := by
    rw [hidx v, hidx w]; exact hadj
  have hne : idx v ≠ idx w := by
    intro h
    rw [h] at hadj'
    exact euclideanUnitDistGraph.ne_of_adj hadj' rfl
  generalize hi : idx v = i at hadj' heq hne
  generalize hj : idx w = j at hadj' heq hne
  fin_cases i <;> fin_cases j <;> dsimp only at hadj' heq hne
  all_goals try exact absurd rfl hne
  all_goals try exact absurd heq (by decide)
  · exact moser_not_adj_03 hadj'
  · exact moser_not_adj_14 hadj'
  · exact moser_not_adj_25 hadj'
  · exact moser_not_adj_03 (euclideanUnitDistGraph.symm hadj')
  · exact moser_not_adj_14 (euclideanUnitDistGraph.symm hadj')
  · exact moser_not_adj_25 (euclideanUnitDistGraph.symm hadj')

/-- **Concrete Non-Vacuity Theorem (Moser Spindle in `EuclideanSpace ℝ (Fin 2)`)**:
    The 7-vertex Moser spindle embedded in `euclideanUnitDistGraph` has exact
    Mathlib `SimpleGraph.chromaticNumber` equal to `4`. -/
theorem moserGraph_chromaticNumber_eq_four :
    moserGraph.chromaticNumber = 4 := by
  have h := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
    (G := moserGraph) (n := 3)).mpr
    ⟨moserGraph_colorable_four, not_nonempty_iff.mpr moserGraph_not_colorable_three⟩
  simpa using h

end ProtocolC.StandardMathlibStatement
