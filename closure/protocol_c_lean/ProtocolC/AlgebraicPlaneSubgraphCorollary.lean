import ProtocolC.UnconditionalMathlibEndToEnd

/-!
# Protocol C — Bounded-Complexity Algebraic Subplane `A²` Chromatic Corollary

Formalizes the immediate corollary of `ProtocolC.UnconditionalMathlibEndToEnd`:
letting `A ⊂ ℝ` be the set of real algebraic numbers whose primitive integer minimal
polynomial `p ∈ ℤ[X]` (with positive leading coefficient) has both degree `< TREE(3)`
and maximum absolute coefficient `< TREE(3)`, the induced unit-distance subgraph on
`A² ⊂ EuclideanSpace ℝ (Fin 2)` has chromatic number `6` or `7`:

```
(algebraicBoundedUnitDistGraph TREE3).chromaticNumber = 6 ∨
(algebraicBoundedUnitDistGraph TREE3).chromaticNumber = 7
```

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, ZERO open contracts.
-/

namespace ProtocolC.AlgebraicPlaneSubgraphCorollary

open ProtocolC.A1Decoder
open ProtocolC.StandardMathlibStatement
open ProtocolC.HadwigerNelsonClassicalBounds
open ProtocolC.UnconditionalMathlibEndToEnd
open ProtocolC.TargetCalculus
open ProtocolC.CertifiedShardCompilation
open ProtocolC.Tree3Def
open ProtocolC.PublishedAssumptions

/-- The set `A_N ⊂ ℝ` of algebraic real numbers whose primitive integer minimal polynomial
    (with positive leading coefficient) has degree `< N` and height (`max |coeff|`) `< N`. -/
def algebraicBoundedReals (N : ℕ) : Set ℝ :=
  {z : ℝ | IsAlgebraicCoordBound z N}

/-- The product subplane `A_N² ⊂ EuclideanSpace ℝ (Fin 2)`. -/
def algebraicBoundedPlane (N : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) |
    x 0 ∈ algebraicBoundedReals N ∧ x 1 ∈ algebraicBoundedReals N}

/-- The unit-distance graph induced on `A_N² ⊂ ℝ²`. -/
def algebraicBoundedUnitDistGraph (N : ℕ) : SimpleGraph (algebraicBoundedPlane N) :=
  euclideanUnitDistGraph.induce (algebraicBoundedPlane N)

/-- Pure standard-axiom monotonicity lemma: if `S ⊆ ℝ²` contains a finite 6-chromatic
    induced unit-distance subgraph `E`, then the induced unit-distance subgraph on `S`
    has chromatic number `6` or `7`. -/
theorem induced_six_chromatic_subset_implies_chromatic_6_or_7
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2)))
    (hsub : ∀ x ∈ E, x ∈ S)
    (hchi6 : (euclideanUnitDistGraph.induce (E : Set (EuclideanSpace ℝ (Fin 2)))).chromaticNumber = 6) :
    6 ≤ (euclideanUnitDistGraph.induce S).chromaticNumber ∧
    (euclideanUnitDistGraph.induce S).chromaticNumber ≤ 7 ∧
    ((euclideanUnitDistGraph.induce S).chromaticNumber = 6 ∨
     (euclideanUnitDistGraph.induce S).chromaticNumber = 7) := by
  have hge6 : (6 : ENat) ≤ (euclideanUnitDistGraph.induce S).chromaticNumber := by
    by_contra hlt
    have hle5 : (euclideanUnitDistGraph.induce S).chromaticNumber ≤ (5 : ENat) := by
      have hlt6 : (euclideanUnitDistGraph.induce S).chromaticNumber < (6 : ENat) :=
        lt_of_not_ge hlt
      exact Order.le_of_lt_add_one (by simpa using hlt6)
    rcases SimpleGraph.chromaticNumber_le_iff_colorable.mp hle5 with ⟨col⟩
    have hcolE :
        (euclideanUnitDistGraph.induce (E : Set (EuclideanSpace ℝ (Fin 2)))).Colorable 5 :=
      ⟨SimpleGraph.Coloring.mk
        (fun v => col ⟨v.1, hsub v.1 (Finset.mem_coe.mp v.2)⟩)
        (fun hadj => col.valid hadj)⟩
    have hle5E := SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcolE
    rw [hchi6] at hle5E
    norm_num at hle5E
  have hle7 : (euclideanUnitDistGraph.induce S).chromaticNumber ≤ (7 : ENat) := by
    rcases SimpleGraph.chromaticNumber_le_iff_colorable.mp
        euclideanUnitDistGraph_chromatic_le_seven with ⟨col7⟩
    have hcolS : (euclideanUnitDistGraph.induce S).Colorable 7 :=
      ⟨SimpleGraph.Coloring.mk (fun v => col7 v.1) (fun hadj => col7.valid hadj)⟩
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcolS
  have h6or7 :
      (euclideanUnitDistGraph.induce S).chromaticNumber = 6 ∨
      (euclideanUnitDistGraph.induce S).chromaticNumber = 7 := by
    cases h : (euclideanUnitDistGraph.induce S).chromaticNumber with
    | top =>
        rw [h] at hle7
        exact absurd hle7 (by decide)
    | coe n =>
        rw [h] at hge6 hle7
        have hn6 : 6 ≤ n := by exact_mod_cast hge6
        have hn7 : n ≤ 7 := by exact_mod_cast hle7
        have hcases : n = 6 ∨ n = 7 := by omega
        rcases hcases with rfl | rfl
        · left; rfl
        · right; rfl
  exact ⟨hge6, hle7, h6or7⟩

/-- **Zero-Contract Corollary (`TargetCalculus.RWProof → χ(A²) ∈ {6, 7}`):**
    For `A = {z ∈ ℝ | deg(p_min) < TREE(3) ∧ ht(p_min) < TREE(3)}`, any closed
    `checkDomain`-passing `RWProof` of `exists_u_I_form` with `rwLen ≤ tower 1000`
    implies `(algebraicBoundedUnitDistGraph TREE3).chromaticNumber = 6 ∨ = 7`. -/
theorem unconditional_rwProof_to_algebraicPlaneSubgraph_chromatic_6_or_7
    (p : ProtocolC.TargetCalculus.RWProof
          [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos])
    (hDom : ProtocolC.TargetCalculus.checkDomain p)
    (hLen : ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000) :
    6 ≤ (algebraicBoundedUnitDistGraph TREE3).chromaticNumber ∧
    (algebraicBoundedUnitDistGraph TREE3).chromaticNumber ≤ 7 ∧
    ((algebraicBoundedUnitDistGraph TREE3).chromaticNumber = 6 ∨
     (algebraicBoundedUnitDistGraph TREE3).chromaticNumber = 7) := by
  obtain ⟨_, _, _, _, u, _, _, _, E, _, _, _, _, _, _, _, hchi6, hcoords⟩ :=
    unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3 p hDom hLen
  exact induced_six_chromatic_subset_implies_chromatic_6_or_7
    (algebraicBoundedPlane TREE3) E
    (fun x hx => ⟨(hcoords x hx).2.2.1, (hcoords x hx).2.2.2⟩)
    hchi6

/-- **Zero-Contract Corollary (`VerifiedReplay.CutDAG → χ(A²) ∈ {6, 7}`):**
    Same bounded-complexity algebraic subplane corollary from any certified `CutDAG`. -/
theorem unconditional_verifiedCutDAG_to_algebraicPlaneSubgraph_chromatic_6_or_7
    (dag : ProtocolC.VerifiedReplay.CutDAG)
    (target : ProtocolC.VerifiedReplay.Formula)
    (totalCap : ℕ)
    (hA : analyzeCutDAG dag = some (target, totalCap))
    (hTarget : ProtocolC.NatDedToRWCompiler.vrFormToTC target = exists_u_I_form)
    (hCap : totalCap ≤ ProtocolC.ReceiptComposition.tower 1000) :
    6 ≤ (algebraicBoundedUnitDistGraph TREE3).chromaticNumber ∧
    (algebraicBoundedUnitDistGraph TREE3).chromaticNumber ≤ 7 ∧
    ((algebraicBoundedUnitDistGraph TREE3).chromaticNumber = 6 ∨
     (algebraicBoundedUnitDistGraph TREE3).chromaticNumber = 7) := by
  obtain ⟨_, _, _, _, u, _, _, _, E, _, _, _, _, _, _, _, hchi6, hcoords⟩ :=
    unconditional_verifiedCutDAG_to_hadwiger_nelson_ge_six_and_tree3
      dag target totalCap hA hTarget hCap
  exact induced_six_chromatic_subset_implies_chromatic_6_or_7
    (algebraicBoundedPlane TREE3) E
    (fun x hx => ⟨(hcoords x hx).2.2.1, (hcoords x hx).2.2.2⟩)
    hchi6

end ProtocolC.AlgebraicPlaneSubgraphCorollary
