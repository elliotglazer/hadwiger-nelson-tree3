import ProtocolC.StandardMathlibStatement
import ProtocolC.HadwigerNelsonClassicalBounds
import ProtocolC.WKLAndFiniteColoring
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Protocol C — De Bruijn–Erdős Plane Compactness & Vertex-Minimal Critical Subgraphs

Bridges `WKLAndFiniteColoring` (Weak König's Lemma / countable compactness),
`HadwigerNelsonClassicalBounds` (Isbell's 7-coloring), and vertex-minimal `(k+1)`-critical
subgraph extraction directly onto Mathlib's `euclideanUnitDistGraph` on
`EuclideanSpace ℝ (Fin 2)` with ZERO `sorry`, ZERO `native_decide`, and ONLY the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`:

1. **Finite Subgraph Monotonicity & Upper Bound on `euclideanUnitDistGraph`:**
   * `finite_induced_chromatic_le_plane`
   * `finite_induced_chromatic_le_seven`
   * `induced_chromatic_ge_of_not_colorable`
   * `plane_chromatic_ge_of_finite_not_colorable`
2. **Countable Plane Subgraph De Bruijn–Erdős Compactness (`WKLAndFiniteColoring` → Mathlib):**
   * `countableUnitGraph`
   * `countable_plane_compactness`
   * `countable_plane_not_colorable_finite_witness`
3. **Vertex-Minimal `(k+1)`-Critical Unit-Distance Subgraph Extraction (`A1` Theorem 1.2):**
   * `unitDeg`
   * `exists_vertex_minimal_critical_unit_subgraph` (exact `chromaticNumber = k + 1`,
     vertex-minimality, `min deg ≥ k`, `V₀.card ≥ k + 1`)
   * `sum_unitDeg_ge_of_min_deg` & `twice_edgeFinset_card_ge_of_min_deg`
4. **Consequence for `k = 5` (6-Chromatic Minimal Witness):**
   * `minimal_six_chromatic_unit_subgraph_properties` (`chromaticNumber = 6`,
     `min deg ≥ 5`, `V₀.card ≥ 6`, `5 * V₀.card ≤ 2 * G₀.edgeFinset.card`)
-/

namespace ProtocolC.DeBruijnErdosPlaneCompactness

open ProtocolC.StandardMathlibStatement
open ProtocolC.E11GeometricFoundations
open ProtocolC.HadwigerNelsonClassicalBounds

/-! ## Section 1: Finite Subgraph Monotonicity & Upper Bound on `euclideanUnitDistGraph` -/

/-- For every finite point set `V ⊆ ℝ²`, the induced unit-distance subgraph chromatic number
    is bounded above by the whole-plane chromatic number `χ(ℝ²)`. -/
theorem finite_induced_chromatic_le_plane (V : Finset (EuclideanSpace ℝ (Fin 2))) :
    (euclideanUnitDistGraph.induce (V : Set (EuclideanSpace ℝ (Fin 2)))).chromaticNumber ≤
      euclideanUnitDistGraph.chromaticNumber :=
  chromaticNumber_induce_le_plane (V : Set (EuclideanSpace ℝ (Fin 2)))

/-- For every finite point set `V ⊆ ℝ²`, the induced unit-distance subgraph has
    `chromaticNumber ≤ 7` (via Isbell's 7-coloring of the plane). -/
theorem finite_induced_chromatic_le_seven (V : Finset (EuclideanSpace ℝ (Fin 2))) :
    (euclideanUnitDistGraph.induce (V : Set (EuclideanSpace ℝ (Fin 2)))).chromaticNumber ≤
      (7 : ENat) :=
  le_trans (finite_induced_chromatic_le_plane V) euclideanUnitDistGraph_chromatic_le_seven

/-- General chromatic lower bound: any simple graph with no `k`-coloring has
    `chromaticNumber ≥ k + 1`. -/
theorem chromaticNumber_ge_succ_of_isEmpty {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (h : IsEmpty (G.Coloring (Fin k))) :
    ((k + 1 : ℕ) : ENat) ≤ G.chromaticNumber := by
  by_contra hlt
  push Not at hlt
  have hle : G.chromaticNumber ≤ (k : ENat) := by
    cases hchi : G.chromaticNumber with
    | top =>
      rw [hchi] at hlt
      exact absurd hlt (not_lt_of_ge le_top)
    | coe m =>
      rw [hchi] at hlt
      have hm : m < k + 1 := by exact_mod_cast hlt
      have hmle : m ≤ k := Nat.le_of_lt_succ hm
      exact_mod_cast hmle
  have hcol : Nonempty (G.Coloring (Fin k)) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
  exact (not_nonempty_iff.mpr h) hcol

/-- If a finite planar point set `V` induces a unit-distance graph with no `k`-coloring,
    then the whole Euclidean plane satisfies `k + 1 ≤ χ(ℝ²)`. -/
theorem plane_chromatic_ge_of_finite_not_colorable
    {V : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (h : IsEmpty ((euclideanUnitDistGraph.induce (V : Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k))) :
    ((k + 1 : ℕ) : ENat) ≤ euclideanUnitDistGraph.chromaticNumber :=
  le_trans (chromaticNumber_ge_succ_of_isEmpty _ k h) (finite_induced_chromatic_le_plane V)

/-! ## Section 2: Countable Plane Subgraph De Bruijn–Erdős Compactness (`WKL` → Mathlib) -/

/-- Pullback of `euclideanUnitDistGraph` along an arbitrary countable enumeration
    `f : ℕ → EuclideanSpace ℝ (Fin 2)` as a `WKLAndFiniteColoring.CountableGraph`. -/
def countableUnitGraph (f : ℕ → EuclideanSpace ℝ (Fin 2)) :
    ProtocolC.WKLAndFiniteColoring.CountableGraph where
  adj i j := dist (f i) (f j) = 1
  symm h := by rwa [dist_comm]
  irrefl i h := by
    rw [dist_self] at h
    norm_num at h

/-- **Countable Plane De Bruijn–Erdős Compactness (`WKLAndFiniteColoring` → Mathlib):**
    For any countable enumeration `f : ℕ → ℝ²`, if every finite prefix image
    `Finset.image f (Finset.range N)` admits a proper `k`-coloring in `euclideanUnitDistGraph`,
    then the entire countable set `Set.range f` admits a proper `k`-coloring. -/
theorem countable_plane_compactness (f : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (hfin : ∀ N : ℕ,
      Nonempty ((euclideanUnitDistGraph.induce
        ((Finset.image f (Finset.range N) : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k))) :
    Nonempty ((euclideanUnitDistGraph.induce (Set.range f)).Coloring (Fin k)) := by
  have hpref : ∀ N : ℕ,
      ProtocolC.WKLAndFiniteColoring.IsColorableOn (countableUnitGraph f) k N := by
    intro N
    rcases hfin N with ⟨col⟩
    refine ⟨fun i => col ⟨f i.val, Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩)⟩, ?_⟩
    intro i j hadj
    exact col.valid hadj
  rcases ProtocolC.WKLAndFiniteColoring.de_bruijn_erdos_countable
      (countableUnitGraph f) k hpref with ⟨c, hc⟩
  let idx : (Set.range f) → ℕ := fun x => Classical.choose x.2
  have hidx : ∀ x : Set.range f, f (idx x) = x.1 := fun x => Classical.choose_spec x.2
  refine ⟨SimpleGraph.Coloring.mk (fun x => c (idx x)) ?_⟩
  intro x y hadj
  have hG : (countableUnitGraph f).adj (idx x) (idx y) := by
    change dist (f (idx x)) (f (idx y)) = 1
    rw [hidx x, hidx y]
    exact hadj
  exact hc (idx x) (idx y) hG

/-- **Finite Non-`k`-Colorable Prefix Witness Extraction:**
    If `Set.range f` admits no `k`-coloring in `euclideanUnitDistGraph`, then there exists
    `N : ℕ` such that `V := Finset.image f (Finset.range N)` has `V.card ≤ N` and admits
    no `k`-coloring in `euclideanUnitDistGraph`. -/
theorem countable_plane_not_colorable_finite_witness (f : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (hnot : IsEmpty ((euclideanUnitDistGraph.induce (Set.range f)).Coloring (Fin k))) :
    ∃ N : ℕ,
      let V := Finset.image f (Finset.range N)
      IsEmpty ((euclideanUnitDistGraph.induce (V : Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k)) ∧
        V.card ≤ N := by
  by_contra hno
  push Not at hno
  have hfin : ∀ N : ℕ,
      Nonempty ((euclideanUnitDistGraph.induce
        ((Finset.image f (Finset.range N) : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k)) := by
    intro N
    have hcard : (Finset.image f (Finset.range N)).card ≤ N := by
      calc
        (Finset.image f (Finset.range N)).card ≤ (Finset.range N).card := Finset.card_image_le
        _ = N := Finset.card_range N
    have hne := hno N
    by_contra hnotN
    have hemp : IsEmpty ((euclideanUnitDistGraph.induce
        ((Finset.image f (Finset.range N) : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k)) :=
      not_nonempty_iff.mp hnotN
    exact hne ⟨hemp, hcard⟩
  exact (not_nonempty_iff.mpr hnot) (countable_plane_compactness f k hfin)

/-! ## Section 3: Vertex-Minimal `(k+1)`-Critical Unit-Distance Subgraph Extraction (`A1` Theorem 1.2) -/

/-- Unit-distance neighborhood of a point `v` inside a finite point set `V ⊆ ℝ²`. -/
noncomputable def unitNeighbors (V : Finset (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  letI := Classical.decPred (fun w : EuclideanSpace ℝ (Fin 2) => dist v w = 1)
  V.filter (fun w => dist v w = 1)

lemma mem_unitNeighbors {V : Finset (EuclideanSpace ℝ (Fin 2))}
    {v w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ unitNeighbors V v ↔ w ∈ V ∧ dist v w = 1 := by
  unfold unitNeighbors
  simp only [Finset.mem_filter]

/-- Unit-distance degree of a point `v` inside a finite point set `V ⊆ ℝ²`. -/
noncomputable def unitDeg (V : Finset (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  (unitNeighbors V v).card

private lemma exists_vertex_minimal_subset (k : ℕ) :
    ∀ (n : ℕ) (V : Finset (EuclideanSpace ℝ (Fin 2))),
      V.card = n →
      IsEmpty ((euclideanUnitDistGraph.induce (V : Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k)) →
      ∃ V₀ ⊆ V,
        IsEmpty ((euclideanUnitDistGraph.induce (V₀ : Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k)) ∧
        (∀ v ∈ V₀,
          Nonempty ((euclideanUnitDistGraph.induce
            ((V₀.erase v : Finset (EuclideanSpace ℝ (Fin 2))) :
              Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k))) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V hcard hV
    by_cases hmin : ∀ v ∈ V,
        Nonempty ((euclideanUnitDistGraph.induce
          ((V.erase v : Finset (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k))
    · exact ⟨V, Finset.Subset.refl V, hV, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨v, hv, hnotv⟩
      have hlt : (V.erase v).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hv
      rcases ih (V.erase v).card hlt (V.erase v) rfl hnotv with ⟨V₀, hsub, hV₀, hmin₀⟩
      exact ⟨V₀, Finset.Subset.trans hsub (Finset.erase_subset v V), hV₀, hmin₀⟩

private lemma vertex_minimal_nonempty {V₀ : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (hV₀ : IsEmpty ((euclideanUnitDistGraph.induce (V₀ : Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k))) :
    V₀.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  have hcol : Nonempty ((euclideanUnitDistGraph.induce
      ((∅ : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k)) := by
    refine ⟨SimpleGraph.Coloring.mk (fun x => False.elim (by simpa using x.2)) ?_⟩
    intro x
    exact False.elim (by simpa using x.2)
  exact (not_nonempty_iff.mpr hV₀) hcol

private lemma vertex_minimal_colorable_succ {V₀ : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (hV₀ : IsEmpty ((euclideanUnitDistGraph.induce (V₀ : Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k)))
    (hmin : ∀ v ∈ V₀,
      Nonempty ((euclideanUnitDistGraph.induce
        ((V₀.erase v : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k))) :
    Nonempty ((euclideanUnitDistGraph.induce
      (V₀ : Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin (k + 1))) := by
  classical
  rcases vertex_minimal_nonempty hV₀ with ⟨v₀, hv₀⟩
  rcases hmin v₀ hv₀ with ⟨col⟩
  refine ⟨SimpleGraph.Coloring.mk
    (fun x =>
      if hx : x.1 = v₀ then ⟨k, Nat.lt_succ_self k⟩
      else
        let c := col ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx, Finset.mem_coe.mp x.2⟩)⟩
        ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩)
    ?_⟩
  intro x y hadj
  have hxy_ne : x.1 ≠ y.1 := by
    intro heq
    have hdist : dist x.1 y.1 = 1 := hadj
    rw [heq, dist_self] at hdist
    norm_num at hdist
  by_cases hx : x.1 = v₀
  · have hy : y.1 ≠ v₀ := fun h => hxy_ne (hx.trans h.symm)
    simp only [dif_pos hx, dif_neg hy]
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hlt := (col ⟨y.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hy, Finset.mem_coe.mp y.2⟩)⟩).isLt
    omega
  · by_cases hy : y.1 = v₀
    · simp only [dif_neg hx, dif_pos hy]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have hlt := (col ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx, Finset.mem_coe.mp x.2⟩)⟩).isLt
      omega
    · simp only [dif_neg hx, dif_neg hy]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      let x' : ((V₀.erase v₀ : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) :=
        ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx, Finset.mem_coe.mp x.2⟩)⟩
      let y' : ((V₀.erase v₀ : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) :=
        ⟨y.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hy, Finset.mem_coe.mp y.2⟩)⟩
      exact col.valid (v := x') (w := y') hadj (Fin.ext hval)

private lemma vertex_minimal_min_deg {V₀ : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (hV₀ : IsEmpty ((euclideanUnitDistGraph.induce (V₀ : Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k)))
    (hmin : ∀ v ∈ V₀,
      Nonempty ((euclideanUnitDistGraph.induce
        ((V₀.erase v : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k))) :
    ∀ v ∈ V₀, k ≤ unitDeg V₀ v := by
  classical
  intro v hv
  by_contra hlt
  push Not at hlt
  rcases hmin v hv with ⟨col⟩
  let Nv : Finset (EuclideanSpace ℝ (Fin 2)) := unitNeighbors V₀ v
  have hNv_card : Nv.card < k := hlt
  have hNv_sub : ∀ w ∈ Nv, w ∈ V₀.erase v := by
    intro w hw
    have hw' : w ∈ V₀ ∧ dist v w = 1 := mem_unitNeighbors.mp hw
    refine Finset.mem_erase.mpr ⟨?_, hw'.1⟩
    intro heq
    rw [heq, dist_self] at hw'
    norm_num at hw'
  let usedColors : Finset (Fin k) :=
    Nv.attach.image (fun w => col ⟨w.1, Finset.mem_coe.mpr (hNv_sub w.1 w.2)⟩)
  have hused_lt : usedColors.card < (Finset.univ : Finset (Fin k)).card := by
    calc
      usedColors.card ≤ Nv.attach.card := Finset.card_image_le
      _ = Nv.card := Finset.card_attach
      _ < k := hNv_card
      _ = (Finset.univ : Finset (Fin k)).card := by rw [Finset.card_univ, Fintype.card_fin]
  have hex_free : ∃ c₀ : Fin k, c₀ ∉ usedColors := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin k)) ⊆ usedColors := fun c _ => hall c
    have hge := Finset.card_le_card hsub
    omega
  rcases hex_free with ⟨c₀, hc₀⟩
  have hcol_full : Nonempty ((euclideanUnitDistGraph.induce
      (V₀ : Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k)) := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun x =>
        if hx : x.1 = v then c₀
        else col ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx, Finset.mem_coe.mp x.2⟩)⟩)
      ?_⟩
    intro x y hadj
    have hxy_ne : x.1 ≠ y.1 := by
      intro heq
      have hdist : dist x.1 y.1 = 1 := hadj
      rw [heq, dist_self] at hdist
      norm_num at hdist
    by_cases hx : x.1 = v
    · have hy : y.1 ≠ v := fun h => hxy_ne (hx.trans h.symm)
      simp only [dif_pos hx, dif_neg hy]
      intro heq
      apply hc₀
      have hyNv : y.1 ∈ Nv :=
        mem_unitNeighbors.mpr ⟨Finset.mem_coe.mp y.2, by rw [← hx]; exact hadj⟩
      refine Finset.mem_image.mpr ⟨⟨y.1, hyNv⟩, Finset.mem_attach _ _, ?_⟩
      exact heq.symm
    · by_cases hy : y.1 = v
      · simp only [dif_neg hx, dif_pos hy]
        intro heq
        apply hc₀
        have hxNv : x.1 ∈ Nv :=
          mem_unitNeighbors.mpr ⟨Finset.mem_coe.mp x.2, by rw [dist_comm, ← hy]; exact hadj⟩
        refine Finset.mem_image.mpr ⟨⟨x.1, hxNv⟩, Finset.mem_attach _ _, ?_⟩
        exact heq
      · simp only [dif_neg hx, dif_neg hy]
        exact col.valid hadj
  exact (not_nonempty_iff.mpr hV₀) hcol_full

/-- **Vertex-Minimal `(k+1)`-Critical Unit-Distance Subgraph Extraction (`A1` Theorem 1.2):**
    Given ANY finite set `V ⊆ ℝ²` whose induced unit-distance graph is not `k`-colorable,
    there exists a subset `V₀ ⊆ V` such that:
    1. `G[V₀]` is not `k`-colorable;
    2. for every `v ∈ V₀`, `G[V₀ \ {v}]` IS `k`-colorable;
    3. `G[V₀].chromaticNumber = k + 1` exactly;
    4. every `v ∈ V₀` has unit-distance degree `unitDeg V₀ v ≥ k`, and `V₀.card ≥ k + 1`. -/
theorem exists_vertex_minimal_critical_unit_subgraph
    {V : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (hV : IsEmpty ((euclideanUnitDistGraph.induce (V : Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k))) :
    ∃ V₀ ⊆ V,
      IsEmpty ((euclideanUnitDistGraph.induce (V₀ : Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k)) ∧
      (∀ v ∈ V₀,
        Nonempty ((euclideanUnitDistGraph.induce
          ((V₀.erase v : Finset (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin k))) ∧
      (euclideanUnitDistGraph.induce (V₀ : Set (EuclideanSpace ℝ (Fin 2)))).chromaticNumber =
        ((k + 1 : ℕ) : ENat) ∧
      (∀ v ∈ V₀, k ≤ unitDeg V₀ v) ∧
      k + 1 ≤ V₀.card := by
  rcases exists_vertex_minimal_subset k V.card V rfl hV with ⟨V₀, hsub, hV₀, hmin⟩
  have hcol_succ := vertex_minimal_colorable_succ hV₀ hmin
  have hchi :
      (euclideanUnitDistGraph.induce (V₀ : Set (EuclideanSpace ℝ (Fin 2)))).chromaticNumber =
        ((k + 1 : ℕ) : ENat) := by
    have h := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
      (G := euclideanUnitDistGraph.induce (V₀ : Set (EuclideanSpace ℝ (Fin 2))))
      (n := k)).mpr ⟨hcol_succ, not_nonempty_iff.mpr hV₀⟩
    simpa using h
  have hdeg := vertex_minimal_min_deg hV₀ hmin
  have hcard : k + 1 ≤ V₀.card := by
    classical
    rcases vertex_minimal_nonempty hV₀ with ⟨v₀, hv₀⟩
    have hdv₀ := hdeg v₀ hv₀
    let Nv₀ : Finset (EuclideanSpace ℝ (Fin 2)) := unitNeighbors V₀ v₀
    have hsub_erase : Nv₀ ⊆ V₀.erase v₀ := by
      intro w hw
      have hw' : w ∈ V₀ ∧ dist v₀ w = 1 := mem_unitNeighbors.mp hw
      refine Finset.mem_erase.mpr ⟨?_, hw'.1⟩
      intro heq
      rw [heq, dist_self] at hw'
      norm_num at hw'
    have hle1 : Nv₀.card ≤ (V₀.erase v₀).card := Finset.card_le_card hsub_erase
    have herase : (V₀.erase v₀).card = V₀.card - 1 := Finset.card_erase_of_mem hv₀
    have hv0_pos : 1 ≤ V₀.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
    have hdv₀' : k ≤ Nv₀.card := hdv₀
    omega
  exact ⟨V₀, hsub, hV₀, hmin, hchi, hdeg, hcard⟩

/-- Sum of `unitDeg` over a finite set with minimum degree `≥ k` is at least `k * V₀.card`. -/
theorem sum_unitDeg_ge_of_min_deg {V₀ : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (hdeg : ∀ v ∈ V₀, k ≤ unitDeg V₀ v) :
    k * V₀.card ≤ ∑ v ∈ V₀, unitDeg V₀ v := by
  calc
    k * V₀.card = ∑ _v ∈ V₀, k := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ V₀, unitDeg V₀ v := Finset.sum_le_sum hdeg

open scoped Classical in
/-- Exact equality between Mathlib's `SimpleGraph.degree` on `euclideanUnitDistGraph.induce V₀`
    and `unitDeg V₀`. -/
theorem induce_degree_eq_unitDeg (V₀ : Finset (EuclideanSpace ℝ (Fin 2)))
    (v : (V₀ : Set (EuclideanSpace ℝ (Fin 2)))) :
    (euclideanUnitDistGraph.induce (V₀ : Set (EuclideanSpace ℝ (Fin 2)))).degree v =
      unitDeg V₀ v.1 := by
  let G₀ := euclideanUnitDistGraph.induce (V₀ : Set (EuclideanSpace ℝ (Fin 2)))
  change (G₀.neighborFinset v).card = (unitNeighbors V₀ v.1).card
  refine Finset.card_bij (fun (w : (V₀ : Set (EuclideanSpace ℝ (Fin 2)))) _ => w.1) ?_ ?_ ?_
  · intro w hw
    have hadj : dist v.1 w.1 = 1 := (SimpleGraph.mem_neighborFinset G₀ v w).mp hw
    exact mem_unitNeighbors.mpr ⟨Finset.mem_coe.mp w.2, hadj⟩
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro w hw
    rcases mem_unitNeighbors.mp hw with ⟨hwV, hdist⟩
    refine ⟨⟨w, Finset.mem_coe.mpr hwV⟩, ?_, rfl⟩
    exact (SimpleGraph.mem_neighborFinset G₀ v _).mpr hdist

open scoped Classical in
/-- Handshaking lower bound in Mathlib's `SimpleGraph.edgeFinset`:
    if every `v ∈ V₀` has `unitDeg V₀ v ≥ k`, then `k * V₀.card ≤ 2 * G₀.edgeFinset.card`. -/
theorem twice_edgeFinset_card_ge_of_min_deg {V₀ : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (hdeg : ∀ v ∈ V₀, k ≤ unitDeg V₀ v) :
    k * V₀.card ≤
      2 * (euclideanUnitDistGraph.induce (V₀ : Set (EuclideanSpace ℝ (Fin 2)))).edgeFinset.card := by
  let G₀ := euclideanUnitDistGraph.induce (V₀ : Set (EuclideanSpace ℝ (Fin 2)))
  change k * V₀.card ≤ 2 * G₀.edgeFinset.card
  have hhand : ∑ v : (V₀ : Set (EuclideanSpace ℝ (Fin 2))), G₀.degree v =
      2 * G₀.edgeFinset.card :=
    G₀.sum_degrees_eq_twice_card_edges
  rw [← hhand]
  have hsum_ge :
      k * Fintype.card (V₀ : Set (EuclideanSpace ℝ (Fin 2))) ≤
        ∑ v : (V₀ : Set (EuclideanSpace ℝ (Fin 2))), G₀.degree v := by
    calc
      k * Fintype.card (V₀ : Set (EuclideanSpace ℝ (Fin 2)))
          = ∑ _v : (V₀ : Set (EuclideanSpace ℝ (Fin 2))), k := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ v : (V₀ : Set (EuclideanSpace ℝ (Fin 2))), G₀.degree v := by
            refine Finset.sum_le_sum (fun v _ => ?_)
            have hdv := induce_degree_eq_unitDeg V₀ v
            change k ≤ G₀.degree v
            rw [show G₀.degree v = unitDeg V₀ v.1 from hdv]
            exact hdeg v.1 (Finset.mem_coe.mp v.2)
  simpa [Fintype.card_coe] using hsum_ge

/-! ## Section 4: Specialization to `k = 5` (Vertex-Minimal 6-Chromatic Witness) -/

open scoped Classical in
/-- **Minimal 6-Chromatic Unit-Distance Subgraph Properties (`k = 5`):**
    Every finite non-5-colorable planar point set `V ⊆ ℝ²` contains a vertex-minimal
    6-chromatic subset `V₀ ⊆ V` satisfying:
    1. `G[V₀]` admits no 5-coloring;
    2. every vertex deletion `G[V₀ \ {v}]` admits a 5-coloring;
    3. exact Mathlib `G[V₀].chromaticNumber = 6`;
    4. every vertex has unit-distance degree `≥ 5`;
    5. `V₀.card ≥ 6`;
    6. handshaking edge bound `5 * V₀.card ≤ 2 * G[V₀].edgeFinset.card`. -/
theorem minimal_six_chromatic_unit_subgraph_properties
    {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hV : IsEmpty ((euclideanUnitDistGraph.induce (V : Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin 5))) :
    ∃ V₀ ⊆ V,
      let G₀ := euclideanUnitDistGraph.induce (V₀ : Set (EuclideanSpace ℝ (Fin 2)))
      IsEmpty (G₀.Coloring (Fin 5)) ∧
      (∀ v ∈ V₀,
        Nonempty ((euclideanUnitDistGraph.induce
          ((V₀.erase v : Finset (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2)))).Coloring (Fin 5))) ∧
      G₀.chromaticNumber = (6 : ENat) ∧
      (∀ v ∈ V₀, 5 ≤ unitDeg V₀ v) ∧
      6 ≤ V₀.card ∧
      5 * V₀.card ≤ 2 * G₀.edgeFinset.card := by
  rcases exists_vertex_minimal_critical_unit_subgraph (k := 5) hV with
    ⟨V₀, hsub, hV₀, hmin, hchi, hdeg, hcard⟩
  refine ⟨V₀, hsub, hV₀, hmin, ?_, hdeg, hcard, ?_⟩
  · simpa using hchi
  · exact twice_edgeFinset_card_ge_of_min_deg hdeg

end ProtocolC.DeBruijnErdosPlaneCompactness
