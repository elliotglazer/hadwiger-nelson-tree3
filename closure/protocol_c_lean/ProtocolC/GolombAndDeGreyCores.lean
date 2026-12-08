/-
  Protocol C — Agent PC-UNIT-GRAPHS: Exact Algebraic Hadwiger–Nelson Unit-Distance Graph Cores
  (Golomb's 10-Vertex 18-Edge Graph `χ = 4`, Moser Spindle Tip-Color Forcing,
   de Grey's (2018) Stage-1 Hexagonal Core `H_7` & 13-Vertex Diamond-Wheel `H_13` /
   Double-Spindle `M_13` Color-Forcing Theorems, and General `ExactUnitGraph` Algebra).

  Pure Lean 4 (`Init` + `ProtocolC.AlgebraicPlaneAndPolynomialArith` ONLY —
  ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).
-/
import ProtocolC.AlgebraicPlaneAndPolynomialArith

namespace ProtocolC.GolombAndDeGreyCores

open ProtocolC.AlgebraicPlaneAndPolynomialArith

/-! ## Part 0: General Unit-Distance Chromatic Algebra (`ExactUnitGraph`) -/

/-- Exact finite unit-distance graph over an arbitrary coordinate ring `R` with algebraic
    squared-distance function `sqDist` and exact unit-squared-distance constant `unitSq`. -/
structure ExactUnitGraph (R : Type) (n : Nat) where
  sqDist : (R × R) → (R × R) → R
  unitSq : R
  pos : Fin n → R × R
  edges : List (Fin n × Fin n)
  edges_unit : ∀ e ∈ edges, sqDist (pos e.1) (pos e.2) = unitSq
  edges_irrefl : ∀ e ∈ edges, e.1 ≠ e.2

/-- A finite edge list on `Fin n` is `k`-colorable iff there is a proper `c : Fin n → Fin k`. -/
def IsKColorable {n : Nat} (edges : List (Fin n × Fin n)) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, ∀ e ∈ edges, c e.1 ≠ c e.2

/-- Undirected subgraph embedding `f : Fin n₁ → Fin n₂` mapping every edge of `E₁` to an edge of `E₂`. -/
def IsSubgraph {n₁ n₂ : Nat} (E₁ : List (Fin n₁ × Fin n₁)) (E₂ : List (Fin n₂ × Fin n₂))
    (f : Fin n₁ → Fin n₂) : Prop :=
  ∀ e ∈ E₁, (f e.1, f e.2) ∈ E₂ ∨ (f e.2, f e.1) ∈ E₂

/-- **Subgraph Coloring Pullback:**
    Any proper `k`-coloring of a supergraph `E₂` pulls back along `f` to `E₁`. -/
theorem subgraph_coloring_pullback {n₁ n₂ k : Nat}
    {E₁ : List (Fin n₁ × Fin n₁)} {E₂ : List (Fin n₂ × Fin n₂)} {f : Fin n₁ → Fin n₂}
    (hsub : IsSubgraph E₁ E₂ f) :
    IsKColorable E₂ k → IsKColorable E₁ k := by
  rintro ⟨c, hc⟩
  refine ⟨fun i => c (f i), ?_⟩
  intro e he
  rcases hsub e he with hfwd | hrev
  · exact hc (f e.1, f e.2) hfwd
  · exact Ne.symm (hc (f e.2, f e.1) hrev)

/-- **Subgraph Chromatic Monotonicity (Non-`k`-Colorability Pushforward):**
    If `E₁` embeds into `E₂` and `E₁` is not `k`-colorable, then `E₂` is not `k`-colorable. -/
theorem subgraph_not_colorable_pushforward {n₁ n₂ k : Nat}
    {E₁ : List (Fin n₁ × Fin n₁)} {E₂ : List (Fin n₂ × Fin n₂)} {f : Fin n₁ → Fin n₂}
    (hsub : IsSubgraph E₁ E₂ f) (hnot : ¬ IsKColorable E₁ k) :
    ¬ IsKColorable E₂ k :=
  fun hcol => hnot (subgraph_coloring_pullback hsub hcol)

/-- **Color-Count Monotonicity:** If `E` is `k₁`-colorable and `k₁ ≤ k₂`, then `E` is `k₂`-colorable. -/
theorem isKColorable_mono {n k₁ k₂ : Nat} {E : List (Fin n × Fin n)} (hk : k₁ ≤ k₂) :
    IsKColorable E k₁ → IsKColorable E k₂ := by
  rintro ⟨c, hc⟩
  refine ⟨fun i => ⟨(c i).val, Nat.lt_of_lt_of_le (c i).isLt hk⟩, ?_⟩
  intro e he heq
  have hv := congrArg Fin.val heq
  exact hc e he (Fin.ext hv)

/-- **Isometric Transport of `ExactUnitGraph`:**
    Any map `φ : R₁ × R₁ → R₂ × R₂` preserving unit squared distance transports an
    `ExactUnitGraph R₁ n` to an `ExactUnitGraph R₂ n` with identical edges. -/
def ExactUnitGraph.mapIso {R₁ R₂ : Type} {n : Nat}
    (G : ExactUnitGraph R₁ n)
    (sqDist₂ : (R₂ × R₂) → (R₂ × R₂) → R₂) (unitSq₂ : R₂)
    (φ : R₁ × R₁ → R₂ × R₂)
    (hiso : ∀ p q, G.sqDist p q = G.unitSq → sqDist₂ (φ p) (φ q) = unitSq₂) :
    ExactUnitGraph R₂ n where
  sqDist := sqDist₂
  unitSq := unitSq₂
  pos := fun i => φ (G.pos i)
  edges := G.edges
  edges_unit := fun e he => hiso _ _ (G.edges_unit e he)
  edges_irrefl := G.edges_irrefl

/-- Disjoint union of two `ExactUnitGraph`s over the same coordinate ring and squared-distance metric. -/
def ExactUnitGraph.disjointUnion {R : Type} {n₁ n₂ : Nat}
    (G₁ : ExactUnitGraph R n₁) (G₂ : ExactUnitGraph R n₂)
    (hsq : G₁.sqDist = G₂.sqDist) (hu : G₁.unitSq = G₂.unitSq) :
    ExactUnitGraph R (n₁ + n₂) where
  sqDist := G₁.sqDist
  unitSq := G₁.unitSq
  pos := fun i =>
    if h : i.val < n₁ then G₁.pos ⟨i.val, h⟩
    else G₂.pos ⟨i.val - n₁, by omega⟩
  edges :=
    G₁.edges.map (fun e => (⟨e.1.val, Nat.lt_of_lt_of_le e.1.isLt (Nat.le_add_right n₁ n₂)⟩,
                            ⟨e.2.val, Nat.lt_of_lt_of_le e.2.isLt (Nat.le_add_right n₁ n₂)⟩)) ++
    G₂.edges.map (fun e => (⟨n₁ + e.1.val, Nat.add_lt_add_left e.1.isLt n₁⟩,
                            ⟨n₁ + e.2.val, Nat.add_lt_add_left e.2.isLt n₁⟩))
  edges_unit := by
    intro e he
    simp only [List.mem_append, List.mem_map] at he
    rcases he with ⟨e1, he1, rfl⟩ | ⟨e2, he2, rfl⟩
    · simp only [e1.1.isLt, e1.2.isLt, ↓reduceDIte]
      exact G₁.edges_unit e1 he1
    · have h1 : ¬ n₁ + e2.1.val < n₁ := by omega
      have h2 : ¬ n₁ + e2.2.val < n₁ := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hs1 : (⟨n₁ + e2.1.val - n₁, by omega⟩ : Fin n₂) = e2.1 :=
        Fin.ext (show n₁ + e2.1.val - n₁ = e2.1.val by omega)
      have hs2 : (⟨n₁ + e2.2.val - n₁, by omega⟩ : Fin n₂) = e2.2 :=
        Fin.ext (show n₁ + e2.2.val - n₁ = e2.2.val by omega)
      rw [hs1, hs2, hsq, hu]
      exact G₂.edges_unit e2 he2
  edges_irrefl := by
    intro e he
    simp only [List.mem_append, List.mem_map] at he
    rcases he with ⟨e1, he1, rfl⟩ | ⟨e2, he2, rfl⟩
    · intro h
      have hv := congrArg Fin.val h
      exact G₁.edges_irrefl e1 he1 (Fin.ext hv)
    · intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact G₂.edges_irrefl e2 he2 (Fin.ext (by omega))

theorem ExactUnitGraph.disjointUnion_not_colorable_left {R : Type} {n₁ n₂ k : Nat}
    (G₁ : ExactUnitGraph R n₁) (G₂ : ExactUnitGraph R n₂)
    (hsq : G₁.sqDist = G₂.sqDist) (hu : G₁.unitSq = G₂.unitSq)
    (hnot : ¬ IsKColorable G₁.edges k) :
    ¬ IsKColorable (G₁.disjointUnion G₂ hsq hu).edges k := by
  apply subgraph_not_colorable_pushforward
    (f := fun i : Fin n₁ => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n₁ n₂)⟩)
    _ hnot
  intro e he
  left
  simp only [disjointUnion, List.mem_append, List.mem_map]
  exact Or.inl ⟨e, he, rfl⟩

theorem ExactUnitGraph.disjointUnion_not_colorable_right {R : Type} {n₁ n₂ k : Nat}
    (G₁ : ExactUnitGraph R n₁) (G₂ : ExactUnitGraph R n₂)
    (hsq : G₁.sqDist = G₂.sqDist) (hu : G₁.unitSq = G₂.unitSq)
    (hnot : ¬ IsKColorable G₂.edges k) :
    ¬ IsKColorable (G₁.disjointUnion G₂ hsq hu).edges k := by
  apply subgraph_not_colorable_pushforward
    (f := fun i : Fin n₂ => ⟨n₁ + i.val, Nat.add_lt_add_left i.isLt n₁⟩)
    _ hnot
  intro e he
  left
  simp only [disjointUnion, List.mem_append, List.mem_map]
  exact Or.inr ⟨e, he, rfl⟩

/-! ## Part 1: Exact Algebraic Golomb Graph (`10` Vertices, `18` Edges, `χ = 4`) -/

/-- Exact coordinates of Golomb's 10-vertex unit-distance graph in `(1/12)ℤ[√3, √11]²`
    (common denominator `12`, so unit distance equals exact `Biquad311.sqDist = ⟨144, 0, 0, 0⟩`):
    - `0`: center `(0, 0)`
    - `1..6`: regular unit hexagon at `0°, 60°, 120°, 180°, 240°, 300°`
    - `7..9`: inner side-1 equilateral triangle at circumradius `1/√3`, rotated by `arccos(1/(2√3))`
      so `7` is at distance `1` from `1`, `8` from `3`, and `9` from `5`:
      - `12 * v7 = (2, 2√11)`
      - `12 * v8 = (-1 - √33, √3 - √11)`
      - `12 * v9 = (-1 + √33, -√3 - √11)` -/
def golombVertex : Fin 10 → Biquad311 × Biquad311
  | ⟨0, _⟩ => (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | ⟨1, _⟩ => (⟨12, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | ⟨2, _⟩ => (⟨6, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | ⟨3, _⟩ => (⟨-6, 0, 0, 0⟩, ⟨0, 6, 0, 0⟩)
  | ⟨4, _⟩ => (⟨-12, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | ⟨5, _⟩ => (⟨-6, 0, 0, 0⟩, ⟨0, -6, 0, 0⟩)
  | ⟨6, _⟩ => (⟨6, 0, 0, 0⟩, ⟨0, -6, 0, 0⟩)
  | ⟨7, _⟩ => (⟨2, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩)
  | ⟨8, _⟩ => (⟨-1, 0, 0, -1⟩, ⟨0, 1, -1, 0⟩)
  | ⟨9, _⟩ => (⟨-1, 0, 0, 1⟩, ⟨0, -1, -1, 0⟩)

/-- The exact 18 unit-distance edges of Golomb's graph:
    6 hub spokes + 6 outer hexagon edges + 3 inner triangle edges + 3 bridge edges. -/
def golombEdges : List (Fin 10 × Fin 10) :=
  [ -- 6 hub spokes
    (⟨0, by decide⟩, ⟨1, by decide⟩),
    (⟨0, by decide⟩, ⟨2, by decide⟩),
    (⟨0, by decide⟩, ⟨3, by decide⟩),
    (⟨0, by decide⟩, ⟨4, by decide⟩),
    (⟨0, by decide⟩, ⟨5, by decide⟩),
    (⟨0, by decide⟩, ⟨6, by decide⟩),
    -- 6 outer hexagon edges
    (⟨1, by decide⟩, ⟨2, by decide⟩),
    (⟨2, by decide⟩, ⟨3, by decide⟩),
    (⟨3, by decide⟩, ⟨4, by decide⟩),
    (⟨4, by decide⟩, ⟨5, by decide⟩),
    (⟨5, by decide⟩, ⟨6, by decide⟩),
    (⟨6, by decide⟩, ⟨1, by decide⟩),
    -- 3 inner side-1 triangle edges
    (⟨7, by decide⟩, ⟨8, by decide⟩),
    (⟨8, by decide⟩, ⟨9, by decide⟩),
    (⟨9, by decide⟩, ⟨7, by decide⟩),
    -- 3 bridge edges (`7-1`, `8-3`, `9-5`)
    (⟨7, by decide⟩, ⟨1, by decide⟩),
    (⟨8, by decide⟩, ⟨3, by decide⟩),
    (⟨9, by decide⟩, ⟨5, by decide⟩) ]

theorem golombEdges_length : golombEdges.length = 18 := rfl

/-- **All 18 Edges of Golomb's Graph are Exact Algebraic Unit Distances (`12² = 144` in `ℤ[√3, √11]`):** -/
theorem golomb_all_18_edges_unit_distance :
    ∀ e ∈ golombEdges, Biquad311.sqDist (golombVertex e.1) (golombVertex e.2) = ⟨144, 0, 0, 0⟩ := by
  decide

/-- **All 10 Vertices of Golomb's Graph are Pairwise Distinct:** -/
theorem golomb_vertices_distinct :
    ∀ i j : Fin 10, i ≠ j → golombVertex i ≠ golombVertex j := by
  decide

/-- Certified `ExactUnitGraph` package for Golomb's graph. -/
def golombUnitGraph : ExactUnitGraph Biquad311 10 where
  sqDist := Biquad311.sqDist
  unitSq := ⟨144, 0, 0, 0⟩
  pos := golombVertex
  edges := golombEdges
  edges_unit := golomb_all_18_edges_unit_distance
  edges_irrefl := by decide

/-- **Constructive Proof that Golomb's Graph is NOT 3-Colorable (`χ(Golomb) ≥ 4`):** -/
theorem golomb_not_3_colorable : ¬ IsKColorable golombEdges 3 := by
  rintro ⟨c, hc⟩
  have he : ∀ (i j : Fin 10), (i, j) ∈ golombEdges → c i ≠ c j := fun i j h => hc (i, j) h
  have h01 := he ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h02 := he ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h03 := he ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h04 := he ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have h05 := he ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h12 := he ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h23 := he ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h34 := he ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
  have h45 := he ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h78 := he ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide)
  have h89 := he ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
  have h97 := he ⟨9, by decide⟩ ⟨7, by decide⟩ (by decide)
  have h71 := he ⟨7, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h83 := he ⟨8, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h95 := he ⟨9, by decide⟩ ⟨5, by decide⟩ (by decide)
  -- In `Fin 3`, two elements both distinct from two distinct elements must be equal.
  have force3 : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
    intro ⟨va, _⟩ ⟨vb, _⟩ ⟨vx, _⟩ ⟨vy, _⟩ h1 h2 h3 h4 h5
    apply Fin.ext
    have h1' : va ≠ vb := fun h => h1 (Fin.ext h)
    have h2' : vx ≠ va := fun h => h2 (Fin.ext h)
    have h3' : vx ≠ vb := fun h => h3 (Fin.ext h)
    have h4' : vy ≠ va := fun h => h4 (Fin.ext h)
    have h5' : vy ≠ vb := fun h => h5 (Fin.ext h)
    omega
  have h13 : c ⟨1, by decide⟩ = c ⟨3, by decide⟩ :=
    force3 _ _ _ _ h02 (Ne.symm h01) h12 (Ne.symm h03) (Ne.symm h23)
  have h35 : c ⟨3, by decide⟩ = c ⟨5, by decide⟩ :=
    force3 _ _ _ _ h04 (Ne.symm h03) h34 (Ne.symm h05) (Ne.symm h45)
  have h15 : c ⟨1, by decide⟩ = c ⟨5, by decide⟩ := h13.trans h35
  -- Now `c 7, c 8, c 9` all avoid the single color `c 1`, yet form a triangle in `Fin 3`!
  rw [← h13] at h83
  rw [← h15] at h95
  have tri_contrad : ∀ a x y z : Fin 3, x ≠ a → y ≠ a → z ≠ a → x ≠ y → y ≠ z → z ≠ x → False := by
    intro ⟨va, _⟩ ⟨vx, _⟩ ⟨vy, _⟩ ⟨vz, _⟩ h1 h2 h3 h4 h5 h6
    have h1' : vx ≠ va := fun h => h1 (Fin.ext h)
    have h2' : vy ≠ va := fun h => h2 (Fin.ext h)
    have h3' : vz ≠ va := fun h => h3 (Fin.ext h)
    have h4' : vx ≠ vy := fun h => h4 (Fin.ext h)
    have h5' : vy ≠ vz := fun h => h5 (Fin.ext h)
    have h6' : vz ≠ vx := fun h => h6 (Fin.ext h)
    omega
  exact tri_contrad _ _ _ _ h71 h83 h95 h78 h89 h97

/-- Explicit proper 4-coloring witness for Golomb's graph (`χ(Golomb) ≤ 4`). -/
def golomb4Coloring : Fin 10 → Fin 4
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩ => ⟨2, by decide⟩
  | ⟨5, _⟩ => ⟨1, by decide⟩
  | ⟨6, _⟩ => ⟨2, by decide⟩
  | ⟨7, _⟩ => ⟨0, by decide⟩
  | ⟨8, _⟩ => ⟨2, by decide⟩
  | ⟨9, _⟩ => ⟨3, by decide⟩

/-- **Golomb's Graph is 4-Colorable (hence `χ(Golomb) = 4` exactly):** -/
theorem golomb_is_4_colorable : IsKColorable golombEdges 4 :=
  ⟨golomb4Coloring, by decide⟩

/-! ## Part 2: Moser Spindle Tip-Forcing & Color-Class Obstruction Lemmas (`B2`/`E11`) -/

/-- Certified `ExactUnitGraph` package for the 7-vertex 11-edge Moser spindle. -/
def moserUnitGraph : ExactUnitGraph Biquad311 7 where
  sqDist := Biquad311.sqDist
  unitSq := ⟨144, 0, 0, 0⟩
  pos := moserVertex
  edges := moserEdges
  edges_unit := moserSpindle_all_unit_distances
  edges_irrefl := by decide

theorem moser_vertices_distinct :
    ∀ i j : Fin 7, i ≠ j → moserVertex i ≠ moserVertex j := by
  decide

/-- **Diamond Tip-Forcing in 3-Colorings (`diamond_forced_opp_eq_in_3col`):**
    In any proper 3-coloring of a diamond (`0-1, 0-2, 1-2, 1-3, 2-3`), opposite tips MUST
    have the same color (`c 3 = c 0`). -/
theorem diamond_forced_opp_eq_in_3col {c : Fin 4 → Fin 3}
    (h01 : c ⟨0, by decide⟩ ≠ c ⟨1, by decide⟩)
    (h02 : c ⟨0, by decide⟩ ≠ c ⟨2, by decide⟩)
    (h12 : c ⟨1, by decide⟩ ≠ c ⟨2, by decide⟩)
    (h13 : c ⟨1, by decide⟩ ≠ c ⟨3, by decide⟩)
    (h23 : c ⟨2, by decide⟩ ≠ c ⟨3, by decide⟩) :
    c ⟨3, by decide⟩ = c ⟨0, by decide⟩ := by
  apply Fin.ext
  have h01' : (c ⟨0, by decide⟩).val ≠ (c ⟨1, by decide⟩).val := fun h => h01 (Fin.ext h)
  have h02' : (c ⟨0, by decide⟩).val ≠ (c ⟨2, by decide⟩).val := fun h => h02 (Fin.ext h)
  have h12' : (c ⟨1, by decide⟩).val ≠ (c ⟨2, by decide⟩).val := fun h => h12 (Fin.ext h)
  have h13' : (c ⟨1, by decide⟩).val ≠ (c ⟨3, by decide⟩).val := fun h => h13 (Fin.ext h)
  have h23' : (c ⟨2, by decide⟩).val ≠ (c ⟨3, by decide⟩).val := fun h => h23 (Fin.ext h)
  have hlt0 := (c ⟨0, by decide⟩).isLt
  have hlt1 := (c ⟨1, by decide⟩).isLt
  have hlt2 := (c ⟨2, by decide⟩).isLt
  have hlt3 := (c ⟨3, by decide⟩).isLt
  omega

/-- **Moser Spindle 4-Coloring Tip Obstruction (`moser_in_4col_tips_not_both_apex`):**
    In ANY proper 4-coloring of the Moser spindle, the two far tips `3` and `6` satisfy
    `c 3 ≠ c 6`, and therefore CANNOT both match the apex `0` (`¬ (c 3 = c 0 ∧ c 6 = c 0)`). -/
theorem moser_in_4col_tips_not_both_apex {c : Fin 7 → Fin 4}
    (hc : ∀ e ∈ moserEdges, c e.1 ≠ c e.2) :
    c ⟨3, by decide⟩ ≠ c ⟨6, by decide⟩ ∧
    ¬ (c ⟨3, by decide⟩ = c ⟨0, by decide⟩ ∧ c ⟨6, by decide⟩ = c ⟨0, by decide⟩) := by
  have h36 : c ⟨3, by decide⟩ ≠ c ⟨6, by decide⟩ := hc (⟨3, by decide⟩, ⟨6, by decide⟩) (by decide)
  refine ⟨h36, ?_⟩
  rintro ⟨h30, h60⟩
  exact h36 (h30.trans h60.symm)

/-- **Moser Diamond Tetrachromatic Forcing (`moser_diamond_pair_forcing`):**
    In ANY proper 4-coloring of a diamond (`0-1, 0-2, 1-2, 1-3, 2-3`), if the opposite tips
    have DIFFERENT colors (`c 3 ≠ c 0`), then `{c 0, c 1, c 2, c 3}` are ALL 4 DISTINCT COLORS
    of `Fin 4` (every color `k : Fin 4` is achieved on `{0, 1, 2, 3}`)! -/
theorem moser_diamond_pair_forcing {c : Fin 4 → Fin 4}
    (h01 : c ⟨0, by decide⟩ ≠ c ⟨1, by decide⟩)
    (h02 : c ⟨0, by decide⟩ ≠ c ⟨2, by decide⟩)
    (h12 : c ⟨1, by decide⟩ ≠ c ⟨2, by decide⟩)
    (h13 : c ⟨1, by decide⟩ ≠ c ⟨3, by decide⟩)
    (h23 : c ⟨2, by decide⟩ ≠ c ⟨3, by decide⟩)
    (h03 : c ⟨3, by decide⟩ ≠ c ⟨0, by decide⟩) :
    ∀ k : Fin 4, ∃ i : Fin 4, c i = k := by
  intro k
  by_cases h0 : c ⟨0, by decide⟩ = k
  · exact ⟨⟨0, by decide⟩, h0⟩
  · by_cases h1 : c ⟨1, by decide⟩ = k
    · exact ⟨⟨1, by decide⟩, h1⟩
    · by_cases h2 : c ⟨2, by decide⟩ = k
      · exact ⟨⟨2, by decide⟩, h2⟩
      · refine ⟨⟨3, by decide⟩, ?_⟩
        apply Fin.ext
        have h01' : (c ⟨0, by decide⟩).val ≠ (c ⟨1, by decide⟩).val := fun h => h01 (Fin.ext h)
        have h02' : (c ⟨0, by decide⟩).val ≠ (c ⟨2, by decide⟩).val := fun h => h02 (Fin.ext h)
        have h12' : (c ⟨1, by decide⟩).val ≠ (c ⟨2, by decide⟩).val := fun h => h12 (Fin.ext h)
        have h13' : (c ⟨1, by decide⟩).val ≠ (c ⟨3, by decide⟩).val := fun h => h13 (Fin.ext h)
        have h23' : (c ⟨2, by decide⟩).val ≠ (c ⟨3, by decide⟩).val := fun h => h23 (Fin.ext h)
        have h03' : (c ⟨3, by decide⟩).val ≠ (c ⟨0, by decide⟩).val := fun h => h03 (Fin.ext h)
        have hk0 : (c ⟨0, by decide⟩).val ≠ k.val := fun h => h0 (Fin.ext h)
        have hk1 : (c ⟨1, by decide⟩).val ≠ k.val := fun h => h1 (Fin.ext h)
        have hk2 : (c ⟨2, by decide⟩).val ≠ k.val := fun h => h2 (Fin.ext h)
        have lt0 := (c ⟨0, by decide⟩).isLt
        have lt1 := (c ⟨1, by decide⟩).isLt
        have lt2 := (c ⟨2, by decide⟩).isLt
        have lt3 := (c ⟨3, by decide⟩).isLt
        have ltk := k.isLt
        omega

/-- **Moser Spindle Tetrachromatic Diamond Dichotomy:**
    In ANY proper 4-coloring of the Moser spindle, at least ONE of its two diamonds
    (`{0,1,2,3}` or `{0,4,5,6}`) must use ALL 4 colors of `Fin 4`! -/
theorem moser_4col_some_diamond_uses_all_4_colors {c : Fin 7 → Fin 4}
    (hc : ∀ e ∈ moserEdges, c e.1 ≠ c e.2) :
    (∀ k : Fin 4, k = c ⟨0, by decide⟩ ∨ k = c ⟨1, by decide⟩ ∨ k = c ⟨2, by decide⟩ ∨ k = c ⟨3, by decide⟩) ∨
    (∀ k : Fin 4, k = c ⟨0, by decide⟩ ∨ k = c ⟨4, by decide⟩ ∨ k = c ⟨5, by decide⟩ ∨ k = c ⟨6, by decide⟩) := by
  have he : ∀ (i j : Fin 7), (i, j) ∈ moserEdges → c i ≠ c j := fun i j h => hc (i, j) h
  by_cases h30 : c ⟨3, by decide⟩ = c ⟨0, by decide⟩
  · right
    have h60 : c ⟨6, by decide⟩ ≠ c ⟨0, by decide⟩ := by
      intro h60
      exact (moser_in_4col_tips_not_both_apex hc).2 ⟨h30, h60⟩
    let c2 : Fin 4 → Fin 4 := fun
      | ⟨0, _⟩ => c ⟨0, by decide⟩
      | ⟨1, _⟩ => c ⟨4, by decide⟩
      | ⟨2, _⟩ => c ⟨5, by decide⟩
      | ⟨3, _⟩ => c ⟨6, by decide⟩
    have hall := moser_diamond_pair_forcing (c := c2)
      (he ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide))
      (he ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide))
      (he ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide))
      (he ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide))
      (he ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide))
      h60
    intro k
    rcases hall k with ⟨⟨i, hi⟩, hci⟩
    match i, hi, hci with
    | 0, _, h => exact Or.inl h.symm
    | 1, _, h => exact Or.inr (Or.inl h.symm)
    | 2, _, h => exact Or.inr (Or.inr (Or.inl h.symm))
    | 3, _, h => exact Or.inr (Or.inr (Or.inr h.symm))
  · left
    let c1 : Fin 4 → Fin 4 := fun
      | ⟨0, _⟩ => c ⟨0, by decide⟩
      | ⟨1, _⟩ => c ⟨1, by decide⟩
      | ⟨2, _⟩ => c ⟨2, by decide⟩
      | ⟨3, _⟩ => c ⟨3, by decide⟩
    have hall := moser_diamond_pair_forcing (c := c1)
      (he ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
      (he ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
      (he ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
      (he ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide))
      (he ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))
      h30
    intro k
    rcases hall k with ⟨⟨i, hi⟩, hci⟩
    match i, hi, hci with
    | 0, _, h => exact Or.inl h.symm
    | 1, _, h => exact Or.inr (Or.inl h.symm)
    | 2, _, h => exact Or.inr (Or.inr (Or.inl h.symm))
    | 3, _, h => exact Or.inr (Or.inr (Or.inr h.symm))

/-! ## Part 3: de Grey (2018) Hexagonal Core `H_7`, 13-Vertex Diamond Wheel `H_13` & Double Spindle `M_13` -/

/-- Exact squared distance in `ℤ[√3]²`. -/
def sqDistQ3 (p q : QuadInt 3 × QuadInt 3) : QuadInt 3 :=
  let dx := QuadInt.sub p.1 q.1
  let dy := QuadInt.sub p.2 q.2
  QuadInt.add (QuadInt.mul dx dx) (QuadInt.mul dy dy)

/-- Exact coordinates of de Grey's 7-vertex hexagonal wheel `H_7` (`W_6`) in `(1/2)ℤ[√3]²`
    (common denominator `2`, so unit distance equals exact `sqDistQ3 = ⟨4, 0⟩`):
    center `0 = (0, 0)` + 6 unit-circle vertices at `60°` steps. -/
def hexWheelVertex : Fin 7 → QuadInt 3 × QuadInt 3
  | ⟨0, _⟩ => (⟨0, 0⟩, ⟨0, 0⟩)
  | ⟨1, _⟩ => (⟨2, 0⟩, ⟨0, 0⟩)
  | ⟨2, _⟩ => (⟨1, 0⟩, ⟨0, 1⟩)
  | ⟨3, _⟩ => (⟨-1, 0⟩, ⟨0, 1⟩)
  | ⟨4, _⟩ => (⟨-2, 0⟩, ⟨0, 0⟩)
  | ⟨5, _⟩ => (⟨-1, 0⟩, ⟨0, -1⟩)
  | ⟨6, _⟩ => (⟨1, 0⟩, ⟨0, -1⟩)

/-- The exact 12 unit-distance edges of `H_7` (`6` spokes + `6` outer rim edges). -/
def hexWheelEdges : List (Fin 7 × Fin 7) :=
  [ (⟨0, by decide⟩, ⟨1, by decide⟩),
    (⟨0, by decide⟩, ⟨2, by decide⟩),
    (⟨0, by decide⟩, ⟨3, by decide⟩),
    (⟨0, by decide⟩, ⟨4, by decide⟩),
    (⟨0, by decide⟩, ⟨5, by decide⟩),
    (⟨0, by decide⟩, ⟨6, by decide⟩),
    (⟨1, by decide⟩, ⟨2, by decide⟩),
    (⟨2, by decide⟩, ⟨3, by decide⟩),
    (⟨3, by decide⟩, ⟨4, by decide⟩),
    (⟨4, by decide⟩, ⟨5, by decide⟩),
    (⟨5, by decide⟩, ⟨6, by decide⟩),
    (⟨6, by decide⟩, ⟨1, by decide⟩) ]

theorem hexWheelEdges_length : hexWheelEdges.length = 12 := rfl

/-- **All 12 Edges of `H_7` are Exact Algebraic Unit Distances (`2² = 4` in `ℤ[√3]`):** -/
theorem hexWheel_all_12_edges_unit_distance :
    ∀ e ∈ hexWheelEdges, sqDistQ3 (hexWheelVertex e.1) (hexWheelVertex e.2) = ⟨4, 0⟩ := by
  decide

theorem hexWheel_vertices_distinct :
    ∀ i j : Fin 7, i ≠ j → hexWheelVertex i ≠ hexWheelVertex j := by
  decide

/-- Certified `ExactUnitGraph` package for `H_7`. -/
def hexWheelUnitGraph : ExactUnitGraph (QuadInt 3) 7 where
  sqDist := sqDistQ3
  unitSq := ⟨4, 0⟩
  pos := hexWheelVertex
  edges := hexWheelEdges
  edges_unit := hexWheel_all_12_edges_unit_distance
  edges_irrefl := by decide

/-- The 6 distance-`√3` pairs (skip-1 chords on the outer hexagon, exact `sqDistQ3 = ⟨12, 0⟩`). -/
def hexWheelSqrt3Pairs : List (Fin 7 × Fin 7) :=
  [ (⟨1, by decide⟩, ⟨3, by decide⟩),
    (⟨2, by decide⟩, ⟨4, by decide⟩),
    (⟨3, by decide⟩, ⟨5, by decide⟩),
    (⟨4, by decide⟩, ⟨6, by decide⟩),
    (⟨5, by decide⟩, ⟨1, by decide⟩),
    (⟨6, by decide⟩, ⟨2, by decide⟩) ]

/-- The 3 diametric distance-`2` pairs on the outer hexagon (exact `sqDistQ3 = ⟨16, 0⟩`). -/
def hexWheelDiamPairs : List (Fin 7 × Fin 7) :=
  [ (⟨1, by decide⟩, ⟨4, by decide⟩),
    (⟨2, by decide⟩, ⟨5, by decide⟩),
    (⟨3, by decide⟩, ⟨6, by decide⟩) ]

theorem hexWheel_sqrt3_and_diam_distances :
    (∀ e ∈ hexWheelSqrt3Pairs, sqDistQ3 (hexWheelVertex e.1) (hexWheelVertex e.2) = ⟨12, 0⟩) ∧
    (∀ e ∈ hexWheelDiamPairs, sqDistQ3 (hexWheelVertex e.1) (hexWheelVertex e.2) = ⟨16, 0⟩) := by
  decide

/-- **Unique 3-Colorability of `H_7` (`hexWheel_3col_alternating`):**
    In ANY proper 3-coloring of `H_7`, the outer 6-cycle MUST strictly alternate the two
    non-center colors: `c 1 = c 3 = c 5` and `c 2 = c 4 = c 6`. -/
theorem hexWheel_3col_alternating {c : Fin 7 → Fin 3}
    (hc : ∀ e ∈ hexWheelEdges, c e.1 ≠ c e.2) :
    c ⟨1, by decide⟩ = c ⟨3, by decide⟩ ∧
    c ⟨3, by decide⟩ = c ⟨5, by decide⟩ ∧
    c ⟨2, by decide⟩ = c ⟨4, by decide⟩ ∧
    c ⟨4, by decide⟩ = c ⟨6, by decide⟩ ∧
    c ⟨1, by decide⟩ ≠ c ⟨2, by decide⟩ := by
  have he : ∀ (i j : Fin 7), (i, j) ∈ hexWheelEdges → c i ≠ c j := fun i j h => hc (i, j) h
  have force3 : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
    intro ⟨va, _⟩ ⟨vb, _⟩ ⟨vx, _⟩ ⟨vy, _⟩ h1 h2 h3 h4 h5
    apply Fin.ext
    have h1' : va ≠ vb := fun h => h1 (Fin.ext h)
    have h2' : vx ≠ va := fun h => h2 (Fin.ext h)
    have h3' : vx ≠ vb := fun h => h3 (Fin.ext h)
    have h4' : vy ≠ va := fun h => h4 (Fin.ext h)
    have h5' : vy ≠ vb := fun h => h5 (Fin.ext h)
    omega
  have h13 := force3 _ _ _ _ (he ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
    (Ne.symm (he ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))) (he ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
    (Ne.symm (he ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide))) (Ne.symm (he ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)))
  have h24 := force3 _ _ _ _ (he ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide))
    (Ne.symm (he ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))) (he ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))
    (Ne.symm (he ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide))) (Ne.symm (he ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)))
  have h35 := force3 _ _ _ _ (he ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide))
    (Ne.symm (he ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide))) (he ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide))
    (Ne.symm (he ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide))) (Ne.symm (he ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)))
  have h46 := force3 _ _ _ _ (he ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide))
    (Ne.symm (he ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide))) (he ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide))
    (Ne.symm (he ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide))) (Ne.symm (he ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide)))
  exact ⟨h13, h35, h24, h46, he ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)⟩

private theorem fin4_unique_fourth : ∀ a b d x : Fin 4,
    a ≠ b → a ≠ d → b ≠ d → x ≠ a → x ≠ b → x ≠ d →
    x.val = 6 - a.val - b.val - d.val := by
  decide

private theorem fin4_force_eq {a b d x y : Fin 4}
    (h1 : a ≠ b) (h2 : a ≠ d) (h3 : b ≠ d)
    (h4 : x ≠ a) (h5 : x ≠ b) (h6 : x ≠ d)
    (h7 : y ≠ a) (h8 : y ≠ b) (h9 : y ≠ d) : x = y :=
  Fin.ext ((fin4_unique_fourth a b d x h1 h2 h3 h4 h5 h6).trans
           (fin4_unique_fourth a b d y h1 h2 h3 h7 h8 h9).symm)

/-- **de Grey (2018) Stage-1 `H_7` Dichotomy (`hexWheel_4col_dichotomy`):**
    In ANY proper 4-coloring of `H_7`:
    - **EITHER** some distance-`√3` pair on the outer hexagon is monochromatic,
    - **OR** ALL THREE diametric distance-`2` pairs `(1,4)`, `(2,5)`, `(3,6)` are monochromatic!
    (In particular, EVERY proper 4-coloring of `H_7` contains a monochromatic pair at
     distance `√3` or `2`!) -/
theorem hexWheel_4col_dichotomy {c : Fin 7 → Fin 4}
    (hc : ∀ e ∈ hexWheelEdges, c e.1 ≠ c e.2) :
    (∃ e ∈ hexWheelSqrt3Pairs, c e.1 = c e.2) ∨
    (c ⟨1, by decide⟩ = c ⟨4, by decide⟩ ∧
     c ⟨2, by decide⟩ = c ⟨5, by decide⟩ ∧
     c ⟨3, by decide⟩ = c ⟨6, by decide⟩) := by
  have he : ∀ (i j : Fin 7), (i, j) ∈ hexWheelEdges → c i ≠ c j := fun i j h => hc (i, j) h
  by_cases h13 : c ⟨1, by decide⟩ = c ⟨3, by decide⟩
  · exact Or.inl ⟨(⟨1, by decide⟩, ⟨3, by decide⟩), by decide, h13⟩
  · by_cases h35 : c ⟨3, by decide⟩ = c ⟨5, by decide⟩
    · exact Or.inl ⟨(⟨3, by decide⟩, ⟨5, by decide⟩), by decide, h35⟩
    · by_cases h51 : c ⟨5, by decide⟩ = c ⟨1, by decide⟩
      · exact Or.inl ⟨(⟨5, by decide⟩, ⟨1, by decide⟩), by decide, h51⟩
      · right
        -- `{c 0, c 1, c 3, c 5}` are all 4 distinct colors of `Fin 4`!
        have h01 := he ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        have h02 := he ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
        have h03 := he ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
        have h04 := he ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
        have h05 := he ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
        have h06 := he ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)
        have h12 := he ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
        have h23 := he ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
        have h34 := he ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
        have h45 := he ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
        have h56 := he ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide)
        have h61 := he ⟨6, by decide⟩ ⟨1, by decide⟩ (by decide)
        have h14 : c ⟨1, by decide⟩ = c ⟨4, by decide⟩ :=
          fin4_force_eq h03 h05 h35
            (Ne.symm h01) h13 (Ne.symm h51)
            (Ne.symm h04) (Ne.symm h34) h45
        have h25 : c ⟨2, by decide⟩ = c ⟨5, by decide⟩ :=
          fin4_force_eq h01 h03 h13
            (Ne.symm h02) (Ne.symm h12) h23
            (Ne.symm h05) h51 (Ne.symm h35)
        have h36 : c ⟨3, by decide⟩ = c ⟨6, by decide⟩ :=
          fin4_force_eq h01 h05 (Ne.symm h51)
            (Ne.symm h03) (Ne.symm h13) h35
            (Ne.symm h06) h61 (Ne.symm h56)
        exact ⟨h14, h25, h36⟩

/-- Corollary: every proper 4-coloring of `H_7` contains a monochromatic pair at distance `√3` or `2`. -/
theorem hexWheel_4col_monochromatic_sqrt3_or_2 {c : Fin 7 → Fin 4}
    (hc : ∀ e ∈ hexWheelEdges, c e.1 ≠ c e.2) :
    (∃ e ∈ hexWheelSqrt3Pairs, c e.1 = c e.2) ∨
    (∃ e ∈ hexWheelDiamPairs, c e.1 = c e.2) := by
  rcases hexWheel_4col_dichotomy hc with hsqrt3 | ⟨h14, _, _⟩
  · exact Or.inl hsqrt3
  · exact Or.inr ⟨(⟨1, by decide⟩, ⟨4, by decide⟩), by decide, h14⟩

/-! ### 13-Vertex Hexagonal Diamond Wheel `H_13` (`24` Edges in `(1/2)ℤ[√3]²`) & Color Forcing -/

/-- Exact coordinates of the 13-vertex hexagonal diamond wheel `H_13` in `(1/2)ℤ[√3]²`:
    `0..6` = inner `H_7`; `7..12` = 6 outer diamond tips at radius `√3`. -/
def hexStar13Vertex : Fin 13 → QuadInt 3 × QuadInt 3
  | ⟨0, _⟩ => (⟨0, 0⟩, ⟨0, 0⟩)
  | ⟨1, _⟩ => (⟨2, 0⟩, ⟨0, 0⟩)
  | ⟨2, _⟩ => (⟨1, 0⟩, ⟨0, 1⟩)
  | ⟨3, _⟩ => (⟨-1, 0⟩, ⟨0, 1⟩)
  | ⟨4, _⟩ => (⟨-2, 0⟩, ⟨0, 0⟩)
  | ⟨5, _⟩ => (⟨-1, 0⟩, ⟨0, -1⟩)
  | ⟨6, _⟩ => (⟨1, 0⟩, ⟨0, -1⟩)
  | ⟨7, _⟩ => (⟨3, 0⟩, ⟨0, 1⟩)
  | ⟨8, _⟩ => (⟨0, 0⟩, ⟨0, 2⟩)
  | ⟨9, _⟩ => (⟨-3, 0⟩, ⟨0, 1⟩)
  | ⟨10, _⟩ => (⟨-3, 0⟩, ⟨0, -1⟩)
  | ⟨11, _⟩ => (⟨0, 0⟩, ⟨0, -2⟩)
  | ⟨12, _⟩ => (⟨3, 0⟩, ⟨0, -1⟩)

/-- The exact 24 unit-distance edges of `H_13` (`12` of `H_7` + `12` outer diamond edges). -/
def hexStar13Edges : List (Fin 13 × Fin 13) :=
  [ -- inner H_7 (12 edges)
    (⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩),
    (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩),
    (⟨0, by decide⟩, ⟨5, by decide⟩), (⟨0, by decide⟩, ⟨6, by decide⟩),
    (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩),
    (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩),
    (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨6, by decide⟩, ⟨1, by decide⟩),
    -- 6 outer diamond tips (12 edges)
    (⟨1, by decide⟩, ⟨7, by decide⟩), (⟨2, by decide⟩, ⟨7, by decide⟩),
    (⟨2, by decide⟩, ⟨8, by decide⟩), (⟨3, by decide⟩, ⟨8, by decide⟩),
    (⟨3, by decide⟩, ⟨9, by decide⟩), (⟨4, by decide⟩, ⟨9, by decide⟩),
    (⟨4, by decide⟩, ⟨10, by decide⟩), (⟨5, by decide⟩, ⟨10, by decide⟩),
    (⟨5, by decide⟩, ⟨11, by decide⟩), (⟨6, by decide⟩, ⟨11, by decide⟩),
    (⟨6, by decide⟩, ⟨12, by decide⟩), (⟨1, by decide⟩, ⟨12, by decide⟩) ]

theorem hexStar13Edges_length : hexStar13Edges.length = 24 := rfl

theorem hexStar13_all_24_edges_unit_distance :
    ∀ e ∈ hexStar13Edges, sqDistQ3 (hexStar13Vertex e.1) (hexStar13Vertex e.2) = ⟨4, 0⟩ := by
  decide

theorem hexStar13_vertices_distinct :
    ∀ i j : Fin 13, i ≠ j → hexStar13Vertex i ≠ hexStar13Vertex j := by
  decide

/-- Certified `ExactUnitGraph` package for `H_13`. -/
def hexStar13UnitGraph : ExactUnitGraph (QuadInt 3) 13 where
  sqDist := sqDistQ3
  unitSq := ⟨4, 0⟩
  pos := hexStar13Vertex
  edges := hexStar13Edges
  edges_unit := hexStar13_all_24_edges_unit_distance
  edges_irrefl := by decide

/-- **de Grey Stage-1 `H_13` Outer-Ring Color-Forcing Theorem (`deGrey_H13_outer_color_forcing`):**
    In ANY proper 4-coloring of `H_13`, at least one of the following three structural obstructions holds:
    1. The inner `H_7` contains a monochromatic distance-`√3` pair;
    2. Some outer tip `v7..v12` shares the center's color `c 0` (yielding a monochromatic
       distance-`√3` spoke from the hub `0`); OR
    3. ALL THREE opposite outer pairs `(7,10)`, `(8,11)`, `(9,12)` (at distance `2√3`) are
       forced monochromatic (`c 7 = c 10 = c 3`, `c 8 = c 11 = c 1`, `c 9 = c 12 = c 2`)! -/
theorem deGrey_H13_outer_color_forcing {c : Fin 13 → Fin 4}
    (hc : ∀ e ∈ hexStar13Edges, c e.1 ≠ c e.2) :
    (∃ e ∈ hexWheelSqrt3Pairs, c ⟨e.1.val, by omega⟩ = c ⟨e.2.val, by omega⟩) ∨
    (∃ i : Fin 6, c ⟨7 + i.val, by omega⟩ = c ⟨0, by decide⟩) ∨
    (c ⟨7, by decide⟩ = c ⟨10, by decide⟩ ∧
     c ⟨8, by decide⟩ = c ⟨11, by decide⟩ ∧
     c ⟨9, by decide⟩ = c ⟨12, by decide⟩) := by
  have he : ∀ (i j : Fin 13), (i, j) ∈ hexStar13Edges → c i ≠ c j := fun i j h => hc (i, j) h
  let c7 : Fin 7 → Fin 4 := fun i => c ⟨i.val, by omega⟩
  have hc7 : ∀ e ∈ hexWheelEdges, c7 e.1 ≠ c7 e.2 := by
    intro e he7
    have hmem : (⟨e.1.val, by omega⟩, ⟨e.2.val, by omega⟩) ∈ hexStar13Edges := by
      revert e he7; decide
    exact hc _ hmem
  rcases hexWheel_4col_dichotomy hc7 with hsqrt3 | ⟨h14, h25, h36⟩
  · exact Or.inl hsqrt3
  · by_cases h7 : c ⟨7, by decide⟩ = c ⟨0, by decide⟩
    · exact Or.inr (Or.inl ⟨⟨0, by decide⟩, h7⟩)
    · by_cases h8 : c ⟨8, by decide⟩ = c ⟨0, by decide⟩
      · exact Or.inr (Or.inl ⟨⟨1, by decide⟩, h8⟩)
      · by_cases h9 : c ⟨9, by decide⟩ = c ⟨0, by decide⟩
        · exact Or.inr (Or.inl ⟨⟨2, by decide⟩, h9⟩)
        · by_cases h10 : c ⟨10, by decide⟩ = c ⟨0, by decide⟩
          · exact Or.inr (Or.inl ⟨⟨3, by decide⟩, h10⟩)
          · by_cases h11 : c ⟨11, by decide⟩ = c ⟨0, by decide⟩
            · exact Or.inr (Or.inl ⟨⟨4, by decide⟩, h11⟩)
            · by_cases h12_0 : c ⟨12, by decide⟩ = c ⟨0, by decide⟩
              · exact Or.inr (Or.inl ⟨⟨5, by decide⟩, h12_0⟩)
              · right; right
                have h01 := he ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
                have h02 := he ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
                have h03 := he ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
                have h12 := he ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
                have h23 := he ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
                have h17 := he ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide)
                have h27 := he ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide)
                have h28 := he ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide)
                have h38 := he ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide)
                have h39 := he ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide)
                have h49 := he ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide)
                have h410 := he ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide)
                have h510 := he ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide)
                have h511 := he ⟨5, by decide⟩ ⟨11, by decide⟩ (by decide)
                have h611 := he ⟨6, by decide⟩ ⟨11, by decide⟩ (by decide)
                have h612 := he ⟨6, by decide⟩ ⟨12, by decide⟩ (by decide)
                have h112 := he ⟨1, by decide⟩ ⟨12, by decide⟩ (by decide)
                dsimp only [c7] at h14 h25 h36
                rw [← h14] at h49 h410
                rw [← h25] at h510 h511
                rw [← h36] at h611 h612
                have h710 : c ⟨7, by decide⟩ = c ⟨10, by decide⟩ :=
                  fin4_force_eq h01 h02 h12 h7 (Ne.symm h17) (Ne.symm h27)
                    h10 (Ne.symm h410) (Ne.symm h510)
                have h811 : c ⟨8, by decide⟩ = c ⟨11, by decide⟩ :=
                  fin4_force_eq h02 h03 h23 h8 (Ne.symm h28) (Ne.symm h38)
                    h11 (Ne.symm h511) (Ne.symm h611)
                have h912 : c ⟨9, by decide⟩ = c ⟨12, by decide⟩ :=
                  fin4_force_eq h03 h01 (by
                    intro heq
                    have h61 := he ⟨6, by decide⟩ ⟨1, by decide⟩ (by decide)
                    rw [← h36] at h61
                    exact h61 heq)
                    h9 (Ne.symm h39) (Ne.symm h49)
                    h12_0 (Ne.symm h612) (Ne.symm h112)
                exact ⟨h710, h811, h912⟩

/-! ### 13-Vertex Centrosymmetric Double Moser Spindle `M_13` (`22` Edges in `(1/12)ℤ[√3, √11]²`) -/

/-- Exact coordinates of the 13-vertex centrosymmetric double Moser spindle `M_13` in `(1/12)ℤ[√3, √11]²`:
    hub `0 = (0, 0)`, upper Moser spindle `1..6`, and `180°`-rotated lower Moser spindle `7..12`. -/
def doubleMoser13Vertex : Fin 13 → Biquad311 × Biquad311
  | ⟨0, _⟩ => (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | ⟨1, _⟩ => (⟨-3, 0, 0, 1⟩, ⟨0, 1, 3, 0⟩)
  | ⟨2, _⟩ => (⟨-3, 0, 0, -1⟩, ⟨0, -1, 3, 0⟩)
  | ⟨3, _⟩ => (⟨-6, 0, 0, 0⟩, ⟨0, 0, 6, 0⟩)
  | ⟨4, _⟩ => (⟨3, 0, 0, -1⟩, ⟨0, 1, 3, 0⟩)
  | ⟨5, _⟩ => (⟨3, 0, 0, 1⟩, ⟨0, -1, 3, 0⟩)
  | ⟨6, _⟩ => (⟨6, 0, 0, 0⟩, ⟨0, 0, 6, 0⟩)
  | ⟨7, _⟩ => (⟨3, 0, 0, -1⟩, ⟨0, -1, -3, 0⟩)
  | ⟨8, _⟩ => (⟨3, 0, 0, 1⟩, ⟨0, 1, -3, 0⟩)
  | ⟨9, _⟩ => (⟨6, 0, 0, 0⟩, ⟨0, 0, -6, 0⟩)
  | ⟨10, _⟩ => (⟨-3, 0, 0, 1⟩, ⟨0, -1, -3, 0⟩)
  | ⟨11, _⟩ => (⟨-3, 0, 0, -1⟩, ⟨0, 1, -3, 0⟩)
  | ⟨12, _⟩ => (⟨-6, 0, 0, 0⟩, ⟨0, 0, -6, 0⟩)

/-- Exact 22 unit-distance edges of `M_13` (two 11-edge Moser spindles sharing hub `0`). -/
def doubleMoser13Edges : List (Fin 13 × Fin 13) :=
  [ -- upper Moser spindle
    (⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩),
    (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩),
    (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩),
    (⟨0, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩),
    (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩),
    (⟨3, by decide⟩, ⟨6, by decide⟩),
    -- lower Moser spindle
    (⟨0, by decide⟩, ⟨7, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩),
    (⟨7, by decide⟩, ⟨8, by decide⟩), (⟨7, by decide⟩, ⟨9, by decide⟩),
    (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨0, by decide⟩, ⟨10, by decide⟩),
    (⟨0, by decide⟩, ⟨11, by decide⟩), (⟨10, by decide⟩, ⟨11, by decide⟩),
    (⟨10, by decide⟩, ⟨12, by decide⟩), (⟨11, by decide⟩, ⟨12, by decide⟩),
    (⟨9, by decide⟩, ⟨12, by decide⟩) ]

theorem doubleMoser13_all_22_edges_unit_distance :
    ∀ e ∈ doubleMoser13Edges,
      Biquad311.sqDist (doubleMoser13Vertex e.1) (doubleMoser13Vertex e.2) = ⟨144, 0, 0, 0⟩ := by
  decide

theorem doubleMoser13_vertices_distinct :
    ∀ i j : Fin 13, i ≠ j → doubleMoser13Vertex i ≠ doubleMoser13Vertex j := by
  decide

/-- Certified `ExactUnitGraph` package for `M_13`. -/
def doubleMoser13UnitGraph : ExactUnitGraph Biquad311 13 where
  sqDist := Biquad311.sqDist
  unitSq := ⟨144, 0, 0, 0⟩
  pos := doubleMoser13Vertex
  edges := doubleMoser13Edges
  edges_unit := doubleMoser13_all_22_edges_unit_distance
  edges_irrefl := by decide

/-- **Double Moser Spindle `M_13` Chromatic & Tip-Forcing Theorem (`deGrey_M_spindle_13_forcing`):**
    1. `M_13` is NOT 3-colorable (proved directly via `subgraph_not_colorable_pushforward` from `moserEdges`).
    2. In ANY proper 4-coloring of `M_13`, NEITHER the upper tip pair `(3, 6)` NOR the lower tip
       pair `(9, 12)` can be monochromatic with the hub `0` (`¬ (c 3 = c 0 ∧ c 6 = c 0)` and
       `¬ (c 9 = c 0 ∧ c 12 = c 0)`), forcing at least TWO outer tips (one upper, one lower)
       to differ from `c 0`! -/
theorem deGrey_M_spindle_13_forcing :
    (¬ IsKColorable doubleMoser13Edges 3) ∧
    (∀ c : Fin 13 → Fin 4, (∀ e ∈ doubleMoser13Edges, c e.1 ≠ c e.2) →
      (c ⟨3, by decide⟩ ≠ c ⟨0, by decide⟩ ∨ c ⟨6, by decide⟩ ≠ c ⟨0, by decide⟩) ∧
      (c ⟨9, by decide⟩ ≠ c ⟨0, by decide⟩ ∨ c ⟨12, by decide⟩ ≠ c ⟨0, by decide⟩)) := by
  constructor
  · apply subgraph_not_colorable_pushforward
      (E₁ := moserEdges) (f := fun i : Fin 7 => ⟨i.val, by omega⟩) _ moserSpindle_not_3_colorable
    intro e he
    left
    revert e he; decide
  · intro c hc
    have h36 : c ⟨3, by decide⟩ ≠ c ⟨6, by decide⟩ := hc (⟨3, by decide⟩, ⟨6, by decide⟩) (by decide)
    have h912 : c ⟨9, by decide⟩ ≠ c ⟨12, by decide⟩ := hc (⟨9, by decide⟩, ⟨12, by decide⟩) (by decide)
    constructor
    · by_cases h3 : c ⟨3, by decide⟩ = c ⟨0, by decide⟩
      · right; intro h6; exact h36 (h3.trans h6.symm)
      · exact Or.inl h3
    · by_cases h9 : c ⟨9, by decide⟩ = c ⟨0, by decide⟩
      · right; intro h12; exact h912 (h9.trans h12.symm)
      · exact Or.inl h9

end ProtocolC.GolombAndDeGreyCores
