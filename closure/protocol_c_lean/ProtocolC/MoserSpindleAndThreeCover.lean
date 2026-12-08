/-!
# Protocol C (`PC-MOSER`): E11 Moser Spindle, 18-Flag Exclusion, 731/2048 Three-Cover Pigeonhole, `L^2` Replication & Lattice Non-Equilaterality

Pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — ZERO imports, ZERO Mathlib, ZERO `sorry`,
ZERO `native_decide`, ZERO custom axioms, ZERO hardcoded paths).

Formally proves the four finite combinatorial and integer-arithmetic E11 engines:
1. **Moser Spindle Non-3-Colorability** (pure structural triangle/diamond forcing, ZERO
   brute force, ZERO `native_decide`):
   - Exact 7-vertex, 11-edge Moser spindle `moserEdges` (`0-1, 0-2, 1-2, 1-3, 2-3, 0-4,
     0-5, 4-5, 4-6, 5-6, 3-6`).
   - `moser_not_3_colorable : ∀ f : Fin 7 → Fin 3, ∃ e ∈ moserEdges, f e.1 = f e.2`.
   - Tightness `moser_4_colorable` establishing `χ(Moser) = 4`.
2. **Uniform 18-Flag 5-Color Spindle Exclusion (`fcc9179e`) & 731/2048 Three-Cover Pigeonhole**:
   - Exact 18 flags (`7` outsider exclusions + `11` edge equalities) on `Fin 7 → Fin 5`.
   - Uniform proof (NO `5^7` enumeration!):
     `spindle_18_flags_cover_all`, `spindle_flag18_exists`, and base-5 word decoding
     corollary `spindle_18_flags_base5_word`.
   - Exact `731/2048 < 1/2` three-cover budget (`349 + 350 + 32 = 731`), finite set union
     pigeonhole survivor `three_cover_survivor`, and end-to-end E11 contradiction engine
     `e11_three_cover_spindle_contradiction`.
3. **Exact `L^2` Coarse-to-Fine Replication Count Identity (`4a7d6eed` / `f0f1e5c0`)**:
   - Exact 1D (`div` & `mod`) and 2D (`count2D`, block-subdivision `(I / L, J / L)` and
     periodic tiling `(I % T_c, J % T_c)`) replication identities proving fine bad count
     equals `L^2 * s`.
   - Density-cap preservation `coarse_to_fine_cap_preserved` and exact `350/2048` angular
     cap specialization `coarse_to_fine_angular_350_preserved`.
4. **Irrationality of `√3` & No Integer/Rational Square-Grid Equilateral Triangle (`P4` core)**:
   - Pure `Nat` and `Int` infinite-descent proofs `sqrt3_irrational_nat`, `sqrt3_irrational_int`.
   - Lagrange-identity proof `no_int_equilateral_triangle`, translated general version
     `no_int_equilateral_triangle_general`, and rational square-grid version
     `no_rat_equilateral_triangle`.
-/

namespace ProtocolC.MoserSpindleAndThreeCover

/-! ## Section 1: Moser Spindle Non-3-Colorability (Pure Structural Proof) -/

/-- The exact 7-vertex, 11-edge Moser spindle:
    left diamond `{0, 1, 2, 3}`, right diamond `{0, 4, 5, 6}`, bridge `(3, 6)`. -/
def moserEdges : List (Fin 7 × Fin 7) :=
  [ (0, 1), (0, 2), (1, 2), (1, 3), (2, 3),
    (0, 4), (0, 5), (4, 5), (4, 6), (5, 6),
    (3, 6) ]

theorem moserEdges_length : moserEdges.length = 11 := rfl

/-- Proper `k`-coloring predicate on the Moser spindle. -/
def IsProperColoring {k : Nat} (f : Fin 7 → Fin k) : Prop :=
  ∀ e ∈ moserEdges, f e.1 ≠ f e.2

/-- Diamond-forcing lemma in `Fin 3`: if `b ≠ c` and both `a` and `d` avoid `{b, c}`,
    then `d = a`. -/
theorem fin3_forced_eq {a b c d : Fin 3}
    (hbc : b ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hdb : d ≠ b) (hdc : d ≠ c) :
    d = a := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have hdb' : d.val ≠ b.val := fun h => hdb (Fin.ext h)
  have hdc' : d.val ≠ c.val := fun h => hdc (Fin.ext h)
  exact Fin.ext (by omega)

/-- Constructive structural proof of Moser spindle non-3-colorability:
    for every 3-coloring `f : Fin 7 → Fin 3`, explicitly exhibits a monochromatic edge
    `e ∈ moserEdges` without brute-force search or `Classical.choice`. -/
theorem moser_not_3_colorable (f : Fin 7 → Fin 3) :
    ∃ e ∈ moserEdges, f e.1 = f e.2 := by
  by_cases h01 : f 0 = f 1
  · exact ⟨(0, 1), by simp [moserEdges], h01⟩
  by_cases h02 : f 0 = f 2
  · exact ⟨(0, 2), by simp [moserEdges], h02⟩
  by_cases h12 : f 1 = f 2
  · exact ⟨(1, 2), by simp [moserEdges], h12⟩
  by_cases h13 : f 1 = f 3
  · exact ⟨(1, 3), by simp [moserEdges], h13⟩
  by_cases h23 : f 2 = f 3
  · exact ⟨(2, 3), by simp [moserEdges], h23⟩
  by_cases h04 : f 0 = f 4
  · exact ⟨(0, 4), by simp [moserEdges], h04⟩
  by_cases h05 : f 0 = f 5
  · exact ⟨(0, 5), by simp [moserEdges], h05⟩
  by_cases h45 : f 4 = f 5
  · exact ⟨(4, 5), by simp [moserEdges], h45⟩
  by_cases h46 : f 4 = f 6
  · exact ⟨(4, 6), by simp [moserEdges], h46⟩
  by_cases h56 : f 5 = f 6
  · exact ⟨(5, 6), by simp [moserEdges], h56⟩
  -- Left diamond forces `f 3 = f 0`; right diamond forces `f 6 = f 0`; hence `f 3 = f 6`.
  have h30 : f 3 = f 0 := fin3_forced_eq h12 h01 h02 (Ne.symm h13) (Ne.symm h23)
  have h60 : f 6 = f 0 := fin3_forced_eq h45 h04 h05 (Ne.symm h46) (Ne.symm h56)
  exact ⟨(3, 6), by simp [moserEdges], h30.trans h60.symm⟩

/-- Equivalent formulation: no `Fin 7 → Fin 3` is a proper coloring of the Moser spindle. -/
theorem moser_no_proper_3_coloring (f : Fin 7 → Fin 3) : ¬ IsProperColoring f := by
  intro hprop
  rcases moser_not_3_colorable f with ⟨e, he, hcol⟩
  exact hprop e he hcol

/-- Explicit proper 4-coloring of the Moser spindle (`0↦0, 1↦1, 2↦2, 3↦0, 4↦1, 5↦2, 6↦3`). -/
def moserColor4 : Fin 7 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 3

/-- Tightness: the Moser spindle IS properly 4-colorable (`χ(Moser) = 4`). -/
theorem moser_4_colorable : IsProperColoring moserColor4 := by
  intro e he
  simp only [moserEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-! ## Section 2: Uniform 18-Flag 5-Color Spindle Exclusion & 731/2048 Three-Cover Pigeonhole -/

/-- Order-preserving compression from `Fin 5 \ {f1, f2}` into `{0, 1, 2}`:
    subtracts 1 for each forbidden color strictly below `x`. -/
def compress5Val (f1 f2 x : Fin 5) : Nat :=
  x.val - (if f1.val < x.val then 1 else 0) - (if f2.val < x.val then 1 else 0)

theorem compress5Val_lt3 {f1 f2 x : Fin 5}
    (hf : f1 ≠ f2) (hx1 : x ≠ f1) (hx2 : x ≠ f2) :
    compress5Val f1 f2 x < 3 := by
  unfold compress5Val
  have hf1 := f1.isLt; have hf2 := f2.isLt; have hx := x.isLt
  have hf' : f1.val ≠ f2.val := fun h => hf (Fin.ext h)
  have hx1' : x.val ≠ f1.val := fun h => hx1 (Fin.ext h)
  have hx2' : x.val ≠ f2.val := fun h => hx2 (Fin.ext h)
  split <;> split <;> omega

theorem compress5Val_strictMono {f1 f2 x y : Fin 5}
    (hf : f1 ≠ f2) (hx1 : x ≠ f1) (hx2 : x ≠ f2) (hy1 : y ≠ f1) (hy2 : y ≠ f2)
    (hlt : x.val < y.val) :
    compress5Val f1 f2 x < compress5Val f1 f2 y := by
  unfold compress5Val
  have hf' : f1.val ≠ f2.val := fun h => hf (Fin.ext h)
  have hx1' : x.val ≠ f1.val := fun h => hx1 (Fin.ext h)
  have hx2' : x.val ≠ f2.val := fun h => hx2 (Fin.ext h)
  have hy1' : y.val ≠ f1.val := fun h => hy1 (Fin.ext h)
  have hy2' : y.val ≠ f2.val := fun h => hy2 (Fin.ext h)
  split <;> split <;> split <;> split <;> omega

theorem compress5Val_inj {f1 f2 x y : Fin 5}
    (hf : f1 ≠ f2) (hx1 : x ≠ f1) (hx2 : x ≠ f2) (hy1 : y ≠ f1) (hy2 : y ≠ f2)
    (heq : compress5Val f1 f2 x = compress5Val f1 f2 y) :
    x = y := by
  by_cases hlt1 : x.val < y.val
  · have := compress5Val_strictMono hf hx1 hx2 hy1 hy2 hlt1
    omega
  · by_cases hlt2 : y.val < x.val
    · have := compress5Val_strictMono hf hy1 hy2 hx1 hx2 hlt2
      omega
    · exact Fin.ext (by omega)

/-- Uniform diamond-forcing lemma in `Fin 5` avoiding two distinct forbidden colors `f1 ≠ f2`,
    proved directly via the order-preserving injection `compress5Val : (Fin 5 \ {f1, f2}) ↪ Fin 3`
    and `fin3_forced_eq`. -/
theorem fin5_avoid2_forced_eq {f1 f2 a b c d : Fin 5}
    (hf : f1 ≠ f2)
    (ha1 : a ≠ f1) (ha2 : a ≠ f2)
    (hb1 : b ≠ f1) (hb2 : b ≠ f2)
    (hc1 : c ≠ f1) (hc2 : c ≠ f2)
    (hd1 : d ≠ f1) (hd2 : d ≠ f2)
    (hbc : b ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hdb : d ≠ b) (hdc : d ≠ c) :
    d = a := by
  let a3 : Fin 3 := ⟨compress5Val f1 f2 a, compress5Val_lt3 hf ha1 ha2⟩
  let b3 : Fin 3 := ⟨compress5Val f1 f2 b, compress5Val_lt3 hf hb1 hb2⟩
  let c3 : Fin 3 := ⟨compress5Val f1 f2 c, compress5Val_lt3 hf hc1 hc2⟩
  let d3 : Fin 3 := ⟨compress5Val f1 f2 d, compress5Val_lt3 hf hd1 hd2⟩
  have hbc3 : b3 ≠ c3 := fun h => hbc (compress5Val_inj hf hb1 hb2 hc1 hc2 (congrArg Fin.val h))
  have hab3 : a3 ≠ b3 := fun h => hab (compress5Val_inj hf ha1 ha2 hb1 hb2 (congrArg Fin.val h))
  have hac3 : a3 ≠ c3 := fun h => hac (compress5Val_inj hf ha1 ha2 hc1 hc2 (congrArg Fin.val h))
  have hdb3 : d3 ≠ b3 := fun h => hdb (compress5Val_inj hf hd1 hd2 hb1 hb2 (congrArg Fin.val h))
  have hdc3 : d3 ≠ c3 := fun h => hdc (compress5Val_inj hf hd1 hd2 hc1 hc2 (congrArg Fin.val h))
  have hda3 : d3 = a3 := fin3_forced_eq hbc3 hab3 hac3 hdb3 hdc3
  exact compress5Val_inj hf hd1 hd2 ha1 ha2 (congrArg Fin.val hda3)

/-- Uniform 18-flag 5-color Moser spindle exclusion (`fcc9179e`, ZERO `5^7` brute force):
    for ANY 5-coloring `c : Fin 7 → Fin 5` and ANY two distinct forbidden colors `f1 ≠ f2`,
    either one of the 7 sites receives a forbidden color (`f1` or `f2`) or one of the 11
    spindle edges is monochromatic. -/
theorem spindle_18_flags_cover_all (c : Fin 7 → Fin 5) (f1 f2 : Fin 5) (hf : f1 ≠ f2) :
    (∃ i : Fin 7, c i = f1 ∨ c i = f2) ∨ (∃ e ∈ moserEdges, c e.1 = c e.2) := by
  by_cases h0 : c 0 = f1 ∨ c 0 = f2
  · exact Or.inl ⟨0, h0⟩
  by_cases h1 : c 1 = f1 ∨ c 1 = f2
  · exact Or.inl ⟨1, h1⟩
  by_cases h2 : c 2 = f1 ∨ c 2 = f2
  · exact Or.inl ⟨2, h2⟩
  by_cases h3 : c 3 = f1 ∨ c 3 = f2
  · exact Or.inl ⟨3, h3⟩
  by_cases h4 : c 4 = f1 ∨ c 4 = f2
  · exact Or.inl ⟨4, h4⟩
  by_cases h5 : c 5 = f1 ∨ c 5 = f2
  · exact Or.inl ⟨5, h5⟩
  by_cases h6 : c 6 = f1 ∨ c 6 = f2
  · exact Or.inl ⟨6, h6⟩
  have h0_1 : c 0 ≠ f1 := fun h => h0 (Or.inl h)
  have h0_2 : c 0 ≠ f2 := fun h => h0 (Or.inr h)
  have h1_1 : c 1 ≠ f1 := fun h => h1 (Or.inl h)
  have h1_2 : c 1 ≠ f2 := fun h => h1 (Or.inr h)
  have h2_1 : c 2 ≠ f1 := fun h => h2 (Or.inl h)
  have h2_2 : c 2 ≠ f2 := fun h => h2 (Or.inr h)
  have h3_1 : c 3 ≠ f1 := fun h => h3 (Or.inl h)
  have h3_2 : c 3 ≠ f2 := fun h => h3 (Or.inr h)
  have h4_1 : c 4 ≠ f1 := fun h => h4 (Or.inl h)
  have h4_2 : c 4 ≠ f2 := fun h => h4 (Or.inr h)
  have h5_1 : c 5 ≠ f1 := fun h => h5 (Or.inl h)
  have h5_2 : c 5 ≠ f2 := fun h => h5 (Or.inr h)
  have h6_1 : c 6 ≠ f1 := fun h => h6 (Or.inl h)
  have h6_2 : c 6 ≠ f2 := fun h => h6 (Or.inr h)
  by_cases e01 : c 0 = c 1
  · exact Or.inr ⟨(0, 1), by simp [moserEdges], e01⟩
  by_cases e02 : c 0 = c 2
  · exact Or.inr ⟨(0, 2), by simp [moserEdges], e02⟩
  by_cases e12 : c 1 = c 2
  · exact Or.inr ⟨(1, 2), by simp [moserEdges], e12⟩
  by_cases e13 : c 1 = c 3
  · exact Or.inr ⟨(1, 3), by simp [moserEdges], e13⟩
  by_cases e23 : c 2 = c 3
  · exact Or.inr ⟨(2, 3), by simp [moserEdges], e23⟩
  by_cases e04 : c 0 = c 4
  · exact Or.inr ⟨(0, 4), by simp [moserEdges], e04⟩
  by_cases e05 : c 0 = c 5
  · exact Or.inr ⟨(0, 5), by simp [moserEdges], e05⟩
  by_cases e45 : c 4 = c 5
  · exact Or.inr ⟨(4, 5), by simp [moserEdges], e45⟩
  by_cases e46 : c 4 = c 6
  · exact Or.inr ⟨(4, 6), by simp [moserEdges], e46⟩
  by_cases e56 : c 5 = c 6
  · exact Or.inr ⟨(5, 6), by simp [moserEdges], e56⟩
  have h30 : c 3 = c 0 :=
    fin5_avoid2_forced_eq hf h0_1 h0_2 h1_1 h1_2 h2_1 h2_2 h3_1 h3_2
      e12 e01 e02 (Ne.symm e13) (Ne.symm e23)
  have h60 : c 6 = c 0 :=
    fin5_avoid2_forced_eq hf h0_1 h0_2 h4_1 h4_2 h5_1 h5_2 h6_1 h6_2
      e45 e04 e05 (Ne.symm e46) (Ne.symm e56)
  exact Or.inr ⟨(3, 6), by simp [moserEdges], h30.trans h60.symm⟩

/-- Exact 18-flag predicate indexed by `j : Fin 18` matching `fcc9179e`:
    - `0..6`: site `j` receives one of the two forbidden colors `{f1, f2}`,
    - `7..17`: spindle edge `j - 7` (`0-1, 0-2, 1-2, 1-3, 2-3, 0-4, 0-5, 4-5, 4-6, 5-6, 3-6`)
      is monochromatic. -/
def spindleFlag (f1 f2 : Fin 5) (c : Fin 7 → Fin 5) (j : Fin 18) : Prop :=
  match j.val with
  | 0  => c 0 = f1 ∨ c 0 = f2
  | 1  => c 1 = f1 ∨ c 1 = f2
  | 2  => c 2 = f1 ∨ c 2 = f2
  | 3  => c 3 = f1 ∨ c 3 = f2
  | 4  => c 4 = f1 ∨ c 4 = f2
  | 5  => c 5 = f1 ∨ c 5 = f2
  | 6  => c 6 = f1 ∨ c 6 = f2
  | 7  => c 0 = c 1
  | 8  => c 0 = c 2
  | 9  => c 1 = c 2
  | 10 => c 1 = c 3
  | 11 => c 2 = c 3
  | 12 => c 0 = c 4
  | 13 => c 0 = c 5
  | 14 => c 4 = c 5
  | 15 => c 4 = c 6
  | 16 => c 5 = c 6
  | _  => c 3 = c 6

/-- Every 5-coloring of the 7 spindle sites fires at least one of the 18 flags (`0..17`). -/
theorem spindle_flag18_exists (c : Fin 7 → Fin 5) (f1 f2 : Fin 5) (hf : f1 ≠ f2) :
    ∃ j : Fin 18, spindleFlag f1 f2 c j := by
  rcases spindle_18_flags_cover_all c f1 f2 hf with ⟨⟨i, hi⟩, hsite⟩ | ⟨e, he, hedge⟩
  · match i, hi with
    | 0, _ => exact ⟨⟨0, by decide⟩, by simpa [spindleFlag] using hsite⟩
    | 1, _ => exact ⟨⟨1, by decide⟩, by simpa [spindleFlag] using hsite⟩
    | 2, _ => exact ⟨⟨2, by decide⟩, by simpa [spindleFlag] using hsite⟩
    | 3, _ => exact ⟨⟨3, by decide⟩, by simpa [spindleFlag] using hsite⟩
    | 4, _ => exact ⟨⟨4, by decide⟩, by simpa [spindleFlag] using hsite⟩
    | 5, _ => exact ⟨⟨5, by decide⟩, by simpa [spindleFlag] using hsite⟩
    | 6, _ => exact ⟨⟨6, by decide⟩, by simpa [spindleFlag] using hsite⟩
  · simp only [moserEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨7, by decide⟩, by simpa [spindleFlag] using hedge⟩
    · exact ⟨⟨8, by decide⟩, by simpa [spindleFlag] using hedge⟩
    · exact ⟨⟨9, by decide⟩, by simpa [spindleFlag] using hedge⟩
    · exact ⟨⟨10, by decide⟩, by simpa [spindleFlag] using hedge⟩
    · exact ⟨⟨11, by decide⟩, by simpa [spindleFlag] using hedge⟩
    · exact ⟨⟨12, by decide⟩, by simpa [spindleFlag] using hedge⟩
    · exact ⟨⟨13, by decide⟩, by simpa [spindleFlag] using hedge⟩
    · exact ⟨⟨14, by decide⟩, by simpa [spindleFlag] using hedge⟩
    · exact ⟨⟨15, by decide⟩, by simpa [spindleFlag] using hedge⟩
    · exact ⟨⟨16, by decide⟩, by simpa [spindleFlag] using hedge⟩
    · exact ⟨⟨17, by decide⟩, by simpa [spindleFlag] using hedge⟩

/-- Base-5 digit extraction matching `digit(5, w, k)` in `fcc9179e`. -/
def base5ColorWord (w : Nat) (i : Fin 7) : Fin 5 :=
  ⟨(w / 5 ^ i.val) % 5, Nat.mod_lt _ (by decide)⟩

/-- Uniform base-5 word corollary: EVERY natural number `w` (covering all `5^7 = 78,125`
    color words without brute-force enumeration!) fires at least one of the 18 canonical
    flags for forbidden colors `{3, 4}` (leaving palette `{0, 1, 2}`). -/
theorem spindle_18_flags_base5_word (w : Nat) :
    ∃ j : Fin 18, spindleFlag 3 4 (base5ColorWord w) j :=
  spindle_flag18_exists (base5ColorWord w) 3 4 (by decide)

/-! ### Exact `731/2048 < 1/2` Three-Cover Pigeonhole Survivor Theorems -/

theorem three_cover_num_sum : 349 + 350 + 32 = 731 := rfl

theorem three_cover_lt_half : 2 * 731 < 2048 := by decide

theorem relaxed_bucket_sum : 349 + 148 + 0 = 497 := rfl

/-- Exact integer three-cover pigeonhole arithmetic:
    `2048 * u ≤ 349 * N`, `2048 * a ≤ 350 * N`, `2048 * s ≤ 32 * N`, `N ≥ 1` imply
    `u + a + s < N` (in fact `2 * (u + a + s) < N`). -/
theorem three_cover_budget_lt {N u a s : Nat}
    (hu : 2048 * u ≤ 349 * N)
    (ha : 2048 * a ≤ 350 * N)
    (hs : 2048 * s ≤ 32 * N)
    (hN : 1 ≤ N) :
    u + a + s < N := by
  omega

/-- Stronger half-measure margin: `2 * (u + a + s) < N` (strictly over half survive!). -/
theorem three_cover_budget_lt_half {N u a s : Nat}
    (hu : 2048 * u ≤ 349 * N)
    (ha : 2048 * a ≤ 350 * N)
    (hs : 2048 * s ≤ 32 * N)
    (hN : 1 ≤ N) :
    2 * (u + a + s) < N := by
  omega

/-- Exact finite cardinality counter on `[0, N)` matching `cnt_zero` / `cnt_back` of `P4-1`. -/
def countLt (P : Nat → Bool) : Nat → Nat
  | 0     => 0
  | n + 1 => countLt P n + if P n then 1 else 0

theorem countLt_le_n (P : Nat → Bool) (N : Nat) : countLt P N ≤ N := by
  induction N with
  | zero => simp [countLt]
  | succ n ih =>
    simp only [countLt]
    cases P n <;> simp <;> omega

theorem countLt_eq_n_of_all {P : Nat → Bool} {N : Nat}
    (hall : ∀ x, x < N → P x = true) :
    countLt P N = N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [countLt, hall n (Nat.lt_succ_self n), ↓reduceIte]
    have hprev := ih (fun x hx => hall x (Nat.lt_trans hx (Nat.lt_succ_self n)))
    omega

/-- Constructive finite pigeonhole principle: if `countLt P N < N`, then there exists
    `x < N` with `P x = false`. -/
theorem exists_false_of_countLt_lt {P : Nat → Bool} {N : Nat}
    (hlt : countLt P N < N) :
    ∃ x, x < N ∧ P x = false := by
  induction N with
  | zero => omega
  | succ n ih =>
    cases hPn : P n with
    | false => exact ⟨n, Nat.lt_succ_self n, hPn⟩
    | true =>
      simp only [countLt, hPn, ↓reduceIte] at hlt
      rcases ih (by omega) with ⟨x, hx, hPx⟩
      exact ⟨x, Nat.lt_trans hx (Nat.lt_succ_self n), hPx⟩

/-- Subadditivity of `countLt` under Boolean union `||`. -/
theorem countLt_or_le (P Q : Nat → Bool) (N : Nat) :
    countLt (fun x => P x || Q x) N ≤ countLt P N + countLt Q N := by
  induction N with
  | zero => simp [countLt]
  | succ n ih =>
    simp only [countLt]
    by_cases hPn : P n = true <;> by_cases hQn : Q n = true <;>
      simp [hPn, hQn] <;> omega

/-- Subadditivity of `countLt` under 3-way Boolean union. -/
theorem countLt_or3_le (B1 B2 B3 : Nat → Bool) (N : Nat) :
    countLt (fun x => B1 x || B2 x || B3 x) N ≤
      countLt B1 N + countLt B2 N + countLt B3 N := by
  have h1 := countLt_or_le (fun x => B1 x || B2 x) B3 N
  have h2 := countLt_or_le B1 B2 N
  omega

/-- Finite three-cover pigeonhole survivor theorem:
    if three bad sets `B1, B2, B3 ⊆ [0, N)` satisfy the `349/2048`, `350/2048`, and `32/2048`
    density caps and `N ≥ 1`, then there exists a surviving translation `x < N` outside
    all three bad sets (`B1 x = false ∧ B2 x = false ∧ B3 x = false`). -/
theorem three_cover_survivor {N : Nat} (B1 B2 B3 : Nat → Bool)
    (h1 : 2048 * countLt B1 N ≤ 349 * N)
    (h2 : 2048 * countLt B2 N ≤ 350 * N)
    (h3 : 2048 * countLt B3 N ≤ 32 * N)
    (hN : 1 ≤ N) :
    ∃ x, x < N ∧ B1 x = false ∧ B2 x = false ∧ B3 x = false := by
  have hsum : countLt B1 N + countLt B2 N + countLt B3 N < N :=
    three_cover_budget_lt h1 h2 h3 hN
  have hunion : countLt (fun x => B1 x || B2 x || B3 x) N < N :=
    Nat.lt_of_le_of_lt (countLt_or3_le B1 B2 B3 N) hsum
  rcases exists_false_of_countLt_lt hunion with ⟨x, hx, hfalse⟩
  cases hB1 : B1 x <;> cases hB2 : B2 x <;> cases hB3 : B3 x <;>
    simp [hB1, hB2, hB3] at hfalse
  exact ⟨x, hx, hB1, hB2, hB3⟩

/-- End-to-end E11 spindle + three-cover contradiction engine (`P6-3c` / `P8-2` `-> False`):
    if every translation `x < N` whose 7-site spindle coloring triggers any of the 18 flags
    lies in `B_birth ∪ B_ang ∪ B_sep`, and the three buckets satisfy the `349/2048`, `350/2048`,
    and `32/2048` caps on `N ≥ 1`, contradiction. -/
theorem e11_three_cover_spindle_contradiction {N : Nat}
    (color : Nat → Fin 7 → Fin 5) (f1 f2 : Fin 5) (hf : f1 ≠ f2)
    (B_birth B_ang B_sep : Nat → Bool)
    (h_birth : 2048 * countLt B_birth N ≤ 349 * N)
    (h_ang   : 2048 * countLt B_ang N ≤ 350 * N)
    (h_sep   : 2048 * countLt B_sep N ≤ 32 * N)
    (hN      : 1 ≤ N)
    (h_route : ∀ x, x < N → ∀ j : Fin 18, spindleFlag f1 f2 (color x) j →
                 B_birth x = true ∨ B_ang x = true ∨ B_sep x = true) :
    False := by
  rcases three_cover_survivor B_birth B_ang B_sep h_birth h_ang h_sep hN with
    ⟨x, hx, hb, ha, hs⟩
  rcases spindle_flag18_exists (color x) f1 f2 hf with ⟨j, hj⟩
  rcases h_route x hx j hj with h | h | h
  · rw [hb] at h; cases h
  · rw [ha] at h; cases h
  · rw [hs] at h; cases h

/-! ## Section 3: Exact `L^2` Coarse-to-Fine Replication Count Identity (`4a7d6eed` / `f0f1e5c0`) -/

/-- Additive interval split for `countLt`:
    `countLt P (a + b) = countLt P a + countLt (fun k => P (a + k)) b`. -/
theorem countLt_add (P : Nat → Bool) (a b : Nat) :
    countLt P (a + b) = countLt P a + countLt (fun k => P (a + k)) b := by
  induction b with
  | zero => simp [countLt]
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [countLt]
    omega

/-- Constant-value count on `[0, L)`. -/
theorem countLt_const (b : Bool) (L : Nat) :
    countLt (fun _ => b) L = if b then L else 0 := by
  induction L with
  | zero => cases b <;> rfl
  | succ k ih =>
    simp only [countLt, ih]
    cases b <;> simp

/-- Congruence of `countLt` when two predicates agree on `[0, N)`. -/
theorem countLt_congr {P Q : Nat → Bool} {N : Nat}
    (h : ∀ x, x < N → P x = Q x) :
    countLt P N = countLt Q N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [countLt, h n (Nat.lt_succ_self n)]
    rw [ih (fun x hx => h x (Nat.lt_trans hx (Nat.lt_succ_self n)))]

/-- Exact 1D block-subdivision replication identity:
    for `L ≥ 1`, lifting `P` via `x ↦ P (x / L)` on `[0, L * M)` multiplies the count by `L`. -/
theorem countLt_div_exact (P : Nat → Bool) {L : Nat} (hL : 1 ≤ L) (M : Nat) :
    countLt (fun x => P (x / L)) (L * M) = L * countLt P M := by
  have hLpos : 0 < L := hL
  induction M with
  | zero => simp [countLt]
  | succ m ih =>
    have hmul : L * (m + 1) = L * m + L := by rw [Nat.mul_succ]
    rw [hmul, countLt_add, ih]
    have hblock :
        countLt (fun k => P ((L * m + k) / L)) L = countLt (fun _ => P m) L := by
      apply countLt_congr
      intro k hk
      have hdiv : (L * m + k) / L = m := by
        rw [Nat.mul_add_div hLpos, Nat.div_eq_of_lt hk, Nat.add_zero]
      rw [hdiv]
    rw [hblock, countLt_const]
    simp only [countLt]
    cases P m <;> simp [Nat.mul_add]

/-- Exact 1D periodic-tiling replication identity:
    for `M ≥ 1`, lifting `P` via `x ↦ P (x % M)` on `[0, L * M)` multiplies the count by `L`. -/
theorem countLt_mod_exact (P : Nat → Bool) (L M : Nat) :
    countLt (fun x => P (x % M)) (L * M) = L * countLt P M := by
  induction L with
  | zero => simp [countLt]
  | succ l ih =>
    have hmul : (l + 1) * M = l * M + M := by rw [Nat.succ_mul]
    rw [hmul, countLt_add, ih]
    have hblock :
        countLt (fun k => P ((l * M + k) % M)) M = countLt P M := by
      apply countLt_congr
      intro k hk
      have hmod : (l * M + k) % M = k := by
        rw [Nat.mul_comm l M, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      rw [hmod]
    rw [hblock, Nat.succ_mul]

/-- Exact 2D grid cardinality counter over `[0, W) × [0, H)`. -/
def count2D (P : Nat → Nat → Bool) : Nat → Nat → Nat
  | 0, _     => 0
  | w + 1, H => count2D P w H + countLt (fun j => P w j) H

theorem count2D_add_rows (P : Nat → Nat → Bool) (a b H : Nat) :
    count2D P (a + b) H = count2D P a H + count2D (fun i j => P (a + i) j) b H := by
  induction b with
  | zero => simp [count2D]
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [count2D]
    omega

theorem count2D_const_rows (f : Nat → Bool) (L H : Nat) :
    count2D (fun _ j => f j) L H = L * countLt f H := by
  induction L with
  | zero => simp [count2D]
  | succ k ih =>
    simp only [count2D, ih, Nat.succ_mul]

theorem count2D_congr {P Q : Nat → Nat → Bool} {W H : Nat}
    (h : ∀ i j, i < W → j < H → P i j = Q i j) :
    count2D P W H = count2D Q W H := by
  induction W with
  | zero => rfl
  | succ w ih =>
    simp only [count2D]
    rw [ih (fun i j hi hj => h i j (Nat.lt_trans hi (Nat.lt_succ_self w)) hj)]
    rw [countLt_congr (fun j hj => h w j (Nat.lt_succ_self w) hj)]

/-- Exact row-major bijection between 1D count on `[0, W * H)` and 2D count on `[0, W) × [0, H)`. -/
theorem countLt_rowMajor_eq_count2D (P : Nat → Nat → Bool) (W : Nat) {H : Nat} (hH : 1 ≤ H) :
    countLt (fun idx => P (idx / H) (idx % H)) (W * H) = count2D P W H := by
  have hHpos : 0 < H := hH
  induction W with
  | zero => simp [countLt, count2D]
  | succ w ih =>
    have hmul : (w + 1) * H = w * H + H := by rw [Nat.succ_mul]
    rw [hmul, countLt_add, ih]
    simp only [count2D]
    have hrow :
        countLt (fun k => P ((w * H + k) / H) ((w * H + k) % H)) H =
          countLt (fun k => P w k) H := by
      apply countLt_congr
      intro k hk
      have hdiv : (w * H + k) / H = w := by
        rw [Nat.mul_comm w H, Nat.mul_add_div hHpos, Nat.div_eq_of_lt hk, Nat.add_zero]
      have hmod : (w * H + k) % H = k := by
        rw [Nat.mul_comm w H, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      rw [hdiv, hmod]
    rw [hrow]

/-- Exact 2D `L^2` block-subdivision replication identity:
    lifting coarse bad set `B_c` on `T_c × T_c` to `(I / L, J / L)` on `(L * T_c) × (L * T_c)`
    gives exact fine bad count `L^2 * count2D B_c T_c T_c`. -/
theorem coarse_to_fine_block_count_exact (B_c : Nat → Nat → Bool)
    {L : Nat} (hL : 1 ≤ L) (T_c : Nat) :
    count2D (fun I J => B_c (I / L) (J / L)) (L * T_c) (L * T_c) =
      L * L * count2D B_c T_c T_c := by
  have hLpos : 0 < L := hL
  -- First factor out the horizontal (column) replication across any number of rows.
  have hrows : ∀ W : Nat,
      count2D (fun I J => B_c (I / L) (J / L)) (L * W) (L * T_c) =
        L * L * count2D B_c W T_c := by
    intro W
    induction W with
    | zero => simp [count2D]
    | succ w ih =>
      have hmul : L * (w + 1) = L * w + L := by rw [Nat.mul_succ]
      rw [hmul, count2D_add_rows, ih]
      have hstrip :
          count2D (fun i J => B_c ((L * w + i) / L) (J / L)) L (L * T_c) =
            count2D (fun _ J => B_c w (J / L)) L (L * T_c) := by
        apply count2D_congr
        intro i J hi _
        have hdiv : (L * w + i) / L = w := by
          rw [Nat.mul_add_div hLpos, Nat.div_eq_of_lt hi, Nat.add_zero]
        rw [hdiv]
      rw [hstrip, count2D_const_rows, countLt_div_exact (B_c w) hL T_c]
      simp only [count2D]
      rw [Nat.mul_add, ← Nat.mul_assoc L L]
  exact hrows T_c

/-- Exact 2D `L^2` periodic-tiling replication identity:
    lifting coarse bad set `B_c` on `T_c × T_c` to `(I % T_c, J % T_c)` on `(L * T_c) × (L * T_c)`
    gives exact fine bad count `L^2 * count2D B_c T_c T_c`. -/
theorem coarse_to_fine_periodic_count_exact (B_c : Nat → Nat → Bool)
    (L T_c : Nat) :
    count2D (fun I J => B_c (I % T_c) (J % T_c)) (L * T_c) (L * T_c) =
      L * L * count2D B_c T_c T_c := by
  have hcol : ∀ W : Nat,
      count2D (fun I J => B_c (I % T_c) (J % T_c)) W (L * T_c) =
        L * count2D (fun I j => B_c (I % T_c) j) W T_c := by
    intro W
    induction W with
    | zero => simp [count2D]
    | succ w ih =>
      simp only [count2D, ih, countLt_mod_exact (B_c (w % T_c)) L T_c, Nat.mul_add]
  rw [hcol (L * T_c)]
  have hrow : ∀ K : Nat,
      count2D (fun I j => B_c (I % T_c) j) (K * T_c) T_c =
        K * count2D B_c T_c T_c := by
    intro K
    induction K with
    | zero => simp [count2D]
    | succ k ih =>
      have hmul : (k + 1) * T_c = k * T_c + T_c := by rw [Nat.succ_mul]
      rw [hmul, count2D_add_rows, ih]
      have htile :
          count2D (fun i j => B_c ((k * T_c + i) % T_c) j) T_c T_c = count2D B_c T_c T_c := by
        apply count2D_congr
        intro i j hi _
        have hmod : (k * T_c + i) % T_c = i := by
          rw [Nat.mul_comm k T_c, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
        rw [hmod]
      rw [htile, Nat.succ_mul]
  rw [hrow L, ← Nat.mul_assoc]

/-- Exact 1D flat `L^2` replication on `[0, (L * T_c)^2)` via `idx ↦ B_c (idx / L^2)`
    (matching `[0, T_coarse^2) → [0, (L * T_coarse)^2)` directly). -/
theorem coarse_to_fine_linear_div_exact (B_c : Nat → Bool)
    {L : Nat} (hL : 1 ≤ L) (T_c : Nat) :
    countLt (fun idx => B_c (idx / (L * L))) ((L * T_c) * (L * T_c)) =
      (L * L) * countLt B_c (T_c * T_c) := by
  have hsq : (L * T_c) * (L * T_c) = (L * L) * (T_c * T_c) := by
    rw [Nat.mul_assoc L T_c (L * T_c), Nat.mul_left_comm T_c L T_c, ← Nat.mul_assoc L L (T_c * T_c)]
  have hL2 : 1 ≤ L * L := Nat.mul_le_mul hL hL
  rw [hsq]
  exact countLt_div_exact B_c hL2 (T_c * T_c)

/-- Exact 1D flat `L^2` periodic replication on `[0, (L * T_c)^2)` via `idx ↦ B_c (idx % T_c^2)`. -/
theorem coarse_to_fine_linear_mod_exact (B_c : Nat → Bool)
    (L T_c : Nat) :
    countLt (fun idx => B_c (idx % (T_c * T_c))) ((L * T_c) * (L * T_c)) =
      (L * L) * countLt B_c (T_c * T_c) := by
  have hsq : (L * T_c) * (L * T_c) = (L * L) * (T_c * T_c) := by
    rw [Nat.mul_assoc L T_c (L * T_c), Nat.mul_left_comm T_c L T_c, ← Nat.mul_assoc L L (T_c * T_c)]
  rw [hsq]
  exact countLt_mod_exact B_c (L * L) (T_c * T_c)

/-- General density-cap invariance under `L^2` coarse-to-fine grid replication. -/
theorem coarse_to_fine_cap_preserved {L T_c s num den : Nat}
    (hcap : den * s ≤ num * (T_c * T_c)) :
    den * (L * L * s) ≤ num * ((L * T_c) * (L * T_c)) := by
  have hmul : (L * L) * (den * s) ≤ (L * L) * (num * (T_c * T_c)) :=
    Nat.mul_le_mul_left (L * L) hcap
  have hlhs : den * (L * L * s) = (L * L) * (den * s) := by
    rw [Nat.mul_left_comm den (L * L) s]
  have hrhs : num * ((L * T_c) * (L * T_c)) = (L * L) * (num * (T_c * T_c)) := by
    have hsq : (L * T_c) * (L * T_c) = (L * L) * (T_c * T_c) := by
      rw [Nat.mul_assoc L T_c (L * T_c), Nat.mul_left_comm T_c L T_c, ← Nat.mul_assoc L L (T_c * T_c)]
    rw [hsq, Nat.mul_left_comm num (L * L) (T_c * T_c)]
  rw [hlhs, hrhs]
  exact hmul

/-- Exact E11 `350/2048` angular density cap preservation (`4a7d6eed` / `f0f1e5c0`):
    `2048 * s ≤ 350 * T_c^2 → 2048 * (L^2 * s) ≤ 350 * (L * T_c)^2`. -/
theorem coarse_to_fine_angular_350_preserved {L T_c s : Nat}
    (hcap : 2048 * s ≤ 350 * (T_c * T_c)) :
    2048 * (L * L * s) ≤ 350 * ((L * T_c) * (L * T_c)) :=
  coarse_to_fine_cap_preserved hcap

/-! ## Section 4: Irrationality of `√3` & No Square-Grid Equilateral Triangle (`P4` Core) -/

/-- If `3 ∣ n^2`, then `3 ∣ n` (pure `Nat` modular arithmetic). -/
theorem mod3_zero_of_sq_mod3_zero (n : Nat) (h : (n * n) % 3 = 0) : n % 3 = 0 := by
  have hdecomp : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hrem : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hsq_mod : (n * n) % 3 = ((n % 3) * (n % 3)) % 3 := by
    rw [Nat.mul_mod]
  rw [hsq_mod] at h
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with h0 | h1 | h2
  · exact h0
  · rw [h1] at h; contradiction
  · rw [h2] at h; contradiction

/-- Pure `Nat` irrationality of `√3` via strong infinite descent:
    `a^2 = 3 * b^2 → a = 0 ∧ b = 0`. -/
theorem sqrt3_irrational_nat : ∀ a b : Nat, a * a = 3 * (b * b) → a = 0 ∧ b = 0 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b heq
    by_cases ha0 : a = 0
    · subst ha0
      have hb2 : b * b = 0 := by omega
      have hb0 : b = 0 := by
        cases b with
        | zero => rfl
        | succ k => simp [Nat.succ_mul] at hb2
      exact ⟨rfl, hb0⟩
    · have ha_sq_mod : (a * a) % 3 = 0 := by
        rw [heq, Nat.mul_mod_right]
      have ha_mod : a % 3 = 0 := mod3_zero_of_sq_mod3_zero a ha_sq_mod
      have ha_eq : a = 3 * (a / 3) := by
        have h := Nat.div_add_mod a 3
        omega
      let a' := a / 3
      have ha_def : a = 3 * a' := ha_eq
      have h9 : 9 * (a' * a') = 3 * (b * b) := by
        have h1 : (3 * a') * (3 * a') = 9 * (a' * a') := by
          calc
            (3 * a') * (3 * a') = 3 * (a' * (3 * a')) := Nat.mul_assoc 3 a' (3 * a')
            _ = 3 * (3 * (a' * a')) := by rw [Nat.mul_left_comm a' 3 a']
            _ = 9 * (a' * a') := by rw [← Nat.mul_assoc]
        rw [← h1, ← ha_def]
        exact heq
      have hb_eq_3a : b * b = 3 * (a' * a') := by omega
      have hb_sq_mod : (b * b) % 3 = 0 := by
        rw [hb_eq_3a, Nat.mul_mod_right]
      have hb_mod : b % 3 = 0 := mod3_zero_of_sq_mod3_zero b hb_sq_mod
      let b' := b / 3
      have hb_def : b = 3 * b' := by
        have h := Nat.div_add_mod b 3
        omega
      have h9b : 9 * (b' * b') = 3 * (a' * a') := by
        have h1 : (3 * b') * (3 * b') = 9 * (b' * b') := by
          calc
            (3 * b') * (3 * b') = 3 * (b' * (3 * b')) := Nat.mul_assoc 3 b' (3 * b')
            _ = 3 * (3 * (b' * b')) := by rw [Nat.mul_left_comm b' 3 b']
            _ = 9 * (b' * b') := by rw [← Nat.mul_assoc]
        rw [← h1, ← hb_def]
        exact hb_eq_3a
      have hsub : a' * a' = 3 * (b' * b') := by omega
      have ha'_lt : a' < a := by
        have hpos : 0 < a := Nat.pos_of_ne_zero ha0
        exact Nat.div_lt_self hpos (by decide)
      have ⟨ha'0, _⟩ := ih a' ha'_lt b' hsub
      have ha_zero : a = 0 := by rw [ha_def, ha'0]
      exact False.elim (ha0 ha_zero)

private theorem int_mul_self_natAbs (z : Int) :
    (z * z).natAbs = z.natAbs * z.natAbs := by
  exact Int.natAbs_mul z z

/-- Pure `Int` irrationality of `√3`: `a^2 = 3 * b^2 → a = 0 ∧ b = 0`. -/
theorem sqrt3_irrational_int (a b : Int) (heq : a * a = 3 * (b * b)) :
    a = 0 ∧ b = 0 := by
  have hnat : a.natAbs * a.natAbs = 3 * (b.natAbs * b.natAbs) := by
    have h1 : (a * a).natAbs = (3 * (b * b)).natAbs := congrArg Int.natAbs heq
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h1
    exact h1
  rcases sqrt3_irrational_nat a.natAbs b.natAbs hnat with ⟨ha, hb⟩
  exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb⟩

/-- Lagrange's 2D identity in `Int`:
    `(x*u + y*v)^2 + (x*v - y*u)^2 = (x^2 + y^2) * (u^2 + v^2)`. -/
theorem lagrange_2d_int (x y u v : Int) :
    (x * u + y * v) * (x * u + y * v) + (x * v - y * u) * (x * v - y * u) =
      (x * x + y * y) * (u * u + v * v) := by
  have h1 : (x * u + y * v) * (x * u + y * v) =
      x * x * (u * u) + 2 * (x * y * u * v) + y * y * (v * v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have c1 : x * u * (x * u) = x * x * (u * u) := by
      rw [Int.mul_assoc x u (x * u), Int.mul_left_comm u x u, ← Int.mul_assoc x x (u * u)]
    have c2 : y * v * (y * v) = y * y * (v * v) := by
      rw [Int.mul_assoc y v (y * v), Int.mul_left_comm v y v, ← Int.mul_assoc y y (v * v)]
    have c3 : x * u * (y * v) = x * y * u * v := by
      rw [Int.mul_assoc x u (y * v), Int.mul_left_comm u y v, ← Int.mul_assoc x y (u * v),
          ← Int.mul_assoc (x * y) u v]
    have c4 : y * v * (x * u) = x * y * u * v := by
      rw [Int.mul_comm (y * v) (x * u), c3]
    rw [c1, c2, c3, c4]
    omega
  have h2 : (x * v - y * u) * (x * v - y * u) =
      x * x * (v * v) - 2 * (x * y * u * v) + y * y * (u * u) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : x * v * (x * v) = x * x * (v * v) := by
      rw [Int.mul_assoc x v (x * v), Int.mul_left_comm v x v, ← Int.mul_assoc x x (v * v)]
    have c2 : y * u * (y * u) = y * y * (u * u) := by
      rw [Int.mul_assoc y u (y * u), Int.mul_left_comm u y u, ← Int.mul_assoc y y (u * u)]
    have c3 : x * v * (y * u) = x * y * u * v := by
      rw [Int.mul_assoc x v (y * u), Int.mul_left_comm v y u, Int.mul_comm v u,
          ← Int.mul_assoc x y (u * v), ← Int.mul_assoc (x * y) u v]
    have c4 : y * u * (x * v) = x * y * u * v := by
      rw [Int.mul_comm (y * u) (x * v), c3]
    rw [c1, c2, c3, c4]
    omega
  have h3 : (x * x + y * y) * (u * u + v * v) =
      x * x * (u * u) + x * x * (v * v) + y * y * (u * u) + y * y * (v * v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  rw [h1, h2, h3]
  omega

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))

/-- Helper: `x^2 + y^2 = 0` in `Int` implies `x = 0 ∧ y = 0`. -/
theorem int_sq_add_sq_eq_zero {x y : Int} (h : x * x + y * y = 0) :
    x = 0 ∧ y = 0 := by
  have hx : 0 ≤ x * x := int_sq_nonneg x
  have hy : 0 ≤ y * y := int_sq_nonneg y
  have hx0 : x * x = 0 := by omega
  have hy0 : y * y = 0 := by omega
  have hx_nat : x.natAbs * x.natAbs = 0 := by
    have h1 := congrArg Int.natAbs hx0
    rw [Int.natAbs_mul] at h1
    exact h1
  have hy_nat : y.natAbs * y.natAbs = 0 := by
    have h1 := congrArg Int.natAbs hy0
    rw [Int.natAbs_mul] at h1
    exact h1
  have hx' : x.natAbs = 0 := by
    cases hxn : x.natAbs with
    | zero => rfl
    | succ k => rw [hxn] at hx_nat; simp [Nat.succ_mul] at hx_nat
  have hy' : y.natAbs = 0 := by
    cases hyn : y.natAbs with
    | zero => rfl
    | succ k => rw [hyn] at hy_nat; simp [Nat.succ_mul] at hy_nat
  exact ⟨Int.natAbs_eq_zero.mp hx', Int.natAbs_eq_zero.mp hy'⟩

/-- **No Integer Square-Grid Equilateral Triangle (`P4` core)**:
    if `(0, 0), (x, y), (u, v) ∈ ℤ²` satisfy
    `x^2 + y^2 = u^2 + v^2 = (x - u)^2 + (y - v)^2`,
    then `x = 0 ∧ y = 0 ∧ u = 0 ∧ v = 0`. -/
theorem no_int_equilateral_triangle (x y u v : Int)
    (h1 : x * x + y * y = u * u + v * v)
    (h2 : x * x + y * y = (x - u) * (x - u) + (y - v) * (y - v)) :
    x = 0 ∧ y = 0 ∧ u = 0 ∧ v = 0 := by
  let d : Int := x * x + y * y
  have hd_eq : u * u + v * v = d := h1.symm
  -- Expand `(x - u)^2 + (y - v)^2 = d` to get `2 * (x * u + y * v) = d`.
  have hdot : 2 * (x * u + y * v) = d := by
    have hexp : (x - u) * (x - u) + (y - v) * (y - v) =
        (x * x + y * y) + (u * u + v * v) - 2 * (x * u + y * v) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c1 : u * x = x * u := Int.mul_comm u x
      have c2 : v * y = y * v := Int.mul_comm v y
      rw [c1, c2]
      omega
    have h2' : d = (x * x + y * y) + (u * u + v * v) - 2 * (x * u + y * v) := by
      rw [← hexp]; exact h2
    omega
  -- Apply Lagrange's identity and multiply by 4: `(2 * (x*v - y*u))^2 = 3 * d^2`.
  have hlag := lagrange_2d_int x y u v
  have hlag_d :
      (x * u + y * v) * (x * u + y * v) + (x * v - y * u) * (x * v - y * u) = d * d := by
    rw [hlag, hd_eq]
  have h4 :
      (2 * (x * u + y * v)) * (2 * (x * u + y * v)) +
        (2 * (x * v - y * u)) * (2 * (x * v - y * u)) = 4 * (d * d) := by
    have s1 : (2 * (x * u + y * v)) * (2 * (x * u + y * v)) =
        4 * ((x * u + y * v) * (x * u + y * v)) := by
      have t := Int.mul_assoc 2 (x * u + y * v) (2 * (x * u + y * v))
      have t2 := Int.mul_left_comm (x * u + y * v) 2 (x * u + y * v)
      have t3 := Int.mul_assoc 2 2 ((x * u + y * v) * (x * u + y * v))
      omega
    have s2 : (2 * (x * v - y * u)) * (2 * (x * v - y * u)) =
        4 * ((x * v - y * u) * (x * v - y * u)) := by
      have t := Int.mul_assoc 2 (x * v - y * u) (2 * (x * v - y * u))
      have t2 := Int.mul_left_comm (x * v - y * u) 2 (x * v - y * u)
      have t3 := Int.mul_assoc 2 2 ((x * v - y * u) * (x * v - y * u))
      omega
    rw [s1, s2, ← Int.mul_add, hlag_d]
  rw [hdot] at h4
  have h3d : (2 * (x * v - y * u)) * (2 * (x * v - y * u)) = 3 * (d * d) := by
    omega
  have hd0 : d = 0 := (sqrt3_irrational_int (2 * (x * v - y * u)) d h3d).2
  have ⟨hx0, hy0⟩ := int_sq_add_sq_eq_zero hd0
  have ⟨hu0, hv0⟩ := int_sq_add_sq_eq_zero (hd_eq.trans hd0)
  exact ⟨hx0, hy0, hu0, hv0⟩

/-- Translated integer-lattice equilateral triangle impossibility:
    any three integer points `(x1, y1), (x2, y2), (x3, y3) ∈ ℤ²` with equal pairwise squared
    distances must all coincide. -/
theorem no_int_equilateral_triangle_general (x1 y1 x2 y2 x3 y3 : Int)
    (h12_13 : (x2 - x1) * (x2 - x1) + (y2 - y1) * (y2 - y1) =
              (x3 - x1) * (x3 - x1) + (y3 - y1) * (y3 - y1))
    (h12_23 : (x2 - x1) * (x2 - x1) + (y2 - y1) * (y2 - y1) =
              (x2 - x3) * (x2 - x3) + (y2 - y3) * (y2 - y3)) :
    x1 = x2 ∧ y1 = y2 ∧ x1 = x3 ∧ y1 = y3 := by
  have hsub1 : (x2 - x1) - (x3 - x1) = x2 - x3 := by omega
  have hsub2 : (y2 - y1) - (y3 - y1) = y2 - y3 := by omega
  rw [← hsub1, ← hsub2] at h12_23
  have ⟨hdx, hdy, hdu, hdv⟩ :=
    no_int_equilateral_triangle (x2 - x1) (y2 - y1) (x3 - x1) (y3 - y1) h12_13 h12_23
  omega

/-- Rational square-grid equilateral triangle impossibility (cleared common denominator `q > 0`):
    three rational points `(p1/q, r1/q), (p2/q, r2/q), (p3/q, r3/q) ∈ ℚ²` with equal pairwise
    distances satisfy `p1 = p2 ∧ r1 = r2 ∧ p1 = p3 ∧ r1 = r3`. -/
theorem no_rat_equilateral_triangle (q : Int) (hq : 0 < q)
    (p1 r1 p2 r2 p3 r3 : Int)
    (h12_13 : (p2 - p1) * (p2 - p1) + (r2 - r1) * (r2 - r1) =
              (p3 - p1) * (p3 - p1) + (r3 - r1) * (r3 - r1))
    (h12_23 : (p2 - p1) * (p2 - p1) + (r2 - r1) * (r2 - r1) =
              (p2 - p3) * (p2 - p3) + (r2 - r3) * (r2 - r3)) :
    p1 = p2 ∧ r1 = r2 ∧ p1 = p3 ∧ r1 = r3 := by
  let _ := hq
  exact no_int_equilateral_triangle_general p1 r1 p2 r2 p3 r3 h12_13 h12_23

end ProtocolC.MoserSpindleAndThreeCover
