/-
  Protocol C — Constructive Finite Graph Coloring, Critical Minimum Degree,
  Odd-Cycle Obstruction, & Turán `k`-Colorable Edge-Density Theorem
  =========================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — ZERO Mathlib, ZERO external imports,
  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms).

  Formally establishes the core finite graph-coloring & extremal combinatorics theorems
  used in `A1` Theorem 1.2, `B2`, and `C1`:
    1. **Finite Simple Graphs on `Fin n` (`FinGraph n`)**:
       - `adj`, `symm`, `irrefl`, `deg`, `maxDeg`, `twiceEdgeCount`, `IsIndep`,
         `IsProperColoring`, `IsKColorable`, `colorClass`, `classSize`.
    2. **Independence-Ratio Chromatic Lower Bound (`B2` / `C1` / Hadwiger–Nelson Core)**:
       - `color_class_isIndep`, `sum_color_class_sizes`, `chromatic_ge_n_div_alpha`,
         `not_k_colorable_of_alpha_lt_div`, `not_five_colorable_of_alpha_lt_fifth`,
         `exists_large_color_class`.
    3. **Constructive Greedy `(Δ + 1)`-Coloring & Vertex-Minimal `k`-Critical Min Degree (`A1`)**:
       - `pigeonhole_avoid_colors`, `usedColors`, `countFin_usedColors_le`,
         `greedy_coloring_exists`, `greedy_coloring_maxDeg`.
       - `deleteVertexGraph`, `vertex_minimal_critical_min_deg`,
         `critical_six_chromatic_min_deg_five`.
    4. **Odd Cycles & Turán `k`-Colorable Edge-Density Bound**:
       - `oddCycle`, `odd_cycle_not_2_colorable`.
       - `sumFin_sq_le_mul_sumFin_sq`, `twiceEdgeCount_add_sum_sq_classes_le`,
         `k_colorable_turan_edge_bound` (`k * twiceEdgeCount G ≤ (k - 1) * n * n`),
         `five_colorable_turan_edge_bound`, `not_k_colorable_of_turan_exceeded`.
-/

namespace ProtocolC.DiscreteGraphColoringAndTuran

/-! ## Helpers: Constructive Finite Sums, Counting, Pigeonhole & `Nat` Cauchy–Schwarz -/

/-- Exact natural-number sum `∑_{i : Fin n} f i`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0,     _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

/-- Cardinality of a Boolean predicate on `Fin n`. -/
def countFin {n : Nat} (P : Fin n → Bool) : Nat :=
  sumFin n (fun i => if P i then 1 else 0)

/-- Constructive existential check over `Fin n`. -/
def existsFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0,     _ => false
  | n + 1, P => existsFin n (fun i => P i.castSucc) || P (Fin.last n)

theorem sumFin_zero (f : Fin 0 → Nat) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    sumFin (n + 1) f = sumFin n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i : Fin n, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumFin_succ]
      rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFin_add (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumFin_succ]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
      simp only [sumFin_succ, ih, Nat.succ_mul]

theorem sumFin_mul_left (n c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
      simp only [sumFin_succ, ih (fun i => f i.castSucc), Nat.mul_add]

theorem sumFin_mul_right (n : Nat) (f : Fin n → Nat) (c : Nat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
      simp only [sumFin_succ, ih (fun i => f i.castSucc), Nat.add_mul]

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Nat} (h : ∀ i : Fin n, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      simp only [sumFin_succ]
      have h1 := ih (fun i => h i.castSucc)
      have h2 := h (Fin.last k)
      omega

theorem sumFin_comm (n m : Nat) (F : Fin n → Fin m → Nat) :
    sumFin n (fun i => sumFin m (fun j => F i j)) =
    sumFin m (fun j => sumFin n (fun i => F i j)) := by
  induction n with
  | zero =>
      simp only [sumFin_zero]
      rw [sumFin_const, Nat.mul_zero]
  | succ k ih =>
      simp only [sumFin_succ]
      rw [ih (fun i j => F i.castSucc j), ← sumFin_add]

theorem sumFin_ite_eq {k : Nat} (b : Fin k) (f : Fin k → Nat) :
    sumFin k (fun a => if b.val = a.val then f a else 0) = f b := by
  induction k with
  | zero => exact Fin.elim0 b
  | succ r ih =>
      simp only [sumFin_succ]
      cases hlast : decide (b.val = r) with
      | true =>
          have hbr : b.val = r := of_decide_eq_true hlast
          have hbeq : b = Fin.last r := Fin.ext hbr
          subst hbeq
          have hzero : sumFin r (fun a : Fin r => if (Fin.last r).val = a.castSucc.val then f a.castSucc else 0) = 0 := by
            have hall : ∀ a : Fin r, (if (Fin.last r).val = a.castSucc.val then f a.castSucc else 0) = 0 := by
              intro a
              have hne : ¬ ((Fin.last r).val = a.castSucc.val) := by
                have := a.isLt; simp [Fin.last]; omega
              rw [if_neg hne]
            rw [sumFin_congr hall, sumFin_const, Nat.mul_zero]
          rw [hzero, if_pos rfl, Nat.zero_add]
      | false =>
          have hne : b.val ≠ r := of_decide_eq_false hlast
          have hlt : b.val < r := by have := b.isLt; omega
          let b' : Fin r := ⟨b.val, hlt⟩
          have hb_eq : b'.castSucc = b := Fin.ext rfl
          have hneLast : ¬ (b.val = (Fin.last r).val) := by simp [Fin.last]; exact hne
          rw [if_neg hneLast, Nat.add_zero]
          have hcongr : sumFin r (fun a : Fin r => if b.val = a.castSucc.val then f a.castSucc else 0) =
              sumFin r (fun a : Fin r => if b'.val = a.val then f a.castSucc else 0) :=
            sumFin_congr (fun _ => rfl)
          rw [hcongr, ih b' (fun a => f a.castSucc), hb_eq]

theorem existsFin_true_iff {n : Nat} {P : Fin n → Bool} :
    existsFin n P = true ↔ ∃ i : Fin n, P i = true := by
  induction n with
  | zero =>
      simp only [existsFin, Bool.false_eq_true, false_iff]
      intro ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
      simp only [existsFin, Bool.or_eq_true, ih]
      constructor
      · intro h
        rcases h with ⟨i, hi⟩ | hlast
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last k, hlast⟩
      · intro ⟨i, hi⟩
        cases hlt : decide (i.val < k) with
        | true =>
            let i' : Fin k := ⟨i.val, of_decide_eq_true hlt⟩
            have heq : i'.castSucc = i := Fin.ext rfl
            rw [← heq] at hi
            exact Or.inl ⟨i', hi⟩
        | false =>
            have hik : i.val = k := by
              have := i.isLt; have := of_decide_eq_false hlt; omega
            have heq : i = Fin.last k := Fin.ext hik
            rw [heq] at hi
            exact Or.inr hi

theorem existsFin_false_iff {n : Nat} {P : Fin n → Bool} :
    existsFin n P = false ↔ ∀ i : Fin n, P i = false := by
  constructor
  · intro hf i
    cases hi : P i with
    | false => rfl
    | true =>
        have ht : existsFin n P = true := existsFin_true_iff.mpr ⟨i, hi⟩
        rw [hf] at ht; cases ht
  · intro hall
    cases hf : existsFin n P with
    | false => rfl
    | true =>
        rcases existsFin_true_iff.mp hf with ⟨i, hi⟩
        rw [hall i] at hi; cases hi

theorem countFin_le_countFin {n : Nat} {P Q : Fin n → Bool}
    (h : ∀ i : Fin n, P i = true → Q i = true) :
    countFin P ≤ countFin Q := by
  unfold countFin
  apply sumFin_le_sumFin
  intro i
  cases hPi : P i with
  | false => simp
  | true =>
      have hQi := h i hPi
      simp [hQi]

/-- **Constructive Pigeonhole Color Avoidance (`pigeonhole_avoid_colors`)**:
    Given `S : Fin k → Bool` with `countFin S < k`, constructively finds `a : Fin k` with `S a = false`! -/
theorem pigeonhole_avoid_colors {k : Nat} (S : Fin k → Bool) (h : countFin S < k) :
    ∃ a : Fin k, S a = false := by
  induction k with
  | zero =>
      omega
  | succ r ih =>
      unfold countFin at h
      simp only [sumFin_succ] at h
      cases hlast : S (Fin.last r) with
      | false =>
          exact ⟨Fin.last r, hlast⟩
      | true =>
          rw [hlast] at h
          simp only [↓reduceIte] at h
          have hprev : countFin (fun i : Fin r => S i.castSucc) < r := by
            unfold countFin; dsimp only; omega
          rcases ih (fun i => S i.castSucc) hprev with ⟨a, ha⟩
          exact ⟨a.castSucc, ha⟩

/-- Constructive maximum element of a nonempty `Fin k → Nat`. -/
theorem exists_max_fin {k : Nat} (hk : 0 < k) (f : Fin k → Nat) :
    ∃ a : Fin k, ∀ b : Fin k, f b ≤ f a := by
  induction k with
  | zero => omega
  | succ r ih =>
      cases r with
      | zero =>
          refine ⟨Fin.last 0, fun b => ?_⟩
          have hb : b = Fin.last 0 := Fin.ext (by have := b.isLt; simp [Fin.last])
          rw [hb]
          exact Nat.le_refl _
      | succ s =>
          rcases ih (Nat.succ_pos s) (fun i => f i.castSucc) with ⟨a, ha⟩
          cases hcmp : decide (f a.castSucc ≤ f (Fin.last (s + 1))) with
          | true =>
              have hle := of_decide_eq_true hcmp
              refine ⟨Fin.last (s + 1), fun b => ?_⟩
              cases hlt : decide (b.val < s + 1) with
              | true =>
                  let b' : Fin (s + 1) := ⟨b.val, of_decide_eq_true hlt⟩
                  have heq : b'.castSucc = b := Fin.ext rfl
                  rw [← heq]
                  exact Nat.le_trans (ha b') hle
              | false =>
                  have heq : b = Fin.last (s + 1) := Fin.ext (by
                    have := b.isLt; have := of_decide_eq_false hlt; simp [Fin.last]; omega)
                  rw [heq]
                  exact Nat.le_refl _
          | false =>
              have hgt : f (Fin.last (s + 1)) < f a.castSucc := by
                have := of_decide_eq_false hcmp; omega
              refine ⟨a.castSucc, fun b => ?_⟩
              cases hlt : decide (b.val < s + 1) with
              | true =>
                  let b' : Fin (s + 1) := ⟨b.val, of_decide_eq_true hlt⟩
                  have heq : b'.castSucc = b := Fin.ext rfl
                  rw [← heq]
                  exact ha b'
              | false =>
                  have heq : b = Fin.last (s + 1) := Fin.ext (by
                    have := b.isLt; have := of_decide_eq_false hlt; simp [Fin.last]; omega)
                  rw [heq]; omega

/-- Elementary `Nat` AM-GM: `2 * a * b ≤ a * a + b * b`. -/
theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  cases hle : decide (a ≤ b) with
  | true =>
      have hab : a ≤ b := of_decide_eq_true hle
      let d := b - a
      have hb : b = a + d := by omega
      rw [hb]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      have hcomm : d * a = a * d := Nat.mul_comm d a
      omega
  | false =>
      have hba : b ≤ a := by have := of_decide_eq_false hle; omega
      let d := a - b
      have ha : a = b + d := by omega
      rw [ha]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      have hcomm : d * b = b * d := Nat.mul_comm d b
      omega

/-- **Constructive `Nat` Cauchy–Schwarz (`sumFin_sq_le_mul_sumFin_sq`)**:
    `(∑_{a : Fin k} f a)² ≤ k * ∑_{a : Fin k} (f a)²`! -/
theorem sumFin_sq_le_mul_sumFin_sq (k : Nat) (f : Fin k → Nat) :
    sumFin k f * sumFin k f ≤ k * sumFin k (fun a => f a * f a) := by
  induction k with
  | zero => simp [sumFin]
  | succ r ih =>
      simp only [sumFin_succ]
      let S := sumFin r (fun i => f i.castSucc)
      let Q := sumFin r (fun i => f i.castSucc * f i.castSucc)
      let x := f (Fin.last r)
      have hih : S * S ≤ r * Q := ih (fun i => f i.castSucc)
      have hcross : 2 * (S * x) ≤ Q + r * (x * x) := by
        have hpt : ∀ i : Fin r, 2 * f i.castSucc * x ≤ f i.castSucc * f i.castSucc + x * x :=
          fun i => two_mul_le_sq_add_sq (f i.castSucc) x
        have hsum := sumFin_le_sumFin hpt
        rw [sumFin_add, sumFin_const] at hsum
        have hlhs : sumFin r (fun i => 2 * f i.castSucc * x) = 2 * (S * x) := by
          have h1 : ∀ i : Fin r, 2 * f i.castSucc * x = (2 * x) * f i.castSucc := by
            intro i; rw [Nat.mul_assoc, Nat.mul_comm (f i.castSucc) x, ← Nat.mul_assoc]
          rw [sumFin_congr h1, sumFin_mul_left]
          rw [Nat.mul_assoc 2 x S, Nat.mul_comm x S]
        rw [hlhs] at hsum
        exact hsum
      change (S + x) * (S + x) ≤ (r + 1) * (Q + x * x)
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      have hxs : x * S = S * x := Nat.mul_comm x S
      omega

/-! ## Section 1: Finite Simple Graphs on `Fin n` (`FinGraph n`) -/

/-- Simple undirected loopless finite graph on `Fin n`. -/
structure FinGraph (n : Nat) where
  adj    : Fin n → Fin n → Bool
  symm   : ∀ u v : Fin n, adj u v = adj v u
  irrefl : ∀ v : Fin n, adj v v = false

/-- Vertex degree `deg G v = |{u | adj v u}|`. -/
def deg {n : Nat} (G : FinGraph n) (v : Fin n) : Nat :=
  countFin (fun u => G.adj v u)

/-- Sum of degrees `2|E(G)| = ∑_v deg G v`. -/
def twiceEdgeCount {n : Nat} (G : FinGraph n) : Nat :=
  sumFin n (fun v => deg G v)

/-- Maximum degree helper over `Fin n`. -/
def maxFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0,     _ => 0
  | n + 1, f => max (maxFin n (fun i => f i.castSucc)) (f (Fin.last n))

theorem le_maxFin {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ maxFin n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      simp only [maxFin]
      cases hlt : decide (i.val < k) with
      | true =>
          let i' : Fin k := ⟨i.val, of_decide_eq_true hlt⟩
          have heq : i'.castSucc = i := Fin.ext rfl
          rw [← heq]
          exact Nat.le_trans (ih (fun j => f j.castSucc) i') (Nat.le_max_left _ _)
      | false =>
          have heq : i = Fin.last k := Fin.ext (by
            have := i.isLt; have := of_decide_eq_false hlt; simp [Fin.last]; omega)
          rw [heq]
          exact Nat.le_max_right _ _

/-- Maximum degree `Δ(G)` of a `FinGraph n`. -/
def maxDeg {n : Nat} (G : FinGraph n) : Nat :=
  maxFin n (fun v => deg G v)

theorem deg_le_maxDeg {n : Nat} (G : FinGraph n) (v : Fin n) : deg G v ≤ maxDeg G :=
  le_maxFin (fun u => deg G u) v

/-- Independent set predicate on `FinGraph n`. -/
def IsIndep {n : Nat} (G : FinGraph n) (S : Fin n → Bool) : Prop :=
  ∀ u v : Fin n, S u = true → S v = true → G.adj u v = false

/-- Proper `k`-coloring predicate on `FinGraph n`. -/
def IsProperColoring {n : Nat} (G : FinGraph n) (k : Nat) (c : Fin n → Fin k) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → c u ≠ c v

/-- `k`-colorability predicate `χ(G) ≤ k`. -/
def IsKColorable {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, IsProperColoring G k c

/-- Color class indicator `{v | c v = a}`. -/
def colorClass {n k : Nat} (c : Fin n → Fin k) (a : Fin k) : Fin n → Bool :=
  fun v => decide ((c v).val = a.val)

/-- Cardinality of color class `a`. -/
def classSize {n k : Nat} (c : Fin n → Fin k) (a : Fin k) : Nat :=
  countFin (colorClass c a)

/-! ## Section 2: Independence-Ratio Chromatic Lower Bound (`B2` / `C1` / Hadwiger–Nelson) -/

/-- Every color class of a proper `k`-coloring is an independent set. -/
theorem color_class_isIndep {n k : Nat} {G : FinGraph n} {c : Fin n → Fin k}
    (hc : IsProperColoring G k c) (a : Fin k) :
    IsIndep G (colorClass c a) := by
  intro u v hu hv
  cases hadj : G.adj u v with
  | false => rfl
  | true =>
      exfalso
      have hu' : (c u).val = a.val := of_decide_eq_true hu
      have hv' : (c v).val = a.val := of_decide_eq_true hv
      exact hc u v hadj (Fin.ext (hu'.trans hv'.symm))

/-- Exact partition identity: `∑_{a : Fin k} classSize c a = n`. -/
theorem sum_color_class_sizes {n k : Nat} (c : Fin n → Fin k) :
    sumFin k (fun a => classSize c a) = n := by
  unfold classSize countFin colorClass
  rw [sumFin_comm k n]
  have hrow : ∀ v : Fin n, sumFin k (fun a => if decide ((c v).val = a.val) = true then 1 else 0) = 1 := by
    intro v
    have hcongr :
        sumFin k (fun a => if decide ((c v).val = a.val) = true then 1 else 0) =
        sumFin k (fun a => if (c v).val = a.val then 1 else 0) := by
      apply sumFin_congr; intro a
      cases h : decide ((c v).val = a.val) with
      | true => rw [if_pos (of_decide_eq_true h)]; rfl
      | false => rw [if_neg (of_decide_eq_false h)]; rfl
    rw [hcongr]
    exact sumFin_ite_eq (c v) (fun _ => 1)
  rw [sumFin_congr hrow, sumFin_const, Nat.mul_one]

/-- **Independence-Ratio Chromatic Lower Bound (`chromatic_ge_n_div_alpha`)**:
    If every independent set of `G` has size `≤ α` and `G` is `k`-colorable, then `n ≤ k * α`! -/
theorem chromatic_ge_n_div_alpha {n k α : Nat} {G : FinGraph n}
    (hα : ∀ S : Fin n → Bool, IsIndep G S → countFin S ≤ α)
    (hcol : IsKColorable G k) :
    n ≤ k * α := by
  rcases hcol with ⟨c, hc⟩
  have hsum : sumFin k (fun a => classSize c a) = n := sum_color_class_sizes c
  have hle : sumFin k (fun a => classSize c a) ≤ sumFin k (fun _ => α) :=
    sumFin_le_sumFin (fun a => hα (colorClass c a) (color_class_isIndep hc a))
  rw [hsum, sumFin_const] at hle
  exact hle

/-- General `k`-colorability obstruction: if `∀ indep S, k * |S| < n` (with `n > 0`), `¬ IsKColorable G k`! -/
theorem not_k_colorable_of_alpha_lt_div {n k : Nat} {G : FinGraph n}
    (hα : ∀ S : Fin n → Bool, IsIndep G S → k * countFin S < n) (hn : 0 < n) :
    ¬ IsKColorable G k := by
  intro ⟨c, hc⟩
  cases k with
  | zero =>
      have hsum := sum_color_class_sizes c
      simp [sumFin] at hsum
      omega
  | succ r =>
      rcases exists_max_fin (Nat.succ_pos r) (fun a => classSize c a) with ⟨a0, ha0⟩
      have hsum := sum_color_class_sizes c
      have hle : sumFin (r + 1) (fun a => classSize c a) ≤ sumFin (r + 1) (fun _ => classSize c a0) :=
        sumFin_le_sumFin ha0
      rw [hsum, sumFin_const] at hle
      have hlt := hα (colorClass c a0) (color_class_isIndep hc a0)
      unfold classSize at hle
      omega

/-- **5-Colorability Obstruction (`not_five_colorable_of_alpha_lt_fifth`)**:
    If every independent set of `G` has `5 * |S| < n` (`n > 0`), then `G` is NOT 5-colorable! -/
theorem not_five_colorable_of_alpha_lt_fifth {n : Nat} {G : FinGraph n}
    (hα : ∀ S : Fin n → Bool, IsIndep G S → 5 * countFin S < n) (hn : 0 < n) :
    ¬ IsKColorable G 5 :=
  not_k_colorable_of_alpha_lt_div hα hn

/-- **Large Color Class Existence (`exists_large_color_class`)**:
    Every proper `k`-coloring (`k ≥ 1`) yields an independent color class of size `≥ ⌈n / k⌉`! -/
theorem exists_large_color_class {n k : Nat} {G : FinGraph n} {c : Fin n → Fin k}
    (hk : 0 < k) (hc : IsProperColoring G k c) :
    ∃ a : Fin k, IsIndep G (colorClass c a) ∧ n ≤ k * classSize c a := by
  rcases exists_max_fin hk (fun a => classSize c a) with ⟨a0, ha0⟩
  have hsum := sum_color_class_sizes c
  have hle : sumFin k (fun a => classSize c a) ≤ sumFin k (fun _ => classSize c a0) :=
    sumFin_le_sumFin ha0
  rw [hsum, sumFin_const] at hle
  exact ⟨a0, color_class_isIndep hc a0, hle⟩

/-! ## Section 3: Constructive Greedy `(Δ + 1)`-Coloring & Vertex-Minimal `k`-Critical Min Degree -/

/-- Set of colors used by vertices satisfying `P` under partial coloring `c`. -/
def usedColors {m k : Nat} (P : Fin m → Bool) (c : Fin m → Fin k) : Fin k → Bool :=
  fun a => existsFin m (fun u => P u && decide ((c u).val = a.val))

theorem usedColors_false_implies_ne {m k : Nat} {P : Fin m → Bool} {c : Fin m → Fin k} {a : Fin k}
    (hunused : usedColors P c a = false) (u : Fin m) (hPu : P u = true) :
    c u ≠ a := by
  intro heq
  have hall := existsFin_false_iff.mp hunused u
  have hval : (c u).val = a.val := congrArg Fin.val heq
  simp [hPu, hval] at hall

/-- **Image-Cardinality Bound (`countFin_usedColors_le`)**:
    At most `countFin P` distinct colors can be used by vertices in `P`! -/
theorem countFin_usedColors_le {m k : Nat} (P : Fin m → Bool) (c : Fin m → Fin k) :
    countFin (usedColors P c) ≤ countFin P := by
  induction m with
  | zero =>
      unfold countFin usedColors existsFin
      have h0 : sumFin k (fun _ : Fin k => if false = true then 1 else 0) = 0 := by
        rw [sumFin_const]; simp
      rw [h0]
      exact Nat.zero_le _
  | succ r ih =>
      let P' : Fin r → Bool := fun i => P i.castSucc
      let c' : Fin r → Fin k := fun i => c i.castSucc
      have hih : countFin (usedColors P' c') ≤ countFin P' := ih P' c'
      have hP_succ : countFin P = countFin P' + (if P (Fin.last r) = true then 1 else 0) := rfl
      cases hlast : P (Fin.last r) with
      | false =>
          have hsame : ∀ a : Fin k, usedColors P c a = usedColors P' c' a := by
            intro a
            unfold usedColors
            simp only [existsFin, hlast, Bool.false_and, Bool.or_false]
            rfl
          have hceq : countFin (usedColors P c) = countFin (usedColors P' c') :=
            sumFin_congr (fun a => by rw [hsame a])
          rw [hceq, hP_succ, hlast]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hih
      | true =>
          have hstep : countFin (usedColors P c) ≤ countFin (usedColors P' c') + 1 := by
            have hpt : ∀ a : Fin k,
                (if usedColors P c a = true then 1 else 0) ≤
                (if usedColors P' c' a = true then 1 else 0) +
                (if (c (Fin.last r)).val = a.val then 1 else 0) := by
              intro a
              unfold usedColors
              simp only [existsFin, hlast, Bool.true_and]
              cases hprev : existsFin r (fun u => P' u && decide ((c' u).val = a.val)) with
              | true =>
                  change (if (true || decide ((c (Fin.last r)).val = a.val)) = true then 1 else 0) ≤ _
                  simp
              | false =>
                  change (if (false || decide ((c (Fin.last r)).val = a.val)) = true then 1 else 0) ≤
                    0 + (if (c (Fin.last r)).val = a.val then 1 else 0)
                  cases hdec : decide ((c (Fin.last r)).val = a.val) with
                  | true =>
                      rw [if_pos (of_decide_eq_true hdec)]; simp
                  | false =>
                      rw [if_neg (of_decide_eq_false hdec)]; simp
            have hsum := sumFin_le_sumFin hpt
            rw [sumFin_add, sumFin_ite_eq (c (Fin.last r)) (fun _ => 1)] at hsum
            exact hsum
          rw [hP_succ, hlast]
          simp only [↓reduceIte]
          omega

/-- Helper: counting neighbors in an initial prefix `Fin m` (`m ≤ n`) is at most `deg G v`. -/
private theorem countFin_prefix_le_deg {n : Nat} (G : FinGraph n) (v : Fin n)
    (m : Nat) (hm : m ≤ n) :
    countFin (fun u : Fin m => G.adj v ⟨u.val, Nat.lt_of_lt_of_le u.isLt hm⟩) ≤ deg G v := by
  unfold deg countFin
  -- Prove general prefix sum monotonicity `sumFin m (prefix f) ≤ sumFin n f` for `m ≤ n`
  have hgen : ∀ (a b : Nat) (hab : a ≤ b) (f : Fin b → Nat),
      sumFin a (fun u : Fin a => f ⟨u.val, Nat.lt_of_lt_of_le u.isLt hab⟩) ≤ sumFin b f := by
    intro a b hab
    induction hab with
    | refl =>
        intro f
        have heq : sumFin a (fun u : Fin a => f ⟨u.val, u.isLt⟩) = sumFin a f :=
          sumFin_congr (fun _ => rfl)
        rw [heq]; exact Nat.le_refl _
    | @step r hle ih =>
        intro f
        simp only [sumFin_succ]
        have h1 := ih (fun u => f u.castSucc)
        have hcongr : sumFin a (fun u : Fin a => f ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_succ_of_le hle)⟩) =
            sumFin a (fun u : Fin a => f (⟨u.val, Nat.lt_of_lt_of_le u.isLt hle⟩ : Fin r).castSucc) :=
          sumFin_congr (fun _ => rfl)
        rw [hcongr]
        omega
  exact hgen m n hm (fun u => if G.adj v u = true then 1 else 0)

/-- **Constructive Greedy `(Δ + 1)`-Coloring Theorem (`greedy_coloring_exists`)**:
    Any `FinGraph n` with maximum degree `≤ Δ` is constructively `(Δ + 1)`-colorable! -/
theorem greedy_coloring_exists {n Δ : Nat} (G : FinGraph n)
    (hΔ : ∀ v : Fin n, deg G v ≤ Δ) :
    IsKColorable G (Δ + 1) := by
  suffices ∀ (m : Nat) (hm : m ≤ n),
      ∃ c : Fin m → Fin (Δ + 1),
        ∀ u v : Fin m,
          G.adj ⟨u.val, Nat.lt_of_lt_of_le u.isLt hm⟩ ⟨v.val, Nat.lt_of_lt_of_le v.isLt hm⟩ = true →
          c u ≠ c v by
    rcases this n (Nat.le_refl n) with ⟨c, hc⟩
    exact ⟨c, fun u v hadj => hc u v hadj⟩
  intro m
  induction m with
  | zero =>
      intro _
      exact ⟨Fin.elim0, fun u => Fin.elim0 u⟩
  | succ r ih =>
      intro hrn
      have hr_le : r ≤ n := Nat.le_of_succ_le hrn
      rcases ih hr_le with ⟨c_r, hc_r⟩
      let v0 : Fin n := ⟨r, hrn⟩
      let P : Fin r → Bool := fun u => G.adj v0 ⟨u.val, Nat.lt_of_lt_of_le u.isLt hr_le⟩
      have hcnt : countFin (usedColors P c_r) < Δ + 1 := by
        have h1 := countFin_usedColors_le P c_r
        have h2 : countFin P ≤ deg G v0 := countFin_prefix_le_deg G v0 r hr_le
        have h3 := hΔ v0
        omega
      rcases pigeonhole_avoid_colors (usedColors P c_r) hcnt with ⟨a0, ha0⟩
      let c : Fin (r + 1) → Fin (Δ + 1) := fun u =>
        if h : u.val < r then c_r ⟨u.val, h⟩ else a0
      refine ⟨c, ?_⟩
      intro u v hadj
      cases hu : decide (u.val < r) with
      | true =>
          have hur : u.val < r := of_decide_eq_true hu
          cases hv : decide (v.val < r) with
          | true =>
              have hvr : v.val < r := of_decide_eq_true hv
              have hcu : c u = c_r ⟨u.val, hur⟩ := dif_pos hur
              have hcv : c v = c_r ⟨v.val, hvr⟩ := dif_pos hvr
              rw [hcu, hcv]
              exact hc_r ⟨u.val, hur⟩ ⟨v.val, hvr⟩ hadj
          | false =>
              have hvr : v.val = r := by have := v.isLt; have := of_decide_eq_false hv; omega
              have hcu : c u = c_r ⟨u.val, hur⟩ := dif_pos hur
              have hcv : c v = a0 := dif_neg (of_decide_eq_false hv)
              rw [hcu, hcv]
              have hPu : P ⟨u.val, hur⟩ = true := by
                dsimp only [P, v0]
                have hveq : (⟨v.val, Nat.lt_of_lt_of_le v.isLt hrn⟩ : Fin n) = ⟨r, hrn⟩ := Fin.ext hvr
                rw [hveq] at hadj
                rw [G.symm]
                exact hadj
              exact usedColors_false_implies_ne ha0 ⟨u.val, hur⟩ hPu
      | false =>
          have hur : u.val = r := by have := u.isLt; have := of_decide_eq_false hu; omega
          cases hv : decide (v.val < r) with
          | true =>
              have hvr : v.val < r := of_decide_eq_true hv
              have hcu : c u = a0 := dif_neg (of_decide_eq_false hu)
              have hcv : c v = c_r ⟨v.val, hvr⟩ := dif_pos hvr
              rw [hcu, hcv]
              have hPv : P ⟨v.val, hvr⟩ = true := by
                dsimp only [P, v0]
                have hueq : (⟨u.val, Nat.lt_of_lt_of_le u.isLt hrn⟩ : Fin n) = ⟨r, hrn⟩ := Fin.ext hur
                rw [hueq] at hadj
                exact hadj
              exact Ne.symm (usedColors_false_implies_ne ha0 ⟨v.val, hvr⟩ hPv)
          | false =>
              exfalso
              have hvr : v.val = r := by have := v.isLt; have := of_decide_eq_false hv; omega
              have heq : (⟨u.val, Nat.lt_of_lt_of_le u.isLt hrn⟩ : Fin n) =
                  ⟨v.val, Nat.lt_of_lt_of_le v.isLt hrn⟩ := Fin.ext (hur.trans hvr.symm)
              rw [heq, G.irrefl] at hadj
              cases hadj

/-- Every finite graph `G` is `(maxDeg G + 1)`-colorable. -/
theorem greedy_coloring_maxDeg {n : Nat} (G : FinGraph n) :
    IsKColorable G (maxDeg G + 1) :=
  greedy_coloring_exists G (deg_le_maxDeg G)

/-! ### Vertex Deletion & Vertex-Minimal `k`-Critical Minimum Degree (`A1` Theorem 1.2) -/

/-- Skip embedding `Fin n ↪ Fin (n + 1)` omitting vertex `v`. -/
def skipFin {n : Nat} (v : Fin (n + 1)) (u : Fin n) : Fin (n + 1) :=
  if _h : u.val < v.val then ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
  else ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩

/-- Inverse of `skipFin v` on any `w ≠ v`. -/
def unskipFin {n : Nat} (v w : Fin (n + 1)) (hne : w ≠ v) : Fin n :=
  if _h : w.val < v.val then ⟨w.val, by have := v.isLt; omega⟩
  else ⟨w.val - 1, by
    have := w.isLt
    have hvalne : w.val ≠ v.val := fun heq => hne (Fin.ext heq)
    omega⟩

theorem skipFin_unskipFin {n : Nat} (v w : Fin (n + 1)) (hne : w ≠ v) :
    skipFin v (unskipFin v w hne) = w := by
  unfold skipFin unskipFin
  split
  · rfl
  · rename_i hge
    have hvalne : w.val ≠ v.val := fun heq => hne (Fin.ext heq)
    have hnot : ¬ (w.val - 1 < v.val) := by omega
    rw [dif_neg hnot]
    apply Fin.ext
    change w.val - 1 + 1 = w.val
    omega

/-- Induced vertex-deleted subgraph `G \ {v}` on `Fin n`. -/
def deleteVertexGraph {n : Nat} (G : FinGraph (n + 1)) (v : Fin (n + 1)) : FinGraph n where
  adj    := fun u w => G.adj (skipFin v u) (skipFin v w)
  symm   := fun u w => G.symm (skipFin v u) (skipFin v w)
  irrefl := fun u => G.irrefl (skipFin v u)

/-- Exact degree preservation when skipping a vertex `v` (since `G.adj v v = false`). -/
theorem deg_eq_countFin_skip {n : Nat} (G : FinGraph (n + 1)) (v : Fin (n + 1)) :
    deg G v = countFin (fun u : Fin n => G.adj v (skipFin v u)) := by
  unfold deg countFin
  suffices ∀ (m : Nat) (v0 : Fin (m + 1)) (f : Fin (m + 1) → Nat),
      f v0 = 0 → sumFin (m + 1) f = sumFin m (fun u => f (skipFin v0 u)) by
    exact this n v (fun u => if G.adj v u = true then 1 else 0) (by simp [G.irrefl v])
  intro m
  induction m with
  | zero =>
      intro v0 f hv0
      simp only [sumFin_succ, sumFin_zero, Nat.zero_add]
      have hv : v0 = Fin.last 0 := Fin.ext (by have := v0.isLt; simp [Fin.last])
      rw [← hv, hv0]
  | succ r ih =>
      intro v0 f hv0
      cases hlast : decide (v0.val = r + 1) with
      | true =>
          have hv : v0 = Fin.last (r + 1) := Fin.ext (of_decide_eq_true hlast)
          subst hv
          rw [sumFin_succ (r + 1) f, hv0, Nat.add_zero]
          apply sumFin_congr
          intro u
          have hlt : u.val < (Fin.last (r + 1)).val := u.isLt
          have hsk : skipFin (Fin.last (r + 1)) u = u.castSucc := by
            unfold skipFin; simp only [hlt, ↓reduceDIte]; rfl
          rw [hsk]
      | false =>
          have hvlt : v0.val < r + 1 := by
            have := v0.isLt; have := of_decide_eq_false hlast; omega
          let v' : Fin (r + 1) := ⟨v0.val, hvlt⟩
          have hv_eq : v'.castSucc = v0 := Fin.ext rfl
          rw [sumFin_succ (r + 1) f, sumFin_succ r (fun u => f (skipFin v0 u))]
          have hih := ih v' (fun u => f u.castSucc) (by dsimp only; rw [hv_eq]; exact hv0)
          rw [hih]
          have hlast_sk : skipFin v0 (Fin.last r) = Fin.last (r + 1) := by
            unfold skipFin
            have hnot : ¬ ((Fin.last r).val < v0.val) := by
              simp [Fin.last]; omega
            simp only [hnot, ↓reduceDIte]
            apply Fin.ext; simp [Fin.last]
          have hcast_sk : ∀ u : Fin r, (skipFin v' u).castSucc = skipFin v0 u.castSucc := by
            intro u
            unfold skipFin
            cases hcmp : decide (u.val < v0.val) with
            | true =>
                have h1 : u.val < v'.val := of_decide_eq_true hcmp
                have h2 : u.castSucc.val < v0.val := of_decide_eq_true hcmp
                simp only [h1, h2, ↓reduceDIte]; rfl
            | false =>
                have h1 : ¬ (u.val < v'.val) := of_decide_eq_false hcmp
                have h2 : ¬ (u.castSucc.val < v0.val) := of_decide_eq_false hcmp
                simp only [h1, h2, ↓reduceDIte]; rfl
          rw [hlast_sk]
          congr 1
          exact sumFin_congr (fun u => by dsimp only; rw [hcast_sk u])

/-- **Vertex-Minimal `k`-Critical Minimum Degree Theorem (`vertex_minimal_critical_min_deg`)**:
    If `G` is NOT `k`-colorable, while `G \ {v}` IS `k`-colorable, then `deg G v ≥ k`! -/
theorem vertex_minimal_critical_min_deg {n k : Nat} {G : FinGraph (n + 1)} (v : Fin (n + 1))
    (hnot : ¬ IsKColorable G k)
    (hdel : IsKColorable (deleteVertexGraph G v) k) :
    k ≤ deg G v := by
  cases hcmp : decide (k ≤ deg G v) with
  | true => exact of_decide_eq_true hcmp
  | false =>
      exfalso
      have hlt : deg G v < k := by have := of_decide_eq_false hcmp; omega
      rcases hdel with ⟨c', hc'⟩
      let P : Fin n → Bool := fun u => G.adj v (skipFin v u)
      have hused : countFin (usedColors P c') < k := by
        have h1 := countFin_usedColors_le P c'
        have h2 : deg G v = countFin P := deg_eq_countFin_skip G v
        omega
      rcases pigeonhole_avoid_colors (usedColors P c') hused with ⟨a0, ha0⟩
      let c : Fin (n + 1) → Fin k := fun w =>
        if h : w = v then a0 else c' (unskipFin v w h)
      apply hnot
      refine ⟨c, ?_⟩
      intro u w hadj
      cases hu : decide (u = v) with
      | true =>
          have huv : u = v := of_decide_eq_true hu
          subst huv
          have hne : w ≠ u := fun heq => by subst heq; rw [G.irrefl] at hadj; cases hadj
          have hcu : c u = a0 := dif_pos rfl
          have hcw : c w = c' (unskipFin u w hne) := dif_neg hne
          rw [hcu, hcw]
          have hPw : P (unskipFin u w hne) = true := by
            dsimp only [P]
            rw [skipFin_unskipFin]
            exact hadj
          exact Ne.symm (usedColors_false_implies_ne ha0 (unskipFin u w hne) hPw)
      | false =>
          have hune : u ≠ v := of_decide_eq_false hu
          cases hw : decide (w = v) with
          | true =>
              have hwv : w = v := of_decide_eq_true hw
              subst hwv
              have hcu : c u = c' (unskipFin w u hune) := dif_neg hune
              have hcw : c w = a0 := dif_pos rfl
              rw [hcu, hcw]
              have hPu : P (unskipFin w u hune) = true := by
                dsimp only [P]
                rw [skipFin_unskipFin, G.symm]
                exact hadj
              exact usedColors_false_implies_ne ha0 (unskipFin w u hune) hPu
          | false =>
              have hwne : w ≠ v := of_decide_eq_false hw
              have hcu : c u = c' (unskipFin v u hune) := dif_neg hune
              have hcw : c w = c' (unskipFin v w hwne) := dif_neg hwne
              rw [hcu, hcw]
              have hadj' : (deleteVertexGraph G v).adj (unskipFin v u hune) (unskipFin v w hwne) = true := by
                dsimp only [deleteVertexGraph]
                rw [skipFin_unskipFin, skipFin_unskipFin]
                exact hadj
              exact hc' _ _ hadj'

/-- **`A1` Theorem 1.2 Corollary (`critical_six_chromatic_min_deg_five`)**:
    Every vertex of a vertex-minimal 6-chromatic graph has `deg G v ≥ 5` and `twiceEdgeCount G ≥ 5 * (n + 1)`! -/
theorem critical_six_chromatic_min_deg_five {n : Nat} {G : FinGraph (n + 1)}
    (hnot : ¬ IsKColorable G 5)
    (hmin : ∀ v : Fin (n + 1), IsKColorable (deleteVertexGraph G v) 5) :
    (∀ v : Fin (n + 1), 5 ≤ deg G v) ∧ 5 * (n + 1) ≤ twiceEdgeCount G := by
  have hdeg : ∀ v : Fin (n + 1), 5 ≤ deg G v :=
    fun v => vertex_minimal_critical_min_deg v hnot (hmin v)
  refine ⟨hdeg, ?_⟩
  unfold twiceEdgeCount
  have hle : sumFin (n + 1) (fun _ => 5) ≤ sumFin (n + 1) (fun v => deg G v) :=
    sumFin_le_sumFin hdeg
  rw [sumFin_const, Nat.mul_comm] at hle
  exact hle

/-! ## Section 4: Odd Cycles & Turán `k`-Colorable Edge-Density Theorem -/

/-- Exact odd cycle graph `C_{2m+3}` on `Fin (2 * m + 3)`. -/
def oddCycle (m : Nat) : FinGraph (2 * m + 3) where
  adj := fun u v =>
    decide ((u.val + 1) % (2 * m + 3) = v.val ∨ (v.val + 1) % (2 * m + 3) = u.val)
  symm := fun u v => by
    cases h1 : decide ((u.val + 1) % (2 * m + 3) = v.val ∨ (v.val + 1) % (2 * m + 3) = u.val) with
    | true =>
        have hor := of_decide_eq_true h1
        have hor' : (v.val + 1) % (2 * m + 3) = u.val ∨ (u.val + 1) % (2 * m + 3) = v.val :=
          hor.symm
        exact (decide_eq_true hor').symm
    | false =>
        have hnot := of_decide_eq_false h1
        have hnot' : ¬ ((v.val + 1) % (2 * m + 3) = u.val ∨ (u.val + 1) % (2 * m + 3) = v.val) :=
          fun h => hnot h.symm
        exact (decide_eq_false hnot').symm
  irrefl := fun v => by
    apply decide_eq_false
    intro h
    have hv := v.isLt
    have hmod : (v.val + 1) % (2 * m + 3) ≠ v.val := by
      cases hcmp : decide (v.val + 1 < 2 * m + 3) with
      | true =>
          rw [Nat.mod_eq_of_lt (of_decide_eq_true hcmp)]; omega
      | false =>
          have heq : v.val + 1 = 2 * m + 3 := by
            have := of_decide_eq_false hcmp; omega
          rw [heq, Nat.mod_self]; omega
    rcases h with h1 | h1 <;> exact hmod h1

/-- **Odd Cycles Are Not 2-Colorable (`odd_cycle_not_2_colorable`)**:
    For every `m : Nat`, `C_{2m+3}` has no proper 2-coloring! -/
theorem odd_cycle_not_2_colorable (m : Nat) : ¬ IsKColorable (oddCycle m) 2 := by
  intro ⟨c, hc⟩
  let N := 2 * m + 3
  let c0 := (c ⟨0, by omega⟩).val
  have hparity : ∀ (t : Nat) (ht : t < N), (c ⟨t, ht⟩).val = (c0 + t) % 2 := by
    intro t
    induction t with
    | zero =>
        intro ht
        have hc0 : c0 < 2 := (c ⟨0, by omega⟩).isLt
        change c0 = (c0 + 0) % 2
        rw [Nat.add_zero, Nat.mod_eq_of_lt hc0]
    | succ j ih =>
        intro hj
        have hj0 : j < N := by omega
        have hprev := ih hj0
        have hadj : (oddCycle m).adj ⟨j, hj0⟩ ⟨j + 1, hj⟩ = true := by
          apply decide_eq_true
          exact Or.inl (Nat.mod_eq_of_lt hj)
        have hne : c ⟨j, hj0⟩ ≠ c ⟨j + 1, hj⟩ := hc _ _ hadj
        have hvalne : (c ⟨j, hj0⟩).val ≠ (c ⟨j + 1, hj⟩).val :=
          fun heq => hne (Fin.ext heq)
        have hlt1 : (c ⟨j, hj0⟩).val < 2 := (c ⟨j, hj0⟩).isLt
        have hlt2 : (c ⟨j + 1, hj⟩).val < 2 := (c ⟨j + 1, hj⟩).isLt
        omega
  have hlast := hparity (2 * m + 2) (by omega)
  have hadj_wrap : (oddCycle m).adj ⟨2 * m + 2, by omega⟩ ⟨0, by omega⟩ = true := by
    apply decide_eq_true
    apply Or.inl
    change (2 * m + 2 + 1) % (2 * m + 3) = 0
    have hsum : 2 * m + 2 + 1 = 2 * m + 3 := by omega
    rw [hsum, Nat.mod_self]
  have hne_wrap : c ⟨2 * m + 2, by omega⟩ ≠ c ⟨0, by omega⟩ := hc _ _ hadj_wrap
  have hvalne : (c ⟨2 * m + 2, by omega⟩).val ≠ c0 :=
    fun heq => hne_wrap (Fin.ext heq)
  have hc0 : c0 < 2 := (c ⟨0, by omega⟩).isLt
  omega

/-- **Exact Degree + Color-Class-Square Bound (`twiceEdgeCount_add_sum_sq_classes_le`)**:
    For any proper `k`-coloring `c` of `G : FinGraph n`,
    `twiceEdgeCount G + ∑_{a : Fin k} (classSize c a)² ≤ n * n`! -/
theorem twiceEdgeCount_add_sum_sq_classes_le {n k : Nat} {G : FinGraph n} {c : Fin n → Fin k}
    (hc : IsProperColoring G k c) :
    twiceEdgeCount G + sumFin k (fun a => classSize c a * classSize c a) ≤ n * n := by
  -- Step 1: For every vertex `v`, `deg G v + classSize c (c v) ≤ n`
  have hv_bound : ∀ v : Fin n, deg G v + classSize c (c v) ≤ n := by
    intro v
    unfold deg classSize countFin colorClass
    rw [← sumFin_add]
    have hpt : ∀ u : Fin n,
        (if G.adj v u = true then 1 else 0) + (if decide ((c u).val = (c v).val) = true then 1 else 0) ≤ 1 := by
      intro u
      cases hadj : G.adj v u with
      | false =>
          cases decide ((c u).val = (c v).val) <;> decide
      | true =>
          have hne : c v ≠ c u := hc v u hadj
          have hvalne : (c u).val ≠ (c v).val := fun h => hne (Fin.ext h.symm)
          have hdec : decide ((c u).val = (c v).val) = false := decide_eq_false hvalne
          rw [hdec]; decide
    have hsum := sumFin_le_sumFin hpt
    rw [sumFin_const, Nat.mul_one] at hsum
    exact hsum
  -- Step 2: Sum over `v : Fin n`
  have hsum_v := sumFin_le_sumFin hv_bound
  rw [sumFin_add, sumFin_const] at hsum_v
  -- Step 3: Show `∑_v classSize c (c v) = ∑_a (classSize c a)²`
  have hsq : sumFin n (fun v => classSize c (c v)) =
      sumFin k (fun a => classSize c a * classSize c a) := by
    have h1 : ∀ v : Fin n, classSize c (c v) =
        sumFin k (fun a => if (c v).val = a.val then classSize c a else 0) :=
      fun v => (sumFin_ite_eq (c v) (fun a => classSize c a)).symm
    rw [sumFin_congr h1, sumFin_comm n k]
    apply sumFin_congr; intro a
    have h2 : sumFin n (fun v => if (c v).val = a.val then classSize c a else 0) =
        sumFin n (fun v => (if colorClass c a v = true then 1 else 0) * classSize c a) := by
      apply sumFin_congr; intro v
      unfold colorClass
      cases hdec : decide ((c v).val = a.val) with
      | true => rw [if_pos (of_decide_eq_true hdec)]; simp
      | false => rw [if_neg (of_decide_eq_false hdec)]; simp
    rw [h2, sumFin_mul_right]
    rfl
  rw [hsq] at hsum_v
  exact hsum_v

/-- **Turán `k`-Colorable Edge-Density Theorem (`k_colorable_turan_edge_bound`)**:
    For every `k`-colorable `FinGraph n` (`k ≥ 1`),
    `k * twiceEdgeCount G ≤ (k - 1) * n * n` (i.e. `2|E| ≤ (1 - 1/k) n²`)! -/
theorem k_colorable_turan_edge_bound {n k : Nat} {G : FinGraph n}
    (hk : 1 ≤ k) (hcol : IsKColorable G k) :
    k * twiceEdgeCount G ≤ (k - 1) * n * n := by
  rcases hcol with ⟨c, hc⟩
  have h1 := twiceEdgeCount_add_sum_sq_classes_le hc
  have h2 := sumFin_sq_le_mul_sumFin_sq k (fun a => classSize c a)
  rw [sum_color_class_sizes c] at h2
  have hmul : k * (twiceEdgeCount G + sumFin k (fun a => classSize c a * classSize c a)) ≤ k * (n * n) :=
    Nat.mul_le_mul_left k h1
  rw [Nat.mul_add] at hmul
  have hsub : k * (n * n) = (k - 1) * n * n + n * n := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv => lhs; rw [hk1]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  rw [hsub] at hmul
  omega

/-- **`k = 5` Turán Specialization (`five_colorable_turan_edge_bound`)**:
    Every 5-colorable graph on `n` vertices satisfies `5 * twiceEdgeCount G ≤ 4 * n * n`! -/
theorem five_colorable_turan_edge_bound {n : Nat} {G : FinGraph n}
    (hcol : IsKColorable G 5) :
    5 * twiceEdgeCount G ≤ 4 * n * n :=
  k_colorable_turan_edge_bound (by decide) hcol

/-- **Turán Non-`k`-Colorability Obstruction (`not_k_colorable_of_turan_exceeded`)**:
    If `(k - 1) * n * n < k * twiceEdgeCount G` (`k ≥ 1`), then `G` is NOT `k`-colorable! -/
theorem not_k_colorable_of_turan_exceeded {n k : Nat} {G : FinGraph n}
    (hk : 1 ≤ k) (hturan : (k - 1) * n * n < k * twiceEdgeCount G) :
    ¬ IsKColorable G k := by
  intro hcol
  have hle := k_colorable_turan_edge_bound hk hcol
  omega

end ProtocolC.DiscreteGraphColoringAndTuran
