/-
  Protocol C — Discrete Dyadic Grid, E11 Conservation Ledgers, & Eisenstein / Bare-Square Arithmetic
  ==================================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — ZERO Mathlib, ZERO external imports, ZERO `sorry`,
  ZERO `native_decide`, ZERO custom axioms: `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Formally proves the discrete arithmetic foundations of `D4`, `E8`, and `E11`:
    1. **Dyadic Grid & Signed-Cell Ancestor Hierarchy (`E11-01`..`E11-05`)**:
       - Signed dyadic cells `DyadicCell := (level : Nat, x : Int, y : Int)` with exact Euclidean
         floor-division `parent` and iterated `ancestor h`, proving `ediv_two_bounds`,
         `ediv_pow2_step`, `ancestor_zero`, `ancestor_add`, `ancestor_coords`,
         `ancestor_coord_bounds`, and `dyadic_cell_nesting`.
       - `firstMark` / `firstMarkBit` visit-order predicate with `firstMark_antichain`,
         `firstMark_unique_on_chain`, and `firstMark_sum_le_one_on_chain`.
       - Flat binary-tape encoding `encodeBits : (N : Nat) → (Fin N → Bool) → Nat` proving
         `encodeBits_lt_pow2`, exact bit extraction `encodeBits_testBit_lt`, surplus-zero
         `encodeBits_testBit_ge`, and `encodeBits_injective`.
    2. **`L * T_coarse = T_D4` Scaling & `E11` Conservation / Pigeonhole Ledgers**:
       - Exact coarse-to-fine grid subdivision conservation `fine_grid_subdivision_conservation`
         (`L^2 * coarseCount N w`), single-tile exact `L^2` count, and exact horizon scaling
         `L * T_coarse = T_D4`.
       - `E11` defect/survivor budget ledger `e11_defect_survivor_ledger` and explicit
         finite-sum pigeonhole survivor existence `e11_pigeonhole_survivor_exists`.
       - Exact horizon clipping, offset/remainder conservation (`offset + rem = horizon`), and
         `B ≥ 176` floor monotonicity.
    3. **Eisenstein Lattice `ℤ[ω]`, 60°-Rotation Bijection, & Finite-Arithmetic Bare-Square Motion**:
       - Exact Eisenstein lattice `ℤ[ω]` (`ω² - ω + 1 = 0`, norm `N(a, b) = a² + ab + b²`):
         `eisenNorm_nonneg`, `eisenNorm_eq_zero_iff`, exact 60°-rotation bijection `rot60`
         (`rot60_norm`, `rot60_pow3_neg`, `rot60_pow6`, `rot60_sub_eq_rot120`,
         `rot60_equilateral_norm`, `eisenMul_norm`, `eisenNorm_cauchy_identity`,
         `eisenNorm_triangle_sq`, `eisenstein_two_step_norms`).
       - Exact 2D integer squared-distance (`sqDist_nonneg`, `sqDist_symm`, `sqDist_triangle_sq`,
         `sqDist_two_mul_triangle`).
       - Bare-square signed 2-step displacement contraction & finite-step crossing theorems
         (`gap_contraction_linear`, `finite_step_crossing_bound`, `bare_square_two_step_crossing`).
-/

namespace ProtocolC.E11DiscreteGridArithmetic

/-! ## Section 0: Pure-`Init` Finite Sums & Euclidean Division Helpers -/

/-- Exact finite sum `∑_{i < n} f i` over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0,     _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFin_zero (f : Fin 0 → Nat) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    sumFin (n + 1) f = sumFin n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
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
      simp only [sumFin_succ, ih]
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
      simp only [sumFin_succ, ih, Nat.mul_add]

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      simp only [sumFin_succ]
      have h1 := ih (fun i => h i.castSucc)
      have h2 := h (Fin.last k)
      omega

theorem exists_lt_of_sumFin_lt {n : Nat} {f g : Fin n → Nat}
    (h : sumFin n f < sumFin n g) : ∃ i : Fin n, f i < g i := by
  induction n with
  | zero => simp [sumFin] at h
  | succ k ih =>
      simp only [sumFin_succ] at h
      by_cases hlast : f (Fin.last k) < g (Fin.last k)
      · exact ⟨Fin.last k, hlast⟩
      · have hprev : sumFin k (fun i => f i.castSucc) < sumFin k (fun i => g i.castSucc) := by omega
        rcases ih hprev with ⟨i, hi⟩
        exact ⟨i.castSucc, hi⟩

/-- Nonnegativity of every integer square `0 ≤ x * x` (pure `Init`). -/
theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have h1 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at h1
    exact h1

/-- Helper: a `sumFin` of all zeros equals `0`. -/
theorem sumFin_eq_zero {n : Nat} {f : Fin n → Nat} (h : ∀ i : Fin n, f i = 0) :
    sumFin n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumFin_succ]
      rw [ih (fun i => h i.castSucc), h (Fin.last k)]

/-- Uniqueness of Euclidean division quotient for positive integer divisor `d > 0`. -/
theorem int_ediv_unique {a d q r : Int} (hd : 0 < d)
    (heq : a = d * q + r) (hr0 : 0 ≤ r) (hrd : r < d) :
    Int.ediv a d = q := by
  have hspec : d * Int.ediv a d + Int.emod a d = a := Int.mul_ediv_add_emod a d
  have hrem0 : 0 ≤ Int.emod a d := Int.emod_nonneg a (by omega)
  have hremd : Int.emod a d < d := Int.emod_lt_of_pos a hd
  have hdiff : d * (Int.ediv a d - q) = r - Int.emod a d := by
    have h1 : d * Int.ediv a d + Int.emod a d = d * q + r := by omega
    rw [Int.mul_sub]
    omega
  by_cases hlt : Int.ediv a d < q
  · have hle : Int.ediv a d - q ≤ -1 := by omega
    have hmul : d * (Int.ediv a d - q) ≤ d * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
    omega
  · by_cases hgt : q < Int.ediv a d
    · have hge : 1 ≤ Int.ediv a d - q := by omega
      have hmul : d * 1 ≤ d * (Int.ediv a d - q) := Int.mul_le_mul_of_nonneg_left hge (by omega)
      omega
    · omega

/-! ## Section 1: Dyadic Grid, Signed-Cell Ancestor Hierarchy, Antichains & Flat Bit-Tape -/

/-- Exact floor-division bounds for `Int.ediv x 2`. -/
theorem ediv_two_bounds (x : Int) :
    2 * Int.ediv x 2 ≤ x ∧ x ≤ 2 * Int.ediv x 2 + 1 := by
  have h1 : 2 * Int.ediv x 2 + Int.emod x 2 = x := Int.mul_ediv_add_emod x 2
  have h2 : 0 ≤ Int.emod x 2 := Int.emod_nonneg x (by decide)
  have h3 : Int.emod x 2 < 2 := Int.emod_lt_of_pos x (by decide)
  omega

/-- Exact nested Euclidean division by powers of 2:
    `Int.ediv (Int.ediv x 2) (2^h) = Int.ediv x (2^(h+1))`. -/
theorem ediv_pow2_step (x : Int) (h : Nat) :
    Int.ediv (Int.ediv x 2) ((2 ^ h : Nat) : Int) = Int.ediv x ((2 ^ (h + 1) : Nat) : Int) := by
  have hpow_pos : (0 : Int) < ((2 ^ h : Nat) : Int) :=
    Int.ofNat_lt.mpr (Nat.pow_pos (a := 2) (n := h) (by decide))
  have hpow1_pos : (0 : Int) < ((2 ^ (h + 1) : Nat) : Int) :=
    Int.ofNat_lt.mpr (Nat.pow_pos (a := 2) (n := h + 1) (by decide))
  have hpow_eq : ((2 ^ (h + 1) : Nat) : Int) = 2 * ((2 ^ h : Nat) : Int) := by
    have hnat : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hnat, Int.natCast_mul]
    rfl
  let q1 := Int.ediv x 2
  let r1 := Int.emod x 2
  let q2 := Int.ediv q1 ((2 ^ h : Nat) : Int)
  let r2 := Int.emod q1 ((2 ^ h : Nat) : Int)
  have hx1 : 2 * q1 + r1 = x := Int.mul_ediv_add_emod x 2
  have hr1_0 : 0 ≤ r1 := Int.emod_nonneg x (by decide)
  have hr1_lt : r1 < 2 := Int.emod_lt_of_pos x (by decide)
  have hq1 : ((2 ^ h : Nat) : Int) * q2 + r2 = q1 := Int.mul_ediv_add_emod q1 ((2 ^ h : Nat) : Int)
  have hr2_0 : 0 ≤ r2 := Int.emod_nonneg q1 (by omega)
  have hr2_lt : r2 < ((2 ^ h : Nat) : Int) := Int.emod_lt_of_pos q1 hpow_pos
  have hdecomp : x = ((2 ^ (h + 1) : Nat) : Int) * q2 + (2 * r2 + r1) := by
    rw [hpow_eq, ← hx1, ← hq1, Int.mul_add, Int.mul_assoc]
    omega
  exact (int_ediv_unique hpow1_pos hdecomp (by omega) (by rw [hpow_eq]; omega)).symm

/-- Exact dyadic coordinate bounds at depth `h`:
    `(x / 2^h) * 2^h ≤ x < (x / 2^h + 1) * 2^h`. -/
theorem ancestor_coord_bounds (x : Int) (h : Nat) :
    Int.ediv x ((2 ^ h : Nat) : Int) * ((2 ^ h : Nat) : Int) ≤ x ∧
    x < (Int.ediv x ((2 ^ h : Nat) : Int) + 1) * ((2 ^ h : Nat) : Int) := by
  have hpow_pos : (0 : Int) < ((2 ^ h : Nat) : Int) :=
    Int.ofNat_lt.mpr (Nat.pow_pos (a := 2) (n := h) (by decide))
  have hspec : ((2 ^ h : Nat) : Int) * Int.ediv x ((2 ^ h : Nat) : Int) +
      Int.emod x ((2 ^ h : Nat) : Int) = x :=
    Int.mul_ediv_add_emod x ((2 ^ h : Nat) : Int)
  have hr0 : 0 ≤ Int.emod x ((2 ^ h : Nat) : Int) := Int.emod_nonneg x (by omega)
  have hrd : Int.emod x ((2 ^ h : Nat) : Int) < ((2 ^ h : Nat) : Int) :=
    Int.emod_lt_of_pos x hpow_pos
  rw [Int.add_mul, Int.one_mul, Int.mul_comm (Int.ediv x _) _]
  omega

/-- Signed dyadic cell `(level, x, y)` representing `[x/2^level, (x+1)/2^level) × [y/2^level, (y+1)/2^level)`. -/
structure DyadicCell where
  level : Nat
  x     : Int
  y     : Int
  deriving DecidableEq, Repr

/-- Dyadic parent map `(k, x, y) ↦ (k - 1, ⌊x/2⌋, ⌊y/2⌋)`. -/
def DyadicCell.parent (c : DyadicCell) : DyadicCell :=
  ⟨c.level - 1, Int.ediv c.x 2, Int.ediv c.y 2⟩

/-- Iterated `h`-step dyadic ancestor. -/
def DyadicCell.ancestor : Nat → DyadicCell → DyadicCell
  | 0,     c => c
  | h + 1, c => DyadicCell.ancestor h c.parent

theorem ancestor_zero (c : DyadicCell) : c.ancestor 0 = c := rfl

theorem ancestor_succ (h : Nat) (c : DyadicCell) :
    c.ancestor (h + 1) = c.parent.ancestor h := rfl

theorem ancestor_add (h1 h2 : Nat) (c : DyadicCell) :
    c.ancestor (h1 + h2) = (c.ancestor h1).ancestor h2 := by
  induction h1 generalizing c with
  | zero => simp [DyadicCell.ancestor]
  | succ k ih =>
      have hsucc : k + 1 + h2 = (k + h2) + 1 := by omega
      rw [hsucc, ancestor_succ, ancestor_succ, ih c.parent]

/-- Exact closed-form coordinates of the `h`-th dyadic ancestor:
    `(c.level - h, ⌊c.x / 2^h⌋, ⌊c.y / 2^h⌋)`. -/
theorem ancestor_coords (h : Nat) (c : DyadicCell) :
    c.ancestor h =
      ⟨c.level - h, Int.ediv c.x ((2 ^ h : Nat) : Int), Int.ediv c.y ((2 ^ h : Nat) : Int)⟩ := by
  induction h generalizing c with
  | zero =>
      cases c with
      | mk lvl cx cy =>
          simp only [DyadicCell.ancestor, Nat.sub_zero, Nat.pow_zero]
          congr 1
          · exact (Int.ediv_one cx).symm
          · exact (Int.ediv_one cy).symm
  | succ k ih =>
      rw [ancestor_succ, ih c.parent]
      simp only [DyadicCell.parent]
      congr 1
      · omega
      · exact ediv_pow2_step c.x k
      · exact ediv_pow2_step c.y k

/-- **Dyadic Cell Nesting Theorem (`dyadic_cell_nesting`)**:
    For every cell `c` and ancestor height `h`, the scaled coordinates of `c` lie strictly
    inside the `2^h`-rescaled box of `c.ancestor h`. -/
theorem dyadic_cell_nesting (h : Nat) (c : DyadicCell) :
    let a := c.ancestor h
    let s : Int := ((2 ^ h : Nat) : Int)
    a.x * s ≤ c.x ∧ c.x + 1 ≤ (a.x + 1) * s ∧
    a.y * s ≤ c.y ∧ c.y + 1 ≤ (a.y + 1) * s := by
  dsimp only
  rw [ancestor_coords h c]
  dsimp only
  have hx := ancestor_coord_bounds c.x h
  have hy := ancestor_coord_bounds c.y h
  exact ⟨hx.1, by omega, hy.1, by omega⟩

/-! ### Signed-Ancestor First-Mark Antichain (`firstMark`, `firstMark_antichain`, `firstMark_sum_le_one_on_chain`) -/

/-- Checks whether any proper ancestor at height `1 ≤ h ≤ m` satisfies `P`. -/
def anyProperAncestor (P : DyadicCell → Bool) (c : DyadicCell) : Nat → Bool
  | 0     => false
  | m + 1 => P (c.ancestor (m + 1)) || anyProperAncestor P c m

theorem anyProperAncestor_true_iff (P : DyadicCell → Bool) (c : DyadicCell) (m : Nat) :
    anyProperAncestor P c m = true ↔ ∃ h : Nat, 1 ≤ h ∧ h ≤ m ∧ P (c.ancestor h) = true := by
  induction m with
  | zero =>
      simp only [anyProperAncestor, Bool.false_eq_true, false_iff]
      intro ⟨h, h1, h0, _⟩
      omega
  | succ k ih =>
      simp only [anyProperAncestor, Bool.or_eq_true, ih]
      constructor
      · intro h
        rcases h with htop | ⟨h0, h1, hle, hp⟩
        · exact ⟨k + 1, by omega, Nat.le_refl _, htop⟩
        · exact ⟨h0, h1, by omega, hp⟩
      · intro ⟨h0, h1, hle, hp⟩
        by_cases heq : h0 = k + 1
        · subst heq; exact Or.inl hp
        · exact Or.inr ⟨h0, h1, by omega, hp⟩

/-- First-mark visit predicate: `true` iff `P c = true` and EVERY proper ancestor
    (`1 ≤ h ≤ c.level`) fails `P`. -/
def firstMark (P : DyadicCell → Bool) (c : DyadicCell) : Bool :=
  P c && !(anyProperAncestor P c c.level)

/-- `{0, 1}`-valued indicator of `firstMark`. -/
def firstMarkBit (P : DyadicCell → Bool) (c : DyadicCell) : Nat :=
  if firstMark P c then 1 else 0

/-- **First-Mark Antichain Theorem (`firstMark_antichain`)**:
    No cell `c` and proper ancestor `c.ancestor h` (`1 ≤ h ≤ c.level`) can both be first-marked! -/
theorem firstMark_antichain (P : DyadicCell → Bool) (c : DyadicCell) (h : Nat)
    (h1 : 1 ≤ h) (hle : h ≤ c.level) :
    ¬ (firstMark P c = true ∧ firstMark P (c.ancestor h) = true) := by
  intro ⟨hc, ha⟩
  simp only [firstMark, Bool.and_eq_true, Bool.not_eq_true'] at hc ha
  have hany : anyProperAncestor P c c.level = true :=
    (anyProperAncestor_true_iff P c c.level).mpr ⟨h, h1, hle, ha.1⟩
  rw [hany] at hc
  cases hc.2

/-- **Chain Uniqueness Theorem (`firstMark_unique_on_chain`)**:
    Along the root-to-leaf chain `{c.ancestor h | 0 ≤ h ≤ c.level}`, any two first-marked
    cells have the exact same height `h1 = h2`. -/
theorem firstMark_unique_on_chain (P : DyadicCell → Bool) (c : DyadicCell)
    {h1 h2 : Nat} (hle1 : h1 ≤ c.level) (hle2 : h2 ≤ c.level)
    (hm1 : firstMark P (c.ancestor h1) = true)
    (hm2 : firstMark P (c.ancestor h2) = true) :
    h1 = h2 := by
  by_cases hlt : h1 < h2
  · exfalso
    have hd1 : 1 ≤ h2 - h1 := by omega
    have hlv : (c.ancestor h1).level = c.level - h1 := by rw [ancestor_coords]
    have hdle : h2 - h1 ≤ (c.ancestor h1).level := by omega
    have hanc : (c.ancestor h1).ancestor (h2 - h1) = c.ancestor h2 := by
      rw [← ancestor_add]
      have : h1 + (h2 - h1) = h2 := by omega
      rw [this]
    exact firstMark_antichain P (c.ancestor h1) (h2 - h1) hd1 hdle ⟨hm1, hanc ▸ hm2⟩
  · by_cases hgt : h2 < h1
    · exfalso
      have hd1 : 1 ≤ h1 - h2 := by omega
      have hlv : (c.ancestor h2).level = c.level - h2 := by rw [ancestor_coords]
      have hdle : h1 - h2 ≤ (c.ancestor h2).level := by omega
      have hanc : (c.ancestor h2).ancestor (h1 - h2) = c.ancestor h1 := by
        rw [← ancestor_add]
        have : h2 + (h1 - h2) = h1 := by omega
        rw [this]
      exact firstMark_antichain P (c.ancestor h2) (h1 - h2) hd1 hdle ⟨hm2, hanc ▸ hm1⟩
    · omega

/-- Sum of `firstMarkBit` along the chain `c.ancestor 0, ..., c.ancestor c.level`. -/
def chainFirstMarkSum (P : DyadicCell → Bool) (c : DyadicCell) : Nat :=
  sumFin (c.level + 1) (fun h => firstMarkBit P (c.ancestor h.val))

/-- **Chain Mark Budget Theorem (`firstMark_sum_le_one_on_chain`)**:
    Along ANY root-to-leaf dyadic chain, `∑_{h = 0}^{c.level} firstMarkBit P (c.ancestor h) ≤ 1`! -/
theorem firstMark_sum_le_one_on_chain (P : DyadicCell → Bool) (c : DyadicCell) :
    chainFirstMarkSum P c ≤ 1 := by
  unfold chainFirstMarkSum
  suffices ∀ (m : Nat) (hm : m ≤ c.level + 1),
      sumFin m (fun h => firstMarkBit P (c.ancestor h.val)) ≤ 1 from
    this (c.level + 1) (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
      intro _; simp [sumFin]
  | succ k ih =>
      intro hk
      simp only [sumFin_succ]
      by_cases hlast : firstMark P (c.ancestor k) = true
      · have hprev0 : sumFin k (fun i => firstMarkBit P (c.ancestor i.castSucc.val)) = 0 := by
          apply sumFin_eq_zero
          intro i
          unfold firstMarkBit
          cases hi : firstMark P (c.ancestor i.castSucc.val)
          · rfl
          · exfalso
            have heq := firstMark_unique_on_chain P c (by omega) (by omega) hi hlast
            have hlt := i.isLt
            simp only [Fin.val_castSucc] at heq
            omega
        have hbit : firstMarkBit P (c.ancestor (Fin.last k).val) = 1 := by
          unfold firstMarkBit; simp [Fin.last, hlast]
        rw [hprev0, hbit]
        exact Nat.le_refl 1
      · have hbit0 : firstMarkBit P (c.ancestor (Fin.last k).val) = 0 := by
          unfold firstMarkBit
          have hfl : firstMark P (c.ancestor k) = false := by
            cases hm : firstMark P (c.ancestor k)
            · rfl
            · exact False.elim (hlast hm)
          simp [Fin.last, hfl]
        have hcongr :
            sumFin k (fun i => firstMarkBit P (c.ancestor i.castSucc.val)) =
            sumFin k (fun i => firstMarkBit P (c.ancestor i.val)) :=
          sumFin_congr (fun _ => rfl)
        have hprev := ih (by omega)
        rw [hcongr, hbit0]
        omega

/-! ### Flat Binary-Tape Encoding: Bound, Exact Bit Extraction, Surplus-Zero & Injectivity -/

/-- Little-endian flat binary-tape encoding `∑_{i < N} (f i) * 2^i`. -/
def encodeBits : (N : Nat) → (Fin N → Bool) → Nat
  | 0,     _ => 0
  | N + 1, f => encodeBits N (fun i => f i.castSucc) + (if f (Fin.last N) then 2 ^ N else 0)

theorem encodeBits_lt_pow2 (N : Nat) (f : Fin N → Bool) :
    encodeBits N f < 2 ^ N := by
  induction N with
  | zero => simp [encodeBits]
  | succ k ih =>
      simp only [encodeBits, Nat.pow_succ]
      have h := ih (fun i => f i.castSucc)
      cases f (Fin.last k) <;> simp <;> omega

/-- Exact `i`-th bit extraction matching `Nat.testBit`. -/
theorem testBit_eq_div_mod2 (n i : Nat) :
    Nat.testBit n i = ((n / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  cases h : (n / 2 ^ i) % 2 == 1
  · simp only [beq_eq_false_iff_ne] at h
    simp [h]
  · simp only [beq_iff_eq] at h
    simp [h]

/-- **Surplus-Zero Theorem (`encodeBits_testBit_ge`)**:
    Every bit position `i ≥ N` of `encodeBits N f` is `false`. -/
theorem encodeBits_testBit_ge (N : Nat) (f : Fin N → Bool) {i : Nat} (hi : N ≤ i) :
    Nat.testBit (encodeBits N f) i = false := by
  rw [testBit_eq_div_mod2]
  have hlt : encodeBits N f < 2 ^ i :=
    Nat.lt_of_lt_of_le (encodeBits_lt_pow2 N f) (Nat.pow_le_pow_right (by decide) hi)
  rw [Nat.div_eq_of_lt hlt]
  rfl

/-- **Exact Bit Extraction Theorem (`encodeBits_testBit_lt`)**:
    For every `i < N`, `Nat.testBit (encodeBits N f) i = f ⟨i, hi⟩`. -/
theorem encodeBits_testBit_lt :
    ∀ (N : Nat) (f : Fin N → Bool) (i : Nat) (hi : i < N),
      Nat.testBit (encodeBits N f) i = f ⟨i, hi⟩
  | 0, _, _, hi => nomatch hi
  | k + 1, f, i, hi => by
      simp only [encodeBits]
      have hlt_k : encodeBits k (fun j => f j.castSucc) < 2 ^ k :=
        encodeBits_lt_pow2 k (fun j => f j.castSucc)
      by_cases heq : i = k
      · subst heq
        rw [testBit_eq_div_mod2]
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
        cases hf : f (Fin.last i) with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [Nat.div_eq_of_lt hlt_k]
            change (0 % 2 == 1) = f (Fin.last i)
            rw [hf]; rfl
        | true =>
            simp only [↓reduceIte]
            have hdiv : (encodeBits i (fun j => f j.castSucc) + 2 ^ i) / 2 ^ i = 1 := by
              rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt_k]
            rw [hdiv]
            change (1 % 2 == 1) = f (Fin.last i)
            rw [hf]; rfl
      · have hik : i < k := by omega
        have hih := encodeBits_testBit_lt k (fun j => f j.castSucc) i hik
        cases hf : f (Fin.last k) with
        | false =>
            simpa [hf] using hih
        | true =>
            simp only [↓reduceIte]
            rw [testBit_eq_div_mod2] at hih ⊢
            have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
            have hpow_split : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
              have hexp : i + (1 + (k - i - 1)) = k := by omega
              calc 2 ^ k = 2 ^ (i + (1 + (k - i - 1))) := by rw [hexp]
                _ = 2 ^ i * 2 ^ (1 + (k - i - 1)) := Nat.pow_add 2 i _
                _ = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by rw [Nat.pow_add, Nat.pow_one]
            rw [hpow_split, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]
            exact hih

/-- **Flat Binary-Tape Injectivity Theorem (`encodeBits_injective`)**:
    `encodeBits N f = encodeBits N g → ∀ i : Fin N, f i = g i`. -/
theorem encodeBits_injective {N : Nat} {f g : Fin N → Bool}
    (h : encodeBits N f = encodeBits N g) : ∀ i : Fin N, f i = g i := by
  intro i
  rw [← encodeBits_testBit_lt N f i.val i.isLt,
      ← encodeBits_testBit_lt N g i.val i.isLt, h]

/-! ## Section 2: `L * T_coarse = T_D4` Scaling & `E11` Conservation / Pigeonhole Ledgers -/

/-- Fine-to-coarse coordinate projection `i ↦ ⌊i / L⌋` from `Fin (L * N)` to `Fin N`. -/
def fineToCoarse (L N : Nat) (_hL : 0 < L) (i : Fin (L * N)) : Fin N :=
  ⟨i.val / L, Nat.div_lt_of_lt_mul i.isLt⟩

/-- Helper: splitting `sumFin (a + b)` into `sumFin a` + shifted `sumFin b`. -/
theorem sumFin_split_add (a b : Nat) (f : Fin (a + b) → Nat) :
    sumFin (a + b) f =
    sumFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
    sumFin b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
      simp [sumFin]
  | succ k ih =>
      simp only [sumFin_succ]
      have hprev := ih (fun i => f ⟨i.val, by omega⟩)
      have hlast : (⟨a + (Fin.last k).val, Nat.add_lt_add_left (Fin.last k).isLt a⟩ : Fin (a + (k + 1))) =
          Fin.last (a + k) := by
        apply Fin.ext; simp [Fin.last]
      rw [hlast]
      change sumFin (a + k) (fun i => f i.castSucc) + f (Fin.last (a + k)) = _
      have hcast : sumFin (a + k) (fun i => f i.castSucc) =
          sumFin (a + k) (fun i => f ⟨i.val, by omega⟩) :=
        sumFin_congr (fun _ => rfl)
      have hright_congr :
          sumFin k (fun j => f ⟨(⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ : Fin (a + k)).val, by omega⟩) =
          sumFin k (fun j => f ⟨a + j.castSucc.val, Nat.add_lt_add_left j.castSucc.isLt a⟩) :=
        sumFin_congr (fun _ => rfl)
      have hleft_congr :
          sumFin a (fun i => f ⟨(⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a k)⟩ : Fin (a + k)).val, by omega⟩) =
          sumFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (k + 1))⟩) :=
        sumFin_congr (fun _ => rfl)
      rw [hcast, hprev, hleft_congr, hright_congr]
      omega

/-- Exact 1D coarse-to-fine refinement sum:
    pulling a coarse function `g : Fin N → Nat` back along `fineToCoarse L N` multiplies
    the sum by exactly `L`. -/
theorem sumFin_fine_pullback (L N : Nat) (hL : 0 < L) (g : Fin N → Nat) :
    sumFin (L * N) (fun i => g (fineToCoarse L N hL i)) = L * sumFin N g := by
  induction N with
  | zero =>
      simp [sumFin]
  | succ k ih =>
      have hmul : L * (k + 1) = L * k + L := Nat.mul_succ L k
      have hcast : ∀ (m1 m2 : Nat) (heq : m1 = m2) (F : Fin m2 → Nat),
          sumFin m2 F = sumFin m1 (fun i => F ⟨i.val, heq ▸ i.isLt⟩) := by
        intro m1 m2 heq F; subst heq; rfl
      rw [hcast (L * k + L) (L * (k + 1)) hmul.symm _]
      rw [sumFin_split_add (L * k) L _]
      have hleft :
          sumFin (L * k) (fun i =>
            g (fineToCoarse L (k + 1) hL ⟨i.val, by omega⟩)) =
          sumFin (L * k) (fun i => g (fineToCoarse L k hL i).castSucc) := by
        apply sumFin_congr
        intro i
        congr 1
      have hright :
          sumFin L (fun j =>
            g (fineToCoarse L (k + 1) hL ⟨L * k + j.val, by omega⟩)) =
          L * g (Fin.last k) := by
        have hconst : ∀ j : Fin L,
            g (fineToCoarse L (k + 1) hL ⟨L * k + j.val, by omega⟩) = g (Fin.last k) := by
          intro j
          congr 1
          apply Fin.ext
          simp only [fineToCoarse, Fin.last]
          rw [Nat.mul_add_div hL, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        rw [sumFin_congr hconst, sumFin_const]
      rw [hleft, hright, ih (fun i => g i.castSucc)]
      simp only [sumFin_succ, Nat.mul_add]

/-- Coarse `N × N` grid weight total. -/
def coarseGridSum (N : Nat) (w : Fin N → Fin N → Nat) : Nat :=
  sumFin N (fun i => sumFin N (fun j => w i j))

/-- **Exact 2D Coarse-to-Fine Grid Subdivision Conservation (`fine_grid_subdivision_conservation`)**:
    Refining an `N × N` coarse grid by factor `L ≥ 1` into `(L * N) × (L * N)` fine cells
    multiplies every coarse tile's weight by `L^2`, giving total fine weight `= L^2 * coarseGridSum`. -/
theorem fine_grid_subdivision_conservation (L N : Nat) (hL : 0 < L)
    (w : Fin N → Fin N → Nat) :
    sumFin (L * N) (fun i => sumFin (L * N) (fun j =>
      w (fineToCoarse L N hL i) (fineToCoarse L N hL j))) =
    (L * L) * coarseGridSum N w := by
  have hinner : ∀ i : Fin (L * N),
      sumFin (L * N) (fun j => w (fineToCoarse L N hL i) (fineToCoarse L N hL j)) =
      L * sumFin N (fun j => w (fineToCoarse L N hL i) j) :=
    fun i => sumFin_fine_pullback L N hL (fun j => w (fineToCoarse L N hL i) j)
  rw [sumFin_congr hinner, sumFin_mul_left]
  rw [sumFin_fine_pullback L N hL (fun i => sumFin N (fun j => w i j))]
  unfold coarseGridSum
  rw [Nat.mul_assoc]

/-- Exact single coarse tile cardinality: every coarse tile `(i0, j0)` contains exactly `L * L` fine cells! -/
theorem fine_cells_per_coarse_tile (L N : Nat) (hL : 0 < L) (i0 j0 : Fin N) :
    sumFin (L * N) (fun i => sumFin (L * N) (fun j =>
      if fineToCoarse L N hL i == i0 && fineToCoarse L N hL j == j0 then 1 else 0)) =
    L * L := by
  let w : Fin N → Fin N → Nat := fun a b => if a == i0 && b == j0 then 1 else 0
  have h := fine_grid_subdivision_conservation L N hL w
  have h1 : coarseGridSum N w = 1 := by
    have hsingle : ∀ {m : Nat} (k0 : Fin m),
        sumFin m (fun k => if k == k0 then 1 else 0) = 1 := by
      intro m k0
      induction m with
      | zero => exact Fin.elim0 k0
      | succ n ih =>
          simp only [sumFin_succ]
          by_cases hlast : k0 = Fin.last n
          · subst hlast
            have h0 : sumFin n (fun i => if i.castSucc == Fin.last n then 1 else 0) = 0 := by
              have hall : ∀ i : Fin n, (if i.castSucc == Fin.last n then 1 else 0) = 0 := by
                intro i
                have hne : (i.castSucc == Fin.last n) = false := beq_false_of_ne (by
                  intro heq; have := congrArg Fin.val heq; simp [Fin.last] at this; omega)
                simp [hne]
              rw [sumFin_congr hall, sumFin_const]; simp
            rw [h0]; simp
          · have hlt : k0.val < n := by
              have := k0.isLt; have hne : k0.val ≠ n := fun h => hlast (Fin.ext h); omega
            let k0' : Fin n := ⟨k0.val, hlt⟩
            have hneLast : (Fin.last n == k0) = false := beq_false_of_ne (Ne.symm hlast)
            have hconv : sumFin n (fun i => if i.castSucc == k0 then 1 else 0) =
                sumFin n (fun i => if i == k0' then 1 else 0) := by
              apply sumFin_congr; intro i
              by_cases hi : i = k0'
              · subst hi; have : k0'.castSucc = k0 := Fin.ext rfl; simp [this]
              · have h1' : (i == k0') = false := beq_false_of_ne hi
                have h2' : (i.castSucc == k0) = false := beq_false_of_ne (fun heq =>
                  hi (Fin.ext (by have := congrArg Fin.val heq; simpa [k0'] using this)))
                simp [h1', h2']
            rw [hconv, hneLast, ih k0']; simp
    unfold coarseGridSum w
    have hrow : ∀ a : Fin N,
        sumFin N (fun b => if a == i0 && b == j0 then 1 else 0) = if a == i0 then 1 else 0 := by
      intro a
      cases ha : (a == i0)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [sumFin_const]; simp
      · simp only [Bool.true_and, ↓reduceIte]
        exact hsingle j0
    rw [sumFin_congr hrow]
    exact hsingle i0
  rw [h, h1, Nat.mul_one]

/-- **Exact `L * T_coarse = T_D4` Horizon-Scaling Identity**:
    Dividing `T_D4 = L * T_coarse` into blocks of length `L > 0` yields `T_coarse` blocks with
    remainder `0`, and summing `L` over `T_coarse` blocks recovers `T_D4`. -/
theorem d4_horizon_scaling (L T_coarse : Nat) (hL : 0 < L) :
    let T_D4 := L * T_coarse
    T_D4 / L = T_coarse ∧ T_D4 % L = 0 ∧ sumFin T_coarse (fun _ => L) = T_D4 := by
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.mul_div_right T_coarse hL
  · exact Nat.mul_mod_right L T_coarse
  · rw [sumFin_const, Nat.mul_comm]

/-- **`E11` Defect / Survivor Conservation Ledger (`e11_defect_survivor_ledger`)**:
    If `badBirth + badAng + badSep + survivors = total` and the three defect budgets satisfy
    `badBirth ≤ B_b`, `badAng ≤ B_a`, `badSep ≤ B_s` with `B_b + B_a + B_s < total`, then
    `survivors ≥ total - (B_b + B_a + B_s) ≥ 1`. -/
theorem e11_defect_survivor_ledger {badBirth badAng badSep survivors total B_b B_a B_s : Nat}
    (hcons : badBirth + badAng + badSep + survivors = total)
    (hb : badBirth ≤ B_b) (ha : badAng ≤ B_a) (hs : badSep ≤ B_s)
    (hstrict : B_b + B_a + B_s < total) :
    total - (B_b + B_a + B_s) ≤ survivors ∧ 1 ≤ survivors := by
  omega

/-- **`E11` Finite-Sum Pigeonhole Survivor Existence (`e11_pigeonhole_survivor_exists`)**:
    Given `total` candidates and three defect predicates whose total counts sum to strictly
    less than `total`, there exists an explicit survivor `idx : Fin total` passing ALL three
    checks! -/
theorem e11_pigeonhole_survivor_exists {total : Nat}
    (isBadBirth isBadAng isBadSep : Fin total → Bool)
    (hbudget :
      sumFin total (fun i => if isBadBirth i then 1 else 0) +
      sumFin total (fun i => if isBadAng i then 1 else 0) +
      sumFin total (fun i => if isBadSep i then 1 else 0) < total) :
    ∃ idx : Fin total,
      isBadBirth idx = false ∧ isBadAng idx = false ∧ isBadSep idx = false := by
  have hsum :
      sumFin total (fun i =>
        (if isBadBirth i then 1 else 0) +
        (if isBadAng i then 1 else 0) +
        (if isBadSep i then 1 else 0)) <
      sumFin total (fun _ => 1) := by
    rw [sumFin_add, sumFin_add, sumFin_const, Nat.mul_one]
    exact hbudget
  rcases exists_lt_of_sumFin_lt hsum with ⟨idx, hidx⟩
  refine ⟨idx, ?_, ?_, ?_⟩
  · cases h : isBadBirth idx <;> simp [h] at hidx ⊢
  · cases h : isBadAng idx <;> simp [h] at hidx ⊢
  · cases h : isBadSep idx <;> simp [h] at hidx ⊢

/-- **`E11` Horizon Clipping, Offset Conservation, & `B ≥ 176` Floor Monotonicity**:
    Exact conservation `offset + (horizon - offset) = horizon`, clipping `min t horizon ≤ horizon`,
    and `B ≥ 176` floor stability. -/
theorem e11_horizon_offset_and_floor {offset horizon t B B' : Nat}
    (hoff : offset ≤ horizon) (hB : 176 ≤ B) (hBB' : B ≤ B') :
    offset + (horizon - offset) = horizon ∧
    min t horizon ≤ horizon ∧
    176 ≤ B' ∧
    176 ≤ max 176 B ∧
    max 176 B = B := by
  refine ⟨by omega, Nat.min_le_right t horizon, by omega, Nat.le_max_left 176 B, ?_⟩
  exact Nat.max_eq_right hB

/-! ## Section 3: Eisenstein Lattice `ℤ[ω]`, 60°-Rotation Bijection, & Bare-Square Endpoint Motion -/

/-- Exact Eisenstein integer `a + bω ∈ ℤ[ω]` where `ω² - ω + 1 = 0` (`ω = e^{iπ/3}`). -/
structure Eisenstein where
  a : Int
  b : Int
  deriving DecidableEq, Repr

/-- Exact squared Euclidean norm `N(a + bω) = a² + ab + b²`. -/
def eisenNorm (v : Eisenstein) : Int :=
  v.a * v.a + v.a * v.b + v.b * v.b

/-- Exact Eisenstein vector addition, subtraction, negation, and scalar multiplication. -/
def eisenAdd (u v : Eisenstein) : Eisenstein := ⟨u.a + v.a, u.b + v.b⟩
def eisenSub (u v : Eisenstein) : Eisenstein := ⟨u.a - v.a, u.b - v.b⟩
def eisenNeg (v : Eisenstein) : Eisenstein := ⟨-v.a, -v.b⟩
def eisenScale (k : Int) (v : Eisenstein) : Eisenstein := ⟨k * v.a, k * v.b⟩

/-- Exact Eisenstein ring multiplication `(a + bω)(c + dω) = (ac - bd) + (ad + bc + bd)ω`. -/
def eisenMul (u v : Eisenstein) : Eisenstein :=
  ⟨u.a * v.a - u.b * v.b, u.a * v.b + u.b * v.a + u.b * v.b⟩

/-- Exact 60° counter-clockwise rotation `v ↦ ω * v = (-b, a + b)`. -/
def rot60 (v : Eisenstein) : Eisenstein := ⟨-v.b, v.a + v.b⟩

/-- Exact inverse 60° rotation `v ↦ ω⁻¹ * v = (a + b, -a)`. -/
def rot60Inv (v : Eisenstein) : Eisenstein := ⟨v.a + v.b, -v.a⟩

/-- `4 * N(a, b) = (2a + b)² + 3b² ≥ 0`. -/
theorem eisenNorm_four_mul (v : Eisenstein) :
    4 * eisenNorm v = (2 * v.a + v.b) * (2 * v.a + v.b) + 3 * (v.b * v.b) := by
  unfold eisenNorm
  have h1 : (2 * v.a + v.b) * (2 * v.a + v.b) = 4 * (v.a * v.a) + 4 * (v.a * v.b) + v.b * v.b := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have hc : v.b * (2 * v.a) = 2 * (v.a * v.b) := by
      rw [Int.mul_left_comm, Int.mul_comm v.b v.a]
    have hd : 2 * (v.a * (2 * v.a)) = 4 * (v.a * v.a) := by
      rw [Int.mul_left_comm v.a 2 v.a, ← Int.mul_assoc]
      have : (2 : Int) * 2 = 4 := rfl
      rw [this]
    have he : 2 * (v.a * v.b) = 2 * (v.a * v.b) := rfl
    omega
  rw [h1, Int.mul_add, Int.mul_add]
  omega

theorem eisenNorm_nonneg (v : Eisenstein) : 0 ≤ eisenNorm v := by
  have h4 := eisenNorm_four_mul v
  have hs1 : 0 ≤ (2 * v.a + v.b) * (2 * v.a + v.b) := int_mul_self_nonneg _
  have hs2 : 0 ≤ v.b * v.b := int_mul_self_nonneg _
  omega

theorem eisenNorm_eq_zero_iff (v : Eisenstein) :
    eisenNorm v = 0 ↔ v = ⟨0, 0⟩ := by
  constructor
  · intro hz
    have h4 := eisenNorm_four_mul v
    rw [hz] at h4
    have hs1 : 0 ≤ (2 * v.a + v.b) * (2 * v.a + v.b) := int_mul_self_nonneg _
    have hs2 : 0 ≤ v.b * v.b := int_mul_self_nonneg _
    have hb2 : v.b * v.b = 0 := by omega
    have hb : v.b = 0 := by
      rcases Int.mul_eq_zero.mp hb2 with h | h <;> exact h
    have ha2 : (2 * v.a + v.b) * (2 * v.a + v.b) = 0 := by omega
    have ha : v.a = 0 := by
      rcases Int.mul_eq_zero.mp ha2 with h | h <;> omega
    cases v; simp at ha hb; subst ha; subst hb; rfl
  · intro heq; subst heq; rfl

/-- **`rot60` Is an Exact Bijection (`rot60Inv_rot60`, `rot60_rot60Inv`)**. -/
theorem rot60Inv_rot60 (v : Eisenstein) : rot60Inv (rot60 v) = v := by
  cases v with
  | mk a b =>
      simp only [rot60, rot60Inv]
      congr 1 <;> omega

theorem rot60_rot60Inv (v : Eisenstein) : rot60 (rot60Inv v) = v := by
  cases v with
  | mk a b =>
      simp only [rot60, rot60Inv]
      congr 1 <;> omega

/-- **`rot60` Preserves Exact Eisenstein Norm (`rot60_norm`)**. -/
theorem rot60_norm (v : Eisenstein) : eisenNorm (rot60 v) = eisenNorm v := by
  cases v with
  | mk a b =>
      unfold rot60 eisenNorm
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_add, Int.add_mul]
      have hcomm : b * a = a * b := Int.mul_comm b a
      omega

/-- **`rot60` Has Exact Period 6 (`rot60_pow3_neg`, `rot60_pow6`)**. -/
theorem rot60_pow3_neg (v : Eisenstein) :
    rot60 (rot60 (rot60 v)) = eisenNeg v := by
  cases v with
  | mk a b =>
      simp only [rot60, eisenNeg]
      congr 1 <;> omega

theorem rot60_pow6 (v : Eisenstein) :
    rot60 (rot60 (rot60 (rot60 (rot60 (rot60 v))))) = v := by
  cases v with
  | mk a b =>
      simp only [rot60]
      congr 1 <;> omega

/-- **Exact Equilateral Triangle Identity (`rot60_sub_eq_rot120`, `rot60_equilateral_norm`)**:
    `rot60 v - v = rot60 (rot60 v)`, so `N(rot60 v - v) = N(v) = N(rot60 v)` — forming an
    exact equilateral triangle `(0, v, rot60 v)`! -/
theorem rot60_sub_eq_rot120 (v : Eisenstein) :
    eisenSub (rot60 v) v = rot60 (rot60 v) := by
  cases v with
  | mk a b =>
      simp only [eisenSub, rot60]
      congr 1 <;> omega

theorem rot60_equilateral_norm (v : Eisenstein) :
    eisenNorm (eisenSub (rot60 v) v) = eisenNorm v ∧
    eisenNorm (rot60 v) = eisenNorm v := by
  rw [rot60_sub_eq_rot120, rot60_norm, rot60_norm]
  exact ⟨rfl, rfl⟩

/-- Exact scaling of Eisenstein norm: `N(k * v) = k² * N(v)`. -/
theorem eisenNorm_scale (k : Int) (v : Eisenstein) :
    eisenNorm (eisenScale k v) = (k * k) * eisenNorm v := by
  cases v with
  | mk a b =>
      unfold eisenScale eisenNorm
      simp only [Int.mul_add]
      have h1 : k * a * (k * a) = k * k * (a * a) := by
        rw [Int.mul_assoc k a (k * a), Int.mul_left_comm a k a, ← Int.mul_assoc]
      have h2 : k * a * (k * b) = k * k * (a * b) := by
        rw [Int.mul_assoc k a (k * b), Int.mul_left_comm a k b, ← Int.mul_assoc]
      have h3 : k * b * (k * b) = k * k * (b * b) := by
        rw [Int.mul_assoc k b (k * b), Int.mul_left_comm b k b, ← Int.mul_assoc]
      rw [h1, h2, h3]

/-- `rot60 v` equals multiplication by the primitive 6th root of unity `ω = ⟨0, 1⟩`. -/
theorem rot60_eq_eisenMul_omega (v : Eisenstein) :
    rot60 v = eisenMul ⟨0, 1⟩ v := by
  cases v with
  | mk a b =>
      simp only [rot60, eisenMul]
      congr 1 <;> omega

/-- **Exact Multiplicativity of Eisenstein Norm (`eisenMul_norm`)**:
    `N(u * v) = N(u) * N(v)` for all `u, v ∈ ℤ[ω]`. -/
theorem eisenMul_norm (u v : Eisenstein) :
    eisenNorm (eisenMul u v) = eisenNorm u * eisenNorm v := by
  cases u with
  | mk a b =>
    cases v with
    | mk c d =>
        unfold eisenMul eisenNorm
        have m1 : (a * c) * (a * c) = a * a * (c * c) := by
          rw [Int.mul_assoc, Int.mul_left_comm c a c, ← Int.mul_assoc]
        have m2 : (a * c) * (a * d) = a * a * (c * d) := by
          rw [Int.mul_assoc, Int.mul_left_comm c a d, ← Int.mul_assoc]
        have m3 : (a * d) * (a * d) = a * a * (d * d) := by
          rw [Int.mul_assoc, Int.mul_left_comm d a d, ← Int.mul_assoc]
        have m4 : (a * c) * (b * c) = a * b * (c * c) := by
          rw [Int.mul_assoc, Int.mul_left_comm c b c, ← Int.mul_assoc]
        have m5 : (a * c) * (b * d) = a * b * (c * d) := by
          rw [Int.mul_assoc, Int.mul_left_comm c b d, ← Int.mul_assoc]
        have m6 : (b * d) * (a * c) = a * b * (c * d) := by
          rw [Int.mul_assoc, Int.mul_left_comm d a c, ← Int.mul_assoc, Int.mul_comm b a, Int.mul_comm d c]
        have m7 : (a * d) * (b * c) = a * b * (c * d) := by
          rw [Int.mul_assoc, Int.mul_left_comm d b c, ← Int.mul_assoc, Int.mul_comm d c]
        have m8 : (b * c) * (a * d) = a * b * (c * d) := by
          rw [Int.mul_assoc, Int.mul_left_comm c a d, ← Int.mul_assoc, Int.mul_comm b a]
        have m9 : (a * d) * (b * d) = a * b * (d * d) := by
          rw [Int.mul_assoc, Int.mul_left_comm d b d, ← Int.mul_assoc]
        have m10 : (b * d) * (a * d) = a * b * (d * d) := by
          rw [Int.mul_assoc, Int.mul_left_comm d a d, ← Int.mul_assoc, Int.mul_comm b a]
        have m11 : (b * c) * (b * c) = b * b * (c * c) := by
          rw [Int.mul_assoc, Int.mul_left_comm c b c, ← Int.mul_assoc]
        have m12 : (b * c) * (b * d) = b * b * (c * d) := by
          rw [Int.mul_assoc, Int.mul_left_comm c b d, ← Int.mul_assoc]
        have m13 : (b * d) * (b * c) = b * b * (c * d) := by
          rw [Int.mul_assoc, Int.mul_left_comm d b c, ← Int.mul_assoc, Int.mul_comm d c]
        have m14 : (b * d) * (b * d) = b * b * (d * d) := by
          rw [Int.mul_assoc, Int.mul_left_comm d b d, ← Int.mul_assoc]
        simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
          m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14]
        omega

/-- **Exact Two-Step 60°-Lattice Displacement Norms (`eisenstein_two_step_norms`)**:
    Moving by `δ * v` and `±δ * rot60 v` yields exact squared norms `3 * δ² * N(v)` (for `+`)
    and `δ² * N(v)` (for `-`), capturing the exact `1 : √3` Moser-spindle chord ratio in `ℤ`! -/
theorem eisenstein_two_step_norms (δ : Int) (v : Eisenstein) :
    eisenNorm (eisenAdd (eisenScale δ v) (eisenScale δ (rot60 v))) = 3 * (δ * δ) * eisenNorm v ∧
    eisenNorm (eisenSub (eisenScale δ v) (eisenScale δ (rot60 v))) = (δ * δ) * eisenNorm v := by
  have hadd : eisenAdd (eisenScale δ v) (eisenScale δ (rot60 v)) =
      eisenScale δ (eisenAdd v (rot60 v)) := by
    cases v with
    | mk a b =>
        simp only [eisenAdd, eisenScale, rot60]
        congr 1
        · simp only [Int.mul_add, Int.mul_neg]
        · simp only [Int.mul_add]
  have hsub : eisenSub (eisenScale δ v) (eisenScale δ (rot60 v)) =
      eisenScale δ (eisenSub v (rot60 v)) := by
    cases v with
    | mk a b =>
        simp only [eisenSub, eisenScale, rot60]
        congr 1
        · simp only [Int.mul_sub, Int.mul_neg]
        · simp only [Int.mul_add, Int.mul_sub]
  have hNadd : eisenNorm (eisenAdd v (rot60 v)) = 3 * eisenNorm v := by
    cases v with
    | mk a b =>
        unfold eisenAdd rot60 eisenNorm
        simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
        have hba : b * a = a * b := Int.mul_comm b a
        omega
  have hNsub : eisenNorm (eisenSub v (rot60 v)) = eisenNorm v := by
    cases v with
    | mk a b =>
        unfold eisenSub rot60 eisenNorm
        simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg]
        have hba : b * a = a * b := Int.mul_comm b a
        omega
  rw [hadd, hsub, eisenNorm_scale, eisenNorm_scale, hNadd, hNsub]
  constructor
  · rw [Int.mul_left_comm (δ * δ) 3 (eisenNorm v), ← Int.mul_assoc]
  · rfl

/-- Exact Eisenstein inner product `2 * ⟨u, v⟩_E = 2a₁a₂ + a₁b₂ + b₁a₂ + 2b₁b₂`. -/
def eisenDot2 (u v : Eisenstein) : Int :=
  2 * (u.a * v.a) + u.a * v.b + u.b * v.a + 2 * (u.b * v.b)

/-- **Exact Eisenstein Cauchy-Schwarz Identity**:
    `4 * N(u) * N(v) = (eisenDot2 u v)² + 3 * (u.a * v.b - u.b * v.a)²`. -/
theorem eisenNorm_cauchy_identity (u v : Eisenstein) :
    4 * eisenNorm u * eisenNorm v =
    eisenDot2 u v * eisenDot2 u v +
    3 * ((u.a * v.b - u.b * v.a) * (u.a * v.b - u.b * v.a)) := by
  cases u with
  | mk a b =>
    cases v with
    | mk c d =>
        unfold eisenNorm eisenDot2
        -- Expand both sides into monomials of degree 2 in (a,b) and (c,d)
        have h1 : (2 * (a * c) + a * d + b * c + 2 * (b * d)) *
                  (2 * (a * c) + a * d + b * c + 2 * (b * d)) =
            4 * (a * a * (c * c)) + 4 * (a * a * (c * d)) + a * a * (d * d) +
            4 * (a * b * (c * c)) + 10 * (a * b * (c * d)) + 4 * (a * b * (d * d)) +
            b * b * (c * c) + 4 * (b * b * (c * d)) + 4 * (b * b * (d * d)) := by
          have m1 : (a * c) * (a * c) = a * a * (c * c) := by
            rw [Int.mul_assoc, Int.mul_left_comm c a c, ← Int.mul_assoc]
          have m2 : (a * c) * (a * d) = a * a * (c * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm c a d, ← Int.mul_assoc]
          have m3 : (a * d) * (a * c) = a * a * (c * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm d a c, ← Int.mul_assoc, Int.mul_comm d c]
          have m4 : (a * d) * (a * d) = a * a * (d * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm d a d, ← Int.mul_assoc]
          have m5 : (a * c) * (b * c) = a * b * (c * c) := by
            rw [Int.mul_assoc, Int.mul_left_comm c b c, ← Int.mul_assoc]
          have m6 : (b * c) * (a * c) = a * b * (c * c) := by
            rw [Int.mul_assoc, Int.mul_left_comm c a c, ← Int.mul_assoc, Int.mul_comm b a]
          have m7 : (a * c) * (b * d) = a * b * (c * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm c b d, ← Int.mul_assoc]
          have m8 : (b * d) * (a * c) = a * b * (c * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm d a c, ← Int.mul_assoc, Int.mul_comm b a, Int.mul_comm d c]
          have m9 : (a * d) * (b * c) = a * b * (c * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm d b c, ← Int.mul_assoc, Int.mul_comm d c]
          have m10 : (b * c) * (a * d) = a * b * (c * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm c a d, ← Int.mul_assoc, Int.mul_comm b a]
          have m11 : (a * d) * (b * d) = a * b * (d * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm d b d, ← Int.mul_assoc]
          have m12 : (b * d) * (a * d) = a * b * (d * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm d a d, ← Int.mul_assoc, Int.mul_comm b a]
          have m13 : (b * c) * (b * c) = b * b * (c * c) := by
            rw [Int.mul_assoc, Int.mul_left_comm c b c, ← Int.mul_assoc]
          have m14 : (b * c) * (b * d) = b * b * (c * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm c b d, ← Int.mul_assoc]
          have m15 : (b * d) * (b * c) = b * b * (c * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm d b c, ← Int.mul_assoc, Int.mul_comm d c]
          have m16 : (b * d) * (b * d) = b * b * (d * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm d b d, ← Int.mul_assoc]
          simp only [Int.add_mul, Int.mul_add]
          have t2 : ∀ x y : Int, (2 * x) * y = 2 * (x * y) := fun x y => Int.mul_assoc 2 x y
          have t2r : ∀ x y : Int, x * (2 * y) = 2 * (x * y) := fun x y => Int.mul_left_comm x 2 y
          simp only [t2, t2r, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16]
          omega
        have h2 : (a * d - b * c) * (a * d - b * c) =
            a * a * (d * d) - 2 * (a * b * (c * d)) + b * b * (c * c) := by
          have m4 : (a * d) * (a * d) = a * a * (d * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm d a d, ← Int.mul_assoc]
          have m9 : (a * d) * (b * c) = a * b * (c * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm d b c, ← Int.mul_assoc, Int.mul_comm d c]
          have m10 : (b * c) * (a * d) = a * b * (c * d) := by
            rw [Int.mul_assoc, Int.mul_left_comm c a d, ← Int.mul_assoc, Int.mul_comm b a]
          have m13 : (b * c) * (b * c) = b * b * (c * c) := by
            rw [Int.mul_assoc, Int.mul_left_comm c b c, ← Int.mul_assoc]
          simp only [Int.sub_mul, Int.mul_sub, m4, m9, m10, m13]
          omega
        have h3 : 4 * (a * a + a * b + b * b) * (c * c + c * d + d * d) =
            4 * (a * a * (c * c)) + 4 * (a * a * (c * d)) + 4 * (a * a * (d * d)) +
            4 * (a * b * (c * c)) + 4 * (a * b * (c * d)) + 4 * (a * b * (d * d)) +
            4 * (b * b * (c * c)) + 4 * (b * b * (c * d)) + 4 * (b * b * (d * d)) := by
          simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
          omega
        rw [h1, h2, h3]
        omega

/-- **Exact Eisenstein Squared Triangle Inequality (`eisenNorm_triangle_sq`)**:
    If `N(u) ≤ d1²` and `N(v) ≤ d2²` (`0 ≤ d1, d2`), then `N(u + v) ≤ (d1 + d2)²`. -/
theorem eisenNorm_triangle_sq {u v : Eisenstein} {d1 d2 : Int}
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hu : eisenNorm u ≤ d1 * d1) (hv : eisenNorm v ≤ d2 * d2) :
    eisenNorm (eisenAdd u v) ≤ (d1 + d2) * (d1 + d2) := by
  have hexpand : eisenNorm (eisenAdd u v) = eisenNorm u + eisenDot2 u v + eisenNorm v := by
    cases u with
    | mk u_a u_b =>
      cases v with
      | mk v_a v_b =>
          unfold eisenAdd eisenNorm eisenDot2
          simp only [Int.add_mul, Int.mul_add]
          rw [Int.mul_comm v_a u_a, Int.mul_comm v_b u_b, Int.mul_comm v_a u_b]
          omega
  have hcauchy : eisenDot2 u v * eisenDot2 u v ≤ 4 * (d1 * d1) * (d2 * d2) := by
    have hid := eisenNorm_cauchy_identity u v
    have hsq : 0 ≤ (u.a * v.b - u.b * v.a) * (u.a * v.b - u.b * v.a) := int_mul_self_nonneg _
    have hnu : 0 ≤ eisenNorm u := eisenNorm_nonneg u
    have hnv : 0 ≤ eisenNorm v := eisenNorm_nonneg v
    have h4u : 4 * eisenNorm u ≤ 4 * (d1 * d1) := Int.mul_le_mul_of_nonneg_left hu (by decide)
    have h4uv : 4 * eisenNorm u * eisenNorm v ≤ 4 * (d1 * d1) * (d2 * d2) :=
      Int.le_trans
        (Int.mul_le_mul_of_nonneg_right h4u hnv)
        (Int.mul_le_mul_of_nonneg_left hv (by have := int_mul_self_nonneg d1; omega))
    omega
  have hdot : eisenDot2 u v ≤ 2 * (d1 * d2) := by
    by_cases hle : eisenDot2 u v ≤ 2 * (d1 * d2)
    · exact hle
    · exfalso
      have hgt : 2 * (d1 * d2) < eisenDot2 u v := by omega
      have hnonneg : 0 ≤ 2 * (d1 * d2) := by
        have := Int.mul_nonneg hd1 hd2; omega
      have hsq_lt : (2 * (d1 * d2)) * (2 * (d1 * d2)) < eisenDot2 u v * eisenDot2 u v := by
        have h1 : (2 * (d1 * d2)) * (2 * (d1 * d2)) ≤ (2 * (d1 * d2)) * eisenDot2 u v :=
          Int.mul_le_mul_of_nonneg_left (by omega) hnonneg
        have h2 : (2 * (d1 * d2)) * eisenDot2 u v < eisenDot2 u v * eisenDot2 u v :=
          Int.mul_lt_mul_of_pos_right hgt (by omega)
        omega
      have hsq_eq : (2 * (d1 * d2)) * (2 * (d1 * d2)) = 4 * (d1 * d1) * (d2 * d2) := by
        have m1 : (d1 * d2) * (d1 * d2) = (d1 * d1) * (d2 * d2) := by
          rw [Int.mul_assoc, Int.mul_left_comm d2 d1 d2, ← Int.mul_assoc]
        calc (2 * (d1 * d2)) * (2 * (d1 * d2))
            = 2 * (2 * ((d1 * d2) * (d1 * d2))) := by
                rw [Int.mul_assoc, Int.mul_left_comm (d1 * d2) 2 (d1 * d2)]
          _ = 4 * ((d1 * d1) * (d2 * d2)) := by rw [m1, ← Int.mul_assoc]; rfl
          _ = 4 * (d1 * d1) * (d2 * d2) := (Int.mul_assoc 4 _ _).symm
      omega
  have hrhs : (d1 + d2) * (d1 + d2) = d1 * d1 + 2 * (d1 * d2) + d2 * d2 := by
    simp only [Int.add_mul, Int.mul_add]
    rw [Int.mul_comm d2 d1]
    omega
  rw [hexpand, hrhs]
  omega

/-! ### Exact 2D Integer Squared-Distance & Triangle Inequalities -/

/-- Exact 2D integer point. -/
abbrev Pt2 := Int × Int

/-- Exact 2D squared Euclidean distance `(x1 - x2)² + (y1 - y2)²`. -/
def sqDist (p q : Pt2) : Int :=
  (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)

theorem sqDist_nonneg (p q : Pt2) : 0 ≤ sqDist p q := by
  unfold sqDist
  have h1 := int_mul_self_nonneg (p.1 - q.1)
  have h2 := int_mul_self_nonneg (p.2 - q.2)
  omega

theorem sqDist_symm (p q : Pt2) : sqDist p q = sqDist q p := by
  unfold sqDist
  have hx : (p.1 - q.1) * (p.1 - q.1) = (q.1 - p.1) * (q.1 - p.1) := by
    have : p.1 - q.1 = -(q.1 - p.1) := by omega
    rw [this, Int.neg_mul_neg]
  have hy : (p.2 - q.2) * (p.2 - q.2) = (q.2 - p.2) * (q.2 - p.2) := by
    have : p.2 - q.2 = -(q.2 - p.2) := by omega
    rw [this, Int.neg_mul_neg]
  rw [hx, hy]

/-- Exact elementary factor-2 squared triangle inequality `sqDist p r ≤ 2 * (sqDist p q + sqDist q r)`. -/
theorem sqDist_two_mul_triangle (p q r : Pt2) :
    sqDist p r ≤ 2 * (sqDist p q + sqDist q r) := by
  unfold sqDist
  let a1 := p.1 - q.1; let b1 := q.1 - r.1
  let a2 := p.2 - q.2; let b2 := q.2 - r.2
  have hpr1 : p.1 - r.1 = a1 + b1 := by omega
  have hpr2 : p.2 - r.2 = a2 + b2 := by omega
  have hs1 : 0 ≤ (a1 - b1) * (a1 - b1) := int_mul_self_nonneg _
  have hs2 : 0 ≤ (a2 - b2) * (a2 - b2) := int_mul_self_nonneg _
  have he1 : (a1 + b1) * (a1 + b1) + (a1 - b1) * (a1 - b1) = 2 * (a1 * a1 + b1 * b1) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm b1 a1]; omega
  have he2 : (a2 + b2) * (a2 + b2) + (a2 - b2) * (a2 - b2) = 2 * (a2 * a2 + b2 * b2) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm b2 a2]; omega
  rw [hpr1, hpr2]
  change (a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2) ≤
    2 * ((a1 * a1 + a2 * a2) + (b1 * b1 + b2 * b2))
  omega

/-- **Exact Integer Squared Triangle Inequality (`sqDist_triangle_sq`)**:
    If `sqDist p q ≤ d1²` and `sqDist q r ≤ d2²` (`0 ≤ d1, d2`), then `sqDist p r ≤ (d1 + d2)²`. -/
theorem sqDist_triangle_sq {p q r : Pt2} {d1 d2 : Int}
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hpq : sqDist p q ≤ d1 * d1) (hqr : sqDist q r ≤ d2 * d2) :
    sqDist p r ≤ (d1 + d2) * (d1 + d2) := by
  let a1 := p.1 - q.1; let a2 := p.2 - q.2
  let b1 := q.1 - r.1; let b2 := q.2 - r.2
  have hpr1 : p.1 - r.1 = a1 + b1 := by omega
  have hpr2 : p.2 - r.2 = a2 + b2 := by omega
  have hdot_id :
      (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) =
      (a1 * b1 + a2 * b2) * (a1 * b1 + a2 * b2) +
      (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) := by
    have m1 : (a1 * b1) * (a1 * b1) = a1 * a1 * (b1 * b1) := by
      rw [Int.mul_assoc, Int.mul_left_comm b1 a1 b1, ← Int.mul_assoc]
    have m2 : (a2 * b2) * (a2 * b2) = a2 * a2 * (b2 * b2) := by
      rw [Int.mul_assoc, Int.mul_left_comm b2 a2 b2, ← Int.mul_assoc]
    have m3 : (a1 * b2) * (a1 * b2) = a1 * a1 * (b2 * b2) := by
      rw [Int.mul_assoc, Int.mul_left_comm b2 a1 b2, ← Int.mul_assoc]
    have m4 : (a2 * b1) * (a2 * b1) = a2 * a2 * (b1 * b1) := by
      rw [Int.mul_assoc, Int.mul_left_comm b1 a2 b1, ← Int.mul_assoc]
    have m5 : (a1 * b1) * (a2 * b2) = a1 * a2 * (b1 * b2) := by
      rw [Int.mul_assoc, Int.mul_left_comm b1 a2 b2, ← Int.mul_assoc]
    have m6 : (a2 * b2) * (a1 * b1) = a1 * a2 * (b1 * b2) := by
      rw [Int.mul_assoc, Int.mul_left_comm b2 a1 b1, ← Int.mul_assoc, Int.mul_comm a2 a1, Int.mul_comm b2 b1]
    have m7 : (a1 * b2) * (a2 * b1) = a1 * a2 * (b1 * b2) := by
      rw [Int.mul_assoc, Int.mul_left_comm b2 a2 b1, ← Int.mul_assoc, Int.mul_comm b2 b1]
    have m8 : (a2 * b1) * (a1 * b2) = a1 * a2 * (b1 * b2) := by
      rw [Int.mul_assoc, Int.mul_left_comm b1 a1 b2, ← Int.mul_assoc, Int.mul_comm a2 a1]
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, m1, m2, m3, m4, m5, m6, m7, m8]
    omega
  have hcs : (a1 * b1 + a2 * b2) * (a1 * b1 + a2 * b2) ≤ (d1 * d2) * (d1 * d2) := by
    have hdet : 0 ≤ (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) := int_mul_self_nonneg _
    have hna : 0 ≤ a1 * a1 + a2 * a2 := sqDist_nonneg p q
    have hnb : 0 ≤ b1 * b1 + b2 * b2 := sqDist_nonneg q r
    have hprod : (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) ≤ (d1 * d1) * (d2 * d2) :=
      Int.le_trans
        (Int.mul_le_mul_of_nonneg_right hpq hnb)
        (Int.mul_le_mul_of_nonneg_left hqr (int_mul_self_nonneg d1))
    have hdd : (d1 * d2) * (d1 * d2) = (d1 * d1) * (d2 * d2) := by
      rw [Int.mul_assoc, Int.mul_left_comm d2 d1 d2, ← Int.mul_assoc]
    omega
  have hdot : a1 * b1 + a2 * b2 ≤ d1 * d2 := by
    by_cases hle : a1 * b1 + a2 * b2 ≤ d1 * d2
    · exact hle
    · exfalso
      have hgt : d1 * d2 < a1 * b1 + a2 * b2 := by omega
      have hnn : 0 ≤ d1 * d2 := Int.mul_nonneg hd1 hd2
      have h1 : (d1 * d2) * (d1 * d2) ≤ (d1 * d2) * (a1 * b1 + a2 * b2) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hnn
      have h2 : (d1 * d2) * (a1 * b1 + a2 * b2) < (a1 * b1 + a2 * b2) * (a1 * b1 + a2 * b2) :=
        Int.mul_lt_mul_of_pos_right hgt (by omega)
      omega
  have hexp : sqDist p r = sqDist p q + 2 * (a1 * b1 + a2 * b2) + sqDist q r := by
    unfold sqDist
    rw [hpr1, hpr2]
    change (a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2) =
      (a1 * a1 + a2 * a2) + 2 * (a1 * b1 + a2 * b2) + (b1 * b1 + b2 * b2)
    simp only [Int.add_mul, Int.mul_add]
    rw [Int.mul_comm b1 a1, Int.mul_comm b2 a2]
    omega
  have hrhs : (d1 + d2) * (d1 + d2) = d1 * d1 + 2 * (d1 * d2) + d2 * d2 := by
    simp only [Int.add_mul, Int.mul_add]
    rw [Int.mul_comm d2 d1]
    omega
  rw [hexp, hrhs]
  omega

/-! ### Bare-Square Signed-Gap Contraction & Finite-Step Crossing Bound -/

/-- **Linear Contraction Invariant (`gap_contraction_linear`)**:
    If `gap 0 ≤ G` and every positive step contracts by at least `margin > 0`, then while
    `gap` stays positive for `0 ≤ t < k`, `gap k ≤ G - k * margin`. -/
theorem gap_contraction_linear {gap : Nat → Int} {G margin : Int}
    (h0 : gap 0 ≤ G)
    (hstep : ∀ t : Nat, 0 < gap t → gap (t + 1) ≤ gap t - margin) :
    ∀ k : Nat, (∀ t < k, 0 < gap t) → gap k ≤ G - (k : Int) * margin := by
  intro k
  induction k with
  | zero =>
      intro _; simpa using h0
  | succ m ih =>
      intro hpos
      have hm_pos : 0 < gap m := hpos m (Nat.lt_succ_self m)
      have hprev := ih (fun t ht => hpos t (Nat.lt_succ_of_lt ht))
      have hnext := hstep m hm_pos
      have hmul : ((m + 1 : Nat) : Int) * margin = (m : Int) * margin + margin := by
        have : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        rw [this, Int.add_mul, Int.one_mul]
      rw [hmul]
      omega

/-- **Finite-Step Crossing Theorem (`finite_step_crossing_bound`)**:
    Any integer-scaled gap starting at `gap 0 ≤ G` (`0 ≤ G`) that contracts by at least
    `margin > 0` at every positive step MUST cross `gap t ≤ 0` within at most
    `K = G.toNat / margin.toNat + 1` steps (`∃ t ≤ K, gap t ≤ 0`)! -/
theorem finite_step_crossing_bound {gap : Nat → Int} {G margin : Int}
    (hG : 0 ≤ G) (hM : 0 < margin)
    (h0 : gap 0 ≤ G)
    (hstep : ∀ t : Nat, 0 < gap t → gap (t + 1) ≤ gap t - margin) :
    ∃ t : Nat, t ≤ G.toNat / margin.toNat + 1 ∧ gap t ≤ 0 := by
  let K : Nat := G.toNat / margin.toNat + 1
  -- Constructive finite search over `0, 1, ..., K` (ZERO `Classical.choice`!)
  suffices ∀ m : Nat, (∃ t ≤ m, gap t ≤ 0) ∨ (∀ t ≤ m, 0 < gap t) by
    rcases this K with hex | hall
    · exact hex
    · exfalso
      have hlin := gap_contraction_linear h0 hstep K (fun t ht => hall t (Nat.le_of_lt ht))
      have hK_pos : 0 < gap K := hall K (Nat.le_refl K)
      have hGn : (G.toNat : Int) = G := Int.toNat_of_nonneg hG
      have hMn : (margin.toNat : Int) = margin := Int.toNat_of_nonneg (by omega)
      have hMnat : 0 < margin.toNat := by omega
      have hdiv_gt : G.toNat < K * margin.toNat := by
        have hdm := Nat.div_add_mod G.toNat margin.toNat
        have hlt := Nat.mod_lt G.toNat hMnat
        simp only [K, Nat.add_mul, Nat.one_mul]
        rw [Nat.mul_comm (G.toNat / margin.toNat) margin.toNat]
        omega
      have hdiv_int : G < (K : Int) * margin := by
        rw [← hGn, ← hMn, ← Int.natCast_mul]
        exact Int.ofNat_lt.mpr hdiv_gt
      omega
  intro m
  induction m with
  | zero =>
      by_cases h : gap 0 ≤ 0
      · exact Or.inl ⟨0, Nat.le_refl 0, h⟩
      · refine Or.inr (fun t ht => ?_)
        have ht0 : t = 0 := by omega
        rw [ht0]
        omega
  | succ k ih =>
      rcases ih with ⟨t, htk, ht⟩ | hall
      · exact Or.inl ⟨t, Nat.le_succ_of_le htk, ht⟩
      · by_cases h : gap (k + 1) ≤ 0
        · exact Or.inl ⟨k + 1, Nat.le_refl _, h⟩
        · refine Or.inr (fun t ht => ?_)
          by_cases heq : t = k + 1
          · subst heq; omega
          · exact hall t (by omega)

/-- **Bare-Square Signed 2-Step Displacement Crossing Theorem (`bare_square_two_step_crossing`)**:
    If a discrete endpoint-motion sequence `proj : Nat → Int` starts at `proj 0 ≤ initGap`
    (`0 ≤ initGap`) and every 2-step signed orthogonal / 60°-lattice displacement contracts
    positive gaps by at least `margin > 0` (`proj (2 * k + 2) ≤ proj (2 * k) - margin`),
    then a crossing `proj t ≤ 0` occurs at an even step `t = 2 * k ≤ 2 * (initGap / margin + 1)`! -/
theorem bare_square_two_step_crossing {proj : Nat → Int} {initGap margin : Int}
    (hG : 0 ≤ initGap) (hM : 0 < margin)
    (h0 : proj 0 ≤ initGap)
    (h2step : ∀ k : Nat, 0 < proj (2 * k) → proj (2 * k + 2) ≤ proj (2 * k) - margin) :
    ∃ k : Nat, k ≤ initGap.toNat / margin.toNat + 1 ∧
      2 * k ≤ 2 * (initGap.toNat / margin.toNat + 1) ∧ proj (2 * k) ≤ 0 := by
  have h := finite_step_crossing_bound (gap := fun k => proj (2 * k)) hG hM h0 (by
    intro k hk
    dsimp only at hk ⊢
    have heq : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [heq]
    exact h2step k hk)
  rcases h with ⟨k, hk, hle⟩
  exact ⟨k, hk, by omega, hle⟩

end ProtocolC.E11DiscreteGridArithmetic
