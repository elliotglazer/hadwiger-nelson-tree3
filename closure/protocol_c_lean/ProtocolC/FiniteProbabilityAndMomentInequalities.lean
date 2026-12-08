/-
  Protocol C — Exact Integer-Cleared Finite Probability, Moment Inequalities,
  Affine Portfolio Positivity, & Dyadic 4-Tick Oscillation Transfer
  ===========================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — ZERO Mathlib, ZERO external imports,
  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms).

  Formally establishes the finite probability & discrete transfer core for `B4/B6/C1–C9/D4`:
    1. **Exact Integer-Cleared Weighted Sums, Expectation, Variance & Covariance (`B4`/`B6`)**:
       - `wTotal`, `wSum`, `wSqSum`, `wProdSum`, `wVarNum` (`wMeanSqNum`), `wCovNum`.
       - `wSum_linear`, `wVar_eq_centered_sum`, `wCov_eq_centered_sum`,
         `weighted_lagrange_identity`, `weighted_cauchy_schwarz`, `wVar_lagrange`,
         `wVar_nonneg`, `wCov_symm`, `wCov_cauchy_schwarz`, `weighted_max_witness`,
         `weighted_min_witness`.
    2. **Exact Finite Markov, Chebyshev, Paley–Zygmund & `k`-Color Density (`STD-17` / `B5–B6`)**:
       - `finite_markov_int`, `finite_chebyshev_sharp_int`, `finite_chebyshev_int`,
         `finite_paley_zygmund_int`, `finite_paley_zygmund_pos_witness`,
         `k_color_density_sum_sq_int`, `five_color_density_sum_sq_int`.
    3. **Finite Affine-Portfolio Positivity & Dual Witnesses (`R2` / `B6`)**:
       - `portfolio_weighted_pos_implies_exists`, `portfolio_all_pos_implies_weighted_pos`,
         `portfolio_all_ge_margin_implies_weighted_ge`, `portfolio_weighted_ge_implies_exists_ge`.
    4. **Exact Dyadic Rounding & 4-Tick → `≥ 3/2^T` Oscillation Transfer (`D4` `2809f578`)**:
       - `floorTick`, `floorTick_bounds`, `k_tick_sep_implies_strict_dyadic_diff`,
         `four_tick_sep_implies_three_dyadic_diff`, `nearest_tick_sep_implies_dyadic_diff`,
         `oscillation_minus_continuous_forces_wild_tail`,
         `oscillation_minus_strict_continuous_forces_strict_wild_tail`,
         `four_tick_and_continuous_forces_strict_wild_tail`.
-/

namespace ProtocolC.FiniteProbabilityAndMomentInequalities

/-! ## Helpers: Integer Sums over `Fin n`, Squares, & Absolute Value (100% Constructive) -/

/-- Exact integer finite sum `∑_{i : Fin n} f i`. -/
def sumFinI : (n : Nat) → (Fin n → Int) → Int
  | 0,     _ => 0
  | n + 1, f => sumFinI n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFinI_zero (f : Fin 0 → Int) : sumFinI 0 f = 0 := rfl

theorem sumFinI_succ (n : Nat) (f : Fin (n + 1) → Int) :
    sumFinI (n + 1) f = sumFinI n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem sumFinI_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i : Fin n, f i = g i) :
    sumFinI n f = sumFinI n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumFinI_succ]
      rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFinI_add (n : Nat) (f g : Fin n → Int) :
    sumFinI n (fun i => f i + g i) = sumFinI n f + sumFinI n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumFinI_succ]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem sumFinI_sub (n : Nat) (f g : Fin n → Int) :
    sumFinI n (fun i => f i - g i) = sumFinI n f - sumFinI n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumFinI_succ]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem sumFinI_const (n : Nat) (c : Int) :
    sumFinI n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFinI]
  | succ k ih =>
      simp only [sumFinI_succ, ih]
      have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_add k 1
      rw [hk, Int.add_mul, Int.one_mul]

theorem sumFinI_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFinI n (fun i => c * f i) = c * sumFinI n f := by
  induction n with
  | zero => simp [sumFinI]
  | succ k ih =>
      simp only [sumFinI_succ, ih (fun i => f i.castSucc), Int.mul_add]

theorem sumFinI_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    sumFinI n (fun i => f i * c) = sumFinI n f * c := by
  induction n with
  | zero => simp [sumFinI]
  | succ k ih =>
      simp only [sumFinI_succ, ih (fun i => f i.castSucc), Int.add_mul]

theorem sumFinI_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i : Fin n, 0 ≤ f i) :
    0 ≤ sumFinI n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
      simp only [sumFinI_succ]
      have h1 := ih (fun i => h i.castSucc)
      have h2 := h (Fin.last k)
      omega

theorem sumFinI_le_sumFinI {n : Nat} {f g : Fin n → Int} (h : ∀ i : Fin n, f i ≤ g i) :
    sumFinI n f ≤ sumFinI n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
      simp only [sumFinI_succ]
      have h1 := ih (fun i => h i.castSucc)
      have h2 := h (Fin.last k)
      omega

theorem sumFinI_comm (n m : Nat) (F : Fin n → Fin m → Int) :
    sumFinI n (fun i => sumFinI m (fun j => F i j)) =
    sumFinI m (fun j => sumFinI n (fun i => F i j)) := by
  induction n with
  | zero =>
      simp only [sumFinI_zero]
      rw [sumFinI_const, Int.mul_zero]
  | succ k ih =>
      simp only [sumFinI_succ]
      rw [ih (fun i j => F i.castSucc j)]
      rw [← sumFinI_add]

/-- Constructive positive-term extraction from a strictly positive finite integer sum. -/
theorem exists_pos_of_sumFinI_pos {n : Nat} {f : Fin n → Int} (h : 0 < sumFinI n f) :
    ∃ i : Fin n, 0 < f i := by
  induction n with
  | zero =>
      simp only [sumFinI_zero] at h
      omega
  | succ k ih =>
      simp only [sumFinI_succ] at h
      cases hlast : f (Fin.last k) with
      | ofNat m =>
          cases m with
          | zero =>
              have hprev : 0 < sumFinI k (fun i => f i.castSucc) := by
                have hz : f (Fin.last k) = 0 := hlast
                omega
              rcases ih hprev with ⟨i, hi⟩
              exact ⟨i.castSucc, hi⟩
          | succ j =>
              refine ⟨Fin.last k, ?_⟩
              rw [hlast]
              exact Int.ofNat_lt.mpr (Nat.succ_pos j)
      | negSucc m =>
          have hneg : f (Fin.last k) ≤ 0 := by
            rw [hlast]
            have : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
            omega
          have hprev : 0 < sumFinI k (fun i => f i.castSucc) := by omega
          rcases ih hprev with ⟨i, hi⟩
          exact ⟨i.castSucc, hi⟩

theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
      have h1 : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [h1, Int.neg_mul_neg]
      exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

private theorem int_mul_pos_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | negSucc _ => omega
  | ofNat m =>
      cases b with
      | negSucc _ => omega
      | ofNat n =>
          exact Int.ofNat_lt.mpr (Nat.mul_pos (Int.ofNat_lt.mp ha) (Int.ofNat_lt.mp hb))

private theorem int_le_of_mul_le_mul_left {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  cases hdiff : b - a with
  | ofNat k =>
      have hk : (0 : Int) ≤ Int.ofNat k := Int.natCast_nonneg k
      rw [← hdiff] at hk
      omega
  | negSucc k =>
      exfalso
      have hba : c * (b - a) = c * b - c * a := Int.mul_sub c b a
      have hpos : 0 < c * ((k + 1 : Nat) : Int) := int_mul_pos_of_pos hc (by omega)
      have hneg : c * Int.negSucc k = -(c * ((k + 1 : Nat) : Int)) := by
        have h1 : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [h1, Int.mul_neg]
      rw [hdiff, hneg] at hba
      omega

/-- Exact constructive integer absolute value. -/
def intAbs (x : Int) : Int :=
  if 0 ≤ x then x else -x

theorem intAbs_nonneg (x : Int) : 0 ≤ intAbs x := by
  unfold intAbs; split <;> omega

theorem intAbs_neg (x : Int) : intAbs (-x) = intAbs x := by
  unfold intAbs
  split <;> split <;> omega

theorem intAbs_sub_comm (a b : Int) : intAbs (a - b) = intAbs (b - a) := by
  have : a - b = -(b - a) := by omega
  rw [this, intAbs_neg]

theorem intAbs_sq (x : Int) : intAbs x * intAbs x = x * x := by
  unfold intAbs
  split
  · rfl
  · exact Int.neg_mul_neg x x

theorem intAbs_triangle (a b : Int) : intAbs (a + b) ≤ intAbs a + intAbs b := by
  unfold intAbs
  split <;> split <;> split <;> omega

theorem intAbs_ge_of_le_sub (a b c : Int) (h : c ≤ a - b) : c ≤ intAbs (a - b) := by
  unfold intAbs; split <;> omega

theorem intAbs_ge_of_sub_le (a b c : Int) (h : c ≤ b - a) : c ≤ intAbs (a - b) := by
  unfold intAbs; split <;> omega

/-! ## Section 1: Weighted Sums, Lagrange / Cauchy–Schwarz, Variance & Covariance (`B4`/`B6`) -/

/-- **Exact Weighted Lagrange Identity (`weighted_lagrange_identity`)**:
    `2 * ((∑ w_i f_i²) * (∑ w_i g_i²) - (∑ w_i f_i g_i)²) = ∑_i ∑_j w_i w_j (f_i g_j - f_j g_i)²`. -/
theorem weighted_lagrange_identity (N : Nat) (w f g : Fin N → Int) :
    2 * (sumFinI N (fun i => w i * (f i * f i)) * sumFinI N (fun i => w i * (g i * g i)) -
         sumFinI N (fun i => w i * (f i * g i)) * sumFinI N (fun i => w i * (f i * g i))) =
    sumFinI N (fun i => sumFinI N (fun j =>
      w i * w j * ((f i * g j - f j * g i) * (f i * g j - f j * g i)))) := by
  have hexpand : ∀ i j : Fin N,
      w i * w j * ((f i * g j - f j * g i) * (f i * g j - f j * g i)) =
      (w i * (f i * f i)) * (w j * (g j * g j)) +
      (w i * (g i * g i)) * (w j * (f j * f j)) -
      2 * ((w i * (f i * g i)) * (w j * (f j * g j))) := by
    intro i j
    have sq1 : (f i * g j - f j * g i) * (f i * g j - f j * g i) =
        (f i * f i) * (g j * g j) + (g i * g i) * (f j * f j) -
        2 * ((f i * g i) * (f j * g j)) := by
      have m1 : (f i * g j) * (f i * g j) = (f i * f i) * (g j * g j) := by
        rw [Int.mul_assoc, Int.mul_left_comm (g j) (f i) (g j), ← Int.mul_assoc]
      have m2 : (f j * g i) * (f j * g i) = (g i * g i) * (f j * f j) := by
        rw [Int.mul_comm (f j) (g i), Int.mul_assoc, Int.mul_left_comm (f j) (g i) (f j), ← Int.mul_assoc]
      have m3 : (f i * g j) * (f j * g i) = (f i * g i) * (f j * g j) := by
        rw [Int.mul_assoc (f i), Int.mul_comm (f j) (g i),
          Int.mul_left_comm (g j) (g i) (f j), Int.mul_comm (g j) (f j), ← Int.mul_assoc (f i)]
      have m4 : (f j * g i) * (f i * g j) = (f i * g i) * (f j * g j) := by
        rw [Int.mul_comm, m3]
      simp only [Int.sub_mul, Int.mul_sub, m1, m2, m3, m4]
      omega
    rw [sq1, Int.mul_sub, Int.mul_add]
    have t1 : w i * w j * ((f i * f i) * (g j * g j)) =
        (w i * (f i * f i)) * (w j * (g j * g j)) := by
      rw [Int.mul_assoc (w i), Int.mul_left_comm (w j) (f i * f i), ← Int.mul_assoc (w i)]
    have t2 : w i * w j * ((g i * g i) * (f j * f j)) =
        (w i * (g i * g i)) * (w j * (f j * f j)) := by
      rw [Int.mul_assoc (w i), Int.mul_left_comm (w j) (g i * g i), ← Int.mul_assoc (w i)]
    have t3 : w i * w j * (2 * ((f i * g i) * (f j * g j))) =
        2 * ((w i * (f i * g i)) * (w j * (f j * g j))) := by
      rw [Int.mul_left_comm (w i * w j) 2]
      congr 1
      rw [Int.mul_assoc (w i), Int.mul_left_comm (w j) (f i * g i), ← Int.mul_assoc (w i)]
    rw [t1, t2, t3]
  have hsum :
      sumFinI N (fun i => sumFinI N (fun j =>
        w i * w j * ((f i * g j - f j * g i) * (f i * g j - f j * g i)))) =
      sumFinI N (fun i => sumFinI N (fun j => (w i * (f i * f i)) * (w j * (g j * g j)))) +
      sumFinI N (fun i => sumFinI N (fun j => (w i * (g i * g i)) * (w j * (f j * f j)))) -
      2 * sumFinI N (fun i => sumFinI N (fun j => (w i * (f i * g i)) * (w j * (f j * g j)))) := by
    have hinner : ∀ i : Fin N,
        sumFinI N (fun j => w i * w j * ((f i * g j - f j * g i) * (f i * g j - f j * g i))) =
        sumFinI N (fun j => (w i * (f i * f i)) * (w j * (g j * g j))) +
        sumFinI N (fun j => (w i * (g i * g i)) * (w j * (f j * f j))) -
        2 * sumFinI N (fun j => (w i * (f i * g i)) * (w j * (f j * g j))) := by
      intro i
      rw [sumFinI_congr (fun j => hexpand i j), sumFinI_sub, sumFinI_add, sumFinI_mul_left N 2]
    rw [sumFinI_congr hinner, sumFinI_sub, sumFinI_add, sumFinI_mul_left N 2]
  rw [hsum]
  have hfact : ∀ (A B : Fin N → Int),
      sumFinI N (fun i => sumFinI N (fun j => A i * B j)) = sumFinI N A * sumFinI N B := by
    intro A B
    have h1 : ∀ i : Fin N, sumFinI N (fun j => A i * B j) = A i * sumFinI N B :=
      fun i => sumFinI_mul_left N (A i) B
    rw [sumFinI_congr h1, sumFinI_mul_right]
  rw [hfact, hfact, hfact]
  rw [Int.mul_comm (sumFinI N (fun i => w i * (g i * g i))) (sumFinI N (fun i => w i * (f i * f i)))]
  omega

/-- **Exact Integer-Cleared Weighted Cauchy–Schwarz (`weighted_cauchy_schwarz`)**:
    For any nonnegative integer weights `w i ≥ 0`,
    `(∑ w_i f_i g_i)² ≤ (∑ w_i f_i²) * (∑ w_i g_i²)`. -/
theorem weighted_cauchy_schwarz {N : Nat} {w : Fin N → Int} (hw : ∀ i : Fin N, 0 ≤ w i)
    (f g : Fin N → Int) :
    sumFinI N (fun i => w i * (f i * g i)) * sumFinI N (fun i => w i * (f i * g i)) ≤
    sumFinI N (fun i => w i * (f i * f i)) * sumFinI N (fun i => w i * (g i * g i)) := by
  have hlag := weighted_lagrange_identity N w f g
  have hnn : 0 ≤ sumFinI N (fun i => sumFinI N (fun j =>
      w i * w j * ((f i * g j - f j * g i) * (f i * g j - f j * g i)))) := by
    apply sumFinI_nonneg; intro i
    apply sumFinI_nonneg; intro j
    exact Int.mul_nonneg (Int.mul_nonneg (hw i) (hw j)) (int_mul_self_nonneg _)
  omega

/-- Total integer weight `W = ∑ w i`. -/
def wTotal {N : Nat} (w : Fin N → Nat) : Int :=
  sumFinI N (fun i => (w i : Int))

/-- Weighted first moment numerator `∑ w_i f_i`. -/
def wSum {N : Nat} (w : Fin N → Nat) (f : Fin N → Int) : Int :=
  sumFinI N (fun i => (w i : Int) * f i)

/-- Weighted second moment numerator `∑ w_i f_i²`. -/
def wSqSum {N : Nat} (w : Fin N → Nat) (f : Fin N → Int) : Int :=
  sumFinI N (fun i => (w i : Int) * (f i * f i))

/-- Weighted cross-moment numerator `∑ w_i f_i g_i`. -/
def wProdSum {N : Nat} (w : Fin N → Nat) (f g : Fin N → Int) : Int :=
  sumFinI N (fun i => (w i : Int) * (f i * g i))

/-- Integer-cleared variance numerator `W² * Var(f) = W * (∑ w_i f_i²) - (∑ w_i f_i)²`. -/
def wVarNum {N : Nat} (w : Fin N → Nat) (f : Fin N → Int) : Int :=
  wTotal w * wSqSum w f - wSum w f * wSum w f

/-- Alias matching `wMeanSqNum` naming convention. -/
abbrev wMeanSqNum {N : Nat} (w : Fin N → Nat) (f : Fin N → Int) : Int :=
  wVarNum w f

/-- Integer-cleared covariance numerator `W² * Cov(f, g) = W * (∑ w_i f_i g_i) - (∑ w_i f_i)(∑ w_i g_i)`. -/
def wCovNum {N : Nat} (w : Fin N → Nat) (f g : Fin N → Int) : Int :=
  wTotal w * wProdSum w f g - wSum w f * wSum w g

theorem wTotal_nonneg {N : Nat} (w : Fin N → Nat) : 0 ≤ wTotal w :=
  sumFinI_nonneg (fun i => Int.natCast_nonneg (w i))

theorem wSum_const {N : Nat} (w : Fin N → Nat) (c : Int) :
    wSum w (fun _ => c) = wTotal w * c := by
  unfold wSum wTotal
  exact sumFinI_mul_right N (fun i => (w i : Int)) c

theorem wSum_linear {N : Nat} (w : Fin N → Nat) (a b : Int) (f g : Fin N → Int) :
    wSum w (fun i => a * f i + b * g i) = a * wSum w f + b * wSum w g := by
  unfold wSum
  have h1 : ∀ i : Fin N, (w i : Int) * (a * f i + b * g i) =
      a * ((w i : Int) * f i) + b * ((w i : Int) * g i) := by
    intro i
    rw [Int.mul_add, Int.mul_left_comm (w i : Int) a (f i), Int.mul_left_comm (w i : Int) b (g i)]
  rw [sumFinI_congr h1, sumFinI_add, sumFinI_mul_left, sumFinI_mul_left]

/-- **Centered Cross-Moment Identity (`wCov_eq_centered_sum`)**:
    `∑ w_i * (W * f_i - wSum w f) * (W * g_i - wSum w g) = W * wCovNum w f g`. -/
theorem wCov_eq_centered_sum {N : Nat} (w : Fin N → Nat) (f g : Fin N → Int) :
    sumFinI N (fun i => (w i : Int) * ((wTotal w * f i - wSum w f) * (wTotal w * g i - wSum w g))) =
    wTotal w * wCovNum w f g := by
  let W := wTotal w
  let Sf := wSum w f
  let Sg := wSum w g
  have hexp : ∀ i : Fin N,
      (w i : Int) * ((W * f i - Sf) * (W * g i - Sg)) =
      (W * W) * ((w i : Int) * (f i * g i)) -
      (W * Sg) * ((w i : Int) * f i) -
      (W * Sf) * ((w i : Int) * g i) +
      (Sf * Sg) * (w i : Int) := by
    intro i
    have h1 : (W * f i - Sf) * (W * g i - Sg) =
        (W * W) * (f i * g i) - (W * Sg) * f i - (W * Sf) * g i + Sf * Sg := by
      have m1 : (W * f i) * (W * g i) = (W * W) * (f i * g i) := by
        rw [Int.mul_assoc W, Int.mul_left_comm (f i) W (g i), ← Int.mul_assoc W]
      have m2 : (W * f i) * Sg = (W * Sg) * f i := by
        rw [Int.mul_assoc W, Int.mul_comm (f i) Sg, ← Int.mul_assoc W]
      have m3 : Sf * (W * g i) = (W * Sf) * g i := by
        rw [Int.mul_left_comm Sf W (g i), ← Int.mul_assoc W]
      simp only [Int.sub_mul, Int.mul_sub, m1, m2, m3]
      omega
    rw [h1, Int.mul_add, Int.mul_sub, Int.mul_sub]
    have t1 : (w i : Int) * ((W * W) * (f i * g i)) = (W * W) * ((w i : Int) * (f i * g i)) :=
      Int.mul_left_comm _ _ _
    have t2 : (w i : Int) * ((W * Sg) * f i) = (W * Sg) * ((w i : Int) * f i) :=
      Int.mul_left_comm _ _ _
    have t3 : (w i : Int) * ((W * Sf) * g i) = (W * Sf) * ((w i : Int) * g i) :=
      Int.mul_left_comm _ _ _
    have t4 : (w i : Int) * (Sf * Sg) = (Sf * Sg) * (w i : Int) := Int.mul_comm _ _
    rw [t1, t2, t3, t4]
  change sumFinI N (fun i => (w i : Int) * ((W * f i - Sf) * (W * g i - Sg))) = W * wCovNum w f g
  rw [sumFinI_congr hexp, sumFinI_add, sumFinI_sub, sumFinI_sub]
  rw [sumFinI_mul_left, sumFinI_mul_left, sumFinI_mul_left, sumFinI_mul_left]
  change (W * W) * wProdSum w f g - (W * Sg) * Sf - (W * Sf) * Sg + (Sf * Sg) * W =
    W * (W * wProdSum w f g - Sf * Sg)
  rw [Int.mul_sub, Int.mul_assoc W W (wProdSum w f g)]
  have e1 : (W * Sg) * Sf = W * (Sf * Sg) := by
    rw [Int.mul_assoc W, Int.mul_comm Sg Sf]
  have e2 : (W * Sf) * Sg = W * (Sf * Sg) := Int.mul_assoc W Sf Sg
  have e3 : (Sf * Sg) * W = W * (Sf * Sg) := Int.mul_comm (Sf * Sg) W
  rw [e1, e2, e3]
  omega

/-- **Exact Centered-Sum Variance Identity (`wVar_eq_centered_sum`)**:
    `W * ∑ w_i * (W * f_i - wSum w f)² = W² * wVarNum w f` (and unscaled `∑ = W * wVarNum w f`). -/
theorem wVar_eq_centered_sum_unscaled {N : Nat} (w : Fin N → Nat) (f : Fin N → Int) :
    sumFinI N (fun i => (w i : Int) * ((wTotal w * f i - wSum w f) * (wTotal w * f i - wSum w f))) =
    wTotal w * wVarNum w f :=
  wCov_eq_centered_sum w f f

theorem wVar_eq_centered_sum {N : Nat} (w : Fin N → Nat) (f : Fin N → Int) :
    wTotal w * sumFinI N (fun i => (w i : Int) * ((wTotal w * f i - wSum w f) * (wTotal w * f i - wSum w f))) =
    (wTotal w * wTotal w) * wVarNum w f := by
  rw [wVar_eq_centered_sum_unscaled, Int.mul_assoc]

/-- **Lagrange Pairwise Variance Identity (`wVar_lagrange`)**:
    `2 * wVarNum w f = ∑_i ∑_j w_i w_j (f_i - f_j)²`. -/
theorem wVar_lagrange {N : Nat} (w : Fin N → Nat) (f : Fin N → Int) :
    2 * wVarNum w f =
    sumFinI N (fun i => sumFinI N (fun j =>
      (w i : Int) * (w j : Int) * ((f i - f j) * (f i - f j)))) := by
  have h := weighted_lagrange_identity N (fun i => (w i : Int)) f (fun _ => 1)
  have h1 : sumFinI N (fun i => (w i : Int) * ((1 : Int) * 1)) = wTotal w := by
    unfold wTotal; apply sumFinI_congr; intro i; simp
  have h2 : sumFinI N (fun i => (w i : Int) * (f i * 1)) = wSum w f := by
    unfold wSum; apply sumFinI_congr; intro i; simp
  rw [h1, h2] at h
  have h3 : sumFinI N (fun i => (w i : Int) * (f i * f i)) * wTotal w = wTotal w * wSqSum w f :=
    Int.mul_comm _ _
  rw [h3] at h
  have h4 : sumFinI N (fun i => sumFinI N (fun j =>
      (w i : Int) * (w j : Int) * ((f i * 1 - f j * 1) * (f i * 1 - f j * 1)))) =
      sumFinI N (fun i => sumFinI N (fun j =>
        (w i : Int) * (w j : Int) * ((f i - f j) * (f i - f j)))) := by
    apply sumFinI_congr; intro i; apply sumFinI_congr; intro j; simp
  rw [h4] at h
  exact h

theorem wVar_nonneg {N : Nat} (w : Fin N → Nat) (f : Fin N → Int) : 0 ≤ wVarNum w f := by
  have h := wVar_lagrange w f
  have hnn : 0 ≤ sumFinI N (fun i => sumFinI N (fun j =>
      (w i : Int) * (w j : Int) * ((f i - f j) * (f i - f j)))) := by
    apply sumFinI_nonneg; intro i; apply sumFinI_nonneg; intro j
    exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (int_mul_self_nonneg _)
  omega

theorem wCov_symm {N : Nat} (w : Fin N → Nat) (f g : Fin N → Int) :
    wCovNum w f g = wCovNum w g f := by
  unfold wCovNum wProdSum
  have h1 : sumFinI N (fun i => (w i : Int) * (f i * g i)) =
      sumFinI N (fun i => (w i : Int) * (g i * f i)) :=
    sumFinI_congr (fun i => by rw [Int.mul_comm (f i) (g i)])
  rw [h1, Int.mul_comm (wSum w f) (wSum w g)]

theorem wCov_self {N : Nat} (w : Fin N → Nat) (f : Fin N → Int) :
    wCovNum w f f = wVarNum w f := rfl

private theorem elem_le_sumFinI_of_nonneg {m : Nat} {F : Fin m → Int}
    (hF : ∀ j : Fin m, 0 ≤ F j) (j : Fin m) : F j ≤ sumFinI m F := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ r ihr =>
      simp only [sumFinI_succ]
      cases hlt : decide (j.val < r) with
      | true =>
          let j' : Fin r := ⟨j.val, of_decide_eq_true hlt⟩
          have hj_eq : j'.castSucc = j := Fin.ext rfl
          have h1 := ihr (fun t => hF t.castSucc) j'
          rw [hj_eq] at h1
          have h2 := hF (Fin.last r)
          omega
      | false =>
          have hjr : j.val = r := by
            have := j.isLt
            have hnot : ¬ (j.val < r) := of_decide_eq_false hlt
            omega
          have hj_eq : j = Fin.last r := Fin.ext hjr
          rw [hj_eq]
          have h1 := sumFinI_nonneg (fun t => hF t.castSucc)
          omega

private theorem w_eq_zero_of_wTotal_eq_zero {N : Nat} {w : Fin N → Nat}
    (h0 : wTotal w = 0) (i : Fin N) : w i = 0 := by
  cases hwi : w i with
  | zero => rfl
  | succ k =>
      exfalso
      have hle : (w i : Int) ≤ wTotal w :=
        elem_le_sumFinI_of_nonneg (fun j => Int.natCast_nonneg (w j)) i
      rw [h0, hwi] at hle
      have hpos : (0 : Int) < ((k + 1 : Nat) : Int) := Int.ofNat_lt.mpr (Nat.succ_pos k)
      omega

/-- **Exact Integer-Cleared Covariance Cauchy–Schwarz (`wCov_cauchy_schwarz`)**:
    `(wCovNum w f g)² ≤ wVarNum w f * wVarNum w g` for ALL finite nonnegative weight vectors `w`! -/
theorem wCov_cauchy_schwarz {N : Nat} (w : Fin N → Nat) (f g : Fin N → Int) :
    wCovNum w f g * wCovNum w f g ≤ wVarNum w f * wVarNum w g := by
  have hW_nn : 0 ≤ wTotal w := wTotal_nonneg w
  cases hW : wTotal w with
  | negSucc _ =>
      rw [hW] at hW_nn; omega
  | ofNat Wnat =>
      cases Wnat with
      | zero =>
          have hW0 : wTotal w = 0 := hW
          have hall0 : ∀ i : Fin N, w i = 0 := w_eq_zero_of_wTotal_eq_zero hW0
          have hSf : wSum w f = 0 := by
            unfold wSum
            have : sumFinI N (fun i => (w i : Int) * f i) = sumFinI N (fun _ => (0 : Int)) :=
              sumFinI_congr (fun i => by rw [hall0 i]; simp)
            rw [this, sumFinI_const]; simp
          have hSg : wSum w g = 0 := by
            unfold wSum
            have : sumFinI N (fun i => (w i : Int) * g i) = sumFinI N (fun _ => (0 : Int)) :=
              sumFinI_congr (fun i => by rw [hall0 i]; simp)
            rw [this, sumFinI_const]; simp
          unfold wCovNum wVarNum
          rw [hW0, hSf, hSg]
          simp
      | succ k =>
          have hW_pos : 0 < wTotal w := by rw [hW]; exact Int.ofNat_lt.mpr (Nat.succ_pos k)
          have hW2_pos : 0 < wTotal w * wTotal w := int_mul_pos_of_pos hW_pos hW_pos
          let F : Fin N → Int := fun i => wTotal w * f i - wSum w f
          let G : Fin N → Int := fun i => wTotal w * g i - wSum w g
          have hcs := weighted_cauchy_schwarz (w := fun i => (w i : Int))
            (fun i => Int.natCast_nonneg (w i)) F G
          have hFG : sumFinI N (fun i => (w i : Int) * (F i * G i)) = wTotal w * wCovNum w f g :=
            wCov_eq_centered_sum w f g
          have hFF : sumFinI N (fun i => (w i : Int) * (F i * F i)) = wTotal w * wVarNum w f :=
            wVar_eq_centered_sum_unscaled w f
          have hGG : sumFinI N (fun i => (w i : Int) * (G i * G i)) = wTotal w * wVarNum w g :=
            wVar_eq_centered_sum_unscaled w g
          rw [hFG, hFF, hGG] at hcs
          have hmul : (wTotal w * wTotal w) * (wCovNum w f g * wCovNum w f g) ≤
              (wTotal w * wTotal w) * (wVarNum w f * wVarNum w g) := by
            have e1 : (wTotal w * wCovNum w f g) * (wTotal w * wCovNum w f g) =
                (wTotal w * wTotal w) * (wCovNum w f g * wCovNum w f g) := by
              rw [Int.mul_assoc (wTotal w), Int.mul_left_comm (wCovNum w f g) (wTotal w), ← Int.mul_assoc (wTotal w)]
            have e2 : (wTotal w * wVarNum w f) * (wTotal w * wVarNum w g) =
                (wTotal w * wTotal w) * (wVarNum w f * wVarNum w g) := by
              rw [Int.mul_assoc (wTotal w), Int.mul_left_comm (wVarNum w f) (wTotal w), ← Int.mul_assoc (wTotal w)]
            rw [← e1, ← e2]
            exact hcs
          exact int_le_of_mul_le_mul_left hW2_pos hmul

/-- Helper: constructive witness `∃ i, 0 < w i ∧ c ≤ f i` when `c * W ≤ wSum w f` and `0 < W`. -/
private theorem weighted_exists_ge_of_sum_ge {N : Nat} {w : Fin N → Nat} {f : Fin N → Int} {c : Int}
    (hW : 0 < wTotal w) (hge : c * wTotal w ≤ wSum w f) :
    ∃ i : Fin N, 0 < w i ∧ c ≤ f i := by
  induction N with
  | zero =>
      unfold wTotal at hW; simp [sumFinI] at hW
  | succ k ih =>
      unfold wTotal at hW
      unfold wTotal wSum at hge
      simp only [sumFinI_succ] at hW hge
      let w' : Fin k → Nat := fun i => w i.castSucc
      let f' : Fin k → Int := fun i => f i.castSucc
      cases hlast : w (Fin.last k) with
      | zero =>
          have hW' : 0 < wTotal w' := by
            unfold wTotal; dsimp only [w']; rw [hlast] at hW; omega
          have hge' : c * wTotal w' ≤ wSum w' f' := by
            unfold wTotal wSum; dsimp only [w', f']; rw [hlast] at hge; simp at hge; omega
          rcases ih (w := w') (f := f') hW' hge' with ⟨i, hwi, hfi⟩
          exact ⟨i.castSucc, hwi, hfi⟩
      | succ m =>
          cases hcmp : decide (c ≤ f (Fin.last k)) with
          | true =>
              exact ⟨Fin.last k, by rw [hlast]; exact Nat.succ_pos m, of_decide_eq_true hcmp⟩
          | false =>
              have hlt : f (Fin.last k) < c := by
                have hnot := of_decide_eq_false hcmp; omega
              have hW'_nn : 0 ≤ wTotal w' := wTotal_nonneg w'
              have hm_pos : (0 : Int) < ((m + 1 : Nat) : Int) := Int.ofNat_lt.mpr (Nat.succ_pos m)
              have hlast_lt : ((m + 1 : Nat) : Int) * f (Fin.last k) < ((m + 1 : Nat) : Int) * c :=
                Int.mul_lt_mul_of_pos_left hlt hm_pos
              rw [hlast] at hge
              have hsum_gt : c * wTotal w' < wSum w' f' := by
                unfold wTotal wSum at *
                dsimp only [w', f']
                rw [Int.mul_add] at hge
                rw [Int.mul_comm ((m + 1 : Nat) : Int) c] at hlast_lt
                omega
              cases hW'0 : wTotal w' with
              | negSucc _ =>
                  rw [hW'0] at hW'_nn; omega
              | ofNat W' =>
                  cases W' with
                  | zero =>
                      exfalso
                      have hW0 : wTotal w' = 0 := hW'0
                      have hall0 : ∀ i : Fin k, w' i = 0 := w_eq_zero_of_wTotal_eq_zero hW0
                      have hS0 : wSum w' f' = 0 := by
                        unfold wSum
                        have : sumFinI k (fun i => (w' i : Int) * f' i) = sumFinI k (fun _ => (0 : Int)) :=
                          sumFinI_congr (fun i => by rw [hall0 i]; simp)
                        rw [this, sumFinI_const]; simp
                      rw [hW0, hS0] at hsum_gt
                      simp at hsum_gt
                  | succ r =>
                      have hW'_pos : 0 < wTotal w' := by rw [hW'0]; exact Int.ofNat_lt.mpr (Nat.succ_pos r)
                      have hge' : c * wTotal w' ≤ wSum w' f' := by omega
                      rcases ih (w := w') (f := f') hW'_pos hge' with ⟨i, hwi, hfi⟩
                      exact ⟨i.castSucc, hwi, hfi⟩

/-- **Weighted Maximum Witness (`weighted_max_witness`)**:
    If `0 < W = wTotal w`, there exists an index `i : Fin N` with `0 < w i` and `wSum w f ≤ W * f i`! -/
theorem weighted_max_witness {N : Nat} {w : Fin N → Nat} {f : Fin N → Int} (hW : 0 < wTotal w) :
    ∃ i : Fin N, 0 < w i ∧ wSum w f ≤ wTotal w * f i := by
  have hge : wSum w f * wTotal w ≤ wSum w (fun i => wTotal w * f i) := by
    unfold wSum
    have h1 : sumFinI N (fun i => (w i : Int) * (wTotal w * f i)) =
        wTotal w * sumFinI N (fun i => (w i : Int) * f i) := by
      have hc : ∀ i : Fin N, (w i : Int) * (wTotal w * f i) = wTotal w * ((w i : Int) * f i) :=
        fun i => Int.mul_left_comm _ _ _
      rw [sumFinI_congr hc, sumFinI_mul_left]
    rw [h1, Int.mul_comm]
    exact Int.le_refl _
  exact weighted_exists_ge_of_sum_ge hW hge

/-- **Weighted Minimum Witness (`weighted_min_witness`)**:
    If `0 < W = wTotal w`, there exists an index `i : Fin N` with `0 < w i` and `W * f i ≤ wSum w f`! -/
theorem weighted_min_witness {N : Nat} {w : Fin N → Nat} {f : Fin N → Int} (hW : 0 < wTotal w) :
    ∃ i : Fin N, 0 < w i ∧ wTotal w * f i ≤ wSum w f := by
  rcases weighted_max_witness (w := w) (f := fun i => -f i) hW with ⟨i, hwi, hle⟩
  refine ⟨i, hwi, ?_⟩
  have hneg : wSum w (fun j => -f j) = -wSum w f := by
    unfold wSum
    have hc : ∀ j : Fin N, (w j : Int) * (-f j) = (-1) * ((w j : Int) * f j) := by
      intro j; rw [Int.mul_neg]; simp
    rw [sumFinI_congr hc, sumFinI_mul_left]
    omega
  rw [hneg, Int.mul_neg] at hle
  omega

/-! ## Section 2: Exact Finite Markov, Chebyshev, Paley–Zygmund & `k`-Color Density -/

/-- **Exact Finite Integer Markov Inequality (`finite_markov_int`)**:
    For `∀ i, 0 ≤ f i` and `0 ≤ t`, `t * (∑_{f i ≥ t} w i) ≤ wSum w f`. -/
theorem finite_markov_int {N : Nat} {w : Fin N → Nat} {f : Fin N → Int} {t : Int}
    (hf : ∀ i : Fin N, 0 ≤ f i) (_ht : 0 ≤ t) :
    t * sumFinI N (fun i => if t ≤ f i then (w i : Int) else 0) ≤ wSum w f := by
  rw [← sumFinI_mul_left]
  unfold wSum
  apply sumFinI_le_sumFinI
  intro i
  split
  · rename_i hge
    rw [Int.mul_comm t (w i : Int)]
    exact Int.mul_le_mul_of_nonneg_left hge (Int.natCast_nonneg (w i))
  · rw [Int.mul_zero]
    exact Int.mul_nonneg (Int.natCast_nonneg (w i)) (hf i)

/-- **Sharp Integer-Cleared Finite Chebyshev Inequality (`finite_chebyshev_sharp_int`)**:
    `W * t² * (∑_{|W * f i - wSum w f| ≥ W * t} w i) ≤ wVarNum w f` for all `0 ≤ t`! -/
theorem finite_chebyshev_sharp_int {N : Nat} {w : Fin N → Nat} {f : Fin N → Int} {t : Int}
    (ht : 0 ≤ t) :
    wTotal w * (t * t) *
      sumFinI N (fun i => if wTotal w * t ≤ intAbs (wTotal w * f i - wSum w f) then (w i : Int) else 0) ≤
    wVarNum w f := by
  let W := wTotal w
  let S := wSum w f
  have hW_nn : 0 ≤ W := wTotal_nonneg w
  cases hW : W with
  | negSucc _ =>
      rw [hW] at hW_nn; omega
  | ofNat Wnat =>
      cases Wnat with
      | zero =>
          have h0 : W = 0 := hW
          change W * (t * t) * _ ≤ wVarNum w f
          rw [h0]
          simp only [Int.zero_mul]
          exact wVar_nonneg w f
      | succ k =>
          have hW_pos : 0 < W := by rw [hW]; exact Int.ofNat_lt.mpr (Nat.succ_pos k)
          have hWt_nn : 0 ≤ W * t := Int.mul_nonneg hW_nn ht
          have hmarkov :
              (W * t) * (W * t) *
                sumFinI N (fun i => if W * t ≤ intAbs (W * f i - S) then (w i : Int) else 0) ≤
              sumFinI N (fun i => (w i : Int) * ((W * f i - S) * (W * f i - S))) := by
            rw [← sumFinI_mul_left]
            apply sumFinI_le_sumFinI
            intro i
            split
            · rename_i hge
              have hsq : (W * t) * (W * t) ≤ intAbs (W * f i - S) * intAbs (W * f i - S) :=
                Int.le_trans
                  (Int.mul_le_mul_of_nonneg_left hge hWt_nn)
                  (Int.mul_le_mul_of_nonneg_right hge (intAbs_nonneg _))
              rw [intAbs_sq] at hsq
              rw [Int.mul_comm ((W * t) * (W * t)) (w i : Int)]
              exact Int.mul_le_mul_of_nonneg_left hsq (Int.natCast_nonneg (w i))
            · rw [Int.mul_zero]
              exact Int.mul_nonneg (Int.natCast_nonneg (w i)) (int_mul_self_nonneg _)
          have hcent : sumFinI N (fun i => (w i : Int) * ((W * f i - S) * (W * f i - S))) =
              W * wVarNum w f := wVar_eq_centered_sum_unscaled w f
          rw [hcent] at hmarkov
          have hreassoc :
              (W * t) * (W * t) *
                sumFinI N (fun i => if W * t ≤ intAbs (W * f i - S) then (w i : Int) else 0) =
              W * (W * (t * t) *
                sumFinI N (fun i => if W * t ≤ intAbs (W * f i - S) then (w i : Int) else 0)) := by
            have h1 : (W * t) * (W * t) = W * (W * (t * t)) := by
              rw [Int.mul_assoc W, Int.mul_left_comm t W t]
            rw [h1, Int.mul_assoc W]
          rw [hreassoc] at hmarkov
          exact int_le_of_mul_le_mul_left hW_pos hmarkov

/-- **Standard Integer-Cleared Finite Chebyshev Corollary (`finite_chebyshev_int`)**:
    `t² * (∑_{|W * f i - wSum w f| ≥ W * t} w i) ≤ wVarNum w f` for all `0 ≤ t`! -/
theorem finite_chebyshev_int {N : Nat} {w : Fin N → Nat} {f : Fin N → Int} {t : Int}
    (ht : 0 ≤ t) :
    (t * t) *
      sumFinI N (fun i => if wTotal w * t ≤ intAbs (wTotal w * f i - wSum w f) then (w i : Int) else 0) ≤
    wVarNum w f := by
  have hsharp := finite_chebyshev_sharp_int (w := w) (f := f) ht
  have hW_nn : 0 ≤ wTotal w := wTotal_nonneg w
  cases hW : wTotal w with
  | negSucc _ =>
      rw [hW] at hW_nn; omega
  | ofNat Wnat =>
      cases Wnat with
      | zero =>
          have hW0 : wTotal w = 0 := hW
          have hall0 : ∀ i : Fin N, w i = 0 := w_eq_zero_of_wTotal_eq_zero hW0
          rw [← hW]
          have hev0 : sumFinI N (fun i =>
              if wTotal w * t ≤ intAbs (wTotal w * f i - wSum w f) then (w i : Int) else 0) = 0 := by
            have : sumFinI N (fun i =>
                if wTotal w * t ≤ intAbs (wTotal w * f i - wSum w f) then (w i : Int) else 0) =
                sumFinI N (fun _ => (0 : Int)) := by
              apply sumFinI_congr; intro i; rw [hall0 i]; split <;> rfl
            rw [this, sumFinI_const]; simp
          rw [hev0, Int.mul_zero]
          exact wVar_nonneg w f
      | succ k =>
          rw [← hW]
          have hW_ge1 : (1 : Int) ≤ wTotal w := by rw [hW]; exact Int.ofNat_le.mpr (Nat.succ_pos k)
          have hnn : 0 ≤ (t * t) *
              sumFinI N (fun i => if wTotal w * t ≤ intAbs (wTotal w * f i - wSum w f) then (w i : Int) else 0) := by
            apply Int.mul_nonneg (int_mul_self_nonneg t)
            apply sumFinI_nonneg; intro i; split
            · exact Int.natCast_nonneg (w i)
            · exact Int.le_refl 0
          have hmul : 1 * ((t * t) *
              sumFinI N (fun i => if wTotal w * t ≤ intAbs (wTotal w * f i - wSum w f) then (w i : Int) else 0)) ≤
              wTotal w * ((t * t) *
              sumFinI N (fun i => if wTotal w * t ≤ intAbs (wTotal w * f i - wSum w f) then (w i : Int) else 0)) :=
            Int.mul_le_mul_of_nonneg_right hW_ge1 hnn
          rw [Int.one_mul, ← Int.mul_assoc] at hmul
          exact Int.le_trans hmul hsharp

/-- **Exact Integer-Cleared Finite Paley–Zygmund Inequality (`finite_paley_zygmund_int`)**:
    For `∀ i, 0 ≤ f i`, `(wSum w f)² ≤ (∑_{f i > 0} w i) * (∑ w_i * (f i)²)`. -/
theorem finite_paley_zygmund_int {N : Nat} {w : Fin N → Nat} {f : Fin N → Int}
    (hf : ∀ i : Fin N, 0 ≤ f i) :
    wSum w f * wSum w f ≤
    sumFinI N (fun i => if 0 < f i then (w i : Int) else 0) * wSqSum w f := by
  let w' : Fin N → Int := fun i => if 0 < f i then (w i : Int) else 0
  have hw' : ∀ i : Fin N, 0 ≤ w' i := by
    intro i; dsimp only [w']; split
    · exact Int.natCast_nonneg (w i)
    · exact Int.le_refl 0
  have hcs := weighted_cauchy_schwarz hw' (fun _ => 1) f
  have h1 : sumFinI N (fun i => w' i * ((1 : Int) * f i)) = wSum w f := by
    unfold wSum; apply sumFinI_congr; intro i; dsimp only [w']
    split
    · simp
    · rename_i hnot
      have hfi0 : f i = 0 := by have := hf i; omega
      simp [hfi0]
  have h2 : sumFinI N (fun i => w' i * ((1 : Int) * 1)) =
      sumFinI N (fun i => if 0 < f i then (w i : Int) else 0) := by
    apply sumFinI_congr; intro i; simp [w']
  have h3 : sumFinI N (fun i => w' i * (f i * f i)) = wSqSum w f := by
    unfold wSqSum; apply sumFinI_congr; intro i; dsimp only [w']
    split
    · rfl
    · rename_i hnot
      have hfi0 : f i = 0 := by have := hf i; omega
      simp [hfi0]
  rw [h1, h2, h3] at hcs
  exact hcs

/-- Strict positive-witness corollary of Paley–Zygmund. -/
theorem finite_paley_zygmund_pos_witness {N : Nat} {w : Fin N → Nat} {f : Fin N → Int}
    (hf : ∀ i : Fin N, 0 ≤ f i) (hpos : 0 < wSum w f) :
    ∃ i : Fin N, 0 < w i ∧ 0 < f i := by
  rcases exists_pos_of_sumFinI_pos hpos with ⟨i, hi⟩
  refine ⟨i, ?_, ?_⟩
  · cases hwi : w i with
    | zero => rw [hwi] at hi; simp at hi
    | succ k => exact Nat.succ_pos k
  · cases hfi : f i with
    | negSucc m =>
        have := hf i; rw [hfi] at this; omega
    | ofNat m =>
        cases m with
        | zero => rw [hfi] at hi; simp at hi
        | succ k => exact Int.ofNat_lt.mpr (Nat.succ_pos k)

/-- **Exact `k`-Color Density Sum-of-Squares Inequality (`k_color_density_sum_sq_int`)**:
    For any `k : Nat` and `p : Fin k → Int`, `(∑ p c)² ≤ k * ∑ (p c)²`! -/
theorem k_color_density_sum_sq_int (k : Nat) (p : Fin k → Int) :
    sumFinI k p * sumFinI k p ≤ (k : Int) * sumFinI k (fun c => p c * p c) := by
  have hcs := weighted_cauchy_schwarz (w := fun _ : Fin k => (1 : Int))
    (fun _ => Int.natCast_nonneg 1) (fun _ => 1) p
  have h1 : sumFinI k (fun c => (1 : Int) * (1 * p c)) = sumFinI k p :=
    sumFinI_congr (fun _ => by simp)
  have h2 : sumFinI k (fun _ : Fin k => (1 : Int) * (1 * 1)) = (k : Int) := by
    have : sumFinI k (fun _ : Fin k => (1 : Int) * (1 * 1)) = sumFinI k (fun _ => (1 : Int)) :=
      sumFinI_congr (fun _ => rfl)
    rw [this, sumFinI_const, Int.mul_one]
  have h3 : sumFinI k (fun c => (1 : Int) * (p c * p c)) = sumFinI k (fun c => p c * p c) :=
    sumFinI_congr (fun _ => Int.one_mul _)
  rw [h1, h2, h3] at hcs
  exact hcs

/-- **`k = 5` Specialization (`five_color_density_sum_sq_int`)**: `S² ≤ 5 * ∑_{c < 5} (p c)²`. -/
theorem five_color_density_sum_sq_int (p : Fin 5 → Int) :
    sumFinI 5 p * sumFinI 5 p ≤ 5 * sumFinI 5 (fun c => p c * p c) :=
  k_color_density_sum_sq_int 5 p

/-! ## Section 3: Finite Affine-Portfolio Positivity & Dual Witnesses (`R2` / `B6`) -/

/-- **Portfolio Dual Positive Witness (`portfolio_weighted_pos_implies_exists`)**:
    If `∀ j, 0 ≤ α j` and `0 < ∑ α j * s j`, then `∃ j, 0 < α j ∧ 0 < s j`! -/
theorem portfolio_weighted_pos_implies_exists {M : Nat} {α s : Fin M → Int}
    (hα : ∀ j : Fin M, 0 ≤ α j) (hpos : 0 < sumFinI M (fun j => α j * s j)) :
    ∃ j : Fin M, 0 < α j ∧ 0 < s j := by
  rcases exists_pos_of_sumFinI_pos hpos with ⟨j, hj⟩
  refine ⟨j, ?_, ?_⟩
  · cases ha : α j with
    | negSucc _ => have := hα j; rw [ha] at this; omega
    | ofNat m =>
        cases m with
        | zero => rw [ha] at hj; simp at hj
        | succ k => exact Int.ofNat_lt.mpr (Nat.succ_pos k)
  · cases hs : s j with
    | ofNat m =>
        cases m with
        | zero => rw [hs] at hj; simp at hj
        | succ k => exact Int.ofNat_lt.mpr (Nat.succ_pos k)
    | negSucc m =>
        exfalso
        have ha := hα j
        have h1 : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
        rw [hs, h1, Int.mul_neg] at hj
        have hnn : 0 ≤ α j * ((m + 1 : Nat) : Int) := Int.mul_nonneg ha (Int.natCast_nonneg _)
        omega

/-- **Portfolio Uniform Positivity Preservation (`portfolio_all_pos_implies_weighted_pos`)**:
    If `∀ j, 0 ≤ α j`, `0 < ∑ α j`, and `∀ j, 0 < s j`, then `0 < ∑ α j * s j`! -/
theorem portfolio_all_pos_implies_weighted_pos {M : Nat} {α s : Fin M → Int}
    (hα : ∀ j : Fin M, 0 ≤ α j) (hsum : 0 < sumFinI M α) (hs : ∀ j : Fin M, 0 < s j) :
    0 < sumFinI M (fun j => α j * s j) := by
  have hge : sumFinI M α ≤ sumFinI M (fun j => α j * s j) := by
    apply sumFinI_le_sumFinI
    intro j
    have hs1 : (1 : Int) ≤ s j := by have := hs j; omega
    have hmul := Int.mul_le_mul_of_nonneg_left hs1 (hα j)
    rwa [Int.mul_one] at hmul
  omega

theorem portfolio_all_ge_margin_implies_weighted_ge {M : Nat} {α s : Fin M → Int} {c : Int}
    (hα : ∀ j : Fin M, 0 ≤ α j) (hs : ∀ j : Fin M, c ≤ s j) :
    c * sumFinI M α ≤ sumFinI M (fun j => α j * s j) := by
  rw [← sumFinI_mul_left]
  apply sumFinI_le_sumFinI
  intro j
  rw [Int.mul_comm c (α j)]
  exact Int.mul_le_mul_of_nonneg_left (hs j) (hα j)

theorem portfolio_weighted_ge_implies_exists_ge {M : Nat} {α s : Fin M → Int} {c : Int}
    (hα : ∀ j : Fin M, 0 ≤ α j) (hsum : 0 < sumFinI M α)
    (hge : c * sumFinI M α ≤ sumFinI M (fun j => α j * s j)) :
    ∃ j : Fin M, 0 < α j ∧ c ≤ s j := by
  -- Convert nonnegative `α j : Int` to `Nat` weights `w j := (α j).toNat` and apply `weighted_exists_ge_of_sum_ge`!
  let w : Fin M → Nat := fun j => (α j).toNat
  have hw_eq : ∀ j : Fin M, (w j : Int) = α j := fun j => Int.toNat_of_nonneg (hα j)
  have hW : 0 < wTotal w := by
    unfold wTotal
    rwa [sumFinI_congr hw_eq]
  have hge' : c * wTotal w ≤ wSum w s := by
    have h1 : wTotal w = sumFinI M α := sumFinI_congr hw_eq
    have h2 : wSum w s = sumFinI M (fun j => α j * s j) := sumFinI_congr (fun j => by rw [hw_eq j])
    rw [h1, h2]
    exact hge
  rcases weighted_exists_ge_of_sum_ge hW hge' with ⟨j, hwj, hsj⟩
  refine ⟨j, ?_, hsj⟩
  rw [← hw_eq j]
  exact Int.ofNat_lt.mpr hwj

/-! ## Section 4: Exact Dyadic Rounding & 4-Tick → `≥ 3/2^T` Oscillation Transfer (`D4`) -/

/-- Precision-`T` floor tick `⌊p / Q⌋` for numerator `p` scaled by `D = 2^T * Q`. -/
def floorTick (p Q : Int) : Int :=
  Int.ediv p Q

theorem floorTick_bounds {p Q : Int} (hQ : 0 < Q) :
    floorTick p Q * Q ≤ p ∧ p < (floorTick p Q + 1) * Q := by
  unfold floorTick
  have hspec : Q * Int.ediv p Q + Int.emod p Q = p := Int.mul_ediv_add_emod p Q
  have hr0 : 0 ≤ Int.emod p Q := Int.emod_nonneg p (by omega)
  have hrQ : Int.emod p Q < Q := Int.emod_lt_of_pos p hQ
  rw [Int.add_mul, Int.one_mul, Int.mul_comm (Int.ediv p Q) Q]
  exact ⟨by omega, by omega⟩

/-- **General `k`-Tick Separation Transfer (`k_tick_sep_implies_strict_dyadic_diff`)**:
    For any `0 < Q` and `k ≥ 1`, if `|⌊p/Q⌋ - ⌊q/Q⌋| ≥ k`, then strictly `(k - 1) * Q < |p - q|`! -/
theorem k_tick_sep_implies_strict_dyadic_diff {p q Q k : Int} (hQ : 0 < Q)
    (hsep : k ≤ intAbs (floorTick p Q - floorTick q Q)) :
    (k - 1) * Q < intAbs (p - q) := by
  have hp := floorTick_bounds (p := p) hQ
  have hq := floorTick_bounds (p := q) hQ
  unfold intAbs at hsep
  split at hsep
  · have hge : floorTick q Q + k ≤ floorTick p Q := by omega
    have hmul : (floorTick q Q + k) * Q ≤ floorTick p Q * Q :=
      Int.mul_le_mul_of_nonneg_right hge (by omega)
    rw [Int.add_mul] at hmul
    have hq_lt : q < floorTick q Q * Q + Q := by
      have := hq.2; rw [Int.add_mul, Int.one_mul] at this; exact this
    have hdiff : (k - 1) * Q < p - q := by
      rw [Int.sub_mul, Int.one_mul]; omega
    have habs : p - q ≤ intAbs (p - q) := intAbs_ge_of_le_sub p q (p - q) (Int.le_refl _)
    omega
  · have hge : floorTick p Q + k ≤ floorTick q Q := by omega
    have hmul : (floorTick p Q + k) * Q ≤ floorTick q Q * Q :=
      Int.mul_le_mul_of_nonneg_right hge (by omega)
    rw [Int.add_mul] at hmul
    have hp_lt : p < floorTick p Q * Q + Q := by
      have := hp.2; rw [Int.add_mul, Int.one_mul] at this; exact this
    have hdiff : (k - 1) * Q < q - p := by
      rw [Int.sub_mul, Int.one_mul]; omega
    have habs : q - p ≤ intAbs (p - q) := intAbs_ge_of_sub_le p q (q - p) (Int.le_refl _)
    omega

/-- **4-Tick Separation → `≥ 3 / 2^T` Oscillation Theorem (`four_tick_sep_implies_three_dyadic_diff`)**:
    If floor ticks at precision `T` are at least `4` apart (`|p/Q - q/Q| ≥ 4`), then
    `|p - q| > 3 * Q` (hence `|p - q| ≥ 3 * Q`, i.e., true probability difference `> 3 / 2^T`)! -/
theorem four_tick_sep_implies_three_dyadic_diff {p q Q : Int} (hQ : 0 < Q)
    (hsep : 4 ≤ intAbs (floorTick p Q - floorTick q Q)) :
    3 * Q < intAbs (p - q) ∧ 3 * Q ≤ intAbs (p - q) := by
  have h := k_tick_sep_implies_strict_dyadic_diff (k := 4) hQ hsep
  have h3 : ((4 : Int) - 1) * Q = 3 * Q := rfl
  rw [h3] at h
  exact ⟨h, by omega⟩

/-- General nearest-tick rounding transfer: if `|p - t_p * Q| ≤ R` and `|q - t_q * Q| ≤ R`,
    then `|t_p - t_q| * Q - 2 * R ≤ |p - q|`. -/
theorem nearest_tick_sep_implies_dyadic_diff {p q t_p t_q Q R : Int} (hQ : 0 < Q)
    (hp : intAbs (p - t_p * Q) ≤ R) (hq : intAbs (q - t_q * Q) ≤ R) :
    intAbs (t_p - t_q) * Q - 2 * R ≤ intAbs (p - q) := by
  have htri : intAbs ((t_p - t_q) * Q) ≤ intAbs (p - q) + intAbs (p - t_p * Q) + intAbs (q - t_q * Q) := by
    have hdecomp : (t_p - t_q) * Q = (p - q) + (-(p - t_p * Q)) + (q - t_q * Q) := by
      rw [Int.sub_mul]; omega
    rw [hdecomp]
    have h1 := intAbs_triangle ((p - q) + -(p - t_p * Q)) (q - t_q * Q)
    have h2 := intAbs_triangle (p - q) (-(p - t_p * Q))
    rw [intAbs_neg] at h2
    omega
  have habs_mul : intAbs ((t_p - t_q) * Q) = intAbs (t_p - t_q) * Q := by
    unfold intAbs
    split
    · split
      · rfl
      · rename_i hpos hneg
        have hle : (t_p - t_q) * Q ≤ (-1) * Q :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
    · split
      · rename_i hneg hpos
        have hge : 0 ≤ (t_p - t_q) * Q := Int.mul_nonneg hpos (by omega)
        omega
      · exact (Int.neg_mul (t_p - t_q) Q).symm
  rw [habs_mul] at htri
  omega

/-- **Oscillation Minus Continuous Part Forces Wild Tail (`oscillation_minus_continuous_forces_wild_tail`)**:
    If `|p - q| ≥ 3 * Q` and the continuous ordinary part satisfies `|p_ord - q_ord| ≤ Q`,
    then the wild residual difference satisfies `|(p - p_ord) - (q - q_ord)| ≥ 2 * Q`, and
    at least one point has wild tail `≥ Q` (`max(|p - p_ord|, |q - q_ord|) ≥ Q`)! -/
theorem oscillation_minus_continuous_forces_wild_tail {p q p_ord q_ord Q : Int}
    (hosc : 3 * Q ≤ intAbs (p - q))
    (hcont : intAbs (p_ord - q_ord) ≤ Q) :
    2 * Q ≤ intAbs ((p - p_ord) - (q - q_ord)) ∧
    (Q ≤ intAbs (p - p_ord) ∨ Q ≤ intAbs (q - q_ord)) := by
  have hdecomp : p - q = (p_ord - q_ord) + ((p - p_ord) - (q - q_ord)) := by omega
  have htri1 : intAbs (p - q) ≤ intAbs (p_ord - q_ord) + intAbs ((p - p_ord) - (q - q_ord)) := by
    rw [hdecomp]; exact intAbs_triangle _ _
  have hwild : 2 * Q ≤ intAbs ((p - p_ord) - (q - q_ord)) := by omega
  have htri2 : intAbs ((p - p_ord) - (q - q_ord)) ≤ intAbs (p - p_ord) + intAbs (q - q_ord) := by
    have hsub : (p - p_ord) - (q - q_ord) = (p - p_ord) + (-(q - q_ord)) := by omega
    rw [hsub]
    have := intAbs_triangle (p - p_ord) (-(q - q_ord))
    rwa [intAbs_neg] at this
  refine ⟨hwild, ?_⟩
  cases hcmp : decide (Q ≤ intAbs (p - p_ord)) with
  | true => exact Or.inl (of_decide_eq_true hcmp)
  | false =>
      have hnot := of_decide_eq_false hcmp
      exact Or.inr (by omega)

/-- Strict variant: if `|p - q| ≥ 3 * Q` and `|p_ord - q_ord| < Q`, then strictly `> 2 * Q`
    wild difference and strictly `> Q` wild tail at `p` or `q`! -/
theorem oscillation_minus_strict_continuous_forces_strict_wild_tail {p q p_ord q_ord Q : Int}
    (hosc : 3 * Q ≤ intAbs (p - q))
    (hcont : intAbs (p_ord - q_ord) < Q) :
    2 * Q < intAbs ((p - p_ord) - (q - q_ord)) ∧
    (Q < intAbs (p - p_ord) ∨ Q < intAbs (q - q_ord)) := by
  have hdecomp : p - q = (p_ord - q_ord) + ((p - p_ord) - (q - q_ord)) := by omega
  have htri1 : intAbs (p - q) ≤ intAbs (p_ord - q_ord) + intAbs ((p - p_ord) - (q - q_ord)) := by
    rw [hdecomp]; exact intAbs_triangle _ _
  have hwild : 2 * Q < intAbs ((p - p_ord) - (q - q_ord)) := by omega
  have htri2 : intAbs ((p - p_ord) - (q - q_ord)) ≤ intAbs (p - p_ord) + intAbs (q - q_ord) := by
    have hsub : (p - p_ord) - (q - q_ord) = (p - p_ord) + (-(q - q_ord)) := by omega
    rw [hsub]
    have := intAbs_triangle (p - p_ord) (-(q - q_ord))
    rwa [intAbs_neg] at this
  refine ⟨hwild, ?_⟩
  cases hcmp : decide (Q < intAbs (p - p_ord)) with
  | true => exact Or.inl (of_decide_eq_true hcmp)
  | false =>
      have hnot := of_decide_eq_false hcmp
      exact Or.inr (by omega)

/-- **Full Composed `D4` 4-Tick Wild-Tail Transfer (`four_tick_and_continuous_forces_strict_wild_tail`)**:
    From `4 ≤ |⌊p/Q⌋ - ⌊q/Q⌋|` and `|p_ord - q_ord| ≤ Q`, derives strictly `|p - q| > 3 * Q`,
    wild residual oscillation `> 2 * Q`, and strictly `|p - p_ord| > Q ∨ |q - q_ord| > Q`! -/
theorem four_tick_and_continuous_forces_strict_wild_tail {p q p_ord q_ord Q : Int}
    (hQ : 0 < Q)
    (hsep : 4 ≤ intAbs (floorTick p Q - floorTick q Q))
    (hcont : intAbs (p_ord - q_ord) ≤ Q) :
    3 * Q < intAbs (p - q) ∧
    2 * Q < intAbs ((p - p_ord) - (q - q_ord)) ∧
    (Q < intAbs (p - p_ord) ∨ Q < intAbs (q - q_ord)) := by
  have hosc := (four_tick_sep_implies_three_dyadic_diff hQ hsep).1
  have hdecomp : p - q = (p_ord - q_ord) + ((p - p_ord) - (q - q_ord)) := by omega
  have htri1 : intAbs (p - q) ≤ intAbs (p_ord - q_ord) + intAbs ((p - p_ord) - (q - q_ord)) := by
    rw [hdecomp]; exact intAbs_triangle _ _
  have hwild : 2 * Q < intAbs ((p - p_ord) - (q - q_ord)) := by omega
  have htri2 : intAbs ((p - p_ord) - (q - q_ord)) ≤ intAbs (p - p_ord) + intAbs (q - q_ord) := by
    have hsub : (p - p_ord) - (q - q_ord) = (p - p_ord) + (-(q - q_ord)) := by omega
    rw [hsub]
    have := intAbs_triangle (p - p_ord) (-(q - q_ord))
    rwa [intAbs_neg] at this
  refine ⟨hosc, hwild, ?_⟩
  cases hcmp : decide (Q < intAbs (p - p_ord)) with
  | true => exact Or.inl (of_decide_eq_true hcmp)
  | false =>
      have hnot := of_decide_eq_false hcmp
      exact Or.inr (by omega)

end ProtocolC.FiniteProbabilityAndMomentInequalities
