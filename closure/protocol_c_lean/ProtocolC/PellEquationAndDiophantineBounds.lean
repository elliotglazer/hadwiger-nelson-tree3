import ProtocolC.ExponentialGraphAndBetaCoding

/-!
# Protocol C (`PC-PELL-DIOPH`): Constructive Pell Equation & Matiyasevich Exponential Diophantine Identities

Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.ExponentialGraphAndBetaCoding` only — zero Mathlib,
zero `Classical.choice`, zero custom axioms, zero hardcoded paths).

Formally and constructively proves (`#print axioms ⊆ {propext, Quot.sound}`):
1. **Pell Recurrence (`pellX a n`, `pellY a n`) & Algebraic Structure**:
   - Simultaneous first-order recurrence `pellPair a n` (`x_{n+1} = a x_n + (a^2 - 1) y_n`,
     `y_{n+1} = x_n + a y_n`) and exact two-step recurrences (`pellX_two_step`, `pellY_two_step`).
   - Exact Pell invariant `pell_eq_one : pellX a n ^ 2 = (a ^ 2 - 1) * pellY a n ^ 2 + 1`.
   - Addition formulas (`pellX_add`, `pellY_add`), exact coprimality `pell_coprime`, strict
     monotonicity (`pellX_strictMono`, `pellY_strictMono`), and exponential growth sandwiches:
     `(2 * a - 1) ^ (n - 1) ≤ pellY a n ≤ (2 * a) ^ (n - 1)` (`n ≥ 1`),
     `a * (2 * a - 1) ^ (n - 1) ≤ pellX a n ≤ a * (2 * a) ^ (n - 1)` (`n ≥ 1`), and
     `a ^ n ≤ pellX a n ≤ (2 * a) ^ n`.
2. **Exact Divisibility, Congruence, Matiyasevich Stepping & Fermat Descent Uniqueness**:
   - `pellX_mod_congruence` (`x_n ≡ 1 (mod a - 1)`) and `pellY_mod_congruence` (`y_n ≡ n (mod a - 1)`).
   - `pellY_mul_dvd` (`m ∣ n → y_m ∣ y_n`) and exact iff `pellY_dvd_iff` (`y_m ∣ y_n ↔ m ∣ n`).
   - Matiyasevich stepping congruence (`pellX_mul_mod_sq`, `pellY_mul_mod_sq`),
     `pellY_sq_dvd : pellY a k ^ 2 ∣ pellY a (k * pellY a k)`, and exact iff
     `pellY_sq_dvd_iff : pellY a k ^ 2 ∣ pellY a (k * j) ↔ pellY a k ∣ j`.
   - Fermat descent completeness & uniqueness (`pell_uniqueness`): every `Nat` solution `(x, y)` of
     `x^2 = (a^2 - 1) * y^2 + 1` (`a ≥ 2`) equals `(pellX a n, pellY a n)` for a unique `n`.
3. **Pure-`β` Arithmetization Bridge & Zero-Axiom Kernel Witnesses (`by rfl`)**:
   - Direct link to `ExponentialGraphAndBetaCoding.iterBetaRel` (`pellPair_iterBetaRel`) and
     pure-`β` simultaneous relation `pellBetaRel_iff`.
   - Zero-axiom (`by rfl`) `√3` (`a = 2`: `x_n = 1, 2, 7, 26, 97`; `y_n = 0, 1, 4, 15, 56`) and
     `√8` (`a = 3`: `x_n = 1, 3, 17, 99`; `y_n = 0, 1, 6, 35`) kernel witnesses + `β`-coded traces.
-/

namespace ProtocolC.PellEquationAndDiophantineBounds

open ProtocolC.TargetCalculus
open ProtocolC.GodelBetaFunctionAndCRT
open ProtocolC.ExponentialGraphAndBetaCoding

/-! ## Section 1: Pell Recurrence, Invariant, Addition Formulas, Coprimality & Growth Bounds -/

/-- Simultaneous first-order Pell recurrence for parameter `a` (`d = a^2 - 1`):
    `(x_0, y_0) = (1, 0)`, `(x_{n+1}, y_{n+1}) = (a * x_n + (a^2 - 1) * y_n, x_n + a * y_n)`. -/
def pellPair (a : Nat) : Nat → Nat × Nat
  | 0 => (1, 0)
  | n + 1 =>
      let p := pellPair a n
      (a * p.1 + (a * a - 1) * p.2, p.1 + a * p.2)

/-- First coordinate `x_n(a)` of the `n`-th solution to `x^2 - (a^2 - 1) y^2 = 1`. -/
def pellX (a n : Nat) : Nat := (pellPair a n).1

/-- Second coordinate `y_n(a)` of the `n`-th solution to `x^2 - (a^2 - 1) y^2 = 1`. -/
def pellY (a n : Nat) : Nat := (pellPair a n).2

theorem pellX_zero (a : Nat) : pellX a 0 = 1 := rfl
theorem pellY_zero (a : Nat) : pellY a 0 = 0 := rfl

theorem pellX_succ (a n : Nat) :
    pellX a (n + 1) = a * pellX a n + (a * a - 1) * pellY a n := rfl

theorem pellY_succ (a n : Nat) :
    pellY a (n + 1) = pellX a n + a * pellY a n := rfl

theorem pellX_one (a : Nat) : pellX a 1 = a := by
  change a * 1 + (a * a - 1) * 0 = a
  rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]

theorem pellY_one (a : Nat) : pellY a 1 = 1 := by
  change 1 + a * 0 = 1
  rw [Nat.mul_zero, Nat.add_zero]

private theorem sq_eq_mul (n : Nat) : n ^ 2 = n * n := by
  rw [Nat.pow_succ, Nat.pow_one]

private theorem a_sq_eq_d_add_one {a : Nat} (ha : 1 ≤ a) : a * a = (a * a - 1) + 1 := by
  have hpos : 1 ≤ a * a := Nat.mul_pos ha ha
  exact (Nat.sub_add_cancel hpos).symm

/-- Exact two-step recurrence for `pellX`: `x_{n+2} + x_n = 2 * a * x_{n+1}` (`a ≥ 1`). -/
theorem pellX_two_step {a : Nat} (ha : 1 ≤ a) (n : Nat) :
    pellX a (n + 2) + pellX a n = 2 * a * pellX a (n + 1) := by
  let d := a * a - 1
  have had : a * a = d + 1 := a_sq_eq_d_add_one ha
  let x := pellX a n
  let y := pellY a n
  change (a * (a * x + d * y) + d * (x + a * y)) + x = 2 * a * (a * x + d * y)
  have h1 : a * (a * x + d * y) = a * a * x + a * d * y := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have h2 : d * (x + a * y) = d * x + a * d * y := by
    rw [Nat.mul_add, Nat.mul_left_comm, ← Nat.mul_assoc]
  have h3 : 2 * a * (a * x + d * y) = 2 * a * a * x + 2 * a * d * y := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [h1, h2, h3, had]
  have hx : ((d + 1) * x + d * x) + x = 2 * (d + 1) * x := by
    rw [Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hy : a * d * y + a * d * y = 2 * a * d * y := by
    rw [Nat.two_mul, Nat.add_mul, Nat.add_mul]
  have h2a : 2 * (d + 1) * x = 2 * a * a * x := by
    rw [Nat.mul_assoc 2 a a, had]
  omega

/-- Exact two-step recurrence for `pellY`: `y_{n+2} + y_n = 2 * a * y_{n+1}` (`a ≥ 1`). -/
theorem pellY_two_step {a : Nat} (ha : 1 ≤ a) (n : Nat) :
    pellY a (n + 2) + pellY a n = 2 * a * pellY a (n + 1) := by
  let d := a * a - 1
  have had : a * a = d + 1 := a_sq_eq_d_add_one ha
  let x := pellX a n
  let y := pellY a n
  change ((a * x + d * y) + a * (x + a * y)) + y = 2 * a * (x + a * y)
  have h1 : a * (x + a * y) = a * x + a * a * y := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
  have h2 : 2 * a * (x + a * y) = 2 * a * x + 2 * a * a * y := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
  rw [h1, h2, had]
  have hx : a * x + a * x = 2 * a * x := by rw [Nat.two_mul, Nat.add_mul]
  have hy : (d * y + (d + 1) * y) + y = 2 * (d + 1) * y := by
    rw [Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have h2a : 2 * (d + 1) * y = 2 * a * a * y := by
    rw [Nat.mul_assoc 2 a a, had]
  omega

/-- **Exact Pell Invariant (`pell_eq_one`)**:
    For every `a ≥ 1` and `n : Nat`, `pellX a n ^ 2 = (a ^ 2 - 1) * pellY a n ^ 2 + 1`. -/
theorem pell_eq_one {a : Nat} (ha : 1 ≤ a) (n : Nat) :
    pellX a n ^ 2 = (a ^ 2 - 1) * pellY a n ^ 2 + 1 := by
  rw [sq_eq_mul (pellX a n), sq_eq_mul (pellY a n), sq_eq_mul a]
  let d := a * a - 1
  have had : a * a = d + 1 := a_sq_eq_d_add_one ha
  induction n with
  | zero => rfl
  | succ k ih =>
    let x := pellX a k
    let y := pellY a k
    change (a * x + d * y) * (a * x + d * y) = d * ((x + a * y) * (x + a * y)) + 1
    have hlhs : (a * x + d * y) * (a * x + d * y) =
        (a * a) * (x * x) + 2 * a * d * x * y + d * d * (y * y) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have t1 : a * x * (a * x) = (a * a) * (x * x) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm x a x, ← Nat.mul_assoc]
      have t2 : a * x * (d * y) = a * d * x * y := by
        rw [Nat.mul_assoc, Nat.mul_left_comm x d y, ← Nat.mul_assoc, ← Nat.mul_assoc]
      have t3 : d * y * (a * x) = a * d * x * y := by
        rw [Nat.mul_comm (d * y) (a * x), t2]
      have t4 : d * y * (d * y) = d * d * (y * y) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm y d y, ← Nat.mul_assoc]
      rw [t1, t2, t3, t4]
      have h2 : a * d * x * y + a * d * x * y = 2 * a * d * x * y := by
        rw [Nat.two_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      omega
    have hrhs : d * ((x + a * y) * (x + a * y)) =
        d * (x * x) + 2 * a * d * x * y + d * (a * a) * (y * y) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have t2 : d * (x * (a * y)) = a * d * x * y := by ac_rfl
      have t3 : d * (a * y * x) = a * d * x * y := by ac_rfl
      have t4 : d * (a * y * (a * y)) = d * (a * a) * (y * y) := by ac_rfl
      rw [t2, t3, t4]
      have h2 : a * d * x * y + a * d * x * y = 2 * a * d * x * y := by
        rw [Nat.two_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      omega
    rw [hlhs, hrhs, had]
    have hx1 : (d + 1) * (x * x) = d * (x * x) + x * x := by
      rw [Nat.add_mul, Nat.one_mul]
    have hy1 : d * (d + 1) * (y * y) = d * d * (y * y) + d * (y * y) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    change x * x = d * (y * y) + 1 at ih
    rw [hx1, hy1, ih]
    omega

/-- **Simultaneous Addition Formulas (`pell_add`)**:
    `x_{m+n} = x_m x_n + (a^2 - 1) y_m y_n` and `y_{m+n} = x_m y_n + y_m x_n`. -/
theorem pell_add (a m n : Nat) :
    pellX a (m + n) = pellX a m * pellX a n + (a ^ 2 - 1) * pellY a m * pellY a n ∧
    pellY a (m + n) = pellX a m * pellY a n + pellY a m * pellX a n := by
  rw [sq_eq_mul a]
  let d := a * a - 1
  induction n with
  | zero =>
    change pellX a m = pellX a m * 1 + d * pellY a m * 0 ∧
           pellY a m = pellX a m * 0 + pellY a m * 1
    rw [Nat.mul_one, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨ihx, ihy⟩
    have hstepX : pellX a (m + (k + 1)) =
        a * pellX a (m + k) + d * pellY a (m + k) := rfl
    have hstepY : pellY a (m + (k + 1)) =
        pellX a (m + k) + a * pellY a (m + k) := rfl
    constructor
    · rw [hstepX, ihx, ihy, pellX_succ, pellY_succ]
      let xm := pellX a m; let ym := pellY a m
      let xk := pellX a k; let yk := pellY a k
      change a * (xm * xk + d * ym * yk) + d * (xm * yk + ym * xk) =
        xm * (a * xk + d * yk) + d * ym * (xk + a * yk)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have t1 : a * (xm * xk) = xm * (a * xk) := Nat.mul_left_comm a xm xk
      have t2 : a * (d * ym * yk) = d * ym * (a * yk) := by
        rw [Nat.mul_left_comm a (d * ym) yk, Nat.mul_assoc]
      have t3 : d * (xm * yk) = xm * (d * yk) := Nat.mul_left_comm d xm yk
      have t4 : d * (ym * xk) = d * ym * xk := (Nat.mul_assoc d ym xk).symm
      rw [t1, t2, t3, t4]
      omega
    · rw [hstepY, ihx, ihy, pellX_succ, pellY_succ]
      let xm := pellX a m; let ym := pellY a m
      let xk := pellX a k; let yk := pellY a k
      change (xm * xk + d * ym * yk) + a * (xm * yk + ym * xk) =
        xm * (xk + a * yk) + ym * (a * xk + d * yk)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have t1 : a * (xm * yk) = xm * (a * yk) := Nat.mul_left_comm a xm yk
      have t2 : a * (ym * xk) = ym * (a * xk) := Nat.mul_left_comm a ym xk
      have t3 : d * ym * yk = ym * (d * yk) := by
        rw [Nat.mul_comm d ym, Nat.mul_assoc]
      rw [t1, t2, t3]
      omega

theorem pellX_add (a m n : Nat) :
    pellX a (m + n) = pellX a m * pellX a n + (a ^ 2 - 1) * pellY a m * pellY a n :=
  (pell_add a m n).1

theorem pellY_add (a m n : Nat) :
    pellY a (m + n) = pellX a m * pellY a n + pellY a m * pellX a n :=
  (pell_add a m n).2

/-- **Exact Coprimality (`pell_coprime`)**: `NatCoprime (pellX a n) (pellY a n)` for all `a ≥ 1`. -/
theorem pell_coprime {a : Nat} (ha : 1 ≤ a) (n : Nat) :
    NatCoprime (pellX a n) (pellY a n) := by
  unfold NatCoprime
  let g := Nat.gcd (pellX a n) (pellY a n)
  have hgx : g ∣ pellX a n := Nat.gcd_dvd_left _ _
  have hgy : g ∣ pellY a n := Nat.gcd_dvd_right _ _
  have hgx2 : g ∣ pellX a n ^ 2 := by
    rw [sq_eq_mul]; exact Nat.dvd_trans hgx (Nat.dvd_mul_right _ _)
  have hgy2 : g ∣ (a ^ 2 - 1) * pellY a n ^ 2 := by
    rw [sq_eq_mul (pellY a n)]
    rcases hgy with ⟨q, hq⟩
    exact ⟨(a ^ 2 - 1) * (q * pellY a n), by rw [hq]; ac_rfl⟩
  have h1 : g ∣ 1 := by
    have heq : pellX a n ^ 2 - (a ^ 2 - 1) * pellY a n ^ 2 = 1 := by
      have hp := pell_eq_one ha n
      omega
    rw [← heq]
    exact Nat.dvd_sub hgx2 hgy2
  exact Nat.eq_one_of_dvd_one h1

/-! ### Positivity, Strict Monotonicity & Exponential Growth Sandwich -/

theorem pellX_pos {a : Nat} (ha : 1 ≤ a) (n : Nat) : 1 ≤ pellX a n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [pellX_succ]
    have : 1 * 1 ≤ a * pellX a k := Nat.mul_le_mul ha ih
    omega

theorem pellY_pos {a : Nat} (ha : 1 ≤ a) {n : Nat} (hn : 1 ≤ n) : 1 ≤ pellY a n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [pellY_succ]
    have hx := pellX_pos ha k
    omega

theorem pellY_lt_succ {a : Nat} (ha : 1 ≤ a) (n : Nat) : pellY a n < pellY a (n + 1) := by
  rw [pellY_succ]
  have hx := pellX_pos ha n
  have hmul : 1 * pellY a n ≤ a * pellY a n := Nat.mul_le_mul_right _ ha
  rw [Nat.one_mul] at hmul
  omega

theorem pellY_strictMono {a : Nat} (ha : 1 ≤ a) {m n : Nat} (h : m < n) :
    pellY a m < pellY a n := by
  induction h with
  | refl => exact pellY_lt_succ ha m
  | step _ ih => exact Nat.lt_trans ih (pellY_lt_succ ha _)

theorem pellY_mono {a : Nat} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) :
    pellY a m ≤ pellY a n := by
  cases Nat.eq_or_lt_of_le h with
  | inl heq => subst heq; exact Nat.le_refl _
  | inr hlt => exact Nat.le_of_lt (pellY_strictMono ha hlt)

theorem pellX_lt_succ {a : Nat} (ha : 2 ≤ a) (n : Nat) : pellX a n < pellX a (n + 1) := by
  rw [pellX_succ]
  have hx := pellX_pos (Nat.le_trans (by decide : 1 ≤ 2) ha) n
  have hmul : 2 * pellX a n ≤ a * pellX a n := Nat.mul_le_mul_right _ ha
  omega

theorem pellX_strictMono {a : Nat} (ha : 2 ≤ a) {m n : Nat} (h : m < n) :
    pellX a m < pellX a n := by
  induction h with
  | refl => exact pellX_lt_succ ha m
  | step _ ih => exact Nat.lt_trans ih (pellX_lt_succ ha _)

theorem pellX_mono {a : Nat} (ha : 2 ≤ a) {m n : Nat} (h : m ≤ n) :
    pellX a m ≤ pellX a n := by
  cases Nat.eq_or_lt_of_le h with
  | inl heq => subst heq; exact Nat.le_refl _
  | inr hlt => exact Nat.le_of_lt (pellX_strictMono ha hlt)

theorem pellY_lt_pellX {a : Nat} (ha : 2 ≤ a) (n : Nat) : pellY a n < pellX a n := by
  have hp := pell_eq_one (Nat.le_trans (by decide : 1 ≤ 2) ha) n
  have hd : 3 ≤ a * a - 1 := by
    have : 2 * 2 ≤ a * a := Nat.mul_le_mul ha ha
    omega
  have hsq : pellY a n * pellY a n < pellX a n * pellX a n := by
    rw [sq_eq_mul, sq_eq_mul, sq_eq_mul] at hp
    have hmul : 1 * (pellY a n * pellY a n) ≤ (a * a - 1) * (pellY a n * pellY a n) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at hmul
    omega
  cases Nat.lt_or_ge (pellY a n) (pellX a n) with
  | inl hlt => exact hlt
  | inr hge =>
    have : pellX a n * pellX a n ≤ pellY a n * pellY a n := Nat.mul_le_mul hge hge
    omega

/-- **Exact Exponential Growth Sandwich for `pellY` (`pellY_growth_sandwich`)**:
    For all `a ≥ 2` and `n ≥ 1`, `(2 * a - 1) ^ (n - 1) ≤ pellY a n ≤ (2 * a) ^ (n - 1)`. -/
theorem pellY_growth_sandwich {a : Nat} (ha : 2 ≤ a) {n : Nat} (hn : 1 ≤ n) :
    (2 * a - 1) ^ (n - 1) ≤ pellY a n ∧ pellY a n ≤ (2 * a) ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    change (2 * a - 1) ^ k ≤ pellY a (k + 1) ∧ pellY a (k + 1) ≤ (2 * a) ^ k
    induction k with
    | zero =>
      rw [Nat.pow_zero, Nat.pow_zero, pellY_one]
      exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
    | succ m ih =>
      have htwo := pellY_two_step (by omega : 1 ≤ a) m
      have hmono : pellY a m ≤ pellY a (m + 1) := pellY_mono (by omega) (Nat.le_succ m)
      have hlow_step : (2 * a - 1) * pellY a (m + 1) ≤ pellY a (m + 2) := by
        have h2a : (2 * a - 1) + 1 = 2 * a := by omega
        have hmul : (2 * a - 1) * pellY a (m + 1) + pellY a (m + 1) = 2 * a * pellY a (m + 1) := by
          conv => rhs; rw [← h2a]
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hhi_step : pellY a (m + 2) ≤ (2 * a) * pellY a (m + 1) := by omega
      constructor
      · have h1 : (2 * a - 1) * (2 * a - 1) ^ m ≤ (2 * a - 1) * pellY a (m + 1) :=
          Nat.mul_le_mul_left _ ih.1
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.le_trans h1 hlow_step
      · have h2 : (2 * a) * pellY a (m + 1) ≤ (2 * a) * (2 * a) ^ m :=
          Nat.mul_le_mul_left _ ih.2
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.le_trans hhi_step h2

/-- **Tight Exponential Growth Sandwich for `pellX` (`pellX_growth_sandwich_tight`)**:
    For all `a ≥ 2` and `n ≥ 1`, `a * (2 * a - 1) ^ (n - 1) ≤ pellX a n ≤ a * (2 * a) ^ (n - 1)`. -/
theorem pellX_growth_sandwich_tight {a : Nat} (ha : 2 ≤ a) {n : Nat} (hn : 1 ≤ n) :
    a * (2 * a - 1) ^ (n - 1) ≤ pellX a n ∧ pellX a n ≤ a * (2 * a) ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    change a * (2 * a - 1) ^ k ≤ pellX a (k + 1) ∧ pellX a (k + 1) ≤ a * (2 * a) ^ k
    induction k with
    | zero =>
      rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one, pellX_one]
      exact ⟨Nat.le_refl a, Nat.le_refl a⟩
    | succ m ih =>
      have htwo := pellX_two_step (by omega : 1 ≤ a) m
      have hmono : pellX a m ≤ pellX a (m + 1) := pellX_mono ha (Nat.le_succ m)
      have hlow_step : (2 * a - 1) * pellX a (m + 1) ≤ pellX a (m + 2) := by
        have h2a : (2 * a - 1) + 1 = 2 * a := by omega
        have hmul : (2 * a - 1) * pellX a (m + 1) + pellX a (m + 1) = 2 * a * pellX a (m + 1) := by
          conv => rhs; rw [← h2a]
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hhi_step : pellX a (m + 2) ≤ (2 * a) * pellX a (m + 1) := by omega
      constructor
      · have h1 : (2 * a - 1) * (a * (2 * a - 1) ^ m) ≤ (2 * a - 1) * pellX a (m + 1) :=
          Nat.mul_le_mul_left _ ih.1
        have heq : a * (2 * a - 1) ^ (m + 1) = (2 * a - 1) * (a * (2 * a - 1) ^ m) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [heq]
        exact Nat.le_trans h1 hlow_step
      · have h2 : (2 * a) * pellX a (m + 1) ≤ (2 * a) * (a * (2 * a) ^ m) :=
          Nat.mul_le_mul_left _ ih.2
        have heq : a * (2 * a) ^ (m + 1) = (2 * a) * (a * (2 * a) ^ m) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [heq]
        exact Nat.le_trans hhi_step h2

/-- **Global Exponential Growth Sandwich for `pellX` (`pellX_growth_sandwich`)**:
    For all `a ≥ 2` and all `n : Nat`, `a ^ n ≤ pellX a n ≤ (2 * a) ^ n`. -/
theorem pellX_growth_sandwich {a : Nat} (ha : 2 ≤ a) (n : Nat) :
    a ^ n ≤ pellX a n ∧ pellX a n ≤ (2 * a) ^ n := by
  cases n with
  | zero =>
    rw [Nat.pow_zero, Nat.pow_zero, pellX_zero]
    exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  | succ k =>
    have htight := pellX_growth_sandwich_tight ha (Nat.succ_pos k)
    change a * (2 * a - 1) ^ k ≤ pellX a (k + 1) ∧ pellX a (k + 1) ≤ a * (2 * a) ^ k at htight
    constructor
    · have hbase : a ≤ 2 * a - 1 := by omega
      have hpow : a ^ k ≤ (2 * a - 1) ^ k := Nat.pow_le_pow_left hbase k
      have hmul : a * a ^ k ≤ a * (2 * a - 1) ^ k := Nat.mul_le_mul_left a hpow
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.le_trans hmul htight.1
    · have hmul : a * (2 * a) ^ k ≤ (2 * a) * (2 * a) ^ k :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.le_trans htight.2 hmul

/-! ## Section 2: Congruences, Exact Divisibility, Matiyasevich Stepping & Fermat Descent -/

/-- Simultaneous congruence modulo `a - 1`: `x_n ≡ 1 (mod a - 1)` and `y_n ≡ n (mod a - 1)`. -/
theorem pell_mod_congruence {a : Nat} (ha : 2 ≤ a) (n : Nat) :
    pellX a n % (a - 1) = 1 % (a - 1) ∧ pellY a n % (a - 1) = n % (a - 1) := by
  let m := a - 1
  have ha_eq : a = m + 1 := by omega
  have hd_eq : a * a - 1 = m * (a + 1) := by
    have h1 : (m + 1) * (m + 1) = m * (m + 2) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add m m 2,
          Nat.one_mul, Nat.mul_one, Nat.mul_two]
      omega
    have h2 : a + 1 = m + 2 := by omega
    rw [h2, ha_eq, h1]
    omega
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨ihx, ihy⟩
    constructor
    · rw [pellX_succ, hd_eq]
      have h1 : (m * (a + 1) * pellY a k) % m = 0 := by
        rw [Nat.mul_assoc, Nat.mul_mod_right]
      calc
        (a * pellX a k + m * (a + 1) * pellY a k) % m
            = ((a * pellX a k) % m + (m * (a + 1) * pellY a k) % m) % m := Nat.add_mod _ _ _
        _   = ((a * pellX a k) % m + 0) % m := by rw [h1]
        _   = (a * pellX a k) % m := by rw [Nat.add_zero, Nat.mod_mod]
        _   = ((a % m) * (pellX a k % m)) % m := Nat.mul_mod _ _ _
        _   = (((m + 1) % m) * (1 % m)) % m := by rw [← ha_eq, ihx]
        _   = ((1 % m) * (1 % m)) % m := by rw [Nat.add_mod_left]
        _   = (1 * 1) % m := (Nat.mul_mod 1 1 m).symm
        _   = 1 % m := by rw [Nat.mul_one]
    · rw [pellY_succ]
      calc
        (pellX a k + a * pellY a k) % m
            = (pellX a k % m + (a * pellY a k) % m) % m := Nat.add_mod _ _ _
        _   = (1 % m + ((a % m) * (pellY a k % m)) % m) % m := by rw [ihx, Nat.mul_mod]
        _   = (1 % m + (((m + 1) % m) * (k % m)) % m) % m := by rw [← ha_eq, ihy]
        _   = (1 % m + ((1 % m) * (k % m)) % m) % m := by rw [Nat.add_mod_left]
        _   = (1 % m + (1 * k) % m) % m := by rw [← Nat.mul_mod]
        _   = (1 % m + k % m) % m := by rw [Nat.one_mul]
        _   = (1 + k) % m := (Nat.add_mod 1 k m).symm
        _   = (k + 1) % m := by rw [Nat.add_comm]

/-- **`pellY` Congruence Modulo `a - 1` (`pellY_mod_congruence`)**: `y_n(a) ≡ n (mod a - 1)`. -/
theorem pellY_mod_congruence {a : Nat} (ha : 2 ≤ a) (n : Nat) :
    pellY a n % (a - 1) = n % (a - 1) :=
  (pell_mod_congruence ha n).2

/-- **`pellX` Congruence Modulo `a - 1` (`pellX_mod_congruence`)**: `x_n(a) ≡ 1 (mod a - 1)`. -/
theorem pellX_mod_congruence {a : Nat} (ha : 2 ≤ a) (n : Nat) :
    pellX a n % (a - 1) = 1 % (a - 1) :=
  (pell_mod_congruence ha n).1

/-- **Forward Divisibility (`pellY_mul_dvd`)**: `m ∣ n → pellY a m ∣ pellY a n`. -/
theorem pellY_mul_dvd (a : Nat) {m n : Nat} (h : m ∣ n) : pellY a m ∣ pellY a n := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero =>
    rw [Nat.mul_zero, pellY_zero]
    exact Nat.dvd_zero _
  | succ j ih =>
    rw [Nat.mul_succ, pellY_add]
    exact Nat.dvd_add
      (Nat.dvd_mul_left _ _)
      (Nat.dvd_trans ih (Nat.dvd_mul_right _ _))

/-- Helper: if `d ∣ b` and `NatCoprime a b`, then `NatCoprime d a`. -/
private theorem natCoprime_of_dvd_right {a b d : Nat} (hcop : NatCoprime a b) (hd : d ∣ b) :
    NatCoprime d a := by
  unfold NatCoprime at hcop ⊢
  let g := Nat.gcd d a
  have hga : g ∣ a := Nat.gcd_dvd_right d a
  have hgb : g ∣ b := Nat.dvd_trans (Nat.gcd_dvd_left d a) hd
  have hg1 : g ∣ Nat.gcd a b := Nat.dvd_gcd hga hgb
  rw [hcop] at hg1
  exact Nat.eq_one_of_dvd_one hg1

/-- **Exact Divisibility Equivalence (`pellY_dvd_iff`)**:
    For `a ≥ 2` and `m ≥ 1`, `pellY a m ∣ pellY a n ↔ m ∣ n`. -/
theorem pellY_dvd_iff {a : Nat} (ha : 2 ≤ a) {m : Nat} (hm : 1 ≤ m) (n : Nat) :
    pellY a m ∣ pellY a n ↔ m ∣ n := by
  constructor
  · intro hdvd
    have hdiv : m * (n / m) + n % m = n := Nat.div_add_mod n m
    have hadd : pellY a n =
        pellX a (m * (n / m)) * pellY a (n % m) +
        pellY a (m * (n / m)) * pellX a (n % m) := by
      conv => lhs; rw [← hdiv]
      exact pellY_add a (m * (n / m)) (n % m)
    have hmq_dvd : pellY a m ∣ pellY a (m * (n / m)) :=
      pellY_mul_dvd a ⟨n / m, rfl⟩
    have hterm2 : pellY a m ∣ pellY a (m * (n / m)) * pellX a (n % m) :=
      Nat.dvd_trans hmq_dvd (Nat.dvd_mul_right _ _)
    have hterm1 : pellY a m ∣ pellX a (m * (n / m)) * pellY a (n % m) := by
      have hsub : pellY a n - pellY a (m * (n / m)) * pellX a (n % m) =
          pellX a (m * (n / m)) * pellY a (n % m) := by omega
      rw [← hsub]
      exact Nat.dvd_sub hdvd hterm2
    have hcop_mx : NatCoprime (pellY a m) (pellX a (m * (n / m))) :=
      natCoprime_of_dvd_right (pell_coprime (by omega) (m * (n / m))) hmq_dvd
    have hr_dvd : pellY a m ∣ pellY a (n % m) :=
      natCoprime_dvd_of_dvd_mul_left hcop_mx hterm1
    have hr_lt : n % m < m := Nat.mod_lt n hm
    have hyr_lt : pellY a (n % m) < pellY a m := pellY_strictMono (by omega) hr_lt
    rcases hr_dvd with ⟨q, hq⟩
    have hyr_zero : pellY a (n % m) = 0 := by
      cases q with
      | zero => rw [Nat.mul_zero] at hq; exact hq
      | succ q' =>
        have hge : pellY a m ≤ pellY a m * (q' + 1) := by
          rw [Nat.mul_succ]; omega
        omega
    have hr_zero : n % m = 0 := by
      cases hr : n % m with
      | zero => rfl
      | succ r' =>
        have hpos : 1 ≤ pellY a (r' + 1) := pellY_pos (by omega) (Nat.succ_pos r')
        rw [hr] at hyr_zero
        omega
    exact Nat.dvd_of_mod_eq_zero hr_zero
  · exact pellY_mul_dvd a

/-! ### Matiyasevich Stepping Lemma (`pellY_sq_dvd` & `pellY_sq_dvd_iff`) -/

/-- Helper: `y_k ^ 2` divides `y_{k * j} * y_k`. -/
private theorem pellY_sq_dvd_mul (a k j : Nat) :
    pellY a k ^ 2 ∣ pellY a (k * j) * pellY a k := by
  rcases pellY_mul_dvd a (m := k) (n := k * j) ⟨j, rfl⟩ with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [sq_eq_mul, hq, Nat.mul_right_comm]

/-- **Matiyasevich `pellX` Power Congruence (`pellX_mul_mod_sq`)**:
    `pellX a (k * j) ≡ pellX a k ^ j (mod pellY a k ^ 2)`. -/
theorem pellX_mul_mod_sq (a k j : Nat) :
    pellX a (k * j) % (pellY a k ^ 2) = (pellX a k ^ j) % (pellY a k ^ 2) := by
  let M := pellY a k ^ 2
  induction j with
  | zero => rw [Nat.mul_zero, Nat.pow_zero, pellX_zero]
  | succ m ih =>
    rw [Nat.mul_succ, pellX_add, Nat.pow_succ]
    have hdvd : M ∣ (a ^ 2 - 1) * pellY a (k * m) * pellY a k := by
      rcases pellY_sq_dvd_mul a k m with ⟨q, hq⟩
      refine ⟨(a ^ 2 - 1) * q, ?_⟩
      rw [Nat.mul_assoc (a ^ 2 - 1), hq, Nat.mul_left_comm]
    have hzero : ((a ^ 2 - 1) * pellY a (k * m) * pellY a k) % M = 0 :=
      Nat.mod_eq_zero_of_dvd hdvd
    calc
      (pellX a (k * m) * pellX a k + (a ^ 2 - 1) * pellY a (k * m) * pellY a k) % M
          = ((pellX a (k * m) * pellX a k) % M +
              ((a ^ 2 - 1) * pellY a (k * m) * pellY a k) % M) % M := Nat.add_mod _ _ _
      _   = ((pellX a (k * m) * pellX a k) % M + 0) % M := by rw [hzero]
      _   = (pellX a (k * m) * pellX a k) % M := by rw [Nat.add_zero, Nat.mod_mod]
      _   = ((pellX a (k * m) % M) * (pellX a k % M)) % M := Nat.mul_mod _ _ _
      _   = ((pellX a k ^ m % M) * (pellX a k % M)) % M := by rw [ih]
      _   = (pellX a k ^ m * pellX a k) % M := (Nat.mul_mod _ _ _).symm

/-- **Matiyasevich `pellY` Stepping Congruence (`pellY_mul_mod_sq`)**:
    `pellY a (k * (j + 1)) ≡ (j + 1) * pellX a k ^ j * pellY a k (mod pellY a k ^ 2)`. -/
theorem pellY_mul_mod_sq (a k j : Nat) :
    pellY a (k * (j + 1)) % (pellY a k ^ 2) =
      ((j + 1) * pellX a k ^ j * pellY a k) % (pellY a k ^ 2) := by
  let M := pellY a k ^ 2
  induction j with
  | zero =>
    rw [Nat.mul_one, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
  | succ m ih =>
    have hmul_step : k * (m + 1 + 1) = k * (m + 1) + k := Nat.mul_succ k (m + 1)
    rw [hmul_step, pellY_add]
    have hxmod : pellX a (k * (m + 1)) % M = pellX a k ^ (m + 1) % M :=
      pellX_mul_mod_sq a k (m + 1)
    have hterm1 : (pellX a (k * (m + 1)) * pellY a k) % M =
        (pellX a k ^ (m + 1) * pellY a k) % M := by
      rw [Nat.mul_mod, hxmod, ← Nat.mul_mod]
    have hterm2 : (pellY a (k * (m + 1)) * pellX a k) % M =
        ((m + 1) * pellX a k ^ (m + 1) * pellY a k) % M := by
      calc
        (pellY a (k * (m + 1)) * pellX a k) % M
            = ((pellY a (k * (m + 1)) % M) * (pellX a k % M)) % M := Nat.mul_mod _ _ _
        _   = ((((m + 1) * pellX a k ^ m * pellY a k) % M) * (pellX a k % M)) % M := by rw [ih]
        _   = ((m + 1) * pellX a k ^ m * pellY a k * pellX a k) % M := (Nat.mul_mod _ _ _).symm
        _   = ((m + 1) * pellX a k ^ (m + 1) * pellY a k) % M := by
              have heq : (m + 1) * pellX a k ^ m * pellY a k * pellX a k =
                  (m + 1) * pellX a k ^ (m + 1) * pellY a k := by
                rw [Nat.pow_succ, Nat.mul_assoc ((m + 1) * pellX a k ^ m),
                    Nat.mul_comm (pellY a k) (pellX a k),
                    ← Nat.mul_assoc ((m + 1) * pellX a k ^ m),
                    Nat.mul_assoc (m + 1) (pellX a k ^ m) (pellX a k)]
              rw [heq]
    calc
      (pellX a (k * (m + 1)) * pellY a k + pellY a (k * (m + 1)) * pellX a k) % M
          = ((pellX a (k * (m + 1)) * pellY a k) % M +
              (pellY a (k * (m + 1)) * pellX a k) % M) % M := Nat.add_mod _ _ _
      _   = ((pellX a k ^ (m + 1) * pellY a k) % M +
              ((m + 1) * pellX a k ^ (m + 1) * pellY a k) % M) % M := by rw [hterm1, hterm2]
      _   = (pellX a k ^ (m + 1) * pellY a k +
              (m + 1) * pellX a k ^ (m + 1) * pellY a k) % M := (Nat.add_mod _ _ _).symm
      _   = ((m + 1 + 1) * pellX a k ^ (m + 1) * pellY a k) % M := by
            have heq : pellX a k ^ (m + 1) * pellY a k +
                (m + 1) * pellX a k ^ (m + 1) * pellY a k =
                (m + 1 + 1) * pellX a k ^ (m + 1) * pellY a k := by
              rw [Nat.add_mul (m + 1) 1 (pellX a k ^ (m + 1)), Nat.one_mul,
                  Nat.add_mul ((m + 1) * pellX a k ^ (m + 1)), Nat.add_comm]
            rw [heq]

/-- **Classic Matiyasevich Stepping Lemma (`pellY_sq_dvd`)**:
    For all `a ≥ 1` and `k : Nat`, `pellY a k ^ 2 ∣ pellY a (k * pellY a k)`. -/
theorem pellY_sq_dvd {a : Nat} (ha : 1 ≤ a) (k : Nat) :
    pellY a k ^ 2 ∣ pellY a (k * pellY a k) := by
  cases k with
  | zero =>
    rw [pellY_zero, Nat.mul_zero]
    exact Nat.dvd_zero _
  | succ k' =>
    have hy_pos : 1 ≤ pellY a (k' + 1) := pellY_pos ha (Nat.succ_pos k')
    let j := pellY a (k' + 1) - 1
    have hj : j + 1 = pellY a (k' + 1) := Nat.sub_add_cancel hy_pos
    have hmod := pellY_mul_mod_sq a (k' + 1) j
    rw [hj] at hmod
    have hzero : (pellY a (k' + 1) * pellX a (k' + 1) ^ j * pellY a (k' + 1)) %
        (pellY a (k' + 1) ^ 2) = 0 := by
      have heq : pellY a (k' + 1) * pellX a (k' + 1) ^ j * pellY a (k' + 1) =
          pellY a (k' + 1) ^ 2 * pellX a (k' + 1) ^ j := by
        rw [sq_eq_mul, Nat.mul_right_comm]
      rw [heq, Nat.mul_mod_right]
    rw [hzero] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod

private theorem natCoprime_pow_right {a b : Nat} (h : NatCoprime a b) (k : Nat) :
    NatCoprime a (b ^ k) := by
  induction k with
  | zero => exact natCoprime_one_right a
  | succ m ih =>
    rw [Nat.pow_succ]
    exact natCoprime_mul_right ih h

/-- **Exact Matiyasevich Stepping Equivalence (`pellY_sq_dvd_iff`)**:
    For `a ≥ 1` and `k ≥ 1`, `pellY a k ^ 2 ∣ pellY a (k * j) ↔ pellY a k ∣ j`. -/
theorem pellY_sq_dvd_iff {a : Nat} (ha : 1 ≤ a) {k : Nat} (hk : 1 ≤ k) (j : Nat) :
    pellY a k ^ 2 ∣ pellY a (k * j) ↔ pellY a k ∣ j := by
  have hy_pos : 0 < pellY a k := pellY_pos ha hk
  cases j with
  | zero =>
    rw [Nat.mul_zero, pellY_zero]
    exact ⟨fun _ => Nat.dvd_zero _, fun _ => Nat.dvd_zero _⟩
  | succ j' =>
    have hmod := pellY_mul_mod_sq a k j'
    constructor
    · intro hdvd
      have h0 : pellY a (k * (j' + 1)) % (pellY a k ^ 2) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [h0] at hmod
      have hdvd_rhs : pellY a k ^ 2 ∣ (j' + 1) * pellX a k ^ j' * pellY a k :=
        Nat.dvd_of_mod_eq_zero hmod.symm
      rcases hdvd_rhs with ⟨q, hq⟩
      rw [sq_eq_mul] at hq
      have hcancel : (j' + 1) * pellX a k ^ j' = pellY a k * q := by
        have h1 : (j' + 1) * pellX a k ^ j' * pellY a k = (pellY a k * q) * pellY a k := by
          rw [hq, Nat.mul_right_comm]
        exact Nat.eq_of_mul_eq_mul_right hy_pos h1
      have hdvd_prod : pellY a k ∣ (j' + 1) * pellX a k ^ j' := ⟨q, hcancel⟩
      have hcop : NatCoprime (pellY a k) (pellX a k ^ j') :=
        natCoprime_pow_right (natCoprime_comm (pell_coprime ha k)) j'
      exact natCoprime_dvd_of_dvd_mul_right hcop hdvd_prod
    · intro hdvd
      rcases hdvd with ⟨q, hq⟩
      have hzero : ((j' + 1) * pellX a k ^ j' * pellY a k) % (pellY a k ^ 2) = 0 := by
        have heq : (j' + 1) * pellX a k ^ j' * pellY a k =
            pellY a k ^ 2 * (q * pellX a k ^ j') := by
          rw [hq, sq_eq_mul]
          rw [Nat.mul_assoc (pellY a k) q _, Nat.mul_right_comm (pellY a k) _ (pellY a k),
              Nat.mul_assoc (pellY a k) (pellY a k) _]
        rw [heq, Nat.mul_mod_right]
      rw [hzero] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod

/-! ### Fermat Descent Completeness & Uniqueness (`pell_uniqueness`) -/

private theorem nat_lt_of_sq_lt {u v : Nat} (h : u * u < v * v) : u < v := by
  cases Nat.lt_or_ge u v with
  | inl hlt => exact hlt
  | inr hge =>
    have : v * v ≤ u * u := Nat.mul_le_mul hge hge
    omega

private theorem nat_le_of_sq_le {u v : Nat} (h : u * u ≤ v * v) : u ≤ v := by
  cases Nat.lt_or_ge v u with
  | inr hle => exact hle
  | inl hgt =>
    have : v * v < u * u := Nat.mul_lt_mul'' hgt hgt
    omega

/-- **Constructive Fermat Descent Uniqueness (`pell_uniqueness`)**:
    For every `a ≥ 2`, every `Nat` solution `(x, y)` of `x ^ 2 = (a ^ 2 - 1) * y ^ 2 + 1`
    equals `(pellX a n, pellY a n)` for a **unique** `n : Nat`. -/
theorem pell_uniqueness {a : Nat} (ha : 2 ≤ a) (x y : Nat)
    (hsol : x ^ 2 = (a ^ 2 - 1) * y ^ 2 + 1) :
    ∃ n : Nat, (x = pellX a n ∧ y = pellY a n) ∧
      ∀ m : Nat, x = pellX a m → y = pellY a m → m = n := by
  let d := a * a - 1
  have had : a * a = d + 1 := a_sq_eq_d_add_one (by omega)
  have hex : ∀ y x : Nat, x ^ 2 = (a ^ 2 - 1) * y ^ 2 + 1 →
      ∃ n : Nat, x = pellX a n ∧ y = pellY a n := by
    intro y
    exact Nat.strongRecOn y fun y ih x hs => by
      rw [sq_eq_mul x, sq_eq_mul y, sq_eq_mul a] at hs
      cases y with
      | zero =>
        rw [Nat.mul_zero, Nat.zero_add] at hs
        have hx1 : x = 1 := by
          cases x with
          | zero => cases hs
          | succ x' =>
            cases x' with
            | zero => rfl
            | succ x'' =>
              have hge2 : 2 ≤ x'' + 1 + 1 := by omega
              have : 2 * 2 ≤ (x'' + 1 + 1) * (x'' + 1 + 1) := Nat.mul_le_mul hge2 hge2
              omega
        exact ⟨0, hx1, rfl⟩
      | succ y0 =>
        let yv := y0 + 1
        have hy_pos : 1 ≤ yv := Nat.succ_pos y0
        change x * x = d * (yv * yv) + 1 at hs
        -- Step 1: `x ≤ a * yv`
        have hx_le_ay : x ≤ a * yv := by
          apply nat_le_of_sq_le
          have h1 : (a * yv) * (a * yv) = (a * a) * (yv * yv) := by ac_rfl
          have h2 : 1 ≤ yv * yv := Nat.mul_pos hy_pos hy_pos
          rw [h1, had, Nat.add_mul, Nat.one_mul]
          omega
        -- Step 2: `(a - 1) * yv < x`, hence `y' := a * yv - x < yv`
        have hay_sub_lt : (a - 1) * yv < x := by
          apply nat_lt_of_sq_lt
          have h1 : ((a - 1) * yv) * ((a - 1) * yv) = ((a - 1) * (a - 1)) * (yv * yv) := by ac_rfl
          have ha_lt : (a - 1) * (a - 1) < d := by
            have ha1 : (a - 1) + 1 = a := by omega
            have hsq : a * a = (a - 1) * (a - 1) + 2 * (a - 1) + 1 := by
              conv => lhs; rw [← ha1]
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.two_mul]
              omega
            omega
          have hmul : (a - 1) * (a - 1) * (yv * yv) < d * (yv * yv) :=
            Nat.mul_lt_mul_of_pos_right ha_lt (Nat.mul_pos hy_pos hy_pos)
          rw [h1]
          omega
        -- Step 3: `d * yv ≤ a * x`
        have hdy_le_ax : d * yv ≤ a * x := by
          apply nat_le_of_sq_le
          have h1 : (d * yv) * (d * yv) = d * d * (yv * yv) := by ac_rfl
          have h2 : (a * x) * (a * x) = (a * a) * (x * x) := by ac_rfl
          rw [h1, h2, hs, had, Nat.mul_add (d + 1), Nat.add_mul d 1, Nat.one_mul,
              Nat.mul_assoc d d (yv * yv)]
          omega
        let x' := a * x - d * yv
        let y' := a * yv - x
        have hy'_lt : y' < yv := by
          have h1 : (a - 1) + 1 = a := by omega
          have h2 : (a - 1) * yv + yv = a * yv := by
            conv => rhs; rw [← h1]
            rw [Nat.add_mul, Nat.one_mul]
          omega
        -- Step 4: Forward recovery `(x, yv) = (a * x' + d * y', x' + a * y')`
        have hx_rec : a * x' + d * y' = x := by
          have h1 : a * (a * x - d * yv) = a * a * x - a * d * yv := by
            rw [Nat.mul_sub, Nat.mul_assoc, Nat.mul_assoc]
          have h2 : d * (a * yv - x) = a * d * yv - d * x := by
            rw [Nat.mul_sub, Nat.mul_left_comm d a yv, Nat.mul_assoc]
          have hle1 : a * d * yv ≤ a * a * x := by
            have : a * (d * yv) ≤ a * (a * x) := Nat.mul_le_mul_left a hdy_le_ax
            rw [← Nat.mul_assoc, ← Nat.mul_assoc] at this
            exact this
          have hle2 : d * x ≤ a * d * yv := by
            have : d * x ≤ d * (a * yv) := Nat.mul_le_mul_left d hx_le_ay
            rw [Nat.mul_left_comm] at this
            rw [Nat.mul_assoc]
            exact this
          have hdiff : (a * a * x - a * d * yv) + (a * d * yv - d * x) = a * a * x - d * x := by
            omega
          have hax : a * a * x = d * x + x := by rw [had, Nat.add_mul, Nat.one_mul]
          change a * (a * x - d * yv) + d * (a * yv - x) = x
          rw [h1, h2, hdiff, hax]
          omega
        have hy_rec : x' + a * y' = yv := by
          have h1 : a * (a * yv - x) = a * a * yv - a * x := by
            rw [Nat.mul_sub, Nat.mul_assoc]
          have hle1 : a * x ≤ a * a * yv := by
            have : a * x ≤ a * (a * yv) := Nat.mul_le_mul_left a hx_le_ay
            rw [← Nat.mul_assoc] at this
            exact this
          have hdiff : (a * x - d * yv) + (a * a * yv - a * x) = a * a * yv - d * yv := by
            omega
          have hay : a * a * yv = d * yv + yv := by rw [had, Nat.add_mul, Nat.one_mul]
          change (a * x - d * yv) + a * (a * yv - x) = yv
          rw [h1, hdiff, hay]
          omega
        -- Step 5: Verify `x' ^ 2 = (a ^ 2 - 1) * y' ^ 2 + 1` via `Int` algebra (zero underflow)
        have hsol' : x' ^ 2 = (a ^ 2 - 1) * y' ^ 2 + 1 := by
          rw [sq_eq_mul x', sq_eq_mul y', sq_eq_mul a]
          have hxi : (x' : Int) = (a : Int) * (x : Int) - (d : Int) * (yv : Int) := by
            have h := Int.ofNat_sub hdy_le_ax
            simpa only [x', Int.natCast_mul] using h
          have hyi : (y' : Int) = (a : Int) * (yv : Int) - (x : Int) := by
            have h := Int.ofNat_sub hx_le_ay
            simpa only [y', Int.natCast_mul] using h
          have hsi : (x : Int) * (x : Int) = (d : Int) * ((yv : Int) * (yv : Int)) + 1 := by
            have := congrArg (fun n : Nat => (n : Int)) hs
            simpa only [Int.natCast_add, Int.natCast_mul] using this
          have hdi : (a : Int) * (a : Int) = (d : Int) + 1 := by
            have := congrArg (fun n : Nat => (n : Int)) had
            simpa only [Int.natCast_add, Int.natCast_mul] using this
          have hEqI : (x' : Int) * (x' : Int) = (d : Int) * ((y' : Int) * (y' : Int)) + 1 := by
            rw [hxi, hyi]
            let X : Int := x; let Y : Int := yv; let A : Int := a; let D : Int := d
            change X * X = D * (Y * Y) + 1 at hsi
            change A * A = D + 1 at hdi
            have hL : (A * X - D * Y) * (A * X - D * Y) =
                (A * A) * (X * X) - 2 * A * D * X * Y + D * D * (Y * Y) := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
              have t1 : A * X * (A * X) = (A * A) * (X * X) := by ac_rfl
              have t2 : A * X * (D * Y) = A * D * X * Y := by ac_rfl
              have t3 : D * Y * (A * X) = A * D * X * Y := by ac_rfl
              have t4 : D * Y * (D * Y) = D * D * (Y * Y) := by ac_rfl
              rw [t1, t2, t3, t4]
              have h2 : A * D * X * Y + A * D * X * Y = 2 * A * D * X * Y := by
                rw [Int.two_mul, Int.add_mul, Int.add_mul, Int.add_mul]
              rw [← h2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
                  Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.neg_add]
              ac_rfl
            have hR : D * ((A * Y - X) * (A * Y - X)) =
                D * (A * A) * (Y * Y) - 2 * A * D * X * Y + D * (X * X) := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
              have t1 : D * (A * Y * (A * Y)) = D * (A * A) * (Y * Y) := by ac_rfl
              have t2 : D * (A * Y * X) = A * D * X * Y := by ac_rfl
              have t3 : D * (X * (A * Y)) = A * D * X * Y := by ac_rfl
              rw [t1, t2, t3]
              have h2 : A * D * X * Y + A * D * X * Y = 2 * A * D * X * Y := by
                rw [Int.two_mul, Int.add_mul, Int.add_mul, Int.add_mul]
              rw [← h2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
                  Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.neg_add]
              ac_rfl
            change (A * X - D * Y) * (A * X - D * Y) = D * ((A * Y - X) * (A * Y - X)) + 1
            rw [hL, hR, hdi]
            have hx1 : (D + 1) * (X * X) = D * (X * X) + X * X := by
              rw [Int.add_mul, Int.one_mul]
            have hy1 : D * (D + 1) * (Y * Y) = D * D * (Y * Y) + D * (Y * Y) := by
              rw [Int.mul_add, Int.mul_one, Int.add_mul]
            rw [hx1, hy1, hsi, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
            ac_rfl
          have hNat : ((x' * x' : Nat) : Int) = ((d * (y' * y') + 1 : Nat) : Int) := by
            simpa only [Int.natCast_add, Int.natCast_mul] using hEqI
          exact Int.ofNat.inj hNat
        -- Step 6: Apply strong IH to `(x', y')` with `y' < yv`
        rcases ih y' hy'_lt x' hsol' with ⟨k, hkx', hky'⟩
        refine ⟨k + 1, ?_, ?_⟩
        · rw [pellX_succ, ← hkx', ← hky']
          exact hx_rec.symm
        · rw [pellY_succ, ← hkx', ← hky']
          exact hy_rec.symm
  rcases hex y x hsol with ⟨n, hxn, hyn⟩
  refine ⟨n, ⟨hxn, hyn⟩, ?_⟩
  intro m _ hym
  have hy_eq : pellY a m = pellY a n := hym.symm.trans hyn
  cases Nat.lt_trichotomy m n with
  | inl hlt =>
    have hlt' := pellY_strictMono (Nat.le_trans (by decide : 1 ≤ 2) ha) hlt
    rw [hy_eq] at hlt'
    exact False.elim (Nat.lt_irrefl _ hlt')
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt =>
      have hgt' := pellY_strictMono (Nat.le_trans (by decide : 1 ≤ 2) ha) hgt
      rw [hy_eq] at hgt'
      exact False.elim (Nat.lt_irrefl _ hgt')

/-! ## Section 3: Pure-`β` Arithmetization Bridge & Zero-Axiom Kernel Witnesses -/

/-- Packed single-step Pell transition on base-`B` encoded pairs `x * B + y`. -/
def pellStepEncoded (a B _ code : Nat) : Nat :=
  let x := code / B
  let y := code % B
  (a * x + (a * a - 1) * y) * B + (x + a * y)

private theorem iterNat_pellEncoded_eq {a B n : Nat} (ha : 2 ≤ a) (hB : pellX a n < B) :
    ∀ k : Nat, k ≤ n →
      (Nat.rec B (pellStepEncoded a B) k : Nat) = pellX a k * B + pellY a k := by
  intro k
  induction k with
  | zero =>
    intro _
    change B = 1 * B + 0
    rw [Nat.one_mul, Nat.add_zero]
  | succ m ih =>
    intro hm
    have hm_lt : m < n := Nat.lt_of_succ_le hm
    have hprev := ih (Nat.le_of_lt hm_lt)
    have hxm_lt : pellX a m < B := Nat.lt_of_le_of_lt (pellX_mono ha (Nat.le_of_lt hm_lt)) hB
    have hym_lt : pellY a m < B := Nat.lt_trans (pellY_lt_pellX ha m) hxm_lt
    have hB_pos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hxm_lt
    change pellStepEncoded a B m (Nat.rec B (pellStepEncoded a B) m) =
      pellX a (m + 1) * B + pellY a (m + 1)
    rw [hprev]
    unfold pellStepEncoded
    have hdiv : (pellX a m * B + pellY a m) / B = pellX a m := by
      rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hym_lt, Nat.add_zero]
    have hmod : (pellX a m * B + pellY a m) % B = pellY a m := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hym_lt]
    rw [hdiv, hmod]
    rfl

/-- **Direct Link to `ExponentialGraphAndBetaCoding.iterBetaRel` (`pellPair_iterBetaRel`)**:
    For every `a ≥ 2` and `n : Nat`, setting `B := (2 * a) ^ n + 1`, the packed Pell pair
    `pellX a n * B + pellY a n` is constructively `β`-coded via `iterBetaRel`. -/
theorem pellPair_iterBetaRel {a : Nat} (ha : 2 ≤ a) (n : Nat) :
    let B := (2 * a) ^ n + 1
    iterBetaRel (pellStepEncoded a B) B n (pellX a n * B + pellY a n) := by
  let B := (2 * a) ^ n + 1
  have hB : pellX a n < B := Nat.lt_succ_of_le (pellX_growth_sandwich ha n).2
  rw [iterBetaRel_iff]
  exact iterNat_pellEncoded_eq ha hB n (Nat.le_refl n)

/-- Pure-`β` simultaneous Pell relation (using ONLY `TargetIFormula.betaRel`, `+`, `*`). -/
def pellBetaRel (a n x y : Nat) : Prop :=
  ∃ cx dx cy dy : Nat,
    betaDecode cx dx 0 1 ∧ betaDecode cy dy 0 0 ∧
    (∀ i : Nat, i < n →
      ∃ u v : Nat,
        betaDecode cx dx i u ∧ betaDecode cy dy i v ∧
        betaDecode cx dx (i + 1) (a * u + (a * a - 1) * v) ∧
        betaDecode cy dy (i + 1) (u + a * v)) ∧
    betaDecode cx dx n x ∧ betaDecode cy dy n y

/-- **Exact Pure-`β` Arithmetization of Pell Solutions (`pellBetaRel_iff`)**:
    `pellBetaRel a n x y ↔ pellX a n = x ∧ pellY a n = y`. -/
theorem pellBetaRel_iff (a n x y : Nat) :
    pellBetaRel a n x y ↔ pellX a n = x ∧ pellY a n = y := by
  constructor
  · rintro ⟨cx, dx, cy, dy, hx0, hy0, hstep, hxn, hyn⟩
    have hall : ∀ k : Nat, k ≤ n →
        betaDecode cx dx k (pellX a k) ∧ betaDecode cy dy k (pellY a k) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨hx0, hy0⟩
      | succ m ih =>
        intro hm
        have hm_lt : m < n := Nat.lt_of_succ_le hm
        rcases ih (Nat.le_of_lt hm_lt) with ⟨hxm, hym⟩
        rcases hstep m hm_lt with ⟨u, v, hu, hv, hu1, hv1⟩
        have hux : u = pellX a m := targetIFormula_betaRel_functional hu hxm
        have hvy : v = pellY a m := targetIFormula_betaRel_functional hv hym
        rw [hux, hvy] at hu1 hv1
        exact ⟨hu1, hv1⟩
    rcases hall n (Nat.le_refl n) with ⟨hx_eq, hy_eq⟩
    exact ⟨targetIFormula_betaRel_functional hx_eq hxn,
           targetIFormula_betaRel_functional hy_eq hyn⟩
  · rintro ⟨rfl, rfl⟩
    let sx := (List.range (n + 1)).map (pellX a)
    let sy := (List.range (n + 1)).map (pellY a)
    rcases targetIFormula_betaRel_complete sx with ⟨cx, dx, hbx, _⟩
    rcases targetIFormula_betaRel_complete sy with ⟨cy, dy, hby, _⟩
    have hx_at : ∀ k : Nat, k ≤ n → betaDecode cx dx k (pellX a k) := by
      intro k hk
      have hk_lt : k < sx.length := by
        simp only [sx, List.length_map, List.length_range]
        exact Nat.lt_succ_of_le hk
      have h := hbx k hk_lt
      simp only [sx, List.getElem_map, List.getElem_range] at h
      exact h
    have hy_at : ∀ k : Nat, k ≤ n → betaDecode cy dy k (pellY a k) := by
      intro k hk
      have hk_lt : k < sy.length := by
        simp only [sy, List.length_map, List.length_range]
        exact Nat.lt_succ_of_le hk
      have h := hby k hk_lt
      simp only [sy, List.getElem_map, List.getElem_range] at h
      exact h
    refine ⟨cx, dx, cy, dy, hx_at 0 (Nat.zero_le n), hy_at 0 (Nat.zero_le n), ?_,
      hx_at n (Nat.le_refl n), hy_at n (Nat.le_refl n)⟩
    intro i hi
    exact ⟨pellX a i, pellY a i,
      hx_at i (Nat.le_of_lt hi), hy_at i (Nat.le_of_lt hi),
      hx_at (i + 1) (Nat.succ_le_of_lt hi), hy_at (i + 1) (Nat.succ_le_of_lt hi)⟩

/-! ### Zero-Axiom Concrete Kernel Witnesses (`by rfl`) & Master Certificate -/

/-- Exact `√3` (`a = 2`, `x^2 - 3 y^2 = 1`) convergents: `x_n = 1, 2, 7, 26, 97`. -/
theorem witness_pellX_2 : (List.range 5).map (pellX 2) = [1, 2, 7, 26, 97] := rfl

/-- Exact `√3` (`a = 2`, `x^2 - 3 y^2 = 1`) convergents: `y_n = 0, 1, 4, 15, 56`. -/
theorem witness_pellY_2 : (List.range 5).map (pellY 2) = [0, 1, 4, 15, 56] := rfl

/-- Direct Pell equation check at `a = 2, n = 4`: `97^2 = 3 * 56^2 + 1 = 9409`. -/
theorem witness_pell_eq_2_4 : pellX 2 4 ^ 2 = (2 ^ 2 - 1) * pellY 2 4 ^ 2 + 1 := rfl

/-- Exact `√8` (`a = 3`, `x^2 - 8 y^2 = 1`) convergents: `x_n = 1, 3, 17, 99` and `y_n = 0, 1, 6, 35`. -/
theorem witness_pellX_3 : (List.range 4).map (pellX 3) = [1, 3, 17, 99] := rfl
theorem witness_pellY_3 : (List.range 4).map (pellY 3) = [0, 1, 6, 35] := rfl

/-- Concrete `β`-coded traces for `a = 2, n = 0..4` (`x_n` with stride `120`, `y_n` with stride `60`). -/
def witness_pellX_2_c : Nat := betaCodeWithStride [1, 2, 7, 26, 97] 120
def witness_pellY_2_c : Nat := betaCodeWithStride [0, 1, 4, 15, 56] 60

theorem witness_pellX_2_beta_decode :
    (List.range 5).map (godelBeta witness_pellX_2_c 120) = [1, 2, 7, 26, 97] := rfl

theorem witness_pellY_2_beta_decode :
    (List.range 5).map (godelBeta witness_pellY_2_c 60) = [0, 1, 4, 15, 56] := rfl

theorem witness_pellBetaRel_2_4 : pellBetaRel 2 4 97 56 :=
  (pellBetaRel_iff 2 4 97 56).mpr ⟨rfl, rfl⟩

/-- **Master `PC-PELL-DIOPH` Constructive Certificate**:
    Simultaneously packages the Pell invariant, addition formulas, coprimality, exponential
    growth sandwiches, mod `(a - 1)` congruence, exact divisibility (`pellY_dvd_iff`),
    Matiyasevich stepping (`pellY_sq_dvd` & `pellY_sq_dvd_iff`), Fermat descent uniqueness
    (`pell_uniqueness`), and pure-`β` arithmetization (`pellBetaRel_iff`) — 100% constructively! -/
theorem pc_pell_dioph_master :
    (∀ a n, 1 ≤ a → pellX a n ^ 2 = (a ^ 2 - 1) * pellY a n ^ 2 + 1) ∧
    (∀ a n, 1 ≤ a → NatCoprime (pellX a n) (pellY a n)) ∧
    (∀ a n, 2 ≤ a → 1 ≤ n →
      (2 * a - 1) ^ (n - 1) ≤ pellY a n ∧ pellY a n ≤ (2 * a) ^ (n - 1)) ∧
    (∀ a n, 2 ≤ a → pellY a n % (a - 1) = n % (a - 1)) ∧
    (∀ a m n, 2 ≤ a → 1 ≤ m → (pellY a m ∣ pellY a n ↔ m ∣ n)) ∧
    (∀ a k, 1 ≤ a → pellY a k ^ 2 ∣ pellY a (k * pellY a k)) ∧
    (∀ a k j, 1 ≤ a → 1 ≤ k → (pellY a k ^ 2 ∣ pellY a (k * j) ↔ pellY a k ∣ j)) ∧
    (∀ a x y, 2 ≤ a → x ^ 2 = (a ^ 2 - 1) * y ^ 2 + 1 →
      ∃ n, (x = pellX a n ∧ y = pellY a n) ∧
        ∀ m, x = pellX a m → y = pellY a m → m = n) ∧
    (∀ a n x y, pellBetaRel a n x y ↔ pellX a n = x ∧ pellY a n = y) :=
  ⟨fun _ n ha => pell_eq_one ha n,
   fun _ n ha => pell_coprime ha n,
   fun _ _ ha hn => pellY_growth_sandwich ha hn,
   fun _ n ha => pellY_mod_congruence ha n,
   fun _ _ n ha hm => pellY_dvd_iff ha hm n,
   fun _ k ha => pellY_sq_dvd ha k,
   fun _ _ j ha hk => pellY_sq_dvd_iff ha hk j,
   fun _ x y ha hs => pell_uniqueness ha x y hs,
   pellBetaRel_iff⟩

end ProtocolC.PellEquationAndDiophantineBounds
