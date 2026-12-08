/-
Protocol C Sections 4–6 Exact Integer & Rational Arithmetic Cores (`PC-C1C9`).

Pure Lean 4.30.0-rc2 (`Init` ONLY — ZERO Mathlib imports, ZERO `sorry`, ZERO `native_decide`,
ZERO project axioms; `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

Formally proves the load-bearing integer/rational inequalities across:
  - Part 1 (Sections B4–B6):
      * Common-denominator `2^{h'}` scaling monotonicity (G1 peer-review repair, zero `sh' ≤ sh` assumption)
      * Strict rational gap separation (`a/B < c/T → c/T - a/B ≥ 1/(B*T)`) and `1/(4*B*T)` sign preservation
      * B6 Bernstein `1/(2s)` reserve-spending soundness & descending-row zero-slope rejection
      * B6 `27/32` Fourier gap, exact Jensen midpoint quadratic identity, B5 `8√2 < 12`, B4 split-error bound
  - Part 2 (Sections C1–C9):
      * Gaussian integers `ℤ[i]` (`GaussInt`), Brahmagupta–Fibonacci norm multiplicativity `N(z*w) = N(z)*N(w)`
      * `N(2 - i) = 5`, Cayley unit-circle point `u = (3/5, 4/5)` (`(2+i)^2 = 3+4i`, `3^2 + 4^2 = 5^2`)
      * Infinite order of `(3/5, 4/5)` via `mod 5` invariant: `∀ n ≥ 1, Im((3+4i)^n) ≠ 0` and `(3+4i)^n ≠ (±5^n, 0)`
      * Scaled Chebyshev recurrence `5^n T_n(3/5) = Re((3+4i)^n)` and general rational `p^2+r^2=q^2` Chebyshev law
      * Exact Gaussian-integer Machin identity `(5+i)^4 * (239-i) = 114244*(1+i)` + alternating-series π bracket
      * C1 integer PSD cover rejection `16 * Z_upper = -17 * n^2 < 0`
      * Split-mass 3-atom counterexample (`3/2 > 21/16 > 1`) & C8 algebraic identity + lost-weight + collision contradiction
  - Part 3 (Sections D1–D4):
      * D1 Route 3a Gram margin `(104A+1)/(128A^2) ≤ 105/(128A) < 2/A` and persistent-gap `W - w ≥ 44`
      * D3 child-selection ratio `119/64 > 1` and `5^u < 2^(3u)`
      * D4 obstruction budget `13/256 < 1/6`, 7-site rounding charge `7*15/2048 < 148/2048 < 350/2048`,
        dyadic mask tail `2^{-29} < 15/2048`, and `22 * 2^{-40} < 2^{-35}`.
-/

namespace ProtocolC.C1C9ArithmeticBounds

/-! ## Utility Lemmas on `Nat` and `Int` -/

theorem nat_pow_pos (b n : Nat) (hb : 0 < b) : 0 < b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_pos ih hb

theorem int_pow2_pos (n : Nat) : (0 : Int) < ((2 ^ n : Nat) : Int) := by
  have h : 0 < 2 ^ n := nat_pow_pos 2 n (by decide)
  omega

theorem int_le_of_mul_le_mul_right {a b c : Int} (h : a * c ≤ b * c) (hc : 0 < c) :
    a ≤ b := by
  by_cases hlt : b < a
  · have h1 : b * c < a * c := Int.mul_lt_mul_of_pos_right hlt hc
    omega
  · omega

theorem int_lt_of_mul_lt_mul_right {a b c : Int} (h : a * c < b * c) (hc : 0 < c) :
    a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hge : b ≤ a := by omega
    have h1 : b * c ≤ a * c := Int.mul_le_mul_of_nonneg_right hge (by omega)
    omega

theorem int_mul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    by_cases hb : b = 0
    · exact hb
    · have hna : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
      have hnb : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
      have hprod : (a * b).natAbs = a.natAbs * b.natAbs := Int.natAbs_mul a b
      rw [h] at hprod
      have hnz : a.natAbs * b.natAbs ≠ 0 := Nat.mul_ne_zero hna hnb
      exact False.elim (hnz hprod.symm)

/-! ## Part 1: Sections B4–B6 Exact Integer & Rational Arithmetic Cores -/

/-- G1 peer-review repair: common-denominator `2^{h'}` scaling identity (zero `sh' ≤ sh` assumption). -/
theorem pow2_split_nat {h h' : Nat} (hle : h ≤ h') :
    2 ^ (h' - h) * 2 ^ h = 2 ^ h' := by
  rw [← Nat.pow_add, Nat.sub_add_cancel hle]

/-- Common-denominator `2^{h'}` comparison equivalence:
    `p / 2^h ≤ q / 2^{h'}` iff `p * 2^{h' - h} ≤ q`, without any auxiliary shift-order assumption. -/
theorem b6_common_denom_scaling_iff {h h' : Nat} (hle : h ≤ h') (p q : Int) :
    p * ((2 ^ (h' - h) : Nat) : Int) ≤ q ↔
      p * ((2 ^ h' : Nat) : Int) ≤ q * ((2 ^ h : Nat) : Int) := by
  have hpos : (0 : Int) < ((2 ^ h : Nat) : Int) := int_pow2_pos h
  have hpow : ((2 ^ (h' - h) : Nat) : Int) * ((2 ^ h : Nat) : Int) = ((2 ^ h' : Nat) : Int) := by
    rw [← Int.natCast_mul, pow2_split_nat hle]
  constructor
  · intro h1
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ ((2 ^ h : Nat) : Int))
    rw [Int.mul_assoc, hpow] at h2
    exact h2
  · intro h1
    apply int_le_of_mul_le_mul_right _ hpos
    rw [Int.mul_assoc, hpow]
    exact h1

/-- Monotonicity of common-denominator `2^{h' - h}` scaling. -/
theorem b6_common_denom_scaling_mono {h h' : Nat} (p₁ p₂ : Int) (hp : p₁ ≤ p₂) :
    p₁ * ((2 ^ (h' - h) : Nat) : Int) ≤ p₂ * ((2 ^ (h' - h) : Nat) : Int) := by
  have hpos := int_pow2_pos (h' - h)
  exact Int.mul_le_mul_of_nonneg_right hp (by omega)

/-- Strict rational gap lower bound: if `a/B < c/T` (`B, T > 0`), then `c/T - a/B ≥ 1/(B*T)`. -/
theorem b6_strict_rational_gap {a c B T : Int} (h : a * T < c * B) :
    1 ≤ c * B - a * T := by
  omega

/-- Quarter-gap (`1/(4*B*T)`) sign preservation:
    If `a/B < c/T` (`B, T > 0`) and rational approximants `X/D, Y/D` (`D > 0`) satisfy
    `4 * T * (X * B - a * D) ≤ D` (i.e. `X/D - a/B ≤ 1/(4*B*T)`) and
    `4 * B * (c * D - Y * T) ≤ D` (i.e. `c/T - Y/D ≤ 1/(4*B*T)`),
    then strictly `X < Y` with explicit residual margin `2*B*T*(Y - X) ≥ D > 0`. -/
theorem b6_quarter_gap_preserves_order
    {a c B T D X Y : Int}
    (hB : 0 < B) (hT : 0 < T) (hD : 0 < D)
    (hgap : a * T < c * B)
    (hx_hi : 4 * T * (X * B - a * D) ≤ D)
    (hy_lo : 4 * B * (c * D - Y * T) ≤ D) :
    D ≤ 2 * B * T * (Y - X) ∧ X < Y := by
  have h1 : 1 ≤ c * B - a * T := b6_strict_rational_gap hgap
  have hD_gap : 4 * D ≤ 4 * (c * B - a * T) * D := by
    have hmul := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ 4 * D)
    have hr : (c * B - a * T) * (4 * D) = 4 * (c * B - a * T) * D := by grind
    omega
  have halg : 4 * B * T * (Y - X) =
      4 * (c * B - a * T) * D - (4 * T * (X * B - a * D) + 4 * B * (c * D - Y * T)) := by
    grind
  have hmargin4 : 2 * D ≤ 4 * B * T * (Y - X) := by omega
  have h24 : 2 * (2 * B * T * (Y - X)) = 4 * B * T * (Y - X) := by grind
  have hmargin2 : D ≤ 2 * B * T * (Y - X) := by omega
  have hBT_pos : 0 < 2 * B * T := Int.mul_pos (Int.mul_pos (by decide) hB) hT
  have hYX_pos : 0 < Y - X := by
    apply int_lt_of_mul_lt_mul_right _ hBT_pos
    rw [Int.zero_mul, Int.mul_comm (Y - X) (2 * B * T)]
    omega
  exact ⟨hmargin2, by omega⟩

/-- B6 Bernstein `1/(2s)` reserve-spending soundness:
    Spending at most half (`1/(2s)`) of a `1/s` threshold (`s ≥ 1`, common denominator `D > 0`)
    leaves a strict positive margin `≥ 1/(2s) > 0`. -/
theorem b6_bernstein_reserve_spending
    {s D val spend : Int}
    (hs : 0 < s) (hD : 0 < D)
    (hval : D ≤ s * val)
    (hspend : 2 * s * spend ≤ D) :
    D ≤ 2 * s * (val - spend) ∧ 0 < val - spend := by
  have h2 : D ≤ 2 * s * (val - spend) := by
    have h1 : 2 * (s * val) = 2 * s * val := by grind
    have hsub : 2 * s * (val - spend) = 2 * s * val - 2 * s * spend := Int.mul_sub _ _ _
    omega
  have h2s : 0 < 2 * s := by omega
  have hpos : 0 < val - spend := by
    apply int_lt_of_mul_lt_mul_right _ h2s
    rw [Int.zero_mul, Int.mul_comm (val - spend) (2 * s)]
    omega
  exact ⟨h2, hpos⟩

/-- B6 descending Bernstein row monotonicity & zero-slope rejection:
    Under the denominator-cleared Bernstein step `k * b(i+1) = k * b(i) + w * d(i)` (`k > 0, w > 0`),
    strict positivity of every higher-row entry `d(i) > 0` forces `b(0) < b(m)` for all `m ≥ 1`,
    rejecting any zero-slope plateau `b(0) = b(m)`. -/
theorem b6_bernstein_row_strictly_increasing
    {b d : Nat → Int} {k w : Int}
    (hk : 0 < k) (hw : 0 < w)
    (hrec : ∀ i, k * b (i + 1) = k * b i + w * d i)
    (hd : ∀ i, 0 < d i) :
    ∀ m, b 0 < b (m + 1) := by
  intro m
  induction m with
  | zero =>
      have h0 := hrec 0
      have hwd : 0 < w * d 0 := Int.mul_pos hw (hd 0)
      have hkb : k * b 0 < k * b 1 := by rw [h0]; omega
      apply int_lt_of_mul_lt_mul_right _ hk
      rw [Int.mul_comm (b 0) k, Int.mul_comm (b 1) k]
      exact hkb
  | succ j ih =>
      have hj := hrec (j + 1)
      have hwd : 0 < w * d (j + 1) := Int.mul_pos hw (hd (j + 1))
      have hstep : k * b (j + 1) < k * b (j + 2) := by rw [hj]; omega
      have hlt : b (j + 1) < b (j + 2) := by
        apply int_lt_of_mul_lt_mul_right _ hk
        rw [Int.mul_comm (b (j + 1)) k, Int.mul_comm (b (j + 2)) k]
        exact hstep
      exact Int.lt_trans ih hlt

theorem b6_bernstein_zero_slope_rejection
    {b d : Nat → Int} {k w : Int}
    (hk : 0 < k) (hw : 0 < w)
    (hrec : ∀ i, k * b (i + 1) = k * b i + w * d i)
    (hd : ∀ i, 0 < d i) (m : Nat) :
    b 0 ≠ b (m + 1) :=
  Int.ne_of_lt (b6_bernstein_row_strictly_increasing hk hw hrec hd m)

/-- B6 exact `27/32` retained Fourier gap (`31/32 - 4/32 = 27/32`) and Jensen midpoint excess. -/
theorem b6_fourier_gap_27_32 (δ : Int) : 31 * δ - 4 * δ = 27 * δ := by omega

theorem b6_jensen_midpoint_excess (a b : Int) :
    2 * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by
  grind

/-- B6 three-width chart error `6 * 2^{-(b+3)} < 2^{-b}`, B5 `8√2 < 12`, and B4 split-error bound. -/
theorem b6_three_width_chart_error (b : Nat) : 6 * 2 ^ b < 2 ^ (b + 3) := by
  rw [Nat.pow_add]
  have h23 : 2 ^ 3 = 8 := by decide
  rw [h23]
  have hp : 0 < 2 ^ b := nat_pow_pos 2 b (by decide)
  omega

theorem b5_euclidean_box_constant : 8 * 8 * 2 < 12 * 12 := by decide

theorem b4_split_error_bound (k : Nat) : 5 * (5 ^ k - 1) ≤ 4 * (2 * 5 ^ k - 1) := by
  have h1 : 1 ≤ 5 ^ k := nat_pow_pos 5 k (by decide)
  omega

/-! ## Part 2: Sections C1–C9 Exact Algebraic & Number-Theoretic Cores -/

/-- Exact Gaussian integers `ℤ[i]`. -/
structure GaussInt where
  re : Int
  im : Int
  deriving Repr, DecidableEq

namespace GaussInt

def one : GaussInt := ⟨1, 0⟩

def mul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def norm (z : GaussInt) : Int :=
  z.re * z.re + z.im * z.im

def pow (z : GaussInt) : Nat → GaussInt
  | 0 => one
  | n + 1 => mul (pow z n) z

/-- Exact Brahmagupta–Fibonacci norm multiplicativity `N(z * w) = N(z) * N(w)`. -/
theorem norm_mul (z w : GaussInt) : norm (mul z w) = norm z * norm w := by
  unfold norm mul
  grind

theorem norm_pow (z : GaussInt) (n : Nat) : norm (pow z n) = (norm z) ^ n := by
  induction n with
  | zero => simp [pow, one, norm]
  | succ k ih =>
      rw [pow, norm_mul, ih, Int.pow_succ]

/-- Fundamental norm-5 prime `2 - i` and Cayley rational rotation `(2+i)/(2-i) = (3+4i)/5`. -/
def twoMinusI : GaussInt := ⟨2, -1⟩
def twoPlusI : GaussInt := ⟨2, 1⟩
def u34 : GaussInt := ⟨3, 4⟩

theorem norm_twoMinusI : norm twoMinusI = 5 := rfl
theorem cayley_square_eq_u34 : mul twoPlusI twoPlusI = u34 := rfl
theorem cayley_norm_345 : norm u34 = 25 ∧ (3 : Int) * 3 + 4 * 4 = 5 * 5 := ⟨rfl, rfl⟩

/-- `mod 5` invariant of `(3 + 4i)^n` (homomorphism `ℤ[i] → ℤ[i]/(2-i) ≅ ℤ/5ℤ` via `a + b*i ↦ a + 2*b mod 5`):
    `(re + 2 * im) % 5 = 1` for every `n : Nat`. -/
theorem pow_u34_mod5_invariant (n : Nat) :
    ((pow u34 n).re + 2 * (pow u34 n).im) % 5 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have hstep : (pow u34 (k + 1)).re + 2 * (pow u34 (k + 1)).im =
          10 * (pow u34 k).re + ((pow u34 k).re + 2 * (pow u34 k).im) := by
        simp only [pow, mul, u34]
        omega
      rw [hstep]
      omega

/-- Exact infinite order of the rational SO(2) rotation `(3/5, 4/5)` (Lemma 5.7(2)):
    for EVERY `n ≥ 1`, `Im((3 + 4i)^n) ≠ 0`, so `((3+4i)/5)^n ∉ ℝ`. -/
theorem pow_u34_im_ne_zero (n : Nat) (hn : 1 ≤ n) : (pow u34 n).im ≠ 0 := by
  intro him
  have hnorm : norm (pow u34 n) = (25 : Int) ^ n := norm_pow u34 n
  unfold norm at hnorm
  rw [him] at hnorm
  have h25 : (25 : Int) ^ n = ((5 : Int) ^ n) * ((5 : Int) ^ n) := by
    have : (25 : Int) = 5 * 5 := rfl
    rw [this, Int.mul_pow]
  have hsq : (pow u34 n).re * (pow u34 n).re = ((5 : Int) ^ n) * ((5 : Int) ^ n) := by omega
  have hdiff : ((pow u34 n).re - (5 : Int) ^ n) * ((pow u34 n).re + (5 : Int) ^ n) = 0 := by
    grind
  have h5div : ((5 : Int) ^ n) % 5 = 0 := by
    cases n with
    | zero => omega
    | succ k =>
        rw [Int.pow_succ]
        omega
  have hre0 : (pow u34 n).re % 5 = 0 := by
    cases int_mul_eq_zero hdiff with
    | inl hpos =>
        have heq : (pow u34 n).re = (5 : Int) ^ n := by omega
        rw [heq]; exact h5div
    | inr hneg =>
        have heq : (pow u34 n).re = -((5 : Int) ^ n) := by omega
        rw [heq]; omega
  have hmod := pow_u34_mod5_invariant n
  rw [him] at hmod
  omega

/-- Corollary: `(3 + 4i)^n` NEVER equals `⟨5^n, 0⟩` or `⟨-5^n, 0⟩` for any `n ≥ 1`. -/
theorem pow_u34_ne_five_pow (n : Nat) (hn : 1 ≤ n) :
    pow u34 n ≠ ⟨(5 : Int) ^ n, 0⟩ ∧ pow u34 n ≠ ⟨-((5 : Int) ^ n), 0⟩ := by
  have him := pow_u34_im_ne_zero n hn
  constructor
  · intro heq; exact him (congrArg GaussInt.im heq)
  · intro heq; exact him (congrArg GaussInt.im heq)

/-- Exact Gaussian-integer Machin identity (`4 * arctan(1/5) - arctan(1/239) = π/4`):
    `(5 + i)^4 * (239 - i) = 114244 * (1 + i)`, with exact positive equal coordinates `re = im = 114244`. -/
theorem machin_gauss_identity :
    mul (pow ⟨5, 1⟩ 4) ⟨239, -1⟩ = ⟨114244, 114244⟩ := rfl

end GaussInt

/-- Exact integer-scaled Machin-π rational bracket from the 4-term/1-term alternating series:
    With common denominator `D = 3 * 5 * 7 * 5^7 * 239 = 1960546875`,
    `pi_lo / D = 16*(1/5 - 1/(3*5^3) + 1/(5*5^5) - 1/(7*5^7)) - 4*(1/239)` and
    `pi_hi / D = pi_lo / D + 16/(9*5^9) + 4/(3*239^3)` (rounded up by `+1` in integer numerator)
    satisfy `3.14159 < pi_lo / D < pi_hi / D < 3.14160`. -/
theorem machin_pi_rational_bracket :
    let D : Int := 3 * 5 * 7 * 5 ^ 7 * 239
    let pi_lo : Int := 16 * (3 * 7 * 5 ^ 7 * 239 - 7 * 5 ^ 5 * 239 + 3 * 7 * 5 ^ 2 * 239 - 3 * 5 * 239)
                       - 4 * (3 * 5 * 7 * 5 ^ 7)
    let pi_hi : Int := pi_lo + 16 * (3 * 7 * 239 / 45 + 1) + 4 * (3 * 5 * 7 * 5 ^ 7 / (3 * 239 * 239) + 1)
    314159 * D < 100000 * pi_lo ∧ 100000 * pi_hi < 314160 * D := by
  decide

/-! ### Exact Scaled Chebyshev Recurrence (`q^n T_n(p/q) = Re((p + i*r)^n)`) -/

/-- General integer-scaled Chebyshev recurrence `C_{n+2} = 2*p*C_{n+1} - q^2*C_n`
    corresponding to `q^n T_n(p/q)` for any Pythagorean triple `p^2 + r^2 = q^2`. -/
def chebScaled (p q : Int) : Nat → Int
  | 0 => 1
  | 1 => p
  | n + 2 => 2 * p * chebScaled p q (n + 1) - q * q * chebScaled p q n

/-- Companion sine/Chebyshev-U recurrence `S_{n+2} = 2*p*S_{n+1} - q^2*S_n` for `Im((p + i*r)^n)`. -/
def chebScaledIm (p r q : Int) : Nat → Int
  | 0 => 0
  | 1 => r
  | n + 2 => 2 * p * chebScaledIm p r q (n + 1) - q * q * chebScaledIm p r q n

theorem chebScaled_eq_gauss_re_im {p r q : Int} (hpyth : p * p + r * r = q * q) (n : Nat) :
    chebScaled p q n = (GaussInt.pow ⟨p, r⟩ n).re ∧
    chebScaledIm p r q n = (GaussInt.pow ⟨p, r⟩ n).im := by
  suffices h : ∀ k,
      (chebScaled p q k = (GaussInt.pow ⟨p, r⟩ k).re ∧
       chebScaledIm p r q k = (GaussInt.pow ⟨p, r⟩ k).im) ∧
      (chebScaled p q (k + 1) = (GaussInt.pow ⟨p, r⟩ (k + 1)).re ∧
       chebScaledIm p r q (k + 1) = (GaussInt.pow ⟨p, r⟩ (k + 1)).im) from (h n).1
  intro k
  induction k with
  | zero =>
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      simp only [chebScaled, chebScaledIm, GaussInt.pow, GaussInt.mul, GaussInt.one]
      constructor <;> omega
  | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rcases ih with ⟨⟨hre0, him0⟩, ⟨hre1, him1⟩⟩
      constructor
      · change 2 * p * chebScaled p q (j + 1) - q * q * chebScaled p q j = _
        rw [hre1, hre0]
        simp only [GaussInt.pow, GaussInt.mul]
        grind
      · change 2 * p * chebScaledIm p r q (j + 1) - q * q * chebScaledIm p r q j = _
        rw [him1, him0]
        simp only [GaussInt.pow, GaussInt.mul]
        grind

/-- Specialized `(3/5, 4/5)` Chebyshev theorem: `5^n T_n(3/5) = Re((3 + 4i)^n)` for every `n : Nat`. -/
theorem chebScaled_35_eq_gauss_re (n : Nat) :
    chebScaled 3 5 n = (GaussInt.pow GaussInt.u34 n).re :=
  (chebScaled_eq_gauss_re_im (p := 3) (r := 4) (q := 5) rfl n).1

/-! ### C1 Integer PSD Cover Rejection, Split-Mass Counterexample & C8 Weighted-Collision Margin -/

/-- Lemma 5.1(1) C1 integer PSD cover rejection:
    With `n = 32*t^2`, `w = 7*t`, `d = 1024*t^2`, `16 * Z_upper = -17 * n^2 < 0` for all `t ≥ 1`. -/
theorem c1_integer_psd_cover_rejection (t : Int) (ht : 1 ≤ t) :
    let n : Int := 32 * t * t
    let w : Int := 7 * t
    let d : Int := 1024 * t * t
    let zUpper : Int := n * d + 12 * n * n + w * w * d - 430 * w * n * t
    16 * zUpper = -17 * (n * n) ∧ zUpper < 0 := by
  intro n w d zUpper
  have hEq : 16 * zUpper = -17 * (n * n) := by grind
  have ht2 : 1 ≤ t * t := Int.mul_pos ht ht
  have hnPos : 1 ≤ n := by
    have : 1 * 1 ≤ 32 * (t * t) := Int.mul_le_mul (by decide) ht2 (by decide) (by decide)
    have hna : 32 * (t * t) = n := by grind
    omega
  have hnnPos : 1 ≤ n * n := Int.mul_pos hnPos hnPos
  exact ⟨hEq, by omega⟩

/-- Exact `Tree3SplitMassCounterexample` 3-atom comparison (`1/2 + 1/2 + 1/2 = 3/2 > 21/16 > 1`). -/
theorem split_mass_three_atoms_exceeds_one :
    (1 + 1 + 1) * 16 = 48 ∧ 21 * 2 = 42 ∧ 48 > 42 ∧ 21 > 16 := by
  decide

/-- Lemma 5.9 (C8) exact Cauchy–Schwarz algebraic identity:
    `(s - e)^2 - (1 + s) * (s - 1 - 2*e) = (1 + e)^2`. -/
theorem c8_cauchy_algebraic_identity (s e : Int) :
    (s - e) * (s - e) - (1 + s) * (s - 1 - 2 * e) = (1 + e) * (1 + e) := by
  grind

/-- Lemma 5.9 (C8) lost-weight margin: if `ε_R + κ < 1/512` (scaled `512 * (er + kap) < D`),
    then `3/64 + 8*(er + kap)/D < 1/16`. -/
theorem c8_lost_weight_margin {D er kap : Int} (h : 512 * (er + kap) < D) :
    3 * D + 512 * (er + kap) < 4 * D := by
  omega

/-- Lemma 5.9 (C8) weighted-collision contradiction:
    With `M = 8*L*d` (`L ≥ 1, d ≥ 1`) and total lost weight `16*E < M`,
    the off-diagonal lower bound exceeds `5*M/(8*d)`, contradicting the Fejér upper bound `< M/(4*d)`. -/
theorem c8_weighted_collision_contradiction
    {L d E : Int} (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hE : 16 * E < 8 * L * d) :
    let M : Int := 8 * L * d
    5 * M < 8 * (M - L - 2 * E - L * d) ∧ 2 * M < 5 * M := by
  intro M
  have hLd : L ≤ L * d := by
    have h1 := Int.mul_le_mul_of_nonneg_left hd (by omega : (0 : Int) ≤ L)
    rw [Int.mul_one] at h1
    exact h1
  have hMdef : M = 8 * (L * d) := by grind
  have hMpos : 0 < M := Int.mul_pos (Int.mul_pos (by decide) hL) hd
  exact ⟨by omega, by omega⟩

/-! ## Part 3: Sections D1–D4 Exact Dyadic Mask & Rounding Margin Cores -/

/-- Proposition 6.2 (D1 Route 3a) Gram margin:
    For `A ≥ 1`, `N = 8*A^2`, `13/(16*A) + 1/(16*N) = (104*A + 1)/(128*A^2) ≤ 105/(128*A) < 2/A`. -/
theorem d1_route3a_gram_margin (A : Int) (hA : 1 ≤ A) :
    104 * A + 1 ≤ 105 * A ∧ 105 * A < 256 * A := by
  exact ⟨by omega, by omega⟩

/-- Proposition 6.2 (D1) persistent-gap lower bound `W - w ≥ 44` and disjunction `(w + 1 < -16) ∨ (W > 16)`
    under `CLo - cLo ≤ 18` (from the `9`-unit Lipschitz margin `|c - g| ≤ 9`). -/
theorem d1_persistent_gap_44 {x cLo CLo : Int} (hdiff : CLo - cLo ≤ 18) :
    let y : Int := x + 2
    let w : Int := 64 * (x + 1) - cLo
    let W : Int := 64 * y - CLo - 2
    44 ≤ W - w ∧ (w + 1 < -16 ∨ 16 < W) := by
  intro y w W
  have h44 : 44 ≤ W - w := by omega
  have hdisj : w + 1 < -16 ∨ 16 < W := by omega
  exact ⟨h44, hdisj⟩

/-- Lemma 6.5 (D3) child-selection ratio `(2 - 1/8 - 1/64) = 119/64 > 1` and `5^u < 2^(3*u)` for `u ≥ 1`. -/
theorem d3_child_mass_ratio : 128 - 8 - 1 = 119 ∧ 64 < 119 := ⟨rfl, by decide⟩

private theorem five_pow_lt_eight_pow_succ (k : Nat) : 5 ^ (k + 1) < 8 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ j ih =>
      rw [Nat.pow_succ 5 (j + 1), Nat.pow_succ 8 (j + 1)]
      have hstep1 : 5 ^ (j + 1) * 5 < 8 ^ (j + 1) * 5 :=
        Nat.mul_lt_mul_of_pos_right ih (by decide)
      have hstep2 : 8 ^ (j + 1) * 5 ≤ 8 ^ (j + 1) * 8 :=
        Nat.mul_le_mul_left _ (by decide)
      exact Nat.lt_of_lt_of_le hstep1 hstep2

theorem d3_five_pow_lt_eight_pow (u : Nat) (hu : 1 ≤ u) : 5 ^ u < 2 ^ (3 * u) := by
  have h23 : 2 ^ (3 * u) = 8 ^ u := by
    rw [Nat.pow_mul]
  rw [h23]
  cases u with
  | zero => omega
  | succ k => exact five_pow_lt_eight_pow_succ k

/-- Section 6.3 (D4) obstruction margin `1/64 + 1/256 + 1/32 = 13/256 < 1/6` (`6*13 + 178 = 256`). -/
theorem d4_obstruction_budget :
    4 + 1 + 8 = 13 ∧ 6 * 13 + 178 = 256 ∧ 6 * 13 < 256 := by
  decide

/-- Section 6.3 (D4) 7-site rounding charge & dyadic mask tail bounds:
    - `7 * (15/2048) < 148/2048 < 350/2048`,
    - `2^{-29} < 15/2048` (cleared: `2048 < 15 * 2^29`),
    - `22 * 2^{-40} < 2^{-35}` (cleared: `22 < 2^5 = 32`). -/
theorem d4_seven_site_rounding_and_dyadic_tails :
    7 * 15 < 148 ∧ 148 < 350 ∧
    2048 < 15 * 2 ^ 29 ∧
    22 * 2 ^ 35 < 2 ^ 40 := by
  decide

end ProtocolC.C1C9ArithmeticBounds

-- Pure-kernel axiom audit: MUST be ⊆ {propext, Classical.choice, Quot.sound}
-- (ZERO sorryAx, ZERO Lean.ofReduceBool, ZERO Lean.trustCompiler!)
#print axioms ProtocolC.C1C9ArithmeticBounds.b6_common_denom_scaling_iff
#print axioms ProtocolC.C1C9ArithmeticBounds.b6_quarter_gap_preserves_order
#print axioms ProtocolC.C1C9ArithmeticBounds.b6_bernstein_reserve_spending
#print axioms ProtocolC.C1C9ArithmeticBounds.b6_bernstein_zero_slope_rejection
#print axioms ProtocolC.C1C9ArithmeticBounds.b6_jensen_midpoint_excess
#print axioms ProtocolC.C1C9ArithmeticBounds.GaussInt.norm_mul
#print axioms ProtocolC.C1C9ArithmeticBounds.GaussInt.pow_u34_im_ne_zero
#print axioms ProtocolC.C1C9ArithmeticBounds.GaussInt.pow_u34_ne_five_pow
#print axioms ProtocolC.C1C9ArithmeticBounds.GaussInt.machin_gauss_identity
#print axioms ProtocolC.C1C9ArithmeticBounds.machin_pi_rational_bracket
#print axioms ProtocolC.C1C9ArithmeticBounds.chebScaled_35_eq_gauss_re
#print axioms ProtocolC.C1C9ArithmeticBounds.c1_integer_psd_cover_rejection
#print axioms ProtocolC.C1C9ArithmeticBounds.split_mass_three_atoms_exceeds_one
#print axioms ProtocolC.C1C9ArithmeticBounds.c8_cauchy_algebraic_identity
#print axioms ProtocolC.C1C9ArithmeticBounds.c8_weighted_collision_contradiction
#print axioms ProtocolC.C1C9ArithmeticBounds.d1_persistent_gap_44
#print axioms ProtocolC.C1C9ArithmeticBounds.d3_five_pow_lt_eight_pow
#print axioms ProtocolC.C1C9ArithmeticBounds.d4_seven_site_rounding_and_dyadic_tails
