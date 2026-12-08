/-
  Protocol C — Agent PC-ALG: Exact ℤ[x] Polynomial Arithmetic & Discrete Root Bounds,
  Quadratic Rings ℤ[√d] & Biquadratic Ring ℤ[√3, √5], Rational SO(2) Rotations,
  Exact Moser Spindle Unit-Distance Coordinates in ℤ[√3, √11], and Constructive
  Discrete Sign-Change / Bisection Root Isolation.

  Pure Lean 4 (`Init` ONLY — ZERO Mathlib, ZERO external imports,
  ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).
-/

namespace ProtocolC.AlgebraicPlaneAndPolynomialArith

/-! ## Part 0: Constructive Divisibility & Coprimality Helpers on `Nat` and `Int` -/

/-- Constructive Euclid/coprime lemma: if `gcd a b = 1` and `a ∣ b * c`, then `a ∣ c`. -/
theorem nat_dvd_of_gcd_one_mul_left {a b c : Nat} (hg : Nat.gcd a b = 1) (hd : a ∣ b * c) :
    a ∣ c := by
  have h1 : Nat.gcd (a * c) (b * c) = c := by
    rw [Nat.gcd_mul_right, hg, Nat.one_mul]
  have hd1 : a ∣ a * c := Nat.dvd_mul_right a c
  have hdg : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd hd1 hd
  rwa [h1] at hdg

theorem nat_dvd_of_gcd_one_mul_right {a b c : Nat} (hg : Nat.gcd a b = 1) (hd : a ∣ c * b) :
    a ∣ c :=
  nat_dvd_of_gcd_one_mul_left hg (by rwa [Nat.mul_comm])

theorem nat_gcd_one_mul_right {a b c : Nat} (hb : Nat.gcd a b = 1) (hc : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  let g := Nat.gcd a (b * c)
  have hga : g ∣ a := Nat.gcd_dvd_left a (b * c)
  have hgbc : g ∣ b * c := Nat.gcd_dvd_right a (b * c)
  have hgb1 : Nat.gcd g b = 1 := by
    have h1 : Nat.gcd g b ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left g b) hga
    have h2 : Nat.gcd g b ∣ b := Nat.gcd_dvd_right g b
    have h3 : Nat.gcd g b ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2
    rw [hb] at h3
    exact Nat.eq_one_of_dvd_one h3
  have hgc : g ∣ c := nat_dvd_of_gcd_one_mul_left hgb1 hgbc
  have hgac : g ∣ Nat.gcd a c := Nat.dvd_gcd hga hgc
  rw [hc] at hgac
  exact Nat.eq_one_of_dvd_one hgac

theorem nat_gcd_one_pow_right {a b : Nat} (hg : Nat.gcd a b = 1) :
    ∀ k : Nat, Nat.gcd a (b ^ k) = 1
  | 0 => Nat.gcd_one_right a
  | k + 1 => by
    rw [Nat.pow_succ]
    exact nat_gcd_one_mul_right (nat_gcd_one_pow_right hg k) hg

theorem int_dvd_iff_natAbs_dvd {a b : Int} : a ∣ b ↔ a.natAbs ∣ b.natAbs := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.natAbs, Int.natAbs_mul a k⟩
  · rintro ⟨k, hk⟩
    have ha_sign : a = (a.natAbs : Int) ∨ a = -(a.natAbs : Int) := by omega
    have hb_sign : b = (b.natAbs : Int) ∨ b = -(b.natAbs : Int) := by omega
    have hk_int : (b.natAbs : Int) = (a.natAbs : Int) * (k : Int) := by
      exact_mod_cast hk
    rcases ha_sign with ha | ha <;> rcases hb_sign with hb | hb
    · exact ⟨(k : Int), by rw [hb, ha, hk_int]⟩
    · exact ⟨-(k : Int), by rw [hb, ha, hk_int, Int.mul_neg]⟩
    · exact ⟨-(k : Int), by rw [hb, ha, hk_int, Int.neg_mul, Int.mul_neg, Int.neg_neg]⟩
    · exact ⟨(k : Int), by rw [hb, ha, hk_int, Int.neg_mul]⟩

theorem int_natAbs_pow (x : Int) (k : Nat) : (x ^ k).natAbs = x.natAbs ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, ih]

/-! ## Part 1: Exact `ℤ[x]` Polynomial Arithmetic & Discrete Root Bounds (`A1`/`B1`) -/

/-- Little-endian integer polynomial `[a₀, a₁, ..., a_d]` representing `∑ a_k x^k`. -/
abbrev IntPoly := List Int

/-- Exact Horner evaluation of `p ∈ ℤ[x]` at `x ∈ ℤ`. -/
def evalInt : IntPoly → Int → Int
  | [], _ => 0
  | a :: cs, x => a + x * evalInt cs x

/-- Exact addition in `ℤ[x]`. -/
def polyAdd : IntPoly → IntPoly → IntPoly
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

/-- Exact scalar multiplication in `ℤ[x]`. -/
def polyScale (c : Int) : IntPoly → IntPoly
  | [] => []
  | a :: as => (c * a) :: polyScale c as

/-- Exact convolution multiplication in `ℤ[x]`. -/
def polyMul : IntPoly → IntPoly → IntPoly
  | [], _ => []
  | a :: as, bs => polyAdd (polyScale a bs) (0 :: polyMul as bs)

theorem evalInt_add (p q : IntPoly) (x : Int) :
    evalInt (polyAdd p q) x = evalInt p x + evalInt q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalInt]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, evalInt]
    | cons b bs =>
      simp only [polyAdd, evalInt, ih bs]
      rw [Int.mul_add]
      omega

theorem evalInt_scale (c : Int) (p : IntPoly) (x : Int) :
    evalInt (polyScale c p) x = c * evalInt p x := by
  induction p with
  | nil => simp [polyScale, evalInt]
  | cons a as ih =>
    simp only [polyScale, evalInt, ih]
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]

theorem evalInt_mul (p q : IntPoly) (x : Int) :
    evalInt (polyMul p q) x = evalInt p x * evalInt q x := by
  induction p with
  | nil => simp [polyMul, evalInt]
  | cons a as ih =>
    simp only [polyMul, evalInt_add, evalInt_scale, evalInt, ih]
    rw [Int.add_mul, Int.mul_assoc]
    omega

/-- Exact homogeneous evaluation `evalRatNum [a₀, ..., a_d] p q = ∑_{k=0}^d a_k p^k q^{d-k}`. -/
def evalRatNum : IntPoly → Int → Int → Int
  | [], _, _ => 0
  | [a], _, _ => a
  | a :: b :: cs, p, q => a * q ^ (cs.length + 1) + p * evalRatNum (b :: cs) p q

/-- Trailing (leading-degree) coefficient of a little-endian polynomial. -/
def lastCoeff : IntPoly → Int
  | [] => 0
  | [a] => a
  | _ :: b :: cs => lastCoeff (b :: cs)

/-- Maximum absolute coefficient of a polynomial. -/
def maxCoeff : IntPoly → Nat
  | [] => 0
  | a :: cs => max a.natAbs (maxCoeff cs)

private theorem evalRatNum_mod_p (a : Int) (cs : IntPoly) (p q : Int) :
    ∃ t : Int, evalRatNum (a :: cs) p q = a * q ^ cs.length + p * t := by
  cases cs with
  | nil => exact ⟨0, by simp [evalRatNum]⟩
  | cons b rest =>
    exact ⟨evalRatNum (b :: rest) p q, rfl⟩

private theorem evalRatNum_mod_q : ∀ (a : Int) (cs : IntPoly) (p q : Int),
    ∃ t : Int, evalRatNum (a :: cs) p q = lastCoeff (a :: cs) * p ^ cs.length + q * t := by
  intro a cs
  induction cs generalizing a with
  | nil =>
    intro p q
    exact ⟨0, by simp [evalRatNum, lastCoeff]⟩
  | cons b rest ih =>
    intro p q
    rcases ih b p q with ⟨t, ht⟩
    refine ⟨a * q ^ rest.length + p * t, ?_⟩
    simp only [evalRatNum, lastCoeff, List.length_cons, ht]
    rw [Int.pow_succ, Int.pow_succ, Int.mul_add, Int.mul_add]
    have h1 : a * (q ^ rest.length * q) = q * (a * q ^ rest.length) := by
      rw [Int.mul_comm (q ^ rest.length) q, ← Int.mul_assoc, Int.mul_comm a q, Int.mul_assoc]
    have h2 : p * (lastCoeff (b :: rest) * p ^ rest.length) =
        lastCoeff (b :: rest) * (p ^ rest.length * p) := by
      rw [Int.mul_comm (p ^ rest.length) p, ← Int.mul_assoc, Int.mul_comm p (lastCoeff (b :: rest)), Int.mul_assoc]
    have h3 : p * (q * t) = q * (p * t) := by
      rw [← Int.mul_assoc, Int.mul_comm p q, Int.mul_assoc]
    rw [h1, h2, h3]
    omega

/-- **Rational Root Theorem (`rational_root_theorem`):**
    If `gcd(|p|, q) = 1`, `q > 0`, and `p / q` is a root of the non-empty integer polynomial
    `a₀ :: cs` (i.e., `evalRatNum (a₀ :: cs) p q = 0`), then `p ∣ a₀` and `(q : Int) ∣ lastCoeff (a₀ :: cs)`. -/
theorem rational_root_theorem (a0 : Int) (cs : IntPoly) (p : Int) (q : Nat)
    (hcop : Nat.gcd p.natAbs q = 1) (hq : 0 < q)
    (hroot : evalRatNum (a0 :: cs) p (q : Int) = 0) :
    p ∣ a0 ∧ (q : Int) ∣ lastCoeff (a0 :: cs) := by
  have _ := hq
  constructor
  · rcases evalRatNum_mod_p a0 cs p (q : Int) with ⟨t, ht⟩
    rw [hroot] at ht
    have hdvd_prod : p ∣ a0 * (q : Int) ^ cs.length := ⟨-t, by rw [Int.mul_neg]; omega⟩
    rw [int_dvd_iff_natAbs_dvd, Int.natAbs_mul, int_natAbs_pow, Int.natAbs_natCast] at hdvd_prod
    have hcop_pow : Nat.gcd p.natAbs (q ^ cs.length) = 1 := nat_gcd_one_pow_right hcop cs.length
    exact int_dvd_iff_natAbs_dvd.mpr (nat_dvd_of_gcd_one_mul_right hcop_pow hdvd_prod)
  · rcases evalRatNum_mod_q a0 cs p (q : Int) with ⟨t, ht⟩
    rw [hroot] at ht
    have hdvd_prod : (q : Int) ∣ lastCoeff (a0 :: cs) * p ^ cs.length := ⟨-t, by rw [Int.mul_neg]; omega⟩
    rw [int_dvd_iff_natAbs_dvd, Int.natAbs_mul, int_natAbs_pow, Int.natAbs_natCast] at hdvd_prod
    have hcop_sym : Nat.gcd q p.natAbs = 1 := by rw [Nat.gcd_comm]; exact hcop
    have hcop_pow : Nat.gcd q (p.natAbs ^ cs.length) = 1 := nat_gcd_one_pow_right hcop_sym cs.length
    have hres := nat_dvd_of_gcd_one_mul_right hcop_pow hdvd_prod
    exact int_dvd_iff_natAbs_dvd.mpr (by simpa [Int.natAbs_natCast] using hres)

/-- **Cauchy Integer Root Bound (`integer_cauchy_root_bound`):**
    Every integer root `x` of a polynomial `cs ∈ ℤ[x]` with nonzero leading coefficient
    satisfies `|x| ≤ 1 + maxCoeff cs`. Purely constructive! -/
theorem integer_cauchy_root_bound (cs : IntPoly) (x : Int)
    (hne : lastCoeff cs ≠ 0) (hroot : evalInt cs x = 0) :
    x.natAbs ≤ 1 + maxCoeff cs := by
  have hge1 : ∀ (p : IntPoly) (M : Nat),
      lastCoeff p ≠ 0 → maxCoeff p ≤ M → M + 2 ≤ x.natAbs → 1 ≤ (evalInt p x).natAbs := by
    intro p
    induction p with
    | nil => intro _ h0; exact False.elim (h0 rfl)
    | cons a rest ih =>
      intro M hlast hmax hx
      cases rest with
      | nil =>
        simp only [evalInt, Int.mul_zero, Int.add_zero]
        simp only [lastCoeff] at hlast
        omega
      | cons b rest' =>
        have hlast' : lastCoeff (b :: rest') ≠ 0 := hlast
        have ha_le : a.natAbs ≤ M := Nat.le_trans (Nat.le_max_left _ _) hmax
        have hmax' : maxCoeff (b :: rest') ≤ M := Nat.le_trans (Nat.le_max_right _ _) hmax
        have hrec : 1 ≤ (evalInt (b :: rest') x).natAbs := ih M hlast' hmax' hx
        change 1 ≤ (a + x * evalInt (b :: rest') x).natAbs
        have hmul_abs : (x * evalInt (b :: rest') x).natAbs =
            x.natAbs * (evalInt (b :: rest') x).natAbs := Int.natAbs_mul x _
        have hmul_ge : M + 2 ≤ (x * evalInt (b :: rest') x).natAbs := by
          rw [hmul_abs]
          have : (M + 2) * 1 ≤ x.natAbs * (evalInt (b :: rest') x).natAbs :=
            Nat.mul_le_mul hx hrec
          omega
        omega
  by_cases hbig : maxCoeff cs + 2 ≤ x.natAbs
  · have hpos := hge1 cs (maxCoeff cs) hne (Nat.le_refl _) hbig
    rw [hroot] at hpos
    simp at hpos
  · omega

/-! ## Part 2: Quadratic Rings `ℤ[√d]` & Biquadratic Ring `ℤ[√3, √5]` (`D4`/`E8`) -/

/-- Exact quadratic integer `a + b√d ∈ ℤ[√d]`. -/
structure QuadInt (d : Int) where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace QuadInt

def zero (d : Int) : QuadInt d := ⟨0, 0⟩
def one (d : Int) : QuadInt d := ⟨1, 0⟩
def ofInt (d : Int) (k : Int) : QuadInt d := ⟨k, 0⟩
def add {d : Int} (x y : QuadInt d) : QuadInt d := ⟨x.a + y.a, x.b + y.b⟩
def neg {d : Int} (x : QuadInt d) : QuadInt d := ⟨-x.a, -x.b⟩
def sub {d : Int} (x y : QuadInt d) : QuadInt d := ⟨x.a - y.a, x.b - y.b⟩
def mul {d : Int} (x y : QuadInt d) : QuadInt d :=
  ⟨x.a * y.a + d * x.b * y.b, x.a * y.b + x.b * y.a⟩
def conj {d : Int} (x : QuadInt d) : QuadInt d := ⟨x.a, -x.b⟩
def norm {d : Int} (x : QuadInt d) : Int := x.a * x.a - d * x.b * x.b

theorem add_comm {d : Int} (x y : QuadInt d) : add x y = add y x := by
  cases x; cases y; simp only [add, QuadInt.mk.injEq]; exact ⟨by omega, by omega⟩

theorem add_assoc {d : Int} (x y z : QuadInt d) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp only [add, QuadInt.mk.injEq]; exact ⟨by omega, by omega⟩

theorem mul_comm {d : Int} (x y : QuadInt d) : mul x y = mul y x := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  simp only [mul, QuadInt.mk.injEq]
  constructor
  · rw [Int.mul_comm a1 a2, Int.mul_assoc d b1 b2, Int.mul_comm b1 b2, ← Int.mul_assoc]
  · rw [Int.mul_comm a1 b2, Int.mul_comm b1 a2]; omega

theorem mul_assoc {d : Int} (x y z : QuadInt d) : mul (mul x y) z = mul x (mul y z) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  cases z with | mk a3 b3 =>
  simp only [mul, QuadInt.mk.injEq]
  constructor
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have h1 : d * (a1 * (b2 * b3)) = a1 * (d * (b2 * b3)) := Int.mul_left_comm d a1 (b2 * b3)
    omega
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have h1 : d * (b1 * (b2 * b3)) = b1 * (d * (b2 * b3)) := Int.mul_left_comm d b1 (b2 * b3)
    omega

theorem left_distrib {d : Int} (x y z : QuadInt d) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  cases x; cases y; cases z
  simp only [mul, add, QuadInt.mk.injEq, Int.mul_add]
  exact ⟨by omega, by omega⟩

theorem quad_norm_conj {d : Int} (x : QuadInt d) : norm (conj x) = norm x := by
  cases x with | mk a b =>
  simp only [norm, conj, Int.mul_neg, Int.neg_mul, Int.neg_neg]

theorem mul_conj_eq_norm {d : Int} (x : QuadInt d) : mul x (conj x) = ofInt d (norm x) := by
  cases x with | mk a b =>
  simp only [mul, conj, ofInt, norm, QuadInt.mk.injEq, Int.mul_neg]
  constructor
  · omega
  · rw [Int.mul_comm b a]; omega

theorem conj_mul {d : Int} (x y : QuadInt d) : conj (mul x y) = mul (conj x) (conj y) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  simp only [conj, mul, QuadInt.mk.injEq, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  exact ⟨trivial, by omega⟩

/-- **Multiplicativity of the quadratic norm:** `norm (x * y) = norm x * norm y`. -/
theorem quad_norm_mul {d : Int} (x y : QuadInt d) : norm (mul x y) = norm x * norm y := by
  have h1 : ofInt d (norm (mul x y)) = mul (mul x y) (conj (mul x y)) :=
    (mul_conj_eq_norm (mul x y)).symm
  rw [conj_mul] at h1
  have h2 : mul (mul x y) (mul (conj x) (conj y)) =
      mul (mul x (conj x)) (mul y (conj y)) := by
    rw [mul_assoc, ← mul_assoc y (conj x) (conj y), mul_comm y (conj x),
        mul_assoc (conj x) y (conj y), ← mul_assoc x (conj x)]
  rw [h2, mul_conj_eq_norm x, mul_conj_eq_norm y] at h1
  have ha := congrArg QuadInt.a h1
  simpa [ofInt, mul] using ha

end QuadInt

/-- `d ∈ ℤ` is not a rational square (equivalently `m² ≠ d * n²` for all integers `m, n` with `n ≠ 0`). -/
def IsNonSquareInt (d : Int) : Prop :=
  ∀ m n : Int, n ≠ 0 → m * m ≠ d * n * n

/-- Constructive prime-descent criterion for `IsNonSquareInt (p * q)`:
    if `p ≥ 2` and mod-`p` checks show `r² ≡ 0 (mod p) → r = 0` and `q * r² ≡ 0 (mod p) → r = 0`,
    then `p * q` is not a square in `ℚ`! Purely constructive, zero axioms! -/
theorem nonsquare_of_prime_factor (p q : Nat) (hp : 2 ≤ p)
    (hsq : ∀ r : Fin p, (r.val * r.val) % p = 0 → r.val = 0)
    (hqsq : ∀ r : Fin p, (q * (r.val * r.val)) % p = 0 → r.val = 0) :
    IsNonSquareInt ((p * q : Nat) : Int) := by
  have hnat : ∀ b a : Nat, 0 < b → a * a ≠ p * q * b * b := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro a hb heq
      have ha_mod : ((a % p) * (a % p)) % p = 0 := by
        have h1 : (a * a) % p = ((a % p) * (a % p)) % p := by
          rw [Nat.mul_mod]
        rw [← h1, heq]
        have h2 : p * q * b * b = p * (q * b * b) := by
          rw [Nat.mul_assoc p q b, Nat.mul_assoc p (q * b) b]
        rw [h2, Nat.mul_mod_right]
      have ha0 : a % p = 0 := hsq ⟨a % p, Nat.mod_lt a (by omega)⟩ ha_mod
      let a' := a / p
      have ha_eq : a = p * a' := by
        dsimp only [a']
        have hdiv := Nat.div_add_mod a p
        omega
      have hcancel1 : p * a' * a' = q * b * b := by
        rw [ha_eq] at heq
        have hL : p * a' * (p * a') = p * (p * a' * a') := by
          simp only [Nat.mul_assoc]
          rw [Nat.mul_left_comm a' p a']
        have hR : p * q * b * b = p * (q * b * b) := by
          simp only [Nat.mul_assoc]
        rw [hL, hR] at heq
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) heq
      have hb_mod : (q * ((b % p) * (b % p))) % p = 0 := by
        have h1 : (q * (b * b)) % p = (q * ((b % p) * (b % p))) % p := by
          rw [Nat.mul_mod q (b * b), Nat.mul_mod b b, ← Nat.mul_mod]
        rw [← h1, ← Nat.mul_assoc q b b, ← hcancel1]
        have h2 : p * a' * a' = p * (a' * a') := Nat.mul_assoc p a' a'
        rw [h2, Nat.mul_mod_right]
      have hb0 : b % p = 0 := hqsq ⟨b % p, Nat.mod_lt b (by omega)⟩ hb_mod
      let b' := b / p
      have hb_eq : b = p * b' := by
        dsimp only [b']
        have hdiv := Nat.div_add_mod b p
        omega
      have hb'_pos : 0 < b' := by
        cases hbp : b' with
        | zero => rw [hbp] at hb_eq; simp at hb_eq; omega
        | succ _ => omega
      have hb'_lt : b' < b := by
        have : 2 * b' ≤ p * b' := Nat.mul_le_mul_right b' hp
        omega
      have hcancel2 : a' * a' = p * q * b' * b' := by
        rw [hb_eq] at hcancel1
        have hL : p * a' * a' = p * (a' * a') := Nat.mul_assoc p a' a'
        have hR : q * (p * b') * (p * b') = p * (p * q * b' * b') := by
          simp only [Nat.mul_assoc]
          rw [Nat.mul_left_comm q p (b' * (p * b')), Nat.mul_left_comm b' p b',
              Nat.mul_left_comm q p (b' * b')]
        rw [hL, hR] at hcancel1
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hcancel1
      exact ih b' hb'_lt a' hb'_pos hcancel2
  intro m n hn heq
  have hnat_eq : m.natAbs * m.natAbs = p * q * n.natAbs * n.natAbs := by
    have h1 := congrArg Int.natAbs heq
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  exact hnat n.natAbs m.natAbs (by omega) hnat_eq

theorem isNonSquare_2 : IsNonSquareInt 2 :=
  nonsquare_of_prime_factor 2 1 (by decide) (by decide) (by decide)

theorem isNonSquare_3 : IsNonSquareInt 3 :=
  nonsquare_of_prime_factor 3 1 (by decide) (by decide) (by decide)

theorem isNonSquare_5 : IsNonSquareInt 5 :=
  nonsquare_of_prime_factor 5 1 (by decide) (by decide) (by decide)

theorem isNonSquare_11 : IsNonSquareInt 11 :=
  nonsquare_of_prime_factor 11 1 (by decide) (by decide) (by decide)

theorem isNonSquare_15 : IsNonSquareInt 15 :=
  nonsquare_of_prime_factor 3 5 (by decide) (by decide) (by decide)

theorem isNonSquare_33 : IsNonSquareInt 33 :=
  nonsquare_of_prime_factor 3 11 (by decide) (by decide) (by decide)

/-- **Quadratic Norm Zero Characterization (`quad_nonzero_norm_of_nonsquare`):**
    If `d` is not a square in `ℚ`, then `x.norm = 0 ↔ x = 0`, so `ℤ[√d]` is an integral domain! -/
theorem quad_nonzero_norm_of_nonsquare {d : Int} (hd : IsNonSquareInt d) (x : QuadInt d) :
    x.norm = 0 ↔ x = QuadInt.zero d := by
  cases x with | mk a b =>
  simp only [QuadInt.norm, QuadInt.zero, QuadInt.mk.injEq]
  constructor
  · intro h0
    have heq : a * a = d * b * b := by omega
    by_cases hb : b = 0
    · subst hb
      simp only [Int.mul_zero] at heq
      have ha : a = 0 := by
        cases Int.mul_eq_zero.mp heq with | inl h => exact h | inr h => exact h
      exact ⟨ha, rfl⟩
    · exact False.elim (hd a b hb heq)
  · rintro ⟨rfl, rfl⟩; simp

theorem quad_integral_domain {d : Int} (hd : IsNonSquareInt d) (x y : QuadInt d) :
    QuadInt.mul x y = QuadInt.zero d ↔ x = QuadInt.zero d ∨ y = QuadInt.zero d := by
  constructor
  · intro hmul
    have hn : (QuadInt.mul x y).norm = 0 := by rw [hmul]; simp [QuadInt.zero, QuadInt.norm]
    rw [QuadInt.quad_norm_mul] at hn
    rcases Int.mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((quad_nonzero_norm_of_nonsquare hd x).mp hx)
    · exact Or.inr ((quad_nonzero_norm_of_nonsquare hd y).mp hy)
  · rintro (rfl | rfl)
    · cases y; simp [QuadInt.mul, QuadInt.zero]
    · cases x; simp [QuadInt.mul, QuadInt.zero]

/-! ### Exact Biquadratic Ring `ℤ[√3, √5]` & Multiplicative Galois Norm -/

/-- Exact biquadratic integer `a + b√3 + c√5 + e√15 ∈ ℤ[√3, √5]`. -/
structure Biquad35 where
  a : Int
  b : Int
  c : Int
  e : Int
  deriving DecidableEq, Repr

namespace Biquad35

def zero : Biquad35 := ⟨0, 0, 0, 0⟩
def one : Biquad35 := ⟨1, 0, 0, 0⟩
def ofInt (k : Int) : Biquad35 := ⟨k, 0, 0, 0⟩
def add (x y : Biquad35) : Biquad35 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.e + y.e⟩
def neg (x : Biquad35) : Biquad35 := ⟨-x.a, -x.b, -x.c, -x.e⟩
def sub (x y : Biquad35) : Biquad35 := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.e - y.e⟩

def mul (x y : Biquad35) : Biquad35 :=
  ⟨x.a * y.a + 3 * x.b * y.b + 5 * x.c * y.c + 15 * x.e * y.e,
   x.a * y.b + x.b * y.a + 5 * x.c * y.e + 5 * x.e * y.c,
   x.a * y.c + x.c * y.a + 3 * x.b * y.e + 3 * x.e * y.b,
   x.a * y.e + x.e * y.a + x.b * y.c + x.c * y.b⟩

/-- The three non-trivial Galois automorphisms of `ℚ(√3, √5)/ℚ`. -/
def sigma1 (x : Biquad35) : Biquad35 := ⟨x.a, -x.b, x.c, -x.e⟩
def sigma2 (x : Biquad35) : Biquad35 := ⟨x.a, x.b, -x.c, -x.e⟩
def sigma3 (x : Biquad35) : Biquad35 := ⟨x.a, -x.b, -x.c, x.e⟩

/-- Exact Galois norm `N_{ℚ(√3,√5)/ℚ}(x) = (x · σ₁(x) · σ₂(x) · σ₃(x))_a ∈ ℤ`. -/
def norm (x : Biquad35) : Int :=
  (mul (mul x (sigma1 x)) (mul (sigma2 x) (sigma3 x))).a

theorem mul_comm (x y : Biquad35) : mul x y = mul y x := by
  cases x with | mk a1 b1 c1 e1 =>
  cases y with | mk a2 b2 c2 e2 =>
  simp only [mul, Biquad35.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : a1 * a2 = a2 * a1 := Int.mul_comm a1 a2
    have h2 : 3 * b1 * b2 = 3 * b2 * b1 := by rw [Int.mul_assoc 3, Int.mul_comm b1 b2, ← Int.mul_assoc]
    have h3 : 5 * c1 * c2 = 5 * c2 * c1 := by rw [Int.mul_assoc 5, Int.mul_comm c1 c2, ← Int.mul_assoc]
    have h4 : 15 * e1 * e2 = 15 * e2 * e1 := by rw [Int.mul_assoc 15, Int.mul_comm e1 e2, ← Int.mul_assoc]
    omega
  · have h1 : a1 * b2 = b2 * a1 := Int.mul_comm a1 b2
    have h2 : b1 * a2 = a2 * b1 := Int.mul_comm b1 a2
    have h3 : 5 * c1 * e2 = 5 * e2 * c1 := by rw [Int.mul_assoc 5, Int.mul_comm c1 e2, ← Int.mul_assoc]
    have h4 : 5 * e1 * c2 = 5 * c2 * e1 := by rw [Int.mul_assoc 5, Int.mul_comm e1 c2, ← Int.mul_assoc]
    omega
  · have h1 : a1 * c2 = c2 * a1 := Int.mul_comm a1 c2
    have h2 : c1 * a2 = a2 * c1 := Int.mul_comm c1 a2
    have h3 : 3 * b1 * e2 = 3 * e2 * b1 := by rw [Int.mul_assoc 3, Int.mul_comm b1 e2, ← Int.mul_assoc]
    have h4 : 3 * e1 * b2 = 3 * b2 * e1 := by rw [Int.mul_assoc 3, Int.mul_comm e1 b2, ← Int.mul_assoc]
    omega
  · have h1 : a1 * e2 = e2 * a1 := Int.mul_comm a1 e2
    have h2 : e1 * a2 = a2 * e1 := Int.mul_comm e1 a2
    have h3 : b1 * c2 = c2 * b1 := Int.mul_comm b1 c2
    have h4 : c1 * b2 = b2 * c1 := Int.mul_comm c1 b2
    omega

theorem sigma1_mul (x y : Biquad35) : sigma1 (mul x y) = mul (sigma1 x) (sigma1 y) := by
  cases x; cases y
  simp only [sigma1, mul, Biquad35.mk.injEq, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  exact ⟨trivial, by omega, trivial, by omega⟩

theorem sigma2_mul (x y : Biquad35) : sigma2 (mul x y) = mul (sigma2 x) (sigma2 y) := by
  cases x; cases y
  simp only [sigma2, mul, Biquad35.mk.injEq, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  exact ⟨trivial, trivial, by omega, by omega⟩

theorem sigma3_mul (x y : Biquad35) : sigma3 (mul x y) = mul (sigma3 x) (sigma3 y) := by
  cases x; cases y
  simp only [sigma3, mul, Biquad35.mk.injEq, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  exact ⟨trivial, by omega, by omega, trivial⟩

/-- View `Biquad35` as `QuadInt 5` over `QuadInt 3` to get associativity & norm cleanly! -/
private def toNested (x : Biquad35) : QuadInt 3 × QuadInt 3 :=
  (⟨x.a, x.b⟩, ⟨x.c, x.e⟩)

private def ofNested (p : QuadInt 3 × QuadInt 3) : Biquad35 :=
  ⟨p.1.a, p.1.b, p.2.a, p.2.b⟩

private def nestedMul (p q : QuadInt 3 × QuadInt 3) : QuadInt 3 × QuadInt 3 :=
  (QuadInt.add (QuadInt.mul p.1 q.1) (QuadInt.mul (QuadInt.ofInt 3 5) (QuadInt.mul p.2 q.2)),
   QuadInt.add (QuadInt.mul p.1 q.2) (QuadInt.mul p.2 q.1))

private theorem toNested_mul (x y : Biquad35) :
    toNested (mul x y) = nestedMul (toNested x) (toNested y) := by
  cases x with | mk a1 b1 c1 e1 =>
  cases y with | mk a2 b2 c2 e2 =>
  simp only [toNested, mul, nestedMul, QuadInt.add, QuadInt.mul, QuadInt.ofInt,
    Prod.mk.injEq, QuadInt.mk.injEq, Int.mul_add, Int.zero_mul, Int.mul_zero,
    Int.add_zero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 : 5 * (3 * e1 * e2) = 15 * e1 * e2 := by
      rw [Int.mul_assoc 3 e1 e2, Int.mul_assoc 15 e1 e2, ← Int.mul_assoc 5 3]; rfl
    have h2 : 5 * (c1 * c2) = 5 * c1 * c2 := (Int.mul_assoc 5 c1 c2).symm
    omega
  · have h1 : 5 * (c1 * e2) = 5 * c1 * e2 := (Int.mul_assoc 5 c1 e2).symm
    have h2 : 5 * (e1 * c2) = 5 * e1 * c2 := (Int.mul_assoc 5 e1 c2).symm
    omega
  · omega
  · omega

private theorem ofNested_toNested (x : Biquad35) : ofNested (toNested x) = x := by
  cases x; rfl

theorem mul_assoc (x y z : Biquad35) : mul (mul x y) z = mul x (mul y z) := by
  rw [← ofNested_toNested (mul (mul x y) z), ← ofNested_toNested (mul x (mul y z))]
  apply congrArg ofNested
  rw [toNested_mul, toNested_mul, toNested_mul, toNested_mul]
  rcases toNested x with ⟨x1, x2⟩
  rcases toNested y with ⟨y1, y2⟩
  rcases toNested z with ⟨z1, z2⟩
  have hQ_rdist : ∀ a b c : QuadInt 3,
      QuadInt.mul (QuadInt.add a b) c = QuadInt.add (QuadInt.mul a c) (QuadInt.mul b c) := by
    intro a b c; rw [QuadInt.mul_comm, QuadInt.left_distrib, QuadInt.mul_comm c a, QuadInt.mul_comm c b]
  have h5 : ∀ a b : QuadInt 3,
      QuadInt.mul (QuadInt.mul (QuadInt.ofInt 3 5) a) b =
      QuadInt.mul (QuadInt.ofInt 3 5) (QuadInt.mul a b) := fun a b => QuadInt.mul_assoc _ a b
  have h5r : ∀ a b : QuadInt 3,
      QuadInt.mul a (QuadInt.mul (QuadInt.ofInt 3 5) b) =
      QuadInt.mul (QuadInt.ofInt 3 5) (QuadInt.mul a b) := by
    intro a b; rw [← QuadInt.mul_assoc, QuadInt.mul_comm a, QuadInt.mul_assoc]
  have hadd4 : ∀ a b c d : QuadInt 3,
      QuadInt.add (QuadInt.add a b) (QuadInt.add c d) =
      QuadInt.add (QuadInt.add a c) (QuadInt.add b d) := by
    intro a b c d
    rw [QuadInt.add_assoc, ← QuadInt.add_assoc b c d, QuadInt.add_comm b c,
        QuadInt.add_assoc c b d, ← QuadInt.add_assoc a c]
  simp only [nestedMul, Prod.mk.injEq]
  constructor
  · simp only [QuadInt.left_distrib, hQ_rdist, QuadInt.mul_assoc, h5, h5r]
    rw [hadd4, QuadInt.add_comm (QuadInt.mul (QuadInt.ofInt 3 5) (QuadInt.mul x2 (QuadInt.mul y2 z1)))]
  · simp only [QuadInt.left_distrib, hQ_rdist, QuadInt.mul_assoc, h5, h5r]
    rw [hadd4, QuadInt.add_comm (QuadInt.mul (QuadInt.ofInt 3 5) (QuadInt.mul x2 (QuadInt.mul y2 z2)))]

/-- The partial product `x * σ₁(x)` lies in `ℤ[√5]` (its `√3` and `√15` components vanish). -/
theorem mul_sigma1_in_Zsqrt5 (x : Biquad35) :
    let p := mul x (sigma1 x)
    p.b = 0 ∧ p.e = 0 ∧
    p.a = x.a * x.a - 3 * x.b * x.b + 5 * x.c * x.c - 15 * x.e * x.e ∧
    p.c = 2 * (x.a * x.c - 3 * x.b * x.e) := by
  cases x with | mk a b c e =>
  simp only [mul, sigma1, Int.mul_neg]
  have h1 : b * a = a * b := Int.mul_comm b a
  have h2 : 5 * e * c = 5 * c * e := by rw [Int.mul_assoc 5, Int.mul_comm e c, ← Int.mul_assoc]
  have h3 : c * a = a * c := Int.mul_comm c a
  have h4 : 3 * e * b = 3 * b * e := by rw [Int.mul_assoc 3, Int.mul_comm e b, ← Int.mul_assoc]
  have h5 : e * a = a * e := Int.mul_comm e a
  have h6 : c * b = b * c := Int.mul_comm c b
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem norm_eq_quad5 (x : Biquad35) :
    let u := x.a * x.a - 3 * x.b * x.b + 5 * x.c * x.c - 15 * x.e * x.e
    let v := 2 * (x.a * x.c - 3 * x.b * x.e)
    mul (mul x (sigma1 x)) (mul (sigma2 x) (sigma3 x)) = ofInt (u * u - 5 * v * v) := by
  have hp1 := mul_sigma1_in_Zsqrt5 x
  have hsig : mul (sigma2 x) (sigma3 x) = sigma2 (mul x (sigma1 x)) := by
    rw [sigma2_mul]
    have h21 : sigma2 (sigma1 x) = sigma3 x := by cases x; simp [sigma1, sigma2, sigma3]
    rw [h21]
  rw [hsig]
  rcases hp1 with ⟨hb0, he0, ha_eq, hc_eq⟩
  cases h : mul x (sigma1 x) with | mk p_a p_b p_c p_e =>
  rw [h] at hb0 he0 ha_eq hc_eq
  dsimp only at hb0 he0 ha_eq hc_eq
  subst hb0 he0
  simp only [sigma2, mul, ofInt, Biquad35.mk.injEq, Int.mul_neg,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.neg_zero]
  rw [ha_eq, hc_eq]
  refine ⟨by omega, trivial, ?_, trivial⟩
  rw [Int.mul_comm]; omega

/-- **Multiplicativity of the Biquadratic Galois Norm (`biquad35_norm_mul`):**
    `N_{ℚ(√3,√5)/ℚ}(x * y) = N(x) * N(y)`. -/
theorem biquad35_norm_mul (x y : Biquad35) : norm (mul x y) = norm x * norm y := by
  have hxy : mul (mul (mul x y) (sigma1 (mul x y))) (mul (sigma2 (mul x y)) (sigma3 (mul x y))) =
      ofInt (norm (mul x y)) := by
    have h := norm_eq_quad5 (mul x y)
    have ha : (ofInt (norm (mul x y))).a = (mul (mul (mul x y) (sigma1 (mul x y)))
        (mul (sigma2 (mul x y)) (sigma3 (mul x y)))).a := rfl
    rw [h] at ha ⊢
    simpa [ofInt] using congrArg ofInt ha.symm
  have hx : mul (mul x (sigma1 x)) (mul (sigma2 x) (sigma3 x)) = ofInt (norm x) := by
    have h := norm_eq_quad5 x
    have ha : norm x = (mul (mul x (sigma1 x)) (mul (sigma2 x) (sigma3 x))).a := rfl
    rw [h] at ha ⊢; simpa [ofInt] using congrArg ofInt ha.symm
  have hy : mul (mul y (sigma1 y)) (mul (sigma2 y) (sigma3 y)) = ofInt (norm y) := by
    have h := norm_eq_quad5 y
    have ha : norm y = (mul (mul y (sigma1 y)) (mul (sigma2 y) (sigma3 y))).a := rfl
    rw [h] at ha ⊢; simpa [ofInt] using congrArg ofInt ha.symm
  have hrearr :
      mul (mul (mul x y) (sigma1 (mul x y))) (mul (sigma2 (mul x y)) (sigma3 (mul x y))) =
      mul (mul (mul x (sigma1 x)) (mul (sigma2 x) (sigma3 x)))
          (mul (mul y (sigma1 y)) (mul (sigma2 y) (sigma3 y))) := by
    rw [sigma1_mul, sigma2_mul, sigma3_mul]
    have swap4 : ∀ a b c d : Biquad35, mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
      intro a b c d
      rw [mul_assoc, ← mul_assoc b c d, mul_comm b c, mul_assoc c b d, ← mul_assoc a c]
    rw [swap4 x y (sigma1 x) (sigma1 y), swap4 (sigma2 x) (sigma2 y) (sigma3 x) (sigma3 y),
        swap4 (mul x (sigma1 x)) (mul y (sigma1 y)) (mul (sigma2 x) (sigma3 x)) (mul (sigma2 y) (sigma3 y))]
  rw [hxy, hx, hy] at hrearr
  have ha := congrArg Biquad35.a hrearr
  simpa [ofInt, mul] using ha

/-- **Integral Domain Property of `ℤ[√3, √5]`:** `biquad35Norm x = 0 ↔ x = 0`! -/
theorem biquad35_norm_eq_zero_iff (x : Biquad35) : norm x = 0 ↔ x = zero := by
  constructor
  · intro h0
    have hq := norm_eq_quad5 x
    have hnorm_eq : norm x =
        (x.a * x.a - 3 * x.b * x.b + 5 * x.c * x.c - 15 * x.e * x.e) *
        (x.a * x.a - 3 * x.b * x.b + 5 * x.c * x.c - 15 * x.e * x.e) -
        5 * (2 * (x.a * x.c - 3 * x.b * x.e)) * (2 * (x.a * x.c - 3 * x.b * x.e)) := by
      unfold norm; rw [hq]; rfl
    rw [h0] at hnorm_eq
    let u := x.a * x.a - 3 * x.b * x.b + 5 * x.c * x.c - 15 * x.e * x.e
    let v := 2 * (x.a * x.c - 3 * x.b * x.e)
    have huv0 : (⟨u, v⟩ : QuadInt 5).norm = 0 := hnorm_eq.symm
    have huv_zero := (quad_nonzero_norm_of_nonsquare isNonSquare_5 ⟨u, v⟩).mp huv0
    have hu0 : x.a * x.a - 3 * x.b * x.b + 5 * x.c * x.c - 15 * x.e * x.e = 0 :=
      congrArg QuadInt.a huv_zero
    have hv0 : 2 * (x.a * x.c - 3 * x.b * x.e) = 0 :=
      congrArg QuadInt.b huv_zero
    have hac : x.a * x.c = 3 * x.b * x.e := by omega
    -- Factor: `(a² - 3b²)(a² - 15e²) = a²(a² - 3b² - 15e²) + 45 b²e² = a²(-5c²) + 5(3be)² = 0`!
    have hfact : (x.a * x.a - 3 * x.b * x.b) * (x.a * x.a - 15 * x.e * x.e) = 0 := by
      have hsq : (x.a * x.c) * (x.a * x.c) = (3 * x.b * x.e) * (3 * x.b * x.e) := by rw [hac]
      have h1 : (x.a * x.a) * (5 * x.c * x.c) = 5 * ((x.a * x.c) * (x.a * x.c)) := by
        rw [Int.mul_assoc 5 x.c x.c, Int.mul_left_comm (x.a * x.a) 5 (x.c * x.c)]
        congr 1
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm x.c x.a x.c]
      have h2 : (3 * x.b * x.b) * (15 * x.e * x.e) = 5 * ((3 * x.b * x.e) * (3 * x.b * x.e)) := by
        have hl : (3 * x.b * x.b) * (15 * x.e * x.e) = 45 * (x.b * x.b * (x.e * x.e)) := by
          rw [Int.mul_assoc 3 x.b x.b, Int.mul_assoc 15 x.e x.e,
              Int.mul_assoc 3 (x.b * x.b), Int.mul_left_comm (x.b * x.b) 15 (x.e * x.e),
              ← Int.mul_assoc 3 15]
          rfl
        have hr : 5 * ((3 * x.b * x.e) * (3 * x.b * x.e)) = 45 * (x.b * x.b * (x.e * x.e)) := by
          rw [Int.mul_assoc 3 x.b x.e, Int.mul_assoc 3 (x.b * x.e),
              Int.mul_left_comm (x.b * x.e) 3 (x.b * x.e), ← Int.mul_assoc 3 3,
              ← Int.mul_assoc 5 (3 * 3)]
          have h45 : (5 * (3 * 3) : Int) = 45 := rfl
          rw [h45]
          congr 1
          rw [Int.mul_assoc x.b x.e (x.b * x.e), Int.mul_left_comm x.e x.b x.e,
              ← Int.mul_assoc x.b x.b (x.e * x.e)]
        rw [hl, hr]
      have h3 : (x.a * x.a - 3 * x.b * x.b) * (x.a * x.a - 15 * x.e * x.e) =
          (x.a * x.a) * (x.a * x.a - 3 * x.b * x.b - 15 * x.e * x.e) +
          (3 * x.b * x.b) * (15 * x.e * x.e) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have hc : (3 * x.b * x.b) * (x.a * x.a) = (x.a * x.a) * (3 * x.b * x.b) := Int.mul_comm _ _
        omega
      have hu' : x.a * x.a - 3 * x.b * x.b - 15 * x.e * x.e = -(5 * x.c * x.c) := by omega
      rw [h3, hu', Int.mul_neg, h1, h2, hsq]
      omega
    rcases Int.mul_eq_zero.mp hfact with h3 | h15
    · have hab := (quad_nonzero_norm_of_nonsquare isNonSquare_3 ⟨x.a, x.b⟩).mp h3
      have ha0 : x.a = 0 := congrArg QuadInt.a hab
      have hb0 : x.b = 0 := congrArg QuadInt.b hab
      rw [ha0, hb0] at hu0
      have hce0 : (⟨x.c, x.e⟩ : QuadInt 3).norm = 0 := by
        simp only [QuadInt.norm]
        have h5c : 5 * x.c * x.c = 5 * (x.c * x.c) := Int.mul_assoc 5 x.c x.c
        have h15e : 15 * x.e * x.e = 5 * (3 * x.e * x.e) := by
          rw [Int.mul_assoc 3 x.e x.e, ← Int.mul_assoc 5 3, Int.mul_assoc 15 x.e x.e]; rfl
        omega
      have hce := (quad_nonzero_norm_of_nonsquare isNonSquare_3 ⟨x.c, x.e⟩).mp hce0
      cases x; simp only [zero, Biquad35.mk.injEq] at ha0 hb0 hce ⊢
      exact ⟨ha0, hb0, congrArg QuadInt.a hce, congrArg QuadInt.b hce⟩
    · have hae := (quad_nonzero_norm_of_nonsquare isNonSquare_15 ⟨x.a, x.e⟩).mp h15
      have ha0 : x.a = 0 := congrArg QuadInt.a hae
      have he0 : x.e = 0 := congrArg QuadInt.b hae
      rw [ha0, he0] at hu0
      have hbc0 : (⟨3 * x.b, x.c⟩ : QuadInt 15).norm = 0 := by
        simp only [QuadInt.norm]
        have h9 : (3 * x.b) * (3 * x.b) = 3 * (3 * x.b * x.b) := by
          rw [Int.mul_assoc 3 x.b (3 * x.b), Int.mul_left_comm x.b 3 x.b, Int.mul_assoc 3 x.b x.b]
        have h15c : 15 * x.c * x.c = 3 * (5 * x.c * x.c) := by
          rw [Int.mul_assoc 5 x.c x.c, ← Int.mul_assoc 3 5, Int.mul_assoc 15 x.c x.c]; rfl
        omega
      have hbc := (quad_nonzero_norm_of_nonsquare isNonSquare_15 ⟨3 * x.b, x.c⟩).mp hbc0
      have hb0 : x.b = 0 := by have := congrArg QuadInt.a hbc; simp [QuadInt.zero] at this; omega
      have hc0 : x.c = 0 := congrArg QuadInt.b hbc
      cases x; simp only [zero, Biquad35.mk.injEq] at ha0 hb0 hc0 he0 ⊢
      exact ⟨ha0, hb0, hc0, he0⟩
  · rintro rfl; rfl

end Biquad35

/-- Explicit irrationality certificates for `√3`, `√5`, `√15`. -/
theorem sqrt3_irrational (p q : Int) (hq : q ≠ 0) : p * p ≠ 3 * q * q := isNonSquare_3 p q hq
theorem sqrt5_irrational (p q : Int) (hq : q ≠ 0) : p * p ≠ 5 * q * q := isNonSquare_5 p q hq
theorem sqrt15_irrational (p q : Int) (hq : q ≠ 0) : p * p ≠ 15 * q * q := isNonSquare_15 p q hq

/-! ## Part 3: Rational `SO(2)` Rotations & Exact Moser Spindle in `ℤ[√3, √11]` (`B1`/`E11`) -/

/-- Exact rational `SO(2)` rotation parameterized by `(m, n) ∈ ℤ²`:
    `cos θ = (m² - n²) / (m² + n²)`, `sin θ = 2mn / (m² + n²)`. -/
structure RatRot where
  m : Int
  n : Int
  deriving DecidableEq, Repr

def rotCosNum (r : RatRot) : Int := r.m * r.m - r.n * r.n
def rotSinNum (r : RatRot) : Int := 2 * r.m * r.n
def rotDen (r : RatRot) : Int := r.m * r.m + r.n * r.n

def rotComp (r1 r2 : RatRot) : RatRot :=
  ⟨r1.m * r2.m - r1.n * r2.n, r1.m * r2.n + r1.n * r2.m⟩

def applyRot (r : RatRot) (p : Int × Int) : Int × Int :=
  (rotCosNum r * p.1 - rotSinNum r * p.2, rotSinNum r * p.1 + rotCosNum r * p.2)

def sqDistInt (p q : Int × Int) : Int :=
  (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)

/-- Exact Pythagorean identity: `(m² - n²)² + (2mn)² = (m² + n²)²`. -/
theorem ratRot_pythagorean (r : RatRot) :
    rotCosNum r * rotCosNum r + rotSinNum r * rotSinNum r = rotDen r * rotDen r := by
  cases r with | mk m n =>
  simp only [rotCosNum, rotSinNum, rotDen, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  have h1 : (n * n) * (m * m) = (m * m) * (n * n) := Int.mul_comm _ _
  have h2 : (2 * m * n) * (2 * m * n) = 4 * ((m * m) * (n * n)) := by
    rw [Int.mul_assoc 2 m n, Int.mul_assoc 2 (m * n),
        Int.mul_left_comm (m * n) 2 (m * n), ← Int.mul_assoc 2 2]
    congr 1
    rw [Int.mul_assoc m n (m * n), Int.mul_left_comm n m n, ← Int.mul_assoc m m (n * n)]
  omega

/-- Exact Gaussian-norm denominator multiplicativity for rational rotation composition. -/
theorem rotComp_den (r1 r2 : RatRot) : rotDen (rotComp r1 r2) = rotDen r1 * rotDen r2 := by
  cases r1 with | mk m1 n1 =>
  cases r2 with | mk m2 n2 =>
  simp only [rotComp, rotDen, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  have h1 : (m1 * m2) * (m1 * m2) = (m1 * m1) * (m2 * m2) := by
    rw [Int.mul_assoc m1 m2, Int.mul_left_comm m2 m1 m2, ← Int.mul_assoc m1 m1]
  have h2 : (n1 * n2) * (n1 * n2) = (n1 * n1) * (n2 * n2) := by
    rw [Int.mul_assoc n1 n2, Int.mul_left_comm n2 n1 n2, ← Int.mul_assoc n1 n1]
  have h3 : (m1 * n2) * (m1 * n2) = (m1 * m1) * (n2 * n2) := by
    rw [Int.mul_assoc m1 n2, Int.mul_left_comm n2 m1 n2, ← Int.mul_assoc m1 m1]
  have h4 : (n1 * m2) * (n1 * m2) = (n1 * n1) * (m2 * m2) := by
    rw [Int.mul_assoc n1 m2, Int.mul_left_comm m2 n1 m2, ← Int.mul_assoc n1 n1]
  have h5 : (m1 * m2) * (n1 * n2) = (m1 * n2) * (n1 * m2) := by
    rw [Int.mul_assoc m1 m2, Int.mul_assoc m1 n2, Int.mul_left_comm m2 n1 n2,
        Int.mul_comm m2 n2, Int.mul_left_comm n2 n1 m2]
  have h6 : (n1 * n2) * (m1 * m2) = (m1 * m2) * (n1 * n2) := Int.mul_comm _ _
  have h7 : (n1 * m2) * (m1 * n2) = (m1 * n2) * (n1 * m2) := Int.mul_comm _ _
  omega

/-- Exact angle-addition composition law for `rotComp`. -/
theorem rotComp_cos_sin (r1 r2 : RatRot) :
    rotCosNum (rotComp r1 r2) = rotCosNum r1 * rotCosNum r2 - rotSinNum r1 * rotSinNum r2 ∧
    rotSinNum (rotComp r1 r2) = rotSinNum r1 * rotCosNum r2 + rotCosNum r1 * rotSinNum r2 := by
  cases r1 with | mk m1 n1 =>
  cases r2 with | mk m2 n2 =>
  simp only [rotComp, rotCosNum, rotSinNum, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  have h1 : (m1 * m2) * (m1 * m2) = (m1 * m1) * (m2 * m2) := by
    rw [Int.mul_assoc m1 m2, Int.mul_left_comm m2 m1 m2, ← Int.mul_assoc m1 m1]
  have h2 : (n1 * n2) * (n1 * n2) = (n1 * n1) * (n2 * n2) := by
    rw [Int.mul_assoc n1 n2, Int.mul_left_comm n2 n1 n2, ← Int.mul_assoc n1 n1]
  have h3 : (m1 * n2) * (m1 * n2) = (m1 * m1) * (n2 * n2) := by
    rw [Int.mul_assoc m1 n2, Int.mul_left_comm n2 m1 n2, ← Int.mul_assoc m1 m1]
  have h4 : (n1 * m2) * (n1 * m2) = (n1 * n1) * (m2 * m2) := by
    rw [Int.mul_assoc n1 m2, Int.mul_left_comm m2 n1 m2, ← Int.mul_assoc n1 n1]
  have h5 : (m1 * m2) * (n1 * n2) = (m1 * n2) * (n1 * m2) := by
    rw [Int.mul_assoc m1 m2, Int.mul_assoc m1 n2, Int.mul_left_comm m2 n1 n2,
        Int.mul_comm m2 n2, Int.mul_left_comm n2 n1 m2]
  have h6 : (n1 * n2) * (m1 * m2) = (m1 * m2) * (n1 * n2) := Int.mul_comm _ _
  have h7 : (n1 * m2) * (m1 * n2) = (m1 * n2) * (n1 * m2) := Int.mul_comm _ _
  have h8 : (2 * m1 * n1) * (2 * m2 * n2) = 4 * ((m1 * m2) * (n1 * n2)) := by
    rw [Int.mul_assoc 2 m1 n1, Int.mul_assoc 2 m2 n2, Int.mul_assoc 2 (m1 * n1),
        Int.mul_left_comm (m1 * n1) 2 (m2 * n2), ← Int.mul_assoc 2 2]
    congr 1
    rw [Int.mul_assoc m1 n1 (m2 * n2), Int.mul_left_comm n1 m2 n2, ← Int.mul_assoc m1 m2 (n1 * n2)]
  constructor
  · omega
  · have s1 : 2 * (m1 * m2) * (m1 * n2) = (m1 * m1) * (2 * m2 * n2) := by
      rw [Int.mul_assoc 2 (m1 * m2), Int.mul_assoc 2 m2 n2, Int.mul_left_comm (m1 * m1) 2 (m2 * n2)]
      congr 1
      rw [Int.mul_assoc m1 m2 (m1 * n2), Int.mul_left_comm m2 m1 n2, ← Int.mul_assoc m1 m1 (m2 * n2)]
    have s2 : 2 * (m1 * m2) * (n1 * m2) = (2 * m1 * n1) * (m2 * m2) := by
      rw [Int.mul_assoc 2 (m1 * m2), Int.mul_assoc 2 m1 n1, Int.mul_assoc 2 (m1 * n1)]
      congr 1
      rw [Int.mul_assoc m1 m2 (n1 * m2), Int.mul_left_comm m2 n1 m2, ← Int.mul_assoc m1 n1 (m2 * m2)]
    have s3 : 2 * (n1 * n2) * (m1 * n2) = (2 * m1 * n1) * (n2 * n2) := by
      rw [Int.mul_assoc 2 (n1 * n2), Int.mul_assoc 2 m1 n1, Int.mul_assoc 2 (m1 * n1)]
      congr 1
      rw [Int.mul_assoc n1 n2 (m1 * n2), Int.mul_left_comm n2 m1 n2,
          Int.mul_left_comm n1 m1 (n2 * n2), ← Int.mul_assoc m1 n1 (n2 * n2)]
    have s4 : 2 * (n1 * n2) * (n1 * m2) = (n1 * n1) * (2 * m2 * n2) := by
      rw [Int.mul_assoc 2 (n1 * n2), Int.mul_assoc 2 m2 n2, Int.mul_left_comm (n1 * n1) 2 (m2 * n2)]
      congr 1
      rw [Int.mul_assoc n1 n2 (n1 * m2), Int.mul_left_comm n2 n1 m2,
          ← Int.mul_assoc n1 n1 (n2 * m2), Int.mul_comm n2 m2]
    omega

/-- Exact action-composition law: `applyRot r1 (applyRot r2 p) = applyRot (rotComp r1 r2) p`. -/
theorem applyRot_comp (r1 r2 : RatRot) (p : Int × Int) :
    applyRot r1 (applyRot r2 p) = applyRot (rotComp r1 r2) p := by
  have ⟨hcos, hsin⟩ := rotComp_cos_sin r1 r2
  cases p with | mk x y =>
  simp only [applyRot, hcos, hsin, Prod.mk.injEq, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  constructor
  · have h1 : rotCosNum r1 * (rotCosNum r2 * x) = rotCosNum r1 * rotCosNum r2 * x := (Int.mul_assoc _ _ _).symm
    have h2 : rotCosNum r1 * (rotSinNum r2 * y) = rotCosNum r1 * rotSinNum r2 * y := (Int.mul_assoc _ _ _).symm
    have h3 : rotSinNum r1 * (rotSinNum r2 * x) = rotSinNum r1 * rotSinNum r2 * x := (Int.mul_assoc _ _ _).symm
    have h4 : rotSinNum r1 * (rotCosNum r2 * y) = rotSinNum r1 * rotCosNum r2 * y := (Int.mul_assoc _ _ _).symm
    omega
  · have h1 : rotSinNum r1 * (rotCosNum r2 * x) = rotSinNum r1 * rotCosNum r2 * x := (Int.mul_assoc _ _ _).symm
    have h2 : rotSinNum r1 * (rotSinNum r2 * y) = rotSinNum r1 * rotSinNum r2 * y := (Int.mul_assoc _ _ _).symm
    have h3 : rotCosNum r1 * (rotSinNum r2 * x) = rotCosNum r1 * rotSinNum r2 * x := (Int.mul_assoc _ _ _).symm
    have h4 : rotCosNum r1 * (rotCosNum r2 * y) = rotCosNum r1 * rotCosNum r2 * y := (Int.mul_assoc _ _ _).symm
    omega

/-- **Exact Scaled Squared-Distance Preservation under Rational `SO(2)` Rotations:**
    `sqDistInt (applyRot r p) (applyRot r q) = (rotDen r)² * sqDistInt p q`. -/
theorem applyRot_preserves_sqDist (r : RatRot) (p q : Int × Int) :
    sqDistInt (applyRot r p) (applyRot r q) = (rotDen r * rotDen r) * sqDistInt p q := by
  have hpyth := ratRot_pythagorean r
  cases p with | mk x1 y1 =>
  cases q with | mk x2 y2 =>
  let c := rotCosNum r
  let s := rotSinNum r
  let dx := x1 - x2
  let dy := y1 - y2
  have hpyth' : c * c + s * s = rotDen r * rotDen r := hpyth
  have hdx : (c * x1 - s * y1) - (c * x2 - s * y2) = c * dx - s * dy := by
    simp only [dx, dy, Int.mul_sub]; omega
  have hdy : (s * x1 + c * y1) - (s * x2 + c * y2) = s * dx + c * dy := by
    simp only [dx, dy, Int.mul_sub]; omega
  change ((c * x1 - s * y1) - (c * x2 - s * y2)) * ((c * x1 - s * y1) - (c * x2 - s * y2)) +
         ((s * x1 + c * y1) - (s * x2 + c * y2)) * ((s * x1 + c * y1) - (s * x2 + c * y2)) =
         (rotDen r * rotDen r) * (dx * dx + dy * dy)
  rw [hdx, hdy, ← hpyth']
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  have h1 : (c * dx) * (c * dx) = (c * c) * (dx * dx) := by
    rw [Int.mul_assoc c dx, Int.mul_left_comm dx c dx, ← Int.mul_assoc c c]
  have h2 : (s * dy) * (s * dy) = (s * s) * (dy * dy) := by
    rw [Int.mul_assoc s dy, Int.mul_left_comm dy s dy, ← Int.mul_assoc s s]
  have h3 : (s * dx) * (s * dx) = (s * s) * (dx * dx) := by
    rw [Int.mul_assoc s dx, Int.mul_left_comm dx s dx, ← Int.mul_assoc s s]
  have h4 : (c * dy) * (c * dy) = (c * c) * (dy * dy) := by
    rw [Int.mul_assoc c dy, Int.mul_left_comm dy c dy, ← Int.mul_assoc c c]
  have h5 : (c * dx) * (s * dy) = (s * dx) * (c * dy) := by
    rw [Int.mul_assoc c dx, Int.mul_assoc s dx, Int.mul_left_comm dx s dy,
        Int.mul_left_comm dx c dy, Int.mul_left_comm c s (dx * dy)]
  have h6 : (s * dy) * (c * dx) = (c * dx) * (s * dy) := Int.mul_comm _ _
  have h7 : (c * dy) * (s * dx) = (s * dx) * (c * dy) := Int.mul_comm _ _
  omega

/-! ### Exact 60° / Moser Spindle Coordinates in `ℤ[√3, √11]` (ZERO Floating-Point Error) -/

/-- Exact biquadratic integer `a + b√3 + c√11 + e√33 ∈ ℤ[√3, √11]`. -/
structure Biquad311 where
  a : Int
  b : Int
  c : Int
  e : Int
  deriving DecidableEq, Repr

namespace Biquad311

def add (x y : Biquad311) : Biquad311 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.e + y.e⟩
def sub (x y : Biquad311) : Biquad311 := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.e - y.e⟩
def mul (x y : Biquad311) : Biquad311 :=
  ⟨x.a * y.a + 3 * x.b * y.b + 11 * x.c * y.c + 33 * x.e * y.e,
   x.a * y.b + x.b * y.a + 11 * x.c * y.e + 11 * x.e * y.c,
   x.a * y.c + x.c * y.a + 3 * x.b * y.e + 3 * x.e * y.b,
   x.a * y.e + x.e * y.a + x.b * y.c + x.c * y.b⟩
def sqDist (p q : Biquad311 × Biquad311) : Biquad311 :=
  let dx := sub p.1 q.1
  let dy := sub p.2 q.2
  add (mul dx dx) (mul dy dy)

end Biquad311

/-- Exact scaled Moser spindle vertices in `ℤ[√3, √11]²` (common denominator `12`, so unit distance
    equals exact algebraic squared distance `144 = ⟨144, 0, 0, 0⟩`):
    - `v0 = (0, 0)`
    - `v1 = (-3 + √33, 3√11 + √3)`
    - `v2 = (-3 - √33, 3√11 - √3)`
    - `v3 = (-6, 6√11)`
    - `v4 = (3 - √33, 3√11 + √3)`
    - `v5 = (3 + √33, 3√11 - √3)`
    - `v6 = (6, 6√11)` -/
def moserVertex : Fin 7 → Biquad311 × Biquad311
  | ⟨0, _⟩ => (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | ⟨1, _⟩ => (⟨-3, 0, 0, 1⟩, ⟨0, 1, 3, 0⟩)
  | ⟨2, _⟩ => (⟨-3, 0, 0, -1⟩, ⟨0, -1, 3, 0⟩)
  | ⟨3, _⟩ => (⟨-6, 0, 0, 0⟩, ⟨0, 0, 6, 0⟩)
  | ⟨4, _⟩ => (⟨3, 0, 0, -1⟩, ⟨0, 1, 3, 0⟩)
  | ⟨5, _⟩ => (⟨3, 0, 0, 1⟩, ⟨0, -1, 3, 0⟩)
  | ⟨6, _⟩ => (⟨6, 0, 0, 0⟩, ⟨0, 0, 6, 0⟩)

/-- The exact 11 unit-distance edges of the Moser spindle. -/
def moserEdges : List (Fin 7 × Fin 7) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩),
   (⟨0, by decide⟩, ⟨2, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩),
   (⟨1, by decide⟩, ⟨3, by decide⟩),
   (⟨2, by decide⟩, ⟨3, by decide⟩),
   (⟨0, by decide⟩, ⟨4, by decide⟩),
   (⟨0, by decide⟩, ⟨5, by decide⟩),
   (⟨4, by decide⟩, ⟨5, by decide⟩),
   (⟨4, by decide⟩, ⟨6, by decide⟩),
   (⟨5, by decide⟩, ⟨6, by decide⟩),
   (⟨3, by decide⟩, ⟨6, by decide⟩)]

/-- **Exact Algebraic Unit-Distance Verification of the Moser Spindle (ZERO Floating-Point Error):**
    Every one of the 11 edges of the Moser spindle in `(1/12)ℤ[√3, √11]²` has exact algebraic
    squared distance `12² = 144` (verified by kernel `rfl` / `decide`)! -/
theorem moserSpindle_all_unit_distances :
    ∀ e ∈ moserEdges, Biquad311.sqDist (moserVertex e.1) (moserVertex e.2) = ⟨144, 0, 0, 0⟩ := by
  decide

/-- Exact 60° rotation in `(1/2)ℤ[√3]²`: `(x, y) ↦ (x - √3 y, √3 x + y)` scales squared distance
    by exactly `4 = 2²`! -/
def rot60 (p : QuadInt 3 × QuadInt 3) : QuadInt 3 × QuadInt 3 :=
  let s3 : QuadInt 3 := ⟨0, 1⟩
  (QuadInt.sub p.1 (QuadInt.mul s3 p.2), QuadInt.add (QuadInt.mul s3 p.1) p.2)

theorem rot60_preserves_sqDist (p q : QuadInt 3 × QuadInt 3) :
    let dp := (QuadInt.sub p.1 q.1, QuadInt.sub p.2 q.2)
    let dr := (QuadInt.sub (rot60 p).1 (rot60 q).1, QuadInt.sub (rot60 p).2 (rot60 q).2)
    QuadInt.add (QuadInt.mul dr.1 dr.1) (QuadInt.mul dr.2 dr.2) =
    QuadInt.mul (QuadInt.ofInt 3 4) (QuadInt.add (QuadInt.mul dp.1 dp.1) (QuadInt.mul dp.2 dp.2)) := by
  let s3 : QuadInt 3 := ⟨0, 1⟩
  let dx := QuadInt.sub p.1 q.1
  let dy := QuadInt.sub p.2 q.2
  have hdr1 : QuadInt.sub (rot60 p).1 (rot60 q).1 = QuadInt.sub dx (QuadInt.mul s3 dy) := by
    rcases p with ⟨⟨x1a, x1b⟩, ⟨y1a, y1b⟩⟩; rcases q with ⟨⟨x2a, x2b⟩, ⟨y2a, y2b⟩⟩
    simp only [rot60, s3, dx, dy, QuadInt.sub, QuadInt.mul, QuadInt.mk.injEq]; exact ⟨by omega, by omega⟩
  have hdr2 : QuadInt.sub (rot60 p).2 (rot60 q).2 = QuadInt.add (QuadInt.mul s3 dx) dy := by
    rcases p with ⟨⟨x1a, x1b⟩, ⟨y1a, y1b⟩⟩; rcases q with ⟨⟨x2a, x2b⟩, ⟨y2a, y2b⟩⟩
    simp only [rot60, s3, dx, dy, QuadInt.sub, QuadInt.add, QuadInt.mul, QuadInt.mk.injEq]; exact ⟨by omega, by omega⟩
  have hmain : ∀ u v : QuadInt 3,
      QuadInt.add (QuadInt.mul (QuadInt.sub u (QuadInt.mul s3 v)) (QuadInt.sub u (QuadInt.mul s3 v)))
                  (QuadInt.mul (QuadInt.add (QuadInt.mul s3 u) v) (QuadInt.add (QuadInt.mul s3 u) v)) =
      QuadInt.mul (QuadInt.ofInt 3 4) (QuadInt.add (QuadInt.mul u u) (QuadInt.mul v v)) := by
    intro ⟨ua, ub⟩ ⟨va, vb⟩
    simp only [s3, QuadInt.sub, QuadInt.add, QuadInt.mul, QuadInt.ofInt, QuadInt.mk.injEq,
      Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.one_mul, Int.mul_one]
    constructor
    · simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
      have h1 : (3 * vb) * ua = 3 * (ua * vb) := by rw [Int.mul_assoc, Int.mul_comm vb ua]
      have h2 : ua * (3 * vb) = 3 * (ua * vb) := by rw [Int.mul_left_comm]
      have h3 : (3 * vb) * (3 * vb) = 9 * (vb * vb) := by
        rw [Int.mul_assoc 3 vb (3 * vb), Int.mul_left_comm vb 3 vb, ← Int.mul_assoc 3 3]; rfl
      have h4 : (3 * ub) * (3 * ub) = 9 * (ub * ub) := by
        rw [Int.mul_assoc 3 ub (3 * ub), Int.mul_left_comm ub 3 ub, ← Int.mul_assoc 3 3]; rfl
      have h5 : (3 * ub) * va = 3 * (ub * va) := Int.mul_assoc 3 ub va
      have h6 : va * (3 * ub) = 3 * (ub * va) := by rw [Int.mul_left_comm, Int.mul_comm va ub]
      have h7 : 3 * ub * ub = 3 * (ub * ub) := Int.mul_assoc 3 ub ub
      have h8 : 3 * vb * vb = 3 * (vb * vb) := Int.mul_assoc 3 vb vb
      have h9 : 3 * ub * va = 3 * (ub * va) := Int.mul_assoc 3 ub va
      have h10 : 3 * va * ub = 3 * (ub * va) := by rw [Int.mul_assoc 3, Int.mul_comm va ub]
      have h11 : 3 * va * va = 3 * (va * va) := Int.mul_assoc 3 va va
      have h12 : 3 * ua * ua = 3 * (ua * ua) := Int.mul_assoc 3 ua ua
      have h13 : 3 * ua * vb = 3 * (ua * vb) := Int.mul_assoc 3 ua vb
      have h14 : 3 * vb * ua = 3 * (ua * vb) := by rw [Int.mul_assoc 3, Int.mul_comm vb ua]
      omega
    · simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
      have h1 : (3 * vb) * ub = 3 * (vb * ub) := Int.mul_assoc 3 vb ub
      have h2 : (3 * vb) * va = 3 * (vb * va) := Int.mul_assoc 3 vb va
      have h3 : ub * (3 * vb) = 3 * (vb * ub) := by rw [Int.mul_left_comm, Int.mul_comm ub vb]
      have h4 : va * (3 * vb) = 3 * (vb * va) := by rw [Int.mul_left_comm, Int.mul_comm va vb]
      have h5 : (3 * ub) * ua = 3 * (ub * ua) := Int.mul_assoc 3 ub ua
      have h6 : (3 * ub) * vb = 3 * (vb * ub) := by rw [Int.mul_assoc 3 ub vb, Int.mul_comm ub vb]
      have h7 : ua * (3 * ub) = 3 * (ub * ua) := by rw [Int.mul_left_comm, Int.mul_comm ua ub]
      have h8 : vb * (3 * ub) = 3 * (vb * ub) := Int.mul_left_comm vb 3 ub
      have h9 : ub * ua = ua * ub := Int.mul_comm ub ua
      have h10 : vb * va = va * vb := Int.mul_comm vb va
      have h11 : va * ua = ua * va := Int.mul_comm va ua
      omega
  dsimp only
  rw [hdr1, hdr2]
  exact hmain dx dy

/-- **Constructive 4-Chromaticity of the Moser Spindle (`χ(Moser) ≥ 4`):**
    No 3-coloring of `Fin 7` avoids monochromatic unit-distance edges in `moserEdges`! -/
theorem moserSpindle_not_3_colorable :
    ¬ ∃ c : Fin 7 → Fin 3, ∀ e ∈ moserEdges, c e.1 ≠ c e.2 := by
  rintro ⟨c, hc⟩
  have he : ∀ (i j : Fin 7), (i, j) ∈ moserEdges → c i ≠ c j := fun i j h => hc (i, j) h
  have h01 := he ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h02 := he ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h12 := he ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h13 := he ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h23 := he ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h04 := he ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have h05 := he ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h45 := he ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h46 := he ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide)
  have h56 := he ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide)
  have h36 := he ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide)
  have diamond_eq : ∀ a b d e : Fin 3, a ≠ b → a ≠ d → b ≠ d → b ≠ e → d ≠ e → a = e := by
    intro ⟨va, ha⟩ ⟨vb, hb⟩ ⟨vd, hd⟩ ⟨ve, he⟩ h1 h2 h3 h4 h5
    apply Fin.ext
    have h1' : va ≠ vb := fun h => h1 (Fin.ext h)
    have h2' : va ≠ vd := fun h => h2 (Fin.ext h)
    have h3' : vb ≠ vd := fun h => h3 (Fin.ext h)
    have h4' : vb ≠ ve := fun h => h4 (Fin.ext h)
    have h5' : vd ≠ ve := fun h => h5 (Fin.ext h)
    omega
  have h03 := diamond_eq _ _ _ _ h01 h02 h12 h13 h23
  have h06 := diamond_eq _ _ _ _ h04 h05 h45 h46 h56
  exact h36 (h03.symm.trans h06)

/-! ## Part 4: Constructive Discrete Sign-Change Isolation & Bisection Halving (`A1`) -/

/-- **Constructive Discrete Sign-Change Theorem (`discrete_sign_change`, PA-level IVT):**
    For any `f : Nat → Int`, `a < b`, `f a ≤ 0`, `0 ≤ f b`, constructively computes an index `k`
    with `a ≤ k < b`, `f k ≤ 0`, and `0 ≤ f (k + 1)`. Purely constructive (ZERO `Classical.choice`!). -/
def discrete_sign_change (f : Nat → Int) :
    ∀ {a b : Nat}, a < b → f a ≤ 0 → 0 ≤ f b →
      { k : Nat // a ≤ k ∧ k < b ∧ f k ≤ 0 ∧ 0 ≤ f (k + 1) } := by
  intro a b
  induction b generalizing a with
  | zero => intro hab; omega
  | succ b ih =>
    intro hab ha hb
    by_cases hstep : 0 ≤ f (a + 1)
    · exact ⟨a, Nat.le_refl a, hab, ha, hstep⟩
    · have ha1 : f (a + 1) ≤ 0 := by omega
      have hlt : a + 1 < b + 1 := by
        have hne : a + 1 ≠ b + 1 := by
          intro heq
          have : a + 1 = b + 1 := heq
          rw [this] at hstep
          exact hstep hb
        omega
      -- Recurse on `b` via shifting `a' = a + 1`? Better: strong recursion on `b - a`!
      exact
        let rec go : ∀ (d a : Nat), 1 ≤ d → f a ≤ 0 → 0 ≤ f (a + d) →
            { k : Nat // a ≤ k ∧ k < a + d ∧ f k ≤ 0 ∧ 0 ≤ f (k + 1) }
          | 0, _, hd, _, _ => by omega
          | 1, a, _, ha0, ha1' => ⟨a, Nat.le_refl a, by omega, ha0, ha1'⟩
          | d + 2, a, _, ha0, had =>
            if h1 : 0 ≤ f (a + 1) then
              ⟨a, Nat.le_refl a, by omega, ha0, h1⟩
            else
              let r := go (d + 1) (a + 1) (by omega) (by omega) (by
                have hsum : a + 1 + (d + 1) = a + (d + 2) := by omega
                rw [hsum]; exact had)
              ⟨r.1, by have := r.2.1; omega, by have := r.2.2.1; omega, r.2.2.2.1, r.2.2.2.2⟩
        let res := go (b + 1 - a) a (by omega) ha (by
          have hsum : a + (b + 1 - a) = b + 1 := by omega
          rw [hsum]; exact hb)
        ⟨res.1, res.2.1, by have := res.2.2.1; omega, res.2.2.2.1, res.2.2.2.2⟩

/-- Non-strict `a ≤ b` form of discrete sign-change: either `a = b ∧ f a = 0`, or there exists
    a sign-change step `k ∈ [a, b)`. -/
theorem discrete_sign_change_le (f : Nat → Int) {a b : Nat} (hab : a ≤ b)
    (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    (a = b ∧ f a = 0) ∨ ∃ k : Nat, a ≤ k ∧ k < b ∧ f k ≤ 0 ∧ 0 ≤ f (k + 1) := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact Or.inl ⟨rfl, by omega⟩
  · let r := discrete_sign_change f hlt ha hb
    exact Or.inr ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩

/-- Exact integer-midpoint bisection step preserving the sign bracket `f L ≤ 0 ≤ f R`. -/
def bisectStep (f : Nat → Int) (p : Nat × Nat) : Nat × Nat :=
  let m := (p.1 + p.2) / 2
  if f m ≤ 0 then (m, p.2) else (p.1, m)

/-- `n`-step exact integer-midpoint bisection. -/
def bisectIter (f : Nat → Int) : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | n + 1, p => bisectIter f n (bisectStep f p)

theorem bisectStep_preserves (f : Nat → Int) (L R : Nat)
    (hLR : L ≤ R) (hL : f L ≤ 0) (hR : 0 ≤ f R) :
    let p := bisectStep f (L, R)
    L ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ R ∧
    f p.1 ≤ 0 ∧ 0 ≤ f p.2 ∧
    2 * (p.2 - p.1) ≤ (R - L) + 1 := by
  unfold bisectStep
  by_cases hm : f ((L + R) / 2) ≤ 0
  · simp only [if_pos hm]
    refine ⟨by omega, by omega, Nat.le_refl R, hm, hR, by omega⟩
  · simp only [if_neg hm]
    refine ⟨Nat.le_refl L, by omega, by omega, hL, by omega, by omega⟩

/-- **Constructive Bisection Interval Halving (`bisection_interval_halving`):**
    After `n` exact integer-midpoint bisection steps starting from `[L, R]` with `f L ≤ 0 ≤ f R`,
    the resulting subinterval `[Ln, Rn] ⊆ [L, R]` still brackets the sign change (`f Ln ≤ 0 ≤ f Rn`),
    obeys the exact width inequality `2^n * (Rn - Ln) ≤ (R - L) + 2^n - 1`, and therefore has width
    `Rn - Ln ≤ (R - L) / 2^n + 1`! Purely constructive (ZERO `Classical.choice`!). -/
theorem bisection_interval_halving (f : Nat → Int) (n L R : Nat)
    (hLR : L ≤ R) (hL : f L ≤ 0) (hR : 0 ≤ f R) :
    let p := bisectIter f n (L, R)
    L ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ R ∧
    f p.1 ≤ 0 ∧ 0 ≤ f p.2 ∧
    2 ^ n * (p.2 - p.1) ≤ (R - L) + 2 ^ n - 1 ∧
    p.2 - p.1 ≤ (R - L) / 2 ^ n + 1 := by
  have hpow_pos : ∀ k : Nat, 1 ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ]; omega
  have hmain : ∀ k a b, a ≤ b → f a ≤ 0 → 0 ≤ f b →
      let p := bisectIter f k (a, b)
      a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧
      f p.1 ≤ 0 ∧ 0 ≤ f p.2 ∧
      2 ^ k * (p.2 - p.1) ≤ (b - a) + 2 ^ k - 1 := by
    intro k
    induction k with
    | zero =>
      intro a b hab ha hb
      simp only [bisectIter, Nat.pow_zero, Nat.one_mul]
      exact ⟨Nat.le_refl a, hab, Nat.le_refl b, ha, hb, by omega⟩
    | succ k ih =>
      intro a b hab ha hb
      simp only [bisectIter]
      have hs := bisectStep_preserves f a b hab ha hb
      cases hst : bisectStep f (a, b) with | mk a' b' =>
      rw [hst] at hs
      dsimp only at hs
      have hrec := ih a' b' hs.2.1 hs.2.2.2.1 hs.2.2.2.2.1
      refine ⟨Nat.le_trans hs.1 hrec.1, hrec.2.1, Nat.le_trans hrec.2.2.1 hs.2.2.1,
              hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
      have hmul2 : 2 ^ (k + 1) * ((bisectIter f k (a', b')).2 - (bisectIter f k (a', b')).1) =
          2 * (2 ^ k * ((bisectIter f k (a', b')).2 - (bisectIter f k (a', b')).1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      have hstep_le := hrec.2.2.2.2.2
      have hhalf := hs.2.2.2.2.2
      have hp2 := hpow_pos k
      rw [hmul2, Nat.pow_succ]
      omega
  have hm := hmain n L R hLR hL hR
  refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2, ?_⟩
  have hpow := hpow_pos n
  have hdiv_bound : (R - L) < 2 ^ n * ((R - L) / 2 ^ n + 1) := by
    have hdm := Nat.div_add_mod (R - L) (2 ^ n)
    have hmod := Nat.mod_lt (R - L) (by omega : 0 < 2 ^ n)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hwidth := hm.2.2.2.2.2
  have hmul_step : 2 ^ n * ((R - L) / 2 ^ n + 2) = 2 ^ n * ((R - L) / 2 ^ n + 1) + 2 ^ n := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  have hlt : 2 ^ n * ((bisectIter f n (L, R)).2 - (bisectIter f n (L, R)).1) <
      2 ^ n * ((R - L) / 2 ^ n + 2) := by
    omega
  by_cases hgt : (R - L) / 2 ^ n + 2 ≤ (bisectIter f n (L, R)).2 - (bisectIter f n (L, R)).1
  · have := Nat.mul_le_mul_left (2 ^ n) hgt
    omega
  · omega

end ProtocolC.AlgebraicPlaneAndPolynomialArith
