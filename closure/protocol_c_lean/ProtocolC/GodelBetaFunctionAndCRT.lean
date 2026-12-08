import ProtocolC.TargetIFormula

/-!
# Protocol C (`PC-GODEL-BETA`): Constructive Chinese Remainder Theorem & Gödel's β-Function Lemma

Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.TargetIFormula` only — zero Mathlib,
zero `Classical.choice`, zero custom axioms, zero hardcoded paths).

Formally and constructively proves (`#print axioms ⊆ {propext, Quot.sound}`):
1. **Constructive Extended Euclidean Algorithm & Coprimality**:
   - `NatCoprime a b := Nat.gcd a b = 1`, `extGcd : Nat → Nat → Int × Int`,
     `extGcd_spec`, `bezout_exists`, `bezout_coprime`, `modInv`, `modInv_spec`,
     Euclid's lemma (`natCoprime_dvd_of_dvd_mul_left`, `natCoprime_dvd_of_dvd_mul_right`),
     `natCoprime_mul_right`, `natCoprime_mul_left`, and `dvd_mul_of_coprime`.
2. **Constructive Chinese Remainder Theorem (`crtTwo` & `crtList`)**:
   - Two-modulus CRT (`crtTwo`, `crtTwo_lt`, `crtTwo_mod_left`, `crtTwo_mod_right`,
     `crtTwo_unique`, `crt_two`).
   - Pairwise-coprime list CRT (`PairwiseCoprimeList`, `crtList`, `crtList_lt`,
     `crtList_mod`, `crtList_unique`, `crt_list`).
3. **Gödel's β-Function Lemma & Exact Quantitative Bounds**:
   - `godelModulus d i := 1 + (i + 1) * d`, `godelBeta c d i := c % godelModulus d i`,
     `godelStride s := fact (max s.length (listMax s))`, `godelCode s`.
   - `godel_moduli_coprime`, `godel_moduli_pairwise_coprime`, `godel_elem_lt_modulus`,
     `godel_beta_coding_explicit`, and `godel_beta_coding`.
4. **Direct Certification of `TargetIFormula.betaRel` & `powerTable`**:
   - `godelBeta_iff_targetIFormula_betaRel`, `targetIFormula_betaRel_functional`,
     `targetIFormula_betaRel_total`, `targetIFormula_betaRel_complete`,
     and `targetIFormula_powerTable_exists`.
5. **Concrete Kernel Witnesses (`by rfl`, zero axioms)** on `[2, 0, 1]` and `[3, 1, 4, 1, 5]`.
-/

namespace ProtocolC.GodelBetaFunctionAndCRT

open ProtocolC.TargetCalculus

/-! ## Section 1: Divisibility, Coprimality & Constructive Extended Euclidean Algorithm -/

/-- Coprimality on `Nat`: `Nat.gcd a b = 1`. -/
def NatCoprime (a b : Nat) : Prop :=
  Nat.gcd a b = 1

theorem natCoprime_comm {a b : Nat} (h : NatCoprime a b) : NatCoprime b a := by
  unfold NatCoprime at h ⊢
  rw [Nat.gcd_comm]
  exact h

theorem natCoprime_one_left (a : Nat) : NatCoprime 1 a :=
  Nat.gcd_one_left a

theorem natCoprime_one_right (a : Nat) : NatCoprime a 1 :=
  Nat.gcd_one_right a

/-- Structurally recursive Extended Euclidean Algorithm on `Nat` (fuel-bounded, halts in `O(log a)`
    steps whenever `a < fuel`) returning Bézout coefficients `(u, v) : Int × Int`.
    Because it is 100% structurally recursive, it reduces directly in the Lean kernel by `rfl`! -/
def extGcdFuel : Nat → Nat → Nat → Int × Int
  | 0, _, _ => (0, 1)
  | fuel + 1, a, b =>
      if a == 0 then (0, 1)
      else
        let p := extGcdFuel fuel (b % a) a
        (p.2 - ((b / a : Nat) : Int) * p.1, p.1)

/-- Computable Extended Euclidean Algorithm on `Nat` returning Bézout coefficients `(u, v) : Int × Int`
    satisfying `(Nat.gcd a b : Int) = (a : Int) * u + (b : Int) * v`. -/
def extGcd (a b : Nat) : Int × Int :=
  extGcdFuel (a + 1) a b

private theorem int_mul_add_mod_eq (a b : Nat) :
    ((b % a : Nat) : Int) = (b : Int) - (a : Int) * ((b / a : Nat) : Int) := by
  have h : (a : Int) * ((b / a : Nat) : Int) + ((b % a : Nat) : Int) = (b : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) (Nat.div_add_mod b a)
    simpa [Int.natCast_add, Int.natCast_mul] using this
  rw [← h, Int.add_comm, Int.add_sub_cancel]

private theorem extGcdFuel_spec (fuel : Nat) :
    ∀ a b : Nat, a < fuel →
      (Nat.gcd a b : Int) =
        (a : Int) * (extGcdFuel fuel a b).1 + (b : Int) * (extGcdFuel fuel a b).2 := by
  induction fuel with
  | zero => intro a _ ha; exact False.elim (Nat.not_lt_zero a ha)
  | succ fuel ih =>
    intro a b hlt
    unfold extGcdFuel
    cases ha : (a == 0) with
    | true =>
      have ha0 : a = 0 := beq_iff_eq.mp ha
      subst ha0
      simp only [Nat.gcd_zero_left, beq_self_eq_true, ↓reduceIte, Int.ofNat_zero,
        Int.zero_mul, Int.mul_one, Int.zero_add]
    | false =>
      have ha0 : a ≠ 0 := fun h => by subst h; cases ha
      have hmod_lt : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha0)
      have ih' := ih (b % a) a (Nat.lt_of_lt_of_le hmod_lt (Nat.le_of_lt_succ hlt))
      have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
      have hmod : ((b % a : Nat) : Int) = (b : Int) - (a : Int) * ((b / a : Nat) : Int) :=
        int_mul_add_mod_eq a b
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hgcd, ih', hmod]
      let u' := (extGcdFuel fuel (b % a) a).1
      let v' := (extGcdFuel fuel (b % a) a).2
      change ((b : Int) - (a : Int) * ((b / a : Nat) : Int)) * u' + (a : Int) * v' =
        (a : Int) * (v' - ((b / a : Nat) : Int) * u') + (b : Int) * u'
      have h1 : ((b : Int) - (a : Int) * ((b / a : Nat) : Int)) * u' =
          (b : Int) * u' - (a : Int) * (((b / a : Nat) : Int) * u') := by
        rw [Int.sub_mul, Int.mul_assoc]
      have h2 : (a : Int) * (v' - ((b / a : Nat) : Int) * u') =
          (a : Int) * v' - (a : Int) * (((b / a : Nat) : Int) * u') := by
        rw [Int.mul_sub]
      rw [h1, h2]
      have hcomm (x y z : Int) : x - y + z = z - y + x := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_right_comm, Int.add_comm x z,
            Int.add_right_comm]
      exact hcomm _ _ _

/-- **Constructive Bézout Specification (`extGcd_spec`)**:
    For all `a b : Nat`, `(Nat.gcd a b : Int) = (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2`. -/
theorem extGcd_spec (a b : Nat) :
    (Nat.gcd a b : Int) = (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 :=
  extGcdFuel_spec (a + 1) a b (Nat.lt_succ_self a)

/-- **Constructive Bézout Identity (`bezout_exists`)**:
    For all `a b : Nat`, there exist integers `u, v` with `(gcd a b : Int) = a * u + b * v`. -/
theorem bezout_exists (a b : Nat) :
    ∃ u v : Int, (Nat.gcd a b : Int) = (a : Int) * u + (b : Int) * v :=
  ⟨(extGcd a b).1, (extGcd a b).2, extGcd_spec a b⟩

/-- **Coprime Bézout Identity (`bezout_coprime`)**. -/
theorem bezout_coprime {a b : Nat} (h : NatCoprime a b) :
    ∃ u v : Int, (a : Int) * u + (b : Int) * v = 1 := by
  refine ⟨(extGcd a b).1, (extGcd a b).2, ?_⟩
  have hspec := extGcd_spec a b
  rw [h] at hspec
  exact hspec.symm

/-- Computable modular inverse `modInv a m : Nat` returning `u' < m` with `(a * u') % m = 1 % m`
    whenever `NatCoprime a m` and `0 < m`. -/
def modInv (a m : Nat) : Nat :=
  if m == 0 then 0
  else ((extGcd a m).1 % (m : Int)).toNat

theorem modInv_lt {a m : Nat} (hm : 0 < m) : modInv a m < m := by
  have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
  simp only [modInv, hm0, Bool.false_eq_true, ↓reduceIte]
  have hmi : (0 : Int) < (m : Int) := by omega
  have hlt : (extGcd a m).1 % (m : Int) < (m : Int) := Int.emod_lt_of_pos _ hmi
  omega

theorem modInv_spec {a m : Nat} (hm : 0 < m) (hcop : NatCoprime a m) :
    (a * modInv a m) % m = 1 % m := by
  have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
  simp only [modInv, hm0, Bool.false_eq_true, ↓reduceIte]
  have hmi0 : (m : Int) ≠ 0 := by omega
  have hnn : 0 ≤ (extGcd a m).1 % (m : Int) := Int.emod_nonneg _ hmi0
  have hcast : (((extGcd a m).1 % (m : Int)).toNat : Int) = (extGcd a m).1 % (m : Int) :=
    Int.toNat_of_nonneg hnn
  have hspec := extGcd_spec a m
  rw [hcop] at hspec
  have hint : ((a : Int) * (((extGcd a m).1 % (m : Int)).toNat : Int)) % (m : Int) =
      (1 : Int) % (m : Int) := by
    rw [hcast]
    have hmul : ((a : Int) * ((extGcd a m).1 % (m : Int))) % (m : Int) =
        ((a : Int) * (extGcd a m).1) % (m : Int) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [hmul]
    have hadd : ((a : Int) * (extGcd a m).1 + (m : Int) * (extGcd a m).2) % (m : Int) =
        ((a : Int) * (extGcd a m).1) % (m : Int) := by
      rw [Int.add_mul_emod_self_left]
    rw [← hadd, ← hspec]
    rfl
  have hnat : (((a * ((extGcd a m).1 % (m : Int)).toNat) % m : Nat) : Int) =
      ((1 % m : Nat) : Int) := by
    simpa [Int.natCast_emod, Int.natCast_mul] using hint
  exact Int.ofNat.inj hnat

/-- Constructive divisibility transfer from `Int` to `Nat`. -/
private theorem nat_dvd_of_int_dvd {a c : Nat} (h : (a : Int) ∣ (c : Int)) : a ∣ c := by
  rcases h with ⟨k, hk⟩
  refine ⟨k.natAbs, ?_⟩
  have habs := congrArg Int.natAbs hk
  simpa [Int.natAbs_mul] using habs

/-- **Euclid's Lemma (`natCoprime_dvd_of_dvd_mul_left`)**:
    If `NatCoprime a b` and `a ∣ b * c`, then `a ∣ c`. -/
theorem natCoprime_dvd_of_dvd_mul_left {a b c : Nat}
    (hcop : NatCoprime a b) (hdvd : a ∣ b * c) : a ∣ c := by
  rcases bezout_coprime hcop with ⟨u, v, huv⟩
  rcases hdvd with ⟨q, hq⟩
  apply nat_dvd_of_int_dvd
  refine ⟨u * (c : Int) + (q : Int) * v, ?_⟩
  have hqi : (b : Int) * (c : Int) = (a : Int) * (q : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hq
    simpa [Int.natCast_mul] using this
  calc
    (c : Int) = 1 * (c : Int) := (Int.one_mul _).symm
    _ = ((a : Int) * u + (b : Int) * v) * (c : Int) := by rw [huv]
    _ = (a : Int) * (u * (c : Int)) + ((b : Int) * (c : Int)) * v := by
      rw [Int.add_mul, Int.mul_assoc, Int.mul_right_comm]
    _ = (a : Int) * (u * (c : Int)) + ((a : Int) * (q : Int)) * v := by rw [hqi]
    _ = (a : Int) * (u * (c : Int) + (q : Int) * v) := by
      rw [Int.mul_add, Int.mul_assoc]

/-- **Euclid's Lemma (right form)**. -/
theorem natCoprime_dvd_of_dvd_mul_right {a b c : Nat}
    (hcop : NatCoprime a c) (hdvd : a ∣ b * c) : a ∣ b := by
  rw [Nat.mul_comm] at hdvd
  exact natCoprime_dvd_of_dvd_mul_left hcop hdvd

/-- **Coprimality Closure under Multiplication (`natCoprime_mul_right`)**:
    If `NatCoprime a b` and `NatCoprime a c`, then `NatCoprime a (b * c)`. -/
theorem natCoprime_mul_right {a b c : Nat}
    (hab : NatCoprime a b) (hac : NatCoprime a c) : NatCoprime a (b * c) := by
  rcases bezout_coprime hab with ⟨u1, v1, h1⟩
  rcases bezout_coprime hac with ⟨u2, v2, h2⟩
  let g := Nat.gcd a (b * c)
  have hga : g ∣ a := Nat.gcd_dvd_left a (b * c)
  have hgbc : g ∣ b * c := Nat.gcd_dvd_right a (b * c)
  rcases hga with ⟨ka, hka⟩
  rcases hgbc with ⟨kbc, hkbc⟩
  have hkai : (a : Int) = (g : Int) * (ka : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hka
    simpa [Int.natCast_mul] using this
  have hkbci : (b : Int) * (c : Int) = (g : Int) * (kbc : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hkbc
    simpa [Int.natCast_mul] using this
  have hga' : (g : Int) ∣ (a : Int) := ⟨ka, hkai⟩
  have hgbc' : (g : Int) ∣ (b : Int) * (c : Int) := ⟨kbc, hkbci⟩
  have h1i : (g : Int) ∣ (1 : Int) := by
    have hprod : ((a : Int) * u1 + (b : Int) * v1) * ((a : Int) * u2 + (c : Int) * v2) = 1 := by
      rw [h1, h2]; rfl
    have hexpand : (1 : Int) =
        (a : Int) * (u1 * ((a : Int) * u2 + (c : Int) * v2)) +
        ((a : Int) * ((b : Int) * v1 * u2) + ((b : Int) * (c : Int)) * (v1 * v2)) := by
      have ha_term : (a : Int) * u1 * ((a : Int) * u2 + (c : Int) * v2) =
          (a : Int) * (u1 * ((a : Int) * u2 + (c : Int) * v2)) := Int.mul_assoc _ _ _
      have hb_term : (b : Int) * v1 * ((a : Int) * u2 + (c : Int) * v2) =
          (a : Int) * ((b : Int) * v1 * u2) + ((b : Int) * (c : Int)) * (v1 * v2) := by
        rw [Int.mul_add]
        have ht1 : (b : Int) * v1 * ((a : Int) * u2) = (a : Int) * ((b : Int) * v1 * u2) := by
          rw [← Int.mul_assoc, Int.mul_comm ((b : Int) * v1) (a : Int), Int.mul_assoc, Int.mul_assoc]
        have ht2 : (b : Int) * v1 * ((c : Int) * v2) = ((b : Int) * (c : Int)) * (v1 * v2) := by
          rw [Int.mul_assoc, Int.mul_left_comm v1 (c : Int) v2, ← Int.mul_assoc]
        rw [ht1, ht2]
      calc
        (1 : Int) = ((a : Int) * u1 + (b : Int) * v1) * ((a : Int) * u2 + (c : Int) * v2) :=
          hprod.symm
        _ = (a : Int) * u1 * ((a : Int) * u2 + (c : Int) * v2) +
            (b : Int) * v1 * ((a : Int) * u2 + (c : Int) * v2) := Int.add_mul _ _ _
        _ = _ := by rw [ha_term, hb_term]
    rw [hexpand]
    exact Int.dvd_add
      (Int.dvd_trans hga' (Int.dvd_mul_right _ _))
      (Int.dvd_add
        (Int.dvd_trans hga' (Int.dvd_mul_right _ _))
        (Int.dvd_trans hgbc' (Int.dvd_mul_right _ _)))
  have hg1 : g ∣ 1 := nat_dvd_of_int_dvd h1i
  exact Nat.eq_one_of_dvd_one hg1

theorem natCoprime_mul_left {a b c : Nat}
    (hac : NatCoprime a c) (hbc : NatCoprime b c) : NatCoprime (a * b) c :=
  natCoprime_comm (natCoprime_mul_right (natCoprime_comm hac) (natCoprime_comm hbc))

/-- If `m` and `n` are coprime and both divide `k`, then `m * n ∣ k`. -/
theorem dvd_mul_of_coprime {m n k : Nat}
    (hcop : NatCoprime m n) (hm : m ∣ k) (hn : n ∣ k) : m * n ∣ k := by
  rcases hm with ⟨q, rfl⟩
  have hnq : n ∣ q := natCoprime_dvd_of_dvd_mul_left (natCoprime_comm hcop) hn
  rcases hnq with ⟨r, rfl⟩
  exact ⟨r, (Nat.mul_assoc m n r).symm⟩

/-! ## Section 2: Constructive Chinese Remainder Theorem (`crtTwo` & `crtList`) -/

/-- Constructive two-modulus Chinese Remainder Theorem solver:
    given `a (mod m)` and `b (mod n)` with `NatCoprime m n`, computes the unique solution
    `< m * n` with zero integer underflow. -/
def crtTwo (a m b n : Nat) : Nat :=
  if (m == 0) || (n == 0) then 0
  else
    let a0 := a % m
    let k := ((b % n + n - a0 % n) * modInv m n) % n
    a0 + m * k

theorem crtTwo_lt {a m b n : Nat} (hm : 0 < m) (hn : 0 < n) :
    crtTwo a m b n < m * n := by
  have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [crtTwo, hm0, hn0, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  have ha0 : a % m < m := Nat.mod_lt a hm
  have hk : ((b % n + n - a % m % n) * modInv m n) % n < n := Nat.mod_lt _ hn
  have hstep : m * (((b % n + n - a % m % n) * modInv m n) % n + 1) ≤ m * n :=
    Nat.mul_le_mul_left m hk
  rw [Nat.mul_add, Nat.mul_one] at hstep
  omega

theorem crtTwo_mod_left {a m b n : Nat} (hm : 0 < m) (hn : 0 < n) :
    crtTwo a m b n % m = a % m := by
  have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [crtTwo, hm0, hn0, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_mod]

theorem crtTwo_mod_right {a m b n : Nat} (hm : 0 < m) (hn : 0 < n) (hcop : NatCoprime m n) :
    crtTwo a m b n % n = b % n := by
  have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [crtTwo, hm0, hn0, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  let a0 := a % m
  let diff := b % n + n - a0 % n
  have ha0n : a0 % n < n := Nat.mod_lt a0 hn
  have hinv : (m * modInv m n) % n = 1 % n := modInv_spec hn hcop
  have hmk : (m * ((diff * modInv m n) % n)) % n = diff % n := by
    calc
      (m * ((diff * modInv m n) % n)) % n
          = (m * (diff * modInv m n)) % n := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _   = (diff * (m * modInv m n)) % n := by
            rw [Nat.mul_left_comm]
      _   = ((diff % n) * ((m * modInv m n) % n)) % n := by
            rw [Nat.mul_mod]
      _   = ((diff % n) * (1 % n)) % n := by
            rw [hinv]
      _   = (diff * 1) % n := by
            rw [← Nat.mul_mod]
      _   = diff % n := by
            rw [Nat.mul_one]
  calc
    (a0 + m * ((diff * modInv m n) % n)) % n
        = (a0 % n + (m * ((diff * modInv m n) % n)) % n) % n := by
          rw [Nat.add_mod]
    _   = (a0 % n + diff % n) % n := by
          rw [hmk]
    _   = (a0 % n + diff) % n := by
          rw [Nat.add_mod (a0 % n) diff, Nat.mod_mod]
    _   = (b % n + n) % n := by
          have heq : a0 % n + diff = b % n + n := by omega
          rw [heq]
    _   = b % n := by
          rw [Nat.add_mod_right, Nat.mod_mod]

/-- Uniqueness of simultaneous congruences modulo coprime `m, n` in `[0, m * n)`. -/
theorem crtTwo_unique {m n x y : Nat} (hcop : NatCoprime m n)
    (hx : x < m * n) (hy : y < m * n)
    (hm : x % m = y % m) (hn : x % n = y % n) : x = y := by
  have hle_case : ∀ u v : Nat, u ≤ v → u < m * n → v < m * n →
      u % m = v % m → u % n = v % n → u = v := by
    intro u v huv _ hv hmodm hmodn
    have hdvd_m : m ∣ v - u := by
      have h1 : (v - u) % m = 0 := by
        have hdm := Nat.div_add_mod u m
        have hdv := Nat.div_add_mod v m
        have hq : m * (u / m) ≤ m * (v / m) := by omega
        have heq : v - u = m * (v / m - u / m) := by
          rw [Nat.mul_sub]; omega
        rw [heq, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero h1
    have hdvd_n : n ∣ v - u := by
      have h1 : (v - u) % n = 0 := by
        have hdn := Nat.div_add_mod u n
        have hdv := Nat.div_add_mod v n
        have hq : n * (u / n) ≤ n * (v / n) := by omega
        have heq : v - u = n * (v / n - u / n) := by
          rw [Nat.mul_sub]; omega
        rw [heq, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero h1
    have hdvd_mn : m * n ∣ v - u := dvd_mul_of_coprime hcop hdvd_m hdvd_n
    rcases hdvd_mn with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      have : m * n * (k' + 1) ≥ m * n := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      omega
  cases Nat.le_total x y with
  | inl hxy => exact hle_case x y hxy hx hy hm hn
  | inr hyx => exact (hle_case y x hyx hy hx hm.symm hn.symm).symm

/-- **Bundled Two-Modulus Chinese Remainder Theorem (`crt_two`)**. -/
theorem crt_two {m n : Nat} (hm : 0 < m) (hn : 0 < n) (hcop : NatCoprime m n) (a b : Nat) :
    ∃ c : Nat, c < m * n ∧ c % m = a % m ∧ c % n = b % n ∧
      ∀ c' : Nat, c' < m * n → c' % m = a % m → c' % n = b % n → c' = c := by
  refine ⟨crtTwo a m b n, crtTwo_lt hm hn, crtTwo_mod_left hm hn, crtTwo_mod_right hm hn hcop, ?_⟩
  intro c' hc' hcm hcn
  exact crtTwo_unique hcop hc' (crtTwo_lt hm hn)
    (hcm.trans (crtTwo_mod_left hm hn).symm)
    (hcn.trans (crtTwo_mod_right hm hn hcop).symm)

/-! ### Pairwise-Coprime List CRT (`crtList`) -/

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | m :: ms => m * listProd ms

/-- Product of moduli in a `(target, modulus)` pair list. -/
def prodModuliList : List (Nat × Nat) → Nat
  | [] => 1
  | (_, m) :: rest => m * prodModuliList rest

theorem prodModuliList_eq_listProd (xs : List (Nat × Nat)) :
    prodModuliList xs = listProd (xs.map Prod.snd) := by
  induction xs with
  | nil => rfl
  | cons p rest ih => simp [prodModuliList, listProd, ih]

theorem listProd_pos {ms : List Nat} (h : ∀ m ∈ ms, 0 < m) : 0 < listProd ms := by
  induction ms with
  | nil => exact Nat.zero_lt_one
  | cons m rest ih =>
    exact Nat.mul_pos (h m (List.Mem.head rest)) (ih (fun x hx => h x (List.Mem.tail m hx)))

theorem prodModuliList_pos {xs : List (Nat × Nat)} (h : ∀ p ∈ xs, 0 < p.2) :
    0 < prodModuliList xs := by
  rw [prodModuliList_eq_listProd]
  apply listProd_pos
  intro m hm
  rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
  exact h p hp

/-- Pairwise coprimality of a list of moduli. -/
def PairwiseCoprimeList : List Nat → Prop
  | [] => True
  | m :: ms => (∀ n ∈ ms, NatCoprime m n) ∧ PairwiseCoprimeList ms

theorem natCoprime_listProd {m : Nat} {ms : List Nat}
    (h : ∀ n ∈ ms, NatCoprime m n) : NatCoprime m (listProd ms) := by
  induction ms with
  | nil => exact natCoprime_one_right m
  | cons n rest ih =>
    exact natCoprime_mul_right
      (h n (List.Mem.head rest))
      (ih (fun x hx => h x (List.Mem.tail n hx)))

theorem pairwiseCoprimeList_iff_idx (ms : List Nat) :
    PairwiseCoprimeList ms ↔
      ∀ i j : Nat, (hi : i < ms.length) → (hj : j < ms.length) → i ≠ j →
        NatCoprime ms[i] ms[j] := by
  induction ms with
  | nil =>
    constructor
    · intro _ i _ hi; simp at hi
    · intro _; trivial
  | cons m rest ih =>
    constructor
    · rintro ⟨hhead, htail⟩ i j hi hj hne
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (hne rfl)
        | succ j' =>
          have hj' : j' < rest.length := by simp at hj; omega
          exact hhead rest[j'] (List.getElem_mem hj')
      | succ i' =>
        have hi' : i' < rest.length := by simp at hi; omega
        cases j with
        | zero =>
          exact natCoprime_comm (hhead rest[i'] (List.getElem_mem hi'))
        | succ j' =>
          have hj' : j' < rest.length := by simp at hj; omega
          have hne' : i' ≠ j' := fun h => hne (congrArg Nat.succ h)
          exact (ih.mp htail) i' j' hi' hj' hne'
    · intro hall
      constructor
      · intro n hn
        rcases List.mem_iff_getElem.mp hn with ⟨j', hj', rfl⟩
        exact hall 0 (j' + 1) (by simp) (by simp; omega) (by omega)
      · apply ih.mpr
        intro i' j' hi' hj' hne'
        exact hall (i' + 1) (j' + 1) (by simp; omega) (by simp; omega) (by omega)

/-- Constructive multi-modulus CRT solver over a list of `(target, modulus)` pairs. -/
def crtList : List (Nat × Nat) → Nat
  | [] => 0
  | (a, m) :: rest => crtTwo a m (crtList rest) (prodModuliList rest)

theorem crtList_lt {xs : List (Nat × Nat)} (hpos : ∀ p ∈ xs, 0 < p.2) :
    crtList xs < prodModuliList xs := by
  induction xs with
  | nil => simp [crtList, prodModuliList]
  | cons p rest ih =>
    rcases p with ⟨a, m⟩
    have hm : 0 < m := hpos (a, m) (List.Mem.head rest)
    have hrest : 0 < prodModuliList rest :=
      prodModuliList_pos (fun q hq => hpos q (List.Mem.tail _ hq))
    exact crtTwo_lt hm hrest

private theorem mod_dvd_trans {c d m : Nat} (hdvd : m ∣ d) : (c % d) % m = c % m := by
  rcases hdvd with ⟨k, rfl⟩
  exact Nat.mod_mul_right_mod c m k

private theorem dvd_listProd_of_mem {m : Nat} {ms : List Nat} (h : m ∈ ms) : m ∣ listProd ms := by
  induction ms with
  | nil => cases h
  | cons x rest ih =>
    cases h with
    | head => exact ⟨listProd rest, rfl⟩
    | tail _ htail =>
      rcases ih htail with ⟨q, hq⟩
      refine ⟨x * q, ?_⟩
      simp only [listProd, hq]
      rw [Nat.mul_left_comm]

/-- **Exact Congruence Soundness of `crtList` (`crtList_mod`)**. -/
theorem crtList_mod {xs : List (Nat × Nat)}
    (hpos : ∀ p ∈ xs, 0 < p.2)
    (hcop : PairwiseCoprimeList (xs.map Prod.snd)) :
    ∀ i : Nat, (hi : i < xs.length) → crtList xs % xs[i].2 = xs[i].1 % xs[i].2 := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons p rest ih =>
    rcases p with ⟨a, m⟩
    have hm : 0 < m := hpos (a, m) (List.Mem.head rest)
    have hpos_rest : ∀ q ∈ rest, 0 < q.2 := fun q hq => hpos q (List.Mem.tail _ hq)
    have hprod_pos : 0 < prodModuliList rest := prodModuliList_pos hpos_rest
    simp only [List.map_cons, PairwiseCoprimeList] at hcop
    have hcop_prod : NatCoprime m (prodModuliList rest) := by
      rw [prodModuliList_eq_listProd]
      exact natCoprime_listProd hcop.1
    intro i hi
    cases i with
    | zero =>
      exact crtTwo_mod_left hm hprod_pos
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      have hmod_prod : crtList ((a, m) :: rest) % prodModuliList rest =
          crtList rest % prodModuliList rest :=
        crtTwo_mod_right hm hprod_pos hcop_prod
      have hdvd : rest[i'].2 ∣ prodModuliList rest := by
        rw [prodModuliList_eq_listProd]
        apply dvd_listProd_of_mem
        exact List.mem_map.mpr ⟨rest[i'], List.getElem_mem hi', rfl⟩
      calc
        crtList ((a, m) :: rest) % ((a, m) :: rest)[i' + 1].2
            = (crtList ((a, m) :: rest) % prodModuliList rest) % rest[i'].2 :=
              (mod_dvd_trans hdvd).symm
        _   = (crtList rest % prodModuliList rest) % rest[i'].2 := by rw [hmod_prod]
        _   = crtList rest % rest[i'].2 := mod_dvd_trans hdvd
        _   = rest[i'].1 % rest[i'].2 := ih hpos_rest hcop.2 i' hi'

/-- Uniqueness of `crtList` solutions in `[0, prodModuliList xs)`. -/
theorem crtList_unique {xs : List (Nat × Nat)}
    (hcop : PairwiseCoprimeList (xs.map Prod.snd))
    {x y : Nat} (hx : x < prodModuliList xs) (hy : y < prodModuliList xs)
    (hmod : ∀ i : Nat, (hi : i < xs.length) → x % xs[i].2 = y % xs[i].2) : x = y := by
  induction xs generalizing x y with
  | nil => simp [prodModuliList] at hx hy; omega
  | cons p rest ih =>
    rcases p with ⟨a, m⟩
    simp only [List.map_cons, PairwiseCoprimeList] at hcop
    have hcop_prod : NatCoprime m (prodModuliList rest) := by
      rw [prodModuliList_eq_listProd]
      exact natCoprime_listProd hcop.1
    have hxm : x % m = y % m := hmod 0 (by simp)
    have hmod_rest : ∀ i' : Nat, (hi' : i' < rest.length) →
        (x % prodModuliList rest) % rest[i'].2 = (y % prodModuliList rest) % rest[i'].2 := by
      intro i' hi'
      have hdvd : rest[i'].2 ∣ prodModuliList rest := by
        rw [prodModuliList_eq_listProd]
        apply dvd_listProd_of_mem
        exact List.mem_map.mpr ⟨rest[i'], List.getElem_mem hi', rfl⟩
      rw [mod_dvd_trans hdvd, mod_dvd_trans hdvd]
      exact hmod (i' + 1) (by simp; omega)
    have hprod_pos : 0 < prodModuliList rest := by
      cases Nat.eq_zero_or_pos (prodModuliList rest) with
      | inl h0 => simp [prodModuliList, h0] at hx
      | inr hp => exact hp
    have hxr : x % prodModuliList rest = y % prodModuliList rest :=
      ih hcop.2 (Nat.mod_lt x hprod_pos) (Nat.mod_lt y hprod_pos) hmod_rest
    exact crtTwo_unique hcop_prod hx hy hxm hxr

private theorem map_snd_zip {α β : Type} (a : List α) (b : List β) (h : a.length = b.length) :
    (a.zip b).map Prod.snd = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => cases h
  | cons _ a' ih =>
    cases b with
    | nil => cases h
    | cons y b' =>
      have h' : a'.length = b'.length := Nat.succ.inj h
      exact congrArg (List.cons y) (ih b' h')

/-- **Constructive General List Chinese Remainder Theorem (`crt_list`)**:
    For any list of pairwise-coprime positive moduli `ms` and targets `as` with `as.length = ms.length`
    and `∀ i, as[i] < ms[i]`, constructs explicit `c < listProd ms` with `∀ i, c % ms[i] = as[i]`
    (and proves uniqueness `< listProd ms`). -/
theorem crt_list (as ms : List Nat) (hlen : as.length = ms.length)
    (hpos : ∀ m ∈ ms, 0 < m)
    (hcop : PairwiseCoprimeList ms)
    (hlt : ∀ i : Nat, (hi : i < ms.length) → as[i]'(by omega) < ms[i]) :
    ∃ c : Nat, c < listProd ms ∧
      (∀ i : Nat, (hi : i < ms.length) → c % ms[i] = as[i]'(by omega)) ∧
      (∀ c' : Nat, c' < listProd ms →
        (∀ i : Nat, (hi : i < ms.length) → c' % ms[i] = as[i]'(by omega)) → c' = c) := by
  let xs := as.zip ms
  have hmap : xs.map Prod.snd = ms := map_snd_zip as ms hlen
  have hxlen : xs.length = ms.length := by
    have := congrArg List.length hmap
    simpa using this
  have hprod : prodModuliList xs = listProd ms := by
    rw [prodModuliList_eq_listProd, hmap]
  have hpos_xs : ∀ p ∈ xs, 0 < p.2 := by
    intro p hp
    have : p.2 ∈ xs.map Prod.snd := List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [hmap] at this
    exact hpos p.2 this
  have hcop_xs : PairwiseCoprimeList (xs.map Prod.snd) := by rw [hmap]; exact hcop
  refine ⟨crtList xs, by rw [← hprod]; exact crtList_lt hpos_xs, ?_, ?_⟩
  · intro i hi
    have hix : i < xs.length := by omega
    have hmod := crtList_mod hpos_xs hcop_xs i hix
    have hget : xs[i] = (as[i]'(by omega), ms[i]) := List.getElem_zip
    rw [hget] at hmod
    rw [hmod, Nat.mod_eq_of_lt (hlt i hi)]
  · intro c' hc' hmc'
    apply crtList_unique hcop_xs (by rw [hprod]; exact hc') (crtList_lt hpos_xs)
    intro i hix
    have hi : i < ms.length := by omega
    have hget : xs[i] = (as[i]'(by omega), ms[i]) := List.getElem_zip
    rw [hget]
    have hmod := crtList_mod hpos_xs hcop_xs i hix
    rw [hget] at hmod
    rw [hmc' i hi, hmod, Nat.mod_eq_of_lt (hlt i hi)]

/-! ## Section 3: Gödel's β-Function Lemma & Exact Quantitative Bounds -/

/-- Exact Gödel modulus `m_i(d) = 1 + (i + 1) * d`. -/
def godelModulus (d i : Nat) : Nat :=
  1 + (i + 1) * d

/-- Gödel's β-function: `β(c, d, i) = c % (1 + (i + 1) * d)`. -/
def godelBeta (c d i : Nat) : Nat :=
  c % godelModulus d i

/-- Product of the first `len` Gödel moduli: `∏_{i=0}^{len-1} (1 + (i + 1) * d)`. -/
def prodModuli (len d : Nat) : Nat :=
  listProd ((List.range len).map (godelModulus d))

/-- Standard factorial on `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Maximum element of a `List Nat` (`0` for empty list). -/
def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

/-- Canonical Gödel stride for a sequence `s`: `d = (max(s.length, maxElem s))!`. -/
def godelStride (s : List Nat) : Nat :=
  fact (max s.length (listMax s))

/-- Constructive Gödel code `c` for any sequence `s : List Nat`. -/
def godelCode (s : List Nat) : Nat :=
  crtList (s.zip ((List.range s.length).map (godelModulus (godelStride s))))

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem le_fact (n : Nat) : n ≤ fact n := by
  induction n with
  | zero => simp [fact]
  | succ k ih =>
    have hpos : 1 ≤ fact k := fact_pos k
    have : (k + 1) * 1 ≤ (k + 1) * fact k := Nat.mul_le_mul_left (k + 1) hpos
    simpa [fact] using this

theorem dvd_fact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases Nat.lt_or_eq_of_le hkn with
    | inl hlt =>
      rcases ih (by omega) with ⟨q, hq⟩
      refine ⟨(m + 1) * q, ?_⟩
      simp only [fact, hq]
      rw [Nat.mul_left_comm]
    | inr heq =>
      subst heq
      exact ⟨fact m, rfl⟩

theorem elem_le_listMax {s : List Nat} {i : Nat} (hi : i < s.length) :
    s[i] ≤ listMax s := by
  induction s generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, listMax]
      omega
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      have h := ih hi'
      simp only [List.getElem_cons_succ, listMax]
      omega

/-- **Core Gödel Coprimality Lemma (`godel_moduli_coprime`)**:
    Whenever `i < j` and `(j - i) ∣ d`, the moduli `1 + (i + 1) * d` and `1 + (j + 1) * d`
    are coprime! (Constructive 10-line proof without prime factorization!) -/
theorem godel_moduli_coprime {d i j : Nat} (hij : i < j) (hdvd : (j - i) ∣ d) :
    NatCoprime (godelModulus d i) (godelModulus d j) := by
  unfold NatCoprime godelModulus
  let m1 := 1 + (i + 1) * d
  let m2 := 1 + (j + 1) * d
  let g := Nat.gcd m1 m2
  have hg1 : g ∣ m1 := Nat.gcd_dvd_left m1 m2
  have hg2 : g ∣ m2 := Nat.gcd_dvd_right m1 m2
  -- Step 1: `g` divides `m2 - m1 = (j - i) * d`
  have hdiff : m2 - m1 = (j - i) * d := by
    have h1 : (j + 1) * d = (i + 1) * d + (j - i) * d := by
      rw [← Nat.add_mul]
      have : i + 1 + (j - i) = j + 1 := by omega
      rw [this]
    omega
  have hg_diff : g ∣ (j - i) * d := by
    rw [← hdiff]
    exact Nat.dvd_sub hg2 hg1
  -- Step 2: since `(j - i) ∣ d`, we get `(j - i) * d ∣ d * d`, hence `g ∣ d * d`
  have hg_dd : g ∣ d * d := by
    rcases hdvd with ⟨q, hq⟩
    have h1 : (j - i) * d ∣ d * d := ⟨q, by rw [hq, Nat.mul_right_comm]⟩
    exact Nat.dvd_trans hg_diff h1
  -- Step 3: `NatCoprime g d` since any common divisor of `g` and `d` divides `m1 = 1 + (i + 1) * d`
  have hgd : NatCoprime g d := by
    unfold NatCoprime
    let r := Nat.gcd g d
    have hr1 : r ∣ m1 := Nat.dvd_trans (Nat.gcd_dvd_left g d) hg1
    have hr2 : r ∣ (i + 1) * d := by
      rcases Nat.gcd_dvd_right g d with ⟨q, hq⟩
      exact ⟨(i + 1) * q, by rw [hq, Nat.mul_left_comm]⟩
    have hr_one : r ∣ 1 := by
      have heq : m1 - (i + 1) * d = 1 := by omega
      rw [← heq]
      exact Nat.dvd_sub hr1 hr2
    exact Nat.eq_one_of_dvd_one hr_one
  -- Step 4: `NatCoprime g (d * d)` and `g ∣ d * d` immediately force `g = 1`!
  have hgdd_cop : NatCoprime g (d * d) := natCoprime_mul_right hgd hgd
  have hgcd_eq : Nat.gcd g (d * d) = g := Nat.gcd_eq_left hg_dd
  change g = 1
  rw [← hgcd_eq]
  exact hgdd_cop

/-- **Pairwise Coprimality of Gödel Moduli (`godel_moduli_pairwise_coprime`)**:
    For any sequence `s` and `d := godelStride s = (max(s.length, listMax s))!`,
    the moduli `1 + (i + 1) * d` (`0 ≤ i < s.length`) are pairwise coprime. -/
theorem godel_moduli_pairwise_coprime (s : List Nat) :
    PairwiseCoprimeList ((List.range s.length).map (godelModulus (godelStride s))) := by
  rw [pairwiseCoprimeList_iff_idx]
  intro i j hi hj hne
  simp only [List.length_map, List.length_range] at hi hj
  simp only [List.getElem_map, List.getElem_range]
  cases Nat.lt_or_gt_of_ne hne with
  | inl hij =>
    have hdvd : (j - i) ∣ godelStride s :=
      dvd_fact (by omega) (by omega)
    exact godel_moduli_coprime hij hdvd
  | inr hji =>
    have hdvd : (i - j) ∣ godelStride s :=
      dvd_fact (by omega) (by omega)
    exact natCoprime_comm (godel_moduli_coprime hji hdvd)

/-- Index-form pairwise coprimality of Gödel moduli for `0 ≤ i, j < s.length`. -/
theorem godel_moduli_pairwise_coprime_idx (s : List Nat) {i j : Nat}
    (hi : i < s.length) (hj : j < s.length) (hne : i ≠ j) :
    NatCoprime (godelModulus (godelStride s) i) (godelModulus (godelStride s) j) := by
  have h := (pairwiseCoprimeList_iff_idx _).mp (godel_moduli_pairwise_coprime s) i j
    (by simp [hi]) (by simp [hj]) hne
  simpa using h

/-- Every entry `s[i]` is strictly smaller than its Gödel modulus `1 + (i + 1) * godelStride s`. -/
theorem godel_elem_lt_modulus (s : List Nat) {i : Nat} (hi : i < s.length) :
    s[i] < godelModulus (godelStride s) i := by
  have h1 : s[i] ≤ listMax s := elem_le_listMax hi
  have h2 : max s.length (listMax s) ≤ godelStride s := le_fact (max s.length (listMax s))
  have h3 : 1 * godelStride s ≤ (i + 1) * godelStride s :=
    Nat.mul_le_mul_right (godelStride s) (by omega)
  unfold godelModulus
  omega

/-- **Explicit Constructive Gödel β-Function Coding (`godel_beta_coding_explicit`)**:
    For every finite sequence `s : List Nat`, the computable pair `(godelCode s, godelStride s)`
    decodes `s` entry-by-entry via `godelBeta` and obeys `godelCode s < prodModuli s.length (godelStride s)`. -/
theorem godel_beta_coding_explicit (s : List Nat) :
    (∀ i : Nat, (hi : i < s.length) → godelBeta (godelCode s) (godelStride s) i = s[i]) ∧
    godelCode s < prodModuli s.length (godelStride s) := by
  let ms := (List.range s.length).map (godelModulus (godelStride s))
  let xs := s.zip ms
  have hms_len : ms.length = s.length := by simp [ms]
  have hmap : xs.map Prod.snd = ms := map_snd_zip s ms hms_len.symm
  have hprod : prodModuliList xs = prodModuli s.length (godelStride s) := by
    rw [prodModuliList_eq_listProd, hmap]
    rfl
  have hpos : ∀ p ∈ xs, 0 < p.2 := by
    intro p hp
    have hm : p.2 ∈ ms := by rw [← hmap]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hm with ⟨i, _, hi⟩
    rw [← hi]
    unfold godelModulus; omega
  have hcop : PairwiseCoprimeList (xs.map Prod.snd) := by
    rw [hmap]
    exact godel_moduli_pairwise_coprime s
  constructor
  · intro i hi
    have hix : i < xs.length := by
      have := congrArg List.length hmap
      simp [ms] at this
      omega
    have hmod := crtList_mod hpos hcop i hix
    have hget : xs[i] = (s[i], ms[i]'(by simp [ms, hi])) := List.getElem_zip
    rw [hget] at hmod
    have hms_i : ms[i]'(by simp [ms, hi]) = godelModulus (godelStride s) i := by simp [ms]
    rw [hms_i] at hmod
    unfold godelBeta godelCode
    change crtList xs % godelModulus (godelStride s) i = s[i]
    rw [hmod, Nat.mod_eq_of_lt (godel_elem_lt_modulus s hi)]
  · unfold godelCode
    change crtList xs < prodModuli s.length (godelStride s)
    rw [← hprod]
    exact crtList_lt hpos

/-- **Gödel's β-Function Theorem (`godel_beta_coding`)**:
    Every finite sequence `s : List Nat` is encoded by `(c, d)` with `c < prodModuli s.length d`
    such that `∀ i < s.length, godelBeta c d i = s[i]`. -/
theorem godel_beta_coding (s : List Nat) :
    ∃ c d : Nat,
      (∀ i : Nat, (hi : i < s.length) → godelBeta c d i = s[i]) ∧
      c < prodModuli s.length d :=
  ⟨godelCode s, godelStride s, godel_beta_coding_explicit s⟩

/-! ## Section 4: Direct Certification of `TargetIFormula.betaRel` & `powerTable` -/

/-- **Exact Bridge to `TargetIFormula.betaRel` (`godelBeta_iff_targetIFormula_betaRel`)**:
    `godelBeta c d i = v ↔ TargetCalculus.betaRel i v c d`. -/
theorem godelBeta_iff_targetIFormula_betaRel (c d i v : Nat) :
    godelBeta c d i = v ↔ TargetCalculus.betaRel i v c d := by
  rw [TargetCalculus.betaRel_iff_mod]
  unfold godelBeta godelModulus
  rw [Nat.add_comm 1 ((i + 1) * d), eq_comm]

/-- **Functionality of `TargetIFormula.betaRel` (`targetIFormula_betaRel_functional`)**. -/
theorem targetIFormula_betaRel_functional {i v₁ v₂ c d : Nat}
    (h1 : TargetCalculus.betaRel i v₁ c d) (h2 : TargetCalculus.betaRel i v₂ c d) :
    v₁ = v₂ := by
  rw [← godelBeta_iff_targetIFormula_betaRel] at h1 h2
  exact h1.symm.trans h2

/-- **Totality of `TargetIFormula.betaRel` (`targetIFormula_betaRel_total`)**. -/
theorem targetIFormula_betaRel_total (c d i : Nat) :
    ∃ v : Nat, TargetCalculus.betaRel i v c d :=
  ⟨godelBeta c d i, (godelBeta_iff_targetIFormula_betaRel c d i _).mp rfl⟩

/-- **Completeness of `TargetIFormula.betaRel` (`targetIFormula_betaRel_complete`)**:
    Every finite sequence `s : List Nat` is representable by `TargetIFormula.betaRel` with
    explicit constructive witness `c < prodModuli s.length d`! -/
theorem targetIFormula_betaRel_complete (s : List Nat) :
    ∃ c d : Nat,
      (∀ i : Nat, (hi : i < s.length) → TargetCalculus.betaRel i s[i] c d) ∧
      c < prodModuli s.length d := by
  rcases godel_beta_coding s with ⟨c, d, hdec, hlt⟩
  exact ⟨c, d, fun i hi => (godelBeta_iff_targetIFormula_betaRel c d i s[i]).mp (hdec i hi), hlt⟩

/-- **Constructive `TargetIFormula.powerTable` Existence (`targetIFormula_powerTable_exists`)**:
    For every `last base : Nat`, the geometric sequence `[base^0, base^1, ..., base^last]` is
    explicitly realized by `TargetCalculus.powerTable`! -/
theorem targetIFormula_powerTable_exists (last base : Nat) :
    ∃ u num stride : Nat, TargetCalculus.powerTable u last base num stride := by
  let s := (List.range (last + 1)).map (fun k => base ^ k)
  rcases targetIFormula_betaRel_complete s with ⟨num, stride, hbeta, _⟩
  refine ⟨listMax s + 1, num, stride, ?_, ?_⟩
  · have h0 := hbeta 0 (by simp [s])
    simpa [s] using h0
  · intro k hk
    have hk_lt : k < s.length := by simp [s]; omega
    have hk1_lt : k + 1 < s.length := by simp [s]; omega
    have hbk := hbeta k hk_lt
    have hbk1 := hbeta (k + 1) hk1_lt
    have hle : s[k] ≤ listMax s := elem_le_listMax hk_lt
    have hsk : s[k] = base ^ k := by simp [s]
    rw [hsk] at hle
    simp only [List.getElem_map, List.getElem_range, s] at hbk hbk1
    refine ⟨base ^ k, by omega, hbk, ?_⟩
    have hpow : base * base ^ k = base ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    exact hbk1

/-! ## Section 5: Concrete Kernel Witnesses (`by rfl`, Zero Axioms!) & Master Certificate -/

/-- Classic Sunzi two-modulus CRT witness: `8 % 3 = 2` and `8 % 5 = 3`. -/
theorem witness_crtTwo_3_5 : crtTwo 2 3 3 5 = 8 := rfl

/-- Classic Sunzi three-modulus CRT witness: `23 ≡ 2 (mod 3), 3 (mod 5), 2 (mod 7)`. -/
theorem witness_crtList_3_5_7 : crtList [(2, 3), (3, 5), (2, 7)] = 23 := rfl

/-- Exact kernel witness for `[2, 0, 1]` (`godelStride = 3! = 6`, moduli `7, 13, 19`). -/
theorem witness_godel_201_stride : godelStride [2, 0, 1] = 6 := rfl

theorem witness_godel_201_decode :
    [godelBeta (godelCode [2, 0, 1]) (godelStride [2, 0, 1]) 0,
     godelBeta (godelCode [2, 0, 1]) (godelStride [2, 0, 1]) 1,
     godelBeta (godelCode [2, 0, 1]) (godelStride [2, 0, 1]) 2] = [2, 0, 1] := rfl

/-- Exact kernel witness for `[3, 1, 4, 1, 5]` (`godelStride = 5! = 120`, moduli `121, 241, 361, 481, 601`). -/
theorem witness_godel_pi5_stride : godelStride [3, 1, 4, 1, 5] = 120 := rfl

theorem witness_godel_pi5_decode :
    [godelBeta (godelCode [3, 1, 4, 1, 5]) (godelStride [3, 1, 4, 1, 5]) 0,
     godelBeta (godelCode [3, 1, 4, 1, 5]) (godelStride [3, 1, 4, 1, 5]) 1,
     godelBeta (godelCode [3, 1, 4, 1, 5]) (godelStride [3, 1, 4, 1, 5]) 2,
     godelBeta (godelCode [3, 1, 4, 1, 5]) (godelStride [3, 1, 4, 1, 5]) 3,
     godelBeta (godelCode [3, 1, 4, 1, 5]) (godelStride [3, 1, 4, 1, 5]) 4] = [3, 1, 4, 1, 5] := rfl

/-- **Master `PC-GODEL-BETA` Constructive Certificate**:
    Simultaneously packages Bézout's identity, coprimality closure, two-modulus & list CRT,
    Gödel moduli pairwise coprimality, Gödel's β-function coding theorem, exact equivalence and
    completeness/functionality of `TargetIFormula.betaRel`, and `powerTable` realizability —
    all 100% constructively (`0` `Classical.choice`). -/
theorem pc_godel_beta_master :
    (∀ a b : Nat, ∃ u v : Int, (Nat.gcd a b : Int) = (a : Int) * u + (b : Int) * v) ∧
    (∀ a b c : Nat, NatCoprime a b → NatCoprime a c → NatCoprime a (b * c)) ∧
    (∀ m n a b : Nat, 0 < m → 0 < n → NatCoprime m n →
      ∃ c < m * n, c % m = a % m ∧ c % n = b % n) ∧
    (∀ s : List Nat,
      ∃ c d : Nat,
        (∀ i : Nat, (hi : i < s.length) → godelBeta c d i = s[i]) ∧
        c < prodModuli s.length d) ∧
    (∀ c d i v : Nat, godelBeta c d i = v ↔ TargetCalculus.betaRel i v c d) ∧
    (∀ s : List Nat,
      ∃ c d : Nat,
        (∀ i : Nat, (hi : i < s.length) → TargetCalculus.betaRel i s[i] c d) ∧
        c < prodModuli s.length d) ∧
    (∀ i v₁ v₂ c d : Nat,
      TargetCalculus.betaRel i v₁ c d → TargetCalculus.betaRel i v₂ c d → v₁ = v₂) ∧
    (∀ last base : Nat, ∃ u num stride : Nat, TargetCalculus.powerTable u last base num stride) :=
  ⟨bezout_exists,
   fun _ _ _ hab hac => natCoprime_mul_right hab hac,
   fun _ _ a b hm hn hcop =>
     let ⟨c, hlt, h1, h2, _⟩ := crt_two hm hn hcop a b
     ⟨c, hlt, h1, h2⟩,
   godel_beta_coding,
   godelBeta_iff_targetIFormula_betaRel,
   targetIFormula_betaRel_complete,
   fun _ _ _ _ _ h1 h2 => targetIFormula_betaRel_functional h1 h2,
   targetIFormula_powerTable_exists⟩

end ProtocolC.GodelBetaFunctionAndCRT
