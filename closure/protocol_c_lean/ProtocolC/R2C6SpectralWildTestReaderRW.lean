/-
  Protocol C — R2 C6 Finite-Test Reader (`spectral_wild_test.py`) Target-Calculus Pin
  & Literal `TargetCalculus.RWProof` Library (`R2C6SpectralWildTestReaderRW`)
  ===================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus,
  RWProofCombinatorLibrary, PASemiringLawsRW, PrimitiveRecursiveEvalRW,
  DivModPow2AndBitOpsRW, ReceiptComposition}` ONLY — standalone pure-kernel proofs
  with zero external libraries, zero placeholders, zero compiler-trust reductions,
  zero custom axioms, and zero hardcoded paths).

  Directly formalizes the target-calculus arithmetic reader layer of
  `unit-distance-cutoff/spectral_wild_test.py` (together with its direct PR imports
  `graph_endpoint.py` and `energy_grid.py`) in THREE tightly coupled layers:

  1. **100%-Constructive Discrete Reader Arithmetic (Pure `Init`, Part 1):**
     - Exact trial, precision (`k + 3 + m * n`, where `n = trials m = m * (m + 1)^3`),
       word count `(2 * n + 1)^m`, unit `4^(m * n) * 2^p`, and factor `2^(k + 1)`
       matching `spectral_wild_test.py:16-17, 49, 58-59`;
     - Constructive precision monotonicity & lower bounds, plus the EXACT error-budget
       identity `4 * (factorNat k * 8^(m * n)) = unitNat m n (precisionNat k m n)`
       explaining why `precision = k + 3 + m * n` makes the `L^1`-norm `≤ 8^(m * n)`
       Fourier rounding budget equal to exactly `unit / 4`;
     - Exact zigzag signed arithmetic (`pospartNat`, `negpartNat`, `sintNat`,
       `saddNat`, `snegNat`, `smulNat`, matching `graph_endpoint.py:27-37, 158-164`)
       with constructive offset-invariance (`pospart (sint p n) + n = negpart (sint p n) + p`)
       and strict integer comparison `strictCmpNat F U P N := F * P + 1 ≤ U + F * N`
       (`spectral_wild_test.py:56-63`, `small`), including dyadic scaling invariance,
       signed-equivalence invariance, and precision-`k + 3 + m * n` error halving
       (`2^(k+1)*(Pa-Na) < U ∧ (Pe-Ne) ≤ (Pa-Na) + 8^(m*n) → 2^k*(Pe-Ne) < U`);
     - Exact finite-word reads (`digitNat w (2 * n + 1) j` from `spectral_wild_test.py:51`
       and packed-tape `componentNat tape w` from `energy_grid.py:18-19` &
       `spectral_wild_test.py:53, 80`) with Euclidean quotient-remainder uniqueness,
       `tapeHeader d payload := 2^d * (2 * payload + 1)` round-trip soundness
       (`v2 (tapeHeader d payload) = d`, `componentNat (tapeHeader d payload) w = digitNat payload (2^d) w`),
       and kernel cross-check of the `check_spectral_wild_test.py:61-70` &
       `coset_descent_check.py:24-32` constant-tape strict-sum boundary rows!

  2. **Universal Subtraction-Free First-Order PA Laws in Literal `TargetCalculus.RWProof`
     (`CertRW`, `checkDomain = true`, `noShadowingNNF = true`, Part 2):**
     - `certPrecisionMonoKRW`:
       `∀ k1 k2 m d s, k1 + s = k2 → ∃ w, ((k1 + 3) + m * d) + w = (k2 + 3) + m * d`
     - `certPrecisionMonoMRW`:
       `∀ k m1 m2 d s, m1 + s = m2 → ∃ w, ((k + 3) + m1 * d) + w = (k + 3) + m2 * d`
     - `certPrecisionMonoDRW`:
       `∀ k m d1 d2 s, d1 + s = d2 → ∃ w, ((k + 3) + m * d1) + w = (k + 3) + m * d2`
     - `certStrictCmpScaleTwoRW`:
       `∀ F P N U s, F * P + S(s) = U + F * N → ∃ w, (F * 2) * P + S(w) = U * 2 + (F * 2) * N`
     - `certSignedEquivStrictCmpRW`:
       `∀ F P1 N1 P2 N2 U s, P1 + N2 = N1 + P2 → F * P2 + S(s) = U + F * N2 → ∃ w, F * P1 + S(w) = U + F * N1`
       (simultaneously proves offset-invariance `(P + c, N + c)` and `sint`/`sadd`
       re-normalization invariance of `strict_sum` / `small`!)
     - `certSignedErrorTransferRW`:
       `∀ F Pe Ne Pa Na U E s1 s2, (Pe + Na) + s1 = (Pa + Ne) + E → F * Pa + S(s2) = U + F * Na → ∃ w, F * Pe + S(w) = (U + F * E) + F * Ne`
     - `certDivModStepContraRW`:
       `∀ B q1 q2 r1 r2 k d, q1 + S(k) ≠ q2 ∨ r1 + S(d) ≠ B ∨ B * q1 + r1 ≠ B * q2 + r2`
     - `certDivModSameQuotUniqueRW`:
       `∀ B q1 q2 r1 r2, q1 ≠ q2 ∨ B * q1 + r1 ≠ B * q2 + r2 ∨ r1 = r2`
     - `certR2C6SpectralWildReaderFull`: conjoined 8-law master `CertRW`, proved
       `checkDomain`, `noShadowingNNF = true`, explicit `rwLen < 2^26 < tower 5 < tower 1000`,
       `rwProof_sound_sequent` soundness, and direct `Nat` law extraction!

  3. **Concrete Ground `CertRW` Generators & Live Kernel Benchmarks (Part 3):**
     - `certEvalPrecisionSchedule`, `certEvalPrecisionBudgetEq`, `certEvalStrictSumWitness`,
       `certEvalBaseDigitRead`, `certEvalTapeComponentRead`, and 6 live certified benchmarks
       (`all_r2_c6_spectral_wild_benchmarks_certified`).

  4. **Explicitly Named Remaining Interface Premises (Documented Here & in Report):**
     - `PREMISE_PR_GRAPH_ENCODING`: unfolding `tait.py`'s PR graph atoms `("g", serialize(f), ...)`
       (`trials`, `precision`, `word_count`, `cutoff`, `coefficient`, `weight`, `sum_words`,
       `small`, `address`, `component`, `less`, `positive`) into their Gödel-β / Kleene-T
       PA defining formulas inside `TargetCalculus.Form`;
     - `PREMISE_ID1_OPERATOR_TRANSLATION`: translating the inductive truth atom
       `("i", body, numeral(1), d)` (`spectral_wild_test.py:79`) into second-order `Π^1_1`
       closure in `TargetCalculus.Form`;
     - `PREMISE_GOOD_FOR_GUARD_NOSHADOW`: verifying `h[1] ∉ bound(admissible(body, h, e, a))`
       for callers of `spectral_wild_test.good_for` (`spectral_wild_test.py:92-100`), which
       checks `free(guard)` but does NOT reject binder shadowing of `h[1]` (default `v4210`);
     - `PREMISE_WEIGHT_L1_NORM_BOUND`: analytic/combinatorial bound
       `∑_{w < (2n+1)^m} |weight(R, m, n, w, m)| ≤ 8^(m * n)` connecting `sum_words` to
       the exact Fourier sum on the selected probability laws.
-/
import ProtocolC.TargetCalculus
import ProtocolC.RWProofCombinatorLibrary
import ProtocolC.PASemiringLawsRW
import ProtocolC.PrimitiveRecursiveEvalRW
import ProtocolC.DivModPow2AndBitOpsRW
import ProtocolC.ReceiptComposition

namespace ProtocolC.R2C6SpectralWildTestReaderRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.PrimitiveRecursiveEvalRW
open ProtocolC.DivModPow2AndBitOpsRW
open ProtocolC.ReceiptComposition

/-! ## Part 1: 100%-Constructive Discrete Arithmetic of `spectral_wild_test.py` -/

/-! ### 1A. Trial, Precision (`k + 3 + m * n`), Word-Count, Unit & Factor Schedule -/

/-- Exact trial schedule `trials(m) = m * (m + 1)^3` (`spectral_wild_test.py:16`). -/
def trialsNat (m : Nat) : Nat := m * (m + 1) ^ 3

/-- Exact precision schedule `precision(k, m, n) = (k + 3) + m * n`
    (`spectral_wild_test.py:17`; third parameter `n` corresponds to per-axis trial degree `d`). -/
def precisionNat (k m n : Nat) : Nat := (k + 3) + m * n

/-- Exact finite-word count `word_count(m, n) = (2 * n + 1)^m` (`spectral_wild_test.py:49`). -/
def wordCountNat (m n : Nat) : Nat := (2 * n + 1) ^ m

/-- Exact denominator unit `unit(m, n, p) = 4^(m * n) * 2^p` (`spectral_wild_test.py:58`). -/
def unitNat (m n p : Nat) : Nat := 4 ^ (m * n) * 2 ^ p

/-- Exact strict-comparison factor `factor(k) = 2^(k + 1)` (`spectral_wild_test.py:59`). -/
def factorNat (k : Nat) : Nat := 2 ^ (k + 1)

theorem pow_pos_nat (b k : Nat) (hb : 0 < b) : 0 < b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hb

theorem pow2_pos_r2 (k : Nat) : 0 < 2 ^ k := pow_pos_nat 2 k (by decide)

theorem precisionNat_ge_k_add_3 (k m n : Nat) : k + 3 ≤ precisionNat k m n := by
  unfold precisionNat; omega

theorem precisionNat_ge_mul (k m n : Nat) : m * n ≤ precisionNat k m n := by
  unfold precisionNat; omega

theorem precisionNat_mono_k {k1 k2 : Nat} (m n : Nat) (h : k1 ≤ k2) :
    precisionNat k1 m n ≤ precisionNat k2 m n := by
  unfold precisionNat; omega

theorem precisionNat_mono_m (k : Nat) {m1 m2 : Nat} (n : Nat) (h : m1 ≤ m2) :
    precisionNat k m1 n ≤ precisionNat k m2 n := by
  unfold precisionNat
  have hm : m1 * n ≤ m2 * n := Nat.mul_le_mul_right n h
  omega

theorem precisionNat_mono_n (k m : Nat) {n1 n2 : Nat} (h : n1 ≤ n2) :
    precisionNat k m n1 ≤ precisionNat k m n2 := by
  unfold precisionNat
  have hn : m * n1 ≤ m * n2 := Nat.mul_le_mul_left m h
  omega

theorem wordCountNat_pos (m n : Nat) : 0 < wordCountNat m n :=
  pow_pos_nat (2 * n + 1) m (by omega)

theorem unitNat_pos (m n p : Nat) : 0 < unitNat m n p :=
  Nat.mul_pos (pow_pos_nat 4 (m * n) (by decide)) (pow2_pos_r2 p)

theorem factorNat_pos (k : Nat) : 0 < factorNat k :=
  pow2_pos_r2 (k + 1)

theorem pow4_eq_pow2_two_mul (e : Nat) : 4 ^ e = 2 ^ (2 * e) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Nat.pow_succ, ih, show 2 * (e + 1) = 2 * e + 2 by omega, Nat.pow_add]

theorem pow8_eq_pow2_three_mul (e : Nat) : 8 ^ e = 2 ^ (3 * e) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Nat.pow_succ, ih, show 3 * (e + 1) = 3 * e + 3 by omega, Nat.pow_add]

/-- **Exact Precision Error-Budget Identity (`spectral_wild_test.py:17, 58-59`):**
    At `p = precision(k, m, n) = (k + 3) + m * n`, the scaled `L^1`-norm error
    `factor(k) * 8^(m * n)` is **exactly one quarter** of `unit(m, n, p)`:
    `4 * (2^(k + 1) * 8^(m * n)) = 4^(m * n) * 2^((k + 3) + m * n)`. -/
theorem unitNat_eq_four_mul_factor_mul_eight_pow (k m n : Nat) :
    4 * (factorNat k * 8 ^ (m * n)) = unitNat m n (precisionNat k m n) := by
  unfold factorNat unitNat precisionNat
  rw [pow4_eq_pow2_two_mul, pow8_eq_pow2_three_mul]
  have h4 : (4 : Nat) = 2 ^ 2 := rfl
  rw [h4, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  congr 1
  omega

/-! ### 1B. Zigzag Signed Coding (`graph_endpoint.py:27-37`) & Strict Comparison (`spectral_wild_test.py:56-63`) -/

/-- Exact positive part of zigzag signed code (`graph_endpoint.py:28`). -/
def pospartNat (x : Nat) : Nat := if x % 2 = 0 then x / 2 else 0

/-- Exact negative part of zigzag signed code (`graph_endpoint.py:27`). -/
def negpartNat (x : Nat) : Nat := if x % 2 = 1 then x / 2 + 1 else 0

/-- Exact zigzag signed constructor `sint(p, n)` (`graph_endpoint.py:29-30`). -/
def sintNat (p n : Nat) : Nat :=
  if n ≤ p then 2 * (p - n) else 2 * (n - p) - 1

/-- Exact zigzag signed addition `sadd(x, y)` (`graph_endpoint.py:31-32`). -/
def saddNat (x y : Nat) : Nat :=
  sintNat (pospartNat x + pospartNat y) (negpartNat x + negpartNat y)

/-- Exact zigzag signed negation `sneg(x)` (`graph_endpoint.py:33`). -/
def snegNat (x : Nat) : Nat :=
  sintNat (negpartNat x) (pospartNat x)

/-- Exact zigzag signed multiplication `smul(x, y)` (`graph_endpoint.py:35-37`). -/
def smulNat (x y : Nat) : Nat :=
  sintNat (pospartNat x * pospartNat y + negpartNat x * negpartNat y)
          (pospartNat x * negpartNat y + negpartNat x * pospartNat y)

theorem pospart_or_negpart_zero (x : Nat) : pospartNat x = 0 ∨ negpartNat x = 0 := by
  unfold pospartNat negpartNat
  by_cases h : x % 2 = 0
  · exact Or.inr (by split <;> omega)
  · exact Or.inl (by split <;> omega)

theorem sintNat_offset_eq (p n : Nat) :
    pospartNat (sintNat p n) + n = negpartNat (sintNat p n) + p := by
  unfold sintNat pospartNat negpartNat
  by_cases h : n ≤ p
  · simp only [h, ↓reduceIte]
    split <;> split <;> omega
  · simp only [h, ↓reduceIte]
    split <;> split <;> omega

theorem saddNat_offset_eq (x y : Nat) :
    pospartNat (saddNat x y) + (negpartNat x + negpartNat y) =
      negpartNat (saddNat x y) + (pospartNat x + pospartNat y) :=
  sintNat_offset_eq (pospartNat x + pospartNat y) (negpartNat x + negpartNat y)

theorem snegNat_parts (x : Nat) :
    pospartNat (snegNat x) = negpartNat x ∧ negpartNat (snegNat x) = pospartNat x := by
  unfold snegNat sintNat pospartNat negpartNat
  by_cases h : x % 2 = 0
  · simp only [h, show ¬ (0 = 1) by decide, ↓reduceIte]
    by_cases hx : x / 2 = 0
    · simp only [hx, show (0 : Nat) ≤ 0 by decide, ↓reduceIte]
      decide
    · simp only [show ¬ (x / 2 ≤ 0) by omega, ↓reduceIte]
      constructor <;> (split <;> omega)
  · have h1 : x % 2 = 1 := by omega
    have hle : 0 ≤ x / 2 + 1 := Nat.zero_le _
    simp only [h1, show ¬ (1 = 0) by decide, ↓reduceIte, hle]
    constructor <;> (split <;> omega)

/-- Exact strict integer comparison of `spectral_wild_test.py:60` (`strict_sum` / `small`):
    `factor * pospart + 1 ≤ unit + factor * negpart`, i.e., `F * (P - N) < U`. -/
def strictCmpNat (F U P N : Nat) : Prop := F * P + 1 ≤ U + F * N

instance (F U P N : Nat) : Decidable (strictCmpNat F U P N) :=
  inferInstanceAs (Decidable (F * P + 1 ≤ U + F * N))

/-- Strict comparison evaluated on a zigzag-encoded signed word sum `val`. -/
def strictSumCodeNat (k m n p val : Nat) : Prop :=
  strictCmpNat (factorNat k) (unitNat m n p) (pospartNat val) (negpartNat val)

instance (k m n p val : Nat) : Decidable (strictSumCodeNat k m n p val) :=
  inferInstanceAs (Decidable (strictCmpNat _ _ _ _))

theorem strictCmpNat_offset_iff (F U P N c : Nat) :
    strictCmpNat F U P N ↔ strictCmpNat F U (P + c) (N + c) := by
  unfold strictCmpNat
  rw [Nat.mul_add, Nat.mul_add]
  omega

theorem strictCmpNat_of_signed_equiv {F U P1 N1 P2 N2 : Nat}
    (heq : P1 + N2 = N1 + P2) :
    strictCmpNat F U P1 N1 ↔ strictCmpNat F U P2 N2 := by
  unfold strictCmpNat
  have hm : F * (P1 + N2) = F * (N1 + P2) := congrArg (F * ·) heq
  rw [Nat.mul_add, Nat.mul_add] at hm
  omega

theorem strictCmpNat_scale_two_iff (F U P N : Nat) :
    strictCmpNat F U P N ↔ strictCmpNat (F * 2) (U * 2) P N := by
  unfold strictCmpNat
  have h1 : F * 2 * P = 2 * (F * P) := by rw [Nat.mul_comm F 2, Nat.mul_assoc]
  have h2 : F * 2 * N = 2 * (F * N) := by rw [Nat.mul_comm F 2, Nat.mul_assoc]
  rw [h1, h2]
  omega

theorem strictCmpNat_error_transfer {F U Pe Ne Pa Na E : Nat}
    (hErr : Pe + Na ≤ Pa + Ne + E) (hPass : strictCmpNat F U Pa Na) :
    strictCmpNat F (U + F * E) Pe Ne := by
  unfold strictCmpNat at hPass ⊢
  have hm : F * (Pe + Na) ≤ F * (Pa + Ne + E) := Nat.mul_le_mul_left F hErr
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hm
  omega

/-- **Precision-`k + 3 + m * n` Rounding-Error Halving Soundness (`spectral_wild_test.py:17, 56-63`):**
    If the exact signed Fourier sum `(Pe, Ne)` and the quantized tape sum `(Pa, Na)` satisfy
    `Pe - Ne ≤ (Pa - Na) + 8^(m * n)` (cleared: `Pe + Na ≤ Pa + Ne + 8^(m * n)`) and the
    tape sum passes `small` (`2^(k + 1) * (Pa - Na) < unit(m, n, k + 3 + m * n)`), then the
    exact sum satisfies `2^k * (Pe - Ne) < unit(m, n, k + 3 + m * n)` (strictly `< 1 / 2^k`)! -/
theorem strictSum_precision_error_halving {k m n Pe Ne Pa Na : Nat}
    (hErr : Pe + Na ≤ Pa + Ne + 8 ^ (m * n))
    (hPass : strictCmpNat (factorNat k) (unitNat m n (precisionNat k m n)) Pa Na) :
    strictCmpNat (2 ^ k) (unitNat m n (precisionNat k m n)) Pe Ne := by
  have hTr := strictCmpNat_error_transfer hErr hPass
  have hBud := unitNat_eq_four_mul_factor_mul_eight_pow k m n
  unfold strictCmpNat at hTr ⊢
  unfold factorNat at hTr hBud
  rw [Nat.pow_succ] at hTr hBud
  have hP : 2 ^ k * 2 * Pe = 2 * (2 ^ k * Pe) := by rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
  have hN : 2 ^ k * 2 * Ne = 2 * (2 ^ k * Ne) := by rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
  rw [hP, hN] at hTr
  omega

/-! ### 1C. Literal Finite-Word Reads (`digit` & `component`, `spectral_wild_test.py:51, 53, 80`) -/

/-- Exact base-`base` digit at position `i` (`graph_endpoint.py:19`, `spectral_wild_test.py:51`). -/
def digitNat (x base i : Nat) : Nat := (x / base ^ i) % base

/-- Constructive 2-adic valuation `v_2(w)` (`0` at `w = 0`), matching `width(w)` (`graph_endpoint.py:24`). -/
def v2Nat (w : Nat) : Nat :=
  if h : w = 0 then 0
  else if w % 2 = 0 then 1 + v2Nat (w / 2)
  else 0
termination_by w
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Packed tape constructor `tapeHeader d payload = 2^d * (2 * payload + 1)`
    matching `energy_grid.py:17` (`w = 2^d * (2u + 1)`). -/
def tapeHeader (d payload : Nat) : Nat := 2 ^ d * (2 * payload + 1)

/-- Exact packed-tape word extraction `component(tape, w)` (`energy_grid.py:18-19`,
    `spectral_wild_test.py:53, 80`). -/
def componentNat (tape w : Nat) : Nat :=
  digitNat (tape / 2 ^ (v2Nat tape + 1)) (2 ^ v2Nat tape) w

theorem digitNat_lt {x base i : Nat} (hb : 0 < base) : digitNat x base i < base :=
  Nat.mod_lt _ hb

theorem digitNat_word_lt (w n j : Nat) : digitNat w (2 * n + 1) j < 2 * n + 1 :=
  digitNat_lt (by omega)

theorem divMod_unique_nat {B q1 q2 r1 r2 : Nat}
    (hr1 : r1 < B) (hr2 : r2 < B) (heq : B * q1 + r1 = B * q2 + r2) :
    q1 = q2 ∧ r1 = r2 := by
  have hq : q1 = q2 := by
    cases Nat.lt_trichotomy q1 q2 with
    | inl hlt =>
      have hle : q1 + 1 ≤ q2 := hlt
      have hm : B * (q1 + 1) ≤ B * q2 := Nat.mul_le_mul_left B hle
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
    | inr hrest =>
      cases hrest with
      | inl h => exact h
      | inr hgt =>
        have hle : q2 + 1 ≤ q1 := hgt
        have hm : B * (q2 + 1) ≤ B * q1 := Nat.mul_le_mul_left B hle
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
  subst hq
  exact ⟨rfl, by omega⟩

theorem digitNat_unique {x base i q r : Nat} (hb : 0 < base)
    (hdiv : x / base ^ i = base * q + r) (hr : r < base) :
    digitNat x base i = r := by
  unfold digitNat
  have hdm : base * ((x / base ^ i) / base) + (x / base ^ i) % base = x / base ^ i :=
    Nat.div_add_mod (x / base ^ i) base
  have heq : base * ((x / base ^ i) / base) + (x / base ^ i) % base = base * q + r := by
    rw [hdm, hdiv]
  exact (divMod_unique_nat (Nat.mod_lt _ hb) hr heq).2

theorem v2Nat_odd (payload : Nat) : v2Nat (2 * payload + 1) = 0 := by
  unfold v2Nat
  have hne : 2 * payload + 1 ≠ 0 := by omega
  have hmod : (2 * payload + 1) % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceDIte, hmod, ↓reduceIte]

theorem v2Nat_tapeHeader (d payload : Nat) : v2Nat (tapeHeader d payload) = d := by
  induction d with
  | zero =>
    unfold tapeHeader
    simp only [Nat.pow_zero, Nat.one_mul]
    exact v2Nat_odd payload
  | succ d ih =>
    unfold tapeHeader
    have hpos : 0 < 2 ^ d := pow2_pos_r2 d
    have hval : 2 ^ (d + 1) * (2 * payload + 1) = 2 * (2 ^ d * (2 * payload + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
    rw [hval]
    conv => lhs; unfold v2Nat
    have hne : 2 * (2 ^ d * (2 * payload + 1)) ≠ 0 := by
      have : 0 < 2 ^ d * (2 * payload + 1) := Nat.mul_pos hpos (by omega)
      omega
    have hmod : (2 * (2 ^ d * (2 * payload + 1))) % 2 = 0 := by omega
    have hdiv : (2 * (2 ^ d * (2 * payload + 1))) / 2 = 2 ^ d * (2 * payload + 1) := by omega
    simp only [hne, ↓reduceDIte, hmod, ↓reduceIte, hdiv]
    unfold tapeHeader at ih
    rw [ih]
    omega

theorem tapeHeader_div_payload (d payload : Nat) :
    tapeHeader d payload / 2 ^ (d + 1) = payload := by
  unfold tapeHeader
  have hpos : 0 < 2 ^ (d + 1) := pow2_pos_r2 (d + 1)
  have hEq : 2 ^ d * (2 * payload + 1) = 2 ^ (d + 1) * payload + 2 ^ d := by
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ d) 2, ← Nat.mul_assoc]
    have : 2 * 2 ^ d * payload = 2 ^ d * 2 * payload := by rw [Nat.mul_comm 2 (2 ^ d)]
    omega
  have hrem : 2 ^ d < 2 ^ (d + 1) := by
    rw [Nat.pow_succ]; have := pow2_pos_r2 d; omega
  have hdm : 2 ^ (d + 1) * (2 ^ d * (2 * payload + 1) / 2 ^ (d + 1)) +
      (2 ^ d * (2 * payload + 1)) % 2 ^ (d + 1) = 2 ^ d * (2 * payload + 1) :=
    Nat.div_add_mod _ _
  have hdm2 : 2 ^ (d + 1) * (2 ^ d * (2 * payload + 1) / 2 ^ (d + 1)) +
      (2 ^ d * (2 * payload + 1)) % 2 ^ (d + 1) = 2 ^ (d + 1) * payload + 2 ^ d := by
    rw [hdm, hEq]
  exact (divMod_unique_nat (Nat.mod_lt _ hpos) hrem hdm2).1

/-- **Packed-Tape Component Soundness (`energy_grid.py:18-19`, `spectral_wild_test.py:53, 80`):**
    Extracting word `w` from `tapeHeader d payload = 2^d * (2 * payload + 1)` recovers
    the exact `w`-th base-`2^d` digit of `payload`! -/
theorem componentNat_tapeHeader (d payload w : Nat) :
    componentNat (tapeHeader d payload) w = digitNat payload (2 ^ d) w := by
  unfold componentNat
  rw [v2Nat_tapeHeader, tapeHeader_div_payload]

theorem componentNat_lt_base (d payload w : Nat) :
    componentNat (tapeHeader d payload) w < 2 ^ d := by
  rw [componentNat_tapeHeader]
  exact digitNat_lt (pow2_pos_r2 d)

/-- **Exact `check_spectral_wild_test.py:61-70` & `coset_descent_check.py:24-32` Fixture Cross-Check:**
    At `m = 1`, `n = trials(1) = 8`, `p = 6`, `k = 0`:
    - `trialsNat 1 = 8`, `precisionNat 3 1 8 = 14`, `wordCountNat 1 8 = 17`
    - For a constant tape of value `v`, `sum_words = 4^(m*n) * v`, so `small(0, 0, 1, 8, 6, tape)`
      reduces to `2 * pospart(enc v) < 64 + 2 * negpart(enc v)` ↔ `v < 32`!
    - Checks `v ∈ {-1, 0, 1, 16, 31}` PASS (`True`) and `v ∈ {32, 64}` REJECT (`False`)! -/
theorem fixture_spectral_wild_boundary_rows :
    trialsNat 1 = 8 ∧
    precisionNat 3 1 8 = 14 ∧
    wordCountNat 1 8 = 17 ∧
    strictCmpNat (factorNat 0) (2 ^ 6) (pospartNat 1) (negpartNat 1) ∧
    strictCmpNat (factorNat 0) (2 ^ 6) (pospartNat 0) (negpartNat 0) ∧
    strictCmpNat (factorNat 0) (2 ^ 6) (pospartNat 2) (negpartNat 2) ∧
    strictCmpNat (factorNat 0) (2 ^ 6) (pospartNat 32) (negpartNat 32) ∧
    strictCmpNat (factorNat 0) (2 ^ 6) (pospartNat 62) (negpartNat 62) ∧
    ¬ strictCmpNat (factorNat 0) (2 ^ 6) (pospartNat 64) (negpartNat 64) ∧
    ¬ strictCmpNat (factorNat 0) (2 ^ 6) (pospartNat 128) (negpartNat 128) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide⟩

/-! ## Part 2: Universal Subtraction-Free PA Reader Laws in Literal `TargetCalculus.RWProof` (`CertRW`) -/

private theorem strLen_Exists : "Exists".length = 6 := rfl

/-! ### 2A. Local Reusable `CertRW` Combinators -/

private theorem noShadowing_of_lit (ns : List Nat) {f : NNFForm} (hf : isLiteralNNF f = true) :
    noShadowingNNF ns [] f = true := by
  cases f <;> simp [isLiteralNNF] at hf <;> rfl

private theorem freeForTerm_of_lit (x : Nat) (t : Term) {f : NNFForm} (hf : isLiteralNNF f = true) :
    freeForTermNNF x t f = true := by
  cases f <;> simp [isLiteralNNF] at hf <;> rfl

private theorem isLiteral_subst (x : Nat) (t : Term) {f : NNFForm} (hf : isLiteralNNF f = true) :
    isLiteralNNF (substNNF x t f) = true := by
  cases f <;> simp [isLiteralNNF] at hf <;> rfl

/-- Instantiate `∀0 ∀1 ∀2 (a ∨ b)` (with `a, b` literals) at `(r, s, t)` and unpack into `[a', b']`. -/
def certInst012OrLitR {a b : NNFForm}
    (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true)
    (p : CertRW [.all 0 (.all 1 (.all 2 (.or a b)))])
    (r s t : Term) (h1r : 1 ∉ termVars r) (h2r : 2 ∉ termVars r) (h2s : 2 ∉ termVars s) :
    CertRW [substNNF 2 t (substNNF 1 s (substNNF 0 r a)),
            substNNF 2 t (substNNF 1 s (substNNF 0 r b))] :=
  have hns0 : noShadowingNNF [] [] (.all 0 (.all 1 (.all 2 (.or a b)))) = true := by
    simp [noShadowingNNF, noShadowing_of_lit _ ha, noShadowing_of_lit _ hb]
  have hfree0 : freeForTermNNF 0 r (.all 1 (.all 2 (.or a b))) = true := by
    simp [freeForTermNNF, h1r, h2r, freeForTerm_of_lit 0 r ha, freeForTerm_of_lit 0 r hb]
  have hsub0 : substNNF 0 r (.all 1 (.all 2 (.or a b))) =
      .all 1 (.all 2 (.or (substNNF 0 r a) (substNNF 0 r b))) := by simp [substNNF]
  have ha0 : isLiteralNNF (substNNF 0 r a) = true := isLiteral_subst 0 r ha
  have hb0 : isLiteralNNF (substNNF 0 r b) = true := isLiteral_subst 0 r hb
  let taut0 : CertRW [dualNNF (substNNF 0 r (.all 1 (.all 2 (.or a b)))),
                      substNNF 0 r (.all 1 (.all 2 (.or a b)))] :=
    certCast (by rw [hsub0]) (certTautAll2OrLitS 1 2 rfl (substNNF 0 r a) (substNNF 0 r b) ha0 hb0)
  let p12 : CertRW [.all 1 (.all 2 (.or (substNNF 0 r a) (substNNF 0 r b)))] :=
    certCast (congrArg (· :: []) hsub0) (certAllNumInstWithTaut r hns0 hfree0 taut0 p)
  have hns1 : noShadowingNNF [] [] (.all 1 (.all 2 (.or (substNNF 0 r a) (substNNF 0 r b)))) = true := by
    simp [noShadowingNNF, noShadowing_of_lit _ ha0, noShadowing_of_lit _ hb0]
  have hfree1 : freeForTermNNF 1 s (.all 2 (.or (substNNF 0 r a) (substNNF 0 r b))) = true := by
    simp [freeForTermNNF, h2s, freeForTerm_of_lit 1 s ha0, freeForTerm_of_lit 1 s hb0]
  have hsub1 : substNNF 1 s (.all 2 (.or (substNNF 0 r a) (substNNF 0 r b))) =
      .all 2 (.or (substNNF 1 s (substNNF 0 r a)) (substNNF 1 s (substNNF 0 r b))) := by simp [substNNF]
  have ha1 : isLiteralNNF (substNNF 1 s (substNNF 0 r a)) = true := isLiteral_subst 1 s ha0
  have hb1 : isLiteralNNF (substNNF 1 s (substNNF 0 r b)) = true := isLiteral_subst 1 s hb0
  let taut1 : CertRW [dualNNF (substNNF 1 s (.all 2 (.or (substNNF 0 r a) (substNNF 0 r b)))),
                      substNNF 1 s (.all 2 (.or (substNNF 0 r a) (substNNF 0 r b)))] :=
    certCast (by rw [hsub1]) (certTautAllOrLitS 2 _ _ ha1 hb1)
  let p2 : CertRW [.all 2 (.or (substNNF 1 s (substNNF 0 r a)) (substNNF 1 s (substNNF 0 r b)))] :=
    certCast (congrArg (· :: []) hsub1) (certAllNumInstWithTaut s hns1 hfree1 taut1 p12)
  have hns2 : noShadowingNNF [] []
      (.all 2 (.or (substNNF 1 s (substNNF 0 r a)) (substNNF 1 s (substNNF 0 r b)))) = true := by
    simp [noShadowingNNF, noShadowing_of_lit _ ha1, noShadowing_of_lit _ hb1]
  have hfree2 : freeForTermNNF 2 t
      (.or (substNNF 1 s (substNNF 0 r a)) (substNNF 1 s (substNNF 0 r b))) = true := by
    simp [freeForTermNNF, freeForTerm_of_lit 2 t ha1, freeForTerm_of_lit 2 t hb1]
  have ha2 : isLiteralNNF (substNNF 2 t (substNNF 1 s (substNNF 0 r a))) = true := isLiteral_subst 2 t ha1
  have hb2 : isLiteralNNF (substNNF 2 t (substNNF 1 s (substNNF 0 r b))) = true := isLiteral_subst 2 t hb1
  let taut2 : CertRW [dualNNF (substNNF 2 t (.or (substNNF 1 s (substNNF 0 r a)) (substNNF 1 s (substNNF 0 r b)))),
                      substNNF 2 t (.or (substNNF 1 s (substNNF 0 r a)) (substNNF 1 s (substNNF 0 r b)))] :=
    certCast (by simp [substNNF]) (certTautOrLit _ _ ha2 hb2)
  let pOr : CertRW [.or (substNNF 2 t (substNNF 1 s (substNNF 0 r a)))
                        (substNNF 2 t (substNNF 1 s (substNNF 0 r b)))] :=
    certCast (by simp [substNNF]) (certAllNumInstWithTaut t hns2 hfree2 taut2 p2)
  certOrElimLit ha2 hb2 pOr

/-- Capture-free instantiation of `certMulRightDistrib` at `(a, b, c)`: `⊢ (a + b) * c = a * c + b * c`. -/
def certMulRightDistribAtR (a b c : Term)
    (h1a : 1 ∉ termVars a) (h2a : 2 ∉ termVars a) (h2b : 2 ∉ termVars b) :
    CertRW [.eq (.mul (.add a b) c) (.add (.mul a c) (.mul b c))] :=
  have h1a' : substTerm 1 b a = a := substTerm_of_not_mem h1a
  have h2a' : substTerm 2 c a = a := substTerm_of_not_mem h2a
  have h2b' : substTerm 2 c b = b := substTerm_of_not_mem h2b
  certCast (by simp [substTerm, h1a', h2a', h2b'])
    (certInst012Eq certMulRightDistrib a b c h1a h2a h2b)

/-- Capture-free instantiation of `certMulAssoc` at `(a, b, c)`: `⊢ (a * b) * c = a * (b * c)`. -/
def certMulAssocAtR (a b c : Term)
    (h1a : 1 ∉ termVars a) (h2a : 2 ∉ termVars a) (h2b : 2 ∉ termVars b) :
    CertRW [.eq (.mul (.mul a b) c) (.mul a (.mul b c))] :=
  have h1a' : substTerm 1 b a = a := substTerm_of_not_mem h1a
  have h2a' : substTerm 2 c a = a := substTerm_of_not_mem h2a
  have h2b' : substTerm 2 c b = b := substTerm_of_not_mem h2b
  certCast (by simp [substTerm, h1a', h2a', h2b'])
    (certInst012Eq certMulAssoc a b c h1a h2a h2b)

/-- Capture-free instantiation of `certAddCancelLeft` at `(r, s, t)`: `⊢ t + r ≠ t + s, r = s`. -/
def certAddCancelLeftAtR (r s t : Term)
    (h1r : 1 ∉ termVars r) (h2r : 2 ∉ termVars r) (h2s : 2 ∉ termVars s) :
    CertRW [.neq (.add t r) (.add t s), .eq r s] :=
  have h1r' : substTerm 1 s r = r := substTerm_of_not_mem h1r
  have h2r' : substTerm 2 t r = r := substTerm_of_not_mem h2r
  have h2s' : substTerm 2 t s = s := substTerm_of_not_mem h2s
  certCast (by simp [substNNF, substTerm, h1r', h2r', h2s'])
    (certInst012OrLitR rfl rfl certAddCancelLeft r s t h1r h2r h2s)

/-- Pack `[A, B, C]` into `[A ∨ (B ∨ C)]`. -/
def certPackOr3R {A B C : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    (p : CertRW [A, B, C]) : CertRW [.or A (.or B C)] :=
  have hBC : noShadowingNNF [] [] (.or B C) = true := by simp [noShadowingNNF, hB, hC]
  let p1 : CertRW [B, A, C] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple hB hA hC) p
  let p2 : CertRW [.or B C, A, C] :=
    certOrIntroLeft B C hB hC (noShadowSeq_pair hA hC) p1
  let p3 : CertRW [C, A, .or B C] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple hC hA hBC) p2
  let p4 : CertRW [.or B C, A, .or B C] :=
    certOrIntroRight B C hB hC (noShadowSeq_pair hA hBC) p3
  let p5 : CertRW [A, .or B C] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_pair hA hBC) p4
  certPackOr hA hBC p5

/-- Existential witness introduction in the second slot: `[A, φ[w/x]] → [A, ∃x φ]`. -/
def certExInSecondR {A φ : NNFForm} {x : Nat} (w : Term)
    (hA : noShadowingNNF [] [] A = true)
    (hEx : noShadowingNNF [] [] (.ex x φ) = true)
    (hfree : freeForTermNNF x w φ = true)
    (p : CertRW [A, substNNF x w φ]) : CertRW [A, .ex x φ] :=
  have hsub : noShadowingNNF [] [] (substNNF x w φ) = true := by
    have hφ : noShadowingNNF [] [] φ = true := by
      simp only [noShadowingNNF, Bool.and_eq_true] at hEx
      exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hEx.2
    rw [noShadowingNNF_substNNF]; exact hφ
  let pSw : CertRW [substNNF x w φ, A] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hsub hA) p
  let pEx : CertRW [.ex x φ, A] :=
    ⟨.exNum [A] x φ w hfree pSw.1, ⟨noShadowSeq_pair hEx hA, pSw.2⟩⟩
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hA hEx) pEx

/-- Existential witness introduction in the third slot: `[A, B, φ[w/x]] → [A, B, ∃x φ]`. -/
def certExInThirdR {A B φ : NNFForm} {x : Nat} (w : Term)
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hEx : noShadowingNNF [] [] (.ex x φ) = true)
    (hfree : freeForTermNNF x w φ = true)
    (p : CertRW [A, B, substNNF x w φ]) : CertRW [A, B, .ex x φ] :=
  have hsub : noShadowingNNF [] [] (substNNF x w φ) = true := by
    have hφ : noShadowingNNF [] [] φ = true := by
      simp only [noShadowingNNF, Bool.and_eq_true] at hEx
      exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hEx.2
    rw [noShadowingNNF_substNNF]; exact hφ
  let pSw : CertRW [substNNF x w φ, A, B] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple hsub hA hB) p
  let pEx : CertRW [.ex x φ, A, B] :=
    ⟨.exNum [A, B] x φ w hfree pSw.1, ⟨noShadowSeq_triple hEx hA hB, pSw.2⟩⟩
  certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
    (noShadowSeq_triple hA hB hEx) pEx

/-- Chain conditional equalities `[A, r = s]` and `[B, s = t]` into `[A, B, r = t]`. -/
def certEqTransImp2R {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (p1 : CertRW [A, .eq r s]) (p2 : CertRW [B, .eq s t]) :
    CertRW [A, B, .eq r t] :=
  let tr : CertRW [.neq r s, .neq s t, .eq r t] := certEqTrans r s t
  let p1W : CertRW [.eq r s, .neq s t, A, B, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl))) p1
  let trW : CertRW [.neq r s, .neq s t, A, B, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl))) tr
  let mid : CertRW [.neq s t, A, B, .eq r t] :=
    certCut (.eq r s) (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl)) p1W trW
  let p2W : CertRW [.eq s t, A, B, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl)) p2
  certCut (.eq s t) (noShadowSeq_triple hA hB rfl) p2W mid

/-- Rewrite LHS of `[A, B, s = t]` along `⊢ r = s`. -/
def certEqStepPre2R {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (pEq : CertRW [.eq r s]) (pImp : CertRW [A, B, .eq s t]) :
    CertRW [A, B, .eq r t] :=
  let tr : CertRW [.neq r s, .neq s t, .eq r t] := certEqTrans r s t
  let pEqW : CertRW [.eq r s, .neq s t, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pEq
  let mid : CertRW [.neq s t, .eq r t] :=
    certCut (.eq r s) (noShadowSeq_pair rfl rfl) pEqW tr
  let midW : CertRW [.neq s t, A, B, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl)) mid
  let pImpW : CertRW [.eq s t, A, B, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl)) pImp
  certCut (.eq s t) (noShadowSeq_triple hA hB rfl) pImpW midW

/-- Rewrite RHS of `[A, B, r = s]` along `⊢ s = t`. -/
def certEqStepPost2R {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (pImp : CertRW [A, B, .eq r s]) (pEq : CertRW [.eq s t]) :
    CertRW [A, B, .eq r t] :=
  let tr : CertRW [.neq r s, .neq s t, .eq r t] := certEqTrans r s t
  let trW : CertRW [.neq s t, .neq r s, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) tr
  let pEqW : CertRW [.eq s t, .neq r s, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pEq
  let mid : CertRW [.neq r s, .eq r t] :=
    certCut (.eq s t) (noShadowSeq_pair rfl rfl) pEqW trW
  let midW : CertRW [.neq r s, A, B, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl)) mid
  let pImpW : CertRW [.eq r s, A, B, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl)) pImp
  certCut (.eq r s) (noShadowSeq_triple hA hB rfl) pImpW midW

/-- Chain 1-premise conditional equality `[A, s = t]` with `[s ≠ t, u = v]` into `[A, u = v]`. -/
def certImpCongR {A : NNFForm} {s t u v : Term}
    (hA : noShadowingNNF [] [] A = true)
    (p1 : CertRW [A, .eq s t]) (p2 : CertRW [.neq s t, .eq u v]) :
    CertRW [A, .eq u v] :=
  let q1 : CertRW [.eq s t, A, .eq u v] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hA rfl) p1
  let q2 : CertRW [.neq s t, A, .eq u v] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hA rfl) p2
  certCut (.eq s t) (noShadowSeq_pair hA rfl) q1 q2

/-- Chain 2-premise conditional equality `[A, B, s = t]` with `[s ≠ t, u = v]` into `[A, B, u = v]`. -/
def certImpCong2R {A B : NNFForm} {s t u v : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (p1 : CertRW [A, B, .eq s t]) (p2 : CertRW [.neq s t, .eq u v]) :
    CertRW [A, B, .eq u v] :=
  let q1 : CertRW [.eq s t, A, B, .eq u v] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl)) p1
  let q2 : CertRW [.neq s t, A, B, .eq u v] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl)) p2
  certCut (.eq s t) (noShadowSeq_triple hA hB rfl) q1 q2

/-- Chain 3-premise conditional equality `[A, B, C, s = t]` with `[s ≠ t, u = v]` into `[A, B, C, u = v]`. -/
def certImpCong3R {A B C : NNFForm} {s t u v : Term}
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    (p1 : CertRW [A, B, C, .eq s t]) (p2 : CertRW [.neq s t, .eq u v]) :
    CertRW [A, B, C, .eq u v] :=
  let q1 : CertRW [.eq s t, A, B, C, .eq u v] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hA (noShadowSeq_triple hB hC rfl))) p1
  let q2 : CertRW [.neq s t, A, B, C, .eq u v] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hA (noShadowSeq_triple hB hC rfl))) p2
  certCut (.eq s t) (noShadowSeq_cons_of hA (noShadowSeq_triple hB hC rfl)) q1 q2

/-- Rewrite LHS of `[A, B, C, s = t]` along `⊢ r = s`. -/
def certEqStepPre3R {A B C : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    (pEq : CertRW [.eq r s]) (pImp : CertRW [A, B, C, .eq s t]) :
    CertRW [A, B, C, .eq r t] :=
  let tr : CertRW [.neq r s, .neq s t, .eq r t] := certEqTrans r s t
  let pEqW : CertRW [.eq r s, .neq s t, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pEq
  let mid : CertRW [.neq s t, .eq r t] :=
    certCut (.eq r s) (noShadowSeq_pair rfl rfl) pEqW tr
  certImpCong3R hA hB hC pImp mid

/-- Rewrite RHS of `[A, B, C, r = s]` along `⊢ s = t`. -/
def certEqStepPost3R {A B C : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    (pImp : CertRW [A, B, C, .eq r s]) (pEq : CertRW [.eq s t]) :
    CertRW [A, B, C, .eq r t] :=
  let tr : CertRW [.neq r s, .neq s t, .eq r t] := certEqTrans r s t
  let trW : CertRW [.neq s t, .neq r s, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) tr
  let pEqW : CertRW [.eq s t, .neq r s, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pEq
  let mid : CertRW [.neq r s, .eq r t] :=
    certCut (.eq s t) (noShadowSeq_pair rfl rfl) pEqW trW
  certImpCong3R hA hB hC pImp mid

/-- Chain `[A, B, r = s]` and `[C, s = t]` into `[A, B, C, r = t]`. -/
def certEqTransImp21R {A B C : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    (p1 : CertRW [A, B, .eq r s]) (p2 : CertRW [C, .eq s t]) :
    CertRW [A, B, C, .eq r t] :=
  let tr : CertRW [.neq r s, .neq s t, .eq r t] := certEqTrans r s t
  let p1W : CertRW [.eq r s, .neq s t, A, B, C, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hA (noShadowSeq_triple hB hC rfl)))) p1
  let trW : CertRW [.neq r s, .neq s t, A, B, C, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hA (noShadowSeq_triple hB hC rfl)))) tr
  let mid : CertRW [.neq s t, A, B, C, .eq r t] :=
    certCut (.eq r s) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hA (noShadowSeq_triple hB hC rfl))) p1W trW
  let p2W : CertRW [.eq s t, A, B, C, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hA (noShadowSeq_triple hB hC rfl))) p2
  certCut (.eq s t) (noShadowSeq_cons_of hA (noShadowSeq_triple hB hC rfl)) p2W mid

/-- Helper: `⊢ (a + b) + c = (a + c) + b` (right-swap of inner summands). -/
def certAddRightCommAt (a b c : Term) :
    CertRW [.eq (.add (.add a b) c) (.add (.add a c) b)] :=
  let e1 := certAddAssocAt a b c
  let e2 := certAddCongRightApply a (certAddCommAt b c)
  let e3 := certEqSymmApply (certAddAssocAt a c b)
  certEqTransApply e1 (certEqTransApply e2 e3)

/-- Helper: `⊢ (a + b) + (c + d) = (a + c) + (b + d)` (4-term additive interchange). -/
def certAddFourSwapAt (a b c d : Term) :
    CertRW [.eq (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d))] :=
  let e1 := certEqSymmApply (certAddAssocAt (.add a b) c d)
  let e2 := certAddCongLeftApply (certAddRightCommAt a b c) d
  let e3 := certAddAssocAt (.add a c) b d
  certEqTransApply e1 (certEqTransApply e2 e3)

/-! ### 2B. Pillar A — Precision `k + 3 + m * d` Monotonicity & Dyadic Scaling in Literal `CertRW` -/

/-- Precision term `(k + 3) + m * d` (`spectral_wild_test.py:17`). -/
def precTerm (k m d : Term) : Term := .add (.add k (numTerm 3)) (.mul m d)

/-- Law 1: `∀ k1 k2 m d s, k1 + s = k2 → ∃ w, ((k1 + 3) + m * d) + w = (k2 + 3) + m * d`. -/
def precisionMonoKForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14
    (.or (.neq (.add (.var 10) (.var 14)) (.var 11))
         (.ex 15 (.eq (.add (precTerm (.var 10) (.var 12) (.var 13)) (.var 15))
                      (precTerm (.var 11) (.var 12) (.var 13)))))))))

theorem precisionMonoKForm_noShadowing :
    noShadowingNNF [] [] precisionMonoKForm = true := rfl

/-- **Universal Literal `CertRW` Law 1 (`certPrecisionMonoKRW`):**
    Certifies `k1 ≤ k2 → precision(k1, m, d) ≤ precision(k2, m, d)` with witness `w := s`. -/
def certPrecisionMonoKRW : CertRW [precisionMonoKForm] :=
  let k1 : Term := .var 10
  let k2 : Term := .var 11
  let m : Term := .var 12
  let d : Term := .var 13
  let s : Term := .var 14
  let c3 : Term := numTerm 3
  let md : Term := .mul m d
  -- From `k1 + s = k2`, lift to `((k1 + s) + 3) + md = (k2 + 3) + md`
  let p1 : CertRW [.neq (.add k1 s) k2, .eq (.add (.add k1 s) c3) (.add k2 c3)] :=
    certAddCongLeft (.add k1 s) k2 c3
  let p2 : CertRW [.neq (.add k1 s) k2, .eq (.add (.add (.add k1 s) c3) md) (.add (.add k2 c3) md)] :=
    certImpCongR rfl p1 (certAddCongLeft (.add (.add k1 s) c3) (.add k2 c3) md)
  -- Rewrite LHS: `((k1 + 3) + md) + s = ((k1 + 3) + s) + md = ((k1 + s) + 3) + md`
  let e1 : CertRW [.eq (.add (.add (.add k1 c3) md) s) (.add (.add (.add k1 c3) s) md)] :=
    certAddRightCommAt (.add k1 c3) md s
  let e2 : CertRW [.eq (.add (.add (.add k1 c3) s) md) (.add (.add (.add k1 s) c3) md)] :=
    certAddCongLeftApply (certAddRightCommAt k1 c3 s) md
  let pWit : CertRW [.neq (.add k1 s) k2,
                     .eq (.add (precTerm k1 m d) s) (precTerm k2 m d)] :=
    certEqStepPre rfl (certEqTransApply e1 e2) p2
  let bodyEx : NNFForm := .eq (.add (precTerm k1 m d) (.var 15)) (precTerm k2 m d)
  let pCast : CertRW [.neq (.add k1 s) k2, substNNF 15 s bodyEx] :=
    certCast (by simp [bodyEx, precTerm, k1, k2, m, d, s, substNNF, substTerm, numTerm, numeral]) pWit
  let pEx : CertRW [.neq (.add k1 s) k2, .ex 15 bodyEx] :=
    certExInSecondR s rfl rfl (by simp [bodyEx, freeForTermNNF]) pCast
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certPackOr rfl rfl pEx)))))

/-- Law 2: `∀ k m1 m2 d s, m1 + s = m2 → ∃ w, ((k + 3) + m1 * d) + w = (k + 3) + m2 * d`. -/
def precisionMonoMForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14
    (.or (.neq (.add (.var 11) (.var 14)) (.var 12))
         (.ex 15 (.eq (.add (precTerm (.var 10) (.var 11) (.var 13)) (.var 15))
                      (precTerm (.var 10) (.var 12) (.var 13)))))))))

theorem precisionMonoMForm_noShadowing :
    noShadowingNNF [] [] precisionMonoMForm = true := rfl

/-- **Universal Literal `CertRW` Law 2 (`certPrecisionMonoMRW`):**
    Certifies `m1 ≤ m2 → precision(k, m1, d) ≤ precision(k, m2, d)` with witness `w := s * d`. -/
def certPrecisionMonoMRW : CertRW [precisionMonoMForm] :=
  let k : Term := .var 10
  let m1 : Term := .var 11
  let m2 : Term := .var 12
  let d : Term := .var 13
  let s : Term := .var 14
  let k3 : Term := .add k (numTerm 3)
  let w : Term := .mul s d
  let p1 : CertRW [.neq (.add m1 s) m2, .eq (.mul (.add m1 s) d) (.mul m2 d)] :=
    certMulCongLeft (.add m1 s) m2 d
  let p2 : CertRW [.neq (.add m1 s) m2, .eq (.add k3 (.mul (.add m1 s) d)) (.add k3 (.mul m2 d))] :=
    certImpCongR rfl p1 (certAddCongRight k3 (.mul (.add m1 s) d) (.mul m2 d))
  let e1 : CertRW [.eq (.add (.add k3 (.mul m1 d)) w) (.add k3 (.add (.mul m1 d) w))] :=
    certAddAssocAt k3 (.mul m1 d) w
  let e2 : CertRW [.eq (.add k3 (.add (.mul m1 d) w)) (.add k3 (.mul (.add m1 s) d))] :=
    certAddCongRightApply k3 (certEqSymmApply (certMulRightDistribAtR m1 s d (by decide) (by decide) (by decide)))
  let pWit : CertRW [.neq (.add m1 s) m2,
                     .eq (.add (precTerm k m1 d) w) (precTerm k m2 d)] :=
    certEqStepPre rfl (certEqTransApply e1 e2) p2
  let bodyEx : NNFForm := .eq (.add (precTerm k m1 d) (.var 15)) (precTerm k m2 d)
  let pCast : CertRW [.neq (.add m1 s) m2, substNNF 15 w bodyEx] :=
    certCast (by simp [bodyEx, precTerm, k, m1, m2, d, s, w, substNNF, substTerm, numTerm, numeral]) pWit
  let pEx : CertRW [.neq (.add m1 s) m2, .ex 15 bodyEx] :=
    certExInSecondR w rfl rfl (by simp [bodyEx, freeForTermNNF]) pCast
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certPackOr rfl rfl pEx)))))

/-- Law 3: `∀ k m d1 d2 s, d1 + s = d2 → ∃ w, ((k + 3) + m * d1) + w = (k + 3) + m * d2`. -/
def precisionMonoDForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14
    (.or (.neq (.add (.var 12) (.var 14)) (.var 13))
         (.ex 15 (.eq (.add (precTerm (.var 10) (.var 11) (.var 12)) (.var 15))
                      (precTerm (.var 10) (.var 11) (.var 13)))))))))

theorem precisionMonoDForm_noShadowing :
    noShadowingNNF [] [] precisionMonoDForm = true := rfl

/-- **Universal Literal `CertRW` Law 3 (`certPrecisionMonoDRW`):**
    Certifies `d1 ≤ d2 → precision(k, m, d1) ≤ precision(k, m, d2)` with witness `w := m * s`. -/
def certPrecisionMonoDRW : CertRW [precisionMonoDForm] :=
  let k : Term := .var 10
  let m : Term := .var 11
  let d1 : Term := .var 12
  let d2 : Term := .var 13
  let s : Term := .var 14
  let k3 : Term := .add k (numTerm 3)
  let w : Term := .mul m s
  let p1 : CertRW [.neq (.add d1 s) d2, .eq (.mul m (.add d1 s)) (.mul m d2)] :=
    certMulCongRight m (.add d1 s) d2
  let p2 : CertRW [.neq (.add d1 s) d2, .eq (.add k3 (.mul m (.add d1 s))) (.add k3 (.mul m d2))] :=
    certImpCongR rfl p1 (certAddCongRight k3 (.mul m (.add d1 s)) (.mul m d2))
  let e1 : CertRW [.eq (.add (.add k3 (.mul m d1)) w) (.add k3 (.add (.mul m d1) w))] :=
    certAddAssocAt k3 (.mul m d1) w
  let e2 : CertRW [.eq (.add k3 (.add (.mul m d1) w)) (.add k3 (.mul m (.add d1 s)))] :=
    certAddCongRightApply k3 (certEqSymmApply (certMulLeftDistribAt m d1 s))
  let pWit : CertRW [.neq (.add d1 s) d2,
                     .eq (.add (precTerm k m d1) w) (precTerm k m d2)] :=
    certEqStepPre rfl (certEqTransApply e1 e2) p2
  let bodyEx : NNFForm := .eq (.add (precTerm k m d1) (.var 15)) (precTerm k m d2)
  let pCast : CertRW [.neq (.add d1 s) d2, substNNF 15 w bodyEx] :=
    certCast (by simp [bodyEx, precTerm, k, m, d1, d2, s, w, substNNF, substTerm, numTerm, numeral]) pWit
  let pEx : CertRW [.neq (.add d1 s) d2, .ex 15 bodyEx] :=
    certExInSecondR w rfl rfl (by simp [bodyEx, freeForTermNNF]) pCast
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certPackOr rfl rfl pEx)))))

/-- Law 4: Dyadic scaling invariance of `strict_sum` (`(k, p) ↦ (k + 1, p + 1)`):
    `∀ F P N U s, F * P + S(s) = U + F * N → ∃ w, (F * 2) * P + S(w) = U * 2 + (F * 2) * N`. -/
def strictCmpScaleTwoForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14
    (.or (.neq (.add (.mul (.var 10) (.var 11)) (.succ (.var 14)))
               (.add (.var 13) (.mul (.var 10) (.var 12))))
         (.ex 15 (.eq (.add (.mul (.mul (.var 10) (numTerm 2)) (.var 11)) (.succ (.var 15)))
                      (.add (.mul (.var 13) (numTerm 2))
                            (.mul (.mul (.var 10) (numTerm 2)) (.var 12))))))))))

theorem strictCmpScaleTwoForm_noShadowing :
    noShadowingNNF [] [] strictCmpScaleTwoForm = true := rfl

/-- Helper: `⊢ (F * X) * 2 = (F * 2) * X`. -/
def certMulTwoMidAt (F X : Term)
    (h1F : 1 ∉ termVars F) (h2F : 2 ∉ termVars F) (h2X : 2 ∉ termVars X) :
    CertRW [.eq (.mul (.mul F X) (numTerm 2)) (.mul (.mul F (numTerm 2)) X)] :=
  let two : Term := numTerm 2
  let e1 := certMulAssocAtR F X two h1F h2F h2X
  let e2 := certMulCongRightApply F (certMulCommAt X two)
  let e3 := certEqSymmApply (certMulAssocAtR F two X h1F h2F (by decide))
  certEqTransApply e1 (certEqTransApply e2 e3)

/-- **Universal Literal `CertRW` Law 4 (`certStrictCmpScaleTwoRW`):**
    Certifies dyadic scaling `F * P < U + F * N → (F * 2) * P < U * 2 + (F * 2) * N`
    with witness `w := s * 2 + 1`. -/
def certStrictCmpScaleTwoRW : CertRW [strictCmpScaleTwoForm] :=
  let F : Term := .var 10
  let P : Term := .var 11
  let N : Term := .var 12
  let U : Term := .var 13
  let s : Term := .var 14
  let ss : Term := .succ s
  let two : Term := numTerm 2
  let one : Term := numTerm 1
  let w : Term := .add (.mul s two) one
  let A : NNFForm := .neq (.add (.mul F P) ss) (.add U (.mul F N))
  -- Step 1: multiply assumption on the right by `2`
  let pCong : CertRW [A, .eq (.mul (.add (.mul F P) ss) two) (.mul (.add U (.mul F N)) two)] :=
    certMulCongLeft (.add (.mul F P) ss) (.add U (.mul F N)) two
  -- Step 2: LHS `(F * 2) * P + S(s * 2 + 1) = (F * P + S(s)) * 2`
  let l1 : CertRW [.eq (.add (.mul (.mul F two) P) (.succ w))
                       (.add (.mul (.mul F P) two) (.succ w))] :=
    certAddCongLeftApply (certEqSymmApply (certMulTwoMidAt F P (by decide) (by decide) (by decide))) (.succ w)
  let l2 : CertRW [.eq (.add (.mul (.mul F P) two) (.succ w))
                       (.add (.mul (.mul F P) two) (.add (.mul s two) two))] :=
    certAddCongRightApply (.mul (.mul F P) two) (certEqSymmApply (certAddSuccS (.mul s two) one))
  let l3 : CertRW [.eq (.add (.mul (.mul F P) two) (.add (.mul s two) two))
                       (.add (.mul (.mul F P) two) (.mul ss two))] :=
    certAddCongRightApply (.mul (.mul F P) two) (certEqSymmApply (certMulSuccLeftAt s two))
  let l4 : CertRW [.eq (.add (.mul (.mul F P) two) (.mul ss two))
                       (.mul (.add (.mul F P) ss) two)] :=
    certEqSymmApply (certMulRightDistribAtR (.mul F P) ss two (by decide) (by decide) (by decide))
  let eqL := certEqTransApply l1 (certEqTransApply l2 (certEqTransApply l3 l4))
  -- Step 3: RHS `(U + F * N) * 2 = U * 2 + (F * 2) * N`
  let r1 : CertRW [.eq (.mul (.add U (.mul F N)) two)
                       (.add (.mul U two) (.mul (.mul F N) two))] :=
    certMulRightDistribAtR U (.mul F N) two (by decide) (by decide) (by decide)
  let r2 : CertRW [.eq (.add (.mul U two) (.mul (.mul F N) two))
                       (.add (.mul U two) (.mul (.mul F two) N))] :=
    certAddCongRightApply (.mul U two) (certMulTwoMidAt F N (by decide) (by decide) (by decide))
  let eqR := certEqTransApply r1 r2
  let pWit : CertRW [A, .eq (.add (.mul (.mul F two) P) (.succ w))
                            (.add (.mul U two) (.mul (.mul F two) N))] :=
    certEqStepPost rfl (certEqStepPre rfl eqL pCong) eqR
  let bodyEx : NNFForm :=
    .eq (.add (.mul (.mul F two) P) (.succ (.var 15)))
        (.add (.mul U two) (.mul (.mul F two) N))
  let pCast : CertRW [A, substNNF 15 w bodyEx] :=
    certCast (by simp [bodyEx, F, P, N, U, s, two, one, w, substNNF, substTerm, numeral]) pWit
  let pEx : CertRW [A, .ex 15 bodyEx] :=
    certExInSecondR w rfl rfl (by simp [bodyEx, freeForTermNNF]) pCast
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certPackOr rfl rfl pEx)))))

/-! ### 2C. Pillar B — Signed Word Sum Offset-Invariance & Error-Transfer Laws in Literal `CertRW` -/

/-- Law 5: Signed-pair equivalence & offset-invariance of `strict_sum` / `small`:
    `∀ F P1 N1 P2 N2 U s, P1 + N2 = N1 + P2 → F * P2 + S(s) = U + F * N2 → ∃ w, F * P1 + S(w) = U + F * N1`. -/
def signedEquivStrictCmpForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14 (.all 15 (.all 16
    (.or (.neq (.add (.var 11) (.var 14)) (.add (.var 12) (.var 13)))
         (.or (.neq (.add (.mul (.var 10) (.var 13)) (.succ (.var 16)))
                    (.add (.var 15) (.mul (.var 10) (.var 14))))
              (.ex 17 (.eq (.add (.mul (.var 10) (.var 11)) (.succ (.var 17)))
                           (.add (.var 15) (.mul (.var 10) (.var 12)))))))))))))

theorem signedEquivStrictCmpForm_noShadowing :
    noShadowingNNF [] [] signedEquivStrictCmpForm = true := rfl

/-- **Universal Literal `CertRW` Law 5 (`certSignedEquivStrictCmpRW`):**
    Certifies that `P1 + N2 = N1 + P2` (signed equality `P1 - N1 = P2 - N2`, covering BOTH
    offset shifts `(P + c, N + c)` AND `sint`/`sadd` normalization in `sum_words`) transfers
    `F * P2 < U + F * N2` to `F * P1 < U + F * N1` with identical witness `w := s`! -/
def certSignedEquivStrictCmpRW : CertRW [signedEquivStrictCmpForm] :=
  let F : Term := .var 10
  let P1 : Term := .var 11
  let N1 : Term := .var 12
  let P2 : Term := .var 13
  let N2 : Term := .var 14
  let U : Term := .var 15
  let s : Term := .var 16
  let ss : Term := .succ s
  let FP1 : Term := .mul F P1
  let FN1 : Term := .mul F N1
  let FP2 : Term := .mul F P2
  let FN2 : Term := .mul F N2
  let A : NNFForm := .neq (.add P1 N2) (.add N1 P2)
  let B : NNFForm := .neq (.add FP2 ss) (.add U FN2)
  -- From `P1 + N2 = N1 + P2`: `F * (P1 + N2) = F * (N1 + P2)`
  let p1 : CertRW [A, .eq (.mul F (.add P1 N2)) (.mul F (.add N1 P2))] :=
    certMulCongRight F (.add P1 N2) (.add N1 P2)
  let p2 : CertRW [A, .eq (.add FP1 FN2) (.add FN1 FP2)] :=
    certEqStepPost rfl (certEqStepPre rfl (certEqSymmApply (certMulLeftDistribAt F P1 N2)) p1)
      (certMulLeftDistribAt F N1 P2)
  let p3 : CertRW [A, .eq (.add (.add FP1 FN2) ss) (.add (.add FN1 FP2) ss)] :=
    certImpCongR rfl p2 (certAddCongLeft (.add FP1 FN2) (.add FN1 FP2) ss)
  -- From `FP2 + ss = U + FN2`: `FN1 + (FP2 + ss) = FN1 + (U + FN2)`
  let q1 : CertRW [B, .eq (.add FN1 (.add FP2 ss)) (.add FN1 (.add U FN2))] :=
    certAddCongRight FN1 (.add FP2 ss) (.add U FN2)
  -- Rearrange `p3` RHS: `(FN1 + FP2) + ss = FN1 + (FP2 + ss)`
  let p3' : CertRW [A, .eq (.add (.add FP1 FN2) ss) (.add FN1 (.add FP2 ss))] :=
    certEqStepPost rfl p3 (certAddAssocAt FN1 FP2 ss)
  -- Chain `p3'` and `q1` into `[A, B, (FP1 + FN2) + ss = FN1 + (U + FN2)]`
  let ch : CertRW [A, B, .eq (.add (.add FP1 FN2) ss) (.add FN1 (.add U FN2))] :=
    certEqTransImp2R rfl rfl p3' q1
  -- Rewrite LHS: `FN2 + (FP1 + ss) = (FP1 + ss) + FN2 = (FP1 + FN2) + ss`
  let lhsEq : CertRW [.eq (.add FN2 (.add FP1 ss)) (.add (.add FP1 FN2) ss)] :=
    certEqTransApply (certAddCommAt FN2 (.add FP1 ss)) (certAddRightCommAt FP1 ss FN2)
  -- Rewrite RHS: `FN1 + (U + FN2) = (FN1 + U) + FN2 = FN2 + (U + FN1)`
  let rhsEq : CertRW [.eq (.add FN1 (.add U FN2)) (.add FN2 (.add U FN1))] :=
    certEqTransApply (certEqSymmApply (certAddAssocAt FN1 U FN2))
      (certEqTransApply (certAddCommAt (.add FN1 U) FN2)
        (certAddCongRightApply FN2 (certAddCommAt FN1 U)))
  let aligned : CertRW [A, B, .eq (.add FN2 (.add FP1 ss)) (.add FN2 (.add U FN1))] :=
    certEqStepPost2R rfl rfl (certEqStepPre2R rfl rfl lhsEq ch) rhsEq
  -- Cancel `FN2` via `certAddCancelLeftAtR`
  let cancel : CertRW [.neq (.add FN2 (.add FP1 ss)) (.add FN2 (.add U FN1)),
                       .eq (.add FP1 ss) (.add U FN1)] :=
    certAddCancelLeftAtR (.add FP1 ss) (.add U FN1) FN2 (by decide) (by decide) (by decide)
  let pWit : CertRW [A, B, .eq (.add FP1 ss) (.add U FN1)] :=
    certImpCong2R rfl rfl aligned cancel
  let bodyEx : NNFForm := .eq (.add FP1 (.succ (.var 17))) (.add U FN1)
  let pCast : CertRW [A, B, substNNF 17 s bodyEx] :=
    certCast (by simp [bodyEx, F, P1, N1, U, s, ss, FP1, FN1, substNNF, substTerm]) pWit
  let pEx : CertRW [A, B, .ex 17 bodyEx] :=
    certExInThirdR s rfl rfl rfl (by simp [bodyEx, freeForTermNNF]) pCast
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certAllNumIntro 15 rfl
      (certAllNumIntro 16 rfl (certPackOr3R rfl rfl rfl pEx)))))))

/-- Law 6: Signed rounding-error transfer for `strict_sum` / `small`:
    `∀ F Pe Ne Pa Na U E s1 s2, (Pe + Na) + s1 = (Pa + Ne) + E → F * Pa + S(s2) = U + F * Na →`
    `∃ w, F * Pe + S(w) = (U + F * E) + F * Ne`. -/
def signedErrorTransferForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14 (.all 15 (.all 16 (.all 17 (.all 18
    (.or (.neq (.add (.add (.var 11) (.var 14)) (.var 17))
               (.add (.add (.var 13) (.var 12)) (.var 16)))
         (.or (.neq (.add (.mul (.var 10) (.var 13)) (.succ (.var 18)))
                    (.add (.var 15) (.mul (.var 10) (.var 14))))
              (.ex 19 (.eq (.add (.mul (.var 10) (.var 11)) (.succ (.var 19)))
                           (.add (.add (.var 15) (.mul (.var 10) (.var 16)))
                                 (.mul (.var 10) (.var 12)))))))))))))))

theorem signedErrorTransferForm_noShadowing :
    noShadowingNNF [] [] signedErrorTransferForm = true := rfl

/-- **Universal Literal `CertRW` Law 6 (`certSignedErrorTransferRW`):**
    Certifies signed rounding-error absorption `Pe + Na ≤ Pa + Ne + E ∧ F * Pa < U + F * Na →`
    `F * Pe < (U + F * E) + F * Ne` with witness `w := F * s1 + s2`! -/
def certSignedErrorTransferRW : CertRW [signedErrorTransferForm] :=
  let F : Term := .var 10
  let Pe : Term := .var 11
  let Ne : Term := .var 12
  let Pa : Term := .var 13
  let Na : Term := .var 14
  let U : Term := .var 15
  let E : Term := .var 16
  let s1 : Term := .var 17
  let s2 : Term := .var 18
  let ss2 : Term := .succ s2
  let FPe : Term := .mul F Pe
  let FNe : Term := .mul F Ne
  let FPa : Term := .mul F Pa
  let FNa : Term := .mul F Na
  let FE : Term := .mul F E
  let Fs1 : Term := .mul F s1
  let w : Term := .add Fs1 s2
  let A : NNFForm := .neq (.add (.add Pe Na) s1) (.add (.add Pa Ne) E)
  let B : NNFForm := .neq (.add FPa ss2) (.add U FNa)
  -- Step 1: Multiply `A` by `F` and distribute
  let p1 : CertRW [A, .eq (.mul F (.add (.add Pe Na) s1)) (.mul F (.add (.add Pa Ne) E))] :=
    certMulCongRight F (.add (.add Pe Na) s1) (.add (.add Pa Ne) E)
  let dL : CertRW [.eq (.add (.add FPe FNa) Fs1) (.mul F (.add (.add Pe Na) s1))] :=
    certEqTransApply
      (certAddCongLeftApply (certEqSymmApply (certMulLeftDistribAt F Pe Na)) Fs1)
      (certEqSymmApply (certMulLeftDistribAt F (.add Pe Na) s1))
  let dR : CertRW [.eq (.mul F (.add (.add Pa Ne) E)) (.add (.add FPa FNe) FE)] :=
    certEqTransApply
      (certMulLeftDistribAt F (.add Pa Ne) E)
      (certAddCongLeftApply (certMulLeftDistribAt F Pa Ne) FE)
  let p2 : CertRW [A, .eq (.add (.add FPe FNa) Fs1) (.add (.add FPa FNe) FE)] :=
    certEqStepPost rfl (certEqStepPre rfl dL p1) dR
  -- Step 2: Add `S(s2)` to both sides
  let p3 : CertRW [A, .eq (.add (.add (.add FPe FNa) Fs1) ss2)
                          (.add (.add (.add FPa FNe) FE) ss2)] :=
    certImpCongR rfl p2 (certAddCongLeft (.add (.add FPe FNa) Fs1) (.add (.add FPa FNe) FE) ss2)
  -- Step 3: Rewrite `p3` RHS to `(FPa + S(s2)) + (FE + FNe)`
  let rA1 := certAddRightCommAt (.add FPa FNe) FE ss2
  let rA2 := certAddCongLeftApply (certAddRightCommAt FPa FNe ss2) FE
  let rA3 := certAddAssocAt (.add FPa ss2) FNe FE
  let rA4 := certAddCongRightApply (.add FPa ss2) (certAddCommAt FNe FE)
  let p3' : CertRW [A, .eq (.add (.add (.add FPe FNa) Fs1) ss2)
                           (.add (.add FPa ss2) (.add FE FNe))] :=
    certEqStepPost rfl p3 (certEqTransApply rA1 (certEqTransApply rA2 (certEqTransApply rA3 rA4)))
  -- Step 4: From `B` (`FPa + S(s2) = U + FNa`), add `FE + FNe` on the right
  let q1 : CertRW [B, .eq (.add (.add FPa ss2) (.add FE FNe))
                          (.add (.add U FNa) (.add FE FNe))] :=
    certAddCongLeft (.add FPa ss2) (.add U FNa) (.add FE FNe)
  let ch : CertRW [A, B, .eq (.add (.add (.add FPe FNa) Fs1) ss2)
                             (.add (.add U FNa) (.add FE FNe))] :=
    certEqTransImp2R rfl rfl p3' q1
  -- Step 5: Align LHS to `FNa + (FPe + S(Fs1 + s2))`
  let l1 : CertRW [.eq (.add FNa (.add FPe (.succ w)))
                       (.add FNa (.add FPe (.add Fs1 ss2)))] :=
    certAddCongRightApply FNa (certAddCongRightApply FPe (certEqSymmApply (certAddSuccS Fs1 s2)))
  let l2 : CertRW [.eq (.add FNa (.add FPe (.add Fs1 ss2)))
                       (.add (.add FNa FPe) (.add Fs1 ss2))] :=
    certEqSymmApply (certAddAssocAt FNa FPe (.add Fs1 ss2))
  let l3 : CertRW [.eq (.add (.add FNa FPe) (.add Fs1 ss2))
                       (.add (.add FPe FNa) (.add Fs1 ss2))] :=
    certAddCongLeftApply (certAddCommAt FNa FPe) (.add Fs1 ss2)
  let l4 : CertRW [.eq (.add (.add FPe FNa) (.add Fs1 ss2))
                       (.add (.add (.add FPe FNa) Fs1) ss2)] :=
    certEqSymmApply (certAddAssocAt (.add FPe FNa) Fs1 ss2)
  let lhsEq := certEqTransApply l1 (certEqTransApply l2 (certEqTransApply l3 l4))
  -- Step 6: Align RHS `(U + FNa) + (FE + FNe) = FNa + ((U + FE) + FNe)`
  let r1 : CertRW [.eq (.add (.add U FNa) (.add FE FNe))
                       (.add (.add U FE) (.add FNa FNe))] :=
    certAddFourSwapAt U FNa FE FNe
  let r2 : CertRW [.eq (.add (.add U FE) (.add FNa FNe))
                       (.add (.add (.add U FE) FNa) FNe)] :=
    certEqSymmApply (certAddAssocAt (.add U FE) FNa FNe)
  let r3 : CertRW [.eq (.add (.add (.add U FE) FNa) FNe)
                       (.add (.add FNa (.add U FE)) FNe)] :=
    certAddCongLeftApply (certAddCommAt (.add U FE) FNa) FNe
  let r4 : CertRW [.eq (.add (.add FNa (.add U FE)) FNe)
                       (.add FNa (.add (.add U FE) FNe))] :=
    certAddAssocAt FNa (.add U FE) FNe
  let rhsEq := certEqTransApply r1 (certEqTransApply r2 (certEqTransApply r3 r4))
  let aligned : CertRW [A, B, .eq (.add FNa (.add FPe (.succ w)))
                                  (.add FNa (.add (.add U FE) FNe))] :=
    certEqStepPost2R rfl rfl (certEqStepPre2R rfl rfl lhsEq ch) rhsEq
  -- Step 7: Cancel `FNa`!
  let cancel : CertRW [.neq (.add FNa (.add FPe (.succ w))) (.add FNa (.add (.add U FE) FNe)),
                       .eq (.add FPe (.succ w)) (.add (.add U FE) FNe)] :=
    certAddCancelLeftAtR (.add FPe (.succ w)) (.add (.add U FE) FNe) FNa
      (by decide) (by decide) (by decide)
  let pWit : CertRW [A, B, .eq (.add FPe (.succ w)) (.add (.add U FE) FNe)] :=
    certImpCong2R rfl rfl aligned cancel
  let bodyEx : NNFForm := .eq (.add FPe (.succ (.var 19))) (.add (.add U FE) FNe)
  let pCast : CertRW [A, B, substNNF 19 w bodyEx] :=
    certCast (by simp [bodyEx, F, Pe, Ne, U, E, s1, s2, FPe, FNe, FE, Fs1, w, substNNF, substTerm]) pWit
  let pEx : CertRW [A, B, .ex 19 bodyEx] :=
    certExInThirdR w rfl rfl rfl (by simp [bodyEx, freeForTermNNF]) pCast
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certAllNumIntro 15 rfl
      (certAllNumIntro 16 rfl (certAllNumIntro 17 rfl (certAllNumIntro 18 rfl
        (certPackOr3R rfl rfl rfl pEx)))))))))

/-! ### 2D. Pillar C — Literal Finite-Word Read / Euclidean Base-Extraction Uniqueness in Literal `CertRW` -/

/-- Law 7: Euclidean quotient-gap contradiction (base-`B` digit & tape component soundness):
    `∀ B q1 q2 r1 r2 k d, q1 + S(k) ≠ q2 ∨ r1 + S(d) ≠ B ∨ B * q1 + r1 ≠ B * q2 + r2`. -/
def divModStepContraForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14 (.all 15 (.all 16
    (.or (.neq (.add (.var 11) (.succ (.var 15))) (.var 12))
         (.or (.neq (.add (.var 13) (.succ (.var 16))) (.var 10))
              (.neq (.add (.mul (.var 10) (.var 11)) (.var 13))
                    (.add (.mul (.var 10) (.var 12)) (.var 14)))))))))))

theorem divModStepContraForm_noShadowing :
    noShadowingNNF [] [] divModStepContraForm = true := rfl

/-- **Universal Literal `CertRW` Law 7 (`certDivModStepContraRW`):**
    Certifies that two Euclidean base-`B` decompositions `B * q1 + r1 = B * q2 + r2` with
    `r1 < B` cannot have `q1 < q2` (and by symmetry cannot have `q2 < q1`), universally
    proving quotient uniqueness of `digit(w, 2*n+1, j)` and `component(tape, w)`! -/
def certDivModStepContraRW : CertRW [divModStepContraForm] :=
  let B : Term := .var 10
  let q1 : Term := .var 11
  let q2 : Term := .var 12
  let r1 : Term := .var 13
  let r2 : Term := .var 14
  let k : Term := .var 15
  let d : Term := .var 16
  let sk : Term := .succ k
  let sd : Term := .succ d
  let Bq1 : Term := .mul B q1
  let Bq2 : Term := .mul B q2
  let Bk : Term := .mul B k
  let A : NNFForm := .neq (.add q1 sk) q2
  let H : NNFForm := .neq (.add r1 sd) B
  let C : NNFForm := .neq (.add Bq1 r1) (.add Bq2 r2)
  -- Step 1: From `A` (`q1 + S(k) = q2`), derive `Bq2 + r2 = Bq1 + ((Bk + B) + r2)`
  let p1 : CertRW [A, .eq (.mul B (.add q1 sk)) Bq2] :=
    certMulCongRight B (.add q1 sk) q2
  let p2 : CertRW [A, .eq (.add (.mul B (.add q1 sk)) r2) (.add Bq2 r2)] :=
    certImpCongR rfl p1 (certAddCongLeft (.mul B (.add q1 sk)) Bq2 r2)
  let p2Sym : CertRW [A, .eq (.add Bq2 r2) (.add (.mul B (.add q1 sk)) r2)] :=
    certImpCongR rfl p2 (certEqSymm (.add (.mul B (.add q1 sk)) r2) (.add Bq2 r2))
  let eDist : CertRW [.eq (.add (.mul B (.add q1 sk)) r2)
                          (.add Bq1 (.add (.add Bk B) r2))] :=
    certEqTransApply
      (certAddCongLeftApply (certMulLeftDistribAt B q1 sk) r2)
      (certEqTransApply
        (certAddCongLeftApply (certAddCongRightApply Bq1 (certMulSuccS B k)) r2)
        (certAddAssocAt Bq1 (.add Bk B) r2))
  let p3 : CertRW [A, .eq (.add Bq2 r2) (.add Bq1 (.add (.add Bk B) r2))] :=
    certEqStepPost rfl p2Sym eDist
  -- Step 2: Chain `C` (`Bq1 + r1 = Bq2 + r2`) with `p3` -> `[C, A, Bq1 + r1 = Bq1 + ((Bk + B) + r2)]`
  let cTaut : CertRW [C, .eq (.add Bq1 r1) (.add Bq2 r2)] :=
    certLitTaut (.eq (.add Bq1 r1) (.add Bq2 r2)) rfl
  let p4 : CertRW [C, A, .eq (.add Bq1 r1) (.add Bq1 (.add (.add Bk B) r2))] :=
    certEqTransImp2R rfl rfl cTaut p3
  -- Step 3: Cancel `Bq1` -> `[C, A, r1 = (Bk + B) + r2]`
  let can1 : CertRW [.neq (.add Bq1 r1) (.add Bq1 (.add (.add Bk B) r2)),
                     .eq r1 (.add (.add Bk B) r2)] :=
    certAddCancelLeftAtR r1 (.add (.add Bk B) r2) Bq1 (by decide) (by decide) (by decide)
  let p5 : CertRW [C, A, .eq r1 (.add (.add Bk B) r2)] :=
    certImpCong2R rfl rfl p4 can1
  -- Step 4: From `H` (`r1 + S(d) = B`), derive `(Bk + B) + r2 = (Bk + (r1 + S(d))) + r2`
  let h1 : CertRW [H, .eq (.add Bk (.add r1 sd)) (.add Bk B)] :=
    certAddCongRight Bk (.add r1 sd) B
  let h2 : CertRW [H, .eq (.add (.add Bk (.add r1 sd)) r2) (.add (.add Bk B) r2)] :=
    certImpCongR rfl h1 (certAddCongLeft (.add Bk (.add r1 sd)) (.add Bk B) r2)
  let h2Sym : CertRW [H, .eq (.add (.add Bk B) r2) (.add (.add Bk (.add r1 sd)) r2)] :=
    certImpCongR rfl h2 (certEqSymm (.add (.add Bk (.add r1 sd)) r2) (.add (.add Bk B) r2))
  -- Step 5: Chain `p5` with `h2Sym` -> `[C, A, H, r1 = (Bk + (r1 + S(d))) + r2]`
  let p6 : CertRW [C, A, H, .eq r1 (.add (.add Bk (.add r1 sd)) r2)] :=
    certEqTransImp21R rfl rfl rfl p5 h2Sym
  -- Step 6: Rewrite LHS `r1 + 0 = r1` and RHS `(Bk + (r1 + S(d))) + r2 = r1 + S((Bk + d) + r2)`
  let zL : CertRW [.eq (.add r1 .zero) r1] := certAddZero r1
  let rhs1 : CertRW [.eq (.add (.add Bk (.add r1 sd)) r2)
                         (.add (.add (.add r1 sd) Bk) r2)] :=
    certAddCongLeftApply (certAddCommAt Bk (.add r1 sd)) r2
  let rhs2 : CertRW [.eq (.add (.add (.add r1 sd) Bk) r2)
                         (.add (.add r1 (.add sd Bk)) r2)] :=
    certAddCongLeftApply (certAddAssocAt r1 sd Bk) r2
  let rhs3 : CertRW [.eq (.add (.add r1 (.add sd Bk)) r2)
                         (.add r1 (.add (.add sd Bk) r2))] :=
    certAddAssocAt r1 (.add sd Bk) r2
  let rhs4 : CertRW [.eq (.add r1 (.add (.add sd Bk) r2))
                         (.add r1 (.add (.add Bk sd) r2))] :=
    certAddCongRightApply r1 (certAddCongLeftApply (certAddCommAt sd Bk) r2)
  let rhs5 : CertRW [.eq (.add r1 (.add (.add Bk sd) r2))
                         (.add r1 (.add (.succ (.add Bk d)) r2))] :=
    certAddCongRightApply r1 (certAddCongLeftApply (certAddSuccS Bk d) r2)
  let rhs6 : CertRW [.eq (.add r1 (.add (.succ (.add Bk d)) r2))
                         (.add r1 (.add r2 (.succ (.add Bk d))))] :=
    certAddCongRightApply r1 (certAddCommAt (.succ (.add Bk d)) r2)
  let rhs7 : CertRW [.eq (.add r1 (.add r2 (.succ (.add Bk d))))
                         (.add r1 (.succ (.add r2 (.add Bk d))))] :=
    certAddCongRightApply r1 (certAddSuccS r2 (.add Bk d))
  let rhsEq := certEqTransApply rhs1 (certEqTransApply rhs2 (certEqTransApply rhs3
    (certEqTransApply rhs4 (certEqTransApply rhs5 (certEqTransApply rhs6 rhs7)))))
  let bigT : Term := .add r2 (.add Bk d)
  let p7 : CertRW [C, A, H, .eq (.add r1 .zero) (.add r1 (.succ bigT))] :=
    certEqStepPost3R rfl rfl rfl (certEqStepPre3R rfl rfl rfl zL p6) rhsEq
  -- Step 7: Cancel `r1` -> `[C, A, H, 0 = S(bigT)]`
  let can2 : CertRW [.neq (.add r1 .zero) (.add r1 (.succ bigT)), .eq .zero (.succ bigT)] :=
    certAddCancelLeftAtR .zero (.succ bigT) r1 (by decide) (by decide) (by decide)
  let p8 : CertRW [C, A, H, .eq .zero (.succ bigT)] :=
    certImpCong3R rfl rfl rfl p7 can2
  let p9 : CertRW [C, A, H, .eq (.succ bigT) .zero] :=
    certImpCong3R rfl rfl rfl p8 (certEqSymm .zero (.succ bigT))
  -- Step 8: Cut against `S(bigT) ≠ 0` (`certSuccNonZero`) -> `[A, H, C]`!
  let p9W : CertRW [.eq (.succ bigT) .zero, A, H, C] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p9
  let snzW : CertRW [.neq (.succ bigT) .zero, A, H, C] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) (certSuccNonZero bigT)
  let pContra : CertRW [A, H, C] :=
    certCut (.eq (.succ bigT) .zero) (noShadowSeq_triple rfl rfl rfl) p9W snzW
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certAllNumIntro 15 rfl
      (certAllNumIntro 16 rfl (certPackOr3R rfl rfl rfl pContra)))))))

/-- Law 8: Euclidean remainder / base-`B` digit uniqueness at equal quotients:
    `∀ B q1 q2 r1 r2, q1 ≠ q2 ∨ B * q1 + r1 ≠ B * q2 + r2 ∨ r1 = r2`. -/
def divModSameQuotUniqueForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14
    (.or (.neq (.var 11) (.var 12))
         (.or (.neq (.add (.mul (.var 10) (.var 11)) (.var 13))
                    (.add (.mul (.var 10) (.var 12)) (.var 14)))
              (.eq (.var 13) (.var 14))))))))

theorem divModSameQuotUniqueForm_noShadowing :
    noShadowingNNF [] [] divModSameQuotUniqueForm = true := rfl

/-- **Universal Literal `CertRW` Law 8 (`certDivModSameQuotUniqueRW`):**
    Certifies `q1 = q2 → B * q1 + r1 = B * q2 + r2 → r1 = r2` (remainder / digit uniqueness!). -/
def certDivModSameQuotUniqueRW : CertRW [divModSameQuotUniqueForm] :=
  let B : Term := .var 10
  let q1 : Term := .var 11
  let q2 : Term := .var 12
  let r1 : Term := .var 13
  let r2 : Term := .var 14
  let Bq1 : Term := .mul B q1
  let Bq2 : Term := .mul B q2
  let A : NNFForm := .neq q1 q2
  let C : NNFForm := .neq (.add Bq1 r1) (.add Bq2 r2)
  let p1 : CertRW [A, .eq Bq1 Bq2] := certMulCongRight B q1 q2
  let p2 : CertRW [A, .eq (.add Bq1 r2) (.add Bq2 r2)] :=
    certImpCongR rfl p1 (certAddCongLeft Bq1 Bq2 r2)
  let p2Sym : CertRW [A, .eq (.add Bq2 r2) (.add Bq1 r2)] :=
    certImpCongR rfl p2 (certEqSymm (.add Bq1 r2) (.add Bq2 r2))
  let cTaut : CertRW [C, .eq (.add Bq1 r1) (.add Bq2 r2)] :=
    certLitTaut (.eq (.add Bq1 r1) (.add Bq2 r2)) rfl
  let p3 : CertRW [C, A, .eq (.add Bq1 r1) (.add Bq1 r2)] :=
    certEqTransImp2R rfl rfl cTaut p2Sym
  let can : CertRW [.neq (.add Bq1 r1) (.add Bq1 r2), .eq r1 r2] :=
    certAddCancelLeftAtR r1 r2 Bq1 (by decide) (by decide) (by decide)
  let p4 : CertRW [C, A, .eq r1 r2] := certImpCong2R rfl rfl p3 can
  let p4Ord : CertRW [A, C, .eq r1 r2] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) p4
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certPackOr3R rfl rfl rfl p4Ord)))))

/-! ### 2E. Master Conjoined 8-Law R2 C6 Spectral Wild Reader Certificate (`certR2C6SpectralWildReaderFull`) -/

/-- Master conjunction of all 8 universally quantified R2 C6 spectral wild reader PA laws. -/
def r2C6SpectralWildReaderFullForm : NNFForm :=
  .and precisionMonoKForm
    (.and precisionMonoMForm
      (.and precisionMonoDForm
        (.and strictCmpScaleTwoForm
          (.and signedEquivStrictCmpForm
            (.and signedErrorTransferForm
              (.and divModStepContraForm divModSameQuotUniqueForm))))))

theorem r2C6SpectralWildReaderFullForm_noShadowing :
    noShadowingNNF [] [] r2C6SpectralWildReaderFullForm = true := rfl

/-- **Master Conjoined Literal `CertRW` Certificate (`certR2C6SpectralWildReaderFull`):**
    Packs all 8 universally quantified PA laws for `spectral_wild_test.py` into a single
    `checkDomain`-certified, zero-shadowing `TargetCalculus.RWProof`! -/
def certR2C6SpectralWildReaderFull : CertRW [r2C6SpectralWildReaderFullForm] :=
  certAndIntro rfl rfl noShadowSeq_nil certPrecisionMonoKRW
    (certAndIntro rfl rfl noShadowSeq_nil certPrecisionMonoMRW
      (certAndIntro rfl rfl noShadowSeq_nil certPrecisionMonoDRW
        (certAndIntro rfl rfl noShadowSeq_nil certStrictCmpScaleTwoRW
          (certAndIntro rfl rfl noShadowSeq_nil certSignedEquivStrictCmpRW
            (certAndIntro rfl rfl noShadowSeq_nil certSignedErrorTransferRW
              (certAndIntro rfl rfl noShadowSeq_nil certDivModStepContraRW
                certDivModSameQuotUniqueRW))))))

theorem certR2C6SpectralWildReaderFull_checkDomain :
    checkDomain certR2C6SpectralWildReaderFull.1 :=
  certR2C6SpectralWildReaderFull.2

/-- Standard-model soundness of `certR2C6SpectralWildReaderFull` in `(ℕ, 𝒫(ℕ))`
    directly via `TargetCalculus.rwProof_sound_sequent`! -/
theorem certR2C6SpectralWildReaderFull_sound (env : Env) :
    holdsNNF env r2C6SpectralWildReaderFullForm := by
  have h := rwProof_sound_sequent certR2C6SpectralWildReaderFull.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-- Direct extraction of all 8 standard `Nat` R2 C6 spectral-wild reader arithmetic laws
    from the kernel-checked `TargetCalculus.RWProof` term `certR2C6SpectralWildReaderFull`! -/
theorem certR2C6SpectralWildReaderFull_extract_laws (env : Env) :
    (∀ k1 k2 m d s : Nat, k1 + s = k2 → ∃ w : Nat, ((k1 + 3) + m * d) + w = (k2 + 3) + m * d) ∧
    (∀ k m1 m2 d s : Nat, m1 + s = m2 → ∃ w : Nat, ((k + 3) + m1 * d) + w = (k + 3) + m2 * d) ∧
    (∀ k m d1 d2 s : Nat, d1 + s = d2 → ∃ w : Nat, ((k + 3) + m * d1) + w = (k + 3) + m * d2) ∧
    (∀ F P N U s : Nat, F * P + (s + 1) = U + F * N →
      ∃ w : Nat, F * 2 * P + (w + 1) = U * 2 + F * 2 * N) ∧
    (∀ F P1 N1 P2 N2 U s : Nat, P1 + N2 = N1 + P2 → F * P2 + (s + 1) = U + F * N2 →
      ∃ w : Nat, F * P1 + (w + 1) = U + F * N1) ∧
    (∀ F Pe Ne Pa Na U E s1 s2 : Nat, Pe + Na + s1 = Pa + Ne + E → F * Pa + (s2 + 1) = U + F * Na →
      ∃ w : Nat, F * Pe + (w + 1) = U + F * E + F * Ne) ∧
    (∀ B q1 q2 r1 r2 k d : Nat, q1 + (k + 1) = q2 → r1 + (d + 1) = B → B * q1 + r1 ≠ B * q2 + r2) ∧
    (∀ B q1 q2 r1 r2 : Nat, q1 = q2 → B * q1 + r1 = B * q2 + r2 → r1 = r2) := by
  have h := certR2C6SpectralWildReaderFull_sound env
  simp only [r2C6SpectralWildReaderFullForm, precisionMonoKForm, precisionMonoMForm,
    precisionMonoDForm, strictCmpScaleTwoForm, signedEquivStrictCmpForm,
    signedErrorTransferForm, divModStepContraForm, divModSameQuotUniqueForm,
    precTerm, numTerm, numeral, holdsNNF, evalTerm, envUpdateNum, updateNum, ↓reduceIte,
    show (10 : Nat) ≠ 11 by decide, show (10 : Nat) ≠ 12 by decide, show (10 : Nat) ≠ 13 by decide,
    show (10 : Nat) ≠ 14 by decide, show (10 : Nat) ≠ 15 by decide, show (10 : Nat) ≠ 16 by decide,
    show (10 : Nat) ≠ 17 by decide, show (10 : Nat) ≠ 18 by decide, show (10 : Nat) ≠ 19 by decide,
    show (11 : Nat) ≠ 12 by decide, show (11 : Nat) ≠ 13 by decide, show (11 : Nat) ≠ 14 by decide,
    show (11 : Nat) ≠ 15 by decide, show (11 : Nat) ≠ 16 by decide, show (11 : Nat) ≠ 17 by decide,
    show (11 : Nat) ≠ 18 by decide, show (11 : Nat) ≠ 19 by decide,
    show (12 : Nat) ≠ 13 by decide, show (12 : Nat) ≠ 14 by decide, show (12 : Nat) ≠ 15 by decide,
    show (12 : Nat) ≠ 16 by decide, show (12 : Nat) ≠ 17 by decide, show (12 : Nat) ≠ 18 by decide,
    show (12 : Nat) ≠ 19 by decide,
    show (13 : Nat) ≠ 14 by decide, show (13 : Nat) ≠ 15 by decide, show (13 : Nat) ≠ 16 by decide,
    show (13 : Nat) ≠ 17 by decide, show (13 : Nat) ≠ 18 by decide,
    show (14 : Nat) ≠ 15 by decide, show (14 : Nat) ≠ 16 by decide, show (14 : Nat) ≠ 17 by decide,
    show (14 : Nat) ≠ 18 by decide,
    show (15 : Nat) ≠ 16 by decide, show (15 : Nat) ≠ 17 by decide, show (15 : Nat) ≠ 18 by decide,
    show (15 : Nat) ≠ 19 by decide,
    show (16 : Nat) ≠ 17 by decide, show (16 : Nat) ≠ 18 by decide, show (16 : Nat) ≠ 19 by decide,
    show (17 : Nat) ≠ 18 by decide] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k1 k2 m d s heq
    rcases h1 k1 k2 m d s with hne | hex
    · exact False.elim (hne heq)
    · exact hex
  · intro k m1 m2 d s heq
    rcases h2 k m1 m2 d s with hne | hex
    · exact False.elim (hne heq)
    · exact hex
  · intro k m d1 d2 s heq
    rcases h3 k m d1 d2 s with hne | hex
    · exact False.elim (hne heq)
    · exact hex
  · intro F P N U s heq
    rcases h4 F P N U s with hne | hex
    · exact False.elim (hne heq)
    · exact hex
  · intro F P1 N1 P2 N2 U s heq1 heq2
    rcases h5 F P1 N1 P2 N2 U s with hne1 | hrest
    · exact False.elim (hne1 heq1)
    · rcases hrest with hne2 | hex
      · exact False.elim (hne2 heq2)
      · exact hex
  · intro F Pe Ne Pa Na U E s1 s2 heq1 heq2
    rcases h6 F Pe Ne Pa Na U E s1 s2 with hne1 | hrest
    · exact False.elim (hne1 heq1)
    · rcases hrest with hne2 | hex
      · exact False.elim (hne2 heq2)
      · exact hex
  · intro B q1 q2 r1 r2 k d heq1 heq2
    rcases h7 B q1 q2 r1 r2 k d with hne1 | hrest
    · exact False.elim (hne1 heq1)
    · rcases hrest with hne2 | hne3
      · exact False.elim (hne2 heq2)
      · exact hne3
  · intro B q1 q2 r1 r2 heq1 heq2
    rcases h8 B q1 q2 r1 r2 with hne1 | hrest
    · exact False.elim (hne1 heq1)
    · rcases hrest with hne2 | heq3
      · exact False.elim (hne2 heq2)
      · exact heq3

/-! ### 2F. Constructive Algebraic `rwLen` Upper Bounds (`< 2^26 < tower 5 < tower 1000`) -/

private theorem max_le_k {x y k : Nat} (hx : x ≤ k) (hy : y ≤ k) : max x y ≤ k := by omega
private theorem le_max_r_of {x y k : Nat} (hy : k ≤ y) : k ≤ max x y := by omega
private theorem le_max_l_of {x y k : Nat} (hx : k ≤ x) : k ≤ max x y := by omega

private theorem certCast_lt {Γ Δ : List NNFForm} (h : Γ = Δ) {p : CertRW Γ} {B : Nat}
    (hp : rwLen p.1 < B) : rwLen (certCast h p).1 < B := by
  rw [certCast_rwLen]; exact hp

private theorem certWk_lt {Γ Δ : List NNFForm} (hsub : ∀ f, f ∈ Γ → f ∈ Δ)
    (hns : noShadowSeq Δ) {p : CertRW Γ} {Bp C : Nat}
    (hp : rwLen p.1 < Bp) (hC : 2 + seqWidth Δ + Bp ≤ C) :
    rwLen (certWk hsub hns p).1 < C := by
  rw [certWk_rwLen]; omega

private theorem certCut_lt {Γ : List NNFForm} (A : NNFForm) (hns : noShadowSeq Γ)
    {p1 : CertRW (A :: Γ)} {p2 : CertRW (dualNNF A :: Γ)} {B1 B2 C : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2)
    (hC : 8 + 2 * seqWidth Γ + nnfLen A + B1 + B2 ≤ C) :
    rwLen (certCut A hns p1 p2).1 < C := by
  rw [certCut_rwLen]; omega

private theorem certAllNumIntro_lt (x : Nat) {φ : NNFForm}
    (hns : noShadowingNNF [] [] (.all x φ) = true) {p : CertRW [φ]} {B C : Nat}
    (hp : rwLen p.1 < B) (hC : 20 + 3 * x + 2 * nnfLen φ + B ≤ C) :
    rwLen (certAllNumIntro x hns p).1 < C := by
  rw [certAllNumIntro_rwLen]; simp only [nnfLen]; omega

private theorem certPackOr_lt {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    {p : CertRW [a, b]} {Bp C : Nat}
    (hp : rwLen p.1 < Bp) (hC : 34 + 6 * nnfLen a + 8 * nnfLen b + Bp ≤ C) :
    rwLen (certPackOr ha hb p).1 < C := by
  rw [certPackOr_rwLen]; simp only [nnfLen]; omega

private theorem certPackOr3R_rwLen_le {A B C : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    (p : CertRW [A, B, C]) :
    rwLen (certPackOr3R hA hB hC p).1 ≤
      80 + 16 * nnfLen A + 20 * nnfLen B + 20 * nnfLen C + rwLen p.1 := by
  unfold certPackOr3R; dsimp only
  simp only [certPackOr_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen, certWk_rwLen,
    seqWidth_two, seqWidth_three, nnfLen]
  omega

private theorem certPackOr3R_lt {A B C : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    {p : CertRW [A, B, C]} {Bp D : Nat}
    (hp : rwLen p.1 < Bp)
    (hD : 80 + 16 * nnfLen A + 20 * nnfLen B + 20 * nnfLen C + Bp ≤ D) :
    rwLen (certPackOr3R hA hB hC p).1 < D := by
  have h := certPackOr3R_rwLen_le hA hB hC p; omega

private theorem certExInSecondR_rwLen_le {A φ : NNFForm} {x : Nat} (w : Term)
    (hA : noShadowingNNF [] [] A = true)
    (hEx : noShadowingNNF [] [] (.ex x φ) = true)
    (hfree : freeForTermNNF x w φ = true)
    (p : CertRW [A, substNNF x w φ]) :
    rwLen (certExInSecondR w hA hEx hfree p).1 ≤
      30 + 2 * x + 2 * nnfLen A + 2 * nnfLen φ + 2 * termLen w + rwLen p.1 := by
  unfold certExInSecondR; dsimp only
  simp only [rwLen, strLen_Exists, certWk_rwLen, seqWidth_one, seqWidth_two, groupWidth_two, nnfLen]
  omega

private theorem certExInSecondR_lt {A φ : NNFForm} {x : Nat} (w : Term)
    (hA : noShadowingNNF [] [] A = true)
    (hEx : noShadowingNNF [] [] (.ex x φ) = true)
    (hfree : freeForTermNNF x w φ = true) {p : CertRW [A, substNNF x w φ]} {Bp C : Nat}
    (hp : rwLen p.1 < Bp)
    (hC : 30 + 2 * x + 2 * nnfLen A + 2 * nnfLen φ + 2 * termLen w + Bp ≤ C) :
    rwLen (certExInSecondR w hA hEx hfree p).1 < C := by
  have h := certExInSecondR_rwLen_le w hA hEx hfree p; omega

private theorem certExInThirdR_rwLen_le {A B φ : NNFForm} {x : Nat} (w : Term)
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hEx : noShadowingNNF [] [] (.ex x φ) = true)
    (hfree : freeForTermNNF x w φ = true)
    (p : CertRW [A, B, substNNF x w φ]) :
    rwLen (certExInThirdR w hA hB hEx hfree p).1 ≤
      35 + 2 * x + 2 * nnfLen A + 2 * nnfLen B + 2 * nnfLen φ + 2 * termLen w + rwLen p.1 := by
  unfold certExInThirdR; dsimp only
  simp only [rwLen, strLen_Exists, certWk_rwLen, seqWidth_two, seqWidth_three, groupWidth_two, nnfLen]
  omega

private theorem certExInThirdR_lt {A B φ : NNFForm} {x : Nat} (w : Term)
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hEx : noShadowingNNF [] [] (.ex x φ) = true)
    (hfree : freeForTermNNF x w φ = true) {p : CertRW [A, B, substNNF x w φ]} {Bp C : Nat}
    (hp : rwLen p.1 < Bp)
    (hC : 35 + 2 * x + 2 * nnfLen A + 2 * nnfLen B + 2 * nnfLen φ + 2 * termLen w + Bp ≤ C) :
    rwLen (certExInThirdR w hA hB hEx hfree p).1 < C := by
  have h := certExInThirdR_rwLen_le w hA hB hEx hfree p; omega

private theorem certEqTransApply_lt {r s t : Term}
    {p1 : CertRW [.eq r s]} {p2 : CertRW [.eq s t]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) :
    rwLen (certEqTransApply p1 p2).1 <
      80 + 10 * termLen r + 10 * termLen s + 10 * termLen t + B1 + B2 := by
  have h := certEqTransApply_rwLen_le p1 p2; omega

private theorem certEqSymmApply_lt {s t : Term} {p : CertRW [.eq s t]} {B : Nat}
    (h : rwLen p.1 < B) :
    rwLen (certEqSymmApply p).1 < 110 + 20 * termLen s + 12 * termLen t + B := by
  have hle := certEqSymmApply_rwLen_le_s p; omega

private theorem certAddCongRightApply_lt (u : Term) {s t : Term} {p : CertRW [.eq s t]} {B : Nat}
    (h : rwLen p.1 < B) :
    rwLen (certAddCongRightApply u p).1 < 150 + 26 * termLen s + 16 * termLen t + 26 * termLen u + B := by
  have hle := certAddCongRightApply_rwLen_le u p; omega

private theorem certAddCongLeftApply_lt {s t : Term} {p : CertRW [.eq s t]} {B : Nat}
    (h : rwLen p.1 < B) (u : Term) :
    rwLen (certAddCongLeftApply p u).1 < 150 + 26 * termLen s + 16 * termLen t + 26 * termLen u + B := by
  have hle := certAddCongLeftApply_rwLen_le p u; omega

private theorem certMulCongRightApply_lt (u : Term) {s t : Term} {p : CertRW [.eq s t]} {B : Nat}
    (h : rwLen p.1 < B) :
    rwLen (certMulCongRightApply u p).1 < 150 + 26 * termLen s + 16 * termLen t + 26 * termLen u + B := by
  have hle := certMulCongRightApply_rwLen_le u p; omega

private theorem certEqStepPre_lt {r s t : Term} {A : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    {pEq : CertRW [.eq r s]} {pImp : CertRW [A, .eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pEq.1 < B1) (h2 : rwLen pImp.1 < B2) :
    rwLen (certEqStepPre hA pEq pImp).1 <
      75 + 2 * nnfLen A + 10 * termLen r + 10 * termLen s + 10 * termLen t + B1 + B2 := by
  have hle := certEqStepPre_rwLen_le_s hA pEq pImp; omega

private theorem certEqStepPost_lt {r s t : Term} {A : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    {pImp : CertRW [A, .eq r s]} {pEq : CertRW [.eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pImp.1 < B1) (h2 : rwLen pEq.1 < B2) :
    rwLen (certEqStepPost hA pImp pEq).1 <
      85 + 2 * nnfLen A + 12 * termLen r + 12 * termLen s + 12 * termLen t + B1 + B2 := by
  have hle := certEqStepPost_rwLen_le_s hA pImp pEq; omega

private theorem certImpCongR_lt {A : NNFForm} {s t u v : Term}
    (hA : noShadowingNNF [] [] A = true)
    {p1 : CertRW [A, .eq s t]} {p2 : CertRW [.neq s t, .eq u v]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) :
    rwLen (certImpCongR hA p1 p2).1 <
      50 + 6 * nnfLen A + 6 * termLen s + 6 * termLen t + 6 * termLen u + 6 * termLen v + B1 + B2 := by
  unfold certImpCongR; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_two, nnfLen]
  omega

private theorem certImpCong2R_lt {A B : NNFForm} {s t u v : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    {p1 : CertRW [A, B, .eq s t]} {p2 : CertRW [.neq s t, .eq u v]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) :
    rwLen (certImpCong2R hA hB p1 p2).1 <
      80 + 8 * nnfLen A + 8 * nnfLen B + 8 * termLen s + 8 * termLen t + 8 * termLen u + 8 * termLen v + B1 + B2 := by
  unfold certImpCong2R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length, nnfLen]
  omega

private theorem certImpCong3R_lt {A B C : NNFForm} {s t u v : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    {p1 : CertRW [A, B, C, .eq s t]} {p2 : CertRW [.neq s t, .eq u v]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) :
    rwLen (certImpCong3R hA hB hC p1 p2).1 <
      100 + 8 * nnfLen A + 8 * nnfLen B + 8 * nnfLen C +
        8 * termLen s + 8 * termLen t + 8 * termLen u + 8 * termLen v + B1 + B2 := by
  unfold certImpCong3R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length, nnfLen]
  omega

private theorem certEqTransImp2R_lt {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    {p1 : CertRW [A, .eq r s]} {p2 : CertRW [B, .eq s t]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) :
    rwLen (certEqTransImp2R hA hB p1 p2).1 <
      200 + 8 * nnfLen A + 8 * nnfLen B + 20 * termLen r + 20 * termLen s + 20 * termLen t + B1 + B2 := by
  unfold certEqTransImp2R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at htr ⊢
  omega

private theorem certEqTransImp21R_lt {A B C : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    {p1 : CertRW [A, B, .eq r s]} {p2 : CertRW [C, .eq s t]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) :
    rwLen (certEqTransImp21R hA hB hC p1 p2).1 <
      250 + 10 * nnfLen A + 10 * nnfLen B + 10 * nnfLen C +
        24 * termLen r + 24 * termLen s + 24 * termLen t + B1 + B2 := by
  unfold certEqTransImp21R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at htr ⊢
  omega

private theorem certEqStepPre2R_lt {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    {pEq : CertRW [.eq r s]} {pImp : CertRW [A, B, .eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pEq.1 < B1) (h2 : rwLen pImp.1 < B2) :
    rwLen (certEqStepPre2R hA hB pEq pImp).1 <
      140 + 6 * nnfLen A + 6 * nnfLen B + 18 * termLen r + 18 * termLen s + 18 * termLen t + B1 + B2 := by
  unfold certEqStepPre2R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at htr ⊢
  omega

private theorem certEqStepPost2R_lt {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    {pImp : CertRW [A, B, .eq r s]} {pEq : CertRW [.eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pImp.1 < B1) (h2 : rwLen pEq.1 < B2) :
    rwLen (certEqStepPost2R hA hB pImp pEq).1 <
      140 + 6 * nnfLen A + 6 * nnfLen B + 18 * termLen r + 18 * termLen s + 18 * termLen t + B1 + B2 := by
  unfold certEqStepPost2R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at htr ⊢
  omega

private theorem certEqStepPre3R_lt {A B C : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    {pEq : CertRW [.eq r s]} {pImp : CertRW [A, B, C, .eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pEq.1 < B1) (h2 : rwLen pImp.1 < B2) :
    rwLen (certEqStepPre3R hA hB hC pEq pImp).1 <
      250 + 8 * nnfLen A + 8 * nnfLen B + 8 * nnfLen C +
        30 * termLen r + 30 * termLen s + 30 * termLen t + B1 + B2 := by
  unfold certEqStepPre3R; dsimp only
  have hMid : rwLen (certCut (.eq r s) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pEq)
      (certEqTrans r s t)).1 < 80 + 12 * termLen r + 12 * termLen s + 12 * termLen t + B1 := by
    simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_two]
    have htr := certEqTrans_rwLen_le r s t
    simp only [nnfLen] at htr ⊢
    omega
  have hMain := certImpCong3R_lt hA hB hC h2 hMid
  omega

private theorem certEqStepPost3R_lt {A B C : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    {pImp : CertRW [A, B, C, .eq r s]} {pEq : CertRW [.eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pImp.1 < B1) (h2 : rwLen pEq.1 < B2) :
    rwLen (certEqStepPost3R hA hB hC pImp pEq).1 <
      260 + 8 * nnfLen A + 8 * nnfLen B + 8 * nnfLen C +
        32 * termLen r + 32 * termLen s + 32 * termLen t + B1 + B2 := by
  unfold certEqStepPost3R; dsimp only
  let tr : CertRW [.neq r s, .neq s t, .eq r t] := certEqTrans r s t
  let trW : CertRW [.neq s t, .neq r s, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) tr
  let pEqW : CertRW [.eq s t, .neq r s, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pEq
  have hMid : rwLen (certCut (.eq s t) (noShadowSeq_pair rfl rfl) pEqW trW).1 <
      100 + 16 * termLen r + 16 * termLen s + 16 * termLen t + B2 := by
    simp only [trW, pEqW, tr, certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_two]
    have htr := certEqTrans_rwLen_le r s t
    simp only [nnfLen] at htr ⊢
    omega
  have hMain := certImpCong3R_lt hA hB hC h1 hMid
  change rwLen (certImpCong3R hA hB hC pImp (certCut (.eq s t) (noShadowSeq_pair rfl rfl) pEqW trW)).1 < _
  omega

private theorem certAddCommAt_lt (s t : Term) :
    rwLen (certAddCommAt s t).1 < 2 ^ 18 + 2000 + 300 * termLen s + 300 * termLen t := by
  have h1 := certAddCommAt_rwLen_le s t
  have h2 := certAddComm_rwLen_lt; omega

private theorem certAddAssocAt_lt (a b c : Term) :
    rwLen (certAddAssocAt a b c).1 < 2 ^ 16 + 6000 + 900 * termLen a + 900 * termLen b + 900 * termLen c := by
  have h1 := certAddAssocAt_rwLen_le a b c
  have h2 := certAddAssoc_rwLen_lt; omega

private theorem certMulCommAt_lt (s t : Term) :
    rwLen (certMulCommAt s t).1 < 2 ^ 20 + 2000 + 300 * termLen s + 300 * termLen t := by
  have h1 := certMulCommAt_rwLen_le s t
  have h2 := certMulComm_rwLen_lt; omega

private theorem certMulLeftDistribAt_lt (a b c : Term) :
    rwLen (certMulLeftDistribAt a b c).1 <
      2 ^ 18 + 6000 + 900 * termLen a + 900 * termLen b + 900 * termLen c := by
  have h1 := certMulLeftDistribAt_rwLen_le a b c
  have h2 := certMulLeftDistrib_rwLen_lt; omega

private theorem certMulSuccLeftAt_lt (s t : Term) :
    rwLen (certMulSuccLeftAt s t).1 < 2 ^ 19 + 2500 + 400 * termLen s + 400 * termLen t := by
  have h1 := certMulSuccLeftAt_rwLen_le s t
  have h2 := certMulSuccLeft_rwLen_lt; omega

private theorem certAddSuccS_lt (s t : Term) :
    rwLen (certAddSuccS s t).1 < 1201 + 280 * termLen s + 40 * termLen t := by
  have h := certAddSuccS_rwLen_le s t; omega

private theorem certMulSuccS_lt (s t : Term) :
    rwLen (certMulSuccS s t).1 < 1201 + 381 * termLen s + 40 * termLen t := by
  have h := certMulSuccS_rwLen_le s t; omega

private theorem certAddCongLeft_lt (s t u : Term) :
    rwLen (certAddCongLeft s t u).1 < 91 + 18 * termLen s + 7 * termLen t + 18 * termLen u := by
  have h := certAddCongLeft_rwLen_le s t u; omega

private theorem certAddCongRight_lt (u s t : Term) :
    rwLen (certAddCongRight u s t).1 < 91 + 18 * termLen s + 7 * termLen t + 18 * termLen u := by
  have h := certAddCongRight_rwLen_le u s t; omega

private theorem certMulCongLeft_lt (s t u : Term) :
    rwLen (certMulCongLeft s t u).1 < 91 + 18 * termLen s + 7 * termLen t + 18 * termLen u := by
  have h := certMulCongLeft_rwLen_le s t u; omega

private theorem certMulCongRight_lt (u s t : Term) :
    rwLen (certMulCongRight u s t).1 < 91 + 18 * termLen s + 7 * termLen t + 18 * termLen u := by
  have h := certMulCongRight_rwLen_le u s t; omega

private theorem certEqSymm_lt (s t : Term) :
    rwLen (certEqSymm s t).1 < 90 + 18 * termLen s + 10 * termLen t := by
  have h := certEqSymm_rwLen_le s t; omega

private theorem certLitTaut_lt (f : NNFForm) (hf : isLiteralNNF f = true) :
    rwLen (certLitTaut f hf).1 < 14 + 3 * nnfLen f := by
  have h := certLitTaut_rwLen_le f hf; omega

private theorem certAddZero_lt (t : Term) :
    rwLen (certAddZero t).1 < 160 + 20 * termLen t := by
  have h := certAddZero_rwLen_le t; omega

private theorem certAddRightCommAt_lt (a b c : Term)
    (ha : termLen a ≤ 80) (hb : termLen b ≤ 80) (hc : termLen c ≤ 80) :
    rwLen (certAddRightCommAt a b c).1 < 950000 := by
  unfold certAddRightCommAt; dsimp only
  have h1 := certAddAssocAt_lt a b c
  have h2 := certAddCongRightApply_lt a (certAddCommAt_lt b c)
  have h3 := certEqSymmApply_lt (certAddAssocAt_lt a c b)
  have h23 := certEqTransApply_lt h2 h3
  have h123 := certEqTransApply_lt h1 h23
  simp only [termLen] at h123
  omega

private theorem certAddFourSwapAt_lt (a b c d : Term)
    (ha : termLen a ≤ 60) (hb : termLen b ≤ 60) (hc : termLen c ≤ 60) (hd : termLen d ≤ 60) :
    rwLen (certAddFourSwapAt a b c d).1 < 1600000 := by
  unfold certAddFourSwapAt; dsimp only
  have h1 := certEqSymmApply_lt (certAddAssocAt_lt (.add a b) c d)
  have h2 := certAddCongLeftApply_lt (certAddRightCommAt_lt a b c (by omega) (by omega) (by omega)) d
  have h3 := certAddAssocAt_lt (.add a c) b d
  have h23 := certEqTransApply_lt h2 h3
  have h123 := certEqTransApply_lt h1 h23
  simp only [termLen] at h123
  omega

private theorem certAllNumInstWithTaut_lt {x : Nat} {φ : NNFForm} {t : Term}
    (hns : noShadowingNNF [] [] (.all x φ) = true) (hfree : freeForTermNNF x t φ = true)
    {taut : CertRW [dualNNF (substNNF x t φ), substNNF x t φ]}
    {p : CertRW [.all x φ]} {Bt Bp : Nat}
    (htaut : rwLen taut.1 < Bt) (hp : rwLen p.1 < Bp) :
    rwLen (certAllNumInstWithTaut t hns hfree taut p).1 <
      30 + 2 * x + 4 * nnfLen (.all x φ) + 2 * nnfLen (dualNNF (.all x φ)) +
        4 * nnfLen (substNNF x t φ) + termLen t + Bt + Bp := by
  rw [certAllNumInstWithTaut_rwLen]; dsimp only [dualNNF]; omega

private theorem certOrElimLit_lt {a b : NNFForm}
    (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true)
    {p : CertRW [.or a b]} {B : Nat} (hp : rwLen p.1 < B) :
    rwLen (certOrElimLit ha hb p).1 < 64 + 10 * nnfLen a + 10 * nnfLen b + B := by
  have h := certOrElimLit_rwLen_le ha hb p; omega

private theorem certAllEqInst_lt {x : Nat} {l r : Term} {p : CertRW [.all x (.eq l r)]}
    (t : Term) {B : Nat} (hp : rwLen p.1 < B) :
    rwLen (certAllEqInst p t).1 <
      80 + 5 * x + 4 * termLen l + 4 * termLen r + 8 * termLen (substTerm x t l) +
        8 * termLen (substTerm x t r) + termLen t + B := by
  have h := certAllEqInst_rwLen_le_s p t; omega

private theorem certInst012Eq_rwLen_lt_of_bounds {l r : Term}
    (p : CertRW [.all 0 (.all 1 (.all 2 (.eq l r)))])
    (a b c : Term) (h1a : 1 ∉ termVars a) (h2a : 2 ∉ termVars a) (h2b : 2 ∉ termVars b)
    {B B0 B1 : Nat} (hp : rwLen p.1 < B)
    (ht0 : rwLen (certTautAll2EqS 1 2 rfl (substTerm 0 a l) (substTerm 0 a r)).1 < B0)
    (ht1 : rwLen (certTautAllEqS 2 (substTerm 1 b (substTerm 0 a l)) (substTerm 1 b (substTerm 0 a r))).1 < B1)
    (hL0 : termLen l + termLen r + termLen a + termLen b + termLen c ≤ 300)
    (hL1 : termLen (substTerm 0 a l) + termLen (substTerm 0 a r) ≤ 300)
    (hL2 : termLen (substTerm 1 b (substTerm 0 a l)) + termLen (substTerm 1 b (substTerm 0 a r)) ≤ 300)
    (hL3 : termLen (substTerm 2 c (substTerm 1 b (substTerm 0 a l))) +
           termLen (substTerm 2 c (substTerm 1 b (substTerm 0 a r))) ≤ 300) :
    rwLen (certInst012Eq p a b c h1a h2a h2b).1 < B + B0 + B1 + 16000 := by
  unfold certInst012Eq; dsimp only
  refine Nat.lt_of_lt_of_le (certAllEqInst_lt c (certCast_lt _
    (certAllNumInstWithTaut_lt _ _ (certCast_lt _ ht1)
      (certCast_lt _ (certAllNumInstWithTaut_lt _ _ (certCast_lt _ ht0) hp))))) ?_
  simp only [substNNF, dualNNF,
    show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, nnfLen]
  omega

private theorem certMulRightDistribAtR_rwLen_lt (a b c : Term)
    (h1a : 1 ∉ termVars a) (h2a : 2 ∉ termVars a) (h2b : 2 ∉ termVars b)
    (ha : termLen a ≤ 35) (hb : termLen b ≤ 35) (hc : termLen c ≤ 35)
    (hma : maxVarTerm a ≤ 20) (hmb : maxVarTerm b ≤ 20) :
    rwLen (certMulRightDistribAtR a b c h1a h2a h2b).1 < 2 ^ 23 + 250000 := by
  unfold certMulRightDistribAtR
  rw [certCast_rwLen]
  have h1a' : substTerm 1 b a = a := substTerm_of_not_mem h1a
  have h2a' : substTerm 2 c a = a := substTerm_of_not_mem h2a
  have h2b' : substTerm 2 c b = b := substTerm_of_not_mem h2b
  have h1a_v : ∀ z, substTerm 1 (.var z) a = a := fun _ => substTerm_of_not_mem h1a
  have h2a_v : ∀ z, substTerm 2 (.var z) a = a := fun _ => substTerm_of_not_mem h2a
  have h2b_v : ∀ z, substTerm 2 (.var z) b = b := fun _ => substTerm_of_not_mem h2b
  have ht0 : rwLen (certTautAll2EqS 1 2 rfl
      (substTerm 0 a (.mul (.add (.var 0) (.var 1)) (.var 2)))
      (substTerm 0 a (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))))).1 < 100000 := by
    refine Nat.lt_of_le_of_lt (certTautAll2EqS_rwLen_le _ _ _ _ _) ?_
    simp only [substTerm, maxNumVarNNF, maxVarTerm, termLen, h1a_v, h2a_v,
      show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    generalize hM1 : max 1 (max 2 (max (max (max (maxVarTerm a) 1) 2) (max (max (maxVarTerm a) 2) (max 1 2)))) = M1
    have hM1_ge2 : 2 ≤ M1 := by rw [← hM1]; exact le_max_r_of (le_max_l_of (Nat.le_refl 2))
    have hM1_le : M1 ≤ 20 := by
      rw [← hM1]
      exact max_le_k (by decide) (max_le_k (by decide) (max_le_k
        (max_le_k (max_le_k hma (by decide)) (by decide))
        (max_le_k (max_le_k hma (by decide)) (by decide))))
    have hgt : (M1 + 1 == 2) = false := beq_false_of_ne (by omega)
    simp only [hgt, Bool.false_eq_true, ↓reduceIte, termLen]
    generalize hM3 : max 2 (max (max (max (maxVarTerm a) (M1 + 1)) 2) (max (max (maxVarTerm a) 2) (max (M1 + 1) 2))) = M3
    have hM3_le : M3 ≤ 21 := by
      rw [← hM3]
      exact max_le_k (by decide) (max_le_k
        (max_le_k (max_le_k (by omega) (by omega)) (by decide))
        (max_le_k (max_le_k (by omega) (by decide)) (max_le_k (by omega) (by decide))))
    omega
  have ht1 : rwLen (certTautAllEqS 2
      (substTerm 1 b (substTerm 0 a (.mul (.add (.var 0) (.var 1)) (.var 2))))
      (substTerm 1 b (substTerm 0 a (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))))).1 < 60000 := by
    refine Nat.lt_of_le_of_lt (certTautAllEqS_rwLen_le _ _ _) ?_
    simp only [substTerm, maxNumVarNNF, maxVarTerm, termLen, h1a', h2a_v, h2b_v,
      show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    generalize hM2 : max 2 (max (max (max (maxVarTerm a) (maxVarTerm b)) 2) (max (max (maxVarTerm a) 2) (max (maxVarTerm b) 2))) = M2
    have hM2_le : M2 ≤ 20 := by
      rw [← hM2]
      exact max_le_k (by decide) (max_le_k
        (max_le_k (max_le_k hma hmb) (by decide))
        (max_le_k (max_le_k hma (by decide)) (max_le_k hmb (by decide))))
    omega
  have hMain := certInst012Eq_rwLen_lt_of_bounds certMulRightDistrib a b c h1a h2a h2b
    certMulRightDistrib_rwLen_lt ht0 ht1
    (by simp only [termLen]; omega)
    (by simp only [substTerm, show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
          Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, termLen]; omega)
    (by simp only [substTerm, h1a', show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, termLen]; omega)
    (by simp only [substTerm, h1a', h2a', h2b', show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, termLen]; omega)
  exact Nat.lt_of_lt_of_le hMain (by decide)

private theorem certMulAssocAtR_rwLen_lt (a b c : Term)
    (h1a : 1 ∉ termVars a) (h2a : 2 ∉ termVars a) (h2b : 2 ∉ termVars b)
    (ha : termLen a ≤ 25) (hb : termLen b ≤ 25) (hc : termLen c ≤ 25)
    (hma : maxVarTerm a ≤ 20) (hmb : maxVarTerm b ≤ 20) :
    rwLen (certMulAssocAtR a b c h1a h2a h2b).1 < 2 ^ 19 + 250000 := by
  unfold certMulAssocAtR
  rw [certCast_rwLen]
  have h1a' : substTerm 1 b a = a := substTerm_of_not_mem h1a
  have h2a' : substTerm 2 c a = a := substTerm_of_not_mem h2a
  have h2b' : substTerm 2 c b = b := substTerm_of_not_mem h2b
  have h1a_v : ∀ z, substTerm 1 (.var z) a = a := fun _ => substTerm_of_not_mem h1a
  have h2a_v : ∀ z, substTerm 2 (.var z) a = a := fun _ => substTerm_of_not_mem h2a
  have h2b_v : ∀ z, substTerm 2 (.var z) b = b := fun _ => substTerm_of_not_mem h2b
  have ht0 : rwLen (certTautAll2EqS 1 2 rfl
      (substTerm 0 a (.mul (.mul (.var 0) (.var 1)) (.var 2)))
      (substTerm 0 a (.mul (.var 0) (.mul (.var 1) (.var 2))))).1 < 100000 := by
    refine Nat.lt_of_le_of_lt (certTautAll2EqS_rwLen_le _ _ _ _ _) ?_
    simp only [substTerm, maxNumVarNNF, maxVarTerm, termLen, h1a_v, h2a_v,
      show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    generalize hM1 : max 1 (max 2 (max (max (max (maxVarTerm a) 1) 2) (max (maxVarTerm a) (max 1 2)))) = M1
    have hM1_ge2 : 2 ≤ M1 := by rw [← hM1]; exact le_max_r_of (le_max_l_of (Nat.le_refl 2))
    have hM1_le : M1 ≤ 20 := by
      rw [← hM1]
      exact max_le_k (by decide) (max_le_k (by decide) (max_le_k
        (max_le_k (max_le_k hma (by decide)) (by decide))
        (max_le_k hma (by decide))))
    have hgt : (M1 + 1 == 2) = false := beq_false_of_ne (by omega)
    simp only [hgt, Bool.false_eq_true, ↓reduceIte, termLen]
    generalize hM3 : max 2 (max (max (max (maxVarTerm a) (M1 + 1)) 2) (max (maxVarTerm a) (max (M1 + 1) 2))) = M3
    have hM3_le : M3 ≤ 21 := by
      rw [← hM3]
      exact max_le_k (by decide) (max_le_k
        (max_le_k (max_le_k (by omega) (by omega)) (by decide))
        (max_le_k (by omega) (max_le_k (by omega) (by decide))))
    omega
  have ht1 : rwLen (certTautAllEqS 2
      (substTerm 1 b (substTerm 0 a (.mul (.mul (.var 0) (.var 1)) (.var 2))))
      (substTerm 1 b (substTerm 0 a (.mul (.var 0) (.mul (.var 1) (.var 2)))))).1 < 60000 := by
    refine Nat.lt_of_le_of_lt (certTautAllEqS_rwLen_le _ _ _) ?_
    simp only [substTerm, maxNumVarNNF, maxVarTerm, termLen, h1a', h2a_v, h2b_v,
      show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    generalize hM2 : max 2 (max (max (max (maxVarTerm a) (maxVarTerm b)) 2) (max (maxVarTerm a) (max (maxVarTerm b) 2))) = M2
    have hM2_le : M2 ≤ 20 := by
      rw [← hM2]
      exact max_le_k (by decide) (max_le_k
        (max_le_k (max_le_k hma hmb) (by decide))
        (max_le_k hma (max_le_k hmb (by decide))))
    omega
  have hMain := certInst012Eq_rwLen_lt_of_bounds certMulAssoc a b c h1a h2a h2b
    certMulAssoc_rwLen_lt ht0 ht1
    (by simp only [termLen]; omega)
    (by simp only [substTerm, show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
          Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, termLen]; omega)
    (by simp only [substTerm, h1a', show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, termLen]; omega)
    (by simp only [substTerm, h1a', h2a', h2b', show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, termLen]; omega)
  exact Nat.lt_of_lt_of_le hMain (by decide)

private theorem certMulTwoMidAt_lt (F X : Term)
    (h1F : 1 ∉ termVars F) (h2F : 2 ∉ termVars F) (h2X : 2 ∉ termVars X)
    (hF : termLen F ≤ 20) (hX : termLen X ≤ 20) (hmF : maxVarTerm F ≤ 20) (hmX : maxVarTerm X ≤ 20) :
    rwLen (certMulTwoMidAt F X h1F h2F h2X).1 < 3000000 := by
  unfold certMulTwoMidAt; dsimp only
  have h2len : termLen (numTerm 2) = 3 := rfl
  refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 2 ^ 19 + 250000) (B2 := 1950000) ?_ ?_) ?_
  · exact certMulAssocAtR_rwLen_lt F X (numTerm 2) h1F h2F h2X (by omega) (by omega) (by decide) hmF hmX
  · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 1100000) (B2 := 800000) ?_ ?_) ?_
    · refine Nat.lt_of_lt_of_le (certMulCongRightApply_lt F (certMulCommAt_lt X (numTerm 2))) ?_
      simp only [termLen, h2len]; omega
    · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt
        (certMulAssocAtR_rwLen_lt F (numTerm 2) X h1F h2F _ (by omega) (by decide) (by omega) hmF (by decide))) ?_
      simp only [termLen, h2len]; omega
    · simp only [termLen, h2len]; omega
  · simp only [termLen, h2len]; omega

private theorem certAddCancelLeftAtR_rwLen_lt (r s t : Term)
    (h1r : 1 ∉ termVars r) (h2r : 2 ∉ termVars r) (h2s : 2 ∉ termVars s)
    (hr : termLen r ≤ 120) (hs : termLen s ≤ 120) (ht : termLen t ≤ 120)
    (hmr : maxVarTerm r ≤ 20) (hms : maxVarTerm s ≤ 20) :
    rwLen (certAddCancelLeftAtR r s t h1r h2r h2s).1 < 2 ^ 21 := by
  unfold certAddCancelLeftAtR certInst012OrLitR; dsimp only
  let a : NNFForm := .neq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))
  let b : NNFForm := .eq (.var 0) (.var 1)
  have h1r' : substTerm 1 s r = r := substTerm_of_not_mem h1r
  have h2r' : substTerm 2 t r = r := substTerm_of_not_mem h2r
  have h2s' : substTerm 2 t s = s := substTerm_of_not_mem h2s
  have h1r_var : ∀ z, substTerm 1 (.var z) r = r := fun _ => substTerm_of_not_mem h1r
  have h2r_var : ∀ z, substTerm 2 (.var z) r = r := fun _ => substTerm_of_not_mem h2r
  have h2s_var : ∀ z, substTerm 2 (.var z) s = s := fun _ => substTerm_of_not_mem h2s
  have ht0 : rwLen (certTautAll2OrLitS 1 2 rfl (substNNF 0 r a) (substNNF 0 r b) rfl rfl).1 < 120000 := by
    refine Nat.lt_of_le_of_lt (certTautAll2OrLitS_rwLen_le 1 2 rfl (substNNF 0 r a) (substNNF 0 r b) rfl rfl) ?_
    simp only [a, b, substNNF, substTerm, maxNumVarNNF, maxVarTerm, nnfLen, termLen,
      h1r_var, h2r_var, show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
      show (2 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    generalize hM1 : max 1 (max 2 (max (max (max 2 (maxVarTerm r)) (max 2 1)) (max (maxVarTerm r) 1))) = M1
    have hM1_ge2 : 2 ≤ M1 := by rw [← hM1]; exact le_max_r_of (le_max_l_of (Nat.le_refl 2))
    have hM1_le : M1 ≤ 20 := by
      rw [← hM1]
      exact max_le_k (by decide) (max_le_k (by decide) (max_le_k
        (max_le_k (max_le_k (by decide) hmr) (by decide))
        (max_le_k hmr (by decide))))
    have hgt2 : (M1 + 1 == 2) = false := beq_false_of_ne (by omega)
    simp only [hgt2, Bool.false_eq_true, ↓reduceIte, termLen]
    generalize hM3 : max 2 (max (max (max 2 (maxVarTerm r)) (max 2 (M1 + 1))) (max (maxVarTerm r) (M1 + 1))) = M3
    have hM3_le : M3 ≤ 21 := by
      rw [← hM3]
      exact max_le_k (by decide) (max_le_k
        (max_le_k (max_le_k (by decide) (by omega)) (max_le_k (by decide) (by omega)))
        (max_le_k (by omega) (by omega)))
    omega
  have ht1 : rwLen (certTautAllOrLitS 2 (substNNF 1 s (substNNF 0 r a)) (substNNF 1 s (substNNF 0 r b)) rfl rfl).1 < 60000 := by
    refine Nat.lt_of_le_of_lt (certTautAllOrLitS_rwLen_le 2 _ _ rfl rfl) ?_
    simp only [a, b, substNNF, substTerm, maxNumVarNNF, maxVarTerm, nnfLen, termLen,
      h1r', h2r_var, h2s_var, show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
      show (2 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    generalize hM2 : max 2 (max (max (max 2 (maxVarTerm r)) (max 2 (maxVarTerm s))) (max (maxVarTerm r) (maxVarTerm s))) = M2
    have hM2_le : M2 ≤ 20 := by
      rw [← hM2]
      exact max_le_k (by decide) (max_le_k
        (max_le_k (max_le_k (by decide) hmr) (max_le_k (by decide) hms))
        (max_le_k hmr hms))
    omega
  have ht2 : rwLen (certTautOrLit (substNNF 2 t (substNNF 1 s (substNNF 0 r a)))
      (substNNF 2 t (substNNF 1 s (substNNF 0 r b))) rfl rfl).1 < 30000 := by
    refine Nat.lt_of_le_of_lt (certTautOrLit_rwLen_le _ _ rfl rfl) ?_
    simp only [a, b, substNNF, substTerm, nnfLen, termLen, h1r', h2r', h2s',
      show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    omega
  refine certCast_lt _ ?_
  refine Nat.lt_of_lt_of_le (certOrElimLit_lt _ _
    (certCast_lt _ (certAllNumInstWithTaut_lt _ _ (certCast_lt _ ht2)
      (certCast_lt _ (certAllNumInstWithTaut_lt _ _ (certCast_lt _ ht1)
        (certCast_lt _ (certAllNumInstWithTaut_lt _ _ (certCast_lt _ ht0) certAddCancelLeft_rwLen_lt))))))) ?_
  simp only [substNNF, substTerm, dualNNF, nnfLen, termLen, h1r', h2r', h2s',
    show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  omega

/-- Proved explicit upper bound: `rwLen certPrecisionMonoKRW.1 < 2 ^ 22`. -/
theorem certPrecisionMonoKRW_rwLen_lt : rwLen certPrecisionMonoKRW.1 < 2 ^ 22 := by
  unfold certPrecisionMonoKRW precisionMonoKForm; dsimp only
  refine certAllNumIntro_lt 10 _ (B := 4000000) ?_ (by decide)
  refine certAllNumIntro_lt 11 _ (B := 3990000) ?_ (by decide)
  refine certAllNumIntro_lt 12 _ (B := 3980000) ?_ (by decide)
  refine certAllNumIntro_lt 13 _ (B := 3970000) ?_ (by decide)
  refine certAllNumIntro_lt 14 _ (B := 3960000) ?_ (by decide)
  refine certPackOr_lt _ _ (Bp := 3950000) ?_ (by decide)
  refine certExInSecondR_lt _ _ _ _ (Bp := 3940000) ?_ (by decide)
  refine certCast_lt _ ?_
  refine Nat.lt_of_lt_of_le (certEqStepPre_lt (B1 := 3000000) (B2 := 20000) _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 1000000) (B2 := 1050000) ?_ ?_) (by decide)
    · exact Nat.lt_of_lt_of_le (certAddRightCommAt_lt _ _ _ (by decide) (by decide) (by decide)) (by decide)
    · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt (B := 960000) ?_ _) (by decide)
      exact Nat.lt_of_lt_of_le (certAddRightCommAt_lt _ _ _ (by decide) (by decide) (by decide)) (by decide)
  · refine Nat.lt_of_lt_of_le (certImpCongR_lt (B1 := 5000) (B2 := 5000) _ ?_ ?_) (by decide)
    · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt _ _ _) (by decide)
    · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt _ _ _) (by decide)

/-- Proved explicit upper bound: `rwLen certPrecisionMonoMRW.1 < 2 ^ 24`. -/
theorem certPrecisionMonoMRW_rwLen_lt : rwLen certPrecisionMonoMRW.1 < 2 ^ 24 := by
  unfold certPrecisionMonoMRW precisionMonoMForm; dsimp only
  refine certAllNumIntro_lt 10 _ (B := 16000000) ?_ (by decide)
  refine certAllNumIntro_lt 11 _ (B := 15900000) ?_ (by decide)
  refine certAllNumIntro_lt 12 _ (B := 15800000) ?_ (by decide)
  refine certAllNumIntro_lt 13 _ (B := 15700000) ?_ (by decide)
  refine certAllNumIntro_lt 14 _ (B := 15600000) ?_ (by decide)
  refine certPackOr_lt _ _ (Bp := 15500000) ?_ (by decide)
  refine certExInSecondR_lt _ _ _ _ (Bp := 15400000) ?_ (by decide)
  refine certCast_lt _ ?_
  refine Nat.lt_of_lt_of_le (certEqStepPre_lt (B1 := 15000000) (B2 := 20000) _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 200000) (B2 := 14000000) ?_ ?_) (by decide)
    · exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
    · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 13000000) ?_) (by decide)
      refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 12000000) ?_) (by decide)
      exact Nat.lt_of_lt_of_le (certMulRightDistribAtR_rwLen_lt _ _ _ _ _ _
        (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · refine Nat.lt_of_lt_of_le (certImpCongR_lt (B1 := 5000) (B2 := 5000) _ ?_ ?_) (by decide)
    · exact Nat.lt_of_lt_of_le (certMulCongLeft_lt _ _ _) (by decide)
    · exact Nat.lt_of_lt_of_le (certAddCongRight_lt _ _ _) (by decide)

/-- Proved explicit upper bound: `rwLen certPrecisionMonoDRW.1 < 2 ^ 20`. -/
theorem certPrecisionMonoDRW_rwLen_lt : rwLen certPrecisionMonoDRW.1 < 2 ^ 20 := by
  unfold certPrecisionMonoDRW precisionMonoDForm; dsimp only
  refine certAllNumIntro_lt 10 _ (B := 1000000) ?_ (by decide)
  refine certAllNumIntro_lt 11 _ (B := 990000) ?_ (by decide)
  refine certAllNumIntro_lt 12 _ (B := 980000) ?_ (by decide)
  refine certAllNumIntro_lt 13 _ (B := 970000) ?_ (by decide)
  refine certAllNumIntro_lt 14 _ (B := 960000) ?_ (by decide)
  refine certPackOr_lt _ _ (Bp := 950000) ?_ (by decide)
  refine certExInSecondR_lt _ _ _ _ (Bp := 940000) ?_ (by decide)
  refine certCast_lt _ ?_
  refine Nat.lt_of_lt_of_le (certEqStepPre_lt (B1 := 900000) (B2 := 20000) _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 200000) (B2 := 500000) ?_ ?_) (by decide)
    · exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
    · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 450000) ?_) (by decide)
      refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 400000) ?_) (by decide)
      exact Nat.lt_of_lt_of_le (certMulLeftDistribAt_lt _ _ _) (by decide)
  · refine Nat.lt_of_lt_of_le (certImpCongR_lt (B1 := 5000) (B2 := 5000) _ ?_ ?_) (by decide)
    · exact Nat.lt_of_lt_of_le (certMulCongRight_lt _ _ _) (by decide)
    · exact Nat.lt_of_lt_of_le (certAddCongRight_lt _ _ _) (by decide)

/-- Proved explicit upper bound: `rwLen certStrictCmpScaleTwoRW.1 < 2 ^ 25`. -/
theorem certStrictCmpScaleTwoRW_rwLen_lt : rwLen certStrictCmpScaleTwoRW.1 < 2 ^ 25 := by
  unfold certStrictCmpScaleTwoRW strictCmpScaleTwoForm; dsimp only
  refine certAllNumIntro_lt 10 _ (B := 33000000) ?_ (by decide)
  refine certAllNumIntro_lt 11 _ (B := 32900000) ?_ (by decide)
  refine certAllNumIntro_lt 12 _ (B := 32800000) ?_ (by decide)
  refine certAllNumIntro_lt 13 _ (B := 32700000) ?_ (by decide)
  refine certAllNumIntro_lt 14 _ (B := 32600000) ?_ (by decide)
  refine certPackOr_lt _ _ (Bp := 32500000) ?_ (by decide)
  refine certExInSecondR_lt _ _ _ _ (Bp := 32400000) ?_ (by decide)
  refine certCast_lt _ ?_
  refine Nat.lt_of_lt_of_le (certEqStepPost_lt (B1 := 18000000) (B2 := 14200000) _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqStepPre_lt (B1 := 17500000) (B2 := 20000) _ ?_ ?_) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 3400000) (B2 := 14000000) ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt (B := 3200000) ?_ _) (by decide)
        refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 3100000) ?_) (by decide)
        exact Nat.lt_of_lt_of_le (certMulTwoMidAt_lt _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 100000) (B2 := 13500000) ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 50000) ?_) (by decide)
          refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 30000) ?_) (by decide)
          exact Nat.lt_of_lt_of_le (certAddSuccS_lt _ _) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 750000) (B2 := 12000000) ?_ ?_) (by decide)
          · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 650000) ?_) (by decide)
            refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 600000) ?_) (by decide)
            exact Nat.lt_of_lt_of_le (certMulSuccLeftAt_lt _ _) (by decide)
          · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 11000000) ?_) (by decide)
            exact Nat.lt_of_lt_of_le (certMulRightDistribAtR_rwLen_lt _ _ _ _ _ _
              (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact Nat.lt_of_lt_of_le (certMulCongLeft_lt _ _ _) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 10000000) (B2 := 3500000) ?_ ?_) (by decide)
    · exact Nat.lt_of_lt_of_le (certMulRightDistribAtR_rwLen_lt _ _ _ _ _ _
        (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
    · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 3100000) ?_) (by decide)
      exact Nat.lt_of_lt_of_le (certMulTwoMidAt_lt _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- Proved explicit upper bound: `rwLen certSignedEquivStrictCmpRW.1 < 2 ^ 23`. -/
theorem certSignedEquivStrictCmpRW_rwLen_lt : rwLen certSignedEquivStrictCmpRW.1 < 2 ^ 23 := by
  unfold certSignedEquivStrictCmpRW signedEquivStrictCmpForm; dsimp only
  refine certAllNumIntro_lt 10 _ (B := 8200000) ?_ (by decide)
  refine certAllNumIntro_lt 11 _ (B := 8180000) ?_ (by decide)
  refine certAllNumIntro_lt 12 _ (B := 8160000) ?_ (by decide)
  refine certAllNumIntro_lt 13 _ (B := 8140000) ?_ (by decide)
  refine certAllNumIntro_lt 14 _ (B := 8120000) ?_ (by decide)
  refine certAllNumIntro_lt 15 _ (B := 8100000) ?_ (by decide)
  refine certAllNumIntro_lt 16 _ (B := 8080000) ?_ (by decide)
  refine certPackOr3R_lt _ _ _ (Bp := 8000000) ?_ (by decide)
  refine certExInThirdR_lt _ _ _ _ _ (Bp := 7950000) ?_ (by decide)
  refine certCast_lt _ ?_
  refine Nat.lt_of_lt_of_le (certImpCong2R_lt (B1 := 5600000) (B2 := 2200000) _ _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqStepPost2R_lt (B1 := 4300000) (B2 := 1200000) _ _ ?_ ?_) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqStepPre2R_lt (B1 := 1600000) (B2 := 2600000) _ _ ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 400000) (B2 := 1000000) ?_ ?_) (by decide)
        · exact Nat.lt_of_lt_of_le (certAddCommAt_lt _ _) (by decide)
        · exact Nat.lt_of_lt_of_le (certAddRightCommAt_lt _ _ _ (by decide) (by decide) (by decide)) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqTransImp2R_lt (B1 := 2400000) (B2 := 20000) _ _ ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqStepPost_lt (B1 := 2000000) (B2 := 200000) _ ?_ ?_) (by decide)
          · refine Nat.lt_of_lt_of_le (certImpCongR_lt (B1 := 1800000) (B2 := 20000) _ ?_ ?_) (by decide)
            · refine Nat.lt_of_lt_of_le (certEqStepPost_lt (B1 := 1200000) (B2 := 450000) _ ?_ ?_) (by decide)
              · refine Nat.lt_of_lt_of_le (certEqStepPre_lt (B1 := 500000) (B2 := 20000) _ ?_ ?_) (by decide)
                · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 450000) ?_) (by decide)
                  exact Nat.lt_of_lt_of_le (certMulLeftDistribAt_lt _ _ _) (by decide)
                · exact Nat.lt_of_lt_of_le (certMulCongRight_lt _ _ _) (by decide)
              · exact Nat.lt_of_lt_of_le (certMulLeftDistribAt_lt _ _ _) (by decide)
            · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt _ _ _) (by decide)
          · exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
        · exact Nat.lt_of_lt_of_le (certAddCongRight_lt _ _ _) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 200000) (B2 := 800000) ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 180000) ?_) (by decide)
        exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 350000) (B2 := 400000) ?_ ?_) (by decide)
        · exact Nat.lt_of_lt_of_le (certAddCommAt_lt _ _) (by decide)
        · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 350000) ?_) (by decide)
          exact Nat.lt_of_lt_of_le (certAddCommAt_lt _ _) (by decide)
  · exact Nat.lt_of_lt_of_le (certAddCancelLeftAtR_rwLen_lt _ _ _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- Proved explicit upper bound: `rwLen certSignedErrorTransferRW.1 < 2 ^ 25`. -/
theorem certSignedErrorTransferRW_rwLen_lt : rwLen certSignedErrorTransferRW.1 < 2 ^ 25 := by
  unfold certSignedErrorTransferRW signedErrorTransferForm; dsimp only
  refine certAllNumIntro_lt 10 _ (B := 17500000) ?_ (by decide)
  refine certAllNumIntro_lt 11 _ (B := 17480000) ?_ (by decide)
  refine certAllNumIntro_lt 12 _ (B := 17460000) ?_ (by decide)
  refine certAllNumIntro_lt 13 _ (B := 17440000) ?_ (by decide)
  refine certAllNumIntro_lt 14 _ (B := 17420000) ?_ (by decide)
  refine certAllNumIntro_lt 15 _ (B := 17400000) ?_ (by decide)
  refine certAllNumIntro_lt 16 _ (B := 17380000) ?_ (by decide)
  refine certAllNumIntro_lt 17 _ (B := 17360000) ?_ (by decide)
  refine certAllNumIntro_lt 18 _ (B := 17340000) ?_ (by decide)
  refine certPackOr3R_lt _ _ _ (Bp := 17200000) ?_ (by decide)
  refine certExInThirdR_lt _ _ _ _ _ (Bp := 17100000) ?_ (by decide)
  refine certCast_lt _ ?_
  refine Nat.lt_of_lt_of_le (certImpCong2R_lt (B1 := 14200000) (B2 := 2300000) _ _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqStepPost2R_lt (B1 := 11000000) (B2 := 2800000) _ _ ?_ ?_) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqStepPre2R_lt (B1 := 1500000) (B2 := 9300000) _ _ ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 100000) (B2 := 1200000) ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 50000) ?_) (by decide)
          refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 30000) ?_) (by decide)
          refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 20000) ?_) (by decide)
          exact Nat.lt_of_lt_of_le (certAddSuccS_lt _ _) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 250000) (B2 := 900000) ?_ ?_) (by decide)
          · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 220000) ?_) (by decide)
            exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
          · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 450000) (B2 := 300000) ?_ ?_) (by decide)
            · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt (B := 400000) ?_ _) (by decide)
              exact Nat.lt_of_lt_of_le (certAddCommAt_lt _ _) (by decide)
            · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 250000) ?_) (by decide)
              exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqTransImp2R_lt (B1 := 8800000) (B2 := 20000) _ _ ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqStepPost_lt (B1 := 4000000) (B2 := 4500000) _ ?_ ?_) (by decide)
          · refine Nat.lt_of_lt_of_le (certImpCongR_lt (B1 := 3500000) (B2 := 20000) _ ?_ ?_) (by decide)
            · refine Nat.lt_of_lt_of_le (certEqStepPost_lt (B1 := 2000000) (B2 := 1200000) _ ?_ ?_) (by decide)
              · refine Nat.lt_of_lt_of_le (certEqStepPre_lt (B1 := 1400000) (B2 := 20000) _ ?_ ?_) (by decide)
                · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 600000) (B2 := 600000) ?_ ?_) (by decide)
                  · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt (B := 500000) ?_ _) (by decide)
                    refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 450000) ?_) (by decide)
                    exact Nat.lt_of_lt_of_le (certMulLeftDistribAt_lt _ _ _) (by decide)
                  · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 500000) ?_) (by decide)
                    exact Nat.lt_of_lt_of_le (certMulLeftDistribAt_lt _ _ _) (by decide)
                · exact Nat.lt_of_lt_of_le (certMulCongRight_lt _ _ _) (by decide)
              · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 500000) (B2 := 500000) ?_ ?_) (by decide)
                · exact Nat.lt_of_lt_of_le (certMulLeftDistribAt_lt _ _ _) (by decide)
                · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt (B := 450000) ?_ _) (by decide)
                  exact Nat.lt_of_lt_of_le (certMulLeftDistribAt_lt _ _ _) (by decide)
            · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt _ _ _) (by decide)
          · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 1000000) (B2 := 3200000) ?_ ?_) (by decide)
            · exact Nat.lt_of_lt_of_le (certAddRightCommAt_lt _ _ _ (by decide) (by decide) (by decide)) (by decide)
            · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 1100000) (B2 := 1500000) ?_ ?_) (by decide)
              · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt (B := 1000000) ?_ _) (by decide)
                exact Nat.lt_of_lt_of_le (certAddRightCommAt_lt _ _ _ (by decide) (by decide) (by decide)) (by decide)
              · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 400000) (B2 := 500000) ?_ ?_) (by decide)
                · exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
                · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 400000) ?_) (by decide)
                  exact Nat.lt_of_lt_of_le (certAddCommAt_lt _ _) (by decide)
        · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt _ _ _) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 1700000) (B2 := 1000000) ?_ ?_) (by decide)
      · exact Nat.lt_of_lt_of_le (certAddFourSwapAt_lt _ _ _ _ (by decide) (by decide) (by decide) (by decide)) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 250000) (B2 := 700000) ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 220000) ?_) (by decide)
          exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 400000) (B2 := 250000) ?_ ?_) (by decide)
          · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt (B := 350000) ?_ _) (by decide)
            exact Nat.lt_of_lt_of_le (certAddCommAt_lt _ _) (by decide)
          · exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
  · exact Nat.lt_of_lt_of_le (certAddCancelLeftAtR_rwLen_lt _ _ _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- Proved explicit upper bound: `rwLen certDivModStepContraRW.1 < 2 ^ 24`. -/
theorem certDivModStepContraRW_rwLen_lt : rwLen certDivModStepContraRW.1 < 2 ^ 24 := by
  unfold certDivModStepContraRW divModStepContraForm; dsimp only
  refine certAllNumIntro_lt 10 _ (B := 16000000) ?_ (by decide)
  refine certAllNumIntro_lt 11 _ (B := 15980000) ?_ (by decide)
  refine certAllNumIntro_lt 12 _ (B := 15960000) ?_ (by decide)
  refine certAllNumIntro_lt 13 _ (B := 15940000) ?_ (by decide)
  refine certAllNumIntro_lt 14 _ (B := 15920000) ?_ (by decide)
  refine certAllNumIntro_lt 15 _ (B := 15900000) ?_ (by decide)
  refine certAllNumIntro_lt 16 _ (B := 15880000) ?_ (by decide)
  refine certPackOr3R_lt _ _ _ (Bp := 15800000) ?_ (by decide)
  refine certCut_lt _ _ (B1 := 15700000) (B2 := 20000) ?_ ?_ (by decide)
  · refine certWk_lt _ _ (Bp := 15600000) ?_ (by decide)
    refine Nat.lt_of_lt_of_le (certImpCong3R_lt (B1 := 15500000) (B2 := 20000) _ _ _ ?_ ?_) (by decide)
    · refine Nat.lt_of_lt_of_le (certImpCong3R_lt (B1 := 13000000) (B2 := 2300000) _ _ _ ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqStepPost3R_lt (B1 := 6000000) (B2 := 6000000) _ _ _ ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqStepPre3R_lt (B1 := 10000) (B2 := 5800000) _ _ _ ?_ ?_) (by decide)
          · exact Nat.lt_of_lt_of_le (certAddZero_lt _) (by decide)
          · refine Nat.lt_of_lt_of_le (certEqTransImp21R_lt (B1 := 5500000) (B2 := 40000) _ _ _ ?_ ?_) (by decide)
            · refine Nat.lt_of_lt_of_le (certImpCong2R_lt (B1 := 3000000) (B2 := 2300000) _ _ ?_ ?_) (by decide)
              · refine Nat.lt_of_lt_of_le (certEqTransImp2R_lt (B1 := 20000) (B2 := 2500000) _ _ ?_ ?_) (by decide)
                · exact Nat.lt_of_lt_of_le (certLitTaut_lt _ _) (by decide)
                · refine Nat.lt_of_lt_of_le (certEqStepPost_lt (B1 := 50000) (B2 := 2000000) _ ?_ ?_) (by decide)
                  · refine Nat.lt_of_lt_of_le (certImpCongR_lt (B1 := 20000) (B2 := 10000) _ ?_ ?_) (by decide)
                    · refine Nat.lt_of_lt_of_le (certImpCongR_lt (B1 := 5000) (B2 := 5000) _ ?_ ?_) (by decide)
                      · exact Nat.lt_of_lt_of_le (certMulCongRight_lt _ _ _) (by decide)
                      · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt _ _ _) (by decide)
                    · exact Nat.lt_of_lt_of_le (certEqSymm_lt _ _) (by decide)
                  · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 500000) (B2 := 1000000) ?_ ?_) (by decide)
                    · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt (B := 450000) ?_ _) (by decide)
                      exact Nat.lt_of_lt_of_le (certMulLeftDistribAt_lt _ _ _) (by decide)
                    · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 200000) (B2 := 300000) ?_ ?_) (by decide)
                      · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt (B := 100000) ?_ _) (by decide)
                        refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 50000) ?_) (by decide)
                        exact Nat.lt_of_lt_of_le (certMulSuccS_lt _ _) (by decide)
                      · exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
              · exact Nat.lt_of_lt_of_le (certAddCancelLeftAtR_rwLen_lt _ _ _ _ _ _
                  (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
            · refine Nat.lt_of_lt_of_le (certImpCongR_lt (B1 := 15000) (B2 := 10000) _ ?_ ?_) (by decide)
              · refine Nat.lt_of_lt_of_le (certImpCongR_lt (B1 := 5000) (B2 := 5000) _ ?_ ?_) (by decide)
                · exact Nat.lt_of_lt_of_le (certAddCongRight_lt _ _ _) (by decide)
                · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt _ _ _) (by decide)
              · exact Nat.lt_of_lt_of_le (certEqSymm_lt _ _) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 500000) (B2 := 5000000) ?_ ?_) (by decide)
          · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt (B := 400000) ?_ _) (by decide)
            exact Nat.lt_of_lt_of_le (certAddCommAt_lt _ _) (by decide)
          · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 400000) (B2 := 4000000) ?_ ?_) (by decide)
            · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt (B := 300000) ?_ _) (by decide)
              exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
            · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 400000) (B2 := 3000000) ?_ ?_) (by decide)
              · exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
              · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 500000) (B2 := 2000000) ?_ ?_) (by decide)
                · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 450000) ?_) (by decide)
                  refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt (B := 400000) ?_ _) (by decide)
                  exact Nat.lt_of_lt_of_le (certAddCommAt_lt _ _) (by decide)
                · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 100000) (B2 := 1200000) ?_ ?_) (by decide)
                  · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 50000) ?_) (by decide)
                    refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt (B := 30000) ?_ _) (by decide)
                    exact Nat.lt_of_lt_of_le (certAddSuccS_lt _ _) (by decide)
                  · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 500000) (B2 := 200000) ?_ ?_) (by decide)
                    · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 400000) ?_) (by decide)
                      exact Nat.lt_of_lt_of_le (certAddCommAt_lt _ _) (by decide)
                    · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 100000) ?_) (by decide)
                      exact Nat.lt_of_lt_of_le (certAddSuccS_lt _ _) (by decide)
      · exact Nat.lt_of_lt_of_le (certAddCancelLeftAtR_rwLen_lt _ _ _ _ _ _
          (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact Nat.lt_of_lt_of_le (certEqSymm_lt _ _) (by decide)
  · refine certWk_lt _ _ (Bp := 10000) ?_ (by decide)
    exact Nat.lt_of_le_of_lt (certSuccNonZero_rwLen_le _) (by decide)

/-- Proved explicit upper bound: `rwLen certDivModSameQuotUniqueRW.1 < 2 ^ 22`. -/
theorem certDivModSameQuotUniqueRW_rwLen_lt : rwLen certDivModSameQuotUniqueRW.1 < 2 ^ 22 := by
  unfold certDivModSameQuotUniqueRW divModSameQuotUniqueForm; dsimp only
  refine certAllNumIntro_lt 10 _ (B := 4100000) ?_ (by decide)
  refine certAllNumIntro_lt 11 _ (B := 4080000) ?_ (by decide)
  refine certAllNumIntro_lt 12 _ (B := 4060000) ?_ (by decide)
  refine certAllNumIntro_lt 13 _ (B := 4040000) ?_ (by decide)
  refine certAllNumIntro_lt 14 _ (B := 4020000) ?_ (by decide)
  refine certPackOr3R_lt _ _ _ (Bp := 4000000) ?_ (by decide)
  refine certWk_lt _ _ (Bp := 3900000) ?_ (by decide)
  refine Nat.lt_of_lt_of_le (certImpCong2R_lt (B1 := 100000) (B2 := 2300000) _ _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqTransImp2R_lt (B1 := 10000) (B2 := 40000) _ _ ?_ ?_) (by decide)
    · exact Nat.lt_of_lt_of_le (certLitTaut_lt _ _) (by decide)
    · refine Nat.lt_of_lt_of_le (certImpCongR_lt (B1 := 15000) (B2 := 10000) _ ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certImpCongR_lt (B1 := 5000) (B2 := 5000) _ ?_ ?_) (by decide)
        · exact Nat.lt_of_lt_of_le (certMulCongRight_lt _ _ _) (by decide)
        · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt _ _ _) (by decide)
      · exact Nat.lt_of_lt_of_le (certEqSymm_lt _ _) (by decide)
  · exact Nat.lt_of_lt_of_le (certAddCancelLeftAtR_rwLen_lt _ _ _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

private theorem certAndNil_rwLen_lt {φ ψ : NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hψ : noShadowingNNF [] [] ψ = true)
    (p : CertRW [φ]) (q : CertRW [ψ]) {bp bq bl : Nat}
    (hp : rwLen p.1 < bp) (hq : rwLen q.1 < bq) (hl : nnfLen (.and φ ψ) < bl) :
    rwLen (certAndIntro hφ hψ noShadowSeq_nil p q).1 < 20 + 2 * bl + bp + bq := by
  rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  omega

/-- **Proved Explicit Upper Bound for Master 8-Law Certificate:**
    `rwLen certR2C6SpectralWildReaderFull.1 < 2 ^ 27` (`134,217,728`)! -/
theorem certR2C6SpectralWildReaderFull_rwLen_bound :
    rwLen certR2C6SpectralWildReaderFull.1 < 2 ^ 27 := by
  have h6 := certAndNil_rwLen_lt rfl rfl certDivModStepContraRW certDivModSameQuotUniqueRW
    certDivModStepContraRW_rwLen_lt certDivModSameQuotUniqueRW_rwLen_lt (bl := 3000) (by decide)
  have h5 := certAndNil_rwLen_lt rfl rfl certSignedErrorTransferRW _
    certSignedErrorTransferRW_rwLen_lt h6 (bl := 3000) (by decide)
  have h4 := certAndNil_rwLen_lt rfl rfl certSignedEquivStrictCmpRW _
    certSignedEquivStrictCmpRW_rwLen_lt h5 (bl := 3000) (by decide)
  have h3 := certAndNil_rwLen_lt rfl rfl certStrictCmpScaleTwoRW _
    certStrictCmpScaleTwoRW_rwLen_lt h4 (bl := 3000) (by decide)
  have h2 := certAndNil_rwLen_lt rfl rfl certPrecisionMonoDRW _
    certPrecisionMonoDRW_rwLen_lt h3 (bl := 3000) (by decide)
  have h1 := certAndNil_rwLen_lt rfl rfl certPrecisionMonoMRW _
    certPrecisionMonoMRW_rwLen_lt h2 (bl := 3000) (by decide)
  have h0 := certAndNil_rwLen_lt rfl rfl certPrecisionMonoKRW _
    certPrecisionMonoKRW_rwLen_lt h1 (bl := 3000) (by decide)
  exact Nat.lt_trans h0 (by decide)

/-- Tower helper: any `n < 2 ^ e` with `e ≤ 65536` satisfies `n < tower 5`. -/
theorem lt_tower_5_of_lt_pow2 {n e : Nat} (hn : n < 2 ^ e) (he : e ≤ 65536) :
    n < tower 5 := by
  have h4 : e ≤ tower 4 := by rw [tower_four]; exact he
  have hpow : 2 ^ e ≤ tower 5 := by
    rw [show (5 : Nat) = 4 + 1 from rfl, tower_succ]
    exact Nat.pow_le_pow_right (by decide) h4
  exact Nat.lt_of_lt_of_le hn hpow

/-- **Kernel-Certified `< tower 5 < tower 1000` Ceiling on the Literal Master `RWProof`!** -/
theorem certR2C6SpectralWildReaderFull_rwLen_lt_tower_5 :
    rwLen certR2C6SpectralWildReaderFull.1 < tower 5 :=
  lt_tower_5_of_lt_pow2 certR2C6SpectralWildReaderFull_rwLen_bound (by decide)

theorem certR2C6SpectralWildReaderFull_rwLen_lt_tower_1000 :
    rwLen certR2C6SpectralWildReaderFull.1 < tower 1000 :=
  Nat.lt_trans certR2C6SpectralWildReaderFull_rwLen_lt_tower_5 (tower_strictMono (by decide : 5 < 1000))

/-! ## Part 3: Concrete Ground `CertRW` Generators & Live Benchmarks for `spectral_wild_test.py` -/

/-! ### 3A. Ground Precision Schedule, Error-Budget, Strict-Sum & Finite-Word Read `CertRW` Generators -/

/-- Ground specification for `precision(k, m, n) = (k + 3) + m * n` with both lower bounds. -/
abbrev precisionScheduleSpecForm (k m n : Nat) : NNFForm :=
  .and (.eq (precTerm (numTerm k) (numTerm m) (numTerm n)) (numTerm (precisionNat k m n)))
    (.and (leWitnessForm (k + 3) (precisionNat k m n))
          (leWitnessForm (m * n) (precisionNat k m n)))

theorem precisionScheduleSpecForm_noShadowing (k m n : Nat) :
    noShadowingNNF [] [] (precisionScheduleSpecForm k m n) = true := rfl

/-- **Certified Ground Precision Schedule (`certEvalPrecisionSchedule`):**
    For ANY `(k, m, n)`, builds a literal `CertRW` of `((k + 3) + m * n) = precisionNat k m n`
    together with both lower-bound witnesses `k + 3 ≤ p` and `m * n ≤ p`! -/
def certEvalPrecisionSchedule (k m n : Nat) :
    CertRW [precisionScheduleSpecForm k m n] :=
  let pK3 : CertRW [.eq (.add (numTerm k) (numTerm 3)) (numTerm (k + 3))] := certEvalAdd k 3
  let pMN : CertRW [.eq (.mul (numTerm m) (numTerm n)) (numTerm (m * n))] := certEvalMul m n
  let pStep1 : CertRW [.eq (precTerm (numTerm k) (numTerm m) (numTerm n))
                           (.add (numTerm (k + 3)) (.mul (numTerm m) (numTerm n)))] :=
    certAddCongLeftApply pK3 (.mul (numTerm m) (numTerm n))
  let pStep2 : CertRW [.eq (.add (numTerm (k + 3)) (.mul (numTerm m) (numTerm n)))
                           (.add (numTerm (k + 3)) (numTerm (m * n)))] :=
    certAddCongRightApply (numTerm (k + 3)) pMN
  let pStep3 : CertRW [.eq (.add (numTerm (k + 3)) (numTerm (m * n)))
                           (numTerm (precisionNat k m n))] :=
    certEvalAdd (k + 3) (m * n)
  let pEq := certEqTransApply pStep1 (certEqTransApply pStep2 pStep3)
  let pLe1 := certEvalLe (k + 3) (precisionNat k m n) (precisionNat_ge_k_add_3 k m n)
  let pLe2 := certEvalLe (m * n) (precisionNat k m n) (precisionNat_ge_mul k m n)
  certAndIntro rfl rfl noShadowSeq_nil pEq
    (certAndIntro rfl rfl noShadowSeq_nil pLe1 pLe2)

/-- Ground specification for the exact precision error-budget identity
    `4 * (2^(k + 1) * 8^(m * n)) = 4^(m * n) * 2^(precision(k, m, n))`. -/
abbrev precisionBudgetSpecForm (k m n : Nat) : NNFForm :=
  .and (.eq (powTerm 2 (k + 1)) (numTerm (factorNat k)))
    (.and (.eq (powTerm 8 (m * n)) (numTerm (8 ^ (m * n))))
      (.and (.eq (powTerm 4 (m * n)) (numTerm (4 ^ (m * n))))
        (.and (.eq (powTerm 2 (precisionNat k m n)) (numTerm (2 ^ (precisionNat k m n))))
          (.eq (.mul (numTerm 4) (.mul (numTerm (factorNat k)) (numTerm (8 ^ (m * n)))))
               (.mul (numTerm (4 ^ (m * n))) (numTerm (2 ^ (precisionNat k m n))))))))

theorem precisionBudgetSpecForm_noShadowing (k m n : Nat) :
    noShadowingNNF [] [] (precisionBudgetSpecForm k m n) = true := rfl

/-- **Certified Ground Error-Budget Equality (`certEvalPrecisionBudgetEq`):**
    Builds a literal `CertRW` of `4 * (factor(k) * 8^(m * n)) = unit(m, n, precision(k, m, n))`! -/
def certEvalPrecisionBudgetEq (k m n : Nat) :
    CertRW [precisionBudgetSpecForm k m n] :=
  let pF := certEvalPow2 (k + 1)
  let p8 := certEvalPow 8 (m * n)
  let p4 := certEvalPow 4 (m * n)
  let pP := certEvalPow2 (precisionNat k m n)
  let pL1 : CertRW [.eq (.mul (numTerm 4) (.mul (numTerm (factorNat k)) (numTerm (8 ^ (m * n)))))
                        (.mul (numTerm 4) (numTerm (factorNat k * 8 ^ (m * n))))] :=
    certMulCongRightApply (numTerm 4) (certEvalMul (factorNat k) (8 ^ (m * n)))
  let pL2 := certEvalMul 4 (factorNat k * 8 ^ (m * n))
  let pL := certEqTransApply pL1 pL2
  let pR := certEvalMul (4 ^ (m * n)) (2 ^ (precisionNat k m n))
  let pR' : CertRW [.eq (numTerm (4 * (factorNat k * 8 ^ (m * n))))
                        (.mul (numTerm (4 ^ (m * n))) (numTerm (2 ^ (precisionNat k m n))))] :=
    certCast (by rw [unitNat_eq_four_mul_factor_mul_eight_pow k m n]; rfl) (certEqSymmApply pR)
  let pEq := certEqTransApply pL pR'
  certAndIntro rfl rfl noShadowSeq_nil pF
    (certAndIntro rfl rfl noShadowSeq_nil p8
      (certAndIntro rfl rfl noShadowSeq_nil p4
        (certAndIntro rfl rfl noShadowSeq_nil pP pEq)))

/-- Ground specification for `strict_sum` / `small` (`spectral_wild_test.py:56-63`):
    `2^(k+1) = F ∧ 4^(m*n) * 2^p = U ∧ F * pos < U + F * neg`. -/
abbrev strictSumWitnessSpecForm (k m n p pos neg : Nat) : NNFForm :=
  .and (.eq (powTerm 2 (k + 1)) (numTerm (factorNat k)))
    (.and (.eq (powTerm 4 (m * n)) (numTerm (4 ^ (m * n))))
      (.and (.eq (powTerm 2 p) (numTerm (2 ^ p)))
        (.and (.eq (.mul (numTerm (4 ^ (m * n))) (numTerm (2 ^ p))) (numTerm (unitNat m n p)))
              (ltWitnessForm (factorNat k * pos) (unitNat m n p + factorNat k * neg)))))

theorem strictSumWitnessSpecForm_noShadowing (k m n p pos neg : Nat) :
    noShadowingNNF [] [] (strictSumWitnessSpecForm k m n p pos neg) = true := rfl

/-- **Certified Ground Strict-Sum Witness (`certEvalStrictSumWitness`):**
    For ANY `(k, m, n, p, pos, neg)` satisfying `strictCmpNat (factorNat k) (unitNat m n p) pos neg`,
    computably certifies `strictSumWitnessSpecForm` in `TargetCalculus.RWProof`! -/
def certEvalStrictSumWitness (k m n p pos neg : Nat)
    (h : strictCmpNat (factorNat k) (unitNat m n p) pos neg) :
    CertRW [strictSumWitnessSpecForm k m n p pos neg] :=
  let pF := certEvalPow2 (k + 1)
  let p4 := certEvalPow 4 (m * n)
  let pP := certEvalPow2 p
  let pU := certEvalMul (4 ^ (m * n)) (2 ^ p)
  let pLt := certEvalLt (factorNat k * pos) (unitNat m n p + factorNat k * neg) h
  certAndIntro rfl rfl noShadowSeq_nil pF
    (certAndIntro rfl rfl noShadowSeq_nil p4
      (certAndIntro rfl rfl noShadowSeq_nil pP
        (certAndIntro rfl rfl noShadowSeq_nil pU pLt)))

/-- Ground specification for arbitrary-base literal finite-word read `digit(x, base, i)`
    (covering BOTH `digit(w, 2*n+1, j)` at `spectral_wild_test.py:51` AND the inner
    `digit(payload, 2^d, w)` of `component(tape, w)` at `energy_grid.py:19`):
    `powTerm base i = base^i ∧ divModSpecForm x (base^i) (x / base^i) (x % base^i) ∧
     divModSpecForm (x / base^i) base ((x / base^i) / base) (digitNat x base i)`. -/
abbrev baseDigitReadSpecForm (x base i : Nat) : NNFForm :=
  .and (.eq (powTerm base i) (numTerm (base ^ i)))
    (.and (divModSpecForm x (base ^ i) (x / base ^ i) (x % base ^ i))
          (divModSpecForm (x / base ^ i) base ((x / base ^ i) / base) (digitNat x base i)))

theorem baseDigitReadSpecForm_noShadowing (x base i : Nat) :
    noShadowingNNF [] [] (baseDigitReadSpecForm x base i) = true := rfl

/-- **Certified Ground Base-`B` Finite-Word Digit Read (`certEvalBaseDigitRead`):**
    For ANY `x`, `base > 0`, and coordinate `i`, builds a literal `CertRW` certifying
    `digitNat x base i` via two Euclidean div-mod witnesses! -/
def certEvalBaseDigitRead (x base i : Nat) (hb : 0 < base) :
    CertRW [baseDigitReadSpecForm x base i] :=
  let pPow := certEvalPow base i
  let pDiv1 := certEvalDivMod x (base ^ i) (pow_pos_nat base i hb)
  let pDiv2 := certEvalDivMod (x / base ^ i) base hb
  certAndIntro rfl rfl noShadowSeq_nil pPow
    (certAndIntro rfl rfl noShadowSeq_nil pDiv1 pDiv2)

/-- Ground specification for packed-tape finite-word read `component(tapeHeader d payload, w)`
    (`energy_grid.py:18-19`, `spectral_wild_test.py:53, 80`):
    `powTerm 2 d = 2^d ∧ tape = 2^d * (2 * payload + 1) ∧ baseDigitReadSpecForm payload (2^d) w`. -/
abbrev tapeComponentReadSpecForm (d payload w : Nat) : NNFForm :=
  .and (.eq (powTerm 2 d) (numTerm (2 ^ d)))
    (.and (.eq (numTerm (tapeHeader d payload))
               (.mul (numTerm (2 ^ d)) (.succ (.mul (numTerm 2) (numTerm payload)))))
          (baseDigitReadSpecForm payload (2 ^ d) w))

theorem tapeComponentReadSpecForm_noShadowing (d payload w : Nat) :
    noShadowingNNF [] [] (tapeComponentReadSpecForm d payload w) = true := rfl

/-- **Certified Ground Packed-Tape `component(tape, w)` Read (`certEvalTapeComponentRead`):**
    For ANY `(d, payload, w)`, builds a literal `CertRW` unpacking `tapeHeader d payload`
    and certifying the exact base-`2^d` word extraction `componentNat (tapeHeader d payload) w`! -/
def certEvalTapeComponentRead (d payload w : Nat) :
    CertRW [tapeComponentReadSpecForm d payload w] :=
  let p2d := certEvalPow2 d
  let p2p : CertRW [.eq (.succ (.mul (numTerm 2) (numTerm payload)))
                        (numTerm (2 * payload + 1))] :=
    certSuccCongApply (certEvalMul 2 payload)
  let pH1 : CertRW [.eq (.mul (numTerm (2 ^ d)) (.succ (.mul (numTerm 2) (numTerm payload))))
                        (.mul (numTerm (2 ^ d)) (numTerm (2 * payload + 1)))] :=
    certMulCongRightApply (numTerm (2 ^ d)) p2p
  let pH2 : CertRW [.eq (.mul (numTerm (2 ^ d)) (numTerm (2 * payload + 1)))
                        (numTerm (tapeHeader d payload))] :=
    certEvalMul (2 ^ d) (2 * payload + 1)
  let pHdr := certEqSymmApply (certEqTransApply pH1 pH2)
  let pRead := certEvalBaseDigitRead payload (2 ^ d) w (pow2_pos_r2 d)
  certAndIntro rfl rfl noShadowSeq_nil p2d
    (certAndIntro rfl rfl noShadowSeq_nil pHdr pRead)

/-! ### 3B. Concrete Live Kernel Benchmarks (`all_r2_c6_spectral_wild_benchmarks_certified`) -/

/-- Benchmark 1: `precision(3, 1, 8) = 14` (`check_spectral_wild_test.py:61-63`). -/
def bench_precision_3_1_8 : CertRW [precisionScheduleSpecForm 3 1 8] :=
  certEvalPrecisionSchedule 3 1 8

/-- Benchmark 2: Exact precision error-budget identity at `(k=0, m=1, n=1)`: `4 * (2 * 8) = 4 * 16 = 64`. -/
def bench_precision_budget_0_1_1 : CertRW [precisionBudgetSpecForm 0 1 1] :=
  certEvalPrecisionBudgetEq 0 1 1

/-- Benchmark 3: Positive strict-sum pass (`k=0, m=1, n=1, p=4`, `pos=31, neg=0`: `2 * 31 = 62 < 64`). -/
def bench_strict_sum_pass_0_1_1_4 : CertRW [strictSumWitnessSpecForm 0 1 1 4 31 0] :=
  certEvalStrictSumWitness 0 1 1 4 31 0 (by decide)

/-- Benchmark 4: Negative zigzag entry strict-sum pass (`k=0, m=1, n=1, p=4`, `v = -1`: `pos=0, neg=1`). -/
def bench_strict_sum_neg_0_1_1_4 : CertRW [strictSumWitnessSpecForm 0 1 1 4 0 1] :=
  certEvalStrictSumWitness 0 1 1 4 0 1 (by decide)

/-- Benchmark 5: Base-`(2n+1)` finite-word read `digit(14, 3, 1) = 1` (`n = 1, base = 3, j = 1`). -/
def bench_word_digit_base3_14_1 : CertRW [baseDigitReadSpecForm 14 3 1] :=
  certEvalBaseDigitRead 14 3 1 (by decide)

/-- Benchmark 6: Packed-tape `component(220, 1) = 2` (`d = 2, payload = 27, tape = 4 * 55 = 220`). -/
def bench_tape_component_d2_27_1 : CertRW [tapeComponentReadSpecForm 2 27 1] :=
  certEvalTapeComponentRead 2 27 1

/-- **Unified Certification Theorem (`all_r2_c6_spectral_wild_benchmarks_certified`):**
    Certifies `checkDomain`, `noShadowingNNF = true`, and `< tower 5` across the master 8-law
    universal R2 C6 reader certificate AND all 6 concrete ground benchmarks! -/
theorem all_r2_c6_spectral_wild_benchmarks_certified :
    checkDomain certR2C6SpectralWildReaderFull.1 ∧
    noShadowingNNF [] [] r2C6SpectralWildReaderFullForm = true ∧
    rwLen certR2C6SpectralWildReaderFull.1 < tower 5 ∧
    checkDomain bench_precision_3_1_8.1 ∧
    checkDomain bench_precision_budget_0_1_1.1 ∧
    checkDomain bench_strict_sum_pass_0_1_1_4.1 ∧
    checkDomain bench_strict_sum_neg_0_1_1_4.1 ∧
    checkDomain bench_word_digit_base3_14_1.1 ∧
    checkDomain bench_tape_component_d2_27_1.1 :=
  ⟨certR2C6SpectralWildReaderFull.2,
   r2C6SpectralWildReaderFullForm_noShadowing,
   certR2C6SpectralWildReaderFull_rwLen_lt_tower_5,
   bench_precision_3_1_8.2,
   bench_precision_budget_0_1_1.2,
   bench_strict_sum_pass_0_1_1_4.2,
   bench_strict_sum_neg_0_1_1_4.2,
   bench_word_digit_base3_14_1.2,
   bench_tape_component_d2_27_1.2⟩

end ProtocolC.R2C6SpectralWildTestReaderRW
