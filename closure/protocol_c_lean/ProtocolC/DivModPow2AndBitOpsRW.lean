/-
  Protocol C — Agent `PC-DIVMOD-POW2-RW`: Constructive, Literal `checkDomain`-Certified
  `TargetCalculus.RWProof` Euclidean DivMod, Powers of 2 & 5, Bit/Base-5 Extraction &
  Word-Distinctness Library
  ======================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.PrimitiveRecursiveEvalRW` ONLY —
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Extends `ProtocolC.PrimitiveRecursiveEvalRW` with literal `checkDomain`-certified
  `TargetCalculus.RWProof` combinators (`CertRW`) and explicit constructive `rwLen`
  polynomial upper bounds (ZERO proxy cost) for the exact arithmetic primitives used in
  `I_sat_arith`, R2 binary-word reading, and E11 base-5 raster-word unpacking:

  1. **Euclidean Division & Remainder (`certEvalDivMod`, `certEvalDivModRight`):**
     - `certEvalDivMod a b hb`: `⊢ numTerm a = numTerm b * numTerm (a / b) + numTerm (a % b) ∧
       ∃ v0, numTerm (a % b) + S(v0) = numTerm b`, proved `rwLen ≤ 10000 * (a + b + 1)^3`!
     - `certEvalDivModRight a b hb`: `⊢ numTerm a = numTerm (a / b) * numTerm b + numTerm (a % b) ∧
       ∃ v0, numTerm (a % b) + S(v0) = numTerm b`, proved `rwLen ≤ 10000 * (a + b + 1)^3`!

  2. **Iterative Powers of `base`, `2^k`, & `5^k` (`certEvalPow`, `certEvalPow2`, `certEvalPow5`):**
     - `powTerm base k`: left-associated iterative product `((1 * base) * ...) * base`
     - `certEvalPow base k`: `⊢ powTerm base k = numTerm (base ^ k)` with explicit bound
       `rwLen ≤ 7000 * (k + 1)^2 * (base ^ k + base + 1) * (base ^ k + 1) * (base + 2)`,
       specialized to `certEvalPow2 k` (`2^k`) and `certEvalPow5 k` (`5^k`)!

  3. **Bit Extraction, Base-5 Digit Extraction, & Word-Mismatch Witnesses:**
     - `certEvalBit x i`: certifies `powTerm 2 i = numTerm (2^i)` ∧
       `x = (x / 2^i) * 2^i + (x % 2^i) ∧ (x % 2^i) < 2^i` ∧
       `(x / 2^i) = 2 * ((x / 2^i) / 2) + bitAt x i ∧ bitAt x i < 2`!
     - `certEvalDigit5 c i`: certifies `powTerm 5 i = numTerm (5^i)` ∧
       `c = 5^i * (c / 5^i) + (c % 5^i) ∧ (c % 5^i) < 5^i` ∧
       `(c / 5^i) = 5 * ((c / 5^i) / 5) + digit5At c i ∧ digit5At c i < 5`!
     - `certBitDistinct x y i h`: certifies BOTH bit extractions + bit inequality
       `numTerm (bitAt x i) ≠ numTerm (bitAt y i)` + word inequality `numTerm x ≠ numTerm y`!
     - `certDigit5Distinct c1 c2 i h`: base-5 digit-mismatch + word-distinctness witness!

  4. **Concrete Live `#eval rwLen` Benchmarks (`all_divmod_bit_benchmarks_certified`):**
     - `divMod 29 5 = (5, 4)`, `pow2 4 = 16`, `pow5 3 = 125`, `bit 13 2 = 1`,
       `digit5 2930 3 = 3`, `bitDistinct 13 9 2` — all `checkDomain = true`!
-/
import ProtocolC.PrimitiveRecursiveEvalRW

namespace ProtocolC.DivModPow2AndBitOpsRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PrimitiveRecursiveEvalRW

/-! ## Part 1: Literal `CertRW` Euclidean Division & Remainder (`certEvalDivMod`, `certEvalDivModRight`) -/

/-- Euclidean division specification (divisor-left):
    `numTerm a = numTerm b * numTerm q + numTerm r ∧ r < b`. -/
abbrev divModSpecForm (a b q r : Nat) : NNFForm :=
  .and (.eq (numTerm a) (.add (.mul (numTerm b) (numTerm q)) (numTerm r)))
       (ltWitnessForm r b)

/-- Euclidean division specification (quotient-left):
    `numTerm a = numTerm q * numTerm b + numTerm r ∧ r < b`. -/
abbrev divModRightSpecForm (a b q r : Nat) : NNFForm :=
  .and (.eq (numTerm a) (.add (.mul (numTerm q) (numTerm b)) (numTerm r)))
       (ltWitnessForm r b)

theorem divModSpecForm_noShadowing (a b q r : Nat) :
    noShadowingNNF [] [] (divModSpecForm a b q r) = true := rfl

theorem divModRightSpecForm_noShadowing (a b q r : Nat) :
    noShadowingNNF [] [] (divModRightSpecForm a b q r) = true := rfl

private theorem div_mul_add_mod_eq (a b : Nat) : b * (a / b) + a % b = a :=
  Nat.div_add_mod a b

private theorem mul_div_add_mod_eq (a b : Nat) : (a / b) * b + a % b = a := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod a b

/-- **Certified Euclidean Division & Remainder (`certEvalDivMod`)**:
    For ANY `a : Nat` and `b > 0`, computably builds a `checkDomain`-certified `RWProof` of
    `numTerm a = numTerm b * numTerm (a / b) + numTerm (a % b) ∧ (a % b) < b`! -/
def certEvalDivMod (a b : Nat) (hb : 0 < b) :
    CertRW [divModSpecForm a b (a / b) (a % b)] :=
  let q := a / b
  let r := a % b
  let pMul : CertRW [.eq (.mul (numTerm b) (numTerm q)) (numTerm (b * q))] :=
    certEvalMul b q
  let pLift : CertRW [.eq (.add (.mul (numTerm b) (numTerm q)) (numTerm r))
                          (.add (numTerm (b * q)) (numTerm r))] :=
    certMP (A := .eq (.mul (numTerm b) (numTerm q)) (numTerm (b * q))) rfl rfl
      (certAddCongLeft (.mul (numTerm b) (numTerm q)) (numTerm (b * q)) (numTerm r)) pMul
  let pAdd : CertRW [.eq (.add (numTerm (b * q)) (numTerm r)) (numTerm (b * q + r))] :=
    certEvalAdd (b * q) r
  let pRhsEq : CertRW [.eq (.add (.mul (numTerm b) (numTerm q)) (numTerm r)) (numTerm a)] :=
    certCast (by rw [div_mul_add_mod_eq a b]) (certEqTransApply pLift pAdd)
  let pEq : CertRW [.eq (numTerm a) (.add (.mul (numTerm b) (numTerm q)) (numTerm r))] :=
    certEqSymmApply pRhsEq
  let pLt : CertRW [ltWitnessForm r b] := certEvalLt r b (Nat.mod_lt a hb)
  certAndIntro rfl rfl noShadowSeq_nil pEq pLt

private theorem mul_le_double (c x y : Nat) (h : x ≤ 2 * y) : c * x ≤ (2 * c) * y := by
  calc c * x ≤ c * (2 * y) := Nat.mul_le_mul_left c h
    _ = (2 * c) * y := by rw [← Nat.mul_assoc, Nat.mul_comm c 2]

private theorem mul3_add4 (c1 c2 c3 c4 x : Nat) :
    c1 * x * x * x + c2 * x * x * x + c3 * x * x * x + c4 * x * x * x =
      (c1 + c2 + c3 + c4) * x * x * x := by
  simp only [Nat.add_mul]

private theorem mul4_add3 (c1 c2 c3 k x y z : Nat) :
    c1 * k * x * y * z + c2 * k * x * y * z + c3 * k * x * y * z =
      (c1 + c2 + c3) * k * x * y * z := by
  simp only [Nat.add_mul]

/-- **Explicit Cubic `rwLen` Upper Bound for `certEvalDivMod`**:
    `rwLen (certEvalDivMod a b hb) ≤ 10000 * (a + b + 1)^3`! -/
theorem certEvalDivMod_rwLen_le (a b : Nat) (hb : 0 < b) :
    rwLen (certEvalDivMod a b hb).1 ≤ 10000 * (a + b + 1) * (a + b + 1) * (a + b + 1) := by
  have hdm : b * (a / b) + a % b = a := Nat.div_add_mod a b
  have hmod : a % b < b := Nat.mod_lt a hb
  have hdiv : a / b ≤ a := Nat.div_le_self a b
  unfold certEvalDivMod
  dsimp only
  rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  unfold certEqSymmApply
  rw [certMP_rwLen, certCast_rwLen]
  have htr := certEqTransApply_rwLen_le
    (certMP (A := .eq (.mul (numTerm b) (numTerm (a / b))) (numTerm (b * (a / b)))) rfl rfl
      (certAddCongLeft (.mul (numTerm b) (numTerm (a / b))) (numTerm (b * (a / b))) (numTerm (a % b)))
      (certEvalMul b (a / b)))
    (certEvalAdd (b * (a / b)) (a % b))
  have hsym := certEqSymm_rwLen_le (.add (.mul (numTerm b) (numTerm (a / b))) (numTerm (a % b))) (numTerm a)
  have hcong := certAddCongLeft_rwLen_le (.mul (numTerm b) (numTerm (a / b))) (numTerm (b * (a / b))) (numTerm (a % b))
  have hmul := certEvalMul_rwLen_le b (a / b)
  have hadd := certEvalAdd_rwLen_le (b * (a / b)) (a % b)
  have hlt := certEvalLt_rwLen_le (a % b) b hmod
  simp only [certMP_rwLen, dualNNF, nnfLen, termLen, termLen_numTerm] at htr hsym hcong ⊢
  have hB_mul : 2600 * (b * (a / b) + b + a / b + 1) * (b + 1) * (a / b + 1) ≤
      5200 * (a + b + 1) * (a + b + 1) * (a + b + 1) := by
    have h1 : 2600 * (b * (a / b) + b + a / b + 1) ≤ 5200 * (a + b + 1) := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) (by omega)
  have hB_add : 1200 * (b * (a / b) + a % b + 1) * (a % b + 1) ≤
      1200 * (a + b + 1) * (a + b + 1) * (a + b + 1) := by
    have h1 : 1200 * (b * (a / b) + a % b + 1) * (a % b + 1) ≤
        1200 * (a + b + 1) * (a + b + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
  have hB_lt : 1300 * (a % b + b + 1) * (b + 1) ≤
      2600 * (a + b + 1) * (a + b + 1) * (a + b + 1) := by
    have h1 : 1300 * (a % b + b + 1) ≤ 2600 * (a + b + 1) :=
      mul_le_double 1300 _ _ (by omega)
    have h2 : 1300 * (a % b + b + 1) * (b + 1) ≤ 2600 * (a + b + 1) * (a + b + 1) :=
      Nat.mul_le_mul h1 (by omega)
    exact Nat.le_trans h2 (Nat.le_mul_of_pos_right _ (by omega))
  have hB_lin : 1000 * (a + b + 1) ≤ 1000 * (a + b + 1) * (a + b + 1) * (a + b + 1) := by
    have h1 : 1000 * (a + b + 1) ≤ 1000 * (a + b + 1) * (a + b + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
  have hSum : 5200 * (a + b + 1) * (a + b + 1) * (a + b + 1) +
      1200 * (a + b + 1) * (a + b + 1) * (a + b + 1) +
      2600 * (a + b + 1) * (a + b + 1) * (a + b + 1) +
      1000 * (a + b + 1) * (a + b + 1) * (a + b + 1) =
      10000 * (a + b + 1) * (a + b + 1) * (a + b + 1) :=
    mul3_add4 5200 1200 2600 1000 (a + b + 1)
  omega

/-- **Quotient-Left Euclidean Division (`certEvalDivModRight`)**:
    Certifies `numTerm a = numTerm (a / b) * numTerm b + numTerm (a % b) ∧ (a % b) < b`
    (matching the `x = (x / 2^i) * 2^i + (x % 2^i)` convention!). -/
def certEvalDivModRight (a b : Nat) (hb : 0 < b) :
    CertRW [divModRightSpecForm a b (a / b) (a % b)] :=
  let q := a / b
  let r := a % b
  let pMul : CertRW [.eq (.mul (numTerm q) (numTerm b)) (numTerm (q * b))] :=
    certEvalMul q b
  let pLift : CertRW [.eq (.add (.mul (numTerm q) (numTerm b)) (numTerm r))
                          (.add (numTerm (q * b)) (numTerm r))] :=
    certMP (A := .eq (.mul (numTerm q) (numTerm b)) (numTerm (q * b))) rfl rfl
      (certAddCongLeft (.mul (numTerm q) (numTerm b)) (numTerm (q * b)) (numTerm r)) pMul
  let pAdd : CertRW [.eq (.add (numTerm (q * b)) (numTerm r)) (numTerm (q * b + r))] :=
    certEvalAdd (q * b) r
  let pRhsEq : CertRW [.eq (.add (.mul (numTerm q) (numTerm b)) (numTerm r)) (numTerm a)] :=
    certCast (by rw [mul_div_add_mod_eq a b]) (certEqTransApply pLift pAdd)
  let pEq : CertRW [.eq (numTerm a) (.add (.mul (numTerm q) (numTerm b)) (numTerm r))] :=
    certEqSymmApply pRhsEq
  let pLt : CertRW [ltWitnessForm r b] := certEvalLt r b (Nat.mod_lt a hb)
  certAndIntro rfl rfl noShadowSeq_nil pEq pLt

theorem certEvalDivModRight_rwLen_le (a b : Nat) (hb : 0 < b) :
    rwLen (certEvalDivModRight a b hb).1 ≤ 10000 * (a + b + 1) * (a + b + 1) * (a + b + 1) := by
  have hdm : (a / b) * b + a % b = a := mul_div_add_mod_eq a b
  have hmod : a % b < b := Nat.mod_lt a hb
  have hdiv : a / b ≤ a := Nat.div_le_self a b
  unfold certEvalDivModRight
  dsimp only
  rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  unfold certEqSymmApply
  rw [certMP_rwLen, certCast_rwLen]
  have htr := certEqTransApply_rwLen_le
    (certMP (A := .eq (.mul (numTerm (a / b)) (numTerm b)) (numTerm ((a / b) * b))) rfl rfl
      (certAddCongLeft (.mul (numTerm (a / b)) (numTerm b)) (numTerm ((a / b) * b)) (numTerm (a % b)))
      (certEvalMul (a / b) b))
    (certEvalAdd ((a / b) * b) (a % b))
  have hsym := certEqSymm_rwLen_le (.add (.mul (numTerm (a / b)) (numTerm b)) (numTerm (a % b))) (numTerm a)
  have hcong := certAddCongLeft_rwLen_le (.mul (numTerm (a / b)) (numTerm b)) (numTerm ((a / b) * b)) (numTerm (a % b))
  have hmul := certEvalMul_rwLen_le (a / b) b
  have hadd := certEvalAdd_rwLen_le ((a / b) * b) (a % b)
  have hlt := certEvalLt_rwLen_le (a % b) b hmod
  simp only [certMP_rwLen, dualNNF, nnfLen, termLen, termLen_numTerm] at htr hsym hcong ⊢
  have hB_mul : 2600 * ((a / b) * b + a / b + b + 1) * (a / b + 1) * (b + 1) ≤
      5200 * (a + b + 1) * (a + b + 1) * (a + b + 1) := by
    have h1 : 2600 * ((a / b) * b + a / b + b + 1) ≤ 5200 * (a + b + 1) := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) (by omega)
  have hB_add : 1200 * ((a / b) * b + a % b + 1) * (a % b + 1) ≤
      1200 * (a + b + 1) * (a + b + 1) * (a + b + 1) := by
    have h1 : 1200 * ((a / b) * b + a % b + 1) * (a % b + 1) ≤
        1200 * (a + b + 1) * (a + b + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
  have hB_lt : 1300 * (a % b + b + 1) * (b + 1) ≤
      2600 * (a + b + 1) * (a + b + 1) * (a + b + 1) := by
    have h1 : 1300 * (a % b + b + 1) ≤ 2600 * (a + b + 1) :=
      mul_le_double 1300 _ _ (by omega)
    have h2 : 1300 * (a % b + b + 1) * (b + 1) ≤ 2600 * (a + b + 1) * (a + b + 1) :=
      Nat.mul_le_mul h1 (by omega)
    exact Nat.le_trans h2 (Nat.le_mul_of_pos_right _ (by omega))
  have hB_lin : 1000 * (a + b + 1) ≤ 1000 * (a + b + 1) * (a + b + 1) * (a + b + 1) := by
    have h1 : 1000 * (a + b + 1) ≤ 1000 * (a + b + 1) * (a + b + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
  have hSum : 5200 * (a + b + 1) * (a + b + 1) * (a + b + 1) +
      1200 * (a + b + 1) * (a + b + 1) * (a + b + 1) +
      2600 * (a + b + 1) * (a + b + 1) * (a + b + 1) +
      1000 * (a + b + 1) * (a + b + 1) * (a + b + 1) =
      10000 * (a + b + 1) * (a + b + 1) * (a + b + 1) :=
    mul3_add4 5200 1200 2600 1000 (a + b + 1)
  omega

/-- Standard-model soundness of `certEvalDivMod`. -/
theorem certEvalDivMod_sound (a b : Nat) (hb : 0 < b) (env : Env) :
    holdsNNF env (divModSpecForm a b (a / b) (a % b)) := by
  have h := rwProof_sound_sequent (certEvalDivMod a b hb).1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

/-! ## Part 2: Literal `CertRW` Iterative Powers (`certEvalPow`, `certEvalPow2`, `certEvalPow5`) -/

/-- Left-associated iterative multiplication term representing `base ^ k`:
    `powTerm base 0 = 1`, `powTerm base (k + 1) = powTerm base k * base`. -/
def powTerm (base : Nat) : Nat → Term
  | 0 => numTerm 1
  | k + 1 => .mul (powTerm base k) (numTerm base)

theorem termLen_powTerm (base : Nat) : (k : Nat) →
    termLen (powTerm base k) = 2 + k * (base + 2)
  | 0 => by simp [powTerm, termLen_numTerm]
  | k + 1 => by
    simp only [powTerm, termLen, termLen_numTerm, termLen_powTerm base k]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **Certified Iterative Power Evaluation (`certEvalPow`)**:
    For ANY `base, k : Nat`, computably constructs a `checkDomain`-certified `RWProof` of
    `powTerm base k = numTerm (base ^ k)`! -/
def certEvalPow (base : Nat) : (k : Nat) →
    CertRW [.eq (powTerm base k) (numTerm (base ^ k))]
  | 0 => certEqRefl (numTerm 1)
  | k + 1 =>
    let pIH : CertRW [.eq (powTerm base k) (numTerm (base ^ k))] := certEvalPow base k
    let pLift : CertRW [.eq (.mul (powTerm base k) (numTerm base))
                            (.mul (numTerm (base ^ k)) (numTerm base))] :=
      certMP (A := .eq (powTerm base k) (numTerm (base ^ k))) rfl rfl
        (certMulCongLeft (powTerm base k) (numTerm (base ^ k)) (numTerm base)) pIH
    let pMul : CertRW [.eq (.mul (numTerm (base ^ k)) (numTerm base))
                           (numTerm (base ^ k * base))] :=
      certEvalMul (base ^ k) base
    certCast (by simp [powTerm, Nat.pow_succ]) (certEqTransApply pLift pMul)

/-- **Exact Constructive `rwLen` Upper Bound for `certEvalPow` (for EVERY `base ≥ 1` and `k`)**:
    `rwLen (certEvalPow base k) ≤ 7000 * (k + 1)^2 * (base ^ k + base + 1) * (base ^ k + 1) * (base + 2)`. -/
theorem certEvalPow_rwLen_le (base : Nat) (hb : 1 ≤ base) (k : Nat) :
    rwLen (certEvalPow base k).1 ≤
      7000 * (k + 1) * (k + 1) * (base ^ k + base + 1) * (base ^ k + 1) * (base + 2) := by
  induction k with
  | zero =>
    change rwLen (certEqRefl (numTerm 1)).1 ≤
      7000 * (0 + 1) * (0 + 1) * (base ^ 0 + base + 1) * (base ^ 0 + 1) * (base + 2)
    rw [certEqRefl_rwLen, termLen_numTerm]
    have hp : base ^ 0 = 1 := rfl
    simp only [hp, Nat.zero_add]
    have h1 : 7000 * 1 * 1 * 2 * 2 * 3 ≤
        7000 * 1 * 1 * (1 + base + 1) * (1 + 1) * (base + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) (by omega)) (by omega)) (by omega)
    omega
  | succ k ih =>
    unfold certEvalPow
    dsimp only
    rw [certCast_rwLen]
    have htr := certEqTransApply_rwLen_le
      (certMP (A := .eq (powTerm base k) (numTerm (base ^ k))) rfl rfl
        (certMulCongLeft (powTerm base k) (numTerm (base ^ k)) (numTerm base))
        (certEvalPow base k))
      (certEvalMul (base ^ k) base)
    have hcong := certMulCongLeft_rwLen_le (powTerm base k) (numTerm (base ^ k)) (numTerm base)
    have hmul := certEvalMul_rwLen_le (base ^ k) base
    simp only [certMP_rwLen, dualNNF, nnfLen, termLen, termLen_numTerm, termLen_powTerm]
      at htr hcong ⊢
    have hpow_pos : 1 ≤ base ^ k := Nat.one_le_pow k base hb
    have hpow_eq : base ^ (k + 1) = base ^ k * base := Nat.pow_succ base k
    have hpow_mono : base ^ k ≤ base ^ (k + 1) := by
      rw [hpow_eq]; exact Nat.le_mul_of_pos_right _ hb
    have hih_mono :
        7000 * (k + 1) * (k + 1) * (base ^ k + base + 1) * (base ^ k + 1) * (base + 2) ≤
        7000 * (k + 1) * (k + 1) * (base ^ (k + 1) + base + 1) * (base ^ (k + 1) + 1) * (base + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
    have hB_mul :
        2600 * (base ^ k * base + base ^ k + base + 1) * (base ^ k + 1) * (base + 1) ≤
        5200 * (k + 1) * (base ^ (k + 1) + base + 1) * (base ^ (k + 1) + 1) * (base + 2) := by
      have h1 : 2600 * (base ^ k * base + base ^ k + base + 1) ≤
          5200 * (base ^ (k + 1) + base + 1) :=
        mul_le_double 2600 _ _ (by omega)
      have h2 : 5200 * (base ^ (k + 1) + base + 1) ≤
          5200 * (k + 1) * (base ^ (k + 1) + base + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 5200 (by omega))
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans h1 h2) (by omega)) (by omega)
    have hB_kterm :
        100 * (k * (base + 2)) ≤
        100 * (k + 1) * (base ^ (k + 1) + base + 1) * (base ^ (k + 1) + 1) * (base + 2) := by
      have h1 : 100 * (k * (base + 2)) ≤ 100 * (k + 1) * (base + 2) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      have h2 : 100 * (k + 1) ≤
          100 * (k + 1) * (base ^ (k + 1) + base + 1) * (base ^ (k + 1) + 1) := by
        have ha : 100 * (k + 1) ≤ 100 * (k + 1) * (base ^ (k + 1) + base + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        exact Nat.le_trans ha (Nat.le_mul_of_pos_right _ (by omega))
      exact Nat.le_trans h1 (Nat.mul_le_mul_right (base + 2) h2)
    have hB_lin :
        1700 * (base ^ (k + 1) + base + 1) ≤
        1700 * (k + 1) * (base ^ (k + 1) + base + 1) * (base ^ (k + 1) + 1) * (base + 2) := by
      have h1 : 1700 * (base ^ (k + 1) + base + 1) ≤
          1700 * (k + 1) * (base ^ (k + 1) + base + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 1700 (by omega))
      have h2 : 1700 * (k + 1) * (base ^ (k + 1) + base + 1) ≤
          1700 * (k + 1) * (base ^ (k + 1) + base + 1) * (base ^ (k + 1) + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_mul_of_pos_right _ (by omega))
    have hK_split :
        7000 * (k + 1) * (k + 1) + 7000 * (k + 1) ≤ 7000 * (k + 1 + 1) * (k + 1 + 1) := by
      have hsq : (k + 1) * (k + 1) + (k + 1) ≤ (k + 1 + 1) * (k + 1 + 1) := by
        simp [Nat.mul_add, Nat.add_mul]; omega
      calc 7000 * (k + 1) * (k + 1) + 7000 * (k + 1)
          = 7000 * ((k + 1) * (k + 1) + (k + 1)) := by
            rw [Nat.mul_assoc, ← Nat.mul_add]
        _ ≤ 7000 * ((k + 1 + 1) * (k + 1 + 1)) := Nat.mul_le_mul_left 7000 hsq
        _ = 7000 * (k + 1 + 1) * (k + 1 + 1) := by rw [Nat.mul_assoc]
    have h7000 :
        5200 * (k + 1) * (base ^ (k + 1) + base + 1) * (base ^ (k + 1) + 1) * (base + 2) +
        100 * (k + 1) * (base ^ (k + 1) + base + 1) * (base ^ (k + 1) + 1) * (base + 2) +
        1700 * (k + 1) * (base ^ (k + 1) + base + 1) * (base ^ (k + 1) + 1) * (base + 2) =
        7000 * (k + 1) * (base ^ (k + 1) + base + 1) * (base ^ (k + 1) + 1) * (base + 2) :=
      mul4_add3 5200 100 1700 (k + 1) (base ^ (k + 1) + base + 1) (base ^ (k + 1) + 1) (base + 2)
    have hfac := Nat.mul_le_mul_right (base + 2)
      (Nat.mul_le_mul_right (base ^ (k + 1) + 1)
        (Nat.mul_le_mul_right (base ^ (k + 1) + base + 1) hK_split))
    simp only [Nat.add_mul] at hfac
    omega

/-- **Certified Powers of 2 (`certEvalPow2`)**: `⊢ powTerm 2 k = numTerm (2 ^ k)`. -/
def certEvalPow2 (k : Nat) : CertRW [.eq (powTerm 2 k) (numTerm (2 ^ k))] :=
  certEvalPow 2 k

theorem certEvalPow2_rwLen_le (k : Nat) :
    rwLen (certEvalPow2 k).1 ≤
      28000 * (k + 1) * (k + 1) * (2 ^ k + 3) * (2 ^ k + 1) := by
  have h := certEvalPow_rwLen_le 2 (by omega) k
  change rwLen (certEvalPow 2 k).1 ≤ _
  have heq : 7000 * (k + 1) * (k + 1) * (2 ^ k + 2 + 1) * (2 ^ k + 1) * (2 + 2) =
      28000 * (k + 1) * (k + 1) * (2 ^ k + 3) * (2 ^ k + 1) := by
    have hmul : 7000 * (k + 1) * (k + 1) * (2 ^ k + 3) * (2 ^ k + 1) * 4 =
        (7000 * 4) * (k + 1) * (k + 1) * (2 ^ k + 3) * (2 ^ k + 1) := by
      simp [Nat.mul_comm, Nat.mul_left_comm]
    exact hmul
  rw [heq] at h
  exact h

/-- **Certified Powers of 5 (`certEvalPow5`)**: `⊢ powTerm 5 k = numTerm (5 ^ k)`. -/
def certEvalPow5 (k : Nat) : CertRW [.eq (powTerm 5 k) (numTerm (5 ^ k))] :=
  certEvalPow 5 k

theorem certEvalPow5_rwLen_le (k : Nat) :
    rwLen (certEvalPow5 k).1 ≤
      49000 * (k + 1) * (k + 1) * (5 ^ k + 6) * (5 ^ k + 1) := by
  have h := certEvalPow_rwLen_le 5 (by omega) k
  change rwLen (certEvalPow 5 k).1 ≤ _
  have heq : 7000 * (k + 1) * (k + 1) * (5 ^ k + 5 + 1) * (5 ^ k + 1) * (5 + 2) =
      49000 * (k + 1) * (k + 1) * (5 ^ k + 6) * (5 ^ k + 1) := by
    have hmul : 7000 * (k + 1) * (k + 1) * (5 ^ k + 6) * (5 ^ k + 1) * 7 =
        (7000 * 7) * (k + 1) * (k + 1) * (5 ^ k + 6) * (5 ^ k + 1) := by
      simp [Nat.mul_comm, Nat.mul_left_comm]
    exact hmul
  rw [heq] at h
  exact h

theorem certEvalPow_sound (base k : Nat) (env : Env) :
    evalTerm env.1 (powTerm base k) = evalTerm env.1 (numTerm (base ^ k)) := by
  have h := rwProof_sound_sequent (certEvalPow base k).1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

/-! ## Part 3: Literal `CertRW` Bit Extraction, Base-5 Digit Extraction & Word-Mismatch Witnesses -/

/-- `i`-th binary bit of `x` (`(x / 2^i) % 2`). -/
def bitAt (x i : Nat) : Nat := (x / 2 ^ i) % 2

/-- `i`-th base-5 digit of `c` (`(c / 5^i) % 5`). -/
def digit5At (c i : Nat) : Nat := (c / 5 ^ i) % 5

/-- Complete bit-extraction specification at bit index `i`:
    `powTerm 2 i = numTerm (2^i)` ∧
    `x = (x / 2^i) * 2^i + (x % 2^i) ∧ (x % 2^i) < 2^i` ∧
    `(x / 2^i) = 2 * ((x / 2^i) / 2) + bitAt x i ∧ bitAt x i < 2`. -/
abbrev bitSpecForm (x i : Nat) : NNFForm :=
  .and (.eq (powTerm 2 i) (numTerm (2 ^ i)))
       (.and (divModRightSpecForm x (2 ^ i) (x / 2 ^ i) (x % 2 ^ i))
             (divModSpecForm (x / 2 ^ i) 2 ((x / 2 ^ i) / 2) (bitAt x i)))

theorem bitSpecForm_noShadowing (x i : Nat) :
    noShadowingNNF [] [] (bitSpecForm x i) = true := rfl

/-- **Certified Binary Bit Extraction (`certEvalBit`)**:
    For ANY `x, i : Nat`, computably constructs a `checkDomain`-certified `RWProof` witnessing
    `2^i`, `x = (x / 2^i) * 2^i + (x % 2^i)`, AND `(x / 2^i) = 2 * q + bitAt x i ∧ bitAt x i < 2`! -/
def certEvalBit (x i : Nat) : CertRW [bitSpecForm x i] :=
  have hpowPos : 0 < 2 ^ i := Nat.pow_pos (by omega)
  let pPow : CertRW [.eq (powTerm 2 i) (numTerm (2 ^ i))] := certEvalPow2 i
  let pSplit : CertRW [divModRightSpecForm x (2 ^ i) (x / 2 ^ i) (x % 2 ^ i)] :=
    certEvalDivModRight x (2 ^ i) hpowPos
  let pBit : CertRW [divModSpecForm (x / 2 ^ i) 2 ((x / 2 ^ i) / 2) (bitAt x i)] :=
    certEvalDivMod (x / 2 ^ i) 2 (by omega)
  let pInner := certAndIntro rfl rfl noShadowSeq_nil pSplit pBit
  certAndIntro rfl rfl noShadowSeq_nil pPow pInner

/-- Complete base-5 digit-extraction specification at position `i`:
    `powTerm 5 i = numTerm (5^i)` ∧
    `c = 5^i * (c / 5^i) + (c % 5^i) ∧ (c % 5^i) < 5^i` ∧
    `(c / 5^i) = 5 * ((c / 5^i) / 5) + digit5At c i ∧ digit5At c i < 5`. -/
abbrev digit5SpecForm (c i : Nat) : NNFForm :=
  .and (.eq (powTerm 5 i) (numTerm (5 ^ i)))
       (.and (divModSpecForm c (5 ^ i) (c / 5 ^ i) (c % 5 ^ i))
             (divModSpecForm (c / 5 ^ i) 5 ((c / 5 ^ i) / 5) (digit5At c i)))

theorem digit5SpecForm_noShadowing (c i : Nat) :
    noShadowingNNF [] [] (digit5SpecForm c i) = true := rfl

/-- **Certified Base-5 Digit Extraction (`certEvalDigit5`)**:
    For ANY `c, i : Nat`, computably constructs a `checkDomain`-certified `RWProof` witnessing
    `5^i`, `c = 5^i * (c / 5^i) + (c % 5^i)`, AND `(c / 5^i) = 5 * q + digit5At c i ∧ digit5At c i < 5`! -/
def certEvalDigit5 (c i : Nat) : CertRW [digit5SpecForm c i] :=
  have hpowPos : 0 < 5 ^ i := Nat.pow_pos (by omega)
  let pPow : CertRW [.eq (powTerm 5 i) (numTerm (5 ^ i))] := certEvalPow5 i
  let pSplit : CertRW [divModSpecForm c (5 ^ i) (c / 5 ^ i) (c % 5 ^ i)] :=
    certEvalDivMod c (5 ^ i) hpowPos
  let pDig : CertRW [divModSpecForm (c / 5 ^ i) 5 ((c / 5 ^ i) / 5) (digit5At c i)] :=
    certEvalDivMod (c / 5 ^ i) 5 (by omega)
  let pInner := certAndIntro rfl rfl noShadowSeq_nil pSplit pDig
  certAndIntro rfl rfl noShadowSeq_nil pPow pInner

/-- Word-distinctness via bit mismatch specification:
    `bitSpecForm x i ∧ bitSpecForm y i ∧ bitAt x i ≠ bitAt y i ∧ x ≠ y`. -/
abbrev bitDistinctSpecForm (x y i : Nat) : NNFForm :=
  .and (bitSpecForm x i)
       (.and (bitSpecForm y i)
             (.and (.neq (numTerm (bitAt x i)) (numTerm (bitAt y i)))
                   (.neq (numTerm x) (numTerm y))))

theorem bitDistinctSpecForm_noShadowing (x y i : Nat) :
    noShadowingNNF [] [] (bitDistinctSpecForm x y i) = true := rfl

/-- **Certified Bit-Mismatch & Word-Distinctness Witness (`certBitDistinct`)**:
    Whenever `bitAt x i ≠ bitAt y i`, computably certifies BOTH full bit extractions, the
    extracted bit inequality, AND the word inequality `numTerm x ≠ numTerm y`! -/
def certBitDistinct (x y i : Nat) (h : bitAt x i ≠ bitAt y i) :
    CertRW [bitDistinctSpecForm x y i] :=
  have hxy : x ≠ y := fun heq => h (heq ▸ rfl)
  let pX := certEvalBit x i
  let pY := certEvalBit y i
  let pBitNe := certNumeralNe (bitAt x i) (bitAt y i) h
  let pWordNe := certNumeralNe x y hxy
  let pNe := certAndIntro rfl rfl noShadowSeq_nil pBitNe pWordNe
  let pRight := certAndIntro rfl rfl noShadowSeq_nil pY pNe
  certAndIntro rfl rfl noShadowSeq_nil pX pRight

theorem certBitDistinct_sound (x y i : Nat) (h : bitAt x i ≠ bitAt y i) (env : Env) :
    holdsNNF env (bitDistinctSpecForm x y i) := by
  have hs := rwProof_sound_sequent (certBitDistinct x y i h).1 env
  rcases hs with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

/-- Base-5 digit-mismatch & coloring-word distinctness specification. -/
abbrev digit5DistinctSpecForm (c1 c2 i : Nat) : NNFForm :=
  .and (digit5SpecForm c1 i)
       (.and (digit5SpecForm c2 i)
             (.and (.neq (numTerm (digit5At c1 i)) (numTerm (digit5At c2 i)))
                   (.neq (numTerm c1) (numTerm c2))))

/-- **Certified Base-5 Digit-Mismatch Witness (`certDigit5Distinct`)**. -/
def certDigit5Distinct (c1 c2 i : Nat) (h : digit5At c1 i ≠ digit5At c2 i) :
    CertRW [digit5DistinctSpecForm c1 c2 i] :=
  have hne : c1 ≠ c2 := fun heq => h (heq ▸ rfl)
  let p1 := certEvalDigit5 c1 i
  let p2 := certEvalDigit5 c2 i
  let pDigNe := certNumeralNe (digit5At c1 i) (digit5At c2 i) h
  let pWordNe := certNumeralNe c1 c2 hne
  let pNe := certAndIntro rfl rfl noShadowSeq_nil pDigNe pWordNe
  let pRight := certAndIntro rfl rfl noShadowSeq_nil p2 pNe
  certAndIntro rfl rfl noShadowSeq_nil p1 pRight

/-! ## Part 4: Concrete Live Kernel Benchmarks (`all_divmod_bit_benchmarks_certified`) -/

/-- Benchmark 1: `divMod 29 5 = (5, 4)`. -/
def bench_divmod_29_5 : CertRW [divModSpecForm 29 5 5 4] :=
  certEvalDivMod 29 5 (by decide)

/-- Benchmark 2: `pow2 4 = 16`. -/
def bench_pow2_4 : CertRW [.eq (powTerm 2 4) (numTerm 16)] :=
  certEvalPow2 4

/-- Benchmark 3: `pow5 3 = 125`. -/
def bench_pow5_3 : CertRW [.eq (powTerm 5 3) (numTerm 125)] :=
  certEvalPow5 3

/-- Benchmark 4: `bit 13 2 = 1` (`13 = 3 * 4 + 1`, `3 = 2 * 1 + 1`, `1 < 2`). -/
def bench_bit_13_2 : CertRW [bitSpecForm 13 2] :=
  certEvalBit 13 2

/-- Benchmark 5: `digit5 2930 3 = 3` (`2930 = 125 * 23 + 55`, `23 = 5 * 4 + 3`, `3 < 5`). -/
def bench_digit5_2930_3 : CertRW [digit5SpecForm 2930 3] :=
  certEvalDigit5 2930 3

/-- Benchmark 6: `bitDistinct 13 9 2` (`bit 13 2 = 1 ≠ 0 = bit 9 2`, `13 ≠ 9`). -/
def bench_bit_distinct_13_9_2 : CertRW [bitDistinctSpecForm 13 9 2] :=
  certBitDistinct 13 9 2 (by decide)

/-- **Unified Certification Theorem (`all_divmod_bit_benchmarks_certified`)**:
    Verifies exact arithmetic values (`29 / 5 = 5`, `29 % 5 = 4`, `2^4 = 16`, `5^3 = 125`,
    `bitAt 13 2 = 1`, `bitAt 9 2 = 0`, `digit5At 2930 3 = 3`) AND certifies `checkDomain = true`
    across ALL 6 literal `TargetCalculus.RWProof` benchmarks! -/
theorem all_divmod_bit_benchmarks_certified :
    29 / 5 = 5 ∧ 29 % 5 = 4 ∧
    2 ^ 4 = 16 ∧ 5 ^ 3 = 125 ∧
    bitAt 13 2 = 1 ∧ bitAt 9 2 = 0 ∧ digit5At 2930 3 = 3 ∧
    checkDomain bench_divmod_29_5.1 ∧
    checkDomain bench_pow2_4.1 ∧
    checkDomain bench_pow5_3.1 ∧
    checkDomain bench_bit_13_2.1 ∧
    checkDomain bench_digit5_2930_3.1 ∧
    checkDomain bench_bit_distinct_13_9_2.1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   bench_divmod_29_5.2, bench_pow2_4.2, bench_pow5_3.2,
   bench_bit_13_2.2, bench_digit5_2930_3.2, bench_bit_distinct_13_9_2.2⟩

end ProtocolC.DivModPow2AndBitOpsRW
