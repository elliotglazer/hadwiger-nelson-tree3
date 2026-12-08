import ProtocolC.GodelBetaFunctionAndCRT
import ProtocolC.TargetIFormula
import ProtocolC.CutEliminationComplexity

/-!
# Protocol C (`PC-EXP-CODING`): Constructive β-Function Arithmetization of Exponential, Factorial, Horner & Tower Recurrences

Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{GodelBetaFunctionAndCRT, TargetIFormula,
CutEliminationComplexity}` only — zero Mathlib, zero `Classical.choice`, zero custom axioms,
zero hardcoded paths).

Formally and constructively proves (`#print axioms ⊆ {propext, Quot.sound}`):
1. **General Primitive-Recursive Sequence Recurrence Template (`iterBetaRel`)**:
   - For any step function `f : Nat → Nat → Nat` and initial value `init : Nat`,
     `iterBetaRel f init n y ↔ Nat.rec init f n = y` (`iterBetaRel_iff`, `iterBetaRel_sound`,
     `iterBetaRel_complete`, `iterBetaRel_complete_explicit`, `iterBetaRel_functional`,
     `iterBetaRel_witness_bounds`).
   - Explicit upper bound `prodModuli_le_pow : prodModuli len d ≤ (1 + len * d) ^ len`.
2. **`β`-Function Arithmetization of Exponentiation (`expBetaRel b e y`)**:
   - `expBetaRel_iff_pow : expBetaRel b e y ↔ b ^ e = y` with explicit witness ceiling bounds
     (`expBetaRel_witness_bounds`), direct bridge to `TargetIFormula.powerTable`
     (`powerTable_implies_expBetaRel`), and canonical target instances
     `(4 * h) ^ (10 * m ^ 4)` and `5 ^ n`.
3. **`β`-Function Arithmetization of Factorial, Tower, Iterated Exp & Horner Evaluation**:
   - `factBetaRel_iff_fact : factBetaRel n y ↔ fact n = y`
   - `towerBetaRel_iff_tower : towerBetaRel k y ↔ tower k = y`
   - Pure-`β` arithmetic tower `towerBetaRelPure` (zero `^` primitive; every step uses `expBetaRel 2`)
     with `towerBetaRelPure_iff_tower : towerBetaRelPure k y ↔ tower k = y`
   - `iterExpBetaRel_iff_iterExp : iterExpBetaRel r x y ↔ iterExp r x = y`
   - `hornerBetaRel_iff_eval : hornerBetaRel coeffs x y ↔ hornerEval coeffs x = y`
     and polynomial expansion lemmas (`hornerEval_append_singleton`, `hornerEval_quadratic`).
4. **Zero-Axiom Concrete Kernel Witnesses (`by rfl`)**:
   - Exact `betaRel` / `godelBeta` witnesses for `2^5 = 32`, `5^3 = 125`, `4! = 24`,
     `tower 3 = 16`, and Horner `2*4^2 + 3*4 + 5 = 49`.
-/

namespace ProtocolC.ExponentialGraphAndBetaCoding

open ProtocolC.TargetCalculus
open ProtocolC.GodelBetaFunctionAndCRT
open ProtocolC.CalculusConversion
open ProtocolC.CutEliminationComplexity

/-! ## Section 1: General Primitive-Recursive Sequence Recurrence Template (`iterBetaRel`) -/

/-- Exact `TargetIFormula.betaRel` in `(c, d, index, value)` argument order. -/
abbrev betaDecode (c d i v : Nat) : Prop :=
  TargetCalculus.betaRel i v c d

/-- Explicit trace list `[Nat.rec init f 0, Nat.rec init f 1, ..., Nat.rec init f n]` of length `n + 1`. -/
def iterSeq (f : Nat → Nat → Nat) (init n : Nat) : List Nat :=
  (List.range (n + 1)).map (fun k => Nat.rec init f k)

theorem iterSeq_length (f : Nat → Nat → Nat) (init n : Nat) :
    (iterSeq f init n).length = n + 1 := by
  simp only [iterSeq, List.length_map, List.length_range]

theorem iterSeq_getElem (f : Nat → Nat → Nat) (init n : Nat) {k : Nat}
    (hk : k < (iterSeq f init n).length) :
    (iterSeq f init n)[k] = Nat.rec init f k := by
  simp only [iterSeq, List.getElem_map, List.getElem_range]

/-- Unquantified `β`-function witness predicate for `n` steps of `Nat.rec init f` with fixed `(c, d)`. -/
def iterBetaWitness (f : Nat → Nat → Nat) (init n y c d : Nat) : Prop :=
  betaDecode c d 0 init ∧
  (∀ i : Nat, i < n →
    ∃ v : Nat, betaDecode c d i v ∧ betaDecode c d (i + 1) (f i v)) ∧
  betaDecode c d n y

/-- General `β`-function arithmetization of primitive-recursive iteration `Nat.rec init f n = y`. -/
def iterBetaRel (f : Nat → Nat → Nat) (init n y : Nat) : Prop :=
  ∃ c d : Nat, iterBetaWitness f init n y c d

/-- Soundness of fixed-witness `iterBetaWitness` for every intermediate index `k ≤ n`. -/
theorem iterBetaWitness_eval_all {f : Nat → Nat → Nat} {init n y c d : Nat}
    (hw : iterBetaWitness f init n y c d) :
    ∀ k : Nat, k ≤ n → betaDecode c d k (Nat.rec init f k) := by
  rcases hw with ⟨h0, hstep, _⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact h0
  | succ k ih =>
    intro hk
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    have hprev : betaDecode c d k (Nat.rec init f k) := ih (Nat.le_of_lt hk_lt)
    rcases hstep k hk_lt with ⟨v, hv, hv_next⟩
    have heq : v = Nat.rec init f k := targetIFormula_betaRel_functional hv hprev
    rw [heq] at hv_next
    exact hv_next

/-- **Soundness of `iterBetaRel`**: any `β`-witness forces `Nat.rec init f n = y`. -/
theorem iterBetaRel_sound {f : Nat → Nat → Nat} {init n y : Nat}
    (h : iterBetaRel f init n y) : Nat.rec init f n = y := by
  rcases h with ⟨c, d, hw⟩
  have hn : betaDecode c d n (Nat.rec init f n) := iterBetaWitness_eval_all hw n (Nat.le_refl n)
  exact targetIFormula_betaRel_functional hn hw.2.2

/-- **Explicit Constructive Completeness of `iterBetaRel`**:
    `(godelCode (iterSeq f init n), godelStride (iterSeq f init n))` witnesses `iterBetaWitness`
    with exact bound `c < prodModuli (n + 1) d`. -/
theorem iterBetaRel_complete_explicit (f : Nat → Nat → Nat) (init n : Nat) :
    let s := iterSeq f init n
    iterBetaWitness f init n (Nat.rec init f n) (godelCode s) (godelStride s) ∧
    godelCode s < prodModuli (n + 1) (godelStride s) := by
  let s := iterSeq f init n
  have hcode := godel_beta_coding_explicit s
  have hlen : s.length = n + 1 := iterSeq_length f init n
  have hbeta : ∀ k : Nat, k ≤ n → betaDecode (godelCode s) (godelStride s) k (Nat.rec init f k) := by
    intro k hk
    have hk_lt : k < s.length := by rw [hlen]; exact Nat.lt_succ_of_le hk
    have hdec := hcode.1 k hk_lt
    have hget : s[k]'hk_lt = Nat.rec init f k := iterSeq_getElem f init n hk_lt
    rw [hget] at hdec
    exact (godelBeta_iff_targetIFormula_betaRel _ _ _ _).mp hdec
  refine ⟨⟨hbeta 0 (Nat.zero_le n), ?_, hbeta n (Nat.le_refl n)⟩, ?_⟩
  · intro i hi
    exact ⟨Nat.rec init f i, hbeta i (Nat.le_of_lt hi), hbeta (i + 1) (Nat.succ_le_of_lt hi)⟩
  · have hlt := hcode.2
    rw [hlen] at hlt
    exact hlt

/-- **Completeness of `iterBetaRel`**. -/
theorem iterBetaRel_complete {f : Nat → Nat → Nat} {init n y : Nat}
    (heq : Nat.rec init f n = y) : iterBetaRel f init n y := by
  subst heq
  let s := iterSeq f init n
  exact ⟨godelCode s, godelStride s, (iterBetaRel_complete_explicit f init n).1⟩

/-- **General Primitive-Recursive Recurrence Equivalence (`iterBetaRel_iff`)**:
    `iterBetaRel f init n y ↔ Nat.rec init f n = y`. -/
theorem iterBetaRel_iff (f : Nat → Nat → Nat) (init n y : Nat) :
    iterBetaRel f init n y ↔ Nat.rec init f n = y :=
  ⟨iterBetaRel_sound, iterBetaRel_complete⟩

/-- Functionality of `iterBetaRel`. -/
theorem iterBetaRel_functional {f : Nat → Nat → Nat} {init n y₁ y₂ : Nat}
    (h1 : iterBetaRel f init n y₁) (h2 : iterBetaRel f init n y₂) : y₁ = y₂ :=
  (iterBetaRel_sound h1).symm.trans (iterBetaRel_sound h2)

/-- Elementary closed-form upper bound on `prodModuli len d`:
    `∏_{i=0}^{len-1} (1 + (i + 1) * d) ≤ (1 + len * d) ^ len`. -/
private theorem listProd_le_pow {ms : List Nat} {B : Nat}
    (h : ∀ m ∈ ms, m ≤ B) : listProd ms ≤ B ^ ms.length := by
  induction ms with
  | nil => exact Nat.le_refl 1
  | cons m rest ih =>
    have hm : m ≤ B := h m (List.Mem.head rest)
    have hr : listProd rest ≤ B ^ rest.length := ih (fun x hx => h x (List.Mem.tail m hx))
    have hmul : m * listProd rest ≤ B * B ^ rest.length := Nat.mul_le_mul hm hr
    have hpow : B * B ^ rest.length = B ^ (rest.length + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hmul
    exact hmul

theorem prodModuli_le_pow (len d : Nat) :
    prodModuli len d ≤ (1 + len * d) ^ len := by
  unfold prodModuli
  have hlen : ((List.range len).map (godelModulus d)).length = len := by
    simp only [List.length_map, List.length_range]
  have hle : listProd ((List.range len).map (godelModulus d)) ≤
      (1 + len * d) ^ ((List.range len).map (godelModulus d)).length := by
    apply listProd_le_pow
    intro m hm
    rcases List.mem_map.mp hm with ⟨i, hi, rfl⟩
    have hi_lt : i < len := List.mem_range.mp hi
    unfold godelModulus
    have hmul : (i + 1) * d ≤ len * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hi_lt)
    exact Nat.add_le_add_left hmul 1
  rw [hlen] at hle
  exact hle

/-- **General Witness Ceiling Bounds (`iterBetaRel_witness_bounds`)**:
    For every `f, init, n`, there exist explicit `(c, d)` witnessing `iterBetaWitness` with
    `d = fact (max (n + 1) (listMax (iterSeq f init n)))` and
    `c < prodModuli (n + 1) d ≤ (1 + (n + 1) * d) ^ (n + 1)`. -/
theorem iterBetaRel_witness_bounds (f : Nat → Nat → Nat) (init n : Nat) :
    ∃ c d : Nat,
      iterBetaWitness f init n (Nat.rec init f n) c d ∧
      d = fact (max (n + 1) (listMax (iterSeq f init n))) ∧
      c < prodModuli (n + 1) d ∧
      c < (1 + (n + 1) * d) ^ (n + 1) := by
  let s := iterSeq f init n
  have hex := iterBetaRel_complete_explicit f init n
  refine ⟨godelCode s, godelStride s, hex.1, ?_, hex.2,
    Nat.lt_of_lt_of_le hex.2 (prodModuli_le_pow (n + 1) (godelStride s))⟩
  unfold godelStride
  rw [iterSeq_length]

/-- Monotonicity of `fact`: `a ≤ b → fact a ≤ fact b`. -/
theorem fact_mono {a b : Nat} (h : a ≤ b) : fact a ≤ fact b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have h1 : 1 * fact m ≤ (m + 1) * fact m := Nat.mul_le_mul_right (fact m) (Nat.succ_pos m)
    rw [Nat.one_mul] at h1
    exact Nat.le_trans ih h1

/-- Upper bound on `listMax` whenever every element is `≤ M`. -/
theorem listMax_le_of_forall {xs : List Nat} {M : Nat} (h : ∀ x ∈ xs, x ≤ M) :
    listMax xs ≤ M := by
  induction xs with
  | nil => exact Nat.zero_le M
  | cons x rest ih =>
    have hx : x ≤ M := h x (List.Mem.head rest)
    have hr : listMax rest ≤ M := ih (fun y hy => h y (List.Mem.tail x hy))
    unfold listMax
    exact Nat.max_le.mpr ⟨hx, hr⟩

/-! ## Section 2: `β`-Function Arithmetization of Exponentiation (`expBetaRel`) -/

/-- Exact `β`-function arithmetization of exponentiation `b ^ e = y`:
    `∃ c d, β(c, d, 0) = 1 ∧ (∀ i < e, ∃ v, β(c, d, i) = v ∧ β(c, d, i + 1) = v * b) ∧ β(c, d, e) = y`. -/
def expBetaRel (b e y : Nat) : Prop :=
  ∃ c d : Nat,
    betaDecode c d 0 1 ∧
    (∀ i : Nat, i < e →
      ∃ v : Nat, betaDecode c d i v ∧ betaDecode c d (i + 1) (v * b)) ∧
    betaDecode c d e y

private theorem iterNat_exp_eq_pow (b e : Nat) :
    Nat.rec 1 (fun _ v => v * b) e = b ^ e := by
  induction e with
  | zero => rfl
  | succ k ih =>
    change Nat.rec 1 (fun _ v => v * b) k * b = b ^ (k + 1)
    rw [ih, Nat.pow_succ]

theorem expBetaRel_eq_iterBetaRel (b e y : Nat) :
    expBetaRel b e y ↔ iterBetaRel (fun _ v => v * b) 1 e y :=
  Iff.rfl

/-- **Exact Equivalence for Exponentiation (`expBetaRel_iff_pow`)**:
    `expBetaRel b e y ↔ b ^ e = y`. -/
theorem expBetaRel_iff_pow (b e y : Nat) :
    expBetaRel b e y ↔ b ^ e = y := by
  rw [expBetaRel_eq_iterBetaRel, iterBetaRel_iff, iterNat_exp_eq_pow]

theorem expBetaRel_sound {b e y : Nat} (h : expBetaRel b e y) : b ^ e = y :=
  (expBetaRel_iff_pow b e y).mp h

theorem expBetaRel_complete (b e : Nat) : expBetaRel b e (b ^ e) :=
  (expBetaRel_iff_pow b e (b ^ e)).mpr rfl

theorem expBetaRel_functional {b e y₁ y₂ : Nat}
    (h1 : expBetaRel b e y₁) (h2 : expBetaRel b e y₂) : y₁ = y₂ :=
  (expBetaRel_sound h1).symm.trans (expBetaRel_sound h2)

/-- Explicit ceiling bound on all entries in the exponentiation trace `[1, b, ..., b^e]`. -/
theorem pow_le_max_one_pow (b k e : Nat) (hke : k ≤ e) : b ^ k ≤ max 1 (b ^ e) := by
  cases b with
  | zero =>
    cases k with
    | zero => exact Nat.le_max_left 1 (0 ^ e)
    | succ k' =>
      have hz : 0 ^ (k' + 1) = 0 := by rw [Nat.pow_succ, Nat.mul_zero]
      rw [hz]
      exact Nat.zero_le _
  | succ b' =>
    have hpow : (b' + 1) ^ k ≤ (b' + 1) ^ e := Nat.pow_le_pow_right (Nat.succ_pos b') hke
    exact Nat.le_trans hpow (Nat.le_max_right 1 _)

/-- **Explicit Witness Ceiling Bounds for Exponentiation (`expBetaRel_witness_bounds`)**:
    Constructs `(c, d)` witnessing `b ^ e` with
    `d ≤ fact (max (e + 1) (max 1 (b ^ e)))` and `c < prodModuli (e + 1) d ≤ (1 + (e + 1) * d) ^ (e + 1)`. -/
theorem expBetaRel_witness_bounds (b e : Nat) :
    ∃ c d : Nat,
      iterBetaWitness (fun _ v => v * b) 1 e (b ^ e) c d ∧
      d ≤ fact (max (e + 1) (max 1 (b ^ e))) ∧
      c < prodModuli (e + 1) d ∧
      c < (1 + (e + 1) * d) ^ (e + 1) := by
  rcases iterBetaRel_witness_bounds (fun _ v => v * b) 1 e with ⟨c, d, hw, hd, hc1, hc2⟩
  rw [iterNat_exp_eq_pow] at hw
  have hmax : listMax (iterSeq (fun _ v => v * b) 1 e) ≤ max 1 (b ^ e) := by
    apply listMax_le_of_forall
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    have hke : k ≤ e := Nat.le_of_lt_succ (List.mem_range.mp hk)
    rw [iterNat_exp_eq_pow]
    exact pow_le_max_one_pow b k e hke
  have hd_le : d ≤ fact (max (e + 1) (max 1 (b ^ e))) := by
    rw [hd]
    exact fact_mono (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hmax (Nat.le_max_right _ _)⟩)
  exact ⟨c, d, hw, hd_le, hc1, hc2⟩

/-- **Direct Bridge from `TargetIFormula.powerTable` to `expBetaRel`**:
    Every `(u, e, b, c, d)` satisfying `TargetCalculus.powerTable u e b c d` decodes `b ^ e`
    at index `e` and witnesses `expBetaRel b e (b ^ e)`. -/
theorem powerTable_implies_expBetaRel {u e b c d : Nat}
    (hpt : TargetCalculus.powerTable u e b c d) :
    betaDecode c d e (b ^ e) ∧ expBetaRel b e (b ^ e) := by
  rcases hpt with ⟨h0, hstep⟩
  have hstep' : ∀ i : Nat, i < e →
      ∃ v : Nat, betaDecode c d i v ∧ betaDecode c d (i + 1) (v * b) := by
    intro i hi
    rcases hstep i hi with ⟨v, _, hbi, hbi1⟩
    rw [Nat.mul_comm] at hbi1
    exact ⟨v, hbi, hbi1⟩
  have haux : ∀ k : Nat, k ≤ e → betaDecode c d k (b ^ k) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have hk_lt : k < e := Nat.lt_of_succ_le hk
      have hprev := ih (Nat.le_of_lt hk_lt)
      rcases hstep' k hk_lt with ⟨v, hv, hv_next⟩
      have heq : v = b ^ k := targetIFormula_betaRel_functional hv hprev
      rw [heq] at hv_next
      exact hv_next
  have he := haux e (Nat.le_refl e)
  exact ⟨he, ⟨c, d, h0, hstep', he⟩⟩

/-- Canonical `TargetIFormula` exponential instance #1: `(4 * h) ^ (10 * m ^ 4)`. -/
theorem targetIFormula_exp_4h_10m4 (h m : Nat) :
    expBetaRel (4 * h) (10 * m ^ 4) ((4 * h) ^ (10 * m ^ 4)) :=
  expBetaRel_complete (4 * h) (10 * m ^ 4)

/-- Canonical `TargetIFormula` exponential instance #2: `5 ^ n`. -/
theorem targetIFormula_exp_5_n (n : Nat) :
    expBetaRel 5 n (5 ^ n) :=
  expBetaRel_complete 5 n

/-! ## Section 3: `β`-Function Arithmetization of Factorial, Tower, Iterated Exp & Horner -/

/-- Exact `β`-function arithmetization of factorial `n! = y`:
    `∃ c d, β(c, d, 0) = 1 ∧ (∀ i < n, ∃ v, β(c, d, i) = v ∧ β(c, d, i + 1) = (i + 1) * v) ∧ β(c, d, n) = y`. -/
def factBetaRel (n y : Nat) : Prop :=
  iterBetaRel (fun i v => (i + 1) * v) 1 n y

private theorem iterNat_fact_eq (n : Nat) :
    Nat.rec 1 (fun i v => (i + 1) * v) n = fact n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (k + 1) * Nat.rec 1 (fun i v => (i + 1) * v) k = (k + 1) * fact k
    rw [ih]

/-- **Exact Equivalence for Factorial (`factBetaRel_iff_fact`)**:
    `factBetaRel n y ↔ fact n = y`. -/
theorem factBetaRel_iff_fact (n y : Nat) :
    factBetaRel n y ↔ fact n = y := by
  unfold factBetaRel
  rw [iterBetaRel_iff, iterNat_fact_eq]

theorem factBetaRel_witness_bounds (n : Nat) :
    ∃ c d : Nat,
      iterBetaWitness (fun i v => (i + 1) * v) 1 n (fact n) c d ∧
      d ≤ fact (max (n + 1) (fact n)) ∧
      c < prodModuli (n + 1) d := by
  rcases iterBetaRel_witness_bounds (fun i v => (i + 1) * v) 1 n with ⟨c, d, hw, hd, hc1, _⟩
  rw [iterNat_fact_eq] at hw
  have hmax : listMax (iterSeq (fun i v => (i + 1) * v) 1 n) ≤ fact n := by
    apply listMax_le_of_forall
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    have hkn : k ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hk)
    rw [iterNat_fact_eq]
    exact fact_mono hkn
  have hd_le : d ≤ fact (max (n + 1) (fact n)) := by
    rw [hd]
    exact fact_mono (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hmax (Nat.le_max_right _ _)⟩)
  exact ⟨c, d, hw, hd_le, hc1⟩

/-- `β`-function arithmetization of the base-2 exponential tower `tower k = y`. -/
def towerBetaRel (k y : Nat) : Prop :=
  iterBetaRel (fun _ v => 2 ^ v) 1 k y

private theorem iterNat_tower_eq (k : Nat) :
    Nat.rec 1 (fun _ v => 2 ^ v) k = tower k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change 2 ^ Nat.rec 1 (fun _ v => 2 ^ v) m = 2 ^ tower m
    rw [ih]

/-- **Exact Equivalence for Tower (`towerBetaRel_iff_tower`)**:
    `towerBetaRel k y ↔ tower k = y`. -/
theorem towerBetaRel_iff_tower (k y : Nat) :
    towerBetaRel k y ↔ tower k = y := by
  unfold towerBetaRel
  rw [iterBetaRel_iff, iterNat_tower_eq]

/-- **Pure-`β` Arithmetic Tower Relation (`towerBetaRelPure`)**:
    Eliminates the `^` primitive completely — every step `w = 2 ^ v` is itself arithmetized via
    `expBetaRel 2 v w`, using ONLY `betaRel`, `+`, and `*`! -/
def towerBetaRelPure (k y : Nat) : Prop :=
  ∃ c d : Nat,
    betaDecode c d 0 1 ∧
    (∀ i : Nat, i < k →
      ∃ v w : Nat, betaDecode c d i v ∧ expBetaRel 2 v w ∧ betaDecode c d (i + 1) w) ∧
    betaDecode c d k y

/-- **Exact Equivalence for Pure-`β` Tower (`towerBetaRelPure_iff_tower`)**:
    `towerBetaRelPure k y ↔ tower k = y`. -/
theorem towerBetaRelPure_iff_tower (k y : Nat) :
    towerBetaRelPure k y ↔ tower k = y := by
  rw [← towerBetaRel_iff_tower]
  unfold towerBetaRelPure towerBetaRel iterBetaRel iterBetaWitness
  constructor
  · rintro ⟨c, d, h0, hstep, hk⟩
    refine ⟨c, d, h0, ?_, hk⟩
    intro i hi
    rcases hstep i hi with ⟨v, w, hbi, hexp, hbi1⟩
    have hw : 2 ^ v = w := expBetaRel_sound hexp
    rw [← hw] at hbi1
    exact ⟨v, hbi, hbi1⟩
  · rintro ⟨c, d, h0, hstep, hk⟩
    refine ⟨c, d, h0, ?_, hk⟩
    intro i hi
    rcases hstep i hi with ⟨v, hbi, hbi1⟩
    exact ⟨v, 2 ^ v, hbi, expBetaRel_complete 2 v, hbi1⟩

/-- `β`-function arithmetization of `CutEliminationComplexity.iterExp r x = y`. -/
def iterExpBetaRel (r x y : Nat) : Prop :=
  iterBetaRel (fun _ v => 2 ^ v) x r y

private theorem iterNat_iterExp_eq (r x : Nat) :
    Nat.rec x (fun _ v => 2 ^ v) r = iterExp r x := by
  induction r with
  | zero => rfl
  | succ m ih =>
    change 2 ^ Nat.rec x (fun _ v => 2 ^ v) m = 2 ^ iterExp m x
    rw [ih]

/-- **Exact Equivalence for `CutEliminationComplexity.iterExp` (`iterExpBetaRel_iff_iterExp`)**:
    `iterExpBetaRel r x y ↔ iterExp r x = y`. -/
theorem iterExpBetaRel_iff_iterExp (r x y : Nat) :
    iterExpBetaRel r x y ↔ iterExp r x = y := by
  unfold iterExpBetaRel
  rw [iterBetaRel_iff, iterNat_iterExp_eq]

/-! ### Horner Polynomial Evaluation (`hornerEval` & `hornerBetaRel`) -/

/-- Single Horner recurrence step: `acc ↦ acc * x + coeffs.getD i 0`. -/
def hornerStep (coeffs : List Nat) (x i acc : Nat) : Nat :=
  acc * x + coeffs.getD i 0

/-- Exact Horner polynomial evaluator on top-degree-first coefficient list `coeffs` at `x`:
    `hornerEval [a, b, c] x = ((0 * x + a) * x + b) * x + c = a * x^2 + b * x + c`. -/
def hornerEval (coeffs : List Nat) (x : Nat) : Nat :=
  Nat.rec 0 (hornerStep coeffs x) coeffs.length

theorem hornerEval_nil (x : Nat) : hornerEval [] x = 0 := rfl

theorem hornerEval_singleton (a x : Nat) : hornerEval [a] x = a := by
  change 0 * x + a = a
  rw [Nat.zero_mul, Nat.zero_add]

theorem hornerEval_quadratic (a b c x : Nat) :
    hornerEval [a, b, c] x = a * x * x + b * x + c := by
  change ((0 * x + a) * x + b) * x + c = a * x * x + b * x + c
  rw [Nat.zero_mul, Nat.zero_add, Nat.add_mul]

private theorem iterNat_horner_prefix (cs : List Nat) (a x : Nat) :
    ∀ k : Nat, k ≤ cs.length →
      (Nat.rec 0 (hornerStep (cs ++ [a]) x) k : Nat) =
      (Nat.rec 0 (hornerStep cs x) k : Nat) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hk_lt : k < cs.length := Nat.lt_of_succ_le hk
    have hprev := ih (Nat.le_of_lt hk_lt)
    change hornerStep (cs ++ [a]) x k (Nat.rec 0 (hornerStep (cs ++ [a]) x) k) =
      hornerStep cs x k (Nat.rec 0 (hornerStep cs x) k)
    rw [hprev]
    unfold hornerStep
    have hget : (cs ++ [a]).getD k 0 = cs.getD k 0 := by
      simp only [List.getD, List.getElem?_append_left hk_lt]
    rw [hget]

/-- Exact append-step law for Horner evaluation:
    `hornerEval (cs ++ [a]) x = hornerEval cs x * x + a`. -/
theorem hornerEval_append_singleton (cs : List Nat) (a x : Nat) :
    hornerEval (cs ++ [a]) x = hornerEval cs x * x + a := by
  unfold hornerEval
  have hlen : (cs ++ [a]).length = cs.length + 1 := by
    simp only [List.length_append, List.length_singleton]
  rw [hlen]
  change hornerStep (cs ++ [a]) x cs.length (Nat.rec 0 (hornerStep (cs ++ [a]) x) cs.length) =
    Nat.rec 0 (hornerStep cs x) cs.length * x + a
  rw [iterNat_horner_prefix cs a x cs.length (Nat.le_refl _)]
  unfold hornerStep
  have hget : (cs ++ [a]).getD cs.length 0 = a := by
    have h1 : (cs ++ [a])[cs.length]? = some a := by
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem?_cons_zero]
    simp only [List.getD, h1, Option.getD_some]
  rw [hget]

/-- Exact `β`-function arithmetization of Horner polynomial evaluation on `coeffs` at `x`:
    `∃ c d, β(c, d, 0) = 0 ∧ (∀ i < coeffs.length, ∃ v, β(c, d, i) = v ∧ β(c, d, i + 1) = v * x + coeffs[i]) ∧ β(c, d, coeffs.length) = y`. -/
def hornerBetaRel (coeffs : List Nat) (x y : Nat) : Prop :=
  ∃ c d : Nat,
    betaDecode c d 0 0 ∧
    (∀ i : Nat, (hi : i < coeffs.length) →
      ∃ v : Nat, betaDecode c d i v ∧ betaDecode c d (i + 1) (v * x + coeffs[i])) ∧
    betaDecode c d coeffs.length y

private theorem getD_eq_getElem {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    xs.getD i 0 = xs[i] := by
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **Exact Equivalence for Horner Polynomial Evaluation (`hornerBetaRel_iff_eval`)**:
    `hornerBetaRel coeffs x y ↔ hornerEval coeffs x = y`. -/
theorem hornerBetaRel_iff_eval (coeffs : List Nat) (x y : Nat) :
    hornerBetaRel coeffs x y ↔ hornerEval coeffs x = y := by
  have hrel : hornerBetaRel coeffs x y ↔ iterBetaRel (hornerStep coeffs x) 0 coeffs.length y := by
    unfold hornerBetaRel iterBetaRel iterBetaWitness hornerStep
    constructor
    · rintro ⟨c, d, h0, hstep, hlast⟩
      refine ⟨c, d, h0, ?_, hlast⟩
      intro i hi
      rcases hstep i hi with ⟨v, hv, hv1⟩
      rw [getD_eq_getElem hi]
      exact ⟨v, hv, hv1⟩
    · rintro ⟨c, d, h0, hstep, hlast⟩
      refine ⟨c, d, h0, ?_, hlast⟩
      intro i hi
      rcases hstep i hi with ⟨v, hv, hv1⟩
      rw [getD_eq_getElem hi] at hv1
      exact ⟨v, hv, hv1⟩
  rw [hrel, iterBetaRel_iff]
  rfl

theorem hornerBetaRel_witness_bounds (coeffs : List Nat) (x : Nat) :
    ∃ c d : Nat,
      iterBetaWitness (hornerStep coeffs x) 0 coeffs.length (hornerEval coeffs x) c d ∧
      c < prodModuli (coeffs.length + 1) d ∧
      c < (1 + (coeffs.length + 1) * d) ^ (coeffs.length + 1) := by
  rcases iterBetaRel_witness_bounds (hornerStep coeffs x) 0 coeffs.length with ⟨c, d, hw, _, hc1, hc2⟩
  exact ⟨c, d, hw, hc1, hc2⟩

/-! ## Section 4: Zero-Axiom Concrete Kernel Witnesses (`by rfl`) & Master Certificate -/

/-- Helper building the CRT code for a trace `s` under an explicit stride `d`. -/
def betaCodeWithStride (s : List Nat) (d : Nat) : Nat :=
  crtList (s.zip ((List.range s.length).map (godelModulus d)))

/-- Concrete witness for `2^5 = 32` (`trace = [1, 2, 4, 8, 16, 32]`, stride `d = 60`). -/
def witness_exp_2_5_c : Nat := betaCodeWithStride [1, 2, 4, 8, 16, 32] 60

theorem witness_exp_2_5_decode :
    (List.range 6).map (godelBeta witness_exp_2_5_c 60) = [1, 2, 4, 8, 16, 32] := rfl

theorem witness_exp_2_5_final :
    godelBeta witness_exp_2_5_c 60 5 = 32 := rfl

/-- Concrete witness for `5^3 = 125` (`trace = [1, 5, 25, 125]`, stride `d = 126`). -/
def witness_exp_5_3_c : Nat := betaCodeWithStride [1, 5, 25, 125] 126

theorem witness_exp_5_3_decode :
    (List.range 4).map (godelBeta witness_exp_5_3_c 126) = [1, 5, 25, 125] := rfl

theorem witness_exp_5_3_final :
    godelBeta witness_exp_5_3_c 126 3 = 125 := rfl

/-- Concrete witness for `4! = 24` (`trace = [1, 1, 2, 6, 24]`, canonical stride `d = 4! = 24`). -/
def witness_fact_4_c : Nat := betaCodeWithStride [1, 1, 2, 6, 24] 24

theorem witness_fact_4_decode :
    (List.range 5).map (godelBeta witness_fact_4_c 24) = [1, 1, 2, 6, 24] := rfl

theorem witness_fact_4_final :
    godelBeta witness_fact_4_c 24 4 = 24 := rfl

/-- Concrete witness for `tower 3 = 16` (`trace = [1, 2, 4, 16]`, stride `d = 18`). -/
def witness_tower_3_c : Nat := betaCodeWithStride [1, 2, 4, 16] 18

theorem witness_tower_3_decode :
    (List.range 4).map (godelBeta witness_tower_3_c 18) = [1, 2, 4, 16] := rfl

theorem witness_tower_3_final :
    godelBeta witness_tower_3_c 18 3 = 16 := rfl

/-- Concrete witness for Horner polynomial `2 * 4^2 + 3 * 4 + 5 = 49` (`trace = [0, 2, 11, 49]`, stride `54`). -/
def witness_horner_c : Nat := betaCodeWithStride [0, 2, 11, 49] 54

theorem witness_horner_decode :
    (List.range 4).map (godelBeta witness_horner_c 54) = [0, 2, 11, 49] := rfl

theorem witness_horner_final :
    godelBeta witness_horner_c 54 3 = 49 := rfl

/-- Concrete relational witness certifications (`expBetaRel`, `factBetaRel`, `towerBetaRel`, `hornerBetaRel`). -/
theorem witness_expBetaRel_2_5 : expBetaRel 2 5 32 :=
  (expBetaRel_iff_pow 2 5 32).mpr rfl

theorem witness_expBetaRel_5_3 : expBetaRel 5 3 125 :=
  (expBetaRel_iff_pow 5 3 125).mpr rfl

theorem witness_factBetaRel_4 : factBetaRel 4 24 :=
  (factBetaRel_iff_fact 4 24).mpr rfl

theorem witness_towerBetaRel_3 : towerBetaRel 3 16 :=
  (towerBetaRel_iff_tower 3 16).mpr rfl

theorem witness_towerBetaRelPure_3 : towerBetaRelPure 3 16 :=
  (towerBetaRelPure_iff_tower 3 16).mpr rfl

theorem witness_hornerBetaRel_235_4 : hornerBetaRel [2, 3, 5] 4 49 :=
  (hornerBetaRel_iff_eval [2, 3, 5] 4 49).mpr rfl

/-- **Master `PC-EXP-CODING` Constructive Certificate**:
    Simultaneously packages general primitive-recursive `β`-recurrence equivalence (`iterBetaRel_iff`),
    `expBetaRel_iff_pow`, `factBetaRel_iff_fact`, `towerBetaRel_iff_tower`, pure-`β`
    `towerBetaRelPure_iff_tower`, `iterExpBetaRel_iff_iterExp`, `hornerBetaRel_iff_eval`,
    and the `TargetIFormula.powerTable` bridge — 100% constructively (`0` `Classical.choice`). -/
theorem pc_exp_coding_master :
    (∀ (f : Nat → Nat → Nat) (init n y : Nat), iterBetaRel f init n y ↔ Nat.rec init f n = y) ∧
    (∀ b e y : Nat, expBetaRel b e y ↔ b ^ e = y) ∧
    (∀ n y : Nat, factBetaRel n y ↔ fact n = y) ∧
    (∀ k y : Nat, towerBetaRel k y ↔ tower k = y) ∧
    (∀ k y : Nat, towerBetaRelPure k y ↔ tower k = y) ∧
    (∀ r x y : Nat, iterExpBetaRel r x y ↔ iterExp r x = y) ∧
    (∀ (coeffs : List Nat) (x y : Nat), hornerBetaRel coeffs x y ↔ hornerEval coeffs x = y) ∧
    (∀ u e b c d : Nat, TargetCalculus.powerTable u e b c d →
      betaDecode c d e (b ^ e) ∧ expBetaRel b e (b ^ e)) :=
  ⟨iterBetaRel_iff,
   expBetaRel_iff_pow,
   factBetaRel_iff_fact,
   towerBetaRel_iff_tower,
   towerBetaRelPure_iff_tower,
   iterExpBetaRel_iff_iterExp,
   hornerBetaRel_iff_eval,
   fun _ _ _ _ _ hpt => powerTable_implies_expBetaRel hpt⟩

end ProtocolC.ExponentialGraphAndBetaCoding
