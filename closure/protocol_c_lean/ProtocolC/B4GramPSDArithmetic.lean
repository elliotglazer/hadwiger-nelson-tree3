/-
  ProtocolC/B4GramPSDArithmetic.lean

  Pure-Init Lean 4 (v4.30.0-rc2, ZERO Mathlib, ZERO sorry, ZERO native_decide)
  formalization of the finite weighted integer inner-product, Gram-matrix PSD,
  Cauchy-Schwarz, orthogonality, parallelogram / swap-contraction uniqueness,
  clipping contraction, and exact moment-band arithmetic used across Section 4
  (B4-B6) and `closure/r2_swap_contraction/` (discharging STD-09, STD-13, and
  the finite Gram-PSD / projection / moment-band cores in the Lean kernel).
-/

namespace ProtocolC.B4GramPSDArithmetic

/-! ## 1. Finite Integer Sums over `Fin n` (Pure `Init`) -/

def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Int.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Int.add_mul]

theorem finSum_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem finSum_le_finSum {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem finSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → Int}
    (hnn : ∀ i, 0 ≤ f i) (hz : finSum f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [finSum] at hz
    have h1 : 0 ≤ finSum (fun i : Fin n => f i.castSucc) :=
      finSum_nonneg (fun i => hnn i.castSucc)
    have h2 : 0 ≤ f (Fin.last n) := hnn (Fin.last n)
    have hsum0 : finSum (fun i : Fin n => f i.castSucc) = 0 := by omega
    have hlast0 : f (Fin.last n) = 0 := by omega
    have hprev := ih (fun i => hnn i.castSucc) hsum0
    intro i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast0
    · intro j
      exact hprev j

theorem finSum_comm {m n : Nat} (F : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => F i j)) =
    finSum (fun j => finSum (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => F i.castSucc j)]
    exact (finSum_add (fun j => finSum (fun i : Fin m => F i.castSucc j))
      (fun j => F (Fin.last m) j)).symm

/-! ## 2. Basic Integer Quadratic & Product Helpers -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← h]
    exact Int.mul_nonneg hnx hnx

theorem int_sq_eq_zero_iff (x : Int) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases Int.mul_eq_zero.mp h with
    | inl h0 => exact h0
    | inr h0 => exact h0
  · intro h
    rw [h]
    rfl

theorem int_mul_nonneg_of_pos_mul {a b : Int} (ha : 0 < a) (hab : 0 ≤ a * b) : 0 ≤ b := by
  by_cases hb : 0 ≤ b
  · exact hb
  · have hnb : 0 < -b := by omega
    have hpos : 0 < a * (-b) := Int.mul_pos ha hnb
    rw [Int.mul_neg] at hpos
    omega

theorem int_le_of_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := by omega
    have hdiff : 0 < a - b := by omega
    have hsum : 0 < a + b := by omega
    have hprod : 0 < (a - b) * (a + b) := Int.mul_pos hdiff hsum
    have hexp : (a - b) * (a + b) = a * a - b * b := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
      omega
    omega

theorem int_natAbs_sq (x : Int) : (Int.natAbs x : Int) * (Int.natAbs x : Int) = x * x := by
  cases x with
  | ofNat n => rfl
  | negSucc n =>
    change ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) =
      Int.negSucc n * Int.negSucc n
    have hns : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    rw [hns, Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem int_le_of_natAbs_le {x b : Int} (h : (Int.natAbs x : Int) ≤ b) :
    x ≤ b ∧ -x ≤ b := by
  cases x with
  | ofNat n =>
    have hn : (n : Int) ≤ b := h
    omega
  | negSucc n =>
    have hns : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    have hn : ((n + 1 : Nat) : Int) ≤ b := h
    omega

/-! ## 3. Weighted Integer Inner Product & Gram Matrix PSD (B4 Core) -/

def dot {N : Nat} (w : Fin N → Nat) (u v : Fin N → Int) : Int :=
  finSum fun k => (w k : Int) * u k * v k

def normSq {N : Nat} (w : Fin N → Nat) (u : Fin N → Int) : Int :=
  dot w u u

def vecAdd {N : Nat} (u v : Fin N → Int) : Fin N → Int :=
  fun k => u k + v k

def vecSub {N : Nat} (u v : Fin N → Int) : Fin N → Int :=
  fun k => u k - v k

def vecSmul {N : Nat} (c : Int) (u : Fin N → Int) : Fin N → Int :=
  fun k => c * u k

def linComb {m N : Nat} (c : Fin m → Int) (f : Fin m → Fin N → Int) : Fin N → Int :=
  fun k => finSum fun i => c i * f i k

def gram {m N : Nat} (w : Fin N → Nat) (f : Fin m → Fin N → Int) (i j : Fin m) : Int :=
  dot w (f i) (f j)

def quadForm {m N : Nat} (w : Fin N → Nat) (f : Fin m → Fin N → Int) (c : Fin m → Int) : Int :=
  finSum fun i => finSum fun j => c i * c j * gram w f i j

theorem dot_symm {N : Nat} (w : Fin N → Nat) (u v : Fin N → Int) :
    dot w u v = dot w v u := by
  unfold dot
  apply finSum_congr
  intro k
  rw [Int.mul_assoc, Int.mul_comm (u k) (v k), ← Int.mul_assoc]

theorem dot_zero_left {N : Nat} (w : Fin N → Nat) (v : Fin N → Int) :
    dot w (fun _ => 0) v = 0 := by
  unfold dot
  have h : finSum (fun k => (w k : Int) * 0 * v k) = finSum (fun _ : Fin N => (0 : Int)) := by
    apply finSum_congr
    intro k
    simp
  rw [h, finSum_zero]

theorem dot_zero_right {N : Nat} (w : Fin N → Nat) (u : Fin N → Int) :
    dot w u (fun _ => 0) = 0 := by
  rw [dot_symm, dot_zero_left]

theorem dot_add_left {N : Nat} (w : Fin N → Nat) (u₁ u₂ v : Fin N → Int) :
    dot w (vecAdd u₁ u₂) v = dot w u₁ v + dot w u₂ v := by
  unfold dot vecAdd
  rw [← finSum_add]
  apply finSum_congr
  intro k
  rw [Int.mul_add, Int.add_mul]

theorem dot_add_right {N : Nat} (w : Fin N → Nat) (u v₁ v₂ : Fin N → Int) :
    dot w u (vecAdd v₁ v₂) = dot w u v₁ + dot w u v₂ := by
  rw [dot_symm, dot_add_left, dot_symm w v₁ u, dot_symm w v₂ u]

theorem dot_sub_left {N : Nat} (w : Fin N → Nat) (u₁ u₂ v : Fin N → Int) :
    dot w (vecSub u₁ u₂) v = dot w u₁ v - dot w u₂ v := by
  unfold dot vecSub
  rw [← finSum_sub]
  apply finSum_congr
  intro k
  rw [Int.mul_sub, Int.sub_mul]

theorem dot_sub_right {N : Nat} (w : Fin N → Nat) (u v₁ v₂ : Fin N → Int) :
    dot w u (vecSub v₁ v₂) = dot w u v₁ - dot w u v₂ := by
  rw [dot_symm, dot_sub_left, dot_symm w v₁ u, dot_symm w v₂ u]

theorem dot_smul_left {N : Nat} (w : Fin N → Nat) (c : Int) (u v : Fin N → Int) :
    dot w (vecSmul c u) v = c * dot w u v := by
  unfold dot vecSmul
  rw [← finSum_mul_left]
  apply finSum_congr
  intro k
  calc
    (w k : Int) * (c * u k) * v k
        = ((w k : Int) * c * u k) * v k := by rw [← Int.mul_assoc (w k : Int) c (u k)]
    _ = (c * (w k : Int) * u k) * v k := by rw [Int.mul_comm (w k : Int) c]
    _ = (c * ((w k : Int) * u k)) * v k := by rw [Int.mul_assoc c (w k : Int) (u k)]
    _ = c * ((w k : Int) * u k * v k) := by rw [Int.mul_assoc]

theorem dot_smul_right {N : Nat} (w : Fin N → Nat) (c : Int) (u v : Fin N → Int) :
    dot w u (vecSmul c v) = c * dot w u v := by
  rw [dot_symm, dot_smul_left, dot_symm]

theorem normSq_nonneg {N : Nat} (w : Fin N → Nat) (u : Fin N → Int) :
    0 ≤ dot w u u := by
  unfold dot
  apply finSum_nonneg
  intro k
  rw [Int.mul_assoc]
  exact Int.mul_nonneg (Int.natCast_nonneg (w k)) (int_sq_nonneg (u k))

theorem normSq_eq_zero_iff {N : Nat} (w : Fin N → Nat) (u : Fin N → Int) :
    dot w u u = 0 ↔ ∀ k, 0 < w k → u k = 0 := by
  constructor
  · intro hz k hwk
    have hnn : ∀ j : Fin N, 0 ≤ (w j : Int) * u j * u j := by
      intro j
      rw [Int.mul_assoc]
      exact Int.mul_nonneg (Int.natCast_nonneg (w j)) (int_sq_nonneg (u j))
    have hk : (w k : Int) * u k * u k = 0 := finSum_eq_zero_of_nonneg hnn hz k
    rw [Int.mul_assoc] at hk
    cases Int.mul_eq_zero.mp hk with
    | inl hw0 =>
      omega
    | inr hsq0 =>
      exact (int_sq_eq_zero_iff (u k)).mp hsq0
  · intro hall
    unfold dot
    have h : finSum (fun k => (w k : Int) * u k * u k) = finSum (fun _ : Fin N => (0 : Int)) := by
      apply finSum_congr
      intro k
      by_cases hwk : 0 < w k
      · rw [hall k hwk]; simp
      · have hw0 : w k = 0 := by omega
        rw [hw0]; simp
    rw [h, finSum_zero]

theorem gram_symm {m N : Nat} (w : Fin N → Nat) (f : Fin m → Fin N → Int) (i j : Fin m) :
    gram w f i j = gram w f j i :=
  dot_symm w (f i) (f j)

theorem gram_quadratic_form_eq_norm_sq {m N : Nat}
    (w : Fin N → Nat) (f : Fin m → Fin N → Int) (c : Fin m → Int) :
    quadForm w f c = dot w (linComb c f) (linComb c f) := by
  unfold quadForm gram dot linComb
  -- Expand c i * c j * finSum_k (w k * f i k * f j k) into triple sum and swap to outer k
  have h1 :
      finSum (fun i => finSum (fun j => c i * c j * finSum (fun k => (w k : Int) * f i k * f j k))) =
      finSum (fun i => finSum (fun k => finSum (fun j => c i * c j * ((w k : Int) * f i k * f j k)))) := by
    apply finSum_congr
    intro i
    rw [← finSum_comm]
    apply finSum_congr
    intro j
    exact (finSum_mul_left (c i * c j) (fun k => (w k : Int) * f i k * f j k)).symm
  rw [h1, finSum_comm]
  apply finSum_congr
  intro k
  have h2 :
      finSum (fun i => finSum (fun j => c i * c j * ((w k : Int) * f i k * f j k))) =
      finSum (fun i => ((w k : Int) * (c i * f i k)) * finSum (fun j => c j * f j k)) := by
    apply finSum_congr
    intro i
    rw [← finSum_mul_left]
    apply finSum_congr
    intro j
    have ha : c i * c j * ((w k : Int) * f i k * f j k) =
        ((w k : Int) * (c i * f i k)) * (c j * f j k) := by
      calc
        c i * c j * ((w k : Int) * f i k * f j k)
            = c i * (c j * ((w k : Int) * f i k * f j k)) := by rw [Int.mul_assoc]
        _ = c i * (((w k : Int) * f i k) * (c j * f j k)) := by
              congr 1
              calc
                c j * ((w k : Int) * f i k * f j k)
                    = ((w k : Int) * f i k * f j k) * c j := by rw [Int.mul_comm]
                _ = ((w k : Int) * f i k) * (f j k * c j) := by rw [Int.mul_assoc]
                _ = ((w k : Int) * f i k) * (c j * f j k) := by rw [Int.mul_comm (f j k) (c j)]
        _ = (c i * ((w k : Int) * f i k)) * (c j * f j k) := by rw [← Int.mul_assoc]
        _ = ((w k : Int) * (c i * f i k)) * (c j * f j k) := by
              congr 1
              rw [← Int.mul_assoc, Int.mul_comm (c i) (w k : Int), Int.mul_assoc]
    exact ha
  rw [h2, finSum_mul_right, finSum_mul_left]

/-- **B4 Gram Matrix Positive Semidefiniteness:** Every finite weighted integer Gram quadratic
    form is nonnegative. -/
theorem gram_psd {m N : Nat}
    (w : Fin N → Nat) (f : Fin m → Fin N → Int) (c : Fin m → Int) :
    0 ≤ quadForm w f c := by
  rw [gram_quadratic_form_eq_norm_sq]
  exact normSq_nonneg w (linComb c f)

/-- **B4 Split-Sum Gram Certificate (`tree3_packing_gram`):** Exact identity and nonnegativity
    of the split positive/negative quadratic sum `∑ w_k (p_k^2 + q_k^2) ≥ ∑ w_k (2 p_k q_k)`. -/
theorem b4_split_gram_identity {N : Nat} (w : Fin N → Nat) (p q : Fin N → Int) :
    finSum (fun k => (w k : Int) * (p k * p k + q k * q k)) -
      finSum (fun k => (w k : Int) * (2 * p k * q k)) =
    dot w (vecSub p q) (vecSub p q) := by
  unfold dot vecSub
  rw [← finSum_sub]
  apply finSum_congr
  intro k
  have hsq : (p k - q k) * (p k - q k) = p k * p k + q k * q k - 2 * p k * q k := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (q k) (p k), Int.mul_assoc 2 (p k) (q k)]
    omega
  rw [Int.mul_assoc (w k : Int) (p k - q k) (p k - q k), hsq, Int.mul_sub]

theorem b4_split_gram_nonneg {N : Nat} (w : Fin N → Nat) (p q : Fin N → Int) :
    finSum (fun k => (w k : Int) * (2 * p k * q k)) ≤
      finSum (fun k => (w k : Int) * (p k * p k + q k * q k)) := by
  have h := b4_split_gram_identity w p q
  have hnn := normSq_nonneg w (vecSub p q)
  omega

/-! ## 4. Weighted Integer Cauchy-Schwarz & 2x2 Gram Determinant Nonnegativity (STD-09) -/

theorem cauchy_discriminant_identity {N : Nat} (w : Fin N → Nat) (u v : Fin N → Int) :
    let a := dot w u u
    let b := dot w u v
    let d := dot w v v
    dot w (vecSub (vecSmul d u) (vecSmul b v)) (vecSub (vecSmul d u) (vecSmul b v)) =
      d * (a * d - b * b) := by
  intro a b d
  rw [dot_sub_left, dot_sub_right, dot_sub_right]
  rw [dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right,
      dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right]
  rw [dot_symm w v u]
  change d * (d * a) - d * (b * b) - (b * (d * b) - b * (b * d)) = d * (a * d - b * b)
  have h1 : b * (d * b) = b * (b * d) := by rw [Int.mul_comm d b]
  have h2 : d * (d * a) = d * (a * d) := by rw [Int.mul_comm d a]
  rw [h1, h2, Int.mul_sub]
  omega

/-- **Weighted Integer Cauchy-Schwarz (`STD-09`):** Zero-division proof via quadratic
    discriminant identity. -/
theorem weighted_cauchy_schwarz {N : Nat} (w : Fin N → Nat) (u v : Fin N → Int) :
    dot w u v * dot w u v ≤ dot w u u * dot w v v := by
  by_cases hd0 : dot w v v = 0
  · have hv0 : ∀ k, 0 < w k → v k = 0 := (normSq_eq_zero_iff w v).mp hd0
    have huv0 : dot w u v = 0 := by
      unfold dot
      have h : finSum (fun k => (w k : Int) * u k * v k) = finSum (fun _ : Fin N => (0 : Int)) := by
        apply finSum_congr
        intro k
        by_cases hwk : 0 < w k
        · rw [hv0 k hwk]; simp
        · have hw0 : w k = 0 := by omega
          rw [hw0]; simp
      rw [h, finSum_zero]
    rw [huv0, hd0]
    simp
  · have hdnn : 0 ≤ dot w v v := normSq_nonneg w v
    have hdpos : 0 < dot w v v := by omega
    have hdisc := cauchy_discriminant_identity w u v
    have hnn := normSq_nonneg w (vecSub (vecSmul (dot w v v) u) (vecSmul (dot w u v) v))
    rw [hdisc] at hnn
    have hge : 0 ≤ dot w u u * dot w v v - dot w u v * dot w u v :=
      int_mul_nonneg_of_pos_mul hdpos hnn
    omega

/-- **2x2 Principal Minor / Gram Determinant Nonnegativity:** `0 ≤ G_{ii} G_{jj} - G_{ij}^2`. -/
theorem gram_det2_nonneg {m N : Nat} (w : Fin N → Nat) (f : Fin m → Fin N → Int) (i j : Fin m) :
    0 ≤ gram w f i i * gram w f j j - gram w f i j * gram w f i j := by
  have h := weighted_cauchy_schwarz w (f i) (f j)
  unfold gram
  omega

/-- **Cleared-Denominator Weighted Triangle Inequality:** If `||u||^2 ≤ A^2` and `||v||^2 ≤ B^2`
    with `0 ≤ A, 0 ≤ B`, then `||u + v||^2 ≤ (A + B)^2`. -/
theorem weighted_triangle_sq {N : Nat} (w : Fin N → Nat) (u v : Fin N → Int)
    {A B : Int} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : dot w u u ≤ A * A) (hv : dot w v v ≤ B * B) :
    dot w (vecAdd u v) (vecAdd u v) ≤ (A + B) * (A + B) := by
  have hcs := weighted_cauchy_schwarz w u v
  have hab_sq : dot w u v * dot w u v ≤ (A * B) * (A * B) := by
    have h1 : dot w u u * dot w v v ≤ (A * A) * (B * B) := by
      have h1a : dot w u u * dot w v v ≤ (A * A) * dot w v v :=
        Int.mul_le_mul_of_nonneg_right hu (normSq_nonneg w v)
      have h1b : (A * A) * dot w v v ≤ (A * A) * (B * B) :=
        Int.mul_le_mul_of_nonneg_left hv (int_sq_nonneg A)
      omega
    have h2 : (A * A) * (B * B) = (A * B) * (A * B) := by
      calc
        (A * A) * (B * B) = A * (A * (B * B)) := by rw [Int.mul_assoc]
        _ = A * ((A * B) * B) := by rw [Int.mul_assoc A B B]
        _ = A * (B * (A * B)) := by rw [Int.mul_comm (A * B) B]
        _ = (A * B) * (A * B) := by rw [← Int.mul_assoc]
    omega
  have hab : dot w u v ≤ A * B := by
    have hnsq : (Int.natAbs (dot w u v) : Int) * (Int.natAbs (dot w u v) : Int) ≤ (A * B) * (A * B) := by
      rw [int_natAbs_sq]; exact hab_sq
    have hle : (Int.natAbs (dot w u v) : Int) ≤ A * B :=
      int_le_of_sq_le_sq (Int.natCast_nonneg _) (Int.mul_nonneg hA hB) hnsq
    exact (int_le_of_natAbs_le hle).1
  rw [dot_add_left, dot_add_right, dot_add_right, dot_symm w v u]
  have hexp : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm B A]
    omega
  omega

/-! ## 5. Orthogonality, Pythagoras, Parallelogram, Best-Approximation Uniqueness & Swap Symmetry (STD-13) -/

theorem pythagoras {N : Nat} (w : Fin N → Nat) (u v : Fin N → Int)
    (horth : dot w u v = 0) :
    dot w (vecAdd u v) (vecAdd u v) = dot w u u + dot w v v := by
  rw [dot_add_left, dot_add_right, dot_add_right, dot_symm w v u, horth]
  omega

theorem pythagoras_sub {N : Nat} (w : Fin N → Nat) (u v : Fin N → Int)
    (horth : dot w u v = 0) :
    dot w (vecSub u v) (vecSub u v) = dot w u u + dot w v v := by
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_symm w v u, horth]
  omega

/-- **Orthogonal Projection Contraction (`||Qv||^2 ≤ ||v||^2`):** From `<v - q, q> = 0`,
    `||v||^2 = ||v - q||^2 + ||q||^2` and hence `||q||^2 ≤ ||v||^2`. -/
theorem orthogonal_decomposition {N : Nat} (w : Fin N → Nat) (v q : Fin N → Int)
    (horth : dot w (vecSub v q) q = 0) :
    dot w v v = dot w (vecSub v q) (vecSub v q) + dot w q q := by
  have hv : v = vecAdd (vecSub v q) q := by
    funext k
    unfold vecAdd vecSub
    omega
  conv => lhs; rw [hv]
  exact pythagoras w (vecSub v q) q horth

theorem orthogonal_contraction {N : Nat} (w : Fin N → Nat) (v q : Fin N → Int)
    (horth : dot w (vecSub v q) q = 0) :
    dot w q q ≤ dot w v v := by
  have hdec := orthogonal_decomposition w v q horth
  have hnn := normSq_nonneg w (vecSub v q)
  omega

/-- **Weighted Parallelogram Law:** `||u + v||^2 + ||u - v||^2 = 2||u||^2 + 2||v||^2`. -/
theorem parallelogram {N : Nat} (w : Fin N → Nat) (u v : Fin N → Int) :
    dot w (vecAdd u v) (vecAdd u v) + dot w (vecSub u v) (vecSub u v) =
      2 * dot w u u + 2 * dot w v v := by
  rw [dot_add_left, dot_add_right, dot_add_right,
      dot_sub_left, dot_sub_right, dot_sub_right, dot_symm w v u]
  omega

/-- **Minimum-Norm / Swap-Symmetry Uniqueness (`swap(L_ab) = L_ba`):**
    If `||u||^2 = ||v||^2` and `4||u||^2 ≤ ||u + v||^2` (cleared-denominator `||u||^2 ≤ ||(u+v)/2||^2`),
    then `||u - v||^2 = 0` and `u = v` on the entire positive-weight support (`w k > 0`). -/
theorem minimum_norm_uniqueness {N : Nat} (w : Fin N → Nat) (u v : Fin N → Int)
    (heq : dot w u u = dot w v v)
    (hmid : 4 * dot w u u ≤ dot w (vecAdd u v) (vecAdd u v)) :
    dot w (vecSub u v) (vecSub u v) = 0 ∧ (∀ k, 0 < w k → u k = v k) := by
  have hpar := parallelogram w u v
  have hnn := normSq_nonneg w (vecSub u v)
  have hz : dot w (vecSub u v) (vecSub u v) = 0 := by omega
  refine ⟨hz, ?_⟩
  intro k hwk
  have hsub0 : u k - v k = 0 := (normSq_eq_zero_iff w (vecSub u v)).mp hz k hwk
  omega

/-- **Orthogonal Best-Approximation Optimality & Uniqueness:**
    If `<f - p, p - q> = 0`, then `||f - q||^2 = ||f - p||^2 + ||p - q||^2`;
    hence `p` minimizes distance to `f` and any competitor `q` with `||f - q||^2 ≤ ||f - p||^2`
    agrees with `p` everywhere on `{k | w k > 0}`. -/
theorem orthogonal_best_approx_identity {N : Nat} (w : Fin N → Nat) (f p q : Fin N → Int)
    (horth : dot w (vecSub f p) (vecSub p q) = 0) :
    dot w (vecSub f q) (vecSub f q) =
      dot w (vecSub f p) (vecSub f p) + dot w (vecSub p q) (vecSub p q) := by
  have hsplit : vecSub f q = vecAdd (vecSub f p) (vecSub p q) := by
    funext k
    unfold vecAdd vecSub
    omega
  rw [hsplit]
  exact pythagoras w (vecSub f p) (vecSub p q) horth

theorem orthogonal_best_approx_le {N : Nat} (w : Fin N → Nat) (f p q : Fin N → Int)
    (horth : dot w (vecSub f p) (vecSub p q) = 0) :
    dot w (vecSub f p) (vecSub f p) ≤ dot w (vecSub f q) (vecSub f q) := by
  have hid := orthogonal_best_approx_identity w f p q horth
  have hnn := normSq_nonneg w (vecSub p q)
  omega

theorem orthogonal_best_approx_unique {N : Nat} (w : Fin N → Nat) (f p q : Fin N → Int)
    (horth : dot w (vecSub f p) (vecSub p q) = 0)
    (hopt : dot w (vecSub f q) (vecSub f q) ≤ dot w (vecSub f p) (vecSub f p)) :
    dot w (vecSub p q) (vecSub p q) = 0 ∧ (∀ k, 0 < w k → p k = q k) := by
  have hid := orthogonal_best_approx_identity w f p q horth
  have hnn := normSq_nonneg w (vecSub p q)
  have hz : dot w (vecSub p q) (vecSub p q) = 0 := by omega
  refine ⟨hz, ?_⟩
  intro k hwk
  have h0 : p k - q k = 0 := (normSq_eq_zero_iff w (vecSub p q)).mp hz k hwk
  omega

/-- **Old Joining-Cell Orthogonality Bound (Phase 1 & 2 `r2_swap_contraction` Core):**
    From `<e, p> = 0`, `||e||^2 ≤ W` (`||1_I - F_I|| ≤ 1`), and `K^2 ||p - f||^2 ≤ W`
    (`||P - F_J|| ≤ 1/K`), proves `K^2 <e, f>^2 ≤ W^2` and `K |<e, f>| ≤ W`. -/
theorem old_joining_orthogonality_sq {N : Nat} (w : Fin N → Nat) (e p f : Fin N → Int)
    {K W : Int} (horth : dot w e p = 0)
    (he : dot w e e ≤ W)
    (hpf : K * K * dot w (vecSub p f) (vecSub p f) ≤ W) :
    K * K * (dot w e f * dot w e f) ≤ W * W := by
  have heq : dot w e f = -dot w e (vecSub p f) := by
    rw [dot_sub_right, horth]
    omega
  have hsq_eq : dot w e f * dot w e f = dot w e (vecSub p f) * dot w e (vecSub p f) := by
    rw [heq, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [hsq_eq]
  have hcs := weighted_cauchy_schwarz w e (vecSub p f)
  have hWnn : 0 ≤ W := Int.le_trans (normSq_nonneg w e) he
  have hKsq : 0 ≤ K * K := int_sq_nonneg K
  have h1 : K * K * (dot w e (vecSub p f) * dot w e (vecSub p f)) ≤
      K * K * (dot w e e * dot w (vecSub p f) (vecSub p f)) :=
    Int.mul_le_mul_of_nonneg_left hcs hKsq
  have h2 : K * K * (dot w e e * dot w (vecSub p f) (vecSub p f)) =
      dot w e e * (K * K * dot w (vecSub p f) (vecSub p f)) := by
    rw [← Int.mul_assoc, Int.mul_comm (K * K) (dot w e e), Int.mul_assoc]
  have h3 : dot w e e * (K * K * dot w (vecSub p f) (vecSub p f)) ≤ dot w e e * W :=
    Int.mul_le_mul_of_nonneg_left hpf (normSq_nonneg w e)
  have h4 : dot w e e * W ≤ W * W :=
    Int.mul_le_mul_of_nonneg_right he hWnn
  omega

theorem old_joining_orthogonality_bound {N : Nat} (w : Fin N → Nat) (e p f : Fin N → Int)
    {K W : Int} (hK : 0 ≤ K) (horth : dot w e p = 0)
    (he : dot w e e ≤ W)
    (hpf : K * K * dot w (vecSub p f) (vecSub p f) ≤ W) :
    K * (Int.natAbs (dot w e f) : Int) ≤ W := by
  have hsq := old_joining_orthogonality_sq w e p f horth he hpf
  have hWnn : 0 ≤ W := Int.le_trans (normSq_nonneg w e) he
  have hlhs_nn : 0 ≤ K * (Int.natAbs (dot w e f) : Int) :=
    Int.mul_nonneg hK (Int.natCast_nonneg _)
  have hlhs_sq :
      (K * (Int.natAbs (dot w e f) : Int)) * (K * (Int.natAbs (dot w e f) : Int)) =
      K * K * (dot w e f * dot w e f) := by
    rw [← int_natAbs_sq (dot w e f)]
    calc
      (K * (Int.natAbs (dot w e f) : Int)) * (K * (Int.natAbs (dot w e f) : Int))
          = K * ((Int.natAbs (dot w e f) : Int) * (K * (Int.natAbs (dot w e f) : Int))) := by
              rw [Int.mul_assoc]
      _ = K * (K * ((Int.natAbs (dot w e f) : Int) * (Int.natAbs (dot w e f) : Int))) := by
              congr 1
              rw [← Int.mul_assoc, Int.mul_comm (Int.natAbs (dot w e f) : Int) K, Int.mul_assoc]
      _ = (K * K) * ((Int.natAbs (dot w e f) : Int) * (Int.natAbs (dot w e f) : Int)) := by
              rw [← Int.mul_assoc]
  rw [← hlhs_sq] at hsq
  exact int_le_of_sq_le_sq hlhs_nn hWnn hsq

/-- **Pointwise `[0, S]` Clipping Contraction (`tree3-stage-interface-old-projection.md`):**
    For `0 ≤ f ≤ S`, `(f - clip_{[0,S]}(q))^2 + (q - clip_{[0,S]}(q))^2 ≤ (f - q)^2`. -/
def clipInt (S q : Int) : Int :=
  if q < 0 then 0 else if S < q then S else q

theorem clip_contraction_pointwise {S f q : Int} (hf0 : 0 ≤ f) (hfS : f ≤ S) :
    (f - clipInt S q) * (f - clipInt S q) + (q - clipInt S q) * (q - clipInt S q) ≤
      (f - q) * (f - q) := by
  unfold clipInt
  split
  · next hq =>
    have hprod : 0 ≤ f * (-q) := Int.mul_nonneg hf0 (by omega)
    have hid : (f - q) * (f - q) - (f - 0) * (f - 0) - (q - 0) * (q - 0) = 2 * (f * (-q)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_neg, Int.mul_comm q f]
      simp; omega
    omega
  · next hq =>
    split
    · next hqS =>
      have hprod : 0 ≤ (S - f) * (q - S) := Int.mul_nonneg (by omega) (by omega)
      have hid :
          (f - q) * (f - q) - (f - S) * (f - S) - (q - S) * (q - S) = 2 * ((S - f) * (q - S)) := by
        have h1 : (f - q) * (f - q) = f * f - 2 * (f * q) + q * q := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm q f]; omega
        have h2 : (f - S) * (f - S) = f * f - 2 * (f * S) + S * S := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm S f]; omega
        have h3 : (q - S) * (q - S) = q * q - 2 * (q * S) + S * S := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm S q]; omega
        have h4 : (S - f) * (q - S) = q * S - S * S - f * q + f * S := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm S q, Int.mul_comm f S]; omega
        omega
      omega
    · next hqS =>
      simp

theorem clip_contraction_L2 {N : Nat} (w : Fin N → Nat) (f q : Fin N → Int) {S : Int}
    (hf0 : ∀ k, 0 ≤ f k) (hfS : ∀ k, f k ≤ S) :
    dot w (vecSub f (fun k => clipInt S (q k))) (vecSub f (fun k => clipInt S (q k))) +
      dot w (vecSub q (fun k => clipInt S (q k))) (vecSub q (fun k => clipInt S (q k))) ≤
      dot w (vecSub f q) (vecSub f q) := by
  unfold dot vecSub
  rw [← finSum_add]
  apply finSum_le_finSum
  intro k
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, ← Int.mul_add]
  exact Int.mul_le_mul_of_nonneg_left (clip_contraction_pointwise (hf0 k) (hfS k))
    (Int.natCast_nonneg (w k))

/-! ## 6. Exact Integer Swap-Contraction & Moment-Band Arithmetic (Laws 0-3 & Registered Ledger) -/

/-- **Registered-Ledger Law 2 Implication (`8K|rp - rn| ≤ 11 dr D` → `K|rp - rn| ≤ 3 dr D + e`):**
    Exact cleared-denominator implication (both exact and with rounding slack `8 e`). -/
theorem law2_registered_ledger_band {K rp rn dr D e : Int}
    (hdr : 0 ≤ dr) (hD : 0 ≤ D)
    (hhi : 8 * (K * rp - K * rn) ≤ 11 * (dr * D) + 8 * e)
    (hlo : 8 * (K * rn - K * rp) ≤ 11 * (dr * D) + 8 * e) :
    K * rp ≤ K * rn + 3 * (dr * D) + e ∧ K * rn ≤ K * rp + 3 * (dr * D) + e := by
  have hprod : 0 ≤ dr * D := Int.mul_nonneg hdr hD
  omega

theorem law2_registered_ledger_exact {K rp rn dr D : Int}
    (hdr : 0 ≤ dr) (hD : 0 ≤ D)
    (hhi : 8 * (K * rp - K * rn) ≤ 11 * (dr * D))
    (hlo : 8 * (K * rn - K * rp) ≤ 11 * (dr * D)) :
    K * rp ≤ K * rn + 3 * (dr * D) ∧ K * rn ≤ K * rp + 3 * (dr * D) := by
  have h := @law2_registered_ledger_band K rp rn dr D 0 hdr hD (by omega) (by omega)
  omega

/-- **Registered-Ledger Law 3 Implication (`16K|Δ| ≤ 27 dl dr D` → `K|Δ| ≤ 10 dl dr D + e`):**
    Exact cleared-denominator implication (both exact and with rounding slack `16 e`). -/
theorem law3_registered_ledger_band {K mp mn dl dr D e : Int}
    (hdl : 0 ≤ dl) (hdr : 0 ≤ dr) (hD : 0 ≤ D)
    (hhi : 16 * (K * mp - K * mn) ≤ 27 * (dl * dr * D) + 16 * e)
    (hlo : 16 * (K * mn - K * mp) ≤ 27 * (dl * dr * D) + 16 * e) :
    K * mp ≤ K * mn + 10 * (dl * dr * D) + e ∧ K * mn ≤ K * mp + 10 * (dl * dr * D) + e := by
  have hprod : 0 ≤ dl * dr * D := Int.mul_nonneg (Int.mul_nonneg hdl hdr) hD
  omega

theorem law3_registered_ledger_exact {K mp mn dl dr D : Int}
    (hdl : 0 ≤ dl) (hdr : 0 ≤ dr) (hD : 0 ≤ D)
    (hhi : 16 * (K * mp - K * mn) ≤ 27 * (dl * dr * D))
    (hlo : 16 * (K * mn - K * mp) ≤ 27 * (dl * dr * D)) :
    K * mp ≤ K * mn + 10 * (dl * dr * D) ∧ K * mn ≤ K * mp + 10 * (dl * dr * D) := by
  have h := @law3_registered_ledger_band K mp mn dl dr D 0 hdl hdr hD (by omega) (by omega)
  omega

/-- **Combined Four-Inequality Registered-Ledger Bundle (`8K|rp-rn| ≤ 11 dr D` & `16K|Δ| ≤ 27 dl dr D`
    → radii `3 dr D` and `10 dl dr D`):** -/
theorem registered_ledger_four_ineq_bundle {K rp rn mp mn dl dr D e : Int}
    (hdl : 0 ≤ dl) (hdr : 0 ≤ dr) (hD : 0 ≤ D)
    (h2a : 8 * (K * rp - K * rn) ≤ 11 * (dr * D) + 8 * e)
    (h2b : 8 * (K * rn - K * rp) ≤ 11 * (dr * D) + 8 * e)
    (h3a : 16 * (K * mp - K * mn) ≤ 27 * (dl * dr * D) + 16 * e)
    (h3b : 16 * (K * mn - K * mp) ≤ 27 * (dl * dr * D) + 16 * e) :
    (K * rp ≤ K * rn + 3 * (dr * D) + e ∧ K * rn ≤ K * rp + 3 * (dr * D) + e) ∧
    (K * mp ≤ K * mn + 10 * (dl * dr * D) + e ∧ K * mn ≤ K * mp + 10 * (dl * dr * D) + e) :=
  ⟨law2_registered_ledger_band hdr hD h2a h2b,
   law3_registered_ledger_band hdl hdr hD h3a h3b⟩

/-- **Law 2 Ambient Band (`<E, P> = 0` + `(5/2)ε ≤ 3ε`, mirrors `P3-2b`):** -/
theorem law2_ambient_five_halves_to_three {K S p t1 t2 o : Int}
    (hbi : p = t1 + t2 + o) (horth : o = 0)
    (ht1_hi : K * t1 ≤ S) (ht1_lo : -(K * t1) ≤ S)
    (ht2_hi : 2 * (K * t2) ≤ 3 * S) (ht2_lo : -(2 * (K * t2)) ≤ 3 * S) :
    K * p ≤ 3 * S ∧ -(K * p) ≤ 3 * S := by
  have hexp : K * p = K * t1 + K * t2 := by
    rw [hbi, horth, Int.add_zero, Int.mul_add]
  omega

/-- **Law 3 Ambient Band (`1 + 8 + 1 = 10` triangle, mirrors `P3-2c`):** -/
theorem law3_ambient_1_8_1_to_ten {K S d u1 u2 u3 : Int}
    (hbi : d = u1 + u2 + u3)
    (h1_hi : K * u1 ≤ S) (h1_lo : -(K * u1) ≤ S)
    (h2_hi : K * u2 ≤ 8 * S) (h2_lo : -(K * u2) ≤ 8 * S)
    (h3_hi : K * u3 ≤ S) (h3_lo : -(K * u3) ≤ S) :
    K * d ≤ 10 * S ∧ -(K * d) ≤ 10 * S := by
  have hexp : K * d = K * u1 + K * u2 + K * u3 := by
    rw [hbi, Int.mul_add, Int.mul_add]
  omega

/-- **Simultaneous Signed-Moment Rounding Transfer (mirrors `P3-2a`):**
    Transfers any cleared-denominator ambient band `K |a| ≤ rad * S` under simultaneous rounding
    `|S * m - F_den * K * a| ≤ S * e` (with `S > 0`, `F_den ≥ 0`) to `|m| ≤ rad * F_den + e`. -/
theorem signed_moment_rounding_transfer {S K rad F_den e a m : Int}
    (hS : 0 < S) (hF : 0 ≤ F_den)
    (ha_hi : K * a ≤ rad * S) (ha_lo : -(K * a) ≤ rad * S)
    (htr_hi : S * m ≤ F_den * (K * a) + S * e)
    (htr_lo : F_den * (K * a) ≤ S * m + S * e) :
    m ≤ rad * F_den + e ∧ -m ≤ rad * F_den + e := by
  have h1 : F_den * (K * a) ≤ F_den * (rad * S) := Int.mul_le_mul_of_nonneg_left ha_hi hF
  have h2 : F_den * (-(K * a)) ≤ F_den * (rad * S) := Int.mul_le_mul_of_nonneg_left ha_lo hF
  have hcomm : F_den * (rad * S) = S * (rad * F_den) := by
    rw [Int.mul_comm F_den (rad * S), Int.mul_assoc, Int.mul_comm S F_den,
        ← Int.mul_assoc, Int.mul_comm (rad * F_den) S]
  have hneg : F_den * (-(K * a)) = -(F_den * (K * a)) := Int.mul_neg _ _
  have hs1 : 0 ≤ S * (rad * F_den + e - m) := by
    rw [Int.mul_sub, Int.mul_add]
    omega
  have hs2 : 0 ≤ S * (rad * F_den + e + m) := by
    rw [Int.mul_add, Int.mul_add]
    omega
  have hm1 := int_mul_nonneg_of_pos_mul hS hs1
  have hm2 := int_mul_nonneg_of_pos_mul hS hs2
  omega

/-- **Same-W Law 0 (Two-Sided Normalization) & Law 1 (Tag-1 Cap Enclosure incl. Equality Endpoints,
    mirrors `P3-1b`):** -/
theorem law0_two_sided_norm {S s_tot D_opt e_opt m_U : Int}
    (hS : 0 < S) (hmU : m_U = S)
    (hhi : S * s_tot ≤ D_opt * m_U + S * e_opt)
    (hlo : D_opt * m_U ≤ S * s_tot + S * e_opt) :
    s_tot ≤ D_opt + e_opt ∧ D_opt ≤ s_tot + e_opt := by
  rw [hmU, Int.mul_comm D_opt S] at hhi hlo
  have hs1 : 0 ≤ S * (D_opt + e_opt - s_tot) := by rw [Int.mul_sub, Int.mul_add]; omega
  have hs2 : 0 ≤ S * (s_tot + e_opt - D_opt) := by rw [Int.mul_sub, Int.mul_add]; omega
  have h1 := int_mul_nonneg_of_pos_mul hS hs1
  have h2 := int_mul_nonneg_of_pos_mul hS hs2
  omega

theorem law1_tag1_cap_enclosure {S dy num D_opt e_opt M_ev m_ev : Int}
    (hS : 0 < S) (hD : 0 ≤ D_opt)
    (hdig_lo : num * S ≤ dy * m_ev + S)
    (hdig_hi : dy * m_ev ≤ (num + 1) * S)
    (hrd_hi : dy * (S * M_ev) ≤ dy * (D_opt * m_ev) + S * e_opt)
    (hrd_lo : dy * (D_opt * m_ev) ≤ dy * (S * M_ev) + S * e_opt) :
    dy * M_ev ≤ (num + 1) * D_opt + e_opt ∧ num * D_opt ≤ D_opt + dy * M_ev + e_opt := by
  have hd_hi := Int.mul_le_mul_of_nonneg_left hdig_hi hD
  have hd_lo := Int.mul_le_mul_of_nonneg_left hdig_lo hD
  have hcomm1 : dy * (S * M_ev) = S * (dy * M_ev) := by
    rw [← Int.mul_assoc, Int.mul_comm dy S, Int.mul_assoc]
  have hcomm2 : dy * (D_opt * m_ev) = D_opt * (dy * m_ev) := by
    rw [← Int.mul_assoc, Int.mul_comm dy D_opt, Int.mul_assoc]
  have hcomm3 : D_opt * ((num + 1) * S) = S * ((num + 1) * D_opt) := by
    rw [Int.mul_comm ((num + 1)) S, ← Int.mul_assoc, Int.mul_comm D_opt S,
        Int.mul_assoc, Int.mul_comm D_opt (num + 1)]
  have hcomm4 : D_opt * (num * S) = S * (num * D_opt) := by
    rw [Int.mul_comm num S, ← Int.mul_assoc, Int.mul_comm D_opt S,
        Int.mul_assoc, Int.mul_comm D_opt num]
  have hcomm5 : D_opt * (dy * m_ev + S) = D_opt * (dy * m_ev) + S * D_opt := by
    rw [Int.mul_add, Int.mul_comm D_opt S]
  have hs1 : 0 ≤ S * ((num + 1) * D_opt + e_opt - dy * M_ev) := by
    rw [Int.mul_sub, Int.mul_add]
    omega
  have hs2 : 0 ≤ S * (D_opt + dy * M_ev + e_opt - num * D_opt) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_add]
    omega
  have h1 := int_mul_nonneg_of_pos_mul hS hs1
  have h2 := int_mul_nonneg_of_pos_mul hS hs2
  omega

end ProtocolC.B4GramPSDArithmetic
