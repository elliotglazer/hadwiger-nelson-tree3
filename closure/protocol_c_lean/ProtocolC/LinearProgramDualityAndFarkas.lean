/-
  Protocol C — Exact Integer-Cleared LP Weak Duality, Farkas Certificates,
  `L D Lᵀ` / SDD PSD Certificates, & Fejér–Riesz Autocorrelation Positivity
  ==========================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — ZERO Mathlib, ZERO external imports,
  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms).

  Formally establishes the exact finite-arithmetic duality & positivity certificate kernels
  for `B4/B6/C1–C9/E11/R2`:
    1. **Exact Integer Matrix–Vector Algebra & Transpose Adjointness**:
       - `dotI`, `matVec`, `matTranspose`, `dot_matVec_eq_dot_transpose`,
         `dotI_comm`, `dotI_add_left`, `dotI_add_right`, `dotI_scale_left`, `dotI_scale_right`,
         `dotI_nonneg`, `dotI_mono_right`, `dotI_mono_left`, `matTranspose_transpose`.
    2. **LP Weak Duality, Margin Bounds, & Farkas Infeasibility Certificates (`B6`/`R2`/`E11`)**:
       - `lp_weak_duality`, `lp_equality_weak_duality`, `lp_min_weak_duality`,
         `dual_margin_cert_sound`, `dual_eq_margin_cert_sound`, `dual_upper_bound_cert_sound`,
         `farkas_ineq_cert_sound`, `farkas_eq_cert_sound`, `farkas_ge_cert_sound`.
    3. **Exact `L D Lᵀ` & Symmetric Diagonally Dominant (SDD) PSD Certificates (`B4`/`R2`)**:
       - `quadForm`, `IsPSD`, `ldl_quadForm_identity`, `ldl_psd_cert_sound`,
         `sdd_quadForm_identity`, `sdd_psd_cert_sound`, `psd_cone_closed_add`,
         `psd_cone_closed_scale`, `psd_cone_closed_add_scale`, `psd_cone_closed_sumFin`,
         `psd_diag_nonneg`.
    4. **Abstract Fejér–Riesz Autocorrelation Sum-of-Squares Positivity (`C1–C9`)**:
       - `fejer_riesz_autocorr_identity`, `fejer_riesz_autocorr_nonneg`,
         `fejer_riesz_nat_indexed_identity`, `fejer_riesz_nat_indexed_nonneg`,
         `fejer_riesz_weighted_sum_nonneg`.
-/

namespace ProtocolC.LinearProgramDualityAndFarkas

/-! ## Helpers: Constructive Integer Sums over `Fin n`, Squares, Abs & Sign -/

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
      rw [ih (fun i j => F i.castSucc j), ← sumFinI_add]

/-- Exact diagonal / off-diagonal split of a finite sum at index `i : Fin n`. -/
theorem sumFinI_eq_self_add_offDiag {n : Nat} (i : Fin n) (g : Fin n → Int) :
    sumFinI n g = g i + sumFinI n (fun j => if i.val = j.val then 0 else g j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      simp only [sumFinI_succ]
      cases hlast : decide (i.val = k) with
      | true =>
          have hik : i.val = k := of_decide_eq_true hlast
          have hieq : i = Fin.last k := Fin.ext hik
          subst hieq
          have hoff : sumFinI k (fun j : Fin k => if (Fin.last k).val = j.castSucc.val then 0 else g j.castSucc) =
              sumFinI k (fun j : Fin k => g j.castSucc) := by
            apply sumFinI_congr
            intro j
            have hne : ¬ ((Fin.last k).val = j.castSucc.val) := by
              have := j.isLt; simp [Fin.last]; omega
            simp only [hne, ↓reduceIte]
          rw [hoff]
          simp only [↓reduceIte]
          omega
      | false =>
          have hne : i.val ≠ k := of_decide_eq_false hlast
          have hilt : i.val < k := by have := i.isLt; omega
          let i' : Fin k := ⟨i.val, hilt⟩
          have hi_eq : i'.castSucc = i := Fin.ext rfl
          have hih := ih i' (fun j => g j.castSucc)
          rw [hi_eq] at hih
          have hneLast : ¬ (i.val = (Fin.last k).val) := by simp [Fin.last]; exact hne
          have hcongr :
              sumFinI k (fun j : Fin k => if i.val = j.castSucc.val then 0 else g j.castSucc) =
              sumFinI k (fun j : Fin k => if i'.val = j.val then 0 else g j.castSucc) :=
            sumFinI_congr (fun _ => rfl)
          rw [hcongr, hih]
          simp only [hneLast, ↓reduceIte]
          omega

/-- Selecting a single term via Kronecker delta `if i.val = j.val then g j else 0`. -/
theorem sumFinI_ite_eq {n : Nat} (i : Fin n) (g : Fin n → Int) :
    sumFinI n (fun j => if i.val = j.val then g j else 0) = g i := by
  have h1 := sumFinI_eq_self_add_offDiag i g
  have hadd : sumFinI n g =
      sumFinI n (fun j => if i.val = j.val then g j else 0) +
      sumFinI n (fun j => if i.val = j.val then 0 else g j) := by
    rw [← sumFinI_add]
    apply sumFinI_congr
    intro j
    split <;> omega
  omega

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

def intAbs (x : Int) : Int :=
  if 0 ≤ x then x else -x

def intSgn (x : Int) : Int :=
  if 0 ≤ x then 1 else -1

theorem intAbs_nonneg (x : Int) : 0 ≤ intAbs x := by
  unfold intAbs; split <;> omega

theorem intSgn_sq (x : Int) : intSgn x * intSgn x = 1 := by
  unfold intSgn; split <;> decide

theorem intAbs_mul_intSgn (x : Int) : intAbs x * intSgn x = x := by
  unfold intAbs intSgn
  split <;> simp

/-! ## Section 1: Exact Integer Matrix–Vector Algebra & Transpose Adjointness -/

/-- Exact integer inner product `u · v = ∑_i u_i * v_i`. -/
def dotI {n : Nat} (u v : Fin n → Int) : Int :=
  sumFinI n (fun i => u i * v i)

/-- Exact integer matrix–vector product `(A x)_i = ∑_j A_{i,j} * x_j`. -/
def matVec {m n : Nat} (A : Fin m → Fin n → Int) (x : Fin n → Int) : Fin m → Int :=
  fun i => dotI (A i) x

/-- Exact matrix transpose `(Aᵀ)_{j,i} = A_{i,j}`. -/
def matTranspose {m n : Nat} (A : Fin m → Fin n → Int) : Fin n → Fin m → Int :=
  fun j i => A i j

theorem matTranspose_transpose {m n : Nat} (A : Fin m → Fin n → Int) :
    matTranspose (matTranspose A) = A := rfl

theorem dotI_comm {n : Nat} (u v : Fin n → Int) : dotI u v = dotI v u := by
  unfold dotI
  exact sumFinI_congr (fun i => Int.mul_comm (u i) (v i))

theorem dotI_zero_left {n : Nat} (v : Fin n → Int) : dotI (fun _ => 0) v = 0 := by
  unfold dotI
  have : sumFinI n (fun i => (0 : Int) * v i) = sumFinI n (fun _ => (0 : Int)) :=
    sumFinI_congr (fun i => Int.zero_mul (v i))
  rw [this, sumFinI_const, Int.mul_zero]

theorem dotI_zero_right {n : Nat} (u : Fin n → Int) : dotI u (fun _ => 0) = 0 := by
  rw [dotI_comm, dotI_zero_left]

theorem dotI_add_left {n : Nat} (u1 u2 v : Fin n → Int) :
    dotI (fun i => u1 i + u2 i) v = dotI u1 v + dotI u2 v := by
  unfold dotI
  rw [← sumFinI_add]
  exact sumFinI_congr (fun i => Int.add_mul (u1 i) (u2 i) (v i))

theorem dotI_add_right {n : Nat} (u v1 v2 : Fin n → Int) :
    dotI u (fun i => v1 i + v2 i) = dotI u v1 + dotI u v2 := by
  unfold dotI
  rw [← sumFinI_add]
  exact sumFinI_congr (fun i => Int.mul_add (u i) (v1 i) (v2 i))

theorem dotI_scale_left {n : Nat} (k : Int) (u v : Fin n → Int) :
    dotI (fun i => k * u i) v = k * dotI u v := by
  unfold dotI
  rw [← sumFinI_mul_left]
  exact sumFinI_congr (fun i => Int.mul_assoc k (u i) (v i))

theorem dotI_scale_right {n : Nat} (k : Int) (u v : Fin n → Int) :
    dotI u (fun i => k * v i) = k * dotI u v := by
  rw [dotI_comm, dotI_scale_left, dotI_comm]

theorem dotI_nonneg {n : Nat} {u v : Fin n → Int}
    (hu : ∀ i : Fin n, 0 ≤ u i) (hv : ∀ i : Fin n, 0 ≤ v i) :
    0 ≤ dotI u v :=
  sumFinI_nonneg (fun i => Int.mul_nonneg (hu i) (hv i))

theorem dotI_mono_right {n : Nat} {u v1 v2 : Fin n → Int}
    (hu : ∀ i : Fin n, 0 ≤ u i) (hv : ∀ i : Fin n, v1 i ≤ v2 i) :
    dotI u v1 ≤ dotI u v2 :=
  sumFinI_le_sumFinI (fun i => Int.mul_le_mul_of_nonneg_left (hv i) (hu i))

theorem dotI_mono_left {n : Nat} {u1 u2 v : Fin n → Int}
    (hv : ∀ i : Fin n, 0 ≤ v i) (hu : ∀ i : Fin n, u1 i ≤ u2 i) :
    dotI u1 v ≤ dotI u2 v :=
  sumFinI_le_sumFinI (fun i => Int.mul_le_mul_of_nonneg_right (hu i) (hv i))

/-- **Exact Matrix–Transpose Adjointness (`dot_matVec_eq_dot_transpose`)**:
    `y · (A x) = (Aᵀ y) · x` for all integer matrices `A` and vectors `x, y`! -/
theorem dot_matVec_eq_dot_transpose {m n : Nat}
    (A : Fin m → Fin n → Int) (x : Fin n → Int) (y : Fin m → Int) :
    dotI y (matVec A x) = dotI (matVec (matTranspose A) y) x := by
  unfold dotI matVec matTranspose
  unfold dotI
  have hlhs : sumFinI m (fun i => y i * sumFinI n (fun j => A i j * x j)) =
      sumFinI m (fun i => sumFinI n (fun j => y i * (A i j * x j))) :=
    sumFinI_congr (fun i => (sumFinI_mul_left n (y i) (fun j => A i j * x j)).symm)
  have hrhs : sumFinI n (fun j => sumFinI m (fun i => A i j * y i) * x j) =
      sumFinI n (fun j => sumFinI m (fun i => A i j * y i * x j)) :=
    sumFinI_congr (fun j => (sumFinI_mul_right m (fun i => A i j * y i) (x j)).symm)
  rw [hlhs, hrhs, sumFinI_comm]
  apply sumFinI_congr; intro j
  apply sumFinI_congr; intro i
  rw [Int.mul_comm (A i j) (y i), Int.mul_assoc (y i) (A i j) (x j)]

/-! ## Section 2: LP Weak Duality, Margin Bounds, & Farkas Infeasibility Certificates -/

/-- **LP Weak Duality Theorem (`lp_weak_duality`)**:
    For primal `x ≥ 0, A x ≤ b` and dual `y ≥ 0, c ≤ Aᵀ y`, we have `c · x ≤ b · y`! -/
theorem lp_weak_duality {m n : Nat} {A : Fin m → Fin n → Int}
    {b : Fin m → Int} {c : Fin n → Int} {x : Fin n → Int} {y : Fin m → Int}
    (hx : ∀ j : Fin n, 0 ≤ x j)
    (hAx : ∀ i : Fin m, matVec A x i ≤ b i)
    (hy : ∀ i : Fin m, 0 ≤ y i)
    (hATy : ∀ j : Fin n, c j ≤ matVec (matTranspose A) y j) :
    dotI c x ≤ dotI b y := by
  have h1 : dotI c x ≤ dotI (matVec (matTranspose A) y) x := dotI_mono_left hx hATy
  have h2 : dotI (matVec (matTranspose A) y) x = dotI y (matVec A x) :=
    (dot_matVec_eq_dot_transpose A x y).symm
  have h3 : dotI y (matVec A x) ≤ dotI y b := dotI_mono_right hy hAx
  rw [dotI_comm y b] at h3
  omega

/-- **Equality-Form LP Weak Duality (`lp_equality_weak_duality`)** (unconstrained sign on `y`!):
    For primal `x ≥ 0, A x = b` and ANY dual `y` with `c ≤ Aᵀ y`, we have `c · x ≤ b · y`! -/
theorem lp_equality_weak_duality {m n : Nat} {A : Fin m → Fin n → Int}
    {b : Fin m → Int} {c : Fin n → Int} {x : Fin n → Int} {y : Fin m → Int}
    (hx : ∀ j : Fin n, 0 ≤ x j)
    (hAx : ∀ i : Fin m, matVec A x i = b i)
    (hATy : ∀ j : Fin n, c j ≤ matVec (matTranspose A) y j) :
    dotI c x ≤ dotI b y := by
  have h1 : dotI c x ≤ dotI (matVec (matTranspose A) y) x := dotI_mono_left hx hATy
  have h2 : dotI (matVec (matTranspose A) y) x = dotI y (matVec A x) :=
    (dot_matVec_eq_dot_transpose A x y).symm
  have h3 : dotI y (matVec A x) = dotI b y := by
    rw [dotI_comm b y]
    unfold dotI
    exact sumFinI_congr (fun i => by rw [hAx i])
  omega

/-- **Minimization-Form LP Weak Duality (`lp_min_weak_duality`)**:
    For primal `x ≥ 0, A x ≥ b` and dual `y ≥ 0, Aᵀ y ≤ c`, we have `b · y ≤ c · x`! -/
theorem lp_min_weak_duality {m n : Nat} {A : Fin m → Fin n → Int}
    {b : Fin m → Int} {c : Fin n → Int} {x : Fin n → Int} {y : Fin m → Int}
    (hx : ∀ j : Fin n, 0 ≤ x j)
    (hAx : ∀ i : Fin m, b i ≤ matVec A x i)
    (hy : ∀ i : Fin m, 0 ≤ y i)
    (hATy : ∀ j : Fin n, matVec (matTranspose A) y j ≤ c j) :
    dotI b y ≤ dotI c x := by
  have h1 : dotI y b ≤ dotI y (matVec A x) := dotI_mono_right hy hAx
  have h2 : dotI y (matVec A x) = dotI (matVec (matTranspose A) y) x :=
    dot_matVec_eq_dot_transpose A x y
  have h3 : dotI (matVec (matTranspose A) y) x ≤ dotI c x := dotI_mono_left hx hATy
  rw [dotI_comm y b] at h1
  omega

/-- **Dual Margin Lower-Bound Certificate (`dual_margin_cert_sound`)**:
    If `y ≥ 0`, `Aᵀ y ≤ c`, and `M ≤ b · y`, then EVERY primal feasible `x ≥ 0, A x ≥ b`
    satisfies `M ≤ c · x`! -/
theorem dual_margin_cert_sound {m n : Nat} {A : Fin m → Fin n → Int}
    {b : Fin m → Int} {c : Fin n → Int} {y : Fin m → Int} {M : Int}
    (hy : ∀ i : Fin m, 0 ≤ y i)
    (hATy : ∀ j : Fin n, matVec (matTranspose A) y j ≤ c j)
    (hM : M ≤ dotI b y) :
    ∀ x : Fin n → Int, (∀ j : Fin n, 0 ≤ x j) → (∀ i : Fin m, b i ≤ matVec A x i) →
      M ≤ dotI c x := by
  intro x hx hAx
  have hweak := lp_min_weak_duality hx hAx hy hATy
  omega

/-- Equality-form dual margin certificate (unconstrained sign on `y`). -/
theorem dual_eq_margin_cert_sound {m n : Nat} {A : Fin m → Fin n → Int}
    {b : Fin m → Int} {c : Fin n → Int} {y : Fin m → Int} {M : Int}
    (hATy : ∀ j : Fin n, matVec (matTranspose A) y j ≤ c j)
    (hM : M ≤ dotI b y) :
    ∀ x : Fin n → Int, (∀ j : Fin n, 0 ≤ x j) → (∀ i : Fin m, matVec A x i = b i) →
      M ≤ dotI c x := by
  intro x hx hAx
  have h1 : dotI y (matVec A x) = dotI b y := by
    rw [dotI_comm b y]; unfold dotI; exact sumFinI_congr (fun i => by rw [hAx i])
  have h2 : dotI (matVec (matTranspose A) y) x ≤ dotI c x := dotI_mono_left hx hATy
  have h3 := dot_matVec_eq_dot_transpose A x y
  omega

/-- Maximization dual upper-bound certificate. -/
theorem dual_upper_bound_cert_sound {m n : Nat} {A : Fin m → Fin n → Int}
    {b : Fin m → Int} {c : Fin n → Int} {y : Fin m → Int} {M : Int}
    (hy : ∀ i : Fin m, 0 ≤ y i)
    (hATy : ∀ j : Fin n, c j ≤ matVec (matTranspose A) y j)
    (hM : dotI b y ≤ M) :
    ∀ x : Fin n → Int, (∀ j : Fin n, 0 ≤ x j) → (∀ i : Fin m, matVec A x i ≤ b i) →
      dotI c x ≤ M := by
  intro x hx hAx
  have hweak := lp_weak_duality hx hAx hy hATy
  omega

/-- **Farkas Inequality Infeasibility Certificate (`farkas_ineq_cert_sound`)**:
    If `y ≥ 0`, `Aᵀ y ≥ 0`, and `b · y < 0`, then NO `x ≥ 0` satisfies `A x ≤ b`! -/
theorem farkas_ineq_cert_sound {m n : Nat} {A : Fin m → Fin n → Int}
    {b : Fin m → Int} {y : Fin m → Int}
    (hy : ∀ i : Fin m, 0 ≤ y i)
    (hATy : ∀ j : Fin n, 0 ≤ matVec (matTranspose A) y j)
    (hby : dotI b y < 0) :
    ¬ ∃ x : Fin n → Int, (∀ j : Fin n, 0 ≤ x j) ∧ (∀ i : Fin m, matVec A x i ≤ b i) := by
  intro ⟨x, hx, hAx⟩
  have hweak := lp_weak_duality (c := fun _ => 0) hx hAx hy hATy
  rw [dotI_zero_left] at hweak
  omega

/-- **Farkas Equality Infeasibility Certificate (`farkas_eq_cert_sound`)**:
    If `Aᵀ y ≥ 0` and `b · y < 0` (any `y`), then NO `x ≥ 0` satisfies `A x = b`! -/
theorem farkas_eq_cert_sound {m n : Nat} {A : Fin m → Fin n → Int}
    {b : Fin m → Int} {y : Fin m → Int}
    (hATy : ∀ j : Fin n, 0 ≤ matVec (matTranspose A) y j)
    (hby : dotI b y < 0) :
    ¬ ∃ x : Fin n → Int, (∀ j : Fin n, 0 ≤ x j) ∧ (∀ i : Fin m, matVec A x i = b i) := by
  intro ⟨x, hx, hAx⟩
  have hweak := lp_equality_weak_duality (c := fun _ => 0) hx hAx hATy
  rw [dotI_zero_left] at hweak
  omega

/-- **Farkas `A x ≥ b` Infeasibility Certificate (`farkas_ge_cert_sound`)**:
    If `y ≥ 0`, `Aᵀ y ≤ 0`, and `0 < b · y`, then NO `x ≥ 0` satisfies `A x ≥ b`! -/
theorem farkas_ge_cert_sound {m n : Nat} {A : Fin m → Fin n → Int}
    {b : Fin m → Int} {y : Fin m → Int}
    (hy : ∀ i : Fin m, 0 ≤ y i)
    (hATy : ∀ j : Fin n, matVec (matTranspose A) y j ≤ 0)
    (hby : 0 < dotI b y) :
    ¬ ∃ x : Fin n → Int, (∀ j : Fin n, 0 ≤ x j) ∧ (∀ i : Fin m, b i ≤ matVec A x i) := by
  intro ⟨x, hx, hAx⟩
  have hweak := lp_min_weak_duality (c := fun _ => 0) hx hAx hy hATy
  rw [dotI_zero_left] at hweak
  omega

/-! ## Section 3: Exact `L D Lᵀ` & Symmetric Diagonally Dominant (SDD) PSD Certificates -/

/-- Exact integer quadratic form `cᵀ G c = ∑_i ∑_j c_i * c_j * G_{i,j}`. -/
def quadForm {n : Nat} (G : Fin n → Fin n → Int) (c : Fin n → Int) : Int :=
  sumFinI n (fun i => sumFinI n (fun j => c i * c j * G i j))

/-- Positive semidefiniteness predicate on `n × n` integer matrices. -/
def IsPSD {n : Nat} (G : Fin n → Fin n → Int) : Prop :=
  ∀ c : Fin n → Int, 0 ≤ quadForm G c

/-- **Exact `L D Lᵀ` Quadratic-Form Identity (`ldl_quadForm_identity`)**:
    If `s * G_{i,j} = ∑_r d_r * L_{r,i} * L_{r,j}`, then
    `s * quadForm G c = ∑_r d_r * (L_r · c)²`! -/
theorem ldl_quadForm_identity {n k : Nat} {s : Int}
    {G : Fin n → Fin n → Int} {d : Fin k → Int} {L : Fin k → Fin n → Int}
    (hfac : ∀ i j : Fin n, s * G i j = sumFinI k (fun r => d r * L r i * L r j))
    (c : Fin n → Int) :
    s * quadForm G c = sumFinI k (fun r => d r * (dotI (L r) c * dotI (L r) c)) := by
  unfold quadForm
  rw [← sumFinI_mul_left]
  have h1 : sumFinI n (fun i => s * sumFinI n (fun j => c i * c j * G i j)) =
      sumFinI n (fun i => sumFinI n (fun j => sumFinI k (fun r => d r * ((L r i * c i) * (L r j * c j))))) := by
    apply sumFinI_congr; intro i
    rw [← sumFinI_mul_left]
    apply sumFinI_congr; intro j
    have hmul : s * (c i * c j * G i j) = (c i * c j) * (s * G i j) := by
      rw [Int.mul_left_comm]
    rw [hmul, hfac i j, ← sumFinI_mul_left]
    apply sumFinI_congr; intro r
    calc c i * c j * (d r * L r i * L r j)
        = d r * (c i * c j * (L r i * L r j)) := by
            rw [Int.mul_assoc (d r), Int.mul_left_comm (c i * c j) (d r)]
      _ = d r * ((L r i * c i) * (L r j * c j)) := by
            congr 1
            rw [Int.mul_assoc (c i), Int.mul_left_comm (c j) (L r i),
              ← Int.mul_assoc (c i), Int.mul_comm (c i) (L r i), Int.mul_comm (c j) (L r j)]
  rw [h1]
  -- Swap `∑_j` and `∑_r` inside, then swap `∑_i` and `∑_r`:
  have h2 : sumFinI n (fun i => sumFinI n (fun j => sumFinI k (fun r => d r * ((L r i * c i) * (L r j * c j))))) =
      sumFinI n (fun i => sumFinI k (fun r => sumFinI n (fun j => d r * ((L r i * c i) * (L r j * c j))))) :=
    sumFinI_congr (fun i => sumFinI_comm n k (fun j r => d r * ((L r i * c i) * (L r j * c j))))
  rw [h2, sumFinI_comm n k]
  apply sumFinI_congr; intro r
  have hinner : ∀ i : Fin n,
      sumFinI n (fun j => d r * ((L r i * c i) * (L r j * c j))) =
      d r * ((L r i * c i) * dotI (L r) c) := by
    intro i
    rw [sumFinI_mul_left, sumFinI_mul_left]
    rfl
  rw [sumFinI_congr hinner, sumFinI_mul_left, sumFinI_mul_right]
  rfl

/-- **Exact `L D Lᵀ` PSD Certificate Soundness (`ldl_psd_cert_sound`)**:
    If `0 < s`, `∀ r, 0 ≤ d r`, and `∀ i j, s * G_{i,j} = ∑_r d_r * L_{r,i} * L_{r,j}`,
    then `IsPSD G` (`∀ c, 0 ≤ quadForm G c`)! -/
theorem ldl_psd_cert_sound {n k : Nat} {s : Int}
    {G : Fin n → Fin n → Int} {d : Fin k → Int} {L : Fin k → Fin n → Int}
    (hs : 0 < s) (hd : ∀ r : Fin k, 0 ≤ d r)
    (hfac : ∀ i j : Fin n, s * G i j = sumFinI k (fun r => d r * L r i * L r j)) :
    IsPSD G := by
  intro c
  have hid := ldl_quadForm_identity hfac c
  have hnn : 0 ≤ sumFinI k (fun r => d r * (dotI (L r) c * dotI (L r) c)) :=
    sumFinI_nonneg (fun r => Int.mul_nonneg (hd r) (int_mul_self_nonneg _))
  have hle : s * 0 ≤ s * quadForm G c := by
    rw [Int.mul_zero, hid]; exact hnn
  exact int_le_of_mul_le_mul_left hs hle

/-- **Exact Symmetric Diagonally Dominant (SDD) Quadratic-Form Identity (`sdd_quadForm_identity`)**:
    For ANY symmetric matrix `G` (`G i j = G j i`),
    `2 * quadForm G c = 2 * ∑_i (G i i - ∑_{j≠i} |G i j|) * c_i² + ∑_i ∑_{j≠i} |G i j| * (c_i + sgn(G i j) * c_j)²`! -/
theorem sdd_quadForm_identity {n : Nat} {G : Fin n → Fin n → Int}
    (hsym : ∀ i j : Fin n, G i j = G j i) (c : Fin n → Int) :
    2 * quadForm G c =
    2 * sumFinI n (fun i =>
      (G i i - sumFinI n (fun j => if i.val = j.val then 0 else intAbs (G i j))) * (c i * c i)) +
    sumFinI n (fun i => sumFinI n (fun j =>
      if i.val = j.val then 0
      else intAbs (G i j) * ((c i + intSgn (G i j) * c j) * (c i + intSgn (G i j) * c j)))) := by
  -- Step 1: Expand each off-diagonal square `|G i j| * (c i + sgn(G i j) * c j)²`
  have hsq : ∀ i j : Fin n,
      intAbs (G i j) * ((c i + intSgn (G i j) * c j) * (c i + intSgn (G i j) * c j)) =
      intAbs (G i j) * (c i * c i) + intAbs (G i j) * (c j * c j) + 2 * (c i * c j * G i j) := by
    intro i j
    have hs1 : intSgn (G i j) * intSgn (G i j) = 1 := intSgn_sq (G i j)
    have ha1 : intAbs (G i j) * intSgn (G i j) = G i j := intAbs_mul_intSgn (G i j)
    have hexp : (c i + intSgn (G i j) * c j) * (c i + intSgn (G i j) * c j) =
        c i * c i + c j * c j + 2 * (intSgn (G i j) * (c i * c j)) := by
      have m1 : (intSgn (G i j) * c j) * (intSgn (G i j) * c j) = c j * c j := by
        rw [Int.mul_assoc (intSgn (G i j)), Int.mul_left_comm (c j) (intSgn (G i j)),
          ← Int.mul_assoc (intSgn (G i j)), hs1, Int.one_mul]
      have m2 : c i * (intSgn (G i j) * c j) = intSgn (G i j) * (c i * c j) :=
        Int.mul_left_comm _ _ _
      have m3 : (intSgn (G i j) * c j) * c i = intSgn (G i j) * (c i * c j) := by
        rw [Int.mul_assoc, Int.mul_comm (c j) (c i)]
      simp only [Int.add_mul, Int.mul_add, m1, m2, m3]
      omega
    rw [hexp, Int.mul_add, Int.mul_add]
    congr 1
    calc intAbs (G i j) * (2 * (intSgn (G i j) * (c i * c j)))
        = 2 * (intAbs (G i j) * (intSgn (G i j) * (c i * c j))) := Int.mul_left_comm _ _ _
      _ = 2 * ((intAbs (G i j) * intSgn (G i j)) * (c i * c j)) := by
            congr 1; exact (Int.mul_assoc (intAbs (G i j)) (intSgn (G i j)) (c i * c j)).symm
      _ = 2 * (G i j * (c i * c j)) := by rw [ha1]
      _ = 2 * (c i * c j * G i j) := by rw [Int.mul_comm (G i j) (c i * c j)]
  -- Step 2: Split the double off-diagonal sum into three sums
  have hoff_split :
      sumFinI n (fun i => sumFinI n (fun j =>
        if i.val = j.val then 0
        else intAbs (G i j) * ((c i + intSgn (G i j) * c j) * (c i + intSgn (G i j) * c j)))) =
      sumFinI n (fun i => sumFinI n (fun j => if i.val = j.val then 0 else intAbs (G i j) * (c i * c i))) +
      sumFinI n (fun i => sumFinI n (fun j => if i.val = j.val then 0 else intAbs (G i j) * (c j * c j))) +
      2 * sumFinI n (fun i => sumFinI n (fun j => if i.val = j.val then 0 else c i * c j * G i j)) := by
    have hinner : ∀ i : Fin n,
        sumFinI n (fun j =>
          if i.val = j.val then 0
          else intAbs (G i j) * ((c i + intSgn (G i j) * c j) * (c i + intSgn (G i j) * c j))) =
        sumFinI n (fun j => if i.val = j.val then 0 else intAbs (G i j) * (c i * c i)) +
        sumFinI n (fun j => if i.val = j.val then 0 else intAbs (G i j) * (c j * c j)) +
        2 * sumFinI n (fun j => if i.val = j.val then 0 else c i * c j * G i j) := by
      intro i
      rw [← sumFinI_mul_left n 2, ← sumFinI_add, ← sumFinI_add]
      apply sumFinI_congr; intro j
      split
      · simp
      · exact hsq i j
    rw [sumFinI_congr hinner, sumFinI_add, sumFinI_add, sumFinI_mul_left n 2]
  -- Step 3: By symmetry `G i j = G j i`, the two `|G i j| * c²` double sums are equal!
  have hsym_sum :
      sumFinI n (fun i => sumFinI n (fun j => if i.val = j.val then 0 else intAbs (G i j) * (c j * c j))) =
      sumFinI n (fun i => sumFinI n (fun j => if i.val = j.val then 0 else intAbs (G i j) * (c i * c i))) := by
    rw [sumFinI_comm]
    apply sumFinI_congr; intro i
    apply sumFinI_congr; intro j
    have hsym_ij : G j i = G i j := hsym j i
    cases hcmp : decide (i.val = j.val) with
    | true =>
        have h : i.val = j.val := of_decide_eq_true hcmp
        have h' : j.val = i.val := h.symm
        rw [if_pos h', if_pos h]
    | false =>
        have h : ¬ (i.val = j.val) := of_decide_eq_false hcmp
        have h' : ¬ (j.val = i.val) := fun heq => h heq.symm
        rw [if_neg h', if_neg h, hsym_ij]
  -- Step 4: Simplify the first `|G i j| * c_i²` sum by factoring out `c_i²`
  have hrow_abs :
      sumFinI n (fun i => sumFinI n (fun j => if i.val = j.val then 0 else intAbs (G i j) * (c i * c i))) =
      sumFinI n (fun i => sumFinI n (fun j => if i.val = j.val then 0 else intAbs (G i j)) * (c i * c i)) := by
    apply sumFinI_congr; intro i
    rw [← sumFinI_mul_right]
    apply sumFinI_congr; intro j
    split <;> simp
  -- Step 5: Split `quadForm G c` into diagonal + off-diagonal
  have hquad_split :
      quadForm G c =
      sumFinI n (fun i => G i i * (c i * c i)) +
      sumFinI n (fun i => sumFinI n (fun j => if i.val = j.val then 0 else c i * c j * G i j)) := by
    unfold quadForm
    have hrow : ∀ i : Fin n,
        sumFinI n (fun j => c i * c j * G i j) =
        G i i * (c i * c i) + sumFinI n (fun j => if i.val = j.val then 0 else c i * c j * G i j) := by
      intro i
      rw [sumFinI_eq_self_add_offDiag i (fun j => c i * c j * G i j), Int.mul_comm (c i * c i) (G i i)]
    rw [sumFinI_congr hrow, sumFinI_add]
  -- Step 6: Combine all pieces!
  have hdiag_diff :
      sumFinI n (fun i =>
        (G i i - sumFinI n (fun j => if i.val = j.val then 0 else intAbs (G i j))) * (c i * c i)) =
      sumFinI n (fun i => G i i * (c i * c i)) -
      sumFinI n (fun i => sumFinI n (fun j => if i.val = j.val then 0 else intAbs (G i j)) * (c i * c i)) := by
    rw [← sumFinI_sub]
    exact sumFinI_congr (fun i => Int.sub_mul _ _ _)
  rw [hoff_split, hsym_sum, hrow_abs, hquad_split, hdiag_diff]
  omega

/-- **Symmetric Diagonally Dominant (SDD) PSD Certificate Soundness (`sdd_psd_cert_sound`)**:
    If `G` is symmetric (`G i j = G j i`) and diagonally dominant (`∀ i, ∑_{j ≠ i} |G i j| ≤ G i i`),
    then `IsPSD G` (`∀ c, 0 ≤ quadForm G c`)! -/
theorem sdd_psd_cert_sound {n : Nat} {G : Fin n → Fin n → Int}
    (hsym : ∀ i j : Fin n, G i j = G j i)
    (hdd : ∀ i : Fin n, sumFinI n (fun j => if i.val = j.val then 0 else intAbs (G i j)) ≤ G i i) :
    IsPSD G := by
  intro c
  have hid := sdd_quadForm_identity hsym c
  have h1 : 0 ≤ sumFinI n (fun i =>
      (G i i - sumFinI n (fun j => if i.val = j.val then 0 else intAbs (G i j))) * (c i * c i)) := by
    apply sumFinI_nonneg; intro i
    have hi := hdd i
    exact Int.mul_nonneg (by omega) (int_mul_self_nonneg _)
  have h2 : 0 ≤ sumFinI n (fun i => sumFinI n (fun j =>
      if i.val = j.val then 0
      else intAbs (G i j) * ((c i + intSgn (G i j) * c j) * (c i + intSgn (G i j) * c j)))) := by
    apply sumFinI_nonneg; intro i
    apply sumFinI_nonneg; intro j
    split
    · exact Int.le_refl 0
    · exact Int.mul_nonneg (intAbs_nonneg _) (int_mul_self_nonneg _)
  omega

/-- **PSD Cone Closure Under Nonnegative Linear Combinations (`psd_cone_closed_*`)**. -/
theorem quadForm_add {n : Nat} (G H : Fin n → Fin n → Int) (c : Fin n → Int) :
    quadForm (fun i j => G i j + H i j) c = quadForm G c + quadForm H c := by
  unfold quadForm
  rw [← sumFinI_add]
  apply sumFinI_congr; intro i
  rw [← sumFinI_add]
  exact sumFinI_congr (fun j => Int.mul_add (c i * c j) (G i j) (H i j))

theorem quadForm_scale {n : Nat} (a : Int) (G : Fin n → Fin n → Int) (c : Fin n → Int) :
    quadForm (fun i j => a * G i j) c = a * quadForm G c := by
  unfold quadForm
  rw [← sumFinI_mul_left]
  apply sumFinI_congr; intro i
  rw [← sumFinI_mul_left]
  exact sumFinI_congr (fun j => Int.mul_left_comm (c i * c j) a (G i j))

theorem psd_cone_closed_add {n : Nat} {G H : Fin n → Fin n → Int}
    (hG : IsPSD G) (hH : IsPSD H) : IsPSD (fun i j => G i j + H i j) := by
  intro c
  rw [quadForm_add]
  have := hG c; have := hH c; omega

theorem psd_cone_closed_scale {n : Nat} {a : Int} {G : Fin n → Fin n → Int}
    (ha : 0 ≤ a) (hG : IsPSD G) : IsPSD (fun i j => a * G i j) := by
  intro c
  rw [quadForm_scale]
  exact Int.mul_nonneg ha (hG c)

theorem psd_cone_closed_add_scale {n : Nat} {a b : Int} {G H : Fin n → Fin n → Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hG : IsPSD G) (hH : IsPSD H) :
    IsPSD (fun i j => a * G i j + b * H i j) :=
  psd_cone_closed_add (psd_cone_closed_scale ha hG) (psd_cone_closed_scale hb hH)

theorem psd_cone_closed_sumFin {n m : Nat} {w : Fin m → Int} {G : Fin m → Fin n → Fin n → Int}
    (hw : ∀ k : Fin m, 0 ≤ w k) (hG : ∀ k : Fin m, IsPSD (G k)) :
    IsPSD (fun i j => sumFinI m (fun k => w k * G k i j)) := by
  intro c
  have hswap : quadForm (fun i j => sumFinI m (fun k => w k * G k i j)) c =
      sumFinI m (fun k => w k * quadForm (G k) c) := by
    unfold quadForm
    have h1 : ∀ i : Fin n,
        sumFinI n (fun j => c i * c j * sumFinI m (fun k => w k * G k i j)) =
        sumFinI m (fun k => w k * sumFinI n (fun j => c i * c j * G k i j)) := by
      intro i
      have h2 : ∀ j : Fin n,
          c i * c j * sumFinI m (fun k => w k * G k i j) =
          sumFinI m (fun k => w k * (c i * c j * G k i j)) := by
        intro j
        rw [← sumFinI_mul_left]
        exact sumFinI_congr (fun k => Int.mul_left_comm (c i * c j) (w k) (G k i j))
      rw [sumFinI_congr h2, sumFinI_comm]
      exact sumFinI_congr (fun k => sumFinI_mul_left n (w k) (fun j => c i * c j * G k i j))
    rw [sumFinI_congr h1, sumFinI_comm]
    exact sumFinI_congr (fun k => sumFinI_mul_left n (w k) (fun i => sumFinI n (fun j => c i * c j * G k i j)))
  rw [hswap]
  exact sumFinI_nonneg (fun k => Int.mul_nonneg (hw k) (hG k c))

/-- Every PSD matrix has nonnegative diagonal entries `G i i ≥ 0`. -/
theorem psd_diag_nonneg {n : Nat} {G : Fin n → Fin n → Int} (hG : IsPSD G) (i0 : Fin n) :
    0 ≤ G i0 i0 := by
  let e : Fin n → Int := fun j => if i0.val = j.val then 1 else 0
  have hq := hG e
  have heq : quadForm G e = G i0 i0 := by
    unfold quadForm
    have hinner : ∀ i : Fin n, sumFinI n (fun j => e i * e j * G i j) =
        if i0.val = i.val then G i i0 else 0 := by
      intro i
      dsimp only [e]
      split
      · rename_i hi
        have hc : sumFinI n (fun j => 1 * (if i0.val = j.val then (1 : Int) else 0) * G i j) =
            sumFinI n (fun j => if i0.val = j.val then G i j else 0) := by
          apply sumFinI_congr; intro j; split <;> simp
        rw [hc, sumFinI_ite_eq i0 (fun j => G i j)]
      · have hc : sumFinI n (fun j => 0 * (if i0.val = j.val then (1 : Int) else 0) * G i j) =
            sumFinI n (fun _ => (0 : Int)) := by
          apply sumFinI_congr; intro j; simp
        rw [hc, sumFinI_const, Int.mul_zero]
    rw [sumFinI_congr hinner, sumFinI_ite_eq i0 (fun i => G i i0)]
  rw [heq] at hq
  exact hq

/-! ## Section 4: Abstract Fejér–Riesz Autocorrelation Sum-of-Squares Positivity (`C1–C9`) -/

/-- **Exact Fejér–Riesz Autocorrelation Sum-of-Squares Identity (`fejer_riesz_autocorr_identity`)**:
    For any scaled cosine/sine evaluations `C, S : Fin N → Int` satisfying
    `C i * C j + S i * S j = D * Cdiff i j`,
    `(∑ c_j C_j)² + (∑ c_j S_j)² = D * ∑_i ∑_j c_i c_j Cdiff_{i,j}`! -/
theorem fejer_riesz_autocorr_identity {N : Nat} {D : Int}
    {C S : Fin N → Int} {Cdiff : Fin N → Fin N → Int}
    (hcos : ∀ i j : Fin N, C i * C j + S i * S j = D * Cdiff i j)
    (c : Fin N → Int) :
    dotI c C * dotI c C + dotI c S * dotI c S = D * quadForm Cdiff c := by
  have hfac : ∀ i j : Fin N,
      D * Cdiff i j = sumFinI 2 (fun r =>
        (1 : Int) * (if r.val = 0 then C i else S i) * (if r.val = 0 then C j else S j)) := by
    intro i j
    simp only [sumFinI_succ, sumFinI_zero, Fin.val_castSucc, Fin.last, Nat.one_ne_zero,
      ↓reduceIte, Int.zero_add, Int.one_mul]
    exact (hcos i j).symm
  have hid := ldl_quadForm_identity (d := fun _ : Fin 2 => (1 : Int))
    (L := fun r i => if r.val = 0 then C i else S i) hfac c
  rw [hid]
  simp only [sumFinI_succ, sumFinI_zero, Fin.val_castSucc, Fin.last, Nat.one_ne_zero,
    ↓reduceIte, Int.zero_add, Int.one_mul]
  have hC : dotI (fun i => C i) c = dotI c C := dotI_comm C c
  have hS : dotI (fun i => S i) c = dotI c S := dotI_comm S c
  rw [hC, hS]

/-- **Fejér–Riesz Autocorrelation Nonnegativity (`fejer_riesz_autocorr_nonneg`)**:
    Whenever `0 < D` and `∀ i j, C i * C j + S i * S j = D * Cdiff i j`, the autocorrelation
    cosine matrix `Cdiff` is everywhere positive semidefinite (`∀ c, 0 ≤ quadForm Cdiff c`)! -/
theorem fejer_riesz_autocorr_nonneg {N : Nat} {D : Int}
    {C S : Fin N → Int} {Cdiff : Fin N → Fin N → Int}
    (hD : 0 < D)
    (hcos : ∀ i j : Fin N, C i * C j + S i * S j = D * Cdiff i j) :
    IsPSD Cdiff := by
  intro c
  have hid := fejer_riesz_autocorr_identity hcos c
  have hnn : 0 ≤ dotI c C * dotI c C + dotI c S * dotI c S := by
    have h1 := int_mul_self_nonneg (dotI c C)
    have h2 := int_mul_self_nonneg (dotI c S)
    omega
  have hle : D * 0 ≤ D * quadForm Cdiff c := by
    rw [Int.mul_zero, ← hid]; exact hnn
  exact int_le_of_mul_le_mul_left hD hle

/-- `Nat`-indexed Fejér–Riesz sum-of-squares identity for arbitrary sequences `C, S : Nat → Int`. -/
theorem fejer_riesz_nat_indexed_identity {N : Nat} {D : Int}
    {C S : Nat → Int} {Cdiff : Nat → Nat → Int}
    (hcos : ∀ i j : Nat, C i * C j + S i * S j = D * Cdiff i j)
    (c : Fin N → Int) :
    sumFinI N (fun j => c j * C j.val) * sumFinI N (fun j => c j * C j.val) +
    sumFinI N (fun j => c j * S j.val) * sumFinI N (fun j => c j * S j.val) =
    D * sumFinI N (fun i => sumFinI N (fun j => c i * c j * Cdiff i.val j.val)) :=
  fejer_riesz_autocorr_identity (C := fun i : Fin N => C i.val) (S := fun i : Fin N => S i.val)
    (Cdiff := fun i j : Fin N => Cdiff i.val j.val) (fun i j => hcos i.val j.val) c

/-- `Nat`-indexed Fejér–Riesz nonnegativity certificate. -/
theorem fejer_riesz_nat_indexed_nonneg {N : Nat} {D : Int}
    {C S : Nat → Int} {Cdiff : Nat → Nat → Int}
    (hD : 0 < D)
    (hcos : ∀ i j : Nat, C i * C j + S i * S j = D * Cdiff i j)
    (c : Fin N → Int) :
    0 ≤ sumFinI N (fun i => sumFinI N (fun j => c i * c j * Cdiff i.val j.val)) :=
  fejer_riesz_autocorr_nonneg (C := fun i : Fin N => C i.val) (S := fun i : Fin N => S i.val)
    (Cdiff := fun i j : Fin N => Cdiff i.val j.val) hD (fun i j => hcos i.val j.val) c

/-- Weighted finite-sample Fejér–Riesz positivity (nonnegative quadrature sums of autocorrelation cosines). -/
theorem fejer_riesz_weighted_sum_nonneg {M N : Nat} {D : Int}
    {w : Fin M → Int} {C S : Fin M → Fin N → Int} {Cdiff : Fin M → Fin N → Fin N → Int}
    (hD : 0 < D) (hw : ∀ k : Fin M, 0 ≤ w k)
    (hcos : ∀ k : Fin M, ∀ i j : Fin N, C k i * C k j + S k i * S k j = D * Cdiff k i j) :
    IsPSD (fun i j => sumFinI M (fun k => w k * Cdiff k i j)) :=
  psd_cone_closed_sumFin hw (fun k => fejer_riesz_autocorr_nonneg hD (hcos k))

end ProtocolC.LinearProgramDualityAndFarkas
