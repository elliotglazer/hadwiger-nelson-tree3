import ProtocolC.FourierAndPlaneGeometrySTD
import ProtocolC.MeasureAndRadialAveragingSTD

/-!
# Protocol C — Spectral Bessel/Circle Averages & Hoffman Ratio Bound (`PC-MATHLIB-SPEC`)

Kernel-verifies discrete circle averages (Riemann approximants to `J_0(‖ξ‖)`),
hexagonal 6-point spectral negativity witnesses (`-1/3` and `-1/2`), Hoffman's
spectral independence & chromatic ratio bounds for symmetric `d`-regular graphs,
and the exact Cayley-graph Fourier diagonalization on `ℤ / nℤ` via `dft_parseval`,
in Lean 4 + Mathlib with ZERO `sorry`, ZERO `native_decide`, and ONLY
`[propext, Classical.choice, Quot.sound]`:

1. **Discrete `N`-Point Circle Average (`circleAvg`):**
   * `circleAvg_zero`, `circleAvg_neg`, `abs_circleAvg_le_one`, `circleAvg_eq_real_dft_sum`
2. **Hexagonal `6`-Point Circle Average & Spectral Negativity (`C1` / `B4`):**
   * `circleAvg_six_closed_form`: `(cos x + cos(x/2 + √3 y/2) + cos(-x/2 + √3 y/2)) / 3`
   * `circleAvg_six_pi_zero`: `circleAvg 6 ![π, 0] = -1 / 3`
   * `circleAvg_six_four_pi_div_three`: `circleAvg 6 ![4π/3, 0] = -1 / 2`
3. **Spectral Hoffman Ratio & Chromatic Lower Bounds (`B4` / `C1–C9`):**
   * `indep_set_quad_form_zero`, `quad_form_decomp_ortho`,
     `hoffman_ratio_bound` (`|I|/n ≤ (-λ_min) / (d - λ_min)`),
     `hoffman_chromatic_lower_bound` (`1 + d / (-λ_min) ≤ k`)
4. **Cayley-Graph Fourier Eigenvalue Formula on `ℤ / nℤ`:**
   * `dft_inner_product` (polarized Plancherel), `cayley_quad_form_eq_fourier`,
     `cayley_rayleigh_lower_bound`, `cayley_hoffman_ratio_bound`,
     `cayley_hoffman_chromatic_lower_bound`
-/

namespace ProtocolC.SpectralBesselAndCircleAverageSTD

open ProtocolC.FourierAndPlaneGeometrySTD

/-! ## Section 1: Discrete `N`-Point Circle Average (Approximant to `J_0(‖ξ‖)`) -/

/-- Discrete `N`-point circle average of `cos ⟪ξ, u_k⟫` over `N` equally spaced unit vectors. -/
noncomputable def circleAvg (N : ℕ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ k : Fin N, Real.cos (inner ℝ ξ (unitCirclePt (2 * Real.pi * (k.val : ℝ) / (N : ℝ))))

/-- Normalization at the origin: `circleAvg N 0 = 1` for `N ≥ 1`. -/
theorem circleAvg_zero {N : ℕ} (hN : 0 < N) : circleAvg N 0 = 1 := by
  unfold circleAvg
  simp only [inner_zero_left, Real.cos_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  field_simp [hNR]

/-- Evenness of the discrete circle average: `circleAvg N (-ξ) = circleAvg N ξ`. -/
theorem circleAvg_neg (N : ℕ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    circleAvg N (-ξ) = circleAvg N ξ := by
  unfold circleAvg
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_neg_left, Real.cos_neg]

/-- Uniform magnitude bound: `|circleAvg N ξ| ≤ 1` for `N ≥ 1`. -/
theorem abs_circleAvg_le_one {N : ℕ} (hN : 0 < N) (ξ : EuclideanSpace ℝ (Fin 2)) :
    |circleAvg N ξ| ≤ 1 := by
  unfold circleAvg
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [abs_mul, abs_of_pos (div_pos one_pos hNR)]
  calc (1 / (N : ℝ)) * |∑ k : Fin N, Real.cos (inner ℝ ξ (unitCirclePt (2 * Real.pi * (k.val : ℝ) / (N : ℝ))))|
      ≤ (1 / (N : ℝ)) * ∑ k : Fin N, |Real.cos (inner ℝ ξ (unitCirclePt (2 * Real.pi * (k.val : ℝ) / (N : ℝ))))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ _k : Fin N, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun k _ => Real.abs_cos_le_one _)) (by positivity)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        field_simp [ne_of_gt hNR]

/-- Equivalence with the real part of the complex exponential circle sum. -/
theorem circleAvg_eq_real_dft_sum (N : ℕ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    circleAvg N ξ =
      (1 / (N : ℝ)) *
        (∑ k : Fin N,
          Complex.exp ((inner ℝ ξ (unitCirclePt (2 * Real.pi * (k.val : ℝ) / (N : ℝ))) : ℂ) *
            Complex.I)).re := by
  unfold circleAvg
  congr 1
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]

/-! ## Section 2: Hexagonal `6`-Point Circle Average & Explicit Spectral Negativity (`C1` / `B4`) -/

private lemma inner_unitCirclePt (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    inner ℝ ξ (unitCirclePt θ) = ξ 0 * Real.cos θ + ξ 1 * Real.sin θ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [unitCirclePt_zero, unitCirclePt_one]
  change Real.cos θ * ξ 0 + Real.sin θ * ξ 1 = ξ 0 * Real.cos θ + ξ 1 * Real.sin θ
  ring

/-- **`C1` / `B4` (Hexagonal 6-Point Circle Average Closed Form):**
    For any `ξ : EuclideanSpace ℝ (Fin 2)`,
    `circleAvg 6 ξ = (cos (ξ 0) + cos (ξ 0 / 2 + √3 * ξ 1 / 2) + cos (-ξ 0 / 2 + √3 * ξ 1 / 2)) / 3`. -/
theorem circleAvg_six_closed_form (ξ : EuclideanSpace ℝ (Fin 2)) :
    circleAvg 6 ξ =
      (Real.cos (ξ 0) +
       Real.cos (ξ 0 / 2 + Real.sqrt 3 * ξ 1 / 2) +
       Real.cos (-(ξ 0) / 2 + Real.sqrt 3 * ξ 1 / 2)) / 3 := by
  unfold circleAvg
  rw [Fin.sum_univ_six]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, inner_unitCirclePt]
  have h0 : 2 * Real.pi * ((0 : ℕ) : ℝ) / (6 : ℕ) = 0 := by norm_num
  have h1 : 2 * Real.pi * ((1 : ℕ) : ℝ) / (6 : ℕ) = Real.pi / 3 := by push_cast; ring
  have h2 : 2 * Real.pi * ((2 : ℕ) : ℝ) / (6 : ℕ) = Real.pi - Real.pi / 3 := by push_cast; ring
  have h3 : 2 * Real.pi * ((3 : Fin 6).val : ℝ) / (6 : ℕ) = Real.pi := by norm_num; ring
  have h4 : 2 * Real.pi * ((4 : Fin 6).val : ℝ) / (6 : ℕ) = Real.pi + Real.pi / 3 := by
    norm_num; ring
  have h5 : 2 * Real.pi * ((5 : Fin 6).val : ℝ) / (6 : ℕ) = -(Real.pi / 3) + 2 * Real.pi := by
    norm_num; ring
  rw [h0, h1, h2, h3, h4, h5]
  have hc4 : Real.cos (Real.pi + Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [add_comm, Real.cos_add_pi, Real.cos_pi_div_three]
  have hs4 : Real.sin (Real.pi + Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [add_comm, Real.sin_add_pi, Real.sin_pi_div_three]
  have hc5 : Real.cos (-(Real.pi / 3) + 2 * Real.pi) = 1 / 2 := by
    rw [Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_three]
  have hs5 : Real.sin (-(Real.pi / 3) + 2 * Real.pi) = -(Real.sqrt 3 / 2) := by
    rw [Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_three]
  rw [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three, Real.sin_pi_div_three,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
    Real.cos_pi, Real.sin_pi, hc4, hs4, hc5, hs5]
  have ht0 : ξ 0 * 1 + ξ 1 * 0 = ξ 0 := by ring
  have ht1 : ξ 0 * (1 / 2) + ξ 1 * (Real.sqrt 3 / 2) = ξ 0 / 2 + Real.sqrt 3 * ξ 1 / 2 := by ring
  have ht2 : ξ 0 * -(1 / 2) + ξ 1 * (Real.sqrt 3 / 2) = -(ξ 0) / 2 + Real.sqrt 3 * ξ 1 / 2 := by ring
  have ht3 : ξ 0 * -1 + ξ 1 * 0 = -(ξ 0) := by ring
  have ht4 : ξ 0 * -(1 / 2) + ξ 1 * -(Real.sqrt 3 / 2) = -(ξ 0 / 2 + Real.sqrt 3 * ξ 1 / 2) := by ring
  have ht5 : ξ 0 * (1 / 2) + ξ 1 * -(Real.sqrt 3 / 2) = -(-(ξ 0) / 2 + Real.sqrt 3 * ξ 1 / 2) := by ring
  rw [ht0, ht1, ht2, ht3, ht4, ht5, Real.cos_neg, Real.cos_neg, Real.cos_neg]
  norm_num
  ring

/-- **`C1` / `B4` (Explicit Spectral Negativity Witness `-1/3 < 0`):**
    `circleAvg 6 (WithLp.toLp 2 ![π, 0]) = -1 / 3`. -/
theorem circleAvg_six_pi_zero :
    circleAvg 6 (WithLp.toLp 2 ![Real.pi, 0]) = -1 / 3 := by
  rw [circleAvg_six_closed_form]
  have h0 : (WithLp.toLp 2 ![Real.pi, (0 : ℝ)]) 0 = Real.pi := rfl
  have h1 : (WithLp.toLp 2 ![Real.pi, (0 : ℝ)]) 1 = 0 := rfl
  rw [h0, h1]
  have ha : Real.pi / 2 + Real.sqrt 3 * 0 / 2 = Real.pi / 2 := by ring
  have hb : -Real.pi / 2 + Real.sqrt 3 * 0 / 2 = -(Real.pi / 2) := by ring
  rw [ha, hb, Real.cos_pi, Real.cos_neg, Real.cos_pi_div_two]
  norm_num

/-- **`C1` / `B4` (Sharp Triangular-Lattice Spectral Negativity Witness `-1/2 < 0`):**
    `circleAvg 6 (WithLp.toLp 2 ![4 * π / 3, 0]) = -1 / 2`. -/
theorem circleAvg_six_four_pi_div_three :
    circleAvg 6 (WithLp.toLp 2 ![4 * Real.pi / 3, 0]) = -1 / 2 := by
  rw [circleAvg_six_closed_form]
  have h0 : (WithLp.toLp 2 ![4 * Real.pi / 3, (0 : ℝ)]) 0 = 4 * Real.pi / 3 := rfl
  have h1 : (WithLp.toLp 2 ![4 * Real.pi / 3, (0 : ℝ)]) 1 = 0 := rfl
  rw [h0, h1]
  have hc1 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have ha : 4 * Real.pi / 3 / 2 + Real.sqrt 3 * 0 / 2 = Real.pi - Real.pi / 3 := by ring
  have hb : -(4 * Real.pi / 3) / 2 + Real.sqrt 3 * 0 / 2 = -(Real.pi - Real.pi / 3) := by ring
  rw [hc1, ha, hb, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-! ## Section 3: Spectral Hoffman Ratio & Chromatic Lower Bounds (`B4` / `C1–C9`) -/

/-- Quadratic form `∑ i, ∑ j, v i * A i j * v j` vanishes on any independent set indicator. -/
theorem indep_set_quad_form_zero {n : ℕ} (A : Fin n → Fin n → ℝ) (I : Finset (Fin n))
    (hI : ∀ i ∈ I, ∀ j ∈ I, A i j = 0) :
    let v : Fin n → ℝ := fun i => if i ∈ I then 1 else 0
    ∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j = 0 := by
  intro v
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hi : i ∈ I
  · by_cases hj : j ∈ I
    · simp [v, hi, hj, hI i hi j hj]
    · simp [v, hj]
  · simp [v, hi]

/-- Orthogonal decomposition of the quadratic form for a symmetric `d`-regular matrix `A`
    on `v = α • 1 + w` with `∑ w i = 0`. -/
theorem quad_form_decomp_ortho {n : ℕ} (A : Fin n → Fin n → ℝ) (d : ℝ)
    (hsym : ∀ i j, A i j = A j i)
    (hreg : ∀ i, ∑ j : Fin n, A i j = d)
    (v : Fin n → ℝ) (α : ℝ)
    (hortho : ∑ i : Fin n, (v i - α) = 0) :
    let w : Fin n → ℝ := fun i => v i - α
    ∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j =
      d * (n : ℝ) * α ^ 2 + ∑ i : Fin n, ∑ j : Fin n, w i * A i j * w j := by
  intro w
  have hw0 : ∑ i : Fin n, w i = 0 := hortho
  have hexp : ∀ i j : Fin n, v i * A i j * v j =
      α ^ 2 * A i j + α * (w i * A i j) + α * (A i j * w j) + w i * A i j * w j := by
    intro i j
    simp only [w]
    ring
  simp only [hexp, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, α ^ 2 * A i j = α ^ 2 * ((n : ℝ) * d) := by
    simp only [← Finset.mul_sum, hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, α * (w i * A i j) = 0 := by
    have hinner : ∀ i : Fin n, ∑ j : Fin n, α * (w i * A i j) = α * (w i * d) := by
      intro i
      rw [← Finset.mul_sum, ← Finset.mul_sum, hreg i]
    simp only [hinner, ← Finset.mul_sum, ← Finset.sum_mul, hw0, zero_mul, mul_zero]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, α * (A i j * w j) = 0 := by
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin n, ∑ i : Fin n, α * (A i j * w j) = α * (d * w j) := by
      intro j
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hcol : ∑ i : Fin n, A i j = d := by
        have := hreg j
        simpa [hsym] using this
      rw [hcol]
    simp only [hinner, ← Finset.mul_sum, hw0, mul_zero]
  rw [h1, h2, h3]
  ring

/-- **`B4` / `C1–C9` (Hoffman's Spectral Ratio Bound for Independent Sets):**
    For any symmetric `d`-regular matrix `A` on `Fin n` (`n ≥ 1`, `d ≥ 0`) with Rayleigh lower
    bound `λ_min < 0` on `{w | ∑ w i = 0}`, every independent set `I` obeys
    `|I| / n ≤ (-λ_min) / (d - λ_min)`. -/
theorem hoffman_ratio_bound {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ) (d lam : ℝ)
    (hd : 0 ≤ d) (hlam : lam < 0)
    (hsym : ∀ i j, A i j = A j i)
    (hreg : ∀ i, ∑ j : Fin n, A i j = d)
    (hray : ∀ w : Fin n → ℝ, ∑ i : Fin n, w i = 0 →
      lam * ∑ i : Fin n, w i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, w i * A i j * w j)
    (I : Finset (Fin n)) (hI : ∀ i ∈ I, ∀ j ∈ I, A i j = 0) :
    (I.card : ℝ) / (n : ℝ) ≤ (-lam) / (d - lam) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < d - lam := by linarith
  set α : ℝ := (I.card : ℝ) / (n : ℝ)
  let v : Fin n → ℝ := fun i => if i ∈ I then 1 else 0
  let w : Fin n → ℝ := fun i => v i - α
  have hv_sum : ∑ i : Fin n, v i = (I.card : ℝ) := by
    simp only [v, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hv_sq : ∑ i : Fin n, v i ^ 2 = (I.card : ℝ) := by
    have hsq : ∀ i : Fin n, v i ^ 2 = v i := by
      intro i
      by_cases hi : i ∈ I
      · simp only [v, hi, ↓reduceIte, one_pow]
      · simp only [v, hi, ↓reduceIte]
        norm_num
    simp only [hsq, hv_sum]
  have hortho : ∑ i : Fin n, w i = 0 := by
    simp only [w, Finset.sum_sub_distrib, hv_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, α]
    field_simp [ne_of_gt hnR]
    ring
  have hw_sq : ∑ i : Fin n, w i ^ 2 = (n : ℝ) * α * (1 - α) := by
    have hexp : ∀ i : Fin n, w i ^ 2 = v i ^ 2 - 2 * α * v i + α ^ 2 := by
      intro i; simp only [w]; ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hv_sq, hv_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard : (I.card : ℝ) = (n : ℝ) * α := by
      simp only [α]; field_simp [ne_of_gt hnR]
    rw [hcard]
    ring
  have hzero : ∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j = 0 :=
    indep_set_quad_form_zero A I hI
  have hdecomp : ∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j =
      d * (n : ℝ) * α ^ 2 + ∑ i : Fin n, ∑ j : Fin n, w i * A i j * w j :=
    quad_form_decomp_ortho A d hsym hreg v α hortho
  have hray_w := hray w hortho
  rw [hw_sq] at hray_w
  have hineq : d * (n : ℝ) * α ^ 2 + lam * ((n : ℝ) * α * (1 - α)) ≤ 0 := by
    linarith
  have hfac : (n : ℝ) * α * ((d - lam) * α + lam) ≤ 0 := by
    linarith
  have hα_nn : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) (le_of_lt hnR)
  by_cases hα0 : α = 0
  · rw [hα0]
    exact div_nonneg (by linarith) (le_of_lt hden)
  · have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα0)
    have hnα_pos : 0 < (n : ℝ) * α := mul_pos hnR hα_pos
    have hlin : (d - lam) * α + lam ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have : 0 < (n : ℝ) * α * ((d - lam) * α + lam) := mul_pos hnα_pos hgt
      linarith
    rw [le_div_iff₀ hden]
    linarith

/-- **`B4` / `C1–C9` (Hoffman's Spectral Chromatic Lower Bound):**
    If `Fin n` admits a proper `k`-coloring `c : Fin n → Fin k` with respect to `A`,
    then `1 + d / (-lam) ≤ (k : ℝ)`. -/
theorem hoffman_chromatic_lower_bound {n k : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ) (d lam : ℝ)
    (hd : 0 ≤ d) (hlam : lam < 0)
    (hsym : ∀ i j, A i j = A j i)
    (hreg : ∀ i, ∑ j : Fin n, A i j = d)
    (hray : ∀ w : Fin n → ℝ, ∑ i : Fin n, w i = 0 →
      lam * ∑ i : Fin n, w i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, w i * A i j * w j)
    (c : Fin n → Fin k) (hc : ∀ i j, c i = c j → A i j = 0) :
    1 + d / (-lam) ≤ (k : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < d - lam := by linarith
  have hmlam : 0 < -lam := by linarith
  have hpart : ∑ a : Fin k, ((Finset.univ.filter (fun i : Fin n => c i = a)).card : ℝ) = (n : ℝ) := by
    have hnat : ∑ a : Fin k, (Finset.univ.filter (fun i : Fin n => c i = a)).card = n := by
      have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin k))) (fun x _ => Finset.mem_univ (c x))
      simpa using h.symm
    exact_mod_cast hnat
  have hsum_le : (1 : ℝ) ≤ (k : ℝ) * ((-lam) / (d - lam)) := by
    calc (1 : ℝ) = (∑ a : Fin k, ((Finset.univ.filter (fun i : Fin n => c i = a)).card : ℝ)) / (n : ℝ) := by
          rw [hpart, div_self (ne_of_gt hnR)]
      _ = ∑ a : Fin k, ((Finset.univ.filter (fun i : Fin n => c i = a)).card : ℝ) / (n : ℝ) := by
          rw [Finset.sum_div]
      _ ≤ ∑ _a : Fin k, ((-lam) / (d - lam)) := by
          apply Finset.sum_le_sum
          intro a _
          apply hoffman_ratio_bound hn A d lam hd hlam hsym hreg hray
          intro i hi j hj
          exact hc i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
      _ = (k : ℝ) * ((-lam) / (d - lam)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_right hsum_le (div_nonneg (le_of_lt hden) (le_of_lt hmlam))
  have hcancel : (k : ℝ) * ((-lam) / (d - lam)) * ((d - lam) / (-lam)) = (k : ℝ) := by
    field_simp [ne_of_gt hden, ne_of_gt hmlam, ne_of_lt hlam]
  have hlhs : (1 : ℝ) * ((d - lam) / (-lam)) = 1 + d / (-lam) := by
    field_simp [ne_of_gt hmlam, ne_of_lt hlam]
    ring
  rw [hlhs, hcancel] at hmul
  exact hmul

/-! ## Section 4: Cayley-Graph Fourier Eigenvalue Formula on `ℤ / nℤ` via `dft_parseval` -/

/-- Polarized Plancherel identity for the discrete Fourier transform on `Fin n`:
    `∑ k, dft f k * conj (dft g k) = n * ∑ j, f j * conj (g j)`. -/
theorem dft_inner_product {n : ℕ} (hn : 0 < n) (f g : Fin n → ℂ) :
    ∑ k : Fin n, dft f k * starRingEnd ℂ (dft g k) =
      (n : ℂ) * ∑ j : Fin n, f j * starRingEnd ℂ (g j) := by
  have hexp : ∀ k : Fin n,
      dft f k * starRingEnd ℂ (dft g k) =
        ∑ j : Fin n, ∑ l : Fin n,
          f j * starRingEnd ℂ (g l) *
            rootOfUnity n (((l.val : ℤ) - (j.val : ℤ)) * (k.val : ℤ)) := by
    intro k
    unfold dft
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul, rootOfUnity_conj]
    calc f j * rootOfUnity n (-((j.val : ℤ) * (k.val : ℤ))) *
            (starRingEnd ℂ (g l) * rootOfUnity n (- -((l.val : ℤ) * (k.val : ℤ))))
        = f j * starRingEnd ℂ (g l) *
            (rootOfUnity n (-((j.val : ℤ) * (k.val : ℤ))) *
              rootOfUnity n ((l.val : ℤ) * (k.val : ℤ))) := by
          rw [neg_neg]; ring
      _ = f j * starRingEnd ℂ (g l) *
            rootOfUnity n (((l.val : ℤ) - (j.val : ℤ)) * (k.val : ℤ)) := by
          rw [← rootOfUnity_add]
          congr 2; ring
  rw [Finset.sum_congr rfl (fun k _ => hexp k), Finset.sum_comm]
  have hinner : ∀ j : Fin n,
      ∑ k : Fin n, ∑ l : Fin n,
          f j * starRingEnd ℂ (g l) *
            rootOfUnity n (((l.val : ℤ) - (j.val : ℤ)) * (k.val : ℤ)) =
        (n : ℂ) * (f j * starRingEnd ℂ (g j)) := by
    intro j
    rw [Finset.sum_comm]
    have hterm : ∀ l : Fin n,
        ∑ k : Fin n, f j * starRingEnd ℂ (g l) *
            rootOfUnity n (((l.val : ℤ) - (j.val : ℤ)) * (k.val : ℤ)) =
          f j * starRingEnd ℂ (g l) * (if l = j then (n : ℂ) else 0) := by
      intro l
      rw [← Finset.mul_sum, dft_orthogonality hn l j]
    rw [Finset.sum_congr rfl (fun l _ => hterm l)]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro l _ hlj
      rw [if_neg hlj, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  rw [Finset.sum_congr rfl (fun j _ => hinner j), ← Finset.mul_sum]

/-- Adjacency matrix of a Cayley graph on `ℤ / nℤ` with generating set `S : Finset (Fin n)`. -/
def cayleyAdj {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) : ℝ :=
  ∑ s ∈ S, if (i.val + s.val) % n = j.val then 1 else 0

/-- Real Fourier eigenvalue `∑_{s ∈ S} cos(2 π s k / n)` of the Cayley graph on `ℤ / nℤ`. -/
noncomputable def cayleyEig {n : ℕ} (S : Finset (Fin n)) (k : Fin n) : ℝ :=
  ∑ s ∈ S, Real.cos (2 * Real.pi * (s.val : ℝ) * (k.val : ℝ) / (n : ℝ))

private lemma rootOfUnity_mod_eq {n : ℕ} (hn : 0 < n) (a : ℕ) (k : Fin n) :
    rootOfUnity n (-(((a % n : ℕ) : ℤ) * (k.val : ℤ))) =
      rootOfUnity n (-((a : ℤ) * (k.val : ℤ))) := by
  have hdiv : a = a % n + n * (a / n) := by
    have := Nat.div_add_mod a n; omega
  have hdiff : -((a : ℤ) * (k.val : ℤ)) =
      -(((a % n : ℕ) : ℤ) * (k.val : ℤ)) + ((n : ℤ) * (-((a / n : ℕ) : ℤ) * (k.val : ℤ))) := by
    have hdivZ : (a : ℤ) = ((a % n : ℕ) : ℤ) + (n : ℤ) * ((a / n : ℕ) : ℤ) := by exact_mod_cast hdiv
    linear_combination -(k.val : ℤ) * hdivZ
  rw [hdiff, rootOfUnity_add]
  have h1 : rootOfUnity n ((n : ℤ) * (-((a / n : ℕ) : ℤ) * (k.val : ℤ))) = 1 := by
    rw [rootOfUnity_eq_one_iff hn]
    exact dvd_mul_right (n : ℤ) _
  rw [h1, mul_one]

private lemma dft_shift_eq {n : ℕ} (hn : 0 < n) (f : Fin n → ℂ) (s k : Fin n) :
    dft (fun i : Fin n => f ⟨(i.val + s.val) % n, Nat.mod_lt _ hn⟩) k =
      rootOfUnity n ((s.val : ℤ) * (k.val : ℤ)) * dft f k := by
  unfold dft
  have hs := s.isLt
  let e : Fin n ≃ Fin n :=
    { toFun := fun i => ⟨(i.val + s.val) % n, Nat.mod_lt _ hn⟩
      invFun := fun j => ⟨(j.val + (n - s.val)) % n, Nat.mod_lt _ hn⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp only
        have hi := i.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : i.val + s.val + (n - s.val) = i.val + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun j => by
        apply Fin.ext; dsimp only
        have hj := j.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : j.val + (n - s.val) + s.val = j.val + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
  rw [Finset.mul_sum, ← Equiv.sum_comp e (fun j : Fin n =>
    rootOfUnity n ((s.val : ℤ) * (k.val : ℤ)) * (f j * rootOfUnity n (-((j.val : ℤ) * (k.val : ℤ)))))]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [e, Equiv.coe_fn_mk]
  rw [rootOfUnity_mod_eq hn (i.val + s.val) k]
  calc f ⟨(i.val + s.val) % n, Nat.mod_lt _ hn⟩ * rootOfUnity n (-((i.val : ℤ) * (k.val : ℤ)))
      = f ⟨(i.val + s.val) % n, Nat.mod_lt _ hn⟩ *
          (rootOfUnity n ((s.val : ℤ) * (k.val : ℤ)) *
            rootOfUnity n (-(((i.val + s.val : ℕ) : ℤ) * (k.val : ℤ)))) := by
        rw [← rootOfUnity_add]
        congr 2
        push_cast; ring
    _ = rootOfUnity n ((s.val : ℤ) * (k.val : ℤ)) *
          (f ⟨(i.val + s.val) % n, Nat.mod_lt _ hn⟩ *
            rootOfUnity n (-(((i.val + s.val : ℕ) : ℤ) * (k.val : ℤ)))) := by ring

/-- Exact Cayley quadratic-form diagonalization in the DFT basis on `ℤ / nℤ`. -/
theorem cayley_quad_form_eq_fourier {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) (w : Fin n → ℝ) :
    (n : ℝ) * (∑ i : Fin n, ∑ j : Fin n, w i * cayleyAdj S i j * w j) =
      ∑ k : Fin n, ‖dft (fun i : Fin n => (w i : ℂ)) k‖ ^ 2 * cayleyEig S k := by
  let wc : Fin n → ℂ := fun i => (w i : ℂ)
  have hshift_re : ∀ s : Fin n,
      (n : ℝ) * ∑ i : Fin n, w i * w ⟨(i.val + s.val) % n, Nat.mod_lt _ hn⟩ =
        ∑ k : Fin n, ‖dft wc k‖ ^ 2 * Real.cos (2 * Real.pi * (s.val : ℝ) * (k.val : ℝ) / (n : ℝ)) := by
    intro s
    let f : Fin n → ℂ := fun i => wc ⟨(i.val + s.val) % n, Nat.mod_lt _ hn⟩
    have hpl := dft_inner_product hn f wc
    have hlhs : ∑ k : Fin n, dft f k * starRingEnd ℂ (dft wc k) =
        ∑ k : Fin n, rootOfUnity n ((s.val : ℤ) * (k.val : ℤ)) * (‖dft wc k‖ ^ 2 : ℂ) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [dft_shift_eq hn wc s k, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    have hrhs : (n : ℂ) * ∑ j : Fin n, f j * starRingEnd ℂ (wc j) =
        ((n : ℝ) * ∑ i : Fin n, w i * w ⟨(i.val + s.val) % n, Nat.mod_lt _ hn⟩ : ℝ) := by
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [f, wc, Complex.conj_ofReal]
      ring
    rw [hlhs, hrhs] at hpl
    have hre := congrArg Complex.re hpl
    rw [Complex.ofReal_re, Complex.re_sum] at hre
    rw [← hre]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, mul_comm]
    congr 1
    unfold rootOfUnity
    have hcast : 2 * (Real.pi : ℂ) * Complex.I * (((s.val : ℤ) * (k.val : ℤ) : ℤ) : ℂ) / (n : ℂ) =
        ((2 * Real.pi * (s.val : ℝ) * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hcast, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
  -- Rewrite the LHS sum by swapping `s ∈ S` outward
  have hlhs_swap :
      ∑ i : Fin n, ∑ j : Fin n, w i * cayleyAdj S i j * w j =
        ∑ s ∈ S, ∑ i : Fin n, w i * w ⟨(i.val + s.val) % n, Nat.mod_lt _ hn⟩ := by
    have hinner : ∀ i : Fin n,
        ∑ j : Fin n, w i * cayleyAdj S i j * w j =
          ∑ s ∈ S, w i * w ⟨(i.val + s.val) % n, Nat.mod_lt _ hn⟩ := by
      intro i
      unfold cayleyAdj
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_eq_single (⟨(i.val + s.val) % n, Nat.mod_lt _ hn⟩ : Fin n)]
      · simp
      · intro j _ hjne
        have hne : (i.val + s.val) % n ≠ j.val := fun h => hjne (Fin.ext h.symm)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_comm]
  rw [hlhs_swap, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun s _ => hshift_re s), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold cayleyEig
  rw [Finset.mul_sum]

/-- **Cayley-Graph Rayleigh Lower Bound on `w ⊥ 1` via `dft_parseval`:**
    If `lam ≤ cayleyEig S k` for all nonzero frequencies `k : Fin n` (`k.val ≠ 0`),
    then `lam * ∑ i, w i^2 ≤ ∑ i, ∑ j, w i * cayleyAdj S i j * w j` for all `w` with `∑ w i = 0`. -/
theorem cayley_rayleigh_lower_bound {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) (lam : ℝ)
    (hlam : ∀ k : Fin n, k.val ≠ 0 → lam ≤ cayleyEig S k)
    (w : Fin n → ℝ) (hortho : ∑ i : Fin n, w i = 0) :
    lam * ∑ i : Fin n, w i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, w i * cayleyAdj S i j * w j := by
  let wc : Fin n → ℂ := fun i => (w i : ℂ)
  have hzero0 : dft wc ⟨0, hn⟩ = 0 := by
    unfold dft
    simp only [Nat.cast_zero, mul_zero, neg_zero, rootOfUnity_zero, mul_one, wc]
    rw [← Complex.ofReal_sum, hortho, Complex.ofReal_zero]
  have hnorm_sum : ∑ k : Fin n, ‖dft wc k‖ ^ 2 = (n : ℝ) * ∑ i : Fin n, w i ^ 2 := by
    have hp := dft_parseval hn wc
    have hwc_norm : ∀ i : Fin n, ‖wc i‖ ^ 2 = w i ^ 2 := by
      intro i; simp [wc, Complex.norm_real, sq_abs]
    simpa only [hwc_norm] using hp
  have hge : lam * ∑ k : Fin n, ‖dft wc k‖ ^ 2 ≤
      ∑ k : Fin n, ‖dft wc k‖ ^ 2 * cayleyEig S k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk0 : k.val = 0
    · have hkeq : k = ⟨0, hn⟩ := Fin.ext hk0
      rw [hkeq, hzero0]
      simp
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hlam k hk0) (sq_nonneg _)
  rw [← cayley_quad_form_eq_fourier hn S w, hnorm_sum] at hge
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  nlinarith

/-- Symmetric generating set property on `ℤ / nℤ`. -/
def IsSymmGenSet {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) : Prop :=
  ∀ s ∈ S, (⟨(n - s.val) % n, Nat.mod_lt _ hn⟩ : Fin n) ∈ S

private lemma cayleyAdj_reg {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) (i : Fin n) :
    ∑ j : Fin n, cayleyAdj S i j = (S.card : ℝ) := by
  unfold cayleyAdj
  rw [Finset.sum_comm]
  have hinner : ∀ s ∈ S, ∑ j : Fin n, (if (i.val + s.val) % n = j.val then (1 : ℝ) else 0) = 1 := by
    intro s _
    rw [Finset.sum_eq_single (⟨(i.val + s.val) % n, Nat.mod_lt _ hn⟩ : Fin n)]
    · simp
    · intro j _ hjne
      have hne : (i.val + s.val) % n ≠ j.val := fun h => hjne (Fin.ext h.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [Finset.sum_congr rfl hinner]
  simp

private lemma cayleyAdj_symm {n : ℕ} (hn : 0 < n) (S : Finset (Fin n))
    (hsym : IsSymmGenSet hn S) (i j : Fin n) :
    cayleyAdj S i j = cayleyAdj S j i := by
  unfold cayleyAdj
  refine Finset.sum_bij (fun s _ => (⟨(n - s.val) % n, Nat.mod_lt _ hn⟩ : Fin n))
    (fun s hs => hsym s hs) ?_ ?_ ?_
  · intro s₁ _ s₂ _ heq
    have hmod : (n - s₁.val) % n = (n - s₂.val) % n := congrArg Fin.val heq
    have h1 := s₁.isLt; have h2 := s₂.isLt
    apply Fin.ext
    by_cases hz1 : s₁.val = 0
    · by_cases hz2 : s₂.val = 0
      · omega
      · rw [hz1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · by_cases hz2 : s₂.val = 0
      · rw [hz2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · intro t ht
    refine ⟨⟨(n - t.val) % n, Nat.mod_lt _ hn⟩, hsym t ht, ?_⟩
    apply Fin.ext; dsimp only
    have ht_lt := t.isLt
    by_cases hz : t.val = 0
    · simp [hz]
    · have h1 : (n - t.val) % n = n - t.val := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.sub_sub_self (le_of_lt ht_lt), Nat.mod_eq_of_lt ht_lt]
  · intro s _
    dsimp only
    have hi := i.isLt; have hj := j.isLt; have hs := s.isLt
    have hiff : (i.val + s.val) % n = j.val ↔ (j.val + (n - s.val) % n) % n = i.val := by
      constructor
      · intro h
        rw [← h, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : i.val + s.val + (n - s.val) = i.val + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · intro h
        rw [← h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hstep : (j.val + (n - s.val) % n + s.val) % n = (j.val + (n - s.val) + s.val) % n := by
          rw [Nat.add_mod (j.val + (n - s.val) % n), Nat.add_mod j.val ((n - s.val) % n),
            Nat.mod_mod, ← Nat.add_mod j.val (n - s.val), ← Nat.add_mod (j.val + (n - s.val)) s.val]
        have heq : j.val + (n - s.val) + s.val = j.val + n := by omega
        rw [hstep, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    by_cases hcond : (i.val + s.val) % n = j.val
    · rw [if_pos hcond, if_pos (hiff.mp hcond)]
    · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mpr h))]

/-- **Cayley-Graph Hoffman Ratio Bound (Direct Composition of `dft_parseval` + `hoffman_ratio_bound`):**
    For any symmetric generating set `S` on `ℤ / nℤ` with negative Fourier eigenvalue lower bound
    `lam < 0` on nonzero frequencies, every independent set `I` satisfies
    `|I| / n ≤ (-lam) / (|S| - lam)`. -/
theorem cayley_hoffman_ratio_bound {n : ℕ} (hn : 0 < n) (S : Finset (Fin n))
    (hsym : IsSymmGenSet hn S) (lam : ℝ) (hlam_neg : lam < 0)
    (hlam : ∀ k : Fin n, k.val ≠ 0 → lam ≤ cayleyEig S k)
    (I : Finset (Fin n)) (hI : ∀ i ∈ I, ∀ j ∈ I, cayleyAdj S i j = 0) :
    (I.card : ℝ) / (n : ℝ) ≤ (-lam) / ((S.card : ℝ) - lam) :=
  hoffman_ratio_bound hn (cayleyAdj S) (S.card : ℝ) lam (Nat.cast_nonneg _) hlam_neg
    (cayleyAdj_symm hn S hsym) (cayleyAdj_reg hn S) (cayley_rayleigh_lower_bound hn S lam hlam)
    I hI

/-- **Cayley-Graph Hoffman Chromatic Lower Bound (Direct Composition of `dft_parseval` + Hoffman):**
    Every proper `k`-coloring of the Cayley graph `Cay(ℤ / nℤ, S)` obeys
    `1 + |S| / (-lam) ≤ (k : ℝ)`. -/
theorem cayley_hoffman_chromatic_lower_bound {n k : ℕ} (hn : 0 < n) (S : Finset (Fin n))
    (hsym : IsSymmGenSet hn S) (lam : ℝ) (hlam_neg : lam < 0)
    (hlam : ∀ m : Fin n, m.val ≠ 0 → lam ≤ cayleyEig S m)
    (c : Fin n → Fin k) (hc : ∀ i j, c i = c j → cayleyAdj S i j = 0) :
    1 + (S.card : ℝ) / (-lam) ≤ (k : ℝ) :=
  hoffman_chromatic_lower_bound hn (cayleyAdj S) (S.card : ℝ) lam (Nat.cast_nonneg _) hlam_neg
    (cayleyAdj_symm hn S hsym) (cayleyAdj_reg hn S) (cayley_rayleigh_lower_bound hn S lam hlam)
    c hc

end ProtocolC.SpectralBesselAndCircleAverageSTD
