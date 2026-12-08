import ProtocolC.SpectralBesselAndCircleAverageSTD
import ProtocolC.RealTrigAndArcsineBoundsSTD
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Protocol C — Real Radial Variation, Right-Limit Obstruction & Circle-Average Continuity

Kernel-verifies the real-analytic core of `D4_RADIAL_VARIATION` and `Tree3D4WildAtZero`
in Lean 4 + Mathlib with ZERO `sorry`, ZERO `native_decide`, and ONLY the standard Lean
axioms `[propext, Classical.choice, Quot.sound]`:

1. **Right-Limit Oscillation Impossibility & Universal Continuous-Fit Error Floor (`D4`):**
   * `no_right_limit_of_persistent_oscillation`
   * `fit_error_near_zero_of_right_limit`
   * `sup_error_ge_half_jump_of_right_limit`
   * `sup_error_ge_six_div_two_pow_of_right_limit`
   * `continuous_at_zero_fit_error_ge_half_jump`
2. **Unbounded / Infinite Total Variation on Shrinking Disjoint Annuli (`D4`):**
   * `partial_variation_ge_mul`
   * `shifted_partial_variation_ge_mul`
   * `unbounded_variation_near_zero`
   * `persistent_oscillation_of_shrinking_annuli`
   * `no_right_limit_of_shrinking_annuli`
   * `sup_error_ge_half_jump_of_shrinking_annuli`
3. **`1`-Lipschitz Continuity of `circleAvg N` & Finite Trigonometric/Ordinary Sums (`STD-14`/`STD-16`):**
   * `abs_cos_sub_cos_le`
   * `circleAvg_lipschitz_one`, `circleAvg_lipschitzWith_one`, `circleAvg_continuous`
   * `finiteCosSum`, `finite_cos_sum_continuous_and_right_limit`,
     `finite_cos_sum_cannot_fit_oscillation`
-/

namespace ProtocolC.RealRadialVariationAndContinuitySTD

open ProtocolC.FourierAndPlaneGeometrySTD
open ProtocolC.SpectralBesselAndCircleAverageSTD

/-! ## Section 1: Right-Limit Oscillation Impossibility & Universal Fit Error Floor (`D4`) -/

private lemma eventually_close_of_tendsto_right {g : ℝ → ℝ} {L η : ℝ}
    (hg : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ x ∈ Set.Ioo 0 ε₀, |g x - L| < η := by
  rcases Metric.tendsto_nhdsWithin_nhds.mp hg η hη with ⟨ε₀, hε₀, hclose⟩
  refine ⟨ε₀, hε₀, ?_⟩
  intro x hx
  have hmem : x ∈ Set.Ioi (0 : ℝ) := hx.1
  have hdist0 : dist x 0 < ε₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact hx.2
  have hres := hclose hmem hdist0
  rwa [Real.dist_eq] at hres

/-- **No Right Limit Under Persistent Oscillation (`D4`):**
    If `f : ℝ → ℝ` has persistent oscillation of amplitude `δ > 0` on every `(0, ε)`,
    then `f` admits NO finite right limit `lim_{r → 0⁺} f(r)`. -/
theorem no_right_limit_of_persistent_oscillation {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hosc : ∀ ε > 0, ∃ x ∈ Set.Ioo 0 ε, ∃ y ∈ Set.Ioo 0 ε, δ ≤ |f x - f y|) :
    ¬ ∃ L : ℝ, Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  rintro ⟨L, hL⟩
  rcases eventually_close_of_tendsto_right hL (by linarith : 0 < δ / 2) with ⟨ε₀, hε₀, hclose⟩
  rcases hosc ε₀ hε₀ with ⟨x, hx, y, hy, hjump⟩
  have hfx := hclose x hx
  have hfy := hclose y hy
  have htri : |f x - f y| ≤ |f x - L| + |f y - L| := by
    have h1 : f x - f y = (f x - L) - (f y - L) := by ring
    rw [h1]
    exact abs_sub (f x - L) (f y - L)
  linarith

/-- **Pointwise Near-Zero Fit Error Witness (`D4`):**
    For any `g : ℝ → ℝ` with a finite right limit at `0`, every `ε > 0`, and every `η > 0`,
    there exists `x ∈ (0, ε)` where `δ / 2 - η < |f x - g x|`. -/
theorem fit_error_near_zero_of_right_limit {f g : ℝ → ℝ} {δ L ε η : ℝ}
    (hosc : ∀ ε' > 0, ∃ x ∈ Set.Ioo 0 ε', ∃ y ∈ Set.Ioo 0 ε', δ ≤ |f x - f y|)
    (hg : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ x ∈ Set.Ioo 0 ε, δ / 2 - η < |f x - g x| := by
  rcases eventually_close_of_tendsto_right hg hη with ⟨ε₀, hε₀, hclose⟩
  have hmin_pos : 0 < min ε ε₀ := lt_min hε hε₀
  rcases hosc (min ε ε₀) hmin_pos with ⟨x, hx, y, hy, hjump⟩
  have hxε : x ∈ Set.Ioo 0 ε := ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left ε ε₀)⟩
  have hyε : y ∈ Set.Ioo 0 ε := ⟨hy.1, lt_of_lt_of_le hy.2 (min_le_left ε ε₀)⟩
  have hx₀ : x ∈ Set.Ioo 0 ε₀ := ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_right ε ε₀)⟩
  have hy₀ : y ∈ Set.Ioo 0 ε₀ := ⟨hy.1, lt_of_lt_of_le hy.2 (min_le_right ε ε₀)⟩
  have hgx := hclose x hx₀
  have hgy := hclose y hy₀
  have hgxy : |g x - g y| < 2 * η := by
    have h1 : g x - g y = (g x - L) - (g y - L) := by ring
    have htri : |g x - g y| ≤ |g x - L| + |g y - L| := by
      rw [h1]; exact abs_sub (g x - L) (g y - L)
    linarith
  have htri_all : |f x - f y| ≤ |f x - g x| + |g x - g y| + |f y - g y| := by
    have h1 : f x - f y = (f x - g x) + (g x - g y) + (g y - f y) := by ring
    rw [h1]
    have h2 : |(f x - g x) + (g x - g y) + (g y - f y)| ≤
        |(f x - g x) + (g x - g y)| + |g y - f y| := abs_add_le _ _
    have h3 : |(f x - g x) + (g x - g y)| ≤ |f x - g x| + |g x - g y| := abs_add_le _ _
    rw [abs_sub_comm (g y) (f y)] at h2
    linarith
  by_cases hbig : δ / 2 - η < |f x - g x|
  · exact ⟨x, hxε, hbig⟩
  · refine ⟨y, hyε, ?_⟩
    linarith

/-- **Universal Supremum Fit Error Floor (`δ / 2 ≤ E`):**
    If `f` oscillates persistently by `≥ δ` near `0` and `g` has a finite right limit at `0`,
    then any uniform error bound `|f x - g x| ≤ E` on `(0, ε)` satisfies `δ / 2 ≤ E`. -/
theorem sup_error_ge_half_jump_of_right_limit {f g : ℝ → ℝ} {δ L ε E : ℝ}
    (hosc : ∀ ε' > 0, ∃ x ∈ Set.Ioo 0 ε', ∃ y ∈ Set.Ioo 0 ε', δ ≤ |f x - f y|)
    (hg : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (hε : 0 < ε) (hbound : ∀ x ∈ Set.Ioo 0 ε, |f x - g x| ≤ E) :
    δ / 2 ≤ E := by
  by_contra hlt
  push Not at hlt
  have hη : 0 < (δ / 2 - E) / 2 := by linarith
  rcases fit_error_near_zero_of_right_limit hosc hg hε hη with ⟨x, hx, hgt⟩
  have hle := hbound x hx
  linarith

/-- Specialization to the `D4` dyadic jump `δ = 12 / 2^T`: every right-limit fit has
    uniform error at least `6 / 2^T` on every `(0, ε)`. -/
theorem sup_error_ge_six_div_two_pow_of_right_limit {f g : ℝ → ℝ} {L ε E : ℝ} (T : ℕ)
    (hosc : ∀ ε' > 0, ∃ x ∈ Set.Ioo 0 ε', ∃ y ∈ Set.Ioo 0 ε', 12 / (2 : ℝ) ^ T ≤ |f x - f y|)
    (hg : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (hε : 0 < ε) (hbound : ∀ x ∈ Set.Ioo 0 ε, |f x - g x| ≤ E) :
    6 / (2 : ℝ) ^ T ≤ E := by
  have hhalf := sup_error_ge_half_jump_of_right_limit hosc hg hε hbound
  have heq : (12 / (2 : ℝ) ^ T) / 2 = 6 / (2 : ℝ) ^ T := by ring
  linarith

/-- Corollary for any function `g : ℝ → ℝ` continuous at `0`: uniform approximation error
    on any `(0, ε)` is at least `δ / 2`. -/
theorem continuous_at_zero_fit_error_ge_half_jump {f g : ℝ → ℝ} {δ ε E : ℝ}
    (hosc : ∀ ε' > 0, ∃ x ∈ Set.Ioo 0 ε', ∃ y ∈ Set.Ioo 0 ε', δ ≤ |f x - f y|)
    (hg : ContinuousAt g 0) (hε : 0 < ε)
    (hbound : ∀ x ∈ Set.Ioo 0 ε, |f x - g x| ≤ E) :
    δ / 2 ≤ E :=
  sup_error_ge_half_jump_of_right_limit hosc (hg.tendsto.mono_left nhdsWithin_le_nhds) hε hbound

/-! ## Section 2: Unbounded / Infinite Total Variation on Shrinking Disjoint Annuli (`D4`) -/

/-- Partial variation lower bound: `N` jumps of size `≥ δ` accumulate variation `≥ N * δ`. -/
theorem partial_variation_ge_mul {f : ℝ → ℝ} {r s : ℕ → ℝ} {δ : ℝ}
    (hjump : ∀ n : ℕ, δ ≤ |f (r n) - f (s n)|) (N : ℕ) :
    (N : ℝ) * δ ≤ ∑ k ∈ Finset.range N, |f (r k) - f (s k)| := by
  calc
    (N : ℝ) * δ = ∑ _k ∈ Finset.range N, δ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range N, |f (r k) - f (s k)| :=
      Finset.sum_le_sum (fun k _ => hjump k)

/-- Shifted partial variation lower bound starting at index `N₀`. -/
theorem shifted_partial_variation_ge_mul {f : ℝ → ℝ} {r s : ℕ → ℝ} {δ : ℝ}
    (hjump : ∀ n : ℕ, δ ≤ |f (r n) - f (s n)|) (N₀ N : ℕ) :
    (N : ℝ) * δ ≤ ∑ k ∈ Finset.range N, |f (r (N₀ + k)) - f (s (N₀ + k))| := by
  calc
    (N : ℝ) * δ = ∑ _k ∈ Finset.range N, δ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range N, |f (r (N₀ + k)) - f (s (N₀ + k))| :=
      Finset.sum_le_sum (fun k _ => hjump (N₀ + k))

/-- **Unbounded / Infinite Total Variation Near Zero (`D4`):**
    Given sequences `r n, s n > 0` tending to `0` with uniform jumps `|f (r n) - f (s n)| ≥ δ > 0`,
    for every `ε > 0` and every `M : ℝ`, there exist `N₀, N : ℕ` such that all `2N` sample
    points `r (N₀ + k), s (N₀ + k)` (`k < N`) lie inside `(0, ε)` and their accumulated
    variation is at least `M`. -/
theorem unbounded_variation_near_zero {f : ℝ → ℝ} {r s : ℕ → ℝ} {δ : ℝ}
    (hr_pos : ∀ n : ℕ, 0 < r n) (hs_pos : ∀ n : ℕ, 0 < s n)
    (hr0 : Filter.Tendsto r Filter.atTop (nhds 0))
    (hs0 : Filter.Tendsto s Filter.atTop (nhds 0))
    (hδ : 0 < δ) (hjump : ∀ n : ℕ, δ ≤ |f (r n) - f (s n)|) :
    ∀ ε > 0, ∀ M : ℝ, ∃ N₀ N : ℕ,
      (∀ k < N, r (N₀ + k) ∈ Set.Ioo 0 ε ∧ s (N₀ + k) ∈ Set.Ioo 0 ε) ∧
      M ≤ ∑ k ∈ Finset.range N, |f (r (N₀ + k)) - f (s (N₀ + k))| := by
  intro ε hε M
  rcases Metric.tendsto_atTop.mp hr0 ε hε with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp hs0 ε hε with ⟨N₂, hN₂⟩
  let N₀ := max N₁ N₂
  rcases exists_nat_gt (M / δ) with ⟨N, hN⟩
  refine ⟨N₀, N, ?_, ?_⟩
  · intro k _
    have hge1 : N₁ ≤ N₀ + k := le_trans (le_max_left N₁ N₂) (Nat.le_add_right N₀ k)
    have hge2 : N₂ ≤ N₀ + k := le_trans (le_max_right N₁ N₂) (Nat.le_add_right N₀ k)
    have hr_lt : r (N₀ + k) < ε := by
      have h := hN₁ (N₀ + k) hge1
      rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos (N₀ + k))] at h
      exact h
    have hs_lt : s (N₀ + k) < ε := by
      have h := hN₂ (N₀ + k) hge2
      rw [Real.dist_eq, sub_zero, abs_of_pos (hs_pos (N₀ + k))] at h
      exact h
    exact ⟨⟨hr_pos (N₀ + k), hr_lt⟩, ⟨hs_pos (N₀ + k), hs_lt⟩⟩
  · have hM_lt : M < (N : ℝ) * δ := by
      rwa [div_lt_iff₀ hδ] at hN
    exact le_trans (le_of_lt hM_lt) (shifted_partial_variation_ge_mul hjump N₀ N)

/-- Shrinking positive annuli with uniform jump `≥ δ` immediately imply persistent
    oscillation of amplitude `≥ δ` on every `(0, ε)`. -/
theorem persistent_oscillation_of_shrinking_annuli {f : ℝ → ℝ} {r s : ℕ → ℝ} {δ : ℝ}
    (hr_pos : ∀ n : ℕ, 0 < r n) (hs_pos : ∀ n : ℕ, 0 < s n)
    (hr0 : Filter.Tendsto r Filter.atTop (nhds 0))
    (hs0 : Filter.Tendsto s Filter.atTop (nhds 0))
    (hjump : ∀ n : ℕ, δ ≤ |f (r n) - f (s n)|) :
    ∀ ε > 0, ∃ x ∈ Set.Ioo 0 ε, ∃ y ∈ Set.Ioo 0 ε, δ ≤ |f x - f y| := by
  intro ε hε
  rcases Metric.tendsto_atTop.mp hr0 ε hε with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp hs0 ε hε with ⟨N₂, hN₂⟩
  let n := max N₁ N₂
  have hr_lt : r n < ε := by
    have h := hN₁ n (le_max_left N₁ N₂)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)] at h
  have hs_lt : s n < ε := by
    have h := hN₂ n (le_max_right N₁ N₂)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hs_pos n)] at h
  exact ⟨r n, ⟨hr_pos n, hr_lt⟩, s n, ⟨hs_pos n, hs_lt⟩, hjump n⟩

/-- Shrinking-annuli corollary: no finite right limit exists at `0⁺`. -/
theorem no_right_limit_of_shrinking_annuli {f : ℝ → ℝ} {r s : ℕ → ℝ} {δ : ℝ}
    (hr_pos : ∀ n : ℕ, 0 < r n) (hs_pos : ∀ n : ℕ, 0 < s n)
    (hr0 : Filter.Tendsto r Filter.atTop (nhds 0))
    (hs0 : Filter.Tendsto s Filter.atTop (nhds 0))
    (hδ : 0 < δ) (hjump : ∀ n : ℕ, δ ≤ |f (r n) - f (s n)|) :
    ¬ ∃ L : ℝ, Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
  no_right_limit_of_persistent_oscillation hδ
    (persistent_oscillation_of_shrinking_annuli hr_pos hs_pos hr0 hs0 hjump)

/-- Shrinking-annuli corollary: any fit `g` with a finite right limit at `0⁺` suffers
    uniform approximation error `≥ δ / 2` on every `(0, ε)`. -/
theorem sup_error_ge_half_jump_of_shrinking_annuli {f g : ℝ → ℝ} {r s : ℕ → ℝ} {δ L ε E : ℝ}
    (hr_pos : ∀ n : ℕ, 0 < r n) (hs_pos : ∀ n : ℕ, 0 < s n)
    (hr0 : Filter.Tendsto r Filter.atTop (nhds 0))
    (hs0 : Filter.Tendsto s Filter.atTop (nhds 0))
    (hjump : ∀ n : ℕ, δ ≤ |f (r n) - f (s n)|)
    (hg : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (hε : 0 < ε) (hbound : ∀ x ∈ Set.Ioo 0 ε, |f x - g x| ≤ E) :
    δ / 2 ≤ E :=
  sup_error_ge_half_jump_of_right_limit
    (persistent_oscillation_of_shrinking_annuli hr_pos hs_pos hr0 hs0 hjump) hg hε hbound

/-! ## Section 3: `1`-Lipschitz Continuity of `circleAvg N` & Finite Cosine Sums (`STD-14`/`STD-16`) -/

/-- Exact `1`-Lipschitz bound on cosine: `|Real.cos a - Real.cos b| ≤ |a - b|`. -/
theorem abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [Real.cos_sub_cos]
  have h1 : |-2 * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2)| =
      2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h1]
  have hsin1 : |Real.sin ((a + b) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hsin2 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin2
  calc
    2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)|
        ≤ 2 * 1 * (|a - b| / 2) := by
          have hstep1 : 2 * |Real.sin ((a + b) / 2)| ≤ 2 * 1 := by linarith
          have hstep2 : 2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)| ≤
              2 * 1 * |Real.sin ((a - b) / 2)| :=
            mul_le_mul_of_nonneg_right hstep1 (abs_nonneg _)
          have hstep3 : 2 * 1 * |Real.sin ((a - b) / 2)| ≤ 2 * 1 * (|a - b| / 2) :=
            mul_le_mul_of_nonneg_left hsin2 (by norm_num)
          exact le_trans hstep2 hstep3
    _ = |a - b| := by ring

/-- **`1`-Lipschitz Continuity of Discrete Circle Averages (`STD-14`/`STD-16`):**
    For every `N ≥ 1` and `ξ, η ∈ ℝ²`, `|circleAvg N ξ - circleAvg N η| ≤ dist ξ η`. -/
theorem circleAvg_lipschitz_one {N : ℕ} (hN : 0 < N) (ξ η : EuclideanSpace ℝ (Fin 2)) :
    |circleAvg N ξ - circleAvg N η| ≤ dist ξ η := by
  unfold circleAvg
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (div_pos one_pos hNR)]
  have hterm : ∀ k : Fin N,
      |Real.cos (inner ℝ ξ (unitCirclePt (2 * Real.pi * (k.val : ℝ) / (N : ℝ)))) -
        Real.cos (inner ℝ η (unitCirclePt (2 * Real.pi * (k.val : ℝ) / (N : ℝ))))| ≤
        dist ξ η := by
    intro k
    let u := unitCirclePt (2 * Real.pi * (k.val : ℝ) / (N : ℝ))
    have hcos := abs_cos_sub_cos_le (inner ℝ ξ u) (inner ℝ η u)
    have hsub : inner ℝ ξ u - inner ℝ η u = inner ℝ (ξ - η) u := (inner_sub_left ξ η u).symm
    have hcs : |inner ℝ (ξ - η) u| ≤ ‖ξ - η‖ * ‖u‖ := abs_real_inner_le_norm (ξ - η) u
    have hu : ‖u‖ = 1 := unitCirclePt_norm_eq_one _
    rw [← hsub, hu, mul_one, ← dist_eq_norm] at hcs
    exact le_trans hcos hcs
  calc
    (1 / (N : ℝ)) *
        |∑ k : Fin N,
          (Real.cos (inner ℝ ξ (unitCirclePt (2 * Real.pi * (k.val : ℝ) / (N : ℝ)))) -
            Real.cos (inner ℝ η (unitCirclePt (2 * Real.pi * (k.val : ℝ) / (N : ℝ)))))|
        ≤ (1 / (N : ℝ)) *
            ∑ k : Fin N,
              |Real.cos (inner ℝ ξ (unitCirclePt (2 * Real.pi * (k.val : ℝ) / (N : ℝ)))) -
                Real.cos (inner ℝ η (unitCirclePt (2 * Real.pi * (k.val : ℝ) / (N : ℝ))))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ _k : Fin N, dist ξ η :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hterm k)) (by positivity)
    _ = dist ξ η := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hNR]

/-- Mathlib `LipschitzWith 1` packaging of `circleAvg_lipschitz_one`. -/
theorem circleAvg_lipschitzWith_one {N : ℕ} (hN : 0 < N) :
    LipschitzWith 1 (circleAvg N) := by
  refine LipschitzWith.of_dist_le_mul (fun ξ η => ?_)
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact circleAvg_lipschitz_one hN ξ η

/-- Global continuity of `circleAvg N` on `EuclideanSpace ℝ (Fin 2)` for every `N ≥ 1`. -/
theorem circleAvg_continuous {N : ℕ} (hN : 0 < N) : Continuous (circleAvg N) :=
  (circleAvg_lipschitzWith_one hN).continuous

/-- Finite radial cosine sum `g(r) = ∑ j : Fin K, c j * cos(ω j * r)`. -/
noncomputable def finiteCosSum (K : ℕ) (c ω : Fin K → ℝ) (r : ℝ) : ℝ :=
  ∑ j : Fin K, c j * Real.cos (ω j * r)

/-- Every finite radial cosine sum is globally continuous on `ℝ` and has exact right limit
    `∑ j, c j` as `r → 0⁺`. -/
theorem finite_cos_sum_continuous_and_right_limit (K : ℕ) (c ω : Fin K → ℝ) :
    Continuous (finiteCosSum K c ω) ∧
      Filter.Tendsto (finiteCosSum K c ω) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ j : Fin K, c j)) := by
  have hcont : Continuous (finiteCosSum K c ω) := by
    unfold finiteCosSum
    refine continuous_finset_sum Finset.univ (fun j _ => ?_)
    exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  refine ⟨hcont, ?_⟩
  have h0 : finiteCosSum K c ω 0 = ∑ j : Fin K, c j := by
    simp [finiteCosSum]
  rw [← h0]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- **No Finite Cosine Sum Can Fit Persistent Oscillation Near `0`:**
    Any uniform approximation bound `|f x - finiteCosSum K c ω x| ≤ E` on `(0, ε)` must
    satisfy `δ / 2 ≤ E` (and for every `E < δ / 2`, there is a witness `x ∈ (0, ε)` where
    `E < |f x - finiteCosSum K c ω x|`). -/
theorem finite_cos_sum_cannot_fit_oscillation {f : ℝ → ℝ} {δ ε : ℝ}
    (hosc : ∀ ε' > 0, ∃ x ∈ Set.Ioo 0 ε', ∃ y ∈ Set.Ioo 0 ε', δ ≤ |f x - f y|)
    (K : ℕ) (c ω : Fin K → ℝ) (hε : 0 < ε) :
    (∀ E : ℝ, (∀ x ∈ Set.Ioo 0 ε, |f x - finiteCosSum K c ω x| ≤ E) → δ / 2 ≤ E) ∧
      (∀ E : ℝ, E < δ / 2 → ∃ x ∈ Set.Ioo 0 ε, E < |f x - finiteCosSum K c ω x|) := by
  have hlim := (finite_cos_sum_continuous_and_right_limit K c ω).2
  refine ⟨fun E hbound => sup_error_ge_half_jump_of_right_limit hosc hlim hε hbound, ?_⟩
  intro E hE
  have hη : 0 < δ / 2 - E := by linarith
  rcases fit_error_near_zero_of_right_limit hosc hlim hε hη with ⟨x, hx, hgt⟩
  refine ⟨x, hx, ?_⟩
  linarith

end ProtocolC.RealRadialVariationAndContinuitySTD
