import ProtocolC.RationalIntervalArithmetic
import ProtocolC.RealTrigAndArcsineBoundsSTD
import ProtocolC.RealAnalyticSTD

/-!
# Protocol C — Real-to-Rational Interval Arithmetic Bridge (`PC-MATHLIB-RATBRIDGE`)

Bridges our pure-`Init` constructive `ProtocolC.RationalIntervalArithmetic` engine directly
into Mathlib's `ℝ`, `Real.sqrt`, `EuclideanSpace ℝ (Fin 2)` (`det2`/`dot2`/`‖·‖²`), and
`Real.sin`/`Real.cos` Taylor enclosures with ZERO `sorry`, ZERO `native_decide`, and ONLY
the standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

1. **Exact Ordered-Field Homomorphism `ratQToReal : RatQ → ℝ` & `RealInInterval`:**
   * `ratQToReal_qZero`, `ratQToReal_qOne`, `ratQToReal_ofNat`, `ratQToReal_ofInt`
   * `ratQToReal_qEq_iff`, `ratQToReal_qLe_iff`, `ratQToReal_qLt_iff`
   * `ratQToReal_qAdd`, `ratQToReal_qNeg`, `ratQToReal_qSub`, `ratQToReal_qMul`
   * `ratQToReal_qMin`, `ratQToReal_qMax`, `ratQToReal_qAbs`
2. **Full Real-Number Soundness of Pure-`Init` Interval Arithmetic & `Vec2I`:**
   * `realInInterval_const`, `realInInterval_of_inInterval`, `realInInterval_add`,
     `realInInterval_neg`, `realInInterval_sub`, `realInInterval_mul`, `realInInterval_sq`,
     `realInInterval_pos_of_lo_pos`, `realInInterval_neg_of_hi_neg`
   * `RealInVec2I`, `realInVec2I_det2I_sound`, `realInVec2I_dot2I_sound`,
     `realInVec2I_sqNorm2I_sound`, `det2I_certifies_real_nonzero`
3. **Actual Real `Real.sqrt` Enclosures from Pure-`Init` Certificates:**
   * `real_sqrt_inInterval_of_sq_bounds`, `real_sqrt_inInterval_of_isSqrtEnclosure`
   * `real_sqrt2_in_sqrt2I`, `real_sqrt3_in_sqrt3I`, `real_sqrt5_in_sqrt5I`,
     `real_sqrt11_in_sqrt11I`, `real_sqrt15_in_sqrt15I`
4. **Actual Real `Real.sin` & `Real.cos` Taylor-Interval Enclosures:**
   * `iSinCubic`, `iCosQuad`
   * `real_sin_in_cubic_bracket`, `real_cos_in_quad_bracket`
-/

namespace ProtocolC.RealToRatIntervalBridge

open ProtocolC.RationalIntervalArithmetic
open ProtocolC.RealTrigAndArcsineBoundsSTD
open scoped InnerProductSpace

/-! ## Section 1: Exact Homomorphism `ratQToReal : RatQ → ℝ` & `RealInInterval` -/

/-- Canonical embedding of a constructive rational `RatQ` into Mathlib's `ℝ`. -/
noncomputable def ratQToReal (q : RatQ) : ℝ :=
  (q.num : ℝ) / (q.den : ℝ)

/-- Real membership in a constructive rational interval `I`: `I.lo ≤ x ≤ I.hi` in `ℝ`. -/
def RealInInterval (x : ℝ) (I : RatInterval) : Prop :=
  ratQToReal I.lo ≤ x ∧ x ≤ ratQToReal I.hi

private lemma ratQ_den_pos_real (q : RatQ) : (0 : ℝ) < (q.den : ℝ) :=
  Nat.cast_pos.mpr q.den_pos

theorem ratQToReal_qZero : ratQToReal qZero = 0 := by
  simp [ratQToReal, qZero]

theorem ratQToReal_qOne : ratQToReal qOne = 1 := by
  simp [ratQToReal, qOne]

theorem ratQToReal_ofNat (n : ℕ) :
    ratQToReal (RationalIntervalArithmetic.ofNat n) = (n : ℝ) := by
  simp [ratQToReal, RationalIntervalArithmetic.ofNat]

theorem ratQToReal_ofInt (z : ℤ) :
    ratQToReal (RationalIntervalArithmetic.ofInt z) = (z : ℝ) := by
  simp [ratQToReal, RationalIntervalArithmetic.ofInt]

theorem ratQToReal_qEq_iff (a b : RatQ) :
    qEq a b ↔ ratQToReal a = ratQToReal b := by
  unfold qEq ratQToReal
  have ha : (a.den : ℝ) ≠ 0 := ne_of_gt (ratQ_den_pos_real a)
  have hb : (b.den : ℝ) ≠ 0 := ne_of_gt (ratQ_den_pos_real b)
  rw [div_eq_div_iff ha hb]
  exact_mod_cast Iff.rfl

theorem ratQToReal_qLe_iff (a b : RatQ) :
    qLe a b ↔ ratQToReal a ≤ ratQToReal b := by
  unfold qLe ratQToReal
  rw [div_le_div_iff₀ (ratQ_den_pos_real a) (ratQ_den_pos_real b)]
  exact_mod_cast Iff.rfl

theorem ratQToReal_qLt_iff (a b : RatQ) :
    qLt a b ↔ ratQToReal a < ratQToReal b := by
  unfold qLt ratQToReal
  rw [div_lt_div_iff₀ (ratQ_den_pos_real a) (ratQ_den_pos_real b)]
  exact_mod_cast Iff.rfl

theorem ratQToReal_qAdd (a b : RatQ) :
    ratQToReal (qAdd a b) = ratQToReal a + ratQToReal b := by
  unfold ratQToReal qAdd
  have ha : (a.den : ℝ) ≠ 0 := ne_of_gt (ratQ_den_pos_real a)
  have hb : (b.den : ℝ) ≠ 0 := ne_of_gt (ratQ_den_pos_real b)
  push_cast
  field_simp [ha, hb]

theorem ratQToReal_qNeg (a : RatQ) :
    ratQToReal (qNeg a) = -ratQToReal a := by
  unfold ratQToReal qNeg
  push_cast
  ring

theorem ratQToReal_qSub (a b : RatQ) :
    ratQToReal (qSub a b) = ratQToReal a - ratQToReal b := by
  unfold qSub
  rw [ratQToReal_qAdd, ratQToReal_qNeg]
  ring

theorem ratQToReal_qMul (a b : RatQ) :
    ratQToReal (qMul a b) = ratQToReal a * ratQToReal b := by
  unfold ratQToReal qMul
  push_cast
  ring

theorem ratQToReal_qMin (a b : RatQ) :
    ratQToReal (qMin a b) = min (ratQToReal a) (ratQToReal b) := by
  unfold qMin
  by_cases h : qLe a b
  · rw [if_pos h, min_eq_left ((ratQToReal_qLe_iff a b).mp h)]
  · have hlt : ratQToReal b < ratQToReal a := by
      have hnot : ¬ ratQToReal a ≤ ratQToReal b := fun hle => h ((ratQToReal_qLe_iff a b).mpr hle)
      exact lt_of_not_ge hnot
    rw [if_neg h, min_eq_right (le_of_lt hlt)]

theorem ratQToReal_qMax (a b : RatQ) :
    ratQToReal (qMax a b) = max (ratQToReal a) (ratQToReal b) := by
  unfold qMax
  by_cases h : qLe a b
  · rw [if_pos h, max_eq_right ((ratQToReal_qLe_iff a b).mp h)]
  · have hlt : ratQToReal b < ratQToReal a := by
      have hnot : ¬ ratQToReal a ≤ ratQToReal b := fun hle => h ((ratQToReal_qLe_iff a b).mpr hle)
      exact lt_of_not_ge hnot
    rw [if_neg h, max_eq_left (le_of_lt hlt)]

theorem ratQToReal_qAbs (a : RatQ) :
    ratQToReal (qAbs a) = |ratQToReal a| := by
  unfold ratQToReal qAbs
  have hden : (0 : ℝ) < (a.den : ℝ) := ratQ_den_pos_real a
  dsimp only
  split
  · rename_i hnn
    have haR : (0 : ℝ) ≤ (a.num : ℝ) := by exact_mod_cast hnn
    rw [abs_of_nonneg (div_nonneg haR (le_of_lt hden))]
  · rename_i hneg
    have haR : (a.num : ℝ) < 0 := by
      have hlt : a.num < 0 := by omega
      exact_mod_cast hlt
    rw [abs_of_neg (div_neg_of_neg_of_pos haR hden), Int.cast_neg, neg_div]

/-! ## Section 2: Full Real-Number Soundness of Pure-`Init` Interval Arithmetic & `Vec2I` -/

theorem realInInterval_const (q : RatQ) :
    RealInInterval (ratQToReal q) (iConst q) :=
  ⟨le_refl _, le_refl _⟩

theorem realInInterval_of_inInterval {q : RatQ} {I : RatInterval}
    (h : InInterval q I) : RealInInterval (ratQToReal q) I :=
  ⟨(ratQToReal_qLe_iff _ _).mp h.1, (ratQToReal_qLe_iff _ _).mp h.2⟩

theorem realInInterval_add {x y : ℝ} {I J : RatInterval}
    (hx : RealInInterval x I) (hy : RealInInterval y J) :
    RealInInterval (x + y) (iAdd I J) := by
  constructor
  · change ratQToReal (qAdd I.lo J.lo) ≤ x + y
    rw [ratQToReal_qAdd]
    linarith [hx.1, hy.1]
  · change x + y ≤ ratQToReal (qAdd I.hi J.hi)
    rw [ratQToReal_qAdd]
    linarith [hx.2, hy.2]

theorem realInInterval_neg {x : ℝ} {I : RatInterval}
    (hx : RealInInterval x I) :
    RealInInterval (-x) (iNeg I) := by
  constructor
  · change ratQToReal (qNeg I.hi) ≤ -x
    rw [ratQToReal_qNeg]
    linarith [hx.2]
  · change -x ≤ ratQToReal (qNeg I.lo)
    rw [ratQToReal_qNeg]
    linarith [hx.1]

theorem realInInterval_sub {x y : ℝ} {I J : RatInterval}
    (hx : RealInInterval x I) (hy : RealInInterval y J) :
    RealInInterval (x - y) (iSub I J) := by
  have h := realInInterval_add hx (realInInterval_neg hy)
  simpa [sub_eq_add_neg, iSub] using h

theorem realInInterval_mul {x y : ℝ} {I J : RatInterval}
    (hx : RealInInterval x I) (hy : RealInInterval y J) :
    RealInInterval (x * y) (iMul I J) := by
  set a := ratQToReal I.lo
  set b := ratQToReal I.hi
  set c := ratQToReal J.lo
  set d := ratQToReal J.hi
  have hax : a ≤ x := hx.1
  have hxb : x ≤ b := hx.2
  have hcy : c ≤ y := hy.1
  have hyd : y ≤ d := hy.2
  have hxy_lo : min (a * y) (b * y) ≤ x * y := by
    by_cases hy0 : 0 ≤ y
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hax hy0)
    · push Not at hy0
      exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hxb (le_of_lt hy0))
  have hxy_hi : x * y ≤ max (a * y) (b * y) := by
    by_cases hy0 : 0 ≤ y
    · exact le_trans (mul_le_mul_of_nonneg_right hxb hy0) (le_max_right _ _)
    · push Not at hy0
      exact le_trans (mul_le_mul_of_nonpos_right hax (le_of_lt hy0)) (le_max_left _ _)
  have hay_lo : min (a * c) (a * d) ≤ a * y := by
    by_cases ha0 : 0 ≤ a
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hcy ha0)
    · push Not at ha0
      exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hyd (le_of_lt ha0))
  have hay_hi : a * y ≤ max (a * c) (a * d) := by
    by_cases ha0 : 0 ≤ a
    · exact le_trans (mul_le_mul_of_nonneg_left hyd ha0) (le_max_right _ _)
    · push Not at ha0
      exact le_trans (mul_le_mul_of_nonpos_left hcy (le_of_lt ha0)) (le_max_left _ _)
  have hby_lo : min (b * c) (b * d) ≤ b * y := by
    by_cases hb0 : 0 ≤ b
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hcy hb0)
    · push Not at hb0
      exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hyd (le_of_lt hb0))
  have hby_hi : b * y ≤ max (b * c) (b * d) := by
    by_cases hb0 : 0 ≤ b
    · exact le_trans (mul_le_mul_of_nonneg_left hyd hb0) (le_max_right _ _)
    · push Not at hb0
      exact le_trans (mul_le_mul_of_nonpos_left hcy (le_of_lt hb0)) (le_max_left _ _)
  constructor
  · change ratQToReal (iMin4 (qMul I.lo J.lo) (qMul I.lo J.hi) (qMul I.hi J.lo) (qMul I.hi J.hi)) ≤
      x * y
    simp only [iMin4, ratQToReal_qMin, ratQToReal_qMul]
    exact le_trans (min_le_min hay_lo hby_lo) hxy_lo
  · change x * y ≤
      ratQToReal (iMax4 (qMul I.lo J.lo) (qMul I.lo J.hi) (qMul I.hi J.lo) (qMul I.hi J.hi))
    simp only [iMax4, ratQToReal_qMax, ratQToReal_qMul]
    exact le_trans hxy_hi (max_le_max hay_hi hby_hi)

theorem realInInterval_sq {x : ℝ} {I : RatInterval}
    (hx : RealInInterval x I) :
    RealInInterval (x ^ 2) (iSq I) := by
  unfold RealInInterval iSq
  by_cases hlo : qLe qZero I.lo
  · simp only [dif_pos hlo]
    have hlo0 : 0 ≤ ratQToReal I.lo := by
      have := (ratQToReal_qLe_iff qZero I.lo).mp hlo
      rwa [ratQToReal_qZero] at this
    rw [ratQToReal_qMul, ratQToReal_qMul]
    constructor <;> nlinarith [hx.1, hx.2]
  · simp only [dif_neg hlo]
    by_cases hhi : qLe I.hi qZero
    · simp only [dif_pos hhi]
      have hhi0 : ratQToReal I.hi ≤ 0 := by
        have := (ratQToReal_qLe_iff I.hi qZero).mp hhi
        rwa [ratQToReal_qZero] at this
      rw [ratQToReal_qMul, ratQToReal_qMul]
      constructor <;> nlinarith [hx.1, hx.2]
    · simp only [dif_neg hhi]
      rw [ratQToReal_qZero, ratQToReal_qMax, ratQToReal_qMul, ratQToReal_qMul]
      refine ⟨sq_nonneg x, ?_⟩
      by_cases hx0 : 0 ≤ x
      · exact le_trans (by nlinarith [hx.2]) (le_max_right _ _)
      · exact le_trans (by nlinarith [hx.1]) (le_max_left _ _)

theorem realInInterval_pos_of_lo_pos {x : ℝ} {I : RatInterval}
    (hpos : qLt qZero I.lo) (hx : RealInInterval x I) : 0 < x := by
  have h1 : 0 < ratQToReal I.lo := by
    have := (ratQToReal_qLt_iff qZero I.lo).mp hpos
    rwa [ratQToReal_qZero] at this
  exact lt_of_lt_of_le h1 hx.1

theorem realInInterval_neg_of_hi_neg {x : ℝ} {I : RatInterval}
    (hneg : qLt I.hi qZero) (hx : RealInInterval x I) : x < 0 := by
  have h1 : ratQToReal I.hi < 0 := by
    have := (ratQToReal_qLt_iff I.hi qZero).mp hneg
    rwa [ratQToReal_qZero] at this
  exact lt_of_le_of_lt hx.2 h1

/-- Real 2D vector membership in a rational interval box `U : Vec2I`. -/
def RealInVec2I (p : EuclideanSpace ℝ (Fin 2)) (U : Vec2I) : Prop :=
  RealInInterval (p 0) U.1 ∧ RealInInterval (p 1) U.2

/-- Real soundness of 2D rational-interval determinant `det2I`. -/
theorem realInVec2I_det2I_sound {p q : EuclideanSpace ℝ (Fin 2)} {U V : Vec2I}
    (hp : RealInVec2I p U) (hq : RealInVec2I q V) :
    RealInInterval (RealTrigAndArcsineBoundsSTD.det2 p q) (det2I U V) :=
  realInInterval_sub (realInInterval_mul hp.1 hq.2) (realInInterval_mul hp.2 hq.1)

/-- Real soundness of 2D rational-interval inner product `dot2I`. -/
theorem realInVec2I_dot2I_sound {p q : EuclideanSpace ℝ (Fin 2)} {U V : Vec2I}
    (hp : RealInVec2I p U) (hq : RealInVec2I q V) :
    RealInInterval ⟪p, q⟫_ℝ (dot2I U V) := by
  have hinner : ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    change q 0 * p 0 + q 1 * p 1 = p 0 * q 0 + p 1 * q 1
    ring
  rw [hinner]
  exact realInInterval_add (realInInterval_mul hp.1 hq.1) (realInInterval_mul hp.2 hq.2)

/-- Real soundness of 2D rational-interval squared norm `sqNorm2I`. -/
theorem realInVec2I_sqNorm2I_sound {p : EuclideanSpace ℝ (Fin 2)} {U : Vec2I}
    (hp : RealInVec2I p U) :
    RealInInterval (‖p‖ ^ 2) (sqNorm2I U) := by
  have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  exact realInInterval_add (realInInterval_sq hp.1) (realInInterval_sq hp.2)

/-- Pure-`Init` interval sign certification guarantees `det2 p q ≠ 0` uniformly over ALL
    real vectors `p ∈ U`, `q ∈ V`. -/
theorem det2I_certifies_real_nonzero {U V : Vec2I}
    (hsign : qLt qZero (det2I U V).lo ∨ qLt (det2I U V).hi qZero) :
    ∀ p q : EuclideanSpace ℝ (Fin 2),
      RealInVec2I p U → RealInVec2I q V → RealTrigAndArcsineBoundsSTD.det2 p q ≠ 0 := by
  intro p q hp hq
  have hmem := realInVec2I_det2I_sound hp hq
  rcases hsign with hpos | hneg
  · exact ne_of_gt (realInInterval_pos_of_lo_pos hpos hmem)
  · exact ne_of_lt (realInInterval_neg_of_hi_neg hneg hmem)

/-! ## Section 3: Actual Real `Real.sqrt` Enclosures from Pure-`Init` Certificates -/

/-- Generic real square-root enclosure from squared endpoint bounds:
    if `0 ≤ I.lo` and `I.lo^2 ≤ d ≤ I.hi^2`, then `Real.sqrt d ∈ I`. -/
theorem real_sqrt_inInterval_of_sq_bounds {d : ℝ} {I : RatInterval}
    (hlo0 : 0 ≤ ratQToReal I.lo)
    (hlo : ratQToReal I.lo ^ 2 ≤ d) (hhi : d ≤ ratQToReal I.hi ^ 2) :
    RealInInterval (Real.sqrt d) I := by
  have hd0 : 0 ≤ d := le_trans (sq_nonneg _) hlo
  have hhi0 : 0 ≤ ratQToReal I.hi := le_trans hlo0 ((ratQToReal_qLe_iff _ _).mp I.valid)
  constructor
  · exact Real.le_sqrt_of_sq_le hlo
  · exact Real.sqrt_le_iff.mpr ⟨hhi0, hhi⟩

/-- Direct lift of any pure-`Init` `IsSqrtEnclosure d I` certificate to `RealInInterval (√d) I`. -/
theorem real_sqrt_inInterval_of_isSqrtEnclosure {d : ℕ} {I : RatInterval}
    (h : IsSqrtEnclosure d I) :
    RealInInterval (Real.sqrt (d : ℝ)) I := by
  rcases h with ⟨hlo0, hlo, hhi⟩
  have hlo0R : 0 ≤ ratQToReal I.lo := by
    have := (ratQToReal_qLe_iff qZero I.lo).mp hlo0
    rwa [ratQToReal_qZero] at this
  have hloR : ratQToReal I.lo ^ 2 ≤ (d : ℝ) := by
    have := (ratQToReal_qLe_iff _ _).mp hlo
    rw [ratQToReal_qMul, ratQToReal_ofNat, ← sq] at this
    exact this
  have hhiR : (d : ℝ) ≤ ratQToReal I.hi ^ 2 := by
    have := (ratQToReal_qLe_iff _ _).mp hhi
    rw [ratQToReal_qMul, ratQToReal_ofNat, ← sq] at this
    exact this
  exact real_sqrt_inInterval_of_sq_bounds hlo0R hloR hhiR

theorem real_sqrt2_in_sqrt2I : RealInInterval (Real.sqrt 2) sqrt2I := by
  simpa using real_sqrt_inInterval_of_isSqrtEnclosure sqrt2I_spec.1

theorem real_sqrt3_in_sqrt3I : RealInInterval (Real.sqrt 3) sqrt3I := by
  simpa using real_sqrt_inInterval_of_isSqrtEnclosure sqrt3I_spec.1

theorem real_sqrt5_in_sqrt5I : RealInInterval (Real.sqrt 5) sqrt5I := by
  simpa using real_sqrt_inInterval_of_isSqrtEnclosure sqrt5I_spec.1

theorem real_sqrt11_in_sqrt11I : RealInInterval (Real.sqrt 11) sqrt11I := by
  simpa using real_sqrt_inInterval_of_isSqrtEnclosure sqrt11I_spec.1

theorem real_sqrt15_in_sqrt15I : RealInInterval (Real.sqrt 15) sqrt15I := by
  simpa using real_sqrt_inInterval_of_isSqrtEnclosure sqrt15I_spec.1

/-! ## Section 4: Actual Real `Real.sin` & `Real.cos` Taylor-Interval Enclosures -/

def qHalf : RatQ := ⟨1, 2, by decide⟩
def qSixth : RatQ := ⟨1, 6, by decide⟩
def qTwentyFourth : RatQ := ⟨1, 24, by decide⟩

/-- Upper bound `max(|I.lo|, |I.hi|)` on `|x|` for all `x ∈ I`. -/
def iAbsMax (I : RatInterval) : RatQ :=
  qMax (qAbs I.lo) (qAbs I.hi)

private lemma iAbsMax_nonneg (I : RatInterval) : qLe qZero (iAbsMax I) :=
  qLe_trans (qZero_le_qAbs I.lo) (le_qMax_left _ _)

private lemma qMul_nonneg_of_nonneg {a b : RatQ} (ha : qLe qZero a) (hb : qLe qZero b) :
    qLe qZero (qMul a b) := by
  have h1 := qMul_le_mul_of_nonneg_left ha hb
  have hz : qEq (qMul a qZero) qZero := qMul_zero a
  exact qLe_trans (qLe_of_qEq (qEq_symm hz)) h1

private lemma qNeg_le_self_of_nonneg {q : RatQ} (h : qLe qZero q) : qLe (qNeg q) q := by
  have hneg : qLe (qNeg q) qZero := by
    have := qNeg_le_neg h
    simpa [qNeg, qZero] using this
  exact qLe_trans hneg h

private lemma iSq_hi_nonneg (J : RatInterval) : qLe qZero (iSq J).hi := by
  unfold iSq
  split
  · rename_i hlo
    exact qMul_nonneg_of_nonneg (qLe_trans hlo J.valid) (qLe_trans hlo J.valid)
  · split
    · exact qZero_le_mul_self J.lo
    · exact qLe_trans (qZero_le_mul_self J.lo) (le_qMax_left _ _)

private lemma sinCubicRem_nonneg (I : RatInterval) :
    qLe qZero (qMul qSixth (qMul (iAbsMax I) (qMul (iAbsMax I) (iAbsMax I)))) := by
  have hM := iAbsMax_nonneg I
  have h6 : qLe qZero qSixth := by decide
  exact qMul_nonneg_of_nonneg h6 (qMul_nonneg_of_nonneg hM (qMul_nonneg_of_nonneg hM hM))

private lemma cosQuadRemHi_nonneg (I : RatInterval) :
    qLe qZero (qMul qTwentyFourth (iSq (iSq I)).hi) := by
  have h24 : qLe qZero qTwentyFourth := by decide
  exact qMul_nonneg_of_nonneg h24 (iSq_hi_nonneg (iSq I))

/-- Rational interval enclosure of `Real.sin x` via the cubic remainder `|sin x - x| ≤ |x|^3 / 6`. -/
def iSinCubic (I : RatInterval) : RatInterval :=
  let M := iAbsMax I
  let rem := qMul qSixth (qMul M (qMul M M))
  iAdd I ⟨qNeg rem, rem, qNeg_le_self_of_nonneg (sinCubicRem_nonneg I)⟩

/-- Rational interval enclosure of `Real.cos x` via `1 - x^2 / 2 ≤ cos x ≤ 1 - x^2 / 2 + x^4 / 24`. -/
def iCosQuad (I : RatInterval) : RatInterval :=
  let S := iSq I
  let Q := iSq S
  let base := iSub (iConst qOne) (iMul (iConst qHalf) S)
  let remHi := qMul qTwentyFourth Q.hi
  iAdd base ⟨qZero, remHi, cosQuadRemHi_nonneg I⟩

/-- **Real Sine Cubic Taylor-Interval Soundness:**
    For any `x ∈ I`, `x - |x|^3 / 6 ≤ Real.sin x ≤ x + |x|^3 / 6` AND
    `RealInInterval (Real.sin x) (iSinCubic I)`. -/
theorem real_sin_in_cubic_bracket {x : ℝ} {I : RatInterval}
    (hx : RealInInterval x I) :
    (x - |x| ^ 3 / 6 ≤ Real.sin x ∧ Real.sin x ≤ x + |x| ^ 3 / 6) ∧
      RealInInterval (Real.sin x) (iSinCubic I) := by
  have hcub := abs_sin_sub_self_le_cube_div_six x
  have hpt : x - |x| ^ 3 / 6 ≤ Real.sin x ∧ Real.sin x ≤ x + |x| ^ 3 / 6 := by
    rcases abs_le.mp hcub with ⟨h1, h2⟩
    constructor <;> linarith
  refine ⟨hpt, ?_⟩
  set M := ratQToReal (iAbsMax I)
  have hM_ge_lo : |ratQToReal I.lo| ≤ M := by
    dsimp only [M, iAbsMax]
    rw [ratQToReal_qMax, ratQToReal_qAbs, ratQToReal_qAbs]
    exact le_max_left _ _
  have hM_ge_hi : |ratQToReal I.hi| ≤ M := by
    dsimp only [M, iAbsMax]
    rw [ratQToReal_qMax, ratQToReal_qAbs, ratQToReal_qAbs]
    exact le_max_right _ _
  have habs_le_M : |x| ≤ M := by
    rw [abs_le]
    have hlo_ge : -M ≤ ratQToReal I.lo := by linarith [neg_abs_le (ratQToReal I.lo)]
    have hhi_le : ratQToReal I.hi ≤ M := by linarith [le_abs_self (ratQToReal I.hi)]
    exact ⟨le_trans hlo_ge hx.1, le_trans hx.2 hhi_le⟩
  have hcube_le : |x| ^ 3 / 6 ≤ M ^ 3 / 6 := by
    have h1 : |x| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg x) habs_le_M 3
    linarith
  have hrem_eq :
      ratQToReal (qMul qSixth (qMul (iAbsMax I) (qMul (iAbsMax I) (iAbsMax I)))) =
        M ^ 3 / 6 := by
    rw [ratQToReal_qMul, ratQToReal_qMul, ratQToReal_qMul]
    have h6 : ratQToReal qSixth = (1 / 6 : ℝ) := by norm_num [ratQToReal, qSixth]
    rw [h6]
    ring
  have hrem_in :
      RealInInterval (Real.sin x - x)
        ⟨qNeg (qMul qSixth (qMul (iAbsMax I) (qMul (iAbsMax I) (iAbsMax I)))),
         qMul qSixth (qMul (iAbsMax I) (qMul (iAbsMax I) (iAbsMax I))),
         qNeg_le_self_of_nonneg (sinCubicRem_nonneg I)⟩ := by
    constructor
    · change ratQToReal (qNeg _) ≤ Real.sin x - x
      rw [ratQToReal_qNeg, hrem_eq]
      linarith [hpt.1]
    · change Real.sin x - x ≤ ratQToReal _
      rw [hrem_eq]
      linarith [hpt.2]
  have hsum := realInInterval_add hx hrem_in
  have heq : x + (Real.sin x - x) = Real.sin x := by ring
  rw [heq] at hsum
  exact hsum

/-- **Real Cosine Quadratic/Quartic Taylor-Interval Soundness:**
    For any `x ∈ I`, `1 - x^2 / 2 ≤ Real.cos x ≤ 1 - x^2 / 2 + x^4 / 24` AND
    `RealInInterval (Real.cos x) (iCosQuad I)`. -/
theorem real_cos_in_quad_bracket {x : ℝ} {I : RatInterval}
    (hx : RealInInterval x I) :
    (1 - x ^ 2 / 2 ≤ Real.cos x ∧ Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24) ∧
      RealInInterval (Real.cos x) (iCosQuad I) := by
  have hlo : 1 - x ^ 2 / 2 ≤ Real.cos x := one_sub_sq_div_two_le_cos x
  have hhi : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 :=
    cos_le_one_sub_sq_div_two_add_fourth x
  refine ⟨⟨hlo, hhi⟩, ?_⟩
  have hx2 : RealInInterval (x ^ 2) (iSq I) := realInInterval_sq hx
  have hx4 : RealInInterval ((x ^ 2) ^ 2) (iSq (iSq I)) := realInInterval_sq hx2
  have hhalf : RealInInterval (1 / 2 : ℝ) (iConst qHalf) := by
    have h := realInInterval_const qHalf
    have heq : ratQToReal qHalf = (1 / 2 : ℝ) := by norm_num [ratQToReal, qHalf]
    rwa [heq] at h
  have hone : RealInInterval (1 : ℝ) (iConst qOne) := by
    have h := realInInterval_const qOne
    rwa [ratQToReal_qOne] at h
  have hbase : RealInInterval (1 - (1 / 2 : ℝ) * x ^ 2)
      (iSub (iConst qOne) (iMul (iConst qHalf) (iSq I))) :=
    realInInterval_sub hone (realInInterval_mul hhalf hx2)
  have hbase' : RealInInterval (1 - x ^ 2 / 2)
      (iSub (iConst qOne) (iMul (iConst qHalf) (iSq I))) := by
    have : (1 - (1 / 2 : ℝ) * x ^ 2) = 1 - x ^ 2 / 2 := by ring
    rwa [this] at hbase
  have h24 : ratQToReal qTwentyFourth = (1 / 24 : ℝ) := by
    norm_num [ratQToReal, qTwentyFourth]
  have hrem_hi : x ^ 4 / 24 ≤ ratQToReal (qMul qTwentyFourth (iSq (iSq I)).hi) := by
    rw [ratQToReal_qMul, h24]
    have hx4_le : x ^ 4 ≤ ratQToReal (iSq (iSq I)).hi := by
      have hpow : (x ^ 2) ^ 2 = x ^ 4 := by ring
      rw [← hpow]
      exact hx4.2
    linarith
  have hrem_in :
      RealInInterval (Real.cos x - (1 - x ^ 2 / 2))
        ⟨qZero, qMul qTwentyFourth (iSq (iSq I)).hi, cosQuadRemHi_nonneg I⟩ := by
    constructor
    · change ratQToReal qZero ≤ Real.cos x - (1 - x ^ 2 / 2)
      rw [ratQToReal_qZero]
      linarith
    · change Real.cos x - (1 - x ^ 2 / 2) ≤ ratQToReal (qMul qTwentyFourth (iSq (iSq I)).hi)
      linarith
  have hsum := realInInterval_add hbase' hrem_in
  have heq : (1 - x ^ 2 / 2) + (Real.cos x - (1 - x ^ 2 / 2)) = Real.cos x := by ring
  rw [heq] at hsum
  exact hsum

end ProtocolC.RealToRatIntervalBridge
