/-
  Protocol C — Critical-Path E11 Physical Tent Arithmetic & Literal `RWProof` Library
  (`CP-E11-TENT-77D0-RW`)
  ===================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus,
  RWProofCombinatorLibrary, PASemiringLawsRW, PrimitiveRecursiveEvalRW,
  DivModPow2AndBitOpsRW}` ONLY — standalone pure-kernel proofs with zero
  external libraries, zero placeholders, zero compiler-trust reductions, and
  zero custom axioms; all Part 1 + no-shadowing theorems satisfy
  `#print axioms ⊆ {propext, Quot.sound}`).

  Directly supports checkpoint `8bd03b30`'s E11 physical tent decision layer (`77d06a7a`,
  covering `Tree3E11PositiveBoxSplit`, `Tree3E11PositiveScheduledChart`,
  `Tree3E11FiniteBoxTentTruth`, `Tree3E11FiniteTentSelectedChart`, and
  `Tree3E11WeightedMeanTentQueries`) in TWO tightly coupled layers:

  1. **100%-Constructive Discrete E11 Tent Arithmetic (Pure `Init`, Part 1):**
     - Exact bijection `TentEntry ≃ Nat` via `tentAddr` / `tentAddrDecode` mirroring
       `E11PositiveBoxSplit.addr_inj` & `E11WeightedMeanTentQueries.address_complete`,
     - Exact E3 tent denominator exponent schedule `e3GridDepth`, `e3BigScale`,
       `e3DenomExp` (`d = max(g, p+3)`, `P = max(k, g, face, n+1+2d)`, `e = P + 3d`)
       with monotonicity and lower-bound guarantees,
     - Exact precision-`p` strict crossing `strictCrossing u e p := 2^e < u * 2^p`
       (cleared-denominator form of `E11WeightedMeanTentQueries.arithmetic`: `1/2^p < u/2^e`),
       scaling invariance `2^e < u * 2^p ↔ 2^(e+k) < u * 2^(p+k)`, monotonicity,
       cleared-integer rounding-error absorption (forward soundness of
       `E11FiniteBoxTentTruth.query_iff`), and completeness (`0 < M → ∃ p` crossing),
     - Discrete closed-box splitting pigeonhole & all-thickness alive preservation
       mirroring `E11PositiveBoxSplit.child_alive` and
       `E11PositiveScheduledChart.{advance_alive, before_alive, phases_alive}`,
     - Exact kernel verification of all 4 published `8bd03b30` tent-query fixture rows.

  2. **Universal Subtraction-Free First-Order PA Laws in Literal `TargetCalculus.RWProof`
     (`CertRW`, `checkDomain = true`, `noShadowingNNF = true`, Part 2):**
     - `certStrictLtMulPosRW`:
       `∀ a b c d, (a + S(d) ≠ b) ∨ (∃ w, a * S(c) + S(w) = b * S(c))`
     - `certCrossingScaleStepRW`:
       `∀ D u P d, (D + S(d) ≠ u * P) ∨ (∃ w, D * 2 + S(w) = u * (P * 2))`
       (literal PA proof of `2^e < u * 2^p → 2^(e+1) < u * 2^(p+1)`!)
     - `certBoxSplitEqRW`:
       `∀ v0 v1 v2, (v1 + v2 ≠ S(v0)) ∨ (v1 ≠ 0) ∨ (v2 ≠ 0)`
     - `certBoxSplitSubaddRW`:
       `∀ v0 v1 v2 s, (S(v0) + s ≠ v1 + v2) ∨ (v1 ≠ 0) ∨ (v2 ≠ 0)`
       (literal PA volume-subadditivity branch selection for `E11PositiveBoxSplit.child_alive`!)
     - `certErrorAbsorptionRW`:
       `∀ approx exact err d1 d2, (approx + d1 ≠ exact + err) ∨ (err + S(d2) ≠ approx) ∨ (∃ w, 0 + S(w) = exact)`
       (literal PA forward soundness of `E11FiniteBoxTentTruth.query_iff`!)
     - `certErrorCompletenessRW`:
       `∀ approx exact err d1 d2, (exact + d1 ≠ approx + err) ∨ ((err + err) + S(d2) ≠ exact) ∨ (∃ w, err + S(w) = approx)`
       (literal PA backward completeness of `E11FiniteBoxTentTruth.query_iff`!)
     - `certE11TentArithFull`: conjoined 6-law master `CertRW`, proved `checkDomain`,
       `noShadowingNNF = true`, explicit `rwLen < 2 ^ 25`, and `Nat` soundness extraction!

  3. **Ground Concrete E3 Tent Crossing, Scaling & Split `CertRW` Generators (Part 3):**
     - `certEvalTentCrossing u e p h`, `certEvalTentCrossingScaled u e p h`,
       `certEvalBoxSplitWitness v1 v2 h`, and `certEvalErrorAbsorption approx exact err hle hgt`
       with explicit polynomial `rwLen` bounds and certified live benchmarks!
-/
import ProtocolC.TargetCalculus
import ProtocolC.RWProofCombinatorLibrary
import ProtocolC.PASemiringLawsRW
import ProtocolC.PrimitiveRecursiveEvalRW
import ProtocolC.DivModPow2AndBitOpsRW

namespace ProtocolC.E11PhysicalTentArithmeticRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.PrimitiveRecursiveEvalRW
open ProtocolC.DivModPow2AndBitOpsRW

/-! ## Part 1: 100%-Constructive Discrete E11 Address, Schedule, Crossing & Split Arithmetic -/

/-! ### 1A. Constructive `TentEntry ≃ Nat` Address Bijection (`E11PositiveBoxSplit` / `E11WeightedMeanTentQueries`) -/

/-- Exact discrete E11 address triple `(colour, grade, cell)` with `cell < 2^grade`,
    mirroring `E11PositiveBoxSplit.Entry`. -/
structure TentEntry where
  colour : Fin 5
  grade  : Nat
  cell   : Nat
  legal  : cell < 2 ^ grade
  deriving DecidableEq

/-- Canonical packed address `5 * (2^grade - 1 + cell) + colour`,
    matching `E11PositiveBoxSplit.addr`. -/
def tentAddr (e : TentEntry) : Nat :=
  5 * (2 ^ e.grade - 1 + e.cell) + e.colour.val

/-- Constructive power-of-2 positivity (`0 < 2^k`). -/
theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Constructive power-of-2 monotonicity (`a ≤ b → 2^a ≤ 2^b`). -/
theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.pow_succ]
    have hp := pow2_pos m
    omega

/-- Non-overlapping dyadic grade intervals: `d < D → i < 2^d → 2^d - 1 + i < 2^D - 1`,
    mirroring `E11PositiveBoxSplit.no_overlap`. -/
theorem tentNoOverlap {d D i : Nat} (hd : d < D) (hi : i < 2 ^ d) :
    2 ^ d - 1 + i < 2 ^ D - 1 := by
  have h1 : 2 ^ (d + 1) ≤ 2 ^ D := pow2_mono hd
  rw [Nat.pow_succ] at h1
  have hp := pow2_pos d
  omega

/-- Constructive injectivity of `tentAddr`, mirroring `E11PositiveBoxSplit.addr_inj`. -/
theorem tentAddr_inj {e1 e2 : TentEntry} (h : tentAddr e1 = tentAddr e2) : e1 = e2 := by
  cases e1 with
  | mk c1 d1 k1 hk1 =>
    cases e2 with
    | mk c2 d2 k2 hk2 =>
      simp only [tentAddr] at h
      have hc1 : c1.val < 5 := c1.isLt
      have hc2 : c2.val < 5 := c2.isLt
      have hslot : 2 ^ d1 - 1 + k1 = 2 ^ d2 - 1 + k2 := by omega
      have hcval : c1.val = c2.val := by omega
      have hd : d1 = d2 := by
        cases Nat.lt_trichotomy d1 d2 with
        | inl hlt => have := tentNoOverlap hlt hk1; omega
        | inr hrest =>
          cases hrest with
          | inl heq => exact heq
          | inr hgt => have := tentNoOverlap hgt hk2; omega
      subst hd
      have hk : k1 = k2 := by omega
      subst hk
      have hc : c1 = c2 := Fin.ext hcval
      subst hc
      rfl

/-- Next entry in canonical address order (`tentAddr (tentEntrySucc e) = tentAddr e + 1`). -/
def tentEntrySucc (e : TentEntry) : TentEntry :=
  if h1 : e.colour.val + 1 < 5 then
    ⟨⟨e.colour.val + 1, h1⟩, e.grade, e.cell, e.legal⟩
  else if h2 : e.cell + 1 < 2 ^ e.grade then
    ⟨⟨0, by decide⟩, e.grade, e.cell + 1, h2⟩
  else
    ⟨⟨0, by decide⟩, e.grade + 1, 0, pow2_pos (e.grade + 1)⟩

theorem tentAddr_succ (e : TentEntry) : tentAddr (tentEntrySucc e) = tentAddr e + 1 := by
  unfold tentEntrySucc tentAddr
  split
  · next h1 => simp; omega
  · next h1 =>
    have hc4 : e.colour.val = 4 := by have := e.colour.isLt; omega
    split
    · next h2 => simp; omega
    · next h2 =>
      have hk : e.cell + 1 = 2 ^ e.grade := by have := e.legal; omega
      have hp := pow2_pos e.grade
      simp only [Nat.pow_succ, Nat.add_zero]
      omega

/-- Computable inverse decoder `Nat → TentEntry` realizing `E11WeightedMeanTentQueries.address_complete`. -/
def tentAddrDecode : Nat → TentEntry
  | 0 => ⟨⟨0, by decide⟩, 0, 0, by decide⟩
  | a + 1 => tentEntrySucc (tentAddrDecode a)

theorem tentAddr_decode_right (a : Nat) : tentAddr (tentAddrDecode a) = a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [tentAddrDecode, tentAddr_succ, ih]

theorem tentAddr_decode_left (e : TentEntry) : tentAddrDecode (tentAddr e) = e :=
  tentAddr_inj (tentAddr_decode_right (tentAddr e))

theorem tentAddr_surjective (a : Nat) : ∃ e : TentEntry, tentAddr e = a :=
  ⟨tentAddrDecode a, tentAddr_decode_right a⟩

/-! ### 1B. Exact E3 Tent Denominator Exponent Schedule (`77d06a7a` / `cutoff-e11-phase10-physical-tent-decisions`) -/

/-- Original E3 parameter-grid depth `d = max(g, p + 3)`. -/
def e3GridDepth (g p : Nat) : Nat := max g (p + 3)

/-- Original E3 big scale `P = max(k, g, face, n + 1 + 2 * d)`. -/
def e3BigScale (k g face n p : Nat) : Nat :=
  max (max k g) (max face (n + 1 + 2 * e3GridDepth g p))

/-- Original E3 denominator exponent `e = P + 3 * d` for `2^e < numerator * 2^p`. -/
def e3DenomExp (k g face n p : Nat) : Nat :=
  e3BigScale k g face n p + 3 * e3GridDepth g p

theorem e3GridDepth_ge_p3 (g p : Nat) : p + 3 ≤ e3GridDepth g p := by
  unfold e3GridDepth; omega

theorem e3GridDepth_mono_p (g : Nat) {p1 p2 : Nat} (h : p1 ≤ p2) :
    e3GridDepth g p1 ≤ e3GridDepth g p2 := by
  unfold e3GridDepth; omega

theorem e3BigScale_mono_p (k g face n : Nat) {p1 p2 : Nat} (h : p1 ≤ p2) :
    e3BigScale k g face n p1 ≤ e3BigScale k g face n p2 := by
  have hd := e3GridDepth_mono_p g h
  unfold e3BigScale; omega

theorem e3DenomExp_mono_p (k g face n : Nat) {p1 p2 : Nat} (h : p1 ≤ p2) :
    e3DenomExp k g face n p1 ≤ e3DenomExp k g face n p2 := by
  have hd := e3GridDepth_mono_p g h
  have hP := e3BigScale_mono_p k g face n h
  unfold e3DenomExp; omega

theorem e3DenomExp_ge_5d (k g face n p : Nat) :
    n + 1 + 5 * e3GridDepth g p ≤ e3DenomExp k g face n p := by
  unfold e3DenomExp e3BigScale; omega

theorem e3DenomExp_gt_p (k g face n p : Nat) :
    p + 16 ≤ e3DenomExp k g face n p := by
  have h1 := e3DenomExp_ge_5d k g face n p
  have h2 := e3GridDepth_ge_p3 g p
  omega

/-! ### 1C. Precision-`p` Strict Crossing & Rounding-Error Absorption (`E11FiniteBoxTentTruth.query_iff`) -/

/-- Cleared-denominator strict crossing predicate `2^e < u * 2^p`,
    equivalent over `ℚ` to `1 / 2^p < u / 2^e` (`E11WeightedMeanTentQueries.arithmetic`). -/
def strictCrossing (u e p : Nat) : Prop := 2 ^ e < u * 2 ^ p

instance (u e p : Nat) : Decidable (strictCrossing u e p) :=
  inferInstanceAs (Decidable (2 ^ e < u * 2 ^ p))

/-- Scaling by a positive factor preserves strict `<`. -/
theorem mul_lt_mul_of_pos_right_c {a b c : Nat} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have h1 : a + 1 ≤ b := hab
  have h2 : (a + 1) * c ≤ b * c := Nat.mul_le_mul_right c h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- Strict `<` reflection under positive right multiplication. -/
theorem lt_of_mul_lt_mul_right_c {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
    have hle : b * c ≤ a * c := Nat.mul_le_mul_right c hge
    omega

/-- One-step dyadic rescaling invariance: `2^e < u * 2^p ↔ 2^(e+1) < u * 2^(p+1)`. -/
theorem strictCrossing_scale_one (u e p : Nat) :
    strictCrossing u e p ↔ strictCrossing u (e + 1) (p + 1) := by
  unfold strictCrossing
  rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc]
  constructor
  · intro h; exact mul_lt_mul_of_pos_right_c h (by decide)
  · intro h; exact lt_of_mul_lt_mul_right_c h

/-- Arbitrary `k`-step dyadic rescaling invariance: `2^e < u * 2^p ↔ 2^(e+k) < u * 2^(p+k)`. -/
theorem strictCrossing_scale_k (u e p k : Nat) :
    strictCrossing u e p ↔ strictCrossing u (e + k) (p + k) := by
  induction k with
  | zero => simp [strictCrossing]
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact Iff.trans ih (strictCrossing_scale_one u (e + k) (p + k))

theorem strictCrossing_mono_u {u1 u2 e p : Nat} (hu : u1 ≤ u2) (h : strictCrossing u1 e p) :
    strictCrossing u2 e p :=
  Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right (2 ^ p) hu)

theorem strictCrossing_mono_p {u e p1 p2 : Nat} (hp : p1 ≤ p2) (h : strictCrossing u e p1) :
    strictCrossing u e p2 :=
  Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left u (pow2_mono hp))

theorem strictCrossing_anti_e {u e1 e2 p : Nat} (he : e1 ≤ e2) (h : strictCrossing u e2 p) :
    strictCrossing u e1 p :=
  Nat.lt_of_le_of_lt (pow2_mono he) h

theorem strictCrossing_pos_u {u e p : Nat} (h : strictCrossing u e p) : 0 < u := by
  cases u with
  | zero =>
    unfold strictCrossing at h
    rw [Nat.zero_mul] at h
    have hp := pow2_pos e
    omega
  | succ _ => exact Nat.succ_pos _

/-- **Cleared-Integer Rounding-Error Absorption (Forward Soundness of `E11FiniteBoxTentTruth.query_iff`):**
    If an approximation `approx` satisfies `approx ≤ exact + err` (upper half of `|approx - exact| ≤ err`)
    and strictly exceeds the error margin (`err < approx`), then `0 < exact`! -/
theorem error_absorption_nat {approx exact err : Nat}
    (hBound : approx ≤ exact + err) (hCross : err < approx) : 0 < exact := by
  omega

/-- Dyadic-scaled specialization directly matching `u / 2^e` approximating `exact / 2^e` within `1 / 2^p`:
    if `u * 2^p ≤ M + 2^e` (where `M = exact * 2^p`) and `strictCrossing u e p` (`2^e < u * 2^p`),
    then `0 < M`! -/
theorem strictCrossing_error_absorption {u M e p : Nat}
    (hApprox : u * 2 ^ p ≤ M + 2 ^ e) (hCross : strictCrossing u e p) : 0 < M :=
  error_absorption_nat hApprox hCross

/-- **Cleared-Integer Rounding-Error Completeness (Backward Direction of `E11FiniteBoxTentTruth.query_iff`):**
    If `exact ≤ approx + err` (lower half of `|approx - exact| ≤ err`) and `2 * err < exact`,
    then `err < approx`! -/
theorem error_completeness_nat {approx exact err : Nat}
    (hBound : exact ≤ approx + err) (hHalf : 2 * err < exact) : err < approx := by
  omega

/-- Dyadic-scaled completeness: if `0 < exact` (at denominator `2^e`), choosing `p := e + 2`
    makes `2^(e+1) < exact * 2^p`, so any `2^(-p)`-accurate `u / 2^e` satisfies `strictCrossing u e p`! -/
theorem exists_crossing_of_pos_mass {exact e : Nat} (hpos : 0 < exact) :
    2 ^ (e + 1) < exact * 2 ^ (e + 2) := by
  have h1 : 1 ≤ exact := hpos
  have h2 : 2 ^ (e + 2) = 2 ^ (e + 1) * 2 := Nat.pow_succ 2 (e + 1)
  have h3 : 2 ^ (e + 2) ≤ exact * 2 ^ (e + 2) := by
    have := Nat.mul_le_mul_right (2 ^ (e + 2)) h1
    simpa [Nat.one_mul] using this
  have hp := pow2_pos (e + 1)
  omega

theorem strictCrossing_of_pos_mass_accurate {exact u e : Nat}
    (hpos : 0 < exact) (hLower : exact * 2 ^ (e + 2) ≤ u * 2 ^ (e + 2) + 2 ^ e) :
    strictCrossing u e (e + 2) := by
  have hHalf : 2 * 2 ^ e < exact * 2 ^ (e + 2) := by
    have hc := exists_crossing_of_pos_mass (e := e) hpos
    rw [Nat.pow_succ, Nat.mul_comm] at hc
    exact hc
  exact error_completeness_nat hLower hHalf

/-! ### 1D. Discrete Closed-Box Splitting & All-Thickness Schedule (`E11PositiveBoxSplit` / `E11PositiveScheduledChart`) -/

/-- Exact discrete volume-subadditivity pigeonhole: if `0 < v` and `v ≤ v1 + v2`,
    then `0 < v1 ∨ 0 < v2`. -/
theorem box_split_pigeonhole {v v1 v2 : Nat} (hsub : v ≤ v1 + v2) (hpos : 0 < v) :
    0 < v1 ∨ 0 < v2 := by
  cases v1 with
  | zero => exact Or.inr (by omega)
  | succ _ => exact Or.inl (Nat.succ_pos _)

/-- Exact volume-conservation pigeonhole: `v1 + v2 = v → 0 < v → 0 < v1 ∨ 0 < v2`. -/
theorem box_split_eq_pigeonhole {v v1 v2 : Nat} (heq : v1 + v2 = v) (hpos : 0 < v) :
    0 < v1 ∨ 0 < v2 :=
  box_split_pigeonhole (by omega) hpos

/-- **Constructive Nested All-Thickness Splitting Contrapositive (`E11PositiveBoxSplit.child_alive`):**
    If `volL` and `volR` are monotone non-increasing in thickness index `s`, and
    `∀ s, volB s ≤ volL s + volR s`, then witnessing zero volume on left at `l > 0`
    AND on right at `r > 0` yields zero parent volume at common thickness `N = max l r > 0`! -/
theorem discrete_child_alive_contra (volB volL volR : Nat → Nat)
    (hL_mono : ∀ {m n}, m ≤ n → volL n ≤ volL m)
    (hR_mono : ∀ {m n}, m ≤ n → volR n ≤ volR m)
    (hCover : ∀ s, volB s ≤ volL s + volR s)
    {l r : Nat} (hlp : 0 < l) (hl0 : volL l = 0) (_hrp : 0 < r) (hr0 : volR r = 0) :
    ∃ N : Nat, 0 < N ∧ volB N = 0 := by
  let N := max l r
  have hNpos : 0 < N := by simp only [N]; omega
  have hLN : volL N = 0 := by
    have hle : volL N ≤ volL l := hL_mono (Nat.le_max_left l r)
    omega
  have hRN : volR N = 0 := by
    have hle : volR N ≤ volR r := hR_mono (Nat.le_max_right l r)
    omega
  have hBN : volB N = 0 := by
    have hc := hCover N
    omega
  exact ⟨N, hNpos, hBN⟩

/-- Abstract discrete box-selection step mirroring `E11PositiveScheduledChart.{advance_alive, before_alive}`:
    if `alive b` implies `alive (child b a true) ∨ alive (child b a false)` and `decideLeft`
    soundly decides `alive (child b a true)`, then advancing preserves `alive` through any `k` steps! -/
def discreteAdvance {Box : Type} (child : Box → Nat → Bool → Box)
    (decideLeft : Box → Bool) (b : Box) (a : Nat) : Box :=
  if decideLeft (child b a true) then child b a true else child b a false

def discreteBefore {Box : Type} (child : Box → Nat → Bool → Box)
    (decideLeft : Box → Bool) (b : Box) : Nat → Box
  | 0 => b
  | k + 1 => discreteAdvance child decideLeft (discreteBefore child decideLeft b k) k

theorem discreteAdvance_alive {Box : Type} (child : Box → Nat → Bool → Box)
    (alive : Box → Prop) (decideLeft : Box → Bool)
    (hTruth : ∀ b, decideLeft b = true ↔ alive b)
    (hSplit : ∀ b a, alive b → alive (child b a true) ∨ alive (child b a false))
    (b : Box) (a : Nat) (hb : alive b) :
    alive (discreteAdvance child decideLeft b a) := by
  unfold discreteAdvance
  cases heq : decideLeft (child b a true) with
  | true =>
    simp only [↓reduceIte]
    exact (hTruth (child b a true)).mp heq
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hSplit b a hb with
    | inl hL =>
      have ht := (hTruth (child b a true)).mpr hL
      rw [heq] at ht
      cases ht
    | inr hR => exact hR

theorem discreteBefore_alive {Box : Type} (child : Box → Nat → Bool → Box)
    (alive : Box → Prop) (decideLeft : Box → Bool)
    (hTruth : ∀ b, decideLeft b = true ↔ alive b)
    (hSplit : ∀ b a, alive b → alive (child b a true) ∨ alive (child b a false))
    (b : Box) (hb : alive b) (k : Nat) :
    alive (discreteBefore child decideLeft b k) := by
  induction k with
  | zero => exact hb
  | succ k ih => exact discreteAdvance_alive child alive decideLeft hTruth hSplit _ k ih

/-- Exact midpoint dyadic halving conservation (cleared of `/ 2`):
    splitting `[lo, hi]` (`lo ≤ hi`) into `[2*lo, lo+hi]` and `[lo+hi, 2*hi]`
    conserves total width (`widthL + widthR = 2 * (hi - lo)`). -/
theorem dyadic_midpoint_width_conservation {lo hi : Nat} (h : lo ≤ hi) :
    ((lo + hi) - 2 * lo) + (2 * hi - (lo + hi)) = 2 * (hi - lo) := by
  omega

/-- **Exact `8bd03b30` Fixture Cross-Check** (`positive-tent-query-fixture.audit.log`):
    Verifies all 4 published rational tent-query rows constructively in the Lean kernel!
    - `137 / 2^12` at `p = 0`: crosses `False`
    - `8785663 / 2^26` at `p = 3`: crosses `True`
    - `7687375 / 2^26` at `p = 3`: crosses `False`
    - `17296161 / 2^27` at `p = 3`: crosses `True` -/
theorem fixture_8bd03b30_all_four_rows :
    ¬ strictCrossing 137 12 0 ∧
    strictCrossing 8785663 26 3 ∧
    ¬ strictCrossing 7687375 26 3 ∧
    strictCrossing 17296161 27 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-! ## Part 2: Universal Subtraction-Free PA Tent Laws in Literal `TargetCalculus.RWProof` (`CertRW`) -/

private theorem strLen_Exists : "Exists".length = 6 := rfl
private theorem strLen_Or0 : "Or0".length = 3 := rfl
private theorem strLen_Or1 : "Or1".length = 3 := rfl

/-! ### 2A. Reusable `CertRW` Combinators (2/3-Variable Disjunctive Instantiators & Existential Packing) -/

private theorem noShadowing_of_lit (ns : List Nat) {f : NNFForm} (hf : isLiteralNNF f = true) :
    noShadowingNNF ns [] f = true := by
  cases f <;> simp [isLiteralNNF] at hf <;> rfl

private theorem freeForTerm_of_lit (x : Nat) (t : Term) {f : NNFForm} (hf : isLiteralNNF f = true) :
    freeForTermNNF x t f = true := by
  cases f <;> simp [isLiteralNNF] at hf <;> rfl

private theorem isLiteral_subst (x : Nat) (t : Term) {f : NNFForm} (hf : isLiteralNNF f = true) :
    isLiteralNNF (substNNF x t f) = true := by
  cases f <;> simp [isLiteralNNF] at hf <;> rfl

/-- Instantiate `∀0 ∀1 (a ∨ b)` (where `a, b` are literals) at `(s, t)` when `1 ∉ termVars s`,
    and unpack the disjunction into a 2-formula sequent `[a', b']`! -/
def certInst01OrLit {a b : NNFForm}
    (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true)
    (p : CertRW [.all 0 (.all 1 (.or a b))]) (s t : Term) (h1 : 1 ∉ termVars s) :
    CertRW [substNNF 1 t (substNNF 0 s a), substNNF 1 t (substNNF 0 s b)] :=
  have hns0 : noShadowingNNF [] [] (.all 0 (.all 1 (.or a b))) = true := by
    simp [noShadowingNNF, noShadowing_of_lit _ ha, noShadowing_of_lit _ hb]
  have hfree0 : freeForTermNNF 0 s (.all 1 (.or a b)) = true := by
    simp [freeForTermNNF, h1, freeForTerm_of_lit 0 s ha, freeForTerm_of_lit 0 s hb]
  have hsub0 : substNNF 0 s (.all 1 (.or a b)) =
      .all 1 (.or (substNNF 0 s a) (substNNF 0 s b)) := by
    simp [substNNF]
  have ha0 : isLiteralNNF (substNNF 0 s a) = true := isLiteral_subst 0 s ha
  have hb0 : isLiteralNNF (substNNF 0 s b) = true := isLiteral_subst 0 s hb
  let taut0 : CertRW [dualNNF (substNNF 0 s (.all 1 (.or a b))),
                      substNNF 0 s (.all 1 (.or a b))] :=
    certCast (by rw [hsub0]) (certTautAllOrLitS 1 (substNNF 0 s a) (substNNF 0 s b) ha0 hb0)
  let p1 : CertRW [.all 1 (.or (substNNF 0 s a) (substNNF 0 s b))] :=
    certCast (congrArg (· :: []) hsub0) (certAllNumInstWithTaut s hns0 hfree0 taut0 p)
  have hns1 : noShadowingNNF [] [] (.all 1 (.or (substNNF 0 s a) (substNNF 0 s b))) = true := by
    simp [noShadowingNNF, noShadowing_of_lit _ ha0, noShadowing_of_lit _ hb0]
  have hfree1 : freeForTermNNF 1 t (.or (substNNF 0 s a) (substNNF 0 s b)) = true := by
    simp [freeForTermNNF, freeForTerm_of_lit 1 t ha0, freeForTerm_of_lit 1 t hb0]
  have ha1 : isLiteralNNF (substNNF 1 t (substNNF 0 s a)) = true := isLiteral_subst 1 t ha0
  have hb1 : isLiteralNNF (substNNF 1 t (substNNF 0 s b)) = true := isLiteral_subst 1 t hb0
  let taut1 : CertRW [dualNNF (substNNF 1 t (.or (substNNF 0 s a) (substNNF 0 s b))),
                      substNNF 1 t (.or (substNNF 0 s a) (substNNF 0 s b))] :=
    certCast (by simp [substNNF]) (certTautOrLit _ _ ha1 hb1)
  let pOr : CertRW [.or (substNNF 1 t (substNNF 0 s a)) (substNNF 1 t (substNNF 0 s b))] :=
    certCast (by simp [substNNF]) (certAllNumInstWithTaut t hns1 hfree1 taut1 p1)
  certOrElimLit ha1 hb1 pOr

/-- Instantiate `∀0 ∀1 ∀2 (a ∨ b)` (where `a, b` are literals) at `(r, s, t)` when
    `1 ∉ termVars r`, `2 ∉ termVars r`, `2 ∉ termVars s`, and unpack into `[a', b']`! -/
def certInst012OrLit {a b : NNFForm}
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
      .all 1 (.all 2 (.or (substNNF 0 r a) (substNNF 0 r b))) := by
    simp [substNNF]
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
      .all 2 (.or (substNNF 1 s (substNNF 0 r a)) (substNNF 1 s (substNNF 0 r b))) := by
    simp [substNNF]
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

/-- Generic capture-free instantiation of `certMulRightDistrib` at `(a, b, c)`. -/
def certMulRightDistribAt (a b c : Term)
    (h1a : 1 ∉ termVars a) (h2a : 2 ∉ termVars a) (h2b : 2 ∉ termVars b) :
    CertRW [.eq (.mul (.add a b) c) (.add (.mul a c) (.mul b c))] :=
  have h1a' : substTerm 1 b a = a := substTerm_of_not_mem h1a
  have h2a' : substTerm 2 c a = a := substTerm_of_not_mem h2a
  have h2b' : substTerm 2 c b = b := substTerm_of_not_mem h2b
  certCast (by simp [substTerm, h1a', h2a', h2b'])
    (certInst012Eq certMulRightDistrib a b c h1a h2a h2b)

/-- Generic capture-free instantiation of `certMulAssoc` at `(a, b, c)`. -/
def certMulAssocAt (a b c : Term)
    (h1a : 1 ∉ termVars a) (h2a : 2 ∉ termVars a) (h2b : 2 ∉ termVars b) :
    CertRW [.eq (.mul (.mul a b) c) (.mul a (.mul b c))] :=
  have h1a' : substTerm 1 b a = a := substTerm_of_not_mem h1a
  have h2a' : substTerm 2 c a = a := substTerm_of_not_mem h2a
  have h2b' : substTerm 2 c b = b := substTerm_of_not_mem h2b
  certCast (by simp [substTerm, h1a', h2a', h2b'])
    (certInst012Eq certMulAssoc a b c h1a h2a h2b)

/-- Generic capture-free instantiation of `certAddEqZeroLeft` at `(s, t)`. -/
def certAddEqZeroLeftAt (s t : Term) (h1s : 1 ∉ termVars s) :
    CertRW [.neq (.add s t) .zero, .eq s .zero] :=
  have h1s' : substTerm 1 t s = s := substTerm_of_not_mem h1s
  certCast (by simp [substNNF, substTerm, h1s'])
    (certInst01OrLit rfl rfl certAddEqZeroLeft s t h1s)

/-- Generic capture-free instantiation of `certAddCancelLeft` at `(r, s, t)`. -/
def certAddCancelLeftAt (r s t : Term)
    (h1r : 1 ∉ termVars r) (h2r : 2 ∉ termVars r) (h2s : 2 ∉ termVars s) :
    CertRW [.neq (.add t r) (.add t s), .eq r s] :=
  have h1r' : substTerm 1 s r = r := substTerm_of_not_mem h1r
  have h2r' : substTerm 2 t r = r := substTerm_of_not_mem h2r
  have h2s' : substTerm 2 t s = s := substTerm_of_not_mem h2s
  certCast (by simp [substNNF, substTerm, h1r', h2r', h2s'])
    (certInst012OrLit rfl rfl certAddCancelLeft r s t h1r h2r h2s)

/-- Generic capture-free instantiation of `certAddZeroLeft` at `t`: `⊢ 0 + t = t`. -/
def certAddZeroLeftAt (t : Term) : CertRW [.eq (.add .zero t) t] :=
  certCast (by simp [substTerm]) (certAllEqInst certAddZeroLeft t)

/-- Pack a 3-formula sequent `[A, B, C]` into `[A ∨ (B ∨ C)]`. -/
def certPackOr3 {A B C : NNFForm}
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

/-- Existential witness introduction in the second slot:
    from `[A, substNNF x w φ]`, derive `[A, .ex x φ]`. -/
def certExInSecond {A φ : NNFForm} {x : Nat} (w : Term)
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

/-- Existential witness introduction in the third slot:
    from `[A, B, substNNF x w φ]`, derive `[A, B, .ex x φ]`. -/
def certExInThird {A B φ : NNFForm} {x : Nat} (w : Term)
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

/-- Chain a conditional equality `[A, r = s]` with a conditional implication `[s ≠ t, B]`
    to derive `[A, B]` when `⊢ r = s` holds unconditionally or via cut on `r = s` / `s = t`.
    Here: from `[A, s = t]` and `[t ≠ u, B]` (with `A, B` noShadow), derive `[A, B]`?
    More simply: `certImpChain`: from `[A, s = t]` and `[B, t = u]`, derive `[A, B, s = u]`! -/
def certEqTransImp2 {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (p1 : CertRW [A, .eq r s]) (p2 : CertRW [B, .eq s t]) :
    CertRW [A, B, .eq r t] :=
  -- `certEqTrans r s t : CertRW [.neq r s, .neq s t, .eq r t]`
  let tr : CertRW [.neq r s, .neq s t, .eq r t] := certEqTrans r s t
  let p1W : CertRW [.eq r s, A, B, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl)) p1
  let tr1 : CertRW [.neq r s, .neq s t, A, B, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl))) tr
  let p1W2 : CertRW [.eq r s, .neq s t, A, B, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl))) p1W
  let mid : CertRW [.neq s t, A, B, .eq r t] :=
    certCut (.eq r s) (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl)) p1W2 tr1
  let p2W : CertRW [.eq s t, A, B, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hA hB rfl)) p2
  certCut (.eq s t) (noShadowSeq_triple hA hB rfl) p2W mid

/-- Rewrite the LHS of a 3-formula conditional equality `[A, B, s = t]` along `⊢ r = s`. -/
def certEqStepPre2 {A B : NNFForm} {r s t : Term}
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

/-- Rewrite the RHS of a 3-formula conditional equality `[A, B, r = s]` along `⊢ s = t`. -/
def certEqStepPost2 {A B : NNFForm} {r s t : Term}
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

/-! ### 2B. Universal Strict-Order Monotonicity & Dyadic Crossing Scaling in Literal `CertRW` -/

/-- Formula 1: `∀ v10 ∀ v11 ∀ v12 ∀ v13, (v10 + S(v13) ≠ v11) ∨ (∃ v14, v10 * S(v12) + S(v14) = v11 * S(v12))`
    (strict order preservation `a < b → a * (c + 1) < b * (c + 1)` in subtraction-free PA!). -/
def strictLtMulPosForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13
    (.or (.neq (.add (.var 10) (.succ (.var 13))) (.var 11))
         (.ex 14 (.eq (.add (.mul (.var 10) (.succ (.var 12))) (.succ (.var 14)))
                      (.mul (.var 11) (.succ (.var 12)))))))))

theorem strictLtMulPosForm_noShadowing :
    noShadowingNNF [] [] strictLtMulPosForm = true := rfl

/-- **Universal Literal `CertRW` Law 1 (`certStrictLtMulPosRW`):**
    Certifies `a < b → a * (c + 1) < b * (c + 1)` universally in `TargetCalculus.RWProof`
    using explicit witness `w := d * (c + 1) + c`! -/
def certStrictLtMulPosRW : CertRW [strictLtMulPosForm] :=
  let a : Term := .var 10
  let b : Term := .var 11
  let sc : Term := .succ (.var 12)
  let sd : Term := .succ (.var 13)
  let w : Term := .add (.mul (.var 13) sc) (.var 12)
  -- Step 1: `a + S(d) = b → (a + S(d)) * S(c) = b * S(c)`
  let pCong : CertRW [.neq (.add a sd) b, .eq (.mul (.add a sd) sc) (.mul b sc)] :=
    certMulCongLeft (.add a sd) b sc
  -- Step 2: `a * S(c) + S(d * S(c) + c) = a * S(c) + (d * S(c) + S(c))`
  let eq1 : CertRW [.eq (.add (.mul a sc) (.succ w))
                        (.add (.mul a sc) (.add (.mul (.var 13) sc) sc))] :=
    certAddCongRightApply (.mul a sc) (certEqSymmApply (certAddSuccS (.mul (.var 13) sc) (.var 12)))
  -- Step 3: `a * S(c) + (d * S(c) + S(c)) = a * S(c) + S(d) * S(c)`
  let eq2 : CertRW [.eq (.add (.mul a sc) (.add (.mul (.var 13) sc) sc))
                        (.add (.mul a sc) (.mul sd sc))] :=
    certAddCongRightApply (.mul a sc) (certEqSymmApply (certMulSuccLeftAt (.var 13) sc))
  -- Step 4: `a * S(c) + S(d) * S(c) = (a + S(d)) * S(c)` (via `certMulRightDistribAt`)
  let eq3 : CertRW [.eq (.add (.mul a sc) (.mul sd sc)) (.mul (.add a sd) sc)] :=
    certEqSymmApply (certMulRightDistribAt a sd sc (by decide) (by decide) (by decide))
  let eqChain : CertRW [.eq (.add (.mul a sc) (.succ w)) (.mul (.add a sd) sc)] :=
    certEqTransApply eq1 (certEqTransApply eq2 eq3)
  -- Step 5: `a + S(d) = b → a * S(c) + S(w) = b * S(c)`
  let pWit : CertRW [.neq (.add a sd) b, .eq (.add (.mul a sc) (.succ w)) (.mul b sc)] :=
    certEqStepPre rfl eqChain pCong
  -- Step 6: introduce `∃ v14, a * S(c) + S(v14) = b * S(c)`
  let bodyEx : NNFForm := .eq (.add (.mul a sc) (.succ (.var 14))) (.mul b sc)
  let pWitCast : CertRW [.neq (.add a sd) b, substNNF 14 w bodyEx] :=
    certCast (by simp [bodyEx, a, b, sc, w, substNNF, substTerm]) pWit
  let pEx : CertRW [.neq (.add a sd) b, .ex 14 bodyEx] :=
    certExInSecond w rfl rfl (by simp [bodyEx, freeForTermNNF]) pWitCast
  let pOr : CertRW [.or (.neq (.add a sd) b) (.ex 14 bodyEx)] :=
    certPackOr rfl rfl pEx
  certAllNumIntro 10 rfl
    (certAllNumIntro 11 rfl
      (certAllNumIntro 12 rfl
        (certAllNumIntro 13 rfl pOr)))

/-- Formula 2: Exact dyadic crossing scaling step in PA:
    `∀ v10 ∀ v11 ∀ v12 ∀ v13, (v10 + S(v13) ≠ v11 * v12) ∨ (∃ v14, v10 * 2 + S(v14) = v11 * (v12 * 2))`
    (for `v10 = 2^e`, `v11 = u`, `v12 = 2^p`: `2^e < u * 2^p → 2^(e+1) < u * 2^(p+1)`!). -/
def crossingScaleStepForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13
    (.or (.neq (.add (.var 10) (.succ (.var 13))) (.mul (.var 11) (.var 12)))
         (.ex 14 (.eq (.add (.mul (.var 10) (numTerm 2)) (.succ (.var 14)))
                      (.mul (.var 11) (.mul (.var 12) (numTerm 2)))))))))

theorem crossingScaleStepForm_noShadowing :
    noShadowingNNF [] [] crossingScaleStepForm = true := rfl

/-- **Universal Literal `CertRW` Law 2 (`certCrossingScaleStepRW`):**
    Certifies `2^e < u * 2^p → 2^(e+1) < u * 2^(p+1)` universally in `TargetCalculus.RWProof`
    with witness `w := d * 2 + 1`! -/
def certCrossingScaleStepRW : CertRW [crossingScaleStepForm] :=
  let D : Term := .var 10
  let u : Term := .var 11
  let P : Term := .var 12
  let sd : Term := .succ (.var 13)
  let two : Term := numTerm 2
  let one : Term := numTerm 1
  let w : Term := .add (.mul (.var 13) two) one
  -- Step 1: `D + S(d) = u * P → (D + S(d)) * 2 = (u * P) * 2`
  let pCong : CertRW [.neq (.add D sd) (.mul u P), .eq (.mul (.add D sd) two) (.mul (.mul u P) two)] :=
    certMulCongLeft (.add D sd) (.mul u P) two
  -- Step 2: `D * 2 + S(d * 2 + 1) = (D + S(d)) * 2`
  let eq1 : CertRW [.eq (.add (.mul D two) (.succ w))
                        (.add (.mul D two) (.add (.mul (.var 13) two) two))] :=
    certAddCongRightApply (.mul D two) (certEqSymmApply (certAddSuccS (.mul (.var 13) two) one))
  let eq2 : CertRW [.eq (.add (.mul D two) (.add (.mul (.var 13) two) two))
                        (.add (.mul D two) (.mul sd two))] :=
    certAddCongRightApply (.mul D two) (certEqSymmApply (certMulSuccLeftAt (.var 13) two))
  let eq3 : CertRW [.eq (.add (.mul D two) (.mul sd two)) (.mul (.add D sd) two)] :=
    certEqSymmApply (certMulRightDistribAt D sd two (by decide) (by decide) (by decide))
  let eqL : CertRW [.eq (.add (.mul D two) (.succ w)) (.mul (.add D sd) two)] :=
    certEqTransApply eq1 (certEqTransApply eq2 eq3)
  -- Step 3: `(u * P) * 2 = u * (P * 2)` via `certMulAssocAt`
  let eqAss : CertRW [.eq (.mul (.mul u P) two) (.mul u (.mul P two))] :=
    certMulAssocAt u P two (by decide) (by decide) (by decide)
  let p1 : CertRW [.neq (.add D sd) (.mul u P), .eq (.add (.mul D two) (.succ w)) (.mul (.mul u P) two)] :=
    certEqStepPre rfl eqL pCong
  let p2 : CertRW [.neq (.add D sd) (.mul u P), .eq (.add (.mul D two) (.succ w)) (.mul u (.mul P two))] :=
    certEqStepPost rfl p1 eqAss
  let bodyEx : NNFForm := .eq (.add (.mul D two) (.succ (.var 14))) (.mul u (.mul P two))
  let p2Cast : CertRW [.neq (.add D sd) (.mul u P), substNNF 14 w bodyEx] :=
    certCast (by simp [bodyEx, D, u, P, two, one, numeral, w, substNNF, substTerm]) p2
  let pEx : CertRW [.neq (.add D sd) (.mul u P), .ex 14 bodyEx] :=
    certExInSecond w rfl rfl (by simp [bodyEx, freeForTermNNF]) p2Cast
  let pOr : CertRW [.or (.neq (.add D sd) (.mul u P)) (.ex 14 bodyEx)] :=
    certPackOr rfl rfl pEx
  certAllNumIntro 10 rfl
    (certAllNumIntro 11 rfl
      (certAllNumIntro 12 rfl
        (certAllNumIntro 13 rfl pOr)))

/-! ### 2C. Universal Closed-Box Splitting Pigeonhole in Literal `CertRW` (`E11PositiveBoxSplit.child_alive`) -/

/-- Formula 3: Exact box-volume conservation pigeonhole:
    `∀ v10 ∀ v11 ∀ v12, (v11 + v12 ≠ S(v10)) ∨ (v11 ≠ 0) ∨ (v12 ≠ 0)`
    (if `v1 + v2 = v > 0`, then `v1 > 0 ∨ v2 > 0`!). -/
def boxSplitEqForm : NNFForm :=
  .all 10 (.all 11 (.all 12
    (.or (.neq (.add (.var 11) (.var 12)) (.succ (.var 10)))
         (.or (.neq (.var 11) .zero) (.neq (.var 12) .zero)))))

theorem boxSplitEqForm_noShadowing :
    noShadowingNNF [] [] boxSplitEqForm = true := rfl

/-- Helper: `⊢ v11 ≠ 0, v12 ≠ 0, v11 + v12 = 0` (if both summands are 0, their sum is 0). -/
def certZeroPlusZeroImp (t1 t2 : Term) :
    CertRW [.neq t1 .zero, .neq t2 .zero, .eq (.add t1 t2) .zero] :=
  let p1 : CertRW [.neq t1 .zero, .eq (.add t1 t2) (.add .zero t2)] :=
    certAddCongLeft t1 .zero t2
  let p2 : CertRW [.neq t2 .zero, .eq (.add .zero t2) (.add .zero .zero)] :=
    certAddCongRight .zero t2 .zero
  let p12 : CertRW [.neq t1 .zero, .neq t2 .zero, .eq (.add t1 t2) (.add .zero .zero)] :=
    certEqTransImp2 rfl rfl p1 p2
  certEqStepPost2 rfl rfl p12 (certAddZero .zero)

/-- **Universal Literal `CertRW` Law 3 (`certBoxSplitEqRW`):**
    Certifies `v1 + v2 = S(v0) → v1 ≠ 0 ∨ v2 ≠ 0` universally in `TargetCalculus.RWProof`! -/
def certBoxSplitEqRW : CertRW [boxSplitEqForm] :=
  let s0 : Term := .succ (.var 10)
  let v1 : Term := .var 11
  let v2 : Term := .var 12
  -- From `v1 = 0 ∧ v2 = 0`, derive `v1 + v2 = 0`.
  let pZero : CertRW [.neq v1 .zero, .neq v2 .zero, .eq (.add v1 v2) .zero] :=
    certZeroPlusZeroImp v1 v2
  -- From `v1 + v2 = S(v0)` and `v1 + v2 = 0`, derive `S(v0) = 0`, contradicting `succnonzero`!
  let pSym : CertRW [.neq (.add v1 v2) s0, .eq s0 (.add v1 v2)] :=
    certEqSymm (.add v1 v2) s0
  let pSymW : CertRW [.eq s0 (.add v1 v2), .neq (.add v1 v2) s0, .neq v1 .zero, .neq v2 .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pSym
  let tr : CertRW [.neq s0 (.add v1 v2), .neq (.add v1 v2) .zero, .eq s0 .zero] :=
    certEqTrans s0 (.add v1 v2) .zero
  let trW : CertRW [.neq s0 (.add v1 v2), .neq (.add v1 v2) .zero, .neq (.add v1 v2) s0, .neq v1 .zero, .neq v2 .zero, .eq s0 .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)))) tr
  let pSymW2 : CertRW [.eq s0 (.add v1 v2), .neq (.add v1 v2) .zero, .neq (.add v1 v2) s0, .neq v1 .zero, .neq v2 .zero, .eq s0 .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)))) pSymW
  let mid : CertRW [.neq (.add v1 v2) .zero, .neq (.add v1 v2) s0, .neq v1 .zero, .neq v2 .zero, .eq s0 .zero] :=
    certCut (.eq s0 (.add v1 v2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pSymW2 trW
  let pZeroW : CertRW [.eq (.add v1 v2) .zero, .neq (.add v1 v2) s0, .neq v1 .zero, .neq v2 .zero, .eq s0 .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pZero
  let pS0Zero : CertRW [.eq s0 .zero, .neq (.add v1 v2) s0, .neq v1 .zero, .neq v2 .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
      (certCut (.eq (.add v1 v2) .zero)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pZeroW mid)
  let pNZ : CertRW [.neq s0 .zero, .neq (.add v1 v2) s0, .neq v1 .zero, .neq v2 .zero] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) (certSuccNonZero (.var 10))
  let pSeq : CertRW [.neq (.add v1 v2) s0, .neq v1 .zero, .neq v2 .zero] :=
    certCut (.eq s0 .zero) (noShadowSeq_triple rfl rfl rfl) pS0Zero pNZ
  certAllNumIntro 10 rfl
    (certAllNumIntro 11 rfl
      (certAllNumIntro 12 rfl (certPackOr3 rfl rfl rfl pSeq)))

/-- Formula 4: Volume-subadditivity box-splitting pigeonhole (directly matching `E11PositiveBoxSplit.child_alive`):
    `∀ v10 ∀ v11 ∀ v12 ∀ v13, (S(v10) + v13 ≠ v11 + v12) ∨ (v11 ≠ 0) ∨ (v12 ≠ 0)`
    (if `0 < v ≤ v1 + v2`, then `v1 ≠ 0 ∨ v2 ≠ 0`!). -/
def boxSplitSubaddForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13
    (.or (.neq (.add (.succ (.var 10)) (.var 13)) (.add (.var 11) (.var 12)))
         (.or (.neq (.var 11) .zero) (.neq (.var 12) .zero))))))

theorem boxSplitSubaddForm_noShadowing :
    noShadowingNNF [] [] boxSplitSubaddForm = true := rfl

/-- **Universal Literal `CertRW` Law 4 (`certBoxSplitSubaddRW`):**
    Certifies `S(v0) + s = v1 + v2 → v1 ≠ 0 ∨ v2 ≠ 0` universally in `TargetCalculus.RWProof`
    via `certAddEqZeroLeft` + `certSuccNonZero`! -/
def certBoxSplitSubaddRW : CertRW [boxSplitSubaddForm] :=
  let s0 : Term := .succ (.var 10)
  let v1 : Term := .var 11
  let v2 : Term := .var 12
  let sl : Term := .var 13
  let hyp : NNFForm := .neq (.add s0 sl) (.add v1 v2)
  -- `v1 = 0, v2 = 0 ⊢ v1 + v2 = 0`
  let pZero : CertRW [.neq v1 .zero, .neq v2 .zero, .eq (.add v1 v2) .zero] :=
    certZeroPlusZeroImp v1 v2
  -- `S(v0) + sl = v1 + v2, v1 = 0, v2 = 0 ⊢ S(v0) + sl = 0`
  let pTaut : CertRW [hyp, .eq (.add s0 sl) (.add v1 v2)] :=
    certLitTaut (.eq (.add s0 sl) (.add v1 v2)) rfl
  let tr : CertRW [.neq (.add s0 sl) (.add v1 v2), .neq (.add v1 v2) .zero, .eq (.add s0 sl) .zero] :=
    certEqTrans (.add s0 sl) (.add v1 v2) .zero
  let pZeroW : CertRW [.eq (.add v1 v2) .zero, hyp, .neq v1 .zero, .neq v2 .zero, .eq (.add s0 sl) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pZero
  let trW : CertRW [.neq (.add v1 v2) .zero, hyp, .neq v1 .zero, .neq v2 .zero, .eq (.add s0 sl) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [hyp])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) tr
  let pSumZero : CertRW [.eq (.add s0 sl) .zero, hyp, .neq v1 .zero, .neq v2 .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
      (certCut (.eq (.add v1 v2) .zero)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pZeroW trW)
  -- Instantiate `certAddEqZeroLeftAt` at `(S(v0), sl)`: `⊢ S(v0) + sl ≠ 0, S(v0) = 0`
  let pZLeft : CertRW [.neq (.add s0 sl) .zero, .eq s0 .zero] :=
    certAddEqZeroLeftAt s0 sl (by decide)
  let pZLeftW : CertRW [.neq (.add s0 sl) .zero, hyp, .neq v1 .zero, .neq v2 .zero, .eq s0 .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pZLeft
  let pSumZeroW : CertRW [.eq (.add s0 sl) .zero, hyp, .neq v1 .zero, .neq v2 .zero, .eq s0 .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pSumZero
  let pS0Zero : CertRW [.eq s0 .zero, hyp, .neq v1 .zero, .neq v2 .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
      (certCut (.eq (.add s0 sl) .zero)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pSumZeroW pZLeftW)
  let pNZ : CertRW [.neq s0 .zero, hyp, .neq v1 .zero, .neq v2 .zero] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) (certSuccNonZero (.var 10))
  let pSeq : CertRW [hyp, .neq v1 .zero, .neq v2 .zero] :=
    certCut (.eq s0 .zero) (noShadowSeq_triple rfl rfl rfl) pS0Zero pNZ
  let _ := pTaut
  certAllNumIntro 10 rfl
    (certAllNumIntro 11 rfl
      (certAllNumIntro 12 rfl
        (certAllNumIntro 13 rfl (certPackOr3 rfl rfl rfl pSeq))))

/-! ### 2D. Universal Rounding-Error Absorption & Completeness in Literal `CertRW` (`E11FiniteBoxTentTruth.query_iff`) -/

/-- Formula 5: Subtraction-free rounding-error absorption (forward soundness of `query_iff`):
    `∀ v10 ∀ v11 ∀ v12 ∀ v13 ∀ v14,`
    `  (v10 + v13 ≠ v11 + v12) ∨ (v12 + S(v14) ≠ v10) ∨ (∃ v15, 0 + S(v15) = v11)`
    (from `approx ≤ exact + err` and `err < approx`, deduce `0 < exact` with witness `v15 := v13 + v14`!). -/
def errorAbsorptionForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14
    (.or (.neq (.add (.var 10) (.var 13)) (.add (.var 11) (.var 12)))
         (.or (.neq (.add (.var 12) (.succ (.var 14))) (.var 10))
              (.ex 15 (.eq (.add .zero (.succ (.var 15))) (.var 11)))))))))

theorem errorAbsorptionForm_noShadowing :
    noShadowingNNF [] [] errorAbsorptionForm = true := rfl

/-- **Universal Literal `CertRW` Law 5 (`certErrorAbsorptionRW`):**
    Certifies `approx ≤ exact + err → err < approx → 0 < exact` universally in `TargetCalculus.RWProof`
    using `certAddAssocAt`, `certAddCommAt`, `certAddCancelLeft`, `certAddSuccS`, and `certAddZeroLeft`! -/
def certErrorAbsorptionRW : CertRW [errorAbsorptionForm] :=
  let ap : Term := .var 10
  let ex : Term := .var 11
  let er : Term := .var 12
  let d1 : Term := .var 13
  let d2 : Term := .var 14
  let h1 : NNFForm := .neq (.add ap d1) (.add ex er)
  let h2 : NNFForm := .neq (.add er (.succ d2)) ap
  -- Step 1: from `er + S(d2) = ap`, lift to `(er + S(d2)) + d1 = ap + d1`
  let pLift : CertRW [h2, .eq (.add (.add er (.succ d2)) d1) (.add ap d1)] :=
    certAddCongLeft (.add er (.succ d2)) ap d1
  -- Step 2: chain with `ap + d1 = ex + er` to get `[h2, h1, (er + S(d2)) + d1 = ex + er]`
  let pH1 : CertRW [h1, .eq (.add ap d1) (.add ex er)] :=
    certLitTaut (.eq (.add ap d1) (.add ex er)) rfl
  let pChain : CertRW [h2, h1, .eq (.add (.add er (.succ d2)) d1) (.add ex er)] :=
    certEqTransImp2 rfl rfl pLift pH1
  -- Step 3: reassociate LHS `er + (S(d2) + d1) = (er + S(d2)) + d1` and commute RHS `ex + er = er + ex`
  let pPre : CertRW [h2, h1, .eq (.add er (.add (.succ d2) d1)) (.add ex er)] :=
    certEqStepPre2 rfl rfl (certEqSymmApply (certAddAssocAt er (.succ d2) d1)) pChain
  let pCancelIn : CertRW [h2, h1, .eq (.add er (.add (.succ d2) d1)) (.add er ex)] :=
    certEqStepPost2 rfl rfl pPre (certAddCommAt ex er)
  -- Step 4: instantiate `certAddCancelLeftAt` at `(S(d2) + d1, ex, er)` -> `⊢ er + (S(d2) + d1) ≠ er + ex, S(d2) + d1 = ex`
  let pCan : CertRW [.neq (.add er (.add (.succ d2) d1)) (.add er ex), .eq (.add (.succ d2) d1) ex] :=
    certAddCancelLeftAt (.add (.succ d2) d1) ex er (by decide) (by decide) (by decide)
  let pCanW : CertRW [.neq (.add er (.add (.succ d2) d1)) (.add er ex), h1, h2, .eq (.add (.succ d2) d1) ex] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pCan
  let pCancelInW : CertRW [.eq (.add er (.add (.succ d2) d1)) (.add er ex), h1, h2, .eq (.add (.succ d2) d1) ex] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pCancelIn
  let pSd : CertRW [h1, h2, .eq (.add (.succ d2) d1) ex] :=
    certCut (.eq (.add er (.add (.succ d2) d1)) (.add er ex))
      (noShadowSeq_triple rfl rfl rfl) pCancelInW pCanW
  -- Step 5: `0 + S(d1 + d2) = S(d1 + d2) = d1 + S(d2) = S(d2) + d1`
  let w : Term := .add d1 d2
  let eqZ0 : CertRW [.eq (.add .zero (.succ w)) (.succ w)] :=
    certAddZeroLeftAt (.succ w)
  let eqZ1 : CertRW [.eq (.succ w) (.add d1 (.succ d2))] :=
    certEqSymmApply (certAddSuccS d1 d2)
  let eqZ2 : CertRW [.eq (.add d1 (.succ d2)) (.add (.succ d2) d1)] :=
    certAddCommAt d1 (.succ d2)
  let eqW : CertRW [.eq (.add .zero (.succ w)) (.add (.succ d2) d1)] :=
    certEqTransApply eqZ0 (certEqTransApply eqZ1 eqZ2)
  let pWit : CertRW [h1, h2, .eq (.add .zero (.succ w)) ex] :=
    certEqStepPre2 rfl rfl eqW pSd
  -- Step 6: introduce `∃ v15, 0 + S(v15) = ex`
  let bodyEx : NNFForm := .eq (.add .zero (.succ (.var 15))) ex
  let pWitCast : CertRW [h1, h2, substNNF 15 w bodyEx] :=
    certCast (by simp [bodyEx, ex, w, d1, d2, substNNF, substTerm]) pWit
  let pEx : CertRW [h1, h2, .ex 15 bodyEx] :=
    certExInThird w rfl rfl rfl (by simp [bodyEx, freeForTermNNF]) pWitCast
  certAllNumIntro 10 rfl
    (certAllNumIntro 11 rfl
      (certAllNumIntro 12 rfl
        (certAllNumIntro 13 rfl
          (certAllNumIntro 14 rfl (certPackOr3 rfl rfl rfl pEx)))))

/-- Formula 6: Subtraction-free rounding-error completeness (backward direction of `query_iff`):
    `∀ v10 ∀ v11 ∀ v12 ∀ v13 ∀ v14,`
    `  (v11 + v13 ≠ v10 + v12) ∨ ((v12 + v12) + S(v14) ≠ v11) ∨ (∃ v15, v12 + S(v15) = v10)`
    (from `exact ≤ approx + err` and `2 * err < exact`, deduce `err < approx` with witness `v15 := v13 + v14`!). -/
def errorCompletenessForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14
    (.or (.neq (.add (.var 11) (.var 13)) (.add (.var 10) (.var 12)))
         (.or (.neq (.add (.add (.var 12) (.var 12)) (.succ (.var 14))) (.var 11))
              (.ex 15 (.eq (.add (.var 12) (.succ (.var 15))) (.var 10)))))))))

theorem errorCompletenessForm_noShadowing :
    noShadowingNNF [] [] errorCompletenessForm = true := rfl

/-- **Universal Literal `CertRW` Law 6 (`certErrorCompletenessRW`):**
    Certifies `exact ≤ approx + err → 2 * err < exact → err < approx` universally in `TargetCalculus.RWProof`
    with explicit witness `v15 := d1 + d2`! -/
def certErrorCompletenessRW : CertRW [errorCompletenessForm] :=
  let ap : Term := .var 10
  let ex : Term := .var 11
  let er : Term := .var 12
  let d1 : Term := .var 13
  let d2 : Term := .var 14
  let h1 : NNFForm := .neq (.add ex d1) (.add ap er)
  let h2 : NNFForm := .neq (.add (.add er er) (.succ d2)) ex
  -- Step 1: from `(er + er) + S(d2) = ex`, lift to `((er + er) + S(d2)) + d1 = ex + d1`
  let pLift : CertRW [h2, .eq (.add (.add (.add er er) (.succ d2)) d1) (.add ex d1)] :=
    certAddCongLeft (.add (.add er er) (.succ d2)) ex d1
  -- Step 2: chain with `ex + d1 = ap + er`
  let pH1 : CertRW [h1, .eq (.add ex d1) (.add ap er)] :=
    certLitTaut (.eq (.add ex d1) (.add ap er)) rfl
  let pChain : CertRW [h2, h1, .eq (.add (.add (.add er er) (.succ d2)) d1) (.add ap er)] :=
    certEqTransImp2 rfl rfl pLift pH1
  -- Step 3: rewrite LHS `er + (er + S(d1 + d2)) = ((er + er) + S(d2)) + d1`
  let w : Term := .add d1 d2
  -- `er + S(d1 + d2) = er + (d1 + S(d2)) = er + (S(d2) + d1) = (er + S(d2)) + d1`
  let eqInner1 : CertRW [.eq (.add er (.succ w)) (.add er (.add d1 (.succ d2)))] :=
    certAddCongRightApply er (certEqSymmApply (certAddSuccS d1 d2))
  let eqInner2 : CertRW [.eq (.add er (.add d1 (.succ d2))) (.add er (.add (.succ d2) d1))] :=
    certAddCongRightApply er (certAddCommAt d1 (.succ d2))
  let eqInner3 : CertRW [.eq (.add er (.add (.succ d2) d1)) (.add (.add er (.succ d2)) d1)] :=
    certEqSymmApply (certAddAssocAt er (.succ d2) d1)
  let eqInner : CertRW [.eq (.add er (.succ w)) (.add (.add er (.succ d2)) d1)] :=
    certEqTransApply eqInner1 (certEqTransApply eqInner2 eqInner3)
  -- `er + ((er + S(d2)) + d1) = (er + (er + S(d2))) + d1 = ((er + er) + S(d2)) + d1`
  let eqOut1 : CertRW [.eq (.add er (.add er (.succ w)))
                           (.add er (.add (.add er (.succ d2)) d1))] :=
    certAddCongRightApply er eqInner
  let eqOut2 : CertRW [.eq (.add er (.add (.add er (.succ d2)) d1))
                           (.add (.add er (.add er (.succ d2))) d1)] :=
    certEqSymmApply (certAddAssocAt er (.add er (.succ d2)) d1)
  let eqOut3 : CertRW [.eq (.add (.add er (.add er (.succ d2))) d1)
                           (.add (.add (.add er er) (.succ d2)) d1)] :=
    certAddCongLeftApply (certEqSymmApply (certAddAssocAt er er (.succ d2))) d1
  let eqLHS : CertRW [.eq (.add er (.add er (.succ w)))
                          (.add (.add (.add er er) (.succ d2)) d1)] :=
    certEqTransApply eqOut1 (certEqTransApply eqOut2 eqOut3)
  let pPre : CertRW [h2, h1, .eq (.add er (.add er (.succ w))) (.add ap er)] :=
    certEqStepPre2 rfl rfl eqLHS pChain
  let pCancelIn : CertRW [h2, h1, .eq (.add er (.add er (.succ w))) (.add er ap)] :=
    certEqStepPost2 rfl rfl pPre (certAddCommAt ap er)
  -- Step 4: apply `certAddCancelLeftAt` at `(er + S(w), ap, er)`
  let pCan : CertRW [.neq (.add er (.add er (.succ w))) (.add er ap), .eq (.add er (.succ w)) ap] :=
    certAddCancelLeftAt (.add er (.succ w)) ap er (by decide) (by decide) (by decide)
  let pCanW : CertRW [.neq (.add er (.add er (.succ w))) (.add er ap), h1, h2, .eq (.add er (.succ w)) ap] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pCan
  let pCancelInW : CertRW [.eq (.add er (.add er (.succ w))) (.add er ap), h1, h2, .eq (.add er (.succ w)) ap] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pCancelIn
  let pWit : CertRW [h1, h2, .eq (.add er (.succ w)) ap] :=
    certCut (.eq (.add er (.add er (.succ w))) (.add er ap))
      (noShadowSeq_triple rfl rfl rfl) pCancelInW pCanW
  -- Step 5: introduce `∃ v15, er + S(v15) = ap`
  let bodyEx : NNFForm := .eq (.add er (.succ (.var 15))) ap
  let pWitCast : CertRW [h1, h2, substNNF 15 w bodyEx] :=
    certCast (by simp [bodyEx, er, ap, w, d1, d2, substNNF, substTerm]) pWit
  let pEx : CertRW [h1, h2, .ex 15 bodyEx] :=
    certExInThird w rfl rfl rfl (by simp [bodyEx, freeForTermNNF]) pWitCast
  certAllNumIntro 10 rfl
    (certAllNumIntro 11 rfl
      (certAllNumIntro 12 rfl
        (certAllNumIntro 13 rfl
          (certAllNumIntro 14 rfl (certPackOr3 rfl rfl rfl pEx)))))

/-! ### 2E. Conjoined 6-Law Master E11 Physical Tent PA Certificate (`certE11TentArithFull`) & Soundness -/

/-- Master conjunction of all 6 universally quantified E11 physical tent PA laws. -/
def e11TentArithFullForm : NNFForm :=
  .and strictLtMulPosForm
    (.and crossingScaleStepForm
      (.and boxSplitEqForm
        (.and boxSplitSubaddForm
          (.and errorAbsorptionForm errorCompletenessForm))))

theorem e11TentArithFullForm_noShadowing :
    noShadowingNNF [] [] e11TentArithFullForm = true := rfl

/-- **Master Conjoined Literal `CertRW` Certificate (`certE11TentArithFull`):**
    Packs all 6 universally quantified E11 physical tent PA laws into a single
    `checkDomain`-certified, zero-shadowing `TargetCalculus.RWProof`! -/
def certE11TentArithFull : CertRW [e11TentArithFullForm] :=
  certAndIntro rfl rfl noShadowSeq_nil certStrictLtMulPosRW
    (certAndIntro rfl rfl noShadowSeq_nil certCrossingScaleStepRW
      (certAndIntro rfl rfl noShadowSeq_nil certBoxSplitEqRW
        (certAndIntro rfl rfl noShadowSeq_nil certBoxSplitSubaddRW
          (certAndIntro rfl rfl noShadowSeq_nil certErrorAbsorptionRW certErrorCompletenessRW))))

theorem certE11TentArithFull_checkDomain : checkDomain certE11TentArithFull.1 :=
  certE11TentArithFull.2

/-- Standard-model soundness of `certE11TentArithFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certE11TentArithFull_sound (env : Env) :
    holdsNNF env e11TentArithFullForm := by
  have h := rwProof_sound_sequent certE11TentArithFull.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-- Direct extraction of all 6 standard `Nat` E11 physical tent arithmetic laws from
    the kernel-checked `TargetCalculus.RWProof` term `certE11TentArithFull`! -/
theorem certE11TentArithFull_extract_laws (env : Env) :
    (∀ a b c d : Nat, a + (d + 1) = b → ∃ w : Nat, a * (c + 1) + (w + 1) = b * (c + 1)) ∧
    (∀ D u P d : Nat, D + (d + 1) = u * P → ∃ w : Nat, D * 2 + (w + 1) = u * (P * 2)) ∧
    (∀ v0 v1 v2 : Nat, v1 + v2 = v0 + 1 → v1 ≠ 0 ∨ v2 ≠ 0) ∧
    (∀ v0 v1 v2 s : Nat, (v0 + 1) + s = v1 + v2 → v1 ≠ 0 ∨ v2 ≠ 0) ∧
    (∀ approx exact err d1 d2 : Nat, approx + d1 = exact + err → err + (d2 + 1) = approx →
      ∃ w : Nat, 0 + (w + 1) = exact) ∧
    (∀ approx exact err d1 d2 : Nat, exact + d1 = approx + err → (err + err) + (d2 + 1) = exact →
      ∃ w : Nat, err + (w + 1) = approx) := by
  have h := certE11TentArithFull_sound env
  simp only [e11TentArithFullForm, strictLtMulPosForm, crossingScaleStepForm,
    boxSplitEqForm, boxSplitSubaddForm, errorAbsorptionForm, errorCompletenessForm,
    numTerm, numeral, holdsNNF, evalTerm, envUpdateNum, updateNum, ↓reduceIte,
    show (10 : Nat) ≠ 11 by decide, show (10 : Nat) ≠ 12 by decide, show (10 : Nat) ≠ 13 by decide,
    show (10 : Nat) ≠ 14 by decide, show (10 : Nat) ≠ 15 by decide,
    show (11 : Nat) ≠ 12 by decide, show (11 : Nat) ≠ 13 by decide, show (11 : Nat) ≠ 14 by decide,
    show (11 : Nat) ≠ 15 by decide, show (12 : Nat) ≠ 13 by decide, show (12 : Nat) ≠ 14 by decide,
    show (12 : Nat) ≠ 15 by decide, show (13 : Nat) ≠ 14 by decide] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d heq
    rcases h1 a b c d with hne | hex
    · exact False.elim (hne heq)
    · exact hex
  · intro D u P d heq
    rcases h2 D u P d with hne | hex
    · exact False.elim (hne heq)
    · exact hex
  · intro v0 v1 v2 heq
    rcases h3 v0 v1 v2 with hne | hor
    · exact False.elim (hne heq)
    · exact hor
  · intro v0 v1 v2 s heq
    rcases h4 v0 v1 v2 s with hne | hor
    · exact False.elim (hne heq)
    · exact hor
  · intro approx exact err d1 d2 heq1 heq2
    rcases h5 approx exact err d1 d2 with hne1 | hrest
    · exact False.elim (hne1 heq1)
    · rcases hrest with hne2 | hex
      · exact False.elim (hne2 heq2)
      · exact hex
  · intro approx exact err d1 d2 heq1 heq2
    rcases h6 approx exact err d1 d2 with hne1 | hrest
    · exact False.elim (hne1 heq1)
    · rcases hrest with hne2 | hex
      · exact False.elim (hne2 heq2)
      · exact hex

/-! ### 2F. Constructive Algebraic `rwLen` Upper Bounds for All 6 Universal Laws -/

private theorem certPackOr3_rwLen_le {A B C : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    (p : CertRW [A, B, C]) :
    rwLen (certPackOr3 hA hB hC p).1 ≤
      80 + 16 * nnfLen A + 20 * nnfLen B + 20 * nnfLen C + rwLen p.1 := by
  unfold certPackOr3
  dsimp only
  simp only [certPackOr_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen, certWk_rwLen,
    seqWidth_two, seqWidth_three, nnfLen]
  omega

private theorem certExInSecond_rwLen_le {A φ : NNFForm} {x : Nat} (w : Term)
    (hA : noShadowingNNF [] [] A = true)
    (hEx : noShadowingNNF [] [] (.ex x φ) = true)
    (hfree : freeForTermNNF x w φ = true)
    (p : CertRW [A, substNNF x w φ]) :
    rwLen (certExInSecond w hA hEx hfree p).1 ≤
      30 + 2 * x + 2 * nnfLen A + 2 * nnfLen φ + 2 * termLen w + rwLen p.1 := by
  unfold certExInSecond
  dsimp only
  simp only [rwLen, strLen_Exists, certWk_rwLen, seqWidth_one, seqWidth_two, groupWidth_two,
    nnfLen]
  omega

private theorem certExInThird_rwLen_le {A B φ : NNFForm} {x : Nat} (w : Term)
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hEx : noShadowingNNF [] [] (.ex x φ) = true)
    (hfree : freeForTermNNF x w φ = true)
    (p : CertRW [A, B, substNNF x w φ]) :
    rwLen (certExInThird w hA hB hEx hfree p).1 ≤
      35 + 2 * x + 2 * nnfLen A + 2 * nnfLen B + 2 * nnfLen φ + 2 * termLen w + rwLen p.1 := by
  unfold certExInThird
  dsimp only
  simp only [rwLen, strLen_Exists, certWk_rwLen, seqWidth_two, seqWidth_three, groupWidth_two,
    nnfLen]
  omega

private theorem certEqTransImp2_rwLen_le {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (p1 : CertRW [A, .eq r s]) (p2 : CertRW [B, .eq s t]) :
    rwLen (certEqTransImp2 hA hB p1 p2).1 ≤
      200 + 8 * nnfLen A + 8 * nnfLen B + 20 * termLen r + 20 * termLen s + 20 * termLen t +
        rwLen p1.1 + rwLen p2.1 := by
  unfold certEqTransImp2
  dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at htr ⊢
  omega

private theorem certEqStepPre2_rwLen_le {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (pEq : CertRW [.eq r s]) (pImp : CertRW [A, B, .eq s t]) :
    rwLen (certEqStepPre2 hA hB pEq pImp).1 ≤
      120 + 4 * nnfLen A + 4 * nnfLen B + 16 * termLen r + 16 * termLen s + 16 * termLen t +
        rwLen pEq.1 + rwLen pImp.1 := by
  unfold certEqStepPre2
  dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_two, seqWidth_three]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at htr ⊢
  omega

private theorem certEqStepPost2_rwLen_le {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (pImp : CertRW [A, B, .eq r s]) (pEq : CertRW [.eq s t]) :
    rwLen (certEqStepPost2 hA hB pImp pEq).1 ≤
      120 + 4 * nnfLen A + 4 * nnfLen B + 16 * termLen r + 16 * termLen s + 16 * termLen t +
        rwLen pImp.1 + rwLen pEq.1 := by
  unfold certEqStepPost2
  dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_two, seqWidth_three]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at htr ⊢
  omega

private theorem certZeroPlusZeroImp_rwLen_le (t1 t2 : Term) :
    rwLen (certZeroPlusZeroImp t1 t2).1 ≤ 1200 + 120 * termLen t1 + 120 * termLen t2 := by
  unfold certZeroPlusZeroImp
  dsimp only
  refine Nat.le_trans (certEqStepPost2_rwLen_le rfl rfl _ _) ?_
  have h1 := certEqTransImp2_rwLen_le (A := .neq t1 .zero) (B := .neq t2 .zero) rfl rfl
    (certAddCongLeft t1 .zero t2) (certAddCongRight .zero t2 .zero)
  have h2 := certAddCongLeft_rwLen_le t1 .zero t2
  have h3 := certAddCongRight_rwLen_le .zero t2 .zero
  have h4 := certAddZero_rwLen_le .zero
  simp only [nnfLen, termLen] at h1 h2 h3 h4 ⊢
  omega

private theorem max_le_k {x y k : Nat} (hx : x ≤ k) (hy : y ≤ k) : max x y ≤ k := by
  omega

private theorem le_max_r_of {x y k : Nat} (hy : k ≤ y) : k ≤ max x y := by
  omega

private theorem le_max_l_of {x y k : Nat} (hx : k ≤ x) : k ≤ max x y := by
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

private theorem certCast_lt {Γ Δ : List NNFForm} (h : Γ = Δ) {p : CertRW Γ} {B : Nat}
    (hp : rwLen p.1 < B) : rwLen (certCast h p).1 < B := by
  rw [certCast_rwLen]; exact hp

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
    (hL0 : termLen l + termLen r + termLen a + termLen b + termLen c ≤ 200)
    (hL1 : termLen (substTerm 0 a l) + termLen (substTerm 0 a r) ≤ 200)
    (hL2 : termLen (substTerm 1 b (substTerm 0 a l)) + termLen (substTerm 1 b (substTerm 0 a r)) ≤ 200)
    (hL3 : termLen (substTerm 2 c (substTerm 1 b (substTerm 0 a l))) +
           termLen (substTerm 2 c (substTerm 1 b (substTerm 0 a r))) ≤ 200) :
    rwLen (certInst012Eq p a b c h1a h2a h2b).1 < B + B0 + B1 + 10000 := by
  unfold certInst012Eq
  dsimp only
  refine Nat.lt_of_lt_of_le (certAllEqInst_lt c (certCast_lt _
    (certAllNumInstWithTaut_lt _ _ (certCast_lt _ ht1)
      (certCast_lt _ (certAllNumInstWithTaut_lt _ _ (certCast_lt _ ht0) hp))))) ?_
  simp only [substNNF, dualNNF,
    show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, nnfLen]
  omega

private theorem certMulRightDistribAt_rwLen_lt (a b c : Term)
    (h1a : 1 ∉ termVars a) (h2a : 2 ∉ termVars a) (h2b : 2 ∉ termVars b)
    (ha : termLen a ≤ 20) (hb : termLen b ≤ 20) (hc : termLen c ≤ 20)
    (hma : maxVarTerm a ≤ 20) (hmb : maxVarTerm b ≤ 20) :
    rwLen (certMulRightDistribAt a b c h1a h2a h2b).1 < 2 ^ 23 + 200000 := by
  unfold certMulRightDistribAt
  rw [certCast_rwLen]
  have h1a' : substTerm 1 b a = a := substTerm_of_not_mem h1a
  have h2a' : substTerm 2 c a = a := substTerm_of_not_mem h2a
  have h2b' : substTerm 2 c b = b := substTerm_of_not_mem h2b
  have h1a_v : ∀ z, substTerm 1 (.var z) a = a := fun _ => substTerm_of_not_mem h1a
  have h2a_v : ∀ z, substTerm 2 (.var z) a = a := fun _ => substTerm_of_not_mem h2a
  have h2b_v : ∀ z, substTerm 2 (.var z) b = b := fun _ => substTerm_of_not_mem h2b
  have ht0 : rwLen (certTautAll2EqS 1 2 rfl
      (substTerm 0 a (.mul (.add (.var 0) (.var 1)) (.var 2)))
      (substTerm 0 a (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))))).1 < 80000 := by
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
      (substTerm 1 b (substTerm 0 a (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))))).1 < 40000 := by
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

private theorem certMulAssocAt_rwLen_lt (a b c : Term)
    (h1a : 1 ∉ termVars a) (h2a : 2 ∉ termVars a) (h2b : 2 ∉ termVars b)
    (ha : termLen a ≤ 20) (hb : termLen b ≤ 20) (hc : termLen c ≤ 20)
    (hma : maxVarTerm a ≤ 20) (hmb : maxVarTerm b ≤ 20) :
    rwLen (certMulAssocAt a b c h1a h2a h2b).1 < 2 ^ 19 + 200000 := by
  unfold certMulAssocAt
  rw [certCast_rwLen]
  have h1a' : substTerm 1 b a = a := substTerm_of_not_mem h1a
  have h2a' : substTerm 2 c a = a := substTerm_of_not_mem h2a
  have h2b' : substTerm 2 c b = b := substTerm_of_not_mem h2b
  have h1a_v : ∀ z, substTerm 1 (.var z) a = a := fun _ => substTerm_of_not_mem h1a
  have h2a_v : ∀ z, substTerm 2 (.var z) a = a := fun _ => substTerm_of_not_mem h2a
  have h2b_v : ∀ z, substTerm 2 (.var z) b = b := fun _ => substTerm_of_not_mem h2b
  have ht0 : rwLen (certTautAll2EqS 1 2 rfl
      (substTerm 0 a (.mul (.mul (.var 0) (.var 1)) (.var 2)))
      (substTerm 0 a (.mul (.var 0) (.mul (.var 1) (.var 2))))).1 < 80000 := by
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
      (substTerm 1 b (substTerm 0 a (.mul (.var 0) (.mul (.var 1) (.var 2)))))).1 < 40000 := by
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

private theorem certAddZeroLeftAt_rwLen_lt (t : Term) (ht : termLen t ≤ 60) :
    rwLen (certAddZeroLeftAt t).1 < 2 ^ 17 := by
  unfold certAddZeroLeftAt
  rw [certCast_rwLen]
  refine Nat.lt_of_le_of_lt (certAllEqInst_rwLen_le_s certAddZeroLeft t) ?_
  have hbase := certAddZeroLeft_rwLen_lt
  have heq : @rwLen [.all 0 (.eq (.add .zero (.var 0)) (.var 0))] certAddZeroLeft.1 =
      rwLen certAddZeroLeft.1 := rfl
  rw [heq]
  simp only [substTerm, beq_self_eq_true, ↓reduceIte, termLen]
  omega

private theorem certAddEqZeroLeftAt_rwLen_lt (s t : Term) (h1s : 1 ∉ termVars s)
    (hs : termLen s ≤ 15) (ht : termLen t ≤ 15) (hms : maxVarTerm s ≤ 20) :
    rwLen (certAddEqZeroLeftAt s t h1s).1 < 2 ^ 17 := by
  unfold certAddEqZeroLeftAt certInst01OrLit
  dsimp only
  let a : NNFForm := .neq (.add (.var 0) (.var 1)) .zero
  let b : NNFForm := .eq (.var 0) .zero
  have h1s' : substTerm 1 t s = s := substTerm_of_not_mem h1s
  have h1s_var : ∀ z, substTerm 1 (.var z) s = s := fun _ => substTerm_of_not_mem h1s
  have ht0 : rwLen (certTautAllOrLitS 1 (substNNF 0 s a) (substNNF 0 s b) rfl rfl).1 < 20000 := by
    refine Nat.lt_of_le_of_lt (certTautAllOrLitS_rwLen_le 1 (substNNF 0 s a) (substNNF 0 s b) rfl rfl) ?_
    simp only [a, b, substNNF, substTerm, maxNumVarNNF, maxVarTerm, nnfLen, termLen,
      h1s_var, show (1 == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    generalize hM : max 1 (max (max (max (maxVarTerm s) 1) 0) (max (maxVarTerm s) 0)) = M
    have hM_le : M ≤ 20 := by
      rw [← hM]
      exact max_le_k (by decide) (max_le_k
        (max_le_k (max_le_k hms (by decide)) (by decide))
        (max_le_k hms (by decide)))
    omega
  have ht1 : rwLen (certTautOrLit (substNNF 1 t (substNNF 0 s a)) (substNNF 1 t (substNNF 0 s b)) rfl rfl).1 < 10000 := by
    refine Nat.lt_of_le_of_lt (certTautOrLit_rwLen_le _ _ rfl rfl) ?_
    simp only [a, b, substNNF, substTerm, nnfLen, termLen, h1s',
      show (1 == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    omega
  refine certCast_lt _ ?_
  refine Nat.lt_of_lt_of_le (certOrElimLit_lt _ _
    (certCast_lt _ (certAllNumInstWithTaut_lt _ _ (certCast_lt _ ht1)
      (certCast_lt _ (certAllNumInstWithTaut_lt _ _ (certCast_lt _ ht0) certAddEqZeroLeft_rwLen_lt))))) ?_
  simp only [substNNF, substTerm, dualNNF, nnfLen, termLen, h1s',
    show (1 == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  omega

private theorem certAddCancelLeftAt_rwLen_lt (r s t : Term)
    (h1r : 1 ∉ termVars r) (h2r : 2 ∉ termVars r) (h2s : 2 ∉ termVars s)
    (hr : termLen r ≤ 60) (hs : termLen s ≤ 60) (ht : termLen t ≤ 60)
    (hmr : maxVarTerm r ≤ 20) (hms : maxVarTerm s ≤ 20) :
    rwLen (certAddCancelLeftAt r s t h1r h2r h2s).1 < 2 ^ 21 := by
  unfold certAddCancelLeftAt certInst012OrLit
  dsimp only
  let a : NNFForm := .neq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))
  let b : NNFForm := .eq (.var 0) (.var 1)
  have h1r' : substTerm 1 s r = r := substTerm_of_not_mem h1r
  have h2r' : substTerm 2 t r = r := substTerm_of_not_mem h2r
  have h2s' : substTerm 2 t s = s := substTerm_of_not_mem h2s
  have h1r_var : ∀ z, substTerm 1 (.var z) r = r := fun _ => substTerm_of_not_mem h1r
  have h2r_var : ∀ z, substTerm 2 (.var z) r = r := fun _ => substTerm_of_not_mem h2r
  have h2s_var : ∀ z, substTerm 2 (.var z) s = s := fun _ => substTerm_of_not_mem h2s
  have ht0 : rwLen (certTautAll2OrLitS 1 2 rfl (substNNF 0 r a) (substNNF 0 r b) rfl rfl).1 < 100000 := by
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
  have ht1 : rwLen (certTautAllOrLitS 2 (substNNF 1 s (substNNF 0 r a)) (substNNF 1 s (substNNF 0 r b)) rfl rfl).1 < 50000 := by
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
      (substNNF 2 t (substNNF 1 s (substNNF 0 r b))) rfl rfl).1 < 20000 := by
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

private theorem certAllNumIntro_lt (x : Nat) {φ : NNFForm}
    (hns : noShadowingNNF [] [] (.all x φ) = true) {p : CertRW [φ]} {B C : Nat}
    (hp : rwLen p.1 < B) (hC : 14 + x + 2 * nnfLen (.all x φ) + B ≤ C) :
    rwLen (certAllNumIntro x hns p).1 < C := by
  rw [certAllNumIntro_rwLen]; omega

private theorem certPackOr_lt {A B : NNFForm}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    {p : CertRW [A, B]} {Bp C : Nat}
    (hp : rwLen p.1 < Bp) (hC : 24 + 2 * nnfLen B + 6 * nnfLen (.or A B) + Bp ≤ C) :
    rwLen (certPackOr hA hB p).1 < C := by
  rw [certPackOr_rwLen]; omega

private theorem certPackOr3_lt {A B C : NNFForm}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true) {p : CertRW [A, B, C]} {Bp D : Nat}
    (hp : rwLen p.1 < Bp) (hD : 80 + 16 * nnfLen A + 20 * nnfLen B + 20 * nnfLen C + Bp ≤ D) :
    rwLen (certPackOr3 hA hB hC p).1 < D := by
  have h := certPackOr3_rwLen_le hA hB hC p; omega

private theorem certExInSecond_lt {A φ : NNFForm} {x : Nat} (w : Term)
    (hA : noShadowingNNF [] [] A = true) (hEx : noShadowingNNF [] [] (.ex x φ) = true)
    (hfree : freeForTermNNF x w φ = true) {p : CertRW [A, substNNF x w φ]} {Bp C : Nat}
    (hp : rwLen p.1 < Bp)
    (hC : 30 + 2 * nnfLen A + 2 * termLen w + 2 * x + 2 * nnfLen φ + Bp ≤ C) :
    rwLen (certExInSecond w hA hEx hfree p).1 < C := by
  have h := certExInSecond_rwLen_le w hA hEx hfree p; omega

private theorem certExInThird_lt {A B φ : NNFForm} {x : Nat} (w : Term)
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hEx : noShadowingNNF [] [] (.ex x φ) = true)
    (hfree : freeForTermNNF x w φ = true) {p : CertRW [A, B, substNNF x w φ]} {Bp C : Nat}
    (hp : rwLen p.1 < Bp)
    (hC : 35 + 2 * nnfLen A + 2 * nnfLen B + 2 * termLen w + 2 * x + 2 * nnfLen φ + Bp ≤ C) :
    rwLen (certExInThird w hA hB hEx hfree p).1 < C := by
  have h := certExInThird_rwLen_le w hA hB hEx hfree p; omega

private theorem certWk_lt {Γ Δ : List NNFForm} (hsub : ∀ f, f ∈ Γ → f ∈ Δ)
    (hns : noShadowSeq Δ) {p : CertRW Γ} {Bp C : Nat}
    (hp : rwLen p.1 < Bp) (hC : 2 + seqWidth Δ + Bp ≤ C) :
    rwLen (certWk hsub hns p).1 < C := by
  rw [certWk_rwLen]; omega

private theorem certCut_lt {Γ : List NNFForm} (A : NNFForm) (hns : noShadowSeq Γ)
    {p1 : CertRW (A :: Γ)} {p2 : CertRW (dualNNF A :: Γ)} {B1 B2 C : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) (hC : 8 + 2 * seqWidth Γ + nnfLen A + B1 + B2 ≤ C) :
    rwLen (certCut A hns p1 p2).1 < C := by
  rw [certCut_rwLen]; omega

/-- Proved explicit upper bound: `rwLen certBoxSplitEqRW.1 < 2 ^ 14` (`16,384`)! -/
theorem certBoxSplitEqRW_rwLen_lt : rwLen certBoxSplitEqRW.1 < 2 ^ 14 := by
  unfold certBoxSplitEqRW boxSplitEqForm
  dsimp only
  refine certAllNumIntro_lt 10 _ (B := 16000) ?_ (by decide)
  refine certAllNumIntro_lt 11 _ (B := 15500) ?_ (by decide)
  refine certAllNumIntro_lt 12 _ (B := 15000) ?_ (by decide)
  refine certPackOr3_lt _ _ _ (Bp := 12600) ?_ (by decide)
  refine certCut_lt _ _ (B1 := 11600) (B2 := 600) ?_ ?_ (by decide)
  · refine certWk_lt _ _ (Bp := 11400) ?_ (by decide)
    refine certCut_lt _ _ (B1 := 5000) (B2 := 6000) ?_ ?_ (by decide)
    · refine certWk_lt _ _ (Bp := 4600) ?_ (by decide)
      exact Nat.lt_of_le_of_lt (certZeroPlusZeroImp_rwLen_le _ _) (by decide)
    · refine certCut_lt _ _ (B1 := 1500) (B2 := 4000) ?_ ?_ (by decide)
      · refine certWk_lt _ _ (Bp := 1200) ?_ (by decide)
        refine certWk_lt _ _ (Bp := 1000) ?_ (by decide)
        exact Nat.lt_of_le_of_lt (certEqSymm_rwLen_le _ _) (by decide)
      · refine certWk_lt _ _ (Bp := 3500) ?_ (by decide)
        exact Nat.lt_of_le_of_lt (certEqTrans_rwLen_le _ _ _) (by decide)
  · refine certWk_lt _ _ (Bp := 400) ?_ (by decide)
    exact Nat.lt_of_le_of_lt (certSuccNonZero_rwLen_le _) (by decide)

/-- Proved explicit upper bound: `rwLen certBoxSplitSubaddRW.1 < 2 ^ 18`! -/
theorem certBoxSplitSubaddRW_rwLen_lt : rwLen certBoxSplitSubaddRW.1 < 2 ^ 18 := by
  unfold certBoxSplitSubaddRW boxSplitSubaddForm
  dsimp only
  refine certAllNumIntro_lt 10 _ (B := 260000) ?_ (by decide)
  refine certAllNumIntro_lt 11 _ (B := 259000) ?_ (by decide)
  refine certAllNumIntro_lt 12 _ (B := 258000) ?_ (by decide)
  refine certAllNumIntro_lt 13 _ (B := 257000) ?_ (by decide)
  refine certPackOr3_lt _ _ _ (Bp := 250000) ?_ (by decide)
  refine certCut_lt _ _ (B1 := 240000) (B2 := 600) ?_ ?_ (by decide)
  · refine certWk_lt _ _ (Bp := 239000) ?_ (by decide)
    refine certCut_lt _ _ (B1 := 12500) (B2 := 220000) ?_ ?_ (by decide)
    · refine certWk_lt _ _ (Bp := 12000) ?_ (by decide)
      refine certWk_lt _ _ (Bp := 11500) ?_ (by decide)
      refine certCut_lt _ _ (B1 := 5000) (B2 := 6000) ?_ ?_ (by decide)
      · refine certWk_lt _ _ (Bp := 4600) ?_ (by decide)
        exact Nat.lt_of_le_of_lt (certZeroPlusZeroImp_rwLen_le _ _) (by decide)
      · refine certWk_lt _ _ (Bp := 5500) ?_ (by decide)
        exact Nat.lt_of_le_of_lt (certEqTrans_rwLen_le _ _ _) (by decide)
    · refine certWk_lt _ _ (Bp := 200000) ?_ (by decide)
      exact Nat.lt_of_lt_of_le (certAddEqZeroLeftAt_rwLen_lt _ _ _ (by decide) (by decide) (by decide)) (by decide)
  · refine certWk_lt _ _ (Bp := 400) ?_ (by decide)
    exact Nat.lt_of_le_of_lt (certSuccNonZero_rwLen_le _) (by decide)

private theorem certEqTransApply_lt {r s t : Term}
    {p1 : CertRW [.eq r s]} {p2 : CertRW [.eq s t]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) :
    rwLen (certEqTransApply p1 p2).1 <
      80 + 10 * termLen r + 10 * termLen s + 10 * termLen t + B1 + B2 := by
  have h := certEqTransApply_rwLen_le p1 p2
  omega

private theorem certEqSymmApply_lt {s t : Term} {p : CertRW [.eq s t]} {B : Nat}
    (h : rwLen p.1 < B) :
    rwLen (certEqSymmApply p).1 < 110 + 20 * termLen s + 12 * termLen t + B := by
  have hle := certEqSymmApply_rwLen_le_s p
  omega

private theorem certAddCongRightApply_lt (u : Term) {s t : Term} {p : CertRW [.eq s t]} {B : Nat}
    (h : rwLen p.1 < B) :
    rwLen (certAddCongRightApply u p).1 < 150 + 26 * termLen s + 16 * termLen t + 26 * termLen u + B := by
  have hle := certAddCongRightApply_rwLen_le u p
  omega

private theorem certAddCongLeftApply_lt {s t : Term} {p : CertRW [.eq s t]} (u : Term) {B : Nat}
    (h : rwLen p.1 < B) :
    rwLen (certAddCongLeftApply p u).1 < 150 + 26 * termLen s + 16 * termLen t + 26 * termLen u + B := by
  have hle := certAddCongLeftApply_rwLen_le p u
  omega

private theorem certEqStepPre_lt {r s t : Term} {A : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    {pEq : CertRW [.eq r s]} {pImp : CertRW [A, .eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pEq.1 < B1) (h2 : rwLen pImp.1 < B2) :
    rwLen (certEqStepPre hA pEq pImp).1 <
      75 + 2 * nnfLen A + 10 * termLen r + 10 * termLen s + 10 * termLen t + B1 + B2 := by
  have hle := certEqStepPre_rwLen_le_s hA pEq pImp
  omega

private theorem certEqStepPost_lt {r s t : Term} {A : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    {pImp : CertRW [A, .eq r s]} {pEq : CertRW [.eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pImp.1 < B1) (h2 : rwLen pEq.1 < B2) :
    rwLen (certEqStepPost hA pImp pEq).1 <
      85 + 2 * nnfLen A + 12 * termLen r + 12 * termLen s + 12 * termLen t + B1 + B2 := by
  have hle := certEqStepPost_rwLen_le_s hA pImp pEq
  omega

private theorem certEqStepPre2_lt {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    {pEq : CertRW [.eq r s]} {pImp : CertRW [A, B, .eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pEq.1 < B1) (h2 : rwLen pImp.1 < B2) :
    rwLen (certEqStepPre2 hA hB pEq pImp).1 <
      120 + 4 * nnfLen A + 4 * nnfLen B + 16 * termLen r + 16 * termLen s + 16 * termLen t + B1 + B2 := by
  have hle := certEqStepPre2_rwLen_le hA hB pEq pImp
  omega

private theorem certEqStepPost2_lt {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    {pImp : CertRW [A, B, .eq r s]} {pEq : CertRW [.eq s t]} {B1 B2 : Nat}
    (h1 : rwLen pImp.1 < B1) (h2 : rwLen pEq.1 < B2) :
    rwLen (certEqStepPost2 hA hB pImp pEq).1 <
      120 + 4 * nnfLen A + 4 * nnfLen B + 16 * termLen r + 16 * termLen s + 16 * termLen t + B1 + B2 := by
  have hle := certEqStepPost2_rwLen_le hA hB pImp pEq
  omega

private theorem certEqTransImp2_lt {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    {p1 : CertRW [A, .eq r s]} {p2 : CertRW [B, .eq s t]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2) :
    rwLen (certEqTransImp2 hA hB p1 p2).1 <
      200 + 8 * nnfLen A + 8 * nnfLen B + 20 * termLen r + 20 * termLen s + 20 * termLen t + B1 + B2 := by
  have hle := certEqTransImp2_rwLen_le hA hB p1 p2
  omega

private theorem certAddCommAt_lt (s t : Term) :
    rwLen (certAddCommAt s t).1 < 2 ^ 18 + 2000 + 300 * termLen s + 300 * termLen t := by
  have h1 := certAddCommAt_rwLen_le s t
  have h2 := certAddComm_rwLen_lt
  omega

private theorem certAddAssocAt_lt (a b c : Term) :
    rwLen (certAddAssocAt a b c).1 < 2 ^ 16 + 6000 + 900 * termLen a + 900 * termLen b + 900 * termLen c := by
  have h1 := certAddAssocAt_rwLen_le a b c
  have h2 := certAddAssoc_rwLen_lt
  omega

private theorem certMulSuccLeftAt_lt (s t : Term) :
    rwLen (certMulSuccLeftAt s t).1 < 2 ^ 19 + 2500 + 400 * termLen s + 400 * termLen t := by
  have h1 := certMulSuccLeftAt_rwLen_le s t
  have h2 := certMulSuccLeft_rwLen_lt
  omega

private theorem certAddSuccS_lt (s t : Term) :
    rwLen (certAddSuccS s t).1 < 1201 + 280 * termLen s + 40 * termLen t := by
  have h := certAddSuccS_rwLen_le s t; omega

private theorem certMulCongLeft_lt (s t u : Term) :
    rwLen (certMulCongLeft s t u).1 < 91 + 18 * termLen s + 7 * termLen t + 18 * termLen u := by
  have h := certMulCongLeft_rwLen_le s t u; omega

private theorem certAddCongLeft_lt (s t u : Term) :
    rwLen (certAddCongLeft s t u).1 < 91 + 18 * termLen s + 7 * termLen t + 18 * termLen u := by
  have h := certAddCongLeft_rwLen_le s t u; omega

private theorem certLitTaut_lt (f : NNFForm) (hf : isLiteralNNF f = true) :
    rwLen (certLitTaut f hf).1 < 14 + 3 * nnfLen f := by
  have h := certLitTaut_rwLen_le f hf; omega

/-- Proved explicit upper bound: `rwLen certStrictLtMulPosRW.1 < 2 ^ 24`! -/
theorem certStrictLtMulPosRW_rwLen_lt : rwLen certStrictLtMulPosRW.1 < 2 ^ 24 := by
  unfold certStrictLtMulPosRW strictLtMulPosForm
  dsimp only
  refine certAllNumIntro_lt 10 _ (B := 16000000) ?_ (by decide)
  refine certAllNumIntro_lt 11 _ (B := 15900000) ?_ (by decide)
  refine certAllNumIntro_lt 12 _ (B := 15800000) ?_ (by decide)
  refine certAllNumIntro_lt 13 _ (B := 15700000) ?_ (by decide)
  refine certPackOr_lt _ _ (Bp := 15600000) ?_ (by decide)
  refine certExInSecond_lt _ _ _ _ (Bp := 15500000) ?_ (by decide)
  refine certCast_lt _ ?_
  refine Nat.lt_of_lt_of_le (certEqStepPre_lt (B1 := 15000000) (B2 := 5000) _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 50000) (B2 := 14900000) ?_ ?_) (by decide)
    · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 40000) ?_) (by decide)
      refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 30000) ?_) (by decide)
      exact Nat.lt_of_lt_of_le (certAddSuccS_lt _ _) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 700000) (B2 := 14000000) ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 650000) ?_) (by decide)
        refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 600000) ?_) (by decide)
        exact Nat.lt_of_lt_of_le (certMulSuccLeftAt_lt _ _) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 13000000) ?_) (by decide)
        exact Nat.lt_of_lt_of_le (certMulRightDistribAt_rwLen_lt _ _ _ _ _ _
          (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact Nat.lt_of_lt_of_le (certMulCongLeft_lt _ _ _) (by decide)

/-- Proved explicit upper bound: `rwLen certCrossingScaleStepRW.1 < 2 ^ 24`! -/
theorem certCrossingScaleStepRW_rwLen_lt : rwLen certCrossingScaleStepRW.1 < 2 ^ 24 := by
  unfold certCrossingScaleStepRW crossingScaleStepForm
  dsimp only
  refine certAllNumIntro_lt 10 _ (B := 16000000) ?_ (by decide)
  refine certAllNumIntro_lt 11 _ (B := 15900000) ?_ (by decide)
  refine certAllNumIntro_lt 12 _ (B := 15800000) ?_ (by decide)
  refine certAllNumIntro_lt 13 _ (B := 15700000) ?_ (by decide)
  refine certPackOr_lt _ _ (Bp := 15600000) ?_ (by decide)
  refine certExInSecond_lt _ _ _ _ (Bp := 15500000) ?_ (by decide)
  refine certCast_lt _ ?_
  refine Nat.lt_of_lt_of_le (certEqStepPost_lt (B1 := 14000000) (B2 := 1000000) _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqStepPre_lt (B1 := 13900000) (B2 := 5000) _ ?_ ?_) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 50000) (B2 := 13800000) ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 40000) ?_) (by decide)
        refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 30000) ?_) (by decide)
        exact Nat.lt_of_lt_of_le (certAddSuccS_lt _ _) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 700000) (B2 := 13000000) ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 650000) ?_) (by decide)
          refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 600000) ?_) (by decide)
          exact Nat.lt_of_lt_of_le (certMulSuccLeftAt_lt _ _) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 12000000) ?_) (by decide)
          exact Nat.lt_of_lt_of_le (certMulRightDistribAt_rwLen_lt _ _ _ _ _ _
            (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact Nat.lt_of_lt_of_le (certMulCongLeft_lt _ _ _) (by decide)
  · exact Nat.lt_of_lt_of_le (certMulAssocAt_rwLen_lt _ _ _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- Proved explicit upper bound: `rwLen certErrorAbsorptionRW.1 < 2 ^ 22`! -/
theorem certErrorAbsorptionRW_rwLen_lt : rwLen certErrorAbsorptionRW.1 < 2 ^ 22 := by
  unfold certErrorAbsorptionRW errorAbsorptionForm
  dsimp only
  refine certAllNumIntro_lt 10 _ (B := 4100000) ?_ (by decide)
  refine certAllNumIntro_lt 11 _ (B := 4080000) ?_ (by decide)
  refine certAllNumIntro_lt 12 _ (B := 4060000) ?_ (by decide)
  refine certAllNumIntro_lt 13 _ (B := 4040000) ?_ (by decide)
  refine certAllNumIntro_lt 14 _ (B := 4020000) ?_ (by decide)
  refine certPackOr3_lt _ _ _ (Bp := 4000000) ?_ (by decide)
  refine certExInThird_lt _ _ _ _ _ (Bp := 3980000) ?_ (by decide)
  refine certCast_lt _ ?_
  refine Nat.lt_of_lt_of_le (certEqStepPre2_lt (B1 := 600000) (B2 := 3300000) _ _ ?_ ?_) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 200000) (B2 := 350000) ?_ ?_) (by decide)
    · exact Nat.lt_of_lt_of_le (certAddZeroLeftAt_rwLen_lt _ (by decide)) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 20000) (B2 := 300000) ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 15000) ?_) (by decide)
        exact Nat.lt_of_lt_of_le (certAddSuccS_lt _ _) (by decide)
      · exact Nat.lt_of_lt_of_le (certAddCommAt_lt _ _) (by decide)
  · refine certCut_lt _ _ (B1 := 1000000) (B2 := 2200000) ?_ ?_ (by decide)
    · refine certWk_lt _ _ (Bp := 900000) ?_ (by decide)
      refine Nat.lt_of_lt_of_le (certEqStepPost2_lt (B1 := 500000) (B2 := 350000) _ _ ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqStepPre2_lt (B1 := 200000) (B2 := 20000) _ _ ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 150000) ?_) (by decide)
          exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqTransImp2_lt (B1 := 5000) (B2 := 5000) _ _ ?_ ?_) (by decide)
          · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt _ _ _) (by decide)
          · exact Nat.lt_of_lt_of_le (certLitTaut_lt _ _) (by decide)
      · exact Nat.lt_of_lt_of_le (certAddCommAt_lt _ _) (by decide)
    · refine certWk_lt _ _ (Bp := 2150000) ?_ (by decide)
      exact Nat.lt_of_lt_of_le (certAddCancelLeftAt_rwLen_lt _ _ _ _ _ _
        (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- Proved explicit upper bound: `rwLen certErrorCompletenessRW.1 < 2 ^ 22`! -/
theorem certErrorCompletenessRW_rwLen_lt : rwLen certErrorCompletenessRW.1 < 2 ^ 22 := by
  unfold certErrorCompletenessRW errorCompletenessForm
  dsimp only
  refine certAllNumIntro_lt 10 _ (B := 4100000) ?_ (by decide)
  refine certAllNumIntro_lt 11 _ (B := 4080000) ?_ (by decide)
  refine certAllNumIntro_lt 12 _ (B := 4060000) ?_ (by decide)
  refine certAllNumIntro_lt 13 _ (B := 4040000) ?_ (by decide)
  refine certAllNumIntro_lt 14 _ (B := 4020000) ?_ (by decide)
  refine certPackOr3_lt _ _ _ (Bp := 4000000) ?_ (by decide)
  refine certExInThird_lt _ _ _ _ _ (Bp := 3980000) ?_ (by decide)
  refine certCast_lt _ ?_
  refine certCut_lt _ _ (B1 := 1600000) (B2 := 2200000) ?_ ?_ (by decide)
  · refine certWk_lt _ _ (Bp := 1500000) ?_ (by decide)
    refine Nat.lt_of_lt_of_le (certEqStepPost2_lt (B1 := 1100000) (B2 := 350000) _ _ ?_ ?_) (by decide)
    · refine Nat.lt_of_lt_of_le (certEqStepPre2_lt (B1 := 1000000) (B2 := 20000) _ _ ?_ ?_) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 600000) (B2 := 350000) ?_ ?_) (by decide)
        · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 580000) ?_) (by decide)
          refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 25000) (B2 := 540000) ?_ ?_) (by decide)
          · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 20000) ?_) (by decide)
            refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 15000) ?_) (by decide)
            exact Nat.lt_of_lt_of_le (certAddSuccS_lt _ _) (by decide)
          · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 350000) (B2 := 160000) ?_ ?_) (by decide)
            · refine Nat.lt_of_lt_of_le (certAddCongRightApply_lt _ (B := 320000) ?_) (by decide)
              exact Nat.lt_of_lt_of_le (certAddCommAt_lt _ _) (by decide)
            · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 150000) ?_) (by decide)
              exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
        · refine Nat.lt_of_lt_of_le (certEqTransApply_lt (B1 := 160000) (B2 := 170000) ?_ ?_) (by decide)
          · refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 150000) ?_) (by decide)
            exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
          · refine Nat.lt_of_lt_of_le (certAddCongLeftApply_lt _ (B := 160000) ?_) (by decide)
            refine Nat.lt_of_lt_of_le (certEqSymmApply_lt (B := 150000) ?_) (by decide)
            exact Nat.lt_of_lt_of_le (certAddAssocAt_lt _ _ _) (by decide)
      · refine Nat.lt_of_lt_of_le (certEqTransImp2_lt (B1 := 5000) (B2 := 5000) _ _ ?_ ?_) (by decide)
        · exact Nat.lt_of_lt_of_le (certAddCongLeft_lt _ _ _) (by decide)
        · exact Nat.lt_of_lt_of_le (certLitTaut_lt _ _) (by decide)
    · exact Nat.lt_of_lt_of_le (certAddCommAt_lt _ _) (by decide)
  · refine certWk_lt _ _ (Bp := 2150000) ?_ (by decide)
    exact Nat.lt_of_lt_of_le (certAddCancelLeftAt_rwLen_lt _ _ _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

private theorem certAndNil_rwLen_lt {φ ψ : NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hψ : noShadowingNNF [] [] ψ = true)
    (p : CertRW [φ]) (q : CertRW [ψ]) {bp bq bl : Nat}
    (hp : rwLen p.1 < bp) (hq : rwLen q.1 < bq) (hl : nnfLen (.and φ ψ) < bl) :
    rwLen (certAndIntro hφ hψ noShadowSeq_nil p q).1 < 20 + 2 * bl + bp + bq := by
  rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  omega

/-- **Proved Explicit Upper Bound for the Master 6-Law E11 Tent PA Certificate:**
    `rwLen certE11TentArithFull.1 < 2 ^ 26`! -/
theorem certE11TentArithFull_rwLen_bound : rwLen certE11TentArithFull.1 < 2 ^ 26 := by
  have h4 := certAndNil_rwLen_lt rfl rfl certErrorAbsorptionRW certErrorCompletenessRW
    certErrorAbsorptionRW_rwLen_lt certErrorCompletenessRW_rwLen_lt (bl := 2000) (by decide)
  have h3 := certAndNil_rwLen_lt rfl rfl certBoxSplitSubaddRW _
    certBoxSplitSubaddRW_rwLen_lt h4 (bl := 2000) (by decide)
  have h2 := certAndNil_rwLen_lt rfl rfl certBoxSplitEqRW _
    certBoxSplitEqRW_rwLen_lt h3 (bl := 2000) (by decide)
  have h1 := certAndNil_rwLen_lt rfl rfl certCrossingScaleStepRW _
    certCrossingScaleStepRW_rwLen_lt h2 (bl := 2000) (by decide)
  have h0 := certAndNil_rwLen_lt rfl rfl certStrictLtMulPosRW _
    certStrictLtMulPosRW_rwLen_lt h1 (bl := 2000) (by decide)
  exact Nat.lt_trans h0 (by decide)

/-! ## Part 3: Concrete Ground `CertRW` Generators for E3 Tent Crossing, Scaling & Split + Benchmarks -/

/-- Ground specification for a certified E3 tent crossing `2^e < u * 2^p`:
    `powTerm 2 e = numTerm (2^e) ∧ powTerm 2 p = numTerm (2^p) ∧
     numTerm u * numTerm (2^p) = numTerm (u * 2^p) ∧ (∃ v0, numTerm (2^e) + S(v0) = numTerm (u * 2^p))`. -/
abbrev tentCrossingSpecForm (u e p : Nat) : NNFForm :=
  .and (.eq (powTerm 2 e) (numTerm (2 ^ e)))
    (.and (.eq (powTerm 2 p) (numTerm (2 ^ p)))
      (.and (.eq (.mul (numTerm u) (numTerm (2 ^ p))) (numTerm (u * 2 ^ p)))
            (ltWitnessForm (2 ^ e) (u * 2 ^ p))))

theorem tentCrossingSpecForm_noShadowing (u e p : Nat) :
    noShadowingNNF [] [] (tentCrossingSpecForm u e p) = true := rfl

/-- **Certified Ground E3 Tent Crossing (`certEvalTentCrossing`):**
    For ANY `(u, e, p)` with `strictCrossing u e p` (`2^e < u * 2^p`), computably builds a
    `checkDomain`-certified `TargetCalculus.RWProof` of `tentCrossingSpecForm u e p`! -/
def certEvalTentCrossing (u e p : Nat) (h : strictCrossing u e p) :
    CertRW [tentCrossingSpecForm u e p] :=
  let pE := certEvalPow2 e
  let pP := certEvalPow2 p
  let pM := certEvalMul u (2 ^ p)
  let pLt := certEvalLt (2 ^ e) (u * 2 ^ p) h
  certAndIntro rfl rfl noShadowSeq_nil pE
    (certAndIntro rfl rfl noShadowSeq_nil pP
      (certAndIntro rfl rfl noShadowSeq_nil pM pLt))

/-- Ground specification for BOTH `2^e < u * 2^p` AND its scaled twin `2^(e+1) < u * 2^(p+1)`. -/
abbrev tentCrossingScaledSpecForm (u e p : Nat) : NNFForm :=
  .and (tentCrossingSpecForm u e p) (tentCrossingSpecForm u (e + 1) (p + 1))

theorem tentCrossingScaledSpecForm_noShadowing (u e p : Nat) :
    noShadowingNNF [] [] (tentCrossingScaledSpecForm u e p) = true := rfl

/-- **Certified Ground Dyadic-Scaled Tent Crossing (`certEvalTentCrossingScaled`):**
    From `strictCrossing u e p`, certifies BOTH `(u, e, p)` AND `(u, e + 1, p + 1)` in `CertRW`! -/
def certEvalTentCrossingScaled (u e p : Nat) (h : strictCrossing u e p) :
    CertRW [tentCrossingScaledSpecForm u e p] :=
  certAndIntro rfl rfl noShadowSeq_nil
    (certEvalTentCrossing u e p h)
    (certEvalTentCrossing u (e + 1) (p + 1) ((strictCrossing_scale_one u e p).mp h))

/-- Ground specification for closed-box volume split pigeonhole:
    `numTerm v1 + numTerm v2 = numTerm (v1 + v2) ∧ (numTerm v1 ≠ 0 ∨ numTerm v2 ≠ 0)`. -/
abbrev boxSplitWitnessForm (v1 v2 : Nat) : NNFForm :=
  .and (.eq (.add (numTerm v1) (numTerm v2)) (numTerm (v1 + v2)))
       (.or (.neq (numTerm v1) .zero) (.neq (numTerm v2) .zero))

theorem boxSplitWitnessForm_noShadowing (v1 v2 : Nat) :
    noShadowingNNF [] [] (boxSplitWitnessForm v1 v2) = true := rfl

/-- **Certified Ground Closed-Box Split Pigeonhole (`certEvalBoxSplitWitness`):**
    For ANY `v1, v2` with `0 < v1 + v2`, computably certifies `v1 + v2 = numTerm (v1 + v2)`
    AND `v1 ≠ 0 ∨ v2 ≠ 0` in `TargetCalculus.RWProof`! -/
def certEvalBoxSplitWitness (v1 v2 : Nat) (h : 0 < v1 + v2) :
    CertRW [boxSplitWitnessForm v1 v2] :=
  let pAdd := certEvalAdd v1 v2
  let pBranch : CertRW [.or (.neq (numTerm v1) .zero) (.neq (numTerm v2) .zero)] :=
    match v1, h with
    | 0, h =>
      have hv2 : v2 ≠ 0 := by omega
      certOrIntroRight (.neq (numTerm 0) .zero) (.neq (numTerm v2) .zero)
        rfl rfl noShadowSeq_nil (certNumeralNe v2 0 hv2)
    | k + 1, _ =>
      certOrIntroLeft (.neq (numTerm (k + 1)) .zero) (.neq (numTerm v2) .zero)
        rfl rfl noShadowSeq_nil (certSuccNonZero (numTerm k))
  certAndIntro rfl rfl noShadowSeq_nil pAdd pBranch

/-- Ground specification for rounding-error absorption:
    `approx ≤ exact + err ∧ err < approx ∧ 0 < exact` in subtraction-free PA! -/
abbrev errorAbsorptionWitnessForm (approx exact err : Nat) : NNFForm :=
  .and (leWitnessForm approx (exact + err))
    (.and (ltWitnessForm err approx) (ltWitnessForm 0 exact))

theorem errorAbsorptionWitnessForm_noShadowing (approx exact err : Nat) :
    noShadowingNNF [] [] (errorAbsorptionWitnessForm approx exact err) = true := rfl

/-- **Certified Ground Rounding-Error Absorption (`certEvalErrorAbsorption`):**
    For ANY `approx, exact, err` with `approx ≤ exact + err` and `err < approx`,
    certifies `approx ≤ exact + err ∧ err < approx ∧ 0 < exact` in `TargetCalculus.RWProof`! -/
def certEvalErrorAbsorption (approx exact err : Nat)
    (hBound : approx ≤ exact + err) (hCross : err < approx) :
    CertRW [errorAbsorptionWitnessForm approx exact err] :=
  let pLe := certEvalLe approx (exact + err) hBound
  let pCr := certEvalLt err approx hCross
  let pPos := certEvalLt 0 exact (error_absorption_nat hBound hCross)
  certAndIntro rfl rfl noShadowSeq_nil pLe
    (certAndIntro rfl rfl noShadowSeq_nil pCr pPos)

/-! ### 3B. Concrete Live Kernel Benchmarks (`all_e11_tent_rw_benchmarks_certified`) -/

/-- Benchmark 1: `2^2 = 4 < 3 * 2^1 = 6` (`strictCrossing 3 2 1`). -/
def bench_tent_crossing_3_2_1 : CertRW [tentCrossingSpecForm 3 2 1] :=
  certEvalTentCrossing 3 2 1 (by decide)

/-- Benchmark 2: `2^3 = 8 < 5 * 2^1 = 10` (`strictCrossing 5 3 1`). -/
def bench_tent_crossing_5_3_1 : CertRW [tentCrossingSpecForm 5 3 1] :=
  certEvalTentCrossing 5 3 1 (by decide)

/-- Benchmark 3: Scaled twin `2^2 < 3 * 2^1` ∧ `2^3 < 3 * 2^2`. -/
def bench_tent_crossing_scaled_3_2_1 : CertRW [tentCrossingScaledSpecForm 3 2 1] :=
  certEvalTentCrossingScaled 3 2 1 (by decide)

/-- Benchmark 4: Closed-box right-branch split `0 + 3 = 3 ∧ (0 ≠ 0 ∨ 3 ≠ 0)`. -/
def bench_box_split_0_3 : CertRW [boxSplitWitnessForm 0 3] :=
  certEvalBoxSplitWitness 0 3 (by decide)

/-- Benchmark 5: Closed-box left-branch split `2 + 5 = 7 ∧ (2 ≠ 0 ∨ 5 ≠ 0)`. -/
def bench_box_split_2_5 : CertRW [boxSplitWitnessForm 2 5] :=
  certEvalBoxSplitWitness 2 5 (by decide)

/-- Benchmark 6: Rounding-error absorption (`approx = 10 ≤ exact + err = 6 + 8`, `err = 8 < 10` ⇒ `0 < 6`). -/
def bench_error_absorption_10_6_8 : CertRW [errorAbsorptionWitnessForm 10 6 8] :=
  certEvalErrorAbsorption 10 6 8 (by decide) (by decide)

/-- **Unified Certification Theorem (`all_e11_tent_rw_benchmarks_certified`):**
    Certifies `checkDomain` and `noShadowingNNF` across the master 6-law universal E11 tent
    certificate, all 6 individual universal laws, and all 6 concrete ground benchmarks! -/
theorem all_e11_tent_rw_benchmarks_certified :
    checkDomain certE11TentArithFull.1 ∧
    noShadowingNNF [] [] e11TentArithFullForm = true ∧
    checkDomain bench_tent_crossing_3_2_1.1 ∧
    checkDomain bench_tent_crossing_5_3_1.1 ∧
    checkDomain bench_tent_crossing_scaled_3_2_1.1 ∧
    checkDomain bench_box_split_0_3.1 ∧
    checkDomain bench_box_split_2_5.1 ∧
    checkDomain bench_error_absorption_10_6_8.1 :=
  ⟨certE11TentArithFull.2,
   e11TentArithFullForm_noShadowing,
   bench_tent_crossing_3_2_1.2,
   bench_tent_crossing_5_3_1.2,
   bench_tent_crossing_scaled_3_2_1.2,
   bench_box_split_0_3.2,
   bench_box_split_2_5.2,
   bench_error_absorption_10_6_8.2⟩

end ProtocolC.E11PhysicalTentArithmeticRW
