/-
  Protocol C — Agent PC-EXACT-CUT-RANK: Exact `NNFForm` Logical Complexity,
  `RWProof` Cut-Rank, Derivation Height, Cut-Free Subformula Property &
  Quantitative Link to `CutEliminationComplexity.elimAllCuts` and `tower 1000`.

  Pure constructive Lean 4 (`Init` + `ProtocolC.TargetCalculus` +
  `ProtocolC.TargetIFormula` + `ProtocolC.ATR0Calibration` +
  `ProtocolC.NaturalOrderBarInductionSoundness` +
  `ProtocolC.CutEliminationComplexity` ONLY — ZERO Mathlib):
    1. Exact `NNFForm` logical complexity (`nnfComplexity`), quantifier rank
       (`nnfQuantRank`), and second-order quantifier count (`nnfSetQuantCount`),
       with duality symmetry (`dualNNF`), term/set substitution invariance
       (`substNNF`, `substSetNNF`), and `nnfComplexity φ + 1 ≤ nnfLen φ`.
    2. Exact `RWProof` cut-rank (`rwCutRank`), derivation height (`rwHeight`),
       logical inference node count (`rwLogicalNodes`), weakening count
       (`rwWkCount`), and cut-free predicate (`rwIsCutFree`):
         - `rwCutRank p = 0 ↔ rwCutCount p = 0`
         - `rwHeight p ≤ rwLogicalNodes p ≤ rwLen p` and `rwLogicalNodes p ≤ rwNodes p`
         - `rwWkCount p = 0 → rwHeight p ≤ rwNodes p ∧ rwNodes p ≤ rwLen p`
         - `rwCutRank p ≤ rwLen p`
         - Exact cut-composition laws for `rwCutRank` and `rwHeight`
         - Exact cut-free first-order & `Σ⁰₁` subformula property
           (`cutFree_firstOrder_all_firstOrder`, `cutFree_sigma01_no_set_quantifiers`):
           no hidden second-order detours anywhere in a cut-free derivation of a
           first-order / `Σ⁰₁` sequent!
    3. Quantitative bridge to `CutEliminationComplexity.elimAllCuts` and `tower 1000`,
       plus exact kernel-verified constants for `exists_u_I_form`:
         - `nnfLen (nnf exists_u_I_form .pos) = 22991`
         - `nnfComplexity (nnf exists_u_I_form .pos) = 332`
         - `nnfQuantRank (nnf exists_u_I_form .pos) = 25`
         - `elimAllCuts 22991 333 ≤ tower 337 < tower 1000` (663 levels headroom).

  Hygiene contract:
    - ZERO Mathlib
    - ZERO `sorry` / `admit`
    - ZERO `native_decide`
    - ZERO custom axioms (100% constructive `#print axioms ⊆ {propext, Quot.sound}`)
-/

import ProtocolC.TargetCalculus
import ProtocolC.TargetIFormula
import ProtocolC.ATR0Calibration
import ProtocolC.NaturalOrderBarInductionSoundness
import ProtocolC.CutEliminationComplexity

namespace ProtocolC.CutRankAndSubformulaComplexity

open ProtocolC.TargetCalculus
open ProtocolC.ATR0Calibration
open ProtocolC.NaturalOrderBarInductionSoundness
open ProtocolC.CalculusConversion (tower tower_strictMono)
open ProtocolC.CutEliminationComplexity

/-! =========================================================================
    PART 1. EXACT `NNFForm` LOGICAL COMPLEXITY, QUANTIFIER RANK & SYMMETRY
    ========================================================================= -/

/-- Exact logical complexity (connective + quantifier count) of an `NNFForm`.
    Literals have complexity `0`. -/
def nnfComplexity : NNFForm → Nat
  | .eq _ _ => 0
  | .neq _ _ => 0
  | .mem _ _ => 0
  | .nmem _ _ => 0
  | .and f1 f2 => nnfComplexity f1 + nnfComplexity f2 + 1
  | .or f1 f2 => nnfComplexity f1 + nnfComplexity f2 + 1
  | .all _ f => nnfComplexity f + 1
  | .ex _ f => nnfComplexity f + 1
  | .allSet _ f => nnfComplexity f + 1
  | .exSet _ f => nnfComplexity f + 1

/-- Exact quantifier nesting depth of an `NNFForm`. -/
def nnfQuantRank : NNFForm → Nat
  | .eq _ _ => 0
  | .neq _ _ => 0
  | .mem _ _ => 0
  | .nmem _ _ => 0
  | .and f1 f2 => max (nnfQuantRank f1) (nnfQuantRank f2)
  | .or f1 f2 => max (nnfQuantRank f1) (nnfQuantRank f2)
  | .all _ f => nnfQuantRank f + 1
  | .ex _ f => nnfQuantRank f + 1
  | .allSet _ f => nnfQuantRank f + 1
  | .exSet _ f => nnfQuantRank f + 1

/-- Exact count of second-order quantifiers (`allSet`, `exSet`) in an `NNFForm`. -/
def nnfSetQuantCount : NNFForm → Nat
  | .eq _ _ => 0
  | .neq _ _ => 0
  | .mem _ _ => 0
  | .nmem _ _ => 0
  | .and f1 f2 => nnfSetQuantCount f1 + nnfSetQuantCount f2
  | .or f1 f2 => nnfSetQuantCount f1 + nnfSetQuantCount f2
  | .all _ f => nnfSetQuantCount f
  | .ex _ f => nnfSetQuantCount f
  | .allSet _ f => nnfSetQuantCount f + 1
  | .exSet _ f => nnfSetQuantCount f + 1

/-- Duality symmetry for logical complexity: `nnfComplexity (dualNNF φ) = nnfComplexity φ`. -/
theorem nnfComplexity_dual (φ : NNFForm) :
    nnfComplexity (dualNNF φ) = nnfComplexity φ := by
  induction φ with
  | eq _ _ => rfl
  | neq _ _ => rfl
  | mem _ _ => rfl
  | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 => simp only [dualNNF, nnfComplexity, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp only [dualNNF, nnfComplexity, ih1, ih2]
  | all _ f ih => simp only [dualNNF, nnfComplexity, ih]
  | ex _ f ih => simp only [dualNNF, nnfComplexity, ih]
  | allSet _ f ih => simp only [dualNNF, nnfComplexity, ih]
  | exSet _ f ih => simp only [dualNNF, nnfComplexity, ih]

/-- Duality symmetry for quantifier rank: `nnfQuantRank (dualNNF φ) = nnfQuantRank φ`. -/
theorem nnfQuantRank_dual (φ : NNFForm) :
    nnfQuantRank (dualNNF φ) = nnfQuantRank φ := by
  induction φ with
  | eq _ _ => rfl
  | neq _ _ => rfl
  | mem _ _ => rfl
  | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 => simp only [dualNNF, nnfQuantRank, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp only [dualNNF, nnfQuantRank, ih1, ih2]
  | all _ f ih => simp only [dualNNF, nnfQuantRank, ih]
  | ex _ f ih => simp only [dualNNF, nnfQuantRank, ih]
  | allSet _ f ih => simp only [dualNNF, nnfQuantRank, ih]
  | exSet _ f ih => simp only [dualNNF, nnfQuantRank, ih]

/-- Term substitution invariance for logical complexity:
    `nnfComplexity (substNNF x t φ) = nnfComplexity φ`. -/
theorem nnfComplexity_substNNF (x : Nat) (t : Term) (φ : NNFForm) :
    nnfComplexity (substNNF x t φ) = nnfComplexity φ := by
  induction φ with
  | eq _ _ => rfl
  | neq _ _ => rfl
  | mem _ _ => rfl
  | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 => simp only [substNNF, nnfComplexity, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp only [substNNF, nnfComplexity, ih1, ih2]
  | all y f ih =>
      simp only [substNNF]
      cases h : (y == x) with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, nnfComplexity, ih]
  | ex y f ih =>
      simp only [substNNF]
      cases h : (y == x) with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, nnfComplexity, ih]
  | allSet _ f ih => simp only [substNNF, nnfComplexity, ih]
  | exSet _ f ih => simp only [substNNF, nnfComplexity, ih]

/-- Term substitution invariance for quantifier rank:
    `nnfQuantRank (substNNF x t φ) = nnfQuantRank φ`. -/
theorem nnfQuantRank_substNNF (x : Nat) (t : Term) (φ : NNFForm) :
    nnfQuantRank (substNNF x t φ) = nnfQuantRank φ := by
  induction φ with
  | eq _ _ => rfl
  | neq _ _ => rfl
  | mem _ _ => rfl
  | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 => simp only [substNNF, nnfQuantRank, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp only [substNNF, nnfQuantRank, ih1, ih2]
  | all y f ih =>
      simp only [substNNF]
      cases h : (y == x) with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, nnfQuantRank, ih]
  | ex y f ih =>
      simp only [substNNF]
      cases h : (y == x) with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, nnfQuantRank, ih]
  | allSet _ f ih => simp only [substNNF, nnfQuantRank, ih]
  | exSet _ f ih => simp only [substNNF, nnfQuantRank, ih]

/-- Set substitution invariance for logical complexity:
    `nnfComplexity (substSetNNF X Y φ) = nnfComplexity φ`. -/
theorem nnfComplexity_substSetNNF (X Y : Nat) (φ : NNFForm) :
    nnfComplexity (substSetNNF X Y φ) = nnfComplexity φ := by
  induction φ with
  | eq _ _ => rfl
  | neq _ _ => rfl
  | mem _ Z =>
      simp only [substSetNNF]
      cases h : (Z == X) <;> rfl
  | nmem _ Z =>
      simp only [substSetNNF]
      cases h : (Z == X) <;> rfl
  | and f1 f2 ih1 ih2 => simp only [substSetNNF, nnfComplexity, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp only [substSetNNF, nnfComplexity, ih1, ih2]
  | all _ f ih => simp only [substSetNNF, nnfComplexity, ih]
  | ex _ f ih => simp only [substSetNNF, nnfComplexity, ih]
  | allSet Z f ih =>
      simp only [substSetNNF]
      cases h : (Z == X) with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, nnfComplexity, ih]
  | exSet Z f ih =>
      simp only [substSetNNF]
      cases h : (Z == X) with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, nnfComplexity, ih]

/-- Quantifier rank never exceeds logical complexity: `nnfQuantRank φ ≤ nnfComplexity φ`. -/
theorem nnfQuantRank_le_complexity (φ : NNFForm) :
    nnfQuantRank φ ≤ nnfComplexity φ := by
  induction φ with
  | eq _ _ => exact Nat.le_refl 0
  | neq _ _ => exact Nat.le_refl 0
  | mem _ _ => exact Nat.le_refl 0
  | nmem _ _ => exact Nat.le_refl 0
  | and _ _ ih1 ih2 => simp only [nnfQuantRank, nnfComplexity]; omega
  | or _ _ ih1 ih2 => simp only [nnfQuantRank, nnfComplexity]; omega
  | all _ _ ih => simp only [nnfQuantRank, nnfComplexity]; omega
  | ex _ _ ih => simp only [nnfQuantRank, nnfComplexity]; omega
  | allSet _ _ ih => simp only [nnfQuantRank, nnfComplexity]; omega
  | exSet _ _ ih => simp only [nnfQuantRank, nnfComplexity]; omega

/-- Strict length dominance: `nnfComplexity φ + 1 ≤ nnfLen φ` for every `φ : NNFForm`. -/
theorem nnfComplexity_succ_le_nnfLen (φ : NNFForm) :
    nnfComplexity φ + 1 ≤ nnfLen φ := by
  induction φ with
  | eq t1 t2 =>
      have h1 := termLen_pos t1
      have h2 := termLen_pos t2
      simp only [nnfComplexity, nnfLen]; omega
  | neq t1 t2 =>
      have h1 := termLen_pos t1
      have h2 := termLen_pos t2
      simp only [nnfComplexity, nnfLen]; omega
  | mem t X =>
      have h1 := termLen_pos t
      simp only [nnfComplexity, nnfLen]; omega
  | nmem t X =>
      have h1 := termLen_pos t
      simp only [nnfComplexity, nnfLen]; omega
  | and _ _ ih1 ih2 => simp only [nnfComplexity, nnfLen]; omega
  | or _ _ ih1 ih2 => simp only [nnfComplexity, nnfLen]; omega
  | all _ _ ih => simp only [nnfComplexity, nnfLen]; omega
  | ex _ _ ih => simp only [nnfComplexity, nnfLen]; omega
  | allSet _ _ ih => simp only [nnfComplexity, nnfLen]; omega
  | exSet _ _ ih => simp only [nnfComplexity, nnfLen]; omega

/-- Non-strict length dominance: `nnfComplexity φ ≤ nnfLen φ`. -/
theorem nnfComplexity_le_nnfLen (φ : NNFForm) :
    nnfComplexity φ ≤ nnfLen φ :=
  Nat.le_of_succ_le (nnfComplexity_succ_le_nnfLen φ)

/-- Quantifier rank is strictly below serialized length: `nnfQuantRank φ < nnfLen φ`. -/
theorem nnfQuantRank_lt_nnfLen (φ : NNFForm) :
    nnfQuantRank φ < nnfLen φ :=
  Nat.lt_of_le_of_lt (nnfQuantRank_le_complexity φ) (nnfComplexity_succ_le_nnfLen φ)

/-- First-order `NNFForm` preservation under term substitution. -/
theorem isFirstOrderNNF_substNNF (x : Nat) (t : Term) (φ : NNFForm) :
    isFirstOrderNNF (substNNF x t φ) = isFirstOrderNNF φ := by
  induction φ with
  | eq _ _ => rfl
  | neq _ _ => rfl
  | mem _ _ => rfl
  | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 => simp only [substNNF, isFirstOrderNNF, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp only [substNNF, isFirstOrderNNF, ih1, ih2]
  | all y f ih =>
      simp only [substNNF]
      cases h : (y == x) with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, isFirstOrderNNF, ih]
  | ex y f ih =>
      simp only [substNNF]
      cases h : (y == x) with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, isFirstOrderNNF, ih]
  | allSet _ _ _ => rfl
  | exSet _ _ _ => rfl

/-- First-order `NNFForm` formulas have zero second-order quantifiers. -/
theorem isFirstOrderNNF_implies_zero_setQuants (φ : NNFForm) :
    isFirstOrderNNF φ = true → nnfSetQuantCount φ = 0 := by
  induction φ with
  | eq _ _ => intro _; rfl
  | neq _ _ => intro _; rfl
  | mem _ _ => intro h; cases h
  | nmem _ _ => intro h; cases h
  | and f1 f2 ih1 ih2 =>
      intro h
      simp only [isFirstOrderNNF, Bool.and_eq_true] at h
      simp only [nnfSetQuantCount, ih1 h.1, ih2 h.2]
  | or f1 f2 ih1 ih2 =>
      intro h
      simp only [isFirstOrderNNF, Bool.and_eq_true] at h
      simp only [nnfSetQuantCount, ih1 h.1, ih2 h.2]
  | all _ f ih => intro h; exact ih h
  | ex _ f ih => intro h; exact ih h
  | allSet _ _ _ => intro h; cases h
  | exSet _ _ _ => intro h; cases h


/-! =========================================================================
    PART 2. `RWProof` CUT-RANK, DERIVATION HEIGHT, NODE METRICS &
            EXACT CUT-FREE SUBFORMULA PROPERTY
    ========================================================================= -/

/-- Exact cut-rank of an `RWProof`: `0` if cut-free, otherwise the maximum of
    `nnfComplexity φ + 1` over all cut formulas `φ` occurring in the proof. -/
def rwCutRank : {Γ : List NNFForm} → RWProof Γ → Nat
  | _, .ax1 _ _ _ => 0
  | _, .ax2Subst _ _ _ _ _ _ => 0
  | _, .ia _ _ _ => 0
  | _, .ca _ _ _ _ _ _ => 0
  | _, .reflex _ _ => 0
  | _, .addzero _ _ => 0
  | _, .addsucc _ _ _ => 0
  | _, .mulzero _ _ => 0
  | _, .mulsucc _ _ _ => 0
  | _, .succinj _ _ _ => 0
  | _, .succnonzero _ _ => 0
  | _, .or0 _ _ _ p => rwCutRank p
  | _, .or1 _ _ _ p => rwCutRank p
  | _, .and _ _ _ p1 p2 => max (rwCutRank p1) (rwCutRank p2)
  | _, .allNum _ _ _ _ _ _ _ p => rwCutRank p
  | _, .allSet _ _ _ _ _ _ _ p => rwCutRank p
  | _, .exNum _ _ _ _ _ p => rwCutRank p
  | _, .exSet _ _ _ _ _ p => rwCutRank p
  | _, .cut _ f p1 p2 => max (nnfComplexity f + 1) (max (rwCutRank p1) (rwCutRank p2))
  | _, .wk _ p => rwCutRank p
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p1 p2 =>
      max (rwCutRank p1) (rwCutRank p2)

/-- Exact logical derivation height of an `RWProof` (`wk` is structural and height-preserving,
    matching `rwLen`'s free `wk` convention). -/
def rwHeight : {Γ : List NNFForm} → RWProof Γ → Nat
  | _, .ax1 _ _ _ => 1
  | _, .ax2Subst _ _ _ _ _ _ => 1
  | _, .ia _ _ _ => 1
  | _, .ca _ _ _ _ _ _ => 1
  | _, .reflex _ _ => 1
  | _, .addzero _ _ => 1
  | _, .addsucc _ _ _ => 1
  | _, .mulzero _ _ => 1
  | _, .mulsucc _ _ _ => 1
  | _, .succinj _ _ _ => 1
  | _, .succnonzero _ _ => 1
  | _, .or0 _ _ _ p => rwHeight p + 1
  | _, .or1 _ _ _ p => rwHeight p + 1
  | _, .and _ _ _ p1 p2 => max (rwHeight p1) (rwHeight p2) + 1
  | _, .allNum _ _ _ _ _ _ _ p => rwHeight p + 1
  | _, .allSet _ _ _ _ _ _ _ p => rwHeight p + 1
  | _, .exNum _ _ _ _ _ p => rwHeight p + 1
  | _, .exSet _ _ _ _ _ p => rwHeight p + 1
  | _, .cut _ _ p1 p2 => max (rwHeight p1) (rwHeight p2) + 1
  | _, .wk _ p => rwHeight p
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p1 p2 =>
      max (rwHeight p1) (rwHeight p2) + 1

/-- Exact logical inference node count (collapsing free structural `wk` steps, matching `rwLen`). -/
def rwLogicalNodes : {Γ : List NNFForm} → RWProof Γ → Nat
  | _, .ax1 _ _ _ => 1
  | _, .ax2Subst _ _ _ _ _ _ => 1
  | _, .ia _ _ _ => 1
  | _, .ca _ _ _ _ _ _ => 1
  | _, .reflex _ _ => 1
  | _, .addzero _ _ => 1
  | _, .addsucc _ _ _ => 1
  | _, .mulzero _ _ => 1
  | _, .mulsucc _ _ _ => 1
  | _, .succinj _ _ _ => 1
  | _, .succnonzero _ _ => 1
  | _, .or0 _ _ _ p => 1 + rwLogicalNodes p
  | _, .or1 _ _ _ p => 1 + rwLogicalNodes p
  | _, .and _ _ _ p1 p2 => 1 + rwLogicalNodes p1 + rwLogicalNodes p2
  | _, .allNum _ _ _ _ _ _ _ p => 1 + rwLogicalNodes p
  | _, .allSet _ _ _ _ _ _ _ p => 1 + rwLogicalNodes p
  | _, .exNum _ _ _ _ _ p => 1 + rwLogicalNodes p
  | _, .exSet _ _ _ _ _ p => 1 + rwLogicalNodes p
  | _, .cut _ _ p1 p2 => 1 + rwLogicalNodes p1 + rwLogicalNodes p2
  | _, .wk _ p => rwLogicalNodes p
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p1 p2 =>
      1 + rwLogicalNodes p1 + rwLogicalNodes p2

/-- Exact count of structural weakening (`wk`) steps in an `RWProof`. -/
def rwWkCount : {Γ : List NNFForm} → RWProof Γ → Nat
  | _, .ax1 _ _ _ => 0
  | _, .ax2Subst _ _ _ _ _ _ => 0
  | _, .ia _ _ _ => 0
  | _, .ca _ _ _ _ _ _ => 0
  | _, .reflex _ _ => 0
  | _, .addzero _ _ => 0
  | _, .addsucc _ _ _ => 0
  | _, .mulzero _ _ => 0
  | _, .mulsucc _ _ _ => 0
  | _, .succinj _ _ _ => 0
  | _, .succnonzero _ _ => 0
  | _, .or0 _ _ _ p => rwWkCount p
  | _, .or1 _ _ _ p => rwWkCount p
  | _, .and _ _ _ p1 p2 => rwWkCount p1 + rwWkCount p2
  | _, .allNum _ _ _ _ _ _ _ p => rwWkCount p
  | _, .allSet _ _ _ _ _ _ _ p => rwWkCount p
  | _, .exNum _ _ _ _ _ p => rwWkCount p
  | _, .exSet _ _ _ _ _ p => rwWkCount p
  | _, .cut _ _ p1 p2 => rwWkCount p1 + rwWkCount p2
  | _, .wk _ p => 1 + rwWkCount p
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p1 p2 =>
      rwWkCount p1 + rwWkCount p2

/-- Cut-free predicate on `RWProof`: `rwCutRank p = 0`. -/
def rwIsCutFree {Γ : List NNFForm} (p : RWProof Γ) : Prop :=
  rwCutRank p = 0

/-- Exact cut-rank composition law under `cut`. -/
theorem rwCutRank_cut (side : List NNFForm) (f : NNFForm)
    (d1 : RWProof (f :: side)) (d2 : RWProof (dualNNF f :: side)) :
    rwCutRank (.cut side f d1 d2) =
      max (nnfComplexity f + 1) (max (rwCutRank d1) (rwCutRank d2)) := rfl

/-- Exact derivation height composition law under `cut`. -/
theorem rwHeight_cut (side : List NNFForm) (f : NNFForm)
    (d1 : RWProof (f :: side)) (d2 : RWProof (dualNNF f :: side)) :
    rwHeight (.cut side f d1 d2) = max (rwHeight d1) (rwHeight d2) + 1 := rfl

theorem rwCutRank_wk {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ) (p : RWProof Γ) :
    rwCutRank (.wk hsub p) = rwCutRank p := rfl

theorem rwHeight_wk {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ) (p : RWProof Γ) :
    rwHeight (.wk hsub p) = rwHeight p := rfl

theorem rwCutRank_and (side : List NNFForm) (a b : NNFForm)
    (d1 : RWProof (a :: side)) (d2 : RWProof (b :: side)) :
    rwCutRank (.and side a b d1 d2) = max (rwCutRank d1) (rwCutRank d2) := rfl

theorem rwHeight_and (side : List NNFForm) (a b : NNFForm)
    (d1 : RWProof (a :: side)) (d2 : RWProof (b :: side)) :
    rwHeight (.and side a b d1 d2) = max (rwHeight d1) (rwHeight d2) + 1 := rfl

/-- Exact cut-free equivalence: `rwCutRank p = 0 ↔ rwCutCount p = 0`. -/
theorem rwCutRank_eq_zero_iff_rwCutCount_eq_zero {Γ : List NNFForm} (p : RWProof Γ) :
    rwCutRank p = 0 ↔ rwCutCount p = 0 := by
  induction p with
  | ax1 _ _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | ax2Subst _ _ _ _ _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | ia _ _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | ca _ _ _ _ _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | reflex _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | addzero _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | addsucc _ _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | mulzero _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | mulsucc _ _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succinj _ _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succnonzero _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | or0 _ _ _ _ ih => exact ih
  | or1 _ _ _ _ ih => exact ih
  | and _ _ _ _ _ ih1 ih2 =>
      simp only [rwCutRank, rwCutCount]
      constructor
      · intro h
        have h1 : rwCutCount _ = 0 := ih1.mp (by omega)
        have h2 : rwCutCount _ = 0 := ih2.mp (by omega)
        omega
      · intro h
        have h1 : rwCutRank _ = 0 := ih1.mpr (by omega)
        have h2 : rwCutRank _ = 0 := ih2.mpr (by omega)
        omega
  | allNum _ _ _ _ _ _ _ _ ih => exact ih
  | allSet _ _ _ _ _ _ _ _ ih => exact ih
  | exNum _ _ _ _ _ _ ih => exact ih
  | exSet _ _ _ _ _ _ ih => exact ih
  | cut _ f _ _ _ _ =>
      simp only [rwCutRank, rwCutCount]
      constructor
      · intro h; omega
      · intro h; omega
  | wk _ _ ih => exact ih
  | bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      simp only [rwCutRank, rwCutCount]
      constructor
      · intro h
        have h1 : rwCutCount _ = 0 := ih1.mp (by omega)
        have h2 : rwCutCount _ = 0 := ih2.mp (by omega)
        omega
      · intro h
        have h1 : rwCutRank _ = 0 := ih1.mpr (by omega)
        have h2 : rwCutRank _ = 0 := ih2.mpr (by omega)
        omega

/-- Equivalent phrasing: `rwIsCutFree p ↔ rwCutCount p = 0`. -/
theorem rwIsCutFree_iff_rwCutCount_eq_zero {Γ : List NNFForm} (p : RWProof Γ) :
    rwIsCutFree p ↔ rwCutCount p = 0 :=
  rwCutRank_eq_zero_iff_rwCutCount_eq_zero p

/-- Exact partition of `rwNodes`: `rwNodes p = rwLogicalNodes p + rwWkCount p`. -/
theorem rwNodes_eq_logicalNodes_add_wkCount {Γ : List NNFForm} (p : RWProof Γ) :
    rwNodes p = rwLogicalNodes p + rwWkCount p := by
  induction p with
  | ax1 _ _ _ => rfl
  | ax2Subst _ _ _ _ _ _ => rfl
  | ia _ _ _ => rfl
  | ca _ _ _ _ _ _ => rfl
  | reflex _ _ => rfl
  | addzero _ _ => rfl
  | addsucc _ _ _ => rfl
  | mulzero _ _ => rfl
  | mulsucc _ _ _ => rfl
  | succinj _ _ _ => rfl
  | succnonzero _ _ => rfl
  | or0 _ _ _ _ ih => simp only [rwNodes, rwLogicalNodes, rwWkCount]; omega
  | or1 _ _ _ _ ih => simp only [rwNodes, rwLogicalNodes, rwWkCount]; omega
  | and _ _ _ _ _ ih1 ih2 => simp only [rwNodes, rwLogicalNodes, rwWkCount]; omega
  | allNum _ _ _ _ _ _ _ _ ih => simp only [rwNodes, rwLogicalNodes, rwWkCount]; omega
  | allSet _ _ _ _ _ _ _ _ ih => simp only [rwNodes, rwLogicalNodes, rwWkCount]; omega
  | exNum _ _ _ _ _ _ ih => simp only [rwNodes, rwLogicalNodes, rwWkCount]; omega
  | exSet _ _ _ _ _ _ ih => simp only [rwNodes, rwLogicalNodes, rwWkCount]; omega
  | cut _ _ _ _ ih1 ih2 => simp only [rwNodes, rwLogicalNodes, rwWkCount]; omega
  | wk _ _ ih => simp only [rwNodes, rwLogicalNodes, rwWkCount]; omega
  | bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      simp only [rwNodes, rwLogicalNodes, rwWkCount]; omega

/-- Derivation height is bounded by logical inference count: `rwHeight p ≤ rwLogicalNodes p`. -/
theorem rwHeight_le_rwLogicalNodes {Γ : List NNFForm} (p : RWProof Γ) :
    rwHeight p ≤ rwLogicalNodes p := by
  induction p with
  | ax1 _ _ _ => exact Nat.le_refl 1
  | ax2Subst _ _ _ _ _ _ => exact Nat.le_refl 1
  | ia _ _ _ => exact Nat.le_refl 1
  | ca _ _ _ _ _ _ => exact Nat.le_refl 1
  | reflex _ _ => exact Nat.le_refl 1
  | addzero _ _ => exact Nat.le_refl 1
  | addsucc _ _ _ => exact Nat.le_refl 1
  | mulzero _ _ => exact Nat.le_refl 1
  | mulsucc _ _ _ => exact Nat.le_refl 1
  | succinj _ _ _ => exact Nat.le_refl 1
  | succnonzero _ _ => exact Nat.le_refl 1
  | or0 _ _ _ _ ih => simp only [rwHeight, rwLogicalNodes]; omega
  | or1 _ _ _ _ ih => simp only [rwHeight, rwLogicalNodes]; omega
  | and _ _ _ _ _ ih1 ih2 => simp only [rwHeight, rwLogicalNodes]; omega
  | allNum _ _ _ _ _ _ _ _ ih => simp only [rwHeight, rwLogicalNodes]; omega
  | allSet _ _ _ _ _ _ _ _ ih => simp only [rwHeight, rwLogicalNodes]; omega
  | exNum _ _ _ _ _ _ ih => simp only [rwHeight, rwLogicalNodes]; omega
  | exSet _ _ _ _ _ _ ih => simp only [rwHeight, rwLogicalNodes]; omega
  | cut _ _ _ _ ih1 ih2 => simp only [rwHeight, rwLogicalNodes]; omega
  | wk _ _ ih => exact ih
  | bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      simp only [rwHeight, rwLogicalNodes]; omega

/-- Derivation height is bounded by total proof-tree node count: `rwHeight p ≤ rwNodes p`. -/
theorem rwHeight_le_rwNodes {Γ : List NNFForm} (p : RWProof Γ) :
    rwHeight p ≤ rwNodes p := by
  have h1 := rwHeight_le_rwLogicalNodes p
  have h2 := rwNodes_eq_logicalNodes_add_wkCount p
  omega

/-- Logical inference node count is bounded by exact serialized ASCII length:
    `rwLogicalNodes p ≤ rwLen p`. -/
theorem rwLogicalNodes_le_rwLen {Γ : List NNFForm} (p : RWProof Γ) :
    rwLogicalNodes p ≤ rwLen p := by
  induction p with
  | ax1 _ _ _ => simp only [rwLogicalNodes, rwLen]; omega
  | ax2Subst _ _ _ _ _ _ => simp only [rwLogicalNodes, rwLen]; omega
  | ia _ _ _ => simp only [rwLogicalNodes, rwLen]; omega
  | ca _ _ _ _ _ _ => simp only [rwLogicalNodes, rwLen]; omega
  | reflex _ _ => simp only [rwLogicalNodes, rwLen]; omega
  | addzero _ _ => simp only [rwLogicalNodes, rwLen]; omega
  | addsucc _ _ _ => simp only [rwLogicalNodes, rwLen]; omega
  | mulzero _ _ => simp only [rwLogicalNodes, rwLen]; omega
  | mulsucc _ _ _ => simp only [rwLogicalNodes, rwLen]; omega
  | succinj _ _ _ => simp only [rwLogicalNodes, rwLen]; omega
  | succnonzero _ _ => simp only [rwLogicalNodes, rwLen]; omega
  | or0 _ _ _ _ ih => simp only [rwLogicalNodes, rwLen]; omega
  | or1 _ _ _ _ ih => simp only [rwLogicalNodes, rwLen]; omega
  | and _ _ _ _ _ ih1 ih2 => simp only [rwLogicalNodes, rwLen]; omega
  | allNum _ _ _ _ _ _ _ _ ih => simp only [rwLogicalNodes, rwLen]; omega
  | allSet _ _ _ _ _ _ _ _ ih => simp only [rwLogicalNodes, rwLen]; omega
  | exNum _ _ _ _ _ _ ih => simp only [rwLogicalNodes, rwLen]; omega
  | exSet _ _ _ _ _ _ ih => simp only [rwLogicalNodes, rwLen]; omega
  | cut _ _ _ _ ih1 ih2 => simp only [rwLogicalNodes, rwLen]; omega
  | wk _ _ ih => simp only [rwLogicalNodes, rwLen]; exact ih
  | bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      simp only [rwLogicalNodes, rwLen]; omega

/-- Unconditional height-length chain: `rwHeight p ≤ rwLogicalNodes p ∧ rwLogicalNodes p ≤ rwLen p`. -/
theorem rwHeight_le_rwLen {Γ : List NNFForm} (p : RWProof Γ) :
    rwHeight p ≤ rwLen p :=
  Nat.le_trans (rwHeight_le_rwLogicalNodes p) (rwLogicalNodes_le_rwLen p)

/-- For any `wk`-free proof (`rwWkCount p = 0`), the full chain
    `rwHeight p ≤ rwNodes p ∧ rwNodes p ≤ rwLen p` holds directly. -/
theorem rwHeight_le_rwNodes_le_rwLen_of_wkFree {Γ : List NNFForm} (p : RWProof Γ)
    (hwk : rwWkCount p = 0) :
    rwHeight p ≤ rwNodes p ∧ rwNodes p ≤ rwLen p := by
  have heq : rwNodes p = rwLogicalNodes p := by
    have h := rwNodes_eq_logicalNodes_add_wkCount p
    omega
  rw [heq]
  exact ⟨rwHeight_le_rwLogicalNodes p, rwLogicalNodes_le_rwLen p⟩

/-- Helper: `groupWidth [w] = 2 + w`. -/
private theorem groupWidth_singleton (w : Nat) : groupWidth [w] = 2 + w := by
  simp [groupWidth]

/-- Exact cut-rank dominance by serialized proof length: `rwCutRank p ≤ rwLen p`. -/
theorem rwCutRank_le_rwLen {Γ : List NNFForm} (p : RWProof Γ) :
    rwCutRank p ≤ rwLen p := by
  induction p with
  | ax1 _ _ _ => exact Nat.zero_le _
  | ax2Subst _ _ _ _ _ _ => exact Nat.zero_le _
  | ia _ _ _ => exact Nat.zero_le _
  | ca _ _ _ _ _ _ => exact Nat.zero_le _
  | reflex _ _ => exact Nat.zero_le _
  | addzero _ _ => exact Nat.zero_le _
  | addsucc _ _ _ => exact Nat.zero_le _
  | mulzero _ _ => exact Nat.zero_le _
  | mulsucc _ _ _ => exact Nat.zero_le _
  | succinj _ _ _ => exact Nat.zero_le _
  | succnonzero _ _ => exact Nat.zero_le _
  | or0 _ _ _ _ ih => simp only [rwCutRank, rwLen]; omega
  | or1 _ _ _ _ ih => simp only [rwCutRank, rwLen]; omega
  | and _ _ _ _ _ ih1 ih2 => simp only [rwCutRank, rwLen]; omega
  | allNum _ _ _ _ _ _ _ _ ih => simp only [rwCutRank, rwLen]; omega
  | allSet _ _ _ _ _ _ _ _ ih => simp only [rwCutRank, rwLen]; omega
  | exNum _ _ _ _ _ _ ih => simp only [rwCutRank, rwLen]; omega
  | exSet _ _ _ _ _ _ ih => simp only [rwCutRank, rwLen]; omega
  | cut side f p1 p2 ih1 ih2 =>
      have hcf : nnfComplexity f + 1 ≤ nnfLen f := nnfComplexity_succ_le_nnfLen f
      simp only [rwCutRank, rwLen, groupWidth_singleton]
      omega
  | wk _ _ ih => simp only [rwCutRank, rwLen]; exact ih
  | bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      simp only [rwCutRank, rwLen]; omega

/-! ### 2B. Exact Cut-Free Subformula Property (No Hidden Second-Order Detours!) -/

/-- Recursive structural predicate asserting that EVERY formula in EVERY sequent
    throughout the entire derivation tree `p` is purely first-order (`isFirstOrderNNF = true`). -/
def rwAllFormulasFirstOrder : {Γ : List NNFForm} → RWProof Γ → Prop
  | _, .ax1 side atom _ => ∀ g ∈ atom :: dualNNF atom :: side, isFirstOrderNNF g = true
  | _, .ax2Subst side x lit s t _ =>
      ∀ g ∈ .neq s t :: dualNNF (substNNF x s lit) :: substNNF x t lit :: side, isFirstOrderNNF g = true
  | _, .ia side x U => ∀ g ∈ inductionForm x U :: side, isFirstOrderNNF g = true
  | _, .ca side x m U _ _ => ∀ g ∈ nnf (compForm x m U) .pos :: side, isFirstOrderNNF g = true
  | _, .reflex side t => ∀ g ∈ .eq t t :: side, isFirstOrderNNF g = true
  | _, .addzero side x => ∀ g ∈ .eq (.add (.var x) .zero) (.var x) :: side, isFirstOrderNNF g = true
  | _, .addsucc side x y =>
      ∀ g ∈ .eq (.add (.var x) (.succ (.var y))) (.succ (.add (.var x) (.var y))) :: side,
        isFirstOrderNNF g = true
  | _, .mulzero side x => ∀ g ∈ .eq (.mul (.var x) .zero) .zero :: side, isFirstOrderNNF g = true
  | _, .mulsucc side x y =>
      ∀ g ∈ .eq (.mul (.var x) (.succ (.var y))) (.add (.mul (.var x) (.var y)) (.var x)) :: side,
        isFirstOrderNNF g = true
  | _, .succinj side x y =>
      ∀ g ∈ .neq (.succ (.var x)) (.succ (.var y)) :: .eq (.var x) (.var y) :: side,
        isFirstOrderNNF g = true
  | _, .succnonzero side x => ∀ g ∈ .neq (.succ (.var x)) .zero :: side, isFirstOrderNNF g = true
  | _, .or0 side a b p => (∀ g ∈ .or a b :: side, isFirstOrderNNF g = true) ∧ rwAllFormulasFirstOrder p
  | _, .or1 side a b p => (∀ g ∈ .or a b :: side, isFirstOrderNNF g = true) ∧ rwAllFormulasFirstOrder p
  | _, .and side a b p1 p2 =>
      (∀ g ∈ .and a b :: side, isFirstOrderNNF g = true) ∧
      rwAllFormulasFirstOrder p1 ∧ rwAllFormulasFirstOrder p2
  | _, .allNum side x body _ _ _ _ p =>
      (∀ g ∈ .all x body :: side, isFirstOrderNNF g = true) ∧ rwAllFormulasFirstOrder p
  | _, .allSet side X body _ _ _ _ p =>
      (∀ g ∈ .allSet X body :: side, isFirstOrderNNF g = true) ∧ rwAllFormulasFirstOrder p
  | _, .exNum side x body _ _ p =>
      (∀ g ∈ .ex x body :: side, isFirstOrderNNF g = true) ∧ rwAllFormulasFirstOrder p
  | _, .exSet side X body _ _ p =>
      (∀ g ∈ .exSet X body :: side, isFirstOrderNNF g = true) ∧ rwAllFormulasFirstOrder p
  | _, .cut side _ p1 p2 =>
      (∀ g ∈ side, isFirstOrderNNF g = true) ∧
      rwAllFormulasFirstOrder p1 ∧ rwAllFormulasFirstOrder p2
  | _, .wk (Δ := Δ) _ p => (∀ g ∈ Δ, isFirstOrderNNF g = true) ∧ rwAllFormulasFirstOrder p
  | _, .bi side x Y Z _ _ B _ _ b V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p1 p2 =>
      (∀ g ∈ biValue x Y Z b V B :: side, isFirstOrderNNF g = true) ∧
      rwAllFormulasFirstOrder p1 ∧ rwAllFormulasFirstOrder p2

/-- Second-order induction axiom `inductionForm x U` is NOT first-order (`allSet` at root). -/
private theorem inductionForm_not_firstOrder (x U : Nat) :
    isFirstOrderNNF (inductionForm x U) = false := rfl

/-- Comprehension axiom `nnf (compForm x m U) .pos` is NOT first-order (`exSet` at root). -/
private theorem compForm_nnf_not_firstOrder (x : Nat) (m : Form) (U : Nat) :
    isFirstOrderNNF (nnf (compForm x m U) .pos) = false := rfl

/-- Bar-induction conclusion `biValue x Y Z b V B` is NOT first-order (`exSet` at root). -/
private theorem biValue_not_firstOrder (x Y Z b V : Nat) (B : NNFForm) :
    isFirstOrderNNF (biValue x Y Z b V B) = false := rfl

/-- **Exact Cut-Free Subformula Property for First-Order Sequents**:
    ANY cut-free `RWProof` (`rwCutRank p = 0`) of a purely first-order sequent
    contains ONLY first-order formulas throughout its entire proof tree
    (`rwAllFormulasFirstOrder p`), uses ZERO second-order rules (`rwSecondOrderCount p = 0`),
    and automatically uses ZERO bar-induction inferences (`rwBICount p = 0`)! -/
theorem cutFree_firstOrder_all_firstOrder {Γ : List NNFForm} (p : RWProof Γ)
    (hcf : rwCutRank p = 0)
    (hfo : ∀ g ∈ Γ, isFirstOrderNNF g = true) :
    rwAllFormulasFirstOrder p ∧ rwSecondOrderCount p = 0 ∧ rwBICount p = 0 := by
  induction p with
  | ax1 _ _ _ => exact ⟨hfo, rfl, rfl⟩
  | ax2Subst _ _ _ _ _ _ => exact ⟨hfo, rfl, rfl⟩
  | ia side x U =>
      have h := hfo (inductionForm x U) (by simp)
      rw [inductionForm_not_firstOrder] at h
      cases h
  | ca side x m U _ _ =>
      have h := hfo (nnf (compForm x m U) .pos) (by simp)
      rw [compForm_nnf_not_firstOrder] at h
      cases h
  | reflex _ _ => exact ⟨hfo, rfl, rfl⟩
  | addzero _ _ => exact ⟨hfo, rfl, rfl⟩
  | addsucc _ _ _ => exact ⟨hfo, rfl, rfl⟩
  | mulzero _ _ => exact ⟨hfo, rfl, rfl⟩
  | mulsucc _ _ _ => exact ⟨hfo, rfl, rfl⟩
  | succinj _ _ _ => exact ⟨hfo, rfl, rfl⟩
  | succnonzero _ _ => exact ⟨hfo, rfl, rfl⟩
  | or0 side a b p ih =>
      have hor := hfo (.or a b) (by simp)
      simp only [isFirstOrderNNF, Bool.and_eq_true] at hor
      have hprem : ∀ g ∈ a :: side, isFirstOrderNNF g = true := by
        intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hs
        · exact hor.1
        · exact hfo g (List.mem_cons_of_mem _ hs)
      rcases ih hcf hprem with ⟨h1, h2, h3⟩
      exact ⟨⟨hfo, h1⟩, h2, h3⟩
  | or1 side a b p ih =>
      have hor := hfo (.or a b) (by simp)
      simp only [isFirstOrderNNF, Bool.and_eq_true] at hor
      have hprem : ∀ g ∈ b :: side, isFirstOrderNNF g = true := by
        intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hs
        · exact hor.2
        · exact hfo g (List.mem_cons_of_mem _ hs)
      rcases ih hcf hprem with ⟨h1, h2, h3⟩
      exact ⟨⟨hfo, h1⟩, h2, h3⟩
  | and side a b p1 p2 ih1 ih2 =>
      have hand := hfo (.and a b) (by simp)
      simp only [isFirstOrderNNF, Bool.and_eq_true] at hand
      simp only [rwCutRank] at hcf
      have hcf1 : rwCutRank p1 = 0 := by omega
      have hcf2 : rwCutRank p2 = 0 := by omega
      have hp1 : ∀ g ∈ a :: side, isFirstOrderNNF g = true := by
        intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hs
        · exact hand.1
        · exact hfo g (List.mem_cons_of_mem _ hs)
      have hp2 : ∀ g ∈ b :: side, isFirstOrderNNF g = true := by
        intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hs
        · exact hand.2
        · exact hfo g (List.mem_cons_of_mem _ hs)
      rcases ih1 hcf1 hp1 with ⟨ha1, hb1, hc1⟩
      rcases ih2 hcf2 hp2 with ⟨ha2, hb2, hc2⟩
      refine ⟨⟨hfo, ha1, ha2⟩, ?_, ?_⟩
      · simp only [rwSecondOrderCount, hb1, hb2]
      · simp only [rwBICount, hc1, hc2]
  | allNum side x body e _ _ _ p ih =>
      have hall := hfo (.all x body) (by simp)
      simp only [isFirstOrderNNF] at hall
      have hprem : ∀ g ∈ substNNF x (.var e) body :: side, isFirstOrderNNF g = true := by
        intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hs
        · rw [isFirstOrderNNF_substNNF]; exact hall
        · exact hfo g (List.mem_cons_of_mem _ hs)
      rcases ih hcf hprem with ⟨h1, h2, h3⟩
      exact ⟨⟨hfo, h1⟩, h2, h3⟩
  | allSet side X body _ _ _ _ _ _ =>
      have h := hfo (.allSet X body) (by simp)
      cases h
  | exNum side x body t _ p ih =>
      have hex := hfo (.ex x body) (by simp)
      simp only [isFirstOrderNNF] at hex
      have hprem : ∀ g ∈ substNNF x t body :: side, isFirstOrderNNF g = true := by
        intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hs
        · rw [isFirstOrderNNF_substNNF]; exact hex
        · exact hfo g (List.mem_cons_of_mem _ hs)
      rcases ih hcf hprem with ⟨h1, h2, h3⟩
      exact ⟨⟨hfo, h1⟩, h2, h3⟩
  | exSet side X body _ _ _ _ =>
      have h := hfo (.exSet X body) (by simp)
      cases h
  | cut _ f _ _ _ _ =>
      simp only [rwCutRank] at hcf
      omega
  | wk hsub p ih =>
      have hprem : ∀ g ∈ _, isFirstOrderNNF g = true :=
        fun g hg => hfo g (hsub g hg)
      rcases ih hcf hprem with ⟨h1, h2, h3⟩
      exact ⟨⟨hfo, h1⟩, h2, h3⟩
  | bi side x Y Z _ _ B _ _ b V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have h := hfo (biValue x Y Z b V B) (by simp)
      rw [biValue_not_firstOrder] at h
      cases h

/-- Corollary: any cut-free `checkDomain`-valid proof of a first-order sequent
    automatically collapses all the way down to `rwIsPurePA`! -/
theorem cutFree_firstOrder_collapses_to_purePA {Γ : List NNFForm} (p : RWProof Γ)
    (hcf : rwCutRank p = 0)
    (hd : checkDomain p)
    (hfo : ∀ g ∈ Γ, isFirstOrderNNF g = true) :
    rwIsPurePA p := by
  rcases cutFree_firstOrder_all_firstOrder p hcf hfo with ⟨_, hso, _⟩
  exact ⟨hso, hfo, hd⟩

/-- **Exact Cut-Free Witness Property for `Σ⁰₁` Proofs (`cutFree_sigma01_no_set_quantifiers`)**:
    A cut-free `ACA₀` (`rwCutRank p = 0 ∧ rwBICount p = 0`) proof of a `Σ⁰₁` formula `φ`
    contains ONLY first-order formulas throughout its entire derivation tree, has zero
    second-order rules (`rwSecondOrderCount p = 0`), and `nnfSetQuantCount φ = 0`! -/
theorem cutFree_sigma01_no_set_quantifiers {φ : NNFForm}
    (hSigma : isSigma01NNF φ = true)
    (p : RWProof [φ])
    (hcf : rwCutRank p = 0)
    (_hbi : rwBICount p = 0) :
    rwAllFormulasFirstOrder p ∧
    rwSecondOrderCount p = 0 ∧
    nnfSetQuantCount φ = 0 := by
  have hfo_phi : isFirstOrderNNF φ = true := isSigma01NNF_implies_firstOrder φ hSigma
  have hfo_seq : ∀ g ∈ [φ], isFirstOrderNNF g = true := by
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact hfo_phi
  rcases cutFree_firstOrder_all_firstOrder p hcf hfo_seq with ⟨hall, hso, _⟩
  exact ⟨hall, hso, isFirstOrderNNF_implies_zero_setQuants φ hfo_phi⟩


/-! =========================================================================
    PART 3. QUANTITATIVE LINK TO `CutEliminationComplexity.elimAllCuts`,
            `tower 1000` & EXACT KERNEL CONSTANTS FOR `exists_u_I_form`
    ========================================================================= -/

/-- Monotonicity bridge from concrete `RWProof` metrics `(rwLen p, rwCutRank p)`
    to `CutEliminationComplexity.elimAllCuts`. -/
theorem rw_elimAllCuts_le_of_bounds {Γ : List NNFForm} (p : RWProof Γ)
    {N r : Nat} (hLen : rwLen p ≤ N) (hRank : rwCutRank p ≤ r) :
    elimAllCuts (rwLen p) (rwCutRank p) ≤ elimAllCuts N r :=
  elimAllCuts_mono hLen hRank

/-- Height-vs-length refinement: `elimAllCuts (rwHeight p) (rwCutRank p) ≤ elimAllCuts (rwLen p) (rwCutRank p)`. -/
theorem rw_elimAllCuts_height_le_len {Γ : List NNFForm} (p : RWProof Γ) :
    elimAllCuts (rwHeight p) (rwCutRank p) ≤ elimAllCuts (rwLen p) (rwCutRank p) :=
  elimAllCuts_mono (rwHeight_le_rwLen p) (Nat.le_refl _)

/-- Cut-free derivations incur zero `elimAllCuts` blowup. -/
theorem rw_elimAllCuts_cutFree {Γ : List NNFForm} (p : RWProof Γ) (hcf : rwIsCutFree p) :
    elimAllCuts (rwLen p) (rwCutRank p) = rwLen p ∧
    elimAllCuts (rwHeight p) (rwCutRank p) = rwHeight p := by
  rw [hcf]
  exact ⟨rfl, rfl⟩

/-- Tower absorption for concrete `RWProof`s:
    `rwLen p ≤ tower k → rwCutRank p ≤ r → elimAllCuts (rwLen p) (rwCutRank p) ≤ tower (k + r)`. -/
theorem rw_elimAllCuts_tower_bound {Γ : List NNFForm} (p : RWProof Γ)
    {k r : Nat} (hLen : rwLen p ≤ tower k) (hRank : rwCutRank p ≤ r) :
    elimAllCuts (rwLen p) (rwCutRank p) ≤ tower (k + r) :=
  Nat.le_trans (elimAllCuts_mono hLen hRank) (elimAllCuts_tower_bound r (Nat.le_refl _))

/-- Direct Hadwiger–Nelson `tower 1000` headroom bridge on concrete `RWProof`s. -/
theorem rw_hadwiger_tower1000_headroom {Γ : List NNFForm} (p : RWProof Γ)
    (hLen : rwLen p ≤ tower 5) (hRank : rwCutRank p ≤ 20) :
    elimAllCuts (rwLen p) (rwCutRank p) ≤ tower 25 ∧
    tower 25 < tower 1000 ∧
    1000 - 25 = 975 := by
  have h := hadwiger_cut_elim_headroom hLen hRank
  exact h

/-- General `tower 1000` headroom theorem for any concrete `RWProof` with `k + r < 1000`. -/
theorem rw_elimAllCuts_lt_tower1000 {Γ : List NNFForm} (p : RWProof Γ)
    {k r : Nat} (hLen : rwLen p ≤ tower k) (hRank : rwCutRank p ≤ r) (hkr : k + r < 1000) :
    elimAllCuts (rwLen p) (rwCutRank p) < tower 1000 :=
  Nat.lt_of_le_of_lt (rw_elimAllCuts_tower_bound p hLen hRank) (tower_strictMono hkr)

/-! ### 3B. Exact Kernel Constants for Target Formula `exists_u_I_form` (`nnfLen = 22991`) -/

/-- Exact canonical positive NNF of `exists_u_I_form`. -/
abbrev exists_u_I_nnf : NNFForm := nnf exists_u_I_form .pos

private theorem nnfComplexity_iInitialize :
    nnfComplexity (nnf (lowerLt 41 iInitialize) .pos) = 17 := rfl

private theorem nnfComplexity_iSign :
    nnfComplexity (nnf (lowerLt 41 iSign) .pos) = 23 := rfl

private theorem nnfComplexity_iRecurrence :
    nnfComplexity (nnf (lowerLt 41 iRecurrence) .pos) = 80 := rfl

private theorem nnfComplexity_iCoordinates :
    nnfComplexity (nnf (lowerLt 41 iCoordinates) .pos) = 137 := by
  unfold iCoordinates forallBelow existsBelow
  simp only [List.zip, List.zipWith, List.foldr, joinAnd, lowerLt, nnf, nnfComplexity,
    nnfComplexity_iInitialize, nnfComplexity_iRecurrence, nnfComplexity_iSign]
  rfl

private theorem nnfComplexity_iMono :
    nnfComplexity (nnf (lowerLt 41 iMono) .pos) = 86 := rfl

/-- Exact kernel-verified logical complexity of `nnf exists_u_I_form .pos`: `332`. -/
theorem exists_u_I_nnf_complexity :
    nnfComplexity exists_u_I_nnf = 332 := by
  unfold exists_u_I_nnf exists_u_I_form exists_u_I_lt iBody
  simp only [existsBelow, forallBelow, iPower, iBeta, iExp, List.zip, List.zipWith, List.foldr,
    joinAnd, lowerLt, nnf, Polarity.flip, nnfComplexity,
    nnfComplexity_iCoordinates, nnfComplexity_iMono]

private theorem nnfQuantRank_iInitialize :
    nnfQuantRank (nnf (lowerLt 41 iInitialize) .pos) = 2 := rfl

private theorem nnfQuantRank_iSign :
    nnfQuantRank (nnf (lowerLt 41 iSign) .pos) = 4 := rfl

private theorem nnfQuantRank_iRecurrence :
    nnfQuantRank (nnf (lowerLt 41 iRecurrence) .pos) = 11 := rfl

private theorem nnfQuantRank_iCoordinates :
    nnfQuantRank (nnf (lowerLt 41 iCoordinates) .pos) = 14 := by
  unfold iCoordinates forallBelow existsBelow
  simp only [List.zip, List.zipWith, List.foldr, joinAnd, lowerLt, nnf, nnfQuantRank,
    nnfQuantRank_iInitialize, nnfQuantRank_iRecurrence, nnfQuantRank_iSign]
  rfl

private theorem nnfQuantRank_iMono :
    nnfQuantRank (nnf (lowerLt 41 iMono) .pos) = 9 := rfl

/-- Exact kernel-verified quantifier nesting depth of `nnf exists_u_I_form .pos`: `25`. -/
theorem exists_u_I_nnf_quantRank :
    nnfQuantRank exists_u_I_nnf = 25 := by
  unfold exists_u_I_nnf exists_u_I_form exists_u_I_lt iBody
  simp only [existsBelow, forallBelow, iPower, iBeta, iExp, List.zip, List.zipWith, List.foldr,
    joinAnd, lowerLt, nnf, Polarity.flip, nnfQuantRank,
    nnfQuantRank_iCoordinates, nnfQuantRank_iMono]
  rfl

private theorem isFirstOrderNNF_iInitialize :
    isFirstOrderNNF (nnf (lowerLt 41 iInitialize) .pos) = true := rfl

private theorem isFirstOrderNNF_iSign :
    isFirstOrderNNF (nnf (lowerLt 41 iSign) .pos) = true := rfl

private theorem isFirstOrderNNF_iRecurrence :
    isFirstOrderNNF (nnf (lowerLt 41 iRecurrence) .pos) = true := rfl

private theorem isFirstOrderNNF_iCoordinates :
    isFirstOrderNNF (nnf (lowerLt 41 iCoordinates) .pos) = true := by
  unfold iCoordinates forallBelow existsBelow
  simp only [List.zip, List.zipWith, List.foldr, joinAnd, lowerLt, nnf, isFirstOrderNNF,
    isFirstOrderNNF_iInitialize, isFirstOrderNNF_iRecurrence, isFirstOrderNNF_iSign]
  rfl

private theorem isFirstOrderNNF_iMono :
    isFirstOrderNNF (nnf (lowerLt 41 iMono) .pos) = true := rfl

/-- Exact kernel-verified first-order status of `nnf exists_u_I_form .pos`. -/
theorem exists_u_I_nnf_firstOrder :
    isFirstOrderNNF exists_u_I_nnf = true := by
  unfold exists_u_I_nnf exists_u_I_form exists_u_I_lt iBody
  simp only [existsBelow, forallBelow, iPower, iBeta, iExp, List.zip, List.zipWith, List.foldr,
    joinAnd, lowerLt, nnf, Polarity.flip, isFirstOrderNNF,
    isFirstOrderNNF_iCoordinates, isFirstOrderNNF_iMono]
  rfl

/-- Exact kernel-verified triple summary for `exists_u_I_form`:
    `nnfLen = 22991`, `nnfComplexity = 332`, `nnfQuantRank = 25`, `nnfSetQuantCount = 0`. -/
theorem exists_u_I_nnf_exact_metrics :
    nnfLen exists_u_I_nnf = 22991 ∧
    nnfComplexity exists_u_I_nnf = 332 ∧
    nnfQuantRank exists_u_I_nnf = 25 ∧
    nnfSetQuantCount exists_u_I_nnf = 0 :=
  ⟨exists_u_I_nnf_len,
   exists_u_I_nnf_complexity,
   exists_u_I_nnf_quantRank,
   isFirstOrderNNF_implies_zero_setQuants exists_u_I_nnf exists_u_I_nnf_firstOrder⟩

/-- Exact cut-elimination headroom for the `exists_u_I_form` parameters:
    `nnfLen = 22991 ≤ tower 4` (`65536`), so even eliminating full `nnfComplexity + 1 = 333`
    cut layers from initial size `22991` stays strictly below `tower 337 < tower 1000`
    (`663` tower levels of headroom), and eliminating `nnfQuantRank = 25` layers stays
    strictly below `tower 29 < tower 1000` (`971` tower levels of headroom). -/
theorem exists_u_I_cut_elim_headroom :
    nnfLen exists_u_I_nnf ≤ tower 4 ∧
    elimAllCuts (nnfLen exists_u_I_nnf) (nnfComplexity exists_u_I_nnf + 1) ≤ tower 337 ∧
    tower 337 < tower 1000 ∧
    elimAllCuts (nnfLen exists_u_I_nnf) (nnfQuantRank exists_u_I_nnf) ≤ tower 29 ∧
    tower 29 < tower 1000 := by
  have hlen : nnfLen exists_u_I_nnf = 22991 := exists_u_I_nnf_len
  have hcomp : nnfComplexity exists_u_I_nnf = 332 := exists_u_I_nnf_complexity
  have hqr : nnfQuantRank exists_u_I_nnf = 25 := exists_u_I_nnf_quantRank
  have hle4 : 22991 ≤ tower 4 := by decide
  have h1 : nnfLen exists_u_I_nnf ≤ tower 4 := hlen ▸ hle4
  have h2 : elimAllCuts (nnfLen exists_u_I_nnf) (nnfComplexity exists_u_I_nnf + 1) ≤ tower 337 := by
    rw [hlen, hcomp]
    exact elimAllCuts_tower_bound 333 hle4
  have h3 : tower 337 < tower 1000 := tower_strictMono (by decide : 337 < 1000)
  have h4 : elimAllCuts (nnfLen exists_u_I_nnf) (nnfQuantRank exists_u_I_nnf) ≤ tower 29 := by
    rw [hlen, hqr]
    exact elimAllCuts_tower_bound 25 hle4
  have h5 : tower 29 < tower 1000 := tower_strictMono (by decide : 29 < 1000)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Cut-free collapse specialized to our exact target formula `exists_u_I_form`:
    any cut-free `RWProof` of `[exists_u_I_nnf]` contains ONLY first-order formulas
    throughout its entire derivation tree, with zero second-order rules and zero BI. -/
theorem exists_u_I_cutFree_pure_firstOrder (p : RWProof [exists_u_I_nnf])
    (hcf : rwCutRank p = 0) :
    rwAllFormulasFirstOrder p ∧ rwSecondOrderCount p = 0 ∧ rwBICount p = 0 := by
  refine cutFree_firstOrder_all_firstOrder p hcf ?_
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact exists_u_I_nnf_firstOrder

end ProtocolC.CutRankAndSubformulaComplexity
