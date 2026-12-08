/-
  Protocol C — Integration Bridge (`PC-INT`): Pure-`Init` Unification of `PC-2`..`PC-5`
  ======================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`,
  ZERO custom axioms beyond the two peer-reviewed published axioms in
  `ProtocolC.PublishedAssumptions`: `kruskal_tree_theorem_1960` and
  `friedman_2001_n4_lower_bound`).

  Connects all four pure-`Init` Protocol C modules into a single formally verified chain:
    - `PC-2` (`ProtocolC.TargetCalculus`, `ProtocolC.TargetIFormula`):
        Native `NatDed` & one-sided `RWProof`, exact pinned 12,934-char / 22,991-char
        sentence `exists_u_I_form`, and semantic equivalence `holds env exists_u_I_form ↔ ∃ u, I_sat_arith u`.
    - `PC-3` (`ProtocolC.CalculusConversion`, `ProtocolC.ReceiptComposition`):
        Lemma 1.4 / Theorem 1.5 / Lemma 8.2 / Theorem 8.3 bounds, exact `ProofReceipt` /
        `ValidReceiptDAG` transitive cut-join soundness, and `tower 1000` headroom theorems.
    - `PC-4` (`ProtocolC.VerifiedReplay`):
        Reflective O(log n) kernel checker `checkDed` & multi-cut DAG checker `checkCutDAG`,
        standard-model soundness, and `HasClosedBoundedRWProof`.
    - `PC-5` (`ProtocolC.Tree3Def`, `ProtocolC.PublishedAssumptions`, `ProtocolC.FriedmanBridge`):
        Exact `LTree`/`Embed`/`TREE3`, startup & padding arithmetic, and master bridge theorems
        `rw_proof_implies_valid_tree3_seq_witness` & `rw_proof_implies_witness_lt_TREE3`.

  Once `PC-1` (`ProtocolC.A1Decoder`) finishes its Mathlib build, `ProtocolC/SemanticGlue.lean`
  and `ProtocolC/MainTheorem.lean` snap `TargetCalculus.I_sat_arith u ↔ A1Decoder.I_sat u`
  directly onto the theorems exported here to reach `a1_decoder_sound` with zero residual glue.
-/

import ProtocolC.TargetCalculus
import ProtocolC.TargetIFormula
import ProtocolC.CalculusConversion
import ProtocolC.ReceiptComposition
import ProtocolC.VerifiedReplay
import ProtocolC.Tree3Def
import ProtocolC.PublishedAssumptions
import ProtocolC.FriedmanBridge

namespace ProtocolC.PureIntegration

/-! ## Section 1: Exact `tower` and `iterExp` Identities Across `PC-3`, `PC-4`, `PC-5` -/

/-- `PC-3` (`CalculusConversion.tower`) coincides with `PC-5` (`FriedmanBridge.tower`). -/
theorem ccTower_eq_fbTower : ∀ k : Nat,
    ProtocolC.CalculusConversion.tower k = ProtocolC.FriedmanBridge.tower k
  | 0 => rfl
  | k + 1 => by
      simp only [ProtocolC.CalculusConversion.tower, ProtocolC.FriedmanBridge.tower,
        ccTower_eq_fbTower k]

/-- `PC-3` (`ReceiptComposition.tower`) coincides with `PC-5` (`FriedmanBridge.tower`). -/
theorem rcTower_eq_fbTower : ∀ k : Nat,
    ProtocolC.ReceiptComposition.tower k = ProtocolC.FriedmanBridge.tower k
  | 0 => rfl
  | k + 1 => by
      simp only [ProtocolC.ReceiptComposition.tower, ProtocolC.FriedmanBridge.tower,
        rcTower_eq_fbTower k]

/-- `PC-4` (`VerifiedReplay.tower`) coincides with `PC-5` (`FriedmanBridge.tower`). -/
theorem vrTower_eq_fbTower : ∀ k : Nat,
    ProtocolC.VerifiedReplay.tower k = ProtocolC.FriedmanBridge.tower k
  | 0 => rfl
  | k + 1 => by
      simp only [ProtocolC.VerifiedReplay.tower, ProtocolC.FriedmanBridge.tower,
        vrTower_eq_fbTower k]

/-- `PC-3` `ReceiptComposition.iterExp` coincides with `CalculusConversion.iterExp`. -/
theorem rcIterExp_eq_ccIterExp : ∀ (r x : Nat),
    ProtocolC.ReceiptComposition.iterExp r x = ProtocolC.CalculusConversion.iterExp r x
  | 0, _ => rfl
  | r + 1, x => by
      simp only [ProtocolC.ReceiptComposition.iterExp, ProtocolC.CalculusConversion.iterExp,
        rcIterExp_eq_ccIterExp r x]

/-! ## Section 2: Exact Structural & Semantic Isomorphism Between `PC-2` and `PC-4` ASTs -/

/-- Translate a `PC-2` (`TargetCalculus.Term`) to a `PC-4` (`VerifiedReplay.Term`). -/
def tcTermToVR : ProtocolC.TargetCalculus.Term → ProtocolC.VerifiedReplay.Term
  | .zero     => .zero
  | .var k    => .var k
  | .succ t   => .succ (tcTermToVR t)
  | .add a b  => .add (tcTermToVR a) (tcTermToVR b)
  | .mul a b  => .mul (tcTermToVR a) (tcTermToVR b)

/-- Inverse translation from `PC-4` (`VerifiedReplay.Term`) to `PC-2` (`TargetCalculus.Term`). -/
def vrTermToTC : ProtocolC.VerifiedReplay.Term → ProtocolC.TargetCalculus.Term
  | .zero     => .zero
  | .var k    => .var k
  | .succ t   => .succ (vrTermToTC t)
  | .add a b  => .add (vrTermToTC a) (vrTermToTC b)
  | .mul a b  => .mul (vrTermToTC a) (vrTermToTC b)

theorem vrTermToTC_tcTermToVR (t : ProtocolC.TargetCalculus.Term) :
    vrTermToTC (tcTermToVR t) = t := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | succ _ ih => simp [tcTermToVR, vrTermToTC, ih]
  | add _ _ ih1 ih2 => simp [tcTermToVR, vrTermToTC, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [tcTermToVR, vrTermToTC, ih1, ih2]

theorem tcTermToVR_vrTermToTC (t : ProtocolC.VerifiedReplay.Term) :
    tcTermToVR (vrTermToTC t) = t := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | succ _ ih => simp [tcTermToVR, vrTermToTC, ih]
  | add _ _ ih1 ih2 => simp [tcTermToVR, vrTermToTC, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [tcTermToVR, vrTermToTC, ih1, ih2]

/-- Translate a `PC-2` (`TargetCalculus.Form`) to a `PC-4` (`VerifiedReplay.Formula`). -/
def tcFormToVR : ProtocolC.TargetCalculus.Form → ProtocolC.VerifiedReplay.Formula
  | .eq a b     => .eq (tcTermToVR a) (tcTermToVR b)
  | .mem t X    => .mem (tcTermToVR t) X
  | .neg f      => .not (tcFormToVR f)
  | .and a b    => .and (tcFormToVR a) (tcFormToVR b)
  | .or a b     => .or (tcFormToVR a) (tcFormToVR b)
  | .imp a b    => .imp (tcFormToVR a) (tcFormToVR b)
  | .all x f    => .allN x (tcFormToVR f)
  | .ex x f     => .exN x (tcFormToVR f)
  | .allSet X f => .allS X (tcFormToVR f)
  | .exSet X f  => .exS X (tcFormToVR f)

/-- Inverse translation from `PC-4` (`VerifiedReplay.Formula`) to `PC-2` (`TargetCalculus.Form`). -/
def vrFormToTC : ProtocolC.VerifiedReplay.Formula → ProtocolC.TargetCalculus.Form
  | .eq a b    => .eq (vrTermToTC a) (vrTermToTC b)
  | .mem t X   => .mem (vrTermToTC t) X
  | .not f     => .neg (vrFormToTC f)
  | .and a b   => .and (vrFormToTC a) (vrFormToTC b)
  | .or a b    => .or (vrFormToTC a) (vrFormToTC b)
  | .imp a b   => .imp (vrFormToTC a) (vrFormToTC b)
  | .allN x f  => .all x (vrFormToTC f)
  | .exN x f   => .ex x (vrFormToTC f)
  | .allS X f  => .allSet X (vrFormToTC f)
  | .exS X f   => .exSet X (vrFormToTC f)

theorem vrFormToTC_tcFormToVR (f : ProtocolC.TargetCalculus.Form) :
    vrFormToTC (tcFormToVR f) = f := by
  induction f with
  | eq a b => simp [tcFormToVR, vrFormToTC, vrTermToTC_tcTermToVR]
  | mem t X => simp [tcFormToVR, vrFormToTC, vrTermToTC_tcTermToVR]
  | neg _ ih => simp [tcFormToVR, vrFormToTC, ih]
  | and _ _ ih1 ih2 => simp [tcFormToVR, vrFormToTC, ih1, ih2]
  | or _ _ ih1 ih2 => simp [tcFormToVR, vrFormToTC, ih1, ih2]
  | imp _ _ ih1 ih2 => simp [tcFormToVR, vrFormToTC, ih1, ih2]
  | all _ _ ih => simp [tcFormToVR, vrFormToTC, ih]
  | ex _ _ ih => simp [tcFormToVR, vrFormToTC, ih]
  | allSet _ _ ih => simp [tcFormToVR, vrFormToTC, ih]
  | exSet _ _ ih => simp [tcFormToVR, vrFormToTC, ih]

theorem tcFormToVR_vrFormToTC (f : ProtocolC.VerifiedReplay.Formula) :
    tcFormToVR (vrFormToTC f) = f := by
  induction f with
  | eq a b => simp [tcFormToVR, vrFormToTC, tcTermToVR_vrTermToTC]
  | mem t X => simp [tcFormToVR, vrFormToTC, tcTermToVR_vrTermToTC]
  | not _ ih => simp [tcFormToVR, vrFormToTC, ih]
  | and _ _ ih1 ih2 => simp [tcFormToVR, vrFormToTC, ih1, ih2]
  | or _ _ ih1 ih2 => simp [tcFormToVR, vrFormToTC, ih1, ih2]
  | imp _ _ ih1 ih2 => simp [tcFormToVR, vrFormToTC, ih1, ih2]
  | allN _ _ ih => simp [tcFormToVR, vrFormToTC, ih]
  | exN _ _ ih => simp [tcFormToVR, vrFormToTC, ih]
  | allS _ _ ih => simp [tcFormToVR, vrFormToTC, ih]
  | exS _ _ ih => simp [tcFormToVR, vrFormToTC, ih]

/-- Exact size preservation between `PC-2` `termLen` and `PC-4` `Term.size`. -/
theorem vr_size_tcTermToVR (t : ProtocolC.TargetCalculus.Term) :
    (tcTermToVR t).size = ProtocolC.TargetCalculus.termLen t := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | succ _ ih => simp [tcTermToVR, ProtocolC.VerifiedReplay.Term.size, ProtocolC.TargetCalculus.termLen, ih]; omega
  | add _ _ ih1 ih2 => simp [tcTermToVR, ProtocolC.VerifiedReplay.Term.size, ProtocolC.TargetCalculus.termLen, ih1, ih2]; omega
  | mul _ _ ih1 ih2 => simp [tcTermToVR, ProtocolC.VerifiedReplay.Term.size, ProtocolC.TargetCalculus.termLen, ih1, ih2]; omega

/-- Exact size preservation between `PC-2` `asciiLen` and `PC-4` `Formula.size`. -/
theorem vr_size_tcFormToVR (f : ProtocolC.TargetCalculus.Form) :
    (tcFormToVR f).size = ProtocolC.TargetCalculus.asciiLen f := by
  induction f with
  | eq a b =>
      simp [tcFormToVR, ProtocolC.VerifiedReplay.Formula.size, ProtocolC.TargetCalculus.asciiLen,
        vr_size_tcTermToVR]
      omega
  | mem t X =>
      simp [tcFormToVR, ProtocolC.VerifiedReplay.Formula.size, ProtocolC.TargetCalculus.asciiLen,
        vr_size_tcTermToVR]
      omega
  | neg _ ih =>
      simp [tcFormToVR, ProtocolC.VerifiedReplay.Formula.size, ProtocolC.TargetCalculus.asciiLen, ih]
      omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp [tcFormToVR, ProtocolC.VerifiedReplay.Formula.size, ProtocolC.TargetCalculus.asciiLen, ih1, ih2]
      omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
      simp [tcFormToVR, ProtocolC.VerifiedReplay.Formula.size, ProtocolC.TargetCalculus.asciiLen, ih]
      omega

/-- Exact arithmeticity preservation between `PC-2` and `PC-4`. -/
theorem vr_isArith_tcFormToVR (f : ProtocolC.TargetCalculus.Form) :
    (tcFormToVR f).isArith = ProtocolC.TargetCalculus.isArithmetic f := by
  induction f with
  | eq _ _ | mem _ _ | allSet _ _ | exSet _ _ => rfl
  | neg _ ih | all _ _ ih | ex _ _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp [tcFormToVR, ProtocolC.VerifiedReplay.Formula.isArith,
        ProtocolC.TargetCalculus.isArithmetic, ih1, ih2]

/-- Exact environment update agreement between `PC-2` and `PC-4`. -/
private theorem updateN_eq_updateNum (ρ : Nat → Nat) (x v : Nat) :
    ProtocolC.VerifiedReplay.updateN ρ x v = ProtocolC.TargetCalculus.updateNum ρ x v := by
  funext y
  simp only [ProtocolC.VerifiedReplay.updateN, ProtocolC.TargetCalculus.updateNum]
  by_cases h : y = x
  · subst h; simp
  · have hne : (y == x) = false := beq_false_of_ne h
    simp [h, hne]

private theorem updateS_eq_updateSet (σ : Nat → Nat → Prop) (X : Nat) (S : Nat → Prop) :
    ProtocolC.VerifiedReplay.updateS σ X S = ProtocolC.TargetCalculus.updateSet σ X S := by
  funext Y
  simp only [ProtocolC.VerifiedReplay.updateS, ProtocolC.TargetCalculus.updateSet]
  by_cases h : Y = X
  · subst h; simp
  · have hne : (Y == X) = false := beq_false_of_ne h
    simp [h, hne]

/-- Exact term evaluation agreement between `PC-2` and `PC-4`. -/
theorem vr_eval_tcTermToVR (ρ : Nat → Nat) (t : ProtocolC.TargetCalculus.Term) :
    (tcTermToVR t).eval ρ = ProtocolC.TargetCalculus.evalTerm ρ t := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | succ _ ih => simp [tcTermToVR, ProtocolC.VerifiedReplay.Term.eval, ProtocolC.TargetCalculus.evalTerm, ih]
  | add _ _ ih1 ih2 => simp [tcTermToVR, ProtocolC.VerifiedReplay.Term.eval, ProtocolC.TargetCalculus.evalTerm, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [tcTermToVR, ProtocolC.VerifiedReplay.Term.eval, ProtocolC.TargetCalculus.evalTerm, ih1, ih2]

/-- Exact standard-model truth preservation between `PC-2` (`TargetCalculus.holds`)
    and `PC-4` (`VerifiedReplay.Formula.holds`). -/
theorem vr_holds_tcFormToVR_iff (ρ : Nat → Nat) (σ : Nat → Nat → Prop)
    (f : ProtocolC.TargetCalculus.Form) :
    (tcFormToVR f).holds ρ σ ↔ ProtocolC.TargetCalculus.holds (ρ, σ) f := by
  induction f generalizing ρ σ with
  | eq a b =>
      simp [tcFormToVR, ProtocolC.VerifiedReplay.Formula.holds, ProtocolC.TargetCalculus.holds,
        vr_eval_tcTermToVR]
  | mem t X =>
      simp [tcFormToVR, ProtocolC.VerifiedReplay.Formula.holds, ProtocolC.TargetCalculus.holds,
        vr_eval_tcTermToVR]
  | neg _ ih =>
      exact not_congr (ih ρ σ)
  | and _ _ ih1 ih2 =>
      exact and_congr (ih1 ρ σ) (ih2 ρ σ)
  | or _ _ ih1 ih2 =>
      exact or_congr (ih1 ρ σ) (ih2 ρ σ)
  | imp _ _ ih1 ih2 =>
      exact imp_congr (ih1 ρ σ) (ih2 ρ σ)
  | all x _ ih =>
      simp only [tcFormToVR, ProtocolC.VerifiedReplay.Formula.holds, ProtocolC.TargetCalculus.holds,
        ProtocolC.TargetCalculus.envUpdateNum, updateN_eq_updateNum]
      exact forall_congr' (fun n => ih (ProtocolC.TargetCalculus.updateNum ρ x n) σ)
  | ex x _ ih =>
      simp only [tcFormToVR, ProtocolC.VerifiedReplay.Formula.holds, ProtocolC.TargetCalculus.holds,
        ProtocolC.TargetCalculus.envUpdateNum, updateN_eq_updateNum]
      exact exists_congr (fun n => ih (ProtocolC.TargetCalculus.updateNum ρ x n) σ)
  | allSet X _ ih =>
      simp only [tcFormToVR, ProtocolC.VerifiedReplay.Formula.holds, ProtocolC.TargetCalculus.holds,
        ProtocolC.TargetCalculus.envUpdateSet, updateS_eq_updateSet]
      exact forall_congr' (fun S => ih ρ (ProtocolC.TargetCalculus.updateSet σ X S))
  | exSet X _ ih =>
      simp only [tcFormToVR, ProtocolC.VerifiedReplay.Formula.holds, ProtocolC.TargetCalculus.holds,
        ProtocolC.TargetCalculus.envUpdateSet, updateS_eq_updateSet]
      exact exists_congr (fun S => ih ρ (ProtocolC.TargetCalculus.updateSet σ X S))

/-! ### Closedness Bridge Between `PC-2` (`freeVars`/`freeSetVars`) and `PC-4` (`isClosed`) -/

private theorem listMemNat_eq_true_iff (x : Nat) (xs : List Nat) :
    ProtocolC.VerifiedReplay.listMemNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [ProtocolC.VerifiedReplay.listMemNat]
  | cons y ys ih =>
      simp only [ProtocolC.VerifiedReplay.listMemNat, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun h1 => Or.inl h1.symm) Or.inr,
             fun h => h.elim (fun h1 => Or.inl h1.symm) Or.inr⟩

private theorem vr_term_isClosedUnder_iff (boundN : List Nat) (t : ProtocolC.TargetCalculus.Term) :
    (tcTermToVR t).isClosedUnder boundN = true ↔
    ∀ x ∈ ProtocolC.TargetCalculus.termVars t, x ∈ boundN := by
  induction t with
  | zero =>
      simp [tcTermToVR, ProtocolC.VerifiedReplay.Term.isClosedUnder, ProtocolC.TargetCalculus.termVars]
  | var k =>
      simp [tcTermToVR, ProtocolC.VerifiedReplay.Term.isClosedUnder, ProtocolC.TargetCalculus.termVars,
        listMemNat_eq_true_iff]
  | succ _ ih =>
      exact ih
  | add _ _ ih1 ih2 =>
      simp only [tcTermToVR, ProtocolC.VerifiedReplay.Term.isClosedUnder,
        ProtocolC.TargetCalculus.termVars, Bool.and_eq_true, List.mem_append, ih1, ih2]
      exact ⟨fun ⟨h1, h2⟩ x hx => hx.elim (h1 x) (h2 x),
             fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩
  | mul _ _ ih1 ih2 =>
      simp only [tcTermToVR, ProtocolC.VerifiedReplay.Term.isClosedUnder,
        ProtocolC.TargetCalculus.termVars, Bool.and_eq_true, List.mem_append, ih1, ih2]
      exact ⟨fun ⟨h1, h2⟩ x hx => hx.elim (h1 x) (h2 x),
             fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩

theorem vr_form_isClosedUnder_iff (boundN boundS : List Nat) (f : ProtocolC.TargetCalculus.Form) :
    (tcFormToVR f).isClosedUnder boundN boundS = true ↔
    (∀ x ∈ ProtocolC.TargetCalculus.freeVars f, x ∈ boundN) ∧
    (∀ X ∈ ProtocolC.TargetCalculus.freeSetVars f, X ∈ boundS) := by
  induction f generalizing boundN boundS with
  | eq a b =>
      simp only [tcFormToVR, ProtocolC.VerifiedReplay.Formula.isClosedUnder,
        ProtocolC.TargetCalculus.freeVars, ProtocolC.TargetCalculus.freeSetVars,
        Bool.and_eq_true, List.mem_append, List.not_mem_nil, false_implies, implies_true, and_true,
        vr_term_isClosedUnder_iff]
      exact ⟨fun ⟨h1, h2⟩ x hx => hx.elim (h1 x) (h2 x),
             fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩
  | mem t X =>
      simp only [tcFormToVR, ProtocolC.VerifiedReplay.Formula.isClosedUnder,
        ProtocolC.TargetCalculus.freeVars, ProtocolC.TargetCalculus.freeSetVars,
        Bool.and_eq_true, vr_term_isClosedUnder_iff, listMemNat_eq_true_iff, List.mem_singleton]
      exact ⟨fun ⟨ht, hX⟩ => ⟨ht, fun Y hY => hY ▸ hX⟩,
             fun ⟨ht, hX⟩ => ⟨ht, hX X rfl⟩⟩
  | neg _ ih =>
      exact ih boundN boundS
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp only [tcFormToVR, ProtocolC.VerifiedReplay.Formula.isClosedUnder,
        ProtocolC.TargetCalculus.freeVars, ProtocolC.TargetCalculus.freeSetVars,
        Bool.and_eq_true, List.mem_append, ih1, ih2]
      exact ⟨fun ⟨⟨h1n, h1s⟩, ⟨h2n, h2s⟩⟩ =>
              ⟨fun x hx => hx.elim (h1n x) (h2n x), fun X hX => hX.elim (h1s X) (h2s X)⟩,
             fun ⟨hn, hs⟩ =>
              ⟨⟨fun x hx => hn x (Or.inl hx), fun X hX => hs X (Or.inl hX)⟩,
               ⟨fun x hx => hn x (Or.inr hx), fun X hX => hs X (Or.inr hX)⟩⟩⟩
  | all y _ ih | ex y _ ih =>
      simp only [tcFormToVR, ProtocolC.VerifiedReplay.Formula.isClosedUnder,
        ProtocolC.TargetCalculus.freeVars, ProtocolC.TargetCalculus.freeSetVars,
        ih (y :: boundN) boundS, List.mem_filter, List.mem_cons, bne_iff_ne]
      constructor
      · intro ⟨hn, hs⟩
        refine ⟨fun x ⟨hxf, hne⟩ => ?_, hs⟩
        cases hn x hxf with
        | inl heq => exact False.elim (hne heq)
        | inr hmem => exact hmem
      · intro ⟨hn, hs⟩
        refine ⟨fun x hxf => ?_, hs⟩
        by_cases hxy : x = y
        · exact Or.inl hxy
        · exact Or.inr (hn x ⟨hxf, hxy⟩)
  | allSet Y _ ih | exSet Y _ ih =>
      simp only [tcFormToVR, ProtocolC.VerifiedReplay.Formula.isClosedUnder,
        ProtocolC.TargetCalculus.freeVars, ProtocolC.TargetCalculus.freeSetVars,
        ih boundN (Y :: boundS), List.mem_filter, List.mem_cons, bne_iff_ne]
      constructor
      · intro ⟨hn, hs⟩
        refine ⟨hn, fun X ⟨hXf, hne⟩ => ?_⟩
        cases hs X hXf with
        | inl heq => exact False.elim (hne heq)
        | inr hmem => exact hmem
      · intro ⟨hn, hs⟩
        refine ⟨hn, fun X hXf => ?_⟩
        by_cases hXY : X = Y
        · exact Or.inl hXY
        · exact Or.inr (hs X ⟨hXf, hXY⟩)

/-- Exact closedness equivalence between `PC-2` and `PC-4`. -/
theorem vr_isClosed_tcFormToVR_iff (f : ProtocolC.TargetCalculus.Form) :
    (tcFormToVR f).isClosed = true ↔
    (∀ x, x ∉ ProtocolC.TargetCalculus.freeVars f) ∧
    (∀ X, X ∉ ProtocolC.TargetCalculus.freeSetVars f) := by
  unfold ProtocolC.VerifiedReplay.Formula.isClosed
  rw [vr_form_isClosedUnder_iff [] [] f]
  simp

/-! ### The Pinned Target Sentence `∃ u I(u)` in `PC-4` (`VerifiedReplay.Formula`) -/

/-- Exact `PC-4` representation of the pinned 22,991-char sentence `∃ u I(u)`. -/
def exists_u_I_vr : ProtocolC.VerifiedReplay.Formula :=
  tcFormToVR ProtocolC.TargetCalculus.exists_u_I_form

theorem exists_u_I_vr_size : exists_u_I_vr.size = 22991 := by
  unfold exists_u_I_vr
  rw [vr_size_tcFormToVR, ProtocolC.TargetCalculus.exists_u_I_form_len]

theorem exists_u_I_vr_isArith : exists_u_I_vr.isArith = true := by
  unfold exists_u_I_vr
  rw [vr_isArith_tcFormToVR, ProtocolC.TargetCalculus.exists_u_I_form_isArithmetic]

theorem exists_u_I_vr_isClosed : exists_u_I_vr.isClosed = true := by
  unfold exists_u_I_vr
  rw [vr_isClosed_tcFormToVR_iff]
  refine ⟨ProtocolC.TargetCalculus.exists_u_I_form_closed, ?_⟩
  intro X hX
  rw [ProtocolC.TargetCalculus.exists_u_I_form_noSetVars] at hX
  exact List.not_mem_nil hX

/-- Exact semantic bridge for `exists_u_I_vr`: in every standard-model environment `(ρ, σ)`,
    `exists_u_I_vr.holds ρ σ ↔ ∃ u : Nat, TargetCalculus.I_sat_arith u`. -/
theorem vr_holds_exists_u_I_iff (ρ : Nat → Nat) (σ : Nat → Nat → Prop) :
    exists_u_I_vr.holds ρ σ ↔ ∃ u : Nat, ProtocolC.TargetCalculus.I_sat_arith u := by
  unfold exists_u_I_vr
  rw [vr_holds_tcFormToVR_iff]
  exact ProtocolC.TargetCalculus.holds_exists_u_I_iff (ρ, σ)

/-! ## Section 3: Exact Length & NNF Alignment Between `PC-2` and `PC-3` (`CalculusConversion`) -/

/-- Translate a `PC-2` (`TargetCalculus.Term`) to a `PC-3` (`CalculusConversion.Term`). -/
def tcTermToCC : ProtocolC.TargetCalculus.Term → ProtocolC.CalculusConversion.Term
  | .zero     => .zero
  | .var k    => .var k
  | .succ t   => .succ (tcTermToCC t)
  | .add a b  => .add (tcTermToCC a) (tcTermToCC b)
  | .mul a b  => .mul (tcTermToCC a) (tcTermToCC b)

/-- Translate a `PC-2` (`TargetCalculus.Form`) to a `PC-3` (`CalculusConversion.Form`). -/
def tcFormToCC : ProtocolC.TargetCalculus.Form → ProtocolC.CalculusConversion.Form
  | .eq a b     => .eq (tcTermToCC a) (tcTermToCC b)
  | .mem t X    => .mem (tcTermToCC t) X
  | .neg f      => .neg (tcFormToCC f)
  | .and a b    => .conj (tcFormToCC a) (tcFormToCC b)
  | .or a b     => .disj (tcFormToCC a) (tcFormToCC b)
  | .imp a b    => .imp (tcFormToCC a) (tcFormToCC b)
  | .all x f    => .all (.numVar x) (tcFormToCC f)
  | .ex x f     => .ex (.numVar x) (tcFormToCC f)
  | .allSet X f => .all (.setVar X) (tcFormToCC f)
  | .exSet X f  => .ex (.setVar X) (tcFormToCC f)

theorem cc_termLen_tcTermToCC (t : ProtocolC.TargetCalculus.Term) :
    ProtocolC.CalculusConversion.termLen (tcTermToCC t) = ProtocolC.TargetCalculus.termLen t := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | succ _ ih => simp [tcTermToCC, ProtocolC.CalculusConversion.termLen, ProtocolC.TargetCalculus.termLen, ih]
  | add _ _ ih1 ih2 => simp [tcTermToCC, ProtocolC.CalculusConversion.termLen, ProtocolC.TargetCalculus.termLen, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [tcTermToCC, ProtocolC.CalculusConversion.termLen, ProtocolC.TargetCalculus.termLen, ih1, ih2]

theorem cc_formLen_tcFormToCC (f : ProtocolC.TargetCalculus.Form) :
    ProtocolC.CalculusConversion.formLen (tcFormToCC f) = ProtocolC.TargetCalculus.asciiLen f := by
  induction f with
  | eq a b => simp [tcFormToCC, ProtocolC.CalculusConversion.formLen, ProtocolC.TargetCalculus.asciiLen, cc_termLen_tcTermToCC]
  | mem t X => simp [tcFormToCC, ProtocolC.CalculusConversion.formLen, ProtocolC.TargetCalculus.asciiLen, cc_termLen_tcTermToCC]
  | neg _ ih => simp [tcFormToCC, ProtocolC.CalculusConversion.formLen, ProtocolC.TargetCalculus.asciiLen, ih]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp [tcFormToCC, ProtocolC.CalculusConversion.formLen, ProtocolC.TargetCalculus.asciiLen, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
      simp [tcFormToCC, ProtocolC.CalculusConversion.formLen, ProtocolC.CalculusConversion.qvarLen,
        ProtocolC.TargetCalculus.asciiLen, ih]

/-- Convert `PC-2` `Polarity` to `PC-3` NNF negation flag (`pos ↦ false`, `neg ↦ true`). -/
def polToBool : ProtocolC.TargetCalculus.Polarity → Bool
  | .pos => false
  | .neg => true

/-- Exact NNF length agreement between `PC-2` (`TargetCalculus.nnfLen`) and
    `PC-3` (`CalculusConversion.nnfLen`). -/
theorem cc_nnfLen_tcFormToCC (f : ProtocolC.TargetCalculus.Form)
    (pol : ProtocolC.TargetCalculus.Polarity) :
    ProtocolC.CalculusConversion.nnfLen (tcFormToCC f) (polToBool pol) =
    ProtocolC.TargetCalculus.nnfLen (ProtocolC.TargetCalculus.nnf f pol) := by
  induction f generalizing pol with
  | eq a b =>
      cases pol <;>
        simp [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
          ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
          ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen,
          cc_termLen_tcTermToCC] <;> omega
  | mem t X =>
      cases pol <;>
        simp [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
          ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
          ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen,
          cc_termLen_tcTermToCC] <;> omega
  | neg g ih =>
      cases pol with
      | pos => exact ih .neg
      | neg => exact ih .pos
  | and a b iha ihb =>
      cases pol with
      | pos =>
          have ha := iha .pos; have hb := ihb .pos
          simp only [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
            ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
            ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen] at ha hb ⊢
          omega
      | neg =>
          have ha := iha .neg; have hb := ihb .neg
          simp only [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
            ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
            ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen] at ha hb ⊢
          omega
  | or a b iha ihb =>
      cases pol with
      | pos =>
          have ha := iha .pos; have hb := ihb .pos
          simp only [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
            ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
            ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen] at ha hb ⊢
          omega
      | neg =>
          have ha := iha .neg; have hb := ihb .neg
          simp only [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
            ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
            ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen] at ha hb ⊢
          omega
  | imp a b iha ihb =>
      cases pol with
      | pos =>
          have ha := iha .neg; have hb := ihb .pos
          simp only [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
            ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
            ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen] at ha hb ⊢
          omega
      | neg =>
          have ha := iha .pos; have hb := ihb .neg
          simp only [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
            ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
            ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen] at ha hb ⊢
          omega
  | all x g ih =>
      cases pol with
      | pos =>
          have hg := ih .pos
          simp only [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
            ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
            ProtocolC.CalculusConversion.qvarLen,
            ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen] at hg ⊢
          omega
      | neg =>
          have hg := ih .neg
          simp only [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
            ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
            ProtocolC.CalculusConversion.qvarLen,
            ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen] at hg ⊢
          omega
  | ex x g ih =>
      cases pol with
      | pos =>
          have hg := ih .pos
          simp only [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
            ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
            ProtocolC.CalculusConversion.qvarLen,
            ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen] at hg ⊢
          omega
      | neg =>
          have hg := ih .neg
          simp only [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
            ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
            ProtocolC.CalculusConversion.qvarLen,
            ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen] at hg ⊢
          omega
  | allSet X g ih =>
      cases pol with
      | pos =>
          have hg := ih .pos
          simp only [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
            ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
            ProtocolC.CalculusConversion.qvarLen,
            ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen] at hg ⊢
          omega
      | neg =>
          have hg := ih .neg
          simp only [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
            ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
            ProtocolC.CalculusConversion.qvarLen,
            ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen] at hg ⊢
          omega
  | exSet X g ih =>
      cases pol with
      | pos =>
          have hg := ih .pos
          simp only [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
            ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
            ProtocolC.CalculusConversion.qvarLen,
            ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen] at hg ⊢
          omega
      | neg =>
          have hg := ih .neg
          simp only [polToBool, tcFormToCC, ProtocolC.CalculusConversion.nnfLen,
            ProtocolC.CalculusConversion.nnf, ProtocolC.CalculusConversion.formLen,
            ProtocolC.CalculusConversion.qvarLen,
            ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.nnfLen] at hg ⊢
          omega

/-! ## Section 4: Concrete `FriedmanBridge.RWProofSystem` Instantiations (`PC-2` & `PC-4` → `PC-5`) -/

/-- Closed singleton-conclusion derivation in `PC-2`'s exact one-sided `tree3_rw_bar` calculus. -/
structure TCClosedRWDeriv where
  target : ProtocolC.TargetCalculus.Form
  proof  : ProtocolC.TargetCalculus.RWProof [ProtocolC.TargetCalculus.nnf target .pos]

/-- Concrete instantiation of `PC-5`'s `FriedmanBridge.RWProofSystem` using `PC-2`'s exact
    one-sided Rathjen–Weiermann calculus (`TargetCalculus.RWProof`, `checkDomain`, `rwLen`,
    `exists_u_I_form`, and `I_sat_arith`). -/
def targetCalculusRWSystem : ProtocolC.FriedmanBridge.RWProofSystem where
  RWProof     := TCClosedRWDeriv
  Sentence    := ProtocolC.TargetCalculus.Form
  exists_u_I  := ProtocolC.TargetCalculus.exists_u_I_form
  I_sat_arith := ProtocolC.TargetCalculus.I_sat_arith
  isClosed    := fun d =>
    (∀ x, x ∉ ProtocolC.TargetCalculus.freeVars d.target) ∧
    (∀ X, X ∉ ProtocolC.TargetCalculus.freeSetVars d.target)
  checkDomain := fun d => ProtocolC.TargetCalculus.checkDomain d.proof
  proves      := fun d s => d.target = s
  asciiLength := fun d => ProtocolC.TargetCalculus.rwLen d.proof

/-- Closed bounded derivation certificate in `PC-4`'s reflective `VerifiedReplay` calculus. -/
structure VRBoundedRWCert where
  target  : ProtocolC.VerifiedReplay.Formula
  cap     : Nat
  hClosed : target.isClosed = true
  hProof  : ProtocolC.VerifiedReplay.RWProof target cap

/-- Concrete instantiation of `PC-5`'s `FriedmanBridge.RWProofSystem` using `PC-4`'s reflective
    `VerifiedReplay` calculus (`checkDed` / `checkCutDAG` / `RWProof`, where every `barNatPi11`
    step syntactically enforces the natural order `<` on `ℕ`). -/
def verifiedReplayRWSystem : ProtocolC.FriedmanBridge.RWProofSystem where
  RWProof     := VRBoundedRWCert
  Sentence    := ProtocolC.VerifiedReplay.Formula
  exists_u_I  := exists_u_I_vr
  I_sat_arith := ProtocolC.TargetCalculus.I_sat_arith
  isClosed    := fun c => c.target.isClosed = true
  checkDomain := fun _ => True
  proves      := fun c s => c.target = s
  asciiLength := fun c => c.cap

/-! ## Section 5: Pure-`Init` End-to-End Integration Theorems (`PC-2` + `PC-3` + `PC-4` + `PC-5`) -/

/-- **Unconditional Soundness (`PC-4` + `PC-2`, ZERO custom axioms)**:
    Any multi-cut DAG accepted by `VerifiedReplay.checkCutDAG` closing onto `exists_u_I_vr`
    unconditionally witnesses `∃ u : Nat, TargetCalculus.I_sat_arith u`. -/
theorem cutDAG_exists_u_I_implies_arith
    (cd : ProtocolC.VerifiedReplay.CutDAG) (cap : Nat)
    (hcheck : ProtocolC.VerifiedReplay.checkCutDAG cd = some (exists_u_I_vr, cap)) :
    ∃ u : Nat, ProtocolC.TargetCalculus.I_sat_arith u := by
  have hval := (ProtocolC.VerifiedReplay.checkCutDAG_sound hcheck).1
  exact (vr_holds_exists_u_I_iff (fun _ => 0) (fun _ _ => False)).mp
    (hval (fun _ => 0) (fun _ _ => False))

/-- **Master `PC-2` → `PC-5` Theorem (Kruskal-Sequence Form — ZERO Kruskal Axiom)**:
    Any `checkDomain`-valid `TargetCalculus.RWProof` of `[nnf exists_u_I_form .pos]` with
    `rwLen p ≤ FriedmanBridge.tower 1000` yields `∃ u, HasValidTreeSeq 3 (u + 1) ∧ I_sat_arith u`. -/
theorem tcRWProof_implies_valid_tree3_seq_witness
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract targetCalculusRWSystem)
    (hPad : ProtocolC.FriedmanBridge.CombStartupAndPaddingContract)
    (p : ProtocolC.TargetCalculus.RWProof
          [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos])
    (hDom : ProtocolC.TargetCalculus.checkDomain p)
    (hLen : ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ∃ u : Nat,
      ProtocolC.Tree3Def.HasValidTreeSeq 3 (u + 1) ∧
      ProtocolC.TargetCalculus.I_sat_arith u := by
  let d : TCClosedRWDeriv := ⟨ProtocolC.TargetCalculus.exists_u_I_form, p⟩
  have hClosed : targetCalculusRWSystem.isClosed d := by
    refine ⟨ProtocolC.TargetCalculus.exists_u_I_form_closed, ?_⟩
    intro X hX
    rw [ProtocolC.TargetCalculus.exists_u_I_form_noSetVars] at hX
    exact List.not_mem_nil hX
  exact ProtocolC.FriedmanBridge.rw_proof_implies_valid_tree3_seq_witness
    targetCalculusRWSystem hA2 hPad d hClosed hDom rfl hLen

/-- **Master `PC-2` → `PC-5` Theorem (`u < TREE3` Form)**:
    Any `checkDomain`-valid `TargetCalculus.RWProof` of `[nnf exists_u_I_form .pos]` with
    `rwLen p ≤ FriedmanBridge.tower 1000` yields `∃ u, u < TREE3 ∧ TargetCalculus.I_sat_arith u`. -/
theorem tcRWProof_implies_witness_lt_TREE3
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract targetCalculusRWSystem)
    (hPad : ProtocolC.FriedmanBridge.CombStartupAndPaddingContract)
    (p : ProtocolC.TargetCalculus.RWProof
          [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos])
    (hDom : ProtocolC.TargetCalculus.checkDomain p)
    (hLen : ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ∃ u : Nat,
      u < ProtocolC.PublishedAssumptions.TREE3 ∧
      ProtocolC.TargetCalculus.I_sat_arith u := by
  let d : TCClosedRWDeriv := ⟨ProtocolC.TargetCalculus.exists_u_I_form, p⟩
  have hClosed : targetCalculusRWSystem.isClosed d := by
    refine ⟨ProtocolC.TargetCalculus.exists_u_I_form_closed, ?_⟩
    intro X hX
    rw [ProtocolC.TargetCalculus.exists_u_I_form_noSetVars] at hX
    exact List.not_mem_nil hX
  exact ProtocolC.FriedmanBridge.rw_proof_implies_witness_lt_TREE3
    targetCalculusRWSystem hA2 hPad d hClosed hDom rfl hLen

/-- **Master `PC-4` + `PC-2` → `PC-5` Theorem (Kruskal-Sequence Form — ZERO Kruskal Axiom)**:
    Any `CutDAG` accepted by `VerifiedReplay.checkCutDAG` closing onto `exists_u_I_vr` with
    `cap ≤ VerifiedReplay.tower 1000` yields `∃ u, HasValidTreeSeq 3 (u + 1) ∧ I_sat_arith u`. -/
theorem cutDAG_implies_valid_tree3_seq_witness
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract verifiedReplayRWSystem)
    (hPad : ProtocolC.FriedmanBridge.CombStartupAndPaddingContract)
    (cd : ProtocolC.VerifiedReplay.CutDAG) (cap : Nat)
    (hcheck : ProtocolC.VerifiedReplay.checkCutDAG cd = some (exists_u_I_vr, cap))
    (hcap : cap ≤ ProtocolC.VerifiedReplay.tower 1000) :
    ∃ u : Nat,
      ProtocolC.Tree3Def.HasValidTreeSeq 3 (u + 1) ∧
      ProtocolC.TargetCalculus.I_sat_arith u := by
  have hClosed := ProtocolC.VerifiedReplay.checkCutDAG_closed hcheck
  have hRW := (ProtocolC.VerifiedReplay.checkCutDAG_sound hcheck).2
  let cert : VRBoundedRWCert := ⟨exists_u_I_vr, cap, hClosed, hRW⟩
  have hcapFB : verifiedReplayRWSystem.asciiLength cert ≤ ProtocolC.FriedmanBridge.tower 1000 := by
    simpa [verifiedReplayRWSystem, cert, vrTower_eq_fbTower 1000] using hcap
  exact ProtocolC.FriedmanBridge.rw_proof_implies_valid_tree3_seq_witness
    verifiedReplayRWSystem hA2 hPad cert hClosed trivial rfl hcapFB

/-- **Master `PC-4` + `PC-2` → `PC-5` Theorem (`u < TREE3` Form)**:
    Any `CutDAG` accepted by `VerifiedReplay.checkCutDAG` closing onto `exists_u_I_vr` with
    `cap ≤ VerifiedReplay.tower 1000` yields `∃ u, u < TREE3 ∧ TargetCalculus.I_sat_arith u`. -/
theorem cutDAG_implies_witness_lt_TREE3
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract verifiedReplayRWSystem)
    (hPad : ProtocolC.FriedmanBridge.CombStartupAndPaddingContract)
    (cd : ProtocolC.VerifiedReplay.CutDAG) (cap : Nat)
    (hcheck : ProtocolC.VerifiedReplay.checkCutDAG cd = some (exists_u_I_vr, cap))
    (hcap : cap ≤ ProtocolC.VerifiedReplay.tower 1000) :
    ∃ u : Nat,
      u < ProtocolC.PublishedAssumptions.TREE3 ∧
      ProtocolC.TargetCalculus.I_sat_arith u := by
  have hClosed := ProtocolC.VerifiedReplay.checkCutDAG_closed hcheck
  have hRW := (ProtocolC.VerifiedReplay.checkCutDAG_sound hcheck).2
  let cert : VRBoundedRWCert := ⟨exists_u_I_vr, cap, hClosed, hRW⟩
  have hcapFB : verifiedReplayRWSystem.asciiLength cert ≤ ProtocolC.FriedmanBridge.tower 1000 := by
    simpa [verifiedReplayRWSystem, cert, vrTower_eq_fbTower 1000] using hcap
  exact ProtocolC.FriedmanBridge.rw_proof_implies_witness_lt_TREE3
    verifiedReplayRWSystem hA2 hPad cert hClosed trivial rfl hcapFB

/-- **Unified `PC-3` Receipt-DAG + `PC-5` Startup/Sentinel Bridge**:
    Every stage `i` of an acyclic `ValidReceiptDAG` whose composed receipt satisfies
    `oneSidedBound r.S r.C r.W < ReceiptComposition.tower 978` produces a closed derivation
    whose one-sided RW length `L` satisfies:
    1. `L ≤ FriedmanBridge.tower 1000` (and `≤ VerifiedReplay.tower 1000`),
    2. `1024 * L^2 < FriedmanBridge.tower 1001` (quadratic Gallier initializer bound),
    3. `2^(8 * L + 1) < FriedmanBridge.tower 1002 < FriedmanBridge.tower 1006` (sentinel Gödel code). -/
theorem receiptDAG_stage_feeds_friedman_startup
    (G : ProtocolC.ReceiptComposition.ValidReceiptDAG)
    (i : Nat) (hi : i < G.stages.length)
    (h978 : let r := ProtocolC.ReceiptComposition.dagReceipt G i hi
            ProtocolC.ReceiptComposition.oneSidedBound r.S r.C r.W
              < ProtocolC.ReceiptComposition.tower 978) :
    let cd := ProtocolC.ReceiptComposition.dag_composition_sound G i hi
    let L := ProtocolC.ReceiptComposition.oneSidedBound
               cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth
    cd.deriv.isClosed ∧
    L ≤ ProtocolC.FriedmanBridge.tower 1000 ∧
    L ≤ ProtocolC.VerifiedReplay.tower 1000 ∧
    1024 * L ^ 2 < ProtocolC.FriedmanBridge.tower 1001 ∧
    2 ^ (8 * L + 1) < ProtocolC.FriedmanBridge.tower 1002 ∧
    ProtocolC.FriedmanBridge.tower 1002 < ProtocolC.FriedmanBridge.tower 1006 := by
  dsimp only
  let cd := ProtocolC.ReceiptComposition.dag_composition_sound G i hi
  let L := ProtocolC.ReceiptComposition.oneSidedBound
             cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth
  have hhead := ProtocolC.ReceiptComposition.headroom_lt_tower_978 cd h978
  have hL_rc : L ≤ ProtocolC.ReceiptComposition.tower 1000 := hhead.1
  have hL_fb : L ≤ ProtocolC.FriedmanBridge.tower 1000 := by
    rw [← rcTower_eq_fbTower 1000]; exact hL_rc
  have hL_vr : L ≤ ProtocolC.VerifiedReplay.tower 1000 := by
    rw [vrTower_eq_fbTower 1000]; exact hL_fb
  have hquad := ProtocolC.FriedmanBridge.tower_quad_init L hL_fb
  have hsent := ProtocolC.FriedmanBridge.sentinel_godel_bound L hL_fb
  exact ⟨cd.hClosed, hL_fb, hL_vr, hquad, hsent.1, hsent.2⟩

/-- **Full 4-Module Pure-`Init` Assembly (`PC-2` + `PC-3` + `PC-4` + `PC-5`)**:
    Given:
    - an acyclic `ValidReceiptDAG` stage `i` with `oneSidedBound r.S r.C r.W < tower 978`,
    - a `VerifiedReplay.CutDAG` closing onto `exists_u_I_vr` whose `cap` is bounded by that
      stage's certified `oneSidedBound`, and
    - the explicit contracts `A2ControlledDescentContract` and `CombStartupAndPaddingContract`,
    concludes `∃ u : Nat, u < TREE3 ∧ TargetCalculus.I_sat_arith u`. -/
theorem receiptDAG_and_cutDAG_implies_witness_lt_TREE3
    (hA2 : ProtocolC.FriedmanBridge.A2ControlledDescentContract verifiedReplayRWSystem)
    (hPad : ProtocolC.FriedmanBridge.CombStartupAndPaddingContract)
    (G : ProtocolC.ReceiptComposition.ValidReceiptDAG)
    (i : Nat) (hi : i < G.stages.length)
    (h978 : let r := ProtocolC.ReceiptComposition.dagReceipt G i hi
            ProtocolC.ReceiptComposition.oneSidedBound r.S r.C r.W
              < ProtocolC.ReceiptComposition.tower 978)
    (cd : ProtocolC.VerifiedReplay.CutDAG) (cap : Nat)
    (hcheck : ProtocolC.VerifiedReplay.checkCutDAG cd = some (exists_u_I_vr, cap))
    (hcap_le : cap ≤ let d := (ProtocolC.ReceiptComposition.dag_composition_sound G i hi).deriv
                     ProtocolC.ReceiptComposition.oneSidedBound d.unshared d.maxCtx d.maxWidth) :
    ∃ u : Nat,
      u < ProtocolC.PublishedAssumptions.TREE3 ∧
      ProtocolC.TargetCalculus.I_sat_arith u := by
  have hst := receiptDAG_stage_feeds_friedman_startup G i hi h978
  have hcap_vr : cap ≤ ProtocolC.VerifiedReplay.tower 1000 :=
    Nat.le_trans hcap_le hst.2.2.1
  exact cutDAG_implies_witness_lt_TREE3 hA2 hPad cd cap hcheck hcap_vr

end ProtocolC.PureIntegration
