/-
  Protocol C — Agent `PC-TAIT`: Verified Constructive Compiler from `TargetCalculus.NatDed`
  (and `VerifiedReplay.checkDed`) to `TargetCalculus.RWProof` with Certified `rwLen` Bounds
  =========================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.TargetCalculus` + `ProtocolC.VerifiedReplay`
  ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).

  Constructively proves:
    1. `rwIdentity (f : NNFForm) : RWProof [dualNNF f, f]` with `rwIdentity_checkDomain` and
       exact quadratic ASCII length bound `rwIdentity_rwLen_le`.
    2. `rwWeaken` (weakening / permutation / contraction admissibility on `RWProof`) preserving
       `checkDomain` and exact `rwLen`.
    3. `rwLeibniz`, `rwDeriveInd` (arithmetic induction from `CA` + `IA`), and
       `rwDeriveBarNatPi11` (natural-order `Π¹₁`-BI from `RWProof.bi`, matching `tree3_rw_bar.bar_tree`).
    4. Full constructive compiler `compileNatDedToRW` covering ALL 34 constructors of
       `TargetCalculus.NatDed`, with:
         - `compileNatDedToRW_closed : NatDed [] f → d.isArithInd → RWProof [nnf f .pos]`
         - `compileNatDedToRW_preserves_domain` (`checkDomain` + `naturalRelation` + `noShadowSeq`)
         - `compileNatDedToRW_rwLen_le` (EXACT unshared ASCII `TargetCalculus.rwLen` upper bound
           in terms of unshared tree nodes `dedNodes d` and unary-accurate `dedMaxWidth d`,
           NEVER using `VerifiedReplay.dedRWCost` as a proxy!).
    5. Constructive bridge `checkDed_to_NatDed` & `compileVerifiedDedToRW` compiling ANY
       `VerifiedReplay.checkDed dag = some f` (with arithmetic induction) directly into a
       genuine typed `TargetCalculus.RWProof [nnf (vrFormToTC f) .pos]`.
-/

import ProtocolC.TargetCalculus
import ProtocolC.VerifiedReplay

namespace ProtocolC.NatDedToRWCompiler

open ProtocolC.TargetCalculus

/-! ## Section 1: Syntactic, Substitution, Freshness, Shadowing & Length Helpers -/

/-- Exact unary-aware `groupWidth` sum helper. -/
def listSum : List Nat → Nat
  | []      => 0
  | x :: xs => x + listSum xs

theorem foldl_add_eq_add_listSum (acc : Nat) (ws : List Nat) :
    ws.foldl (· + ·) acc = acc + listSum ws := by
  induction ws generalizing acc with
  | nil => simp [listSum]
  | cons w ws ih =>
      simp only [List.foldl_cons, listSum, ih]
      omega

theorem groupWidth_eq (ws : List Nat) :
    groupWidth ws = 2 + (ws.length - 1) + listSum ws := by
  unfold groupWidth
  rw [foldl_add_eq_add_listSum]
  omega

theorem groupWidth_singleton (w : Nat) : groupWidth [w] = 2 + w := by
  simp [groupWidth_eq, listSum]

theorem groupWidth_pair (w1 w2 : Nat) : groupWidth [w1, w2] = 3 + w1 + w2 := by
  simp [groupWidth_eq, listSum]; omega

theorem seqWidth_nil : seqWidth [] = 2 := rfl

theorem seqWidth_cons_le (a : NNFForm) (Γ : List NNFForm) :
    seqWidth (a :: Γ) ≤ nnfLen a + seqWidth Γ + 1 := by
  simp only [seqWidth, List.map_cons, groupWidth_eq, List.length_cons, listSum]
  omega

theorem seqWidth_le_of_bound (Γ : List NNFForm) (B : Nat) (h : ∀ f ∈ Γ, nnfLen f ≤ B) :
    seqWidth Γ ≤ 2 + Γ.length * (B + 1) := by
  have hsum : listSum (Γ.map nnfLen) ≤ Γ.length * B := by
    induction Γ with
    | nil => simp [listSum]
    | cons a rest ih =>
        simp only [List.map_cons, listSum, List.length_cons]
        have ha := h a (List.mem_cons_self ..)
        have hr := ih (fun f hf => h f (List.mem_cons_of_mem a hf))
        have hmul : (rest.length + 1) * B = rest.length * B + B := Nat.add_one_mul rest.length B
        omega
  simp only [seqWidth, groupWidth_eq, List.length_map]
  have hmul : Γ.length * (B + 1) = Γ.length * B + Γ.length := Nat.mul_add_one Γ.length B
  omega

theorem nnfLen_pos (f : NNFForm) : 3 ≤ nnfLen f := by
  induction f with
  | eq t1 t2 | neq t1 t2 =>
      have h1 := termLen_pos t1; have h2 := termLen_pos t2
      simp [nnfLen]; omega
  | mem t _ | nmem t _ =>
      have h1 := termLen_pos t
      simp [nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [nnfLen]; omega

theorem nnfLen_dual_le (f : NNFForm) : nnfLen (dualNNF f) ≤ 2 * nnfLen f := by
  induction f with
  | eq t1 t2 | neq t1 t2 =>
      have h1 := termLen_pos t1; have h2 := termLen_pos t2
      simp [dualNNF, nnfLen]; omega
  | mem t _ | nmem t _ =>
      have h1 := termLen_pos t
      simp [dualNNF, nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, nnfLen]; omega

/-- All number variables (free or bound) occurring in an `NNFForm`. -/
def allVarsNNF : NNFForm → List Nat
  | .eq t1 t2   => termVars t1 ++ termVars t2
  | .neq t1 t2  => termVars t1 ++ termVars t2
  | .mem t _    => termVars t
  | .nmem t _   => termVars t
  | .and f1 f2  => allVarsNNF f1 ++ allVarsNNF f2
  | .or f1 f2   => allVarsNNF f1 ++ allVarsNNF f2
  | .all x f    => x :: allVarsNNF f
  | .ex x f     => x :: allVarsNNF f
  | .allSet _ f => allVarsNNF f
  | .exSet _ f  => allVarsNNF f

/-- All set variables (free or bound) occurring in an `NNFForm`. -/
def allSetVarsNNF : NNFForm → List Nat
  | .eq _ _     => []
  | .neq _ _    => []
  | .mem _ X    => [X]
  | .nmem _ X   => [X]
  | .and f1 f2  => allSetVarsNNF f1 ++ allSetVarsNNF f2
  | .or f1 f2   => allSetVarsNNF f1 ++ allSetVarsNNF f2
  | .all _ f    => allSetVarsNNF f
  | .ex _ f     => allSetVarsNNF f
  | .allSet X f => X :: allSetVarsNNF f
  | .exSet X f  => X :: allSetVarsNNF f

theorem freeVarsNNF_subset_allVarsNNF {x : Nat} {f : NNFForm} (h : x ∈ freeVarsNNF f) :
    x ∈ allVarsNNF f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => exact h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp [freeVarsNNF, allVarsNNF] at h ⊢
      rcases h with h1 | h2
      · exact Or.inl (ih1 h1)
      · exact Or.inr (ih2 h2)
  | all _ _ ih | ex _ _ ih =>
      simp [freeVarsNNF, allVarsNNF] at h ⊢
      exact Or.inr (ih h.1)
  | allSet _ _ ih | exSet _ _ ih => exact ih h

theorem freeSetVarsNNF_subset_allSetVarsNNF {X : Nat} {f : NNFForm} (h : X ∈ freeSetVarsNNF f) :
    X ∈ allSetVarsNNF f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => exact h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp [freeSetVarsNNF, allSetVarsNNF] at h ⊢
      rcases h with h1 | h2
      · exact Or.inl (ih1 h1)
      · exact Or.inr (ih2 h2)
  | all _ _ ih | ex _ _ ih => exact ih h
  | allSet _ _ ih | exSet _ _ ih =>
      simp [freeSetVarsNNF, allSetVarsNNF] at h ⊢
      exact Or.inr (ih h.1)

theorem mem_allVarsNNF_nnf (x : Nat) (f : Form) (p : Polarity) :
    x ∈ allVarsNNF (nnf f p) ↔ x ∈ allVars f := by
  induction f generalizing p with
  | eq _ _ | mem _ _ => cases p <;> simp [nnf, allVarsNNF, allVars]
  | neg _ ih => exact ih p.flip
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      cases p <;> simp [nnf, allVarsNNF, allVars, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
      cases p <;> simp [nnf, allVarsNNF, allVars, ih]

theorem mem_allSetVarsNNF_nnf (X : Nat) (f : Form) (p : Polarity) :
    X ∈ allSetVarsNNF (nnf f p) ↔ X ∈ allSetVars f := by
  induction f generalizing p with
  | eq _ _ | mem _ _ => cases p <;> simp [nnf, allSetVarsNNF, allSetVars]
  | neg _ ih => exact ih p.flip
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      cases p <;> simp [nnf, allSetVarsNNF, allSetVars, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
      cases p <;> simp [nnf, allSetVarsNNF, allSetVars, ih]

/-- Maximum number variable index in a term / formula / NNF formula (for deterministic fresh allocation). -/
def maxListNat : List Nat → Nat
  | []      => 0
  | x :: xs => max x (maxListNat xs)

theorem le_maxListNat_of_mem {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ maxListNat xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      simp only [maxListNat]
      rcases List.mem_cons.mp h with rfl | htl
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih htl) (Nat.le_max_right ..)

theorem not_mem_of_gt_maxListNat {x : Nat} {xs : List Nat} (h : maxListNat xs < x) : x ∉ xs :=
  fun hm => Nat.not_le.mpr h (le_maxListNat_of_mem hm)

theorem maxListNat_append (xs ys : List Nat) :
    maxListNat (xs ++ ys) = max (maxListNat xs) (maxListNat ys) := by
  induction xs with
  | nil => simp [maxListNat]
  | cons x xs ih => simp [maxListNat, ih, Nat.max_assoc]

theorem maxListNat_termVars_le_termLen (t : Term) : maxListNat (termVars t) ≤ termLen t := by
  induction t with
  | zero => simp [termVars, maxListNat, termLen]
  | var k => simp [termVars, maxListNat, termLen]
  | succ t ih => simp [termVars, termLen]; omega
  | add a b iha ihb | mul a b iha ihb =>
      simp only [termVars, maxListNat_append, termLen]; omega

theorem maxListNat_allVars_le_asciiLen (f : Form) : maxListNat (allVars f) ≤ asciiLen f := by
  induction f with
  | eq a b =>
      have ha := maxListNat_termVars_le_termLen a
      have hb := maxListNat_termVars_le_termLen b
      simp only [allVars, maxListNat_append, asciiLen]; omega
  | mem t _ =>
      have ht := maxListNat_termVars_le_termLen t
      simp only [allVars, asciiLen]; omega
  | neg _ ih => simp only [allVars, asciiLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp only [allVars, maxListNat_append, asciiLen]; omega
  | all _ _ ih | ex _ _ ih => simp only [allVars, maxListNat, asciiLen]; omega
  | allSet _ _ ih | exSet _ _ ih => simp only [allVars, asciiLen]; omega

theorem maxListNat_allSetVars_le_asciiLen (f : Form) : maxListNat (allSetVars f) ≤ asciiLen f := by
  induction f with
  | eq _ _ => simp [allSetVars, maxListNat]
  | mem t X => simp [allSetVars, maxListNat, asciiLen]; omega
  | neg _ ih => simp only [allSetVars, asciiLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp only [allSetVars, maxListNat_append, asciiLen]; omega
  | all _ _ ih | ex _ _ ih => simp only [allSetVars, asciiLen]; omega
  | allSet _ _ ih | exSet _ _ ih => simp only [allSetVars, maxListNat, asciiLen]; omega

theorem substTerm_self (x : Nat) (t : Term) : substTerm x (.var x) t = t := by
  induction t with
  | zero => rfl
  | var y =>
      by_cases h : y = x
      · subst h; simp [substTerm]
      · simp [substTerm, beq_false_of_ne h]
  | succ _ ih => simp [substTerm, ih]
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => simp [substTerm, ih1, ih2]

theorem substNNF_self (x : Nat) (f : NNFForm) : substNNF x (.var x) f = f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => simp [substNNF, substTerm_self]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substNNF, ih1, ih2]
  | all y _ ih | ex y _ ih =>
      by_cases h : y = x
      · subst h; simp [substNNF]
      · simp [substNNF, beq_false_of_ne h, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [substNNF, ih]

theorem substSetNNF_self (X : Nat) (f : NNFForm) : substSetNNF X X f = f := by
  induction f with
  | eq _ _ | neq _ _ => rfl
  | mem _ Z | nmem _ Z =>
      by_cases h : Z = X
      · subst h; simp [substSetNNF]
      · simp [substSetNNF, beq_false_of_ne h]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [substSetNNF, ih]
  | allSet Z _ ih | exSet Z _ ih =>
      by_cases h : Z = X
      · subst h; simp [substSetNNF]
      · simp [substSetNNF, beq_false_of_ne h, ih]

theorem freeForTermNNF_self (x : Nat) (f : NNFForm) : freeForTermNNF x (.var x) f = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [freeForTermNNF, ih1, ih2]
  | all y body ih | ex y body ih =>
      by_cases h : y = x
      · subst h; simp [freeForTermNNF]
      · simp [freeForTermNNF, beq_false_of_ne h, termVars, h, ih]
  | allSet _ _ ih | exSet _ _ ih => exact ih

theorem freeForSetNNF_self (X : Nat) (f : NNFForm) : freeForSetNNF X X f = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [freeForSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => exact ih
  | allSet Z body ih | exSet Z body ih =>
      by_cases h : Z = X
      · subst h; simp [freeForSetNNF]
      · simp [freeForSetNNF, beq_false_of_ne h, h, ih]

theorem nnf_substForm (x : Nat) (s : Term) (f : Form) (p : Polarity) :
    nnf (substForm x s f) p = substNNF x s (nnf f p) := by
  induction f generalizing p with
  | eq _ _ | mem _ _ => cases p <;> rfl
  | neg _ ih => exact ih p.flip
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      cases p <;> simp [substForm, nnf, substNNF, ih1, ih2]
  | all y _ ih | ex y _ ih =>
      by_cases h : y = x
      · subst h; cases p <;> simp [substForm, nnf, substNNF]
      · cases p <;> simp [substForm, nnf, substNNF, beq_false_of_ne h, ih]
  | allSet _ _ ih | exSet _ _ ih =>
      cases p <;> simp [substForm, nnf, substNNF, ih]

theorem nnf_substSetForm (X Y : Nat) (f : Form) (p : Polarity) :
    nnf (substSetForm X Y f) p = substSetNNF X Y (nnf f p) := by
  induction f generalizing p with
  | eq _ _ => cases p <;> rfl
  | mem _ _ => cases p <;> rfl
  | neg _ ih => exact ih p.flip
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      cases p <;> simp [substSetForm, nnf, substSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih =>
      cases p <;> simp [substSetForm, nnf, substSetNNF, ih]
  | allSet Z _ ih | exSet Z _ ih =>
      by_cases h : Z = X
      · subst h; cases p <;> simp [substSetForm, nnf, substSetNNF]
      · cases p <;> simp [substSetForm, nnf, substSetNNF, beq_false_of_ne h, ih]

theorem dualNNF_substNNF (x : Nat) (s : Term) (f : NNFForm) :
    dualNNF (substNNF x s f) = substNNF x s (dualNNF f) := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, substNNF, ih1, ih2]
  | all y _ ih | ex y _ ih =>
      by_cases h : y = x
      · subst h; simp [dualNNF, substNNF]
      · simp [dualNNF, substNNF, beq_false_of_ne h, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, substNNF, ih]

theorem dualNNF_substSetNNF (X Y : Nat) (f : NNFForm) :
    dualNNF (substSetNNF X Y f) = substSetNNF X Y (dualNNF f) := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, substSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [dualNNF, substSetNNF, ih]
  | allSet Z _ ih | exSet Z _ ih =>
      by_cases h : Z = X
      · subst h; simp [dualNNF, substSetNNF]
      · simp [dualNNF, substSetNNF, beq_false_of_ne h, ih]

theorem freeForTermNNF_nnf (x : Nat) (s : Term) (f : Form) (p : Polarity) :
    freeForTermNNF x s (nnf f p) = freeForTerm x s f := by
  induction f generalizing p with
  | eq _ _ | mem _ _ => cases p <;> rfl
  | neg _ ih => exact ih p.flip
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      cases p <;> simp [nnf, freeForTermNNF, freeForTerm, ih1, ih2]
  | all y body ih | ex y body ih =>
      cases p <;> simp [nnf, freeForTermNNF, freeForTerm, mem_freeVarsNNF_nnf, ih]
  | allSet _ _ ih | exSet _ _ ih =>
      cases p <;> exact ih _

theorem freeForSetNNF_nnf (X Y : Nat) (f : Form) (p : Polarity) :
    freeForSetNNF X Y (nnf f p) = freeForSet X Y f := by
  induction f generalizing p with
  | eq _ _ | mem _ _ => cases p <;> rfl
  | neg _ ih => exact ih p.flip
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      cases p <;> simp [nnf, freeForSetNNF, freeForSet, ih1, ih2]
  | all _ _ ih | ex _ _ ih =>
      cases p <;> exact ih _
  | allSet Z body ih | exSet Z body ih =>
      cases p <;> simp [nnf, freeForSetNNF, freeForSet, mem_freeSetVarsNNF_nnf, ih]

theorem freeForTermNNF_dual (x : Nat) (s : Term) (f : NNFForm) :
    freeForTermNNF x s (dualNNF f) = freeForTermNNF x s f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, freeForTermNNF, ih1, ih2]
  | all y body ih | ex y body ih =>
      simp [dualNNF, freeForTermNNF, mem_freeVarsNNF_dual, ih]
  | allSet _ _ ih | exSet _ _ ih => exact ih

theorem freeForSetNNF_dual (X Y : Nat) (f : NNFForm) :
    freeForSetNNF X Y (dualNNF f) = freeForSetNNF X Y f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, freeForSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => exact ih
  | allSet Z body ih | exSet Z body ih =>
      simp [dualNNF, freeForSetNNF, mem_freeSetVarsNNF_dual, ih]

theorem isArithmeticNNF_nnf (f : Form) (p : Polarity) :
    isArithmeticNNF (nnf f p) = isArithmetic f := by
  induction f generalizing p with
  | eq _ _ | mem _ _ => cases p <;> rfl
  | neg _ ih => exact ih p.flip
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      cases p <;> simp [nnf, isArithmeticNNF, isArithmetic, ih1, ih2]
  | all _ _ ih | ex _ _ ih => cases p <;> exact ih _
  | allSet _ _ | exSet _ _ => cases p <;> rfl

theorem freeForTermNNF_var_of_not_allVarsNNF {x y : Nat} {f : NNFForm}
    (h : y ∉ allVarsNNF f) : freeForTermNNF x (.var y) f = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp [allVarsNNF] at h
      simp [freeForTermNNF, ih1 h.1, ih2 h.2]
  | all z body ih | ex z body ih =>
      simp [allVarsNNF] at h
      have hzy : z ≠ y := fun heq => h.1 heq.symm
      simp only [freeForTermNNF]
      split
      · rfl
      · simp [termVars, hzy, ih h.2]
  | allSet _ _ ih | exSet _ _ ih => exact ih h

theorem freeForSetNNF_of_not_allSetVarsNNF {X Y : Nat} {f : NNFForm}
    (h : Y ∉ allSetVarsNNF f) : freeForSetNNF X Y f = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp [allSetVarsNNF] at h
      simp [freeForSetNNF, ih1 h.1, ih2 h.2]
  | all _ _ ih | ex _ _ ih => exact ih h
  | allSet Z body ih | exSet Z body ih =>
      simp [allSetVarsNNF] at h
      have hZY : Z ≠ Y := fun heq => h.1 heq.symm
      simp only [freeForSetNNF]
      split
      · rfl
      · simp [hZY, ih h.2]

theorem mem_allSetVarsNNF_substNNF {X x : Nat} {s : Term} {f : NNFForm} :
    X ∈ allSetVarsNNF (substNNF x s f) ↔ X ∈ allSetVarsNNF f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substNNF, allSetVarsNNF, ih1, ih2]
  | all y _ ih | ex y _ ih =>
      by_cases h : y = x
      · subst h; simp [substNNF, allSetVarsNNF]
      · simp [substNNF, beq_false_of_ne h, allSetVarsNNF, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [substNNF, allSetVarsNNF, ih]

theorem mem_freeVarsNNF_substNNF_sub {z x : Nat} {s : Term} {f : NNFForm}
    (h : z ∈ freeVarsNNF (substNNF x s f)) :
    (z ≠ x ∧ z ∈ freeVarsNNF f) ∨ z ∈ termVars s := by
  have hTerm : ∀ t : Term, z ∈ termVars (substTerm x s t) → (z ≠ x ∧ z ∈ termVars t) ∨ z ∈ termVars s := by
    intro t ht
    induction t with
    | zero => cases ht
    | var y =>
        by_cases hyx : y = x
        · subst hyx; simp [substTerm] at ht; exact Or.inr ht
        · simp [substTerm, beq_false_of_ne hyx, termVars] at ht
          subst ht; exact Or.inl ⟨hyx, by simp [termVars]⟩
    | succ _ ih => exact ih ht
    | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
        simp only [substTerm, termVars, List.mem_append] at ht
        rcases ht with h1 | h2
        · rcases ih1 h1 with ⟨hne, hm⟩ | hs
          · exact Or.inl ⟨hne, by simp [termVars, hm]⟩
          · exact Or.inr hs
        · rcases ih2 h2 with ⟨hne, hm⟩ | hs
          · exact Or.inl ⟨hne, by simp [termVars, hm]⟩
          · exact Or.inr hs
  induction f with
  | eq t1 t2 | neq t1 t2 =>
      simp only [substNNF, freeVarsNNF, List.mem_append] at h
      rcases h with h1 | h2
      · rcases hTerm t1 h1 with ⟨hne, hm⟩ | hs
        · exact Or.inl ⟨hne, by simp [freeVarsNNF, hm]⟩
        · exact Or.inr hs
      · rcases hTerm t2 h2 with ⟨hne, hm⟩ | hs
        · exact Or.inl ⟨hne, by simp [freeVarsNNF, hm]⟩
        · exact Or.inr hs
  | mem t _ | nmem t _ => exact hTerm t h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [substNNF, freeVarsNNF, List.mem_append] at h
      rcases h with h1 | h2
      · rcases ih1 h1 with ⟨hne, hm⟩ | hs
        · exact Or.inl ⟨hne, by simp [freeVarsNNF, hm]⟩
        · exact Or.inr hs
      · rcases ih2 h2 with ⟨hne, hm⟩ | hs
        · exact Or.inl ⟨hne, by simp [freeVarsNNF, hm]⟩
        · exact Or.inr hs
  | all y body ih | ex y body ih =>
      by_cases hyx : y = x
      · subst hyx
        simp only [substNNF, beq_self_eq_true, ↓reduceIte, freeVarsNNF, List.mem_filter,
                   bne_iff_ne, ne_eq] at h
        exact Or.inl ⟨h.2, by simp [freeVarsNNF, h]⟩
      · simp only [substNNF, beq_false_of_ne hyx, Bool.false_eq_true, ↓reduceIte,
                   freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq] at h
        rcases ih h.1 with ⟨hne, hm⟩ | hs
        · exact Or.inl ⟨hne, by simp [freeVarsNNF, hm, h.2]⟩
        · exact Or.inr hs
  | allSet _ _ ih | exSet _ _ ih => exact ih h

theorem mem_freeSetVarsNNF_substSetNNF_sub {Z X Y : Nat} {f : NNFForm}
    (h : Z ∈ freeSetVarsNNF (substSetNNF X Y f)) :
    (Z ≠ X ∧ Z ∈ freeSetVarsNNF f) ∨ Z = Y := by
  induction f with
  | eq _ _ | neq _ _ => cases h
  | mem _ W | nmem _ W =>
      by_cases hWX : W = X
      · subst hWX; simp [substSetNNF, freeSetVarsNNF] at h; exact Or.inr h
      · simp [substSetNNF, beq_false_of_ne hWX, freeSetVarsNNF] at h
        subst h; exact Or.inl ⟨hWX, by simp [freeSetVarsNNF]⟩
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [substSetNNF, freeSetVarsNNF, List.mem_append] at h
      rcases h with h1 | h2
      · rcases ih1 h1 with ⟨hne, hm⟩ | hY
        · exact Or.inl ⟨hne, by simp [freeSetVarsNNF, hm]⟩
        · exact Or.inr hY
      · rcases ih2 h2 with ⟨hne, hm⟩ | hY
        · exact Or.inl ⟨hne, by simp [freeSetVarsNNF, hm]⟩
        · exact Or.inr hY
  | all _ _ ih | ex _ _ ih => exact ih h
  | allSet W body ih | exSet W body ih =>
      by_cases hWX : W = X
      · subst hWX
        simp only [substSetNNF, beq_self_eq_true, ↓reduceIte, freeSetVarsNNF, List.mem_filter,
                   bne_iff_ne, ne_eq] at h
        exact Or.inl ⟨h.2, by simp [freeSetVarsNNF, h]⟩
      · simp only [substSetNNF, beq_false_of_ne hWX, Bool.false_eq_true, ↓reduceIte,
                   freeSetVarsNNF, List.mem_filter, bne_iff_ne, ne_eq] at h
        rcases ih h.1 with ⟨hne, hm⟩ | hY
        · exact Or.inl ⟨hne, by simp [freeSetVarsNNF, hm, h.2]⟩
        · exact Or.inr hY

theorem mem_freeSetVarsNNF_substNNF {Z x : Nat} {s : Term} {f : NNFForm} :
    Z ∈ freeSetVarsNNF (substNNF x s f) ↔ Z ∈ freeSetVarsNNF f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substNNF, freeSetVarsNNF, ih1, ih2]
  | all y _ ih | ex y _ ih =>
      by_cases h : y = x
      · subst h; simp [substNNF, freeSetVarsNNF]
      · simp [substNNF, beq_false_of_ne h, freeSetVarsNNF, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [substNNF, freeSetVarsNNF, ih]

theorem mem_freeVarsNNF_substSetNNF {z X Y : Nat} {f : NNFForm} :
    z ∈ freeVarsNNF (substSetNNF X Y f) ↔ z ∈ freeVarsNNF f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substSetNNF, freeVarsNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [substSetNNF, freeVarsNNF, ih]
  | allSet Z _ ih | exSet Z _ ih =>
      by_cases h : Z = X
      · subst h; simp [substSetNNF, freeVarsNNF]
      · simp [substSetNNF, beq_false_of_ne h, freeVarsNNF, ih]

theorem substTerm_substTerm_fresh {x z : Nat} {s t : Term} (hz : z ∉ termVars t) :
    substTerm z s (substTerm x (.var z) t) = substTerm x s t := by
  induction t with
  | zero => rfl
  | var y =>
      simp only [termVars, List.mem_singleton] at hz
      by_cases hyx : y = x
      · subst hyx; simp [substTerm]
      · have hzy : y ≠ z := fun h => hz h.symm
        simp [substTerm, beq_false_of_ne hyx, beq_false_of_ne hzy]
  | succ _ ih => simp [substTerm, ih hz]
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
      simp only [termVars, List.mem_append, not_or] at hz
      simp [substTerm, ih1 hz.1, ih2 hz.2]

theorem substNNF_substNNF_fresh {x y : Nat} {s : Term} {f : NNFForm} (hy : y ∉ allVarsNNF f) :
    substNNF y s (substNNF x (.var y) f) = substNNF x s f := by
  induction f with
  | eq t1 t2 | neq t1 t2 =>
      simp only [allVarsNNF, List.mem_append, not_or] at hy
      simp [substNNF, substTerm_substTerm_fresh hy.1, substTerm_substTerm_fresh hy.2]
  | mem t _ | nmem t _ =>
      simp [substNNF, substTerm_substTerm_fresh hy]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [allVarsNNF, List.mem_append, not_or] at hy
      simp [substNNF, ih1 hy.1, ih2 hy.2]
  | all z body ih | ex z body ih =>
      simp only [allVarsNNF, List.mem_cons, not_or] at hy
      have hzy : z ≠ y := fun h => hy.1 h.symm
      by_cases hzx : z = x
      · subst hzx
        simp only [substNNF, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hzy,
                   Bool.false_eq_true]
        congr 1
        exact substNNF_of_not_mem (fun hm => hy.2 (freeVarsNNF_subset_allVarsNNF hm))
      · simp [substNNF, beq_false_of_ne hzx, beq_false_of_ne hzy, ih hy.2]
  | allSet _ _ ih | exSet _ _ ih => simp [substNNF, ih hy]

theorem substNNF_substSetNNF_comm {x X Y : Nat} {s : Term} {f : NNFForm} :
    substNNF x s (substSetNNF X Y f) = substSetNNF X Y (substNNF x s f) := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substNNF, substSetNNF, ih1, ih2]
  | all y _ ih | ex y _ ih =>
      by_cases h : y = x
      · subst h; simp [substNNF, substSetNNF]
      · simp [substNNF, substSetNNF, beq_false_of_ne h, ih]
  | allSet Z _ ih | exSet Z _ ih =>
      by_cases h : Z = X
      · subst h; simp [substNNF, substSetNNF]
      · simp [substNNF, substSetNNF, beq_false_of_ne h, ih]

theorem substTerm_comm_var {x y a j : Nat} {t : Term} (hxy : x ≠ y) (hay : a ≠ y) (hjx : j ≠ x) :
    substTerm y (.var j) (substTerm x (.var a) t) =
    substTerm x (.var a) (substTerm y (.var j) t) := by
  induction t with
  | zero => rfl
  | var z =>
      by_cases hzx : z = x
      · subst hzx
        simp [substTerm, beq_false_of_ne hxy, beq_false_of_ne hay]
      · by_cases hzy : z = y
        · subst hzy
          simp [substTerm, beq_false_of_ne (Ne.symm hxy), beq_false_of_ne hjx]
        · simp [substTerm, beq_false_of_ne hzx, beq_false_of_ne hzy]
  | succ _ ih => simp [substTerm, ih]
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => simp [substTerm, ih1, ih2]

/-! ### Binder-Shadowing Preservation (`noShadowingNNF`) -/

theorem noShadowingNNF_mono {ns1 ns2 ss1 ss2 : List Nat} {f : NNFForm}
    (hns : ∀ x ∈ ns2, x ∈ ns1) (hss : ∀ X ∈ ss2, X ∈ ss1)
    (h : noShadowingNNF ns1 ss1 f = true) :
    noShadowingNNF ns2 ss2 f = true := by
  induction f generalizing ns1 ns2 ss1 ss2 with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [noShadowingNNF, Bool.and_eq_true] at h ⊢
      exact ⟨ih1 hns hss h.1, ih2 hns hss h.2⟩
  | all x body ih | ex x body ih =>
      simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
      refine ⟨fun hm => h.1 (hns x hm), ih (fun z hz => ?_) hss h.2⟩
      rcases List.mem_cons.mp hz with rfl | htl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (hns z htl)
  | allSet X body ih | exSet X body ih =>
      simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
      refine ⟨fun hm => h.1 (hss X hm), ih hns (fun Z hZ => ?_) h.2⟩
      rcases List.mem_cons.mp hZ with rfl | htl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem X (hss Z htl)

theorem noShadowingNNF_dual (ns ss : List Nat) (f : NNFForm) :
    noShadowingNNF ns ss (dualNNF f) = noShadowingNNF ns ss f := by
  induction f generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, noShadowingNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, noShadowingNNF, ih]

theorem noShadowingNNF_substNNF (ns ss : List Nat) (x : Nat) (s : Term) (f : NNFForm) :
    noShadowingNNF ns ss (substNNF x s f) = noShadowingNNF ns ss f := by
  induction f generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substNNF, noShadowingNNF, ih1, ih2]
  | all y _ ih | ex y _ ih =>
      by_cases h : y = x
      · subst h; simp [substNNF, noShadowingNNF]
      · simp [substNNF, beq_false_of_ne h, noShadowingNNF, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [substNNF, noShadowingNNF, ih]

theorem noShadowingNNF_substSetNNF (ns ss : List Nat) (X Y : Nat) (f : NNFForm) :
    noShadowingNNF ns ss (substSetNNF X Y f) = noShadowingNNF ns ss f := by
  induction f generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substSetNNF, noShadowingNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [substSetNNF, noShadowingNNF, ih]
  | allSet Z _ ih | exSet Z _ ih =>
      by_cases h : Z = X
      · subst h; simp [substSetNNF, noShadowingNNF]
      · simp [substSetNNF, beq_false_of_ne h, noShadowingNNF, ih]

theorem noShadowingNNF_of_all {x : Nat} {body : NNFForm}
    (h : noShadowingNNF [] [] (.all x body) = true) :
    noShadowingNNF [] [] body = true := by
  simp only [noShadowingNNF, Bool.and_eq_true] at h
  exact noShadowingNNF_mono (fun _ hm => by cases hm) (fun _ hm => by cases hm) h.2

theorem noShadowingNNF_of_ex {x : Nat} {body : NNFForm}
    (h : noShadowingNNF [] [] (.ex x body) = true) :
    noShadowingNNF [] [] body = true := by
  simp only [noShadowingNNF, Bool.and_eq_true] at h
  exact noShadowingNNF_mono (fun _ hm => by cases hm) (fun _ hm => by cases hm) h.2

theorem noShadowingNNF_of_allSet {X : Nat} {body : NNFForm}
    (h : noShadowingNNF [] [] (.allSet X body) = true) :
    noShadowingNNF [] [] body = true := by
  simp only [noShadowingNNF, Bool.and_eq_true] at h
  exact noShadowingNNF_mono (fun _ hm => by cases hm) (fun _ hm => by cases hm) h.2

theorem noShadowingNNF_of_exSet {X : Nat} {body : NNFForm}
    (h : noShadowingNNF [] [] (.exSet X body) = true) :
    noShadowingNNF [] [] body = true := by
  simp only [noShadowingNNF, Bool.and_eq_true] at h
  exact noShadowingNNF_mono (fun _ hm => by cases hm) (fun _ hm => by cases hm) h.2

theorem noShadowingNNF_wrap_num {x : Nat} {body : NNFForm}
    (hfresh : x ∉ allVarsNNF body) (hns : noShadowingNNF [] [] body = true) :
    noShadowingNNF [] [] (.all x body) = true ∧ noShadowingNNF [] [] (.ex x body) = true := by
  have haux : ∀ (ns ss : List Nat) (f : NNFForm),
      x ∉ allVarsNNF f → noShadowingNNF ns ss f = true →
      noShadowingNNF (x :: ns) ss f = true := by
    intro ns ss f
    induction f generalizing ns ss with
    | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => intro _ _; rfl
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
        intro hf hn
        simp only [allVarsNNF, List.mem_append, not_or] at hf
        simp only [noShadowingNNF, Bool.and_eq_true] at hn ⊢
        exact ⟨ih1 ns ss hf.1 hn.1, ih2 ns ss hf.2 hn.2⟩
    | all y b ih | ex y b ih =>
        intro hf hn
        simp only [allVarsNNF, List.mem_cons, not_or] at hf
        simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hn ⊢
        refine ⟨?_, ?_⟩
        · intro hm
          rcases List.mem_cons.mp hm with heq | htl
          · exact hf.1 heq.symm
          · exact hn.1 htl
        · have h1 := ih (y :: ns) ss hf.2 hn.2
          exact noShadowingNNF_mono (fun z hz => by
            simp only [List.mem_cons] at hz ⊢
            rcases hz with rfl | rfl | htl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htl)) (fun _ h => h) h1
    | allSet Y b ih | exSet Y b ih =>
        intro hf hn
        simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hn ⊢
        exact ⟨hn.1, ih ns (Y :: ss) hf hn.2⟩
  have hb := haux [] [] body hfresh hns
  exact ⟨by simp [noShadowingNNF, hb], by simp [noShadowingNNF, hb]⟩

theorem noShadowingNNF_wrap_set {X : Nat} {body : NNFForm}
    (hfresh : X ∉ allSetVarsNNF body) (hns : noShadowingNNF [] [] body = true) :
    noShadowingNNF [] [] (.allSet X body) = true ∧ noShadowingNNF [] [] (.exSet X body) = true := by
  have haux : ∀ (ns ss : List Nat) (f : NNFForm),
      X ∉ allSetVarsNNF f → noShadowingNNF ns ss f = true →
      noShadowingNNF ns (X :: ss) f = true := by
    intro ns ss f
    induction f generalizing ns ss with
    | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => intro _ _; rfl
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
        intro hf hn
        simp only [allSetVarsNNF, List.mem_append, not_or] at hf
        simp only [noShadowingNNF, Bool.and_eq_true] at hn ⊢
        exact ⟨ih1 ns ss hf.1 hn.1, ih2 ns ss hf.2 hn.2⟩
    | all y b ih | ex y b ih =>
        intro hf hn
        simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hn ⊢
        exact ⟨hn.1, ih (y :: ns) ss hf hn.2⟩
    | allSet Y b ih | exSet Y b ih =>
        intro hf hn
        simp only [allSetVarsNNF, List.mem_cons, not_or] at hf
        simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hn ⊢
        refine ⟨?_, ?_⟩
        · intro hm
          rcases List.mem_cons.mp hm with heq | htl
          · exact hf.1 heq.symm
          · exact hn.1 htl
        · have h1 := ih ns (Y :: ss) hf.2 hn.2
          exact noShadowingNNF_mono (fun _ h => h) (fun Z hZ => by
            simp only [List.mem_cons] at hZ ⊢
            rcases hZ with rfl | rfl | htl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htl)) h1
  have hb := haux [] [] body hfresh hns
  exact ⟨by simp [noShadowingNNF, hb], by simp [noShadowingNNF, hb]⟩

theorem noShadowSeq_cons_iff {a : NNFForm} {Γ : List NNFForm} :
    noShadowSeq (a :: Γ) ↔ noShadowingNNF [] [] a = true ∧ noShadowSeq Γ := by
  simp [noShadowSeq]

/-! ## Section 2: Constructive Weakening & One-Sided Tait Identity (`rwWeaken`, `rwIdentity`) -/

/-- Structural weakening, exchange, and contraction admissibility on `RWProof`. -/
def rwWeaken {Γ Δ : List NNFForm} (hsub : ∀ a ∈ Γ, a ∈ Δ) (p : RWProof Γ) : RWProof Δ :=
  RWProof.wk hsub p

theorem rwWeaken_rwLen {Γ Δ : List NNFForm} (hsub : ∀ a ∈ Γ, a ∈ Δ) (p : RWProof Γ) :
    rwLen (rwWeaken hsub p) = rwLen p := rfl

theorem rwWeaken_checkDomain {Γ Δ : List NNFForm} (hsub : ∀ a ∈ Γ, a ∈ Δ) {p : RWProof Γ}
    (hΔ : noShadowSeq Δ) (hp : checkDomain p) : checkDomain (rwWeaken hsub p) :=
  ⟨hΔ, hp⟩

/-- Derive `a ∨ b :: side` from `a :: b :: side` via `Or0` + `Or1` (matching `tree3_rw_bar.join_or`). -/
def rwJoinOr (side : List NNFForm) (a b : NNFForm) (p : RWProof (a :: b :: side)) :
    RWProof (.or a b :: side) :=
  let p1 : RWProof (.or a b :: b :: side) := RWProof.or0 (b :: side) a b p
  let p2 : RWProof (b :: .or a b :: side) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons] at hg ⊢
      rcases hg with rfl | rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)) p1
  let p3 : RWProof (.or a b :: .or a b :: side) := RWProof.or1 (.or a b :: side) a b p2
  rwWeaken (fun g hg => by
    simp only [List.mem_cons] at hg ⊢
    rcases hg with rfl | rfl | h
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr h) p3

theorem rwJoinOr_checkDomain {side : List NNFForm} {a b : NNFForm}
    {p : RWProof (a :: b :: side)}
    (hside : noShadowSeq (.or a b :: side)) (hp : checkDomain p) :
    checkDomain (rwJoinOr side a b p) := by
  have hOr : noShadowingNNF [] [] (.or a b) = true := hside _ (List.mem_cons_self ..)
  have hS : noShadowSeq side := fun q hq => hside q (List.mem_cons_of_mem _ hq)
  simp only [noShadowingNNF, Bool.and_eq_true] at hOr
  have hb : noShadowingNNF [] [] b = true := hOr.2
  have hOr' : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, hOr]
  refine ⟨hside, ?_, ?_, ?_, hp⟩
  · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
    · exact hOr'
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hOr'
      · exact hS q hq
  · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
    · exact hb
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hOr'
      · exact hS q hq
  · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
    · exact hOr'
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hb
      · exact hS q hq

theorem rwJoinOr_rwLen_le (side : List NNFForm) (a b : NNFForm) (p : RWProof (a :: b :: side)) :
    rwLen (rwJoinOr side a b p) ≤ 8 * nnfLen (.or a b) + 4 * seqWidth side + 28 + rwLen p := by
  unfold rwJoinOr rwWeaken
  simp only [rwLen, groupWidth_singleton]
  have h1 := seqWidth_cons_le b side
  have h2 := seqWidth_cons_le (.or a b) (b :: side)
  have h3 := seqWidth_cons_le (.or a b) side
  have h4 := seqWidth_cons_le (.or a b) (.or a b :: side)
  have hb : nnfLen b ≤ nnfLen (.or a b) := by simp [nnfLen]
  have hlen3 : "Or0".length = 3 := rfl
  have hlen3' : "Or1".length = 3 := rfl
  omega

/-- Zero-`rwLen`, zero-`Eq.rec` head-formula rewrite via `rwWeaken`. -/
def rwSubstHead {a b : NNFForm} {side : List NNFForm} (h : a = b) (p : RWProof (a :: side)) :
    RWProof (b :: side) :=
  rwWeaken (fun g hg => by subst h; exact hg) p

theorem rwSubstHead_rwLen {a b : NNFForm} {side : List NNFForm} (h : a = b) (p : RWProof (a :: side)) :
    rwLen (rwSubstHead h p) = rwLen p := rfl

private theorem swap2_mem {α : Type} {a b : α} :
    ∀ g ∈ [a, b], g ∈ [b, a] := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
  rcases hg with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Constructive one-sided Tait identity lemma (`tree3_rw_bar.identity`):
    for EVERY `f : NNFForm`, constructs `RWProof [dualNNF f, f]`. -/
def rwIdentity : (f : NNFForm) → RWProof [dualNNF f, f]
  | .eq t1 t2 =>
      rwWeaken swap2_mem (RWProof.ax1 [] (.eq t1 t2) rfl)
  | .neq t1 t2 =>
      RWProof.ax1 [] (.eq t1 t2) rfl
  | .mem t X =>
      rwWeaken swap2_mem (RWProof.ax1 [] (.mem t X) rfl)
  | .nmem t X =>
      RWProof.ax1 [] (.mem t X) rfl
  | .and a b =>
      let da := RWProof.or0 [a] (dualNNF a) (dualNNF b) (rwIdentity a)
      let da' := rwWeaken swap2_mem da
      let db := RWProof.or1 [b] (dualNNF a) (dualNNF b) (rwIdentity b)
      let db' := rwWeaken swap2_mem db
      let both := RWProof.and [.or (dualNNF a) (dualNNF b)] a b da' db'
      rwWeaken swap2_mem both
  | .or a b =>
      let da := rwWeaken swap2_mem (rwIdentity a)
      let da1 := RWProof.or0 [dualNNF a] a b da
      let da' := rwWeaken swap2_mem da1
      let db := rwWeaken swap2_mem (rwIdentity b)
      let db1 := RWProof.or1 [dualNNF b] a b db
      let db' := rwWeaken swap2_mem db1
      RWProof.and [.or a b] (dualNNF a) (dualNNF b) da' db'
  | .all x body =>
      let p0 := rwSubstHead (substNNF_self x (dualNNF body)).symm (rwIdentity body)
      let p1 := RWProof.exNum [body] x (dualNNF body) (.var x) (freeForTermNNF_self x _) p0
      let p2 := rwSubstHead (substNNF_self x body).symm (rwWeaken swap2_mem p1)
      let p3 := RWProof.allNum [.ex x (dualNNF body)] x body x (freeForTermNNF_self x _)
          (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; simp [freeVarsNNF])
          (by simp [freeVarsNNF]) p2
      rwWeaken swap2_mem p3
  | .ex x body =>
      let p0 := rwSubstHead (substNNF_self x body).symm (rwWeaken swap2_mem (rwIdentity body))
      let p1 := RWProof.exNum [dualNNF body] x body (.var x) (freeForTermNNF_self x _) p0
      let p2 := rwSubstHead (substNNF_self x (dualNNF body)).symm (rwWeaken swap2_mem p1)
      RWProof.allNum [.ex x body] x (dualNNF body) x (freeForTermNNF_self x _)
        (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; simp [freeVarsNNF])
        (by simp [freeVarsNNF]) p2
  | .allSet X body =>
      let p0 := rwSubstHead (substSetNNF_self X (dualNNF body)).symm (rwIdentity body)
      let p1 := RWProof.exSet [body] X (dualNNF body) X (freeForSetNNF_self X _) p0
      let p2 := rwSubstHead (substSetNNF_self X body).symm (rwWeaken swap2_mem p1)
      let p3 := RWProof.allSet [.exSet X (dualNNF body)] X body X (freeForSetNNF_self X _)
          (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; simp [freeSetVarsNNF])
          (by simp [freeSetVarsNNF]) p2
      rwWeaken swap2_mem p3
  | .exSet X body =>
      let p0 := rwSubstHead (substSetNNF_self X body).symm (rwWeaken swap2_mem (rwIdentity body))
      let p1 := RWProof.exSet [dualNNF body] X body X (freeForSetNNF_self X _) p0
      let p2 := rwSubstHead (substSetNNF_self X (dualNNF body)).symm (rwWeaken swap2_mem p1)
      RWProof.allSet [.exSet X body] X (dualNNF body) X (freeForSetNNF_self X _)
        (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; simp [freeSetVarsNNF])
        (by simp [freeSetVarsNNF]) p2

theorem rwIdentity_checkDomain (f : NNFForm) (hns : noShadowingNNF [] [] f = true) :
    checkDomain (rwIdentity f) := by
  have hd : noShadowingNNF [] [] (dualNNF f) = true := by rw [noShadowingNNF_dual]; exact hns
  induction f with
  | eq t1 t2 | neq t1 t2 | mem t X | nmem t X =>
      simp [rwIdentity, rwWeaken, checkDomain, noShadowSeq, noShadowingNNF, dualNNF]
  | and a b iha ihb =>
      simp only [noShadowingNNF, Bool.and_eq_true] at hns
      rcases hns with ⟨ha, hb⟩
      have hda : noShadowingNNF [] [] (dualNNF a) = true := by rw [noShadowingNNF_dual]; exact ha
      have hdb : noShadowingNNF [] [] (dualNNF b) = true := by rw [noShadowingNNF_dual]; exact hb
      have hOr : noShadowingNNF [] [] (.or (dualNNF a) (dualNNF b)) = true := by
        simp [noShadowingNNF, hda, hdb]
      have hAnd : noShadowingNNF [] [] (.and a b) = true := by
        simp [noShadowingNNF, ha, hb]
      refine ⟨?_, ?_, ⟨?_, ?_, iha ha hda⟩, ⟨?_, ?_, ihb hb hdb⟩⟩
      all_goals (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> assumption)
  | or a b iha ihb =>
      simp only [noShadowingNNF, Bool.and_eq_true] at hns
      rcases hns with ⟨ha, hb⟩
      have hda : noShadowingNNF [] [] (dualNNF a) = true := by rw [noShadowingNNF_dual]; exact ha
      have hdb : noShadowingNNF [] [] (dualNNF b) = true := by rw [noShadowingNNF_dual]; exact hb
      have hOr : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
      have hAnd : noShadowingNNF [] [] (.and (dualNNF a) (dualNNF b)) = true := by
        simp [noShadowingNNF, hda, hdb]
      refine ⟨?_, ⟨?_, ?_, ?_, iha ha hda⟩, ⟨?_, ?_, ?_, ihb hb hdb⟩⟩
      all_goals (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> assumption)
  | all x body ih =>
      have hb := noShadowingNNF_of_all hns
      have hdb : noShadowingNNF [] [] (dualNNF body) = true := by rw [noShadowingNNF_dual]; exact hb
      unfold rwIdentity rwWeaken rwSubstHead
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ih hb hdb⟩
      all_goals (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq;
                 rcases hq with rfl | rfl <;> (try simp only [noShadowingNNF_substNNF]) <;> assumption)
  | ex x body ih =>
      have hb := noShadowingNNF_of_ex hns
      have hdb : noShadowingNNF [] [] (dualNNF body) = true := by rw [noShadowingNNF_dual]; exact hb
      unfold rwIdentity rwWeaken rwSubstHead
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ih hb hdb⟩
      all_goals (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq;
                 rcases hq with rfl | rfl <;> (try simp only [noShadowingNNF_substNNF]) <;> assumption)
  | allSet X body ih =>
      have hb := noShadowingNNF_of_allSet hns
      have hdb : noShadowingNNF [] [] (dualNNF body) = true := by rw [noShadowingNNF_dual]; exact hb
      unfold rwIdentity rwWeaken rwSubstHead
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ih hb hdb⟩
      all_goals (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq;
                 rcases hq with rfl | rfl <;> (try simp only [noShadowingNNF_substSetNNF]) <;> assumption)
  | exSet X body ih =>
      have hb := noShadowingNNF_of_exSet hns
      have hdb : noShadowingNNF [] [] (dualNNF body) = true := by rw [noShadowingNNF_dual]; exact hb
      unfold rwIdentity rwWeaken rwSubstHead
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ih hb hdb⟩
      all_goals (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq;
                 rcases hq with rfl | rfl <;> (try simp only [noShadowingNNF_substSetNNF]) <;> assumption)

private theorem add_sq_nat (u v : Nat) : (u + v) ^ 2 = u ^ 2 + 2 * (u * v) + v ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm v u]
  omega

private theorem sq_ge_lin (n : Nat) (h : 3 ≤ n) : 5 * n ≤ (n + 2) ^ 2 := by
  have h1 : 5 * (n + 2) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul_right (n + 2) (by omega)
  rw [Nat.pow_two]; omega

private theorem sq_bin_step {a b : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    (a + 2) ^ 2 + (b + 2) ^ 2 + 2 * (a + b + 3) ≤ (1 + a + b + 2) ^ 2 := by
  have h6 : 1 + a + b + 2 = (a + 2) + (b + 1) := by omega
  have h2 := add_sq_nat (a + 2) (b + 1)
  have h3 : (a + 2) * 4 ≤ (a + 2) * (b + 1) := Nat.mul_le_mul_left (a + 2) (by omega)
  have h4 : 5 * (b + 1) ≤ (a + 2) * (b + 1) := Nat.mul_le_mul_right (b + 1) (by omega)
  have h5 : (b + 2) ^ 2 = (b + 1) ^ 2 + 2 * b + 3 := by
    have := add_sq_nat (b + 1) 1
    have h7 : b + 2 = (b + 1) + 1 := by omega
    rw [h7, this]; omega
  rw [h6, h2, h5]
  omega

private theorem sq_quant_step {b x : Nat} (hb : 3 ≤ b) :
    (b + 2) ^ 2 + 2 * (b + x + 3) ≤ (1 + (x + 2) + b + 2) ^ 2 := by
  have h1 : 1 + (x + 2) + b + 2 = (b + 2) + (x + 3) := by omega
  have h2 := add_sq_nat (b + 2) (x + 3)
  have h3 : (b + 2) * 3 ≤ (b + 2) * (x + 3) := Nat.mul_le_mul_left (b + 2) (by omega)
  have h4 : 5 * (x + 3) ≤ (b + 2) * (x + 3) := Nat.mul_le_mul_right (x + 3) (by omega)
  rw [h1, h2]
  omega

/-- Exact quadratic ASCII length bound for `rwIdentity f`:
    `rwLen (rwIdentity f) ≤ 24 * (nnfLen f + 2) ^ 2`. -/
theorem rwIdentity_rwLen_le (f : NNFForm) :
    rwLen (rwIdentity f) ≤ 24 * (nnfLen f + 2) ^ 2 := by
  induction f with
  | eq t1 t2 =>
      have hpos := nnfLen_pos (.eq t1 t2)
      have hsq := sq_ge_lin (nnfLen (.eq t1 t2)) hpos
      simp only [rwIdentity, rwWeaken, rwLen, seqWidth, groupWidth_eq, List.map, List.length,
                 listSum, dualNNF, nnfLen] at hpos hsq ⊢
      have hax : "Ax1".length = 3 := rfl
      omega
  | neq t1 t2 =>
      have hpos := nnfLen_pos (.neq t1 t2)
      have hsq := sq_ge_lin (nnfLen (.neq t1 t2)) hpos
      simp only [rwIdentity, rwLen, seqWidth, groupWidth_eq, List.map, List.length,
                 listSum, dualNNF, nnfLen] at hpos hsq ⊢
      have hax : "Ax1".length = 3 := rfl
      omega
  | mem t X =>
      have hpos := nnfLen_pos (.mem t X)
      have hsq := sq_ge_lin (nnfLen (.mem t X)) hpos
      simp only [rwIdentity, rwWeaken, rwLen, seqWidth, groupWidth_eq, List.map, List.length,
                 listSum, dualNNF, nnfLen] at hpos hsq ⊢
      have hax : "Ax1".length = 3 := rfl
      omega
  | nmem t X =>
      have hpos := nnfLen_pos (.nmem t X)
      have hsq := sq_ge_lin (nnfLen (.nmem t X)) hpos
      simp only [rwIdentity, rwLen, seqWidth, groupWidth_eq, List.map, List.length,
                 listSum, dualNNF, nnfLen] at hpos hsq ⊢
      have hax : "Ax1".length = 3 := rfl
      omega
  | and a b iha ihb =>
      have ha := nnfLen_pos a; have hb := nnfLen_pos b
      have hda := nnfLen_dual_le a; have hdb := nnfLen_dual_le b
      have hstep := sq_bin_step ha hb
      unfold rwIdentity
      simp only [rwLen, rwWeaken_rwLen, seqWidth, groupWidth_eq, List.map, List.length, listSum, nnfLen]
      have h1 : "And".length = 3 := rfl
      have h2 : "Or0".length = 3 := rfl
      have h3 : "Or1".length = 3 := rfl
      omega
  | or a b iha ihb =>
      have ha := nnfLen_pos a; have hb := nnfLen_pos b
      have hda := nnfLen_dual_le a; have hdb := nnfLen_dual_le b
      have hstep := sq_bin_step ha hb
      unfold rwIdentity
      simp only [rwLen, rwWeaken_rwLen, seqWidth, groupWidth_eq, List.map, List.length, listSum, nnfLen]
      have h1 : "And".length = 3 := rfl
      have h2 : "Or0".length = 3 := rfl
      have h3 : "Or1".length = 3 := rfl
      omega
  | all x body ih =>
      have hb := nnfLen_pos body
      have hdb := nnfLen_dual_le body
      have hstep := sq_quant_step (x := x) hb
      unfold rwIdentity
      simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, seqWidth, groupWidth_eq,
                 List.map, List.length, listSum, nnfLen, termLen]
      have h1 : "All".length = 3 := rfl
      have h2 : "Exists".length = 6 := rfl
      omega
  | ex x body ih =>
      have hb := nnfLen_pos body
      have hdb := nnfLen_dual_le body
      have hstep := sq_quant_step (x := x) hb
      unfold rwIdentity
      simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, seqWidth, groupWidth_eq,
                 List.map, List.length, listSum, nnfLen, termLen]
      have h1 : "All".length = 3 := rfl
      have h2 : "Exists".length = 6 := rfl
      omega
  | allSet X body ih =>
      have hb := nnfLen_pos body
      have hdb := nnfLen_dual_le body
      have hstep := sq_quant_step (x := X) hb
      unfold rwIdentity
      simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, seqWidth, groupWidth_eq,
                 List.map, List.length, listSum, nnfLen]
      have h1 : "All".length = 3 := rfl
      have h2 : "Exists".length = 6 := rfl
      omega
  | exSet X body ih =>
      have hb := nnfLen_pos body
      have hdb := nnfLen_dual_le body
      have hstep := sq_quant_step (x := X) hb
      unfold rwIdentity
      simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, seqWidth, groupWidth_eq,
                 List.map, List.length, listSum, nnfLen]
      have h1 : "All".length = 3 := rfl
      have h2 : "Exists".length = 6 := rfl
      omega

/-! ## Section 3: Derived RWProof Builders (`rwLeibniz`, `rwDeriveInd`, `rwDeriveBarNatPi11`) -/

theorem substTerm_len_le (x : Nat) (s t : Term) :
    termLen (substTerm x s t) ≤ termLen t * termLen s := by
  have hs := termLen_pos s
  induction t with
  | zero => simp [substTerm, termLen]; omega
  | var y =>
      by_cases h : y = x
      · subst h
        simp only [substTerm, beq_self_eq_true, ↓reduceIte, termLen]
        have h1 : 1 * termLen s ≤ (y + 2) * termLen s := Nat.mul_le_mul_right (termLen s) (by omega)
        omega
      · simp only [substTerm, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, termLen]
        have h1 : (y + 2) * 1 ≤ (y + 2) * termLen s := Nat.mul_le_mul_left (y + 2) hs
        omega
  | succ t ih =>
      simp only [substTerm, termLen]
      have h1 : (1 + termLen t) * termLen s = termLen s + termLen t * termLen s := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  | add a b iha ihb =>
      simp only [substTerm, termLen]
      have h1 : (1 + termLen a + termLen b) * termLen s =
          termLen s + termLen a * termLen s + termLen b * termLen s := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | mul a b iha ihb =>
      simp only [substTerm, termLen]
      have h1 : (1 + termLen a + termLen b) * termLen s =
          termLen s + termLen a * termLen s + termLen b * termLen s := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

theorem substNNF_len_le (x : Nat) (s : Term) (f : NNFForm) :
    nnfLen (substNNF x s f) ≤ nnfLen f * termLen s := by
  have hs := termLen_pos s
  induction f with
  | eq a b | neq a b =>
      have ha := substTerm_len_le x s a
      have hb := substTerm_len_le x s b
      simp only [substNNF, nnfLen]
      have h1 : (1 + termLen a + termLen b) * termLen s =
          termLen s + termLen a * termLen s + termLen b * termLen s := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have h2 : (2 + termLen a + termLen b) * termLen s =
          2 * termLen s + termLen a * termLen s + termLen b * termLen s := by
        rw [Nat.add_mul, Nat.add_mul]
      omega
  | mem t X | nmem t X =>
      have ht := substTerm_len_le x s t
      simp only [substNNF, nnfLen]
      have h1 : (1 + termLen t + (X + 2)) * termLen s =
          termLen s + termLen t * termLen s + (X + 2) * termLen s := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have h2 : (2 + termLen t + (X + 2)) * termLen s =
          2 * termLen s + termLen t * termLen s + (X + 2) * termLen s := by
        rw [Nat.add_mul, Nat.add_mul]
      have hX : (X + 2) * 1 ≤ (X + 2) * termLen s := Nat.mul_le_mul_left (X + 2) hs
      omega
  | and a b iha ihb | or a b iha ihb =>
      simp only [substNNF, nnfLen]
      have h1 : (1 + nnfLen a + nnfLen b) * termLen s =
          termLen s + nnfLen a * termLen s + nnfLen b * termLen s := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | all y body ih | ex y body ih =>
      by_cases h : y = x
      · subst h
        simp only [substNNF, beq_self_eq_true, ↓reduceIte]
        have h1 := Nat.mul_le_mul_left (nnfLen (.all y body)) hs
        have h2 := Nat.mul_le_mul_left (nnfLen (.ex y body)) hs
        omega
      · simp only [substNNF, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, nnfLen]
        have h1 : (1 + (y + 2) + nnfLen body) * termLen s =
            termLen s + (y + 2) * termLen s + nnfLen body * termLen s := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have hy : (y + 2) * 1 ≤ (y + 2) * termLen s := Nat.mul_le_mul_left (y + 2) hs
        omega
  | allSet X body ih | exSet X body ih =>
      simp only [substNNF, nnfLen]
      have h1 : (1 + (X + 2) + nnfLen body) * termLen s =
          termLen s + (X + 2) * termLen s + nnfLen body * termLen s := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hX : (X + 2) * 1 ≤ (X + 2) * termLen s := Nat.mul_le_mul_left (X + 2) hs
      omega

theorem substTerm_var_len_le (x y : Nat) (t : Term) :
    termLen (substTerm x (.var y) t) ≤ termLen t * (y + 2) :=
  substTerm_len_le x (.var y) t

theorem substSetNNF_len_le (X Y : Nat) (f : NNFForm) :
    nnfLen (substSetNNF X Y f) ≤ nnfLen f * (Y + 2) := by
  induction f with
  | eq t1 t2 =>
      have h1 := Nat.mul_le_mul_left (nnfLen (.eq t1 t2)) (by omega : 1 ≤ Y + 2)
      simp only [substSetNNF]; omega
  | neq t1 t2 =>
      have h1 := Nat.mul_le_mul_left (nnfLen (.neq t1 t2)) (by omega : 1 ≤ Y + 2)
      simp only [substSetNNF]; omega
  | mem t Z | nmem t Z =>
      by_cases h : Z = X
      · subst h
        simp only [substSetNNF, beq_self_eq_true, ↓reduceIte, nnfLen]
        have ht := Nat.mul_le_mul_left (termLen t) (by omega : 1 ≤ Y + 2)
        have h1 : (1 + termLen t + (Z + 2)) * (Y + 2) =
            (Y + 2) + termLen t * (Y + 2) + (Z + 2) * (Y + 2) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have h2 : (2 + termLen t + (Z + 2)) * (Y + 2) =
            2 * (Y + 2) + termLen t * (Y + 2) + (Z + 2) * (Y + 2) := by
          rw [Nat.add_mul, Nat.add_mul]
        have hZ : 1 * (Y + 2) ≤ (Z + 2) * (Y + 2) := Nat.mul_le_mul_right (Y + 2) (by omega)
        omega
      · simp only [substSetNNF, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
        have h1 := Nat.mul_le_mul_left (nnfLen (.mem t Z)) (by omega : 1 ≤ Y + 2)
        have h2 := Nat.mul_le_mul_left (nnfLen (.nmem t Z)) (by omega : 1 ≤ Y + 2)
        omega
  | and a b iha ihb | or a b iha ihb =>
      simp only [substSetNNF, nnfLen]
      have h1 : (1 + nnfLen a + nnfLen b) * (Y + 2) =
          (Y + 2) + nnfLen a * (Y + 2) + nnfLen b * (Y + 2) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | all x body ih | ex x body ih =>
      simp only [substSetNNF, nnfLen]
      have h1 : (1 + (x + 2) + nnfLen body) * (Y + 2) =
          (Y + 2) + (x + 2) * (Y + 2) + nnfLen body * (Y + 2) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hx : (x + 2) * 1 ≤ (x + 2) * (Y + 2) := Nat.mul_le_mul_left (x + 2) (by omega)
      omega
  | allSet Z body ih | exSet Z body ih =>
      by_cases h : Z = X
      · subst h
        simp only [substSetNNF, beq_self_eq_true, ↓reduceIte]
        have h1 := Nat.mul_le_mul_left (nnfLen (.allSet Z body)) (by omega : 1 ≤ Y + 2)
        have h2 := Nat.mul_le_mul_left (nnfLen (.exSet Z body)) (by omega : 1 ≤ Y + 2)
        omega
      · simp only [substSetNNF, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, nnfLen]
        have h1 : (1 + (Z + 2) + nnfLen body) * (Y + 2) =
            (Y + 2) + (Z + 2) * (Y + 2) + nnfLen body * (Y + 2) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have hZ : (Z + 2) * 1 ≤ (Z + 2) * (Y + 2) := Nat.mul_le_mul_left (Z + 2) (by omega)
        omega

/-! ### 3A. Constructive Leibniz Equality Substitution (`rwLeibniz`) -/

/-- Structural Leibniz substitution on arbitrary NNF formulas (`tree3_rw_bar.equality_tree`):
    derives `RWProof [.neq s t, dualNNF (substNNF x s f), substNNF x t f]`. -/
def rwLeibniz (x : Nat) (s t : Term) : (f : NNFForm) →
    freeForTermNNF x s f = true →
    freeForTermNNF x t f = true →
    RWProof [.neq s t, dualNNF (substNNF x s f), substNNF x t f]
  | .eq a b, _, _ => RWProof.ax2Subst [] x (.eq a b) s t rfl
  | .neq a b, _, _ => RWProof.ax2Subst [] x (.neq a b) s t rfl
  | .mem a X, _, _ => RWProof.ax2Subst [] x (.mem a X) s t rfl
  | .nmem a X, _, _ => RWProof.ax2Subst [] x (.nmem a X) s t rfl
  | .and a b, hs, ht =>
      have hsa : freeForTermNNF x s a = true := (Bool.and_eq_true ..).mp hs |>.1
      have hsb : freeForTermNNF x s b = true := (Bool.and_eq_true ..).mp hs |>.2
      have hta : freeForTermNNF x t a = true := (Bool.and_eq_true ..).mp ht |>.1
      have htb : freeForTermNNF x t b = true := (Bool.and_eq_true ..).mp ht |>.2
      let sa := substNNF x s a; let sb := substNNF x s b
      let ta := substNNF x t a; let tb := substNNF x t b
      let pa0 : RWProof [dualNNF sa, .neq s t, ta] :=
        rwWeaken (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)) (rwLeibniz x s t a hsa hta)
      let pa1 := RWProof.or0 [.neq s t, ta] (dualNNF sa) (dualNNF sb) pa0
      let pa2 : RWProof [ta, .neq s t, .or (dualNNF sa) (dualNNF sb)] :=
        rwWeaken (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl) pa1
      let pb0 : RWProof [dualNNF sb, .neq s t, tb] :=
        rwWeaken (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)) (rwLeibniz x s t b hsb htb)
      let pb1 := RWProof.or1 [.neq s t, tb] (dualNNF sa) (dualNNF sb) pb0
      let pb2 : RWProof [tb, .neq s t, .or (dualNNF sa) (dualNNF sb)] :=
        rwWeaken (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl) pb1
      let pboth := RWProof.and [.neq s t, .or (dualNNF sa) (dualNNF sb)] ta tb pa2 pb2
      rwWeaken (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
        rcases hg with rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)) pboth
  | .or a b, hs, ht =>
      have hsa : freeForTermNNF x s a = true := (Bool.and_eq_true ..).mp hs |>.1
      have hsb : freeForTermNNF x s b = true := (Bool.and_eq_true ..).mp hs |>.2
      have hta : freeForTermNNF x t a = true := (Bool.and_eq_true ..).mp ht |>.1
      have htb : freeForTermNNF x t b = true := (Bool.and_eq_true ..).mp ht |>.2
      let sa := substNNF x s a; let sb := substNNF x s b
      let ta := substNNF x t a; let tb := substNNF x t b
      let pa0 : RWProof [ta, .neq s t, dualNNF sa] :=
        rwWeaken (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl) (rwLeibniz x s t a hsa hta)
      let pa1 := RWProof.or0 [.neq s t, dualNNF sa] ta tb pa0
      let pa2 : RWProof [dualNNF sa, .neq s t, .or ta tb] :=
        rwWeaken (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl) pa1
      let pb0 : RWProof [tb, .neq s t, dualNNF sb] :=
        rwWeaken (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl) (rwLeibniz x s t b hsb htb)
      let pb1 := RWProof.or1 [.neq s t, dualNNF sb] ta tb pb0
      let pb2 : RWProof [dualNNF sb, .neq s t, .or ta tb] :=
        rwWeaken (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl) pb1
      let pboth := RWProof.and [.neq s t, .or ta tb] (dualNNF sa) (dualNNF sb) pa2 pb2
      rwWeaken (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
        rcases hg with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)) pboth
  | .all y body, hs, ht =>
      if hskip : y == x || !(x ∈ freeVarsNNF body) then
        have hnotfree : x ∉ freeVarsNNF (.all y body) := by
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hskip
          simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq, not_and]
          intro hmem heq
          rcases hskip with rfl | hn
          · exact heq rfl
          · exact hn hmem
        have heq_s : substNNF x s (.all y body) = .all y body := substNNF_of_not_mem hnotfree
        have heq_t : substNNF x t (.all y body) = .all y body := substNNF_of_not_mem hnotfree
        rwWeaken (fun g hg => by
          rw [heq_s, heq_t]
          exact List.mem_cons_of_mem _ hg) (rwIdentity (.all y body))
      else
        have hne_yx : (y == x) = false := by
          cases h : (y == x) with
          | false => rfl
          | true => exact False.elim (hskip (by simp [h]))
        have hfree_s : y ∉ termVars s ∧ freeForTermNNF x s body = true := by
          simp [freeForTermNNF, hskip] at hs
          exact hs
        have hfree_t : y ∉ termVars t ∧ freeForTermNNF x t body = true := by
          simp [freeForTermNNF, hskip] at ht
          exact ht
        let sb := substNNF x s body
        let tb := substNNF x t body
        let ih := rwLeibniz x s t body hfree_s.2 hfree_t.2
        let p0 : RWProof [substNNF y (.var y) (dualNNF sb), .neq s t, tb] :=
          rwSubstHead (substNNF_self y (dualNNF sb)).symm (rwWeaken (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
            rcases hg with rfl | rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr rfl)) ih)
        let p1 : RWProof [.ex y (dualNNF sb), .neq s t, tb] :=
          RWProof.exNum [.neq s t, tb] y (dualNNF sb) (.var y) (freeForTermNNF_self y _) p0
        let p2 : RWProof [substNNF y (.var y) tb, .neq s t, .ex y (dualNNF sb)] :=
          rwSubstHead (substNNF_self y tb).symm (rwWeaken (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
            rcases hg with rfl | rfl | rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl) p1)
        let p3 : RWProof [.all y tb, .neq s t, .ex y (dualNNF sb)] :=
          RWProof.allNum [.neq s t, .ex y (dualNNF sb)] y tb y (freeForTermNNF_self y _)
            (fun q hq => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl
              · simp [freeVarsNNF, hfree_s.1, hfree_t.1]
              · simp [freeVarsNNF])
            (by simp [freeVarsNNF]) p2
        rwWeaken (fun g hg => by
          simp only [substNNF, hne_yx, Bool.false_eq_true, ↓reduceIte, dualNNF]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)) p3
  | .ex y body, hs, ht =>
      if hskip : y == x || !(x ∈ freeVarsNNF body) then
        have hnotfree : x ∉ freeVarsNNF (.ex y body) := by
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hskip
          simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq, not_and]
          intro hmem heq
          rcases hskip with rfl | hn
          · exact heq rfl
          · exact hn hmem
        have heq_s : substNNF x s (.ex y body) = .ex y body := substNNF_of_not_mem hnotfree
        have heq_t : substNNF x t (.ex y body) = .ex y body := substNNF_of_not_mem hnotfree
        rwWeaken (fun g hg => by
          rw [heq_s, heq_t]
          exact List.mem_cons_of_mem _ hg) (rwIdentity (.ex y body))
      else
        have hne_yx : (y == x) = false := by
          cases h : (y == x) with
          | false => rfl
          | true => exact False.elim (hskip (by simp [h]))
        have hfree_s : y ∉ termVars s ∧ freeForTermNNF x s body = true := by
          simp [freeForTermNNF, hskip] at hs
          exact hs
        have hfree_t : y ∉ termVars t ∧ freeForTermNNF x t body = true := by
          simp [freeForTermNNF, hskip] at ht
          exact ht
        let sb := substNNF x s body
        let tb := substNNF x t body
        let ih := rwLeibniz x s t body hfree_s.2 hfree_t.2
        let p0 : RWProof [substNNF y (.var y) tb, .neq s t, dualNNF sb] :=
          rwSubstHead (substNNF_self y tb).symm (rwWeaken (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
            rcases hg with rfl | rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl) ih)
        let p1 : RWProof [.ex y tb, .neq s t, dualNNF sb] :=
          RWProof.exNum [.neq s t, dualNNF sb] y tb (.var y) (freeForTermNNF_self y _) p0
        let p2 : RWProof [substNNF y (.var y) (dualNNF sb), .neq s t, .ex y tb] :=
          rwSubstHead (substNNF_self y (dualNNF sb)).symm (rwWeaken (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
            rcases hg with rfl | rfl | rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl) p1)
        let p3 : RWProof [.all y (dualNNF sb), .neq s t, .ex y tb] :=
          RWProof.allNum [.neq s t, .ex y tb] y (dualNNF sb) y (freeForTermNNF_self y _)
            (fun q hq => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl
              · simp [freeVarsNNF, hfree_s.1, hfree_t.1]
              · simp [freeVarsNNF])
            (by simp [freeVarsNNF]) p2
        rwWeaken (fun g hg => by
          simp only [substNNF, hne_yx, Bool.false_eq_true, ↓reduceIte, dualNNF]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)) p3
  | .allSet X body, hs, ht =>
      let sb := substNNF x s body
      let tb := substNNF x t body
      let ih := rwLeibniz x s t body hs ht
      let p0 : RWProof [substSetNNF X X (dualNNF sb), .neq s t, tb] :=
        rwSubstHead (substSetNNF_self X (dualNNF sb)).symm (rwWeaken (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)) ih)
      let p1 : RWProof [.exSet X (dualNNF sb), .neq s t, tb] :=
        RWProof.exSet [.neq s t, tb] X (dualNNF sb) X (freeForSetNNF_self X _) p0
      let p2 : RWProof [substSetNNF X X tb, .neq s t, .exSet X (dualNNF sb)] :=
        rwSubstHead (substSetNNF_self X tb).symm (rwWeaken (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl) p1)
      let p3 : RWProof [.allSet X tb, .neq s t, .exSet X (dualNNF sb)] :=
        RWProof.allSet [.neq s t, .exSet X (dualNNF sb)] X tb X (freeForSetNNF_self X _)
          (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · simp [freeSetVarsNNF]
            · simp [freeSetVarsNNF])
          (by simp [freeSetVarsNNF]) p2
      rwWeaken (fun g hg => by
        simp only [substNNF, dualNNF]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
        rcases hg with rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)) p3
  | .exSet X body, hs, ht =>
      let sb := substNNF x s body
      let tb := substNNF x t body
      let ih := rwLeibniz x s t body hs ht
      let p0 : RWProof [substSetNNF X X tb, .neq s t, dualNNF sb] :=
        rwSubstHead (substSetNNF_self X tb).symm (rwWeaken (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl) ih)
      let p1 : RWProof [.exSet X tb, .neq s t, dualNNF sb] :=
        RWProof.exSet [.neq s t, dualNNF sb] X tb X (freeForSetNNF_self X _) p0
      let p2 : RWProof [substSetNNF X X (dualNNF sb), .neq s t, .exSet X tb] :=
        rwSubstHead (substSetNNF_self X (dualNNF sb)).symm (rwWeaken (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl) p1)
      let p3 : RWProof [.allSet X (dualNNF sb), .neq s t, .exSet X tb] :=
        RWProof.allSet [.neq s t, .exSet X tb] X (dualNNF sb) X (freeForSetNNF_self X _)
          (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · simp [freeSetVarsNNF]
            · simp [freeSetVarsNNF])
          (by simp [freeSetVarsNNF]) p2
      rwWeaken (fun g hg => by
        simp only [substNNF, dualNNF]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
        rcases hg with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)) p3

theorem rwLeibniz_checkDomain (x : Nat) (s t : Term) (f : NNFForm)
    (hs : freeForTermNNF x s f = true) (ht : freeForTermNNF x t f = true)
    (hns : noShadowingNNF [] [] f = true) :
    checkDomain (rwLeibniz x s t f hs ht) := by
  induction f with
  | eq a b | neq a b | mem a X | nmem a X =>
      simp [rwLeibniz, checkDomain, noShadowSeq, noShadowingNNF, substNNF, dualNNF]
  | and a b iha ihb =>
      simp only [noShadowingNNF, Bool.and_eq_true] at hns
      rcases hns with ⟨ha, hb⟩
      have hsa : freeForTermNNF x s a = true := (Bool.and_eq_true ..).mp hs |>.1
      have hsb : freeForTermNNF x s b = true := (Bool.and_eq_true ..).mp hs |>.2
      have hta : freeForTermNNF x t a = true := (Bool.and_eq_true ..).mp ht |>.1
      have htb : freeForTermNNF x t b = true := (Bool.and_eq_true ..).mp ht |>.2
      have h1 : noShadowingNNF [] [] (substNNF x s a) = true := by rw [noShadowingNNF_substNNF]; exact ha
      have h2 : noShadowingNNF [] [] (substNNF x s b) = true := by rw [noShadowingNNF_substNNF]; exact hb
      have h3 : noShadowingNNF [] [] (substNNF x t a) = true := by rw [noShadowingNNF_substNNF]; exact ha
      have h4 : noShadowingNNF [] [] (substNNF x t b) = true := by rw [noShadowingNNF_substNNF]; exact hb
      have hd1 : noShadowingNNF [] [] (dualNNF (substNNF x s a)) = true := by rw [noShadowingNNF_dual]; exact h1
      have hd2 : noShadowingNNF [] [] (dualNNF (substNNF x s b)) = true := by rw [noShadowingNNF_dual]; exact h2
      have hOr : noShadowingNNF [] [] (.or (dualNNF (substNNF x s a)) (dualNNF (substNNF x s b))) = true := by
        simp [noShadowingNNF, hd1, hd2]
      have hAnd : noShadowingNNF [] [] (.and (substNNF x t a) (substNNF x t b)) = true := by
        simp [noShadowingNNF, h3, h4]
      have hNeq : noShadowingNNF [] [] (.neq s t) = true := rfl
      unfold rwLeibniz rwWeaken
      refine ⟨?_, ?_, ⟨?_, ?_, ?_, iha hsa hta ha⟩, ⟨?_, ?_, ?_, ihb hsb htb hb⟩⟩
      all_goals (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq;
                 rcases hq with rfl | rfl | rfl <;> (try simp only [substNNF, dualNNF]) <;> assumption)
  | or a b iha ihb =>
      simp only [noShadowingNNF, Bool.and_eq_true] at hns
      rcases hns with ⟨ha, hb⟩
      have hsa : freeForTermNNF x s a = true := (Bool.and_eq_true ..).mp hs |>.1
      have hsb : freeForTermNNF x s b = true := (Bool.and_eq_true ..).mp hs |>.2
      have hta : freeForTermNNF x t a = true := (Bool.and_eq_true ..).mp ht |>.1
      have htb : freeForTermNNF x t b = true := (Bool.and_eq_true ..).mp ht |>.2
      have h1 : noShadowingNNF [] [] (substNNF x s a) = true := by rw [noShadowingNNF_substNNF]; exact ha
      have h2 : noShadowingNNF [] [] (substNNF x s b) = true := by rw [noShadowingNNF_substNNF]; exact hb
      have h3 : noShadowingNNF [] [] (substNNF x t a) = true := by rw [noShadowingNNF_substNNF]; exact ha
      have h4 : noShadowingNNF [] [] (substNNF x t b) = true := by rw [noShadowingNNF_substNNF]; exact hb
      have hd1 : noShadowingNNF [] [] (dualNNF (substNNF x s a)) = true := by rw [noShadowingNNF_dual]; exact h1
      have hd2 : noShadowingNNF [] [] (dualNNF (substNNF x s b)) = true := by rw [noShadowingNNF_dual]; exact h2
      have hOr : noShadowingNNF [] [] (.or (substNNF x t a) (substNNF x t b)) = true := by
        simp [noShadowingNNF, h3, h4]
      have hAnd : noShadowingNNF [] [] (.and (dualNNF (substNNF x s a)) (dualNNF (substNNF x s b))) = true := by
        simp [noShadowingNNF, hd1, hd2]
      have hNeq : noShadowingNNF [] [] (.neq s t) = true := rfl
      unfold rwLeibniz rwWeaken
      refine ⟨?_, ?_, ⟨?_, ?_, ?_, iha hsa hta ha⟩, ⟨?_, ?_, ?_, ihb hsb htb hb⟩⟩
      all_goals (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq;
                 rcases hq with rfl | rfl | rfl <;> (try simp only [substNNF, dualNNF]) <;> assumption)
  | all y body ih =>
      unfold rwLeibniz
      split
      · refine ⟨?_, rwIdentity_checkDomain (.all y body) hns⟩
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · rfl
        · rw [noShadowingNNF_dual, noShadowingNNF_substNNF]; exact hns
        · rw [noShadowingNNF_substNNF]; exact hns
      · rename_i hskip
        have hne_yx : (y == x) = false := by
          cases h : (y == x) with
          | false => rfl
          | true => exact False.elim (hskip (by simp [h]))
        have hfree_s : y ∉ termVars s ∧ freeForTermNNF x s body = true := by
          simp [freeForTermNNF, hskip] at hs
          exact hs
        have hfree_t : y ∉ termVars t ∧ freeForTermNNF x t body = true := by
          simp [freeForTermNNF, hskip] at ht
          exact ht
        have hb := noShadowingNNF_of_all hns
        have htb : noShadowingNNF [] [] (substNNF x t body) = true := by rw [noShadowingNNF_substNNF]; exact hb
        have hdsb : noShadowingNNF [] [] (dualNNF (substNNF x s body)) = true := by
          rw [noShadowingNNF_dual, noShadowingNNF_substNNF]; exact hb
        have hAll : noShadowingNNF [] [] (.all y (substNNF x t body)) = true := by
          have : substNNF x t (.all y body) = .all y (substNNF x t body) := by simp [substNNF, hne_yx]
          rw [← this, noShadowingNNF_substNNF]; exact hns
        have hEx : noShadowingNNF [] [] (.ex y (dualNNF (substNNF x s body))) = true := by
          have : dualNNF (substNNF x s (.all y body)) = .ex y (dualNNF (substNNF x s body)) := by
            simp [substNNF, hne_yx, dualNNF]
          rw [← this, noShadowingNNF_dual, noShadowingNNF_substNNF]; exact hns
        have hNeq : noShadowingNNF [] [] (.neq s t) = true := rfl
        unfold rwWeaken rwSubstHead
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ih hfree_s.2 hfree_t.2 hb⟩
        all_goals (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq;
                   rcases hq with rfl | rfl | rfl <;>
                   (try simp only [noShadowingNNF_substNNF, noShadowingNNF_dual]) <;> assumption)
  | ex y body ih =>
      unfold rwLeibniz
      split
      · refine ⟨?_, rwIdentity_checkDomain (.ex y body) hns⟩
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · rfl
        · rw [noShadowingNNF_dual, noShadowingNNF_substNNF]; exact hns
        · rw [noShadowingNNF_substNNF]; exact hns
      · rename_i hskip
        have hne_yx : (y == x) = false := by
          cases h : (y == x) with
          | false => rfl
          | true => exact False.elim (hskip (by simp [h]))
        have hfree_s : y ∉ termVars s ∧ freeForTermNNF x s body = true := by
          simp [freeForTermNNF, hskip] at hs
          exact hs
        have hfree_t : y ∉ termVars t ∧ freeForTermNNF x t body = true := by
          simp [freeForTermNNF, hskip] at ht
          exact ht
        have hb := noShadowingNNF_of_ex hns
        have htb : noShadowingNNF [] [] (substNNF x t body) = true := by rw [noShadowingNNF_substNNF]; exact hb
        have hdsb : noShadowingNNF [] [] (dualNNF (substNNF x s body)) = true := by
          rw [noShadowingNNF_dual, noShadowingNNF_substNNF]; exact hb
        have hEx : noShadowingNNF [] [] (.ex y (substNNF x t body)) = true := by
          have : substNNF x t (.ex y body) = .ex y (substNNF x t body) := by simp [substNNF, hne_yx]
          rw [← this, noShadowingNNF_substNNF]; exact hns
        have hAll : noShadowingNNF [] [] (.all y (dualNNF (substNNF x s body))) = true := by
          have : dualNNF (substNNF x s (.ex y body)) = .all y (dualNNF (substNNF x s body)) := by
            simp [substNNF, hne_yx, dualNNF]
          rw [← this, noShadowingNNF_dual, noShadowingNNF_substNNF]; exact hns
        have hNeq : noShadowingNNF [] [] (.neq s t) = true := rfl
        unfold rwWeaken rwSubstHead
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ih hfree_s.2 hfree_t.2 hb⟩
        all_goals (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq;
                   rcases hq with rfl | rfl | rfl <;>
                   (try simp only [noShadowingNNF_substNNF, noShadowingNNF_dual]) <;> assumption)
  | allSet X body ih =>
      have hb := noShadowingNNF_of_allSet hns
      have htb : noShadowingNNF [] [] (substNNF x t body) = true := by rw [noShadowingNNF_substNNF]; exact hb
      have hdsb : noShadowingNNF [] [] (dualNNF (substNNF x s body)) = true := by
        rw [noShadowingNNF_dual, noShadowingNNF_substNNF]; exact hb
      have hAll : noShadowingNNF [] [] (.allSet X (substNNF x t body)) = true := by
        have : substNNF x t (.allSet X body) = .allSet X (substNNF x t body) := rfl
        rw [← this, noShadowingNNF_substNNF]; exact hns
      have hEx : noShadowingNNF [] [] (.exSet X (dualNNF (substNNF x s body))) = true := by
        have : dualNNF (substNNF x s (.allSet X body)) = .exSet X (dualNNF (substNNF x s body)) := rfl
        rw [← this, noShadowingNNF_dual, noShadowingNNF_substNNF]; exact hns
      have hNeq : noShadowingNNF [] [] (.neq s t) = true := rfl
      unfold rwLeibniz rwWeaken rwSubstHead
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ih hs ht hb⟩
      all_goals (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq;
                 rcases hq with rfl | rfl | rfl <;>
                 (try simp only [noShadowingNNF_substSetNNF, noShadowingNNF_substNNF, noShadowingNNF_dual]) <;> assumption)
  | exSet X body ih =>
      have hb := noShadowingNNF_of_exSet hns
      have htb : noShadowingNNF [] [] (substNNF x t body) = true := by rw [noShadowingNNF_substNNF]; exact hb
      have hdsb : noShadowingNNF [] [] (dualNNF (substNNF x s body)) = true := by
        rw [noShadowingNNF_dual, noShadowingNNF_substNNF]; exact hb
      have hEx : noShadowingNNF [] [] (.exSet X (substNNF x t body)) = true := by
        have : substNNF x t (.exSet X body) = .exSet X (substNNF x t body) := rfl
        rw [← this, noShadowingNNF_substNNF]; exact hns
      have hAll : noShadowingNNF [] [] (.allSet X (dualNNF (substNNF x s body))) = true := by
        have : dualNNF (substNNF x s (.exSet X body)) = .allSet X (dualNNF (substNNF x s body)) := rfl
        rw [← this, noShadowingNNF_dual, noShadowingNNF_substNNF]; exact hns
      have hNeq : noShadowingNNF [] [] (.neq s t) = true := rfl
      unfold rwLeibniz rwWeaken rwSubstHead
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ih hs ht hb⟩
      all_goals (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq;
                 rcases hq with rfl | rfl | rfl <;>
                 (try simp only [noShadowingNNF_substSetNNF, noShadowingNNF_substNNF, noShadowingNNF_dual]) <;> assumption)

private theorem mul_le_mul_of_le {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)

private theorem rwLeibniz_lit_rwLen_le (x : Nat) (s t : Term) (lit : NNFForm)
    (hlit : isLiteralNNF lit = true) :
    rwLen (RWProof.ax2Subst [] x lit s t hlit) ≤
      64 * (nnfLen lit + 2) ^ 2 * (termLen s + termLen t + x + 3) := by
  let K := termLen s + termLen t + x + 3
  have hKpos : 5 ≤ K := by have := termLen_pos s; have := termLen_pos t; omega
  have hts_le : termLen s ≤ K := by omega
  have htt_le : termLen t ≤ K := by omega
  have hpos : 3 ≤ nnfLen lit := nnfLen_pos lit
  have hs1 : nnfLen (substNNF x s lit) ≤ nnfLen lit * K :=
    Nat.le_trans (substNNF_len_le x s lit) (Nat.mul_le_mul_left _ hts_le)
  have ht1 : nnfLen (substNNF x t lit) ≤ nnfLen lit * K :=
    Nat.le_trans (substNNF_len_le x t lit) (Nat.mul_le_mul_left _ htt_le)
  have hd1 : nnfLen (dualNNF (substNNF x s lit)) ≤ 2 * nnfLen (substNNF x s lit) :=
    nnfLen_dual_le _
  have hsq : 5 * nnfLen lit ≤ (nnfLen lit + 2) ^ 2 := sq_ge_lin _ hpos
  have hsqK : (5 * nnfLen lit) * K ≤ (nnfLen lit + 2) ^ 2 * K :=
    Nat.mul_le_mul_right K hsq
  have h1K : 1 * K ≤ nnfLen lit * K := Nat.mul_le_mul_right K (by omega)
  have hlitK : nnfLen lit * 1 ≤ nnfLen lit * K := Nat.mul_le_mul_left _ (by omega)
  simp only [rwLen, seqWidth, groupWidth_eq, List.map, List.length, listSum, nnfLen]
  have hax : "Ax2Subst".length = 8 := rfl
  have hmul1 : (5 * nnfLen lit) * K = 5 * (nnfLen lit * K) := Nat.mul_assoc 5 (nnfLen lit) K
  have hmul2 : 64 * (nnfLen lit + 2) ^ 2 * K = 64 * ((nnfLen lit + 2) ^ 2 * K) :=
    Nat.mul_assoc 64 _ K
  change _ ≤ 64 * (nnfLen lit + 2) ^ 2 * K
  omega

/-- Exact unary-aware cubic ASCII length bound for `rwLeibniz`:
    `rwLen (rwLeibniz x s t f hs ht) ≤ 64 * (nnfLen f + 2) ^ 2 * (termLen s + termLen t + x + 3)`. -/
theorem rwLeibniz_rwLen_le (x : Nat) (s t : Term) (f : NNFForm)
    (hs : freeForTermNNF x s f = true) (ht : freeForTermNNF x t f = true) :
    rwLen (rwLeibniz x s t f hs ht) ≤
      64 * (nnfLen f + 2) ^ 2 * (termLen s + termLen t + x + 3) := by
  let K := termLen s + termLen t + x + 3
  have hKpos : 5 ≤ K := by have := termLen_pos s; have := termLen_pos t; omega
  have hts_le : termLen s ≤ K := by omega
  have htt_le : termLen t ≤ K := by omega
  change rwLen (rwLeibniz x s t f hs ht) ≤ 64 * (nnfLen f + 2) ^ 2 * K
  induction f with
  | eq a b => exact rwLeibniz_lit_rwLen_le x s t (.eq a b) rfl
  | neq a b => exact rwLeibniz_lit_rwLen_le x s t (.neq a b) rfl
  | mem a X => exact rwLeibniz_lit_rwLen_le x s t (.mem a X) rfl
  | nmem a X => exact rwLeibniz_lit_rwLen_le x s t (.nmem a X) rfl
  | and a b iha ihb =>
      have hsa : freeForTermNNF x s a = true := (Bool.and_eq_true ..).mp hs |>.1
      have hsb : freeForTermNNF x s b = true := (Bool.and_eq_true ..).mp hs |>.2
      have hta : freeForTermNNF x t a = true := (Bool.and_eq_true ..).mp ht |>.1
      have htb : freeForTermNNF x t b = true := (Bool.and_eq_true ..).mp ht |>.2
      have ha := nnfLen_pos a; have hb := nnfLen_pos b
      have hstep := sq_bin_step ha hb
      have hstepK := Nat.mul_le_mul_right K hstep
      have h_sa : nnfLen (substNNF x s a) ≤ nnfLen a * K :=
        Nat.le_trans (substNNF_len_le x s a) (Nat.mul_le_mul_left _ hts_le)
      have h_sb : nnfLen (substNNF x s b) ≤ nnfLen b * K :=
        Nat.le_trans (substNNF_len_le x s b) (Nat.mul_le_mul_left _ hts_le)
      have h_ta : nnfLen (substNNF x t a) ≤ nnfLen a * K :=
        Nat.le_trans (substNNF_len_le x t a) (Nat.mul_le_mul_left _ htt_le)
      have h_tb : nnfLen (substNNF x t b) ≤ nnfLen b * K :=
        Nat.le_trans (substNNF_len_le x t b) (Nat.mul_le_mul_left _ htt_le)
      have hd_sa := nnfLen_dual_le (substNNF x s a)
      have hd_sb := nnfLen_dual_le (substNNF x s b)
      have ih1 := iha hsa hta; have ih2 := ihb hsb htb
      unfold rwLeibniz
      simp only [rwLen, rwWeaken_rwLen, seqWidth, groupWidth_eq, List.map, List.length, listSum, nnfLen]
      have h1 : "And".length = 3 := rfl
      have h2 : "Or0".length = 3 := rfl
      have h3 : "Or1".length = 3 := rfl
      have hdist : ((nnfLen a + 2) ^ 2 + (nnfLen b + 2) ^ 2 + 2 * (nnfLen a + nnfLen b + 3)) * K =
          (nnfLen a + 2) ^ 2 * K + (nnfLen b + 2) ^ 2 * K + 2 * (nnfLen a * K + nnfLen b * K + 3 * K) := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      have h64a : 64 * (nnfLen a + 2) ^ 2 * K = 64 * ((nnfLen a + 2) ^ 2 * K) := Nat.mul_assoc ..
      have h64b : 64 * (nnfLen b + 2) ^ 2 * K = 64 * ((nnfLen b + 2) ^ 2 * K) := Nat.mul_assoc ..
      have h64ab : 64 * (1 + nnfLen a + nnfLen b + 2) ^ 2 * K = 64 * ((1 + nnfLen a + nnfLen b + 2) ^ 2 * K) := Nat.mul_assoc ..
      omega
  | or a b iha ihb =>
      have hsa : freeForTermNNF x s a = true := (Bool.and_eq_true ..).mp hs |>.1
      have hsb : freeForTermNNF x s b = true := (Bool.and_eq_true ..).mp hs |>.2
      have hta : freeForTermNNF x t a = true := (Bool.and_eq_true ..).mp ht |>.1
      have htb : freeForTermNNF x t b = true := (Bool.and_eq_true ..).mp ht |>.2
      have ha := nnfLen_pos a; have hb := nnfLen_pos b
      have hstep := sq_bin_step ha hb
      have hstepK := Nat.mul_le_mul_right K hstep
      have h_sa : nnfLen (substNNF x s a) ≤ nnfLen a * K :=
        Nat.le_trans (substNNF_len_le x s a) (Nat.mul_le_mul_left _ hts_le)
      have h_sb : nnfLen (substNNF x s b) ≤ nnfLen b * K :=
        Nat.le_trans (substNNF_len_le x s b) (Nat.mul_le_mul_left _ hts_le)
      have h_ta : nnfLen (substNNF x t a) ≤ nnfLen a * K :=
        Nat.le_trans (substNNF_len_le x t a) (Nat.mul_le_mul_left _ htt_le)
      have h_tb : nnfLen (substNNF x t b) ≤ nnfLen b * K :=
        Nat.le_trans (substNNF_len_le x t b) (Nat.mul_le_mul_left _ htt_le)
      have hd_sa := nnfLen_dual_le (substNNF x s a)
      have hd_sb := nnfLen_dual_le (substNNF x s b)
      have ih1 := iha hsa hta; have ih2 := ihb hsb htb
      unfold rwLeibniz
      simp only [rwLen, rwWeaken_rwLen, seqWidth, groupWidth_eq, List.map, List.length, listSum, nnfLen]
      have h1 : "And".length = 3 := rfl
      have h2 : "Or0".length = 3 := rfl
      have h3 : "Or1".length = 3 := rfl
      have hdist : ((nnfLen a + 2) ^ 2 + (nnfLen b + 2) ^ 2 + 2 * (nnfLen a + nnfLen b + 3)) * K =
          (nnfLen a + 2) ^ 2 * K + (nnfLen b + 2) ^ 2 * K + 2 * (nnfLen a * K + nnfLen b * K + 3 * K) := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      have h64a : 64 * (nnfLen a + 2) ^ 2 * K = 64 * ((nnfLen a + 2) ^ 2 * K) := Nat.mul_assoc ..
      have h64b : 64 * (nnfLen b + 2) ^ 2 * K = 64 * ((nnfLen b + 2) ^ 2 * K) := Nat.mul_assoc ..
      have h64ab : 64 * (1 + nnfLen a + nnfLen b + 2) ^ 2 * K = 64 * ((1 + nnfLen a + nnfLen b + 2) ^ 2 * K) := Nat.mul_assoc ..
      omega
  | all y body ih =>
      unfold rwLeibniz
      split
      · rw [rwWeaken_rwLen]
        have hid := rwIdentity_rwLen_le (.all y body)
        have h1 : 24 * (nnfLen (.all y body) + 2) ^ 2 ≤
            64 * (nnfLen (.all y body) + 2) ^ 2 * K := by
          have := Nat.mul_le_mul_left (64 * (nnfLen (.all y body) + 2) ^ 2) (by omega : 1 ≤ K)
          omega
        omega
      · rename_i hskip
        have hfree_s : y ∉ termVars s ∧ freeForTermNNF x s body = true := by
          simp [freeForTermNNF, hskip] at hs
          exact hs
        have hfree_t : y ∉ termVars t ∧ freeForTermNNF x t body = true := by
          simp [freeForTermNNF, hskip] at ht
          exact ht
        have hb := nnfLen_pos body
        have hstep := sq_quant_step (x := y) hb
        have hstepK := Nat.mul_le_mul_right K hstep
        have h_sb : nnfLen (substNNF x s body) ≤ nnfLen body * K :=
          Nat.le_trans (substNNF_len_le x s body) (Nat.mul_le_mul_left _ hts_le)
        have h_tb : nnfLen (substNNF x t body) ≤ nnfLen body * K :=
          Nat.le_trans (substNNF_len_le x t body) (Nat.mul_le_mul_left _ htt_le)
        have hd_sb := nnfLen_dual_le (substNNF x s body)
        have ih' := ih hfree_s.2 hfree_t.2
        simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, seqWidth, groupWidth_eq,
                   List.map, List.length, listSum, nnfLen, termLen]
        have h1 : "All".length = 3 := rfl
        have h2 : "Exists".length = 6 := rfl
        have hyK : y * 1 ≤ y * K := Nat.mul_le_mul_left y (by omega)
        have hdist : ((nnfLen body + 2) ^ 2 + 2 * (nnfLen body + y + 3)) * K =
            (nnfLen body + 2) ^ 2 * K + 2 * (nnfLen body * K + y * K + 3 * K) := by
          simp only [Nat.add_mul, Nat.mul_assoc]
        have h64b : 64 * (nnfLen body + 2) ^ 2 * K = 64 * ((nnfLen body + 2) ^ 2 * K) := Nat.mul_assoc ..
        have h64q : 64 * (1 + (y + 2) + nnfLen body + 2) ^ 2 * K = 64 * ((1 + (y + 2) + nnfLen body + 2) ^ 2 * K) := Nat.mul_assoc ..
        omega
  | ex y body ih =>
      unfold rwLeibniz
      split
      · rw [rwWeaken_rwLen]
        have hid := rwIdentity_rwLen_le (.ex y body)
        have h1 : 24 * (nnfLen (.ex y body) + 2) ^ 2 ≤
            64 * (nnfLen (.ex y body) + 2) ^ 2 * K := by
          have := Nat.mul_le_mul_left (64 * (nnfLen (.ex y body) + 2) ^ 2) (by omega : 1 ≤ K)
          omega
        omega
      · rename_i hskip
        have hfree_s : y ∉ termVars s ∧ freeForTermNNF x s body = true := by
          simp [freeForTermNNF, hskip] at hs
          exact hs
        have hfree_t : y ∉ termVars t ∧ freeForTermNNF x t body = true := by
          simp [freeForTermNNF, hskip] at ht
          exact ht
        have hb := nnfLen_pos body
        have hstep := sq_quant_step (x := y) hb
        have hstepK := Nat.mul_le_mul_right K hstep
        have h_sb : nnfLen (substNNF x s body) ≤ nnfLen body * K :=
          Nat.le_trans (substNNF_len_le x s body) (Nat.mul_le_mul_left _ hts_le)
        have h_tb : nnfLen (substNNF x t body) ≤ nnfLen body * K :=
          Nat.le_trans (substNNF_len_le x t body) (Nat.mul_le_mul_left _ htt_le)
        have hd_sb := nnfLen_dual_le (substNNF x s body)
        have ih' := ih hfree_s.2 hfree_t.2
        simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, seqWidth, groupWidth_eq,
                   List.map, List.length, listSum, nnfLen, termLen]
        have h1 : "All".length = 3 := rfl
        have h2 : "Exists".length = 6 := rfl
        have hyK : y * 1 ≤ y * K := Nat.mul_le_mul_left y (by omega)
        have hdist : ((nnfLen body + 2) ^ 2 + 2 * (nnfLen body + y + 3)) * K =
            (nnfLen body + 2) ^ 2 * K + 2 * (nnfLen body * K + y * K + 3 * K) := by
          simp only [Nat.add_mul, Nat.mul_assoc]
        have h64b : 64 * (nnfLen body + 2) ^ 2 * K = 64 * ((nnfLen body + 2) ^ 2 * K) := Nat.mul_assoc ..
        have h64q : 64 * (1 + (y + 2) + nnfLen body + 2) ^ 2 * K = 64 * ((1 + (y + 2) + nnfLen body + 2) ^ 2 * K) := Nat.mul_assoc ..
        omega
  | allSet X body ih =>
      have hb := nnfLen_pos body
      have hstep := sq_quant_step (x := X) hb
      have hstepK := Nat.mul_le_mul_right K hstep
      have h_sb : nnfLen (substNNF x s body) ≤ nnfLen body * K :=
        Nat.le_trans (substNNF_len_le x s body) (Nat.mul_le_mul_left _ hts_le)
      have h_tb : nnfLen (substNNF x t body) ≤ nnfLen body * K :=
        Nat.le_trans (substNNF_len_le x t body) (Nat.mul_le_mul_left _ htt_le)
      have hd_sb := nnfLen_dual_le (substNNF x s body)
      have ih' := ih hs ht
      unfold rwLeibniz
      simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, seqWidth, groupWidth_eq,
                 List.map, List.length, listSum, nnfLen]
      have h1 : "All".length = 3 := rfl
      have h2 : "Exists".length = 6 := rfl
      have hXK : X * 1 ≤ X * K := Nat.mul_le_mul_left X (by omega)
      have hdist : ((nnfLen body + 2) ^ 2 + 2 * (nnfLen body + X + 3)) * K =
          (nnfLen body + 2) ^ 2 * K + 2 * (nnfLen body * K + X * K + 3 * K) := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      have h64b : 64 * (nnfLen body + 2) ^ 2 * K = 64 * ((nnfLen body + 2) ^ 2 * K) := Nat.mul_assoc ..
      have h64q : 64 * (1 + (X + 2) + nnfLen body + 2) ^ 2 * K = 64 * ((1 + (X + 2) + nnfLen body + 2) ^ 2 * K) := Nat.mul_assoc ..
      omega
  | exSet X body ih =>
      have hb := nnfLen_pos body
      have hstep := sq_quant_step (x := X) hb
      have hstepK := Nat.mul_le_mul_right K hstep
      have h_sb : nnfLen (substNNF x s body) ≤ nnfLen body * K :=
        Nat.le_trans (substNNF_len_le x s body) (Nat.mul_le_mul_left _ hts_le)
      have h_tb : nnfLen (substNNF x t body) ≤ nnfLen body * K :=
        Nat.le_trans (substNNF_len_le x t body) (Nat.mul_le_mul_left _ htt_le)
      have hd_sb := nnfLen_dual_le (substNNF x s body)
      have ih' := ih hs ht
      unfold rwLeibniz
      simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, seqWidth, groupWidth_eq,
                 List.map, List.length, listSum, nnfLen]
      have h1 : "All".length = 3 := rfl
      have h2 : "Exists".length = 6 := rfl
      have hXK : X * 1 ≤ X * K := Nat.mul_le_mul_left X (by omega)
      have hdist : ((nnfLen body + 2) ^ 2 + 2 * (nnfLen body + X + 3)) * K =
          (nnfLen body + 2) ^ 2 * K + 2 * (nnfLen body * K + X * K + 3 * K) := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      have h64b : 64 * (nnfLen body + 2) ^ 2 * K = 64 * ((nnfLen body + 2) ^ 2 * K) := Nat.mul_assoc ..
      have h64q : 64 * (1 + (X + 2) + nnfLen body + 2) ^ 2 * K = 64 * ((1 + (X + 2) + nnfLen body + 2) ^ 2 * K) := Nat.mul_assoc ..
      omega

/-! ### 3B. Constructive Arithmetic Induction Derivation (`rwDeriveInd`, `CA` + `IA`) -/

theorem nnf_neg_eq_dual (f : Form) : nnf f .neg = dualNNF (nnf f .pos) :=
  (dualNNF_nnf f .pos).symm

theorem maxListNat_freeSetVarsNNF_le (f : NNFForm) :
    maxListNat (freeSetVarsNNF f) ≤ nnfLen f := by
  induction f with
  | eq _ _ | neq _ _ => simp [freeSetVarsNNF, maxListNat]
  | mem t X | nmem t X => simp [freeSetVarsNNF, maxListNat, nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [freeSetVarsNNF, maxListNat_append, nnfLen]; omega
  | all _ _ ih | ex _ _ ih => simp only [freeSetVarsNNF, nnfLen]; omega
  | allSet X body ih | exSet X body ih =>
      have hsub : maxListNat ((freeSetVarsNNF body).filter (· != X)) ≤
          maxListNat (freeSetVarsNNF body) := by
        have haux : ∀ (p : Nat → Bool) (xs : List Nat), maxListNat (xs.filter p) ≤ maxListNat xs := by
          intro p xs
          induction xs with
          | nil => simp [maxListNat]
          | cons a as iha =>
              simp only [List.filter_cons]
              cases p a <;> simp [maxListNat] <;> omega
        exact haux _ _
      simp only [freeSetVarsNNF, nnfLen]; omega

theorem maxListNat_flatMap_freeSetVarsNNF_le (Δ : List NNFForm) :
    maxListNat (Δ.flatMap freeSetVarsNNF) ≤ seqWidth Δ := by
  have hsum : maxListNat (Δ.flatMap freeSetVarsNNF) ≤ listSum (Δ.map nnfLen) := by
    induction Δ with
    | nil => simp [maxListNat, listSum]
    | cons a rest ih =>
        simp only [List.flatMap_cons, maxListNat_append, List.map_cons, listSum]
        have ha := maxListNat_freeSetVarsNNF_le a
        omega
  simp only [seqWidth, groupWidth_eq]
  omega

/-- Deterministic fresh set variable for `rwDeriveInd`. -/
def indFreshSet (matrix : Form) (Δ : List NNFForm) : Nat :=
  maxListNat (allSetVars matrix ++ Δ.flatMap freeSetVarsNNF) + 1

theorem indFreshSet_not_allSetVars (matrix : Form) (Δ : List NNFForm) :
    indFreshSet matrix Δ ∉ allSetVars matrix := by
  unfold indFreshSet
  intro hmem
  have h1 : indFreshSet matrix Δ ≤ maxListNat (allSetVars matrix ++ Δ.flatMap freeSetVarsNNF) :=
    le_maxListNat_of_mem (List.mem_append.mpr (Or.inl hmem))
  unfold indFreshSet at h1
  omega

theorem indFreshSet_not_ctx (matrix : Form) (Δ : List NNFForm) :
    ∀ q ∈ Δ, indFreshSet matrix Δ ∉ freeSetVarsNNF q := by
  intro q hq hmem
  have h1 : indFreshSet matrix Δ ≤ maxListNat (allSetVars matrix ++ Δ.flatMap freeSetVarsNNF) :=
    le_maxListNat_of_mem (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨q, hq, hmem⟩)))
  unfold indFreshSet at h1
  omega

theorem indFreshSet_le (matrix : Form) (Δ : List NNFForm) :
    indFreshSet matrix Δ ≤ asciiLen matrix + seqWidth Δ + 1 := by
  unfold indFreshSet
  rw [maxListNat_append]
  have h1 := maxListNat_allSetVars_le_asciiLen matrix
  have h2 := maxListNat_flatMap_freeSetVarsNNF_le Δ
  omega

/-- Helper: derive `[M, .nmem (.var x) U, dualNNF equiv]` from `rwIdentity M` and `ax1`. -/
private def rwIndMemToM (x U : Nat) (M : NNFForm) :
    let nM := dualNNF M
    let equiv := NNFForm.all x (.and (.or nM (.mem (.var x) U)) (.or (.nmem (.var x) U) M))
    RWProof [M, .nmem (.var x) U, dualNNF equiv] :=
  let nM := dualNNF M
  let atom := NNFForm.mem (.var x) U
  let nAtom := NNFForm.nmem (.var x) U
  let p1 : RWProof [atom, M, nAtom] :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)) (RWProof.ax1 [] atom rfl)
  let p2 : RWProof [nM, M, nAtom] :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) (rwIdentity M)
  let p3 : RWProof [.and atom nM, M, nAtom] := RWProof.and [M, nAtom] atom nM p1 p2
  let body := NNFForm.or (.and M nAtom) (.and atom nM)
  let p4 : RWProof [body, M, nAtom] := RWProof.or1 [M, nAtom] (.and M nAtom) (.and atom nM) p3
  let p5 : RWProof [substNNF x (.var x) body, M, nAtom] :=
    rwSubstHead (substNNF_self x body).symm p4
  let p6 : RWProof [.ex x body, M, nAtom] :=
    RWProof.exNum [M, nAtom] x body (.var x) (freeForTermNNF_self x body) p5
  rwWeaken (fun g hg => by
    simp only [dualNNF, dualNNF_involutive]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
    rcases hg with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)) p6

private theorem rwIndMemToM_checkDomain (x U : Nat) (M : NNFForm)
    (hM : noShadowingNNF [] [] M = true)
    (hAllM : noShadowingNNF [] [] (.all x M) = true) :
    checkDomain (rwIndMemToM x U M) := by
  have hnM : noShadowingNNF [] [] (dualNNF M) = true := by rw [noShadowingNNF_dual]; exact hM
  have hExBody : noShadowingNNF [] []
      (.ex x (.or (.and M (.nmem (.var x) U)) (.and (.mem (.var x) U) (dualNNF M)))) = true := by
    simp only [noShadowingNNF, Bool.and_eq_true] at hAllM ⊢
    have hM' : noShadowingNNF [x] [] M = true := hAllM.2
    have hnM' : noShadowingNNF [x] [] (dualNNF M) = true := by rw [noShadowingNNF_dual]; exact hM'
    simp [hM', hnM']
  have hBody : noShadowingNNF [] []
      (.or (.and M (.nmem (.var x) U)) (.and (.mem (.var x) U) (dualNNF M))) = true :=
    noShadowingNNF_of_ex hExBody
  have hAnd : noShadowingNNF [] [] (.and (.mem (.var x) U) (dualNNF M)) = true := by
    simp [noShadowingNNF, hnM]
  have hAtom : noShadowingNNF [] [] (.mem (.var x) U) = true := rfl
  have hnAtom : noShadowingNNF [] [] (.nmem (.var x) U) = true := rfl
  unfold rwIndMemToM rwWeaken rwSubstHead
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, rwIdentity_checkDomain M hM⟩⟩
  all_goals (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq;
             rcases hq with rfl | rfl | rfl <;>
             (try simp only [dualNNF, dualNNF_involutive, noShadowingNNF_substNNF]) <;> assumption)

private theorem rwIndMemToM_rwLen_le (x U : Nat) (M : NNFForm) :
    rwLen (rwIndMemToM x U M) ≤ 24 * (nnfLen M + 2) ^ 2 + 40 * (nnfLen M + x + U + 10) := by
  have hid := rwIdentity_rwLen_le M
  have hdm := nnfLen_dual_le M
  unfold rwIndMemToM
  simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, seqWidth, groupWidth_eq,
             List.map, List.length, listSum, dualNNF, nnfLen, termLen]
  have h1 : "Ax1".length = 3 := rfl
  have h2 : "And".length = 3 := rfl
  have h3 : "Or1".length = 3 := rfl
  have h4 : "Exists".length = 6 := rfl
  omega

theorem seqWidth_append_singleton (Δ : List NNFForm) (a : NNFForm) :
    seqWidth (Δ ++ [a]) ≤ seqWidth Δ + nnfLen a + 1 := by
  have hsum : listSum ((Δ ++ [a]).map nnfLen) = listSum (Δ.map nnfLen) + nnfLen a := by
    induction Δ with
    | nil => simp [listSum]
    | cons b bs ih => simp only [List.cons_append, List.map_cons, listSum, ih]; omega
  simp only [seqWidth, groupWidth_eq, List.length_map, List.length_append, List.length_singleton, hsum]
  omega

private theorem noShadowSeq_cons {a : NNFForm} {Γ : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hΓ : noShadowSeq Γ) :
    noShadowSeq (a :: Γ) :=
  fun q hq => by rcases List.mem_cons.mp hq with rfl | h; exact ha; exact hΓ q h

private theorem noShadowSeq_nil : noShadowSeq [] := fun _ h => by cases h

private theorem noShadowingNNF_inductionForm (x U : Nat) :
    noShadowingNNF [] [] (inductionForm x U) = true := by
  simp [inductionForm, nnf, noShadowingNNF]

private def indDEquiv (x U : Nat) (matrix : Form) : NNFForm :=
  dualNNF (.all x (.and (.or (nnf matrix .neg) (.mem (.var x) U))
                        (.or (.nmem (.var x) U) (nnf matrix .pos))))

private theorem indDEquiv_eq (x U : Nat) (matrix : Form) :
    indDEquiv x U matrix =
      .ex x (.or (.and (nnf matrix .pos) (.nmem (.var x) U))
                 (.and (.mem (.var x) U) (nnf matrix .neg))) := by
  simp only [indDEquiv, dualNNF, nnf_neg_eq_dual, dualNNF_involutive]

private def rwIndBase (Δ : List NNFForm) (x U : Nat) (matrix : Form)
    (hfree0 : freeForTerm x .zero matrix = true)
    (pBase : RWProof (Δ ++ [nnf (substForm x .zero matrix) .pos])) :
    RWProof (.mem .zero U :: indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)])) :=
  let M := nnf matrix .pos
  let nM := nnf matrix .neg
  let dEqBody := NNFForm.or (.and M (.nmem (.var x) U)) (.and (.mem (.var x) U) nM)
  let Γ := indDEquiv x U matrix :: (Δ ++ [.all x M])
  have hBaseEq : nnf (substForm x .zero matrix) .pos = substNNF x .zero M := nnf_substForm x .zero matrix .pos
  let pBase0 : RWProof (substNNF x .zero M :: .mem .zero U :: Γ) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_append, List.mem_singleton] at hg
      simp only [Γ, List.mem_cons, List.mem_append]
      rcases hg with hΔ | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl hΔ)))
      · exact Or.inl hBaseEq) pBase
  let pZeroAx : RWProof (.nmem .zero U :: .mem .zero U :: Γ) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl) (RWProof.ax1 [] (.mem .zero U) rfl)
  let pB1 := RWProof.and (.mem .zero U :: Γ) (substNNF x .zero M) (.nmem .zero U) pBase0 pZeroAx
  let pB2 := RWProof.or0 (.mem .zero U :: Γ) (.and (substNNF x .zero M) (.nmem .zero U))
      (.and (.mem .zero U) (substNNF x .zero nM)) pB1
  have hSub0 : substNNF x .zero dEqBody =
      .or (.and (substNNF x .zero M) (.nmem .zero U)) (.and (.mem .zero U) (substNNF x .zero nM)) := by
    simp [dEqBody, substNNF, substTerm]
  have hFree0' : freeForTermNNF x .zero dEqBody = true := by
    simp only [dEqBody, freeForTermNNF, M, nM, freeForTermNNF_nnf, hfree0, Bool.and_self]
  let pB3 : RWProof (indDEquiv x U matrix :: .mem .zero U :: Γ) :=
    rwSubstHead (indDEquiv_eq x U matrix).symm (RWProof.exNum (.mem .zero U :: Γ) x dEqBody .zero hFree0'
      (rwSubstHead hSub0.symm pB2))
  rwWeaken (fun g hg => by
    simp only [Γ, List.mem_cons] at hg ⊢
    rcases hg with rfl | rfl | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr h) pB3

private theorem rwIndBase_checkDomain (Δ : List NNFForm) (x U : Nat) (matrix : Form)
    (hfree0 : freeForTerm x .zero matrix = true)
    (pBase : RWProof (Δ ++ [nnf (substForm x .zero matrix) .pos]))
    (hΓ : noShadowSeq (indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)])))
    (hAllM : noShadowingNNF [] [] (.all x (nnf matrix .pos)) = true)
    (hDomBase : checkDomain pBase) :
    checkDomain (rwIndBase Δ x U matrix hfree0 pBase) := by
  have hM : noShadowingNNF [] [] (nnf matrix .pos) = true := noShadowingNNF_of_all hAllM
  have hnM : noShadowingNNF [] [] (nnf matrix .neg) = true := by
    rw [nnf_neg_eq_dual, noShadowingNNF_dual]; exact hM
  have hAllM_in : noShadowingNNF [x] [] (nnf matrix .pos) = true := by
    simp only [noShadowingNNF, Bool.and_eq_true] at hAllM; exact hAllM.2
  have hnM_in : noShadowingNNF [x] [] (nnf matrix .neg) = true := by
    rw [nnf_neg_eq_dual, noShadowingNNF_dual]; exact hAllM_in
  have hdEq : noShadowingNNF [] [] (indDEquiv x U matrix) = true := hΓ _ (List.mem_cons_self ..)
  have hEx : noShadowingNNF [] []
      (.ex x (.or (.and (nnf matrix .pos) (.nmem (.var x) U)) (.and (.mem (.var x) U) (nnf matrix .neg)))) = true := by
    simp [noShadowingNNF, hAllM_in, hnM_in]
  have hZ : noShadowingNNF [] [] (substNNF x .zero (nnf matrix .pos)) = true := by
    rw [noShadowingNNF_substNNF]; exact hM
  have hZn : noShadowingNNF [] [] (substNNF x .zero (nnf matrix .neg)) = true := by
    rw [noShadowingNNF_substNNF]; exact hnM
  have hSub : noShadowingNNF [] []
      (substNNF x .zero (.or (.and (nnf matrix .pos) (.nmem (.var x) U)) (.and (.mem (.var x) U) (nnf matrix .neg)))) = true := by
    rw [noShadowingNNF_substNNF]; simp [noShadowingNNF, hM, hnM]
  have hOr0 : noShadowingNNF [] []
      (.or (.and (substNNF x .zero (nnf matrix .pos)) (.nmem .zero U))
           (.and (.mem .zero U) (substNNF x .zero (nnf matrix .neg)))) = true := by
    simp [noShadowingNNF, hZ, hZn]
  have hAnd0 : noShadowingNNF [] [] (.and (substNNF x .zero (nnf matrix .pos)) (.nmem .zero U)) = true := by
    simp [noShadowingNNF, hZ]
  have hMem : noShadowingNNF [] [] (.mem .zero U) = true := rfl
  have hnMem : noShadowingNNF [] [] (.nmem .zero U) = true := rfl
  have hΓ1 := noShadowSeq_cons hMem hΓ
  unfold rwIndBase rwWeaken rwSubstHead
  exact ⟨hΓ1, noShadowSeq_cons hdEq hΓ1, noShadowSeq_cons hEx hΓ1, noShadowSeq_cons hSub hΓ1,
    noShadowSeq_cons hOr0 hΓ1, noShadowSeq_cons hAnd0 hΓ1,
    ⟨noShadowSeq_cons hZ hΓ1, hDomBase⟩,
    ⟨noShadowSeq_cons hnMem hΓ1, noShadowSeq_cons hMem (noShadowSeq_cons hnMem noShadowSeq_nil)⟩⟩

private theorem rwIndBase_rwLen_le (Δ : List NNFForm) (x U : Nat) (matrix : Form)
    (hfree0 : freeForTerm x .zero matrix = true)
    (pBase : RWProof (Δ ++ [nnf (substForm x .zero matrix) .pos])) :
    let Γ := indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)])
    rwLen (rwIndBase Δ x U matrix hfree0 pBase) ≤
      rwLen pBase + 16 * seqWidth Γ + 30 * (nnfLen (nnf matrix .pos) +
        nnfLen (substNNF x .zero (nnf matrix .pos)) + x + U + 10) := by
  have hdM := nnfLen_dual_le (nnf matrix .pos)
  have h0d := nnfLen_dual_le (substNNF x .zero (nnf matrix .pos))
  have h0n : nnfLen (substNNF x .zero (nnf matrix .neg)) ≤ 2 * nnfLen (substNNF x .zero (nnf matrix .pos)) := by
    have h1 : dualNNF (substNNF x .zero (nnf matrix .pos)) = substNNF x .zero (nnf matrix .neg) := by
      rw [dualNNF_substNNF, ← nnf_neg_eq_dual]
    rw [← h1]; exact h0d
  have hnM : nnfLen (nnf matrix .neg) ≤ 2 * nnfLen (nnf matrix .pos) := by
    rw [nnf_neg_eq_dual]; exact hdM
  unfold rwIndBase
  dsimp only
  simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen]
  have h1 := seqWidth_cons_le (.mem .zero U) (indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have h2 := seqWidth_cons_le (.ex x (.or (.and (nnf matrix .pos) (.nmem (.var x) U))
      (.and (.mem (.var x) U) (nnf matrix .neg))))
      (.mem .zero U :: indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have h3 := seqWidth_cons_le (.or (.and (substNNF x .zero (nnf matrix .pos)) (.nmem .zero U))
      (.and (.mem .zero U) (substNNF x .zero (nnf matrix .neg))))
      (.mem .zero U :: indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have h4 := seqWidth_cons_le (.and (substNNF x .zero (nnf matrix .pos)) (.nmem .zero U))
      (.mem .zero U :: indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have h5 : seqWidth [.mem .zero U, dualNNF (.mem .zero U)] ≤ 2 * U + 12 := by
    simp [seqWidth, groupWidth_eq, listSum, dualNNF, nnfLen, termLen]; omega
  have hs1 : "Exists".length = 6 := rfl
  have hs2 : "Or0".length = 3 := rfl
  have hs3 : "And".length = 3 := rfl
  have hs4 : "Ax1".length = 3 := rfl
  simp only [hs1, hs2, hs3, hs4, groupWidth_eq, List.length, listSum, seqWidth_nil, nnfLen, termLen] at *
  omega

private def rwIndStep (Δ : List NNFForm) (x U : Nat) (matrix : Form)
    (hfrees : freeForTerm x (.succ (.var x)) matrix = true)
    (hfresh : ∀ q ∈ Δ, x ∉ freeVarsNNF q)
    (pStep : RWProof (Δ ++ [nnf (.all x (.imp matrix (substForm x (.succ (.var x)) matrix))) .pos])) :
    RWProof (.all x (.or (.nmem (.var x) U) (.mem (.succ (.var x)) U)) ::
      indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)])) :=
  let M := nnf matrix .pos
  let nM := nnf matrix .neg
  let atom := NNFForm.mem (.var x) U
  let nAtom := NNFForm.nmem (.var x) U
  let dEqBody := NNFForm.or (.and M nAtom) (.and atom nM)
  let Γ := indDEquiv x U matrix :: (Δ ++ [.all x M])
  let succM := substNNF x (.succ (.var x)) M
  let allStep := NNFForm.all x (.or nM succM)
  have hStepEq : nnf (.all x (.imp matrix (substForm x (.succ (.var x)) matrix))) .pos = allStep := by
    simp only [nnf, nnf_substForm, allStep, nM, succM, M]
  let sideStep := nAtom :: .mem (.succ (.var x)) U :: Γ
  let pStep0 : RWProof (allStep :: sideStep) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_append, List.mem_singleton] at hg
      simp only [sideStep, Γ, List.mem_cons, List.mem_append]
      rcases hg with hΔ | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hΔ))))
      · exact Or.inl hStepEq) pStep
  let pS2a : RWProof (M :: sideStep) :=
    rwWeaken (fun g hg => by
      simp only [sideStep, Γ, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · have : dualNNF (NNFForm.all x (.and (.or (dualNNF M) (.mem (.var x) U)) (.or (.nmem (.var x) U) M))) =
            indDEquiv x U matrix := by
          simp only [indDEquiv, M, nnf_neg_eq_dual]
        rw [this]
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (rwIndMemToM x U M)
  let pS2b_1 : RWProof (succM :: dualNNF succM :: sideStep) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl) (rwIdentity succM)
  let pS2b_2 : RWProof (.nmem (.succ (.var x)) U :: dualNNF succM :: sideStep) :=
    rwWeaken (fun g hg => by
      simp only [sideStep, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl rfl) (RWProof.ax1 [] (.mem (.succ (.var x)) U) rfl)
  let pS2b_3 := RWProof.and (dualNNF succM :: sideStep) succM (.nmem (.succ (.var x)) U) pS2b_1 pS2b_2
  let pS2b_4 := RWProof.or0 (dualNNF succM :: sideStep)
      (.and succM (.nmem (.succ (.var x)) U))
      (.and (.mem (.succ (.var x)) U) (substNNF x (.succ (.var x)) nM)) pS2b_3
  have hSubS : substNNF x (.succ (.var x)) dEqBody =
      .or (.and succM (.nmem (.succ (.var x)) U))
          (.and (.mem (.succ (.var x)) U) (substNNF x (.succ (.var x)) nM)) := by
    simp [dEqBody, atom, nAtom, succM, substNNF, substTerm]
  have hFreeS' : freeForTermNNF x (.succ (.var x)) dEqBody = true := by
    simp only [dEqBody, atom, nAtom, freeForTermNNF, M, nM, freeForTermNNF_nnf, hfrees, Bool.and_self]
  let pS2b_5 : RWProof (indDEquiv x U matrix :: dualNNF succM :: sideStep) :=
    rwSubstHead (indDEquiv_eq x U matrix).symm (RWProof.exNum (dualNNF succM :: sideStep) x dEqBody (.succ (.var x)) hFreeS'
      (rwSubstHead hSubS.symm pS2b_4))
  let pS2b : RWProof (dualNNF succM :: sideStep) :=
    rwWeaken (fun g hg => by
      simp only [sideStep, Γ, List.mem_cons] at hg ⊢
      rcases hg with rfl | rfl | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl rfl
      · exact Or.inr h) pS2b_5
  let pS2_and : RWProof (.and M (dualNNF succM) :: sideStep) :=
    RWProof.and sideStep M (dualNNF succM) pS2a pS2b
  let pS2_ex : RWProof (dualNNF allStep :: sideStep) :=
    have hdAllStep : dualNNF allStep = .ex x (.and M (dualNNF succM)) := by
      simp [allStep, dualNNF, nM, M, nnf_neg_eq_dual, dualNNF_involutive]
    rwSubstHead hdAllStep.symm (RWProof.exNum sideStep x (.and M (dualNNF succM)) (.var x)
      (freeForTermNNF_self x _) (rwSubstHead (substNNF_self x _).symm pS2_and))
  let pS2_cut : RWProof sideStep := RWProof.cut sideStep allStep pStep0 pS2_ex
  let pS2_or : RWProof (.or nAtom (.mem (.succ (.var x)) U) :: Γ) :=
    rwJoinOr Γ nAtom (.mem (.succ (.var x)) U) pS2_cut
  have hx_Γ : ∀ q ∈ Γ, x ∉ freeVarsNNF q := by
    intro q hq
    simp only [Γ, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | hΔ | rfl
    · rw [indDEquiv_eq]; simp [freeVarsNNF]
    · exact hfresh q hΔ
    · simp [freeVarsNNF]
  RWProof.allNum Γ x (.or nAtom (.mem (.succ (.var x)) U)) x (freeForTermNNF_self x _)
    hx_Γ (by simp [freeVarsNNF])
    (rwSubstHead (substNNF_self x _).symm pS2_or)

private theorem rwIndStep_checkDomain (Δ : List NNFForm) (x U : Nat) (matrix : Form)
    (hfrees : freeForTerm x (.succ (.var x)) matrix = true)
    (hfresh : ∀ q ∈ Δ, x ∉ freeVarsNNF q)
    (pStep : RWProof (Δ ++ [nnf (.all x (.imp matrix (substForm x (.succ (.var x)) matrix))) .pos]))
    (hΓ : noShadowSeq (indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)])))
    (hAllM : noShadowingNNF [] [] (.all x (nnf matrix .pos)) = true)
    (hDomStep : checkDomain pStep) :
    checkDomain (rwIndStep Δ x U matrix hfrees hfresh pStep) := by
  have hM : noShadowingNNF [] [] (nnf matrix .pos) = true := noShadowingNNF_of_all hAllM
  have hnM : noShadowingNNF [] [] (nnf matrix .neg) = true := by
    rw [nnf_neg_eq_dual, noShadowingNNF_dual]; exact hM
  have hAllM_in : noShadowingNNF [x] [] (nnf matrix .pos) = true := by
    simp only [noShadowingNNF, Bool.and_eq_true] at hAllM; exact hAllM.2
  have hnM_in : noShadowingNNF [x] [] (nnf matrix .neg) = true := by
    rw [nnf_neg_eq_dual, noShadowingNNF_dual]; exact hAllM_in
  have hdEq : noShadowingNNF [] [] (indDEquiv x U matrix) = true := hΓ _ (List.mem_cons_self ..)
  have hSucc : noShadowingNNF [] [] (substNNF x (.succ (.var x)) (nnf matrix .pos)) = true := by
    rw [noShadowingNNF_substNNF]; exact hM
  have hdSucc : noShadowingNNF [] [] (dualNNF (substNNF x (.succ (.var x)) (nnf matrix .pos))) = true := by
    rw [noShadowingNNF_dual]; exact hSucc
  have hSuccN : noShadowingNNF [] [] (substNNF x (.succ (.var x)) (nnf matrix .neg)) = true := by
    rw [noShadowingNNF_substNNF]; exact hnM
  have hAllStep : noShadowingNNF [] [] (.all x (.or (nnf matrix .neg) (substNNF x (.succ (.var x)) (nnf matrix .pos)))) = true := by
    have h1 : noShadowingNNF [x] [] (substNNF x (.succ (.var x)) (nnf matrix .pos)) = true := by
      rw [noShadowingNNF_substNNF]; exact hAllM_in
    simp [noShadowingNNF, hnM_in, h1]
  have hdAllStep : noShadowingNNF [] [] (dualNNF (.all x (.or (nnf matrix .neg) (substNNF x (.succ (.var x)) (nnf matrix .pos))))) = true := by
    rw [noShadowingNNF_dual]; exact hAllStep
  have hExAnd : noShadowingNNF [] [] (.ex x (.and (nnf matrix .pos) (dualNNF (substNNF x (.succ (.var x)) (nnf matrix .pos))))) = true := by
    have h1 : noShadowingNNF [x] [] (dualNNF (substNNF x (.succ (.var x)) (nnf matrix .pos))) = true := by
      rw [noShadowingNNF_dual, noShadowingNNF_substNNF]; exact hAllM_in
    simp [noShadowingNNF, hAllM_in, h1]
  have hSubAnd : noShadowingNNF [] [] (substNNF x (.var x) (.and (nnf matrix .pos) (dualNNF (substNNF x (.succ (.var x)) (nnf matrix .pos))))) = true := by
    rw [noShadowingNNF_substNNF]; simp [noShadowingNNF, hM, hdSucc]
  have hAnd : noShadowingNNF [] [] (.and (nnf matrix .pos) (dualNNF (substNNF x (.succ (.var x)) (nnf matrix .pos)))) = true := by
    simp [noShadowingNNF, hM, hdSucc]
  have hExDEq : noShadowingNNF [] []
      (.ex x (.or (.and (nnf matrix .pos) (.nmem (.var x) U)) (.and (.mem (.var x) U) (nnf matrix .neg)))) = true := by
    simp [noShadowingNNF, hAllM_in, hnM_in]
  have hSubDEq : noShadowingNNF [] []
      (substNNF x (.succ (.var x)) (.or (.and (nnf matrix .pos) (.nmem (.var x) U)) (.and (.mem (.var x) U) (nnf matrix .neg)))) = true := by
    rw [noShadowingNNF_substNNF]; simp [noShadowingNNF, hM, hnM]
  have hOrS : noShadowingNNF [] []
      (.or (.and (substNNF x (.succ (.var x)) (nnf matrix .pos)) (.nmem (.succ (.var x)) U))
           (.and (.mem (.succ (.var x)) U) (substNNF x (.succ (.var x)) (nnf matrix .neg)))) = true := by
    simp [noShadowingNNF, hSucc, hSuccN]
  have hAndS : noShadowingNNF [] [] (.and (substNNF x (.succ (.var x)) (nnf matrix .pos)) (.nmem (.succ (.var x)) U)) = true := by
    simp [noShadowingNNF, hSucc]
  have hSide : noShadowSeq (.nmem (.var x) U :: .mem (.succ (.var x)) U :: indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)])) :=
    noShadowSeq_cons rfl (noShadowSeq_cons rfl hΓ)
  have hSideD := noShadowSeq_cons hdSucc hSide
  have hSubOr : noShadowingNNF [] [] (substNNF x (.var x) (.or (.nmem (.var x) U) (.mem (.succ (.var x)) U))) = true := by
    rw [noShadowingNNF_substNNF]; rfl
  unfold rwIndStep rwWeaken rwSubstHead
  refine ⟨noShadowSeq_cons (by simp [noShadowingNNF]) hΓ, noShadowSeq_cons hSubOr hΓ,
    rwJoinOr_checkDomain (noShadowSeq_cons rfl hΓ) ⟨hSide, ⟨noShadowSeq_cons hAllStep hSide, hDomStep⟩,
      noShadowSeq_cons hdAllStep hSide, noShadowSeq_cons hExAnd hSide, noShadowSeq_cons hSubAnd hSide,
      noShadowSeq_cons hAnd hSide, ⟨noShadowSeq_cons hM hSide, rwIndMemToM_checkDomain x U _ hM hAllM⟩,
      hSideD, noShadowSeq_cons hdEq hSideD, noShadowSeq_cons hExDEq hSideD, noShadowSeq_cons hSubDEq hSideD,
      noShadowSeq_cons hOrS hSideD, noShadowSeq_cons hAndS hSideD,
      ⟨noShadowSeq_cons hSucc hSideD, rwIdentity_checkDomain _ hSucc⟩,
      ⟨noShadowSeq_cons rfl hSideD, noShadowSeq_cons rfl (noShadowSeq_cons rfl noShadowSeq_nil)⟩⟩⟩

private theorem rwIndStep_rwLen_le (Δ : List NNFForm) (x U : Nat) (matrix : Form)
    (hfrees : freeForTerm x (.succ (.var x)) matrix = true)
    (hfresh : ∀ q ∈ Δ, x ∉ freeVarsNNF q)
    (pStep : RWProof (Δ ++ [nnf (.all x (.imp matrix (substForm x (.succ (.var x)) matrix))) .pos])) :
    let Γ := indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)])
    let M := nnf matrix .pos
    let S := substNNF x (.succ (.var x)) M
    rwLen (rwIndStep Δ x U matrix hfrees hfresh pStep) ≤
      rwLen pStep + rwLen (rwIndMemToM x U M) + rwLen (rwIdentity S) +
      40 * seqWidth Γ + 120 * (nnfLen M + nnfLen S + x + U + 12) := by
  have hdM := nnfLen_dual_le (nnf matrix .pos)
  have hSd := nnfLen_dual_le (substNNF x (.succ (.var x)) (nnf matrix .pos))
  have hnM : nnfLen (nnf matrix .neg) ≤ 2 * nnfLen (nnf matrix .pos) := by
    rw [nnf_neg_eq_dual]; exact hdM
  have hSn : nnfLen (substNNF x (.succ (.var x)) (nnf matrix .neg)) ≤ 2 * nnfLen (substNNF x (.succ (.var x)) (nnf matrix .pos)) := by
    have h1 : dualNNF (substNNF x (.succ (.var x)) (nnf matrix .pos)) = substNNF x (.succ (.var x)) (nnf matrix .neg) := by
      rw [dualNNF_substNNF, ← nnf_neg_eq_dual]
    rw [← h1]; exact hSd
  unfold rwIndStep
  dsimp only
  simp only [rwJoinOr, rwLen, rwWeaken_rwLen, rwSubstHead_rwLen]
  have hS0 := seqWidth_cons_le (.or (.nmem (.var x) U) (.mem (.succ (.var x)) U))
      (indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hS0' := seqWidth_cons_le (.or (.nmem (.var x) U) (.mem (.succ (.var x)) U))
      (.or (.nmem (.var x) U) (.mem (.succ (.var x)) U) :: indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hS0'' := seqWidth_cons_le (.or (.nmem (.var x) U) (.mem (.succ (.var x)) U))
      (.mem (.succ (.var x)) U :: indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hS1 := seqWidth_cons_le (.all x (.or (.nmem (.var x) U) (.mem (.succ (.var x)) U)))
      (indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hS2 := seqWidth_cons_le (.mem (.succ (.var x)) U)
      (indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hS3 := seqWidth_cons_le (.nmem (.var x) U)
      (.mem (.succ (.var x)) U :: indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hS4 := seqWidth_cons_le (dualNNF (substNNF x (.succ (.var x)) (nnf matrix .pos)))
      (.nmem (.var x) U :: .mem (.succ (.var x)) U :: indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hS5 := seqWidth_cons_le (.ex x (.and (nnf matrix .pos) (dualNNF (substNNF x (.succ (.var x)) (nnf matrix .pos)))))
      (.nmem (.var x) U :: .mem (.succ (.var x)) U :: indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hS6 := seqWidth_cons_le (.and (nnf matrix .pos) (dualNNF (substNNF x (.succ (.var x)) (nnf matrix .pos))))
      (.nmem (.var x) U :: .mem (.succ (.var x)) U :: indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hS7 := seqWidth_cons_le (.ex x (.or (.and (nnf matrix .pos) (.nmem (.var x) U)) (.and (.mem (.var x) U) (nnf matrix .neg))))
      (dualNNF (substNNF x (.succ (.var x)) (nnf matrix .pos)) :: .nmem (.var x) U :: .mem (.succ (.var x)) U ::
        indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hS8 := seqWidth_cons_le (.or (.and (substNNF x (.succ (.var x)) (nnf matrix .pos)) (.nmem (.succ (.var x)) U))
      (.and (.mem (.succ (.var x)) U) (substNNF x (.succ (.var x)) (nnf matrix .neg))))
      (dualNNF (substNNF x (.succ (.var x)) (nnf matrix .pos)) :: .nmem (.var x) U :: .mem (.succ (.var x)) U ::
        indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hS9 := seqWidth_cons_le (.and (substNNF x (.succ (.var x)) (nnf matrix .pos)) (.nmem (.succ (.var x)) U))
      (dualNNF (substNNF x (.succ (.var x)) (nnf matrix .pos)) :: .nmem (.var x) U :: .mem (.succ (.var x)) U ::
        indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hAx : seqWidth [.mem (.succ (.var x)) U, dualNNF (.mem (.succ (.var x)) U)] ≤ 2 * x + 2 * U + 16 := by
    simp [seqWidth, groupWidth_eq, listSum, dualNNF, nnfLen, termLen]; omega
  have hs1 : "All".length = 3 := rfl
  have hs2 : "Cut".length = 3 := rfl
  have hs3 : "Exists".length = 6 := rfl
  have hs4 : "And".length = 3 := rfl
  have hs5 : "Or0".length = 3 := rfl
  have hs5' : "Or1".length = 3 := rfl
  have hs6 : "Ax1".length = 3 := rfl
  simp only [hs1, hs2, hs3, hs4, hs5, hs5', hs6, groupWidth_eq, List.length, listSum, seqWidth_nil, nnfLen, termLen] at *
  omega

private def rwIndGoal (Δ : List NNFForm) (x U : Nat) (matrix : Form)
    (hfresh : ∀ q ∈ Δ, x ∉ freeVarsNNF q) :
    RWProof (.ex x (.nmem (.var x) U) :: indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)])) :=
  let M := nnf matrix .pos
  let nAtom := NNFForm.nmem (.var x) U
  let Γ := indDEquiv x U matrix :: (Δ ++ [.all x M])
  have hx_Γ : ∀ q ∈ Γ, x ∉ freeVarsNNF q := by
    intro q hq
    simp only [Γ, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | hΔ | rfl
    · rw [indDEquiv_eq]; simp [freeVarsNNF]
    · exact hfresh q hΔ
    · simp [freeVarsNNF]
  let p0 : RWProof (nAtom :: M :: Γ) :=
    rwWeaken (fun g hg => by
      simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · have : dualNNF (NNFForm.all x (.and (.or (dualNNF M) (.mem (.var x) U)) (.or (.nmem (.var x) U) M))) =
            indDEquiv x U matrix := by
          simp only [indDEquiv, M, nnf_neg_eq_dual]
        rw [this]
        exact Or.inr (Or.inr (Or.inl rfl))) (rwIndMemToM x U M)
  let p1 : RWProof (.ex x nAtom :: M :: Γ) :=
    RWProof.exNum (M :: Γ) x nAtom (.var x) (freeForTermNNF_self x _)
      (rwSubstHead (substNNF_self x _).symm p0)
  let p2 : RWProof (M :: .ex x nAtom :: Γ) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons] at hg ⊢
      rcases hg with rfl | rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)) p1
  let p3 : RWProof (.all x M :: .ex x nAtom :: Γ) :=
    RWProof.allNum (.ex x nAtom :: Γ) x M x (freeForTermNNF_self x _)
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hΓ
        · simp [freeVarsNNF]
        · exact hx_Γ q hΓ)
      (by simp [freeVarsNNF])
      (rwSubstHead (substNNF_self x _).symm p2)
  rwWeaken (fun g hg => by
    simp only [List.mem_cons] at hg
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    rcases hg with rfl | rfl | h
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
    · simp only [Γ, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
      exact Or.inr h) p3

private theorem rwIndGoal_checkDomain (Δ : List NNFForm) (x U : Nat) (matrix : Form)
    (hfresh : ∀ q ∈ Δ, x ∉ freeVarsNNF q)
    (hΓ : noShadowSeq (indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)])))
    (hAllM : noShadowingNNF [] [] (.all x (nnf matrix .pos)) = true) :
    checkDomain (rwIndGoal Δ x U matrix hfresh) := by
  have hM : noShadowingNNF [] [] (nnf matrix .pos) = true := noShadowingNNF_of_all hAllM
  have hEx : noShadowingNNF [] [] (.ex x (.nmem (.var x) U)) = true := rfl
  have hSubM : noShadowingNNF [] [] (substNNF x (.var x) (nnf matrix .pos)) = true := by
    rw [noShadowingNNF_substNNF]; exact hM
  have hSubN : noShadowingNNF [] [] (substNNF x (.var x) (.nmem (.var x) U)) = true := by
    rw [noShadowingNNF_substNNF]; rfl
  unfold rwIndGoal rwWeaken rwSubstHead
  exact ⟨noShadowSeq_cons hEx hΓ, noShadowSeq_cons hAllM (noShadowSeq_cons hEx hΓ),
    noShadowSeq_cons hSubM (noShadowSeq_cons hEx hΓ),
    noShadowSeq_cons hM (noShadowSeq_cons hEx hΓ),
    noShadowSeq_cons hEx (noShadowSeq_cons hM hΓ),
    noShadowSeq_cons hSubN (noShadowSeq_cons hM hΓ),
    noShadowSeq_cons rfl (noShadowSeq_cons hM hΓ),
    rwIndMemToM_checkDomain x U _ hM hAllM⟩

private theorem rwIndGoal_rwLen_le (Δ : List NNFForm) (x U : Nat) (matrix : Form)
    (hfresh : ∀ q ∈ Δ, x ∉ freeVarsNNF q) :
    let Γ := indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)])
    rwLen (rwIndGoal Δ x U matrix hfresh) ≤
      rwLen (rwIndMemToM x U (nnf matrix .pos)) +
      8 * seqWidth Γ + 20 * (nnfLen (nnf matrix .pos) + x + U + 10) := by
  unfold rwIndGoal
  dsimp only
  simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen]
  have h1 := seqWidth_cons_le (.ex x (.nmem (.var x) U))
      (indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have h2 := seqWidth_cons_le (.all x (nnf matrix .pos))
      (.ex x (.nmem (.var x) U) :: indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have h3 := seqWidth_cons_le (nnf matrix .pos)
      (indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have h4 := seqWidth_cons_le (.ex x (.nmem (.var x) U))
      (nnf matrix .pos :: indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hs1 : "All".length = 3 := rfl
  have hs2 : "Exists".length = 6 := rfl
  simp only [hs1, hs2, groupWidth_eq, List.length, listSum, nnfLen, termLen] at *
  omega

/-- Constructive arithmetic induction in `RWProof` via `CA` + `IA`
    (exact formalization of `tree3_sequent_translation.derive_induction`). -/
def rwDeriveInd (Δ : List NNFForm) (x : Nat) (matrix : Form)
    (harith : isArithmetic matrix = true)
    (hfree0 : freeForTerm x .zero matrix = true)
    (hfrees : freeForTerm x (.succ (.var x)) matrix = true)
    (hfresh : ∀ q ∈ Δ, x ∉ freeVarsNNF q)
    (pBase : RWProof (Δ ++ [nnf (substForm x .zero matrix) .pos]))
    (pStep : RWProof (Δ ++ [nnf (.all x (.imp matrix (substForm x (.succ (.var x)) matrix))) .pos])) :
    RWProof (Δ ++ [.all x (nnf matrix .pos)]) :=
  let U := indFreshSet matrix Δ
  let M := nnf matrix .pos
  let nAtom := NNFForm.nmem (.var x) U
  let dEquiv := indDEquiv x U matrix
  let Γ := dEquiv :: (Δ ++ [.all x M])
  let brBase := rwIndBase Δ x U matrix hfree0 pBase
  let brStep := rwIndStep Δ x U matrix hfrees hfresh pStep
  let brGoal := rwIndGoal Δ x U matrix hfresh
  let pIA1 := RWProof.and Γ (.mem .zero U) (.all x (.or nAtom (.mem (.succ (.var x)) U))) brBase brStep
  let indBodyDual := NNFForm.and (.and (.mem .zero U) (.all x (.or nAtom (.mem (.succ (.var x)) U)))) (.ex x nAtom)
  let pIA2 : RWProof (indBodyDual :: Γ) := RWProof.and Γ _ (.ex x nAtom) pIA1 brGoal
  have hdIA : dualNNF (inductionForm x U) = .exSet U indBodyDual := by
    simp [inductionForm, nnf, dualNNF, indBodyDual, nAtom]
  let pIA3 : RWProof (dualNNF (inductionForm x U) :: Γ) :=
    rwSubstHead hdIA.symm (RWProof.exSet Γ U indBodyDual U (freeForSetNNF_self U _)
      (rwSubstHead (substSetNNF_self U _).symm pIA2))
  let pΓ : RWProof Γ := RWProof.cut Γ (inductionForm x U) (RWProof.ia Γ x U) pIA3
  have hU_ΔM : ∀ q ∈ Δ ++ [.all x M], U ∉ freeSetVarsNNF q := by
    intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hΔ | rfl
    · exact indFreshSet_not_ctx matrix Δ q hΔ
    · intro hm
      have hm' : U ∈ freeSetVars matrix := (mem_freeSetVarsNNF_nnf U matrix .pos).mp hm
      exact indFreshSet_not_allSetVars matrix Δ (freeSetVars_subset_allSetVars hm')
  have hdCA : dualNNF (nnf (compForm x matrix U) .pos) = .allSet U dEquiv := by
    simp [compForm, nnf, dualNNF, dEquiv, indDEquiv, nnf_neg_eq_dual, dualNNF_involutive]
  let pCA_neg : RWProof (dualNNF (nnf (compForm x matrix U) .pos) :: (Δ ++ [.all x M])) :=
    rwSubstHead hdCA.symm (RWProof.allSet (Δ ++ [.all x M]) U dEquiv U (freeForSetNNF_self U _)
      hU_ΔM (by simp [freeSetVarsNNF])
      (rwSubstHead (substSetNNF_self U _).symm pΓ))
  let pCA_pos : RWProof (nnf (compForm x matrix U) .pos :: (Δ ++ [.all x M])) :=
    RWProof.ca (Δ ++ [.all x M]) x matrix U harith (indFreshSet_not_allSetVars matrix Δ)
  RWProof.cut (Δ ++ [.all x M]) (nnf (compForm x matrix U) .pos) pCA_pos pCA_neg

theorem rwDeriveInd_checkDomain (Δ : List NNFForm) (x : Nat) (matrix : Form)
    (harith : isArithmetic matrix = true)
    (hfree0 : freeForTerm x .zero matrix = true)
    (hfrees : freeForTerm x (.succ (.var x)) matrix = true)
    (hfresh : ∀ q ∈ Δ, x ∉ freeVarsNNF q)
    (pBase : RWProof (Δ ++ [nnf (substForm x .zero matrix) .pos]))
    (pStep : RWProof (Δ ++ [nnf (.all x (.imp matrix (substForm x (.succ (.var x)) matrix))) .pos]))
    (hΔ : noShadowSeq Δ)
    (hAllM : noShadowingNNF [] [] (.all x (nnf matrix .pos)) = true)
    (hDomBase : checkDomain pBase)
    (hDomStep : checkDomain pStep) :
    checkDomain (rwDeriveInd Δ x matrix harith hfree0 hfrees hfresh pBase pStep) := by
  let U := indFreshSet matrix Δ
  have hM : noShadowingNNF [] [] (nnf matrix .pos) = true := noShadowingNNF_of_all hAllM
  have hAllM_in : noShadowingNNF [x] [] (nnf matrix .pos) = true := by
    simp only [noShadowingNNF, Bool.and_eq_true] at hAllM; exact hAllM.2
  have hnM_in : noShadowingNNF [x] [] (nnf matrix .neg) = true := by
    rw [nnf_neg_eq_dual, noShadowingNNF_dual]; exact hAllM_in
  have hdEq : noShadowingNNF [] [] (indDEquiv x U matrix) = true := by
    rw [indDEquiv_eq]; simp [noShadowingNNF, hAllM_in, hnM_in]
  have hU_not_M : U ∉ allSetVarsNNF (nnf matrix .pos) := by
    intro hm; exact indFreshSet_not_allSetVars matrix Δ ((mem_allSetVarsNNF_nnf U matrix .pos).mp hm)
  have hCA_ns : noShadowingNNF [] [] (nnf (compForm x matrix U) .pos) = true := by
    have haux : ∀ (ns ss : List Nat) (f : NNFForm),
        U ∉ allSetVarsNNF f → noShadowingNNF ns ss f = true → noShadowingNNF ns (U :: ss) f = true := by
      intro ns ss f
      induction f generalizing ns ss with
      | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => intro _ _; rfl
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
          intro hf hn
          simp only [allSetVarsNNF, List.mem_append, not_or] at hf
          simp only [noShadowingNNF, Bool.and_eq_true] at hn ⊢
          exact ⟨ih1 ns ss hf.1 hn.1, ih2 ns ss hf.2 hn.2⟩
      | all y b ih | ex y b ih =>
          intro hf hn
          simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hn ⊢
          exact ⟨hn.1, ih (y :: ns) ss hf hn.2⟩
      | allSet Y b ih | exSet Y b ih =>
          intro hf hn
          simp only [allSetVarsNNF, List.mem_cons, not_or] at hf
          simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hn ⊢
          refine ⟨?_, ?_⟩
          · intro hm; rcases List.mem_cons.mp hm with rfl | htl
            · exact hf.1 rfl
            · exact hn.1 htl
          · exact noShadowingNNF_mono (fun _ h => h) (fun Z hZ => by
              simp only [List.mem_cons] at hZ ⊢
              rcases hZ with rfl | rfl | htl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr htl)) (ih ns (Y :: ss) hf.2 hn.2)
    have hM_u := haux [x] [] (nnf matrix .pos) hU_not_M hAllM_in
    have hnM_u : noShadowingNNF [x] [U] (nnf matrix .neg) = true := by
      rw [nnf_neg_eq_dual, noShadowingNNF_dual]; exact hM_u
    simp [compForm, nnf, noShadowingNNF, hM_u, hnM_u]
  have hdCA_ns : noShadowingNNF [] [] (dualNNF (nnf (compForm x matrix U) .pos)) = true := by
    rw [noShadowingNNF_dual]; exact hCA_ns
  have hAllU_dEq : noShadowingNNF [] [] (.allSet U (indDEquiv x U matrix)) = true := by
    have h1 := hdCA_ns
    simp only [compForm, nnf, dualNNF, indDEquiv, nnf_neg_eq_dual, dualNNF_involutive] at h1 ⊢
    exact h1
  have hSubU_dEq : noShadowingNNF [] [] (substSetNNF U U (indDEquiv x U matrix)) = true := by
    rw [noShadowingNNF_substSetNNF]; exact hdEq
  have hΔM : noShadowSeq (Δ ++ [.all x (nnf matrix .pos)]) := by
    intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact hΔ q hq
    · exact hAllM
  have hΓ := noShadowSeq_cons hdEq hΔM
  have hIA_ns := noShadowingNNF_inductionForm x U
  have hdIA_ns : noShadowingNNF [] [] (dualNNF (inductionForm x U)) = true := by
    rw [noShadowingNNF_dual]; exact hIA_ns
  have hIndBody : noShadowingNNF [] []
      (.and (.and (.mem .zero U) (.all x (.or (.nmem (.var x) U) (.mem (.succ (.var x)) U))))
            (.ex x (.nmem (.var x) U))) = true := by
    simp [noShadowingNNF]
  have hExU_IA : noShadowingNNF [] []
      (.exSet U (.and (.and (.mem .zero U) (.all x (.or (.nmem (.var x) U) (.mem (.succ (.var x)) U))))
                      (.ex x (.nmem (.var x) U)))) = true := by
    simp [noShadowingNNF]
  have hSubU_IA : noShadowingNNF [] []
      (substSetNNF U U (.and (.and (.mem .zero U) (.all x (.or (.nmem (.var x) U) (.mem (.succ (.var x)) U))))
                             (.ex x (.nmem (.var x) U)))) = true := by
    rw [noShadowingNNF_substSetNNF]; exact hIndBody
  have hIndAnd1 : noShadowingNNF [] []
      (.and (.mem .zero U) (.all x (.or (.nmem (.var x) U) (.mem (.succ (.var x)) U)))) = true := by
    simp [noShadowingNNF]
  unfold rwDeriveInd rwSubstHead
  exact ⟨hΔM, noShadowSeq_cons hCA_ns hΔM,
    noShadowSeq_cons hdCA_ns hΔM, noShadowSeq_cons hAllU_dEq hΔM, noShadowSeq_cons hSubU_dEq hΔM,
    hΓ, noShadowSeq_cons hIA_ns hΓ, noShadowSeq_cons hdIA_ns hΓ, noShadowSeq_cons hExU_IA hΓ,
    noShadowSeq_cons hSubU_IA hΓ, noShadowSeq_cons hIndBody hΓ,
    ⟨noShadowSeq_cons hIndAnd1 hΓ,
      rwIndBase_checkDomain Δ x U matrix hfree0 pBase hΓ hAllM hDomBase,
      rwIndStep_checkDomain Δ x U matrix hfrees hfresh pStep hΓ hAllM hDomStep⟩,
    rwIndGoal_checkDomain Δ x U matrix hfresh hΓ hAllM⟩

/-- Exact unary-aware `rwLen` bound for `rwDeriveInd`. -/
theorem rwDeriveInd_rwLen_le (Δ : List NNFForm) (x : Nat) (matrix : Form)
    (harith : isArithmetic matrix = true)
    (hfree0 : freeForTerm x .zero matrix = true)
    (hfrees : freeForTerm x (.succ (.var x)) matrix = true)
    (hfresh : ∀ q ∈ Δ, x ∉ freeVarsNNF q)
    (pBase : RWProof (Δ ++ [nnf (substForm x .zero matrix) .pos]))
    (pStep : RWProof (Δ ++ [nnf (.all x (.imp matrix (substForm x (.succ (.var x)) matrix))) .pos]))
    (W : Nat)
    (hW_Δ : seqWidth Δ ≤ W)
    (hW_m : asciiLen matrix ≤ W)
    (hW_x : x ≤ W)
    (hW_0 : nnfLen (substNNF x .zero (nnf matrix .pos)) ≤ W)
    (hW_s : nnfLen (substNNF x (.succ (.var x)) (nnf matrix .pos)) ≤ W) :
    rwLen (rwDeriveInd Δ x matrix harith hfree0 hfrees hfresh pBase pStep) ≤
      rwLen pBase + rwLen pStep + 1024 * (W + 16) ^ 2 := by
  let U := indFreshSet matrix Δ
  have hU_le : U ≤ 2 * W + 1 := by
    have := indFreshSet_le matrix Δ; omega
  have hM_le : nnfLen (nnf matrix .pos) ≤ 2 * W := by
    have := nnfLen_le_four_thirds matrix .pos; omega
  have hnM_le : nnfLen (nnf matrix .neg) ≤ 2 * W := by
    have := nnfLen_le_four_thirds matrix .neg; omega
  have hMemToM := rwIndMemToM_rwLen_le x U (nnf matrix .pos)
  have hIdSucc := rwIdentity_rwLen_le (substNNF x (.succ (.var x)) (nnf matrix .pos))
  have hBase := rwIndBase_rwLen_le Δ x U matrix hfree0 pBase
  have hStep := rwIndStep_rwLen_le Δ x U matrix hfrees hfresh pStep
  have hGoal := rwIndGoal_rwLen_le Δ x U matrix hfresh
  have hSqM : (nnfLen (nnf matrix .pos) + 2) ^ 2 ≤ 4 * (W + 16) ^ 2 := by
    have h1 : nnfLen (nnf matrix .pos) + 2 ≤ 2 * (W + 16) := by omega
    have h2 : (nnfLen (nnf matrix .pos) + 2) ^ 2 ≤ (2 * (W + 16)) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_of_le h1 h1
    have h3 : (2 * (W + 16)) ^ 2 = 4 * (W + 16) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.mul_assoc, ← Nat.mul_assoc (W + 16) 2 (W + 16),
          Nat.mul_comm (W + 16) 2, Nat.mul_assoc, Nat.mul_assoc 2 2]
    omega
  have hSqS : (nnfLen (substNNF x (.succ (.var x)) (nnf matrix .pos)) + 2) ^ 2 ≤ (W + 16) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_of_le (by omega) (by omega)
  have hLinW : 16 * (W + 16) ≤ (W + 16) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right (W + 16) (by omega)
  have hdEq_len : nnfLen (indDEquiv x U matrix) ≤ 8 * W + 4 * U + 24 := by
    rw [indDEquiv_eq]; simp [nnfLen, termLen]; omega
  have hSeq_ΔM := seqWidth_append_singleton Δ (.all x (nnf matrix .pos))
  have hSeq_Γ := seqWidth_cons_le (indDEquiv x U matrix) (Δ ++ [.all x (nnf matrix .pos)])
  have hCA_len : nnfLen (nnf (compForm x matrix U) .pos) ≤ 8 * W + 4 * U + 24 := by
    simp [compForm, nnf, nnfLen, termLen]; omega
  have hIA_len : nnfLen (inductionForm x U) ≤ 6 * x + 6 * U + 40 := by
    simp [inductionForm, nnf, nnfLen, termLen]; omega
  unfold rwDeriveInd
  dsimp only
  simp only [rwLen, rwSubstHead_rwLen]
  have hS1 := seqWidth_cons_le (nnf (compForm x matrix U) .pos) (Δ ++ [.all x (nnf matrix .pos)])
  have hS2 := seqWidth_cons_le (.allSet U (indDEquiv x U matrix)) (Δ ++ [.all x (nnf matrix .pos)])
  have hS3 := seqWidth_cons_le (inductionForm x U) (indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hS4 := seqWidth_cons_le (.exSet U (.and (.and (.mem .zero U) (.all x (.or (.nmem (.var x) U) (.mem (.succ (.var x)) U)))) (.ex x (.nmem (.var x) U))))
      (indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hS5 := seqWidth_cons_le (.and (.and (.mem .zero U) (.all x (.or (.nmem (.var x) U) (.mem (.succ (.var x)) U)))) (.ex x (.nmem (.var x) U)))
      (indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hS6 := seqWidth_cons_le (.and (.mem .zero U) (.all x (.or (.nmem (.var x) U) (.mem (.succ (.var x)) U))))
      (indDEquiv x U matrix :: (Δ ++ [.all x (nnf matrix .pos)]))
  have hs1 : "Cut".length = 3 := rfl
  have hs2 : "CA".length = 2 := rfl
  have hs3 : "All".length = 3 := rfl
  have hs4 : "IA".length = 2 := rfl
  have hs5 : "Exists".length = 6 := rfl
  have hs6 : "And".length = 3 := rfl
  simp only [hs1, hs2, hs3, hs4, hs5, hs6, groupWidth_eq, List.length, listSum, nnfLen, termLen] at *
  dsimp only [U] at *
  omega

/-! ### 3C. Constructive Natural-Order `Π¹₁` Bar Induction (`rwDeriveBarNatPi11`, matching `tree3_rw_bar.bar_tree`) -/

theorem substSet_substVar_len_le (x n Y S : Nat) (f : NNFForm) :
    nnfLen (substSetNNF Y S (substNNF x (.var n) f)) ≤ nnfLen f * (n + S + 4) := by
  let M := n + S + 4
  have hM : 4 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hnM : n + 2 ≤ M := by omega
  have hSM : S + 2 ≤ M := by omega
  change nnfLen (substSetNNF Y S (substNNF x (.var n) f)) ≤ nnfLen f * M
  induction f with
  | eq a b =>
      have ha := Nat.le_trans (substTerm_var_len_le x n a) (Nat.mul_le_mul_left _ hnM)
      have hb := Nat.le_trans (substTerm_var_len_le x n b) (Nat.mul_le_mul_left _ hnM)
      simp only [substNNF, substSetNNF, nnfLen]
      have h1 : (1 + termLen a + termLen b) * M = M + termLen a * M + termLen b * M := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | neq a b =>
      have ha := Nat.le_trans (substTerm_var_len_le x n a) (Nat.mul_le_mul_left _ hnM)
      have hb := Nat.le_trans (substTerm_var_len_le x n b) (Nat.mul_le_mul_left _ hnM)
      simp only [substNNF, substSetNNF, nnfLen]
      have h1 : (2 + termLen a + termLen b) * M = 2 * M + termLen a * M + termLen b * M := by
        rw [Nat.add_mul, Nat.add_mul]
      omega
  | mem t Z =>
      have ht := Nat.le_trans (substTerm_var_len_le x n t) (Nat.mul_le_mul_left _ hnM)
      have h1 : (1 + termLen t + (Z + 2)) * M = M + termLen t * M + (Z + 2) * M := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hZ1 : Z + 2 ≤ (Z + 2) * M := by have := Nat.mul_le_mul_left (Z + 2) hM1; omega
      have hZ2 : S + 2 ≤ (Z + 2) * M := by have := Nat.mul_le_mul_right M (by omega : 1 ≤ Z + 2); omega
      by_cases hZY : Z = Y
      · subst hZY; simp only [substNNF, substSetNNF, beq_self_eq_true, ↓reduceIte, nnfLen]; omega
      · simp only [substNNF, substSetNNF, beq_false_of_ne hZY, Bool.false_eq_true, ↓reduceIte, nnfLen]; omega
  | nmem t Z =>
      have ht := Nat.le_trans (substTerm_var_len_le x n t) (Nat.mul_le_mul_left _ hnM)
      have h1 : (2 + termLen t + (Z + 2)) * M = 2 * M + termLen t * M + (Z + 2) * M := by
        rw [Nat.add_mul, Nat.add_mul]
      have hZ1 : Z + 2 ≤ (Z + 2) * M := by have := Nat.mul_le_mul_left (Z + 2) hM1; omega
      have hZ2 : S + 2 ≤ (Z + 2) * M := by have := Nat.mul_le_mul_right M (by omega : 1 ≤ Z + 2); omega
      by_cases hZY : Z = Y
      · subst hZY; simp only [substNNF, substSetNNF, beq_self_eq_true, ↓reduceIte, nnfLen]; omega
      · simp only [substNNF, substSetNNF, beq_false_of_ne hZY, Bool.false_eq_true, ↓reduceIte, nnfLen]; omega
  | and a b iha ihb | or a b iha ihb =>
      simp only [substNNF, substSetNNF, nnfLen]
      have h1 : (1 + nnfLen a + nnfLen b) * M = M + nnfLen a * M + nnfLen b * M := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | all y body ih | ex y body ih =>
      by_cases hyx : y = x
      · subst hyx
        simp only [substNNF, beq_self_eq_true, ↓reduceIte, substSetNNF, nnfLen]
        have hbody : nnfLen (substSetNNF Y S body) ≤ nnfLen body * M :=
          Nat.le_trans (substSetNNF_len_le Y S body) (Nat.mul_le_mul_left _ hSM)
        have hyM : y + 2 ≤ (y + 2) * M := by have := Nat.mul_le_mul_left (y + 2) hM1; omega
        have h1 : (1 + (y + 2) + nnfLen body) * M = M + (y + 2) * M + nnfLen body * M := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      · simp only [substNNF, beq_false_of_ne hyx, Bool.false_eq_true, ↓reduceIte, substSetNNF, nnfLen]
        have hyM : y + 2 ≤ (y + 2) * M := by have := Nat.mul_le_mul_left (y + 2) hM1; omega
        have h1 : (1 + (y + 2) + nnfLen body) * M = M + (y + 2) * M + nnfLen body * M := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
  | allSet Z body ih | exSet Z body ih =>
      by_cases hZY : Z = Y
      · subst hZY
        simp only [substNNF, substSetNNF, beq_self_eq_true, ↓reduceIte, nnfLen]
        have hbody : nnfLen (substNNF x (.var n) body) ≤ nnfLen body * M :=
          Nat.le_trans (substNNF_len_le x (.var n) body) (Nat.mul_le_mul_left _ hnM)
        have hZM : Z + 2 ≤ (Z + 2) * M := by have := Nat.mul_le_mul_left (Z + 2) hM1; omega
        have h1 : (1 + (Z + 2) + nnfLen body) * M = M + (Z + 2) * M + nnfLen body * M := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      · simp only [substNNF, substSetNNF, beq_false_of_ne hZY, Bool.false_eq_true, ↓reduceIte, nnfLen]
        have hZM : Z + 2 ≤ (Z + 2) * M := by have := Nat.mul_le_mul_left (Z + 2) hM1; omega
        have h1 : (1 + (Z + 2) + nnfLen body) * M = M + (Z + 2) * M + nnfLen body * M := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega

def barRel (x y slack : Nat) : Form :=
  .ex slack (.eq (.succ (.add (.var y) (.var slack))) (.var x))

def barProg (x Y : Nat) (body : Form) (y slack : Nat) : NNFForm :=
  nnf (.all x (.imp (.all y (.imp (barRel x y slack) (substForm x (.var y) (.allSet Y body))))
                    (.allSet Y body))) .pos

def barMNum (x y slack : Nat) (body : Form) : Nat :=
  maxListNat (x :: y :: slack :: allVars body)

def barMSet (Y U : Nat) (body : Form) : Nat :=
  maxListNat (Y :: U :: allSetVars body)

theorem barRel_natural (x y slack : Nat) (hxy : x ≠ y) (hxs : x ≠ slack) (hys : y ≠ slack) :
    naturalRelation (barRel x y slack) y x = true := by
  unfold naturalRelation barRel
  have h1 : (x == y) = false := beq_false_of_ne hxy
  have h2 : (slack == x) = false := beq_false_of_ne (Ne.symm hxs)
  have h3 : (slack == y) = false := beq_false_of_ne (Ne.symm hys)
  simp [h1, h2, h3]

theorem nnf_naturalBarInstance_eq (x Y : Nat) (body : Form) (y slack U : Nat) :
    nnf (naturalBarInstance x (.allSet Y body) y slack U) .pos =
      .or (dualNNF (biWF x y U (barRel x y slack)))
          (.or (dualNNF (barProg x Y body y slack)) (.all x (.allSet Y (nnf body .pos)))) := by
  have hwf : nnf (.allSet U (.imp (.all x (.imp (.all y (.imp (barRel x y slack)
      (substForm x (.var y) (.mem (.var x) U)))) (.mem (.var x) U))) (.all x (.mem (.var x) U)))) .neg =
      dualNNF (biWF x y U (barRel x y slack)) := by
    rw [nnf_neg_eq_dual]
    unfold biWF
    simp [substForm, substTerm]
  have hpr : nnf (.all x (.imp (.all y (.imp (barRel x y slack)
      (substForm x (.var y) (.allSet Y body)))) (.allSet Y body))) .neg =
      dualNNF (barProg x Y body y slack) := by
    rw [nnf_neg_eq_dual]; rfl
  unfold naturalBarInstance
  rw [nnf, nnf]
  exact congrArg (fun p => NNFForm.or p _) hwf |>.trans
    (congrArg (NNFForm.or _) (congrArg (fun q => NNFForm.or q _) hpr))

private theorem bar_not_mem_allVars {v x y slack : Nat} {body : Form}
    (hv : barMNum x y slack body < v) :
    v ≠ x ∧ v ≠ y ∧ v ≠ slack ∧ v ∉ allVars body := by
  have hx : x ≤ barMNum x y slack body := le_maxListNat_of_mem (by simp)
  have hy : y ≤ barMNum x y slack body := le_maxListNat_of_mem (by simp)
  have hs : slack ≤ barMNum x y slack body := le_maxListNat_of_mem (by simp)
  refine ⟨by omega, by omega, by omega, fun hm => ?_⟩
  have hb : v ≤ barMNum x y slack body := le_maxListNat_of_mem (by simp [hm])
  omega

private theorem bar_not_mem_allSetVars {S Y U : Nat} {body : Form}
    (hS : barMSet Y U body < S) :
    S ≠ Y ∧ S ≠ U ∧ S ∉ allSetVars body := by
  have hY : Y ≤ barMSet Y U body := le_maxListNat_of_mem (by simp)
  have hU : U ≤ barMSet Y U body := le_maxListNat_of_mem (by simp)
  refine ⟨by omega, by omega, fun hm => ?_⟩
  have hb : S ≤ barMSet Y U body := le_maxListNat_of_mem (by simp [hm])
  omega

private theorem barRel_freeSetVars (x y slack : Nat) :
    freeSetVars (barRel x y slack) = [] := rfl

private theorem barRel_allSetVars (x y slack : Nat) :
    allSetVars (barRel x y slack) = [] := rfl

/-- Helper 2a for `rwDeriveBarNatPi11`: derives `[.all y (.or (dualNNF atA) (.allSet Y (substNNF x (.var y) B))), biCounter]`. -/
private def rwBarSub2a (x Y Z y a slack : Nat) (B : NNFForm)
    (hZ_B : Z ∉ allSetVarsNNF B) :
    let rel := barRel x y slack
    let atA := nnf (substForm x (.var a) rel) .pos
    RWProof [.all y (.or (dualNNF atA) (.allSet Y (substNNF x (.var y) B))),
             biCounter x Y Z y a rel B] :=
  let rel := barRel x y slack
  let atA := nnf (substForm x (.var a) rel) .pos
  let By := substNNF x (.var y) B
  let cnt := biCounter x Y Z y a rel B
  let pA : RWProof [atA, dualNNF atA, By] :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl) (rwIdentity atA)
  let pB : RWProof [dualNNF By, dualNNF atA, By] :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)) (rwIdentity By)
  let pAnd : RWProof [.and atA (dualNNF By), dualNNF atA, By] :=
    RWProof.and [dualNNF atA, By] atA (dualNNF By) pA pB
  have hZ_atA : Z ∉ freeSetVarsNNF (dualNNF atA) := by
    rw [mem_freeSetVarsNNF_dual, mem_freeSetVarsNNF_nnf]
    intro hm
    have : freeSetVars (substForm x (.var a) rel) = [] := by
      unfold rel barRel; by_cases hsx : slack = x <;> simp [substForm, hsx, freeSetVars]
    rw [this] at hm; cases hm
  have hZ_By : Z ∉ freeSetVarsNNF By := by
    intro hm
    exact hZ_B (freeSetVarsNNF_subset_allSetVarsNNF (mem_freeSetVarsNNF_substNNF.mp hm))
  let pAllZ : RWProof [.allSet Z (.and atA (dualNNF By)), dualNNF atA, By] :=
    RWProof.allSet [dualNNF atA, By] Z (.and atA (dualNNF By)) Z (freeForSetNNF_self Z _)
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hZ_atA
        · exact hZ_By)
      (by simp [freeSetVarsNNF])
      (rwSubstHead (substSetNNF_self Z _).symm pAnd)
  let pExY : RWProof [.exSet Y (.allSet Z (.and atA (dualNNF By))), dualNNF atA, By] :=
    RWProof.exSet [dualNNF atA, By] Y (.allSet Z (.and atA (dualNNF By))) Y (freeForSetNNF_self Y _)
      (rwSubstHead (substSetNNF_self Y _).symm pAllZ)
  let pExy : RWProof [cnt, dualNNF atA, By] :=
    RWProof.exNum [dualNNF atA, By] y (.exSet Y (.allSet Z (.and atA (dualNNF By)))) (.var y)
      (freeForTermNNF_self y _) (rwSubstHead (substNNF_self y _).symm pExY)
  let pSwap1 : RWProof [By, dualNNF atA, cnt] :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl) pExy
  have hY_atA : Y ∉ freeSetVarsNNF (dualNNF atA) := by
    rw [mem_freeSetVarsNNF_dual, mem_freeSetVarsNNF_nnf]
    intro hm
    have : freeSetVars (substForm x (.var a) rel) = [] := by
      unfold rel barRel; by_cases hsx : slack = x <;> simp [substForm, hsx, freeSetVars]
    rw [this] at hm; cases hm
  let pAllY : RWProof [.allSet Y By, dualNNF atA, cnt] :=
    RWProof.allSet [dualNNF atA, cnt] Y By Y (freeForSetNNF_self Y _)
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hY_atA
        · simp [cnt, biCounter, freeSetVarsNNF])
      (by simp [freeSetVarsNNF])
      (rwSubstHead (substSetNNF_self Y _).symm pSwap1)
  let pSwap2 : RWProof [dualNNF atA, .allSet Y By, cnt] :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)) pAllY
  let pOr : RWProof [.or (dualNNF atA) (.allSet Y By), cnt] :=
    rwJoinOr [cnt] (dualNNF atA) (.allSet Y By) pSwap2
  RWProof.allNum [cnt] y (.or (dualNNF atA) (.allSet Y By)) y (freeForTermNNF_self y _)
    (fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq; simp [cnt, biCounter, freeVarsNNF])
    (by simp [freeVarsNNF])
    (rwSubstHead (substNNF_self y _).symm pOr)

private theorem rwBarSub2a_checkDomain (x Y Z y a slack : Nat) (B : NNFForm)
    (hZ_B : Z ∉ allSetVarsNNF B) (hZY : Z ≠ Y) (hys : y ≠ slack) (hy_B : y ∉ allVarsNNF B)
    (hAllYB : noShadowingNNF [] [] (.allSet Y B) = true) :
    checkDomain (rwBarSub2a x Y Z y a slack B hZ_B) := by
  let rel := barRel x y slack
  let atA := nnf (substForm x (.var a) rel) .pos
  let By := substNNF x (.var y) B
  have hB : noShadowingNNF [] [] B = true := noShadowingNNF_of_allSet hAllYB
  have hBy : noShadowingNNF [] [] By = true := by rw [noShadowingNNF_substNNF]; exact hB
  have hdBy : noShadowingNNF [] [] (dualNNF By) = true := by rw [noShadowingNNF_dual]; exact hBy
  have hAllYBy : noShadowingNNF [] [] (.allSet Y By) = true := by
    have h1 : substNNF x (.var y) (.allSet Y B) = .allSet Y By := rfl
    rw [← h1, noShadowingNNF_substNNF]; exact hAllYB
  have hAtA_ns : ∀ ns ss, slack ∉ ns → noShadowingNNF ns ss atA = true := by
    intro ns ss hsn
    unfold atA rel barRel
    by_cases hsx : slack = x
    · subst hsx; simp [substForm, nnf, noShadowingNNF, hsn]
    · simp [substForm, beq_false_of_ne hsx, nnf, noShadowingNNF, hsn]
  have hAtA0 : noShadowingNNF [] [] atA = true := hAtA_ns [] [] (by simp)
  have hdAtA0 : noShadowingNNF [] [] (dualNNF atA) = true := by rw [noShadowingNNF_dual]; exact hAtA0
  have hAtA_y : noShadowingNNF [y] [] atA = true := hAtA_ns [y] [] (by simp [Ne.symm hys])
  have hdAtA_y : noShadowingNNF [y] [] (dualNNF atA) = true := by rw [noShadowingNNF_dual]; exact hAtA_y
  have hBy_y_ns : ∀ ns ss (f : NNFForm), y ∉ allVarsNNF f → noShadowingNNF ns ss f = true →
      noShadowingNNF (y :: ns) ss f = true := by
    intro ns ss f
    induction f generalizing ns ss with
    | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => intro _ _; rfl
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
        intro hf hn
        simp only [allVarsNNF, List.mem_append, not_or] at hf
        simp only [noShadowingNNF, Bool.and_eq_true] at hn ⊢
        exact ⟨ih1 ns ss hf.1 hn.1, ih2 ns ss hf.2 hn.2⟩
    | all z b ih | ex z b ih =>
        intro hf hn
        simp only [allVarsNNF, List.mem_cons, not_or] at hf
        simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hn ⊢
        refine ⟨?_, ?_⟩
        · intro hm; rcases List.mem_cons.mp hm with rfl | htl
          · exact hf.1 rfl
          · exact hn.1 htl
        · exact noShadowingNNF_mono (fun z' hz' => by
            simp only [List.mem_cons] at hz' ⊢
            rcases hz' with rfl | rfl | htl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htl)) (fun _ h => h) (ih (z :: ns) ss hf.2 hn.2)
    | allSet W b ih | exSet W b ih =>
        intro hf hn
        simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hn ⊢
        exact ⟨hn.1, ih ns (W :: ss) hf hn.2⟩
  have hB_yY : noShadowingNNF [y] [Y] B = true := by
    have h1 : noShadowingNNF [] [Y] B = true := by
      simp only [noShadowingNNF, Bool.and_eq_true] at hAllYB; exact hAllYB.2
    exact hBy_y_ns [] [Y] B hy_B h1
  have hAllYBy_y : noShadowingNNF [y] [] (.allSet Y By) = true := by
    simp only [noShadowingNNF, List.not_mem_nil, By, noShadowingNNF_substNNF]
    exact hB_yY
  have hZ_wrap : ∀ ns ss (f : NNFForm), Z ∉ allSetVarsNNF f → noShadowingNNF ns ss f = true →
      noShadowingNNF ns (Z :: ss) f = true := by
    intro ns ss f
    induction f generalizing ns ss with
    | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => intro _ _; rfl
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
        intro hf hn
        simp only [allSetVarsNNF, List.mem_append, not_or] at hf
        simp only [noShadowingNNF, Bool.and_eq_true] at hn ⊢
        exact ⟨ih1 ns ss hf.1 hn.1, ih2 ns ss hf.2 hn.2⟩
    | all z b ih | ex z b ih =>
        intro hf hn
        simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hn ⊢
        exact ⟨hn.1, ih (z :: ns) ss hf hn.2⟩
    | allSet W b ih | exSet W b ih =>
        intro hf hn
        simp only [allSetVarsNNF, List.mem_cons, not_or] at hf
        simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hn ⊢
        refine ⟨?_, ?_⟩
        · intro hm; rcases List.mem_cons.mp hm with rfl | htl
          · exact hf.1 rfl
          · exact hn.1 htl
        · exact noShadowingNNF_mono (fun _ h => h) (fun W' hW' => by
            simp only [List.mem_cons] at hW' ⊢
            rcases hW' with rfl | rfl | htl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htl)) (ih ns (W :: ss) hf.2 hn.2)
  have hB_yZY : noShadowingNNF [y] [Z, Y] B = true := hZ_wrap [y] [Y] B hZ_B hB_yY
  have hCnt : noShadowingNNF [] [] (biCounter x Y Z y a rel B) = true := by
    have hd1 : noShadowingNNF [y] [Z, Y] (dualNNF By) = true := by
      rw [noShadowingNNF_dual, noShadowingNNF_substNNF]; exact hB_yZY
    have ha1 : noShadowingNNF [y] [Z, Y] atA = true := hAtA_ns [y] [Z, Y] (by simp [Ne.symm hys])
    unfold biCounter
    simp only [noShadowingNNF, List.not_mem_nil, List.mem_singleton, decide_false, Bool.not_false,
               Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨hZY, ha1, hd1⟩
  have hExY : noShadowingNNF [] [] (.exSet Y (.allSet Z (.and atA (dualNNF By)))) = true :=
    noShadowingNNF_of_ex hCnt
  have hAllZ : noShadowingNNF [] [] (.allSet Z (.and atA (dualNNF By))) = true :=
    noShadowingNNF_of_exSet hExY
  have hAnd : noShadowingNNF [] [] (.and atA (dualNNF By)) = true := by
    rw [noShadowingNNF]; simp [hAtA0, hdBy]
  have hOr : noShadowingNNF [] [] (.or (dualNNF atA) (.allSet Y By)) = true := by
    rw [noShadowingNNF]; simp [hdAtA0, hAllYBy]
  have hAllOr : noShadowingNNF [] [] (.all y (.or (dualNNF atA) (.allSet Y By))) = true := by
    rw [noShadowingNNF, noShadowingNNF]; simp [hdAtA_y, hAllYBy_y]
  have hSubOr : noShadowingNNF [] [] (substNNF y (.var y) (.or (dualNNF atA) (.allSet Y By))) = true := by
    rw [noShadowingNNF_substNNF]; exact hOr
  have hSubBy : noShadowingNNF [] [] (substSetNNF Y Y By) = true := by
    rw [noShadowingNNF_substSetNNF]; exact hBy
  have hSubExY : noShadowingNNF [] [] (substNNF y (.var y) (.exSet Y (.allSet Z (.and atA (dualNNF By))))) = true := by
    rw [noShadowingNNF_substNNF]; exact hExY
  have hSubAllZ : noShadowingNNF [] [] (substSetNNF Y Y (.allSet Z (.and atA (dualNNF By)))) = true := by
    rw [noShadowingNNF_substSetNNF]; exact hAllZ
  have hSubAnd : noShadowingNNF [] [] (substSetNNF Z Z (.and atA (dualNNF By))) = true := by
    rw [noShadowingNNF_substSetNNF]; exact hAnd
  unfold rwBarSub2a rwWeaken rwSubstHead
  exact ⟨noShadowSeq_cons hAllOr (noShadowSeq_cons hCnt noShadowSeq_nil),
    noShadowSeq_cons hSubOr (noShadowSeq_cons hCnt noShadowSeq_nil),
    rwJoinOr_checkDomain (noShadowSeq_cons hOr (noShadowSeq_cons hCnt noShadowSeq_nil))
      ⟨noShadowSeq_cons hdAtA0 (noShadowSeq_cons hAllYBy (noShadowSeq_cons hCnt noShadowSeq_nil)),
       noShadowSeq_cons hAllYBy (noShadowSeq_cons hdAtA0 (noShadowSeq_cons hCnt noShadowSeq_nil)),
       noShadowSeq_cons hSubBy (noShadowSeq_cons hdAtA0 (noShadowSeq_cons hCnt noShadowSeq_nil)),
       noShadowSeq_cons hBy (noShadowSeq_cons hdAtA0 (noShadowSeq_cons hCnt noShadowSeq_nil)),
       noShadowSeq_cons hCnt (noShadowSeq_cons hdAtA0 (noShadowSeq_cons hBy noShadowSeq_nil)),
       noShadowSeq_cons hSubExY (noShadowSeq_cons hdAtA0 (noShadowSeq_cons hBy noShadowSeq_nil)),
       noShadowSeq_cons hExY (noShadowSeq_cons hdAtA0 (noShadowSeq_cons hBy noShadowSeq_nil)),
       noShadowSeq_cons hSubAllZ (noShadowSeq_cons hdAtA0 (noShadowSeq_cons hBy noShadowSeq_nil)),
       noShadowSeq_cons hAllZ (noShadowSeq_cons hdAtA0 (noShadowSeq_cons hBy noShadowSeq_nil)),
       noShadowSeq_cons hSubAnd (noShadowSeq_cons hdAtA0 (noShadowSeq_cons hBy noShadowSeq_nil)),
       noShadowSeq_cons hAnd (noShadowSeq_cons hdAtA0 (noShadowSeq_cons hBy noShadowSeq_nil)),
       ⟨noShadowSeq_cons hAtA0 (noShadowSeq_cons hdAtA0 (noShadowSeq_cons hBy noShadowSeq_nil)),
        rwIdentity_checkDomain atA hAtA0⟩,
       ⟨noShadowSeq_cons hdBy (noShadowSeq_cons hdAtA0 (noShadowSeq_cons hBy noShadowSeq_nil)),
        rwIdentity_checkDomain By hBy⟩⟩⟩

private theorem rwBarSub2a_rwLen_le (x Y Z y a slack : Nat) (B : NNFForm)
    (hZ_B : Z ∉ allSetVarsNNF B) :
    let rel := barRel x y slack
    let atA := nnf (substForm x (.var a) rel) .pos
    let By := substNNF x (.var y) B
    rwLen (rwBarSub2a x Y Z y a slack B hZ_B) ≤
      rwLen (rwIdentity atA) + rwLen (rwIdentity By) +
      80 * (nnfLen atA + nnfLen By + Y + Z + y + 16) := by
  have hdAtA := nnfLen_dual_le (nnf (substForm x (.var a) (barRel x y slack)) .pos)
  have hdBy := nnfLen_dual_le (substNNF x (.var y) B)
  unfold rwBarSub2a
  dsimp only
  simp only [rwJoinOr, rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, biCounter,
             seqWidth, groupWidth_eq, List.map, List.length, listSum, nnfLen, termLen]
  have hs1 : "All".length = 3 := rfl
  have hs2 : "Exists".length = 6 := rfl
  have hs3 : "And".length = 3 := rfl
  have hs4 : "Or0".length = 3 := rfl
  have hs5 : "Or1".length = 3 := rfl
  omega

/-- Helper 2b for `rwDeriveBarNatPi11`: derives `[.exSet Y (dualNNF (substNNF x (.var a) B)), biValue x Y Z a U' B]`. -/
private def rwBarSub2b (x Y Z a U' : Nat) (B : NNFForm) (hU'_B : U' ∉ allSetVarsNNF B) :
    RWProof [.exSet Y (dualNNF (substNNF x (.var a) B)), biValue x Y Z a U' B] :=
  let Ba := substNNF x (.var a) B
  let BaU := substSetNNF Y U' Ba
  let p0 : RWProof [substSetNNF Z Z BaU, dualNNF BaU] :=
    rwSubstHead (substSetNNF_self Z BaU).symm (rwWeaken swap2_mem (rwIdentity BaU))
  let p1 : RWProof [biValue x Y Z a U' B, dualNNF BaU] :=
    RWProof.exSet [dualNNF BaU] Z BaU Z (freeForSetNNF_self Z _) p0
  have hfree : freeForSetNNF Y U' (dualNNF Ba) = true := by
    rw [freeForSetNNF_dual]
    apply freeForSetNNF_of_not_allSetVarsNNF
    rw [mem_allSetVarsNNF_substNNF]; exact hU'_B
  let p2 : RWProof [substSetNNF Y U' (dualNNF Ba), biValue x Y Z a U' B] :=
    rwSubstHead (dualNNF_substSetNNF Y U' Ba) (rwWeaken swap2_mem p1)
  RWProof.exSet [biValue x Y Z a U' B] Y (dualNNF Ba) U' hfree p2

private theorem rwBarSub2b_checkDomain (x Y Z a U' : Nat) (B : NNFForm)
    (hU'_B : U' ∉ allSetVarsNNF B) (hZ_B : Z ∉ allSetVarsNNF B) (hZU' : Z ≠ U')
    (hAllYB : noShadowingNNF [] [] (.allSet Y B) = true) :
    checkDomain (rwBarSub2b x Y Z a U' B hU'_B) := by
  have hB : noShadowingNNF [] [] B = true := noShadowingNNF_of_allSet hAllYB
  have hBa : noShadowingNNF [] [] (substNNF x (.var a) B) = true := by
    rw [noShadowingNNF_substNNF]; exact hB
  have hBaU : noShadowingNNF [] [] (substSetNNF Y U' (substNNF x (.var a) B)) = true := by
    rw [noShadowingNNF_substSetNNF]; exact hBa
  have hdBaU : noShadowingNNF [] [] (dualNNF (substSetNNF Y U' (substNNF x (.var a) B))) = true := by
    rw [noShadowingNNF_dual]; exact hBaU
  have hSubBa : noShadowingNNF [] [] (substSetNNF Y U' (dualNNF (substNNF x (.var a) B))) = true := by
    rw [noShadowingNNF_substSetNNF, noShadowingNNF_dual]; exact hBa
  have hExY : noShadowingNNF [] [] (.exSet Y (dualNNF (substNNF x (.var a) B))) = true := by
    have h1 : dualNNF (substNNF x (.var a) (.allSet Y B)) = .exSet Y (dualNNF (substNNF x (.var a) B)) := rfl
    rw [← h1, noShadowingNNF_dual, noShadowingNNF_substNNF]; exact hAllYB
  have hZ_not_BaU : Z ∉ allSetVarsNNF (substSetNNF Y U' (substNNF x (.var a) B)) := by
    have haux : ∀ (f : NNFForm), Z ∉ allSetVarsNNF f → Z ≠ U' → Z ∉ allSetVarsNNF (substSetNNF Y U' f) := by
      intro f
      induction f with
      | eq _ _ | neq _ _ => intro _ _ hm; cases hm
      | mem _ W | nmem _ W =>
          intro hf hne hm
          by_cases hWY : W = Y
          · subst hWY; simp [substSetNNF, allSetVarsNNF] at hm; exact hne hm
          · simp [substSetNNF, beq_false_of_ne hWY, allSetVarsNNF] at hm hf; exact hf hm
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
          intro hf hne hm
          simp only [allSetVarsNNF, List.mem_append, not_or] at hf
          simp only [substSetNNF, allSetVarsNNF, List.mem_append] at hm
          rcases hm with h1 | h2; exact ih1 hf.1 hne h1; exact ih2 hf.2 hne h2
      | all _ _ ih | ex _ _ ih => exact ih
      | allSet W _ ih | exSet W _ ih =>
          intro hf hne hm
          by_cases hWY : W = Y
          · subst hWY; simp [substSetNNF] at hm; exact hf hm
          · simp only [allSetVarsNNF, List.mem_cons, not_or] at hf
            simp only [substSetNNF, beq_false_of_ne hWY, Bool.false_eq_true, ↓reduceIte,
                       allSetVarsNNF, List.mem_cons] at hm
            rcases hm with rfl | htl; exact hf.1 rfl; exact ih hf.2 hne htl
    apply haux _ _ hZU'
    rw [mem_allSetVarsNNF_substNNF]; exact hZ_B
  have hVal : noShadowingNNF [] [] (biValue x Y Z a U' B) = true :=
    (noShadowingNNF_wrap_set hZ_not_BaU hBaU).2
  have hSubZ : noShadowingNNF [] [] (substSetNNF Z Z (substSetNNF Y U' (substNNF x (.var a) B))) = true := by
    rw [noShadowingNNF_substSetNNF]; exact hBaU
  unfold rwBarSub2b rwWeaken rwSubstHead
  exact ⟨noShadowSeq_cons hExY (noShadowSeq_cons hVal noShadowSeq_nil),
    noShadowSeq_cons hSubBa (noShadowSeq_cons hVal noShadowSeq_nil),
    noShadowSeq_cons hdBaU (noShadowSeq_cons hVal noShadowSeq_nil),
    noShadowSeq_cons hVal (noShadowSeq_cons hdBaU noShadowSeq_nil),
    noShadowSeq_cons hSubZ (noShadowSeq_cons hdBaU noShadowSeq_nil),
    noShadowSeq_cons hBaU (noShadowSeq_cons hdBaU noShadowSeq_nil),
    rwIdentity_checkDomain _ hBaU⟩

private theorem rwBarSub2b_rwLen_le (x Y Z a U' : Nat) (B : NNFForm)
    (hU'_B : U' ∉ allSetVarsNNF B) :
    let BaU := substSetNNF Y U' (substNNF x (.var a) B)
    rwLen (rwBarSub2b x Y Z a U' B hU'_B) ≤
      rwLen (rwIdentity BaU) + 30 * (nnfLen BaU + nnfLen (substNNF x (.var a) B) + Y + Z + U' + 12) := by
  have hdBaU := nnfLen_dual_le (substSetNNF Y U' (substNNF x (.var a) B))
  have hdBa := nnfLen_dual_le (substNNF x (.var a) B)
  unfold rwBarSub2b
  dsimp only
  simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, biValue,
             seqWidth, groupWidth_eq, List.map, List.length, listSum, nnfLen]
  have hs1 : "Exists".length = 6 := rfl
  omega

/-- Constructive natural-order `Π¹₁` bar-induction derivation (`tree3_rw_bar.bar_tree`). -/
def rwDeriveBarNatPi11 (x Y : Nat) (body : Form) (y slack U : Nat)
    (hxy : x ≠ y) (hxs : x ≠ slack) (_hys : y ≠ slack)
    (harith : isArithmetic body = true)
    (hy_fresh : y ∉ allVars (.allSet Y body))
    (_hslack_fresh : slack ∉ freeVars (.allSet Y body))
    (hU_fresh : U ∉ allSetVars (.allSet Y body)) :
    RWProof [nnf (naturalBarInstance x (.allSet Y body) y slack U) .pos] :=
  let mN := barMNum x y slack body
  let mS := barMSet Y U body
  let a := mN + 1; let b := mN + 2
  let Z := mS + 1; let U' := mS + 2; let V := mS + 3
  let rel := barRel x y slack
  let B := nnf body .pos
  let wf := biWF x y U rel
  let prog := barProg x Y body y slack
  let side := [dualNNF wf, dualNNF prog]
  have ha_f := bar_not_mem_allVars (v := a) (x := x) (y := y) (slack := slack) (body := body) (by omega)
  have hb_f := bar_not_mem_allVars (v := b) (x := x) (y := y) (slack := slack) (body := body) (by omega)
  have hZ_f := bar_not_mem_allSetVars (S := Z) (Y := Y) (U := U) (body := body) (by omega)
  have hU'_f := bar_not_mem_allSetVars (S := U') (Y := Y) (U := U) (body := body) (by omega)
  have hV_f := bar_not_mem_allSetVars (S := V) (Y := Y) (U := U) (body := body) (by omega)
  have hYU : Y ≠ U := by
    intro heq; subst heq; exact hU_fresh (by simp [allSetVars])
  have hy_body : y ∉ allVars body := hy_fresh
  have hy_B : y ∉ freeVarsNNF B := fun hm =>
    hy_body (freeVars_subset_allVars ((mem_freeVarsNNF_nnf y body .pos).mp hm))
  have ha_B_all : a ∉ allVarsNNF B := fun hm => ha_f.2.2.2 ((mem_allVarsNNF_nnf a body .pos).mp hm)
  have hb_B_all : b ∉ allVarsNNF B := fun hm => hb_f.2.2.2 ((mem_allVarsNNF_nnf b body .pos).mp hm)
  have hZ_B_all : Z ∉ allSetVarsNNF B := fun hm => hZ_f.2.2 ((mem_allSetVarsNNF_nnf Z body .pos).mp hm)
  have hU'_B_all : U' ∉ allSetVarsNNF B := fun hm => hU'_f.2.2 ((mem_allSetVarsNNF_nnf U' body .pos).mp hm)
  have hV_B_all : V ∉ allSetVarsNNF B := fun hm => hV_f.2.2 ((mem_allSetVarsNNF_nnf V body .pos).mp hm)
  -- BI Premise 1: `biWF x y U rel :: side`
  let pBI1 : RWProof (wf :: side) :=
    rwWeaken (fun g hg => by
      simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl) (rwIdentity wf)
  -- BI Premise 2: `biCounter :: biValue :: side`
  let cnt := biCounter x Y Z y a rel B
  let valA := biValue x Y Z a U' B
  let atA := nnf (substForm x (.var a) rel) .pos
  let By := substNNF x (.var y) B
  let Ba := substNNF x (.var a) B
  let p2a_w : RWProof (.all y (.or (dualNNF atA) (.allSet Y By)) :: cnt :: valA :: side) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) (rwBarSub2a x Y Z y a slack B hZ_B_all)
  let p2b_w : RWProof (.exSet Y (dualNNF Ba) :: cnt :: valA :: side) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))) (rwBarSub2b x Y Z a U' B hU'_B_all)
  let p2_and := RWProof.and (cnt :: valA :: side)
      (.all y (.or (dualNNF atA) (.allSet Y By))) (.exSet Y (dualNNF Ba)) p2a_w p2b_w
  let progBody := NNFForm.and (.all y (.or (nnf rel .neg) (.allSet Y By))) (.exSet Y (dualNNF B))
  have hdProg : dualNNF prog = .ex x progBody := by
    simp only [prog, barProg, nnf, dualNNF, progBody, By, B, rel, nnf_substForm, substNNF,
               nnf_neg_eq_dual, dualNNF_involutive]
  have hSubProg : substNNF x (.var a) progBody =
      .and (.all y (.or (dualNNF atA) (.allSet Y By))) (.exSet Y (dualNNF Ba)) := by
    have h1 : substNNF x (.var a) (nnf rel .neg) = dualNNF atA := by
      rw [← nnf_substForm, nnf_neg_eq_dual]
    have hx_not_By : x ∉ freeVarsNNF By := by
      intro hm
      rcases mem_freeVarsNNF_substNNF_sub hm with ⟨hne, _⟩ | hm2
      · exact hne rfl
      · simp [termVars] at hm2; exact hxy hm2
    have h2 : substNNF x (.var a) By = By := substNNF_of_not_mem hx_not_By
    have h3 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
    simp only [progBody, substNNF, h3, Bool.false_eq_true, ↓reduceIte, h1, h2, dualNNF_substNNF, Ba]
  have hFreeProg : freeForTermNNF x (.var a) progBody = true := by
    apply freeForTermNNF_var_of_not_allVarsNNF
    intro hm
    simp only [progBody, allVarsNNF, List.mem_append, List.mem_cons] at hm
    rcases hm with (h1 | hrel | hBy) | hdB
    · exact ha_f.2.1 h1
    · have hrel' : a ∈ allVars rel := (mem_allVarsNNF_nnf a rel .neg).mp hrel
      simp only [rel, barRel, allVars, termVars, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hrel'
      rcases hrel' with h1 | (h1 | h1) | h1
      · exact ha_f.2.2.1 h1
      · exact ha_f.2.1 h1
      · exact ha_f.2.2.1 h1
      · exact ha_f.1 h1
    · have : a ∈ allVarsNNF (nnf (substForm x (.var y) body) .pos) := by
        rw [nnf_substForm]; exact hBy
      have ha_sub : ∀ (f : NNFForm), a ∉ allVarsNNF f → a ≠ y → a ∉ allVarsNNF (substNNF x (.var y) f) := by
        intro f
        induction f with
        | eq t1 t2 | neq t1 t2 =>
            have hT : ∀ t, a ∉ termVars t → a ≠ y → a ∉ termVars (substTerm x (.var y) t) := by
              intro t
              induction t with
              | zero => intro _ _ h; cases h
              | var z =>
                  intro hz hne hm
                  by_cases hzx : z = x
                  · subst hzx; simp [substTerm, termVars] at hm; exact hne hm
                  · simp [substTerm, beq_false_of_ne hzx, termVars] at hm hz; exact hz hm
              | succ _ ih => exact ih
              | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
                  intro h hne hm
                  simp only [termVars, List.mem_append, not_or] at h
                  simp only [substTerm, termVars, List.mem_append] at hm
                  rcases hm with h1 | h2; exact ih1 h.1 hne h1; exact ih2 h.2 hne h2
            intro h hne hm
            simp only [allVarsNNF, List.mem_append, not_or] at h
            simp only [substNNF, allVarsNNF, List.mem_append] at hm
            rcases hm with h1 | h2; exact hT t1 h.1 hne h1; exact hT t2 h.2 hne h2
        | mem t _ | nmem t _ =>
            have hT : ∀ t, a ∉ termVars t → a ≠ y → a ∉ termVars (substTerm x (.var y) t) := by
              intro t
              induction t with
              | zero => intro _ _ h; cases h
              | var z =>
                  intro hz hne hm
                  by_cases hzx : z = x
                  · subst hzx; simp [substTerm, termVars] at hm; exact hne hm
                  · simp [substTerm, beq_false_of_ne hzx, termVars] at hm hz; exact hz hm
              | succ _ ih => exact ih
              | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
                  intro h hne hm
                  simp only [termVars, List.mem_append, not_or] at h
                  simp only [substTerm, termVars, List.mem_append] at hm
                  rcases hm with h1 | h2; exact ih1 h.1 hne h1; exact ih2 h.2 hne h2
            exact hT t
        | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
            intro h hne hm
            simp only [allVarsNNF, List.mem_append, not_or] at h
            simp only [substNNF, allVarsNNF, List.mem_append] at hm
            rcases hm with h1 | h2; exact ih1 h.1 hne h1; exact ih2 h.2 hne h2
        | all z _ ih | ex z _ ih =>
            intro h hne hm
            by_cases hzx : z = x
            · subst hzx; simp [substNNF] at hm; exact h hm
            · simp only [allVarsNNF, List.mem_cons, not_or] at h
              simp only [substNNF, beq_false_of_ne hzx, Bool.false_eq_true, ↓reduceIte,
                         allVarsNNF, List.mem_cons] at hm
              rcases hm with rfl | htl; exact h.1 rfl; exact ih h.2 hne htl
        | allSet _ _ ih | exSet _ _ ih => exact ih
      exact ha_sub B ha_B_all ha_f.2.1 hBy
    · have : a ∈ allVarsNNF B := by
        have hdual : ∀ f, a ∈ allVarsNNF (dualNNF f) → a ∈ allVarsNNF f := by
          intro f; induction f with
          | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => exact id
          | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
              simp only [dualNNF, allVarsNNF, List.mem_append]; intro h; rcases h with h1 | h2
              exact Or.inl (ih1 h1); exact Or.inr (ih2 h2)
          | all _ _ ih | ex _ _ ih =>
              simp only [dualNNF, allVarsNNF, List.mem_cons]; intro h; rcases h with rfl | h2
              exact Or.inl rfl; exact Or.inr (ih h2)
          | allSet _ _ ih | exSet _ _ ih => exact ih
        exact hdual B hdB
      exact ha_B_all this
  let p2_ex : RWProof (dualNNF prog :: cnt :: valA :: side) :=
    rwSubstHead hdProg.symm (RWProof.exNum (cnt :: valA :: side) x progBody (.var a) hFreeProg
      (rwSubstHead hSubProg.symm p2_and))
  let pBI2 : RWProof (cnt :: valA :: side) :=
    rwWeaken (fun g hg => by
      simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))) p2_ex
  -- Freshness side conditions for `RWProof.bi`
  have ha_side : ∀ q ∈ side, a ∉ freeVarsNNF q := by
    intro q hq
    simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [mem_freeVarsNNF_dual]; unfold wf biWF
      rw [mem_freeVarsNNF_nnf]
      intro hm
      have hm2 : a ∈ allVars (.allSet U (.imp (.all x (.imp (.all y (.imp rel (.mem (.var y) U)))
          (.mem (.var x) U))) (.all x (.mem (.var x) U)))) := freeVars_subset_allVars hm
      simp only [rel, barRel, allVars, termVars, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm2
      rcases hm2 with (h1 | ((h1 | ((h1 | ((h1 | h1) | h1)) | h1)) | h1)) | (h1 | h1)
      · exact ha_f.1 h1
      · exact ha_f.2.1 h1
      · exact ha_f.2.2.1 h1
      · exact ha_f.2.1 h1
      · exact ha_f.2.2.1 h1
      · exact ha_f.1 h1
      · exact ha_f.2.1 h1
      · exact ha_f.1 h1
      · exact ha_f.1 h1
      · exact ha_f.1 h1
    · rw [hdProg]
      intro hm
      simp only [progBody, freeVarsNNF, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm.1 with ⟨hrel | hBy, _⟩ | hB'
      · have h1 : a ∈ freeVars rel := (mem_freeVarsNNF_nnf a rel .neg).mp hrel
        simp only [rel, barRel, freeVars, termVars, List.mem_filter, List.mem_append, List.mem_cons,
                   List.not_mem_nil, or_false, bne_iff_ne, ne_eq] at h1
        rcases h1 with ⟨(h2 | h2) | h2, _⟩
        · exact ha_f.2.1 h2
        · exact ha_f.2.2.1 h2
        · exact ha_f.1 h2
      · rcases mem_freeVarsNNF_substNNF_sub hBy with ⟨_, hmB⟩ | hmY
        · exact ha_B_all (freeVarsNNF_subset_allVarsNNF hmB)
        · simp [termVars] at hmY; exact ha_f.2.1 hmY
      · rw [mem_freeVarsNNF_dual] at hB'
        exact ha_B_all (freeVarsNNF_subset_allVarsNNF hB')
  have hU'_side : ∀ q ∈ side, U' ∉ freeSetVarsNNF q := by
    intro q hq
    simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [mem_freeSetVarsNNF_dual]; unfold wf biWF; rw [mem_freeSetVarsNNF_nnf]
      simp [freeSetVars, rel, barRel]
    · rw [mem_freeSetVarsNNF_dual]; unfold prog barProg; rw [mem_freeSetVarsNNF_nnf]
      simp only [freeSetVars, barRel, List.nil_append, List.mem_append, List.mem_filter,
                 bne_iff_ne, ne_eq]
      intro hm
      rcases hm with hsub | ⟨hB', _⟩
      · have h1 : U' ∈ freeSetVarsNNF (substNNF x (.var y) (nnf (.allSet Y body) .pos)) := by
          rw [← nnf_substForm, mem_freeSetVarsNNF_nnf]; exact hsub
        rw [mem_freeSetVarsNNF_substNNF] at h1
        simp only [nnf, freeSetVarsNNF, List.mem_filter, bne_iff_ne, ne_eq] at h1
        exact hU'_B_all (freeSetVarsNNF_subset_allSetVarsNNF h1.1)
      · exact hU'_f.2.2 (freeSetVars_subset_allSetVars hB')
  have hFree_rel_a : freeForTerm x (.var a) rel = true := by
    unfold rel barRel
    have h1 : (slack == x) = false := beq_false_of_ne (Ne.symm hxs)
    simp [freeForTerm, h1, termVars, Ne.symm ha_f.2.2.1]
  -- Apply `RWProof.bi`!
  let pBI : RWProof (biValue x Y Z b V B :: side) :=
    RWProof.bi side x Y Z y rel B a U' b V U
      hxy (Ne.symm ha_f.1) (Ne.symm hb_f.1) (Ne.symm ha_f.2.1) (Ne.symm hb_f.2.1) (by omega)
      (Ne.symm hZ_f.1) (Ne.symm hU'_f.1) (Ne.symm hV_f.1) hYU
      (by omega) (by omega) hZ_f.2.1
      (by omega) hU'_f.2.1 hV_f.2.1
      rfl (by rw [isArithmeticNNF_nnf]; exact harith)
      hy_B ha_side hU'_side
      (fun hm => ha_B_all (freeVarsNNF_subset_allVarsNNF hm))
      (fun hm => hU'_B_all (freeSetVarsNNF_subset_allSetVarsNNF hm))
      (fun hm => by
        simp only [rel, barRel, freeVars, termVars, List.mem_filter, List.mem_append, List.mem_cons,
                   List.not_mem_nil, or_false, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨(h2 | h2) | h2, _⟩
        · exact ha_f.2.1 h2
        · exact ha_f.2.2.1 h2
        · exact ha_f.1 h2)
      (by simp [rel, barRel_freeSetVars]) (by simp [rel, barRel_freeSetVars])
      (by simp [rel, barRel_freeSetVars]) (by simp [rel, barRel_freeSetVars])
      hFree_rel_a
      (freeForTermNNF_var_of_not_allVarsNNF (fun hm => hy_body ((mem_allVarsNNF_nnf y body .pos).mp hm)))
      (freeForTermNNF_var_of_not_allVarsNNF ha_B_all)
      (freeForTermNNF_var_of_not_allVarsNNF hb_B_all)
      (freeForSetNNF_of_not_allSetVarsNNF (by rw [mem_allSetVarsNNF_substNNF]; exact hU'_B_all))
      (freeForSetNNF_of_not_allSetVarsNNF (by rw [mem_allSetVarsNNF_substNNF]; exact hV_B_all))
      pBI1 pBI2
  -- Strip dummy existential `Z` from `biValue x Y Z b V B`
  let BbV := substSetNNF Y V (substNNF x (.var b) B)
  have hZ_BbV : Z ∉ freeSetVarsNNF BbV := by
    intro hm
    rcases mem_freeSetVarsNNF_substSetNNF_sub hm with ⟨_, hm1⟩ | hZV
    · exact hZ_B_all (freeSetVarsNNF_subset_allSetVarsNNF (mem_freeSetVarsNNF_substNNF.mp hm1))
    · omega
  let pStrip0 : RWProof [dualNNF (biValue x Y Z b V B), BbV] :=
    RWProof.allSet [BbV] Z (dualNNF BbV) Z (freeForSetNNF_self Z _)
      (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact hZ_BbV)
      (by simp [freeSetVarsNNF])
      (rwSubstHead (substSetNNF_self Z _).symm (rwIdentity BbV))
  let pBbV : RWProof (BbV :: side) :=
    RWProof.cut (BbV :: side) (biValue x Y Z b V B)
      (rwWeaken (fun g hg => by
        simp only [List.mem_cons] at hg ⊢
        rcases hg with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inr h)) pBI)
      (rwWeaken (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
        rcases hg with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) pStrip0)
  -- Generalize `V` -> `.allSet Y (substNNF x (.var b) B)` and `b` -> `.all x (.allSet Y B)`
  have hV_side : ∀ q ∈ side, V ∉ freeSetVarsNNF q := by
    intro q hq
    simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [mem_freeSetVarsNNF_dual]; unfold wf biWF; rw [mem_freeSetVarsNNF_nnf]
      simp [freeSetVars, rel, barRel]
    · rw [mem_freeSetVarsNNF_dual]; unfold prog barProg; rw [mem_freeSetVarsNNF_nnf]
      simp only [freeSetVars, barRel, List.nil_append, List.mem_append, List.mem_filter,
                 bne_iff_ne, ne_eq]
      intro hm
      rcases hm with hsub | ⟨hB', _⟩
      · have h1 : V ∈ freeSetVarsNNF (substNNF x (.var y) (nnf (.allSet Y body) .pos)) := by
          rw [← nnf_substForm, mem_freeSetVarsNNF_nnf]; exact hsub
        rw [mem_freeSetVarsNNF_substNNF] at h1
        simp only [nnf, freeSetVarsNNF, List.mem_filter, bne_iff_ne, ne_eq] at h1
        exact hV_B_all (freeSetVarsNNF_subset_allSetVarsNNF h1.1)
      · exact hV_f.2.2 (freeSetVars_subset_allSetVars hB')
  let pAllY : RWProof (.allSet Y (substNNF x (.var b) B) :: side) :=
    RWProof.allSet side Y (substNNF x (.var b) B) V
      (freeForSetNNF_of_not_allSetVarsNNF (by rw [mem_allSetVarsNNF_substNNF]; exact hV_B_all))
      hV_side
      (fun hm => by
        simp only [freeSetVarsNNF, List.mem_filter, bne_iff_ne, ne_eq] at hm
        exact hV_B_all (freeSetVarsNNF_subset_allSetVarsNNF (mem_freeSetVarsNNF_substNNF.mp hm.1)))
      pBbV
  have hb_side : ∀ q ∈ side, b ∉ freeVarsNNF q := by
    intro q hq
    simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [mem_freeVarsNNF_dual]; unfold wf biWF; rw [mem_freeVarsNNF_nnf]
      intro hm
      have hm2 : b ∈ allVars (.allSet U (.imp (.all x (.imp (.all y (.imp rel (.mem (.var y) U)))
          (.mem (.var x) U))) (.all x (.mem (.var x) U)))) := freeVars_subset_allVars hm
      simp only [rel, barRel, allVars, termVars, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm2
      rcases hm2 with (h1 | ((h1 | ((h1 | ((h1 | h1) | h1)) | h1)) | h1)) | (h1 | h1)
      · exact hb_f.1 h1
      · exact hb_f.2.1 h1
      · exact hb_f.2.2.1 h1
      · exact hb_f.2.1 h1
      · exact hb_f.2.2.1 h1
      · exact hb_f.1 h1
      · exact hb_f.2.1 h1
      · exact hb_f.1 h1
      · exact hb_f.1 h1
      · exact hb_f.1 h1
    · rw [hdProg]
      intro hm
      simp only [progBody, freeVarsNNF, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm.1 with ⟨hrel | hBy, _⟩ | hB'
      · have h1 : b ∈ freeVars rel := (mem_freeVarsNNF_nnf b rel .neg).mp hrel
        simp only [rel, barRel, freeVars, termVars, List.mem_filter, List.mem_append, List.mem_cons,
                   List.not_mem_nil, or_false, bne_iff_ne, ne_eq] at h1
        rcases h1 with ⟨(h2 | h2) | h2, _⟩
        · exact hb_f.2.1 h2
        · exact hb_f.2.2.1 h2
        · exact hb_f.1 h2
      · rcases mem_freeVarsNNF_substNNF_sub hBy with ⟨_, hmB⟩ | hmY
        · exact hb_B_all (freeVarsNNF_subset_allVarsNNF hmB)
        · simp [termVars] at hmY; exact hb_f.2.1 hmY
      · rw [mem_freeVarsNNF_dual] at hB'
        exact hb_B_all (freeVarsNNF_subset_allVarsNNF hB')
  let pAllx : RWProof (.all x (.allSet Y B) :: side) :=
    RWProof.allNum side x (.allSet Y B) b
      (freeForTermNNF_var_of_not_allVarsNNF hb_B_all)
      hb_side
      (fun hm => by
        simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq] at hm
        exact hb_B_all (freeVarsNNF_subset_allVarsNNF hm.1))
      pAllY
  -- Join into `naturalBarInstance`
  let pOr1 : RWProof [.or (dualNNF prog) (.all x (.allSet Y B)), dualNNF wf] :=
    rwJoinOr [dualNNF wf] (dualNNF prog) (.all x (.allSet Y B))
      (rwWeaken (fun g hg => by
        simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
        rcases hg with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl) pAllx)
  let pOr2 : RWProof [.or (dualNNF wf) (.or (dualNNF prog) (.all x (.allSet Y B)))] :=
    rwJoinOr [] (dualNNF wf) (.or (dualNNF prog) (.all x (.allSet Y B)))
      (rwWeaken swap2_mem pOr1)
  rwSubstHead (nnf_naturalBarInstance_eq x Y body y slack U).symm pOr2

theorem rwDeriveBarNatPi11_checkDomain (x Y : Nat) (body : Form) (y slack U : Nat)
    (hxy : x ≠ y) (hxs : x ≠ slack) (hys : y ≠ slack)
    (harith : isArithmetic body = true)
    (hy_fresh : y ∉ allVars (.allSet Y body))
    (hslack_fresh : slack ∉ freeVars (.allSet Y body))
    (hU_fresh : U ∉ allSetVars (.allSet Y body))
    (hns : noShadowingNNF [] [] (nnf (naturalBarInstance x (.allSet Y body) y slack U) .pos) = true) :
    checkDomain (rwDeriveBarNatPi11 x Y body y slack U hxy hxs hys harith hy_fresh hslack_fresh hU_fresh) := by
  let mN := barMNum x y slack body
  let mS := barMSet Y U body
  let a := mN + 1; let b := mN + 2
  let Z := mS + 1; let U' := mS + 2; let V := mS + 3
  let rel := barRel x y slack
  let B := nnf body .pos
  let wf := biWF x y U rel
  let prog := barProg x Y body y slack
  have hns' : noShadowingNNF [] [] (.or (dualNNF wf) (.or (dualNNF prog) (.all x (.allSet Y B)))) = true := by
    rw [← nnf_naturalBarInstance_eq]; exact hns
  have hdWf : noShadowingNNF [] [] (dualNNF wf) = true := ((Bool.and_eq_true ..).mp hns').1
  have hOr1_ns : noShadowingNNF [] [] (.or (dualNNF prog) (.all x (.allSet Y B))) = true :=
    ((Bool.and_eq_true ..).mp hns').2
  have hWf : noShadowingNNF [] [] wf = true := by rw [← noShadowingNNF_dual]; exact hdWf
  have hdProg : noShadowingNNF [] [] (dualNNF prog) = true := ((Bool.and_eq_true ..).mp hOr1_ns).1
  have hAllxAllY : noShadowingNNF [] [] (.all x (.allSet Y B)) = true := ((Bool.and_eq_true ..).mp hOr1_ns).2
  have hAllYB : noShadowingNNF [] [] (.allSet Y B) = true := noShadowingNNF_of_all hAllxAllY
  have hB : noShadowingNNF [] [] B = true := noShadowingNNF_of_allSet hAllYB
  have hZ_f := bar_not_mem_allSetVars (S := Z) (Y := Y) (U := U) (body := body) (by omega)
  have hU'_f := bar_not_mem_allSetVars (S := U') (Y := Y) (U := U) (body := body) (by omega)
  have hZ_B : Z ∉ allSetVarsNNF B := fun hm => hZ_f.2.2 ((mem_allSetVarsNNF_nnf Z body .pos).mp hm)
  have hU'_B : U' ∉ allSetVarsNNF B := fun hm => hU'_f.2.2 ((mem_allSetVarsNNF_nnf U' body .pos).mp hm)
  have hy_B : y ∉ allVarsNNF B := fun hm => hy_fresh ((mem_allVarsNNF_nnf y body .pos).mp hm)
  have hSub2a := rwBarSub2a_checkDomain x Y Z y a slack B hZ_B hZ_f.1 hys hy_B hAllYB
  have hSub2b := rwBarSub2b_checkDomain x Y Z a U' B hU'_B hZ_B (by omega) hAllYB
  have hAll2a : noShadowingNNF [] []
      (.all y (.or (dualNNF (nnf (substForm x (.var a) rel) .pos)) (.allSet Y (substNNF x (.var y) B)))) = true := by
    unfold rwBarSub2a at hSub2a; exact hSub2a.1 _ (List.mem_cons_self ..)
  have hCnt : noShadowingNNF [] [] (biCounter x Y Z y a rel B) = true := by
    unfold rwBarSub2a at hSub2a; exact hSub2a.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hEx2b : noShadowingNNF [] [] (.exSet Y (dualNNF (substNNF x (.var a) B))) = true := by
    unfold rwBarSub2b at hSub2b; exact hSub2b.1 _ (List.mem_cons_self ..)
  have hValA : noShadowingNNF [] [] (biValue x Y Z a U' B) = true := by
    unfold rwBarSub2b at hSub2b; exact hSub2b.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hBbV : noShadowingNNF [] [] (substSetNNF Y V (substNNF x (.var b) B)) = true := by
    rw [noShadowingNNF_substSetNNF, noShadowingNNF_substNNF]; exact hB
  have hdBbV : noShadowingNNF [] [] (dualNNF (substSetNNF Y V (substNNF x (.var b) B))) = true := by
    rw [noShadowingNNF_dual]; exact hBbV
  have hZ_not_BbV : Z ∉ allSetVarsNNF (substSetNNF Y V (substNNF x (.var b) B)) := by
    have haux : ∀ (f : NNFForm), Z ∉ allSetVarsNNF f → Z ≠ V → Z ∉ allSetVarsNNF (substSetNNF Y V f) := by
      intro f; induction f with
      | eq _ _ | neq _ _ => intro _ _ hm; cases hm
      | mem _ W | nmem _ W =>
          intro hf hne hm; by_cases hWY : W = Y
          · subst hWY; simp [substSetNNF, allSetVarsNNF] at hm; exact hne hm
          · simp [substSetNNF, beq_false_of_ne hWY, allSetVarsNNF] at hm hf; exact hf hm
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
          intro hf hne hm
          simp only [allSetVarsNNF, List.mem_append, not_or] at hf
          simp only [substSetNNF, allSetVarsNNF, List.mem_append] at hm
          rcases hm with h1 | h2; exact ih1 hf.1 hne h1; exact ih2 hf.2 hne h2
      | all _ _ ih | ex _ _ ih => exact ih
      | allSet W _ ih | exSet W _ ih =>
          intro hf hne hm; by_cases hWY : W = Y
          · subst hWY; simp [substSetNNF] at hm; exact hf hm
          · simp only [allSetVarsNNF, List.mem_cons, not_or] at hf
            simp only [substSetNNF, beq_false_of_ne hWY, Bool.false_eq_true, ↓reduceIte,
                       allSetVarsNNF, List.mem_cons] at hm
            rcases hm with rfl | htl; exact hf.1 rfl; exact ih hf.2 hne htl
    apply haux _ _ (by omega); rw [mem_allSetVarsNNF_substNNF]; exact hZ_B
  have hValB : noShadowingNNF [] [] (biValue x Y Z b V B) = true :=
    (noShadowingNNF_wrap_set hZ_not_BbV hBbV).2
  have hdValB : noShadowingNNF [] [] (dualNNF (biValue x Y Z b V B)) = true := by
    rw [noShadowingNNF_dual]; exact hValB
  have hSide : noShadowSeq [dualNNF wf, dualNNF prog] :=
    noShadowSeq_cons hdWf (noShadowSeq_cons hdProg noShadowSeq_nil)
  have hOr2_ns : noShadowingNNF [] [] (.or (dualNNF wf) (.or (dualNNF prog) (.all x (.allSet Y B)))) = true := hns'
  have hAllYb : noShadowingNNF [] [] (.allSet Y (substNNF x (.var b) B)) = true := by
    have h1 : substNNF x (.var b) (.allSet Y B) = .allSet Y (substNNF x (.var b) B) := rfl
    rw [← h1, noShadowingNNF_substNNF]; exact hAllYB
  have hSubZ_dBbV : noShadowingNNF [] [] (substSetNNF Z Z (dualNNF (substSetNNF Y V (substNNF x (.var b) B)))) = true := by
    rw [noShadowingNNF_substSetNNF]; exact hdBbV
  have hProgEx : noShadowingNNF [] []
      (.ex x (.and (.all y (.or (nnf rel .neg) (.allSet Y (substNNF x (.var y) B))))
                   (.exSet Y (dualNNF B)))) = true := by
    have h1 := hdProg
    simp only [prog, barProg, nnf, dualNNF, rel, nnf_substForm, substNNF, nnf_neg_eq_dual,
               dualNNF_involutive] at h1 ⊢
    exact h1
  have hProgSub : noShadowingNNF [] []
      (substNNF x (.var a) (.and (.all y (.or (nnf rel .neg) (.allSet Y (substNNF x (.var y) B))))
                                 (.exSet Y (dualNNF B)))) = true := by
    rw [noShadowingNNF_substNNF]; exact noShadowingNNF_of_ex hProgEx
  have hProgAnd : noShadowingNNF [] []
      (.and (.all y (.or (dualNNF (nnf (substForm x (.var a) rel) .pos)) (.allSet Y (substNNF x (.var y) B))))
            (.exSet Y (dualNNF (substNNF x (.var a) B)))) = true := by
    rw [noShadowingNNF]; simp [hAll2a, hEx2b]
  unfold rwDeriveBarNatPi11 rwWeaken rwSubstHead
  exact ⟨noShadowSeq_cons hns noShadowSeq_nil,
    rwJoinOr_checkDomain (noShadowSeq_cons hOr2_ns noShadowSeq_nil)
      ⟨noShadowSeq_cons hdWf (noShadowSeq_cons hOr1_ns noShadowSeq_nil),
       rwJoinOr_checkDomain (noShadowSeq_cons hOr1_ns (noShadowSeq_cons hdWf noShadowSeq_nil))
        ⟨noShadowSeq_cons hdProg (noShadowSeq_cons hAllxAllY (noShadowSeq_cons hdWf noShadowSeq_nil)),
         noShadowSeq_cons hAllxAllY hSide,
         noShadowSeq_cons hAllYb hSide,
         noShadowSeq_cons hBbV hSide,
         ⟨noShadowSeq_cons hValB (noShadowSeq_cons hBbV hSide),
          noShadowSeq_cons hValB hSide,
          barRel_natural x y slack hxy hxs hys,
          fun hm => hy_B (freeVarsNNF_subset_allVarsNNF hm),
          ⟨noShadowSeq_cons hWf hSide, rwIdentity_checkDomain wf hWf⟩,
          noShadowSeq_cons hCnt (noShadowSeq_cons hValA hSide),
          noShadowSeq_cons hdProg (noShadowSeq_cons hCnt (noShadowSeq_cons hValA hSide)),
          noShadowSeq_cons hProgEx (noShadowSeq_cons hCnt (noShadowSeq_cons hValA hSide)),
          noShadowSeq_cons hProgSub (noShadowSeq_cons hCnt (noShadowSeq_cons hValA hSide)),
          noShadowSeq_cons hProgAnd (noShadowSeq_cons hCnt (noShadowSeq_cons hValA hSide)),
          ⟨noShadowSeq_cons hAll2a (noShadowSeq_cons hCnt (noShadowSeq_cons hValA hSide)), hSub2a⟩,
          ⟨noShadowSeq_cons hEx2b (noShadowSeq_cons hCnt (noShadowSeq_cons hValA hSide)), hSub2b⟩⟩,
         noShadowSeq_cons hdValB (noShadowSeq_cons hBbV hSide),
         noShadowSeq_cons hdValB (noShadowSeq_cons hBbV noShadowSeq_nil),
         noShadowSeq_cons hSubZ_dBbV (noShadowSeq_cons hBbV noShadowSeq_nil),
         rwIdentity_checkDomain _ hBbV⟩⟩⟩

private theorem pow4_ge_sq_sq (u : Nat) :
    u ^ 2 * u ^ 2 = u ^ 4 := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]

/-- Exact unary-aware quartic `rwLen` bound for `rwDeriveBarNatPi11` in terms of
    `W := asciiLen (naturalBarInstance x (.allSet Y body) y slack U)`. -/
theorem rwDeriveBarNatPi11_rwLen_le (x Y : Nat) (body : Form) (y slack U : Nat)
    (hxy : x ≠ y) (hxs : x ≠ slack) (hys : y ≠ slack)
    (harith : isArithmetic body = true)
    (hy_fresh : y ∉ allVars (.allSet Y body))
    (hslack_fresh : slack ∉ freeVars (.allSet Y body))
    (hU_fresh : U ∉ allSetVars (.allSet Y body)) :
    let W := asciiLen (naturalBarInstance x (.allSet Y body) y slack U)
    rwLen (rwDeriveBarNatPi11 x Y body y slack U hxy hxs hys harith hy_fresh hslack_fresh hU_fresh) ≤
      16384 * (W + 16) ^ 4 := by
  let W := asciiLen (naturalBarInstance x (.allSet Y body) y slack U)
  let mN := barMNum x y slack body
  let mS := barMSet Y U body
  let a := mN + 1; let b := mN + 2
  let Z := mS + 1; let U' := mS + 2; let V := mS + 3
  let rel := barRel x y slack
  let B := nnf body .pos
  have hW_body : asciiLen body ≤ W := by
    simp only [W, naturalBarInstance, asciiLen]; omega
  have hW_vars : x ≤ W ∧ y ≤ W ∧ slack ≤ W ∧ Y ≤ W ∧ U ≤ W := by
    simp only [W, naturalBarInstance, asciiLen, termLen]; omega
  have hW_mN : mN ≤ W := by
    have hb := maxListNat_allVars_le_asciiLen body
    simp only [mN, barMNum, maxListNat]; omega
  have hW_mS : mS ≤ W := by
    have hb := maxListNat_allSetVars_le_asciiLen body
    simp only [mS, barMSet, maxListNat]; omega
  have hW_B : nnfLen B ≤ 2 * W := by
    have := nnfLen_le_four_thirds body .pos; dsimp only [B]; omega
  have hW_rel : asciiLen rel ≤ W := by
    simp only [W, naturalBarInstance, rel, barRel, asciiLen, termLen]; omega
  have hW_wf : nnfLen (biWF x y U rel) ≤ 2 * W := by
    have h43 := nnfLen_le_four_thirds (.allSet U (.imp (.all x (.imp (.all y (.imp rel (.mem (.var y) U)))
        (.mem (.var x) U))) (.all x (.mem (.var x) U)))) .pos
    have hle : asciiLen (.allSet U (.imp (.all x (.imp (.all y (.imp rel (.mem (.var y) U)))
        (.mem (.var x) U))) (.all x (.mem (.var x) U)))) ≤ W := by
      simp only [W, naturalBarInstance, rel, barRel, substForm, substTerm, beq_self_eq_true, ↓reduceIte,
                 asciiLen, termLen]
      omega
    change nnfLen (nnf (.allSet U (.imp (.all x (.imp (.all y (.imp rel (.mem (.var y) U)))
        (.mem (.var x) U))) (.all x (.mem (.var x) U)))) .pos) ≤ 2 * W
    omega
  have hW_prog : nnfLen (barProg x Y body y slack) ≤ 2 * W := by
    have h1 := nnfLen_le_four_thirds
      (.all x (.imp (.all y (.imp (barRel x y slack) (substForm x (.var y) (.allSet Y body)))) (.allSet Y body))) .pos
    have h2 : asciiLen (.all x (.imp (.all y (.imp (barRel x y slack) (substForm x (.var y) (.allSet Y body)))) (.allSet Y body))) ≤ W := by
      simp only [W, naturalBarInstance, barRel, asciiLen]; omega
    unfold barProg; omega
  have hW_atA : nnfLen (nnf (substForm x (.var a) rel) .pos) ≤ 4 * (W + 4) := by
    have h1 : (slack == x) = false := beq_false_of_ne (Ne.symm hxs)
    have h2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
    simp only [rel, barRel, substForm, h1, Bool.false_eq_true, ↓reduceIte, substTerm, h2,
               beq_self_eq_true, nnf, nnfLen, termLen]
    omega
  let Q := W + 16
  have hQ : 16 ≤ Q := by omega
  have hQ2 : 16 * Q ≤ Q ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right Q hQ
  have hQ4_ge_Q2 : 256 * Q ^ 2 ≤ Q ^ 4 := by
    rw [← pow4_ge_sq_sq Q]
    have h1 : 256 ≤ Q ^ 2 := by rw [Nat.pow_two]; exact mul_le_mul_of_le hQ hQ
    exact Nat.mul_le_mul_right (Q ^ 2) h1
  have hW_By : nnfLen (substNNF x (.var y) B) ≤ 2 * Q ^ 2 := by
    have h1 := substNNF_len_le x (.var y) B
    have h2 : nnfLen B * termLen (.var y) ≤ (2 * Q) * Q :=
      mul_le_mul_of_le (by omega) (by simp [termLen]; omega)
    rw [Nat.pow_two, Nat.mul_assoc] at *; omega
  have hW_Ba : nnfLen (substNNF x (.var a) B) ≤ 2 * Q ^ 2 := by
    have h1 := substNNF_len_le x (.var a) B
    have h2 : nnfLen B * termLen (.var a) ≤ (2 * Q) * Q :=
      mul_le_mul_of_le (by omega) (by simp [termLen]; omega)
    rw [Nat.pow_two, Nat.mul_assoc] at *; omega
  have hW_BaU : nnfLen (substSetNNF Y U' (substNNF x (.var a) B)) ≤ 4 * Q ^ 2 := by
    have h1 := substSet_substVar_len_le x a Y U' B
    have h2 : nnfLen B * (a + U' + 4) ≤ (2 * Q) * (2 * Q) :=
      mul_le_mul_of_le (by omega) (by omega)
    have h3 : (2 * Q) * (2 * Q) = 4 * Q ^ 2 := by
      rw [Nat.pow_two, Nat.mul_assoc, ← Nat.mul_assoc Q 2 Q, Nat.mul_comm Q 2, Nat.mul_assoc, Nat.mul_assoc 2 2]
    omega
  have hW_BbV : nnfLen (substSetNNF Y V (substNNF x (.var b) B)) ≤ 4 * Q ^ 2 := by
    have h1 := substSet_substVar_len_le x b Y V B
    have h2 : nnfLen B * (b + V + 4) ≤ (2 * Q) * (2 * Q) :=
      mul_le_mul_of_le (by omega) (by omega)
    have h3 : (2 * Q) * (2 * Q) = 4 * Q ^ 2 := by
      rw [Nat.pow_two, Nat.mul_assoc, ← Nat.mul_assoc Q 2 Q, Nat.mul_comm Q 2, Nat.mul_assoc, Nat.mul_assoc 2 2]
    omega
  have hSqLe : ∀ (n : Nat), n ≤ 5 * Q ^ 2 → (n + 2) ^ 2 ≤ 36 * Q ^ 4 := by
    intro n hn
    have h1 : n + 2 ≤ 6 * Q ^ 2 := by omega
    have h2 : (n + 2) ^ 2 ≤ (6 * Q ^ 2) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_of_le h1 h1
    have h3 : (6 * Q ^ 2) ^ 2 = 36 * Q ^ 4 := by
      rw [Nat.pow_two, ← pow4_ge_sq_sq Q, Nat.mul_assoc,
          ← Nat.mul_assoc (Q ^ 2) 6 (Q ^ 2), Nat.mul_comm (Q ^ 2) 6, Nat.mul_assoc, Nat.mul_assoc 6 6]
    omega
  have hIdWf : rwLen (rwIdentity (biWF x y U rel)) ≤ 24 * 36 * Q ^ 4 := by
    have h1 := rwIdentity_rwLen_le (biWF x y U rel)
    have h2 := hSqLe (nnfLen (biWF x y U rel)) (by omega)
    omega
  have hIdAtA : rwLen (rwIdentity (nnf (substForm x (.var a) rel) .pos)) ≤ 24 * 36 * Q ^ 4 := by
    have h1 := rwIdentity_rwLen_le (nnf (substForm x (.var a) rel) .pos)
    have h2 := hSqLe (nnfLen (nnf (substForm x (.var a) rel) .pos)) (by omega)
    omega
  have hIdBy : rwLen (rwIdentity (substNNF x (.var y) B)) ≤ 24 * 36 * Q ^ 4 := by
    have h1 := rwIdentity_rwLen_le (substNNF x (.var y) B)
    have h2 := hSqLe (nnfLen (substNNF x (.var y) B)) (by omega)
    omega
  have hIdBaU : rwLen (rwIdentity (substSetNNF Y U' (substNNF x (.var a) B))) ≤ 24 * 36 * Q ^ 4 := by
    have h1 := rwIdentity_rwLen_le (substSetNNF Y U' (substNNF x (.var a) B))
    have h2 := hSqLe (nnfLen (substSetNNF Y U' (substNNF x (.var a) B))) (by omega)
    omega
  have hIdBbV : rwLen (rwIdentity (substSetNNF Y V (substNNF x (.var b) B))) ≤ 24 * 36 * Q ^ 4 := by
    have h1 := rwIdentity_rwLen_le (substSetNNF Y V (substNNF x (.var b) B))
    have h2 := hSqLe (nnfLen (substSetNNF Y V (substNNF x (.var b) B))) (by omega)
    omega
  have hZ_B : Z ∉ allSetVarsNNF B := fun hm =>
    (bar_not_mem_allSetVars (S := Z) (Y := Y) (U := U) (body := body) (by omega)).2.2
      ((mem_allSetVarsNNF_nnf Z body .pos).mp hm)
  have hU'_B : U' ∉ allSetVarsNNF B := fun hm =>
    (bar_not_mem_allSetVars (S := U') (Y := Y) (U := U) (body := body) (by omega)).2.2
      ((mem_allSetVarsNNF_nnf U' body .pos).mp hm)
  have h2a := rwBarSub2a_rwLen_le x Y Z y a slack B hZ_B
  have h2b := rwBarSub2b_rwLen_le x Y Z a U' B hU'_B
  have hdWf := nnfLen_dual_le (biWF x y U rel)
  have hdProg := nnfLen_dual_le (barProg x Y body y slack)
  have hdAtA := nnfLen_dual_le (nnf (substForm x (.var a) rel) .pos)
  have hdBy := nnfLen_dual_le (substNNF x (.var y) B)
  have hdBa := nnfLen_dual_le (substNNF x (.var a) B)
  have hdBbV := nnfLen_dual_le (substSetNNF Y V (substNNF x (.var b) B))
  have hdB := nnfLen_dual_le B
  have hnnf_relN : nnfLen (nnf rel .neg) ≤ 2 * W := by
    have := nnfLen_le_four_thirds rel .neg; omega
  have hW_Bb : nnfLen (substNNF x (.var b) B) ≤ 2 * Q ^ 2 := by
    have h1 := substNNF_len_le x (.var b) B
    have h2 : nnfLen B * termLen (.var b) ≤ (2 * Q) * Q :=
      mul_le_mul_of_le (by omega) (by simp [termLen]; omega)
    rw [Nat.pow_two, Nat.mul_assoc] at *; omega
  simp only [rwDeriveBarNatPi11, rwJoinOr, rwLen, rwWeaken_rwLen, rwSubstHead_rwLen,
             seqWidth, groupWidth_eq, List.map, List.length, listSum, nnfLen, termLen]
  dsimp only [W, Q, mN, mS, a, b, Z, U', V, rel, B] at *
  have h2a_irrel : ∀ h1 h2,
      rwLen (rwBarSub2a x Y (barMSet Y U body + 1) y (barMNum x y slack body + 1) slack (nnf body .pos) h1) =
      rwLen (rwBarSub2a x Y (barMSet Y U body + 1) y (barMNum x y slack body + 1) slack (nnf body .pos) h2) :=
    fun _ _ => rfl
  have h2b_irrel : ∀ h1 h2,
      rwLen (rwBarSub2b x Y (barMSet Y U body + 1) (barMNum x y slack body + 1) (barMSet Y U body + 2) (nnf body .pos) h1) =
      rwLen (rwBarSub2b x Y (barMSet Y U body + 1) (barMNum x y slack body + 1) (barMSet Y U body + 2) (nnf body .pos) h2) :=
    fun _ _ => rfl
  rw [h2a_irrel _ hZ_B, h2b_irrel _ hU'_B]
  have hbiC : nnfLen (biCounter x Y (barMSet Y U body + 1) y (barMNum x y slack body + 1) (barRel x y slack) (nnf body .pos)) =
      1 + (y + 2) + (1 + (Y + 2) + (1 + (barMSet Y U body + 1 + 2) +
        (1 + nnfLen (nnf (substForm x (.var (barMNum x y slack body + 1)) (barRel x y slack)) .pos) +
          nnfLen (dualNNF (substNNF x (.var y) (nnf body .pos)))))) := rfl
  have hbiVA : nnfLen (biValue x Y (barMSet Y U body + 1) (barMNum x y slack body + 1) (barMSet Y U body + 2) (nnf body .pos)) =
      1 + (barMSet Y U body + 1 + 2) +
        nnfLen (substSetNNF Y (barMSet Y U body + 2) (substNNF x (.var (barMNum x y slack body + 1)) (nnf body .pos))) := rfl
  have hbiVB : nnfLen (biValue x Y (barMSet Y U body + 1) (barMNum x y slack body + 2) (barMSet Y U body + 3) (nnf body .pos)) =
      1 + (barMSet Y U body + 1 + 2) +
        nnfLen (substSetNNF Y (barMSet Y U body + 3) (substNNF x (.var (barMNum x y slack body + 2)) (nnf body .pos))) := rfl
  have hs1 : "Or0".length = 3 := rfl
  have hs2 : "Or1".length = 3 := rfl
  have hs3 : "All".length = 3 := rfl
  have hs4 : "Cut".length = 3 := rfl
  have hs5 : "BI".length = 2 := rfl
  have hs6 : "Exists".length = 6 := rfl
  have hs7 : "And".length = 3 := rfl
  omega

/-! ## Section 4: Constructive Compiler `compileNatDedToRW` (All 34 `NatDed` Rules) -/

/-- Negated context mapping `Γ ↦ Γ.map (fun g => nnf g .neg)`. -/
def negCtx (Γ : List Form) : List NNFForm :=
  Γ.map (fun g => nnf g .neg)

theorem negCtx_nil : negCtx [] = [] := rfl

theorem negCtx_append (Γ1 Γ2 : List Form) :
    negCtx (Γ1 ++ Γ2) = negCtx Γ1 ++ negCtx Γ2 :=
  List.map_append ..

theorem mem_negCtx_of_mem {g : Form} {Γ : List Form} (h : g ∈ Γ) :
    nnf g .neg ∈ negCtx Γ :=
  List.mem_map.mpr ⟨g, h, rfl⟩

theorem noShadowSeq_append {A B : List NNFForm} (hA : noShadowSeq A) (hB : noShadowSeq B) :
    noShadowSeq (A ++ B) := by
  intro q hq
  rcases List.mem_append.mp hq with h1 | h2
  · exact hA q h1
  · exact hB q h2

theorem noShadowSeq_of_append_left {A B : List NNFForm} (h : noShadowSeq (A ++ B)) :
    noShadowSeq A := fun q hq => h q (List.mem_append.mpr (Or.inl hq))

theorem noShadowSeq_of_append_right {A B : List NNFForm} (h : noShadowSeq (A ++ B)) :
    noShadowSeq B := fun q hq => h q (List.mem_append.mpr (Or.inr hq))

theorem noShadowSeq_singleton_head {A : List NNFForm} {a : NNFForm}
    (h : noShadowSeq (A ++ [a])) : noShadowingNNF [] [] a = true :=
  h a (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))

theorem seqWidth_append_le (A B : List NNFForm) :
    seqWidth (A ++ B) ≤ seqWidth A + seqWidth B := by
  have hsum : listSum ((A ++ B).map nnfLen) = listSum (A.map nnfLen) + listSum (B.map nnfLen) := by
    induction A with
    | nil => simp [listSum]
    | cons a as ih => simp only [List.cons_append, List.map_cons, listSum, ih]; omega
  simp only [seqWidth, groupWidth_eq, List.length_map, List.length_append, hsum]
  omega

/-- Uniform per-node polynomial ceiling `localStepCap W = 32768 * (W + 32) ^ 4`. -/
def localStepCap (W : Nat) : Nat :=
  32768 * (W + 32) ^ 4

private theorem pow4_mono {a b : Nat} (h : a ≤ b) : a ^ 4 ≤ b ^ 4 := by
  have h2 : a ^ 2 ≤ b ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_of_le h h
  rw [← pow4_ge_sq_sq a, ← pow4_ge_sq_sq b]
  exact mul_le_mul_of_le h2 h2

theorem localStepCap_mono {W1 W2 : Nat} (h : W1 ≤ W2) :
    localStepCap W1 ≤ localStepCap W2 :=
  Nat.mul_le_mul_left 32768 (pow4_mono (by omega))

private theorem cap_ge_lin (W : Nat) : 32 * (W + 32) ≤ (W + 32) ^ 2 := by
  rw [Nat.pow_two]; exact Nat.mul_le_mul_right (W + 32) (by omega)

private theorem cap_ge_sq (W : Nat) : 1024 * (W + 32) ^ 2 ≤ (W + 32) ^ 4 := by
  rw [← pow4_ge_sq_sq (W + 32)]
  have h1 : 1024 ≤ (W + 32) ^ 2 := by
    rw [Nat.pow_two]; exact mul_le_mul_of_le (by omega : 32 ≤ W + 32) (by omega : 32 ≤ W + 32)
  exact Nat.mul_le_mul_right ((W + 32) ^ 2) h1

private theorem cap_ge_cube (W : Nat) : 32 * (W + 32) ^ 3 ≤ (W + 32) ^ 4 := by
  have h1 : (W + 32) ^ 4 = (W + 32) * (W + 32) ^ 3 := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [h1]
  exact Nat.mul_le_mul_right ((W + 32) ^ 3) (by omega)

/-! ### 4A. PA Axioms & Modular Rule Compilers -/

private def rwPaAddZero : RWProof [nnf paAddZero .pos] :=
  RWProof.allNum [] 20 (.eq (.add (.var 20) .zero) (.var 20)) 20
    (freeForTermNNF_self 20 _) (fun _ h => by cases h) (by simp [freeVarsNNF])
    (rwSubstHead (substNNF_self 20 _).symm (RWProof.addzero [] 20))

private def rwPaAddSucc : RWProof [nnf paAddSucc .pos] :=
  let body := NNFForm.eq (.add (.var 20) (.succ (.var 21))) (.succ (.add (.var 20) (.var 21)))
  let p1 := RWProof.allNum [] 21 body 21 (freeForTermNNF_self 21 _) (fun _ h => by cases h)
    (by simp [freeVarsNNF]) (rwSubstHead (substNNF_self 21 _).symm (RWProof.addsucc [] 20 21))
  RWProof.allNum [] 20 (.all 21 body) 20 (freeForTermNNF_self 20 _) (fun _ h => by cases h)
    (by simp [freeVarsNNF]) (rwSubstHead (substNNF_self 20 _).symm p1)

private def rwPaMulZero : RWProof [nnf paMulZero .pos] :=
  RWProof.allNum [] 20 (.eq (.mul (.var 20) .zero) .zero) 20
    (freeForTermNNF_self 20 _) (fun _ h => by cases h) (by simp [freeVarsNNF])
    (rwSubstHead (substNNF_self 20 _).symm (RWProof.mulzero [] 20))

private def rwPaMulSucc : RWProof [nnf paMulSucc .pos] :=
  let body := NNFForm.eq (.mul (.var 20) (.succ (.var 21))) (.add (.mul (.var 20) (.var 21)) (.var 20))
  let p1 := RWProof.allNum [] 21 body 21 (freeForTermNNF_self 21 _) (fun _ h => by cases h)
    (by simp [freeVarsNNF]) (rwSubstHead (substNNF_self 21 _).symm (RWProof.mulsucc [] 20 21))
  RWProof.allNum [] 20 (.all 21 body) 20 (freeForTermNNF_self 20 _) (fun _ h => by cases h)
    (by simp [freeVarsNNF]) (rwSubstHead (substNNF_self 20 _).symm p1)

private def rwPaSuccInj : RWProof [nnf paSuccInj .pos] :=
  let body := NNFForm.or (.neq (.succ (.var 20)) (.succ (.var 21))) (.eq (.var 20) (.var 21))
  let p0 := rwJoinOr [] (.neq (.succ (.var 20)) (.succ (.var 21))) (.eq (.var 20) (.var 21))
    (RWProof.succinj [] 20 21)
  let p1 := RWProof.allNum [] 21 body 21 (freeForTermNNF_self 21 _) (fun _ h => by cases h)
    (by simp [freeVarsNNF]) (rwSubstHead (substNNF_self 21 _).symm p0)
  RWProof.allNum [] 20 (.all 21 body) 20 (freeForTermNNF_self 20 _) (fun _ h => by cases h)
    (by simp [freeVarsNNF]) (rwSubstHead (substNNF_self 20 _).symm p1)

private def rwPaSuccNonZero : RWProof [nnf paSuccNonZero .pos] :=
  RWProof.allNum [] 20 (.neq (.succ (.var 20)) .zero) 20
    (freeForTermNNF_self 20 _) (fun _ h => by cases h) (by simp [freeVarsNNF])
    (rwSubstHead (substNNF_self 20 _).symm (RWProof.succnonzero [] 20))

private theorem rwPa_checkDomain :
    checkDomain rwPaAddZero ∧ checkDomain rwPaAddSucc ∧ checkDomain rwPaMulZero ∧
    checkDomain rwPaMulSucc ∧ checkDomain rwPaSuccInj ∧ checkDomain rwPaSuccNonZero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rwPaAddZero rwSubstHead; exact ⟨noShadowSeq_cons rfl noShadowSeq_nil, noShadowSeq_cons rfl noShadowSeq_nil, noShadowSeq_cons rfl noShadowSeq_nil⟩
  · unfold rwPaAddSucc rwSubstHead
    exact ⟨noShadowSeq_cons rfl noShadowSeq_nil, noShadowSeq_cons rfl noShadowSeq_nil,
           noShadowSeq_cons rfl noShadowSeq_nil, noShadowSeq_cons rfl noShadowSeq_nil, noShadowSeq_cons rfl noShadowSeq_nil⟩
  · unfold rwPaMulZero rwSubstHead; exact ⟨noShadowSeq_cons rfl noShadowSeq_nil, noShadowSeq_cons rfl noShadowSeq_nil, noShadowSeq_cons rfl noShadowSeq_nil⟩
  · unfold rwPaMulSucc rwSubstHead
    exact ⟨noShadowSeq_cons rfl noShadowSeq_nil, noShadowSeq_cons rfl noShadowSeq_nil,
           noShadowSeq_cons rfl noShadowSeq_nil, noShadowSeq_cons rfl noShadowSeq_nil, noShadowSeq_cons rfl noShadowSeq_nil⟩
  · unfold rwPaSuccInj rwSubstHead
    exact ⟨noShadowSeq_cons rfl noShadowSeq_nil, noShadowSeq_cons rfl noShadowSeq_nil,
           noShadowSeq_cons rfl noShadowSeq_nil, noShadowSeq_cons rfl noShadowSeq_nil,
           rwJoinOr_checkDomain (noShadowSeq_cons rfl noShadowSeq_nil)
             (noShadowSeq_cons rfl (noShadowSeq_cons rfl noShadowSeq_nil))⟩
  · unfold rwPaSuccNonZero rwSubstHead; exact ⟨noShadowSeq_cons rfl noShadowSeq_nil, noShadowSeq_cons rfl noShadowSeq_nil, noShadowSeq_cons rfl noShadowSeq_nil⟩

private theorem rwPa_rwLen_le (W : Nat) :
    rwLen rwPaAddZero ≤ localStepCap W ∧ rwLen rwPaAddSucc ≤ localStepCap W ∧
    rwLen rwPaMulZero ≤ localStepCap W ∧ rwLen rwPaMulSucc ≤ localStepCap W ∧
    rwLen rwPaSuccInj ≤ localStepCap W ∧ rwLen rwPaSuccNonZero ≤ localStepCap W := by
  have hbase : 10000 ≤ localStepCap W := by
    have h1 := localStepCap_mono (Nat.zero_le W)
    have h2 : 10000 ≤ localStepCap 0 := by decide
    omega
  have h1 : rwLen rwPaAddZero ≤ 10000 := by decide
  have h2 : rwLen rwPaAddSucc ≤ 10000 := by decide
  have h3 : rwLen rwPaMulZero ≤ 10000 := by decide
  have h4 : rwLen rwPaMulSucc ≤ 10000 := by decide
  have h5 : rwLen rwPaSuccInj ≤ 10000 := by decide
  have h6 : rwLen rwPaSuccNonZero ≤ 10000 := by decide
  omega

/-- Rule helper: `specNum`. -/
private def rwStepSpecNum (Δ : List NNFForm) (x : Nat) (body : Form) (t : Term)
    (hfree : freeForTerm x t body = true)
    (p : RWProof (Δ ++ [nnf (.all x body) .pos])) :
    RWProof (Δ ++ [nnf (substForm x t body) .pos]) :=
  let B := nnf body .pos
  let subB := substNNF x t B
  have hEq : nnf (substForm x t body) .pos = subB := nnf_substForm x t body .pos
  let side := Δ ++ [subB]
  let pPos : RWProof (.all x B :: side) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_append, List.mem_singleton] at hg
      simp only [side, List.mem_cons, List.mem_append]
      rcases hg with hΔ | rfl
      · exact Or.inr (Or.inl hΔ)
      · exact Or.inl rfl) p
  let pId : RWProof (substNNF x t (dualNNF B) :: side) :=
    rwSubstHead (dualNNF_substNNF x t B)
      (rwWeaken (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        simp only [side, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        rcases hg with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)) (rwIdentity subB))
  let pNeg : RWProof (dualNNF (.all x B) :: side) :=
    RWProof.exNum side x (dualNNF B) t (by rw [freeForTermNNF_dual, freeForTermNNF_nnf]; exact hfree) pId
  rwWeaken (fun g hg => by
    simp only [side, List.mem_append, List.mem_singleton] at hg ⊢
    rcases hg with hΔ | rfl; exact Or.inl hΔ; exact Or.inr hEq.symm)
    (RWProof.cut side (.all x B) pPos pNeg)

private theorem rwStepSpecNum_checkDomain (Δ : List NNFForm) (x : Nat) (body : Form) (t : Term)
    (hfree : freeForTerm x t body = true) (p : RWProof (Δ ++ [nnf (.all x body) .pos]))
    (hΔ : noShadowSeq Δ) (hAll : noShadowingNNF [] [] (nnf (.all x body) .pos) = true)
    (hp : checkDomain p) :
    checkDomain (rwStepSpecNum Δ x body t hfree p) := by
  have hB : noShadowingNNF [] [] (nnf body .pos) = true := noShadowingNNF_of_all hAll
  have hSubB : noShadowingNNF [] [] (substNNF x t (nnf body .pos)) = true := by
    rw [noShadowingNNF_substNNF]; exact hB
  have hSubB' : noShadowingNNF [] [] (nnf (substForm x t body) .pos) = true := by
    rw [nnf_substForm]; exact hSubB
  have hdSubB : noShadowingNNF [] [] (dualNNF (substNNF x t (nnf body .pos))) = true := by
    rw [noShadowingNNF_dual]; exact hSubB
  have hSubDB : noShadowingNNF [] [] (substNNF x t (dualNNF (nnf body .pos))) = true := by
    rw [noShadowingNNF_substNNF, noShadowingNNF_dual]; exact hB
  have hdAll : noShadowingNNF [] [] (dualNNF (.all x (nnf body .pos))) = true := by
    rw [noShadowingNNF_dual]; exact hAll
  have hSide : noShadowSeq (Δ ++ [substNNF x t (nnf body .pos)]) :=
    noShadowSeq_append hΔ (noShadowSeq_cons hSubB noShadowSeq_nil)
  have hOut : noShadowSeq (Δ ++ [nnf (substForm x t body) .pos]) :=
    noShadowSeq_append hΔ (noShadowSeq_cons hSubB' noShadowSeq_nil)
  unfold rwStepSpecNum rwWeaken rwSubstHead
  exact ⟨hOut, hSide, ⟨noShadowSeq_cons hAll hSide, hp⟩,
    noShadowSeq_cons hdAll hSide, noShadowSeq_cons hSubDB hSide, noShadowSeq_cons hdSubB hSide,
    rwIdentity_checkDomain _ hSubB⟩

private theorem rwStepSpecNum_rwLen_le (Δ : List NNFForm) (x : Nat) (body : Form) (t : Term)
    (hfree : freeForTerm x t body = true) (p : RWProof (Δ ++ [nnf (.all x body) .pos]))
    (W : Nat) (hΔ : seqWidth Δ ≤ W) (hAll : asciiLen (.all x body) ≤ W)
    (hSub : asciiLen (substForm x t body) ≤ W) (ht : termLen t ≤ W) :
    rwLen (rwStepSpecNum Δ x body t hfree p) ≤ rwLen p + localStepCap W := by
  have hB : nnfLen (nnf body .pos) ≤ 2 * W := by
    have := nnfLen_le_four_thirds body .pos; simp only [asciiLen] at hAll; omega
  have hSubB : nnfLen (substNNF x t (nnf body .pos)) ≤ 2 * W := by
    have := nnfLen_le_four_thirds (substForm x t body) .pos; rw [nnf_substForm] at this; omega
  have hdB := nnfLen_dual_le (nnf body .pos)
  have hx : x ≤ W := by simp only [asciiLen] at hAll; omega
  have hid := rwIdentity_rwLen_le (substNNF x t (nnf body .pos))
  have hSq : (nnfLen (substNNF x t (nnf body .pos)) + 2) ^ 2 ≤ 4 * (W + 32) ^ 2 := by
    have h1 : nnfLen (substNNF x t (nnf body .pos)) + 2 ≤ 2 * (W + 32) := by omega
    have h2 : (nnfLen (substNNF x t (nnf body .pos)) + 2) ^ 2 ≤ (2 * (W + 32)) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_of_le h1 h1
    have h3 : (2 * (W + 32)) ^ 2 = 4 * (W + 32) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.mul_assoc, ← Nat.mul_assoc (W + 32) 2 (W + 32),
          Nat.mul_comm (W + 32) 2, Nat.mul_assoc, Nat.mul_assoc 2 2]
    omega
  have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
  have hS1 := seqWidth_append_singleton Δ (substNNF x t (nnf body .pos))
  have hS2 := seqWidth_cons_le (.ex x (dualNNF (nnf body .pos))) (Δ ++ [substNNF x t (nnf body .pos)])
  unfold rwStepSpecNum
  dsimp only
  simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, groupWidth_eq, List.length, listSum, nnfLen] at *
  have hs1 : "Cut".length = 3 := rfl
  have hs2 : "Exists".length = 6 := rfl
  unfold localStepCap
  omega

/-- Rule helper: `specSet`. -/
private def rwStepSpecSet (Δ : List NNFForm) (X Y : Nat) (body : Form)
    (hfree : freeForSet X Y body = true)
    (p : RWProof (Δ ++ [nnf (.allSet X body) .pos])) :
    RWProof (Δ ++ [nnf (substSetForm X Y body) .pos]) :=
  let B := nnf body .pos
  let subB := substSetNNF X Y B
  have hEq : nnf (substSetForm X Y body) .pos = subB := nnf_substSetForm X Y body .pos
  let side := Δ ++ [subB]
  let pPos : RWProof (.allSet X B :: side) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_append, List.mem_singleton] at hg
      simp only [side, List.mem_cons, List.mem_append]
      rcases hg with hΔ | rfl; exact Or.inr (Or.inl hΔ); exact Or.inl rfl) p
  let pId : RWProof (substSetNNF X Y (dualNNF B) :: side) :=
    rwSubstHead (dualNNF_substSetNNF X Y B)
      (rwWeaken (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        simp only [side, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        rcases hg with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)) (rwIdentity subB))
  let pNeg : RWProof (dualNNF (.allSet X B) :: side) :=
    RWProof.exSet side X (dualNNF B) Y (by rw [freeForSetNNF_dual, freeForSetNNF_nnf]; exact hfree) pId
  rwWeaken (fun g hg => by
    simp only [side, List.mem_append, List.mem_singleton] at hg ⊢
    rcases hg with hΔ | rfl; exact Or.inl hΔ; exact Or.inr hEq.symm)
    (RWProof.cut side (.allSet X B) pPos pNeg)

private theorem rwStepSpecSet_checkDomain (Δ : List NNFForm) (X Y : Nat) (body : Form)
    (hfree : freeForSet X Y body = true) (p : RWProof (Δ ++ [nnf (.allSet X body) .pos]))
    (hΔ : noShadowSeq Δ) (hAll : noShadowingNNF [] [] (nnf (.allSet X body) .pos) = true)
    (hp : checkDomain p) :
    checkDomain (rwStepSpecSet Δ X Y body hfree p) := by
  have hB : noShadowingNNF [] [] (nnf body .pos) = true := noShadowingNNF_of_allSet hAll
  have hSubB : noShadowingNNF [] [] (substSetNNF X Y (nnf body .pos)) = true := by
    rw [noShadowingNNF_substSetNNF]; exact hB
  have hSubB' : noShadowingNNF [] [] (nnf (substSetForm X Y body) .pos) = true := by
    rw [nnf_substSetForm]; exact hSubB
  have hdSubB : noShadowingNNF [] [] (dualNNF (substSetNNF X Y (nnf body .pos))) = true := by
    rw [noShadowingNNF_dual]; exact hSubB
  have hSubDB : noShadowingNNF [] [] (substSetNNF X Y (dualNNF (nnf body .pos))) = true := by
    rw [noShadowingNNF_substSetNNF, noShadowingNNF_dual]; exact hB
  have hdAll : noShadowingNNF [] [] (dualNNF (.allSet X (nnf body .pos))) = true := by
    rw [noShadowingNNF_dual]; exact hAll
  have hSide : noShadowSeq (Δ ++ [substSetNNF X Y (nnf body .pos)]) :=
    noShadowSeq_append hΔ (noShadowSeq_cons hSubB noShadowSeq_nil)
  have hOut : noShadowSeq (Δ ++ [nnf (substSetForm X Y body) .pos]) :=
    noShadowSeq_append hΔ (noShadowSeq_cons hSubB' noShadowSeq_nil)
  unfold rwStepSpecSet rwWeaken rwSubstHead
  exact ⟨hOut, hSide, ⟨noShadowSeq_cons hAll hSide, hp⟩,
    noShadowSeq_cons hdAll hSide, noShadowSeq_cons hSubDB hSide, noShadowSeq_cons hdSubB hSide,
    rwIdentity_checkDomain _ hSubB⟩

private theorem rwStepSpecSet_rwLen_le (Δ : List NNFForm) (X Y : Nat) (body : Form)
    (hfree : freeForSet X Y body = true) (p : RWProof (Δ ++ [nnf (.allSet X body) .pos]))
    (W : Nat) (hΔ : seqWidth Δ ≤ W) (hAll : asciiLen (.allSet X body) ≤ W)
    (hSub : asciiLen (substSetForm X Y body) ≤ W) (hY : Y ≤ W) :
    rwLen (rwStepSpecSet Δ X Y body hfree p) ≤ rwLen p + localStepCap W := by
  have hB : nnfLen (nnf body .pos) ≤ 2 * W := by
    have := nnfLen_le_four_thirds body .pos; simp only [asciiLen] at hAll; omega
  have hSubB : nnfLen (substSetNNF X Y (nnf body .pos)) ≤ 2 * W := by
    have := nnfLen_le_four_thirds (substSetForm X Y body) .pos; rw [nnf_substSetForm] at this; omega
  have hdB := nnfLen_dual_le (nnf body .pos)
  have hX : X ≤ W := by simp only [asciiLen] at hAll; omega
  have hid := rwIdentity_rwLen_le (substSetNNF X Y (nnf body .pos))
  have hSq : (nnfLen (substSetNNF X Y (nnf body .pos)) + 2) ^ 2 ≤ 4 * (W + 32) ^ 2 := by
    have h1 : nnfLen (substSetNNF X Y (nnf body .pos)) + 2 ≤ 2 * (W + 32) := by omega
    have h2 : (nnfLen (substSetNNF X Y (nnf body .pos)) + 2) ^ 2 ≤ (2 * (W + 32)) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_of_le h1 h1
    have h3 : (2 * (W + 32)) ^ 2 = 4 * (W + 32) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.mul_assoc, ← Nat.mul_assoc (W + 32) 2 (W + 32),
          Nat.mul_comm (W + 32) 2, Nat.mul_assoc, Nat.mul_assoc 2 2]
    omega
  have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
  have hS1 := seqWidth_append_singleton Δ (substSetNNF X Y (nnf body .pos))
  have hS2 := seqWidth_cons_le (.exSet X (dualNNF (nnf body .pos))) (Δ ++ [substSetNNF X Y (nnf body .pos)])
  unfold rwStepSpecSet
  dsimp only
  simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, groupWidth_eq, List.length, listSum, nnfLen] at *
  have hs1 : "Cut".length = 3 := rfl
  have hs2 : "Exists".length = 6 := rfl
  unfold localStepCap
  omega

/-- Rule helper: `left` (conjunction elimination left). -/
private def rwStepLeft (Δ : List NNFForm) (a b : Form)
    (p : RWProof (Δ ++ [nnf (.and a b) .pos])) : RWProof (Δ ++ [nnf a .pos]) :=
  let A := nnf a .pos; let B := nnf b .pos
  let side := Δ ++ [A]
  let pPos : RWProof (.and A B :: side) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_append, List.mem_singleton] at hg
      simp only [side, List.mem_cons, List.mem_append]
      rcases hg with hΔ | rfl; exact Or.inr (Or.inl hΔ); exact Or.inl rfl) p
  let pNeg : RWProof (.or (dualNNF A) (dualNNF B) :: side) :=
    RWProof.or0 side (dualNNF A) (dualNNF B)
      (rwWeaken (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        simp only [side, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        rcases hg with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)) (rwIdentity A))
  RWProof.cut side (.and A B) pPos pNeg

private theorem rwStepLeft_checkDomain (Δ : List NNFForm) (a b : Form)
    (p : RWProof (Δ ++ [nnf (.and a b) .pos]))
    (hΔ : noShadowSeq Δ) (hAB : noShadowingNNF [] [] (nnf (.and a b) .pos) = true)
    (hp : checkDomain p) : checkDomain (rwStepLeft Δ a b p) := by
  have hA : noShadowingNNF [] [] (nnf a .pos) = true := ((Bool.and_eq_true ..).mp hAB).1
  have hB : noShadowingNNF [] [] (nnf b .pos) = true := ((Bool.and_eq_true ..).mp hAB).2
  have hdA : noShadowingNNF [] [] (dualNNF (nnf a .pos)) = true := by rw [noShadowingNNF_dual]; exact hA
  have hdB : noShadowingNNF [] [] (dualNNF (nnf b .pos)) = true := by rw [noShadowingNNF_dual]; exact hB
  have hOr : noShadowingNNF [] [] (.or (dualNNF (nnf a .pos)) (dualNNF (nnf b .pos))) = true := by
    rw [noShadowingNNF]; simp [hdA, hdB]
  have hSide := noShadowSeq_append hΔ (noShadowSeq_cons hA noShadowSeq_nil)
  unfold rwStepLeft rwWeaken
  exact ⟨hSide, ⟨noShadowSeq_cons hAB hSide, hp⟩, noShadowSeq_cons hOr hSide,
    noShadowSeq_cons hdA hSide, rwIdentity_checkDomain _ hA⟩

private theorem rwStepLeft_rwLen_le (Δ : List NNFForm) (a b : Form)
    (p : RWProof (Δ ++ [nnf (.and a b) .pos]))
    (W : Nat) (hΔ : seqWidth Δ ≤ W) (hAB : asciiLen (.and a b) ≤ W) :
    rwLen (rwStepLeft Δ a b p) ≤ rwLen p + localStepCap W := by
  have hA : nnfLen (nnf a .pos) ≤ 2 * W := by
    have := nnfLen_le_four_thirds a .pos; simp only [asciiLen] at hAB; omega
  have hB : nnfLen (nnf b .pos) ≤ 2 * W := by
    have := nnfLen_le_four_thirds b .pos; simp only [asciiLen] at hAB; omega
  have hdA := nnfLen_dual_le (nnf a .pos); have hdB := nnfLen_dual_le (nnf b .pos)
  have hid := rwIdentity_rwLen_le (nnf a .pos)
  have hSq : (nnfLen (nnf a .pos) + 2) ^ 2 ≤ 4 * (W + 32) ^ 2 := by
    have h1 : nnfLen (nnf a .pos) + 2 ≤ 2 * (W + 32) := by omega
    have h2 : (nnfLen (nnf a .pos) + 2) ^ 2 ≤ (2 * (W + 32)) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_of_le h1 h1
    have h3 : (2 * (W + 32)) ^ 2 = 4 * (W + 32) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.mul_assoc, ← Nat.mul_assoc (W + 32) 2 (W + 32),
          Nat.mul_comm (W + 32) 2, Nat.mul_assoc, Nat.mul_assoc 2 2]
    omega
  have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
  have hS1 := seqWidth_append_singleton Δ (nnf a .pos)
  have hS2 := seqWidth_cons_le (.or (dualNNF (nnf a .pos)) (dualNNF (nnf b .pos))) (Δ ++ [nnf a .pos])
  unfold rwStepLeft; dsimp only
  simp only [rwLen, rwWeaken_rwLen, groupWidth_eq, List.length, listSum, nnfLen] at *
  have hs1 : "Cut".length = 3 := rfl; have hs2 : "Or0".length = 3 := rfl
  unfold localStepCap; omega

/-- Rule helper: `right` (conjunction elimination right). -/
private def rwStepRight (Δ : List NNFForm) (a b : Form)
    (p : RWProof (Δ ++ [nnf (.and a b) .pos])) : RWProof (Δ ++ [nnf b .pos]) :=
  let A := nnf a .pos; let B := nnf b .pos
  let side := Δ ++ [B]
  let pPos : RWProof (.and A B :: side) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_append, List.mem_singleton] at hg
      simp only [side, List.mem_cons, List.mem_append]
      rcases hg with hΔ | rfl; exact Or.inr (Or.inl hΔ); exact Or.inl rfl) p
  let pNeg : RWProof (.or (dualNNF A) (dualNNF B) :: side) :=
    RWProof.or1 side (dualNNF A) (dualNNF B)
      (rwWeaken (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        simp only [side, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        rcases hg with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)) (rwIdentity B))
  RWProof.cut side (.and A B) pPos pNeg

private theorem rwStepRight_checkDomain (Δ : List NNFForm) (a b : Form)
    (p : RWProof (Δ ++ [nnf (.and a b) .pos]))
    (hΔ : noShadowSeq Δ) (hAB : noShadowingNNF [] [] (nnf (.and a b) .pos) = true)
    (hp : checkDomain p) : checkDomain (rwStepRight Δ a b p) := by
  have hA : noShadowingNNF [] [] (nnf a .pos) = true := ((Bool.and_eq_true ..).mp hAB).1
  have hB : noShadowingNNF [] [] (nnf b .pos) = true := ((Bool.and_eq_true ..).mp hAB).2
  have hdA : noShadowingNNF [] [] (dualNNF (nnf a .pos)) = true := by rw [noShadowingNNF_dual]; exact hA
  have hdB : noShadowingNNF [] [] (dualNNF (nnf b .pos)) = true := by rw [noShadowingNNF_dual]; exact hB
  have hOr : noShadowingNNF [] [] (.or (dualNNF (nnf a .pos)) (dualNNF (nnf b .pos))) = true := by
    rw [noShadowingNNF]; simp [hdA, hdB]
  have hSide := noShadowSeq_append hΔ (noShadowSeq_cons hB noShadowSeq_nil)
  unfold rwStepRight rwWeaken
  exact ⟨hSide, ⟨noShadowSeq_cons hAB hSide, hp⟩, noShadowSeq_cons hOr hSide,
    noShadowSeq_cons hdB hSide, rwIdentity_checkDomain _ hB⟩

private theorem rwStepRight_rwLen_le (Δ : List NNFForm) (a b : Form)
    (p : RWProof (Δ ++ [nnf (.and a b) .pos]))
    (W : Nat) (hΔ : seqWidth Δ ≤ W) (hAB : asciiLen (.and a b) ≤ W) :
    rwLen (rwStepRight Δ a b p) ≤ rwLen p + localStepCap W := by
  have hA : nnfLen (nnf a .pos) ≤ 2 * W := by
    have := nnfLen_le_four_thirds a .pos; simp only [asciiLen] at hAB; omega
  have hB : nnfLen (nnf b .pos) ≤ 2 * W := by
    have := nnfLen_le_four_thirds b .pos; simp only [asciiLen] at hAB; omega
  have hdA := nnfLen_dual_le (nnf a .pos); have hdB := nnfLen_dual_le (nnf b .pos)
  have hid := rwIdentity_rwLen_le (nnf b .pos)
  have hSq : (nnfLen (nnf b .pos) + 2) ^ 2 ≤ 4 * (W + 32) ^ 2 := by
    have h1 : nnfLen (nnf b .pos) + 2 ≤ 2 * (W + 32) := by omega
    have h2 : (nnfLen (nnf b .pos) + 2) ^ 2 ≤ (2 * (W + 32)) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_of_le h1 h1
    have h3 : (2 * (W + 32)) ^ 2 = 4 * (W + 32) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.mul_assoc, ← Nat.mul_assoc (W + 32) 2 (W + 32),
          Nat.mul_comm (W + 32) 2, Nat.mul_assoc, Nat.mul_assoc 2 2]
    omega
  have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
  have hS1 := seqWidth_append_singleton Δ (nnf b .pos)
  have hS2 := seqWidth_cons_le (.or (dualNNF (nnf a .pos)) (dualNNF (nnf b .pos))) (Δ ++ [nnf b .pos])
  unfold rwStepRight; dsimp only
  simp only [rwLen, rwWeaken_rwLen, groupWidth_eq, List.length, listSum, nnfLen] at *
  have hs1 : "Cut".length = 3 := rfl; have hs2 : "Or1".length = 3 := rfl
  unfold localStepCap; omega

/-- Rule helper: `apply` (modus ponens). -/
private def rwStepApply (Δ1 Δ2 : List NNFForm) (a b : Form)
    (p1 : RWProof (Δ1 ++ [nnf (.imp a b) .pos]))
    (p2 : RWProof (Δ2 ++ [nnf a .pos])) :
    RWProof ((Δ1 ++ Δ2) ++ [nnf b .pos]) :=
  let A := nnf a .pos; let nA := nnf a .neg; let B := nnf b .pos
  let side := (Δ1 ++ Δ2) ++ [B]
  let pPos : RWProof (.or nA B :: side) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_append, List.mem_singleton] at hg
      simp only [side, List.mem_cons, List.mem_append]
      rcases hg with h1 | rfl; exact Or.inr (Or.inl (Or.inl h1)); exact Or.inl rfl) p1
  let pA : RWProof (A :: side) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_append, List.mem_singleton] at hg
      simp only [side, List.mem_cons, List.mem_append]
      rcases hg with h2 | rfl; exact Or.inr (Or.inl (Or.inr h2)); exact Or.inl rfl) p2
  let pB : RWProof (dualNNF B :: side) :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      simp only [side, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      rcases hg with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)) (rwIdentity B)
  have hdImp : dualNNF (.or nA B) = .and A (dualNNF B) := by
    simp [dualNNF, nA, A, nnf_neg_eq_dual, dualNNF_involutive]
  let pNeg : RWProof (dualNNF (.or nA B) :: side) :=
    rwSubstHead hdImp.symm (RWProof.and side A (dualNNF B) pA pB)
  RWProof.cut side (.or nA B) pPos pNeg

private theorem rwStepApply_checkDomain (Δ1 Δ2 : List NNFForm) (a b : Form)
    (p1 : RWProof (Δ1 ++ [nnf (.imp a b) .pos]))
    (p2 : RWProof (Δ2 ++ [nnf a .pos]))
    (hΔ1 : noShadowSeq Δ1) (hΔ2 : noShadowSeq Δ2)
    (hImp : noShadowingNNF [] [] (nnf (.imp a b) .pos) = true)
    (hp1 : checkDomain p1) (hp2 : checkDomain p2) :
    checkDomain (rwStepApply Δ1 Δ2 a b p1 p2) := by
  have hnA : noShadowingNNF [] [] (nnf a .neg) = true := ((Bool.and_eq_true ..).mp hImp).1
  have hB : noShadowingNNF [] [] (nnf b .pos) = true := ((Bool.and_eq_true ..).mp hImp).2
  have hA : noShadowingNNF [] [] (nnf a .pos) = true := by
    rw [← noShadowingNNF_dual, ← nnf_neg_eq_dual]; exact hnA
  have hdB : noShadowingNNF [] [] (dualNNF (nnf b .pos)) = true := by rw [noShadowingNNF_dual]; exact hB
  have hdImp : noShadowingNNF [] [] (dualNNF (.or (nnf a .neg) (nnf b .pos))) = true := by
    rw [noShadowingNNF_dual]; exact hImp
  have hAnd : noShadowingNNF [] [] (.and (nnf a .pos) (dualNNF (nnf b .pos))) = true := by
    rw [noShadowingNNF]; simp [hA, hdB]
  have hSide := noShadowSeq_append (noShadowSeq_append hΔ1 hΔ2) (noShadowSeq_cons hB noShadowSeq_nil)
  unfold rwStepApply rwWeaken rwSubstHead
  exact ⟨hSide, ⟨noShadowSeq_cons hImp hSide, hp1⟩, noShadowSeq_cons hdImp hSide,
    noShadowSeq_cons hAnd hSide, ⟨noShadowSeq_cons hA hSide, hp2⟩,
    noShadowSeq_cons hdB hSide, rwIdentity_checkDomain _ hB⟩

private theorem rwStepApply_rwLen_le (Δ1 Δ2 : List NNFForm) (a b : Form)
    (p1 : RWProof (Δ1 ++ [nnf (.imp a b) .pos]))
    (p2 : RWProof (Δ2 ++ [nnf a .pos]))
    (W : Nat) (h1 : seqWidth Δ1 ≤ W) (h2 : seqWidth Δ2 ≤ W) (hImp : asciiLen (.imp a b) ≤ W) :
    rwLen (rwStepApply Δ1 Δ2 a b p1 p2) ≤ rwLen p1 + rwLen p2 + localStepCap W := by
  have hA : nnfLen (nnf a .pos) ≤ 2 * W := by
    have := nnfLen_le_four_thirds a .pos; simp only [asciiLen] at hImp; omega
  have hnA : nnfLen (nnf a .neg) ≤ 2 * W := by
    have := nnfLen_le_four_thirds a .neg; simp only [asciiLen] at hImp; omega
  have hB : nnfLen (nnf b .pos) ≤ 2 * W := by
    have := nnfLen_le_four_thirds b .pos; simp only [asciiLen] at hImp; omega
  have hdB := nnfLen_dual_le (nnf b .pos)
  have hid := rwIdentity_rwLen_le (nnf b .pos)
  have hSq : (nnfLen (nnf b .pos) + 2) ^ 2 ≤ 4 * (W + 32) ^ 2 := by
    have ha : nnfLen (nnf b .pos) + 2 ≤ 2 * (W + 32) := by omega
    have hb : (nnfLen (nnf b .pos) + 2) ^ 2 ≤ (2 * (W + 32)) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_of_le ha ha
    have hc : (2 * (W + 32)) ^ 2 = 4 * (W + 32) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.mul_assoc, ← Nat.mul_assoc (W + 32) 2 (W + 32),
          Nat.mul_comm (W + 32) 2, Nat.mul_assoc, Nat.mul_assoc 2 2]
    omega
  have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
  have hS0 := seqWidth_append_le Δ1 Δ2
  have hS1 := seqWidth_append_singleton (Δ1 ++ Δ2) (nnf b .pos)
  have hS2 := seqWidth_cons_le (.and (nnf a .pos) (dualNNF (nnf b .pos))) ((Δ1 ++ Δ2) ++ [nnf b .pos])
  unfold rwStepApply; dsimp only
  simp only [rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, groupWidth_eq, List.length, listSum, nnfLen] at *
  have hs1 : "Cut".length = 3 := rfl; have hs2 : "And".length = 3 := rfl
  unfold localStepCap; omega

/-- Rule helper: `sym` (symmetry of equality). -/
private def rwStepSym (Δ : List NNFForm) (s t : Term)
    (p : RWProof (Δ ++ [.eq s t])) : RWProof (Δ ++ [.eq t s]) :=
  let v := maxListNat (termVars s ++ termVars t) + 1
  have hv_s : v ∉ termVars s := fun hm => by
    have h1 : v ≤ maxListNat (termVars s ++ termVars t) :=
      le_maxListNat_of_mem (List.mem_append.mpr (Or.inl hm))
    omega
  have hSubS : substNNF v s (.eq (.var v) s) = .eq s s := by
    simp [substNNF, substTerm, substTerm_of_not_mem hv_s]
  have hSubT : substNNF v t (.eq (.var v) s) = .eq t s := by
    simp [substNNF, substTerm, substTerm_of_not_mem hv_s]
  let pAx : RWProof [.neq s t, .neq s s, .eq t s] :=
    rwWeaken (fun g hg => by
      simp only [hSubS, hSubT, dualNNF, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      exact hg) (RWProof.ax2Subst [] v (.eq (.var v) s) s t rfl)
  let pImp : RWProof [.neq s t, .eq t s] :=
    RWProof.cut [.neq s t, .eq t s] (.eq s s)
      (rwWeaken (fun g hg => by
        simp only [List.mem_singleton] at hg; subst hg; exact List.mem_cons_self ..) (RWProof.reflex [] s))
      (rwWeaken (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
        rcases hg with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)) pAx)
  let side := Δ ++ [.eq t s]
  RWProof.cut side (.eq s t)
    (rwWeaken (fun g hg => by
      simp only [List.mem_append, List.mem_singleton] at hg
      simp only [side, List.mem_cons, List.mem_append]
      rcases hg with hΔ | rfl; exact Or.inr (Or.inl hΔ); exact Or.inl rfl) p)
    (rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      simp only [side, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      rcases hg with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)) pImp)

private theorem rwStepSym_checkDomain (Δ : List NNFForm) (s t : Term)
    (p : RWProof (Δ ++ [.eq s t])) (hΔ : noShadowSeq Δ) (hp : checkDomain p) :
    checkDomain (rwStepSym Δ s t p) := by
  have hSide : noShadowSeq (Δ ++ [.eq t s]) := noShadowSeq_append hΔ (noShadowSeq_cons rfl noShadowSeq_nil)
  unfold rwStepSym rwWeaken
  exact ⟨hSide, ⟨noShadowSeq_cons rfl hSide, hp⟩, noShadowSeq_cons rfl hSide,
    noShadowSeq_cons rfl (noShadowSeq_cons rfl noShadowSeq_nil),
    ⟨noShadowSeq_cons rfl (noShadowSeq_cons rfl (noShadowSeq_cons rfl noShadowSeq_nil)),
     noShadowSeq_cons rfl noShadowSeq_nil⟩,
    noShadowSeq_cons rfl (noShadowSeq_cons rfl (noShadowSeq_cons rfl noShadowSeq_nil)),
    noShadowSeq_cons rfl (noShadowSeq_cons rfl (noShadowSeq_cons rfl noShadowSeq_nil)),
    noShadowSeq_cons rfl (noShadowSeq_cons rfl (noShadowSeq_cons rfl noShadowSeq_nil))⟩

private theorem rwStepSym_rwLen_le (Δ : List NNFForm) (s t : Term)
    (p : RWProof (Δ ++ [.eq s t]))
    (W : Nat) (hΔ : seqWidth Δ ≤ W) (hs : termLen s ≤ W) (ht : termLen t ≤ W) :
    rwLen (rwStepSym Δ s t p) ≤ rwLen p + localStepCap W := by
  have hv : maxListNat (termVars s ++ termVars t) + 1 ≤ W + 1 := by
    rw [maxListNat_append]
    have h1 := maxListNat_termVars_le_termLen s
    have h2 := maxListNat_termVars_le_termLen t; omega
  have hvs : maxListNat (termVars s ++ termVars t) + 1 ∉ termVars s := fun hm => by
    have h1 : maxListNat (termVars s ++ termVars t) + 1 ≤ maxListNat (termVars s ++ termVars t) :=
      le_maxListNat_of_mem (List.mem_append.mpr (Or.inl hm))
    omega
  have hSubS : substNNF (maxListNat (termVars s ++ termVars t) + 1) s
      (.eq (.var (maxListNat (termVars s ++ termVars t) + 1)) s) = .eq s s := by
    simp [substNNF, substTerm, substTerm_of_not_mem hvs]
  have hSubT : substNNF (maxListNat (termVars s ++ termVars t) + 1) t
      (.eq (.var (maxListNat (termVars s ++ termVars t) + 1)) s) = .eq t s := by
    simp [substNNF, substTerm, substTerm_of_not_mem hvs]
  have hS1 := seqWidth_append_singleton Δ (.eq t s)
  have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
  unfold rwStepSym; dsimp only
  simp only [rwLen, rwWeaken_rwLen, hSubS, hSubT, dualNNF, seqWidth, groupWidth_eq,
             List.map, List.length, listSum, nnfLen, termLen] at *
  have ha1 : "Cut".length = 3 := rfl; have ha2 : "Reflex".length = 6 := rfl
  have ha3 : "Ax2Subst".length = 8 := rfl
  unfold localStepCap; omega

/-- Rule helper: `trans` (transitivity of equality). -/
private def rwStepTrans (Δ1 Δ2 : List NNFForm) (r s t : Term)
    (p1 : RWProof (Δ1 ++ [.eq r s])) (p2 : RWProof (Δ2 ++ [.eq s t])) :
    RWProof ((Δ1 ++ Δ2) ++ [.eq r t]) :=
  let v := maxListNat (termVars r ++ termVars s ++ termVars t) + 1
  have hv_r : v ∉ termVars r := fun hm => by
    have h1 : v ≤ maxListNat (termVars r ++ termVars s ++ termVars t) :=
      le_maxListNat_of_mem (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hm))))
    omega
  have hSubS : substNNF v s (.eq r (.var v)) = .eq r s := by
    simp [substNNF, substTerm, substTerm_of_not_mem hv_r]
  have hSubT : substNNF v t (.eq r (.var v)) = .eq r t := by
    simp [substNNF, substTerm, substTerm_of_not_mem hv_r]
  let side := (Δ1 ++ Δ2) ++ [.eq r t]
  let pAx : RWProof (.neq s t :: .neq r s :: side) :=
    rwWeaken (fun g hg => by
      simp only [hSubS, hSubT, dualNNF, List.mem_cons, List.not_mem_nil, or_false] at hg
      simp only [side, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      rcases hg with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))) (RWProof.ax2Subst [] v (.eq r (.var v)) s t rfl)
  let pMid : RWProof (.neq r s :: side) :=
    RWProof.cut (.neq r s :: side) (.eq s t)
      (rwWeaken (fun g hg => by
        simp only [List.mem_append, List.mem_singleton] at hg
        simp only [side, List.mem_cons, List.mem_append]
        rcases hg with h2 | rfl; exact Or.inr (Or.inr (Or.inl (Or.inr h2))); exact Or.inl rfl) p2)
      (rwWeaken (fun g hg => by
        simp only [List.mem_cons] at hg ⊢; exact hg) pAx)
  RWProof.cut side (.eq r s)
    (rwWeaken (fun g hg => by
      simp only [List.mem_append, List.mem_singleton] at hg
      simp only [side, List.mem_cons, List.mem_append]
      rcases hg with h1 | rfl; exact Or.inr (Or.inl (Or.inl h1)); exact Or.inl rfl) p1)
    pMid

private theorem rwStepTrans_checkDomain (Δ1 Δ2 : List NNFForm) (r s t : Term)
    (p1 : RWProof (Δ1 ++ [.eq r s])) (p2 : RWProof (Δ2 ++ [.eq s t]))
    (h1 : noShadowSeq Δ1) (h2 : noShadowSeq Δ2) (hp1 : checkDomain p1) (hp2 : checkDomain p2) :
    checkDomain (rwStepTrans Δ1 Δ2 r s t p1 p2) := by
  have hSide : noShadowSeq ((Δ1 ++ Δ2) ++ [.eq r t]) :=
    noShadowSeq_append (noShadowSeq_append h1 h2) (noShadowSeq_cons rfl noShadowSeq_nil)
  unfold rwStepTrans rwWeaken
  exact ⟨hSide, ⟨noShadowSeq_cons rfl hSide, hp1⟩, noShadowSeq_cons rfl hSide,
    ⟨noShadowSeq_cons rfl (noShadowSeq_cons rfl hSide), hp2⟩,
    noShadowSeq_cons rfl (noShadowSeq_cons rfl hSide),
    noShadowSeq_cons rfl (noShadowSeq_cons rfl hSide),
    noShadowSeq_cons rfl (noShadowSeq_cons rfl (noShadowSeq_cons rfl noShadowSeq_nil))⟩

private theorem rwStepTrans_rwLen_le (Δ1 Δ2 : List NNFForm) (r s t : Term)
    (p1 : RWProof (Δ1 ++ [.eq r s])) (p2 : RWProof (Δ2 ++ [.eq s t]))
    (W : Nat) (h1 : seqWidth Δ1 ≤ W) (h2 : seqWidth Δ2 ≤ W)
    (hr : termLen r ≤ W) (hs : termLen s ≤ W) (ht : termLen t ≤ W) :
    rwLen (rwStepTrans Δ1 Δ2 r s t p1 p2) ≤ rwLen p1 + rwLen p2 + localStepCap W := by
  have hv : maxListNat (termVars r ++ termVars s ++ termVars t) + 1 ≤ W + 1 := by
    rw [maxListNat_append, maxListNat_append]
    have h1' := maxListNat_termVars_le_termLen r
    have h2' := maxListNat_termVars_le_termLen s
    have h3' := maxListNat_termVars_le_termLen t; omega
  have hvr : maxListNat (termVars r ++ termVars s ++ termVars t) + 1 ∉ termVars r := fun hm => by
    have h1 : maxListNat (termVars r ++ termVars s ++ termVars t) + 1 ≤
        maxListNat (termVars r ++ termVars s ++ termVars t) :=
      le_maxListNat_of_mem (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hm))))
    omega
  have hSubS : substNNF (maxListNat (termVars r ++ termVars s ++ termVars t) + 1) s
      (.eq r (.var (maxListNat (termVars r ++ termVars s ++ termVars t) + 1))) = .eq r s := by
    simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte, substTerm_of_not_mem hvr]
  have hSubT : substNNF (maxListNat (termVars r ++ termVars s ++ termVars t) + 1) t
      (.eq r (.var (maxListNat (termVars r ++ termVars s ++ termVars t) + 1))) = .eq r t := by
    simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte, substTerm_of_not_mem hvr]
  have hS0 := seqWidth_append_le Δ1 Δ2
  have hS1 := seqWidth_append_singleton (Δ1 ++ Δ2) (.eq r t)
  have hS2 := seqWidth_cons_le (.neq r s) ((Δ1 ++ Δ2) ++ [.eq r t])
  have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
  unfold rwStepTrans; dsimp only
  simp only [rwLen, rwWeaken_rwLen, hSubS, hSubT, dualNNF, seqWidth, groupWidth_eq,
             List.map, List.length, listSum, nnfLen, termLen] at *
  have ha1 : "Cut".length = 3 := rfl; have ha2 : "Ax2Subst".length = 8 := rfl
  unfold localStepCap; omega

/-- Rule helper: `cong` (term congruence). -/
private def rwStepCong (Δ : List NNFForm) (s t : Term) (x : Nat) (tmpl : Term)
    (p : RWProof (Δ ++ [.eq s t])) :
    RWProof (Δ ++ [.eq (substTerm x s tmpl) (substTerm x t tmpl)]) :=
  let v := maxListNat (x :: termVars s ++ termVars t ++ termVars tmpl) + 1
  have hv_tmpl : v ∉ termVars tmpl := fun hm => by
    have h1 : v ≤ maxListNat (x :: termVars s ++ termVars t ++ termVars tmpl) :=
      le_maxListNat_of_mem (List.mem_cons_of_mem x (List.mem_append.mpr (Or.inr hm)))
    omega
  have hv_s : v ∉ termVars s := fun hm => by
    have h1 : v ≤ maxListNat (x :: termVars s ++ termVars t ++ termVars tmpl) :=
      le_maxListNat_of_mem (List.mem_cons_of_mem x (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hm)))))
    omega
  have hv_sub : v ∉ termVars (substTerm x s tmpl) := by
    intro hm
    have hT : ∀ u, v ∈ termVars (substTerm x s u) → v ∈ termVars u ∨ v ∈ termVars s := by
      intro u; induction u with
      | zero => intro h; cases h
      | var z => by_cases hzx : z = x
                 · subst hzx; simp [substTerm]; exact Or.inr
                 · simp [substTerm, beq_false_of_ne hzx]; exact Or.inl
      | succ _ ih => exact ih
      | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
          simp only [substTerm, termVars, List.mem_append]; intro h
          rcases h with h1 | h2
          · rcases ih1 h1 with a | b; exact Or.inl (Or.inl a); exact Or.inr b
          · rcases ih2 h2 with a | b; exact Or.inl (Or.inr a); exact Or.inr b
    rcases hT tmpl hm with h1 | h2; exact hv_tmpl h1; exact hv_s h2
  let lit := NNFForm.eq (substTerm x s tmpl) (substTerm x (.var v) tmpl)
  have hSubS : substNNF v s lit = .eq (substTerm x s tmpl) (substTerm x s tmpl) := by
    simp [lit, substNNF, substTerm_of_not_mem hv_sub, substTerm_substTerm_fresh hv_tmpl]
  have hSubT : substNNF v t lit = .eq (substTerm x s tmpl) (substTerm x t tmpl) := by
    simp [lit, substNNF, substTerm_of_not_mem hv_sub, substTerm_substTerm_fresh hv_tmpl]
  let concl := NNFForm.eq (substTerm x s tmpl) (substTerm x t tmpl)
  let pAx : RWProof [.neq s t, .neq (substTerm x s tmpl) (substTerm x s tmpl), concl] :=
    rwWeaken (fun g hg => by
      simp only [hSubS, hSubT, dualNNF, concl, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      exact hg) (RWProof.ax2Subst [] v lit s t rfl)
  let pImp : RWProof [.neq s t, concl] :=
    RWProof.cut [.neq s t, concl] (.eq (substTerm x s tmpl) (substTerm x s tmpl))
      (rwWeaken (fun g hg => by
        simp only [List.mem_singleton] at hg; subst hg; exact List.mem_cons_self ..)
        (RWProof.reflex [] (substTerm x s tmpl)))
      (rwWeaken (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
        rcases hg with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)) pAx)
  let side := Δ ++ [concl]
  RWProof.cut side (.eq s t)
    (rwWeaken (fun g hg => by
      simp only [List.mem_append, List.mem_singleton] at hg
      simp only [side, List.mem_cons, List.mem_append]
      rcases hg with hΔ | rfl; exact Or.inr (Or.inl hΔ); exact Or.inl rfl) p)
    (rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      simp only [side, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      rcases hg with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)) pImp)

private theorem rwStepCong_checkDomain (Δ : List NNFForm) (s t : Term) (x : Nat) (tmpl : Term)
    (p : RWProof (Δ ++ [.eq s t])) (hΔ : noShadowSeq Δ) (hp : checkDomain p) :
    checkDomain (rwStepCong Δ s t x tmpl p) := by
  have hSide : noShadowSeq (Δ ++ [.eq (substTerm x s tmpl) (substTerm x t tmpl)]) :=
    noShadowSeq_append hΔ (noShadowSeq_cons rfl noShadowSeq_nil)
  unfold rwStepCong rwWeaken
  exact ⟨hSide, ⟨noShadowSeq_cons rfl hSide, hp⟩, noShadowSeq_cons rfl hSide,
    noShadowSeq_cons rfl (noShadowSeq_cons rfl noShadowSeq_nil),
    ⟨noShadowSeq_cons rfl (noShadowSeq_cons rfl (noShadowSeq_cons rfl noShadowSeq_nil)),
     noShadowSeq_cons rfl noShadowSeq_nil⟩,
    noShadowSeq_cons rfl (noShadowSeq_cons rfl (noShadowSeq_cons rfl noShadowSeq_nil)),
    noShadowSeq_cons rfl (noShadowSeq_cons rfl (noShadowSeq_cons rfl noShadowSeq_nil)),
    noShadowSeq_cons rfl (noShadowSeq_cons rfl (noShadowSeq_cons rfl noShadowSeq_nil))⟩

private theorem rwStepCong_rwLen_le (Δ : List NNFForm) (s t : Term) (x : Nat) (tmpl : Term)
    (p : RWProof (Δ ++ [.eq s t]))
    (W : Nat) (hΔ : seqWidth Δ ≤ W) (hx : x ≤ W) (hs : termLen s ≤ W) (ht : termLen t ≤ W)
    (htmpl : termLen tmpl ≤ W) (hcs : termLen (substTerm x s tmpl) ≤ W)
    (hct : termLen (substTerm x t tmpl) ≤ W) :
    rwLen (rwStepCong Δ s t x tmpl p) ≤ rwLen p + localStepCap W := by
  let v := maxListNat (x :: termVars s ++ termVars t ++ termVars tmpl) + 1
  have hv : v ≤ W + 1 := by
    simp only [v, maxListNat, maxListNat_append]
    have h1 := maxListNat_termVars_le_termLen s
    have h2 := maxListNat_termVars_le_termLen t
    have h3 := maxListNat_termVars_le_termLen tmpl; omega
  have hv_tmpl : v ∉ termVars tmpl := fun hm => by
    have h1 : v ≤ maxListNat (x :: termVars s ++ termVars t ++ termVars tmpl) :=
      le_maxListNat_of_mem (List.mem_cons_of_mem x (List.mem_append.mpr (Or.inr hm)))
    omega
  have hv_s : v ∉ termVars s := fun hm => by
    have h1 : v ≤ maxListNat (x :: termVars s ++ termVars t ++ termVars tmpl) :=
      le_maxListNat_of_mem (List.mem_cons_of_mem x (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hm)))))
    omega
  have hv_sub : v ∉ termVars (substTerm x s tmpl) := by
    intro hm
    have hT : ∀ u, v ∈ termVars (substTerm x s u) → v ∈ termVars u ∨ v ∈ termVars s := by
      intro u; induction u with
      | zero => intro h; cases h
      | var z => by_cases hzx : z = x
                 · subst hzx; simp [substTerm]; exact Or.inr
                 · simp [substTerm, beq_false_of_ne hzx]; exact Or.inl
      | succ _ ih => exact ih
      | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
          simp only [substTerm, termVars, List.mem_append]; intro h
          rcases h with h1 | h2
          · rcases ih1 h1 with a | b; exact Or.inl (Or.inl a); exact Or.inr b
          · rcases ih2 h2 with a | b; exact Or.inl (Or.inr a); exact Or.inr b
    rcases hT tmpl hm with h1 | h2; exact hv_tmpl h1; exact hv_s h2
  have hSubS : substNNF v s (.eq (substTerm x s tmpl) (substTerm x (.var v) tmpl)) =
      .eq (substTerm x s tmpl) (substTerm x s tmpl) := by
    simp [substNNF, substTerm_of_not_mem hv_sub, substTerm_substTerm_fresh hv_tmpl]
  have hSubT : substNNF v t (.eq (substTerm x s tmpl) (substTerm x (.var v) tmpl)) =
      .eq (substTerm x s tmpl) (substTerm x t tmpl) := by
    simp [substNNF, substTerm_of_not_mem hv_sub, substTerm_substTerm_fresh hv_tmpl]
  have htv : termLen (substTerm x (.var v) tmpl) ≤ (W + 32) ^ 2 := by
    have h1 := substTerm_var_len_le x v tmpl
    have h2 : termLen tmpl * (v + 2) ≤ (W + 32) * (W + 32) := mul_le_mul_of_le (by omega) (by omega)
    rw [Nat.pow_two]; omega
  have hS1 := seqWidth_append_singleton Δ (.eq (substTerm x s tmpl) (substTerm x t tmpl))
  have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
  unfold rwStepCong; dsimp only
  dsimp only [v] at hv hSubS hSubT htv
  simp only [rwLen, rwWeaken_rwLen, hSubS, hSubT, dualNNF, seqWidth, groupWidth_eq,
             List.map, List.length, listSum, nnfLen] at *
  have ha1 : "Cut".length = 3 := rfl; have ha2 : "Reflex".length = 6 := rfl
  have ha3 : "Ax2Subst".length = 8 := rfl
  unfold localStepCap; omega

/-- Rule helper: `subst` (Leibniz formula substitution). -/
private def rwStepSubst (Δ1 Δ2 : List NNFForm) (s t : Term) (x : Nat) (tmpl : Form)
    (hfree1 : freeForTerm x s tmpl = true) (hfree2 : freeForTerm x t tmpl = true)
    (p1 : RWProof (Δ1 ++ [.eq s t]))
    (p2 : RWProof (Δ2 ++ [nnf (substForm x s tmpl) .pos])) :
    RWProof ((Δ1 ++ Δ2) ++ [nnf (substForm x t tmpl) .pos]) :=
  let T := nnf tmpl .pos
  let Ts := substNNF x s T; let Tt := substNNF x t T
  have hEqS : nnf (substForm x s tmpl) .pos = Ts := nnf_substForm x s tmpl .pos
  have hEqT : nnf (substForm x t tmpl) .pos = Tt := nnf_substForm x t tmpl .pos
  let side := (Δ1 ++ Δ2) ++ [Tt]
  let pL : RWProof [.neq s t, dualNNF Ts, Tt] :=
    rwLeibniz x s t T (by rw [freeForTermNNF_nnf]; exact hfree1) (by rw [freeForTermNNF_nnf]; exact hfree2)
  let pMid : RWProof (dualNNF Ts :: side) :=
    RWProof.cut (dualNNF Ts :: side) (.eq s t)
      (rwWeaken (fun g hg => by
        simp only [List.mem_append, List.mem_singleton] at hg
        simp only [side, List.mem_cons, List.mem_append]
        rcases hg with h1 | rfl; exact Or.inr (Or.inr (Or.inl (Or.inl h1))); exact Or.inl rfl) p1)
      (rwWeaken (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        simp only [side, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        rcases hg with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))) pL)
  rwWeaken (fun g hg => by
    simp only [side, List.mem_append, List.mem_singleton] at hg ⊢
    rcases hg with hΔ | rfl; exact Or.inl hΔ; exact Or.inr hEqT.symm)
    (RWProof.cut side Ts
      (rwWeaken (fun g hg => by
        simp only [List.mem_append, List.mem_singleton] at hg
        simp only [side, List.mem_cons, List.mem_append]
        rcases hg with h2 | rfl; exact Or.inr (Or.inl (Or.inr h2)); exact Or.inl hEqS) p2)
      pMid)

private theorem rwStepSubst_checkDomain (Δ1 Δ2 : List NNFForm) (s t : Term) (x : Nat) (tmpl : Form)
    (hfree1 : freeForTerm x s tmpl = true) (hfree2 : freeForTerm x t tmpl = true)
    (p1 : RWProof (Δ1 ++ [.eq s t])) (p2 : RWProof (Δ2 ++ [nnf (substForm x s tmpl) .pos]))
    (h1 : noShadowSeq Δ1) (h2 : noShadowSeq Δ2)
    (hT : noShadowingNNF [] [] (nnf tmpl .pos) = true)
    (hp1 : checkDomain p1) (hp2 : checkDomain p2) :
    checkDomain (rwStepSubst Δ1 Δ2 s t x tmpl hfree1 hfree2 p1 p2) := by
  have hTs : noShadowingNNF [] [] (substNNF x s (nnf tmpl .pos)) = true := by
    rw [noShadowingNNF_substNNF]; exact hT
  have hdTs : noShadowingNNF [] [] (dualNNF (substNNF x s (nnf tmpl .pos))) = true := by
    rw [noShadowingNNF_dual]; exact hTs
  have hTt : noShadowingNNF [] [] (substNNF x t (nnf tmpl .pos)) = true := by
    rw [noShadowingNNF_substNNF]; exact hT
  have hTt' : noShadowingNNF [] [] (nnf (substForm x t tmpl) .pos) = true := by
    rw [nnf_substForm]; exact hTt
  have hSide := noShadowSeq_append (noShadowSeq_append h1 h2) (noShadowSeq_cons hTt noShadowSeq_nil)
  have hOut := noShadowSeq_append (noShadowSeq_append h1 h2) (noShadowSeq_cons hTt' noShadowSeq_nil)
  unfold rwStepSubst rwWeaken
  exact ⟨hOut, hSide, ⟨noShadowSeq_cons hTs hSide, hp2⟩, noShadowSeq_cons hdTs hSide,
    ⟨noShadowSeq_cons rfl (noShadowSeq_cons hdTs hSide), hp1⟩,
    noShadowSeq_cons rfl (noShadowSeq_cons hdTs hSide),
    rwLeibniz_checkDomain x s t (nnf tmpl .pos) _ _ hT⟩

private theorem rwStepSubst_rwLen_le (Δ1 Δ2 : List NNFForm) (s t : Term) (x : Nat) (tmpl : Form)
    (hfree1 : freeForTerm x s tmpl = true) (hfree2 : freeForTerm x t tmpl = true)
    (p1 : RWProof (Δ1 ++ [.eq s t])) (p2 : RWProof (Δ2 ++ [nnf (substForm x s tmpl) .pos]))
    (W : Nat) (h1 : seqWidth Δ1 ≤ W) (h2 : seqWidth Δ2 ≤ W)
    (hx : x ≤ W) (hs : termLen s ≤ W) (ht : termLen t ≤ W)
    (htmpl : asciiLen tmpl ≤ W) (hcs : asciiLen (substForm x s tmpl) ≤ W)
    (hct : asciiLen (substForm x t tmpl) ≤ W) :
    rwLen (rwStepSubst Δ1 Δ2 s t x tmpl hfree1 hfree2 p1 p2) ≤ rwLen p1 + rwLen p2 + localStepCap W := by
  have hT : nnfLen (nnf tmpl .pos) ≤ 2 * W := by
    have := nnfLen_le_four_thirds tmpl .pos; omega
  have hTs : nnfLen (substNNF x s (nnf tmpl .pos)) ≤ 2 * W := by
    have := nnfLen_le_four_thirds (substForm x s tmpl) .pos; rw [nnf_substForm] at this; omega
  have hTt : nnfLen (substNNF x t (nnf tmpl .pos)) ≤ 2 * W := by
    have := nnfLen_le_four_thirds (substForm x t tmpl) .pos; rw [nnf_substForm] at this; omega
  have hdTs := nnfLen_dual_le (substNNF x s (nnf tmpl .pos))
  have hf1 : freeForTermNNF x s (nnf tmpl .pos) = true := by rw [freeForTermNNF_nnf]; exact hfree1
  have hf2 : freeForTermNNF x t (nnf tmpl .pos) = true := by rw [freeForTermNNF_nnf]; exact hfree2
  have hLeib := rwLeibniz_rwLen_le x s t (nnf tmpl .pos) hf1 hf2
  have hCube : (nnfLen (nnf tmpl .pos) + 2) ^ 2 * (termLen s + termLen t + x + 3) ≤ 12 * (W + 32) ^ 3 := by
    have hsq : (nnfLen (nnf tmpl .pos) + 2) ^ 2 ≤ 4 * (W + 32) ^ 2 := by
      have ha : nnfLen (nnf tmpl .pos) + 2 ≤ 2 * (W + 32) := by omega
      have hb : (nnfLen (nnf tmpl .pos) + 2) ^ 2 ≤ (2 * (W + 32)) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_of_le ha ha
      have hc : (2 * (W + 32)) ^ 2 = 4 * (W + 32) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two, Nat.mul_assoc, ← Nat.mul_assoc (W + 32) 2 (W + 32),
            Nat.mul_comm (W + 32) 2, Nat.mul_assoc, Nat.mul_assoc 2 2]
      omega
    have hk : termLen s + termLen t + x + 3 ≤ 3 * (W + 32) := by omega
    have hm := mul_le_mul_of_le hsq hk
    have h43 : 4 * (W + 32) ^ 2 * (3 * (W + 32)) = 12 * (W + 32) ^ 3 := by
      rw [Nat.pow_succ (W + 32) 2, Nat.mul_assoc, ← Nat.mul_assoc ((W + 32) ^ 2) 3 (W + 32),
          Nat.mul_comm ((W + 32) ^ 2) 3, Nat.mul_assoc, Nat.mul_assoc 4 3]
    omega
  have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W; have hCu4 := cap_ge_cube W
  have hS0 := seqWidth_append_le Δ1 Δ2
  have hS1 := seqWidth_append_singleton (Δ1 ++ Δ2) (substNNF x t (nnf tmpl .pos))
  have hS2 := seqWidth_cons_le (dualNNF (substNNF x s (nnf tmpl .pos))) ((Δ1 ++ Δ2) ++ [substNNF x t (nnf tmpl .pos)])
  unfold rwStepSubst; dsimp only
  simp only [rwLen, rwWeaken_rwLen, groupWidth_eq, List.length, listSum, nnfLen] at *
  have hL_irrel : ∀ a1 a2 b1 b2,
      rwLen (rwLeibniz x s t (nnf tmpl .pos) a1 b1) = rwLen (rwLeibniz x s t (nnf tmpl .pos) a2 b2) :=
    fun _ _ _ _ => rfl
  rw [hL_irrel _ hf1 _ hf2]
  have h64 : 64 * (nnfLen (nnf tmpl .pos) + 2) ^ 2 * (termLen s + termLen t + x + 3) =
      64 * ((nnfLen (nnf tmpl .pos) + 2) ^ 2 * (termLen s + termLen t + x + 3)) := Nat.mul_assoc ..
  have ha1 : "Cut".length = 3 := rfl
  unfold localStepCap; omega

/-! ### 4B. Main Compiler `compileNatDedToRW`, Domain Preservation & Exact Unshared `rwLen` Bound -/

/-- Arithmetic-induction admissibility predicate on `NatDed`:
    requires `isArithmetic matrix = true` at every `.ind` node (holds for every PA/ACA₀ proof). -/
def isArithInd : {Γ : List Form} → {f : Form} → NatDed Γ f → Prop
  | _, _, .ind _ matrix _ _ _ d1 d2 => isArithmetic matrix = true ∧ isArithInd d1 ∧ isArithInd d2
  | _, _, .specNum _ _ d => isArithInd d
  | _, _, .specSet _ _ d => isArithInd d
  | _, _, .genNum _ _ d => isArithInd d
  | _, _, .genSet _ _ d => isArithInd d
  | _, _, .intro _ d => isArithInd d
  | _, _, .both d1 d2 => isArithInd d1 ∧ isArithInd d2
  | _, _, .left d => isArithInd d
  | _, _, .right d => isArithInd d
  | _, _, .apply d1 d2 => isArithInd d1 ∧ isArithInd d2
  | _, _, .orleft _ d => isArithInd d
  | _, _, .orright _ d => isArithInd d
  | _, _, .cases d0 d1 d2 => isArithInd d0 ∧ isArithInd d1 ∧ isArithInd d2
  | _, _, .notintro _ d1 d2 => isArithInd d1 ∧ isArithInd d2
  | _, _, .explode _ d1 d2 => isArithInd d1 ∧ isArithInd d2
  | _, _, .sym d => isArithInd d
  | _, _, .trans d1 d2 => isArithInd d1 ∧ isArithInd d2
  | _, _, .cong _ _ d => isArithInd d
  | _, _, .subst _ _ _ _ d1 d2 => isArithInd d1 ∧ isArithInd d2
  | _, _, .witnessNum _ _ _ _ d => isArithInd d
  | _, _, .witnessSet _ _ _ _ d => isArithInd d
  | _, _, .openNum _ _ _ _ _ d1 d2 => isArithInd d1 ∧ isArithInd d2
  | _, _, .openSet _ _ _ _ _ d1 d2 => isArithInd d1 ∧ isArithInd d2
  | _, _, _ => True

/-- No-binder-shadowing discipline across a `NatDed` derivation tree. -/
def noShadowDed : {Γ : List Form} → {f : Form} → NatDed Γ f → Prop
  | Γ, f, d =>
    noShadowSeq (negCtx Γ ++ [nnf f .pos]) ∧
    match d with
    | .specNum _ _ d => noShadowDed d
    | .specSet _ _ d => noShadowDed d
    | .genNum _ _ d => noShadowDed d
    | .genSet _ _ d => noShadowDed d
    | .intro _ d => noShadowDed d
    | .both d1 d2 => noShadowDed d1 ∧ noShadowDed d2
    | .left d => noShadowDed d
    | .right d => noShadowDed d
    | .apply d1 d2 => noShadowDed d1 ∧ noShadowDed d2
    | .orleft _ d => noShadowDed d
    | .orright _ d => noShadowDed d
    | .cases d0 d1 d2 => noShadowDed d0 ∧ noShadowDed d1 ∧ noShadowDed d2
    | .notintro _ d1 d2 => noShadowDed d1 ∧ noShadowDed d2
    | .explode _ d1 d2 => noShadowDed d1 ∧ noShadowDed d2
    | .sym d => noShadowDed d
    | .trans d1 d2 => noShadowDed d1 ∧ noShadowDed d2
    | .cong _ _ d => noShadowDed d
    | .subst _ tmpl _ _ d1 d2 =>
        noShadowingNNF [] [] (nnf tmpl .pos) = true ∧ noShadowDed d1 ∧ noShadowDed d2
    | .ind _ _ _ _ _ d1 d2 => noShadowDed d1 ∧ noShadowDed d2
    | .witnessNum _ _ _ _ d => noShadowDed d
    | .witnessSet _ _ _ _ d => noShadowDed d
    | .openNum _ _ _ _ _ d1 d2 => noShadowDed d1 ∧ noShadowDed d2
    | .openSet _ _ _ _ _ d1 d2 => noShadowDed d1 ∧ noShadowDed d2
    | _ => True

private theorem noShadowDed_concl {Γ : List Form} {f : Form} {d : NatDed Γ f}
    (h : noShadowDed d) : noShadowSeq (negCtx Γ ++ [nnf f .pos]) := by
  unfold noShadowDed at h; exact h.1

/-- Exact unshared tree node count of a `NatDed` derivation. -/
def dedNodes : {Γ : List Form} → {f : Form} → NatDed Γ f → Nat
  | _, _, .specNum _ _ d => 1 + dedNodes d
  | _, _, .specSet _ _ d => 1 + dedNodes d
  | _, _, .genNum _ _ d => 1 + dedNodes d
  | _, _, .genSet _ _ d => 1 + dedNodes d
  | _, _, .intro _ d => 1 + dedNodes d
  | _, _, .both d1 d2 => 1 + dedNodes d1 + dedNodes d2
  | _, _, .left d => 1 + dedNodes d
  | _, _, .right d => 1 + dedNodes d
  | _, _, .apply d1 d2 => 1 + dedNodes d1 + dedNodes d2
  | _, _, .orleft _ d => 1 + dedNodes d
  | _, _, .orright _ d => 1 + dedNodes d
  | _, _, .cases d0 d1 d2 => 1 + dedNodes d0 + dedNodes d1 + dedNodes d2
  | _, _, .notintro _ d1 d2 => 1 + dedNodes d1 + dedNodes d2
  | _, _, .explode _ d1 d2 => 1 + dedNodes d1 + dedNodes d2
  | _, _, .sym d => 1 + dedNodes d
  | _, _, .trans d1 d2 => 1 + dedNodes d1 + dedNodes d2
  | _, _, .cong _ _ d => 1 + dedNodes d
  | _, _, .subst _ _ _ _ d1 d2 => 1 + dedNodes d1 + dedNodes d2
  | _, _, .ind _ _ _ _ _ d1 d2 => 1 + dedNodes d1 + dedNodes d2
  | _, _, .witnessNum _ _ _ _ d => 1 + dedNodes d
  | _, _, .witnessSet _ _ _ _ d => 1 + dedNodes d
  | _, _, .openNum _ _ _ _ _ d1 d2 => 1 + dedNodes d1 + dedNodes d2
  | _, _, .openSet _ _ _ _ _ d1 d2 => 1 + dedNodes d1 + dedNodes d2
  | _, _, _ => 1

/-- Exact unary-aware maximum local width across an unshared `NatDed` derivation tree.
    Explicitly charges `seqWidth (negCtx Γ)`, `asciiLen f`, every substituted term's `termLen`,
    and every rule's variable indices (`x`, `Y`, `eigen`, etc.). -/
def dedMaxWidth : {Γ : List Form} → {f : Form} → NatDed Γ f → Nat
  | Γ, f, d =>
    max (seqWidth (negCtx Γ)) (max (asciiLen f) (
      match d with
      | .reflex t => termLen t
      | .comp x m U _ _ => max x (max (asciiLen m) U)
      | .specNum (x := x) (body := body) t _ d =>
          max (asciiLen (.all x body)) (max (termLen t) (dedMaxWidth d))
      | .specSet (X := X) (body := body) Y _ d =>
          max (asciiLen (.allSet X body)) (max Y (dedMaxWidth d))
      | .genNum x _ d => max x (dedMaxWidth d)
      | .genSet X _ d => max X (dedMaxWidth d)
      | .intro _ d => dedMaxWidth d
      | .both d1 d2 => max (dedMaxWidth d1) (dedMaxWidth d2)
      | .left (a := a) (b := b) d => max (asciiLen (.and a b)) (dedMaxWidth d)
      | .right (a := a) (b := b) d => max (asciiLen (.and a b)) (dedMaxWidth d)
      | .apply (a := a) (b := b) d1 d2 =>
          max (asciiLen (.imp a b)) (max (dedMaxWidth d1) (dedMaxWidth d2))
      | .orleft _ d => dedMaxWidth d
      | .orright _ d => dedMaxWidth d
      | .cases (a := a) (b := b) d0 d1 d2 =>
          max (asciiLen (.or a b)) (max (dedMaxWidth d0) (max (dedMaxWidth d1) (dedMaxWidth d2)))
      | .notintro (p := p) _ d1 d2 =>
          max (asciiLen p) (max (dedMaxWidth d1) (dedMaxWidth d2))
      | .explode (p := p) _ d1 d2 =>
          max (asciiLen p) (max (dedMaxWidth d1) (dedMaxWidth d2))
      | .sym (s := s) (t := t) d =>
          max (termLen s) (max (termLen t) (dedMaxWidth d))
      | .trans (r := r) (s := s) (t := t) d1 d2 =>
          max (termLen r) (max (termLen s) (max (termLen t) (max (dedMaxWidth d1) (dedMaxWidth d2))))
      | .cong (s := s) (t := t) x tmpl d =>
          max x (max (termLen s) (max (termLen t) (max (termLen tmpl) (dedMaxWidth d))))
      | .subst (s := s) (t := t) x tmpl _ _ d1 d2 =>
          max x (max (termLen s) (max (termLen t) (max (asciiLen tmpl)
            (max (asciiLen (substForm x s tmpl)) (max (dedMaxWidth d1) (dedMaxWidth d2))))))
      | .ind x matrix _ _ _ d1 d2 =>
          max x (max (asciiLen matrix)
            (max (nnfLen (substNNF x .zero (nnf matrix .pos)))
              (max (nnfLen (substNNF x (.succ (.var x)) (nnf matrix .pos)))
                (max (dedMaxWidth d1) (dedMaxWidth d2)))))
      | .witnessNum _ _ t _ d => max (termLen t) (dedMaxWidth d)
      | .witnessSet _ _ Y _ d => max Y (dedMaxWidth d)
      | .openNum (x := x) (body := body) eigen _ _ _ _ d1 d2 =>
          max eigen (max (asciiLen (.ex x body)) (max (dedMaxWidth d1) (dedMaxWidth d2)))
      | .openSet (X := X) (body := body) eigen _ _ _ _ d1 d2 =>
          max eigen (max (asciiLen (.exSet X body)) (max (dedMaxWidth d1) (dedMaxWidth d2)))
      | _ => 0))

private theorem dedMaxWidth_ge_ctx {Γ : List Form} {f : Form} (d : NatDed Γ f) :
    seqWidth (negCtx Γ) ≤ dedMaxWidth d := by
  unfold dedMaxWidth; omega

private theorem dedMaxWidth_ge_concl {Γ : List Form} {f : Form} (d : NatDed Γ f) :
    asciiLen f ≤ dedMaxWidth d := by
  unfold dedMaxWidth; omega

/-- Full constructive compiler from ANY `TargetCalculus.NatDed Γ f` (with arithmetic induction)
    into a genuine typed `TargetCalculus.RWProof (negCtx Γ ++ [nnf f .pos])`. -/
def compileNatDedToRW : {Γ : List Form} → {f : Form} → (d : NatDed Γ f) →
    isArithInd d → RWProof (negCtx Γ ++ [nnf f .pos])
  | _, _, .hyp f => fun _ =>
      rwWeaken (fun g hg => by
        simp only [negCtx, List.map, List.cons_append, List.nil_append, List.mem_cons,
                   List.not_mem_nil, or_false] at hg ⊢
        rcases hg with rfl | rfl
        · exact Or.inl (nnf_neg_eq_dual f).symm
        · exact Or.inr rfl) (rwIdentity (nnf f .pos))
  | _, _, .reflex t => fun _ => RWProof.reflex [] t
  | _, _, .barNatPi11 x Y body y slack U hxy hxs hys harith hy_f hs_f hU_f => fun _ =>
      rwDeriveBarNatPi11 x Y body y slack U hxy hxs hys harith hy_f hs_f hU_f
  | _, _, .comp x matrix U harith hU_f => fun _ => RWProof.ca [] x matrix U harith hU_f
  | _, _, .addzero => fun _ => rwPaAddZero
  | _, _, .addsucc => fun _ => rwPaAddSucc
  | _, _, .mulzero => fun _ => rwPaMulZero
  | _, _, .mulsucc => fun _ => rwPaMulSucc
  | _, _, .succinj => fun _ => rwPaSuccInj
  | _, _, .succnonzero => fun _ => rwPaSuccNonZero
  | _, _, .specNum (Γ := Γ) (x := x) (body := body) t hfree d => fun hA =>
      rwStepSpecNum (negCtx Γ) x body t hfree (compileNatDedToRW d hA)
  | _, _, .specSet (Γ := Γ) (X := X) (body := body) Y hfree d => fun hA =>
      rwStepSpecSet (negCtx Γ) X Y body hfree (compileNatDedToRW d hA)
  | _, _, .genNum (Γ := Γ) (f := f) x hfresh d => fun hA =>
      let ih := compileNatDedToRW d hA
      let p0 : RWProof (substNNF x (.var x) (nnf f .pos) :: negCtx Γ) :=
        rwSubstHead (substNNF_self x (nnf f .pos)).symm
          (rwWeaken (fun g hg => by
            simp only [List.mem_append, List.mem_singleton] at hg
            rcases hg with hΔ | rfl; exact List.mem_cons_of_mem _ hΔ; exact List.mem_cons_self ..) ih)
      let p1 : RWProof (.all x (nnf f .pos) :: negCtx Γ) :=
        RWProof.allNum (negCtx Γ) x (nnf f .pos) x (freeForTermNNF_self x _)
          (fun q hq => by
            rcases List.mem_map.mp hq with ⟨g, hg, rfl⟩
            rw [mem_freeVarsNNF_nnf]; exact hfresh g hg)
          (by simp [freeVarsNNF]) p0
      rwWeaken (fun g hg => by
        simp only [List.mem_cons] at hg
        simp only [List.mem_append, List.mem_singleton]
        rcases hg with rfl | hΔ; exact Or.inr rfl; exact Or.inl hΔ) p1
  | _, _, .genSet (Γ := Γ) (f := f) X hfresh d => fun hA =>
      let ih := compileNatDedToRW d hA
      let p0 : RWProof (substSetNNF X X (nnf f .pos) :: negCtx Γ) :=
        rwSubstHead (substSetNNF_self X (nnf f .pos)).symm
          (rwWeaken (fun g hg => by
            simp only [List.mem_append, List.mem_singleton] at hg
            rcases hg with hΔ | rfl; exact List.mem_cons_of_mem _ hΔ; exact List.mem_cons_self ..) ih)
      let p1 : RWProof (.allSet X (nnf f .pos) :: negCtx Γ) :=
        RWProof.allSet (negCtx Γ) X (nnf f .pos) X (freeForSetNNF_self X _)
          (fun q hq => by
            rcases List.mem_map.mp hq with ⟨g, hg, rfl⟩
            rw [mem_freeSetVarsNNF_nnf]; exact hfresh g hg)
          (by simp [freeSetVarsNNF]) p0
      rwWeaken (fun g hg => by
        simp only [List.mem_cons] at hg
        simp only [List.mem_append, List.mem_singleton]
        rcases hg with rfl | hΔ; exact Or.inr rfl; exact Or.inl hΔ) p1
  | _, _, .intro (Γ := Γ) h (f := f) d => fun hA =>
      let ih := compileNatDedToRW d hA
      let side := negCtx (Γ.filter (· != h))
      let p0 : RWProof (nnf h .neg :: nnf f .pos :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with hΓ | rfl
          · rcases List.mem_map.mp hΓ with ⟨g, hg, rfl⟩
            by_cases hgh : g = h
            · rw [hgh]; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (mem_negCtx_of_mem (List.mem_filter.mpr ⟨hg, bne_iff_ne.mpr hgh⟩)))
          · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) ih
      let p1 : RWProof (.or (nnf h .neg) (nnf f .pos) :: side) :=
        rwJoinOr side (nnf h .neg) (nnf f .pos) p0
      rwWeaken (fun q hq => by
        simp only [List.mem_cons] at hq
        simp only [List.mem_append, List.mem_singleton]
        rcases hq with rfl | hs; exact Or.inr rfl; exact Or.inl hs) p1
  | _, _, .both (Γ1 := Γ1) (Γ2 := Γ2) (a := a) (b := b) d1 d2 => fun hA =>
      let side := negCtx (Γ1 ++ Γ2)
      let p1 : RWProof (nnf a .pos :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h1 | rfl
          · exact List.mem_cons_of_mem _ (by dsimp only [side]; rw [negCtx_append]; exact List.mem_append.mpr (Or.inl h1))
          · exact List.mem_cons_self ..) (compileNatDedToRW d1 hA.1)
      let p2 : RWProof (nnf b .pos :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h2 | rfl
          · exact List.mem_cons_of_mem _ (by dsimp only [side]; rw [negCtx_append]; exact List.mem_append.mpr (Or.inr h2))
          · exact List.mem_cons_self ..) (compileNatDedToRW d2 hA.2)
      rwWeaken (fun q hq => by
        simp only [List.mem_cons] at hq
        simp only [List.mem_append, List.mem_singleton]
        rcases hq with rfl | hs; exact Or.inr rfl; exact Or.inl hs)
        (RWProof.and side (nnf a .pos) (nnf b .pos) p1 p2)
  | _, _, .left (Γ := Γ) (a := a) (b := b) d => fun hA =>
      rwStepLeft (negCtx Γ) a b (compileNatDedToRW d hA)
  | _, _, .right (Γ := Γ) (a := a) (b := b) d => fun hA =>
      rwStepRight (negCtx Γ) a b (compileNatDedToRW d hA)
  | _, _, .apply (Γ1 := Γ1) (Γ2 := Γ2) (a := a) (b := b) d1 d2 => fun hA =>
      rwWeaken (fun q hq => by rw [negCtx_append]; exact hq)
        (rwStepApply (negCtx Γ1) (negCtx Γ2) a b (compileNatDedToRW d1 hA.1) (compileNatDedToRW d2 hA.2))
  | _, _, .em f => fun _ =>
      rwJoinOr [] (nnf f .pos) (nnf f .neg)
        (rwWeaken (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
          rcases hg with rfl | rfl
          · exact Or.inr (nnf_neg_eq_dual f).symm
          · exact Or.inl rfl) (rwIdentity (nnf f .pos)))
  | _, _, .orleft (Γ := Γ) (a := a) b d => fun hA =>
      let side := negCtx Γ
      let p0 : RWProof (nnf a .pos :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with hΔ | rfl; exact List.mem_cons_of_mem _ hΔ; exact List.mem_cons_self ..)
          (compileNatDedToRW d hA)
      rwWeaken (fun q hq => by
        simp only [List.mem_cons] at hq
        simp only [List.mem_append, List.mem_singleton]
        rcases hq with rfl | hs; exact Or.inr rfl; exact Or.inl hs)
        (RWProof.or0 side (nnf a .pos) (nnf b .pos) p0)
  | _, _, .orright (Γ := Γ) a (b := b) d => fun hA =>
      let side := negCtx Γ
      let p0 : RWProof (nnf b .pos :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with hΔ | rfl; exact List.mem_cons_of_mem _ hΔ; exact List.mem_cons_self ..)
          (compileNatDedToRW d hA)
      rwWeaken (fun q hq => by
        simp only [List.mem_cons] at hq
        simp only [List.mem_append, List.mem_singleton]
        rcases hq with rfl | hs; exact Or.inr rfl; exact Or.inl hs)
        (RWProof.or1 side (nnf a .pos) (nnf b .pos) p0)
  | _, _, .cases (Γ0 := Γ0) (Γ1 := Γ1) (Γ2 := Γ2) (a := a) (b := b) (c := c) d0 d1 d2 => fun hA =>
      let side := negCtx (Γ0 ++ Γ1.filter (· != a) ++ Γ2.filter (· != b)) ++ [nnf c .pos]
      let p0 : RWProof (.or (nnf a .pos) (nnf b .pos) :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h0 | rfl
          · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by
              rw [negCtx_append, negCtx_append]
              exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h0))))))
          · exact List.mem_cons_self ..) (compileNatDedToRW d0 hA.1)
      let p1 : RWProof (dualNNF (nnf a .pos) :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h1 | rfl
          · rcases List.mem_map.mp h1 with ⟨g, hg, rfl⟩
            by_cases hga : g = a
            · rw [hga, nnf_neg_eq_dual]; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by
                rw [negCtx_append, negCtx_append]
                exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
                  (mem_negCtx_of_mem (List.mem_filter.mpr ⟨hg, bne_iff_ne.mpr hga⟩))))))))
          · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))
          (compileNatDedToRW d1 hA.2.1)
      let p2 : RWProof (dualNNF (nnf b .pos) :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h2 | rfl
          · rcases List.mem_map.mp h2 with ⟨g, hg, rfl⟩
            by_cases hgb : g = b
            · rw [hgb, nnf_neg_eq_dual]; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by
                rw [negCtx_append, negCtx_append]
                exact List.mem_append.mpr (Or.inr
                  (mem_negCtx_of_mem (List.mem_filter.mpr ⟨hg, bne_iff_ne.mpr hgb⟩))))))
          · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))
          (compileNatDedToRW d2 hA.2.2)
      RWProof.cut side (.or (nnf a .pos) (nnf b .pos)) p0
        (RWProof.and side (dualNNF (nnf a .pos)) (dualNNF (nnf b .pos)) p1 p2)
  | _, _, .notintro (Γ1 := Γ1) (Γ2 := Γ2) h (p := p) d1 d2 => fun hA =>
      let side := negCtx ((Γ1 ++ Γ2).filter (· != h)) ++ [nnf (.neg h) .pos]
      let p1 : RWProof (nnf p .pos :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h1 | rfl
          · rcases List.mem_map.mp h1 with ⟨g, hg, rfl⟩
            by_cases hgh : g = h
            · rw [hgh]; exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
            · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl
                (mem_negCtx_of_mem (List.mem_filter.mpr ⟨List.mem_append.mpr (Or.inl hg), bne_iff_ne.mpr hgh⟩))))
          · exact List.mem_cons_self ..) (compileNatDedToRW d1 hA.1)
      let p2 : RWProof (dualNNF (nnf p .pos) :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h2 | rfl
          · rcases List.mem_map.mp h2 with ⟨g, hg, rfl⟩
            by_cases hgh : g = h
            · rw [hgh]; exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
            · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl
                (mem_negCtx_of_mem (List.mem_filter.mpr ⟨List.mem_append.mpr (Or.inr hg), bne_iff_ne.mpr hgh⟩))))
          · have hEq : nnf (.neg p) .pos = dualNNF (nnf p .pos) := by
              simp only [nnf, Polarity.flip, nnf_neg_eq_dual]
            rw [hEq]; exact List.mem_cons_self ..)
          (compileNatDedToRW d2 hA.2)
      RWProof.cut side (nnf p .pos) p1 p2
  | _, _, .explode (Γ1 := Γ1) (Γ2 := Γ2) (p := p) f d1 d2 => fun hA =>
      let side := negCtx (Γ1 ++ Γ2) ++ [nnf f .pos]
      let p1 : RWProof (nnf p .pos :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h1 | rfl
          · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by
              rw [negCtx_append]; exact List.mem_append.mpr (Or.inl h1))))
          · exact List.mem_cons_self ..) (compileNatDedToRW d1 hA.1)
      let p2 : RWProof (dualNNF (nnf p .pos) :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h2 | rfl
          · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by
              rw [negCtx_append]; exact List.mem_append.mpr (Or.inr h2))))
          · have hEq : nnf (.neg p) .pos = dualNNF (nnf p .pos) := by
              simp only [nnf, Polarity.flip, nnf_neg_eq_dual]
            rw [hEq]; exact List.mem_cons_self ..)
          (compileNatDedToRW d2 hA.2)
      RWProof.cut side (nnf p .pos) p1 p2
  | _, _, .sym (Γ := Γ) (s := s) (t := t) d => fun hA =>
      rwStepSym (negCtx Γ) s t (compileNatDedToRW d hA)
  | _, _, .trans (Γ1 := Γ1) (Γ2 := Γ2) (r := r) (s := s) (t := t) d1 d2 => fun hA =>
      rwWeaken (fun q hq => by rw [negCtx_append]; exact hq)
        (rwStepTrans (negCtx Γ1) (negCtx Γ2) r s t (compileNatDedToRW d1 hA.1) (compileNatDedToRW d2 hA.2))
  | _, _, .cong (Γ := Γ) (s := s) (t := t) x tmpl d => fun hA =>
      rwStepCong (negCtx Γ) s t x tmpl (compileNatDedToRW d hA)
  | _, _, .subst (Γ1 := Γ1) (Γ2 := Γ2) (s := s) (t := t) x tmpl hfree1 hfree2 d1 d2 => fun hA =>
      rwWeaken (fun q hq => by rw [negCtx_append]; exact hq)
        (rwStepSubst (negCtx Γ1) (negCtx Γ2) s t x tmpl hfree1 hfree2
          (compileNatDedToRW d1 hA.1) (compileNatDedToRW d2 hA.2))
  | _, _, .ind (Γ1 := Γ1) (Γ2 := Γ2) x matrix hfree0 hfrees hfresh d1 d2 => fun hA =>
      let Δ := negCtx (Γ1 ++ Γ2)
      let pBase : RWProof (Δ ++ [nnf (substForm x .zero matrix) .pos]) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq ⊢
          rcases hq with h1 | rfl
          · exact Or.inl (by dsimp only [Δ]; rw [negCtx_append]; exact List.mem_append.mpr (Or.inl h1))
          · exact Or.inr rfl) (compileNatDedToRW d1 hA.2.1)
      let pStep : RWProof (Δ ++ [nnf (.all x (.imp matrix (substForm x (.succ (.var x)) matrix))) .pos]) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq ⊢
          rcases hq with h2 | rfl
          · exact Or.inl (by dsimp only [Δ]; rw [negCtx_append]; exact List.mem_append.mpr (Or.inr h2))
          · exact Or.inr rfl) (compileNatDedToRW d2 hA.2.2)
      have hfresh' : ∀ q ∈ Δ, x ∉ freeVarsNNF q := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨g, hg, rfl⟩
        rw [mem_freeVarsNNF_nnf]; exact hfresh g hg
      rwDeriveInd Δ x matrix hA.1 hfree0 hfrees hfresh' pBase pStep
  | _, _, .witnessNum (Γ := Γ) x matrix t hfree d => fun hA =>
      let side := negCtx Γ
      let p0 : RWProof (substNNF x t (nnf matrix .pos) :: side) :=
        rwSubstHead (nnf_substForm x t matrix .pos)
          (rwWeaken (fun q hq => by
            simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with hΔ | rfl; exact List.mem_cons_of_mem _ hΔ; exact List.mem_cons_self ..)
            (compileNatDedToRW d hA))
      rwWeaken (fun q hq => by
        simp only [List.mem_cons] at hq
        simp only [List.mem_append, List.mem_singleton]
        rcases hq with rfl | hs; exact Or.inr rfl; exact Or.inl hs)
        (RWProof.exNum side x (nnf matrix .pos) t (by rw [freeForTermNNF_nnf]; exact hfree) p0)
  | _, _, .witnessSet (Γ := Γ) X matrix Y hfree d => fun hA =>
      let side := negCtx Γ
      let p0 : RWProof (substSetNNF X Y (nnf matrix .pos) :: side) :=
        rwSubstHead (nnf_substSetForm X Y matrix .pos)
          (rwWeaken (fun q hq => by
            simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with hΔ | rfl; exact List.mem_cons_of_mem _ hΔ; exact List.mem_cons_self ..)
            (compileNatDedToRW d hA))
      rwWeaken (fun q hq => by
        simp only [List.mem_cons] at hq
        simp only [List.mem_append, List.mem_singleton]
        rcases hq with rfl | hs; exact Or.inr rfl; exact Or.inl hs)
        (RWProof.exSet side X (nnf matrix .pos) Y (by rw [freeForSetNNF_nnf]; exact hfree) p0)
  | _, _, .openNum (Γ1 := Γ1) (Γ2 := Γ2) (x := x) (body := body) (concl := concl)
      eigen hfree he_ex he_concl he_ctx d1 d2 => fun hA =>
      let side := negCtx (Γ1 ++ Γ2.filter (· != substForm x (.var eigen) body)) ++ [nnf concl .pos]
      let p1 : RWProof (.ex x (nnf body .pos) :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h1 | rfl
          · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by
              rw [negCtx_append]; exact List.mem_append.mpr (Or.inl h1))))
          · exact List.mem_cons_self ..) (compileNatDedToRW d1 hA.1)
      let p2_0 : RWProof (substNNF x (.var eigen) (dualNNF (nnf body .pos)) :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h2 | rfl
          · rcases List.mem_map.mp h2 with ⟨g, hg, rfl⟩
            by_cases hga : g = substForm x (.var eigen) body
            · rw [hga, nnf_substForm, nnf_neg_eq_dual]; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by
                rw [negCtx_append]
                exact List.mem_append.mpr (Or.inr (mem_negCtx_of_mem (List.mem_filter.mpr ⟨hg, bne_iff_ne.mpr hga⟩))))))
          · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))
          (compileNatDedToRW d2 hA.2)
      let p2 : RWProof (dualNNF (.ex x (nnf body .pos)) :: side) :=
        RWProof.allNum side x (dualNNF (nnf body .pos)) eigen
          (by rw [freeForTermNNF_dual, freeForTermNNF_nnf]; exact hfree)
          (fun q hq => by
            simp only [side, List.mem_append, List.mem_singleton] at hq
            rcases hq with hΓ | rfl
            · rcases List.mem_map.mp hΓ with ⟨g, hg, rfl⟩
              rw [mem_freeVarsNNF_nnf]; exact he_ctx g hg
            · rw [mem_freeVarsNNF_nnf]; exact he_concl)
          (by
            have h1 : dualNNF (.ex x (nnf body .pos)) = .all x (dualNNF (nnf body .pos)) := rfl
            rw [← h1, mem_freeVarsNNF_dual]; exact fun hm => he_ex ((mem_freeVarsNNF_nnf eigen (.ex x body) .pos).mp hm))
          p2_0
      RWProof.cut side (.ex x (nnf body .pos)) p1 p2
  | _, _, .openSet (Γ1 := Γ1) (Γ2 := Γ2) (X := X) (body := body) (concl := concl)
      eigen hfree he_ex he_concl he_ctx d1 d2 => fun hA =>
      let side := negCtx (Γ1 ++ Γ2.filter (· != substSetForm X eigen body)) ++ [nnf concl .pos]
      let p1 : RWProof (.exSet X (nnf body .pos) :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h1 | rfl
          · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by
              rw [negCtx_append]; exact List.mem_append.mpr (Or.inl h1))))
          · exact List.mem_cons_self ..) (compileNatDedToRW d1 hA.1)
      let p2_0 : RWProof (substSetNNF X eigen (dualNNF (nnf body .pos)) :: side) :=
        rwWeaken (fun q hq => by
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h2 | rfl
          · rcases List.mem_map.mp h2 with ⟨g, hg, rfl⟩
            by_cases hga : g = substSetForm X eigen body
            · rw [hga, nnf_substSetForm, nnf_neg_eq_dual]; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by
                rw [negCtx_append]
                exact List.mem_append.mpr (Or.inr (mem_negCtx_of_mem (List.mem_filter.mpr ⟨hg, bne_iff_ne.mpr hga⟩))))))
          · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))
          (compileNatDedToRW d2 hA.2)
      let p2 : RWProof (dualNNF (.exSet X (nnf body .pos)) :: side) :=
        RWProof.allSet side X (dualNNF (nnf body .pos)) eigen
          (by rw [freeForSetNNF_dual, freeForSetNNF_nnf]; exact hfree)
          (fun q hq => by
            simp only [side, List.mem_append, List.mem_singleton] at hq
            rcases hq with hΓ | rfl
            · rcases List.mem_map.mp hΓ with ⟨g, hg, rfl⟩
              rw [mem_freeSetVarsNNF_nnf]; exact he_ctx g hg
            · rw [mem_freeSetVarsNNF_nnf]; exact he_concl)
          (by
            have h1 : dualNNF (.exSet X (nnf body .pos)) = .allSet X (dualNNF (nnf body .pos)) := rfl
            rw [← h1, mem_freeSetVarsNNF_dual]; exact fun hm => he_ex ((mem_freeSetVarsNNF_nnf eigen (.exSet X body) .pos).mp hm))
          p2_0
      RWProof.cut side (.exSet X (nnf body .pos)) p1 p2

/-- Closed compilation corollary: every closed `NatDed [] f` (with arithmetic induction) compiles
    to a closed one-sided Tait/RW proof `RWProof [nnf f .pos]`. -/
def compileNatDedToRW_closed {f : Form} (d : NatDed [] f) (hArith : isArithInd d) :
    RWProof [nnf f .pos] :=
  compileNatDedToRW d hArith

/-- Domain preservation: `compileNatDedToRW` preserves `TargetCalculus.checkDomain`
    (natural-order `Π¹₁`-BI domain + no binder shadowing at every step). -/
theorem compileNatDedToRW_preserves_domain {Γ : List Form} {f : Form}
    (d : NatDed Γ f) (hArith : isArithInd d) (hns : noShadowDed d) :
    checkDomain (compileNatDedToRW d hArith) := by
  induction d with
  | hyp f =>
      have hC : noShadowingNNF [] [] (nnf f .pos) = true := noShadowSeq_singleton_head hns.1
      exact ⟨hns.1, rwIdentity_checkDomain _ hC⟩
  | reflex t => exact hns.1
  | barNatPi11 x Y body y slack U hxy hxs hys harith hy_f hs_f hU_f =>
      exact rwDeriveBarNatPi11_checkDomain x Y body y slack U hxy hxs hys harith hy_f hs_f hU_f
        (noShadowSeq_singleton_head hns.1)
  | comp x matrix U harith hU_f => exact hns.1
  | addzero => exact rwPa_checkDomain.1
  | addsucc => exact rwPa_checkDomain.2.1
  | mulzero => exact rwPa_checkDomain.2.2.1
  | mulsucc => exact rwPa_checkDomain.2.2.2.1
  | succinj => exact rwPa_checkDomain.2.2.2.2.1
  | succnonzero => exact rwPa_checkDomain.2.2.2.2.2
  | specNum t hfree d ih =>
      exact rwStepSpecNum_checkDomain _ _ _ t hfree _ (noShadowSeq_of_append_left hns.1)
        (noShadowSeq_singleton_head (noShadowDed_concl hns.2)) (ih hArith hns.2)
  | specSet Y hfree d ih =>
      exact rwStepSpecSet_checkDomain _ _ Y _ hfree _ (noShadowSeq_of_append_left hns.1)
        (noShadowSeq_singleton_head (noShadowDed_concl hns.2)) (ih hArith hns.2)
  | @genNum Γ f x hfresh d ih =>
      have hΔ := noShadowSeq_of_append_left hns.1
      have hAll := noShadowSeq_singleton_head hns.1
      have hf := noShadowingNNF_of_all hAll
      have hSub : noShadowingNNF [] [] (substNNF x (.var x) (nnf f .pos)) = true := by
        rw [noShadowingNNF_substNNF]; exact hf
      unfold compileNatDedToRW rwWeaken rwSubstHead
      exact ⟨hns.1, noShadowSeq_cons hAll hΔ, noShadowSeq_cons hSub hΔ, noShadowSeq_cons hf hΔ, ih hArith hns.2⟩
  | @genSet Γ f X hfresh d ih =>
      have hΔ := noShadowSeq_of_append_left hns.1
      have hAll := noShadowSeq_singleton_head hns.1
      have hf := noShadowingNNF_of_allSet hAll
      have hSub : noShadowingNNF [] [] (substSetNNF X X (nnf f .pos)) = true := by
        rw [noShadowingNNF_substSetNNF]; exact hf
      unfold compileNatDedToRW rwWeaken rwSubstHead
      exact ⟨hns.1, noShadowSeq_cons hAll hΔ, noShadowSeq_cons hSub hΔ, noShadowSeq_cons hf hΔ, ih hArith hns.2⟩
  | @intro Γ h f d ih =>
      have hΔ := noShadowSeq_of_append_left hns.1
      have hImp := noShadowSeq_singleton_head hns.1
      have hnh : noShadowingNNF [] [] (nnf h .neg) = true := ((Bool.and_eq_true ..).mp hImp).1
      have hf : noShadowingNNF [] [] (nnf f .pos) = true := ((Bool.and_eq_true ..).mp hImp).2
      unfold compileNatDedToRW rwWeaken
      exact ⟨hns.1, rwJoinOr_checkDomain (noShadowSeq_cons hImp hΔ)
        ⟨noShadowSeq_cons hnh (noShadowSeq_cons hf hΔ), ih hArith hns.2⟩⟩
  | @both Γ1 Γ2 a b d1 d2 ih1 ih2 =>
      have hΔ := noShadowSeq_of_append_left hns.1
      have hAB := noShadowSeq_singleton_head hns.1
      have hA : noShadowingNNF [] [] (nnf a .pos) = true := ((Bool.and_eq_true ..).mp hAB).1
      have hB : noShadowingNNF [] [] (nnf b .pos) = true := ((Bool.and_eq_true ..).mp hAB).2
      unfold compileNatDedToRW rwWeaken
      exact ⟨hns.1, noShadowSeq_cons hAB hΔ,
        ⟨noShadowSeq_cons hA hΔ, ih1 hArith.1 hns.2.1⟩,
        ⟨noShadowSeq_cons hB hΔ, ih2 hArith.2 hns.2.2⟩⟩
  | left d ih =>
      exact rwStepLeft_checkDomain _ _ _ _ (noShadowSeq_of_append_left hns.1)
        (noShadowSeq_singleton_head (noShadowDed_concl hns.2)) (ih hArith hns.2)
  | right d ih =>
      exact rwStepRight_checkDomain _ _ _ _ (noShadowSeq_of_append_left hns.1)
        (noShadowSeq_singleton_head (noShadowDed_concl hns.2)) (ih hArith hns.2)
  | apply d1 d2 ih1 ih2 =>
      exact ⟨hns.1, rwStepApply_checkDomain _ _ _ _ _ _
        (noShadowSeq_of_append_left (noShadowDed_concl hns.2.1))
        (noShadowSeq_of_append_left (noShadowDed_concl hns.2.2))
        (noShadowSeq_singleton_head (noShadowDed_concl hns.2.1))
        (ih1 hArith.1 hns.2.1) (ih2 hArith.2 hns.2.2)⟩
  | em f =>
      have hOr := noShadowSeq_singleton_head hns.1
      have hf : noShadowingNNF [] [] (nnf f .pos) = true := ((Bool.and_eq_true ..).mp hOr).1
      have hnf : noShadowingNNF [] [] (nnf f .neg) = true := ((Bool.and_eq_true ..).mp hOr).2
      unfold compileNatDedToRW rwWeaken
      exact rwJoinOr_checkDomain hns.1 ⟨noShadowSeq_cons hf (noShadowSeq_cons hnf noShadowSeq_nil),
        rwIdentity_checkDomain _ hf⟩
  | @orleft Γ a b d ih =>
      have hΔ := noShadowSeq_of_append_left hns.1
      have hOr := noShadowSeq_singleton_head hns.1
      have hA : noShadowingNNF [] [] (nnf a .pos) = true := ((Bool.and_eq_true ..).mp hOr).1
      unfold compileNatDedToRW rwWeaken
      exact ⟨hns.1, noShadowSeq_cons hOr hΔ, noShadowSeq_cons hA hΔ, ih hArith hns.2⟩
  | @orright Γ a b d ih =>
      have hΔ := noShadowSeq_of_append_left hns.1
      have hOr := noShadowSeq_singleton_head hns.1
      have hB : noShadowingNNF [] [] (nnf b .pos) = true := ((Bool.and_eq_true ..).mp hOr).2
      unfold compileNatDedToRW rwWeaken
      exact ⟨hns.1, noShadowSeq_cons hOr hΔ, noShadowSeq_cons hB hΔ, ih hArith hns.2⟩
  | @cases Γ0 Γ1 Γ2 a b c d0 d1 d2 ih0 ih1 ih2 =>
      have hOr : noShadowingNNF [] [] (.or (nnf a .pos) (nnf b .pos)) = true :=
        noShadowSeq_singleton_head (noShadowDed_concl hns.2.1)
      have hA : noShadowingNNF [] [] (nnf a .pos) = true := ((Bool.and_eq_true ..).mp hOr).1
      have hB : noShadowingNNF [] [] (nnf b .pos) = true := ((Bool.and_eq_true ..).mp hOr).2
      have hdA : noShadowingNNF [] [] (dualNNF (nnf a .pos)) = true := by rw [noShadowingNNF_dual]; exact hA
      have hdB : noShadowingNNF [] [] (dualNNF (nnf b .pos)) = true := by rw [noShadowingNNF_dual]; exact hB
      have hAnd : noShadowingNNF [] [] (.and (dualNNF (nnf a .pos)) (dualNNF (nnf b .pos))) = true := by
        rw [noShadowingNNF]; simp [hdA, hdB]
      unfold compileNatDedToRW rwWeaken
      exact ⟨hns.1, ⟨noShadowSeq_cons hOr hns.1, ih0 hArith.1 hns.2.1⟩,
        noShadowSeq_cons hAnd hns.1,
        ⟨noShadowSeq_cons hdA hns.1, ih1 hArith.2.1 hns.2.2.1⟩,
        ⟨noShadowSeq_cons hdB hns.1, ih2 hArith.2.2 hns.2.2.2⟩⟩
  | @notintro Γ1 Γ2 h p d1 d2 ih1 ih2 =>
      have hP : noShadowingNNF [] [] (nnf p .pos) = true :=
        noShadowSeq_singleton_head (noShadowDed_concl hns.2.1)
      have hdP : noShadowingNNF [] [] (dualNNF (nnf p .pos)) = true := by rw [noShadowingNNF_dual]; exact hP
      unfold compileNatDedToRW rwWeaken
      exact ⟨hns.1, ⟨noShadowSeq_cons hP hns.1, ih1 hArith.1 hns.2.1⟩,
        noShadowSeq_cons hdP hns.1, ih2 hArith.2 hns.2.2⟩
  | @explode Γ1 Γ2 p f d1 d2 ih1 ih2 =>
      have hP : noShadowingNNF [] [] (nnf p .pos) = true :=
        noShadowSeq_singleton_head (noShadowDed_concl hns.2.1)
      have hdP : noShadowingNNF [] [] (dualNNF (nnf p .pos)) = true := by rw [noShadowingNNF_dual]; exact hP
      unfold compileNatDedToRW rwWeaken
      exact ⟨hns.1, ⟨noShadowSeq_cons hP hns.1, ih1 hArith.1 hns.2.1⟩,
        noShadowSeq_cons hdP hns.1, ih2 hArith.2 hns.2.2⟩
  | sym d ih =>
      exact rwStepSym_checkDomain _ _ _ _ (noShadowSeq_of_append_left hns.1) (ih hArith hns.2)
  | trans d1 d2 ih1 ih2 =>
      exact ⟨hns.1, rwStepTrans_checkDomain _ _ _ _ _ _ _
        (noShadowSeq_of_append_left (noShadowDed_concl hns.2.1))
        (noShadowSeq_of_append_left (noShadowDed_concl hns.2.2))
        (ih1 hArith.1 hns.2.1) (ih2 hArith.2 hns.2.2)⟩
  | cong x tmpl d ih =>
      exact rwStepCong_checkDomain _ _ _ x tmpl _ (noShadowSeq_of_append_left hns.1) (ih hArith hns.2)
  | subst x tmpl hfree1 hfree2 d1 d2 ih1 ih2 =>
      exact ⟨hns.1, rwStepSubst_checkDomain _ _ _ _ x tmpl hfree1 hfree2 _ _
        (noShadowSeq_of_append_left (noShadowDed_concl hns.2.2.1))
        (noShadowSeq_of_append_left (noShadowDed_concl hns.2.2.2))
        hns.2.1 (ih1 hArith.1 hns.2.2.1) (ih2 hArith.2 hns.2.2.2)⟩
  | @ind Γ1 Γ2 x matrix hfree0 hfrees hfresh d1 d2 ih1 ih2 =>
      have hΔ := noShadowSeq_of_append_left hns.1
      have hAll := noShadowSeq_singleton_head hns.1
      have hBase : noShadowingNNF [] [] (nnf (substForm x .zero matrix) .pos) = true :=
        noShadowSeq_singleton_head (noShadowDed_concl hns.2.1)
      have hStep : noShadowingNNF [] [] (nnf (.all x (.imp matrix (substForm x (.succ (.var x)) matrix))) .pos) = true :=
        noShadowSeq_singleton_head (noShadowDed_concl hns.2.2)
      exact rwDeriveInd_checkDomain _ x matrix hArith.1 hfree0 hfrees _ _ _ hΔ hAll
        ⟨noShadowSeq_append hΔ (noShadowSeq_cons hBase noShadowSeq_nil), ih1 hArith.2.1 hns.2.1⟩
        ⟨noShadowSeq_append hΔ (noShadowSeq_cons hStep noShadowSeq_nil), ih2 hArith.2.2 hns.2.2⟩
  | @witnessNum Γ x matrix t hfree d ih =>
      have hΔ := noShadowSeq_of_append_left hns.1
      have hEx := noShadowSeq_singleton_head hns.1
      have hM := noShadowingNNF_of_ex hEx
      have hSub : noShadowingNNF [] [] (substNNF x t (nnf matrix .pos)) = true := by
        rw [noShadowingNNF_substNNF]; exact hM
      have hSub' : noShadowingNNF [] [] (nnf (substForm x t matrix) .pos) = true := by
        rw [nnf_substForm]; exact hSub
      unfold compileNatDedToRW rwWeaken rwSubstHead
      exact ⟨hns.1, noShadowSeq_cons hEx hΔ, noShadowSeq_cons hSub hΔ, noShadowSeq_cons hSub' hΔ, ih hArith hns.2⟩
  | @witnessSet Γ X matrix Y hfree d ih =>
      have hΔ := noShadowSeq_of_append_left hns.1
      have hEx := noShadowSeq_singleton_head hns.1
      have hM := noShadowingNNF_of_exSet hEx
      have hSub : noShadowingNNF [] [] (substSetNNF X Y (nnf matrix .pos)) = true := by
        rw [noShadowingNNF_substSetNNF]; exact hM
      have hSub' : noShadowingNNF [] [] (nnf (substSetForm X Y matrix) .pos) = true := by
        rw [nnf_substSetForm]; exact hSub
      unfold compileNatDedToRW rwWeaken rwSubstHead
      exact ⟨hns.1, noShadowSeq_cons hEx hΔ, noShadowSeq_cons hSub hΔ, noShadowSeq_cons hSub' hΔ, ih hArith hns.2⟩
  | @openNum Γ1 Γ2 x body concl eigen hfree he_ex he_concl he_ctx d1 d2 ih1 ih2 =>
      have hEx : noShadowingNNF [] [] (.ex x (nnf body .pos)) = true :=
        noShadowSeq_singleton_head (noShadowDed_concl hns.2.1)
      have hdEx : noShadowingNNF [] [] (dualNNF (.ex x (nnf body .pos))) = true := by
        rw [noShadowingNNF_dual]; exact hEx
      have hSub : noShadowingNNF [] [] (substNNF x (.var eigen) (dualNNF (nnf body .pos))) = true := by
        rw [noShadowingNNF_substNNF, noShadowingNNF_dual]; exact noShadowingNNF_of_ex hEx
      unfold compileNatDedToRW rwWeaken
      exact ⟨hns.1, ⟨noShadowSeq_cons hEx hns.1, ih1 hArith.1 hns.2.1⟩,
        noShadowSeq_cons hdEx hns.1, noShadowSeq_cons hSub hns.1, ih2 hArith.2 hns.2.2⟩
  | @openSet Γ1 Γ2 X body concl eigen hfree he_ex he_concl he_ctx d1 d2 ih1 ih2 =>
      have hEx : noShadowingNNF [] [] (.exSet X (nnf body .pos)) = true :=
        noShadowSeq_singleton_head (noShadowDed_concl hns.2.1)
      have hdEx : noShadowingNNF [] [] (dualNNF (.exSet X (nnf body .pos))) = true := by
        rw [noShadowingNNF_dual]; exact hEx
      have hSub : noShadowingNNF [] [] (substSetNNF X eigen (dualNNF (nnf body .pos))) = true := by
        rw [noShadowingNNF_substSetNNF, noShadowingNNF_dual]; exact noShadowingNNF_of_exSet hEx
      unfold compileNatDedToRW rwWeaken
      exact ⟨hns.1, ⟨noShadowSeq_cons hEx hns.1, ih1 hArith.1 hns.2.1⟩,
        noShadowSeq_cons hdEx hns.1, noShadowSeq_cons hSub hns.1, ih2 hArith.2 hns.2.2⟩

/-- **Exact Unshared ASCII `TargetCalculus.rwLen` Bound** (honest unshared tree unfolding + unary
    variable & formula lengths — NEVER uses `VerifiedReplay.dedRWCost` as a proxy!):
    `rwLen (compileNatDedToRW d hArith) ≤ dedNodes d * localStepCap (dedMaxWidth d)`. -/
theorem compileNatDedToRW_rwLen_le {Γ : List Form} {f : Form}
    (d : NatDed Γ f) (hArith : isArithInd d) :
    rwLen (compileNatDedToRW d hArith) ≤ dedNodes d * localStepCap (dedMaxWidth d) := by
  induction d with
  | hyp f =>
      simp only [compileNatDedToRW, rwWeaken_rwLen, dedNodes, Nat.one_mul]
      let W := dedMaxWidth (NatDed.hyp f)
      have hW : asciiLen f ≤ W := dedMaxWidth_ge_concl (NatDed.hyp f)
      have hf : nnfLen (nnf f .pos) ≤ 2 * W := by have := nnfLen_le_four_thirds f .pos; omega
      have hid := rwIdentity_rwLen_le (nnf f .pos)
      have hSq : (nnfLen (nnf f .pos) + 2) ^ 2 ≤ 4 * (W + 32) ^ 2 := by
        have ha : nnfLen (nnf f .pos) + 2 ≤ 2 * (W + 32) := by omega
        have hb : (nnfLen (nnf f .pos) + 2) ^ 2 ≤ (2 * (W + 32)) ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_of_le ha ha
        have hc : (2 * (W + 32)) ^ 2 = 4 * (W + 32) ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two, Nat.mul_assoc, ← Nat.mul_assoc (W + 32) 2 (W + 32),
              Nat.mul_comm (W + 32) 2, Nat.mul_assoc, Nat.mul_assoc 2 2]
        omega
      have hSq4 := cap_ge_sq W
      change _ ≤ localStepCap W
      unfold localStepCap; omega
  | reflex t =>
      simp only [compileNatDedToRW, dedNodes, Nat.one_mul, rwLen, seqWidth, groupWidth_eq,
                 List.map, List.length, listSum, nnfLen]
      let W := dedMaxWidth (NatDed.reflex t)
      have ht : termLen t ≤ W := by simp only [W, dedMaxWidth]; omega
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have hs : "Reflex".length = 6 := rfl
      change _ ≤ localStepCap W
      unfold localStepCap; omega
  | barNatPi11 x Y body y slack U hxy hxs hys harith hy_f hs_f hU_f =>
      simp only [compileNatDedToRW, dedNodes, Nat.one_mul]
      have hbar := rwDeriveBarNatPi11_rwLen_le x Y body y slack U hxy hxs hys harith hy_f hs_f hU_f
      have hW : asciiLen (naturalBarInstance x (.allSet Y body) y slack U) ≤
          dedMaxWidth (NatDed.barNatPi11 x Y body y slack U hxy hxs hys harith hy_f hs_f hU_f) :=
        dedMaxWidth_ge_concl _
      have hP := pow4_mono (by omega : asciiLen (naturalBarInstance x (.allSet Y body) y slack U) + 16 ≤
          dedMaxWidth (NatDed.barNatPi11 x Y body y slack U hxy hxs hys harith hy_f hs_f hU_f) + 32)
      exact Nat.le_trans hbar (by unfold localStepCap; omega)
  | comp x matrix U harith hU_f =>
      simp only [compileNatDedToRW, dedNodes, Nat.one_mul, rwLen, seqWidth, groupWidth_eq,
                 List.map, List.length, listSum]
      let W := dedMaxWidth (NatDed.comp x matrix U harith hU_f)
      have hW_c : asciiLen (compForm x matrix U) ≤ W := dedMaxWidth_ge_concl _
      have hx : x ≤ W := by simp only [W, dedMaxWidth]; omega
      have hm : asciiLen matrix ≤ W := by simp only [W, dedMaxWidth]; omega
      have hU : U ≤ W := by simp only [W, dedMaxWidth]; omega
      have hnnf : nnfLen (nnf (compForm x matrix U) .pos) ≤ 2 * W := by
        have := nnfLen_le_four_thirds (compForm x matrix U) .pos; omega
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have hs : "CA".length = 2 := rfl
      change _ ≤ localStepCap W
      unfold localStepCap; omega
  | addzero => simp only [compileNatDedToRW, dedNodes, Nat.one_mul]; exact (rwPa_rwLen_le _).1
  | addsucc => simp only [compileNatDedToRW, dedNodes, Nat.one_mul]; exact (rwPa_rwLen_le _).2.1
  | mulzero => simp only [compileNatDedToRW, dedNodes, Nat.one_mul]; exact (rwPa_rwLen_le _).2.2.1
  | mulsucc => simp only [compileNatDedToRW, dedNodes, Nat.one_mul]; exact (rwPa_rwLen_le _).2.2.2.1
  | succinj => simp only [compileNatDedToRW, dedNodes, Nat.one_mul]; exact (rwPa_rwLen_le _).2.2.2.2.1
  | succnonzero => simp only [compileNatDedToRW, dedNodes, Nat.one_mul]; exact (rwPa_rwLen_le _).2.2.2.2.2
  | @specNum Γ x body t hfree d ih =>
      let W := dedMaxWidth (NatDed.specNum t hfree d)
      have hWd : dedMaxWidth d ≤ W := by simp only [W, dedMaxWidth]; omega
      have hStep := rwStepSpecNum_rwLen_le (negCtx Γ) x body t hfree (compileNatDedToRW d hArith) W
        (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
        (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
      have hih := Nat.le_trans (ih hArith) (Nat.mul_le_mul_left (dedNodes d) (localStepCap_mono hWd))
      simp only [compileNatDedToRW, dedNodes, Nat.add_mul, Nat.one_mul]
      change rwLen (rwStepSpecNum (negCtx Γ) x body t hfree (compileNatDedToRW d hArith)) ≤
        localStepCap W + dedNodes d * localStepCap W
      omega
  | @specSet Γ X body Y hfree d ih =>
      let W := dedMaxWidth (NatDed.specSet Y hfree d)
      have hWd : dedMaxWidth d ≤ W := by simp only [W, dedMaxWidth]; omega
      have hStep := rwStepSpecSet_rwLen_le (negCtx Γ) X Y body hfree (compileNatDedToRW d hArith) W
        (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
        (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
      have hih := Nat.le_trans (ih hArith) (Nat.mul_le_mul_left (dedNodes d) (localStepCap_mono hWd))
      simp only [compileNatDedToRW, dedNodes, Nat.add_mul, Nat.one_mul]
      change rwLen (rwStepSpecSet (negCtx Γ) X Y body hfree (compileNatDedToRW d hArith)) ≤
        localStepCap W + dedNodes d * localStepCap W
      omega
  | @genNum Γ f x hfresh d ih =>
      let W := dedMaxWidth (NatDed.genNum x hfresh d)
      have hWd : dedMaxWidth d ≤ W := by simp only [W, dedMaxWidth]; omega
      have hΔ : seqWidth (negCtx Γ) ≤ W := by simp only [W, dedMaxWidth]; omega
      have hx : x ≤ W := by simp only [W, dedMaxWidth]; omega
      have hf : nnfLen (nnf f .pos) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds (.all x f) .pos
        have h2 : asciiLen (.all x f) ≤ W := by simp only [W, dedMaxWidth]; omega
        simp only [nnf, nnfLen] at h1; omega
      have hS := seqWidth_cons_le (.all x (nnf f .pos)) (negCtx Γ)
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have hih := Nat.le_trans (ih hArith) (Nat.mul_le_mul_left (dedNodes d) (localStepCap_mono hWd))
      simp only [compileNatDedToRW, rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, dedNodes,
                 Nat.add_mul, Nat.one_mul, groupWidth_eq, List.length, listSum, nnfLen] at *
      have hs : "All".length = 3 := rfl
      change _ ≤ localStepCap W + dedNodes d * localStepCap W
      unfold localStepCap at hih ⊢; omega
  | @genSet Γ f X hfresh d ih =>
      let W := dedMaxWidth (NatDed.genSet X hfresh d)
      have hWd : dedMaxWidth d ≤ W := by simp only [W, dedMaxWidth]; omega
      have hΔ : seqWidth (negCtx Γ) ≤ W := by simp only [W, dedMaxWidth]; omega
      have hX : X ≤ W := by simp only [W, dedMaxWidth]; omega
      have hf : nnfLen (nnf f .pos) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds (.allSet X f) .pos
        have h2 : asciiLen (.allSet X f) ≤ W := by simp only [W, dedMaxWidth]; omega
        simp only [nnf, nnfLen] at h1; omega
      have hS := seqWidth_cons_le (.allSet X (nnf f .pos)) (negCtx Γ)
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have hih := Nat.le_trans (ih hArith) (Nat.mul_le_mul_left (dedNodes d) (localStepCap_mono hWd))
      simp only [compileNatDedToRW, rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, dedNodes,
                 Nat.add_mul, Nat.one_mul, groupWidth_eq, List.length, listSum, nnfLen] at *
      have hs : "All".length = 3 := rfl
      change _ ≤ localStepCap W + dedNodes d * localStepCap W
      unfold localStepCap at hih ⊢; omega
  | @intro Γ h f d ih =>
      let W := dedMaxWidth (NatDed.intro h d)
      have hWd : dedMaxWidth d ≤ W := by simp only [W, dedMaxWidth]; omega
      have hΔ : seqWidth (negCtx (Γ.filter (· != h))) ≤ W := by simp only [W, dedMaxWidth]; omega
      have hImp : nnfLen (.or (nnf h .neg) (nnf f .pos)) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds (.imp h f) .pos
        have h2 : asciiLen (.imp h f) ≤ W := by simp only [W, dedMaxWidth]; omega
        simp only [nnf] at h1; omega
      have hJ := rwJoinOr_rwLen_le (negCtx (Γ.filter (· != h))) (nnf h .neg) (nnf f .pos)
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have hih := Nat.le_trans (ih hArith) (Nat.mul_le_mul_left (dedNodes d) (localStepCap_mono hWd))
      simp only [compileNatDedToRW, rwWeaken_rwLen, dedNodes, Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans (hJ _) (by
        simp only [rwWeaken_rwLen]
        change _ ≤ localStepCap W + dedNodes d * localStepCap W
        unfold localStepCap at hih ⊢; omega)
  | @both Γ1 Γ2 a b d1 d2 ih1 ih2 =>
      let W := dedMaxWidth (NatDed.both d1 d2)
      have hW1 : dedMaxWidth d1 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hW2 : dedMaxWidth d2 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hΔ : seqWidth (negCtx (Γ1 ++ Γ2)) ≤ W := by simp only [W, dedMaxWidth]; omega
      have hAB : nnfLen (.and (nnf a .pos) (nnf b .pos)) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds (.and a b) .pos
        have h2 : asciiLen (.and a b) ≤ W := by simp only [W, dedMaxWidth]; omega
        simp only [nnf] at h1; omega
      have hS := seqWidth_cons_le (.and (nnf a .pos) (nnf b .pos)) (negCtx (Γ1 ++ Γ2))
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have h1 := Nat.le_trans (ih1 hArith.1) (Nat.mul_le_mul_left (dedNodes d1) (localStepCap_mono hW1))
      have h2 := Nat.le_trans (ih2 hArith.2) (Nat.mul_le_mul_left (dedNodes d2) (localStepCap_mono hW2))
      simp only [compileNatDedToRW, rwLen, rwWeaken_rwLen, dedNodes, Nat.add_mul, Nat.one_mul,
                 groupWidth_eq, List.length, listSum]
      have hs : "And".length = 3 := rfl
      change _ ≤ localStepCap W + dedNodes d1 * localStepCap W + dedNodes d2 * localStepCap W
      unfold localStepCap at h1 h2 ⊢; omega
  | @left Γ a b d ih =>
      let W := dedMaxWidth (NatDed.left d)
      have hWd : dedMaxWidth d ≤ W := by simp only [W, dedMaxWidth]; omega
      have hStep := rwStepLeft_rwLen_le (negCtx Γ) a b (compileNatDedToRW d hArith) W
        (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
      have hih := Nat.le_trans (ih hArith) (Nat.mul_le_mul_left (dedNodes d) (localStepCap_mono hWd))
      simp only [compileNatDedToRW, dedNodes, Nat.add_mul, Nat.one_mul]
      change rwLen (rwStepLeft (negCtx Γ) a b (compileNatDedToRW d hArith)) ≤
        localStepCap W + dedNodes d * localStepCap W
      omega
  | @right Γ a b d ih =>
      let W := dedMaxWidth (NatDed.right d)
      have hWd : dedMaxWidth d ≤ W := by simp only [W, dedMaxWidth]; omega
      have hStep := rwStepRight_rwLen_le (negCtx Γ) a b (compileNatDedToRW d hArith) W
        (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
      have hih := Nat.le_trans (ih hArith) (Nat.mul_le_mul_left (dedNodes d) (localStepCap_mono hWd))
      simp only [compileNatDedToRW, dedNodes, Nat.add_mul, Nat.one_mul]
      change rwLen (rwStepRight (negCtx Γ) a b (compileNatDedToRW d hArith)) ≤
        localStepCap W + dedNodes d * localStepCap W
      omega
  | @apply Γ1 Γ2 a b d1 d2 ih1 ih2 =>
      let W := dedMaxWidth (NatDed.apply d1 d2)
      have hW1 : dedMaxWidth d1 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hW2 : dedMaxWidth d2 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hStep := rwStepApply_rwLen_le (negCtx Γ1) (negCtx Γ2) a b
        (compileNatDedToRW d1 hArith.1) (compileNatDedToRW d2 hArith.2) W
        (Nat.le_trans (dedMaxWidth_ge_ctx d1) hW1) (Nat.le_trans (dedMaxWidth_ge_ctx d2) hW2)
        (by simp only [W, dedMaxWidth]; omega)
      have h1 := Nat.le_trans (ih1 hArith.1) (Nat.mul_le_mul_left (dedNodes d1) (localStepCap_mono hW1))
      have h2 := Nat.le_trans (ih2 hArith.2) (Nat.mul_le_mul_left (dedNodes d2) (localStepCap_mono hW2))
      simp only [compileNatDedToRW, rwWeaken_rwLen, dedNodes, Nat.add_mul, Nat.one_mul]
      change rwLen (rwStepApply (negCtx Γ1) (negCtx Γ2) a b (compileNatDedToRW d1 hArith.1) (compileNatDedToRW d2 hArith.2)) ≤
        localStepCap W + dedNodes d1 * localStepCap W + dedNodes d2 * localStepCap W
      omega
  | em f =>
      let W := dedMaxWidth (NatDed.em f)
      have hOr : nnfLen (.or (nnf f .pos) (nnf f .neg)) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds (.or f (.neg f)) .pos
        have h2 : asciiLen (.or f (.neg f)) ≤ W := dedMaxWidth_ge_concl _
        simp only [nnf, Polarity.flip] at h1; omega
      have hf : nnfLen (nnf f .pos) ≤ 2 * W := by simp only [nnfLen] at hOr; omega
      have hid := rwIdentity_rwLen_le (nnf f .pos)
      have hSq : (nnfLen (nnf f .pos) + 2) ^ 2 ≤ 4 * (W + 32) ^ 2 := by
        have ha : nnfLen (nnf f .pos) + 2 ≤ 2 * (W + 32) := by omega
        have hb : (nnfLen (nnf f .pos) + 2) ^ 2 ≤ (2 * (W + 32)) ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_of_le ha ha
        have hc : (2 * (W + 32)) ^ 2 = 4 * (W + 32) ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two, Nat.mul_assoc, ← Nat.mul_assoc (W + 32) 2 (W + 32),
              Nat.mul_comm (W + 32) 2, Nat.mul_assoc, Nat.mul_assoc 2 2]
        omega
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have hJ := rwJoinOr_rwLen_le [] (nnf f .pos) (nnf f .neg)
      simp only [compileNatDedToRW, dedNodes, Nat.one_mul]
      exact Nat.le_trans (hJ _) (by
        simp only [rwWeaken_rwLen, seqWidth_nil]
        change _ ≤ localStepCap W
        unfold localStepCap; omega)
  | @orleft Γ a b d ih =>
      let W := dedMaxWidth (NatDed.orleft b d)
      have hWd : dedMaxWidth d ≤ W := by simp only [W, dedMaxWidth]; omega
      have hΔ : seqWidth (negCtx Γ) ≤ W := by simp only [W, dedMaxWidth]; omega
      have hOr : nnfLen (.or (nnf a .pos) (nnf b .pos)) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds (.or a b) .pos
        have h2 : asciiLen (.or a b) ≤ W := by simp only [W, dedMaxWidth]; omega
        simp only [nnf] at h1; omega
      have hS := seqWidth_cons_le (.or (nnf a .pos) (nnf b .pos)) (negCtx Γ)
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have hih := Nat.le_trans (ih hArith) (Nat.mul_le_mul_left (dedNodes d) (localStepCap_mono hWd))
      simp only [compileNatDedToRW, rwLen, rwWeaken_rwLen, dedNodes, Nat.add_mul, Nat.one_mul,
                 groupWidth_eq, List.length, listSum]
      have hs : "Or0".length = 3 := rfl
      change _ ≤ localStepCap W + dedNodes d * localStepCap W
      unfold localStepCap at hih ⊢; omega
  | @orright Γ a b d ih =>
      let W := dedMaxWidth (NatDed.orright a d)
      have hWd : dedMaxWidth d ≤ W := by simp only [W, dedMaxWidth]; omega
      have hΔ : seqWidth (negCtx Γ) ≤ W := by simp only [W, dedMaxWidth]; omega
      have hOr : nnfLen (.or (nnf a .pos) (nnf b .pos)) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds (.or a b) .pos
        have h2 : asciiLen (.or a b) ≤ W := by simp only [W, dedMaxWidth]; omega
        simp only [nnf] at h1; omega
      have hS := seqWidth_cons_le (.or (nnf a .pos) (nnf b .pos)) (negCtx Γ)
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have hih := Nat.le_trans (ih hArith) (Nat.mul_le_mul_left (dedNodes d) (localStepCap_mono hWd))
      simp only [compileNatDedToRW, rwLen, rwWeaken_rwLen, dedNodes, Nat.add_mul, Nat.one_mul,
                 groupWidth_eq, List.length, listSum]
      have hs : "Or1".length = 3 := rfl
      change _ ≤ localStepCap W + dedNodes d * localStepCap W
      unfold localStepCap at hih ⊢; omega
  | @cases Γ0 Γ1 Γ2 a b c d0 d1 d2 ih0 ih1 ih2 =>
      let W := dedMaxWidth (NatDed.cases d0 d1 d2)
      have hW0 : dedMaxWidth d0 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hW1 : dedMaxWidth d1 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hW2 : dedMaxWidth d2 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hΔ : seqWidth (negCtx (Γ0 ++ Γ1.filter (· != a) ++ Γ2.filter (· != b))) ≤ W := by
        simp only [W, dedMaxWidth]; omega
      have hC : nnfLen (nnf c .pos) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds c .pos
        have h2 : asciiLen c ≤ W := by simp only [W, dedMaxWidth]; omega
        omega
      have hOr : nnfLen (.or (nnf a .pos) (nnf b .pos)) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds (.or a b) .pos
        have h2 : asciiLen (.or a b) ≤ W := by simp only [W, dedMaxWidth]; omega
        simp only [nnf] at h1; omega
      have hdA := nnfLen_dual_le (nnf a .pos); have hdB := nnfLen_dual_le (nnf b .pos)
      have hS1 := seqWidth_append_singleton (negCtx (Γ0 ++ Γ1.filter (· != a) ++ Γ2.filter (· != b))) (nnf c .pos)
      have hS2 := seqWidth_cons_le (.and (dualNNF (nnf a .pos)) (dualNNF (nnf b .pos)))
        (negCtx (Γ0 ++ Γ1.filter (· != a) ++ Γ2.filter (· != b)) ++ [nnf c .pos])
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have h0 := Nat.le_trans (ih0 hArith.1) (Nat.mul_le_mul_left (dedNodes d0) (localStepCap_mono hW0))
      have h1 := Nat.le_trans (ih1 hArith.2.1) (Nat.mul_le_mul_left (dedNodes d1) (localStepCap_mono hW1))
      have h2 := Nat.le_trans (ih2 hArith.2.2) (Nat.mul_le_mul_left (dedNodes d2) (localStepCap_mono hW2))
      simp only [compileNatDedToRW, rwLen, rwWeaken_rwLen, dedNodes, Nat.add_mul, Nat.one_mul,
                 groupWidth_eq, List.length, listSum, nnfLen] at *
      have hs1 : "Cut".length = 3 := rfl; have hs2 : "And".length = 3 := rfl
      change _ ≤ localStepCap W + dedNodes d0 * localStepCap W + dedNodes d1 * localStepCap W + dedNodes d2 * localStepCap W
      unfold localStepCap at h0 h1 h2 ⊢; omega
  | @notintro Γ1 Γ2 h p d1 d2 ih1 ih2 =>
      let W := dedMaxWidth (NatDed.notintro h d1 d2)
      have hW1 : dedMaxWidth d1 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hW2 : dedMaxWidth d2 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hΔ : seqWidth (negCtx ((Γ1 ++ Γ2).filter (· != h))) ≤ W := by simp only [W, dedMaxWidth]; omega
      have hnh : nnfLen (nnf (.neg h) .pos) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds (.neg h) .pos
        have h2 : asciiLen (.neg h) ≤ W := by simp only [W, dedMaxWidth]; omega
        omega
      have hP : nnfLen (nnf p .pos) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds p .pos
        have h2 : asciiLen p ≤ W := by simp only [W, dedMaxWidth]; omega
        omega
      have hS1 := seqWidth_append_singleton (negCtx ((Γ1 ++ Γ2).filter (· != h))) (nnf (.neg h) .pos)
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have h1 := Nat.le_trans (ih1 hArith.1) (Nat.mul_le_mul_left (dedNodes d1) (localStepCap_mono hW1))
      have h2 := Nat.le_trans (ih2 hArith.2) (Nat.mul_le_mul_left (dedNodes d2) (localStepCap_mono hW2))
      simp only [compileNatDedToRW, rwLen, rwWeaken_rwLen, dedNodes, Nat.add_mul, Nat.one_mul,
                 groupWidth_eq, List.length, listSum]
      have hs1 : "Cut".length = 3 := rfl
      change _ ≤ localStepCap W + dedNodes d1 * localStepCap W + dedNodes d2 * localStepCap W
      unfold localStepCap at h1 h2 ⊢; omega
  | @explode Γ1 Γ2 p f d1 d2 ih1 ih2 =>
      let W := dedMaxWidth (NatDed.explode f d1 d2)
      have hW1 : dedMaxWidth d1 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hW2 : dedMaxWidth d2 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hΔ : seqWidth (negCtx (Γ1 ++ Γ2)) ≤ W := by simp only [W, dedMaxWidth]; omega
      have hf : nnfLen (nnf f .pos) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds f .pos
        have h2 : asciiLen f ≤ W := by simp only [W, dedMaxWidth]; omega
        omega
      have hP : nnfLen (nnf p .pos) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds p .pos
        have h2 : asciiLen p ≤ W := by simp only [W, dedMaxWidth]; omega
        omega
      have hS1 := seqWidth_append_singleton (negCtx (Γ1 ++ Γ2)) (nnf f .pos)
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have h1 := Nat.le_trans (ih1 hArith.1) (Nat.mul_le_mul_left (dedNodes d1) (localStepCap_mono hW1))
      have h2 := Nat.le_trans (ih2 hArith.2) (Nat.mul_le_mul_left (dedNodes d2) (localStepCap_mono hW2))
      simp only [compileNatDedToRW, rwLen, rwWeaken_rwLen, dedNodes, Nat.add_mul, Nat.one_mul,
                 groupWidth_eq, List.length, listSum]
      have hs1 : "Cut".length = 3 := rfl
      change _ ≤ localStepCap W + dedNodes d1 * localStepCap W + dedNodes d2 * localStepCap W
      unfold localStepCap at h1 h2 ⊢; omega
  | @sym Γ s t d ih =>
      let W := dedMaxWidth (NatDed.sym d)
      have hWd : dedMaxWidth d ≤ W := by simp only [W, dedMaxWidth]; omega
      have hStep := rwStepSym_rwLen_le (negCtx Γ) s t (compileNatDedToRW d hArith) W
        (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
        (by simp only [W, dedMaxWidth]; omega)
      have hih := Nat.le_trans (ih hArith) (Nat.mul_le_mul_left (dedNodes d) (localStepCap_mono hWd))
      simp only [compileNatDedToRW, dedNodes, Nat.add_mul, Nat.one_mul]
      change rwLen (rwStepSym (negCtx Γ) s t (compileNatDedToRW d hArith)) ≤
        localStepCap W + dedNodes d * localStepCap W
      exact Nat.le_trans hStep (by rw [Nat.add_comm]; exact Nat.add_le_add_left hih _)
  | @trans Γ1 Γ2 r s t d1 d2 ih1 ih2 =>
      let W := dedMaxWidth (NatDed.trans d1 d2)
      have hW1 : dedMaxWidth d1 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hW2 : dedMaxWidth d2 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hStep := rwStepTrans_rwLen_le (negCtx Γ1) (negCtx Γ2) r s t
        (compileNatDedToRW d1 hArith.1) (compileNatDedToRW d2 hArith.2) W
        (Nat.le_trans (dedMaxWidth_ge_ctx d1) hW1) (Nat.le_trans (dedMaxWidth_ge_ctx d2) hW2)
        (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
        (by simp only [W, dedMaxWidth]; omega)
      have h1 := Nat.le_trans (ih1 hArith.1) (Nat.mul_le_mul_left (dedNodes d1) (localStepCap_mono hW1))
      have h2 := Nat.le_trans (ih2 hArith.2) (Nat.mul_le_mul_left (dedNodes d2) (localStepCap_mono hW2))
      simp only [compileNatDedToRW, rwWeaken_rwLen, dedNodes, Nat.add_mul, Nat.one_mul]
      change rwLen (rwStepTrans (negCtx Γ1) (negCtx Γ2) r s t (compileNatDedToRW d1 hArith.1) (compileNatDedToRW d2 hArith.2)) ≤
        localStepCap W + dedNodes d1 * localStepCap W + dedNodes d2 * localStepCap W
      exact Nat.le_trans hStep (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h1 h2) _) (by omega))
  | @cong Γ s t x tmpl d ih =>
      let W := dedMaxWidth (NatDed.cong x tmpl d)
      have hWd : dedMaxWidth d ≤ W := by simp only [W, dedMaxWidth]; omega
      have hEq : asciiLen (.eq (substTerm x s tmpl) (substTerm x t tmpl)) ≤ W := by
        simp only [W, dedMaxWidth]; omega
      simp only [asciiLen] at hEq
      have hStep := rwStepCong_rwLen_le (negCtx Γ) s t x tmpl (compileNatDedToRW d hArith) W
        (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
        (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
        (by simp only [W, dedMaxWidth]; omega) (by omega) (by omega)
      have hih := Nat.le_trans (ih hArith) (Nat.mul_le_mul_left (dedNodes d) (localStepCap_mono hWd))
      simp only [compileNatDedToRW, dedNodes, Nat.add_mul, Nat.one_mul]
      change rwLen (rwStepCong (negCtx Γ) s t x tmpl (compileNatDedToRW d hArith)) ≤
        localStepCap W + dedNodes d * localStepCap W
      exact Nat.le_trans hStep (by rw [Nat.add_comm]; exact Nat.add_le_add_left hih _)
  | @subst Γ1 Γ2 s t x tmpl hfree1 hfree2 d1 d2 ih1 ih2 =>
      let W := dedMaxWidth (NatDed.subst x tmpl hfree1 hfree2 d1 d2)
      have hW1 : dedMaxWidth d1 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hW2 : dedMaxWidth d2 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hStep := rwStepSubst_rwLen_le (negCtx Γ1) (negCtx Γ2) s t x tmpl hfree1 hfree2
        (compileNatDedToRW d1 hArith.1) (compileNatDedToRW d2 hArith.2) W
        (Nat.le_trans (dedMaxWidth_ge_ctx d1) hW1) (Nat.le_trans (dedMaxWidth_ge_ctx d2) hW2)
        (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
        (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
        (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
      have h1 := Nat.le_trans (ih1 hArith.1) (Nat.mul_le_mul_left (dedNodes d1) (localStepCap_mono hW1))
      have h2 := Nat.le_trans (ih2 hArith.2) (Nat.mul_le_mul_left (dedNodes d2) (localStepCap_mono hW2))
      simp only [compileNatDedToRW, rwWeaken_rwLen, dedNodes, Nat.add_mul, Nat.one_mul]
      change rwLen (rwStepSubst (negCtx Γ1) (negCtx Γ2) s t x tmpl hfree1 hfree2
          (compileNatDedToRW d1 hArith.1) (compileNatDedToRW d2 hArith.2)) ≤
        localStepCap W + dedNodes d1 * localStepCap W + dedNodes d2 * localStepCap W
      exact Nat.le_trans hStep (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h1 h2) _) (by omega))
  | @ind Γ1 Γ2 x matrix hfree0 hfrees hfresh d1 d2 ih1 ih2 =>
      let W := dedMaxWidth (NatDed.ind x matrix hfree0 hfrees hfresh d1 d2)
      have hW1 : dedMaxWidth d1 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hW2 : dedMaxWidth d2 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hSqLe : (W + 16) ^ 2 ≤ (W + 32) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_of_le (by omega) (by omega)
      have hSq4 := cap_ge_sq W
      have h1 := Nat.le_trans (ih1 hArith.2.1) (Nat.mul_le_mul_left (dedNodes d1) (localStepCap_mono hW1))
      have h2 := Nat.le_trans (ih2 hArith.2.2) (Nat.mul_le_mul_left (dedNodes d2) (localStepCap_mono hW2))
      simp only [compileNatDedToRW, dedNodes, Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans
        (rwDeriveInd_rwLen_le (negCtx (Γ1 ++ Γ2)) x matrix hArith.1 hfree0 hfrees _ _ _ W
          (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
          (by simp only [W, dedMaxWidth]; omega) (by simp only [W, dedMaxWidth]; omega)
          (by simp only [W, dedMaxWidth]; omega))
        (by
          simp only [rwWeaken_rwLen]
          change _ ≤ localStepCap W + dedNodes d1 * localStepCap W + dedNodes d2 * localStepCap W
          unfold localStepCap at h1 h2 ⊢; omega)
  | @witnessNum Γ x matrix t hfree d ih =>
      let W := dedMaxWidth (NatDed.witnessNum x matrix t hfree d)
      have hWd : dedMaxWidth d ≤ W := by simp only [W, dedMaxWidth]; omega
      have hΔ : seqWidth (negCtx Γ) ≤ W := by simp only [W, dedMaxWidth]; omega
      have ht : termLen t ≤ W := by simp only [W, dedMaxWidth]; omega
      have hEx : nnfLen (.ex x (nnf matrix .pos)) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds (.ex x matrix) .pos
        have h2 : asciiLen (.ex x matrix) ≤ W := by simp only [W, dedMaxWidth]; omega
        simp only [nnf] at h1; omega
      have hS := seqWidth_cons_le (.ex x (nnf matrix .pos)) (negCtx Γ)
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have hih := Nat.le_trans (ih hArith) (Nat.mul_le_mul_left (dedNodes d) (localStepCap_mono hWd))
      simp only [compileNatDedToRW, rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, dedNodes,
                 Nat.add_mul, Nat.one_mul, groupWidth_eq, List.length, listSum]
      have hs : "Exists".length = 6 := rfl
      change _ ≤ localStepCap W + dedNodes d * localStepCap W
      unfold localStepCap at hih ⊢; omega
  | @witnessSet Γ X matrix Y hfree d ih =>
      let W := dedMaxWidth (NatDed.witnessSet X matrix Y hfree d)
      have hWd : dedMaxWidth d ≤ W := by simp only [W, dedMaxWidth]; omega
      have hΔ : seqWidth (negCtx Γ) ≤ W := by simp only [W, dedMaxWidth]; omega
      have hY : Y ≤ W := by simp only [W, dedMaxWidth]; omega
      have hEx : nnfLen (.exSet X (nnf matrix .pos)) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds (.exSet X matrix) .pos
        have h2 : asciiLen (.exSet X matrix) ≤ W := by simp only [W, dedMaxWidth]; omega
        simp only [nnf] at h1; omega
      have hS := seqWidth_cons_le (.exSet X (nnf matrix .pos)) (negCtx Γ)
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have hih := Nat.le_trans (ih hArith) (Nat.mul_le_mul_left (dedNodes d) (localStepCap_mono hWd))
      simp only [compileNatDedToRW, rwLen, rwWeaken_rwLen, rwSubstHead_rwLen, dedNodes,
                 Nat.add_mul, Nat.one_mul, groupWidth_eq, List.length, listSum]
      have hs : "Exists".length = 6 := rfl
      change _ ≤ localStepCap W + dedNodes d * localStepCap W
      unfold localStepCap at hih ⊢; omega
  | @openNum Γ1 Γ2 x body concl eigen hfree he_ex he_concl he_ctx d1 d2 ih1 ih2 =>
      let W := dedMaxWidth (NatDed.openNum eigen hfree he_ex he_concl he_ctx d1 d2)
      have hW1 : dedMaxWidth d1 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hW2 : dedMaxWidth d2 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hΔ : seqWidth (negCtx (Γ1 ++ Γ2.filter (· != substForm x (.var eigen) body))) ≤ W := by
        simp only [W, dedMaxWidth]; omega
      have hC : nnfLen (nnf concl .pos) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds concl .pos
        have h2 : asciiLen concl ≤ W := by simp only [W, dedMaxWidth]; omega
        omega
      have he : eigen ≤ W := by simp only [W, dedMaxWidth]; omega
      have hEx : nnfLen (.ex x (nnf body .pos)) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds (.ex x body) .pos
        have h2 : asciiLen (.ex x body) ≤ W := by simp only [W, dedMaxWidth]; omega
        simp only [nnf] at h1; omega
      have hdB := nnfLen_dual_le (nnf body .pos)
      have hS1 := seqWidth_append_singleton (negCtx (Γ1 ++ Γ2.filter (· != substForm x (.var eigen) body))) (nnf concl .pos)
      have hS2 := seqWidth_cons_le (.all x (dualNNF (nnf body .pos)))
        (negCtx (Γ1 ++ Γ2.filter (· != substForm x (.var eigen) body)) ++ [nnf concl .pos])
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have h1 := Nat.le_trans (ih1 hArith.1) (Nat.mul_le_mul_left (dedNodes d1) (localStepCap_mono hW1))
      have h2 := Nat.le_trans (ih2 hArith.2) (Nat.mul_le_mul_left (dedNodes d2) (localStepCap_mono hW2))
      simp only [compileNatDedToRW, rwLen, rwWeaken_rwLen, dedNodes, Nat.add_mul, Nat.one_mul,
                 groupWidth_eq, List.length, listSum, nnfLen] at *
      have hs1 : "Cut".length = 3 := rfl; have hs2 : "All".length = 3 := rfl
      change _ ≤ localStepCap W + dedNodes d1 * localStepCap W + dedNodes d2 * localStepCap W
      unfold localStepCap at h1 h2 ⊢; omega
  | @openSet Γ1 Γ2 X body concl eigen hfree he_ex he_concl he_ctx d1 d2 ih1 ih2 =>
      let W := dedMaxWidth (NatDed.openSet eigen hfree he_ex he_concl he_ctx d1 d2)
      have hW1 : dedMaxWidth d1 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hW2 : dedMaxWidth d2 ≤ W := by simp only [W, dedMaxWidth]; omega
      have hΔ : seqWidth (negCtx (Γ1 ++ Γ2.filter (· != substSetForm X eigen body))) ≤ W := by
        simp only [W, dedMaxWidth]; omega
      have hC : nnfLen (nnf concl .pos) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds concl .pos
        have h2 : asciiLen concl ≤ W := by simp only [W, dedMaxWidth]; omega
        omega
      have he : eigen ≤ W := by simp only [W, dedMaxWidth]; omega
      have hEx : nnfLen (.exSet X (nnf body .pos)) ≤ 2 * W := by
        have h1 := nnfLen_le_four_thirds (.exSet X body) .pos
        have h2 : asciiLen (.exSet X body) ≤ W := by simp only [W, dedMaxWidth]; omega
        simp only [nnf] at h1; omega
      have hdB := nnfLen_dual_le (nnf body .pos)
      have hS1 := seqWidth_append_singleton (negCtx (Γ1 ++ Γ2.filter (· != substSetForm X eigen body))) (nnf concl .pos)
      have hS2 := seqWidth_cons_le (.allSet X (dualNNF (nnf body .pos)))
        (negCtx (Γ1 ++ Γ2.filter (· != substSetForm X eigen body)) ++ [nnf concl .pos])
      have hLin := cap_ge_lin W; have hSq4 := cap_ge_sq W
      have h1 := Nat.le_trans (ih1 hArith.1) (Nat.mul_le_mul_left (dedNodes d1) (localStepCap_mono hW1))
      have h2 := Nat.le_trans (ih2 hArith.2) (Nat.mul_le_mul_left (dedNodes d2) (localStepCap_mono hW2))
      simp only [compileNatDedToRW, rwLen, rwWeaken_rwLen, dedNodes, Nat.add_mul, Nat.one_mul,
                 groupWidth_eq, List.length, listSum, nnfLen] at *
      have hs1 : "Cut".length = 3 := rfl; have hs2 : "All".length = 3 := rfl
      change _ ≤ localStepCap W + dedNodes d1 * localStepCap W + dedNodes d2 * localStepCap W
      unfold localStepCap at h1 h2 ⊢; omega


/-! ## Section 5. Verified Bridge: `VerifiedReplay.checkDed` → `TargetCalculus.NatDed` → `TargetCalculus.RWProof`

Eliminates any abstract `ofDed` proxy: every native `Deduction` DAG accepted by
`VerifiedReplay.checkDed` (with arithmetic induction matrices) compiles constructively
into an actual typed `TargetCalculus.NatDed [] (vrFormToTC f)` and an actual typed
`TargetCalculus.RWProof [nnf (vrFormToTC f) .pos]` with a certified exact unshared
`TargetCalculus.rwLen` upper bound and standard-model soundness.
-/

/-- Exact AST translator: `VerifiedReplay.Term → TargetCalculus.Term`. -/
def vrTermToTC : VerifiedReplay.Term → TargetCalculus.Term
  | .var i   => .var i
  | .zero    => .zero
  | .succ t  => .succ (vrTermToTC t)
  | .add a b => .add (vrTermToTC a) (vrTermToTC b)
  | .mul a b => .mul (vrTermToTC a) (vrTermToTC b)

/-- Exact AST translator: `VerifiedReplay.Formula → TargetCalculus.Form`. -/
def vrFormToTC : VerifiedReplay.Formula → TargetCalculus.Form
  | .eq a b    => .eq (vrTermToTC a) (vrTermToTC b)
  | .mem t X   => .mem (vrTermToTC t) X
  | .not p     => .neg (vrFormToTC p)
  | .and p q   => .and (vrFormToTC p) (vrFormToTC q)
  | .or p q    => .or (vrFormToTC p) (vrFormToTC q)
  | .imp p q   => .imp (vrFormToTC p) (vrFormToTC q)
  | .allN x p  => .all x (vrFormToTC p)
  | .exN x p   => .ex x (vrFormToTC p)
  | .allS X p  => .allSet X (vrFormToTC p)
  | .exS X p   => .exSet X (vrFormToTC p)

/-- Decidable check that every `.ind` step in a `VerifiedReplay.DedDAG` uses an arithmetic
    induction matrix (holds for all PA/ACA₀ proof DAGs). -/
def stepArithInd : VerifiedReplay.DedStep → Bool
  | .ind _ _ _ matrix => matrix.isArith
  | _ => true

def dagArithInd (dag : VerifiedReplay.DedDAG) : Bool :=
  dag.all stepArithInd

/-! ### 5A. Syntactic Equivalence Lemmas (`VerifiedReplay` ↔ `TargetCalculus`) -/

theorem vrTermToTC_hasFreeN (t : VerifiedReplay.Term) (x : Nat) :
    t.hasFreeN x = true ↔ x ∈ termVars (vrTermToTC t) := by
  induction t with
  | var i =>
      simp only [VerifiedReplay.Term.hasFreeN, vrTermToTC, termVars, List.mem_singleton, beq_iff_eq]
      exact ⟨Eq.symm, Eq.symm⟩
  | zero => simp [VerifiedReplay.Term.hasFreeN, vrTermToTC, termVars]
  | succ t ih => exact ih
  | add a b iha ihb | mul a b iha ihb =>
      simp only [VerifiedReplay.Term.hasFreeN, vrTermToTC, termVars, Bool.or_eq_true, List.mem_append, iha, ihb]

private theorem vrTermToTC_hasFreeN_false (t : VerifiedReplay.Term) (x : Nat) :
    t.hasFreeN x = false ↔ x ∉ termVars (vrTermToTC t) := by
  have h := vrTermToTC_hasFreeN t x
  cases hv : t.hasFreeN x <;> simp_all

theorem vrFormToTC_hasFreeN (f : VerifiedReplay.Formula) (x : Nat) :
    f.hasFreeN x = true ↔ x ∈ freeVars (vrFormToTC f) := by
  induction f with
  | eq a b =>
      simp only [VerifiedReplay.Formula.hasFreeN, vrFormToTC, freeVars, Bool.or_eq_true, List.mem_append,
                 vrTermToTC_hasFreeN]
  | mem t X => exact vrTermToTC_hasFreeN t x
  | not p ih => exact ih
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
      simp only [VerifiedReplay.Formula.hasFreeN, vrFormToTC, freeVars, Bool.or_eq_true, List.mem_append, ihp, ihq]
  | allN y p ih | exN y p ih =>
      simp only [VerifiedReplay.Formula.hasFreeN, vrFormToTC, freeVars, List.mem_filter, bne_iff_ne]
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne : (y == x) = false := beq_false_of_ne hyx
        simp only [hne, Bool.false_eq_true, ↓reduceIte, ih]
        exact ⟨fun h => ⟨h, Ne.symm hyx⟩, fun h => h.1⟩
  | allS X p ih | exS X p ih => exact ih

private theorem vrFormToTC_hasFreeN_false (f : VerifiedReplay.Formula) (x : Nat) :
    f.hasFreeN x = false ↔ x ∉ freeVars (vrFormToTC f) := by
  have h := vrFormToTC_hasFreeN f x
  cases hv : f.hasFreeN x <;> simp_all

theorem vrFormToTC_hasFreeS (f : VerifiedReplay.Formula) (X : Nat) :
    f.hasFreeS X = true ↔ X ∈ freeSetVars (vrFormToTC f) := by
  induction f with
  | eq a b => simp [VerifiedReplay.Formula.hasFreeS, vrFormToTC, freeSetVars]
  | mem t Y =>
      simp only [VerifiedReplay.Formula.hasFreeS, vrFormToTC, freeSetVars, List.mem_singleton, beq_iff_eq]
      exact ⟨Eq.symm, Eq.symm⟩
  | not p ih => exact ih
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
      simp only [VerifiedReplay.Formula.hasFreeS, vrFormToTC, freeSetVars, Bool.or_eq_true, List.mem_append, ihp, ihq]
  | allN y p ih | exN y p ih => exact ih
  | allS Y p ih | exS Y p ih =>
      simp only [VerifiedReplay.Formula.hasFreeS, vrFormToTC, freeSetVars, List.mem_filter, bne_iff_ne]
      by_cases hYX : Y = X
      · subst hYX; simp
      · have hne : (Y == X) = false := beq_false_of_ne hYX
        simp only [hne, Bool.false_eq_true, ↓reduceIte, ih]
        exact ⟨fun h => ⟨h, Ne.symm hYX⟩, fun h => h.1⟩

private theorem vrFormToTC_hasFreeS_false (f : VerifiedReplay.Formula) (X : Nat) :
    f.hasFreeS X = false ↔ X ∉ freeSetVars (vrFormToTC f) := by
  have h := vrFormToTC_hasFreeS f X
  cases hv : f.hasFreeS X <;> simp_all

theorem vrFormToTC_hasVarN (f : VerifiedReplay.Formula) (x : Nat) :
    f.hasVarN x = true ↔ x ∈ allVars (vrFormToTC f) := by
  induction f with
  | eq a b =>
      simp only [VerifiedReplay.Formula.hasVarN, vrFormToTC, allVars, Bool.or_eq_true, List.mem_append,
                 vrTermToTC_hasFreeN]
  | mem t X => exact vrTermToTC_hasFreeN t x
  | not p ih => exact ih
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
      simp only [VerifiedReplay.Formula.hasVarN, vrFormToTC, allVars, Bool.or_eq_true, List.mem_append, ihp, ihq]
  | allN y p ih | exN y p ih =>
      simp only [VerifiedReplay.Formula.hasVarN, vrFormToTC, allVars, Bool.or_eq_true, beq_iff_eq,
                 List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun e => Or.inl e.symm) Or.inr, fun h => h.elim (fun e => Or.inl e.symm) Or.inr⟩
  | allS X p ih | exS X p ih => exact ih

theorem vrFormToTC_hasVarS (f : VerifiedReplay.Formula) (X : Nat) :
    f.hasVarS X = true ↔ X ∈ allSetVars (vrFormToTC f) := by
  induction f with
  | eq a b => simp [VerifiedReplay.Formula.hasVarS, vrFormToTC, allSetVars]
  | mem t Y =>
      simp only [VerifiedReplay.Formula.hasVarS, vrFormToTC, allSetVars, List.mem_singleton, beq_iff_eq]
      exact ⟨Eq.symm, Eq.symm⟩
  | not p ih => exact ih
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
      simp only [VerifiedReplay.Formula.hasVarS, vrFormToTC, allSetVars, Bool.or_eq_true, List.mem_append, ihp, ihq]
  | allN y p ih | exN y p ih => exact ih
  | allS Y p ih | exS Y p ih =>
      simp only [VerifiedReplay.Formula.hasVarS, vrFormToTC, allSetVars, Bool.or_eq_true, beq_iff_eq,
                 List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun e => Or.inl e.symm) Or.inr, fun h => h.elim (fun e => Or.inl e.symm) Or.inr⟩

theorem vrFormToTC_isArith (f : VerifiedReplay.Formula) :
    isArithmetic (vrFormToTC f) = f.isArith := by
  induction f with
  | eq _ _ | mem _ _ | allS _ _ | exS _ _ => rfl
  | not p ih | allN _ p ih | exN _ p ih => exact ih
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
      simp [vrFormToTC, isArithmetic, VerifiedReplay.Formula.isArith, ihp, ihq]

theorem vrTermToTC_substN (t : VerifiedReplay.Term) (x : Nat) (val : VerifiedReplay.Term) :
    vrTermToTC (t.substN x val) = substTerm x (vrTermToTC val) (vrTermToTC t) := by
  induction t with
  | var i =>
      simp only [VerifiedReplay.Term.substN, vrTermToTC, substTerm]
      cases (i == x) <;> rfl
  | zero => rfl
  | succ t ih => simp [VerifiedReplay.Term.substN, vrTermToTC, substTerm, ih]
  | add a b iha ihb | mul a b iha ihb =>
      simp [VerifiedReplay.Term.substN, vrTermToTC, substTerm, iha, ihb]

theorem vrFormToTC_substN {f f' : VerifiedReplay.Formula} {x : Nat} {val : VerifiedReplay.Term}
    (h : f.substN x val = some f') :
    freeForTerm x (vrTermToTC val) (vrFormToTC f) = true ∧
    vrFormToTC f' = substForm x (vrTermToTC val) (vrFormToTC f) := by
  induction f generalizing f' with
  | eq a b =>
      simp only [VerifiedReplay.Formula.substN, Option.some.injEq] at h; subst h
      exact ⟨rfl, by simp [vrFormToTC, substForm, vrTermToTC_substN]⟩
  | mem t X =>
      simp only [VerifiedReplay.Formula.substN, Option.some.injEq] at h; subst h
      exact ⟨rfl, by simp [vrFormToTC, substForm, vrTermToTC_substN]⟩
  | not p ih =>
      simp only [VerifiedReplay.Formula.substN, Option.map_eq_some_iff] at h
      rcases h with ⟨p', hp', rfl⟩
      rcases ih hp' with ⟨hf, heq⟩
      exact ⟨hf, by simp [vrFormToTC, substForm, heq]⟩
  | and p q ihp ihq =>
      simp only [VerifiedReplay.Formula.substN] at h
      cases hp : p.substN x val <;> simp only [hp] at h
      · cases h
      · cases hq : q.substN x val <;> simp only [hq] at h
        · cases h
        · simp only [Option.some.injEq] at h; subst h
          rcases ihp hp with ⟨hfp, heqp⟩; rcases ihq hq with ⟨hfq, heqq⟩
          exact ⟨by simp [vrFormToTC, freeForTerm, hfp, hfq], by simp [vrFormToTC, substForm, heqp, heqq]⟩
  | or p q ihp ihq =>
      simp only [VerifiedReplay.Formula.substN] at h
      cases hp : p.substN x val <;> simp only [hp] at h
      · cases h
      · cases hq : q.substN x val <;> simp only [hq] at h
        · cases h
        · simp only [Option.some.injEq] at h; subst h
          rcases ihp hp with ⟨hfp, heqp⟩; rcases ihq hq with ⟨hfq, heqq⟩
          exact ⟨by simp [vrFormToTC, freeForTerm, hfp, hfq], by simp [vrFormToTC, substForm, heqp, heqq]⟩
  | imp p q ihp ihq =>
      simp only [VerifiedReplay.Formula.substN] at h
      cases hp : p.substN x val <;> simp only [hp] at h
      · cases h
      · cases hq : q.substN x val <;> simp only [hq] at h
        · cases h
        · simp only [Option.some.injEq] at h; subst h
          rcases ihp hp with ⟨hfp, heqp⟩; rcases ihq hq with ⟨hfq, heqq⟩
          exact ⟨by simp [vrFormToTC, freeForTerm, hfp, hfq], by simp [vrFormToTC, substForm, heqp, heqq]⟩
  | allN y p ih =>
      simp only [VerifiedReplay.Formula.substN] at h
      split at h
      · rename_i hskip
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hskip
        rcases hskip with rfl | hnf
        · exact ⟨by simp [vrFormToTC, freeForTerm], by simp [vrFormToTC, substForm]⟩
        · have hxNot : x ∉ freeVars (vrFormToTC p) := (vrFormToTC_hasFreeN_false p x).mp hnf
          by_cases hyx : y = x
          · subst hyx; exact ⟨by simp [vrFormToTC, freeForTerm], by simp [vrFormToTC, substForm]⟩
          · have hne : (y == x) = false := beq_false_of_ne hyx
            exact ⟨by simp [vrFormToTC, freeForTerm, hne, hxNot],
                   by simp [vrFormToTC, substForm, hne, substForm_of_not_mem hxNot]⟩
      · rename_i hnoskip
        split at h
        · cases h
        · rename_i hnocap
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨p', hp', rfl⟩
          rcases ih hp' with ⟨hfp, heqp⟩
          have hyx : y ≠ x := fun e => hnoskip (by simp [e])
          have hne : (y == x) = false := beq_false_of_ne hyx
          have hvy : val.hasFreeN y = false := by cases hv : val.hasFreeN y; rfl; exact False.elim (hnocap hv)
          have hyNot : y ∉ termVars (vrTermToTC val) := (vrTermToTC_hasFreeN_false val y).mp hvy
          exact ⟨by simp [vrFormToTC, freeForTerm, hne, hyNot, hfp],
                 by simp [vrFormToTC, substForm, hne, heqp]⟩
  | exN y p ih =>
      simp only [VerifiedReplay.Formula.substN] at h
      split at h
      · rename_i hskip
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hskip
        rcases hskip with rfl | hnf
        · exact ⟨by simp [vrFormToTC, freeForTerm], by simp [vrFormToTC, substForm]⟩
        · have hxNot : x ∉ freeVars (vrFormToTC p) := (vrFormToTC_hasFreeN_false p x).mp hnf
          by_cases hyx : y = x
          · subst hyx; exact ⟨by simp [vrFormToTC, freeForTerm], by simp [vrFormToTC, substForm]⟩
          · have hne : (y == x) = false := beq_false_of_ne hyx
            exact ⟨by simp [vrFormToTC, freeForTerm, hne, hxNot],
                   by simp [vrFormToTC, substForm, hne, substForm_of_not_mem hxNot]⟩
      · rename_i hnoskip
        split at h
        · cases h
        · rename_i hnocap
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨p', hp', rfl⟩
          rcases ih hp' with ⟨hfp, heqp⟩
          have hyx : y ≠ x := fun e => hnoskip (by simp [e])
          have hne : (y == x) = false := beq_false_of_ne hyx
          have hvy : val.hasFreeN y = false := by cases hv : val.hasFreeN y; rfl; exact False.elim (hnocap hv)
          have hyNot : y ∉ termVars (vrTermToTC val) := (vrTermToTC_hasFreeN_false val y).mp hvy
          exact ⟨by simp [vrFormToTC, freeForTerm, hne, hyNot, hfp],
                 by simp [vrFormToTC, substForm, hne, heqp]⟩
  | allS X p ih =>
      simp only [VerifiedReplay.Formula.substN, Option.map_eq_some_iff] at h
      rcases h with ⟨p', hp', rfl⟩
      rcases ih hp' with ⟨hfp, heqp⟩
      exact ⟨hfp, by simp [vrFormToTC, substForm, heqp]⟩
  | exS X p ih =>
      simp only [VerifiedReplay.Formula.substN, Option.map_eq_some_iff] at h
      rcases h with ⟨p', hp', rfl⟩
      rcases ih hp' with ⟨hfp, heqp⟩
      exact ⟨hfp, by simp [vrFormToTC, substForm, heqp]⟩

theorem vrFormToTC_substS {f f' : VerifiedReplay.Formula} {X Y : Nat}
    (h : f.substS X Y = some f') :
    freeForSet X Y (vrFormToTC f) = true ∧
    vrFormToTC f' = substSetForm X Y (vrFormToTC f) := by
  induction f generalizing f' with
  | eq a b =>
      simp only [VerifiedReplay.Formula.substS, Option.some.injEq] at h; subst h
      exact ⟨rfl, rfl⟩
  | mem t Z =>
      simp only [VerifiedReplay.Formula.substS, Option.some.injEq] at h; subst h
      exact ⟨rfl, rfl⟩
  | not p ih =>
      simp only [VerifiedReplay.Formula.substS, Option.map_eq_some_iff] at h
      rcases h with ⟨p', hp', rfl⟩
      rcases ih hp' with ⟨hf, heq⟩
      exact ⟨hf, by simp [vrFormToTC, substSetForm, heq]⟩
  | and p q ihp ihq =>
      simp only [VerifiedReplay.Formula.substS] at h
      cases hp : p.substS X Y <;> simp only [hp] at h
      · cases h
      · cases hq : q.substS X Y <;> simp only [hq] at h
        · cases h
        · simp only [Option.some.injEq] at h; subst h
          rcases ihp hp with ⟨hfp, heqp⟩; rcases ihq hq with ⟨hfq, heqq⟩
          exact ⟨by simp [vrFormToTC, freeForSet, hfp, hfq], by simp [vrFormToTC, substSetForm, heqp, heqq]⟩
  | or p q ihp ihq =>
      simp only [VerifiedReplay.Formula.substS] at h
      cases hp : p.substS X Y <;> simp only [hp] at h
      · cases h
      · cases hq : q.substS X Y <;> simp only [hq] at h
        · cases h
        · simp only [Option.some.injEq] at h; subst h
          rcases ihp hp with ⟨hfp, heqp⟩; rcases ihq hq with ⟨hfq, heqq⟩
          exact ⟨by simp [vrFormToTC, freeForSet, hfp, hfq], by simp [vrFormToTC, substSetForm, heqp, heqq]⟩
  | imp p q ihp ihq =>
      simp only [VerifiedReplay.Formula.substS] at h
      cases hp : p.substS X Y <;> simp only [hp] at h
      · cases h
      · cases hq : q.substS X Y <;> simp only [hq] at h
        · cases h
        · simp only [Option.some.injEq] at h; subst h
          rcases ihp hp with ⟨hfp, heqp⟩; rcases ihq hq with ⟨hfq, heqq⟩
          exact ⟨by simp [vrFormToTC, freeForSet, hfp, hfq], by simp [vrFormToTC, substSetForm, heqp, heqq]⟩
  | allN y p ih =>
      simp only [VerifiedReplay.Formula.substS, Option.map_eq_some_iff] at h
      rcases h with ⟨p', hp', rfl⟩
      rcases ih hp' with ⟨hfp, heqp⟩
      exact ⟨hfp, by simp [vrFormToTC, substSetForm, heqp]⟩
  | exN y p ih =>
      simp only [VerifiedReplay.Formula.substS, Option.map_eq_some_iff] at h
      rcases h with ⟨p', hp', rfl⟩
      rcases ih hp' with ⟨hfp, heqp⟩
      exact ⟨hfp, by simp [vrFormToTC, substSetForm, heqp]⟩
  | allS Z p ih =>
      simp only [VerifiedReplay.Formula.substS] at h
      split at h
      · rename_i hskip
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hskip
        rcases hskip with rfl | hnf
        · exact ⟨by simp [vrFormToTC, freeForSet], by simp [vrFormToTC, substSetForm]⟩
        · have hXNot : X ∉ freeSetVars (vrFormToTC p) := (vrFormToTC_hasFreeS_false p X).mp hnf
          by_cases hZX : Z = X
          · subst hZX; exact ⟨by simp [vrFormToTC, freeForSet], by simp [vrFormToTC, substSetForm]⟩
          · have hne : (Z == X) = false := beq_false_of_ne hZX
            exact ⟨by simp [vrFormToTC, freeForSet, hne, hXNot],
                   by simp [vrFormToTC, substSetForm, hne, substSetForm_of_not_mem hXNot]⟩
      · rename_i hnoskip
        split at h
        · cases h
        · rename_i hnocap
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨p', hp', rfl⟩
          rcases ih hp' with ⟨hfp, heqp⟩
          have hZX : Z ≠ X := fun e => hnoskip (by simp [e])
          have hZY : Z ≠ Y := fun e => hnocap (by simp [e])
          have hneX : (Z == X) = false := beq_false_of_ne hZX
          have hneY : (Z != Y) = true := bne_iff_ne.mpr hZY
          exact ⟨by simp [vrFormToTC, freeForSet, hneX, hneY, hfp],
                 by simp [vrFormToTC, substSetForm, hneX, heqp]⟩
  | exS Z p ih =>
      simp only [VerifiedReplay.Formula.substS] at h
      split at h
      · rename_i hskip
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hskip
        rcases hskip with rfl | hnf
        · exact ⟨by simp [vrFormToTC, freeForSet], by simp [vrFormToTC, substSetForm]⟩
        · have hXNot : X ∉ freeSetVars (vrFormToTC p) := (vrFormToTC_hasFreeS_false p X).mp hnf
          by_cases hZX : Z = X
          · subst hZX; exact ⟨by simp [vrFormToTC, freeForSet], by simp [vrFormToTC, substSetForm]⟩
          · have hne : (Z == X) = false := beq_false_of_ne hZX
            exact ⟨by simp [vrFormToTC, freeForSet, hne, hXNot],
                   by simp [vrFormToTC, substSetForm, hne, substSetForm_of_not_mem hXNot]⟩
      · rename_i hnoskip
        split at h
        · cases h
        · rename_i hnocap
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨p', hp', rfl⟩
          rcases ih hp' with ⟨hfp, heqp⟩
          have hZX : Z ≠ X := fun e => hnoskip (by simp [e])
          have hZY : Z ≠ Y := fun e => hnocap (by simp [e])
          have hneX : (Z == X) = false := beq_false_of_ne hZX
          have hneY : (Z != Y) = true := bne_iff_ne.mpr hZY
          exact ⟨by simp [vrFormToTC, freeForSet, hneX, hneY, hfp],
                 by simp [vrFormToTC, substSetForm, hneX, heqp]⟩

/-! ### 5B. Constructive `PTree` Compiler (`checkDed_to_NatDed`, `compileVerifiedDedToRW`) -/

private def natDedCast {Γ : List Form} {f1 f2 : Form} (h : f1 = f2) (d : NatDed Γ f1) : NatDed Γ f2 :=
  h ▸ d

private theorem isArithInd_natDedCast {Γ : List Form} {f1 f2 : Form} (h : f1 = f2)
    (d : NatDed Γ f1) (hA : isArithInd d) : isArithInd (natDedCast h d) := by
  subst h; exact hA

private def natDedCastCtx {Γ1 Γ2 : List Form} {f : Form} (h : Γ1 = Γ2) (d : NatDed Γ1 f) : NatDed Γ2 f :=
  h ▸ d

private theorem isArithInd_natDedCastCtx {Γ1 Γ2 : List Form} {f : Form} (h : Γ1 = Γ2)
    (d : NatDed Γ1 f) (hA : isArithInd d) : isArithInd (natDedCastCtx h d) := by
  subst h; exact hA

/-- Constructive `TargetCalculus.NatDed` witness for a single `VerifiedReplay.CheckedLine`. -/
private structure LineNatDed (cl : VerifiedReplay.CheckedLine) where
  Γ      : List Form
  hCover : ∀ g ∈ Γ, ∃ p ∈ cl.assumps, vrFormToTC p.2 = g
  deriv  : NatDed Γ (vrFormToTC cl.formula)
  hArith : isArithInd deriv

/-- Constructive store invariant across `VerifiedReplay.checkDedAux`. -/
private structure StoreNatDed (store : VerifiedReplay.PTree VerifiedReplay.CheckedLine) (nextIdx : Nat) where
  hInv  : VerifiedReplay.StoreInv store nextIdx
  hLine : ∀ i cl, store.get i = some cl → LineNatDed cl

private theorem hCover_merge_left {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine}
    {xs ys : List (Nat × VerifiedReplay.Formula)} {g : Form}
    (hWxs : ∀ p ∈ xs, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (hWys : ∀ p ∈ ys, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (h : ∃ p ∈ xs, vrFormToTC p.2 = g) :
    ∃ q ∈ VerifiedReplay.mergeAssumps xs ys, vrFormToTC q.2 = g := by
  rcases h with ⟨p, hp, rfl⟩
  rcases VerifiedReplay.exists_in_mergeAssumps_left (ys := ys) hp with ⟨q, hq, hqi⟩
  have hWq : ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 := by
    rcases VerifiedReplay.mem_mergeAssumps_iff hq with hql | hqr
    · exact hWxs q hql
    · exact hWys q hqr
  rcases hWxs p hp with ⟨hl1, hg1, hf1⟩
  rcases hWq with ⟨hl2, hg2, hf2⟩
  rw [hqi, hg1] at hg2; injection hg2 with hEq; subst hEq
  exact ⟨q, hq, by rw [← hf2, hf1]⟩

private theorem hCover_merge_right {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine}
    {xs ys : List (Nat × VerifiedReplay.Formula)} {g : Form}
    (hWxs : ∀ p ∈ xs, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (hWys : ∀ p ∈ ys, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (h : ∃ p ∈ ys, vrFormToTC p.2 = g) :
    ∃ q ∈ VerifiedReplay.mergeAssumps xs ys, vrFormToTC q.2 = g := by
  rcases h with ⟨p, hp, rfl⟩
  rcases VerifiedReplay.exists_in_mergeAssumps_right (xs := xs) hp with ⟨q, hq, hqi⟩
  have hWq : ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 := by
    rcases VerifiedReplay.mem_mergeAssumps_iff hq with hql | hqr
    · exact hWxs q hql
    · exact hWys q hqr
  rcases hWys p hp with ⟨hl1, hg1, hf1⟩
  rcases hWq with ⟨hl2, hg2, hf2⟩
  rw [hqi, hg1] at hg2; injection hg2 with hEq; subst hEq
  exact ⟨q, hq, by rw [← hf2, hf1]⟩

private theorem hCover_erase {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine}
    {pH : Nat} {lH : VerifiedReplay.CheckedLine} {xs : List (Nat × VerifiedReplay.Formula)} {g : Form}
    (hgetH : store.get pH = some lH)
    (hWxs : ∀ p ∈ xs, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (h : ∃ p ∈ xs, vrFormToTC p.2 = g) (hne : g ≠ vrFormToTC lH.formula) :
    ∃ p ∈ VerifiedReplay.eraseAssump pH xs, vrFormToTC p.2 = g := by
  rcases h with ⟨p, hp, hpg⟩
  have hpne : p.1 ≠ pH := by
    intro heq
    rcases hWxs p hp with ⟨hl, hgp, hfp⟩
    rw [heq, hgetH] at hgp; injection hgp with hEq; subst hEq
    exact hne (hpg.symm.trans (congrArg vrFormToTC hfp.symm))
  exact ⟨p, VerifiedReplay.mem_eraseAssump_of_mem hp hpne, hpg⟩

private theorem hCover_freshN {x : Nat} {Γ : List Form} {xs : List (Nat × VerifiedReplay.Formula)}
    (hf : VerifiedReplay.freshAssumpsN x xs = true)
    (hC : ∀ g ∈ Γ, ∃ p ∈ xs, vrFormToTC p.2 = g) :
    ∀ g ∈ Γ, x ∉ freeVars g := by
  intro g hg
  rcases hC g hg with ⟨p, hp, rfl⟩
  exact (vrFormToTC_hasFreeN_false p.2 x).mp (VerifiedReplay.freshAssumpsN_spec hf p hp)

private theorem hCover_freshS {X : Nat} {Γ : List Form} {xs : List (Nat × VerifiedReplay.Formula)}
    (hf : VerifiedReplay.freshAssumpsS X xs = true)
    (hC : ∀ g ∈ Γ, ∃ p ∈ xs, vrFormToTC p.2 = g) :
    ∀ g ∈ Γ, X ∉ freeSetVars g := by
  intro g hg
  rcases hC g hg with ⟨p, hp, rfl⟩
  exact (vrFormToTC_hasFreeS_false p.2 X).mp (VerifiedReplay.freshAssumpsS_spec hf p hp)

private theorem storeWit {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx p : Nat}
    {lp : VerifiedReplay.CheckedLine} (hInv : VerifiedReplay.StoreInv store idx)
    (hget : store.get p = some lp) :
    ∀ q ∈ lp.assumps, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 :=
  fun q hq => ((hInv.2.2 p lp hget).2 q hq).2

private theorem storeWit_erase {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx p pH : Nat}
    {lp : VerifiedReplay.CheckedLine} (hInv : VerifiedReplay.StoreInv store idx)
    (hget : store.get p = some lp) :
    ∀ q ∈ VerifiedReplay.eraseAssump pH lp.assumps, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 :=
  fun q hq => storeWit hInv hget q (VerifiedReplay.mem_of_mem_eraseAssump hq).1

private theorem storeWit_merge {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine}
    {xs ys : List (Nat × VerifiedReplay.Formula)}
    (hWxs : ∀ q ∈ xs, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2)
    (hWys : ∀ q ∈ ys, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2) :
    ∀ q ∈ VerifiedReplay.mergeAssumps xs ys, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 := by
  intro q hq
  rcases VerifiedReplay.mem_mergeAssumps_iff hq with h1 | h2
  · exact hWxs q h1
  · exact hWys q h2

/-- Compile a single verified `VerifiedReplay.checkStep` into a constructive `LineNatDed`. -/
private def checkStep_to_LineNatDed
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat}
    (inv : StoreNatDed store idx) (step : VerifiedReplay.DedStep)
    (hArithStep : stepArithInd step = true)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx step = some cl) :
    LineNatDed cl :=
  match step, hArithStep, hStep with
  | .hyp f, _, hStep =>
      have hcl : cl = { formula := f, assumps := [(idx, f)], isHyp := true } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [vrFormToTC f]
        hCover := fun g hg => by
          simp only [List.mem_singleton] at hg; subst hg
          exact ⟨(idx, f), List.mem_cons_self .., rfl⟩
        deriv := NatDed.hyp (vrFormToTC f)
        hArith := trivial
      }
  | .reflex t, _, hStep =>
      have hcl : cl = { formula := .eq t t, assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := []
        hCover := fun _ hg => by cases hg
        deriv := NatDed.reflex (vrTermToTC t)
        hArith := trivial
      }
  | .barNatPi11 x matrix y slack U, _, hStep =>
      match hmat : matrix, hStep with
      | .allS Y body, hStep =>
          match hsub : (VerifiedReplay.Formula.allS Y body).substN x (.var y), hStep with
          | some matY, hStep =>
              have hcl : ∃ f, VerifiedReplay.naturalBarFormula x (.allS Y body) y slack U = some f ∧
                  cl = { formula := f, assumps := [], isHyp := false } := by
                simp only [VerifiedReplay.checkStep, Option.map_eq_some_iff] at hStep
                rcases hStep with ⟨f, hf, hEq⟩; exact ⟨f, hf, hEq.symm⟩
              have hConds : x ≠ y ∧ x ≠ slack ∧ y ≠ slack ∧
                  isArithmetic (vrFormToTC body) = true ∧
                  y ∉ allVars (.allSet Y (vrFormToTC body)) ∧
                  slack ∉ freeVars (.allSet Y (vrFormToTC body)) ∧
                  U ∉ allSetVars (.allSet Y (vrFormToTC body)) ∧
                  vrFormToTC cl.formula = naturalBarInstance x (.allSet Y (vrFormToTC body)) y slack U ∧
                  cl.assumps = [] := by
                rcases hcl with ⟨f, hbar, hEq⟩
                subst hEq
                unfold VerifiedReplay.naturalBarFormula at hbar
                split at hbar
                · cases hbar
                · rename_i hdist
                  dsimp only at hbar
                  split at hbar
                  · cases hbar
                  · rename_i hside
                    rw [hsub] at hbar
                    simp only [Option.some.injEq] at hbar; subst hbar
                    have hxy : x ≠ y := fun e => hdist (by simp [e])
                    have hxs : x ≠ slack := fun e => hdist (by simp [e])
                    have hys : y ≠ slack := fun e => hdist (by simp [e])
                    have har : body.isArith = true := by
                      cases ha : body.isArith; exact False.elim (hside (by simp [ha])); rfl
                    have hyV : (VerifiedReplay.Formula.allS Y body).hasVarN y = false := by
                      cases hv : (VerifiedReplay.Formula.allS Y body).hasVarN y; rfl; exact False.elim (hside (by simp [hv]))
                    have hsF : (VerifiedReplay.Formula.allS Y body).hasFreeN slack = false := by
                      cases hv : (VerifiedReplay.Formula.allS Y body).hasFreeN slack; rfl; exact False.elim (hside (by simp [hv]))
                    have hUV : (VerifiedReplay.Formula.allS Y body).hasVarS U = false := by
                      cases hv : (VerifiedReplay.Formula.allS Y body).hasVarS U; rfl; exact False.elim (hside (by simp [hv]))
                    have hSubEq := (vrFormToTC_substN hsub).2
                    refine ⟨hxy, hxs, hys, by rw [vrFormToTC_isArith]; exact har, ?_, ?_, ?_, ?_, rfl⟩
                    · intro hm; have := (vrFormToTC_hasVarN (.allS Y body) y).mpr hm; rw [hyV] at this; cases this
                    · intro hm; have := (vrFormToTC_hasFreeN (.allS Y body) slack).mpr hm; rw [hsF] at this; cases this
                    · intro hm; have := (vrFormToTC_hasVarS (.allS Y body) U).mpr hm; rw [hUV] at this; cases this
                    · simp only [vrFormToTC, vrTermToTC, naturalBarInstance, substForm, substTerm, beq_self_eq_true, ↓reduceIte]
                      rw [hSubEq]; rfl
              {
                Γ := []
                hCover := fun _ hg => by cases hg
                deriv := natDedCast hConds.2.2.2.2.2.2.2.1.symm
                  (NatDed.barNatPi11 x Y (vrFormToTC body) y slack U
                    hConds.1 hConds.2.1 hConds.2.2.1 hConds.2.2.2.1
                    hConds.2.2.2.2.1 hConds.2.2.2.2.2.1 hConds.2.2.2.2.2.2.1)
                hArith := isArithInd_natDedCast _ _ trivial
              }
          | none, hStep =>
              absurd hStep (by
                simp only [VerifiedReplay.checkStep, VerifiedReplay.naturalBarFormula]
                split; · simp
                · split; · simp
                  · rw [hsub]; simp)
      | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
      | .imp _ _, hStep | .allN _ _, hStep | .exN _ _, hStep | .exS _ _, hStep =>
          absurd hStep (by simp only [VerifiedReplay.checkStep, VerifiedReplay.naturalBarFormula]; split <;> simp)
  | .comp x matrix U, _, hStep =>
      have hConds : isArithmetic (vrFormToTC matrix) = true ∧
          U ∉ allSetVars (vrFormToTC matrix) ∧
          vrFormToTC cl.formula = compForm x (vrFormToTC matrix) U ∧
          cl.assumps = [] := by
        simp only [VerifiedReplay.checkStep, VerifiedReplay.compFormula] at hStep
        split at hStep
        · cases hStep
        · rename_i hside
          simp only [Option.map_some, Option.some.injEq] at hStep; subst hStep
          have har : matrix.isArith = true := by
            cases ha : matrix.isArith; exact False.elim (hside (by simp [ha])); rfl
          have hUV : matrix.hasVarS U = false := by
            cases hv : matrix.hasVarS U; rfl; exact False.elim (hside (by simp [hv]))
          refine ⟨by rw [vrFormToTC_isArith]; exact har, ?_, rfl, rfl⟩
          intro hm; have := (vrFormToTC_hasVarS matrix U).mpr hm; rw [hUV] at this; cases this
      {
        Γ := []
        hCover := fun _ hg => by cases hg
        deriv := natDedCast hConds.2.2.1.symm (NatDed.comp x (vrFormToTC matrix) U hConds.1 hConds.2.1)
        hArith := isArithInd_natDedCast _ _ trivial
      }
  | .addzero, _, hStep =>
      have hcl : cl = { formula := VerifiedReplay.paAddZero, assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ { Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.addzero, hArith := trivial }
  | .addsucc, _, hStep =>
      have hcl : cl = { formula := VerifiedReplay.paAddSucc, assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ { Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.addsucc, hArith := trivial }
  | .mulzero, _, hStep =>
      have hcl : cl = { formula := VerifiedReplay.paMulZero, assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ { Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.mulzero, hArith := trivial }
  | .mulsucc, _, hStep =>
      have hcl : cl = { formula := VerifiedReplay.paMulSucc, assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ { Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.mulsucc, hArith := trivial }
  | .succinj, _, hStep =>
      have hcl : cl = { formula := VerifiedReplay.paSuccInj, assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ { Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.succinj, hArith := trivial }
  | .succnonzero, _, hStep =>
      have hcl : cl = { formula := VerifiedReplay.paSuccNonZero, assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ { Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.succnonzero, hArith := trivial }
  | .specN p t, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          match hf : lp.formula, hStep with
          | .allN x body, hStep =>
              match hsub : body.substN x t, hStep with
              | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf, hsub])
              | some f', hStep =>
                  have hcl : cl = { formula := f', assumps := lp.assumps, isHyp := false } := by
                    simp only [VerifiedReplay.checkStep, hget, hf, hsub, Option.map_some, Option.some.injEq] at hStep
                    exact hStep.symm
                  have hS := vrFormToTC_substN hsub
                  hcl ▸ {
                    Γ := L.Γ
                    hCover := L.hCover
                    deriv := natDedCast hS.2.symm
                      (NatDed.specNum (vrTermToTC t) hS.1 (natDedCast (congrArg vrFormToTC hf) L.deriv))
                    hArith := isArithInd_natDedCast _ _ (isArithInd_natDedCast _ _ L.hArith)
                  }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
          | .imp _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf])
  | .specS p Y, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          match hf : lp.formula, hStep with
          | .allS X body, hStep =>
              match hsub : body.substS X Y, hStep with
              | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf, hsub])
              | some f', hStep =>
                  have hcl : cl = { formula := f', assumps := lp.assumps, isHyp := false } := by
                    simp only [VerifiedReplay.checkStep, hget, hf, hsub, Option.map_some, Option.some.injEq] at hStep
                    exact hStep.symm
                  have hS := vrFormToTC_substS hsub
                  hcl ▸ {
                    Γ := L.Γ
                    hCover := L.hCover
                    deriv := natDedCast hS.2.symm
                      (NatDed.specSet Y hS.1 (natDedCast (congrArg vrFormToTC hf) L.deriv))
                    hArith := isArithInd_natDedCast _ _ (isArithInd_natDedCast _ _ L.hArith)
                  }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
          | .imp _ _, hStep | .allN _ _, hStep | .exN _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf])
  | .genN p x, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          have hCond : VerifiedReplay.freshAssumpsN x lp.assumps = true ∧
              cl = { formula := .allN x lp.formula, assumps := lp.assumps, isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hget] at hStep
            split at hStep
            · rename_i hfr; simp only [Option.some.injEq] at hStep; exact ⟨hfr, hStep.symm⟩
            · cases hStep
          hCond.2 ▸ {
            Γ := L.Γ
            hCover := L.hCover
            deriv := NatDed.genNum x (hCover_freshN hCond.1 L.hCover) L.deriv
            hArith := L.hArith
          }
  | .genS p X, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          have hCond : VerifiedReplay.freshAssumpsS X lp.assumps = true ∧
              cl = { formula := .allS X lp.formula, assumps := lp.assumps, isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hget] at hStep
            split at hStep
            · rename_i hfr; simp only [Option.some.injEq] at hStep; exact ⟨hfr, hStep.symm⟩
            · cases hStep
          hCond.2 ▸ {
            Γ := L.Γ
            hCover := L.hCover
            deriv := NatDed.genSet X (hCover_freshS hCond.1 L.hCover) L.deriv
            hArith := L.hArith
          }
  | .intro pHyp pBody, _, hStep =>
      match hgetH : store.get pHyp, hgetB : store.get pBody, hStep with
      | some lH, some lB, hStep =>
          let LB := inv.hLine pBody lB hgetB
          have hcl : cl = { formula := .imp lH.formula lB.formula
                          , assumps := VerifiedReplay.eraseAssump pHyp lB.assumps
                          , isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hgetH, hgetB] at hStep
            split at hStep
            · simp only [Option.some.injEq] at hStep; exact hStep.symm
            · cases hStep
          hcl ▸ {
            Γ := LB.Γ.filter (· != vrFormToTC lH.formula)
            hCover := fun g hg => by
              rcases List.mem_filter.mp hg with ⟨hgm, hne⟩
              exact hCover_erase hgetH (storeWit inv.hInv hgetB) (LB.hCover g hgm) (bne_iff_ne.mp hne)
            deriv := NatDed.intro (vrFormToTC lH.formula) LB.deriv
            hArith := LB.hArith
          }
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetH, hgetB])
  | .both pA pB, _, hStep =>
      match hgetA : store.get pA, hgetB : store.get pB, hStep with
      | some lA, some lB, hStep =>
          let LA := inv.hLine pA lA hgetA
          let LB := inv.hLine pB lB hgetB
          have hcl : cl = { formula := .and lA.formula lB.formula
                          , assumps := VerifiedReplay.mergeAssumps lA.assumps lB.assumps
                          , isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hgetA, hgetB, Option.some.injEq] at hStep; exact hStep.symm
          hcl ▸ {
            Γ := LA.Γ ++ LB.Γ
            hCover := fun g hg => by
              rcases List.mem_append.mp hg with h1 | h2
              · exact hCover_merge_left (storeWit inv.hInv hgetA) (storeWit inv.hInv hgetB) (LA.hCover g h1)
              · exact hCover_merge_right (storeWit inv.hInv hgetA) (storeWit inv.hInv hgetB) (LB.hCover g h2)
            deriv := NatDed.both LA.deriv LB.deriv
            hArith := ⟨LA.hArith, LB.hArith⟩
          }
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetA, hgetB])
  | .left p, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          match hf : lp.formula, hStep with
          | .and a b, hStep =>
              have hcl : cl = { formula := a, assumps := lp.assumps, isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hget, hf, Option.some.injEq] at hStep; exact hStep.symm
              hcl ▸ {
                Γ := L.Γ
                hCover := L.hCover
                deriv := NatDed.left (natDedCast (congrArg vrFormToTC hf) L.deriv)
                hArith := isArithInd_natDedCast _ _ L.hArith
              }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .or _ _, hStep | .imp _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf])
  | .right p, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          match hf : lp.formula, hStep with
          | .and a b, hStep =>
              have hcl : cl = { formula := b, assumps := lp.assumps, isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hget, hf, Option.some.injEq] at hStep; exact hStep.symm
              hcl ▸ {
                Γ := L.Γ
                hCover := L.hCover
                deriv := NatDed.right (natDedCast (congrArg vrFormToTC hf) L.deriv)
                hArith := isArithInd_natDedCast _ _ L.hArith
              }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .or _ _, hStep | .imp _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf])
  | .apply pImp pPrem, _, hStep =>
      match hgetI : store.get pImp, hgetP : store.get pPrem, hStep with
      | some lI, some lP, hStep =>
          let LI := inv.hLine pImp lI hgetI
          let LP := inv.hLine pPrem lP hgetP
          match hf : lI.formula, hStep with
          | .imp ant cons, hStep =>
              have hCond : ant = lP.formula ∧
                  cl = { formula := cons
                       , assumps := VerifiedReplay.mergeAssumps lI.assumps lP.assumps
                       , isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hgetI, hgetP, hf] at hStep
                split at hStep
                · rename_i heq; simp only [Option.some.injEq] at hStep
                  exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
                · cases hStep
              hCond.2 ▸ {
                Γ := LI.Γ ++ LP.Γ
                hCover := fun g hg => by
                  rcases List.mem_append.mp hg with h1 | h2
                  · exact hCover_merge_left (storeWit inv.hInv hgetI) (storeWit inv.hInv hgetP) (LI.hCover g h1)
                  · exact hCover_merge_right (storeWit inv.hInv hgetI) (storeWit inv.hInv hgetP) (LP.hCover g h2)
                deriv := NatDed.apply
                  (natDedCast (congrArg vrFormToTC hf) LI.deriv)
                  (natDedCast (congrArg vrFormToTC hCond.1.symm) LP.deriv)
                hArith := ⟨isArithInd_natDedCast _ _ LI.hArith, isArithInd_natDedCast _ _ LP.hArith⟩
              }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hgetI, hgetP, hf])
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetI, hgetP])
  | .em f, _, hStep =>
      have hcl : cl = { formula := .or f (.not f), assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := []
        hCover := fun _ hg => by cases hg
        deriv := NatDed.em (vrFormToTC f)
        hArith := trivial
      }
  | .orleft p other, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          have hcl : cl = { formula := .or lp.formula other, assumps := lp.assumps, isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hget, Option.some.injEq] at hStep; exact hStep.symm
          hcl ▸ {
            Γ := L.Γ
            hCover := L.hCover
            deriv := NatDed.orleft (vrFormToTC other) L.deriv
            hArith := L.hArith
          }
  | .orright p other, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          have hcl : cl = { formula := .or other lp.formula, assumps := lp.assumps, isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hget, Option.some.injEq] at hStep; exact hStep.symm
          hcl ▸ {
            Γ := L.Γ
            hCover := L.hCover
            deriv := NatDed.orright (vrFormToTC other) L.deriv
            hArith := L.hArith
          }
  | .cases pOr pHL pRL pHR pRR, _, hStep =>
      match hgetOr : store.get pOr, hgetHL : store.get pHL, hgetRL : store.get pRL,
            hgetHR : store.get pHR, hgetRR : store.get pRR, hStep with
      | some lOr, some lHL, some lRL, some lHR, some lRR, hStep =>
          let LOr := inv.hLine pOr lOr hgetOr
          let LRL := inv.hLine pRL lRL hgetRL
          let LRR := inv.hLine pRR lRR hgetRR
          have hCond : lOr.formula = .or lHL.formula lHR.formula ∧
              lRL.formula = lRR.formula ∧
              cl = { formula := lRL.formula
                   , assumps := VerifiedReplay.mergeAssumps lOr.assumps
                       (VerifiedReplay.mergeAssumps (VerifiedReplay.eraseAssump pHL lRL.assumps)
                                                    (VerifiedReplay.eraseAssump pHR lRR.assumps))
                   , isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hgetOr, hgetHL, hgetRL, hgetHR, hgetRR] at hStep
            split at hStep
            · rename_i hc
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              simp only [Option.some.injEq] at hStep
              exact ⟨hc.1.2, hc.2, hStep.symm⟩
            · cases hStep
          hCond.2.2 ▸ {
            Γ := LOr.Γ ++ LRL.Γ.filter (· != vrFormToTC lHL.formula) ++ LRR.Γ.filter (· != vrFormToTC lHR.formula)
            hCover := fun g hg => by
              have hWOr := storeWit inv.hInv hgetOr
              have hWRL := storeWit_erase inv.hInv hgetRL (pH := pHL)
              have hWRR := storeWit_erase inv.hInv hgetRR (pH := pHR)
              have hW2 := storeWit_merge hWRL hWRR
              rcases List.mem_append.mp hg with h01 | h2
              · rcases List.mem_append.mp h01 with h0 | h1
                · exact hCover_merge_left hWOr hW2 (LOr.hCover g h0)
                · rcases List.mem_filter.mp h1 with ⟨hgm, hne⟩
                  exact hCover_merge_right hWOr hW2
                    (hCover_merge_left hWRL hWRR
                      (hCover_erase hgetHL (storeWit inv.hInv hgetRL) (LRL.hCover g hgm) (bne_iff_ne.mp hne)))
              · rcases List.mem_filter.mp h2 with ⟨hgm, hne⟩
                exact hCover_merge_right hWOr hW2
                  (hCover_merge_right hWRL hWRR
                    (hCover_erase hgetHR (storeWit inv.hInv hgetRR) (LRR.hCover g hgm) (bne_iff_ne.mp hne)))
            deriv := NatDed.cases
              (natDedCast (congrArg vrFormToTC hCond.1) LOr.deriv)
              LRL.deriv
              (natDedCast (congrArg vrFormToTC hCond.2.1.symm) LRR.deriv)
            hArith := ⟨isArithInd_natDedCast _ _ LOr.hArith, LRL.hArith, isArithInd_natDedCast _ _ LRR.hArith⟩
          }
      | none, _, _, _, _, hStep | _, none, _, _, _, hStep | _, _, none, _, _, hStep
      | _, _, _, none, _, hStep | _, _, _, _, none, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetOr, hgetHL, hgetRL, hgetHR, hgetRR])
  | .notintro pH pPos pNeg, _, hStep =>
      match hgetH : store.get pH, hgetP : store.get pPos, hgetN : store.get pNeg, hStep with
      | some lH, some lP, some lN, hStep =>
          let LP := inv.hLine pPos lP hgetP
          let LN := inv.hLine pNeg lN hgetN
          have hCond : lN.formula = .not lP.formula ∧
              cl = { formula := .not lH.formula
                   , assumps := VerifiedReplay.eraseAssump pH (VerifiedReplay.mergeAssumps lP.assumps lN.assumps)
                   , isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hgetH, hgetP, hgetN] at hStep
            split at hStep
            · rename_i hc
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              simp only [Option.some.injEq] at hStep
              exact ⟨hc.2, hStep.symm⟩
            · cases hStep
          hCond.2 ▸ {
            Γ := (LP.Γ ++ LN.Γ).filter (· != vrFormToTC lH.formula)
            hCover := fun g hg => by
              rcases List.mem_filter.mp hg with ⟨hgm, hne⟩
              have hWP := storeWit inv.hInv hgetP
              have hWN := storeWit inv.hInv hgetN
              have hM : ∃ p ∈ VerifiedReplay.mergeAssumps lP.assumps lN.assumps, vrFormToTC p.2 = g := by
                rcases List.mem_append.mp hgm with h1 | h2
                · exact hCover_merge_left hWP hWN (LP.hCover g h1)
                · exact hCover_merge_right hWP hWN (LN.hCover g h2)
              exact hCover_erase hgetH (storeWit_merge hWP hWN) hM (bne_iff_ne.mp hne)
            deriv := NatDed.notintro (vrFormToTC lH.formula) LP.deriv
              (natDedCast (congrArg vrFormToTC hCond.1) LN.deriv)
            hArith := ⟨LP.hArith, isArithInd_natDedCast _ _ LN.hArith⟩
          }
      | none, _, _, hStep | _, none, _, hStep | _, _, none, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetH, hgetP, hgetN])
  | .explode pPos pNeg f, _, hStep =>
      match hgetP : store.get pPos, hgetN : store.get pNeg, hStep with
      | some lP, some lN, hStep =>
          let LP := inv.hLine pPos lP hgetP
          let LN := inv.hLine pNeg lN hgetN
          have hCond : lN.formula = .not lP.formula ∧
              cl = { formula := f
                   , assumps := VerifiedReplay.mergeAssumps lP.assumps lN.assumps
                   , isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hgetP, hgetN] at hStep
            split at hStep
            · rename_i hc; simp only [Option.some.injEq] at hStep
              exact ⟨beq_iff_eq.mp hc, hStep.symm⟩
            · cases hStep
          hCond.2 ▸ {
            Γ := LP.Γ ++ LN.Γ
            hCover := fun g hg => by
              rcases List.mem_append.mp hg with h1 | h2
              · exact hCover_merge_left (storeWit inv.hInv hgetP) (storeWit inv.hInv hgetN) (LP.hCover g h1)
              · exact hCover_merge_right (storeWit inv.hInv hgetP) (storeWit inv.hInv hgetN) (LN.hCover g h2)
            deriv := NatDed.explode (vrFormToTC f) LP.deriv
              (natDedCast (congrArg vrFormToTC hCond.1) LN.deriv)
            hArith := ⟨LP.hArith, isArithInd_natDedCast _ _ LN.hArith⟩
          }
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetP, hgetN])
  | .sym p, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          match hf : lp.formula, hStep with
          | .eq a b, hStep =>
              have hcl : cl = { formula := .eq b a, assumps := lp.assumps, isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hget, hf, Option.some.injEq] at hStep; exact hStep.symm
              hcl ▸ {
                Γ := L.Γ
                hCover := L.hCover
                deriv := NatDed.sym (natDedCast (congrArg vrFormToTC hf) L.deriv)
                hArith := isArithInd_natDedCast _ _ L.hArith
              }
          | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep | .imp _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf])
  | .trans pA pB, _, hStep =>
      match hgetA : store.get pA, hgetB : store.get pB, hStep with
      | some lA, some lB, hStep =>
          let LA := inv.hLine pA lA hgetA
          let LB := inv.hLine pB lB hgetB
          match hfA : lA.formula, hfB : lB.formula, hStep with
          | .eq a b1, .eq b2 c, hStep =>
              have hCond : b1 = b2 ∧
                  cl = { formula := .eq a c
                       , assumps := VerifiedReplay.mergeAssumps lA.assumps lB.assumps
                       , isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hgetA, hgetB, hfA, hfB] at hStep
                split at hStep
                · rename_i heq; simp only [Option.some.injEq] at hStep
                  exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
                · cases hStep
              have hB : vrFormToTC lB.formula = Form.eq (vrTermToTC b1) (vrTermToTC c) := by
                rw [hfB, ← hCond.1]; rfl
              hCond.2 ▸ {
                Γ := LA.Γ ++ LB.Γ
                hCover := fun g hg => by
                  rcases List.mem_append.mp hg with h1 | h2
                  · exact hCover_merge_left (storeWit inv.hInv hgetA) (storeWit inv.hInv hgetB) (LA.hCover g h1)
                  · exact hCover_merge_right (storeWit inv.hInv hgetA) (storeWit inv.hInv hgetB) (LB.hCover g h2)
                deriv := NatDed.trans
                  (natDedCast (congrArg vrFormToTC hfA) LA.deriv)
                  (natDedCast hB LB.deriv)
                hArith := ⟨isArithInd_natDedCast _ _ LA.hArith, isArithInd_natDedCast _ _ LB.hArith⟩
              }
          | .eq _ _, .mem _ _, hStep | .eq _ _, .not _, hStep | .eq _ _, .and _ _, hStep
          | .eq _ _, .or _ _, hStep | .eq _ _, .imp _ _, hStep | .eq _ _, .allN _ _, hStep
          | .eq _ _, .exN _ _, hStep | .eq _ _, .allS _ _, hStep | .eq _ _, .exS _ _, hStep
          | .mem _ _, _, hStep | .not _, _, hStep | .and _ _, _, hStep | .or _ _, _, hStep
          | .imp _ _, _, hStep | .allN _ _, _, hStep | .exN _ _, _, hStep
          | .allS _ _, _, hStep | .exS _ _, _, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hgetA, hgetB, hfA, hfB])
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetA, hgetB])
  | .cong pEq x tmpl, _, hStep =>
      match hget : store.get pEq, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lE, hStep =>
          let LE := inv.hLine pEq lE hget
          match hf : lE.formula, hStep with
          | .eq a b, hStep =>
              have hcl : cl = { formula := .eq (tmpl.substN x a) (tmpl.substN x b)
                              , assumps := lE.assumps
                              , isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hget, hf, Option.some.injEq] at hStep; exact hStep.symm
              have hEq : Form.eq (substTerm x (vrTermToTC a) (vrTermToTC tmpl))
                  (substTerm x (vrTermToTC b) (vrTermToTC tmpl)) =
                  vrFormToTC (.eq (tmpl.substN x a) (tmpl.substN x b)) := by
                simp [vrFormToTC, vrTermToTC_substN]
              hcl ▸ {
                Γ := LE.Γ
                hCover := LE.hCover
                deriv := natDedCast hEq (NatDed.cong x (vrTermToTC tmpl) (natDedCast (congrArg vrFormToTC hf) LE.deriv))
                hArith := isArithInd_natDedCast _ _ (isArithInd_natDedCast _ _ LE.hArith)
              }
          | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep | .imp _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf])
  | .subst pEq pPrem x tmpl, _, hStep =>
      match hgetE : store.get pEq, hgetP : store.get pPrem, hStep with
      | some lE, some lP, hStep =>
          let LE := inv.hLine pEq lE hgetE
          let LP := inv.hLine pPrem lP hgetP
          match hf : lE.formula, hStep with
          | .eq a b, hStep =>
              match hsub1 : tmpl.substN x a, hsub2 : tmpl.substN x b, hStep with
              | some before, some after, hStep =>
                  have hCond : lP.formula = before ∧
                      cl = { formula := after
                           , assumps := VerifiedReplay.mergeAssumps lE.assumps lP.assumps
                           , isHyp := false } := by
                    simp only [VerifiedReplay.checkStep, hgetE, hgetP, hf, hsub1, hsub2] at hStep
                    split at hStep
                    · rename_i heq; simp only [Option.some.injEq] at hStep
                      exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
                    · cases hStep
                  have hS1 := vrFormToTC_substN hsub1
                  have hS2 := vrFormToTC_substN hsub2
                  have hP1 : vrFormToTC lP.formula = substForm x (vrTermToTC a) (vrFormToTC tmpl) := by
                    rw [hCond.1, hS1.2]
                  hCond.2 ▸ {
                    Γ := LE.Γ ++ LP.Γ
                    hCover := fun g hg => by
                      rcases List.mem_append.mp hg with h1 | h2
                      · exact hCover_merge_left (storeWit inv.hInv hgetE) (storeWit inv.hInv hgetP) (LE.hCover g h1)
                      · exact hCover_merge_right (storeWit inv.hInv hgetE) (storeWit inv.hInv hgetP) (LP.hCover g h2)
                    deriv := natDedCast hS2.2.symm
                      (NatDed.subst x (vrFormToTC tmpl) hS1.1 hS2.1
                        (natDedCast (congrArg vrFormToTC hf) LE.deriv)
                        (natDedCast hP1 LP.deriv))
                    hArith := isArithInd_natDedCast _ _
                      ⟨isArithInd_natDedCast _ _ LE.hArith, isArithInd_natDedCast _ _ LP.hArith⟩
                  }
              | none, _, hStep | _, none, hStep =>
                  absurd hStep (by simp [VerifiedReplay.checkStep, hgetE, hgetP, hf, hsub1, hsub2])
          | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep | .imp _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hgetE, hgetP, hf])
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetE, hgetP])
  | .ind pBase pStep x matrix, hArithStep, hStep =>
      match hgetB : store.get pBase, hgetS : store.get pStep, hStep with
      | some lB, some lS, hStep =>
          let LB := inv.hLine pBase lB hgetB
          let LS := inv.hLine pStep lS hgetS
          match hsub0 : matrix.substN x .zero, hsubs : matrix.substN x (.succ (.var x)), hStep with
          | some baseF, some nextF, hStep =>
              have hCond : VerifiedReplay.freshAssumpsN x (VerifiedReplay.mergeAssumps lB.assumps lS.assumps) = true ∧
                  lB.formula = baseF ∧
                  lS.formula = .allN x (.imp matrix nextF) ∧
                  cl = { formula := .allN x matrix
                       , assumps := VerifiedReplay.mergeAssumps lB.assumps lS.assumps
                       , isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hgetB, hgetS] at hStep
                split at hStep
                · rename_i hfr
                  rw [hsub0, hsubs] at hStep
                  dsimp only at hStep
                  split at hStep
                  · rename_i hc
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc
                    simp only [Option.some.injEq] at hStep
                    exact ⟨hfr, hc.1, hc.2, hStep.symm⟩
                  · cases hStep
                · cases hStep
              have hS0 := vrFormToTC_substN hsub0
              have hSs := vrFormToTC_substN hsubs
              have hCov : ∀ g ∈ LB.Γ ++ LS.Γ,
                  ∃ p ∈ VerifiedReplay.mergeAssumps lB.assumps lS.assumps, vrFormToTC p.2 = g := by
                intro g hg
                rcases List.mem_append.mp hg with h1 | h2
                · exact hCover_merge_left (storeWit inv.hInv hgetB) (storeWit inv.hInv hgetS) (LB.hCover g h1)
                · exact hCover_merge_right (storeWit inv.hInv hgetB) (storeWit inv.hInv hgetS) (LS.hCover g h2)
              have hB0 : vrFormToTC lB.formula = substForm x .zero (vrFormToTC matrix) := by
                rw [hCond.2.1, hS0.2]; rfl
              have hSt0 : vrFormToTC lS.formula =
                  .all x (.imp (vrFormToTC matrix) (substForm x (.succ (.var x)) (vrFormToTC matrix))) := by
                rw [hCond.2.2.1]; simp [vrFormToTC, hSs.2]; rfl
              hCond.2.2.2 ▸ {
                Γ := LB.Γ ++ LS.Γ
                hCover := hCov
                deriv := NatDed.ind x (vrFormToTC matrix) hS0.1 hSs.1
                  (hCover_freshN hCond.1 hCov)
                  (natDedCast hB0 LB.deriv)
                  (natDedCast hSt0 LS.deriv)
                hArith := ⟨by rw [vrFormToTC_isArith]; exact hArithStep,
                           isArithInd_natDedCast _ _ LB.hArith,
                           isArithInd_natDedCast _ _ LS.hArith⟩
              }
          | none, _, hStep | _, none, hStep =>
              absurd hStep (by
                simp only [VerifiedReplay.checkStep, hgetB, hgetS]
                split; · simp [hsub0, hsubs]
                · simp)
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetB, hgetS])
  | .witnessN pFact x matrix t, _, hStep =>
      match hget : store.get pFact, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lF, hStep =>
          let LF := inv.hLine pFact lF hget
          match hsub : matrix.substN x t, hStep with
          | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget, hsub])
          | some inst, hStep =>
              have hCond : lF.formula = inst ∧
                  cl = { formula := .exN x matrix, assumps := lF.assumps, isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hget, hsub] at hStep
                split at hStep
                · rename_i heq; simp only [Option.some.injEq] at hStep
                  exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
                · cases hStep
              have hS := vrFormToTC_substN hsub
              have hF0 : vrFormToTC lF.formula = substForm x (vrTermToTC t) (vrFormToTC matrix) := by
                rw [hCond.1, hS.2]
              hCond.2 ▸ {
                Γ := LF.Γ
                hCover := LF.hCover
                deriv := NatDed.witnessNum x (vrFormToTC matrix) (vrTermToTC t) hS.1
                  (natDedCast hF0 LF.deriv)
                hArith := isArithInd_natDedCast _ _ LF.hArith
              }
  | .witnessS pFact X matrix Y, _, hStep =>
      match hget : store.get pFact, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lF, hStep =>
          let LF := inv.hLine pFact lF hget
          match hsub : matrix.substS X Y, hStep with
          | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget, hsub])
          | some inst, hStep =>
              have hCond : lF.formula = inst ∧
                  cl = { formula := .exS X matrix, assumps := lF.assumps, isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hget, hsub] at hStep
                split at hStep
                · rename_i heq; simp only [Option.some.injEq] at hStep
                  exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
                · cases hStep
              have hS := vrFormToTC_substS hsub
              have hF0 : vrFormToTC lF.formula = substSetForm X Y (vrFormToTC matrix) := by
                rw [hCond.1, hS.2]
              hCond.2 ▸ {
                Γ := LF.Γ
                hCover := LF.hCover
                deriv := NatDed.witnessSet X (vrFormToTC matrix) Y hS.1
                  (natDedCast hF0 LF.deriv)
                hArith := isArithInd_natDedCast _ _ LF.hArith
              }
  | .openN pEx pH pC eigen, _, hStep =>
      match hgetEx : store.get pEx, hgetH : store.get pH, hgetC : store.get pC, hStep with
      | some lEx, some lH, some lC, hStep =>
          let LEx := inv.hLine pEx lEx hgetEx
          let LC := inv.hLine pC lC hgetC
          match hf : lEx.formula, hStep with
          | .exN x body, hStep =>
              match hsub : body.substN x (.var eigen), hStep with
              | none, hStep =>
                  absurd hStep (by simp only [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf]; split <;> simp [hsub])
              | some assumed, hStep =>
                  have hCond : lH.formula = assumed ∧
                      lEx.formula.hasFreeN eigen = false ∧
                      lC.formula.hasFreeN eigen = false ∧
                      VerifiedReplay.freshAssumpsN eigen
                        (VerifiedReplay.mergeAssumps lEx.assumps (VerifiedReplay.eraseAssump pH lC.assumps)) = true ∧
                      cl = { formula := lC.formula
                           , assumps := VerifiedReplay.mergeAssumps lEx.assumps (VerifiedReplay.eraseAssump pH lC.assumps)
                           , isHyp := false } := by
                    simp only [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf] at hStep
                    split at hStep
                    · rw [hsub] at hStep
                      dsimp only at hStep
                      split at hStep
                      · rename_i hc
                        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
                        simp only [Option.some.injEq] at hStep
                        exact ⟨hc.1.1.1, by rw [hf]; exact hc.1.1.2, hc.1.2, hc.2, hStep.symm⟩
                      · cases hStep
                    · cases hStep
                  have hS := vrFormToTC_substN hsub
                  have hCov : ∀ g ∈ LEx.Γ ++ LC.Γ.filter (· != substForm x (.var eigen) (vrFormToTC body)),
                      ∃ p ∈ VerifiedReplay.mergeAssumps lEx.assumps (VerifiedReplay.eraseAssump pH lC.assumps),
                        vrFormToTC p.2 = g := by
                    intro g hg
                    have hWEx := storeWit inv.hInv hgetEx
                    have hWC := storeWit_erase inv.hInv hgetC (pH := pH)
                    rcases List.mem_append.mp hg with h1 | h2
                    · exact hCover_merge_left hWEx hWC (LEx.hCover g h1)
                    · rcases List.mem_filter.mp h2 with ⟨hgm, hne⟩
                      have hne' : g ≠ vrFormToTC lH.formula := by
                        rw [hCond.1, hS.2]; exact bne_iff_ne.mp hne
                      exact hCover_merge_right hWEx hWC
                        (hCover_erase hgetH (storeWit inv.hInv hgetC) (LC.hCover g hgm) hne')
                  have hExF : eigen ∉ freeVars (.ex x (vrFormToTC body)) := by
                    have h := (vrFormToTC_hasFreeN_false lEx.formula eigen).mp hCond.2.1
                    rw [hf] at h; exact h
                  hCond.2.2.2.2 ▸ {
                    Γ := LEx.Γ ++ LC.Γ.filter (· != substForm x (.var eigen) (vrFormToTC body))
                    hCover := hCov
                    deriv := NatDed.openNum eigen hS.1
                      hExF
                      ((vrFormToTC_hasFreeN_false lC.formula eigen).mp hCond.2.2.1)
                      (hCover_freshN hCond.2.2.2.1 hCov)
                      (natDedCast (congrArg vrFormToTC hf) LEx.deriv)
                      LC.deriv
                    hArith := ⟨isArithInd_natDedCast _ _ LEx.hArith, LC.hArith⟩
                  }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
          | .imp _ _, hStep | .allN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf])
      | none, _, _, hStep | _, none, _, hStep | _, _, none, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC])
  | .openS pEx pH pC eigen, _, hStep =>
      match hgetEx : store.get pEx, hgetH : store.get pH, hgetC : store.get pC, hStep with
      | some lEx, some lH, some lC, hStep =>
          let LEx := inv.hLine pEx lEx hgetEx
          let LC := inv.hLine pC lC hgetC
          match hf : lEx.formula, hStep with
          | .exS X body, hStep =>
              match hsub : body.substS X eigen, hStep with
              | none, hStep =>
                  absurd hStep (by simp only [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf]; split <;> simp [hsub])
              | some assumed, hStep =>
                  have hCond : lH.formula = assumed ∧
                      lEx.formula.hasFreeS eigen = false ∧
                      lC.formula.hasFreeS eigen = false ∧
                      VerifiedReplay.freshAssumpsS eigen
                        (VerifiedReplay.mergeAssumps lEx.assumps (VerifiedReplay.eraseAssump pH lC.assumps)) = true ∧
                      cl = { formula := lC.formula
                           , assumps := VerifiedReplay.mergeAssumps lEx.assumps (VerifiedReplay.eraseAssump pH lC.assumps)
                           , isHyp := false } := by
                    simp only [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf] at hStep
                    split at hStep
                    · rw [hsub] at hStep
                      dsimp only at hStep
                      split at hStep
                      · rename_i hc
                        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
                        simp only [Option.some.injEq] at hStep
                        exact ⟨hc.1.1.1, by rw [hf]; exact hc.1.1.2, hc.1.2, hc.2, hStep.symm⟩
                      · cases hStep
                    · cases hStep
                  have hS := vrFormToTC_substS hsub
                  have hCov : ∀ g ∈ LEx.Γ ++ LC.Γ.filter (· != substSetForm X eigen (vrFormToTC body)),
                      ∃ p ∈ VerifiedReplay.mergeAssumps lEx.assumps (VerifiedReplay.eraseAssump pH lC.assumps),
                        vrFormToTC p.2 = g := by
                    intro g hg
                    have hWEx := storeWit inv.hInv hgetEx
                    have hWC := storeWit_erase inv.hInv hgetC (pH := pH)
                    rcases List.mem_append.mp hg with h1 | h2
                    · exact hCover_merge_left hWEx hWC (LEx.hCover g h1)
                    · rcases List.mem_filter.mp h2 with ⟨hgm, hne⟩
                      have hne' : g ≠ vrFormToTC lH.formula := by
                        rw [hCond.1, hS.2]; exact bne_iff_ne.mp hne
                      exact hCover_merge_right hWEx hWC
                        (hCover_erase hgetH (storeWit inv.hInv hgetC) (LC.hCover g hgm) hne')
                  have hExF : eigen ∉ freeSetVars (.exSet X (vrFormToTC body)) := by
                    have h := (vrFormToTC_hasFreeS_false lEx.formula eigen).mp hCond.2.1
                    rw [hf] at h; exact h
                  hCond.2.2.2.2 ▸ {
                    Γ := LEx.Γ ++ LC.Γ.filter (· != substSetForm X eigen (vrFormToTC body))
                    hCover := hCov
                    deriv := NatDed.openSet eigen hS.1
                      hExF
                      ((vrFormToTC_hasFreeS_false lC.formula eigen).mp hCond.2.2.1)
                      (hCover_freshS hCond.2.2.2.1 hCov)
                      (natDedCast (congrArg vrFormToTC hf) LEx.deriv)
                      LC.deriv
                    hArith := ⟨isArithInd_natDedCast _ _ LEx.hArith, LC.hArith⟩
                  }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
          | .imp _ _, hStep | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf])
      | none, _, _, hStep | _, none, _, hStep | _, _, none, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC])

private def storeNatDed_insert
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat}
    {step : VerifiedReplay.DedStep} {cl : VerifiedReplay.CheckedLine}
    (inv : StoreNatDed store idx) (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (hStep : VerifiedReplay.checkStep store idx step = some cl)
    (Lcl : LineNatDed cl) :
    StoreNatDed (store.set idx cl) (idx + 1) where
  hInv := VerifiedReplay.StoreInv_insert inv.hInv hIdx hStep
  hLine := fun i l hget =>
    if hi : i = idx then
      have hEq : l = cl := by
        rw [hi, VerifiedReplay.PTree.get_set_eq store hIdx cl] at hget
        exact Option.some.inj hget.symm
      hEq ▸ Lcl
    else
      have hget' : store.get i = some l := by
        rwa [VerifiedReplay.PTree.get_set_ne store hIdx (Ne.symm hi) cl] at hget
      inv.hLine i l hget'

private def storeNatDed_empty : StoreNatDed (.empty : VerifiedReplay.PTree VerifiedReplay.CheckedLine) 0 where
  hInv := VerifiedReplay.StoreInv_empty
  hLine := fun i _ hget => absurd hget (by rw [VerifiedReplay.PTree.get_empty]; simp)

private def checkDedAux_to_LineNatDed
    (steps : List VerifiedReplay.DedStep)
    (store : VerifiedReplay.PTree VerifiedReplay.CheckedLine) (idx : Nat)
    (inv : StoreNatDed store idx)
    (hArith : steps.all stepArithInd = true)
    {cl : VerifiedReplay.CheckedLine}
    (hRun : VerifiedReplay.checkDedAux store idx steps = some cl) :
    LineNatDed cl :=
  match steps, hArith, hRun with
  | [], _, hRun => absurd hRun (by simp [VerifiedReplay.checkDedAux])
  | [s], hArith, hRun =>
      if hIdx : idx < VerifiedReplay.PTree.maxCap then
        have hStep : VerifiedReplay.checkStep store idx s = some cl := by
          simpa [VerifiedReplay.checkDedAux, hIdx] using hRun
        have hsA : stepArithInd s = true := by simpa [List.all] using hArith
        checkStep_to_LineNatDed inv s hsA hStep
      else
        absurd hRun (by simp [VerifiedReplay.checkDedAux, hIdx])
  | s :: s2 :: rest, hArith, hRun =>
      if hIdx : idx < VerifiedReplay.PTree.maxCap then
        match hStep : VerifiedReplay.checkStep store idx s, hRun with
        | none, hRun =>
            absurd hRun (by simp [VerifiedReplay.checkDedAux, hIdx, hStep])
        | some cl0, hRun =>
            have hA' : stepArithInd s = true ∧ (s2 :: rest).all stepArithInd = true := by
              simpa [List.all, Bool.and_eq_true] using hArith
            have hRun' : VerifiedReplay.checkDedAux (store.set idx cl0) (idx + 1) (s2 :: rest) = some cl := by
              simpa [VerifiedReplay.checkDedAux, hIdx, hStep] using hRun
            let L0 := checkStep_to_LineNatDed inv s hA'.1 hStep
            checkDedAux_to_LineNatDed (s2 :: rest) (store.set idx cl0) (idx + 1)
              (storeNatDed_insert inv hIdx hStep L0) hA'.2 hRun'
      else
        absurd hRun (by simp [VerifiedReplay.checkDedAux, hIdx])

/-- **Constructive DAG-to-`NatDed` Bridge (`checkDed_to_NatDed`)**:
    Every native `Deduction` DAG accepted by `VerifiedReplay.checkDed` (with arithmetic induction
    matrices) compiles constructively into a genuine closed `TargetCalculus.NatDed [] (vrFormToTC f)`. -/
def checkDed_to_NatDed (dag : VerifiedReplay.DedDAG) (f : VerifiedReplay.Formula)
    (hCheck : VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true) :
    Σ d : NatDed [] (vrFormToTC f), PLift (isArithInd d) :=
  match hAux : VerifiedReplay.checkDedAux .empty 0 dag, hCheck with
  | none, hCheck => absurd hCheck (by simp [VerifiedReplay.checkDed, hAux])
  | some cl, hCheck =>
      have hCond : cl.assumps = [] ∧ cl.formula = f := by
        simp only [VerifiedReplay.checkDed, hAux] at hCheck
        split at hCheck
        · rename_i hemp
          simp only [Option.some.injEq] at hCheck
          cases ha : cl.assumps with
          | nil => exact ⟨rfl, hCheck⟩
          | cons _ _ => rw [ha] at hemp; cases hemp
        · cases hCheck
      let L := checkDedAux_to_LineNatDed dag .empty 0 storeNatDed_empty hArith hAux
      have hΓnil : L.Γ = [] := by
        cases hG : L.Γ with
        | nil => rfl
        | cons g gs =>
            have ⟨p, hp, _⟩ := L.hCover g (by rw [hG]; exact List.mem_cons_self ..)
            rw [hCond.1] at hp; cases hp
      let d0 : NatDed [] (vrFormToTC f) :=
        natDedCast (congrArg vrFormToTC hCond.2) (natDedCastCtx hΓnil L.deriv)
      ⟨d0, ⟨isArithInd_natDedCast _ _ (isArithInd_natDedCastCtx _ _ L.hArith)⟩⟩

/-- **End-to-End Constructive Verified Compiler (`compileVerifiedDedToRW`)**:
    Compiles any `VerifiedReplay.checkDed`-verified proof DAG directly into a genuine typed
    one-sided Rathjen–Weiermann Tait derivation `TargetCalculus.RWProof [nnf (vrFormToTC f) .pos]`
    with ZERO abstract `ofDed` proxy! -/
def compileVerifiedDedToRW (dag : VerifiedReplay.DedDAG) (f : VerifiedReplay.Formula)
    (hCheck : VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true) :
    RWProof [nnf (vrFormToTC f) .pos] :=
  let res := checkDed_to_NatDed dag f hCheck hArith
  compileNatDedToRW_closed res.1 res.2.down

/-- **Honest Unshared `TargetCalculus.rwLen` Bound for Compiled Verified DAGs**:
    Explicitly bounds the exact unshared ASCII `TargetCalculus.rwLen` of `compileVerifiedDedToRW`
    in terms of the unfolded tree node count `dedNodes` and unary-accurate `dedMaxWidth`
    (never using `VerifiedReplay.dedRWCost` as a proxy). -/
theorem compileVerifiedDedToRW_rwLen_le (dag : VerifiedReplay.DedDAG) (f : VerifiedReplay.Formula)
    (hCheck : VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true) :
    let res := checkDed_to_NatDed dag f hCheck hArith
    rwLen (compileVerifiedDedToRW dag f hCheck hArith) ≤
      dedNodes res.1 * localStepCap (dedMaxWidth res.1) := by
  dsimp only [compileVerifiedDedToRW, compileNatDedToRW_closed]
  exact compileNatDedToRW_rwLen_le (checkDed_to_NatDed dag f hCheck hArith).1
    (checkDed_to_NatDed dag f hCheck hArith).2.down

/-- **End-to-End Standard-Model Soundness of `compileVerifiedDedToRW`** via `TargetCalculus.rwProof_sound`. -/
theorem compileVerifiedDedToRW_sound (dag : VerifiedReplay.DedDAG) (f : VerifiedReplay.Formula)
    (hCheck : VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true) :
    ∀ env : Env, holds env (vrFormToTC f) :=
  rwProof_sound (compileVerifiedDedToRW dag f hCheck hArith)

end ProtocolC.NatDedToRWCompiler
