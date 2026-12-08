/-
  Protocol C — Agent PC-ALPHA-NORM (`F-SHADOW-01`):
  Verified Capture-Avoiding α-Normalizer for `ProtocolC.TargetCalculus.NNFForm`.

  Guarantees for EVERY NNF formula `φ`:
  1. `noShadowingNNF [] [] (alphaNormNNF φ) = true` (eliminates all numeric & set shadowing),
  2. `holdsNNF env (alphaNormNNF φ) ↔ holdsNNF env φ` (exact `(ℕ, 𝒫(ℕ))` semantic preservation),
  3. `alphaNormNNF (dualNNF φ) = dualNNF (alphaNormNNF φ)` (100% cut-consistent across polarities),
  4. `nnfAstSize (alphaNormNNF φ) = nnfAstSize φ` (exact 1-to-1 structural AST size preservation)
     and `nnfLen (alphaNormNNF φ) ≤ (2 * nnfLen φ + 3) * nnfLen φ` (tight quadratic ASCII bound),
  5. Exact no-op wrapper `alphaNormIfShadowed` that is strictly idempotent, cut-consistent,
     and preserves `nnfLen` identically on already shadowing-free formulas.

  Pure Lean 4 (`Init` + `ProtocolC.TargetCalculus` ONLY —
  ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).
-/
import ProtocolC.TargetCalculus

namespace ProtocolC.AlphaNormalizationNoShadow

open ProtocolC.TargetCalculus

/-! ## Part 1: Structural Measures, Variable Bounds & Term Renaming -/

/-- Structural AST node count of a `Term` (independent of variable ID magnitude). -/
def termAstSize : Term → Nat
  | .zero => 1
  | .var _ => 1
  | .succ t => 1 + termAstSize t
  | .add t1 t2 => 1 + termAstSize t1 + termAstSize t2
  | .mul t1 t2 => 1 + termAstSize t1 + termAstSize t2

/-- Structural AST node count of an `NNFForm` (independent of variable ID magnitude). -/
def nnfAstSize : NNFForm → Nat
  | .eq t1 t2 => 1 + termAstSize t1 + termAstSize t2
  | .neq t1 t2 => 1 + termAstSize t1 + termAstSize t2
  | .mem t _ => 1 + termAstSize t
  | .nmem t _ => 1 + termAstSize t
  | .and f1 f2 => 1 + nnfAstSize f1 + nnfAstSize f2
  | .or f1 f2 => 1 + nnfAstSize f1 + nnfAstSize f2
  | .all _ f => 1 + nnfAstSize f
  | .ex _ f => 1 + nnfAstSize f
  | .allSet _ f => 1 + nnfAstSize f
  | .exSet _ f => 1 + nnfAstSize f

/-- Maximum numeric variable ID occurring in a term (`0` if closed). -/
def maxVarTerm : Term → Nat
  | .zero => 0
  | .var x => x
  | .succ t => maxVarTerm t
  | .add t1 t2 => max (maxVarTerm t1) (maxVarTerm t2)
  | .mul t1 t2 => max (maxVarTerm t1) (maxVarTerm t2)

/-- Maximum numeric variable ID occurring (free or bound) anywhere in an `NNFForm`. -/
def maxNumVarNNF : NNFForm → Nat
  | .eq t1 t2 => max (maxVarTerm t1) (maxVarTerm t2)
  | .neq t1 t2 => max (maxVarTerm t1) (maxVarTerm t2)
  | .mem t _ => maxVarTerm t
  | .nmem t _ => maxVarTerm t
  | .and f1 f2 => max (maxNumVarNNF f1) (maxNumVarNNF f2)
  | .or f1 f2 => max (maxNumVarNNF f1) (maxNumVarNNF f2)
  | .all x f => max x (maxNumVarNNF f)
  | .ex x f => max x (maxNumVarNNF f)
  | .allSet _ f => maxNumVarNNF f
  | .exSet _ f => maxNumVarNNF f

/-- Maximum set variable ID occurring (free or bound) anywhere in an `NNFForm`. -/
def maxSetVarNNF : NNFForm → Nat
  | .eq _ _ => 0
  | .neq _ _ => 0
  | .mem _ X => X
  | .nmem _ X => X
  | .and f1 f2 => max (maxSetVarNNF f1) (maxSetVarNNF f2)
  | .or f1 f2 => max (maxSetVarNNF f1) (maxSetVarNNF f2)
  | .all _ f => maxSetVarNNF f
  | .ex _ f => maxSetVarNNF f
  | .allSet X f => max X (maxSetVarNNF f)
  | .exSet X f => max X (maxSetVarNNF f)

/-- Number of numeric quantifier binders (`all`/`ex`) in an `NNFForm`. -/
def numBindersNNF : NNFForm → Nat
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => 0
  | .and f1 f2 | .or f1 f2 => numBindersNNF f1 + numBindersNNF f2
  | .all _ f | .ex _ f => 1 + numBindersNNF f
  | .allSet _ f | .exSet _ f => numBindersNNF f

/-- Number of set quantifier binders (`allSet`/`exSet`) in an `NNFForm`. -/
def setBindersNNF : NNFForm → Nat
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => 0
  | .and f1 f2 | .or f1 f2 => setBindersNNF f1 + setBindersNNF f2
  | .all _ f | .ex _ f => setBindersNNF f
  | .allSet _ f | .exSet _ f => 1 + setBindersNNF f

/-- Rename all numeric variables in a term according to `nMap : Nat → Nat`. -/
def renameTerm (nMap : Nat → Nat) : Term → Term
  | .zero => .zero
  | .var x => .var (nMap x)
  | .succ t => .succ (renameTerm nMap t)
  | .add t1 t2 => .add (renameTerm nMap t1) (renameTerm nMap t2)
  | .mul t1 t2 => .mul (renameTerm nMap t1) (renameTerm nMap t2)

theorem termVars_le_maxVarTerm {x : Nat} {t : Term} (h : x ∈ termVars t) :
    x ≤ maxVarTerm t := by
  induction t with
  | zero => cases h
  | var y => simp only [termVars, List.mem_singleton] at h; subst h; exact Nat.le_refl _
  | succ t ih => exact ih h
  | add t1 t2 ih1 ih2 | mul t1 t2 ih1 ih2 =>
    simp only [termVars, List.mem_append] at h
    rcases h with h1 | h2
    · exact Nat.le_trans (ih1 h1) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih2 h2) (Nat.le_max_right _ _)

theorem freeVarsNNF_le_maxNumVarNNF {x : Nat} {φ : NNFForm} (h : x ∈ freeVarsNNF φ) :
    x ≤ maxNumVarNNF φ := by
  induction φ with
  | eq t1 t2 | neq t1 t2 =>
    simp only [freeVarsNNF, List.mem_append] at h
    rcases h with h1 | h2
    · exact Nat.le_trans (termVars_le_maxVarTerm h1) (Nat.le_max_left _ _)
    · exact Nat.le_trans (termVars_le_maxVarTerm h2) (Nat.le_max_right _ _)
  | mem t _ | nmem t _ => exact termVars_le_maxVarTerm h
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp only [freeVarsNNF, List.mem_append] at h
    rcases h with h1 | h2
    · exact Nat.le_trans (ih1 h1) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih2 h2) (Nat.le_max_right _ _)
  | all y f ih | ex y f ih =>
    simp only [freeVarsNNF, List.mem_filter] at h
    exact Nat.le_trans (ih h.1) (Nat.le_max_right _ _)
  | allSet _ f ih | exSet _ f ih => exact ih h

theorem freeSetVarsNNF_le_maxSetVarNNF {X : Nat} {φ : NNFForm} (h : X ∈ freeSetVarsNNF φ) :
    X ≤ maxSetVarNNF φ := by
  induction φ with
  | eq _ _ | neq _ _ => cases h
  | mem _ Y | nmem _ Y =>
    simp only [freeSetVarsNNF, List.mem_singleton] at h
    subst h; exact Nat.le_refl _
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp only [freeSetVarsNNF, List.mem_append] at h
    rcases h with h1 | h2
    · exact Nat.le_trans (ih1 h1) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih2 h2) (Nat.le_max_right _ _)
  | all _ f ih | ex _ f ih => exact ih h
  | allSet Y f ih | exSet Y f ih =>
    simp only [freeSetVarsNNF, List.mem_filter] at h
    exact Nat.le_trans (ih h.1) (Nat.le_max_right _ _)

theorem maxNumVarNNF_dualNNF (φ : NNFForm) : maxNumVarNNF (dualNNF φ) = maxNumVarNNF φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, maxNumVarNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, maxNumVarNNF, ih]

theorem maxSetVarNNF_dualNNF (φ : NNFForm) : maxSetVarNNF (dualNNF φ) = maxSetVarNNF φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, maxSetVarNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, maxSetVarNNF, ih]

theorem nnfAstSize_dualNNF (φ : NNFForm) : nnfAstSize (dualNNF φ) = nnfAstSize φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, nnfAstSize, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, nnfAstSize, ih]

theorem noShadowingNNF_dualNNF (ns ss : List Nat) (φ : NNFForm) :
    noShadowingNNF ns ss (dualNNF φ) = noShadowingNNF ns ss φ := by
  induction φ generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, noShadowingNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [dualNNF, noShadowingNNF, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, noShadowingNNF, ih]

theorem termAstSize_renameTerm (nMap : Nat → Nat) (t : Term) :
    termAstSize (renameTerm nMap t) = termAstSize t := by
  induction t with
  | zero | var _ => rfl
  | succ _ ih => simp [renameTerm, termAstSize, ih]
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => simp [renameTerm, termAstSize, ih1, ih2]

theorem evalTerm_renameTerm {ρ₁ ρ₂ : Nat → Nat} {nMap : Nat → Nat} {t : Term}
    (h : ∀ v ∈ termVars t, ρ₁ (nMap v) = ρ₂ v) :
    evalTerm ρ₁ (renameTerm nMap t) = evalTerm ρ₂ t := by
  induction t with
  | zero => rfl
  | var x => exact h x (List.mem_singleton.mpr rfl)
  | succ t ih => simp only [renameTerm, evalTerm]; exact congrArg (· + 1) (ih h)
  | add t1 t2 ih1 ih2 =>
    simp only [renameTerm, evalTerm]
    rw [ih1 (fun v hv => h v (List.mem_append_left _ hv)),
        ih2 (fun v hv => h v (List.mem_append_right _ hv))]
  | mul t1 t2 ih1 ih2 =>
    simp only [renameTerm, evalTerm]
    rw [ih1 (fun v hv => h v (List.mem_append_left _ hv)),
        ih2 (fun v hv => h v (List.mem_append_right _ hv))]

theorem maxVarTerm_le_termLen (t : Term) : maxVarTerm t ≤ termLen t := by
  induction t with
  | zero => simp [maxVarTerm, termLen]
  | var k => simp [maxVarTerm, termLen]
  | succ t ih => simp [maxVarTerm, termLen]; omega
  | add t1 t2 ih1 ih2 | mul t1 t2 ih1 ih2 => simp [maxVarTerm, termLen]; omega

theorem maxNumVarNNF_le_nnfLen (φ : NNFForm) : maxNumVarNNF φ ≤ nnfLen φ := by
  induction φ with
  | eq t1 t2 | neq t1 t2 =>
    have h1 := maxVarTerm_le_termLen t1; have h2 := maxVarTerm_le_termLen t2
    simp [maxNumVarNNF, nnfLen]; omega
  | mem t _ | nmem t _ =>
    have h1 := maxVarTerm_le_termLen t
    simp [maxNumVarNNF, nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [maxNumVarNNF, nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [maxNumVarNNF, nnfLen]; omega

theorem maxSetVarNNF_le_nnfLen (φ : NNFForm) : maxSetVarNNF φ ≤ nnfLen φ := by
  induction φ with
  | eq _ _ | neq _ _ => simp [maxSetVarNNF, nnfLen]
  | mem _ _ | nmem _ _ => simp [maxSetVarNNF, nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [maxSetVarNNF, nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [maxSetVarNNF, nnfLen]; omega

theorem numBindersNNF_le_nnfLen (φ : NNFForm) : numBindersNNF φ ≤ nnfLen φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => simp [numBindersNNF, nnfLen]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [numBindersNNF, nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [numBindersNNF, nnfLen]; omega

theorem setBindersNNF_le_nnfLen (φ : NNFForm) : setBindersNNF φ ≤ nnfLen φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => simp [setBindersNNF, nnfLen]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [setBindersNNF, nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [setBindersNNF, nnfLen]; omega

/-! ## Part 2: Capture-Avoiding Fresh-Binder α-Normalizer (`alphaNormNNF`) -/

/-- Capture-avoiding fresh-binder α-normalizer threading monotonic fresh numeric & set counters.
    Free variables are mapped by `nMap` / `sMap` (initially `id`), while every bound quantifier
    receives a globally fresh unique ID strictly exceeding all variables in `φ` and all prior
    binders. -/
def alphaNormAux (nMap sMap : Nat → Nat) (nextN nextS : Nat) : NNFForm → NNFForm × Nat × Nat
  | .eq t1 t2 => (.eq (renameTerm nMap t1) (renameTerm nMap t2), nextN, nextS)
  | .neq t1 t2 => (.neq (renameTerm nMap t1) (renameTerm nMap t2), nextN, nextS)
  | .mem t X => (.mem (renameTerm nMap t) (sMap X), nextN, nextS)
  | .nmem t X => (.nmem (renameTerm nMap t) (sMap X), nextN, nextS)
  | .and f1 f2 =>
    let r1 := alphaNormAux nMap sMap nextN nextS f1
    let r2 := alphaNormAux nMap sMap r1.2.1 r1.2.2 f2
    (.and r1.1 r2.1, r2.2.1, r2.2.2)
  | .or f1 f2 =>
    let r1 := alphaNormAux nMap sMap nextN nextS f1
    let r2 := alphaNormAux nMap sMap r1.2.1 r1.2.2 f2
    (.or r1.1 r2.1, r2.2.1, r2.2.2)
  | .all x f =>
    let r := alphaNormAux (updateNum nMap x nextN) sMap (nextN + 1) nextS f
    (.all nextN r.1, r.2.1, r.2.2)
  | .ex x f =>
    let r := alphaNormAux (updateNum nMap x nextN) sMap (nextN + 1) nextS f
    (.ex nextN r.1, r.2.1, r.2.2)
  | .allSet X f =>
    let r := alphaNormAux nMap (updateNum sMap X nextS) nextN (nextS + 1) f
    (.allSet nextS r.1, r.2.1, r.2.2)
  | .exSet X f =>
    let r := alphaNormAux nMap (updateNum sMap X nextS) nextN (nextS + 1) f
    (.exSet nextS r.1, r.2.1, r.2.2)

/-- Top-level capture-avoiding α-normalizer on `NNFForm` starting fresh binders strictly above
    every numeric and set variable occurring in `φ`. -/
def alphaNormNNF (φ : NNFForm) : NNFForm :=
  (alphaNormAux id id (maxNumVarNNF φ + 1) (maxSetVarNNF φ + 1) φ).1

/-- No-op-when-clean wrapper: leaves already shadowing-free formulas completely untouched (exact
    identity on `nnfLen` and AST), and applies `alphaNormNNF` whenever shadowing is present. -/
def alphaNormIfShadowed (φ : NNFForm) : NNFForm :=
  if noShadowingNNF [] [] φ then φ else alphaNormNNF φ

/-- Sequent-level α-normalizer for one-sided Tait sequents. -/
def alphaNormSeq (Γ : List NNFForm) : List NNFForm :=
  Γ.map alphaNormNNF

/-! ## Part 3: Core Protocol C Guarantees (`noShadowing`, Semantics, Cut-Consistency, Size Bounds) -/

/-- Exact counter-advance invariant of `alphaNormAux`. -/
theorem alphaNormAux_counters (nMap sMap : Nat → Nat) (nextN nextS : Nat) (φ : NNFForm) :
    (alphaNormAux nMap sMap nextN nextS φ).2.1 = nextN + numBindersNNF φ ∧
    (alphaNormAux nMap sMap nextN nextS φ).2.2 = nextS + setBindersNNF φ := by
  induction φ generalizing nMap sMap nextN nextS with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => simp [alphaNormAux, numBindersNNF, setBindersNNF]
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp only [alphaNormAux, numBindersNNF, setBindersNNF]
    have h1 := ih1 nMap sMap nextN nextS
    have h2 := ih2 nMap sMap (alphaNormAux nMap sMap nextN nextS f1).2.1
                             (alphaNormAux nMap sMap nextN nextS f1).2.2
    rw [h2.1, h2.2, h1.1, h1.2]
    exact ⟨by omega, by omega⟩
  | all x f ih | ex x f ih =>
    simp only [alphaNormAux, numBindersNNF, setBindersNNF]
    have h := ih (updateNum nMap x nextN) sMap (nextN + 1) nextS
    exact ⟨by omega, by omega⟩
  | allSet X f ih | exSet X f ih =>
    simp only [alphaNormAux, numBindersNNF, setBindersNNF]
    have h := ih nMap (updateNum sMap X nextS) nextN (nextS + 1)
    exact ⟨by omega, by omega⟩

/-- **Guarantee 1 (`alphaNormNNF_noShadowing`):**
    `alphaNormAux` ALWAYS produces a formula satisfying `noShadowingNNF` whenever all active
    scope binders lie strictly below the fresh counters `(nextN, nextS)`. -/
theorem alphaNormAux_noShadowing (nMap sMap : Nat → Nat) (nextN nextS : Nat)
    (numScope setScope : List Nat) (φ : NNFForm)
    (hns : ∀ v ∈ numScope, v < nextN)
    (hss : ∀ V ∈ setScope, V < nextS) :
    noShadowingNNF numScope setScope (alphaNormAux nMap sMap nextN nextS φ).1 = true := by
  induction φ generalizing nMap sMap nextN nextS numScope setScope with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp only [alphaNormAux, noShadowingNNF, Bool.and_eq_true]
    have hc1 := alphaNormAux_counters nMap sMap nextN nextS f1
    refine ⟨ih1 nMap sMap nextN nextS numScope setScope hns hss,
            ih2 nMap sMap _ _ numScope setScope
              (fun v hv => by have := hns v hv; omega)
              (fun V hV => by have := hss V hV; omega)⟩
  | all x f ih | ex x f ih =>
    simp only [alphaNormAux, noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · intro hmem
      have hlt := hns nextN hmem
      omega
    · apply ih (updateNum nMap x nextN) sMap (nextN + 1) nextS (nextN :: numScope) setScope
      · intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | htail
        · omega
        · have := hns v htail; omega
      · exact hss
  | allSet X f ih | exSet X f ih =>
    simp only [alphaNormAux, noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · intro hmem
      have hlt := hss nextS hmem
      omega
    · apply ih nMap (updateNum sMap X nextS) nextN (nextS + 1) numScope (nextS :: setScope)
      · exact hns
      · intro V hV
        simp only [List.mem_cons] at hV
        rcases hV with rfl | htail
        · omega
        · have := hss V htail; omega

/-- Every NNF formula normalized by `alphaNormNNF` satisfies `noShadowingNNF [] [] = true`! -/
theorem alphaNormNNF_noShadowing (φ : NNFForm) :
    noShadowingNNF [] [] (alphaNormNNF φ) = true :=
  alphaNormAux_noShadowing id id (maxNumVarNNF φ + 1) (maxSetVarNNF φ + 1) [] [] φ
    (fun _ h => by cases h) (fun _ h => by cases h)

/-- **Guarantee 2 (`alphaNormNNF_holds_iff`):**
    Exact standard-model semantic preservation in `(ℕ, 𝒫(ℕ))` under EVERY environment `env`. -/
theorem alphaNormAux_holds_iff (φ : NNFForm) :
    ∀ (nMap sMap : Nat → Nat) (nextN nextS : Nat) (env1 env2 : Env),
      (∀ v ∈ freeVarsNNF φ, env1.1 (nMap v) = env2.1 v ∧ nMap v < nextN) →
      (∀ V ∈ freeSetVarsNNF φ, env1.2 (sMap V) = env2.2 V ∧ sMap V < nextS) →
      (holdsNNF env1 (alphaNormAux nMap sMap nextN nextS φ).1 ↔ holdsNNF env2 φ) := by
  induction φ with
  | eq t1 t2 =>
    intro nMap sMap nextN nextS env1 env2 hn _
    simp only [alphaNormAux, holdsNNF]
    rw [evalTerm_renameTerm (fun v hv => (hn v (List.mem_append_left _ hv)).1),
        evalTerm_renameTerm (fun v hv => (hn v (List.mem_append_right _ hv)).1)]
  | neq t1 t2 =>
    intro nMap sMap nextN nextS env1 env2 hn _
    simp only [alphaNormAux, holdsNNF]
    rw [evalTerm_renameTerm (fun v hv => (hn v (List.mem_append_left _ hv)).1),
        evalTerm_renameTerm (fun v hv => (hn v (List.mem_append_right _ hv)).1)]
  | mem t X =>
    intro nMap sMap nextN nextS env1 env2 hn hs
    simp only [alphaNormAux, holdsNNF]
    rw [evalTerm_renameTerm (fun v hv => (hn v hv).1),
        (hs X (List.mem_singleton.mpr rfl)).1]
  | nmem t X =>
    intro nMap sMap nextN nextS env1 env2 hn hs
    simp only [alphaNormAux, holdsNNF]
    rw [evalTerm_renameTerm (fun v hv => (hn v hv).1),
        (hs X (List.mem_singleton.mpr rfl)).1]
  | and f1 f2 ih1 ih2 =>
    intro nMap sMap nextN nextS env1 env2 hn hs
    simp only [alphaNormAux, holdsNNF]
    have hc1 := alphaNormAux_counters nMap sMap nextN nextS f1
    have h1 := ih1 nMap sMap nextN nextS env1 env2
      (fun v hv => hn v (List.mem_append_left _ hv))
      (fun V hV => hs V (List.mem_append_left _ hV))
    have h2 := ih2 nMap sMap
      (alphaNormAux nMap sMap nextN nextS f1).2.1
      (alphaNormAux nMap sMap nextN nextS f1).2.2 env1 env2
      (fun v hv => let h := hn v (List.mem_append_right _ hv); ⟨h.1, by omega⟩)
      (fun V hV => let h := hs V (List.mem_append_right _ hV); ⟨h.1, by omega⟩)
    exact and_congr h1 h2
  | or f1 f2 ih1 ih2 =>
    intro nMap sMap nextN nextS env1 env2 hn hs
    simp only [alphaNormAux, holdsNNF]
    have hc1 := alphaNormAux_counters nMap sMap nextN nextS f1
    have h1 := ih1 nMap sMap nextN nextS env1 env2
      (fun v hv => hn v (List.mem_append_left _ hv))
      (fun V hV => hs V (List.mem_append_left _ hV))
    have h2 := ih2 nMap sMap
      (alphaNormAux nMap sMap nextN nextS f1).2.1
      (alphaNormAux nMap sMap nextN nextS f1).2.2 env1 env2
      (fun v hv => let h := hn v (List.mem_append_right _ hv); ⟨h.1, by omega⟩)
      (fun V hV => let h := hs V (List.mem_append_right _ hV); ⟨h.1, by omega⟩)
    exact or_congr h1 h2
  | all x f ih =>
    intro nMap sMap nextN nextS env1 env2 hn hs
    simp only [alphaNormAux, holdsNNF]
    constructor <;> intro hall n
    · exact (ih (updateNum nMap x nextN) sMap (nextN + 1) nextS
        (envUpdateNum env1 nextN n) (envUpdateNum env2 x n)
        (fun v hv => by
          by_cases hvx : v = x
          · subst hvx
            simp only [updateNum, envUpdateNum, ↓reduceIte]
            exact ⟨trivial, by omega⟩
          · have hmem : v ∈ freeVarsNNF (.all x f) := by
              simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
              exact ⟨hv, hvx⟩
            have h := hn v hmem
            have hne : nMap v ≠ nextN := by omega
            simp only [updateNum, envUpdateNum, hvx, hne, ↓reduceIte]
            exact ⟨h.1, by omega⟩)
        (fun V hV => hs V hV)).mp (hall n)
    · exact (ih (updateNum nMap x nextN) sMap (nextN + 1) nextS
        (envUpdateNum env1 nextN n) (envUpdateNum env2 x n)
        (fun v hv => by
          by_cases hvx : v = x
          · subst hvx
            simp only [updateNum, envUpdateNum, ↓reduceIte]
            exact ⟨trivial, by omega⟩
          · have hmem : v ∈ freeVarsNNF (.all x f) := by
              simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
              exact ⟨hv, hvx⟩
            have h := hn v hmem
            have hne : nMap v ≠ nextN := by omega
            simp only [updateNum, envUpdateNum, hvx, hne, ↓reduceIte]
            exact ⟨h.1, by omega⟩)
        (fun V hV => hs V hV)).mpr (hall n)
  | ex x f ih =>
    intro nMap sMap nextN nextS env1 env2 hn hs
    simp only [alphaNormAux, holdsNNF]
    constructor <;> rintro ⟨n, hbody⟩
    · refine ⟨n, (ih (updateNum nMap x nextN) sMap (nextN + 1) nextS
        (envUpdateNum env1 nextN n) (envUpdateNum env2 x n)
        (fun v hv => by
          by_cases hvx : v = x
          · subst hvx
            simp only [updateNum, envUpdateNum, ↓reduceIte]
            exact ⟨trivial, by omega⟩
          · have hmem : v ∈ freeVarsNNF (.ex x f) := by
              simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
              exact ⟨hv, hvx⟩
            have h := hn v hmem
            have hne : nMap v ≠ nextN := by omega
            simp only [updateNum, envUpdateNum, hvx, hne, ↓reduceIte]
            exact ⟨h.1, by omega⟩)
        (fun V hV => hs V hV)).mp hbody⟩
    · refine ⟨n, (ih (updateNum nMap x nextN) sMap (nextN + 1) nextS
        (envUpdateNum env1 nextN n) (envUpdateNum env2 x n)
        (fun v hv => by
          by_cases hvx : v = x
          · subst hvx
            simp only [updateNum, envUpdateNum, ↓reduceIte]
            exact ⟨trivial, by omega⟩
          · have hmem : v ∈ freeVarsNNF (.ex x f) := by
              simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
              exact ⟨hv, hvx⟩
            have h := hn v hmem
            have hne : nMap v ≠ nextN := by omega
            simp only [updateNum, envUpdateNum, hvx, hne, ↓reduceIte]
            exact ⟨h.1, by omega⟩)
        (fun V hV => hs V hV)).mpr hbody⟩
  | allSet X f ih =>
    intro nMap sMap nextN nextS env1 env2 hn hs
    simp only [alphaNormAux, holdsNNF]
    constructor <;> intro hall S
    · exact (ih nMap (updateNum sMap X nextS) nextN (nextS + 1)
        (envUpdateSet env1 nextS S) (envUpdateSet env2 X S)
        (fun v hv => hn v hv)
        (fun V hV => by
          by_cases hVX : V = X
          · subst hVX
            simp only [updateNum, updateSet, envUpdateSet, ↓reduceIte]
            exact ⟨trivial, by omega⟩
          · have hmem : V ∈ freeSetVarsNNF (.allSet X f) := by
              simp only [freeSetVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
              exact ⟨hV, hVX⟩
            have h := hs V hmem
            have hne : sMap V ≠ nextS := by omega
            simp only [updateNum, updateSet, envUpdateSet, hVX, hne, ↓reduceIte]
            exact ⟨h.1, by omega⟩)).mp (hall S)
    · exact (ih nMap (updateNum sMap X nextS) nextN (nextS + 1)
        (envUpdateSet env1 nextS S) (envUpdateSet env2 X S)
        (fun v hv => hn v hv)
        (fun V hV => by
          by_cases hVX : V = X
          · subst hVX
            simp only [updateNum, updateSet, envUpdateSet, ↓reduceIte]
            exact ⟨trivial, by omega⟩
          · have hmem : V ∈ freeSetVarsNNF (.allSet X f) := by
              simp only [freeSetVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
              exact ⟨hV, hVX⟩
            have h := hs V hmem
            have hne : sMap V ≠ nextS := by omega
            simp only [updateNum, updateSet, envUpdateSet, hVX, hne, ↓reduceIte]
            exact ⟨h.1, by omega⟩)).mpr (hall S)
  | exSet X f ih =>
    intro nMap sMap nextN nextS env1 env2 hn hs
    simp only [alphaNormAux, holdsNNF]
    constructor <;> rintro ⟨S, hbody⟩
    · refine ⟨S, (ih nMap (updateNum sMap X nextS) nextN (nextS + 1)
        (envUpdateSet env1 nextS S) (envUpdateSet env2 X S)
        (fun v hv => hn v hv)
        (fun V hV => by
          by_cases hVX : V = X
          · subst hVX
            simp only [updateNum, updateSet, envUpdateSet, ↓reduceIte]
            exact ⟨trivial, by omega⟩
          · have hmem : V ∈ freeSetVarsNNF (.exSet X f) := by
              simp only [freeSetVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
              exact ⟨hV, hVX⟩
            have h := hs V hmem
            have hne : sMap V ≠ nextS := by omega
            simp only [updateNum, updateSet, envUpdateSet, hVX, hne, ↓reduceIte]
            exact ⟨h.1, by omega⟩)).mp hbody⟩
    · refine ⟨S, (ih nMap (updateNum sMap X nextS) nextN (nextS + 1)
        (envUpdateSet env1 nextS S) (envUpdateSet env2 X S)
        (fun v hv => hn v hv)
        (fun V hV => by
          by_cases hVX : V = X
          · subst hVX
            simp only [updateNum, updateSet, envUpdateSet, ↓reduceIte]
            exact ⟨trivial, by omega⟩
          · have hmem : V ∈ freeSetVarsNNF (.exSet X f) := by
              simp only [freeSetVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
              exact ⟨hV, hVX⟩
            have h := hs V hmem
            have hne : sMap V ≠ nextS := by omega
            simp only [updateNum, updateSet, envUpdateSet, hVX, hne, ↓reduceIte]
            exact ⟨h.1, by omega⟩)).mpr hbody⟩

/-- Exact standard-model semantic equivalence for `alphaNormNNF`. -/
theorem alphaNormNNF_holds_iff (env : Env) (φ : NNFForm) :
    holdsNNF env (alphaNormNNF φ) ↔ holdsNNF env φ :=
  alphaNormAux_holds_iff φ id id (maxNumVarNNF φ + 1) (maxSetVarNNF φ + 1) env env
    (fun _ hv => ⟨rfl, Nat.lt_succ_of_le (freeVarsNNF_le_maxNumVarNNF hv)⟩)
    (fun _ hV => ⟨rfl, Nat.lt_succ_of_le (freeSetVarsNNF_le_maxSetVarNNF hV)⟩)

/-- **Guarantee 3 (`alphaNormNNF_dualNNF` — 100% Cut Consistency Across Polarities):**
    `alphaNormAux` commutes identically with `dualNNF` on both the normalized formula AND
    both fresh variable counters! -/
theorem alphaNormAux_dualNNF (nMap sMap : Nat → Nat) (nextN nextS : Nat) (φ : NNFForm) :
    let r := alphaNormAux nMap sMap nextN nextS φ
    alphaNormAux nMap sMap nextN nextS (dualNNF φ) = (dualNNF r.1, r.2.1, r.2.2) := by
  induction φ generalizing nMap sMap nextN nextS with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp only [dualNNF, alphaNormAux]
    rw [ih1 nMap sMap nextN nextS]
    simp only [ih2 nMap sMap (alphaNormAux nMap sMap nextN nextS f1).2.1
                             (alphaNormAux nMap sMap nextN nextS f1).2.2]
  | all x f ih | ex x f ih =>
    simp only [dualNNF, alphaNormAux]
    rw [ih (updateNum nMap x nextN) sMap (nextN + 1) nextS]
  | allSet X f ih | exSet X f ih =>
    simp only [dualNNF, alphaNormAux]
    rw [ih nMap (updateNum sMap X nextS) nextN (nextS + 1)]

/-- `alphaNormNNF` commutes identically with `dualNNF`! -/
theorem alphaNormNNF_dualNNF (φ : NNFForm) :
    alphaNormNNF (dualNNF φ) = dualNNF (alphaNormNNF φ) := by
  unfold alphaNormNNF
  rw [maxNumVarNNF_dualNNF, maxSetVarNNF_dualNNF]
  have h := alphaNormAux_dualNNF id id (maxNumVarNNF φ + 1) (maxSetVarNNF φ + 1) φ
  exact congrArg Prod.fst h

theorem alphaNormNNF_dual_noShadowing (φ : NNFForm) :
    noShadowingNNF [] [] (alphaNormNNF (dualNNF φ)) = true :=
  alphaNormNNF_noShadowing (dualNNF φ)

/-- **Guarantee 4a (`alphaNormNNF_astSize_eq` — Exact 1-to-1 Structural AST Size Preservation):** -/
theorem alphaNormAux_astSize_eq (nMap sMap : Nat → Nat) (nextN nextS : Nat) (φ : NNFForm) :
    nnfAstSize (alphaNormAux nMap sMap nextN nextS φ).1 = nnfAstSize φ := by
  induction φ generalizing nMap sMap nextN nextS with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ =>
    simp [alphaNormAux, nnfAstSize, termAstSize_renameTerm]
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp [alphaNormAux, nnfAstSize, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
    simp [alphaNormAux, nnfAstSize, ih]

theorem alphaNormNNF_astSize_eq (φ : NNFForm) :
    nnfAstSize (alphaNormNNF φ) = nnfAstSize φ :=
  alphaNormAux_astSize_eq id id (maxNumVarNNF φ + 1) (maxSetVarNNF φ + 1) φ

/-- Exact arithmeticity preservation (`ACA₀` comprehension safety!). -/
theorem alphaNormAux_isArithmetic (nMap sMap : Nat → Nat) (nextN nextS : Nat) (φ : NNFForm) :
    isArithmeticNNF (alphaNormAux nMap sMap nextN nextS φ).1 = isArithmeticNNF φ := by
  induction φ generalizing nMap sMap nextN nextS with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [alphaNormAux, isArithmeticNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [alphaNormAux, isArithmeticNNF, ih]

theorem alphaNormNNF_isArithmetic (φ : NNFForm) :
    isArithmeticNNF (alphaNormNNF φ) = isArithmeticNNF φ :=
  alphaNormAux_isArithmetic id id (maxNumVarNNF φ + 1) (maxSetVarNNF φ + 1) φ

/-- **Guarantee 4b (`alphaNormNNF_nnfLen_le` — Exact Quadratic Canonical ASCII Length Bound):**
    Because canonical ASCII `nnfLen` encodes variable `k` in unary (`k + 2`), fresh binder IDs
    lie in `≤ 2 * nnfLen φ`, yielding `nnfLen (alphaNormNNF φ) ≤ (2 * nnfLen φ + 3) * nnfLen φ`
    (ZERO exponential blowup!). -/
private theorem termLen_renameTerm_le {nMap : Nat → Nat} {B : Nat} {t : Term}
    (hB : ∀ v ∈ termVars t, nMap v ≤ B) :
    termLen (renameTerm nMap t) ≤ (B + 2) * termLen t := by
  induction t with
  | zero => simp [renameTerm, termLen]
  | var x =>
    have hx := hB x (List.mem_singleton.mpr rfl)
    simp only [renameTerm, termLen]
    have hmul : (B + 2) * 1 ≤ (B + 2) * (x + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  | succ t ih =>
    have h1 := ih hB
    simp only [renameTerm, termLen]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | add t1 t2 ih1 ih2 | mul t1 t2 ih1 ih2 =>
    have h1 := ih1 (fun v hv => hB v (List.mem_append_left _ hv))
    have h2 := ih2 (fun v hv => hB v (List.mem_append_right _ hv))
    simp only [renameTerm, termLen]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

private theorem alphaNormAux_nnfLen_le (B : Nat) (φ : NNFForm) :
    ∀ (nMap sMap : Nat → Nat) (nextN nextS : Nat),
      (∀ v ∈ freeVarsNNF φ, nMap v ≤ B) →
      (∀ V ∈ freeSetVarsNNF φ, sMap V ≤ B) →
      nextN + numBindersNNF φ ≤ B + 1 →
      nextS + setBindersNNF φ ≤ B + 1 →
      nnfLen (alphaNormAux nMap sMap nextN nextS φ).1 ≤ (B + 3) * nnfLen φ := by
  induction φ with
  | eq t1 t2 =>
    intro nMap sMap _ _ hn _ _ _
    have h1 := termLen_renameTerm_le (B := B) (fun v hv => hn v (List.mem_append_left _ hv))
    have h2 := termLen_renameTerm_le (B := B) (fun v hv => hn v (List.mem_append_right _ hv))
    simp only [alphaNormAux, nnfLen]
    have h3 : (B + 2) * termLen t1 ≤ (B + 3) * termLen t1 := Nat.mul_le_mul_right _ (by omega)
    have h4 : (B + 2) * termLen t2 ≤ (B + 3) * termLen t2 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  | neq t1 t2 =>
    intro nMap sMap _ _ hn _ _ _
    have h1 := termLen_renameTerm_le (B := B) (fun v hv => hn v (List.mem_append_left _ hv))
    have h2 := termLen_renameTerm_le (B := B) (fun v hv => hn v (List.mem_append_right _ hv))
    simp only [alphaNormAux, nnfLen]
    have h3 : (B + 2) * termLen t1 ≤ (B + 3) * termLen t1 := Nat.mul_le_mul_right _ (by omega)
    have h4 : (B + 2) * termLen t2 ≤ (B + 3) * termLen t2 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_add, Nat.mul_add]
    omega
  | mem t X =>
    intro nMap sMap _ _ hn hs _ _
    have h1 := termLen_renameTerm_le (B := B) hn
    have hX := hs X (List.mem_singleton.mpr rfl)
    simp only [alphaNormAux, nnfLen]
    have h3 : (B + 2) * termLen t ≤ (B + 3) * termLen t := Nat.mul_le_mul_right _ (by omega)
    have h4 : (B + 3) * 1 ≤ (B + 3) * (X + 2) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  | nmem t X =>
    intro nMap sMap _ _ hn hs _ _
    have h1 := termLen_renameTerm_le (B := B) hn
    have hX := hs X (List.mem_singleton.mpr rfl)
    simp only [alphaNormAux, nnfLen]
    have h3 : (B + 2) * termLen t ≤ (B + 3) * termLen t := Nat.mul_le_mul_right _ (by omega)
    have h4 : (B + 3) * 1 ≤ (B + 3) * (X + 2) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_add]
    omega
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    intro nMap sMap nextN nextS hn hs hN hS
    simp only [alphaNormAux, nnfLen, numBindersNNF, setBindersNNF] at hN hS ⊢
    have hc1 := alphaNormAux_counters nMap sMap nextN nextS f1
    have h1 := ih1 nMap sMap nextN nextS
      (fun v hv => hn v (List.mem_append_left _ hv))
      (fun V hV => hs V (List.mem_append_left _ hV)) (by omega) (by omega)
    have h2 := ih2 nMap sMap
      (alphaNormAux nMap sMap nextN nextS f1).2.1
      (alphaNormAux nMap sMap nextN nextS f1).2.2
      (fun v hv => hn v (List.mem_append_right _ hv))
      (fun V hV => hs V (List.mem_append_right _ hV)) (by omega) (by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  | all x f ih | ex x f ih =>
    intro nMap sMap nextN nextS hn hs hN hS
    simp only [alphaNormAux, nnfLen, numBindersNNF, setBindersNNF] at hN hS ⊢
    have h1 := ih (updateNum nMap x nextN) sMap (nextN + 1) nextS
      (fun v hv => by
        by_cases hvx : v = x
        · subst hvx; simp only [updateNum, ↓reduceIte]; omega
        · simp only [updateNum, hvx, ↓reduceIte]
          apply hn v; simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨hv, hvx⟩)
      hs (by omega) hS
    have hbind : (B + 3) * 1 ≤ (B + 3) * (1 + (x + 2)) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add]
    omega
  | allSet X f ih | exSet X f ih =>
    intro nMap sMap nextN nextS hn hs hN hS
    simp only [alphaNormAux, nnfLen, numBindersNNF, setBindersNNF] at hN hS ⊢
    have h1 := ih nMap (updateNum sMap X nextS) nextN (nextS + 1)
      hn
      (fun V hV => by
        by_cases hVX : V = X
        · subst hVX; simp only [updateNum, ↓reduceIte]; omega
        · simp only [updateNum, hVX, ↓reduceIte]
          apply hs V; simp only [freeSetVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨hV, hVX⟩)
      hN (by omega)
    have hbind : (B + 3) * 1 ≤ (B + 3) * (1 + (X + 2)) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add]
    omega

theorem alphaNormNNF_nnfLen_le (φ : NNFForm) :
    nnfLen (alphaNormNNF φ) ≤ (2 * nnfLen φ + 3) * nnfLen φ := by
  have h1 := maxNumVarNNF_le_nnfLen φ
  have h2 := maxSetVarNNF_le_nnfLen φ
  have h3 := numBindersNNF_le_nnfLen φ
  have h4 := setBindersNNF_le_nnfLen φ
  exact alphaNormAux_nnfLen_le (2 * nnfLen φ) φ id id (maxNumVarNNF φ + 1) (maxSetVarNNF φ + 1)
    (fun v hv => by have := freeVarsNNF_le_maxNumVarNNF hv; dsimp only [id]; omega)
    (fun V hV => by have := freeSetVarsNNF_le_maxSetVarNNF hV; dsimp only [id]; omega)
    (by omega) (by omega)

/-! ## Part 4: No-Op-When-Clean Wrapper (`alphaNormIfShadowed`) & Sequent-Level Lifting -/

theorem alphaNormIfShadowed_noShadowing (φ : NNFForm) :
    noShadowingNNF [] [] (alphaNormIfShadowed φ) = true := by
  unfold alphaNormIfShadowed
  cases h : noShadowingNNF [] [] φ with
  | true => simpa using h
  | false => exact alphaNormNNF_noShadowing φ

theorem alphaNormIfShadowed_holds_iff (env : Env) (φ : NNFForm) :
    holdsNNF env (alphaNormIfShadowed φ) ↔ holdsNNF env φ := by
  unfold alphaNormIfShadowed
  cases noShadowingNNF [] [] φ with
  | true => exact Iff.rfl
  | false => exact alphaNormNNF_holds_iff env φ

theorem alphaNormIfShadowed_dualNNF (φ : NNFForm) :
    alphaNormIfShadowed (dualNNF φ) = dualNNF (alphaNormIfShadowed φ) := by
  unfold alphaNormIfShadowed
  rw [noShadowingNNF_dualNNF]
  cases noShadowingNNF [] [] φ with
  | true => rfl
  | false => exact alphaNormNNF_dualNNF φ

theorem alphaNormIfShadowed_eq_self_of_noShadow {φ : NNFForm}
    (h : noShadowingNNF [] [] φ = true) :
    alphaNormIfShadowed φ = φ := by
  simp [alphaNormIfShadowed, h]

theorem alphaNormIfShadowed_idempotent (φ : NNFForm) :
    alphaNormIfShadowed (alphaNormIfShadowed φ) = alphaNormIfShadowed φ :=
  alphaNormIfShadowed_eq_self_of_noShadow (alphaNormIfShadowed_noShadowing φ)

theorem alphaNormIfShadowed_nnfLen_eq_of_noShadow {φ : NNFForm}
    (h : noShadowingNNF [] [] φ = true) :
    nnfLen (alphaNormIfShadowed φ) = nnfLen φ := by
  rw [alphaNormIfShadowed_eq_self_of_noShadow h]

theorem alphaNormIfShadowed_astSize_eq (φ : NNFForm) :
    nnfAstSize (alphaNormIfShadowed φ) = nnfAstSize φ := by
  unfold alphaNormIfShadowed
  cases noShadowingNNF [] [] φ with
  | true => rfl
  | false => exact alphaNormNNF_astSize_eq φ

theorem alphaNormSeq_noShadowSeq (Γ : List NNFForm) : noShadowSeq (alphaNormSeq Γ) := by
  intro f hf
  rcases List.mem_map.mp hf with ⟨g, _, rfl⟩
  exact alphaNormNNF_noShadowing g

theorem alphaNormSeq_holdsSequent_iff (env : Env) (Γ : List NNFForm) :
    holdsSequent env (alphaNormSeq Γ) ↔ holdsSequent env Γ := by
  constructor
  · rintro ⟨f, hf, hhold⟩
    rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
    exact ⟨g, hg, (alphaNormNNF_holds_iff env g).mp hhold⟩
  · rintro ⟨g, hg, hhold⟩
    exact ⟨alphaNormNNF g, List.mem_map_of_mem hg, (alphaNormNNF_holds_iff env g).mpr hhold⟩

/-! ## Part 5: Concrete `F-SHADOW-01` Phase-16 `P2` Regression Test (`v2733` & Set Shadowing) -/

/-- Exact reproduction of the `F-SHADOW-01` shadowing pattern: numeric variable `2733` bound
    existentially inside a universal binder of `2733`, plus nested set-variable shadowing on `V5`. -/
def shadowedP2Example : NNFForm :=
  .all 2733 (.or (.neq (.var 2733) .zero)
    (.allSet 5 (.and (.mem (.var 2733) 5)
      (.ex 2733 (.exSet 5 (.and (.eq (.var 2733) (.succ .zero)) (.mem (.var 2733) 5)))))))

/-- Concrete kernel verification of `F-SHADOW-01` elimination, cut-consistency, and exact AST size:
    - BEFORE normalization: `noShadowingNNF [] [] shadowedP2Example = false`
    - AFTER normalization: `noShadowingNNF [] [] (alphaNormNNF shadowedP2Example) = true`
    - DUAL AFTER normalization: `noShadowingNNF [] [] (alphaNormNNF (dualNNF shadowedP2Example)) = true`
    - CUT-CONSISTENCY: `alphaNormNNF (dualNNF shadowedP2Example) = dualNNF (alphaNormNNF shadowedP2Example)`
    - ZERO AST BLOWUP: `nnfAstSize (alphaNormNNF shadowedP2Example) = nnfAstSize shadowedP2Example` -/
theorem f_shadow_01_regression_verified :
    noShadowingNNF [] [] shadowedP2Example = false ∧
    noShadowingNNF [] [] (alphaNormNNF shadowedP2Example) = true ∧
    noShadowingNNF [] [] (alphaNormNNF (dualNNF shadowedP2Example)) = true ∧
    alphaNormNNF (dualNNF shadowedP2Example) = dualNNF (alphaNormNNF shadowedP2Example) ∧
    nnfAstSize (alphaNormNNF shadowedP2Example) = nnfAstSize shadowedP2Example := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end ProtocolC.AlphaNormalizationNoShadow
