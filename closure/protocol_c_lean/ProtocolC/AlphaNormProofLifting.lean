/-
  Protocol C — Agent PC-ALPHA-PROOF (`F-SHADOW-01` Proof-Lifting Kit):
  Structural α-Equivalence, Canonical Deterministic α-Normalization, Substitution
  Commutation, and `RWProof` + `checkDomain` Proof-Lifting for `TargetCalculus`.

  Extends `ProtocolC.AlphaNormalizationNoShadow` with:
  1. Decidable De Bruijn erasure (`toDeBruijnNNF`) and structural α-equivalence
     (`AlphaEquiv`), proved to preserve AST size, exact free variable lists, duality,
     and standard-model `(ℕ, 𝒫(ℕ))` semantics (`alphaEquiv_holdsNNF`),
  2. Canonical deterministic α-normalizer `canonAlphaNormNNF` (starting fresh binders above
     FREE variables only) satisfying exact canonical convergence across independent proof
     shards: `AlphaEquiv φ ψ → canonAlphaNormNNF φ = canonAlphaNormNNF ψ`, idempotence,
     exact `dualNNF` commutation, `noShadowingNNF [] [] = true`, exact `nnfAstSize`,
     `isArithmeticNNF`, and `(ℕ, 𝒫(ℕ))` semantic preservation,
  3. Capture-avoiding fresh-variable substitution commutation with `dualNNF`,
     `noShadowingNNF`, `nnfAstSize`, and `toDeBruijnNNF`,
  4. Constructive internal `RWProof` + `checkDomain` derivation of `[dualNNF φ, ψ]` for
     EVERY pair of shadowing-free α-equivalent NNF formulas (`rwProof_of_alphaEquiv`),
     yielding head/sequent α-conversion (`rwProof_alpha_convert_head`,
     `rwProof_alpha_convert_map`), bidirectional lifting between `Γ`, `alphaNormSeq Γ`,
     and `canonAlphaNormSeq Γ`, and zero-overhead cut-consistent gluing across
     α-equivalent cut formulas (`rwProof_cut_alpha_normalized`, `rwProof_cut_canonAlphaNorm`).

  Pure Lean 4 (`Init` + `ProtocolC.{TargetCalculus, AlphaNormalizationNoShadow}` ONLY —
  ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).
-/
import ProtocolC.TargetCalculus
import ProtocolC.AlphaNormalizationNoShadow

namespace ProtocolC.AlphaNormProofLifting

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow

/-! ## Part 1: De Bruijn Erasure & Decidable Structural α-Equivalence (`AlphaEquiv`) -/

/-- De Bruijn variable: either a bound index (`0` = innermost binder) or a free variable ID. -/
inductive DBVar where
  | bound (idx : Nat)
  | free (id : Nat)
  deriving DecidableEq, Repr

/-- De Bruijn erasure of a first-order arithmetic term. -/
inductive DBTerm where
  | zero
  | var (v : DBVar)
  | succ (t : DBTerm)
  | add (t1 t2 : DBTerm)
  | mul (t1 t2 : DBTerm)
  deriving DecidableEq, Repr

/-- De Bruijn erasure of a second-order NNF formula (binder names erased). -/
inductive DBForm where
  | eq (t1 t2 : DBTerm)
  | neq (t1 t2 : DBTerm)
  | mem (t : DBTerm) (X : DBVar)
  | nmem (t : DBTerm) (X : DBVar)
  | and (f1 f2 : DBForm)
  | or (f1 f2 : DBForm)
  | all (f : DBForm)
  | ex (f : DBForm)
  | allSet (f : DBForm)
  | exSet (f : DBForm)
  deriving DecidableEq, Repr

/-- Increment a bound De Bruijn index when stepping under one binder; leave free vars fixed. -/
def bumpDBVar : DBVar → DBVar
  | .bound k => .bound (k + 1)
  | .free z => .free z

theorem bumpDBVar_injective {u v : DBVar} (h : bumpDBVar u = bumpDBVar v) : u = v := by
  cases u <;> cases v <;> simp only [bumpDBVar] at h
  · cases h; rfl
  · cases h
  · cases h
  · cases h; rfl

theorem bumpDBVar_ne_bound_zero (u : DBVar) : bumpDBVar u ≠ .bound 0 := by
  cases u <;> simp [bumpDBVar]

/-- Look up variable `x` in an active binder stack (head = innermost binder). -/
def lookupDB : List Nat → Nat → DBVar
  | [], x => .free x
  | y :: rest, x => if x = y then .bound 0 else bumpDBVar (lookupDB rest x)

theorem lookupDB_cons_eq (y : Nat) (rest : List Nat) :
    lookupDB (y :: rest) y = .bound 0 := by
  simp [lookupDB]

theorem lookupDB_cons_ne {x y : Nat} (rest : List Nat) (h : x ≠ y) :
    lookupDB (y :: rest) x = bumpDBVar (lookupDB rest x) := by
  simp [lookupDB, h]

theorem lookupDB_eq_bound_zero_iff (y : Nat) (rest : List Nat) (x : Nat) :
    lookupDB (y :: rest) x = .bound 0 ↔ x = y := by
  by_cases h : x = y
  · subst h; simp [lookupDB]
  · simp [lookupDB, h, bumpDBVar_ne_bound_zero]

theorem lookupDB_cons_eq_cons_iff {x y a b : Nat} {ns1 ns2 : List Nat} :
    lookupDB (x :: ns1) a = lookupDB (y :: ns2) b ↔
      (a = x ∧ b = y) ∨ (a ≠ x ∧ b ≠ y ∧ lookupDB ns1 a = lookupDB ns2 b) := by
  by_cases ha : a = x <;> by_cases hb : b = y
  · subst ha; subst hb; simp [lookupDB]
  · subst ha
    simp only [lookupDB, ↓reduceIte, hb, false_and, true_and, false_or, ne_eq, not_true_eq_false]
    exact ⟨fun h => absurd h.symm (bumpDBVar_ne_bound_zero _), fun h => False.elim h⟩
  · subst hb
    simp only [lookupDB, ha, ↓reduceIte, ne_eq, not_true_eq_false, false_and, and_false, or_self]
    exact ⟨fun h => absurd h (bumpDBVar_ne_bound_zero _), fun h => False.elim h⟩
  · simp only [lookupDB, ha, hb, ↓reduceIte, false_and, false_or, ne_eq, not_false_eq_true,
      true_and]
    exact ⟨fun h => bumpDBVar_injective h, fun h => congrArg bumpDBVar h⟩

theorem lookupDB_free_of_not_mem {ns : List Nat} {x : Nat} (h : x ∉ ns) :
    lookupDB ns x = .free x := by
  induction ns with
  | nil => rfl
  | cons y rest ih =>
    have hxy : x ≠ y := fun heq => h (heq ▸ List.mem_cons_self)
    have hrest : x ∉ rest := fun hmem => h (List.mem_cons_of_mem y hmem)
    rw [lookupDB_cons_ne rest hxy, ih hrest]
    rfl

private theorem lookupDB_append_singleton_of_ne {ns : List Nat} {x v : Nat} (hne : v ≠ x) :
    lookupDB (ns ++ [x]) v = lookupDB ns v := by
  induction ns with
  | nil => simp [lookupDB, hne, bumpDBVar]
  | cons z zs ih =>
    simp only [List.cons_append, lookupDB]
    by_cases hvz : v = z
    · simp [hvz]
    · simp [hvz, ih]

theorem lookupDB_append_singleton_of_mem {ns : List Nat} {x v : Nat} (hx : x ∈ ns) :
    lookupDB (ns ++ [x]) v = lookupDB ns v := by
  induction ns with
  | nil => cases hx
  | cons y rest ih =>
    simp only [List.cons_append, lookupDB]
    by_cases hvy : v = y
    · simp [hvy]
    · simp only [hvy, ↓reduceIte]
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact congrArg bumpDBVar (lookupDB_append_singleton_of_ne hvy)
      · exact congrArg bumpDBVar (ih hrest)

/-- Erase numeric binder names from a term under `numScope`. -/
def toDeBruijnTerm (numScope : List Nat) : Term → DBTerm
  | .zero => .zero
  | .var x => .var (lookupDB numScope x)
  | .succ t => .succ (toDeBruijnTerm numScope t)
  | .add t1 t2 => .add (toDeBruijnTerm numScope t1) (toDeBruijnTerm numScope t2)
  | .mul t1 t2 => .mul (toDeBruijnTerm numScope t1) (toDeBruijnTerm numScope t2)

/-- Erase numeric and set binder names from an `NNFForm` under `(numScope, setScope)`. -/
def toDeBruijnNNF (numScope setScope : List Nat) : NNFForm → DBForm
  | .eq t1 t2 => .eq (toDeBruijnTerm numScope t1) (toDeBruijnTerm numScope t2)
  | .neq t1 t2 => .neq (toDeBruijnTerm numScope t1) (toDeBruijnTerm numScope t2)
  | .mem t X => .mem (toDeBruijnTerm numScope t) (lookupDB setScope X)
  | .nmem t X => .nmem (toDeBruijnTerm numScope t) (lookupDB setScope X)
  | .and f1 f2 => .and (toDeBruijnNNF numScope setScope f1) (toDeBruijnNNF numScope setScope f2)
  | .or f1 f2 => .or (toDeBruijnNNF numScope setScope f1) (toDeBruijnNNF numScope setScope f2)
  | .all x f => .all (toDeBruijnNNF (x :: numScope) setScope f)
  | .ex x f => .ex (toDeBruijnNNF (x :: numScope) setScope f)
  | .allSet X f => .allSet (toDeBruijnNNF numScope (X :: setScope) f)
  | .exSet X f => .exSet (toDeBruijnNNF numScope (X :: setScope) f)

/-- Dual of a De Bruijn NNF formula. -/
def dualDBForm : DBForm → DBForm
  | .eq t1 t2 => .neq t1 t2
  | .neq t1 t2 => .eq t1 t2
  | .mem t X => .nmem t X
  | .nmem t X => .mem t X
  | .and f1 f2 => .or (dualDBForm f1) (dualDBForm f2)
  | .or f1 f2 => .and (dualDBForm f1) (dualDBForm f2)
  | .all f => .ex (dualDBForm f)
  | .ex f => .all (dualDBForm f)
  | .allSet f => .exSet (dualDBForm f)
  | .exSet f => .allSet (dualDBForm f)

/-- Structural α-equivalence of two NNF formulas: identical De Bruijn erasures. -/
def AlphaEquiv (φ ψ : NNFForm) : Prop :=
  toDeBruijnNNF [] [] φ = toDeBruijnNNF [] [] ψ

instance : DecidableRel AlphaEquiv := fun φ ψ =>
  inferInstanceAs (Decidable (toDeBruijnNNF [] [] φ = toDeBruijnNNF [] [] ψ))

theorem alphaEquiv_refl (φ : NNFForm) : AlphaEquiv φ φ := rfl

theorem alphaEquiv_symm {φ ψ : NNFForm} (h : AlphaEquiv φ ψ) : AlphaEquiv ψ φ := h.symm

theorem alphaEquiv_trans {φ ψ χ : NNFForm} (h1 : AlphaEquiv φ ψ) (h2 : AlphaEquiv ψ χ) :
    AlphaEquiv φ χ := h1.trans h2

theorem toDeBruijnNNF_dualNNF (ns ss : List Nat) (φ : NNFForm) :
    toDeBruijnNNF ns ss (dualNNF φ) = dualDBForm (toDeBruijnNNF ns ss φ) := by
  induction φ generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, toDeBruijnNNF, dualDBForm, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
    simp [dualNNF, toDeBruijnNNF, dualDBForm, ih]

theorem alphaEquiv_dualNNF {φ ψ : NNFForm} (h : AlphaEquiv φ ψ) :
    AlphaEquiv (dualNNF φ) (dualNNF ψ) := by
  unfold AlphaEquiv at h ⊢
  rw [toDeBruijnNNF_dualNNF, toDeBruijnNNF_dualNNF, h]

/-- Structural AST size read directly off a `DBTerm` / `DBForm`. -/
def dbTermAstSize : DBTerm → Nat
  | .zero => 1
  | .var _ => 1
  | .succ t => 1 + dbTermAstSize t
  | .add t1 t2 => 1 + dbTermAstSize t1 + dbTermAstSize t2
  | .mul t1 t2 => 1 + dbTermAstSize t1 + dbTermAstSize t2

def dbFormAstSize : DBForm → Nat
  | .eq t1 t2 => 1 + dbTermAstSize t1 + dbTermAstSize t2
  | .neq t1 t2 => 1 + dbTermAstSize t1 + dbTermAstSize t2
  | .mem t _ => 1 + dbTermAstSize t
  | .nmem t _ => 1 + dbTermAstSize t
  | .and f1 f2 => 1 + dbFormAstSize f1 + dbFormAstSize f2
  | .or f1 f2 => 1 + dbFormAstSize f1 + dbFormAstSize f2
  | .all f => 1 + dbFormAstSize f
  | .ex f => 1 + dbFormAstSize f
  | .allSet f => 1 + dbFormAstSize f
  | .exSet f => 1 + dbFormAstSize f

theorem dbTermAstSize_toDeBruijn (ns : List Nat) (t : Term) :
    dbTermAstSize (toDeBruijnTerm ns t) = termAstSize t := by
  induction t with
  | zero | var _ => rfl
  | succ _ ih => simp [toDeBruijnTerm, dbTermAstSize, termAstSize, ih]
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
    simp [toDeBruijnTerm, dbTermAstSize, termAstSize, ih1, ih2]

theorem dbFormAstSize_toDeBruijn (ns ss : List Nat) (φ : NNFForm) :
    dbFormAstSize (toDeBruijnNNF ns ss φ) = nnfAstSize φ := by
  induction φ generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ =>
    simp [toDeBruijnNNF, dbFormAstSize, nnfAstSize, dbTermAstSize_toDeBruijn]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [toDeBruijnNNF, dbFormAstSize, nnfAstSize, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
    simp [toDeBruijnNNF, dbFormAstSize, nnfAstSize, ih]

theorem alphaEquiv_astSize {φ ψ : NNFForm} (h : AlphaEquiv φ ψ) :
    nnfAstSize φ = nnfAstSize ψ := by
  rw [← dbFormAstSize_toDeBruijn [] [] φ, ← dbFormAstSize_toDeBruijn [] [] ψ, h]

/-- Exact free numeric and set variable lists extracted directly from a De Bruijn erasure. -/
def dbFreeVarsVar : DBVar → List Nat
  | .free z => [z]
  | .bound _ => []

def dbFreeVarsTerm : DBTerm → List Nat
  | .zero => []
  | .var v => dbFreeVarsVar v
  | .succ t => dbFreeVarsTerm t
  | .add t1 t2 => dbFreeVarsTerm t1 ++ dbFreeVarsTerm t2
  | .mul t1 t2 => dbFreeVarsTerm t1 ++ dbFreeVarsTerm t2

def dbFreeNumVars : DBForm → List Nat
  | .eq t1 t2 => dbFreeVarsTerm t1 ++ dbFreeVarsTerm t2
  | .neq t1 t2 => dbFreeVarsTerm t1 ++ dbFreeVarsTerm t2
  | .mem t _ => dbFreeVarsTerm t
  | .nmem t _ => dbFreeVarsTerm t
  | .and f1 f2 => dbFreeNumVars f1 ++ dbFreeNumVars f2
  | .or f1 f2 => dbFreeNumVars f1 ++ dbFreeNumVars f2
  | .all f => dbFreeNumVars f
  | .ex f => dbFreeNumVars f
  | .allSet f => dbFreeNumVars f
  | .exSet f => dbFreeNumVars f

def dbFreeSetVars : DBForm → List Nat
  | .eq _ _ => []
  | .neq _ _ => []
  | .mem _ X => dbFreeVarsVar X
  | .nmem _ X => dbFreeVarsVar X
  | .and f1 f2 => dbFreeSetVars f1 ++ dbFreeSetVars f2
  | .or f1 f2 => dbFreeSetVars f1 ++ dbFreeSetVars f2
  | .all f => dbFreeSetVars f
  | .ex f => dbFreeSetVars f
  | .allSet f => dbFreeSetVars f
  | .exSet f => dbFreeSetVars f

private theorem dbFreeVarsVar_bump (v : DBVar) :
    dbFreeVarsVar (bumpDBVar v) = dbFreeVarsVar v := by
  cases v <;> rfl

private theorem dbFreeVars_lookupDB (ns : List Nat) (x : Nat) :
    dbFreeVarsVar (lookupDB ns x) = [x].filter (fun v => !(v ∈ ns)) := by
  induction ns with
  | nil => simp [lookupDB, dbFreeVarsVar]
  | cons y rest ih =>
    by_cases hxy : x = y
    · subst hxy; simp [lookupDB, dbFreeVarsVar]
    · simp only [lookupDB, hxy, ↓reduceIte, dbFreeVarsVar_bump, ih]
      simp [List.filter_cons, hxy]

theorem dbFreeVarsTerm_toDeBruijn (ns : List Nat) (t : Term) :
    dbFreeVarsTerm (toDeBruijnTerm ns t) = (termVars t).filter (fun v => !(v ∈ ns)) := by
  induction t with
  | zero => rfl
  | var x =>
    simp only [toDeBruijnTerm, dbFreeVarsTerm, termVars]
    exact dbFreeVars_lookupDB ns x
  | succ _ ih => exact ih
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
    simp only [toDeBruijnTerm, dbFreeVarsTerm, termVars, List.filter_append, ih1, ih2]

private theorem filter_not_mem_cons (xs : List Nat) (x : Nat) (ns : List Nat) :
    xs.filter (fun v => !(v ∈ x :: ns)) =
      (xs.filter (· != x)).filter (fun v => !(v ∈ ns)) := by
  rw [List.filter_filter]
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, ih]
    by_cases hax : a = x
    · subst hax; simp
    · by_cases hans : a ∈ ns <;> simp [hax, hans]

theorem dbFreeNumVars_toDeBruijn (ns ss : List Nat) (φ : NNFForm) :
    dbFreeNumVars (toDeBruijnNNF ns ss φ) = (freeVarsNNF φ).filter (fun v => !(v ∈ ns)) := by
  induction φ generalizing ns ss with
  | eq _ _ | neq _ _ =>
    simp only [toDeBruijnNNF, dbFreeNumVars, freeVarsNNF, List.filter_append,
      dbFreeVarsTerm_toDeBruijn]
  | mem _ _ | nmem _ _ =>
    simp only [toDeBruijnNNF, dbFreeNumVars, freeVarsNNF, dbFreeVarsTerm_toDeBruijn]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [toDeBruijnNNF, dbFreeNumVars, freeVarsNNF, List.filter_append, ih1, ih2]
  | all x f ih | ex x f ih =>
    simp only [toDeBruijnNNF, dbFreeNumVars, freeVarsNNF]
    rw [ih (x :: ns) ss, filter_not_mem_cons]
  | allSet _ _ ih | exSet _ _ ih => exact ih ns _

theorem dbFreeSetVars_toDeBruijn (ns ss : List Nat) (φ : NNFForm) :
    dbFreeSetVars (toDeBruijnNNF ns ss φ) = (freeSetVarsNNF φ).filter (fun V => !(V ∈ ss)) := by
  induction φ generalizing ns ss with
  | eq _ _ | neq _ _ => rfl
  | mem _ X | nmem _ X =>
    simp only [toDeBruijnNNF, dbFreeSetVars, freeSetVarsNNF]
    exact dbFreeVars_lookupDB ss X
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [toDeBruijnNNF, dbFreeSetVars, freeSetVarsNNF, List.filter_append, ih1, ih2]
  | all _ _ ih | ex _ _ ih => exact ih _ ss
  | allSet X f ih | exSet X f ih =>
    simp only [toDeBruijnNNF, dbFreeSetVars, freeSetVarsNNF]
    rw [ih ns (X :: ss), filter_not_mem_cons]

private theorem list_filter_true (xs : List Nat) : xs.filter (fun _ => true) = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem freeVarsNNF_eq_dbFreeNumVars (φ : NNFForm) :
    freeVarsNNF φ = dbFreeNumVars (toDeBruijnNNF [] [] φ) := by
  rw [dbFreeNumVars_toDeBruijn]
  simp only [List.not_mem_nil, decide_false, Bool.not_false]
  exact (list_filter_true _).symm

theorem freeSetVarsNNF_eq_dbFreeSetVars (φ : NNFForm) :
    freeSetVarsNNF φ = dbFreeSetVars (toDeBruijnNNF [] [] φ) := by
  rw [dbFreeSetVars_toDeBruijn]
  simp only [List.not_mem_nil, decide_false, Bool.not_false]
  exact (list_filter_true _).symm

theorem alphaEquiv_freeVarsNNF {φ ψ : NNFForm} (h : AlphaEquiv φ ψ) :
    freeVarsNNF φ = freeVarsNNF ψ := by
  rw [freeVarsNNF_eq_dbFreeNumVars φ, freeVarsNNF_eq_dbFreeNumVars ψ, h]

theorem alphaEquiv_freeSetVarsNNF {φ ψ : NNFForm} (h : AlphaEquiv φ ψ) :
    freeSetVarsNNF φ = freeSetVarsNNF ψ := by
  rw [freeSetVarsNNF_eq_dbFreeSetVars φ, freeSetVarsNNF_eq_dbFreeSetVars ψ, h]

/-- Exact standard-model `(ℕ, 𝒫(ℕ))` semantic preservation across De Bruijn equivalence. -/
private theorem evalTerm_of_toDeBruijn_eq {ns1 ns2 : List Nat} {ρ1 ρ2 : Nat → Nat}
    {t1 t2 : Term}
    (ht : toDeBruijnTerm ns1 t1 = toDeBruijnTerm ns2 t2)
    (hρ : ∀ x1 x2, lookupDB ns1 x1 = lookupDB ns2 x2 → ρ1 x1 = ρ2 x2) :
    evalTerm ρ1 t1 = evalTerm ρ2 t2 := by
  induction t1 generalizing t2 with
  | zero =>
    cases t2 <;> simp [toDeBruijnTerm] at ht
    rfl
  | var x1 =>
    cases t2 <;> simp [toDeBruijnTerm] at ht
    exact hρ x1 _ ht
  | succ a ih =>
    cases t2 <;> simp [toDeBruijnTerm] at ht
    exact congrArg (· + 1) (ih ht)
  | add a1 a2 ih1 ih2 =>
    cases t2 <;> simp [toDeBruijnTerm] at ht
    simp only [evalTerm]
    rw [ih1 ht.1, ih2 ht.2]
  | mul a1 a2 ih1 ih2 =>
    cases t2 <;> simp [toDeBruijnTerm] at ht
    simp only [evalTerm]
    rw [ih1 ht.1, ih2 ht.2]

private theorem holdsNNF_of_toDeBruijn_eq (φ : NNFForm) :
    ∀ (ψ : NNFForm) (ns1 ns2 ss1 ss2 : List Nat) (env1 env2 : Env),
      toDeBruijnNNF ns1 ss1 φ = toDeBruijnNNF ns2 ss2 ψ →
      (∀ x1 x2, lookupDB ns1 x1 = lookupDB ns2 x2 → env1.1 x1 = env2.1 x2) →
      (∀ X1 X2, lookupDB ss1 X1 = lookupDB ss2 X2 → env1.2 X1 = env2.2 X2) →
      (holdsNNF env1 φ ↔ holdsNNF env2 ψ) := by
  induction φ with
  | eq a1 a2 =>
    intro ψ ns1 ns2 ss1 ss2 env1 env2 hdb hn _
    cases ψ <;> simp [toDeBruijnNNF] at hdb
    simp only [holdsNNF]
    rw [evalTerm_of_toDeBruijn_eq hdb.1 hn, evalTerm_of_toDeBruijn_eq hdb.2 hn]
  | neq a1 a2 =>
    intro ψ ns1 ns2 ss1 ss2 env1 env2 hdb hn _
    cases ψ <;> simp [toDeBruijnNNF] at hdb
    simp only [holdsNNF]
    rw [evalTerm_of_toDeBruijn_eq hdb.1 hn, evalTerm_of_toDeBruijn_eq hdb.2 hn]
  | mem a X =>
    intro ψ ns1 ns2 ss1 ss2 env1 env2 hdb hn hs
    cases ψ <;> simp [toDeBruijnNNF] at hdb
    simp only [holdsNNF]
    rw [evalTerm_of_toDeBruijn_eq hdb.1 hn, hs X _ hdb.2]
  | nmem a X =>
    intro ψ ns1 ns2 ss1 ss2 env1 env2 hdb hn hs
    cases ψ <;> simp [toDeBruijnNNF] at hdb
    simp only [holdsNNF]
    rw [evalTerm_of_toDeBruijn_eq hdb.1 hn, hs X _ hdb.2]
  | and f1 f2 ih1 ih2 =>
    intro ψ ns1 ns2 ss1 ss2 env1 env2 hdb hn hs
    cases ψ <;> simp [toDeBruijnNNF] at hdb
    exact and_congr (ih1 _ ns1 ns2 ss1 ss2 env1 env2 hdb.1 hn hs)
                    (ih2 _ ns1 ns2 ss1 ss2 env1 env2 hdb.2 hn hs)
  | or f1 f2 ih1 ih2 =>
    intro ψ ns1 ns2 ss1 ss2 env1 env2 hdb hn hs
    cases ψ <;> simp [toDeBruijnNNF] at hdb
    exact or_congr (ih1 _ ns1 ns2 ss1 ss2 env1 env2 hdb.1 hn hs)
                   (ih2 _ ns1 ns2 ss1 ss2 env1 env2 hdb.2 hn hs)
  | all x f ih =>
    intro ψ ns1 ns2 ss1 ss2 env1 env2 hdb hn hs
    cases ψ with
    | all y g =>
      simp only [toDeBruijnNNF, DBForm.all.injEq] at hdb
      simp only [holdsNNF]
      exact forall_congr' (fun n => ih g (x :: ns1) (y :: ns2) ss1 ss2
        (envUpdateNum env1 x n) (envUpdateNum env2 y n) hdb
        (fun a b hlu => by
          rcases (lookupDB_cons_eq_cons_iff.mp hlu) with ⟨rfl, rfl⟩ | ⟨ha, hb, htail⟩
          · simp [envUpdateNum, updateNum]
          · simp only [envUpdateNum, updateNum, ha, hb, ↓reduceIte]
            exact hn a b htail)
        hs)
    | _ => simp [toDeBruijnNNF] at hdb
  | ex x f ih =>
    intro ψ ns1 ns2 ss1 ss2 env1 env2 hdb hn hs
    cases ψ with
    | ex y g =>
      simp only [toDeBruijnNNF, DBForm.ex.injEq] at hdb
      simp only [holdsNNF]
      exact exists_congr (fun n => ih g (x :: ns1) (y :: ns2) ss1 ss2
        (envUpdateNum env1 x n) (envUpdateNum env2 y n) hdb
        (fun a b hlu => by
          rcases (lookupDB_cons_eq_cons_iff.mp hlu) with ⟨rfl, rfl⟩ | ⟨ha, hb, htail⟩
          · simp [envUpdateNum, updateNum]
          · simp only [envUpdateNum, updateNum, ha, hb, ↓reduceIte]
            exact hn a b htail)
        hs)
    | _ => simp [toDeBruijnNNF] at hdb
  | allSet X f ih =>
    intro ψ ns1 ns2 ss1 ss2 env1 env2 hdb hn hs
    cases ψ with
    | allSet Y g =>
      simp only [toDeBruijnNNF, DBForm.allSet.injEq] at hdb
      simp only [holdsNNF]
      exact forall_congr' (fun S => ih g ns1 ns2 (X :: ss1) (Y :: ss2)
        (envUpdateSet env1 X S) (envUpdateSet env2 Y S) hdb hn
        (fun A B hlu => by
          rcases (lookupDB_cons_eq_cons_iff.mp hlu) with ⟨rfl, rfl⟩ | ⟨hA, hB, htail⟩
          · simp [envUpdateSet, updateSet]
          · simp only [envUpdateSet, updateSet, hA, hB, ↓reduceIte]
            exact hs A B htail))
    | _ => simp [toDeBruijnNNF] at hdb
  | exSet X f ih =>
    intro ψ ns1 ns2 ss1 ss2 env1 env2 hdb hn hs
    cases ψ with
    | exSet Y g =>
      simp only [toDeBruijnNNF, DBForm.exSet.injEq] at hdb
      simp only [holdsNNF]
      exact exists_congr (fun S => ih g ns1 ns2 (X :: ss1) (Y :: ss2)
        (envUpdateSet env1 X S) (envUpdateSet env2 Y S) hdb hn
        (fun A B hlu => by
          rcases (lookupDB_cons_eq_cons_iff.mp hlu) with ⟨rfl, rfl⟩ | ⟨hA, hB, htail⟩
          · simp [envUpdateSet, updateSet]
          · simp only [envUpdateSet, updateSet, hA, hB, ↓reduceIte]
            exact hs A B htail))
    | _ => simp [toDeBruijnNNF] at hdb

/-- α-equivalent formulas have identical `(ℕ, 𝒫(ℕ))` truth values in EVERY environment. -/
theorem alphaEquiv_holdsNNF (env : Env) {φ ψ : NNFForm} (h : AlphaEquiv φ ψ) :
    holdsNNF env φ ↔ holdsNNF env ψ :=
  holdsNNF_of_toDeBruijn_eq φ ψ [] [] [] [] env env h
    (fun _ _ hlu => by simp [lookupDB] at hlu; rw [hlu])
    (fun _ _ hlu => by simp [lookupDB] at hlu; rw [hlu])

/-! ## Part 2: Canonical α-Normalization (`canonAlphaNormNNF`) & Confluence Across Shards -/

/-- Maximum element of a list of natural numbers (`0` if empty). -/
def listMax (xs : List Nat) : Nat :=
  xs.foldl max 0

private theorem listMax_foldl_ge (acc : Nat) (xs : List Nat) :
    acc ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    exact Nat.le_trans (Nat.le_max_left acc a) (ih (max acc a))

private theorem mem_le_foldl_max {x acc : Nat} {xs : List Nat} (h : x ∈ xs) :
    x ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => cases h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | htail
    · exact Nat.le_trans (Nat.le_max_right acc x) (listMax_foldl_ge _ as)
    · exact ih htail

theorem mem_le_listMax {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ listMax xs :=
  mem_le_foldl_max h

private theorem foldl_max_le {B acc : Nat} {xs : List Nat}
    (hacc : acc ≤ B) (hxs : ∀ x ∈ xs, x ≤ B) :
    xs.foldl max acc ≤ B := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons a as ih =>
    apply ih
    · have ha := hxs a List.mem_cons_self; omega
    · intro x hx; exact hxs x (List.mem_cons_of_mem a hx)

theorem listMax_le {B : Nat} {xs : List Nat} (hxs : ∀ x ∈ xs, x ≤ B) : listMax xs ≤ B :=
  foldl_max_le (Nat.zero_le B) hxs

/-- Maximum FREE numeric variable ID occurring in `φ` (`0` if closed). -/
def maxFreeNumVarNNF (φ : NNFForm) : Nat :=
  listMax (freeVarsNNF φ)

/-- Maximum FREE set variable ID occurring in `φ` (`0` if closed). -/
def maxFreeSetVarNNF (φ : NNFForm) : Nat :=
  listMax (freeSetVarsNNF φ)

theorem freeVarsNNF_le_maxFreeNumVarNNF {x : Nat} {φ : NNFForm} (h : x ∈ freeVarsNNF φ) :
    x ≤ maxFreeNumVarNNF φ := mem_le_listMax h

theorem freeSetVarsNNF_le_maxFreeSetVarNNF {X : Nat} {φ : NNFForm} (h : X ∈ freeSetVarsNNF φ) :
    X ≤ maxFreeSetVarNNF φ := mem_le_listMax h

theorem maxFreeNumVarNNF_le_maxNumVarNNF (φ : NNFForm) :
    maxFreeNumVarNNF φ ≤ maxNumVarNNF φ :=
  listMax_le (fun _ hv => freeVarsNNF_le_maxNumVarNNF hv)

theorem maxFreeSetVarNNF_le_maxSetVarNNF (φ : NNFForm) :
    maxFreeSetVarNNF φ ≤ maxSetVarNNF φ :=
  listMax_le (fun _ hV => freeSetVarsNNF_le_maxSetVarNNF hV)

theorem freeVarsNNF_dualNNF (φ : NNFForm) : freeVarsNNF (dualNNF φ) = freeVarsNNF φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, freeVarsNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, freeVarsNNF, ih]

theorem freeSetVarsNNF_dualNNF (φ : NNFForm) : freeSetVarsNNF (dualNNF φ) = freeSetVarsNNF φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, freeSetVarsNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, freeSetVarsNNF, ih]

theorem maxFreeNumVarNNF_dualNNF (φ : NNFForm) :
    maxFreeNumVarNNF (dualNNF φ) = maxFreeNumVarNNF φ := by
  unfold maxFreeNumVarNNF; rw [freeVarsNNF_dualNNF]

theorem maxFreeSetVarNNF_dualNNF (φ : NNFForm) :
    maxFreeSetVarNNF (dualNNF φ) = maxFreeSetVarNNF φ := by
  unfold maxFreeSetVarNNF; rw [freeSetVarsNNF_dualNNF]

theorem alphaEquiv_maxFreeNumVarNNF {φ ψ : NNFForm} (h : AlphaEquiv φ ψ) :
    maxFreeNumVarNNF φ = maxFreeNumVarNNF ψ := by
  unfold maxFreeNumVarNNF; rw [alphaEquiv_freeVarsNNF h]

theorem alphaEquiv_maxFreeSetVarNNF {φ ψ : NNFForm} (h : AlphaEquiv φ ψ) :
    maxFreeSetVarNNF φ = maxFreeSetVarNNF ψ := by
  unfold maxFreeSetVarNNF; rw [alphaEquiv_freeSetVarsNNF h]

/-- Canonical deterministic α-normalizer: starts fresh binders strictly above FREE variables
    only, so ANY two α-equivalent formulas normalize to the EXACT SAME syntactic AST! -/
def canonAlphaNormNNF (φ : NNFForm) : NNFForm :=
  (alphaNormAux id id (maxFreeNumVarNNF φ + 1) (maxFreeSetVarNNF φ + 1) φ).1

/-- Sequent-level canonical α-normalizer. -/
def canonAlphaNormSeq (Γ : List NNFForm) : List NNFForm :=
  Γ.map canonAlphaNormNNF

private theorem toDeBruijnTerm_renameTerm {ns1 ns2 : List Nat} {nMap : Nat → Nat} {t : Term}
    (h : ∀ v ∈ termVars t, lookupDB ns2 (nMap v) = lookupDB ns1 v) :
    toDeBruijnTerm ns2 (renameTerm nMap t) = toDeBruijnTerm ns1 t := by
  induction t with
  | zero => rfl
  | var x =>
    simp only [renameTerm, toDeBruijnTerm]
    exact congrArg DBTerm.var (h x (List.mem_singleton.mpr rfl))
  | succ _ ih =>
    simp only [renameTerm, toDeBruijnTerm]
    exact congrArg DBTerm.succ (ih h)
  | add _ _ ih1 ih2 =>
    simp only [renameTerm, toDeBruijnTerm]
    rw [ih1 (fun v hv => h v (List.mem_append_left _ hv)),
        ih2 (fun v hv => h v (List.mem_append_right _ hv))]
  | mul _ _ ih1 ih2 =>
    simp only [renameTerm, toDeBruijnTerm]
    rw [ih1 (fun v hv => h v (List.mem_append_left _ hv)),
        ih2 (fun v hv => h v (List.mem_append_right _ hv))]

/-- `alphaNormAux` preserves the exact De Bruijn erasure under any freshness-respecting map. -/
theorem toDeBruijnNNF_alphaNormAux (φ : NNFForm) :
    ∀ (nMap sMap : Nat → Nat) (nextN nextS : Nat) (ns1 ns2 ss1 ss2 : List Nat),
      (∀ v ∈ freeVarsNNF φ, lookupDB ns2 (nMap v) = lookupDB ns1 v ∧ nMap v < nextN) →
      (∀ V ∈ freeSetVarsNNF φ, lookupDB ss2 (sMap V) = lookupDB ss1 V ∧ sMap V < nextS) →
      toDeBruijnNNF ns2 ss2 (alphaNormAux nMap sMap nextN nextS φ).1 =
        toDeBruijnNNF ns1 ss1 φ := by
  induction φ with
  | eq t1 t2 =>
    intro nMap sMap _ _ ns1 ns2 _ _ hn _
    simp only [alphaNormAux, toDeBruijnNNF]
    rw [toDeBruijnTerm_renameTerm (fun v hv => (hn v (List.mem_append_left _ hv)).1),
        toDeBruijnTerm_renameTerm (fun v hv => (hn v (List.mem_append_right _ hv)).1)]
  | neq t1 t2 =>
    intro nMap sMap _ _ ns1 ns2 _ _ hn _
    simp only [alphaNormAux, toDeBruijnNNF]
    rw [toDeBruijnTerm_renameTerm (fun v hv => (hn v (List.mem_append_left _ hv)).1),
        toDeBruijnTerm_renameTerm (fun v hv => (hn v (List.mem_append_right _ hv)).1)]
  | mem t X =>
    intro nMap sMap _ _ ns1 ns2 ss1 ss2 hn hs
    simp only [alphaNormAux, toDeBruijnNNF]
    rw [toDeBruijnTerm_renameTerm (fun v hv => (hn v hv).1),
        (hs X (List.mem_singleton.mpr rfl)).1]
  | nmem t X =>
    intro nMap sMap _ _ ns1 ns2 ss1 ss2 hn hs
    simp only [alphaNormAux, toDeBruijnNNF]
    rw [toDeBruijnTerm_renameTerm (fun v hv => (hn v hv).1),
        (hs X (List.mem_singleton.mpr rfl)).1]
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    intro nMap sMap nextN nextS ns1 ns2 ss1 ss2 hn hs
    simp only [alphaNormAux, toDeBruijnNNF]
    have hc1 := alphaNormAux_counters nMap sMap nextN nextS f1
    rw [ih1 nMap sMap nextN nextS ns1 ns2 ss1 ss2
          (fun v hv => hn v (List.mem_append_left _ hv))
          (fun V hV => hs V (List.mem_append_left _ hV)),
        ih2 nMap sMap
          (alphaNormAux nMap sMap nextN nextS f1).2.1
          (alphaNormAux nMap sMap nextN nextS f1).2.2 ns1 ns2 ss1 ss2
          (fun v hv => let h := hn v (List.mem_append_right _ hv); ⟨h.1, by omega⟩)
          (fun V hV => let h := hs V (List.mem_append_right _ hV); ⟨h.1, by omega⟩)]
  | all x f ih | ex x f ih =>
    intro nMap sMap nextN nextS ns1 ns2 ss1 ss2 hn hs
    simp only [alphaNormAux, toDeBruijnNNF]
    have hbody := ih (updateNum nMap x nextN) sMap (nextN + 1) nextS
      (x :: ns1) (nextN :: ns2) ss1 ss2
      (fun v hv => by
        by_cases hvx : v = x
        · subst hvx
          simp only [updateNum, ↓reduceIte, lookupDB_cons_eq]
          exact ⟨trivial, by omega⟩
        · have hmem : v ∈ freeVarsNNF (.all x f) := by
            simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
            exact ⟨hv, hvx⟩
          have h := hn v hmem
          have hne : nMap v ≠ nextN := by omega
          simp only [updateNum, hvx, ↓reduceIte]
          rw [lookupDB_cons_ne ns2 hne, lookupDB_cons_ne ns1 hvx, h.1]
          exact ⟨rfl, by omega⟩)
      hs
    rw [hbody]
  | allSet X f ih | exSet X f ih =>
    intro nMap sMap nextN nextS ns1 ns2 ss1 ss2 hn hs
    simp only [alphaNormAux, toDeBruijnNNF]
    have hbody := ih nMap (updateNum sMap X nextS) nextN (nextS + 1)
      ns1 ns2 (X :: ss1) (nextS :: ss2) hn
      (fun V hV => by
        by_cases hVX : V = X
        · subst hVX
          simp only [updateNum, ↓reduceIte, lookupDB_cons_eq]
          exact ⟨trivial, by omega⟩
        · have hmem : V ∈ freeSetVarsNNF (.allSet X f) := by
            simp only [freeSetVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
            exact ⟨hV, hVX⟩
          have h := hs V hmem
          have hne : sMap V ≠ nextS := by omega
          simp only [updateNum, hVX, ↓reduceIte]
          rw [lookupDB_cons_ne ss2 hne, lookupDB_cons_ne ss1 hVX, h.1]
          exact ⟨rfl, by omega⟩)
    rw [hbody]

theorem alphaEquiv_alphaNormNNF (φ : NNFForm) : AlphaEquiv (alphaNormNNF φ) φ :=
  toDeBruijnNNF_alphaNormAux φ id id (maxNumVarNNF φ + 1) (maxSetVarNNF φ + 1) [] [] [] []
    (fun _ hv => ⟨rfl, Nat.lt_succ_of_le (freeVarsNNF_le_maxNumVarNNF hv)⟩)
    (fun _ hV => ⟨rfl, Nat.lt_succ_of_le (freeSetVarsNNF_le_maxSetVarNNF hV)⟩)

theorem alphaEquiv_alphaNormIfShadowed (φ : NNFForm) :
    AlphaEquiv (alphaNormIfShadowed φ) φ := by
  unfold alphaNormIfShadowed
  cases noShadowingNNF [] [] φ with
  | true => exact alphaEquiv_refl φ
  | false => exact alphaEquiv_alphaNormNNF φ

theorem alphaEquiv_canonAlphaNormNNF (φ : NNFForm) : AlphaEquiv (canonAlphaNormNNF φ) φ :=
  toDeBruijnNNF_alphaNormAux φ id id (maxFreeNumVarNNF φ + 1) (maxFreeSetVarNNF φ + 1) [] [] [] []
    (fun _ hv => ⟨rfl, Nat.lt_succ_of_le (freeVarsNNF_le_maxFreeNumVarNNF hv)⟩)
    (fun _ hV => ⟨rfl, Nat.lt_succ_of_le (freeSetVarsNNF_le_maxFreeSetVarNNF hV)⟩)

private theorem renameTerm_eq_of_toDeBruijn_eq {ns1 ns2 : List Nat} {nMap1 nMap2 : Nat → Nat}
    {t1 t2 : Term}
    (ht : toDeBruijnTerm ns1 t1 = toDeBruijnTerm ns2 t2)
    (hn : ∀ x1 x2, lookupDB ns1 x1 = lookupDB ns2 x2 → nMap1 x1 = nMap2 x2) :
    renameTerm nMap1 t1 = renameTerm nMap2 t2 := by
  induction t1 generalizing t2 with
  | zero =>
    cases t2 <;> simp [toDeBruijnTerm] at ht
    rfl
  | var x1 =>
    cases t2 <;> simp [toDeBruijnTerm] at ht
    exact congrArg Term.var (hn x1 _ ht)
  | succ _ ih =>
    cases t2 <;> simp [toDeBruijnTerm] at ht
    exact congrArg Term.succ (ih ht)
  | add _ _ ih1 ih2 =>
    cases t2 <;> simp [toDeBruijnTerm] at ht
    simp only [renameTerm, ih1 ht.1, ih2 ht.2]
  | mul _ _ ih1 ih2 =>
    cases t2 <;> simp [toDeBruijnTerm] at ht
    simp only [renameTerm, ih1 ht.1, ih2 ht.2]

/-- `alphaNormAux` yields the EXACT same output triple `(formula, nextN', nextS')` on any two
    De-Bruijn-equal formulas given aligned maps and identical starting counters. -/
theorem alphaNormAux_eq_of_toDeBruijn_eq (φ : NNFForm) :
    ∀ (ψ : NNFForm) (ns1 ns2 ss1 ss2 : List Nat) (nMap1 nMap2 sMap1 sMap2 : Nat → Nat)
      (nextN nextS : Nat),
      toDeBruijnNNF ns1 ss1 φ = toDeBruijnNNF ns2 ss2 ψ →
      (∀ x1 x2, lookupDB ns1 x1 = lookupDB ns2 x2 → nMap1 x1 = nMap2 x2) →
      (∀ X1 X2, lookupDB ss1 X1 = lookupDB ss2 X2 → sMap1 X1 = sMap2 X2) →
      alphaNormAux nMap1 sMap1 nextN nextS φ = alphaNormAux nMap2 sMap2 nextN nextS ψ := by
  induction φ with
  | eq a1 a2 =>
    intro ψ ns1 ns2 _ _ nMap1 nMap2 _ _ nextN nextS hdb hn _
    cases ψ <;> simp [toDeBruijnNNF] at hdb
    simp only [alphaNormAux,
      renameTerm_eq_of_toDeBruijn_eq hdb.1 hn, renameTerm_eq_of_toDeBruijn_eq hdb.2 hn]
  | neq a1 a2 =>
    intro ψ ns1 ns2 _ _ nMap1 nMap2 _ _ nextN nextS hdb hn _
    cases ψ <;> simp [toDeBruijnNNF] at hdb
    simp only [alphaNormAux,
      renameTerm_eq_of_toDeBruijn_eq hdb.1 hn, renameTerm_eq_of_toDeBruijn_eq hdb.2 hn]
  | mem a X =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb hn hs
    cases ψ <;> simp [toDeBruijnNNF] at hdb
    simp only [alphaNormAux, renameTerm_eq_of_toDeBruijn_eq hdb.1 hn, hs X _ hdb.2]
  | nmem a X =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb hn hs
    cases ψ <;> simp [toDeBruijnNNF] at hdb
    simp only [alphaNormAux, renameTerm_eq_of_toDeBruijn_eq hdb.1 hn, hs X _ hdb.2]
  | and f1 f2 ih1 ih2 =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb hn hs
    cases ψ with
    | and g1 g2 =>
      simp only [toDeBruijnNNF, DBForm.and.injEq] at hdb
      simp only [alphaNormAux]
      have h1 := ih1 g1 ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb.1 hn hs
      rw [h1]
      have h2 := ih2 g2 ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2
        (alphaNormAux nMap2 sMap2 nextN nextS g1).2.1
        (alphaNormAux nMap2 sMap2 nextN nextS g1).2.2 hdb.2 hn hs
      rw [h2]
    | _ => simp [toDeBruijnNNF] at hdb
  | or f1 f2 ih1 ih2 =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb hn hs
    cases ψ with
    | or g1 g2 =>
      simp only [toDeBruijnNNF, DBForm.or.injEq] at hdb
      simp only [alphaNormAux]
      have h1 := ih1 g1 ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb.1 hn hs
      rw [h1]
      have h2 := ih2 g2 ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2
        (alphaNormAux nMap2 sMap2 nextN nextS g1).2.1
        (alphaNormAux nMap2 sMap2 nextN nextS g1).2.2 hdb.2 hn hs
      rw [h2]
    | _ => simp [toDeBruijnNNF] at hdb
  | all x f ih =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb hn hs
    cases ψ with
    | all y g =>
      simp only [toDeBruijnNNF, DBForm.all.injEq] at hdb
      simp only [alphaNormAux]
      have hbody := ih g (x :: ns1) (y :: ns2) ss1 ss2
        (updateNum nMap1 x nextN) (updateNum nMap2 y nextN) sMap1 sMap2 (nextN + 1) nextS hdb
        (fun a b hlu => by
          rcases (lookupDB_cons_eq_cons_iff.mp hlu) with ⟨rfl, rfl⟩ | ⟨ha, hb, htail⟩
          · simp [updateNum]
          · simp only [updateNum, ha, hb, ↓reduceIte]; exact hn a b htail)
        hs
      rw [hbody]
    | _ => simp [toDeBruijnNNF] at hdb
  | ex x f ih =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb hn hs
    cases ψ with
    | ex y g =>
      simp only [toDeBruijnNNF, DBForm.ex.injEq] at hdb
      simp only [alphaNormAux]
      have hbody := ih g (x :: ns1) (y :: ns2) ss1 ss2
        (updateNum nMap1 x nextN) (updateNum nMap2 y nextN) sMap1 sMap2 (nextN + 1) nextS hdb
        (fun a b hlu => by
          rcases (lookupDB_cons_eq_cons_iff.mp hlu) with ⟨rfl, rfl⟩ | ⟨ha, hb, htail⟩
          · simp [updateNum]
          · simp only [updateNum, ha, hb, ↓reduceIte]; exact hn a b htail)
        hs
      rw [hbody]
    | _ => simp [toDeBruijnNNF] at hdb
  | allSet X f ih =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb hn hs
    cases ψ with
    | allSet Y g =>
      simp only [toDeBruijnNNF, DBForm.allSet.injEq] at hdb
      simp only [alphaNormAux]
      have hbody := ih g ns1 ns2 (X :: ss1) (Y :: ss2)
        nMap1 nMap2 (updateNum sMap1 X nextS) (updateNum sMap2 Y nextS) nextN (nextS + 1) hdb hn
        (fun A B hlu => by
          rcases (lookupDB_cons_eq_cons_iff.mp hlu) with ⟨rfl, rfl⟩ | ⟨hA, hB, htail⟩
          · simp [updateNum]
          · simp only [updateNum, hA, hB, ↓reduceIte]; exact hs A B htail)
      rw [hbody]
    | _ => simp [toDeBruijnNNF] at hdb
  | exSet X f ih =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb hn hs
    cases ψ with
    | exSet Y g =>
      simp only [toDeBruijnNNF, DBForm.exSet.injEq] at hdb
      simp only [alphaNormAux]
      have hbody := ih g ns1 ns2 (X :: ss1) (Y :: ss2)
        nMap1 nMap2 (updateNum sMap1 X nextS) (updateNum sMap2 Y nextS) nextN (nextS + 1) hdb hn
        (fun A B hlu => by
          rcases (lookupDB_cons_eq_cons_iff.mp hlu) with ⟨rfl, rfl⟩ | ⟨hA, hB, htail⟩
          · simp [updateNum]
          · simp only [updateNum, hA, hB, ↓reduceIte]; exact hs A B htail)
      rw [hbody]
    | _ => simp [toDeBruijnNNF] at hdb

/-- **Canonical Confluence Theorem:**
    ANY two α-equivalent formulas normalize via `canonAlphaNormNNF` to the EXACT same AST! -/
theorem canonAlphaNormNNF_eq_of_alphaEquiv {φ ψ : NNFForm} (h : AlphaEquiv φ ψ) :
    canonAlphaNormNNF φ = canonAlphaNormNNF ψ := by
  unfold canonAlphaNormNNF
  rw [alphaEquiv_maxFreeNumVarNNF h, alphaEquiv_maxFreeSetVarNNF h]
  exact congrArg Prod.fst
    (alphaNormAux_eq_of_toDeBruijn_eq φ ψ [] [] [] [] id id id id
      (maxFreeNumVarNNF ψ + 1) (maxFreeSetVarNNF ψ + 1) h
      (fun _ _ hlu => by simp [lookupDB] at hlu; exact hlu)
      (fun _ _ hlu => by simp [lookupDB] at hlu; exact hlu))

/-- `canonAlphaNormNNF` is strictly idempotent (`canon (canon φ) = canon φ`). -/
theorem canonAlphaNormNNF_idempotent (φ : NNFForm) :
    canonAlphaNormNNF (canonAlphaNormNNF φ) = canonAlphaNormNNF φ :=
  canonAlphaNormNNF_eq_of_alphaEquiv (alphaEquiv_canonAlphaNormNNF φ)

/-- Exact characterization: `canonAlphaNormNNF φ = canonAlphaNormNNF ψ ↔ AlphaEquiv φ ψ`. -/
theorem canonAlphaNormNNF_eq_iff_alphaEquiv (φ ψ : NNFForm) :
    canonAlphaNormNNF φ = canonAlphaNormNNF ψ ↔ AlphaEquiv φ ψ := by
  constructor
  · intro heq
    have h1 := alphaEquiv_symm (alphaEquiv_canonAlphaNormNNF φ)
    have h2 := alphaEquiv_canonAlphaNormNNF ψ
    rw [heq] at h1
    exact alphaEquiv_trans h1 h2
  · exact canonAlphaNormNNF_eq_of_alphaEquiv

/-- Confluence for `alphaNormNNF` whenever both formulas share the same variable ceiling. -/
theorem alphaNormNNF_eq_of_alphaEquiv_same_ceiling {φ ψ : NNFForm}
    (h : AlphaEquiv φ ψ)
    (hN : maxNumVarNNF φ = maxNumVarNNF ψ)
    (hS : maxSetVarNNF φ = maxSetVarNNF ψ) :
    alphaNormNNF φ = alphaNormNNF ψ := by
  unfold alphaNormNNF
  rw [hN, hS]
  exact congrArg Prod.fst
    (alphaNormAux_eq_of_toDeBruijn_eq φ ψ [] [] [] [] id id id id
      (maxNumVarNNF ψ + 1) (maxSetVarNNF ψ + 1) h
      (fun _ _ hlu => by simp [lookupDB] at hlu; exact hlu)
      (fun _ _ hlu => by simp [lookupDB] at hlu; exact hlu))

/-- Core Protocol C guarantees carried identically by `canonAlphaNormNNF`. -/
theorem canonAlphaNormNNF_noShadowing (φ : NNFForm) :
    noShadowingNNF [] [] (canonAlphaNormNNF φ) = true :=
  alphaNormAux_noShadowing id id (maxFreeNumVarNNF φ + 1) (maxFreeSetVarNNF φ + 1) [] [] φ
    (fun _ h => by cases h) (fun _ h => by cases h)

theorem canonAlphaNormNNF_holds_iff (env : Env) (φ : NNFForm) :
    holdsNNF env (canonAlphaNormNNF φ) ↔ holdsNNF env φ :=
  alphaEquiv_holdsNNF env (alphaEquiv_canonAlphaNormNNF φ)

theorem canonAlphaNormNNF_dualNNF (φ : NNFForm) :
    canonAlphaNormNNF (dualNNF φ) = dualNNF (canonAlphaNormNNF φ) := by
  unfold canonAlphaNormNNF
  rw [maxFreeNumVarNNF_dualNNF, maxFreeSetVarNNF_dualNNF]
  exact congrArg Prod.fst
    (alphaNormAux_dualNNF id id (maxFreeNumVarNNF φ + 1) (maxFreeSetVarNNF φ + 1) φ)

theorem canonAlphaNormNNF_astSize_eq (φ : NNFForm) :
    nnfAstSize (canonAlphaNormNNF φ) = nnfAstSize φ :=
  alphaNormAux_astSize_eq id id (maxFreeNumVarNNF φ + 1) (maxFreeSetVarNNF φ + 1) φ

theorem canonAlphaNormNNF_isArithmetic (φ : NNFForm) :
    isArithmeticNNF (canonAlphaNormNNF φ) = isArithmeticNNF φ :=
  alphaNormAux_isArithmetic id id (maxFreeNumVarNNF φ + 1) (maxFreeSetVarNNF φ + 1) φ

theorem canonAlphaNormNNF_dual_noShadowing (φ : NNFForm) :
    noShadowingNNF [] [] (canonAlphaNormNNF (dualNNF φ)) = true :=
  canonAlphaNormNNF_noShadowing (dualNNF φ)

theorem canonAlphaNormSeq_noShadowSeq (Γ : List NNFForm) :
    noShadowSeq (canonAlphaNormSeq Γ) := by
  intro f hf
  rcases List.mem_map.mp hf with ⟨g, _, rfl⟩
  exact canonAlphaNormNNF_noShadowing g

theorem canonAlphaNormSeq_holdsSequent_iff (env : Env) (Γ : List NNFForm) :
    holdsSequent env (canonAlphaNormSeq Γ) ↔ holdsSequent env Γ := by
  constructor
  · rintro ⟨f, hf, hhold⟩
    rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
    exact ⟨g, hg, (canonAlphaNormNNF_holds_iff env g).mp hhold⟩
  · rintro ⟨g, hg, hhold⟩
    exact ⟨canonAlphaNormNNF g, List.mem_map_of_mem hg, (canonAlphaNormNNF_holds_iff env g).mpr hhold⟩

/-- α-equivalence preserves arithmeticity (`ACA₀` comprehension safety). -/
def dbIsArithmetic : DBForm → Bool
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => true
  | .and f1 f2 | .or f1 f2 => dbIsArithmetic f1 && dbIsArithmetic f2
  | .all f | .ex f => dbIsArithmetic f
  | .allSet _ | .exSet _ => false

theorem dbIsArithmetic_toDeBruijn (ns ss : List Nat) (φ : NNFForm) :
    dbIsArithmetic (toDeBruijnNNF ns ss φ) = isArithmeticNNF φ := by
  induction φ generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [toDeBruijnNNF, dbIsArithmetic, isArithmeticNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [toDeBruijnNNF, dbIsArithmetic, isArithmeticNNF, ih]
  | allSet _ _ _ | exSet _ _ _ => rfl

theorem alphaEquiv_isArithmetic {φ ψ : NNFForm} (h : AlphaEquiv φ ψ) :
    isArithmeticNNF φ = isArithmeticNNF ψ := by
  rw [← dbIsArithmetic_toDeBruijn [] [] φ, ← dbIsArithmetic_toDeBruijn [] [] ψ, h]

/-! ## Part 3: Substitution Commutation & Fresh Eigenvariable Opening -/

theorem substNNF_dualNNF (x : Nat) (s : Term) (φ : NNFForm) :
    dualNNF (substNNF x s φ) = substNNF x s (dualNNF φ) := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, substNNF, ih1, ih2]
  | all y f ih | ex y f ih =>
    simp only [dualNNF, substNNF]
    split <;> simp [dualNNF, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, substNNF, ih]

theorem substSetNNF_dualNNF (X Y : Nat) (φ : NNFForm) :
    dualNNF (substSetNNF X Y φ) = substSetNNF X Y (dualNNF φ) := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, substSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [dualNNF, substSetNNF, ih]
  | allSet Z f ih | exSet Z f ih =>
    simp only [dualNNF, substSetNNF]
    split <;> simp [dualNNF, ih]

theorem noShadowingNNF_substNNF (ns ss : List Nat) (x : Nat) (s : Term) (φ : NNFForm) :
    noShadowingNNF ns ss (substNNF x s φ) = noShadowingNNF ns ss φ := by
  induction φ generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substNNF, noShadowingNNF, ih1, ih2]
  | all y f ih | ex y f ih =>
    simp only [substNNF]
    split
    · rfl
    · simp [noShadowingNNF, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [substNNF, noShadowingNNF, ih]

theorem noShadowingNNF_substSetNNF (ns ss : List Nat) (X Y : Nat) (φ : NNFForm) :
    noShadowingNNF ns ss (substSetNNF X Y φ) = noShadowingNNF ns ss φ := by
  induction φ generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substSetNNF, noShadowingNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [substSetNNF, noShadowingNNF, ih]
  | allSet Z f ih | exSet Z f ih =>
    simp only [substSetNNF]
    split
    · rfl
    · simp [noShadowingNNF, ih]

theorem noShadowingNNF_mono {ns1 ns2 ss1 ss2 : List Nat} {φ : NNFForm}
    (hns : ∀ v ∈ ns1, v ∈ ns2) (hss : ∀ V ∈ ss1, V ∈ ss2)
    (h : noShadowingNNF ns2 ss2 φ = true) :
    noShadowingNNF ns1 ss1 φ = true := by
  induction φ generalizing ns1 ns2 ss1 ss2 with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp only [noShadowingNNF, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 hns hss h.1, ih2 hns hss h.2⟩
  | all x f ih | ex x f ih =>
    simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h ⊢
    refine ⟨fun hmem => h.1 (hns x hmem), ih ?_ hss h.2⟩
    intro v hv
    simp only [List.mem_cons] at hv ⊢
    rcases hv with rfl | htail
    · exact Or.inl rfl
    · exact Or.inr (hns v htail)
  | allSet X f ih | exSet X f ih =>
    simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h ⊢
    refine ⟨fun hmem => h.1 (hss X hmem), ih hns ?_ h.2⟩
    intro V hV
    simp only [List.mem_cons] at hV ⊢
    rcases hV with rfl | htail
    · exact Or.inl rfl
    · exact Or.inr (hss V htail)

theorem termAstSize_substTerm_var (x e : Nat) (t : Term) :
    termAstSize (substTerm x (.var e) t) = termAstSize t := by
  induction t with
  | zero => rfl
  | var y => simp only [substTerm]; split <;> rfl
  | succ _ ih => simp [substTerm, termAstSize, ih]
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => simp [substTerm, termAstSize, ih1, ih2]

theorem nnfAstSize_substNNF_var (x e : Nat) (φ : NNFForm) :
    nnfAstSize (substNNF x (.var e) φ) = nnfAstSize φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ =>
    simp [substNNF, nnfAstSize, termAstSize_substTerm_var]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substNNF, nnfAstSize, ih1, ih2]
  | all _ _ ih | ex _ _ ih =>
    simp only [substNNF]
    split
    · rfl
    · simp [nnfAstSize, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [substNNF, nnfAstSize, ih]

theorem nnfAstSize_substSetNNF (X E : Nat) (φ : NNFForm) :
    nnfAstSize (substSetNNF X E φ) = nnfAstSize φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substSetNNF, nnfAstSize, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [substSetNNF, nnfAstSize, ih]
  | allSet _ _ ih | exSet _ _ ih =>
    simp only [substSetNNF]
    split
    · rfl
    · simp [nnfAstSize, ih]

theorem freeForTermNNF_var_of_gt_maxNumVar {x e : Nat} {φ : NNFForm}
    (h : maxNumVarNNF φ < e) :
    freeForTermNNF x (.var e) φ = true := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp only [maxNumVarNNF] at h
    simp only [freeForTermNNF, Bool.and_eq_true]
    exact ⟨ih1 (by omega), ih2 (by omega)⟩
  | all y f ih | ex y f ih =>
    simp only [maxNumVarNNF] at h
    simp only [freeForTermNNF]
    split
    · rfl
    · simp only [termVars, List.mem_singleton, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨by omega, ih (by omega)⟩
  | allSet _ _ ih | exSet _ _ ih => exact ih h

theorem freeForSetNNF_of_gt_maxSetVar {X E : Nat} {φ : NNFForm}
    (h : maxSetVarNNF φ < E) :
    freeForSetNNF X E φ = true := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp only [maxSetVarNNF] at h
    simp only [freeForSetNNF, Bool.and_eq_true]
    exact ⟨ih1 (by omega), ih2 (by omega)⟩
  | all _ _ ih | ex _ _ ih => exact ih h
  | allSet Z f ih | exSet Z f ih =>
    simp only [maxSetVarNNF] at h
    simp only [freeForSetNNF]
    split
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨by omega, ih (by omega)⟩

/-- Replace De Bruijn bound index `depth` by `.free e`, leaving all other vars unchanged. -/
def substDBVar (depth e : Nat) : DBVar → DBVar
  | .bound k => if k = depth then .free e else .bound k
  | .free z => .free z

def substDBTerm (depth e : Nat) : DBTerm → DBTerm
  | .zero => .zero
  | .var v => .var (substDBVar depth e v)
  | .succ t => .succ (substDBTerm depth e t)
  | .add t1 t2 => .add (substDBTerm depth e t1) (substDBTerm depth e t2)
  | .mul t1 t2 => .mul (substDBTerm depth e t1) (substDBTerm depth e t2)

/-- Open the numeric De Bruijn binder at `depth` with free numeric variable `e`. -/
def substNumDBForm (depth e : Nat) : DBForm → DBForm
  | .eq t1 t2 => .eq (substDBTerm depth e t1) (substDBTerm depth e t2)
  | .neq t1 t2 => .neq (substDBTerm depth e t1) (substDBTerm depth e t2)
  | .mem t X => .mem (substDBTerm depth e t) X
  | .nmem t X => .nmem (substDBTerm depth e t) X
  | .and f1 f2 => .and (substNumDBForm depth e f1) (substNumDBForm depth e f2)
  | .or f1 f2 => .or (substNumDBForm depth e f1) (substNumDBForm depth e f2)
  | .all f => .all (substNumDBForm (depth + 1) e f)
  | .ex f => .ex (substNumDBForm (depth + 1) e f)
  | .allSet f => .allSet (substNumDBForm depth e f)
  | .exSet f => .exSet (substNumDBForm depth e f)

/-- Open the set De Bruijn binder at `depth` with free set variable `E`. -/
def substSetDBForm (depth E : Nat) : DBForm → DBForm
  | .eq t1 t2 => .eq t1 t2
  | .neq t1 t2 => .neq t1 t2
  | .mem t X => .mem t (substDBVar depth E X)
  | .nmem t X => .nmem t (substDBVar depth E X)
  | .and f1 f2 => .and (substSetDBForm depth E f1) (substSetDBForm depth E f2)
  | .or f1 f2 => .or (substSetDBForm depth E f1) (substSetDBForm depth E f2)
  | .all f => .all (substSetDBForm depth E f)
  | .ex f => .ex (substSetDBForm depth E f)
  | .allSet f => .allSet (substSetDBForm (depth + 1) E f)
  | .exSet f => .exSet (substSetDBForm (depth + 1) E f)

private theorem lookupDB_bound_lt_length {ns : List Nat} {v k : Nat}
    (h : lookupDB ns v = .bound k) : k < ns.length := by
  induction ns generalizing k with
  | nil => simp [lookupDB] at h
  | cons y rest ih =>
    by_cases hvy : v = y
    · subst hvy; simp [lookupDB] at h; subst h; simp
    · rw [lookupDB_cons_ne rest hvy] at h
      cases hlu : lookupDB rest v with
      | free z => rw [hlu] at h; simp [bumpDBVar] at h
      | bound m =>
        rw [hlu] at h; simp only [bumpDBVar, DBVar.bound.injEq] at h
        subst h
        have hm := ih hlu
        simp only [List.length_cons]; omega

private theorem substDBVar_lookupDB_of_mem {ns : List Nat} {x e v : Nat} (hx : x ∈ ns) :
    substDBVar ns.length e (lookupDB (ns ++ [x]) v) = lookupDB ns v := by
  rw [lookupDB_append_singleton_of_mem hx]
  cases hlu : lookupDB ns v with
  | free z => rfl
  | bound k =>
    have hlt := lookupDB_bound_lt_length hlu
    simp only [substDBVar]
    have hne : k ≠ ns.length := by omega
    simp [hne]

private theorem substDBVar_lookupDB_of_not_mem {ns : List Nat} {x e v : Nat}
    (hx : x ∉ ns) (he : e ∉ ns) :
    substDBVar ns.length e (lookupDB (ns ++ [x]) v) =
      lookupDB ns (if v == x then e else v) := by
  induction ns with
  | nil =>
    simp only [List.nil_append, List.length_nil]
    by_cases hvx : v = x
    · subst hvx; simp [lookupDB, substDBVar]
    · have hne : (v == x) = false := beq_false_of_ne hvx
      simp [lookupDB, hvx, hne, substDBVar, bumpDBVar]
  | cons y rest ih =>
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxrest : x ∉ rest := fun h => hx (List.mem_cons_of_mem y h)
    have hey : e ≠ y := fun h => he (h ▸ List.mem_cons_self)
    have herest : e ∉ rest := fun h => he (List.mem_cons_of_mem y h)
    simp only [List.cons_append, List.length_cons]
    by_cases hvy : v = y
    · subst hvy
      have hvx : v ≠ x := fun h => hxy h.symm
      have hne : (v == x) = false := beq_false_of_ne hvx
      simp [lookupDB, hne, substDBVar]
    · rw [lookupDB_cons_ne (rest ++ [x]) hvy]
      have hstep : substDBVar (rest.length + 1) e (bumpDBVar (lookupDB (rest ++ [x]) v)) =
          bumpDBVar (substDBVar rest.length e (lookupDB (rest ++ [x]) v)) := by
        cases hlu : lookupDB (rest ++ [x]) v with
        | free z => rfl
        | bound k =>
          simp only [bumpDBVar, substDBVar]
          by_cases hk : k = rest.length
          · subst hk
            simp
          · simp [hk]
      rw [hstep, ih hxrest herest]
      by_cases hvx : v = x
      · subst hvx
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [lookupDB_cons_ne rest hey]
      · have hne : (v == x) = false := beq_false_of_ne hvx
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [lookupDB_cons_ne rest hvy]

private theorem substDBTerm_toDeBruijn_of_mem {ns : List Nat} {x e : Nat} (t : Term)
    (hx : x ∈ ns) :
    substDBTerm ns.length e (toDeBruijnTerm (ns ++ [x]) t) = toDeBruijnTerm ns t := by
  induction t with
  | zero => rfl
  | var v =>
    simp only [toDeBruijnTerm, substDBTerm]
    exact congrArg DBTerm.var (substDBVar_lookupDB_of_mem hx)
  | succ _ ih => simp [toDeBruijnTerm, substDBTerm, ih]
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => simp [toDeBruijnTerm, substDBTerm, ih1, ih2]

private theorem substDBTerm_toDeBruijn_of_not_mem {ns : List Nat} {x e : Nat} (t : Term)
    (hx : x ∉ ns) (he : e ∉ ns) :
    substDBTerm ns.length e (toDeBruijnTerm (ns ++ [x]) t) =
      toDeBruijnTerm ns (substTerm x (.var e) t) := by
  induction t with
  | zero => rfl
  | var v =>
    simp only [toDeBruijnTerm, substDBTerm, substTerm]
    rw [substDBVar_lookupDB_of_not_mem hx he]
    by_cases hvx : v = x
    · subst hvx; simp [toDeBruijnTerm]
    · have hne : (v == x) = false := beq_false_of_ne hvx
      simp [hne, toDeBruijnTerm]
  | succ _ ih => simp [toDeBruijnTerm, substDBTerm, substTerm, ih]
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => simp [toDeBruijnTerm, substDBTerm, substTerm, ih1, ih2]

private theorem substNumDBForm_toDeBruijn_of_mem (φ : NNFForm) :
    ∀ (ns ss : List Nat) (x e : Nat), x ∈ ns →
      substNumDBForm ns.length e (toDeBruijnNNF (ns ++ [x]) ss φ) =
        toDeBruijnNNF ns ss φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ =>
    intro ns ss x e hx
    simp [toDeBruijnNNF, substNumDBForm, substDBTerm_toDeBruijn_of_mem _ hx]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    intro ns ss x e hx
    simp [toDeBruijnNNF, substNumDBForm, ih1 ns ss x e hx, ih2 ns ss x e hx]
  | all z f ih | ex z f ih =>
    intro ns ss x e hx
    simp only [toDeBruijnNNF, substNumDBForm]
    have hbody := ih (z :: ns) ss x e (List.mem_cons_of_mem z hx)
    simp only [List.length_cons, List.cons_append] at hbody
    rw [hbody]
  | allSet Z f ih | exSet Z f ih =>
    intro ns ss x e hx
    simp only [toDeBruijnNNF, substNumDBForm]
    rw [ih ns (Z :: ss) x e hx]

theorem substNumDBForm_toDeBruijn_of_not_mem (φ : NNFForm) :
    ∀ (ns ss : List Nat) (x e : Nat),
      x ∉ ns → e ∉ ns → maxNumVarNNF φ < e →
      substNumDBForm ns.length e (toDeBruijnNNF (ns ++ [x]) ss φ) =
        toDeBruijnNNF ns ss (substNNF x (.var e) φ) := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ =>
    intro ns ss x e hx he _
    simp [toDeBruijnNNF, substNumDBForm, substNNF, substDBTerm_toDeBruijn_of_not_mem _ hx he]
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    intro ns ss x e hx he hmax
    simp only [maxNumVarNNF] at hmax
    simp [toDeBruijnNNF, substNumDBForm, substNNF,
      ih1 ns ss x e hx he (by omega), ih2 ns ss x e hx he (by omega)]
  | all z f ih | ex z f ih =>
    intro ns ss x e hx he hmax
    simp only [maxNumVarNNF] at hmax
    by_cases hzx : z = x
    · subst hzx
      simp only [toDeBruijnNNF, substNumDBForm, substNNF, beq_self_eq_true, ↓reduceIte]
      have hbody := substNumDBForm_toDeBruijn_of_mem f (z :: ns) ss z e List.mem_cons_self
      simp only [List.length_cons, List.cons_append] at hbody
      rw [hbody]
    · have hne : (z == x) = false := beq_false_of_ne hzx
      simp only [toDeBruijnNNF, substNumDBForm, substNNF, hne, Bool.false_eq_true, ↓reduceIte]
      have hx' : x ∉ z :: ns := by
        intro hmem; simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · exact hzx rfl
        · exact hx htail
      have he' : e ∉ z :: ns := by
        intro hmem; simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · omega
        · exact he htail
      have hbody := ih (z :: ns) ss x e hx' he' (by omega)
      simp only [List.length_cons, List.cons_append] at hbody
      rw [hbody]
  | allSet Z f ih | exSet Z f ih =>
    intro ns ss x e hx he hmax
    simp only [toDeBruijnNNF, substNumDBForm, substNNF]
    rw [ih ns (Z :: ss) x e hx he hmax]

private theorem substSetDBForm_toDeBruijn_of_mem (φ : NNFForm) :
    ∀ (ns ss : List Nat) (X E : Nat), X ∈ ss →
      substSetDBForm ss.length E (toDeBruijnNNF ns (ss ++ [X]) φ) =
        toDeBruijnNNF ns ss φ := by
  induction φ with
  | eq _ _ | neq _ _ => intro _ _ _ _ _; rfl
  | mem _ _ | nmem _ _ =>
    intro ns ss X E hX
    simp [toDeBruijnNNF, substSetDBForm, substDBVar_lookupDB_of_mem hX]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    intro ns ss X E hX
    simp [toDeBruijnNNF, substSetDBForm, ih1 ns ss X E hX, ih2 ns ss X E hX]
  | all z f ih | ex z f ih =>
    intro ns ss X E hX
    simp only [toDeBruijnNNF, substSetDBForm]
    rw [ih (z :: ns) ss X E hX]
  | allSet Z f ih | exSet Z f ih =>
    intro ns ss X E hX
    simp only [toDeBruijnNNF, substSetDBForm]
    have hbody := ih ns (Z :: ss) X E (List.mem_cons_of_mem Z hX)
    simp only [List.length_cons, List.cons_append] at hbody
    rw [hbody]

theorem substSetDBForm_toDeBruijn_of_not_mem (φ : NNFForm) :
    ∀ (ns ss : List Nat) (X E : Nat),
      X ∉ ss → E ∉ ss → maxSetVarNNF φ < E →
      substSetDBForm ss.length E (toDeBruijnNNF ns (ss ++ [X]) φ) =
        toDeBruijnNNF ns ss (substSetNNF X E φ) := by
  induction φ with
  | eq _ _ | neq _ _ => intro _ _ _ _ _ _ _; rfl
  | mem _ _ | nmem _ _ =>
    intro ns ss X E hX hE _
    simp only [toDeBruijnNNF, substSetDBForm, substSetNNF]
    rw [substDBVar_lookupDB_of_not_mem hX hE]
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    intro ns ss X E hX hE hmax
    simp only [maxSetVarNNF] at hmax
    simp [toDeBruijnNNF, substSetDBForm, substSetNNF,
      ih1 ns ss X E hX hE (by omega), ih2 ns ss X E hX hE (by omega)]
  | all z f ih | ex z f ih =>
    intro ns ss X E hX hE hmax
    simp only [toDeBruijnNNF, substSetDBForm, substSetNNF]
    rw [ih (z :: ns) ss X E hX hE hmax]
  | allSet Z f ih | exSet Z f ih =>
    intro ns ss X E hX hE hmax
    simp only [maxSetVarNNF] at hmax
    by_cases hZX : Z = X
    · subst hZX
      simp only [toDeBruijnNNF, substSetDBForm, substSetNNF, beq_self_eq_true, ↓reduceIte]
      have hbody := substSetDBForm_toDeBruijn_of_mem f ns (Z :: ss) Z E List.mem_cons_self
      simp only [List.length_cons, List.cons_append] at hbody
      rw [hbody]
    · have hne : (Z == X) = false := beq_false_of_ne hZX
      simp only [toDeBruijnNNF, substSetDBForm, substSetNNF, hne, Bool.false_eq_true, ↓reduceIte]
      have hX' : X ∉ Z :: ss := by
        intro hmem; simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · exact hZX rfl
        · exact hX htail
      have hE' : E ∉ Z :: ss := by
        intro hmem; simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · omega
        · exact hE htail
      have hbody := ih ns (Z :: ss) X E hX' hE' (by omega)
      simp only [List.length_cons, List.cons_append] at hbody
      rw [hbody]

/-- Opening α-equivalent numeric quantifiers with the SAME fresh eigenvariable `e` preserves
    `AlphaEquiv`. -/
theorem alphaEquiv_open_num {x y e : Nat} {a b : NNFForm}
    (hdb : toDeBruijnNNF [x] [] a = toDeBruijnNNF [y] [] b)
    (ha : maxNumVarNNF a < e) (hb : maxNumVarNNF b < e) :
    AlphaEquiv (substNNF x (.var e) a) (substNNF y (.var e) b) := by
  unfold AlphaEquiv
  have h1 := substNumDBForm_toDeBruijn_of_not_mem a [] [] x e (by simp) (by simp) ha
  have h2 := substNumDBForm_toDeBruijn_of_not_mem b [] [] y e (by simp) (by simp) hb
  simp only [List.length_nil, List.nil_append] at h1 h2
  rw [← h1, ← h2, hdb]

/-- Opening α-equivalent set quantifiers with the SAME fresh set eigenvariable `E` preserves
    `AlphaEquiv`. -/
theorem alphaEquiv_open_set {X Y E : Nat} {a b : NNFForm}
    (hdb : toDeBruijnNNF [] [X] a = toDeBruijnNNF [] [Y] b)
    (ha : maxSetVarNNF a < E) (hb : maxSetVarNNF b < E) :
    AlphaEquiv (substSetNNF X E a) (substSetNNF Y E b) := by
  unfold AlphaEquiv
  have h1 := substSetDBForm_toDeBruijn_of_not_mem a [] [] X E (by simp) (by simp) ha
  have h2 := substSetDBForm_toDeBruijn_of_not_mem b [] [] Y E (by simp) (by simp) hb
  simp only [List.length_nil, List.nil_append] at h1 h2
  rw [← h1, ← h2, hdb]

/-! ## Part 4: Constructive `RWProof` + `checkDomain` Internal α-Derivation & Proof-Lifting Kit -/

private theorem toDeBruijnTerm_nil_injective {t1 t2 : Term}
    (h : toDeBruijnTerm [] t1 = toDeBruijnTerm [] t2) : t1 = t2 := by
  induction t1 generalizing t2 with
  | zero => cases t2 <;> simp [toDeBruijnTerm] at h; rfl
  | var x =>
    cases t2 <;> simp [toDeBruijnTerm, lookupDB] at h
    exact congrArg Term.var h
  | succ _ ih =>
    cases t2 <;> simp [toDeBruijnTerm] at h
    exact congrArg Term.succ (ih h)
  | add _ _ ih1 ih2 =>
    cases t2 <;> simp [toDeBruijnTerm] at h
    rw [ih1 h.1, ih2 h.2]
  | mul _ _ ih1 ih2 =>
    cases t2 <;> simp [toDeBruijnTerm] at h
    rw [ih1 h.1, ih2 h.2]

private theorem noShadowSeq_two {f g : NNFForm}
    (hf : noShadowingNNF [] [] f = true) (hg : noShadowingNNF [] [] g = true) :
    noShadowSeq [f, g] := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact hf
  · exact hg

private theorem noShadowSeq_cons {f : NNFForm} {Γ : List NNFForm}
    (hf : noShadowingNNF [] [] f = true) (hΓ : noShadowSeq Γ) :
    noShadowSeq (f :: Γ) := by
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | htail
  · exact hf
  · exact hΓ q htail

private theorem noShadowSeq_of_sub {Γ Δ : List NNFForm}
    (hsub : ∀ f ∈ Γ, f ∈ Δ) (hΔ : noShadowSeq Δ) : noShadowSeq Γ :=
  fun f hf => hΔ f (hsub f hf)

/-- Constructive `checkDomain`-preserving helper for weakening/exchange/contraction. -/
def rwProofWk {Γ Δ : List NNFForm}
    (hsub : ∀ f ∈ Γ, f ∈ Δ) (hΔ : noShadowSeq Δ)
    (p : { q : RWProof Γ // checkDomain q }) :
    { q : RWProof Δ // checkDomain q } :=
  ⟨.wk hsub p.1, ⟨hΔ, p.2⟩⟩

private theorem nnfAstSize_pos (φ : NNFForm) : 0 < nnfAstSize φ := by
  cases φ <;> simp [nnfAstSize] <;> omega

/-- Structurally recursive computable kernel for `rwProof_of_alphaEquiv` (fuel = `nnfAstSize φ`). -/
private def rwProof_of_alphaEquiv_fuel :
    (fuel : Nat) → (φ ψ : NNFForm) →
    nnfAstSize φ ≤ fuel →
    AlphaEquiv φ ψ →
    noShadowingNNF [] [] φ = true →
    noShadowingNNF [] [] ψ = true →
    { p : RWProof [dualNNF φ, ψ] // checkDomain p }
  | 0, φ, _, hsz, _, _, _ =>
    False.elim (by have := nnfAstSize_pos φ; omega)
  | fuel + 1, φ, ψ, hsz, hα, hns1, hns2 => by
    have hns1d : noShadowingNNF [] [] (dualNNF φ) = true := by
      rw [noShadowingNNF_dualNNF]; exact hns1
    cases φ with
    | eq t1 t2 =>
      cases ψ with
      | eq s1 s2 =>
        unfold AlphaEquiv at hα
        simp only [toDeBruijnNNF, DBForm.eq.injEq] at hα
        have ht1 : t1 = s1 := toDeBruijnTerm_nil_injective hα.1
        have ht2 : t2 = s2 := toDeBruijnTerm_nil_injective hα.2
        subst ht1; subst ht2
        exact rwProofWk (Γ := [.eq t1 t2, .neq t1 t2]) (Δ := [.neq t1 t2, .eq t1 t2])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two rfl rfl)
          ⟨.ax1 [] (.eq t1 t2) rfl, noShadowSeq_two rfl rfl⟩
      | _ => exact absurd hα (by unfold AlphaEquiv; simp [toDeBruijnNNF])
    | neq t1 t2 =>
      cases ψ with
      | neq s1 s2 =>
        unfold AlphaEquiv at hα
        simp only [toDeBruijnNNF, DBForm.neq.injEq] at hα
        have ht1 : t1 = s1 := toDeBruijnTerm_nil_injective hα.1
        have ht2 : t2 = s2 := toDeBruijnTerm_nil_injective hα.2
        subst ht1; subst ht2
        exact ⟨.ax1 [] (.eq t1 t2) rfl, noShadowSeq_two rfl rfl⟩
      | _ => exact absurd hα (by unfold AlphaEquiv; simp [toDeBruijnNNF])
    | mem t X =>
      cases ψ with
      | mem s Y =>
        unfold AlphaEquiv at hα
        simp only [toDeBruijnNNF, lookupDB, DBForm.mem.injEq, DBVar.free.injEq] at hα
        have ht : t = s := toDeBruijnTerm_nil_injective hα.1
        have hXY : X = Y := hα.2
        subst ht; subst hXY
        exact rwProofWk (Γ := [.mem t X, .nmem t X]) (Δ := [.nmem t X, .mem t X])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two rfl rfl)
          ⟨.ax1 [] (.mem t X) rfl, noShadowSeq_two rfl rfl⟩
      | _ => exact absurd hα (by unfold AlphaEquiv; simp [toDeBruijnNNF])
    | nmem t X =>
      cases ψ with
      | nmem s Y =>
        unfold AlphaEquiv at hα
        simp only [toDeBruijnNNF, lookupDB, DBForm.nmem.injEq, DBVar.free.injEq] at hα
        have ht : t = s := toDeBruijnTerm_nil_injective hα.1
        have hXY : X = Y := hα.2
        subst ht; subst hXY
        exact ⟨.ax1 [] (.mem t X) rfl, noShadowSeq_two rfl rfl⟩
      | _ => exact absurd hα (by unfold AlphaEquiv; simp [toDeBruijnNNF])
    | and a1 a2 =>
      cases ψ with
      | and b1 b2 =>
        unfold AlphaEquiv at hα
        simp only [toDeBruijnNNF, DBForm.and.injEq] at hα
        simp only [noShadowingNNF, Bool.and_eq_true] at hns1 hns2
        have hsz1 : nnfAstSize a1 ≤ fuel := by simp [nnfAstSize] at hsz; omega
        have hsz2 : nnfAstSize a2 ≤ fuel := by simp [nnfAstSize] at hsz; omega
        have p1 := rwProof_of_alphaEquiv_fuel fuel a1 b1 hsz1 hα.1 hns1.1 hns2.1
        have p2 := rwProof_of_alphaEquiv_fuel fuel a2 b2 hsz2 hα.2 hns1.2 hns2.2
        have q1 : { p : RWProof [.or (dualNNF a1) (dualNNF a2), b1] // checkDomain p } :=
          ⟨.or0 [b1] (dualNNF a1) (dualNNF a2) p1.1,
           ⟨noShadowSeq_two hns1d hns2.1, p1.2⟩⟩
        have q1' := rwProofWk (Δ := [b1, .or (dualNNF a1) (dualNNF a2)])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hns2.1 hns1d) q1
        have q2 : { p : RWProof [.or (dualNNF a1) (dualNNF a2), b2] // checkDomain p } :=
          ⟨.or1 [b2] (dualNNF a1) (dualNNF a2) p2.1,
           ⟨noShadowSeq_two hns1d hns2.2, p2.2⟩⟩
        have q2' := rwProofWk (Δ := [b2, .or (dualNNF a1) (dualNNF a2)])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hns2.2 hns1d) q2
        have hnsB : noShadowingNNF [] [] (.and b1 b2) = true := by
          simp [noShadowingNNF, hns2.1, hns2.2]
        have qand : { p : RWProof [.and b1 b2, .or (dualNNF a1) (dualNNF a2)] // checkDomain p } :=
          ⟨.and [.or (dualNNF a1) (dualNNF a2)] b1 b2 q1'.1 q2'.1,
           ⟨noShadowSeq_two hnsB hns1d, q1'.2, q2'.2⟩⟩
        exact rwProofWk (Δ := [.or (dualNNF a1) (dualNNF a2), .and b1 b2])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hns1d hnsB) qand
      | _ => exact absurd hα (by unfold AlphaEquiv; simp [toDeBruijnNNF])
    | or a1 a2 =>
      cases ψ with
      | or b1 b2 =>
        unfold AlphaEquiv at hα
        simp only [toDeBruijnNNF, DBForm.or.injEq] at hα
        simp only [noShadowingNNF, Bool.and_eq_true] at hns1 hns2
        have hsz1 : nnfAstSize a1 ≤ fuel := by simp [nnfAstSize] at hsz; omega
        have hsz2 : nnfAstSize a2 ≤ fuel := by simp [nnfAstSize] at hsz; omega
        have p1 := rwProof_of_alphaEquiv_fuel fuel a1 b1 hsz1 hα.1 hns1.1 hns2.1
        have p2 := rwProof_of_alphaEquiv_fuel fuel a2 b2 hsz2 hα.2 hns1.2 hns2.2
        have hnsd1 : noShadowingNNF [] [] (dualNNF a1) = true := by
          rw [noShadowingNNF_dualNNF]; exact hns1.1
        have hnsd2 : noShadowingNNF [] [] (dualNNF a2) = true := by
          rw [noShadowingNNF_dualNNF]; exact hns1.2
        have hnsB : noShadowingNNF [] [] (.or b1 b2) = true := by
          simp [noShadowingNNF, hns2.1, hns2.2]
        have p1' := rwProofWk (Δ := [b1, dualNNF a1])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hns2.1 hnsd1) p1
        have q1 : { p : RWProof [.or b1 b2, dualNNF a1] // checkDomain p } :=
          ⟨.or0 [dualNNF a1] b1 b2 p1'.1, ⟨noShadowSeq_two hnsB hnsd1, p1'.2⟩⟩
        have q1' := rwProofWk (Δ := [dualNNF a1, .or b1 b2])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hnsd1 hnsB) q1
        have p2' := rwProofWk (Δ := [b2, dualNNF a2])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hns2.2 hnsd2) p2
        have q2 : { p : RWProof [.or b1 b2, dualNNF a2] // checkDomain p } :=
          ⟨.or1 [dualNNF a2] b1 b2 p2'.1, ⟨noShadowSeq_two hnsB hnsd2, p2'.2⟩⟩
        have q2' := rwProofWk (Δ := [dualNNF a2, .or b1 b2])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hnsd2 hnsB) q2
        exact ⟨.and [.or b1 b2] (dualNNF a1) (dualNNF a2) q1'.1 q2'.1,
               ⟨noShadowSeq_two hns1d hnsB, q1'.2, q2'.2⟩⟩
      | _ => exact absurd hα (by unfold AlphaEquiv; simp [toDeBruijnNNF])
    | all x a =>
      cases ψ with
      | all y b =>
        unfold AlphaEquiv at hα
        simp only [toDeBruijnNNF, DBForm.all.injEq] at hα
        let e := max (maxNumVarNNF (.all x a)) (maxNumVarNNF (.all y b)) + 1
        have ha_lt : maxNumVarNNF a < e := by simp only [e, maxNumVarNNF]; omega
        have hb_lt : maxNumVarNNF b < e := by simp only [e, maxNumVarNNF]; omega
        have hα_open : AlphaEquiv (substNNF x (.var e) a) (substNNF y (.var e) b) :=
          alphaEquiv_open_num hα ha_lt hb_lt
        have hnsa : noShadowingNNF [] [] (substNNF x (.var e) a) = true := by
          rw [noShadowingNNF_substNNF]
          simp only [noShadowingNNF, Bool.and_eq_true] at hns1
          exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hns1.2
        have hnsb : noShadowingNNF [] [] (substNNF y (.var e) b) = true := by
          rw [noShadowingNNF_substNNF]
          simp only [noShadowingNNF, Bool.and_eq_true] at hns2
          exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hns2.2
        have hsz_sub : nnfAstSize (substNNF x (.var e) a) ≤ fuel := by
          rw [nnfAstSize_substNNF_var]; simp [nnfAstSize] at hsz; omega
        have psub := rwProof_of_alphaEquiv_fuel fuel
          (substNNF x (.var e) a) (substNNF y (.var e) b) hsz_sub hα_open hnsa hnsb
        have hsub_eq : dualNNF (substNNF x (.var e) a) = substNNF x (.var e) (dualNNF a) :=
          substNNF_dualNNF x (.var e) a
        have psub' : { p : RWProof [substNNF x (.var e) (dualNNF a), substNNF y (.var e) b] //
            checkDomain p } := hsub_eq ▸ psub
        have hfree_ex : freeForTermNNF x (.var e) (dualNNF a) = true :=
          freeForTermNNF_var_of_gt_maxNumVar (by rw [maxNumVarNNF_dualNNF]; exact ha_lt)
        have pex : { p : RWProof [.ex x (dualNNF a), substNNF y (.var e) b] // checkDomain p } :=
          ⟨.exNum [substNNF y (.var e) b] x (dualNNF a) (.var e) hfree_ex psub'.1,
           ⟨noShadowSeq_two hns1d hnsb, psub'.2⟩⟩
        have pex' := rwProofWk (Δ := [substNNF y (.var e) b, .ex x (dualNNF a)])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hnsb hns1d) pex
        have hfree_all : freeForTermNNF y (.var e) b = true :=
          freeForTermNNF_var_of_gt_maxNumVar hb_lt
        have he_side : ∀ q ∈ [.ex x (dualNNF a)], e ∉ freeVarsNNF q := by
          intro q hq hmem
          simp only [List.mem_singleton] at hq
          subst hq
          have hle := freeVarsNNF_le_maxNumVarNNF hmem
          change maxNumVarNNF (dualNNF (.all x a)) ≥ e at hle
          rw [maxNumVarNNF_dualNNF] at hle
          simp only [e] at hle
          omega
        have he_f : e ∉ freeVarsNNF (.all y b) := by
          intro hmem
          have hle := freeVarsNNF_le_maxNumVarNNF hmem
          simp only [e] at hle
          omega
        have pall : { p : RWProof [.all y b, .ex x (dualNNF a)] // checkDomain p } :=
          ⟨.allNum [.ex x (dualNNF a)] y b e hfree_all he_side he_f pex'.1,
           ⟨noShadowSeq_two hns2 hns1d, pex'.2⟩⟩
        exact rwProofWk (Δ := [.ex x (dualNNF a), .all y b])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hns1d hns2) pall
      | _ => exact absurd hα (by unfold AlphaEquiv; simp [toDeBruijnNNF])
    | ex x a =>
      cases ψ with
      | ex y b =>
        unfold AlphaEquiv at hα
        simp only [toDeBruijnNNF, DBForm.ex.injEq] at hα
        let e := max (maxNumVarNNF (.ex x a)) (maxNumVarNNF (.ex y b)) + 1
        have ha_lt : maxNumVarNNF a < e := by simp only [e, maxNumVarNNF]; omega
        have hb_lt : maxNumVarNNF b < e := by simp only [e, maxNumVarNNF]; omega
        have hα_open : AlphaEquiv (substNNF x (.var e) a) (substNNF y (.var e) b) :=
          alphaEquiv_open_num hα ha_lt hb_lt
        have hnsa : noShadowingNNF [] [] (substNNF x (.var e) a) = true := by
          rw [noShadowingNNF_substNNF]
          simp only [noShadowingNNF, Bool.and_eq_true] at hns1
          exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hns1.2
        have hnsb : noShadowingNNF [] [] (substNNF y (.var e) b) = true := by
          rw [noShadowingNNF_substNNF]
          simp only [noShadowingNNF, Bool.and_eq_true] at hns2
          exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hns2.2
        have hsz_sub : nnfAstSize (substNNF x (.var e) a) ≤ fuel := by
          rw [nnfAstSize_substNNF_var]; simp [nnfAstSize] at hsz; omega
        have psub := rwProof_of_alphaEquiv_fuel fuel
          (substNNF x (.var e) a) (substNNF y (.var e) b) hsz_sub hα_open hnsa hnsb
        have hsub_eq : dualNNF (substNNF x (.var e) a) = substNNF x (.var e) (dualNNF a) :=
          substNNF_dualNNF x (.var e) a
        have hnsad : noShadowingNNF [] [] (substNNF x (.var e) (dualNNF a)) = true := by
          rw [← hsub_eq, noShadowingNNF_dualNNF]; exact hnsa
        have psub' : { p : RWProof [substNNF x (.var e) (dualNNF a), substNNF y (.var e) b] //
            checkDomain p } := hsub_eq ▸ psub
        have psub_sw := rwProofWk (Δ := [substNNF y (.var e) b, substNNF x (.var e) (dualNNF a)])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hnsb hnsad) psub'
        have hfree_ex : freeForTermNNF y (.var e) b = true :=
          freeForTermNNF_var_of_gt_maxNumVar hb_lt
        have pex : { p : RWProof [.ex y b, substNNF x (.var e) (dualNNF a)] // checkDomain p } :=
          ⟨.exNum [substNNF x (.var e) (dualNNF a)] y b (.var e) hfree_ex psub_sw.1,
           ⟨noShadowSeq_two hns2 hnsad, psub_sw.2⟩⟩
        have pex' := rwProofWk (Δ := [substNNF x (.var e) (dualNNF a), .ex y b])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hnsad hns2) pex
        have hfree_all : freeForTermNNF x (.var e) (dualNNF a) = true :=
          freeForTermNNF_var_of_gt_maxNumVar (by rw [maxNumVarNNF_dualNNF]; exact ha_lt)
        have he_side : ∀ q ∈ [.ex y b], e ∉ freeVarsNNF q := by
          intro q hq hmem
          simp only [List.mem_singleton] at hq
          subst hq
          have hle := freeVarsNNF_le_maxNumVarNNF hmem
          simp only [e] at hle
          omega
        have he_f : e ∉ freeVarsNNF (.all x (dualNNF a)) := by
          intro hmem
          have hle := freeVarsNNF_le_maxNumVarNNF hmem
          change maxNumVarNNF (dualNNF (.ex x a)) ≥ e at hle
          rw [maxNumVarNNF_dualNNF] at hle
          simp only [e] at hle
          omega
        exact ⟨.allNum [.ex y b] x (dualNNF a) e hfree_all he_side he_f pex'.1,
               ⟨noShadowSeq_two hns1d hns2, pex'.2⟩⟩
      | _ => exact absurd hα (by unfold AlphaEquiv; simp [toDeBruijnNNF])
    | allSet X a =>
      cases ψ with
      | allSet Y b =>
        unfold AlphaEquiv at hα
        simp only [toDeBruijnNNF, DBForm.allSet.injEq] at hα
        let E := max (maxSetVarNNF (.allSet X a)) (maxSetVarNNF (.allSet Y b)) + 1
        have ha_lt : maxSetVarNNF a < E := by simp only [E, maxSetVarNNF]; omega
        have hb_lt : maxSetVarNNF b < E := by simp only [E, maxSetVarNNF]; omega
        have hα_open : AlphaEquiv (substSetNNF X E a) (substSetNNF Y E b) :=
          alphaEquiv_open_set hα ha_lt hb_lt
        have hnsa : noShadowingNNF [] [] (substSetNNF X E a) = true := by
          rw [noShadowingNNF_substSetNNF]
          simp only [noShadowingNNF, Bool.and_eq_true] at hns1
          exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hns1.2
        have hnsb : noShadowingNNF [] [] (substSetNNF Y E b) = true := by
          rw [noShadowingNNF_substSetNNF]
          simp only [noShadowingNNF, Bool.and_eq_true] at hns2
          exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hns2.2
        have hsz_sub : nnfAstSize (substSetNNF X E a) ≤ fuel := by
          rw [nnfAstSize_substSetNNF]; simp [nnfAstSize] at hsz; omega
        have psub := rwProof_of_alphaEquiv_fuel fuel
          (substSetNNF X E a) (substSetNNF Y E b) hsz_sub hα_open hnsa hnsb
        have hsub_eq : dualNNF (substSetNNF X E a) = substSetNNF X E (dualNNF a) :=
          substSetNNF_dualNNF X E a
        have psub' : { p : RWProof [substSetNNF X E (dualNNF a), substSetNNF Y E b] //
            checkDomain p } := hsub_eq ▸ psub
        have hfree_ex : freeForSetNNF X E (dualNNF a) = true :=
          freeForSetNNF_of_gt_maxSetVar (by rw [maxSetVarNNF_dualNNF]; exact ha_lt)
        have pex : { p : RWProof [.exSet X (dualNNF a), substSetNNF Y E b] // checkDomain p } :=
          ⟨.exSet [substSetNNF Y E b] X (dualNNF a) E hfree_ex psub'.1,
           ⟨noShadowSeq_two hns1d hnsb, psub'.2⟩⟩
        have pex' := rwProofWk (Δ := [substSetNNF Y E b, .exSet X (dualNNF a)])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hnsb hns1d) pex
        have hfree_all : freeForSetNNF Y E b = true :=
          freeForSetNNF_of_gt_maxSetVar hb_lt
        have hE_side : ∀ q ∈ [.exSet X (dualNNF a)], E ∉ freeSetVarsNNF q := by
          intro q hq hmem
          simp only [List.mem_singleton] at hq
          subst hq
          have hle := freeSetVarsNNF_le_maxSetVarNNF hmem
          change maxSetVarNNF (dualNNF (.allSet X a)) ≥ E at hle
          rw [maxSetVarNNF_dualNNF] at hle
          simp only [E] at hle
          omega
        have hE_f : E ∉ freeSetVarsNNF (.allSet Y b) := by
          intro hmem
          have hle := freeSetVarsNNF_le_maxSetVarNNF hmem
          simp only [E] at hle
          omega
        have pall : { p : RWProof [.allSet Y b, .exSet X (dualNNF a)] // checkDomain p } :=
          ⟨.allSet [.exSet X (dualNNF a)] Y b E hfree_all hE_side hE_f pex'.1,
           ⟨noShadowSeq_two hns2 hns1d, pex'.2⟩⟩
        exact rwProofWk (Δ := [.exSet X (dualNNF a), .allSet Y b])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hns1d hns2) pall
      | _ => exact absurd hα (by unfold AlphaEquiv; simp [toDeBruijnNNF])
    | exSet X a =>
      cases ψ with
      | exSet Y b =>
        unfold AlphaEquiv at hα
        simp only [toDeBruijnNNF, DBForm.exSet.injEq] at hα
        let E := max (maxSetVarNNF (.exSet X a)) (maxSetVarNNF (.exSet Y b)) + 1
        have ha_lt : maxSetVarNNF a < E := by simp only [E, maxSetVarNNF]; omega
        have hb_lt : maxSetVarNNF b < E := by simp only [E, maxSetVarNNF]; omega
        have hα_open : AlphaEquiv (substSetNNF X E a) (substSetNNF Y E b) :=
          alphaEquiv_open_set hα ha_lt hb_lt
        have hnsa : noShadowingNNF [] [] (substSetNNF X E a) = true := by
          rw [noShadowingNNF_substSetNNF]
          simp only [noShadowingNNF, Bool.and_eq_true] at hns1
          exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hns1.2
        have hnsb : noShadowingNNF [] [] (substSetNNF Y E b) = true := by
          rw [noShadowingNNF_substSetNNF]
          simp only [noShadowingNNF, Bool.and_eq_true] at hns2
          exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hns2.2
        have hsz_sub : nnfAstSize (substSetNNF X E a) ≤ fuel := by
          rw [nnfAstSize_substSetNNF]; simp [nnfAstSize] at hsz; omega
        have psub := rwProof_of_alphaEquiv_fuel fuel
          (substSetNNF X E a) (substSetNNF Y E b) hsz_sub hα_open hnsa hnsb
        have hsub_eq : dualNNF (substSetNNF X E a) = substSetNNF X E (dualNNF a) :=
          substSetNNF_dualNNF X E a
        have hnsad : noShadowingNNF [] [] (substSetNNF X E (dualNNF a)) = true := by
          rw [← hsub_eq, noShadowingNNF_dualNNF]; exact hnsa
        have psub' : { p : RWProof [substSetNNF X E (dualNNF a), substSetNNF Y E b] //
            checkDomain p } := hsub_eq ▸ psub
        have psub_sw := rwProofWk (Δ := [substSetNNF Y E b, substSetNNF X E (dualNNF a)])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hnsb hnsad) psub'
        have hfree_ex : freeForSetNNF Y E b = true :=
          freeForSetNNF_of_gt_maxSetVar hb_lt
        have pex : { p : RWProof [.exSet Y b, substSetNNF X E (dualNNF a)] // checkDomain p } :=
          ⟨.exSet [substSetNNF X E (dualNNF a)] Y b E hfree_ex psub_sw.1,
           ⟨noShadowSeq_two hns2 hnsad, psub_sw.2⟩⟩
        have pex' := rwProofWk (Δ := [substSetNNF X E (dualNNF a), .exSet Y b])
          (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_two hnsad hns2) pex
        have hfree_all : freeForSetNNF X E (dualNNF a) = true :=
          freeForSetNNF_of_gt_maxSetVar (by rw [maxSetVarNNF_dualNNF]; exact ha_lt)
        have hE_side : ∀ q ∈ [.exSet Y b], E ∉ freeSetVarsNNF q := by
          intro q hq hmem
          simp only [List.mem_singleton] at hq
          subst hq
          have hle := freeSetVarsNNF_le_maxSetVarNNF hmem
          simp only [E] at hle
          omega
        have hE_f : E ∉ freeSetVarsNNF (.allSet X (dualNNF a)) := by
          intro hmem
          have hle := freeSetVarsNNF_le_maxSetVarNNF hmem
          change maxSetVarNNF (dualNNF (.exSet X a)) ≥ E at hle
          rw [maxSetVarNNF_dualNNF] at hle
          simp only [E] at hle
          omega
        exact ⟨.allSet [.exSet Y b] X (dualNNF a) E hfree_all hE_side hE_f pex'.1,
               ⟨noShadowSeq_two hns1d hns2, pex'.2⟩⟩
      | _ => exact absurd hα (by unfold AlphaEquiv; simp [toDeBruijnNNF])

/-- **Main Internal α-Derivability Theorem (`rwProof_of_alphaEquiv`):**
    For EVERY pair of shadowing-free α-equivalent NNF formulas `φ, ψ`, we constructively and
    computably produce an internal `RWProof [dualNNF φ, ψ]` satisfying `checkDomain`! -/
def rwProof_of_alphaEquiv (φ ψ : NNFForm)
    (hα : AlphaEquiv φ ψ)
    (hns1 : noShadowingNNF [] [] φ = true)
    (hns2 : noShadowingNNF [] [] ψ = true) :
    { p : RWProof [dualNNF φ, ψ] // checkDomain p } :=
  rwProof_of_alphaEquiv_fuel (nnfAstSize φ) φ ψ (Nat.le_refl _) hα hns1 hns2

/-- Generalized tautology lemma: EVERY shadowing-free NNF formula `φ` has a constructive
    `checkDomain`-valid `RWProof [dualNNF φ, φ]`. -/
def rwProof_alpha_tautology (φ : NNFForm) (hns : noShadowingNNF [] [] φ = true) :
    { p : RWProof [dualNNF φ, φ] // checkDomain p } :=
  rwProof_of_alphaEquiv φ φ (alphaEquiv_refl φ) hns hns

/-- Head α-conversion rule inside `RWProof` preserving `checkDomain`:
    replace `φ` at the head of a sequent with ANY shadowing-free α-equivalent formula `ψ`. -/
def rwProof_alpha_convert_head {φ ψ : NNFForm} {side : List NNFForm}
    (p : RWProof (φ :: side)) (hp : checkDomain p)
    (hα : AlphaEquiv φ ψ)
    (hnsφ : noShadowingNNF [] [] φ = true)
    (hnsψ : noShadowingNNF [] [] ψ = true)
    (hns_side : noShadowSeq side) :
    { p' : RWProof (ψ :: side) // checkDomain p' } :=
  let hns_out : noShadowSeq (ψ :: side) := noShadowSeq_cons hnsψ hns_side
  let hnsφd : noShadowingNNF [] [] (dualNNF φ) = true := by
    rw [noShadowingNNF_dualNNF]; exact hnsφ
  let p_left : { q : RWProof (φ :: ψ :: side) // checkDomain q } :=
    rwProofWk (Γ := φ :: side) (Δ := φ :: ψ :: side)
      (fun f hf => by
        simp only [List.mem_cons] at hf ⊢
        rcases hf with rfl | htail
        · exact Or.inl rfl
        · exact Or.inr (Or.inr htail))
      (noShadowSeq_cons hnsφ hns_out) ⟨p, hp⟩
  let bridge := rwProof_of_alphaEquiv φ ψ hα hnsφ hnsψ
  let p_right : { q : RWProof (dualNNF φ :: ψ :: side) // checkDomain q } :=
    rwProofWk (Γ := [dualNNF φ, ψ]) (Δ := dualNNF φ :: ψ :: side)
      (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
        rcases hf with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
      (noShadowSeq_cons hnsφd hns_out) bridge
  ⟨.cut (ψ :: side) φ p_left.1 p_right.1, ⟨hns_out, p_left.2, p_right.2⟩⟩

/-- Map an entire sequent `Γ` pointwise to shadowing-free α-equivalent formulas `Γ.map f`,
    preserving `RWProof` and `checkDomain`. -/
private def rwProof_alpha_convert_map_aux (f : NNFForm → NNFForm) :
    ∀ (xs acc : List NNFForm),
      (p : RWProof (xs ++ acc)) → checkDomain p →
      noShadowSeq xs → noShadowSeq acc →
      (∀ φ ∈ xs, AlphaEquiv φ (f φ)) →
      noShadowSeq (xs.map f) →
      { p' : RWProof (xs.map f ++ acc) // checkDomain p' }
  | [], acc, p, hp, _, _, _, _ => ⟨p, hp⟩
  | φ :: rest, acc, p, hp, hns_xs, hns_acc, hα, hns_map =>
    let hnsφ : noShadowingNNF [] [] φ = true := hns_xs φ List.mem_cons_self
    let hns_rest : noShadowSeq rest := fun q hq => hns_xs q (List.mem_cons_of_mem φ hq)
    let hns_fφ : noShadowingNNF [] [] (f φ) = true := hns_map (f φ) List.mem_cons_self
    let hns_map_rest : noShadowSeq (rest.map f) :=
      fun q hq => hns_map q (List.mem_cons_of_mem (f φ) hq)
    let hns_tail : noShadowSeq (rest ++ acc) := fun q hq => by
      rcases List.mem_append.mp hq with hr | ha
      · exact hns_rest q hr
      · exact hns_acc q ha
    let p1 := rwProof_alpha_convert_head (side := rest ++ acc) p hp
      (hα φ List.mem_cons_self) hnsφ hns_fφ hns_tail
    let hns_acc' : noShadowSeq (f φ :: acc) := noShadowSeq_cons hns_fφ hns_acc
    let hns_perm1 : noShadowSeq (rest ++ (f φ :: acc)) := fun q hq => by
      rcases List.mem_append.mp hq with hr | ha
      · exact hns_rest q hr
      · exact hns_acc' q ha
    let p2 := rwProofWk (Γ := f φ :: (rest ++ acc)) (Δ := rest ++ (f φ :: acc))
      (fun q hq => by
        simp only [List.mem_cons, List.mem_append] at hq ⊢
        rcases hq with rfl | hr | ha
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hr
        · exact Or.inr (Or.inr ha))
      hns_perm1 p1
    let p3 := rwProof_alpha_convert_map_aux f rest (f φ :: acc) p2.1 p2.2
      hns_rest hns_acc' (fun q hq => hα q (List.mem_cons_of_mem φ hq)) hns_map_rest
    let hns_final : noShadowSeq (f φ :: rest.map f ++ acc) := fun q hq => by
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | hm | ha
      · exact hns_fφ
      · exact hns_map_rest q hm
      · exact hns_acc q ha
    rwProofWk (Γ := rest.map f ++ (f φ :: acc)) (Δ := (f φ :: rest.map f) ++ acc)
      (fun q hq => by
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hq ⊢
        rcases hq with hm | rfl | ha
        · exact Or.inr (Or.inl hm)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ha))
      hns_final p3

/-- Pointwise sequent α-conversion preserving `RWProof` and `checkDomain`. -/
def rwProof_alpha_convert_map {Γ : List NNFForm} (f : NNFForm → NNFForm)
    (p : RWProof Γ) (hp : checkDomain p)
    (hnsΓ : noShadowSeq Γ)
    (hα : ∀ φ ∈ Γ, AlphaEquiv φ (f φ))
    (hnsF : noShadowSeq (Γ.map f)) :
    { p' : RWProof (Γ.map f) // checkDomain p' } :=
  let p0 : { q : RWProof (Γ ++ []) // checkDomain q } := by
    rw [List.append_nil]; exact ⟨p, hp⟩
  let res := rwProof_alpha_convert_map_aux f Γ [] p0.1 p0.2 hnsΓ
    (fun _ h => by cases h) hα hnsF
  by rw [List.append_nil] at res; exact res

/-- Lift ANY `checkDomain` proof of `Γ` to `alphaNormSeq Γ` (`checkDomain`-preserving). -/
def rwProof_lift_to_alphaNormSeq {Γ : List NNFForm}
    (p : RWProof Γ) (hp : checkDomain p) (hnsΓ : noShadowSeq Γ) :
    { p' : RWProof (alphaNormSeq Γ) // checkDomain p' } :=
  rwProof_alpha_convert_map alphaNormNNF p hp hnsΓ
    (fun φ _ => alphaEquiv_symm (alphaEquiv_alphaNormNNF φ))
    (alphaNormSeq_noShadowSeq Γ)

/-- Lift ANY `checkDomain` proof of `Γ` to `canonAlphaNormSeq Γ` (`checkDomain`-preserving). -/
def rwProof_lift_to_canonAlphaNormSeq {Γ : List NNFForm}
    (p : RWProof Γ) (hp : checkDomain p) (hnsΓ : noShadowSeq Γ) :
    { p' : RWProof (canonAlphaNormSeq Γ) // checkDomain p' } :=
  rwProof_alpha_convert_map canonAlphaNormNNF p hp hnsΓ
    (fun φ _ => alphaEquiv_symm (alphaEquiv_canonAlphaNormNNF φ))
    (canonAlphaNormSeq_noShadowSeq Γ)

private def rwProof_pullback_from_map_aux (f : NNFForm → NNFForm) :
    ∀ (xs acc : List NNFForm),
      (q : RWProof (xs.map f ++ acc)) → checkDomain q →
      noShadowSeq xs → noShadowSeq acc →
      (∀ φ ∈ xs, AlphaEquiv (f φ) φ) →
      noShadowSeq (xs.map f) →
      { q' : RWProof (xs ++ acc) // checkDomain q' }
  | [], acc, q, hq, _, _, _, _ => ⟨q, hq⟩
  | a :: as, acc, q, hq, hnsa_xs, hns_acc, hα, hns_map =>
    let hnsa : noShadowingNNF [] [] a = true := hnsa_xs a List.mem_cons_self
    let hns_as : noShadowSeq as := fun r hr => hnsa_xs r (List.mem_cons_of_mem a hr)
    let hns_fa : noShadowingNNF [] [] (f a) = true := hns_map (f a) List.mem_cons_self
    let hns_map_as : noShadowSeq (as.map f) :=
      fun r hr => hns_map r (List.mem_cons_of_mem (f a) hr)
    let hns_tail : noShadowSeq (as.map f ++ acc) := fun r hr => by
      rcases List.mem_append.mp hr with hl | hr'
      · exact hns_map_as r hl
      · exact hns_acc r hr'
    let q1 := rwProof_alpha_convert_head (side := as.map f ++ acc) q hq
      (hα a List.mem_cons_self) hns_fa hnsa hns_tail
    let hns_acc' := noShadowSeq_cons hnsa hns_acc
    let hns_p1 : noShadowSeq (as.map f ++ (a :: acc)) := fun r hr => by
      rcases List.mem_append.mp hr with hl | hr'
      · exact hns_map_as r hl
      · exact hns_acc' r hr'
    let q2 := rwProofWk (Γ := a :: (as.map f ++ acc)) (Δ := as.map f ++ (a :: acc))
      (fun r hr => by
        simp only [List.mem_cons, List.mem_append] at hr ⊢
        rcases hr with rfl | hl | hr'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hl
        · exact Or.inr (Or.inr hr'))
      hns_p1 q1
    let q3 := rwProof_pullback_from_map_aux f as (a :: acc) q2.1 q2.2 hns_as hns_acc'
      (fun r hr => hα r (List.mem_cons_of_mem a hr)) hns_map_as
    let hns_out : noShadowSeq ((a :: as) ++ acc) := fun r hr => by
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hr
      rcases hr with rfl | hl | hr'
      · exact hnsa
      · exact hns_as r hl
      · exact hns_acc r hr'
    rwProofWk (Γ := as ++ (a :: acc)) (Δ := (a :: as) ++ acc)
      (fun r hr => by
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hr ⊢
        rcases hr with hl | rfl | hr'
        · exact Or.inr (Or.inl hl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hr'))
      hns_out q3

/-- Pull back a `checkDomain` proof of `alphaNormSeq Γ` to any shadowing-free target `Γ`
    (e.g. a clean target theorem `[∃ u, I(u)]`). -/
def rwProof_pullback_from_alphaNormSeq {Γ : List NNFForm}
    (p : RWProof (alphaNormSeq Γ)) (hp : checkDomain p) (hnsΓ : noShadowSeq Γ) :
    { p' : RWProof Γ // checkDomain p' } :=
  let p0 : { q : RWProof (Γ.map alphaNormNNF ++ []) // checkDomain q } := by
    rw [List.append_nil]; exact ⟨p, hp⟩
  let res := rwProof_pullback_from_map_aux alphaNormNNF Γ [] p0.1 p0.2 hnsΓ
    (fun _ h => by cases h) (fun φ _ => alphaEquiv_alphaNormNNF φ) (alphaNormSeq_noShadowSeq Γ)
  by rw [List.append_nil] at res; exact res

/-- Pull back a `checkDomain` proof of `canonAlphaNormSeq Γ` to any shadowing-free target `Γ`. -/
def rwProof_pullback_from_canonAlphaNormSeq {Γ : List NNFForm}
    (p : RWProof (canonAlphaNormSeq Γ)) (hp : checkDomain p) (hnsΓ : noShadowSeq Γ) :
    { p' : RWProof Γ // checkDomain p' } :=
  let p0 : { q : RWProof (Γ.map canonAlphaNormNNF ++ []) // checkDomain q } := by
    rw [List.append_nil]; exact ⟨p, hp⟩
  let res := rwProof_pullback_from_map_aux canonAlphaNormNNF Γ [] p0.1 p0.2 hnsΓ
    (fun _ h => by cases h) (fun φ _ => alphaEquiv_canonAlphaNormNNF φ)
    (canonAlphaNormSeq_noShadowSeq Γ)
  by rw [List.append_nil] at res; exact res

/-- Zero-overhead cut across `alphaNormNNF A` and `alphaNormNNF (dualNNF A)`:
    exact `checkDomain` preservation AND zero extra `RWProof` nodes beyond the single `Cut`! -/
def rwProof_cut_alpha_normalized {A : NNFForm} {side : List NNFForm}
    (p1 : RWProof (alphaNormNNF A :: side)) (hp1 : checkDomain p1)
    (p2 : RWProof (alphaNormNNF (dualNNF A) :: side)) (hp2 : checkDomain p2)
    (hns_side : noShadowSeq side) :
    { p : RWProof side // checkDomain p } :=
  let p2' : { q : RWProof (dualNNF (alphaNormNNF A) :: side) // checkDomain q } :=
    alphaNormNNF_dualNNF A ▸ ⟨p2, hp2⟩
  ⟨.cut side (alphaNormNNF A) p1 p2'.1, ⟨hns_side, hp1, p2'.2⟩⟩

/-- Exact `rwLen` identity for `rwProof_cut_alpha_normalized` (zero bridging overhead!). -/
theorem rwProof_cut_alpha_normalized_rwLen {A : NNFForm} {side : List NNFForm}
    (p1 : RWProof (alphaNormNNF A :: side)) (hp1 : checkDomain p1)
    (p2 : RWProof (alphaNormNNF (dualNNF A) :: side)) (hp2 : checkDomain p2)
    (hns_side : noShadowSeq side) :
    rwLen (rwProof_cut_alpha_normalized p1 hp1 p2 hp2 hns_side).1 =
      "Cut".length + seqWidth side + groupWidth [nnfLen (alphaNormNNF A)] + seqWidth side +
        3 + rwLen p1 + rwLen p2 := by
  unfold rwProof_cut_alpha_normalized
  dsimp only
  have hcast : ∀ {f g : NNFForm} (h : f = g) (q : RWProof (f :: side)) (hq : checkDomain q),
      rwLen (h ▸ (⟨q, hq⟩ : { r : RWProof (f :: side) // checkDomain r })).1 = rwLen q := by
    intro f g h q hq; subst h; rfl
  simp only [rwLen, hcast]

/-- Zero-overhead cross-shard cut using `canonAlphaNormNNF`:
    even when Shard 1 proves `canonAlphaNormNNF A :: side` and Shard 2 proves
    `canonAlphaNormNNF (dualNNF B) :: side` for DIFFERENT α-equivalent formulas `A ~_α B`,
    canonical confluence collapses both cut formulas identically with ZERO bridging rules! -/
def rwProof_cut_canonAlphaNorm {A B : NNFForm} {side : List NNFForm}
    (hα : AlphaEquiv A B)
    (p1 : RWProof (canonAlphaNormNNF A :: side)) (hp1 : checkDomain p1)
    (p2 : RWProof (canonAlphaNormNNF (dualNNF B) :: side)) (hp2 : checkDomain p2)
    (hns_side : noShadowSeq side) :
    { p : RWProof side // checkDomain p } :=
  let heq : canonAlphaNormNNF (dualNNF B) = dualNNF (canonAlphaNormNNF A) :=
    (canonAlphaNormNNF_eq_of_alphaEquiv (alphaEquiv_dualNNF (alphaEquiv_symm hα))).trans
      (canonAlphaNormNNF_dualNNF A)
  let p2' : { q : RWProof (dualNNF (canonAlphaNormNNF A) :: side) // checkDomain q } :=
    heq ▸ ⟨p2, hp2⟩
  ⟨.cut side (canonAlphaNormNNF A) p1 p2'.1, ⟨hns_side, hp1, p2'.2⟩⟩

/-- Exact `rwLen` identity for `rwProof_cut_canonAlphaNorm` (zero bridging overhead!). -/
theorem rwProof_cut_canonAlphaNorm_rwLen {A B : NNFForm} {side : List NNFForm}
    (hα : AlphaEquiv A B)
    (p1 : RWProof (canonAlphaNormNNF A :: side)) (hp1 : checkDomain p1)
    (p2 : RWProof (canonAlphaNormNNF (dualNNF B) :: side)) (hp2 : checkDomain p2)
    (hns_side : noShadowSeq side) :
    rwLen (rwProof_cut_canonAlphaNorm hα p1 hp1 p2 hp2 hns_side).1 =
      "Cut".length + seqWidth side + groupWidth [nnfLen (canonAlphaNormNNF A)] + seqWidth side +
        3 + rwLen p1 + rwLen p2 := by
  unfold rwProof_cut_canonAlphaNorm
  dsimp only
  have hcast : ∀ {f g : NNFForm} (h : f = g) (q : RWProof (f :: side)) (hq : checkDomain q),
      rwLen (h ▸ (⟨q, hq⟩ : { r : RWProof (f :: side) // checkDomain r })).1 = rwLen q := by
    intro f g h q hq; subst h; rfl
  simp only [rwLen, hcast]

/-- Direct cut across arbitrary shadowing-free α-equivalent formulas `A ~_α B`
    (without normalizing either shard beforehand), via internal α-conversion + `Cut`. -/
def rwProof_cut_alphaEquiv {A B : NNFForm} {side : List NNFForm}
    (hα : AlphaEquiv A B)
    (p1 : RWProof (A :: side)) (hp1 : checkDomain p1)
    (p2 : RWProof (dualNNF B :: side)) (hp2 : checkDomain p2)
    (hnsA : noShadowingNNF [] [] A = true)
    (hnsB : noShadowingNNF [] [] B = true)
    (hns_side : noShadowSeq side) :
    { p : RWProof side // checkDomain p } :=
  let p1' := rwProof_alpha_convert_head p1 hp1 hα hnsA hnsB hns_side
  ⟨.cut side B p1'.1 p2, ⟨hns_side, p1'.2, hp2⟩⟩

/-! ## Part 5: Concrete `F-SHADOW-01` Kernel Witness & Confluence Smoke Test -/

/-- Two α-equivalent variants of the `F-SHADOW-01` (`v2733` + `V5`) shadowing pattern:
    Shard 1 binds `2733` inside `2733`; Shard 2 binds `4000` inside `9000` (different IDs!). -/
def fShadowShard1 : NNFForm :=
  .all 2733 (.allSet 5 (.or (.ex 2733 (.eq (.var 2733) (.var 0)))
                            (.exSet 5 (.mem (.var 2733) 5))))

def fShadowShard2 : NNFForm :=
  .all 9000 (.allSet 17 (.or (.ex 4000 (.eq (.var 4000) (.var 0)))
                             (.exSet 88 (.mem (.var 9000) 88))))

theorem fShadow_shards_alphaEquiv : AlphaEquiv fShadowShard1 fShadowShard2 := by
  decide

theorem fShadow_shards_canon_identical :
    canonAlphaNormNNF fShadowShard1 = canonAlphaNormNNF fShadowShard2 :=
  canonAlphaNormNNF_eq_of_alphaEquiv fShadow_shards_alphaEquiv

theorem fShadow_shards_canon_dual_match :
    canonAlphaNormNNF (dualNNF fShadowShard2) = dualNNF (canonAlphaNormNNF fShadowShard1) := by
  rw [canonAlphaNormNNF_dualNNF, fShadow_shards_canon_identical]

theorem fShadow_shards_canon_noShadow :
    noShadowingNNF [] [] (canonAlphaNormNNF fShadowShard1) = true :=
  canonAlphaNormNNF_noShadowing fShadowShard1

/-- Concrete `checkDomain`-valid internal `RWProof` bridging the two distinct α-normalized
    forms `alphaNormNNF fShadowShard1` and `alphaNormNNF fShadowShard2`! -/
def fShadow_internal_bridge :
    { p : RWProof [dualNNF (alphaNormNNF fShadowShard1), alphaNormNNF fShadowShard2] //
        checkDomain p } :=
  rwProof_of_alphaEquiv (alphaNormNNF fShadowShard1) (alphaNormNNF fShadowShard2)
    (alphaEquiv_trans (alphaEquiv_alphaNormNNF fShadowShard1)
      (alphaEquiv_trans fShadow_shards_alphaEquiv
        (alphaEquiv_symm (alphaEquiv_alphaNormNNF fShadowShard2))))
    (alphaNormNNF_noShadowing fShadowShard1)
    (alphaNormNNF_noShadowing fShadowShard2)

theorem fShadow_internal_bridge_checkDomain : checkDomain fShadow_internal_bridge.1 :=
  fShadow_internal_bridge.2

end ProtocolC.AlphaNormProofLifting
