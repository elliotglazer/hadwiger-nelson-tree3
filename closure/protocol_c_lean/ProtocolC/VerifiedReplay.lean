/-
  Protocol C — Agent 4 (`PC-4`): Verified Reflective Proof-DAG Checker & Kernel Replay Bridge
  ===========================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — ZERO Mathlib, ZERO `native_decide`, ZERO `sorry`,
  ZERO custom axioms).

  Formalizes:
    1. Exact second-order arithmetic syntax (`Term`, `Formula`) matching `tree3_recurrence_proof.py`
    2. Standard-model semantics `(ℕ, 𝒫(ℕ))` (`Term.eval`, `Formula.holds`, `ValidInStandardModel`)
    3. Capture-avoiding checked substitution (`substN`, `substS`) & semantic substitution theorems
    4. O(log n) kernel-reducible binary-indexed store (`PTree`) for fast pure-kernel `rfl`/`decide`
    5. Complete reflective checker `checkDed : DedDAG → Option Formula` covering ALL 27+ rules
       of `tree3_recurrence_proof.py` (`hyp`, `reflex`, `barNatPi11`, `comp`, PA axioms, `spec`,
       `gen`, `intro`, `both`, `left`, `right`, `apply`, `em`, `orleft`, `orright`, `cases`,
       `notintro`, `explode`, `sym`, `trans`, `cong`, `subst`, `ind`, `witness`, `open`)
    6. Verified RW proof calculus (`RWProof`, `HasRWProofOfLenLe`, `HasClosedBoundedRWProof`)
       and multi-cut DAG checker `checkCutDAG : CutDAG → Option (Formula × Nat)` enforcing
       strict acyclicity, exact syntactic equality of cut formulas (ZERO hash-trusting),
       zero open assumptions, zero free variables, and cumulative RW length bounds
    7. Soundness theorems `checkDed_sound`, `checkCutDAG_sound`, and parametric assembly
       theorem `master_assembly_cert` into `tower 1000`
-/

namespace ProtocolC.VerifiedReplay

/-! ### 1. Exact Second-Order Arithmetic AST (`tree3_recurrence_proof.py`) -/

inductive Term where
  | var  : Nat → Term
  | zero : Term
  | succ : Term → Term
  | add  : Term → Term → Term
  | mul  : Term → Term → Term
  deriving DecidableEq, Repr

inductive Formula where
  | eq   : Term → Term → Formula
  | mem  : Term → Nat → Formula
  | not  : Formula → Formula
  | and  : Formula → Formula → Formula
  | or   : Formula → Formula → Formula
  | imp  : Formula → Formula → Formula
  | allN : Nat → Formula → Formula
  | exN  : Nat → Formula → Formula
  | allS : Nat → Formula → Formula
  | exS  : Nat → Formula → Formula
  deriving DecidableEq, Repr

/-- Symbol-length size of a term (matches unary/prefix accounting). -/
def Term.size : Term → Nat
  | .var i   => i + 2
  | .zero    => 1
  | .succ t  => t.size + 1
  | .add a b => a.size + b.size + 1
  | .mul a b => a.size + b.size + 1

/-- Symbol-length size of a formula. -/
def Formula.size : Formula → Nat
  | .eq a b    => a.size + b.size + 1
  | .mem t X   => t.size + X + 3
  | .not p     => p.size + 1
  | .and p q   => p.size + q.size + 1
  | .or p q    => p.size + q.size + 1
  | .imp p q   => p.size + q.size + 1
  | .allN x p  => x + p.size + 3
  | .exN x p   => x + p.size + 3
  | .allS X p  => X + p.size + 3
  | .exS X p   => X + p.size + 3

/-! ### 2. Variables, Free Variables, Closedness, and Arithmeticity -/

def Term.hasFreeN (x : Nat) : Term → Bool
  | .var i   => i == x
  | .zero    => false
  | .succ t  => t.hasFreeN x
  | .add a b => a.hasFreeN x || b.hasFreeN x
  | .mul a b => a.hasFreeN x || b.hasFreeN x

def Formula.hasFreeN (x : Nat) : Formula → Bool
  | .eq a b    => a.hasFreeN x || b.hasFreeN x
  | .mem t _   => t.hasFreeN x
  | .not p     => p.hasFreeN x
  | .and p q   => p.hasFreeN x || q.hasFreeN x
  | .or p q    => p.hasFreeN x || q.hasFreeN x
  | .imp p q   => p.hasFreeN x || q.hasFreeN x
  | .allN y p  => if y == x then false else p.hasFreeN x
  | .exN y p   => if y == x then false else p.hasFreeN x
  | .allS _ p  => p.hasFreeN x
  | .exS _ p   => p.hasFreeN x

def Formula.hasFreeS (X : Nat) : Formula → Bool
  | .eq _ _    => false
  | .mem _ Y   => Y == X
  | .not p     => p.hasFreeS X
  | .and p q   => p.hasFreeS X || q.hasFreeS X
  | .or p q    => p.hasFreeS X || q.hasFreeS X
  | .imp p q   => p.hasFreeS X || q.hasFreeS X
  | .allN _ p  => p.hasFreeS X
  | .exN _ p   => p.hasFreeS X
  | .allS Y p  => if Y == X then false else p.hasFreeS X
  | .exS Y p   => if Y == X then false else p.hasFreeS X

/-- Any occurrence (free or bound) of number variable `x`, matching `variables()` in Python. -/
def Formula.hasVarN (x : Nat) : Formula → Bool
  | .eq a b    => a.hasFreeN x || b.hasFreeN x
  | .mem t _   => t.hasFreeN x
  | .not p     => p.hasVarN x
  | .and p q   => p.hasVarN x || q.hasVarN x
  | .or p q    => p.hasVarN x || q.hasVarN x
  | .imp p q   => p.hasVarN x || q.hasVarN x
  | .allN y p  => (y == x) || p.hasVarN x
  | .exN y p   => (y == x) || p.hasVarN x
  | .allS _ p  => p.hasVarN x
  | .exS _ p   => p.hasVarN x

/-- Any occurrence (free or bound) of set variable `X`, matching `variables()` in Python. -/
def Formula.hasVarS (X : Nat) : Formula → Bool
  | .eq _ _    => false
  | .mem _ Y   => Y == X
  | .not p     => p.hasVarS X
  | .and p q   => p.hasVarS X || q.hasVarS X
  | .or p q    => p.hasVarS X || q.hasVarS X
  | .imp p q   => p.hasVarS X || q.hasVarS X
  | .allN _ p  => p.hasVarS X
  | .exN _ p   => p.hasVarS X
  | .allS Y p  => (Y == X) || p.hasVarS X
  | .exS Y p   => (Y == X) || p.hasVarS X

/-- Arithmetic formula check (no set quantifiers), matching `is_arithmetic()` in Python. -/
def Formula.isArith : Formula → Bool
  | .eq _ _    => true
  | .mem _ _   => true
  | .not p     => p.isArith
  | .and p q   => p.isArith && q.isArith
  | .or p q    => p.isArith && q.isArith
  | .imp p q   => p.isArith && q.isArith
  | .allN _ p  => p.isArith
  | .exN _ p   => p.isArith
  | .allS _ _  => false
  | .exS _ _   => false

def listMemNat (x : Nat) : List Nat → Bool
  | []      => false
  | y :: ys => (y == x) || listMemNat x ys

def Term.isClosedUnder (boundN : List Nat) : Term → Bool
  | .var i   => listMemNat i boundN
  | .zero    => true
  | .succ t  => t.isClosedUnder boundN
  | .add a b => a.isClosedUnder boundN && b.isClosedUnder boundN
  | .mul a b => a.isClosedUnder boundN && b.isClosedUnder boundN

def Formula.isClosedUnder (boundN boundS : List Nat) : Formula → Bool
  | .eq a b    => a.isClosedUnder boundN && b.isClosedUnder boundN
  | .mem t X   => t.isClosedUnder boundN && listMemNat X boundS
  | .not p     => p.isClosedUnder boundN boundS
  | .and p q   => p.isClosedUnder boundN boundS && q.isClosedUnder boundN boundS
  | .or p q    => p.isClosedUnder boundN boundS && q.isClosedUnder boundN boundS
  | .imp p q   => p.isClosedUnder boundN boundS && q.isClosedUnder boundN boundS
  | .allN y p  => p.isClosedUnder (y :: boundN) boundS
  | .exN y p   => p.isClosedUnder (y :: boundN) boundS
  | .allS Y p  => p.isClosedUnder boundN (Y :: boundS)
  | .exS Y p   => p.isClosedUnder boundN (Y :: boundS)

/-- A formula is closed iff it has zero free number variables and zero free set variables. -/
def Formula.isClosed (f : Formula) : Bool :=
  f.isClosedUnder [] []

theorem Formula.hasFreeN_false_of_hasVarN_false {f : Formula} {x : Nat}
    (h : f.hasVarN x = false) : f.hasFreeN x = false := by
  induction f with
  | eq a b => exact h
  | mem t X => exact h
  | not p ih => exact ih h
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
      simp only [hasVarN, Bool.or_eq_false_iff] at h
      simp [hasFreeN, ihp h.1, ihq h.2]
  | allN y p ih | exN y p ih =>
      simp only [hasVarN, Bool.or_eq_false_iff] at h
      simp [hasFreeN, h.1, ih h.2]
  | allS Y p ih | exS Y p ih => exact ih h

theorem Formula.hasFreeS_false_of_hasVarS_false {f : Formula} {X : Nat}
    (h : f.hasVarS X = false) : f.hasFreeS X = false := by
  induction f with
  | eq a b => rfl
  | mem t Y => exact h
  | not p ih => exact ih h
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
      simp only [hasVarS, Bool.or_eq_false_iff] at h
      simp [hasFreeS, ihp h.1, ihq h.2]
  | allN y p ih | exN y p ih => exact ih h
  | allS Y p ih | exS Y p ih =>
      simp only [hasVarS, Bool.or_eq_false_iff] at h
      simp [hasFreeS, h.1, ih h.2]

theorem Term.hasFreeN_false_of_closedUnder {t : Term} {b : List Nat} {x : Nat}
    (hc : t.isClosedUnder b = true) (hmem : listMemNat x b = false) :
    t.hasFreeN x = false := by
  induction t with
  | var i =>
      simp only [isClosedUnder] at hc
      simp only [hasFreeN, beq_eq_false_iff_ne]
      intro hEq
      subst hEq
      rw [hc] at hmem
      cases hmem
  | zero => rfl
  | succ t ih => exact ih hc
  | add a b' iha ihb | mul a b' iha ihb =>
      simp only [isClosedUnder, Bool.and_eq_true] at hc
      simp [hasFreeN, iha hc.1, ihb hc.2]

theorem Formula.hasFreeN_false_of_closedUnder {f : Formula} {bN bS : List Nat} {x : Nat}
    (hc : f.isClosedUnder bN bS = true) (hmem : listMemNat x bN = false) :
    f.hasFreeN x = false := by
  induction f generalizing bN bS with
  | eq a b =>
      simp only [isClosedUnder, Bool.and_eq_true] at hc
      simp [hasFreeN, Term.hasFreeN_false_of_closedUnder hc.1 hmem,
            Term.hasFreeN_false_of_closedUnder hc.2 hmem]
  | mem t X =>
      simp only [isClosedUnder, Bool.and_eq_true] at hc
      exact Term.hasFreeN_false_of_closedUnder hc.1 hmem
  | not p ih => exact ih hc hmem
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
      simp only [isClosedUnder, Bool.and_eq_true] at hc
      simp [hasFreeN, ihp hc.1 hmem, ihq hc.2 hmem]
  | allN y p ih | exN y p ih =>
      simp only [hasFreeN]
      cases hy : (y == x)
      · exact ih hc (by simp [listMemNat, hy, hmem])
      · rfl
  | allS Y p ih | exS Y p ih => exact ih hc hmem

theorem Formula.hasFreeS_false_of_closedUnder {f : Formula} {bN bS : List Nat} {X : Nat}
    (hc : f.isClosedUnder bN bS = true) (hmem : listMemNat X bS = false) :
    f.hasFreeS X = false := by
  induction f generalizing bN bS with
  | eq a b => rfl
  | mem t Y =>
      simp only [isClosedUnder, Bool.and_eq_true] at hc
      simp only [hasFreeS, beq_eq_false_iff_ne]
      intro hEq
      subst hEq
      rw [hc.2] at hmem
      cases hmem
  | not p ih => exact ih hc hmem
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
      simp only [isClosedUnder, Bool.and_eq_true] at hc
      simp [hasFreeS, ihp hc.1 hmem, ihq hc.2 hmem]
  | allN y p ih | exN y p ih => exact ih hc hmem
  | allS Y p ih | exS Y p ih =>
      simp only [hasFreeS]
      cases hY : (Y == X)
      · exact ih hc (by simp [listMemNat, hY, hmem])
      · rfl

theorem Formula.isClosed_no_free {f : Formula} (hc : f.isClosed = true) :
    (∀ x, f.hasFreeN x = false) ∧ (∀ X, f.hasFreeS X = false) :=
  ⟨fun _ => Formula.hasFreeN_false_of_closedUnder hc rfl,
   fun _ => Formula.hasFreeS_false_of_closedUnder hc rfl⟩

/-! ### 3. Capture-Checked Substitution (`substN`, `substS`) -/

def Term.substN : Term → Nat → Term → Term
  | .var i,   x, val => if i == x then val else .var i
  | .zero,    _, _   => .zero
  | .succ t,  x, val => .succ (t.substN x val)
  | .add a b, x, val => .add (a.substN x val) (b.substN x val)
  | .mul a b, x, val => .mul (a.substN x val) (b.substN x val)

/-- Capture-checked first-order substitution, matching `sub()` in `tree3_recurrence_proof.py`.
    Returns `none` iff substituting `val` for `x` would capture a bound variable in `f`. -/
def Formula.substN : Formula → Nat → Term → Option Formula
  | .eq a b,    x, val => some (.eq (a.substN x val) (b.substN x val))
  | .mem t X,   x, val => some (.mem (t.substN x val) X)
  | .not p,     x, val => (p.substN x val).map .not
  | .and p q,   x, val =>
      match p.substN x val, q.substN x val with
      | some p', some q' => some (.and p' q')
      | _, _ => none
  | .or p q,    x, val =>
      match p.substN x val, q.substN x val with
      | some p', some q' => some (.or p' q')
      | _, _ => none
  | .imp p q,   x, val =>
      match p.substN x val, q.substN x val with
      | some p', some q' => some (.imp p' q')
      | _, _ => none
  | .allN y p,  x, val =>
      if (y == x) || !p.hasFreeN x then some (.allN y p)
      else if val.hasFreeN y then none
      else (p.substN x val).map (.allN y)
  | .exN y p,   x, val =>
      if (y == x) || !p.hasFreeN x then some (.exN y p)
      else if val.hasFreeN y then none
      else (p.substN x val).map (.exN y)
  | .allS X p,  x, val => (p.substN x val).map (.allS X)
  | .exS X p,   x, val => (p.substN x val).map (.exS X)

/-- Capture-checked second-order (set-variable) substitution. -/
def Formula.substS : Formula → Nat → Nat → Option Formula
  | .eq a b,    _, _ => some (.eq a b)
  | .mem t Z,   X, Y => some (.mem t (if Z == X then Y else Z))
  | .not p,     X, Y => (p.substS X Y).map .not
  | .and p q,   X, Y =>
      match p.substS X Y, q.substS X Y with
      | some p', some q' => some (.and p' q')
      | _, _ => none
  | .or p q,    X, Y =>
      match p.substS X Y, q.substS X Y with
      | some p', some q' => some (.or p' q')
      | _, _ => none
  | .imp p q,   X, Y =>
      match p.substS X Y, q.substS X Y with
      | some p', some q' => some (.imp p' q')
      | _, _ => none
  | .allN y p,  X, Y => (p.substS X Y).map (.allN y)
  | .exN y p,   X, Y => (p.substS X Y).map (.exN y)
  | .allS Z p,  X, Y =>
      if (Z == X) || !p.hasFreeS X then some (.allS Z p)
      else if Z == Y then none
      else (p.substS X Y).map (.allS Z)
  | .exS Z p,   X, Y =>
      if (Z == X) || !p.hasFreeS X then some (.exS Z p)
      else if Z == Y then none
      else (p.substS X Y).map (.exS Z)

/-! ### 4. Standard Model Semantics `(ℕ, 𝒫(ℕ))` and Soundness Lemmas -/

abbrev EnvN := Nat → Nat
abbrev EnvS := Nat → Nat → Prop

def updateN (ρ : EnvN) (x : Nat) (v : Nat) : EnvN :=
  fun i => if i == x then v else ρ i

def updateS (σ : EnvS) (X : Nat) (S : Nat → Prop) : EnvS :=
  fun i => if i == X then S else σ i

theorem updateN_self (ρ : EnvN) (x v : Nat) : updateN ρ x v x = v := by
  simp [updateN]

theorem updateN_ne (ρ : EnvN) {x y : Nat} (h : y ≠ x) (v : Nat) : updateN ρ x v y = ρ y := by
  simp [updateN, h]

theorem updateS_self (σ : EnvS) (X : Nat) (S : Nat → Prop) : updateS σ X S X = S := by
  simp [updateS]

theorem updateS_ne (σ : EnvS) {X Y : Nat} (h : Y ≠ X) (S : Nat → Prop) :
    updateS σ X S Y = σ Y := by
  simp [updateS, h]

def Term.eval (ρ : EnvN) : Term → Nat
  | .var i   => ρ i
  | .zero    => 0
  | .succ t  => t.eval ρ + 1
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

def Formula.holds (ρ : EnvN) (σ : EnvS) : Formula → Prop
  | .eq a b   => a.eval ρ = b.eval ρ
  | .mem t X  => σ X (t.eval ρ)
  | .not p    => ¬ p.holds ρ σ
  | .and p q  => p.holds ρ σ ∧ q.holds ρ σ
  | .or p q   => p.holds ρ σ ∨ q.holds ρ σ
  | .imp p q  => p.holds ρ σ → q.holds ρ σ
  | .allN x p => ∀ n : Nat, p.holds (updateN ρ x n) σ
  | .exN x p  => ∃ n : Nat, p.holds (updateN ρ x n) σ
  | .allS X p => ∀ S : Nat → Prop, p.holds ρ (updateS σ X S)
  | .exS X p  => ∃ S : Nat → Prop, p.holds ρ (updateS σ X S)

def ValidInStandardModel (f : Formula) : Prop :=
  ∀ ρ σ, f.holds ρ σ

theorem Term.eval_congr {t : Term} {ρ₁ ρ₂ : EnvN}
    (h : ∀ y, t.hasFreeN y = true → ρ₁ y = ρ₂ y) : t.eval ρ₁ = t.eval ρ₂ := by
  induction t with
  | var i => exact h i (by simp [hasFreeN])
  | zero => rfl
  | succ t ih =>
      simp only [eval]
      rw [ih (fun y hy => h y hy)]
  | add a b iha ihb =>
      simp only [eval]
      rw [iha (fun y hy => h y (by simp [hasFreeN, hy])),
          ihb (fun y hy => h y (by simp [hasFreeN, hy]))]
  | mul a b iha ihb =>
      simp only [eval]
      rw [iha (fun y hy => h y (by simp [hasFreeN, hy])),
          ihb (fun y hy => h y (by simp [hasFreeN, hy]))]

theorem Formula.holds_congr {f : Formula} {ρ₁ ρ₂ : EnvN} {σ₁ σ₂ : EnvS}
    (hN : ∀ y, f.hasFreeN y = true → ρ₁ y = ρ₂ y)
    (hS : ∀ Y, f.hasFreeS Y = true → σ₁ Y = σ₂ Y) :
    f.holds ρ₁ σ₁ ↔ f.holds ρ₂ σ₂ := by
  induction f generalizing ρ₁ ρ₂ σ₁ σ₂ with
  | eq a b =>
      simp only [holds]
      rw [Term.eval_congr (fun y hy => hN y (by simp [hasFreeN, hy])),
          Term.eval_congr (fun y hy => hN y (by simp [hasFreeN, hy]))]
  | mem t X =>
      simp only [holds]
      rw [Term.eval_congr (fun y hy => hN y hy), hS X (by simp [hasFreeS])]
  | not p ih =>
      simp only [holds]
      rw [ih hN hS]
  | and p q ihp ihq =>
      simp only [holds]
      rw [ihp (fun y hy => hN y (by simp [hasFreeN, hy])) (fun Y hY => hS Y (by simp [hasFreeS, hY])),
          ihq (fun y hy => hN y (by simp [hasFreeN, hy])) (fun Y hY => hS Y (by simp [hasFreeS, hY]))]
  | or p q ihp ihq =>
      simp only [holds]
      rw [ihp (fun y hy => hN y (by simp [hasFreeN, hy])) (fun Y hY => hS Y (by simp [hasFreeS, hY])),
          ihq (fun y hy => hN y (by simp [hasFreeN, hy])) (fun Y hY => hS Y (by simp [hasFreeS, hY]))]
  | imp p q ihp ihq =>
      simp only [holds]
      rw [ihp (fun y hy => hN y (by simp [hasFreeN, hy])) (fun Y hY => hS Y (by simp [hasFreeS, hY])),
          ihq (fun y hy => hN y (by simp [hasFreeN, hy])) (fun Y hY => hS Y (by simp [hasFreeS, hY]))]
  | allN x p ih =>
      simp only [holds]
      constructor <;> intro h n
      · exact (ih (fun y hy => by
          by_cases hxy : y = x
          · subst hxy; simp [updateN]
          · simp only [updateN, beq_iff_eq, hxy, ↓reduceIte]
            exact hN y (by simp [hasFreeN, Ne.symm hxy, hy])) hS).mp (h n)
      · exact (ih (fun y hy => by
          by_cases hxy : y = x
          · subst hxy; simp [updateN]
          · simp only [updateN, beq_iff_eq, hxy, ↓reduceIte]
            exact hN y (by simp [hasFreeN, Ne.symm hxy, hy])) hS).mpr (h n)
  | exN x p ih =>
      simp only [holds]
      constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n, ?_⟩
      · exact (ih (fun y hy => by
          by_cases hxy : y = x
          · subst hxy; simp [updateN]
          · simp only [updateN, beq_iff_eq, hxy, ↓reduceIte]
            exact hN y (by simp [hasFreeN, Ne.symm hxy, hy])) hS).mp hn
      · exact (ih (fun y hy => by
          by_cases hxy : y = x
          · subst hxy; simp [updateN]
          · simp only [updateN, beq_iff_eq, hxy, ↓reduceIte]
            exact hN y (by simp [hasFreeN, Ne.symm hxy, hy])) hS).mpr hn
  | allS X p ih =>
      simp only [holds]
      constructor <;> intro h S
      · exact (ih hN (fun Y hY => by
          by_cases hXY : Y = X
          · subst hXY; simp [updateS]
          · simp only [updateS, beq_iff_eq, hXY, ↓reduceIte]
            exact hS Y (by simp [hasFreeS, Ne.symm hXY, hY]))).mp (h S)
      · exact (ih hN (fun Y hY => by
          by_cases hXY : Y = X
          · subst hXY; simp [updateS]
          · simp only [updateS, beq_iff_eq, hXY, ↓reduceIte]
            exact hS Y (by simp [hasFreeS, Ne.symm hXY, hY]))).mpr (h S)
  | exS X p ih =>
      simp only [holds]
      constructor <;> rintro ⟨S, hS'⟩ <;> refine ⟨S, ?_⟩
      · exact (ih hN (fun Y hY => by
          by_cases hXY : Y = X
          · subst hXY; simp [updateS]
          · simp only [updateS, beq_iff_eq, hXY, ↓reduceIte]
            exact hS Y (by simp [hasFreeS, Ne.symm hXY, hY]))).mp hS'
      · exact (ih hN (fun Y hY => by
          by_cases hXY : Y = X
          · subst hXY; simp [updateS]
          · simp only [updateS, beq_iff_eq, hXY, ↓reduceIte]
            exact hS Y (by simp [hasFreeS, Ne.symm hXY, hY]))).mpr hS'

theorem Formula.holds_updateN_unused {f : Formula} {ρ : EnvN} {σ : EnvS} {x n : Nat}
    (h : f.hasFreeN x = false) : f.holds (updateN ρ x n) σ ↔ f.holds ρ σ :=
  Formula.holds_congr (fun y hy => by
    by_cases hxy : y = x
    · subst hxy; rw [h] at hy; cases hy
    · exact updateN_ne ρ hxy n) (fun _ _ => rfl)

theorem Formula.holds_updateS_unused {f : Formula} {ρ : EnvN} {σ : EnvS} {X : Nat} {S : Nat → Prop}
    (h : f.hasFreeS X = false) : f.holds ρ (updateS σ X S) ↔ f.holds ρ σ :=
  Formula.holds_congr (fun _ _ => rfl) (fun Y hY => by
    by_cases hXY : Y = X
    · subst hXY; rw [h] at hY; cases hY
    · exact updateS_ne σ hXY S)

theorem Term.eval_substN (t : Term) (x : Nat) (val : Term) (ρ : EnvN) :
    (t.substN x val).eval ρ = t.eval (updateN ρ x (val.eval ρ)) := by
  induction t with
  | var i =>
      simp only [substN, eval, updateN]
      cases (i == x) <;> rfl
  | zero => rfl
  | succ t ih => simp [substN, eval, ih]
  | add a b iha ihb => simp [substN, eval, iha, ihb]
  | mul a b iha ihb => simp [substN, eval, iha, ihb]

theorem Formula.holds_substN {f f' : Formula} {x : Nat} {val : Term}
    (hsub : f.substN x val = some f') (ρ : EnvN) (σ : EnvS) :
    f'.holds ρ σ ↔ f.holds (updateN ρ x (val.eval ρ)) σ := by
  induction f generalizing f' ρ σ with
  | eq a b =>
      simp only [substN, Option.some.injEq] at hsub
      subst hsub
      simp [holds, Term.eval_substN]
  | mem t X =>
      simp only [substN, Option.some.injEq] at hsub
      subst hsub
      simp [holds, Term.eval_substN]
  | not p ih =>
      simp only [substN, Option.map_eq_some_iff] at hsub
      rcases hsub with ⟨p', hp', rfl⟩
      simp only [holds]
      rw [ih hp' ρ σ]
  | and p q ihp ihq =>
      simp only [substN] at hsub
      cases hp : p.substN x val <;> simp only [hp] at hsub
      · cases hsub
      · cases hq : q.substN x val <;> simp only [hq] at hsub
        · cases hsub
        · simp only [Option.some.injEq] at hsub; subst hsub
          simp only [holds]
          rw [ihp hp ρ σ, ihq hq ρ σ]
  | or p q ihp ihq =>
      simp only [substN] at hsub
      cases hp : p.substN x val <;> simp only [hp] at hsub
      · cases hsub
      · cases hq : q.substN x val <;> simp only [hq] at hsub
        · cases hsub
        · simp only [Option.some.injEq] at hsub; subst hsub
          simp only [holds]
          rw [ihp hp ρ σ, ihq hq ρ σ]
  | imp p q ihp ihq =>
      simp only [substN] at hsub
      cases hp : p.substN x val <;> simp only [hp] at hsub
      · cases hsub
      · cases hq : q.substN x val <;> simp only [hq] at hsub
        · cases hsub
        · simp only [Option.some.injEq] at hsub; subst hsub
          simp only [holds]
          rw [ihp hp ρ σ, ihq hq ρ σ]
  | allN y p ih =>
      simp only [substN] at hsub
      split at hsub
      · rename_i hskip
        simp only [Option.some.injEq] at hsub; subst hsub
        have hnf : (Formula.allN y p).hasFreeN x = false := by
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hskip
          rcases hskip with hyx | hpx
          · simp [hasFreeN, hyx]
          · simp [hasFreeN, hpx]
        exact (Formula.holds_updateN_unused hnf).symm
      · rename_i hnoskip
        split at hsub
        · cases hsub
        · rename_i hnocap
          simp only [Option.map_eq_some_iff] at hsub
          rcases hsub with ⟨p', hp', rfl⟩
          have hyx : y ≠ x := by
            intro hEq
            apply hnoskip
            simp [hEq]
          have hvaly : val.hasFreeN y = false := by
            cases h : val.hasFreeN y
            · rfl
            · exact False.elim (hnocap h)
          simp only [holds]
          constructor <;> intro h n
          · have h1 := (ih hp' (updateN ρ y n) σ).mp (h n)
            have heval : val.eval (updateN ρ y n) = val.eval ρ :=
              Term.eval_congr (fun z hz => by
                by_cases hzy : z = y
                · subst hzy; rw [hvaly] at hz; cases hz
                · exact updateN_ne ρ hzy n)
            rw [heval] at h1
            exact (Formula.holds_congr (fun z _ => by
              simp only [updateN]
              by_cases hzx : z = x
              · subst hzx; simp [Ne.symm hyx]
              · by_cases hzy : z = y
                · subst hzy; simp [hyx]
                · simp [hzx, hzy]) (fun _ _ => rfl)).mp h1
          · have h1 := h n
            have heval : val.eval (updateN ρ y n) = val.eval ρ :=
              Term.eval_congr (fun z hz => by
                by_cases hzy : z = y
                · subst hzy; rw [hvaly] at hz; cases hz
                · exact updateN_ne ρ hzy n)
            refine (ih hp' (updateN ρ y n) σ).mpr ?_
            rw [heval]
            exact (Formula.holds_congr (fun z _ => by
              simp only [updateN]
              by_cases hzx : z = x
              · subst hzx; simp [Ne.symm hyx]
              · by_cases hzy : z = y
                · subst hzy; simp [hyx]
                · simp [hzx, hzy]) (fun _ _ => rfl)).mpr h1
  | exN y p ih =>
      simp only [substN] at hsub
      split at hsub
      · rename_i hskip
        simp only [Option.some.injEq] at hsub; subst hsub
        have hnf : (Formula.exN y p).hasFreeN x = false := by
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hskip
          rcases hskip with hyx | hpx
          · simp [hasFreeN, hyx]
          · simp [hasFreeN, hpx]
        exact (Formula.holds_updateN_unused hnf).symm
      · rename_i hnoskip
        split at hsub
        · cases hsub
        · rename_i hnocap
          simp only [Option.map_eq_some_iff] at hsub
          rcases hsub with ⟨p', hp', rfl⟩
          have hyx : y ≠ x := by
            intro hEq
            apply hnoskip
            simp [hEq]
          have hvaly : val.hasFreeN y = false := by
            cases h : val.hasFreeN y
            · rfl
            · exact False.elim (hnocap h)
          simp only [holds]
          constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n, ?_⟩
          · have h1 := (ih hp' (updateN ρ y n) σ).mp hn
            have heval : val.eval (updateN ρ y n) = val.eval ρ :=
              Term.eval_congr (fun z hz => by
                by_cases hzy : z = y
                · subst hzy; rw [hvaly] at hz; cases hz
                · exact updateN_ne ρ hzy n)
            rw [heval] at h1
            exact (Formula.holds_congr (fun z _ => by
              simp only [updateN]
              by_cases hzx : z = x
              · subst hzx; simp [Ne.symm hyx]
              · by_cases hzy : z = y
                · subst hzy; simp [hyx]
                · simp [hzx, hzy]) (fun _ _ => rfl)).mp h1
          · have heval : val.eval (updateN ρ y n) = val.eval ρ :=
              Term.eval_congr (fun z hz => by
                by_cases hzy : z = y
                · subst hzy; rw [hvaly] at hz; cases hz
                · exact updateN_ne ρ hzy n)
            refine (ih hp' (updateN ρ y n) σ).mpr ?_
            rw [heval]
            exact (Formula.holds_congr (fun z _ => by
              simp only [updateN]
              by_cases hzx : z = x
              · subst hzx; simp [Ne.symm hyx]
              · by_cases hzy : z = y
                · subst hzy; simp [hyx]
                · simp [hzx, hzy]) (fun _ _ => rfl)).mpr hn
  | allS X p ih =>
      simp only [substN, Option.map_eq_some_iff] at hsub
      rcases hsub with ⟨p', hp', rfl⟩
      simp only [holds]
      constructor <;> intro h S
      · exact (ih hp' ρ (updateS σ X S)).mp (h S)
      · exact (ih hp' ρ (updateS σ X S)).mpr (h S)
  | exS X p ih =>
      simp only [substN, Option.map_eq_some_iff] at hsub
      rcases hsub with ⟨p', hp', rfl⟩
      simp only [holds]
      constructor <;> rintro ⟨S, hS⟩ <;> refine ⟨S, ?_⟩
      · exact (ih hp' ρ (updateS σ X S)).mp hS
      · exact (ih hp' ρ (updateS σ X S)).mpr hS

theorem Formula.holds_substS {f f' : Formula} {X Y : Nat}
    (hsub : f.substS X Y = some f') (ρ : EnvN) (σ : EnvS) :
    f'.holds ρ σ ↔ f.holds ρ (updateS σ X (σ Y)) := by
  induction f generalizing f' ρ σ with
  | eq a b =>
      simp only [substS, Option.some.injEq] at hsub; subst hsub
      rfl
  | mem t Z =>
      simp only [substS, Option.some.injEq] at hsub; subst hsub
      simp only [holds, updateS]
      cases (Z == X) <;> rfl
  | not p ih =>
      simp only [substS, Option.map_eq_some_iff] at hsub
      rcases hsub with ⟨p', hp', rfl⟩
      simp only [holds]; rw [ih hp' ρ σ]
  | and p q ihp ihq =>
      simp only [substS] at hsub
      cases hp : p.substS X Y <;> simp only [hp] at hsub
      · cases hsub
      · cases hq : q.substS X Y <;> simp only [hq] at hsub
        · cases hsub
        · simp only [Option.some.injEq] at hsub; subst hsub
          simp only [holds]; rw [ihp hp ρ σ, ihq hq ρ σ]
  | or p q ihp ihq =>
      simp only [substS] at hsub
      cases hp : p.substS X Y <;> simp only [hp] at hsub
      · cases hsub
      · cases hq : q.substS X Y <;> simp only [hq] at hsub
        · cases hsub
        · simp only [Option.some.injEq] at hsub; subst hsub
          simp only [holds]; rw [ihp hp ρ σ, ihq hq ρ σ]
  | imp p q ihp ihq =>
      simp only [substS] at hsub
      cases hp : p.substS X Y <;> simp only [hp] at hsub
      · cases hsub
      · cases hq : q.substS X Y <;> simp only [hq] at hsub
        · cases hsub
        · simp only [Option.some.injEq] at hsub; subst hsub
          simp only [holds]; rw [ihp hp ρ σ, ihq hq ρ σ]
  | allN y p ih =>
      simp only [substS, Option.map_eq_some_iff] at hsub
      rcases hsub with ⟨p', hp', rfl⟩
      simp only [holds]
      constructor <;> intro h n
      · exact (ih hp' (updateN ρ y n) σ).mp (h n)
      · exact (ih hp' (updateN ρ y n) σ).mpr (h n)
  | exN y p ih =>
      simp only [substS, Option.map_eq_some_iff] at hsub
      rcases hsub with ⟨p', hp', rfl⟩
      simp only [holds]
      constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n, ?_⟩
      · exact (ih hp' (updateN ρ y n) σ).mp hn
      · exact (ih hp' (updateN ρ y n) σ).mpr hn
  | allS Z p ih =>
      simp only [substS] at hsub
      split at hsub
      · rename_i hskip
        simp only [Option.some.injEq] at hsub; subst hsub
        have hnf : (Formula.allS Z p).hasFreeS X = false := by
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hskip
          rcases hskip with hZX | hpX
          · simp [hasFreeS, hZX]
          · simp [hasFreeS, hpX]
        exact (Formula.holds_updateS_unused hnf).symm
      · rename_i hnoskip
        split at hsub
        · cases hsub
        · rename_i hnocap
          simp only [Option.map_eq_some_iff] at hsub
          rcases hsub with ⟨p', hp', rfl⟩
          have hZX : Z ≠ X := by intro h; apply hnoskip; simp [h]
          have hZY : Z ≠ Y := by intro h; apply hnocap; simp [h]
          simp only [holds]
          constructor <;> intro h S
          · have h1 := (ih hp' ρ (updateS σ Z S)).mp (h S)
            have hσY : updateS σ Z S Y = σ Y := updateS_ne σ (Ne.symm hZY) S
            rw [hσY] at h1
            exact (Formula.holds_congr (fun _ _ => rfl) (fun W _ => by
              simp only [updateS]
              by_cases hWX : W = X
              · subst hWX; simp [Ne.symm hZX]
              · by_cases hWZ : W = Z
                · subst hWZ; simp [hZX]
                · simp [hWX, hWZ])).mp h1
          · refine (ih hp' ρ (updateS σ Z S)).mpr ?_
            have hσY : updateS σ Z S Y = σ Y := updateS_ne σ (Ne.symm hZY) S
            rw [hσY]
            exact (Formula.holds_congr (fun _ _ => rfl) (fun W _ => by
              simp only [updateS]
              by_cases hWX : W = X
              · subst hWX; simp [Ne.symm hZX]
              · by_cases hWZ : W = Z
                · subst hWZ; simp [hZX]
                · simp [hWX, hWZ])).mpr (h S)
  | exS Z p ih =>
      simp only [substS] at hsub
      split at hsub
      · rename_i hskip
        simp only [Option.some.injEq] at hsub; subst hsub
        have hnf : (Formula.exS Z p).hasFreeS X = false := by
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hskip
          rcases hskip with hZX | hpX
          · simp [hasFreeS, hZX]
          · simp [hasFreeS, hpX]
        exact (Formula.holds_updateS_unused hnf).symm
      · rename_i hnoskip
        split at hsub
        · cases hsub
        · rename_i hnocap
          simp only [Option.map_eq_some_iff] at hsub
          rcases hsub with ⟨p', hp', rfl⟩
          have hZX : Z ≠ X := by intro h; apply hnoskip; simp [h]
          have hZY : Z ≠ Y := by intro h; apply hnocap; simp [h]
          simp only [holds]
          constructor <;> rintro ⟨S, hS⟩ <;> refine ⟨S, ?_⟩
          · have h1 := (ih hp' ρ (updateS σ Z S)).mp hS
            have hσY : updateS σ Z S Y = σ Y := updateS_ne σ (Ne.symm hZY) S
            rw [hσY] at h1
            exact (Formula.holds_congr (fun _ _ => rfl) (fun W _ => by
              simp only [updateS]
              by_cases hWX : W = X
              · subst hWX; simp [Ne.symm hZX]
              · by_cases hWZ : W = Z
                · subst hWZ; simp [hZX]
                · simp [hWX, hWZ])).mp h1
          · refine (ih hp' ρ (updateS σ Z S)).mpr ?_
            have hσY : updateS σ Z S Y = σ Y := updateS_ne σ (Ne.symm hZY) S
            rw [hσY]
            exact (Formula.holds_congr (fun _ _ => rfl) (fun W _ => by
              simp only [updateS]
              by_cases hWX : W = X
              · subst hWX; simp [Ne.symm hZX]
              · by_cases hWZ : W = Z
                · subst hWZ; simp [hZX]
                · simp [hWX, hWZ])).mpr hS

/-! ### 5. Fast O(log n) Kernel-Reducible Store (`PTree`) -/

inductive PTree (α : Type) where
  | empty : PTree α
  | node  : Option α → PTree α → PTree α → PTree α

def PTree.cap : Nat → Nat
  | 0        => 1
  | fuel + 1 => 2 * PTree.cap fuel + 1

def PTree.getAux : Nat → PTree α → Nat → Option α
  | _,        .empty,        _ => none
  | 0,        .node v _ _,   _ => v
  | fuel + 1, .node v l r,   i =>
      if i == 0 then v
      else if i % 2 == 1 then l.getAux fuel (i / 2)
      else r.getAux fuel ((i - 1) / 2)

def PTree.setAux : Nat → PTree α → Nat → α → PTree α
  | 0,        .empty,      _, x => .node (some x) .empty .empty
  | 0,        .node _ l r, _, x => .node (some x) l r
  | fuel + 1, .empty,      i, x =>
      if i == 0 then .node (some x) .empty .empty
      else if i % 2 == 1 then .node none ((PTree.empty).setAux fuel (i / 2) x) .empty
      else .node none .empty ((PTree.empty).setAux fuel ((i - 1) / 2) x)
  | fuel + 1, .node v l r, i, x =>
      if i == 0 then .node (some x) l r
      else if i % 2 == 1 then .node v (l.setAux fuel (i / 2) x) r
      else .node v l (r.setAux fuel ((i - 1) / 2) x)

/-- Depth-20 binary-indexed map supporting up to `2^21 - 1 = 2,097,151` proof lines
    with O(log n) pure-kernel reduction and ZERO `WellFounded.fix` overhead. -/
abbrev PTree.depth : Nat := 20
def PTree.maxCap : Nat := PTree.cap PTree.depth

def PTree.get (t : PTree α) (i : Nat) : Option α :=
  if i < PTree.maxCap then t.getAux PTree.depth i else none
def PTree.set (t : PTree α) (i : Nat) (x : α) : PTree α := t.setAux PTree.depth i x

theorem PTree.cap_pos : ∀ fuel, 0 < PTree.cap fuel
  | 0 => Nat.zero_lt_one
  | fuel + 1 => by simp only [cap]; have := PTree.cap_pos fuel; omega

theorem PTree.getAux_empty (fuel i : Nat) : (PTree.empty : PTree α).getAux fuel i = none := by
  cases fuel <;> rfl

theorem PTree.getAux_setAux_eq : ∀ (fuel : Nat) (t : PTree α) (i : Nat) (x : α),
    i < PTree.cap fuel → (t.setAux fuel i x).getAux fuel i = some x
  | 0, .empty, _, _, _ => rfl
  | 0, .node _ _ _, _, _, _ => rfl
  | fuel + 1, .empty, i, x, hi => by
      have hpos := PTree.cap_pos fuel
      simp only [setAux]
      split
      · rename_i h0; simp [getAux, h0]
      · rename_i h0
        split
        · rename_i hodd
          simp only [getAux, h0, hodd, ↓reduceIte]
          apply PTree.getAux_setAux_eq
          simp only [cap] at hi; simp only [beq_iff_eq] at hodd; omega
        · rename_i heven
          simp only [getAux, h0, heven]
          apply PTree.getAux_setAux_eq
          simp only [cap] at hi; simp only [beq_iff_eq] at h0 heven; omega
  | fuel + 1, .node v l r, i, x, hi => by
      have hpos := PTree.cap_pos fuel
      simp only [setAux]
      split
      · rename_i h0; simp [getAux, h0]
      · rename_i h0
        split
        · rename_i hodd
          simp only [getAux, h0, hodd, ↓reduceIte]
          apply PTree.getAux_setAux_eq
          simp only [cap] at hi; simp only [beq_iff_eq] at hodd; omega
        · rename_i heven
          simp only [getAux, h0, heven]
          apply PTree.getAux_setAux_eq
          simp only [cap] at hi; simp only [beq_iff_eq] at h0 heven; omega

theorem PTree.getAux_setAux_ne : ∀ (fuel : Nat) (t : PTree α) (i j : Nat) (x : α),
    i < PTree.cap fuel → j < PTree.cap fuel → i ≠ j →
    (t.setAux fuel i x).getAux fuel j = t.getAux fuel j
  | 0, _, i, j, _, hi, hj, hne => by
      simp only [cap] at hi hj; omega
  | fuel + 1, .empty, i, j, x, hi, hj, hne => by
      have hpos := PTree.cap_pos fuel
      simp only [setAux]
      split
      · rename_i hi0
        have hi0' : i = 0 := by simpa using hi0
        have hj0 : (j == 0) = false := by simp; omega
        simp [getAux, hj0]
      · rename_i hi0
        split
        · rename_i hiodd
          simp only [getAux]
          split
          · rfl
          · rename_i hj0
            split
            · rename_i hjodd
              rw [PTree.getAux_setAux_ne fuel .empty (i / 2) (j / 2) x
                    (by simp only [cap] at hi; simp only [beq_iff_eq] at hiodd; omega)
                    (by simp only [cap] at hj; simp only [beq_iff_eq] at hjodd; omega)
                    (by simp only [beq_iff_eq] at hiodd hjodd; omega)]
              exact PTree.getAux_empty fuel _
            · rfl
        · rename_i hieven
          simp only [getAux]
          split
          · rfl
          · rename_i hj0
            split
            · rfl
            · rename_i hjeven
              rw [PTree.getAux_setAux_ne fuel .empty ((i - 1) / 2) ((j - 1) / 2) x
                    (by simp only [cap] at hi; simp only [beq_iff_eq] at hi0 hieven; omega)
                    (by simp only [cap] at hj; simp only [beq_iff_eq] at hj0 hjeven; omega)
                    (by simp only [beq_iff_eq] at hi0 hj0 hieven hjeven; omega)]
              exact PTree.getAux_empty fuel _
  | fuel + 1, .node v l r, i, j, x, hi, hj, hne => by
      have hpos := PTree.cap_pos fuel
      simp only [setAux]
      split
      · rename_i hi0
        have hi0' : i = 0 := by simpa using hi0
        have hj0 : (j == 0) = false := by simp; omega
        simp [getAux, hj0]
      · rename_i hi0
        split
        · rename_i hiodd
          simp only [getAux]
          split
          · rfl
          · rename_i hj0
            split
            · rename_i hjodd
              exact PTree.getAux_setAux_ne fuel l (i / 2) (j / 2) x
                    (by simp only [cap] at hi; simp only [beq_iff_eq] at hiodd; omega)
                    (by simp only [cap] at hj; simp only [beq_iff_eq] at hjodd; omega)
                    (by simp only [beq_iff_eq] at hiodd hjodd; omega)
            · rfl
        · rename_i hieven
          simp only [getAux]
          split
          · rfl
          · rename_i hj0
            split
            · rfl
            · rename_i hjeven
              exact PTree.getAux_setAux_ne fuel r ((i - 1) / 2) ((j - 1) / 2) x
                    (by simp only [cap] at hi; simp only [beq_iff_eq] at hi0 hieven; omega)
                    (by simp only [cap] at hj; simp only [beq_iff_eq] at hj0 hjeven; omega)
                    (by simp only [beq_iff_eq] at hi0 hj0 hieven hjeven; omega)

theorem PTree.get_empty (i : Nat) : (PTree.empty : PTree α).get i = none := by
  unfold PTree.get
  split
  · exact PTree.getAux_empty PTree.depth i
  · rfl

theorem PTree.get_set_eq (t : PTree α) {i : Nat} (hi : i < PTree.maxCap) (x : α) :
    (t.set i x).get i = some x := by
  simp only [PTree.get, PTree.set, hi, ↓reduceIte]
  exact PTree.getAux_setAux_eq PTree.depth t i x hi

theorem PTree.get_set_ne (t : PTree α) {i j : Nat}
    (hi : i < PTree.maxCap) (hne : i ≠ j) (x : α) :
    (t.set i x).get j = t.get j := by
  unfold PTree.get PTree.set
  split
  · rename_i hj
    exact PTree.getAux_setAux_ne PTree.depth t i j x hi hj hne
  · rfl

/-! ### 6. Native `Deduction` Format & Reflective Checker (`checkDed`) -/

/-- Exact rule set of `tree3_recurrence_proof.py`'s `Deduction` class (all 27 rules, with
    first-order / second-order quantifier variants explicitly sort-typed). -/
inductive DedStep where
  | hyp         : Formula → DedStep
  | reflex      : Term → DedStep
  | barNatPi11  : Nat → Formula → Nat → Nat → Nat → DedStep
  | comp        : Nat → Formula → Nat → DedStep
  | addzero     : DedStep
  | addsucc     : DedStep
  | mulzero     : DedStep
  | mulsucc     : DedStep
  | succinj     : DedStep
  | succnonzero : DedStep
  | specN       : Nat → Term → DedStep
  | specS       : Nat → Nat → DedStep
  | genN        : Nat → Nat → DedStep
  | genS        : Nat → Nat → DedStep
  | intro       : Nat → Nat → DedStep
  | both        : Nat → Nat → DedStep
  | left        : Nat → DedStep
  | right       : Nat → DedStep
  | apply       : Nat → Nat → DedStep
  | em          : Formula → DedStep
  | orleft      : Nat → Formula → DedStep
  | orright     : Nat → Formula → DedStep
  | cases       : Nat → Nat → Nat → Nat → Nat → DedStep
  | notintro    : Nat → Nat → Nat → DedStep
  | explode     : Nat → Nat → Formula → DedStep
  | sym         : Nat → DedStep
  | trans       : Nat → Nat → DedStep
  | cong        : Nat → Nat → Term → DedStep
  | subst       : Nat → Nat → Nat → Formula → DedStep
  | ind         : Nat → Nat → Nat → Formula → DedStep
  | witnessN    : Nat → Nat → Formula → Term → DedStep
  | witnessS    : Nat → Nat → Formula → Nat → DedStep
  | openN       : Nat → Nat → Nat → Nat → DedStep
  | openS       : Nat → Nat → Nat → Nat → DedStep
  deriving DecidableEq, Repr

abbrev DedDAG := List DedStep

/-- Exact PA axioms from `tree3_recurrence_proof.py` (bound vars `v(20), v(21)`). -/
def paAddZero : Formula :=
  .allN 20 (.eq (.add (.var 20) .zero) (.var 20))

def paAddSucc : Formula :=
  .allN 20 (.allN 21 (.eq (.add (.var 20) (.succ (.var 21)))
                           (.succ (.add (.var 20) (.var 21)))))

def paMulZero : Formula :=
  .allN 20 (.eq (.mul (.var 20) .zero) .zero)

def paMulSucc : Formula :=
  .allN 20 (.allN 21 (.eq (.mul (.var 20) (.succ (.var 21)))
                           (.add (.mul (.var 20) (.var 21)) (.var 20))))

def paSuccInj : Formula :=
  .allN 20 (.allN 21 (.imp (.eq (.succ (.var 20)) (.succ (.var 21)))
                           (.eq (.var 20) (.var 21))))

def paSuccNonZero : Formula :=
  .allN 20 (.not (.eq (.succ (.var 20)) .zero))

/-- Exact `natural_bar_instance(x, matrix, y, slack, U)` from `tree3_sequent_translation.py`. -/
def naturalBarFormula (x : Nat) (matrix : Formula) (y slack U : Nat) : Option Formula :=
  if x == y || x == slack || y == slack then none
  else
    match matrix with
    | .allS _ body =>
        if !body.isArith || matrix.hasVarN y || matrix.hasFreeN slack || matrix.hasVarS U then
          none
        else
          match matrix.substN x (.var y) with
          | none => none
          | some matY =>
              let less : Formula := .exN slack (.eq (.succ (.add (.var y) (.var slack))) (.var x))
              let prevMat : Formula := .allN y (.imp less matY)
              let transMat : Formula := .imp (.allN x (.imp prevMat matrix)) (.allN x matrix)
              let prevU : Formula := .allN y (.imp less (.mem (.var y) U))
              let transU : Formula := .imp (.allN x (.imp prevU (.mem (.var x) U)))
                                           (.allN x (.mem (.var x) U))
              let wellFounded : Formula := .allS U transU
              some (.imp wellFounded transMat)
    | _ => none

/-- Exact `comp(x, matrix, U)` from `tree3_recurrence_proof.py`. -/
def compFormula (x : Nat) (matrix : Formula) (U : Nat) : Option Formula :=
  if matrix.hasVarS U || !matrix.isArith then none
  else
    let atom := Formula.mem (.var x) U
    some (.exS U (.allN x (.and (.imp matrix atom) (.imp atom matrix))))

structure CheckedLine where
  formula : Formula
  assumps : List (Nat × Formula)
  isHyp   : Bool

def hasAssumpIdx (idx : Nat) : List (Nat × Formula) → Bool
  | []           => false
  | (i, _) :: xs => (i == idx) || hasAssumpIdx idx xs

def insertAssump (p : Nat × Formula) (xs : List (Nat × Formula)) : List (Nat × Formula) :=
  if hasAssumpIdx p.1 xs then xs else p :: xs

def mergeAssumps : List (Nat × Formula) → List (Nat × Formula) → List (Nat × Formula)
  | [],      ys => ys
  | x :: xs, ys => insertAssump x (mergeAssumps xs ys)

def eraseAssump (idx : Nat) : List (Nat × Formula) → List (Nat × Formula)
  | []           => []
  | (i, f) :: xs => if i == idx then eraseAssump idx xs else (i, f) :: eraseAssump idx xs

def freshAssumpsN (x : Nat) : List (Nat × Formula) → Bool
  | []           => true
  | (_, f) :: xs => !f.hasFreeN x && freshAssumpsN x xs

def freshAssumpsS (X : Nat) : List (Nat × Formula) → Bool
  | []           => true
  | (_, f) :: xs => !f.hasFreeS X && freshAssumpsS X xs

/-- Check a single `DedStep` at line index `idx` against previously verified lines in `store`. -/
def checkStep (store : PTree CheckedLine) (idx : Nat) : DedStep → Option CheckedLine
  | .hyp f =>
      some { formula := f, assumps := [(idx, f)], isHyp := true }
  | .reflex t =>
      some { formula := .eq t t, assumps := [], isHyp := false }
  | .barNatPi11 x matrix y slack U =>
      (naturalBarFormula x matrix y slack U).map fun f =>
        { formula := f, assumps := [], isHyp := false }
  | .comp x matrix U =>
      (compFormula x matrix U).map fun f =>
        { formula := f, assumps := [], isHyp := false }
  | .addzero =>
      some { formula := paAddZero, assumps := [], isHyp := false }
  | .addsucc =>
      some { formula := paAddSucc, assumps := [], isHyp := false }
  | .mulzero =>
      some { formula := paMulZero, assumps := [], isHyp := false }
  | .mulsucc =>
      some { formula := paMulSucc, assumps := [], isHyp := false }
  | .succinj =>
      some { formula := paSuccInj, assumps := [], isHyp := false }
  | .succnonzero =>
      some { formula := paSuccNonZero, assumps := [], isHyp := false }
  | .specN p t =>
      match store.get p with
      | some lp =>
          match lp.formula with
          | .allN x body =>
              (body.substN x t).map fun f =>
                { formula := f, assumps := lp.assumps, isHyp := false }
          | _ => none
      | none => none
  | .specS p Y =>
      match store.get p with
      | some lp =>
          match lp.formula with
          | .allS X body =>
              (body.substS X Y).map fun f =>
                { formula := f, assumps := lp.assumps, isHyp := false }
          | _ => none
      | none => none
  | .genN p x =>
      match store.get p with
      | some lp =>
          if freshAssumpsN x lp.assumps then
            some { formula := .allN x lp.formula, assumps := lp.assumps, isHyp := false }
          else none
      | none => none
  | .genS p X =>
      match store.get p with
      | some lp =>
          if freshAssumpsS X lp.assumps then
            some { formula := .allS X lp.formula, assumps := lp.assumps, isHyp := false }
          else none
      | none => none
  | .intro pHyp pBody =>
      match store.get pHyp, store.get pBody with
      | some lH, some lB =>
          if lH.isHyp then
            some { formula := .imp lH.formula lB.formula
                 , assumps := eraseAssump pHyp lB.assumps
                 , isHyp := false }
          else none
      | _, _ => none
  | .both pA pB =>
      match store.get pA, store.get pB with
      | some lA, some lB =>
          some { formula := .and lA.formula lB.formula
               , assumps := mergeAssumps lA.assumps lB.assumps
               , isHyp := false }
      | _, _ => none
  | .left p =>
      match store.get p with
      | some lp =>
          match lp.formula with
          | .and a _ => some { formula := a, assumps := lp.assumps, isHyp := false }
          | _ => none
      | none => none
  | .right p =>
      match store.get p with
      | some lp =>
          match lp.formula with
          | .and _ b => some { formula := b, assumps := lp.assumps, isHyp := false }
          | _ => none
      | none => none
  | .apply pImp pPrem =>
      match store.get pImp, store.get pPrem with
      | some lI, some lP =>
          match lI.formula with
          | .imp ant cons =>
              if ant == lP.formula then
                some { formula := cons
                     , assumps := mergeAssumps lI.assumps lP.assumps
                     , isHyp := false }
              else none
          | _ => none
      | _, _ => none
  | .em f =>
      some { formula := .or f (.not f), assumps := [], isHyp := false }
  | .orleft p other =>
      match store.get p with
      | some lp => some { formula := .or lp.formula other, assumps := lp.assumps, isHyp := false }
      | none => none
  | .orright p other =>
      match store.get p with
      | some lp => some { formula := .or other lp.formula, assumps := lp.assumps, isHyp := false }
      | none => none
  | .cases pOr pHL pRL pHR pRR =>
      match store.get pOr, store.get pHL, store.get pRL, store.get pHR, store.get pRR with
      | some lOr, some lHL, some lRL, some lHR, some lRR =>
          if lHL.isHyp && lHR.isHyp &&
             (lOr.formula == .or lHL.formula lHR.formula) &&
             (lRL.formula == lRR.formula) then
            let ctx := mergeAssumps lOr.assumps
                         (mergeAssumps (eraseAssump pHL lRL.assumps)
                                       (eraseAssump pHR lRR.assumps))
            some { formula := lRL.formula, assumps := ctx, isHyp := false }
          else none
      | _, _, _, _, _ => none
  | .notintro pH pPos pNeg =>
      match store.get pH, store.get pPos, store.get pNeg with
      | some lH, some lP, some lN =>
          if lH.isHyp && (lN.formula == .not lP.formula) then
            let ctx := eraseAssump pH (mergeAssumps lP.assumps lN.assumps)
            some { formula := .not lH.formula, assumps := ctx, isHyp := false }
          else none
      | _, _, _ => none
  | .explode pPos pNeg f =>
      match store.get pPos, store.get pNeg with
      | some lP, some lN =>
          if lN.formula == .not lP.formula then
            some { formula := f
                 , assumps := mergeAssumps lP.assumps lN.assumps
                 , isHyp := false }
          else none
      | _, _ => none
  | .sym p =>
      match store.get p with
      | some lp =>
          match lp.formula with
          | .eq a b => some { formula := .eq b a, assumps := lp.assumps, isHyp := false }
          | _ => none
      | none => none
  | .trans pA pB =>
      match store.get pA, store.get pB with
      | some lA, some lB =>
          match lA.formula, lB.formula with
          | .eq a b₁, .eq b₂ c =>
              if b₁ == b₂ then
                some { formula := .eq a c
                     , assumps := mergeAssumps lA.assumps lB.assumps
                     , isHyp := false }
              else none
          | _, _ => none
      | _, _ => none
  | .cong pEq x tmpl =>
      match store.get pEq with
      | some lE =>
          match lE.formula with
          | .eq a b =>
              some { formula := .eq (tmpl.substN x a) (tmpl.substN x b)
                   , assumps := lE.assumps
                   , isHyp := false }
          | _ => none
      | none => none
  | .subst pEq pPrem x tmpl =>
      match store.get pEq, store.get pPrem with
      | some lE, some lP =>
          match lE.formula with
          | .eq a b =>
              match tmpl.substN x a, tmpl.substN x b with
              | some before, some after =>
                  if lP.formula == before then
                    some { formula := after
                         , assumps := mergeAssumps lE.assumps lP.assumps
                         , isHyp := false }
                  else none
              | _, _ => none
          | _ => none
      | _, _ => none
  | .ind pBase pStep x matrix =>
      match store.get pBase, store.get pStep with
      | some lB, some lS =>
          let ctx := mergeAssumps lB.assumps lS.assumps
          if freshAssumpsN x ctx then
            match matrix.substN x .zero, matrix.substN x (.succ (.var x)) with
            | some baseF, some nextF =>
                if (lB.formula == baseF) &&
                   (lS.formula == .allN x (.imp matrix nextF)) then
                  some { formula := .allN x matrix, assumps := ctx, isHyp := false }
                else none
            | _, _ => none
          else none
      | _, _ => none
  | .witnessN pFact x matrix t =>
      match store.get pFact with
      | some lF =>
          match matrix.substN x t with
          | some inst =>
              if lF.formula == inst then
                some { formula := .exN x matrix, assumps := lF.assumps, isHyp := false }
              else none
          | none => none
      | none => none
  | .witnessS pFact X matrix Y =>
      match store.get pFact with
      | some lF =>
          match matrix.substS X Y with
          | some inst =>
              if lF.formula == inst then
                some { formula := .exS X matrix, assumps := lF.assumps, isHyp := false }
              else none
          | none => none
      | none => none
  | .openN pEx pH pC eigen =>
      match store.get pEx, store.get pH, store.get pC with
      | some lEx, some lH, some lC =>
          match lEx.formula with
          | .exN x body =>
              if lH.isHyp then
                match body.substN x (.var eigen) with
                | some assumed =>
                    let ctx := mergeAssumps lEx.assumps (eraseAssump pH lC.assumps)
                    if (lH.formula == assumed) &&
                       !lEx.formula.hasFreeN eigen &&
                       !lC.formula.hasFreeN eigen &&
                       freshAssumpsN eigen ctx then
                      some { formula := lC.formula, assumps := ctx, isHyp := false }
                    else none
                | none => none
              else none
          | _ => none
      | _, _, _ => none
  | .openS pEx pH pC eigen =>
      match store.get pEx, store.get pH, store.get pC with
      | some lEx, some lH, some lC =>
          match lEx.formula with
          | .exS X body =>
              if lH.isHyp then
                match body.substS X eigen with
                | some assumed =>
                    let ctx := mergeAssumps lEx.assumps (eraseAssump pH lC.assumps)
                    if (lH.formula == assumed) &&
                       !lEx.formula.hasFreeS eigen &&
                       !lC.formula.hasFreeS eigen &&
                       freshAssumpsS eigen ctx then
                      some { formula := lC.formula, assumps := ctx, isHyp := false }
                    else none
                | none => none
              else none
          | _ => none
      | _, _, _ => none

def checkDedAux (store : PTree CheckedLine) (idx : Nat) :
    List DedStep → Option CheckedLine
  | [] => none
  | [s] =>
      if idx < PTree.maxCap then checkStep store idx s else none
  | s :: rest =>
      if idx < PTree.maxCap then
        match checkStep store idx s with
        | none => none
        | some cl => checkDedAux (store.set idx cl) (idx + 1) rest
      else none

/-- Verified reflective checker for native `Deduction` DAGs.
    Succeeds with `some f` iff every inference is valid and the final line has ZERO
    open assumptions. -/
def checkDed (dag : DedDAG) : Option Formula :=
  match checkDedAux .empty 0 dag with
  | some cl => if cl.assumps.isEmpty then some cl.formula else none
  | none    => none

/-! ### 7. Soundness Proof of `checkDed` (`0` `sorry`, `0` `native_decide`) -/

def LineValid (cl : CheckedLine) : Prop :=
  ∀ ρ σ, (∀ p ∈ cl.assumps, p.2.holds ρ σ) → cl.formula.holds ρ σ

def StoreInv (store : PTree CheckedLine) (nextIdx : Nat) : Prop :=
  nextIdx ≤ PTree.maxCap ∧
  (∀ i, nextIdx ≤ i → store.get i = none) ∧
  (∀ i cl, store.get i = some cl →
    LineValid cl ∧
    (∀ p ∈ cl.assumps, p.1 < nextIdx ∧ ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2))

theorem mem_insertAssump_iff {p q : Nat × Formula} {xs : List (Nat × Formula)}
    (h : p ∈ insertAssump q xs) : p = q ∨ p ∈ xs := by
  unfold insertAssump at h
  split at h
  · exact Or.inr h
  · simp only [List.mem_cons] at h
    exact h

theorem mem_mergeAssumps_iff {p : Nat × Formula} {xs ys : List (Nat × Formula)}
    (h : p ∈ mergeAssumps xs ys) : p ∈ xs ∨ p ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons x xs ih =>
      simp only [mergeAssumps] at h
      rcases mem_insertAssump_iff h with rfl | h'
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih h' with hx | hy
        · exact Or.inl (List.mem_cons_of_mem x hx)
        · exact Or.inr hy

theorem mem_eraseAssump_of_mem {idx : Nat} {p : Nat × Formula} {xs : List (Nat × Formula)}
    (hmem : p ∈ xs) (hne : p.1 ≠ idx) : p ∈ eraseAssump idx xs := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
      rcases x with ⟨i, f⟩
      simp only [eraseAssump]
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htl
      · have hne' : (i == idx) = false := by simp [hne]
        rw [hne']
        exact List.mem_cons_self ..
      · split
        · exact ih htl
        · exact List.mem_cons_of_mem _ (ih htl)

theorem mem_of_mem_eraseAssump {idx : Nat} {p : Nat × Formula} {xs : List (Nat × Formula)}
    (h : p ∈ eraseAssump idx xs) : p ∈ xs ∧ p.1 ≠ idx := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
      rcases x with ⟨i, f⟩
      simp only [eraseAssump] at h
      split at h
      · rename_i heq
        rcases ih h with ⟨hm, hne⟩
        exact ⟨List.mem_cons_of_mem _ hm, hne⟩
      · rename_i hne
        simp only [List.mem_cons] at h
        rcases h with rfl | htl
        · exact ⟨List.mem_cons_self .., by simpa using hne⟩
        · rcases ih htl with ⟨hm, hne'⟩
          exact ⟨List.mem_cons_of_mem _ hm, hne'⟩

theorem freshAssumpsN_spec {x : Nat} {xs : List (Nat × Formula)}
    (hf : freshAssumpsN x xs = true) : ∀ p ∈ xs, p.2.hasFreeN x = false := by
  induction xs with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
      rcases hd with ⟨i, f⟩
      simp only [freshAssumpsN, Bool.and_eq_true, Bool.not_eq_true'] at hf
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact hf.1
      · exact ih hf.2 p htl

theorem freshAssumpsS_spec {X : Nat} {xs : List (Nat × Formula)}
    (hf : freshAssumpsS X xs = true) : ∀ p ∈ xs, p.2.hasFreeS X = false := by
  induction xs with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
      rcases hd with ⟨i, f⟩
      simp only [freshAssumpsS, Bool.and_eq_true, Bool.not_eq_true'] at hf
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact hf.1
      · exact ih hf.2 p htl

theorem hasAssumpIdx_true_iff {idx : Nat} {xs : List (Nat × Formula)} :
    hasAssumpIdx idx xs = true ↔ ∃ q ∈ xs, q.1 = idx := by
  induction xs with
  | nil => simp [hasAssumpIdx]
  | cons hd tl ih =>
      rcases hd with ⟨i, f⟩
      simp only [hasAssumpIdx, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]
      constructor
      · rintro (rfl | ⟨q, hq, hqi⟩)
        · exact ⟨(i, f), Or.inl rfl, rfl⟩
        · exact ⟨q, Or.inr hq, hqi⟩
      · rintro ⟨q, rfl | hq, hqi⟩
        · exact Or.inl hqi
        · exact Or.inr ⟨q, hq, hqi⟩

theorem exists_in_insertAssump_self (p : Nat × Formula) (xs : List (Nat × Formula)) :
    ∃ q ∈ insertAssump p xs, q.1 = p.1 := by
  unfold insertAssump
  cases h : hasAssumpIdx p.1 xs
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨p, List.mem_cons_self .., rfl⟩
  · simp only [↓reduceIte]
    exact hasAssumpIdx_true_iff.mp h

theorem exists_in_insertAssump_old (p r : Nat × Formula) (xs : List (Nat × Formula))
    (hr : r ∈ xs) : ∃ q ∈ insertAssump p xs, q.1 = r.1 := by
  unfold insertAssump
  split
  · exact ⟨r, hr, rfl⟩
  · exact ⟨r, List.mem_cons_of_mem p hr, rfl⟩

theorem exists_in_mergeAssumps_left {xs ys : List (Nat × Formula)} {p : Nat × Formula}
    (hp : p ∈ xs) : ∃ q ∈ mergeAssumps xs ys, q.1 = p.1 := by
  induction xs with
  | nil => cases hp
  | cons x xs ih =>
      simp only [mergeAssumps]
      simp only [List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact exists_in_insertAssump_self p (mergeAssumps xs ys)
      · rcases ih htl with ⟨q, hq, hqi⟩
        rcases exists_in_insertAssump_old x q (mergeAssumps xs ys) hq with ⟨q', hq', hq'i⟩
        exact ⟨q', hq', hq'i.trans hqi⟩

theorem exists_in_mergeAssumps_right {xs ys : List (Nat × Formula)} {p : Nat × Formula}
    (hp : p ∈ ys) : ∃ q ∈ mergeAssumps xs ys, q.1 = p.1 := by
  induction xs with
  | nil => exact ⟨p, hp, rfl⟩
  | cons x xs ih =>
      simp only [mergeAssumps]
      rcases ih with ⟨q, hq, hqi⟩
      rcases exists_in_insertAssump_old x q (mergeAssumps xs ys) hq with ⟨q', hq', hq'i⟩
      exact ⟨q', hq', hq'i.trans hqi⟩

/-- Helper: if every assumption in `xs` and `ys` is witnessed in `store`, then truth of
    `mergeAssumps xs ys` implies truth of both `xs` and `ys`. -/
theorem holds_of_merge_left {store : PTree CheckedLine} {xs ys : List (Nat × Formula)}
    {ρ : EnvN} {σ : EnvS}
    (hWxs : ∀ p ∈ xs, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (hWys : ∀ p ∈ ys, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (h : ∀ q ∈ mergeAssumps xs ys, q.2.holds ρ σ) :
    ∀ p ∈ xs, p.2.holds ρ σ := by
  intro p hp
  rcases exists_in_mergeAssumps_left (ys := ys) hp with ⟨q, hq, hqi⟩
  have hWq : ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 := by
    rcases mem_mergeAssumps_iff hq with hql | hqr
    · exact hWxs q hql
    · exact hWys q hqr
  rcases hWxs p hp with ⟨hl1, hget1, hf1⟩
  rcases hWq with ⟨hl2, hget2, hf2⟩
  rw [hqi, hget1] at hget2
  injection hget2 with hEq
  subst hEq
  have hEqF : q.2 = p.2 := hf2.symm.trans hf1
  rw [← hEqF]
  exact h q hq

theorem holds_of_merge_right {store : PTree CheckedLine} {xs ys : List (Nat × Formula)}
    {ρ : EnvN} {σ : EnvS}
    (hWxs : ∀ p ∈ xs, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (hWys : ∀ p ∈ ys, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (h : ∀ q ∈ mergeAssumps xs ys, q.2.holds ρ σ) :
    ∀ p ∈ ys, p.2.holds ρ σ := by
  intro p hp
  rcases exists_in_mergeAssumps_right (xs := xs) hp with ⟨q, hq, hqi⟩
  have hWq : ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 := by
    rcases mem_mergeAssumps_iff hq with hql | hqr
    · exact hWxs q hql
    · exact hWys q hqr
  rcases hWys p hp with ⟨hl1, hget1, hf1⟩
  rcases hWq with ⟨hl2, hget2, hf2⟩
  rw [hqi, hget1] at hget2
  injection hget2 with hEq
  subst hEq
  have hEqF : q.2 = p.2 := hf2.symm.trans hf1
  rw [← hEqF]
  exact h q hq

theorem naturalBarFormula_valid {x : Nat} {matrix : Formula} {y slack U : Nat} {f : Formula}
    (h : naturalBarFormula x matrix y slack U = some f) : ValidInStandardModel f := by
  unfold naturalBarFormula at h
  split at h
  · cases h
  · rename_i hdist
    cases matrix with
    | allS W body =>
        dsimp only at h
        split at h
        · cases h
        · rename_i hside
          cases hsub : (Formula.allS W body).substN x (.var y) with
          | none => rw [hsub] at h; cases h
          | some matY =>
              rw [hsub] at h
              simp only [Option.some.injEq] at h
              subst h
              have hxy : x ≠ y := by intro heq; apply hdist; simp [heq]
              have hxs : x ≠ slack := by intro heq; apply hdist; simp [heq]
              have hys : y ≠ slack := by intro heq; apply hdist; simp [heq]
              have hyNotVar : (Formula.allS W body).hasVarN y = false := by
                cases hv : (Formula.allS W body).hasVarN y
                · rfl
                · exfalso; apply hside; simp [hv]
              have hyNotFree : (Formula.allS W body).hasFreeN y = false :=
                Formula.hasFreeN_false_of_hasVarN_false hyNotVar
              intro ρ σ _ hprog n
              refine Nat.strongRecOn (motive := fun k => (Formula.allS W body).holds (updateN ρ x k) σ) n ?_
              intro k ih
              apply hprog k
              intro m hless
              rcases hless with ⟨s, hs⟩
              simp only [Formula.holds, Term.eval, updateN, beq_self_eq_true, ↓reduceIte] at hs
              have hys' : (y == slack) = false := by simp [hys]
              have hxs' : (x == slack) = false := by simp [hxs]
              have hxy' : (x == y) = false := by simp [hxy]
              rw [hys', hxs', hxy'] at hs
              simp only [Bool.false_eq_true, ↓reduceIte] at hs
              have hmk : m < k := by omega
              have hih := ih m hmk
              refine (Formula.holds_substN hsub (updateN (updateN ρ x k) y m) σ).mpr ?_
              have hevalY : (Term.var y).eval (updateN (updateN ρ x k) y m) = m := by
                simp [Term.eval, updateN]
              rw [hevalY]
              exact (Formula.holds_congr (fun z hz => by
                simp only [updateN]
                by_cases hzx : z = x
                · subst hzx; simp
                · by_cases hzy : z = y
                  · subst hzy; rw [hyNotFree] at hz; cases hz
                  · simp [hzx, hzy]) (fun _ _ => rfl)).mpr hih
    | eq _ _ | mem _ _ | not _ | and _ _ | or _ _ | imp _ _ | allN _ _ | exN _ _ | exS _ _ =>
        cases h

theorem compFormula_valid {x : Nat} {matrix : Formula} {U : Nat} {f : Formula}
    (h : compFormula x matrix U = some f) : ValidInStandardModel f := by
  unfold compFormula at h
  split at h
  · cases h
  · rename_i hside
    simp only [Option.some.injEq] at h
    subst h
    have hUnotVar : matrix.hasVarS U = false := by
      cases hv : matrix.hasVarS U
      · rfl
      · exfalso; apply hside; simp [hv]
    have hUnotFree : matrix.hasFreeS U = false :=
      Formula.hasFreeS_false_of_hasVarS_false hUnotVar
    intro ρ σ
    refine ⟨fun n => matrix.holds (updateN ρ x n) σ, ?_⟩
    intro n
    simp only [Formula.holds, Term.eval, updateN_self, updateS_self]
    have hiff := Formula.holds_updateS_unused (ρ := updateN ρ x n) (σ := σ)
                   (S := fun m => matrix.holds (updateN ρ x m) σ) hUnotFree
    exact ⟨hiff.mp, hiff.mpr⟩

/-- Every single rule checked by `checkStep` preserves `LineValid` and assumption witnessing. -/
theorem checkStep_sound {store : PTree CheckedLine} {idx : Nat} {s : DedStep} {cl : CheckedLine}
    (hInv : StoreInv store idx)
    (hStep : checkStep store idx s = some cl) :
    LineValid cl ∧
    (∀ p ∈ cl.assumps,
      (p.1 = idx ∧ cl.formula = p.2 ∧ cl.isHyp = true) ∨
      (p.1 < idx ∧ ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)) := by
  rcases hInv with ⟨_, _, hStore⟩
  have hWit : ∀ i l, store.get i = some l →
      ∀ p ∈ l.assumps, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2 := by
    intro i l hget p hp
    exact ((hStore i l hget).2 p hp).2
  cases s with
  | hyp f =>
      simp only [checkStep, Option.some.injEq] at hStep; subst hStep
      refine ⟨fun ρ σ h => h (idx, f) (List.mem_cons_self ..), ?_⟩
      intro p hp
      simp only [List.mem_singleton] at hp; subst hp
      exact Or.inl ⟨rfl, rfl, rfl⟩
  | reflex t =>
      simp only [checkStep, Option.some.injEq] at hStep; subst hStep
      exact ⟨fun _ _ _ => rfl, fun _ hp => by cases hp⟩
  | barNatPi11 x matrix y slack U =>
      simp only [checkStep, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨f, hf, rfl⟩
      exact ⟨fun ρ σ _ => naturalBarFormula_valid hf ρ σ, fun _ hp => by cases hp⟩
  | comp x matrix U =>
      simp only [checkStep, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨f, hf, rfl⟩
      exact ⟨fun ρ σ _ => compFormula_valid hf ρ σ, fun _ hp => by cases hp⟩
  | addzero =>
      simp only [checkStep, Option.some.injEq] at hStep; subst hStep
      exact ⟨fun _ _ _ n => Nat.add_zero n, fun _ hp => by cases hp⟩
  | addsucc =>
      simp only [checkStep, Option.some.injEq] at hStep; subst hStep
      refine ⟨fun ρ σ _ n m => ?_, fun _ hp => by cases hp⟩
      simp only [Formula.holds, Term.eval, updateN]
      rfl
  | mulzero =>
      simp only [checkStep, Option.some.injEq] at hStep; subst hStep
      exact ⟨fun _ _ _ n => Nat.mul_zero n, fun _ hp => by cases hp⟩
  | mulsucc =>
      simp only [checkStep, Option.some.injEq] at hStep; subst hStep
      refine ⟨fun ρ σ _ n m => ?_, fun _ hp => by cases hp⟩
      simp only [Formula.holds, Term.eval, updateN]
      exact Nat.mul_succ n m
  | succinj =>
      simp only [checkStep, Option.some.injEq] at hStep; subst hStep
      refine ⟨fun ρ σ _ n m h => ?_, fun _ hp => by cases hp⟩
      simp only [Formula.holds, Term.eval, updateN] at h ⊢
      exact Nat.succ.inj h
  | succnonzero =>
      simp only [checkStep, Option.some.injEq] at hStep; subst hStep
      refine ⟨fun ρ σ _ n h => ?_, fun _ hp => by cases hp⟩
      simp only [Formula.holds, Term.eval, updateN] at h
      exact Nat.succ_ne_zero n h
  | specN p t =>
      simp only [checkStep] at hStep
      cases hget : store.get p <;> simp only [hget] at hStep
      · cases hStep
      · rename_i lp
        rcases hStore p lp hget with ⟨hVal, hAss⟩
        cases hf : lp.formula <;> simp only [hf] at hStep
        all_goals try cases hStep
        rename_i x body
        simp only [Option.map_eq_some_iff] at hStep
        rcases hStep with ⟨f, hsub, rfl⟩
        refine ⟨fun ρ σ hctx => ?_, fun q hq => Or.inr (hAss q hq)⟩
        have hall := hVal ρ σ hctx
        rw [hf] at hall
        exact (Formula.holds_substN hsub ρ σ).mpr (hall (t.eval ρ))
  | specS p Y =>
      simp only [checkStep] at hStep
      cases hget : store.get p <;> simp only [hget] at hStep
      · cases hStep
      · rename_i lp
        rcases hStore p lp hget with ⟨hVal, hAss⟩
        cases hf : lp.formula <;> simp only [hf] at hStep
        all_goals try cases hStep
        rename_i X body
        simp only [Option.map_eq_some_iff] at hStep
        rcases hStep with ⟨f, hsub, rfl⟩
        refine ⟨fun ρ σ hctx => ?_, fun q hq => Or.inr (hAss q hq)⟩
        have hall := hVal ρ σ hctx
        rw [hf] at hall
        exact (Formula.holds_substS hsub ρ σ).mpr (hall (σ Y))
  | genN p x =>
      simp only [checkStep] at hStep
      cases hget : store.get p <;> simp only [hget] at hStep
      · cases hStep
      · rename_i lp
        rcases hStore p lp hget with ⟨hVal, hAss⟩
        cases hfr : freshAssumpsN x lp.assumps <;> simp only [hfr, ↓reduceIte] at hStep
        · cases hStep
        · simp only [Option.some.injEq] at hStep; subst hStep
          refine ⟨fun ρ σ hctx n => ?_, fun q hq => Or.inr (hAss q hq)⟩
          apply hVal (updateN ρ x n) σ
          intro q hq
          exact (Formula.holds_updateN_unused (freshAssumpsN_spec hfr q hq)).mpr (hctx q hq)
  | genS p X =>
      simp only [checkStep] at hStep
      cases hget : store.get p <;> simp only [hget] at hStep
      · cases hStep
      · rename_i lp
        rcases hStore p lp hget with ⟨hVal, hAss⟩
        cases hfr : freshAssumpsS X lp.assumps <;> simp only [hfr, ↓reduceIte] at hStep
        · cases hStep
        · simp only [Option.some.injEq] at hStep; subst hStep
          refine ⟨fun ρ σ hctx S => ?_, fun q hq => Or.inr (hAss q hq)⟩
          apply hVal ρ (updateS σ X S)
          intro q hq
          exact (Formula.holds_updateS_unused (freshAssumpsS_spec hfr q hq)).mpr (hctx q hq)
  | intro pH pB =>
      simp only [checkStep] at hStep
      cases hgetH : store.get pH <;> simp only [hgetH] at hStep
      · cases hStep
      · cases hgetB : store.get pB <;> simp only [hgetB] at hStep
        · cases hStep
        · rename_i lH lB
          rcases hStore pB lB hgetB with ⟨hValB, hAssB⟩
          cases hih : lH.isHyp <;> simp only [hih, ↓reduceIte] at hStep
          · cases hStep
          · simp only [Option.some.injEq] at hStep; subst hStep
            refine ⟨fun ρ σ hctx hH => ?_, fun q hq => Or.inr (hAssB q (mem_of_mem_eraseAssump hq).1)⟩
            apply hValB ρ σ
            intro q hq
            by_cases hqi : q.1 = pH
            · rcases (hAssB q hq).2 with ⟨hl, hgetq, hfq⟩
              rw [hqi, hgetH] at hgetq
              injection hgetq with hEq; subst hEq
              rw [← hfq]; exact hH
            · exact hctx q (mem_eraseAssump_of_mem hq hqi)
  | both pA pB =>
      simp only [checkStep] at hStep
      cases hgetA : store.get pA <;> simp only [hgetA] at hStep
      · cases hStep
      · cases hgetB : store.get pB <;> simp only [hgetB] at hStep
        · cases hStep
        · rename_i lA lB
          rcases hStore pA lA hgetA with ⟨hValA, hAssA⟩
          rcases hStore pB lB hgetB with ⟨hValB, hAssB⟩
          simp only [Option.some.injEq] at hStep; subst hStep
          refine ⟨fun ρ σ hctx => ⟨hValA ρ σ (holds_of_merge_left (hWit pA lA hgetA) (hWit pB lB hgetB) hctx),
                                  hValB ρ σ (holds_of_merge_right (hWit pA lA hgetA) (hWit pB lB hgetB) hctx)⟩,
                  fun q hq => ?_⟩
          rcases mem_mergeAssumps_iff hq with hqA | hqB
          · exact Or.inr (hAssA q hqA)
          · exact Or.inr (hAssB q hqB)
  | left p =>
      simp only [checkStep] at hStep
      cases hget : store.get p <;> simp only [hget] at hStep
      · cases hStep
      · rename_i lp
        rcases hStore p lp hget with ⟨hVal, hAss⟩
        cases hf : lp.formula <;> simp only [hf] at hStep
        all_goals try (cases hStep; done)
        simp only [Option.some.injEq] at hStep; subst hStep
        refine ⟨fun ρ σ hctx => ?_, fun q hq => Or.inr (hAss q hq)⟩
        have h := hVal ρ σ hctx; rw [hf] at h; exact h.1
  | right p =>
      simp only [checkStep] at hStep
      cases hget : store.get p <;> simp only [hget] at hStep
      · cases hStep
      · rename_i lp
        rcases hStore p lp hget with ⟨hVal, hAss⟩
        cases hf : lp.formula <;> simp only [hf] at hStep
        all_goals try (cases hStep; done)
        simp only [Option.some.injEq] at hStep; subst hStep
        refine ⟨fun ρ σ hctx => ?_, fun q hq => Or.inr (hAss q hq)⟩
        have h := hVal ρ σ hctx; rw [hf] at h; exact h.2
  | apply pI pP =>
      simp only [checkStep] at hStep
      cases hgetI : store.get pI <;> simp only [hgetI] at hStep
      · cases hStep
      · cases hgetP : store.get pP <;> simp only [hgetP] at hStep
        · cases hStep
        · rename_i lI lP
          rcases hStore pI lI hgetI with ⟨hValI, hAssI⟩
          rcases hStore pP lP hgetP with ⟨hValP, hAssP⟩
          cases hf : lI.formula <;> simp only [hf] at hStep
          all_goals try (cases hStep; done)
          rename_i ant cons
          cases heq : (ant == lP.formula) <;> simp only [heq, ↓reduceIte] at hStep
          · cases hStep
          · simp only [beq_iff_eq] at heq
            simp only [Option.some.injEq] at hStep; subst hStep
            refine ⟨fun ρ σ hctx => ?_, fun q hq => ?_⟩
            · have hI := hValI ρ σ (holds_of_merge_left (hWit pI lI hgetI) (hWit pP lP hgetP) hctx)
              have hP := hValP ρ σ (holds_of_merge_right (hWit pI lI hgetI) (hWit pP lP hgetP) hctx)
              rw [hf] at hI; rw [← heq] at hP
              exact hI hP
            · rcases mem_mergeAssumps_iff hq with hqI | hqP
              · exact Or.inr (hAssI q hqI)
              · exact Or.inr (hAssP q hqP)
  | em f =>
      simp only [checkStep, Option.some.injEq] at hStep; subst hStep
      exact ⟨fun ρ σ _ => Classical.em (f.holds ρ σ), fun _ hp => by cases hp⟩
  | orleft p other =>
      simp only [checkStep] at hStep
      cases hget : store.get p <;> simp only [hget] at hStep
      · cases hStep
      · rename_i lp
        rcases hStore p lp hget with ⟨hVal, hAss⟩
        simp only [Option.some.injEq] at hStep; subst hStep
        exact ⟨fun ρ σ hctx => Or.inl (hVal ρ σ hctx), fun q hq => Or.inr (hAss q hq)⟩
  | orright p other =>
      simp only [checkStep] at hStep
      cases hget : store.get p <;> simp only [hget] at hStep
      · cases hStep
      · rename_i lp
        rcases hStore p lp hget with ⟨hVal, hAss⟩
        simp only [Option.some.injEq] at hStep; subst hStep
        exact ⟨fun ρ σ hctx => Or.inr (hVal ρ σ hctx), fun q hq => Or.inr (hAss q hq)⟩
  | cases pOr pHL pRL pHR pRR =>
      simp only [checkStep] at hStep
      cases hgetOr : store.get pOr <;> simp only [hgetOr] at hStep
      · cases hStep
      · cases hgetHL : store.get pHL <;> simp only [hgetHL] at hStep
        · cases hStep
        · cases hgetRL : store.get pRL <;> simp only [hgetRL] at hStep
          · cases hStep
          · cases hgetHR : store.get pHR <;> simp only [hgetHR] at hStep
            · cases hStep
            · cases hgetRR : store.get pRR <;> simp only [hgetRR] at hStep
              · cases hStep
              · rename_i lOr lHL lRL lHR lRR
                rcases hStore pOr lOr hgetOr with ⟨hValOr, hAssOr⟩
                rcases hStore pRL lRL hgetRL with ⟨hValRL, hAssRL⟩
                rcases hStore pRR lRR hgetRR with ⟨hValRR, hAssRR⟩
                split at hStep
                · rename_i hcond
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨_, _⟩, hOrEq⟩, hResEq⟩
                  simp only [Option.some.injEq] at hStep; subst hStep
                  have hWRL : ∀ q ∈ eraseAssump pHL lRL.assumps, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 :=
                    fun q hq => (hAssRL q (mem_of_mem_eraseAssump hq).1).2
                  have hWRR : ∀ q ∈ eraseAssump pHR lRR.assumps, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 :=
                    fun q hq => (hAssRR q (mem_of_mem_eraseAssump hq).1).2
                  have hWLR : ∀ q ∈ mergeAssumps (eraseAssump pHL lRL.assumps) (eraseAssump pHR lRR.assumps),
                      ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 := by
                    intro q hq
                    rcases mem_mergeAssumps_iff hq with h1 | h2
                    · exact hWRL q h1
                    · exact hWRR q h2
                  refine ⟨fun ρ σ hctx => ?_, fun q hq => ?_⟩
                  · have hctxOr := holds_of_merge_left (hWit pOr lOr hgetOr) hWLR hctx
                    have hctxLR := holds_of_merge_right (hWit pOr lOr hgetOr) hWLR hctx
                    have hctxL := holds_of_merge_left hWRL hWRR hctxLR
                    have hctxR := holds_of_merge_right hWRL hWRR hctxLR
                    have hdisj := hValOr ρ σ hctxOr
                    rw [hOrEq] at hdisj
                    rcases hdisj with hL | hR
                    · apply hValRL ρ σ
                      intro q hq
                      by_cases hqi : q.1 = pHL
                      · rcases (hAssRL q hq).2 with ⟨hl, hgetq, hfq⟩
                        rw [hqi, hgetHL] at hgetq; injection hgetq with hEq; subst hEq
                        rw [← hfq]; exact hL
                      · exact hctxL q (mem_eraseAssump_of_mem hq hqi)
                    · rw [hResEq]
                      apply hValRR ρ σ
                      intro q hq
                      by_cases hqi : q.1 = pHR
                      · rcases (hAssRR q hq).2 with ⟨hl, hgetq, hfq⟩
                        rw [hqi, hgetHR] at hgetq; injection hgetq with hEq; subst hEq
                        rw [← hfq]; exact hR
                      · exact hctxR q (mem_eraseAssump_of_mem hq hqi)
                  · rcases mem_mergeAssumps_iff hq with hq1 | hq2
                    · exact Or.inr (hAssOr q hq1)
                    · rcases mem_mergeAssumps_iff hq2 with hqL | hqR
                      · exact Or.inr (hAssRL q (mem_of_mem_eraseAssump hqL).1)
                      · exact Or.inr (hAssRR q (mem_of_mem_eraseAssump hqR).1)
                · cases hStep
  | notintro pH pPos pNeg =>
      simp only [checkStep] at hStep
      cases hgetH : store.get pH <;> simp only [hgetH] at hStep
      · cases hStep
      · cases hgetP : store.get pPos <;> simp only [hgetP] at hStep
        · cases hStep
        · cases hgetN : store.get pNeg <;> simp only [hgetN] at hStep
          · cases hStep
          · rename_i lH lP lN
            rcases hStore pPos lP hgetP with ⟨hValP, hAssP⟩
            rcases hStore pNeg lN hgetN with ⟨hValN, hAssN⟩
            split at hStep
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨_, hNegEq⟩
              simp only [Option.some.injEq] at hStep; subst hStep
              refine ⟨fun ρ σ hctx hH => ?_, fun q hq => ?_⟩
              · have hMerge : ∀ q ∈ mergeAssumps lP.assumps lN.assumps, q.2.holds ρ σ := by
                  intro q hq
                  by_cases hqi : q.1 = pH
                  · have hWq : ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 := by
                      rcases mem_mergeAssumps_iff hq with h1 | h2
                      · exact (hAssP q h1).2
                      · exact (hAssN q h2).2
                    rcases hWq with ⟨hl, hgetq, hfq⟩
                    rw [hqi, hgetH] at hgetq; injection hgetq with hEq; subst hEq
                    rw [← hfq]; exact hH
                  · exact hctx q (mem_eraseAssump_of_mem hq hqi)
                have hP := hValP ρ σ (holds_of_merge_left (hWit pPos lP hgetP) (hWit pNeg lN hgetN) hMerge)
                have hN := hValN ρ σ (holds_of_merge_right (hWit pPos lP hgetP) (hWit pNeg lN hgetN) hMerge)
                rw [hNegEq] at hN
                exact hN hP
              · rcases mem_mergeAssumps_iff (mem_of_mem_eraseAssump hq).1 with h1 | h2
                · exact Or.inr (hAssP q h1)
                · exact Or.inr (hAssN q h2)
            · cases hStep
  | explode pPos pNeg f =>
      simp only [checkStep] at hStep
      cases hgetP : store.get pPos <;> simp only [hgetP] at hStep
      · cases hStep
      · cases hgetN : store.get pNeg <;> simp only [hgetN] at hStep
        · cases hStep
        · rename_i lP lN
          rcases hStore pPos lP hgetP with ⟨hValP, hAssP⟩
          rcases hStore pNeg lN hgetN with ⟨hValN, hAssN⟩
          split at hStep
          · rename_i hNegEq
            simp only [beq_iff_eq] at hNegEq
            simp only [Option.some.injEq] at hStep; subst hStep
            refine ⟨fun ρ σ hctx => ?_, fun q hq => ?_⟩
            · have hP := hValP ρ σ (holds_of_merge_left (hWit pPos lP hgetP) (hWit pNeg lN hgetN) hctx)
              have hN := hValN ρ σ (holds_of_merge_right (hWit pPos lP hgetP) (hWit pNeg lN hgetN) hctx)
              rw [hNegEq] at hN
              exact False.elim (hN hP)
            · rcases mem_mergeAssumps_iff hq with h1 | h2
              · exact Or.inr (hAssP q h1)
              · exact Or.inr (hAssN q h2)
          · cases hStep
  | sym p =>
      simp only [checkStep] at hStep
      cases hget : store.get p <;> simp only [hget] at hStep
      · cases hStep
      · rename_i lp
        rcases hStore p lp hget with ⟨hVal, hAss⟩
        cases hf : lp.formula <;> simp only [hf] at hStep
        all_goals try (cases hStep; done)
        simp only [Option.some.injEq] at hStep; subst hStep
        refine ⟨fun ρ σ hctx => ?_, fun q hq => Or.inr (hAss q hq)⟩
        have h := hVal ρ σ hctx; rw [hf] at h; exact Eq.symm h
  | trans pA pB =>
      simp only [checkStep] at hStep
      cases hgetA : store.get pA <;> simp only [hgetA] at hStep
      · cases hStep
      · cases hgetB : store.get pB <;> simp only [hgetB] at hStep
        · cases hStep
        · rename_i lA lB
          rcases hStore pA lA hgetA with ⟨hValA, hAssA⟩
          rcases hStore pB lB hgetB with ⟨hValB, hAssB⟩
          cases hfA : lA.formula <;> simp only [hfA] at hStep
          all_goals try (cases hStep; done)
          cases hfB : lB.formula <;> simp only [hfB] at hStep
          all_goals try (cases hStep; done)
          rename_i a b₁ b₂ c
          cases heq : (b₁ == b₂) <;> simp only [heq, ↓reduceIte] at hStep
          · cases hStep
          · simp only [beq_iff_eq] at heq; subst heq
            simp only [Option.some.injEq] at hStep; subst hStep
            refine ⟨fun ρ σ hctx => ?_, fun q hq => ?_⟩
            · have hA := hValA ρ σ (holds_of_merge_left (hWit pA lA hgetA) (hWit pB lB hgetB) hctx)
              have hB := hValB ρ σ (holds_of_merge_right (hWit pA lA hgetA) (hWit pB lB hgetB) hctx)
              rw [hfA] at hA; rw [hfB] at hB
              exact Eq.trans hA hB
            · rcases mem_mergeAssumps_iff hq with h1 | h2
              · exact Or.inr (hAssA q h1)
              · exact Or.inr (hAssB q h2)
  | cong pEq x tmpl =>
      simp only [checkStep] at hStep
      cases hget : store.get pEq <;> simp only [hget] at hStep
      · cases hStep
      · rename_i lE
        rcases hStore pEq lE hget with ⟨hVal, hAss⟩
        cases hf : lE.formula <;> simp only [hf] at hStep
        all_goals try (cases hStep; done)
        rename_i a b
        simp only [Option.some.injEq] at hStep; subst hStep
        refine ⟨fun ρ σ hctx => ?_, fun q hq => Or.inr (hAss q hq)⟩
        have h := hVal ρ σ hctx; rw [hf] at h
        simp only [Formula.holds, Term.eval_substN]
        rw [h]
  | subst pEq pPrem x tmpl =>
      simp only [checkStep] at hStep
      cases hgetE : store.get pEq <;> simp only [hgetE] at hStep
      · cases hStep
      · cases hgetP : store.get pPrem <;> simp only [hgetP] at hStep
        · cases hStep
        · rename_i lE lP
          rcases hStore pEq lE hgetE with ⟨hValE, hAssE⟩
          rcases hStore pPrem lP hgetP with ⟨hValP, hAssP⟩
          cases hf : lE.formula <;> simp only [hf] at hStep
          all_goals try (cases hStep; done)
          rename_i a b
          cases hsub1 : tmpl.substN x a <;> simp only [hsub1] at hStep
          · cases hStep
          · cases hsub2 : tmpl.substN x b <;> simp only [hsub2] at hStep
            · cases hStep
            · rename_i before after
              cases heq : (lP.formula == before) <;> simp only [heq, ↓reduceIte] at hStep
              · cases hStep
              · simp only [beq_iff_eq] at heq
                simp only [Option.some.injEq] at hStep; subst hStep
                refine ⟨fun ρ σ hctx => ?_, fun q hq => ?_⟩
                · have hE := hValE ρ σ (holds_of_merge_left (hWit pEq lE hgetE) (hWit pPrem lP hgetP) hctx)
                  have hP := hValP ρ σ (holds_of_merge_right (hWit pEq lE hgetE) (hWit pPrem lP hgetP) hctx)
                  rw [hf] at hE; rw [heq] at hP
                  have h1 := (Formula.holds_substN hsub1 ρ σ).mp hP
                  rw [hE] at h1
                  exact (Formula.holds_substN hsub2 ρ σ).mpr h1
                · rcases mem_mergeAssumps_iff hq with h1 | h2
                  · exact Or.inr (hAssE q h1)
                  · exact Or.inr (hAssP q h2)
  | ind pBase pStep x matrix =>
      simp only [checkStep] at hStep
      cases hgetB : store.get pBase <;> simp only [hgetB] at hStep
      · cases hStep
      · cases hgetS : store.get pStep <;> simp only [hgetS] at hStep
        · cases hStep
        · rename_i lB lS
          rcases hStore pBase lB hgetB with ⟨hValB, hAssB⟩
          rcases hStore pStep lS hgetS with ⟨hValS, hAssS⟩
          cases hfr : freshAssumpsN x (mergeAssumps lB.assumps lS.assumps) <;> simp only [hfr, ↓reduceIte] at hStep
          · cases hStep
          · cases hsub0 : matrix.substN x .zero <;> simp only [hsub0] at hStep
            · cases hStep
            · cases hsubS : matrix.substN x (.succ (.var x)) <;> simp only [hsubS] at hStep
              · cases hStep
              · rename_i baseF nextF
                split at hStep
                · rename_i hcond
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨hBeq, hSeq⟩
                  simp only [Option.some.injEq] at hStep; subst hStep
                  refine ⟨fun ρ σ hctx n => ?_, fun q hq => ?_⟩
                  · have hB := hValB ρ σ (holds_of_merge_left (hWit pBase lB hgetB) (hWit pStep lS hgetS) hctx)
                    have hS := hValS ρ σ (holds_of_merge_right (hWit pBase lB hgetB) (hWit pStep lS hgetS) hctx)
                    rw [hBeq] at hB; rw [hSeq] at hS
                    induction n with
                    | zero =>
                        exact (Formula.holds_substN hsub0 ρ σ).mp hB
                    | succ k ih =>
                        have hstep := hS k ih
                        have h1 := (Formula.holds_substN hsubS (updateN ρ x k) σ).mp hstep
                        have heval : (Term.succ (.var x)).eval (updateN ρ x k) = k + 1 := by
                          simp [Term.eval, updateN]
                        rw [heval] at h1
                        exact (Formula.holds_congr (fun z _ => by
                          simp only [updateN]; by_cases hzx : z = x <;> simp [hzx])
                          (fun _ _ => rfl)).mp h1
                  · rcases mem_mergeAssumps_iff hq with h1 | h2
                    · exact Or.inr (hAssB q h1)
                    · exact Or.inr (hAssS q h2)
                · cases hStep
  | witnessN pFact x matrix t =>
      simp only [checkStep] at hStep
      cases hget : store.get pFact <;> simp only [hget] at hStep
      · cases hStep
      · rename_i lF
        rcases hStore pFact lF hget with ⟨hVal, hAss⟩
        cases hsub : matrix.substN x t <;> simp only [hsub] at hStep
        · cases hStep
        · rename_i inst
          cases heq : (lF.formula == inst) <;> simp only [heq, ↓reduceIte] at hStep
          · cases hStep
          · simp only [beq_iff_eq] at heq
            simp only [Option.some.injEq] at hStep; subst hStep
            refine ⟨fun ρ σ hctx => ?_, fun q hq => Or.inr (hAss q hq)⟩
            have h := hVal ρ σ hctx; rw [heq] at h
            exact ⟨t.eval ρ, (Formula.holds_substN hsub ρ σ).mp h⟩
  | witnessS pFact X matrix Y =>
      simp only [checkStep] at hStep
      cases hget : store.get pFact <;> simp only [hget] at hStep
      · cases hStep
      · rename_i lF
        rcases hStore pFact lF hget with ⟨hVal, hAss⟩
        cases hsub : matrix.substS X Y <;> simp only [hsub] at hStep
        · cases hStep
        · rename_i inst
          cases heq : (lF.formula == inst) <;> simp only [heq, ↓reduceIte] at hStep
          · cases hStep
          · simp only [beq_iff_eq] at heq
            simp only [Option.some.injEq] at hStep; subst hStep
            refine ⟨fun ρ σ hctx => ?_, fun q hq => Or.inr (hAss q hq)⟩
            have h := hVal ρ σ hctx; rw [heq] at h
            exact ⟨σ Y, (Formula.holds_substS hsub ρ σ).mp h⟩
  | openN pEx pH pC eigen =>
      simp only [checkStep] at hStep
      cases hgetEx : store.get pEx <;> simp only [hgetEx] at hStep
      · cases hStep
      · cases hgetH : store.get pH <;> simp only [hgetH] at hStep
        · cases hStep
        · cases hgetC : store.get pC <;> simp only [hgetC] at hStep
          · cases hStep
          · rename_i lEx lH lC
            rcases hStore pEx lEx hgetEx with ⟨hValEx, hAssEx⟩
            rcases hStore pC lC hgetC with ⟨hValC, hAssC⟩
            cases hf : lEx.formula <;> simp only [hf] at hStep
            all_goals try (cases hStep; done)
            rename_i x body
            cases hih : lH.isHyp <;> simp only [hih, ↓reduceIte] at hStep
            · cases hStep
            · cases hsub : body.substN x (.var eigen) <;> simp only [hsub] at hStep
              · cases hStep
              · rename_i assumed
                split at hStep
                · rename_i hcond
                  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨hHeq, hNotEx⟩, hNotC⟩, hFrCtx⟩
                  simp only [Option.some.injEq] at hStep; subst hStep
                  have hWC : ∀ q ∈ eraseAssump pH lC.assumps, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 :=
                    fun q hq => (hAssC q (mem_of_mem_eraseAssump hq).1).2
                  refine ⟨fun ρ σ hctx => ?_, fun q hq => ?_⟩
                  · have hEx := hValEx ρ σ (holds_of_merge_left (hWit pEx lEx hgetEx) hWC hctx)
                    rw [hf] at hEx
                    rcases hEx with ⟨n, hn⟩
                    have hctx' : ∀ q ∈ mergeAssumps lEx.assumps (eraseAssump pH lC.assumps),
                        q.2.holds (updateN ρ eigen n) σ := fun q hq =>
                      (Formula.holds_updateN_unused (freshAssumpsN_spec hFrCtx q hq)).mpr (hctx q hq)
                    have hctxC' := holds_of_merge_right (hWit pEx lEx hgetEx) hWC hctx'
                    have hC' : lC.formula.holds (updateN ρ eigen n) σ := by
                      apply hValC (updateN ρ eigen n) σ
                      intro q hq
                      by_cases hqi : q.1 = pH
                      · rcases (hAssC q hq).2 with ⟨hl, hgetq, hfq⟩
                        rw [hqi, hgetH] at hgetq; injection hgetq with hEq; subst hEq
                        rw [← hfq, hHeq]
                        refine (Formula.holds_substN hsub (updateN ρ eigen n) σ).mpr ?_
                        have hev : (Term.var eigen).eval (updateN ρ eigen n) = n := by
                          simp [Term.eval, updateN]
                        rw [hev]
                        exact (Formula.holds_congr (fun z hz => by
                          simp only [updateN]
                          by_cases hzx : z = x
                          · subst hzx; simp
                          · by_cases hze : z = eigen
                            · subst hze
                              exfalso
                              have : (Formula.exN x body).hasFreeN z = true := by
                                simp [Formula.hasFreeN, Ne.symm hzx, hz]
                              rw [this] at hNotEx; cases hNotEx
                            · simp [hzx, hze]) (fun _ _ => rfl)).mpr hn
                      · exact hctxC' q (mem_eraseAssump_of_mem hq hqi)
                    exact (Formula.holds_updateN_unused hNotC).mp hC'
                  · rcases mem_mergeAssumps_iff hq with h1 | h2
                    · exact Or.inr (hAssEx q h1)
                    · exact Or.inr (hAssC q (mem_of_mem_eraseAssump h2).1)
                · cases hStep
  | openS pEx pH pC eigen =>
      simp only [checkStep] at hStep
      cases hgetEx : store.get pEx <;> simp only [hgetEx] at hStep
      · cases hStep
      · cases hgetH : store.get pH <;> simp only [hgetH] at hStep
        · cases hStep
        · cases hgetC : store.get pC <;> simp only [hgetC] at hStep
          · cases hStep
          · rename_i lEx lH lC
            rcases hStore pEx lEx hgetEx with ⟨hValEx, hAssEx⟩
            rcases hStore pC lC hgetC with ⟨hValC, hAssC⟩
            cases hf : lEx.formula <;> simp only [hf] at hStep
            all_goals try (cases hStep; done)
            rename_i X body
            cases hih : lH.isHyp <;> simp only [hih, ↓reduceIte] at hStep
            · cases hStep
            · cases hsub : body.substS X eigen <;> simp only [hsub] at hStep
              · cases hStep
              · rename_i assumed
                split at hStep
                · rename_i hcond
                  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨hHeq, hNotEx⟩, hNotC⟩, hFrCtx⟩
                  simp only [Option.some.injEq] at hStep; subst hStep
                  have hWC : ∀ q ∈ eraseAssump pH lC.assumps, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 :=
                    fun q hq => (hAssC q (mem_of_mem_eraseAssump hq).1).2
                  refine ⟨fun ρ σ hctx => ?_, fun q hq => ?_⟩
                  · have hEx := hValEx ρ σ (holds_of_merge_left (hWit pEx lEx hgetEx) hWC hctx)
                    rw [hf] at hEx
                    rcases hEx with ⟨S, hS⟩
                    have hctx' : ∀ q ∈ mergeAssumps lEx.assumps (eraseAssump pH lC.assumps),
                        q.2.holds ρ (updateS σ eigen S) := fun q hq =>
                      (Formula.holds_updateS_unused (freshAssumpsS_spec hFrCtx q hq)).mpr (hctx q hq)
                    have hctxC' := holds_of_merge_right (hWit pEx lEx hgetEx) hWC hctx'
                    have hC' : lC.formula.holds ρ (updateS σ eigen S) := by
                      apply hValC ρ (updateS σ eigen S)
                      intro q hq
                      by_cases hqi : q.1 = pH
                      · rcases (hAssC q hq).2 with ⟨hl, hgetq, hfq⟩
                        rw [hqi, hgetH] at hgetq; injection hgetq with hEq; subst hEq
                        rw [← hfq, hHeq]
                        refine (Formula.holds_substS hsub ρ (updateS σ eigen S)).mpr ?_
                        rw [updateS_self]
                        exact (Formula.holds_congr (fun _ _ => rfl) (fun Z hZ => by
                          simp only [updateS]
                          by_cases hZX : Z = X
                          · subst hZX; simp
                          · by_cases hZe : Z = eigen
                            · subst hZe
                              exfalso
                              have : (Formula.exS X body).hasFreeS Z = true := by
                                simp [Formula.hasFreeS, Ne.symm hZX, hZ]
                              rw [this] at hNotEx; cases hNotEx
                            · simp [hZX, hZe])).mpr hS
                      · exact hctxC' q (mem_eraseAssump_of_mem hq hqi)
                    exact (Formula.holds_updateS_unused hNotC).mp hC'
                  · rcases mem_mergeAssumps_iff hq with h1 | h2
                    · exact Or.inr (hAssEx q h1)
                    · exact Or.inr (hAssC q (mem_of_mem_eraseAssump h2).1)
                · cases hStep

theorem StoreInv_insert {store : PTree CheckedLine} {idx : Nat} {s : DedStep} {cl : CheckedLine}
    (hInv : StoreInv store idx) (hIdx : idx < PTree.maxCap)
    (hStep : checkStep store idx s = some cl) :
    StoreInv (store.set idx cl) (idx + 1) := by
  rcases checkStep_sound hInv hStep with ⟨hValCl, hAssCl⟩
  rcases hInv with ⟨_, hNone, hStore⟩
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    rw [PTree.get_set_ne store hIdx (by omega)]
    exact hNone i (by omega)
  · intro i l hget
    by_cases hi : i = idx
    · subst hi
      rw [PTree.get_set_eq store hIdx cl] at hget
      injection hget with hEq; subst hEq
      refine ⟨hValCl, fun p hp => ?_⟩
      rcases hAssCl p hp with ⟨hpIdx, hClF, _⟩ | ⟨hpLt, hl, hgetP, hlf⟩
      · refine ⟨by omega, cl, ?_, hClF⟩
        rw [hpIdx, PTree.get_set_eq store hIdx cl]
      · refine ⟨by omega, hl, ?_, hlf⟩
        rw [PTree.get_set_ne store hIdx (by omega)]
        exact hgetP
    · rw [PTree.get_set_ne store hIdx (Ne.symm hi)] at hget
      rcases hStore i l hget with ⟨hValL, hAssL⟩
      refine ⟨hValL, fun p hp => ?_⟩
      rcases hAssL p hp with ⟨hpLt, hl, hgetP, hlf⟩
      refine ⟨by omega, hl, ?_, hlf⟩
      rw [PTree.get_set_ne store hIdx (by omega)]
      exact hgetP

theorem StoreInv_empty : StoreInv (.empty : PTree CheckedLine) 0 := by
  refine ⟨by decide, fun i _ => PTree.get_empty i, fun i cl hget => ?_⟩
  rw [PTree.get_empty] at hget
  cases hget

theorem checkDedAux_sound {store : PTree CheckedLine} {idx : Nat} {steps : List DedStep}
    {cl : CheckedLine} (hInv : StoreInv store idx)
    (hRun : checkDedAux store idx steps = some cl) :
    LineValid cl := by
  induction steps generalizing store idx with
  | nil => cases hRun
  | cons s rest ih =>
      cases rest with
      | nil =>
          simp only [checkDedAux] at hRun
          split at hRun
          · exact (checkStep_sound hInv hRun).1
          · cases hRun
      | cons s2 rest2 =>
          simp only [checkDedAux] at hRun
          split at hRun
          · rename_i hIdx
            cases hStep : checkStep store idx s <;> simp only [hStep] at hRun
            · cases hRun
            · rename_i cl0
              exact ih (StoreInv_insert hInv hIdx hStep) hRun
          · cases hRun

/-- **Soundness Theorem 1**: Every native `Deduction` DAG accepted by `checkDed` is valid
    in the standard model `(ℕ, 𝒫(ℕ))`. -/
theorem checkDed_sound {dag : DedDAG} {f : Formula}
    (h : checkDed dag = some f) : ValidInStandardModel f := by
  unfold checkDed at h
  cases hAux : checkDedAux .empty 0 dag <;> simp only [hAux] at h
  · cases h
  · rename_i cl
    split at h
    · rename_i hemp
      simp only [Option.some.injEq] at h; subst h
      have hVal := checkDedAux_sound StoreInv_empty hAux
      intro ρ σ
      apply hVal ρ σ
      intro p hp
      cases hA : cl.assumps with
      | nil => rw [hA] at hp; cases hp
      | cons _ _ => rw [hA] at hemp; simp at hemp
    · cases h

/-! ### 8. Verified RW Proof Calculus, Multi-Cut DAG Checker (`checkCutDAG`), & Tower Assembly -/

/-- Symbol/step cost of a single `DedStep` (explicit upper bound matching `Deduction.records`). -/
def stepCost : DedStep → Nat
  | .hyp f                 => f.size + 4
  | .reflex t              => 2 * t.size + 4
  | .barNatPi11 _ m _ _ _  => 4 * m.size + 32
  | .comp _ m _            => 2 * m.size + 16
  | .em f                  => 2 * f.size + 4
  | .orleft _ f            => f.size + 4
  | .orright _ f           => f.size + 4
  | .explode _ _ f         => f.size + 4
  | .cong _ _ t            => 2 * t.size + 8
  | .subst _ _ _ f         => 2 * f.size + 8
  | .ind _ _ _ f           => 3 * f.size + 12
  | .witnessN _ _ f t      => f.size + t.size + 8
  | .witnessS _ _ f _      => f.size + 8
  | .specN _ t             => t.size + 4
  | _                      => 8

/-- Explicit computable RW compilation cost of a closed native `Deduction` DAG. -/
def dedRWCost : DedDAG → Nat
  | []      => 1
  | s :: ss => stepCost s + dedRWCost ss

/-- Explicit RW cut overhead for eliminating cut formula `A` against `A → B`. -/
def cutCost (A B : Formula) : Nat := A.size + B.size + 2

/-- Verified closed RW proof relation with explicit length certificate `c`. -/
inductive RWProof : Formula → Nat → Prop where
  | ofDed  {dag : DedDAG} {f : Formula} (h : checkDed dag = some f) :
      RWProof f (dedRWCost dag)
  | cut    {A B : Formula} {c₁ c₂ : Nat} (hA : RWProof A c₁) (hImp : RWProof (.imp A B) c₂) :
      RWProof B (c₁ + c₂ + cutCost A B)
  | weaken {f : Formula} {c₁ c₂ : Nat} (h : RWProof f c₁) (hle : c₁ ≤ c₂) :
      RWProof f c₂

theorem RWProof.sound {f : Formula} {c : Nat} (h : RWProof f c) : ValidInStandardModel f := by
  induction h with
  | ofDed hd => exact checkDed_sound hd
  | cut _ _ ihA ihImp => exact fun ρ σ => ihImp ρ σ (ihA ρ σ)
  | weaken _ _ ih => exact ih

/-- `f` admits a verified closed RW proof of length `≤ cap`. -/
def HasRWProofOfLenLe (f : Formula) (cap : Nat) : Prop :=
  RWProof f cap

/-- `f` is a closed sentence (zero free number & set variables), valid in `(ℕ, 𝒫(ℕ))`,
    with a verified RW proof of length `≤ cap`. -/
def HasClosedBoundedRWProof (f : Formula) (cap : Nat) : Prop :=
  f.isClosed = true ∧ ValidInStandardModel f ∧ HasRWProofOfLenLe f cap

/-- Right-nested implication chain `A₁ → A₂ → ... → Aₘ → target`. -/
def impChain : List Formula → Formula → Formula
  | [],      target => target
  | A :: As, target => .imp A (impChain As target)

/-- Exact additive RW cost of cutting a list of `(premiseFormula, premiseCap)` pairs
    against a proof of `impChain premises target` of cost `baseCost`. -/
def cutChainCost : List (Formula × Nat) → Formula → Nat → Nat
  | [],           _,      baseCost => baseCost
  | (A, c) :: ps, target, baseCost =>
      let tailF := impChain (ps.map Prod.fst) target
      cutChainCost ps target (c + baseCost + cutCost A tailF)

theorem RWProof_cutChain {ps : List (Formula × Nat)} {target : Formula} {baseCost : Nat}
    (hPs : ∀ p ∈ ps, RWProof p.1 p.2)
    (hImp : RWProof (impChain (ps.map Prod.fst) target) baseCost) :
    RWProof target (cutChainCost ps target baseCost) := by
  induction ps generalizing baseCost with
  | nil => exact hImp
  | cons hd tl ih =>
      rcases hd with ⟨A, c⟩
      simp only [cutChainCost]
      simp only [List.map_cons, impChain] at hImp
      have hA : RWProof A c := hPs (A, c) (List.mem_cons_self ..)
      have hTail : RWProof (impChain (tl.map Prod.fst) target)
                           (c + baseCost + cutCost A (impChain (tl.map Prod.fst) target)) :=
        RWProof.cut hA hImp
      exact ih (fun p hp => hPs p (List.mem_cons_of_mem _ hp)) hTail

/-- One node in a topological multi-cut proof DAG.
    - `premises` must strictly precede the current node index (enforcing acyclicity).
    - `dag` must prove `impChain (premises.map formulaOf) target` with EXACT syntactic AST
      equality (ZERO hash-trusting!).
    - `claimedCap` must be `≥ cutChainCost` (rejecting fraudulent length caps). -/
structure CutNode where
  label      : String
  premises   : List Nat
  target     : Formula
  dag        : DedDAG
  claimedCap : Nat
  deriving Repr

abbrev CutDAG := List CutNode

def lookupPremises (store : PTree (Formula × Nat)) (idx : Nat) :
    List Nat → Option (List (Formula × Nat))
  | [] => some []
  | p :: ps =>
      if p < idx then
        match store.get p, lookupPremises store idx ps with
        | some entry, some rest => some (entry :: rest)
        | _, _ => none
      else none

def checkCutNode (store : PTree (Formula × Nat)) (idx : Nat) (node : CutNode) :
    Option (Formula × Nat) :=
  match lookupPremises store idx node.premises with
  | none => none
  | some premEntries =>
      let expectedImp := impChain (premEntries.map Prod.fst) node.target
      match checkDed node.dag with
      | none => none
      | some provedF =>
          if provedF == expectedImp then
            let reqCost := cutChainCost premEntries node.target (dedRWCost node.dag)
            if reqCost ≤ node.claimedCap then
              some (node.target, node.claimedCap)
            else none
          else none

def checkCutDAGAux (store : PTree (Formula × Nat)) (idx : Nat) :
    List CutNode → Option (Formula × Nat)
  | [] => none
  | [node] =>
      if idx < PTree.maxCap then checkCutNode store idx node else none
  | node :: rest =>
      if idx < PTree.maxCap then
        match checkCutNode store idx node with
        | none => none
        | some entry => checkCutDAGAux (store.set idx entry) (idx + 1) rest
      else none

/-- Verified reflective checker for an entire multi-cut DAG of component heads:
    checks strict acyclicity (`p < idx`), exact syntactic equality of every cut formula,
    zero open assumptions on every component `DedDAG`, zero free variables on the root
    formula (`rootF.isClosed = true`), and certified cumulative RW length bound `rwCap`. -/
def checkCutDAG (cd : CutDAG) : Option (Formula × Nat) :=
  match checkCutDAGAux .empty 0 cd with
  | some (rootF, rootCap) =>
      if rootF.isClosed then some (rootF, rootCap) else none
  | none => none

def CutStoreInv (store : PTree (Formula × Nat)) (nextIdx : Nat) : Prop :=
  nextIdx ≤ PTree.maxCap ∧
  (∀ i e, store.get i = some e → RWProof e.1 e.2)

theorem lookupPremises_sound {store : PTree (Formula × Nat)} {idx : Nat}
    {prems : List Nat} {entries : List (Formula × Nat)}
    (hInv : CutStoreInv store idx)
    (hL : lookupPremises store idx prems = some entries) :
    ∀ e ∈ entries, RWProof e.1 e.2 := by
  induction prems generalizing entries with
  | nil =>
      simp only [lookupPremises, Option.some.injEq] at hL; subst hL
      intro _ hm; cases hm
  | cons p ps ih =>
      simp only [lookupPremises] at hL
      split at hL
      · cases hget : store.get p <;> simp only [hget] at hL
        · cases hL
        · cases hrest : lookupPremises store idx ps <;> simp only [hrest] at hL
          · cases hL
          · simp only [Option.some.injEq] at hL; subst hL
            intro e he
            simp only [List.mem_cons] at he
            rcases he with rfl | htl
            · exact hInv.2 p e hget
            · exact ih hrest e htl
      · cases hL

theorem checkCutNode_sound {store : PTree (Formula × Nat)} {idx : Nat}
    {node : CutNode} {entry : Formula × Nat}
    (hInv : CutStoreInv store idx)
    (hNode : checkCutNode store idx node = some entry) :
    RWProof entry.1 entry.2 := by
  unfold checkCutNode at hNode
  cases hL : lookupPremises store idx node.premises <;> simp only [hL] at hNode
  · cases hNode
  · rename_i premEntries
    cases hD : checkDed node.dag <;> simp only [hD] at hNode
    · cases hNode
    · rename_i provedF
      split at hNode
      · rename_i hEqF
        simp only [beq_iff_eq] at hEqF
        split at hNode
        · rename_i hCap
          simp only [Option.some.injEq] at hNode; subst hNode
          rw [hEqF] at hD
          have hPs := lookupPremises_sound hInv hL
          have hBase : RWProof (impChain (premEntries.map Prod.fst) node.target)
                               (dedRWCost node.dag) := RWProof.ofDed hD
          have hCut := RWProof_cutChain hPs hBase
          exact RWProof.weaken hCut hCap
        · cases hNode
      · cases hNode

theorem checkCutDAGAux_sound {store : PTree (Formula × Nat)} {idx : Nat}
    {nodes : List CutNode} {res : Formula × Nat}
    (hInv : CutStoreInv store idx)
    (hRun : checkCutDAGAux store idx nodes = some res) :
    RWProof res.1 res.2 := by
  induction nodes generalizing store idx with
  | nil => cases hRun
  | cons node rest ih =>
      cases rest with
      | nil =>
          simp only [checkCutDAGAux] at hRun
          split at hRun
          · exact checkCutNode_sound hInv hRun
          · cases hRun
      | cons n2 rest2 =>
          simp only [checkCutDAGAux] at hRun
          split at hRun
          · rename_i hIdx
            cases hN : checkCutNode store idx node <;> simp only [hN] at hRun
            · cases hRun
            · rename_i entry
              have hRW : RWProof entry.1 entry.2 := checkCutNode_sound hInv hN
              have hInv' : CutStoreInv (store.set idx entry) (idx + 1) := by
                refine ⟨by omega, fun i e hget => ?_⟩
                by_cases hi : i = idx
                · subst hi
                  rw [PTree.get_set_eq store hIdx entry] at hget
                  injection hget with hEq; subst hEq; exact hRW
                · rw [PTree.get_set_ne store hIdx (Ne.symm hi)] at hget
                  exact hInv.2 i e hget
              exact ih hInv' hRun
          · cases hRun

theorem CutStoreInv_empty : CutStoreInv (.empty : PTree (Formula × Nat)) 0 := by
  refine ⟨by decide, fun i e hget => ?_⟩
  rw [PTree.get_empty] at hget; cases hget

/-- **Soundness Theorem 2**: Every multi-cut DAG accepted by `checkCutDAG` establishes BOTH
    validity in the standard model `(ℕ, 𝒫(ℕ))` AND a certified RW proof of length `≤ rwCap`. -/
theorem checkCutDAG_sound {cd : CutDAG} {f : Formula} {rwCap : Nat}
    (h : checkCutDAG cd = some (f, rwCap)) :
    ValidInStandardModel f ∧ HasRWProofOfLenLe f rwCap := by
  unfold checkCutDAG at h
  cases hAux : checkCutDAGAux .empty 0 cd <;> simp only [hAux] at h
  · cases h
  · rename_i res
    rcases res with ⟨rootF, rootCap⟩
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hRW : RWProof rootF rootCap := checkCutDAGAux_sound CutStoreInv_empty hAux
      exact ⟨RWProof.sound hRW, hRW⟩
    · cases h

theorem checkCutDAG_closed {cd : CutDAG} {f : Formula} {rwCap : Nat}
    (h : checkCutDAG cd = some (f, rwCap)) : f.isClosed = true := by
  unfold checkCutDAG at h
  cases hAux : checkCutDAGAux .empty 0 cd <;> simp only [hAux] at h
  · cases h
  · rename_i res
    rcases res with ⟨rootF, rootCap⟩
    split at h
    · rename_i hCl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact hCl
    · cases h

/-! ### 9. Exponential Tower Hierarchy & Master Parametric Assembly Theorem -/

/-- Base-2 exponential tower: `tower 0 = 1`, `tower (n+1) = 2 ^ tower n`. -/
def tower : Nat → Nat
  | 0     => 1
  | n + 1 => 2 ^ tower n

theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ]
      omega

theorem tower_step_le (n : Nat) : tower n ≤ tower (n + 1) :=
  Nat.le_of_lt (lt_two_pow (tower n))

theorem tower_mono {a b : Nat} (h : a ≤ b) : tower a ≤ tower b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (tower_step_le _)

theorem tower_4_eq : tower 4 = 65536 := rfl

theorem pow2_le_tower_5 {k : Nat} (hk : k ≤ 65536) : 2 ^ k ≤ tower 5 := by
  have h4 : 65536 = tower 4 := rfl
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (h4 ▸ hk)

/-- Fast symbolic inequality avoiding any kernel evaluation of `tower 1000`:
    any `n ≤ 2 ^ k` with `k ≤ 65536` satisfies `n ≤ tower 1000`. -/
theorem le_tower_1000_of_le_pow2 {n k : Nat} (hn : n ≤ 2 ^ k) (hk : k ≤ 65536) :
    n ≤ tower 1000 :=
  Nat.le_trans hn (Nat.le_trans (pow2_le_tower_5 hk) (tower_mono (by decide : 5 ≤ 1000)))

/-- **Master Parametric Assembly Theorem**:
    Any multi-cut DAG certified by `checkCutDAG cd = some (target, cap)` with `cap ≤ tower 1000`
    unconditionally yields a closed, standard-model-valid, RW-bounded proof of `target`
    within `tower 1000`. -/
theorem master_assembly_cert
    (cd : CutDAG) (target : Formula) (cap : Nat)
    (hcheck : checkCutDAG cd = some (target, cap))
    (hcap : cap ≤ tower 1000) :
    HasClosedBoundedRWProof target (tower 1000) := by
  rcases checkCutDAG_sound hcheck with ⟨hVal, hRW⟩
  exact ⟨checkCutDAG_closed hcheck, hVal, RWProof.weaken hRW hcap⟩

end ProtocolC.VerifiedReplay

