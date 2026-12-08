/-
  Protocol C — Agent CP-D4-W1-ARITH-BLOCK-RW:
  Packet W1 Actual `TargetCalculus.RWProof` (`CertRW`) Derivations for the 51-Clause,
  44-Theorem Arithmetic Block of `D4GeometryRead706` / `D4GeometryArithmetic`.

  Scope & Honest Boundary:
  - THIS MODULE PROVES **PACKET W1 ONLY**:
    * All `51` exact W1 bank clauses matching `D4FiniteHorizonLiteral.clauses[i]` verbatim
      (`0..26, 29..32, 34..46, 59..62, 152..154`), packed in `w1Clauses51`;
    * All `44` W1 arithmetic graph theorems (`10` base 0-premise axioms + `7` genuine ACA0
      primitive-recursion inductions `h67, h157, h27, h50, h63, h99, h131` + `27` supporting
      and derived Horn/composition theorems) derived directly inside `TargetCalculus.RWProof`
      over `w1Side := w1Clauses51.map dualNNF`;
    * Concrete `CertRW` graph-realization & Peano-arithmetic instantiations of all `14`
      `D4GeometryArithmetic` functions (`add, mul, pred, zero, positive, sub, le, eq, power,
      choose, divrev, quot, rem, digit`), including exact PA-term identities for `add`
      (`f67 a b = a + b`), `mul` (`f157 a b = a * b`), `pred` (`f27 0 = 0`, `f27 (S a) = a`),
      `zero` (`f50 0 = 1`, `f50 (S a) = 0`), `positive` (`f17 0 = 0`, `f17 (S a) = 1`),
      `choose` (`f148 0 b c = c`, `f148 (S a) b c = b`), plus exact recursion/boundary
      identities for `sub, le, eq, power, divrev, quot, rem, digit`;
    * ONE closed, bank-guarded, `checkDomain`-certified, `noShadowingNNF`-clean master
      proof `certD4GeomW1ArithBlock : CertRW [.allSet 0 (bankNNF w1Clauses51 w1ArithSummaryForm)]`
      with proved algebraic `rwLen < 2 ^ 34 < 2 ^ 35 < tower 5` and standard-model soundness.
  - PACKETS W2-W5 REMAIN SEPARATE MODULES:
    * Packet W2: the `4` scan inductions (`h537, h535, h533, h545`) and scan clauses (`D4GeometryScanBlockRW`);
    * Packet W3: the remaining non-W1/W2 clauses (unit-step, raster, and grid Horn steps);
    * Packet W4: the `AllUnitPath` finite-geometry contradiction and `f503` product-unpack bridge;
    * Packet W5: full `706`/`799`-clause bank assembly into `D4Geometry706Denial.target`.

  Pure Lean 4 (`Init` + `ProtocolC.*` ONLY — ZERO Mathlib, ZERO custom axioms,
  ZERO `sorry`, ZERO `native_decide`).
-/

import ProtocolC.TargetCalculus
import ProtocolC.AlphaNormalizationNoShadow
import ProtocolC.AlphaNormProofLifting
import ProtocolC.RWProofCombinatorLibrary
import ProtocolC.Phase19DistinctnessAndPAAxiomsRW
import ProtocolC.PASemiringLawsRW
import ProtocolC.D4Geometry221ClausesRW
import ProtocolC.FriedmanBridge

namespace ProtocolC.D4GeometryArithBlockRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4Geometry221ClausesRW
open ProtocolC.FriedmanBridge

private theorem strLen_All : "All".length = 3 := rfl
private theorem strLen_Exists : "Exists".length = 6 := rfl
private theorem strLen_CA : "CA".length = 2 := rfl
private theorem strLen_Ax2Subst : "Ax2Subst".length = 8 := rfl
private theorem strLen_addzero : "addzero".length = 7 := rfl
private theorem strLen_addsucc : "addsucc".length = 7 := rfl
private theorem strLen_mulzero : "mulzero".length = 7 := rfl
private theorem strLen_mulsucc : "mulsucc".length = 7 := rfl

/-! ## Part 1: Exact Graph-Bank Encoding, Zero-Cut Clause Combinators & Side-Context Inductions -/

/-- Unary Peano numeral term `S^k(0)`. -/
def numTerm : Nat → Term
  | 0 => .zero
  | k + 1 => .succ (numTerm k)

/-- Exact pairing term matching `D4NativePathFields.pair a b = (a + b) * (a + b) + a`. -/
def pairTerm (a b : Term) : Term :=
  .add (.mul (.add a b) (.add a b)) a

/-- Graph-bank membership terms & atoms in set variable `0` for arities `0, 1, 2, 3`. -/
def gTerm0 (k : Nat) (z : Term) : Term :=
  pairTerm (numTerm k) z

def gTerm1 (k : Nat) (x0 z : Term) : Term :=
  pairTerm (numTerm k) (pairTerm x0 z)

def gTerm2 (k : Nat) (x0 x1 z : Term) : Term :=
  pairTerm (numTerm k) (pairTerm x0 (pairTerm x1 z))

def gTerm3 (k : Nat) (x0 x1 x2 z : Term) : Term :=
  pairTerm (numTerm k) (pairTerm (pairTerm x0 x1) (pairTerm x2 z))

abbrev gAtom0 (k : Nat) (z : Term) : NNFForm := .mem (gTerm0 k z) 0
abbrev gAtom1 (k : Nat) (x0 z : Term) : NNFForm := .mem (gTerm1 k x0 z) 0
abbrev gAtom2 (k : Nat) (x0 x1 z : Term) : NNFForm := .mem (gTerm2 k x0 x1 z) 0
abbrev gAtom3 (k : Nat) (x0 x1 x2 z : Term) : NNFForm := .mem (gTerm3 k x0 x1 x2 z) 0

/-- Nested universal quantifiers `∀ 0 ∀ 1 ... ∀ (m-1), body`. -/
def allFrom : Nat → Nat → NNFForm → NNFForm
  | _, 0, body => body
  | k, n + 1, body => .all k (allFrom (k + 1) n body)

def allN (m : Nat) (body : NNFForm) : NNFForm := allFrom 0 m body

/-- Nested existential quantifiers `∃ 0 ∃ 1 ... ∃ (m-1), body`. -/
def exFrom : Nat → Nat → NNFForm → NNFForm
  | _, 0, body => body
  | k, n + 1, body => .ex k (exFrom (k + 1) n body)

def exN (m : Nat) (body : NNFForm) : NNFForm := exFrom 0 m body

/-- Exact `D4FiniteHorizonLiteral` clause builders for `0, 1, 2, 3` premises. -/
def clause0 (m : Nat) (q : NNFForm) : NNFForm :=
  allN m q

def clause1 (m : Nat) (p0 q : NNFForm) : NNFForm :=
  allN m (.or (dualNNF p0) q)

def clause2 (m : Nat) (p0 p1 q : NNFForm) : NNFForm :=
  allN m (.or (.or (dualNNF p0) (dualNNF p1)) q)

def clause3 (m : Nat) (p0 p1 p2 q : NNFForm) : NNFForm :=
  allN m (.or (.or (dualNNF p0) (.or (dualNNF p1) (dualNNF p2))) q)

/-! ### Algebraic Term, Length, Substitution, and Variable-Hygiene Lemmas -/

theorem termVars_numTerm (k : Nat) : termVars (numTerm k) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem substTerm_numTerm (x : Nat) (s : Term) (k : Nat) :
    substTerm x s (numTerm k) = numTerm k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [numTerm, substTerm, ih]

theorem termLen_numTerm (k : Nat) : termLen (numTerm k) = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [numTerm, termLen, ih]; omega

theorem termLen_pairTerm (a b : Term) :
    termLen (pairTerm a b) = 4 + 3 * termLen a + 2 * termLen b := by
  simp only [pairTerm, termLen]; omega

theorem substTerm_pairTerm (x : Nat) (s a b : Term) :
    substTerm x s (pairTerm a b) = pairTerm (substTerm x s a) (substTerm x s b) := rfl

theorem substTerm_gTerm0 (x : Nat) (s : Term) (k : Nat) (z : Term) :
    substTerm x s (gTerm0 k z) = gTerm0 k (substTerm x s z) := by
  simp only [gTerm0, substTerm_pairTerm, substTerm_numTerm]

theorem substTerm_gTerm1 (x : Nat) (s : Term) (k : Nat) (x0 z : Term) :
    substTerm x s (gTerm1 k x0 z) = gTerm1 k (substTerm x s x0) (substTerm x s z) := by
  simp only [gTerm1, substTerm_pairTerm, substTerm_numTerm]

theorem substTerm_gTerm2 (x : Nat) (s : Term) (k : Nat) (x0 x1 z : Term) :
    substTerm x s (gTerm2 k x0 x1 z) =
      gTerm2 k (substTerm x s x0) (substTerm x s x1) (substTerm x s z) := by
  simp only [gTerm2, substTerm_pairTerm, substTerm_numTerm]

theorem substTerm_gTerm3 (x : Nat) (s : Term) (k : Nat) (x0 x1 x2 z : Term) :
    substTerm x s (gTerm3 k x0 x1 x2 z) =
      gTerm3 k (substTerm x s x0) (substTerm x s x1) (substTerm x s x2) (substTerm x s z) := by
  simp only [gTerm3, substTerm_pairTerm, substTerm_numTerm]

theorem termLen_gTerm0 (k : Nat) (z : Term) :
    termLen (gTerm0 k z) = 7 + 3 * k + 2 * termLen z := by
  simp only [gTerm0, termLen_pairTerm, termLen_numTerm]; omega

theorem termLen_gTerm1 (k : Nat) (x0 z : Term) :
    termLen (gTerm1 k x0 z) = 15 + 3 * k + 6 * termLen x0 + 4 * termLen z := by
  simp only [gTerm1, termLen_pairTerm, termLen_numTerm]; omega

theorem termLen_gTerm2 (k : Nat) (x0 x1 z : Term) :
    termLen (gTerm2 k x0 x1 z) = 31 + 3 * k + 6 * termLen x0 + 12 * termLen x1 + 8 * termLen z := by
  simp only [gTerm2, termLen_pairTerm, termLen_numTerm]; omega

theorem termLen_gTerm3 (k : Nat) (x0 x1 x2 z : Term) :
    termLen (gTerm3 k x0 x1 x2 z) =
      55 + 3 * k + 18 * termLen x0 + 12 * termLen x1 + 12 * termLen x2 + 8 * termLen z := by
  simp only [gTerm3, termLen_pairTerm, termLen_numTerm]; omega

theorem nnfLen_gAtom0 (k : Nat) (z : Term) :
    nnfLen (gAtom0 k z) = 10 + 3 * k + 2 * termLen z := by
  simp only [nnfLen, termLen_gTerm0]; omega

theorem nnfLen_gAtom1 (k : Nat) (x0 z : Term) :
    nnfLen (gAtom1 k x0 z) = 18 + 3 * k + 6 * termLen x0 + 4 * termLen z := by
  simp only [nnfLen, termLen_gTerm1]; omega

theorem nnfLen_gAtom2 (k : Nat) (x0 x1 z : Term) :
    nnfLen (gAtom2 k x0 x1 z) = 34 + 3 * k + 6 * termLen x0 + 12 * termLen x1 + 8 * termLen z := by
  simp only [nnfLen, termLen_gTerm2]; omega

theorem nnfLen_gAtom3 (k : Nat) (x0 x1 x2 z : Term) :
    nnfLen (gAtom3 k x0 x1 x2 z) =
      58 + 3 * k + 18 * termLen x0 + 12 * termLen x1 + 12 * termLen x2 + 8 * termLen z := by
  simp only [nnfLen, termLen_gTerm3]; omega

/-- Predicate: all free number variables in term `t` are strictly below `m`. -/
def varsLt (m : Nat) (t : Term) : Prop := ∀ v ∈ termVars t, v < m

/-- Predicate: all free number variables in term `t` are `≥ 10` (disjoint from clause binders `0..5`). -/
def highVars (t : Term) : Prop := ∀ v ∈ termVars t, 10 ≤ v

theorem highVars_zero : highVars .zero := fun _ h => by cases h
theorem highVars_var {v : Nat} (hv : 10 ≤ v) : highVars (.var v) := by
  intro w hw; simp [termVars] at hw; subst hw; exact hv
theorem highVars_succ {t : Term} (h : highVars t) : highVars (.succ t) := h
theorem highVars_add {s t : Term} (hs : highVars s) (ht : highVars t) : highVars (.add s t) := by
  intro v hv; simp [termVars] at hv; rcases hv with h1 | h2; exact hs v h1; exact ht v h2
theorem highVars_mul {s t : Term} (hs : highVars s) (ht : highVars t) : highVars (.mul s t) := by
  intro v hv; simp [termVars] at hv; rcases hv with h1 | h2; exact hs v h1; exact ht v h2

theorem substTerm_highVars {x : Nat} {s t : Term} (hx : x < 10) (ht : highVars t) :
    substTerm x s t = t :=
  substTerm_of_not_mem (fun hmem => by have := ht x hmem; omega)

theorem termVars_pair_mem {v : Nat} {a b : Term} (hv : v ∈ termVars (pairTerm a b)) :
    v ∈ termVars a ∨ v ∈ termVars b := by
  simp only [pairTerm, termVars, List.mem_append] at hv
  rcases hv with (((h | h) | (h | h)) | h)
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl h

theorem not_mem_termVars_gTerm0 {v k : Nat} {z : Term} (hz : v ∉ termVars z) :
    v ∉ termVars (gTerm0 k z) := fun h => by
  rcases termVars_pair_mem h with h1 | h2
  · rw [termVars_numTerm] at h1; cases h1
  · exact hz h2

theorem not_mem_termVars_gTerm1 {v k : Nat} {x0 z : Term}
    (h0 : v ∉ termVars x0) (hz : v ∉ termVars z) :
    v ∉ termVars (gTerm1 k x0 z) := fun h => by
  rcases termVars_pair_mem h with h1 | h2
  · rw [termVars_numTerm] at h1; cases h1
  · rcases termVars_pair_mem h2 with ha | hb
    · exact h0 ha
    · exact hz hb

theorem not_mem_termVars_gTerm2 {v k : Nat} {x0 x1 z : Term}
    (h0 : v ∉ termVars x0) (h1 : v ∉ termVars x1) (hz : v ∉ termVars z) :
    v ∉ termVars (gTerm2 k x0 x1 z) := fun h => by
  rcases termVars_pair_mem h with ha | hb
  · rw [termVars_numTerm] at ha; cases ha
  · rcases termVars_pair_mem hb with hc | hd
    · exact h0 hc
    · rcases termVars_pair_mem hd with he | hf
      · exact h1 he
      · exact hz hf

theorem not_mem_termVars_gTerm3 {v k : Nat} {x0 x1 x2 z : Term}
    (h0 : v ∉ termVars x0) (h1 : v ∉ termVars x1) (h2 : v ∉ termVars x2) (hz : v ∉ termVars z) :
    v ∉ termVars (gTerm3 k x0 x1 x2 z) := fun h => by
  rcases termVars_pair_mem h with ha | hb
  · rw [termVars_numTerm] at ha; cases ha
  · rcases termVars_pair_mem hb with hc | hd
    · rcases termVars_pair_mem hc with he | hf
      · exact h0 he
      · exact h1 hf
    · rcases termVars_pair_mem hd with he | hf
      · exact h2 he
      · exact hz hf

theorem varsLt_zero (m : Nat) : varsLt m .zero := fun _ h => by cases h
theorem varsLt_numTerm (m k : Nat) : varsLt m (numTerm k) := by
  intro v hv; rw [termVars_numTerm] at hv; cases hv
theorem varsLt_var {m v : Nat} (hv : v < m) : varsLt m (.var v) := by
  intro w hw; simp [termVars] at hw; subst hw; exact hv
theorem varsLt_succ {m : Nat} {t : Term} (h : varsLt m t) : varsLt m (.succ t) := h
theorem varsLt_pair {m : Nat} {a b : Term} (ha : varsLt m a) (hb : varsLt m b) :
    varsLt m (pairTerm a b) := fun v hv => by
  rcases termVars_pair_mem hv with h1 | h2
  · exact ha v h1
  · exact hb v h2

theorem varsLt_gTerm0 {m k : Nat} {z : Term} (hz : varsLt m z) : varsLt m (gTerm0 k z) :=
  varsLt_pair (varsLt_numTerm m k) hz
theorem varsLt_gTerm1 {m k : Nat} {x0 z : Term} (h0 : varsLt m x0) (hz : varsLt m z) :
    varsLt m (gTerm1 k x0 z) :=
  varsLt_pair (varsLt_numTerm m k) (varsLt_pair h0 hz)
theorem varsLt_gTerm2 {m k : Nat} {x0 x1 z : Term}
    (h0 : varsLt m x0) (h1 : varsLt m x1) (hz : varsLt m z) :
    varsLt m (gTerm2 k x0 x1 z) :=
  varsLt_pair (varsLt_numTerm m k) (varsLt_pair h0 (varsLt_pair h1 hz))
theorem varsLt_gTerm3 {m k : Nat} {x0 x1 x2 z : Term}
    (h0 : varsLt m x0) (h1 : varsLt m x1) (h2 : varsLt m x2) (hz : varsLt m z) :
    varsLt m (gTerm3 k x0 x1 x2 z) :=
  varsLt_pair (varsLt_numTerm m k) (varsLt_pair (varsLt_pair h0 h1) (varsLt_pair h2 hz))

theorem freeVars_allFrom_subset (k n : Nat) (body : NNFForm) :
    ∀ v ∈ freeVarsNNF (allFrom k n body), v ∈ freeVarsNNF body ∧ (v < k ∨ k + n ≤ v) := by
  induction n generalizing k with
  | zero => intro v hv; exact ⟨hv, by omega⟩
  | succ n ih =>
    intro v hv
    simp only [allFrom, freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq] at hv
    have ⟨hb, hr⟩ := ih (k + 1) v hv.1
    exact ⟨hb, by omega⟩

theorem closed_allN {m : Nat} {body : NNFForm} (h : ∀ v ∈ freeVarsNNF body, v < m) :
    ∀ x, x ∉ freeVarsNNF (allN m body) := by
  intro x hx
  have ⟨hb, hr⟩ := freeVars_allFrom_subset 0 m body x hx
  have hlt := h x hb
  omega

theorem freeSetVars_allFrom (k n : Nat) (body : NNFForm) :
    freeSetVarsNNF (allFrom k n body) = freeSetVarsNNF body := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => exact ih (k + 1)

theorem noSet1_allN {m : Nat} {body : NNFForm} (h : 1 ∉ freeSetVarsNNF body) :
    1 ∉ freeSetVarsNNF (allN m body) := by
  rw [allN, freeSetVars_allFrom]; exact h

theorem noShadowing_allFrom_of_qf (k n : Nat) (body : NNFForm)
    (hqf : ∀ bvs bs, noShadowingNNF bvs bs body = true)
    (bvs : List Nat) (hdisj : ∀ v ∈ bvs, v < k) :
    noShadowingNNF bvs [] (allFrom k n body) = true := by
  induction n generalizing k bvs with
  | zero => exact hqf bvs []
  | succ n ih =>
    simp only [allFrom, noShadowingNNF, Bool.and_eq_true]
    have hnot : k ∉ bvs := fun hm => by have := hdisj k hm; omega
    refine ⟨by simp [hnot], ih (k + 1) (k :: bvs) (fun v hv => by
      simp only [List.mem_cons] at hv
      rcases hv with rfl | ht
      · omega
      · have := hdisj v ht; omega)⟩

theorem noShadowing_allN_of_qf (m : Nat) (body : NNFForm)
    (hqf : ∀ bvs bs, noShadowingNNF bvs bs body = true) :
    noShadowingNNF [] [] (allN m body) = true :=
  noShadowing_allFrom_of_qf 0 m body hqf [] (fun _ h => by cases h)

theorem dualNNF_allFrom (k n : Nat) (body : NNFForm) :
    dualNNF (allFrom k n body) = exFrom k n (dualNNF body) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [allFrom, exFrom, dualNNF, ih]

theorem dualNNF_allN (m : Nat) (body : NNFForm) :
    dualNNF (allN m body) = exN m (dualNNF body) :=
  dualNNF_allFrom 0 m body

theorem substNNF_dualNNF (x : Nat) (t : Term) (f : NNFForm) :
    substNNF x t (dualNNF f) = dualNNF (substNNF x t f) := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp only [dualNNF, substNNF, ih1, ih2]
  | all y _ ih | ex y _ ih =>
    simp only [dualNNF, substNNF]
    split
    · rfl
    · simp only [dualNNF, ih]
  | allSet _ _ ih | exSet _ _ ih => simp only [dualNNF, substNNF, ih]

theorem freeForTermNNF_dualNNF (x : Nat) (t : Term) (f : NNFForm) :
    freeForTermNNF x t (dualNNF f) = freeForTermNNF x t f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp only [dualNNF, freeForTermNNF, ih1, ih2]
  | all y g ih | ex y g ih =>
    simp only [dualNNF, freeForTermNNF, mem_freeVarsNNF_dual, ih]
  | allSet _ _ ih | exSet _ _ ih => simp only [dualNNF, freeForTermNNF, ih]

theorem noShadowingNNF_substNNF (x : Nat) (t : Term) (f : NNFForm) :
    ∀ bvs bs, noShadowingNNF bvs bs f = true → noShadowingNNF bvs bs (substNNF x t f) = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => intro _ _ _; rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    intro bvs bs h
    simp only [noShadowingNNF, Bool.and_eq_true, substNNF] at h ⊢
    exact ⟨ih1 bvs bs h.1, ih2 bvs bs h.2⟩
  | all y g ih | ex y g ih =>
    intro bvs bs h
    simp only [substNNF]
    split
    · exact h
    · simp only [noShadowingNNF, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (y :: bvs) bs h.2⟩
  | allSet X g ih | exSet X g ih =>
    intro bvs bs h
    simp only [noShadowingNNF, Bool.and_eq_true, substNNF] at h ⊢
    exact ⟨h.1, ih bvs (X :: bs) h.2⟩

theorem nnfLen_allFrom_le (k n : Nat) (body : NNFForm) :
    nnfLen (allFrom k n body) ≤ n * (k + n + 3) + nnfLen body := by
  induction n generalizing k with
  | zero => simp [allFrom]
  | succ n ih =>
    simp only [allFrom, nnfLen]
    have h := ih (k + 1)
    have h1 : (n + 1) * (k + (n + 1) + 3) = n * (k + n + 4) + (k + n + 4) := by
      rw [show k + (n + 1) + 3 = k + n + 4 by omega, Nat.add_mul, Nat.one_mul]
    rw [h1]
    have h2 : n * (k + 1 + n + 3) = n * (k + n + 4) := by congr 1; omega
    omega

theorem nnfLen_exFrom_le (k n : Nat) (body : NNFForm) :
    nnfLen (exFrom k n body) ≤ n * (k + n + 3) + nnfLen body := by
  induction n generalizing k with
  | zero => simp [exFrom]
  | succ n ih =>
    simp only [exFrom, nnfLen]
    have h := ih (k + 1)
    have h1 : (n + 1) * (k + (n + 1) + 3) = n * (k + n + 4) + (k + n + 4) := by
      rw [show k + (n + 1) + 3 = k + n + 4 by omega, Nat.add_mul, Nat.one_mul]
    rw [h1]
    have h2 : n * (k + 1 + n + 3) = n * (k + n + 4) := by congr 1; omega
    omega

theorem freeForTermNNF_exFrom_of_highVars (k n : Nat) (body : NNFForm)
    (hfreeBody : ∀ x t, freeForTermNNF x t body = true)
    (x : Nat) (t : Term) (ht : highVars t) (hbound : k + n ≤ 10) :
    freeForTermNNF x t (exFrom k n body) = true := by
  induction n generalizing k with
  | zero => exact hfreeBody x t
  | succ n ih =>
    simp only [exFrom, freeForTermNNF]
    split
    · rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨fun hmem => by have := ht k hmem; omega, ih (k + 1) (by omega)⟩

theorem substNNF_exFrom_of_lt (k n : Nat) (body : NNFForm) (x : Nat) (t : Term) (hx : x < k) :
    substNNF x t (exFrom k n body) = exFrom k n (substNNF x t body) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have hne : (k == x) = false := beq_false_of_ne (by omega)
    simp only [exFrom, substNNF, hne, Bool.false_eq_true, ↓reduceIte, ih (k + 1) (by omega)]

/-- Sequential substitution of variables `k, k+1, ..., k+ts.length-1` by terms `ts`. -/
def substFrom (k : Nat) : List Term → NNFForm → NNFForm
  | [], f => f
  | t :: ts, f => substFrom (k + 1) ts (substNNF k t f)

def substTermFrom (k : Nat) : List Term → Term → Term
  | [], u => u
  | t :: ts, u => substTermFrom (k + 1) ts (substTerm k t u)

def maxTermLen : List Term → Nat
  | [] => 1
  | t :: ts => max (termLen t) (maxTermLen ts)

theorem maxTermLen_pos (ts : List Term) : 1 ≤ maxTermLen ts := by
  induction ts with
  | nil => exact Nat.le_refl 1
  | cons t rest ih => simp only [maxTermLen]; exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem substTermFrom_highVars (k : Nat) (ts : List Term) (u : Term)
    (hu : highVars u) (hbound : k + ts.length ≤ 10) :
    substTermFrom k ts u = u := by
  induction ts generalizing k with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.length_cons] at hbound
    simp only [substTermFrom, substTerm_highVars (by omega : k < 10) hu]
    exact ih (k + 1) (by omega)

theorem termLen_substTermFrom_le (k : Nat) (ts : List Term) (u : Term)
    (hts : ∀ t ∈ ts, highVars t) (hbound : k + ts.length ≤ 10) :
    termLen (substTermFrom k ts u) ≤ termLen u * maxTermLen ts := by
  induction u generalizing k ts with
  | zero =>
    have h1 : substTermFrom k ts .zero = .zero :=
      substTermFrom_highVars k ts .zero highVars_zero hbound
    rw [h1]; simp only [termLen]; have := maxTermLen_pos ts; omega
  | var y =>
    induction ts generalizing k with
    | nil => simp [substTermFrom, maxTermLen]
    | cons t rest ih =>
      simp only [List.length_cons] at hbound
      simp only [substTermFrom, substTerm]
      by_cases hy : y = k
      · subst hy
        simp only [beq_self_eq_true, ↓reduceIte]
        have ht : highVars t := hts t List.mem_cons_self
        rw [substTermFrom_highVars (y + 1) rest t ht (by omega)]
        have hm : termLen t ≤ maxTermLen (t :: rest) := Nat.le_max_left _ _
        have hlen : 1 ≤ termLen (.var y) := termLen_pos (.var y)
        calc termLen t ≤ maxTermLen (t :: rest) := hm
          _ = 1 * maxTermLen (t :: rest) := (Nat.one_mul _).symm
          _ ≤ termLen (.var y) * maxTermLen (t :: rest) := Nat.mul_le_mul_right _ hlen
      · have hne : (y == k) = false := beq_false_of_ne hy
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hsub := ih (k + 1) (fun a ha => hts a (List.mem_cons_of_mem t ha)) (by omega)
        exact Nat.le_trans hsub (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  | succ u ih =>
    have hsucc : ∀ ts' k' u', substTermFrom k' ts' (.succ u') = .succ (substTermFrom k' ts' u') := by
      intro ts'; induction ts' with
      | nil => intro _ _; rfl
      | cons t rest ihr => intro k' u'; simp only [substTermFrom, substTerm]; exact ihr (k' + 1) _
    rw [hsucc]
    simp only [termLen]
    have h1 := ih k ts hts hbound
    have hm := maxTermLen_pos ts
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | add u1 u2 ih1 ih2 =>
    have hadd : ∀ ts' k' a b, substTermFrom k' ts' (.add a b) =
        .add (substTermFrom k' ts' a) (substTermFrom k' ts' b) := by
      intro ts'; induction ts' with
      | nil => intro _ _ _; rfl
      | cons t rest ihr => intro k' a b; simp only [substTermFrom, substTerm]; exact ihr (k' + 1) _ _
    rw [hadd]
    simp only [termLen]
    have h1 := ih1 k ts hts hbound
    have h2 := ih2 k ts hts hbound
    have hm := maxTermLen_pos ts
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  | mul u1 u2 ih1 ih2 =>
    have hmul : ∀ ts' k' a b, substTermFrom k' ts' (.mul a b) =
        .mul (substTermFrom k' ts' a) (substTermFrom k' ts' b) := by
      intro ts'; induction ts' with
      | nil => intro _ _ _; rfl
      | cons t rest ihr => intro k' a b; simp only [substTermFrom, substTerm]; exact ihr (k' + 1) _ _
    rw [hmul]
    simp only [termLen]
    have h1 := ih1 k ts hts hbound
    have h2 := ih2 k ts hts hbound
    have hm := maxTermLen_pos ts
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

theorem nnfLen_substTerm_mem_le (k : Nat) (ts : List Term) (u : Term) (X : Nat)
    (hts : ∀ t ∈ ts, highVars t) (hbound : k + ts.length ≤ 10) :
    nnfLen (substFrom k ts (.mem u X)) ≤ nnfLen (.mem u X) * maxTermLen ts := by
  have heq : ∀ k ts u, substFrom k ts (.mem u X) = .mem (substTermFrom k ts u) X := by
    intro k' ts' u'; induction ts' generalizing k' u' with
    | nil => rfl
    | cons t rest ih => simp only [substFrom, substTermFrom, substNNF]; exact ih (k' + 1) _
  rw [heq]
  simp only [nnfLen]
  have ht := termLen_substTermFrom_le k ts u hts hbound
  have hm := maxTermLen_pos ts
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have hX : X + 2 ≤ (X + 2) * maxTermLen ts := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem nnfLen_substTerm_nmem_le (k : Nat) (ts : List Term) (u : Term) (X : Nat)
    (hts : ∀ t ∈ ts, highVars t) (hbound : k + ts.length ≤ 10) :
    nnfLen (substFrom k ts (.nmem u X)) ≤ nnfLen (.nmem u X) * maxTermLen ts := by
  have heq : ∀ k ts u, substFrom k ts (.nmem u X) = .nmem (substTermFrom k ts u) X := by
    intro k' ts' u'; induction ts' generalizing k' u' with
    | nil => rfl
    | cons t rest ih => simp only [substFrom, substTermFrom, substNNF]; exact ih (k' + 1) _
  rw [heq]
  simp only [nnfLen]
  have ht := termLen_substTermFrom_le k ts u hts hbound
  have hm := maxTermLen_pos ts
  rw [Nat.add_mul, Nat.add_mul]
  have h2 : 2 ≤ 2 * maxTermLen ts := Nat.le_mul_of_pos_right _ (by omega)
  have hX : X + 2 ≤ (X + 2) * maxTermLen ts := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- Quantifier-free predicate on NNF formulas. -/
def isQFForm : NNFForm → Bool
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => true
  | .and a b | .or a b => isQFForm a && isQFForm b
  | _ => false

theorem noShadowing_of_isQFForm {f : NNFForm} (h : isQFForm f = true) (bvs bs : List Nat) :
    noShadowingNNF bvs bs f = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [isQFForm, Bool.and_eq_true] at h
    simp only [noShadowingNNF, Bool.and_eq_true]
    exact ⟨ih1 h.1, ih2 h.2⟩
  | all _ _ _ | ex _ _ _ | allSet _ _ _ | exSet _ _ _ => simp [isQFForm] at h

theorem freeForTermNNF_of_isQFForm {f : NNFForm} (h : isQFForm f = true) (x : Nat) (t : Term) :
    freeForTermNNF x t f = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [isQFForm, Bool.and_eq_true] at h
    simp only [freeForTermNNF, Bool.and_eq_true]
    exact ⟨ih1 h.1, ih2 h.2⟩
  | all _ _ _ | ex _ _ _ | allSet _ _ _ | exSet _ _ _ => simp [isQFForm] at h

theorem isQFForm_substNNF {f : NNFForm} (h : isQFForm f = true) (x : Nat) (t : Term) :
    isQFForm (substNNF x t f) = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [isQFForm, Bool.and_eq_true] at h
    simp only [substNNF, isQFForm, Bool.and_eq_true]
    exact ⟨ih1 h.1, ih2 h.2⟩
  | all _ _ _ | ex _ _ _ | allSet _ _ _ | exSet _ _ _ => simp [isQFForm] at h

theorem nnfLen_substFrom_qf_le (k : Nat) (ts : List Term) (f : NNFForm)
    (hqf : isQFForm f = true) (hts : ∀ t ∈ ts, highVars t) (hbound : k + ts.length ≤ 10) :
    nnfLen (substFrom k ts f) ≤ nnfLen f * maxTermLen ts := by
  induction f with
  | mem u X => exact nnfLen_substTerm_mem_le k ts u X hts hbound
  | nmem u X => exact nnfLen_substTerm_nmem_le k ts u X hts hbound
  | eq u1 u2 =>
    have heq : ∀ k ts u1 u2, substFrom k ts (.eq u1 u2) =
        .eq (substTermFrom k ts u1) (substTermFrom k ts u2) := by
      intro k' ts' a b; induction ts' generalizing k' a b with
      | nil => rfl
      | cons t rest ih => simp only [substFrom, substTermFrom, substNNF]; exact ih (k' + 1) _ _
    rw [heq]; simp only [nnfLen]
    have h1 := termLen_substTermFrom_le k ts u1 hts hbound
    have h2 := termLen_substTermFrom_le k ts u2 hts hbound
    have hm := maxTermLen_pos ts
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | neq u1 u2 =>
    have heq : ∀ k ts u1 u2, substFrom k ts (.neq u1 u2) =
        .neq (substTermFrom k ts u1) (substTermFrom k ts u2) := by
      intro k' ts' a b; induction ts' generalizing k' a b with
      | nil => rfl
      | cons t rest ih => simp only [substFrom, substTermFrom, substNNF]; exact ih (k' + 1) _ _
    rw [heq]; simp only [nnfLen]
    have h1 := termLen_substTermFrom_le k ts u1 hts hbound
    have h2 := termLen_substTermFrom_le k ts u2 hts hbound
    have hm := maxTermLen_pos ts
    rw [Nat.add_mul, Nat.add_mul]
    have h2m : 2 ≤ 2 * maxTermLen ts := Nat.le_mul_of_pos_right _ (by omega)
    omega
  | and a b ih1 ih2 =>
    simp only [isQFForm, Bool.and_eq_true] at hqf
    have heq : ∀ k ts a b, substFrom k ts (.and a b) =
        .and (substFrom k ts a) (substFrom k ts b) := by
      intro k' ts' a' b'; induction ts' generalizing k' a' b' with
      | nil => rfl
      | cons t rest ih => simp only [substFrom, substNNF]; exact ih (k' + 1) _ _
    rw [heq]; simp only [nnfLen]
    have h1 := ih1 hqf.1; have h2 := ih2 hqf.2; have hm := maxTermLen_pos ts
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | or a b ih1 ih2 =>
    simp only [isQFForm, Bool.and_eq_true] at hqf
    have heq : ∀ k ts a b, substFrom k ts (.or a b) =
        .or (substFrom k ts a) (substFrom k ts b) := by
      intro k' ts' a' b'; induction ts' generalizing k' a' b' with
      | nil => rfl
      | cons t rest ih => simp only [substFrom, substNNF]; exact ih (k' + 1) _ _
    rw [heq]; simp only [nnfLen]
    have h1 := ih1 hqf.1; have h2 := ih2 hqf.2; have hm := maxTermLen_pos ts
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | all _ _ _ | ex _ _ _ | allSet _ _ _ | exSet _ _ _ => simp [isQFForm] at hqf

/-! ### Reusable Structural & Zero-Cut Clause Instantiation Combinators -/

/-- Weakening `a :: side` when `b` is inserted right under head `a` (`0` `rwLen` overhead). -/
def certWkPush2 {side : List NNFForm} {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (p : CertRW (a :: side)) : CertRW (a :: b :: side) :=
  certWk (fun q hq => by
    simp only [List.mem_cons] at hq ⊢
    rcases hq with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hs))
    (noShadowSeq_cons_of ha (noShadowSeq_cons_of hb hside)) p

/-- Swap the top two formulas of a sequent (`0` `rwLen` overhead). -/
def certWkSwap2 {side : List NNFForm} {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (p : CertRW (a :: b :: side)) : CertRW (b :: a :: side) :=
  certWk (fun q hq => by
    simp only [List.mem_cons] at hq ⊢
    rcases hq with rfl | rfl | hs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hs))
    (noShadowSeq_cons_of hb (noShadowSeq_cons_of ha hside)) p

/-- Contract head `a` into `side` given `a ∈ side` (`0` `rwLen` overhead). -/
def certWkContractInto {side : List NNFForm} {a b : NNFForm}
    (ha : a ∈ side) (hb : noShadowingNNF [] [] b = true) (hside : noShadowSeq side)
    (p : CertRW (a :: b :: side)) : CertRW (b :: side) :=
  certWk (fun q hq => by
    simp only [List.mem_cons] at hq ⊢
    rcases hq with rfl | rfl | hs
    · exact Or.inr ha
    · exact Or.inl rfl
    · exact Or.inr hs)
    (noShadowSeq_cons_of hb hside) p

/-- Certified single existential introduction on arbitrary side sequent. -/
def certExNumStep {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hns : noShadowingNNF [] [] (.ex x body) = true)
    (hfree : freeForTermNNF x t body = true)
    (hside : noShadowSeq side)
    (p : CertRW (substNNF x t body :: side)) : CertRW (.ex x body :: side) :=
  ⟨.exNum side x body t hfree p.1,
   ⟨noShadowSeq_cons_of hns hside, p.2⟩⟩

theorem certExNumStep_rwLen {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hns : noShadowingNNF [] [] (.ex x body) = true)
    (hfree : freeForTermNNF x t body = true)
    (hside : noShadowSeq side)
    (p : CertRW (substNNF x t body :: side)) :
    rwLen (certExNumStep x body t hns hfree hside p).1 =
      6 + seqWidth side + (3 + termLen t + nnfLen (.ex x body)) +
        seqWidth (.ex x body :: side) + 2 + rwLen p.1 := by
  simp [certExNumStep, rwLen, strLen_Exists, groupWidth_two]; omega

/-- Certified single universal introduction on arbitrary side sequent (with eigen renaming). -/
def certAllNumStep {side : List NNFForm} (x : Nat) (body : NNFForm) (eigen : Nat)
    (hns : noShadowingNNF [] [] (.all x body) = true)
    (hfree : freeForTermNNF x (.var eigen) body = true)
    (he_side : ∀ q ∈ side, eigen ∉ freeVarsNNF q)
    (he_f : eigen ∉ freeVarsNNF (.all x body))
    (hside : noShadowSeq side)
    (p : CertRW (substNNF x (.var eigen) body :: side)) : CertRW (.all x body :: side) :=
  ⟨.allNum side x body eigen hfree he_side he_f p.1,
   ⟨noShadowSeq_cons_of hns hside, p.2⟩⟩

theorem certAllNumStep_rwLen {side : List NNFForm} (x : Nat) (body : NNFForm) (eigen : Nat)
    (hns : noShadowingNNF [] [] (.all x body) = true)
    (hfree : freeForTermNNF x (.var eigen) body = true)
    (he_side : ∀ q ∈ side, eigen ∉ freeVarsNNF q)
    (he_f : eigen ∉ freeVarsNNF (.all x body))
    (hside : noShadowSeq side)
    (p : CertRW (substNNF x (.var eigen) body :: side)) :
    rwLen (certAllNumStep x body eigen hns hfree he_side he_f hside p).1 =
      3 + seqWidth side + (3 + (eigen + 2) + nnfLen (.all x body)) +
        seqWidth (.all x body :: side) + 2 + rwLen p.1 := by
  simp [certAllNumStep, rwLen, strLen_All, groupWidth_two]; omega

/-- Zero-cut existential prefix chain: builds `exFrom k ts.length body` from `substFrom k ts body`. -/
def certExChain {side : List NNFForm} (k : Nat) (ts : List Term) (body : NNFForm)
    (hqf : isQFForm body = true)
    (hts : ∀ t ∈ ts, highVars t)
    (hbound : k + ts.length ≤ 10)
    (hside : noShadowSeq side)
    (p : CertRW (substFrom k ts body :: side)) :
    CertRW (exFrom k ts.length body :: side) :=
  match ts with
  | [] => p
  | t :: rest =>
    have ht : highVars t := hts t List.mem_cons_self
    have hrest : ∀ u ∈ rest, highVars u := fun u hu => hts u (List.mem_cons_of_mem t hu)
    have hqf' : isQFForm (substNNF k t body) = true := isQFForm_substNNF hqf k t
    have hbound' : k + 1 + rest.length ≤ 10 := by simp at hbound; omega
    let pRec : CertRW (exFrom (k + 1) rest.length (substNNF k t body) :: side) :=
      certExChain (k + 1) rest (substNNF k t body) hqf' hrest hbound' hside p
    have hsub : exFrom (k + 1) rest.length (substNNF k t body) =
        substNNF k t (exFrom (k + 1) rest.length body) :=
      (substNNF_exFrom_of_lt (k + 1) rest.length body k t (by omega)).symm
    let pCast : CertRW (substNNF k t (exFrom (k + 1) rest.length body) :: side) :=
      certCast (by rw [hsub]) pRec
    have hns : noShadowingNNF [] [] (exFrom k (rest.length + 1) body) = true := by
      have hdual := noShadowing_allFrom_of_qf k (rest.length + 1) (dualNNF body)
        (fun bvs bs => by
          rw [noShadowingNNF_dualNNF]; exact noShadowing_of_isQFForm hqf bvs bs)
        [] (fun _ h => by cases h)
      have hd := noShadowing_dual hdual
      rw [dualNNF_allFrom, dualNNF_involutive] at hd
      exact hd
    have hfree : freeForTermNNF k t (exFrom (k + 1) rest.length body) = true :=
      freeForTermNNF_exFrom_of_highVars (k + 1) rest.length body
        (freeForTermNNF_of_isQFForm hqf) k t ht hbound'
    certExNumStep k (exFrom (k + 1) rest.length body) t hns hfree hside pCast

private theorem substFrom_append (k : Nat) (xs ys : List Term) (f : NNFForm) :
    substFrom k (xs ++ ys) f = substFrom (k + xs.length) ys (substFrom k xs f) := by
  induction xs generalizing k f with
  | nil => simp [substFrom]
  | cons x rest ih =>
    simp only [List.cons_append, substFrom, List.length_cons]
    rw [ih (k + 1) (substNNF k x f)]
    congr 1
    omega

private theorem maxTermLen_append_le (xs ys : List Term) :
    maxTermLen (xs ++ ys) ≤ max (maxTermLen xs) (maxTermLen ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, maxTermLen]
    exact Nat.le_max_right _ _
  | cons x rest ih =>
    simp only [List.cons_append, maxTermLen]
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _),
       Nat.le_trans ih (Nat.max_le.mpr
         ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _),
          Nat.le_max_right _ _⟩)⟩

private theorem certExChain_rwLen_congr {side : List NNFForm}
    {k1 k2 : Nat} {rest : List Term} {b1 b2 : NNFForm}
    (hk : k1 = k2) (hb : b1 = b2)
    (hqf1 : isQFForm b1 = true) (hqf2 : isQFForm b2 = true)
    (hrest : ∀ t ∈ rest, highVars t)
    (hb1 : k1 + rest.length ≤ 10) (hb2 : k2 + rest.length ≤ 10)
    (hside : noShadowSeq side)
    (p1 : CertRW (substFrom k1 rest b1 :: side))
    (p2 : CertRW (substFrom k2 rest b2 :: side))
    (hp : rwLen p1.1 = rwLen p2.1) :
    rwLen (certExChain k1 rest b1 hqf1 hrest hb1 hside p1).1 =
      rwLen (certExChain k2 rest b2 hqf2 hrest hb2 hside p2).1 := by
  subst hk; subst hb
  induction rest generalizing k1 b1 with
  | nil => exact hp
  | cons t tl ih =>
    unfold certExChain; dsimp only
    simp only [certExNumStep, rwLen, strLen_Exists, groupWidth_two, certCast_rwLen]
    have hrec := ih (k1 := k1 + 1) (b1 := substNNF k1 t b1)
      (isQFForm_substNNF hqf1 k1 t) (fun u hu => hrest u (List.mem_cons_of_mem t hu))
      (by simp only [List.length_cons] at hb1; omega) p1
      (by simp only [List.length_cons] at hb2; omega) (isQFForm_substNNF hqf2 k1 t) p2 hp
    rw [hrec]

private theorem certExChain_rwLen_aux {side : List NNFForm}
    (pref rest : List Term) (body : NNFForm)
    (hqf : isQFForm body = true)
    (hpref : ∀ t ∈ pref, highVars t)
    (hrest : ∀ t ∈ rest, highVars t)
    (hbound : pref.length + rest.length ≤ 10)
    (hside : noShadowSeq side)
    (hqfP : isQFForm (substFrom 0 pref body) = true)
    (p : CertRW (substFrom pref.length rest (substFrom 0 pref body) :: side)) :
    rwLen (certExChain pref.length rest (substFrom 0 pref body) hqfP hrest hbound hside p).1 ≤
      rwLen p.1 + rest.length * (320 + 2 * seqWidth side +
        4 * max (maxTermLen pref) (maxTermLen rest) +
        2 * (nnfLen body * max (maxTermLen pref) (maxTermLen rest))) := by
  induction rest generalizing pref with
  | nil => simp only [certExChain, List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | cons t tl ih =>
    have ht : highVars t := hrest t List.mem_cons_self
    have htl : ∀ u ∈ tl, highVars u := fun u hu => hrest u (List.mem_cons_of_mem t hu)
    have hpref' : ∀ u ∈ (pref ++ [t]), highVars u := by
      intro u hu
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with h1 | rfl
      · exact hpref u h1
      · exact ht
    have hbound' : (pref ++ [t]).length + tl.length ≤ 10 := by
      simp only [List.length_append, List.length_singleton]
      simp only [List.length_cons] at hbound
      omega
    have hlenP : pref.length + 1 = (pref ++ [t]).length := by simp
    have hsubEq : substNNF pref.length t (substFrom 0 pref body) = substFrom 0 (pref ++ [t]) body := by
      rw [substFrom_append]; simp [substFrom]
    have hqfP' : isQFForm (substFrom 0 (pref ++ [t]) body) = true := by
      rw [← hsubEq]; exact isQFForm_substNNF hqfP pref.length t
    unfold certExChain
    dsimp only
    simp only [certExNumStep, rwLen, strLen_Exists, groupWidth_two, certCast_rwLen]
    let p' : CertRW (substFrom (pref ++ [t]).length tl (substFrom 0 (pref ++ [t]) body) :: side) :=
      certCast (by rw [← hlenP, ← hsubEq]; rfl) p
    have hpEq : rwLen p.1 = rwLen p'.1 := (certCast_rwLen _ p).symm
    have hrecCast := certExChain_rwLen_congr hlenP hsubEq
      (isQFForm_substNNF hqfP pref.length t) hqfP' htl (by simp at hbound; omega) hbound' hside p p' hpEq
    rw [hrecCast]
    have hrec := ih (pref ++ [t]) hpref' htl hbound' hqfP' p'
    rw [← hpEq] at hrec
    let M := max (maxTermLen pref) (maxTermLen (t :: tl))
    have hM_pref : maxTermLen pref ≤ M := Nat.le_max_left _ _
    have hM_t : termLen t ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hM_tl : maxTermLen tl ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hM_pos : 1 ≤ M := Nat.le_trans (maxTermLen_pos pref) hM_pref
    have hM'_le : max (maxTermLen (pref ++ [t])) (maxTermLen tl) ≤ M := by
      refine Nat.max_le.mpr ⟨Nat.le_trans (maxTermLen_append_le pref [t]) ?_, hM_tl⟩
      refine Nat.max_le.mpr ⟨hM_pref, ?_⟩
      simp only [maxTermLen]
      exact Nat.max_le.mpr ⟨hM_t, hM_pos⟩
    have hsw := seqWidth_cons_le (.ex pref.length (exFrom (pref.length + 1) tl.length (substFrom 0 pref body))) side
    have hexLen := nnfLen_exFrom_le pref.length (tl.length + 1) (substFrom 0 pref body)
    have hsubLen : nnfLen (substFrom 0 pref body) ≤ nnfLen body * M := by
      have h1 := nnfLen_substFrom_qf_le 0 pref body hqf hpref (by simp at hbound; omega)
      exact Nat.le_trans h1 (Nat.mul_le_mul_left _ hM_pref)
    have hrecMon : tl.length * (320 + 2 * seqWidth side +
          4 * max (maxTermLen (pref ++ [t])) (maxTermLen tl) +
          2 * (nnfLen body * max (maxTermLen (pref ++ [t])) (maxTermLen tl))) ≤
        tl.length * (320 + 2 * seqWidth side + 4 * M + 2 * (nnfLen body * M)) := by
      refine Nat.mul_le_mul_left _ ?_
      have hmulB : nnfLen body * max (maxTermLen (pref ++ [t])) (maxTermLen tl) ≤ nnfLen body * M :=
        Nat.mul_le_mul_left _ hM'_le
      omega
    have hdist : (t :: tl).length * (320 + 2 * seqWidth side + 4 * M + 2 * (nnfLen body * M)) =
        tl.length * (320 + 2 * seqWidth side + 4 * M + 2 * (nnfLen body * M)) +
          (320 + 2 * seqWidth side + 4 * M + 2 * (nnfLen body * M)) := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    have hsmall : (tl.length + 1) * (pref.length + (tl.length + 1) + 3) ≤ 140 := by
      simp only [List.length_cons] at hbound
      have h1 : tl.length + 1 ≤ 10 := by omega
      have h2 : pref.length + (tl.length + 1) + 3 ≤ 14 := by omega
      exact Nat.le_trans (Nat.mul_le_mul h1 h2) (by decide)
    have hgoalEq : (t :: tl).length * (320 + 2 * seqWidth side + 4 * max (maxTermLen pref) (maxTermLen (t :: tl)) +
        2 * (nnfLen body * max (maxTermLen pref) (maxTermLen (t :: tl)))) =
        tl.length * (320 + 2 * seqWidth side + 4 * M + 2 * (nnfLen body * M)) +
          (320 + 2 * seqWidth side + 4 * M + 2 * (nnfLen body * M)) := hdist
    rw [hgoalEq]
    have hexEq : nnfLen (.ex pref.length (exFrom (pref.length + 1) tl.length (substFrom 0 pref body))) =
        nnfLen (exFrom pref.length (tl.length + 1) (substFrom 0 pref body)) := rfl
    rw [hexEq] at hsw ⊢
    omega

theorem certExChain_rwLen_le {side : List NNFForm} (ts : List Term) (body : NNFForm)
    (hqf : isQFForm body = true) (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hside : noShadowSeq side) (p : CertRW (substFrom 0 ts body :: side)) :
    rwLen (certExChain 0 ts body hqf hts hbound hside p).1 ≤
      rwLen p.1 + ts.length * (320 + 2 * seqWidth side +
        4 * maxTermLen ts + 2 * (nnfLen body * maxTermLen ts)) := by
  have h := certExChain_rwLen_aux [] ts body hqf (fun _ hm => by cases hm) hts
    hbound hside hqf p
  have hmax : max (maxTermLen []) (maxTermLen ts) = maxTermLen ts :=
    Nat.max_eq_right (maxTermLen_pos ts)
  simpa [substFrom, hmax] using h

/-! ### Zero-Cut Tait Clause Discharge Combinators (`0, 1, 2, 3` Premises) -/

/-- Zero-cut discharge of a 0-premise bank clause `clause0 m q` (`dual ∈ side`). -/
def certClause0Use {side : List NNFForm} (ts : List Term) (q : NNFForm)
    (hqLit : isLiteralNNF q = true)
    (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hmem : dualNNF (clause0 ts.length q) ∈ side)
    (hside : noShadowSeq side) :
    CertRW (substFrom 0 ts q :: side) :=
  have hqfQ : isQFForm q = true := by
    cases q <;> simp [isLiteralNNF] at hqLit <;> rfl
  have hqfDQ : isQFForm (dualNNF q) = true := by
    cases q <;> simp [isLiteralNNF] at hqLit <;> rfl
  have hqInstLit : isLiteralNNF (substFrom 0 ts q) = true := by
    have haux : ∀ k xs f, isLiteralNNF f = true → isLiteralNNF (substFrom k xs f) = true := by
      intro k xs; induction xs generalizing k with
      | nil => intro f hf; exact hf
      | cons t rest ih =>
        intro f hf; apply ih
        cases f <;> simp [isLiteralNNF] at hf <;> rfl
    exact haux 0 ts q hqLit
  have hdualComm : substFrom 0 ts (dualNNF q) = dualNNF (substFrom 0 ts q) := by
    have haux : ∀ k xs f, substFrom k xs (dualNNF f) = dualNNF (substFrom k xs f) := by
      intro k xs; induction xs generalizing k with
      | nil => intro _; rfl
      | cons t rest ih =>
        intro f; simp only [substFrom, substNNF_dualNNF]; exact ih (k + 1) _
    exact haux 0 ts q
  have hnsQ : noShadowingNNF [] [] (substFrom 0 ts q) = true :=
    noShadowing_of_isQFForm (by
      cases h : substFrom 0 ts q <;> simp [h, isLiteralNNF] at hqInstLit <;> rfl) [] []
  let pTaut : CertRW (substFrom 0 ts (dualNNF q) :: substFrom 0 ts q :: side) :=
    certCast (by rw [hdualComm])
      (certWk (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
        rcases hf with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
        (noShadowSeq_cons_of (noShadowing_dual hnsQ) (noShadowSeq_cons_of hnsQ hside))
        (certLitTaut (substFrom 0 ts q) hqInstLit))
  let pEx : CertRW (exN ts.length (dualNNF q) :: substFrom 0 ts q :: side) :=
    certExChain 0 ts (dualNNF q) hqfDQ hts hbound (noShadowSeq_cons_of hnsQ hside) pTaut
  certWkContractInto (by rw [clause0, dualNNF_allN] at hmem; exact hmem) hnsQ hside pEx

theorem certClause0Use_rwLen_le {side : List NNFForm} (ts : List Term) (q : NNFForm)
    (hqLit : isLiteralNNF q = true)
    (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hmem : dualNNF (clause0 ts.length q) ∈ side)
    (hside : noShadowSeq side) :
    rwLen (certClause0Use ts q hqLit hts hbound hmem hside).1 ≤
      60 + 8 * (nnfLen q * maxTermLen ts) +
        ts.length * (340 + 2 * seqWidth side + 4 * maxTermLen ts +
          6 * (nnfLen q * maxTermLen ts)) := by
  unfold certClause0Use
  dsimp only
  rw [certWkContractInto, certWk_rwLen]
  change rwLen (certExChain 0 ts (dualNNF q) _ hts hbound _ _).1 ≤ _
  refine Nat.le_trans (certExChain_rwLen_le ts (dualNNF q) _ hts hbound _ _) ?_
  rw [certCast_rwLen, certWk_rwLen]
  have hqfQ : isQFForm q = true := by
    cases q <;> simp [isLiteralNNF] at hqLit <;> rfl
  have hlit : isLiteralNNF (substFrom 0 ts q) = true := by
    have haux : ∀ k xs f, isLiteralNNF f = true → isLiteralNNF (substFrom k xs f) = true := by
      intro k xs; induction xs generalizing k with
      | nil => intro f hf; exact hf
      | cons t rest ih => intro f hf; apply ih; cases f <;> simp [isLiteralNNF] at hf <;> rfl
    exact haux 0 ts q hqLit
  have htaut := certLitTaut_rwLen_le (substFrom 0 ts q) hlit
  have hsw := seqWidth_cons_le (substFrom 0 ts q) side
  have hqLen := nnfLen_substFrom_qf_le 0 ts q hqfQ hts hbound
  have hdLen := nnfLen_dualNNF_le q
  have hmulD : nnfLen (dualNNF q) * maxTermLen ts ≤ 2 * (nnfLen q * maxTermLen ts) := by
    calc nnfLen (dualNNF q) * maxTermLen ts
        ≤ (2 * nnfLen q) * maxTermLen ts := Nat.mul_le_mul_right _ hdLen
      _ = 2 * (nnfLen q * maxTermLen ts) := Nat.mul_assoc _ _ _
  have hstep : ts.length * (320 + 2 * seqWidth (substFrom 0 ts q :: side) +
        4 * maxTermLen ts + 2 * (nnfLen (dualNNF q) * maxTermLen ts)) ≤
      ts.length * (340 + 2 * seqWidth side + 4 * maxTermLen ts + 6 * (nnfLen q * maxTermLen ts)) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Zero-cut discharge of a 1-premise bank clause `clause1 m p0 q` (`dual ∈ side`). -/
def certClause1Use {side : List NNFForm} (ts : List Term) (p0 q : NNFForm)
    (hp0Lit : isLiteralNNF p0 = true) (hqLit : isLiteralNNF q = true)
    (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hmem : dualNNF (clause1 ts.length p0 q) ∈ side)
    (hside : noShadowSeq side)
    (h0 : CertRW (substFrom 0 ts p0 :: side)) :
    CertRW (substFrom 0 ts q :: side) :=
  have hqfP0 : isQFForm p0 = true := by cases p0 <;> simp [isLiteralNNF] at hp0Lit <;> rfl
  have hqfQ : isQFForm q = true := by cases q <;> simp [isLiteralNNF] at hqLit <;> rfl
  have hqInstLit : isLiteralNNF (substFrom 0 ts q) = true := by
    have haux : ∀ k xs f, isLiteralNNF f = true → isLiteralNNF (substFrom k xs f) = true := by
      intro k xs; induction xs generalizing k with
      | nil => intro f hf; exact hf
      | cons t rest ih => intro f hf; apply ih; cases f <;> simp [isLiteralNNF] at hf <;> rfl
    exact haux 0 ts q hqLit
  have hnsP0 : noShadowingNNF [] [] (substFrom 0 ts p0) = true :=
    noShadowing_of_isQFForm (by
      have haux : ∀ k xs f, isQFForm f = true → isQFForm (substFrom k xs f) = true := by
        intro k xs; induction xs generalizing k with
        | nil => intro f hf; exact hf
        | cons t rest ih => intro f hf; exact ih (k + 1) _ (isQFForm_substNNF hf k t)
      exact haux 0 ts p0 hqfP0) [] []
  have hnsQ : noShadowingNNF [] [] (substFrom 0 ts q) = true :=
    noShadowing_of_isQFForm (by
      cases h : substFrom 0 ts q <;> simp [h, isLiteralNNF] at hqInstLit <;> rfl) [] []
  have hbodyEq : substFrom 0 ts (dualNNF (.or (dualNNF p0) q)) =
      .and (substFrom 0 ts p0) (dualNNF (substFrom 0 ts q)) := by
    have haux : ∀ k xs a b, substFrom k xs (.and a b) = .and (substFrom k xs a) (substFrom k xs b) := by
      intro k xs; induction xs generalizing k with
      | nil => intro _ _; rfl
      | cons t rest ih => intro a b; simp only [substFrom, substNNF]; exact ih (k + 1) _ _
    have hd : ∀ k xs f, substFrom k xs (dualNNF f) = dualNNF (substFrom k xs f) := by
      intro k xs; induction xs generalizing k with
      | nil => intro _; rfl
      | cons t rest ih => intro f; simp only [substFrom, substNNF_dualNNF]; exact ih (k + 1) _
    simp only [dualNNF, dualNNF_involutive, haux, hd]
  let h0W : CertRW (substFrom 0 ts p0 :: substFrom 0 ts q :: side) :=
    certWkPush2 hnsP0 hnsQ hside h0
  let pTaut : CertRW (dualNNF (substFrom 0 ts q) :: substFrom 0 ts q :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
      (noShadowSeq_cons_of (noShadowing_dual hnsQ) (noShadowSeq_cons_of hnsQ hside))
      (certLitTaut (substFrom 0 ts q) hqInstLit)
  let pAnd : CertRW (substFrom 0 ts (dualNNF (.or (dualNNF p0) q)) :: substFrom 0 ts q :: side) :=
    certCast (by rw [hbodyEq])
      (certAndIntro hnsP0 (noShadowing_dual hnsQ) (noShadowSeq_cons_of hnsQ hside) h0W pTaut)
  have hqfBody : isQFForm (dualNNF (.or (dualNNF p0) q)) = true := by
    simp only [dualNNF, dualNNF_involutive, isQFForm, Bool.and_eq_true]
    exact ⟨hqfP0, by cases q <;> simp [isLiteralNNF] at hqLit <;> rfl⟩
  let pEx := certExChain 0 ts (dualNNF (.or (dualNNF p0) q)) hqfBody hts hbound
    (noShadowSeq_cons_of hnsQ hside) pAnd
  certWkContractInto (by rw [clause1, dualNNF_allN] at hmem; exact hmem) hnsQ hside pEx

theorem certClause1Use_rwLen_le {side : List NNFForm} (ts : List Term) (p0 q : NNFForm)
    (hp0Lit : isLiteralNNF p0 = true) (hqLit : isLiteralNNF q = true)
    (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hmem : dualNNF (clause1 ts.length p0 q) ∈ side)
    (hside : noShadowSeq side)
    (h0 : CertRW (substFrom 0 ts p0 :: side)) :
    rwLen (certClause1Use ts p0 q hp0Lit hqLit hts hbound hmem hside h0).1 ≤
      rwLen h0.1 + 80 + 2 * seqWidth side + 4 * (nnfLen p0 * maxTermLen ts) +
        14 * (nnfLen q * maxTermLen ts) +
        ts.length * (340 + 2 * seqWidth side + 6 * maxTermLen ts +
          2 * (nnfLen p0 * maxTermLen ts) + 6 * (nnfLen q * maxTermLen ts)) := by
  unfold certClause1Use
  dsimp only
  rw [certWkContractInto, certWk_rwLen]
  change rwLen (certExChain 0 ts (dualNNF (.or (dualNNF p0) q)) _ hts hbound _ _).1 ≤ _
  refine Nat.le_trans (certExChain_rwLen_le ts (dualNNF (.or (dualNNF p0) q)) _ hts hbound _ _) ?_
  rw [certCast_rwLen, certAndIntro_rwLen, certWkPush2, certWk_rwLen, certWk_rwLen]
  have hqfP0 : isQFForm p0 = true := by cases p0 <;> simp [isLiteralNNF] at hp0Lit <;> rfl
  have hqfQ : isQFForm q = true := by cases q <;> simp [isLiteralNNF] at hqLit <;> rfl
  have hlitQ : isLiteralNNF (substFrom 0 ts q) = true := by
    have haux : ∀ k xs f, isLiteralNNF f = true → isLiteralNNF (substFrom k xs f) = true := by
      intro k xs; induction xs generalizing k with
      | nil => intro f hf; exact hf
      | cons t rest ih => intro f hf; apply ih; cases f <;> simp [isLiteralNNF] at hf <;> rfl
    exact haux 0 ts q hqLit
  have htaut := certLitTaut_rwLen_le (substFrom 0 ts q) hlitQ
  have hsw1 := seqWidth_cons_le (substFrom 0 ts q) side
  have hsw2 := seqWidth_cons_le (.and (substFrom 0 ts p0) (dualNNF (substFrom 0 ts q)))
    (substFrom 0 ts q :: side)
  have hp0Len := nnfLen_substFrom_qf_le 0 ts p0 hqfP0 hts hbound
  have hqLen := nnfLen_substFrom_qf_le 0 ts q hqfQ hts hbound
  have hdqLen := nnfLen_dualNNF_le (substFrom 0 ts q)
  have hdq0 := nnfLen_dualNNF_le q
  have hbodyLen : nnfLen (dualNNF (.or (dualNNF p0) q)) ≤ 1 + nnfLen p0 + 2 * nnfLen q := by
    simp only [dualNNF, dualNNF_involutive, nnfLen]; omega
  have hbodyMul : nnfLen (dualNNF (.or (dualNNF p0) q)) * maxTermLen ts ≤
      maxTermLen ts + nnfLen p0 * maxTermLen ts + 2 * (nnfLen q * maxTermLen ts) := by
    calc nnfLen (dualNNF (.or (dualNNF p0) q)) * maxTermLen ts
        ≤ (1 + nnfLen p0 + 2 * nnfLen q) * maxTermLen ts := Nat.mul_le_mul_right _ hbodyLen
      _ = maxTermLen ts + nnfLen p0 * maxTermLen ts + 2 * (nnfLen q * maxTermLen ts) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hstep : ts.length * (320 + 2 * seqWidth (substFrom 0 ts q :: side) + 4 * maxTermLen ts +
        2 * (nnfLen (dualNNF (.or (dualNNF p0) q)) * maxTermLen ts)) ≤
      ts.length * (340 + 2 * seqWidth side + 6 * maxTermLen ts +
        2 * (nnfLen p0 * maxTermLen ts) + 6 * (nnfLen q * maxTermLen ts)) :=
    Nat.mul_le_mul_left _ (by omega)
  simp only [nnfLen] at hsw2 ⊢
  omega

/-- Zero-cut discharge of a 2-premise bank clause `clause2 m p0 p1 q` (`dual ∈ side`). -/
def certClause2Use {side : List NNFForm} (ts : List Term) (p0 p1 q : NNFForm)
    (hp0Lit : isLiteralNNF p0 = true) (hp1Lit : isLiteralNNF p1 = true) (hqLit : isLiteralNNF q = true)
    (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hmem : dualNNF (clause2 ts.length p0 p1 q) ∈ side)
    (hside : noShadowSeq side)
    (h0 : CertRW (substFrom 0 ts p0 :: side))
    (h1 : CertRW (substFrom 0 ts p1 :: side)) :
    CertRW (substFrom 0 ts q :: side) :=
  have hqfP0 : isQFForm p0 = true := by cases p0 <;> simp [isLiteralNNF] at hp0Lit <;> rfl
  have hqfP1 : isQFForm p1 = true := by cases p1 <;> simp [isLiteralNNF] at hp1Lit <;> rfl
  have hqfQ : isQFForm q = true := by cases q <;> simp [isLiteralNNF] at hqLit <;> rfl
  have hqInstLit : isLiteralNNF (substFrom 0 ts q) = true := by
    have haux : ∀ k xs f, isLiteralNNF f = true → isLiteralNNF (substFrom k xs f) = true := by
      intro k xs; induction xs generalizing k with
      | nil => intro f hf; exact hf
      | cons t rest ih => intro f hf; apply ih; cases f <;> simp [isLiteralNNF] at hf <;> rfl
    exact haux 0 ts q hqLit
  have hqfSub : ∀ f, isQFForm f = true → isQFForm (substFrom 0 ts f) = true := by
    intro f hf
    have haux : ∀ k xs g, isQFForm g = true → isQFForm (substFrom k xs g) = true := by
      intro k xs; induction xs generalizing k with
      | nil => intro g hg; exact hg
      | cons t rest ih => intro g hg; exact ih (k + 1) _ (isQFForm_substNNF hg k t)
    exact haux 0 ts f hf
  have hnsP0 : noShadowingNNF [] [] (substFrom 0 ts p0) = true :=
    noShadowing_of_isQFForm (hqfSub p0 hqfP0) [] []
  have hnsP1 : noShadowingNNF [] [] (substFrom 0 ts p1) = true :=
    noShadowing_of_isQFForm (hqfSub p1 hqfP1) [] []
  have hnsQ : noShadowingNNF [] [] (substFrom 0 ts q) = true :=
    noShadowing_of_isQFForm (hqfSub q hqfQ) [] []
  have hbodyEq : substFrom 0 ts (dualNNF (.or (.or (dualNNF p0) (dualNNF p1)) q)) =
      .and (.and (substFrom 0 ts p0) (substFrom 0 ts p1)) (dualNNF (substFrom 0 ts q)) := by
    have haux : ∀ k xs a b, substFrom k xs (.and a b) = .and (substFrom k xs a) (substFrom k xs b) := by
      intro k xs; induction xs generalizing k with
      | nil => intro _ _; rfl
      | cons t rest ih => intro a b; simp only [substFrom, substNNF]; exact ih (k + 1) _ _
    have hd : ∀ k xs f, substFrom k xs (dualNNF f) = dualNNF (substFrom k xs f) := by
      intro k xs; induction xs generalizing k with
      | nil => intro _; rfl
      | cons t rest ih => intro f; simp only [substFrom, substNNF_dualNNF]; exact ih (k + 1) _
    simp only [dualNNF, dualNNF_involutive, haux, hd]
  let h0W := certWkPush2 hnsP0 hnsQ hside h0
  let h1W := certWkPush2 hnsP1 hnsQ hside h1
  let p01 := certAndIntro hnsP0 hnsP1 (noShadowSeq_cons_of hnsQ hside) h0W h1W
  let pTaut : CertRW (dualNNF (substFrom 0 ts q) :: substFrom 0 ts q :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
      (noShadowSeq_cons_of (noShadowing_dual hnsQ) (noShadowSeq_cons_of hnsQ hside))
      (certLitTaut (substFrom 0 ts q) hqInstLit)
  let pAnd : CertRW (substFrom 0 ts (dualNNF (.or (.or (dualNNF p0) (dualNNF p1)) q)) ::
      substFrom 0 ts q :: side) :=
    certCast (by rw [hbodyEq])
      (certAndIntro (by simp [noShadowingNNF, hnsP0, hnsP1]) (noShadowing_dual hnsQ)
        (noShadowSeq_cons_of hnsQ hside) p01 pTaut)
  have hqfBody : isQFForm (dualNNF (.or (.or (dualNNF p0) (dualNNF p1)) q)) = true := by
    simp only [dualNNF, dualNNF_involutive, isQFForm, Bool.and_eq_true]
    exact ⟨⟨hqfP0, hqfP1⟩, by cases q <;> simp [isLiteralNNF] at hqLit <;> rfl⟩
  let pEx := certExChain 0 ts (dualNNF (.or (.or (dualNNF p0) (dualNNF p1)) q)) hqfBody hts hbound
    (noShadowSeq_cons_of hnsQ hside) pAnd
  certWkContractInto (by rw [clause2, dualNNF_allN] at hmem; exact hmem) hnsQ hside pEx

theorem certClause2Use_rwLen_le {side : List NNFForm} (ts : List Term) (p0 p1 q : NNFForm)
    (hp0Lit : isLiteralNNF p0 = true) (hp1Lit : isLiteralNNF p1 = true) (hqLit : isLiteralNNF q = true)
    (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hmem : dualNNF (clause2 ts.length p0 p1 q) ∈ side)
    (hside : noShadowSeq side)
    (h0 : CertRW (substFrom 0 ts p0 :: side)) (h1 : CertRW (substFrom 0 ts p1 :: side)) :
    rwLen (certClause2Use ts p0 p1 q hp0Lit hp1Lit hqLit hts hbound hmem hside h0 h1).1 ≤
      rwLen h0.1 + rwLen h1.1 + 120 + 4 * seqWidth side +
        6 * (nnfLen p0 * maxTermLen ts) + 6 * (nnfLen p1 * maxTermLen ts) +
        20 * (nnfLen q * maxTermLen ts) +
        ts.length * (340 + 2 * seqWidth side + 8 * maxTermLen ts +
          2 * (nnfLen p0 * maxTermLen ts) + 2 * (nnfLen p1 * maxTermLen ts) +
          6 * (nnfLen q * maxTermLen ts)) := by
  unfold certClause2Use
  dsimp only
  rw [certWkContractInto, certWk_rwLen]
  change rwLen (certExChain 0 ts (dualNNF (.or (.or (dualNNF p0) (dualNNF p1)) q)) _ hts hbound _ _).1 ≤ _
  refine Nat.le_trans (certExChain_rwLen_le ts (dualNNF (.or (.or (dualNNF p0) (dualNNF p1)) q))
    _ hts hbound _ _) ?_
  rw [certCast_rwLen, certAndIntro_rwLen, certAndIntro_rwLen, certWkPush2, certWkPush2,
      certWk_rwLen, certWk_rwLen, certWk_rwLen]
  have hqfP0 : isQFForm p0 = true := by cases p0 <;> simp [isLiteralNNF] at hp0Lit <;> rfl
  have hqfP1 : isQFForm p1 = true := by cases p1 <;> simp [isLiteralNNF] at hp1Lit <;> rfl
  have hqfQ : isQFForm q = true := by cases q <;> simp [isLiteralNNF] at hqLit <;> rfl
  have hlitQ : isLiteralNNF (substFrom 0 ts q) = true := by
    have haux : ∀ k xs f, isLiteralNNF f = true → isLiteralNNF (substFrom k xs f) = true := by
      intro k xs; induction xs generalizing k with
      | nil => intro f hf; exact hf
      | cons t rest ih => intro f hf; apply ih; cases f <;> simp [isLiteralNNF] at hf <;> rfl
    exact haux 0 ts q hqLit
  have htaut := certLitTaut_rwLen_le (substFrom 0 ts q) hlitQ
  have hsw1 := seqWidth_cons_le (substFrom 0 ts q) side
  have hsw2 := seqWidth_cons_le (.and (substFrom 0 ts p0) (substFrom 0 ts p1)) (substFrom 0 ts q :: side)
  have hsw3 := seqWidth_cons_le (.and (.and (substFrom 0 ts p0) (substFrom 0 ts p1))
    (dualNNF (substFrom 0 ts q))) (substFrom 0 ts q :: side)
  have hp0Len := nnfLen_substFrom_qf_le 0 ts p0 hqfP0 hts hbound
  have hp1Len := nnfLen_substFrom_qf_le 0 ts p1 hqfP1 hts hbound
  have hqLen := nnfLen_substFrom_qf_le 0 ts q hqfQ hts hbound
  have hdqLen := nnfLen_dualNNF_le (substFrom 0 ts q)
  have hdq0 := nnfLen_dualNNF_le q
  have hbodyLen : nnfLen (dualNNF (.or (.or (dualNNF p0) (dualNNF p1)) q)) ≤
      2 + nnfLen p0 + nnfLen p1 + 2 * nnfLen q := by
    simp only [dualNNF, dualNNF_involutive, nnfLen]; omega
  have hbodyMul : nnfLen (dualNNF (.or (.or (dualNNF p0) (dualNNF p1)) q)) * maxTermLen ts ≤
      2 * maxTermLen ts + nnfLen p0 * maxTermLen ts + nnfLen p1 * maxTermLen ts +
        2 * (nnfLen q * maxTermLen ts) := by
    calc nnfLen (dualNNF (.or (.or (dualNNF p0) (dualNNF p1)) q)) * maxTermLen ts
        ≤ (2 + nnfLen p0 + nnfLen p1 + 2 * nnfLen q) * maxTermLen ts := Nat.mul_le_mul_right _ hbodyLen
      _ = 2 * maxTermLen ts + nnfLen p0 * maxTermLen ts + nnfLen p1 * maxTermLen ts +
            2 * (nnfLen q * maxTermLen ts) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  have hstep : ts.length * (320 + 2 * seqWidth (substFrom 0 ts q :: side) + 4 * maxTermLen ts +
        2 * (nnfLen (dualNNF (.or (.or (dualNNF p0) (dualNNF p1)) q)) * maxTermLen ts)) ≤
      ts.length * (340 + 2 * seqWidth side + 8 * maxTermLen ts +
        2 * (nnfLen p0 * maxTermLen ts) + 2 * (nnfLen p1 * maxTermLen ts) +
        6 * (nnfLen q * maxTermLen ts)) :=
    Nat.mul_le_mul_left _ (by omega)
  simp only [nnfLen] at hsw2 hsw3 ⊢
  omega

/-- Zero-cut discharge of a 3-premise bank clause `clause3 m p0 p1 p2 q` (`dual ∈ side`). -/
def certClause3Use {side : List NNFForm} (ts : List Term) (p0 p1 p2 q : NNFForm)
    (hp0Lit : isLiteralNNF p0 = true) (hp1Lit : isLiteralNNF p1 = true)
    (hp2Lit : isLiteralNNF p2 = true) (hqLit : isLiteralNNF q = true)
    (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hmem : dualNNF (clause3 ts.length p0 p1 p2 q) ∈ side)
    (hside : noShadowSeq side)
    (h0 : CertRW (substFrom 0 ts p0 :: side))
    (h1 : CertRW (substFrom 0 ts p1 :: side))
    (h2 : CertRW (substFrom 0 ts p2 :: side)) :
    CertRW (substFrom 0 ts q :: side) :=
  have hqfP0 : isQFForm p0 = true := by cases p0 <;> simp [isLiteralNNF] at hp0Lit <;> rfl
  have hqfP1 : isQFForm p1 = true := by cases p1 <;> simp [isLiteralNNF] at hp1Lit <;> rfl
  have hqfP2 : isQFForm p2 = true := by cases p2 <;> simp [isLiteralNNF] at hp2Lit <;> rfl
  have hqfQ : isQFForm q = true := by cases q <;> simp [isLiteralNNF] at hqLit <;> rfl
  have hqInstLit : isLiteralNNF (substFrom 0 ts q) = true := by
    have haux : ∀ k xs f, isLiteralNNF f = true → isLiteralNNF (substFrom k xs f) = true := by
      intro k xs; induction xs generalizing k with
      | nil => intro f hf; exact hf
      | cons t rest ih => intro f hf; apply ih; cases f <;> simp [isLiteralNNF] at hf <;> rfl
    exact haux 0 ts q hqLit
  have hqfSub : ∀ f, isQFForm f = true → isQFForm (substFrom 0 ts f) = true := by
    intro f hf
    have haux : ∀ k xs g, isQFForm g = true → isQFForm (substFrom k xs g) = true := by
      intro k xs; induction xs generalizing k with
      | nil => intro g hg; exact hg
      | cons t rest ih => intro g hg; exact ih (k + 1) _ (isQFForm_substNNF hg k t)
    exact haux 0 ts f hf
  have hnsP0 : noShadowingNNF [] [] (substFrom 0 ts p0) = true :=
    noShadowing_of_isQFForm (hqfSub p0 hqfP0) [] []
  have hnsP1 : noShadowingNNF [] [] (substFrom 0 ts p1) = true :=
    noShadowing_of_isQFForm (hqfSub p1 hqfP1) [] []
  have hnsP2 : noShadowingNNF [] [] (substFrom 0 ts p2) = true :=
    noShadowing_of_isQFForm (hqfSub p2 hqfP2) [] []
  have hnsQ : noShadowingNNF [] [] (substFrom 0 ts q) = true :=
    noShadowing_of_isQFForm (hqfSub q hqfQ) [] []
  have hbodyEq : substFrom 0 ts (dualNNF (.or (.or (dualNNF p0) (.or (dualNNF p1) (dualNNF p2))) q)) =
      .and (.and (substFrom 0 ts p0) (.and (substFrom 0 ts p1) (substFrom 0 ts p2)))
           (dualNNF (substFrom 0 ts q)) := by
    have haux : ∀ k xs a b, substFrom k xs (.and a b) = .and (substFrom k xs a) (substFrom k xs b) := by
      intro k xs; induction xs generalizing k with
      | nil => intro _ _; rfl
      | cons t rest ih => intro a b; simp only [substFrom, substNNF]; exact ih (k + 1) _ _
    have hd : ∀ k xs f, substFrom k xs (dualNNF f) = dualNNF (substFrom k xs f) := by
      intro k xs; induction xs generalizing k with
      | nil => intro _; rfl
      | cons t rest ih => intro f; simp only [substFrom, substNNF_dualNNF]; exact ih (k + 1) _
    simp only [dualNNF, dualNNF_involutive, haux, hd]
  let h0W := certWkPush2 hnsP0 hnsQ hside h0
  let h1W := certWkPush2 hnsP1 hnsQ hside h1
  let h2W := certWkPush2 hnsP2 hnsQ hside h2
  let p12 := certAndIntro hnsP1 hnsP2 (noShadowSeq_cons_of hnsQ hside) h1W h2W
  let p012 := certAndIntro hnsP0 (by simp [noShadowingNNF, hnsP1, hnsP2])
    (noShadowSeq_cons_of hnsQ hside) h0W p12
  let pTaut : CertRW (dualNNF (substFrom 0 ts q) :: substFrom 0 ts q :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
      (noShadowSeq_cons_of (noShadowing_dual hnsQ) (noShadowSeq_cons_of hnsQ hside))
      (certLitTaut (substFrom 0 ts q) hqInstLit)
  let pAnd : CertRW (substFrom 0 ts (dualNNF (.or (.or (dualNNF p0) (.or (dualNNF p1) (dualNNF p2))) q)) ::
      substFrom 0 ts q :: side) :=
    certCast (by rw [hbodyEq])
      (certAndIntro (by simp [noShadowingNNF, hnsP0, hnsP1, hnsP2]) (noShadowing_dual hnsQ)
        (noShadowSeq_cons_of hnsQ hside) p012 pTaut)
  have hqfBody : isQFForm (dualNNF (.or (.or (dualNNF p0) (.or (dualNNF p1) (dualNNF p2))) q)) = true := by
    simp only [dualNNF, dualNNF_involutive, isQFForm, Bool.and_eq_true]
    exact ⟨⟨hqfP0, hqfP1, hqfP2⟩, by cases q <;> simp [isLiteralNNF] at hqLit <;> rfl⟩
  let pEx := certExChain 0 ts (dualNNF (.or (.or (dualNNF p0) (.or (dualNNF p1) (dualNNF p2))) q))
    hqfBody hts hbound (noShadowSeq_cons_of hnsQ hside) pAnd
  certWkContractInto (by rw [clause3, dualNNF_allN] at hmem; exact hmem) hnsQ hside pEx

theorem certClause3Use_rwLen_le {side : List NNFForm} (ts : List Term) (p0 p1 p2 q : NNFForm)
    (hp0Lit : isLiteralNNF p0 = true) (hp1Lit : isLiteralNNF p1 = true)
    (hp2Lit : isLiteralNNF p2 = true) (hqLit : isLiteralNNF q = true)
    (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hmem : dualNNF (clause3 ts.length p0 p1 p2 q) ∈ side)
    (hside : noShadowSeq side)
    (h0 : CertRW (substFrom 0 ts p0 :: side))
    (h1 : CertRW (substFrom 0 ts p1 :: side))
    (h2 : CertRW (substFrom 0 ts p2 :: side)) :
    rwLen (certClause3Use ts p0 p1 p2 q hp0Lit hp1Lit hp2Lit hqLit hts hbound hmem hside h0 h1 h2).1 ≤
      rwLen h0.1 + rwLen h1.1 + rwLen h2.1 + 160 + 6 * seqWidth side +
        6 * (nnfLen p0 * maxTermLen ts) + 10 * (nnfLen p1 * maxTermLen ts) +
        10 * (nnfLen p2 * maxTermLen ts) + 24 * (nnfLen q * maxTermLen ts) +
        ts.length * (350 + 2 * seqWidth side + 10 * maxTermLen ts +
          2 * (nnfLen p0 * maxTermLen ts) + 2 * (nnfLen p1 * maxTermLen ts) +
          2 * (nnfLen p2 * maxTermLen ts) + 6 * (nnfLen q * maxTermLen ts)) := by
  unfold certClause3Use
  dsimp only
  rw [certWkContractInto, certWk_rwLen]
  change rwLen (certExChain 0 ts _ _ hts hbound _ _).1 ≤ _
  refine Nat.le_trans (certExChain_rwLen_le ts _ _ hts hbound _ _) ?_
  rw [certCast_rwLen, certAndIntro_rwLen, certAndIntro_rwLen, certAndIntro_rwLen,
      certWkPush2, certWkPush2, certWkPush2, certWk_rwLen, certWk_rwLen, certWk_rwLen, certWk_rwLen]
  have hqfP0 : isQFForm p0 = true := by cases p0 <;> simp [isLiteralNNF] at hp0Lit <;> rfl
  have hqfP1 : isQFForm p1 = true := by cases p1 <;> simp [isLiteralNNF] at hp1Lit <;> rfl
  have hqfP2 : isQFForm p2 = true := by cases p2 <;> simp [isLiteralNNF] at hp2Lit <;> rfl
  have hqfQ : isQFForm q = true := by cases q <;> simp [isLiteralNNF] at hqLit <;> rfl
  have hlitQ : isLiteralNNF (substFrom 0 ts q) = true := by
    have haux : ∀ k xs f, isLiteralNNF f = true → isLiteralNNF (substFrom k xs f) = true := by
      intro k xs; induction xs generalizing k with
      | nil => intro f hf; exact hf
      | cons t rest ih => intro f hf; apply ih; cases f <;> simp [isLiteralNNF] at hf <;> rfl
    exact haux 0 ts q hqLit
  have htaut := certLitTaut_rwLen_le (substFrom 0 ts q) hlitQ
  have hsw1 := seqWidth_cons_le (substFrom 0 ts q) side
  have hsw2 := seqWidth_cons_le (.and (substFrom 0 ts p1) (substFrom 0 ts p2)) (substFrom 0 ts q :: side)
  have hsw3 := seqWidth_cons_le (.and (substFrom 0 ts p0) (.and (substFrom 0 ts p1) (substFrom 0 ts p2)))
    (substFrom 0 ts q :: side)
  have hsw4 := seqWidth_cons_le (.and (.and (substFrom 0 ts p0)
    (.and (substFrom 0 ts p1) (substFrom 0 ts p2))) (dualNNF (substFrom 0 ts q))) (substFrom 0 ts q :: side)
  have hp0Len := nnfLen_substFrom_qf_le 0 ts p0 hqfP0 hts hbound
  have hp1Len := nnfLen_substFrom_qf_le 0 ts p1 hqfP1 hts hbound
  have hp2Len := nnfLen_substFrom_qf_le 0 ts p2 hqfP2 hts hbound
  have hqLen := nnfLen_substFrom_qf_le 0 ts q hqfQ hts hbound
  have hdqLen := nnfLen_dualNNF_le (substFrom 0 ts q)
  have hdq0 := nnfLen_dualNNF_le q
  have hbodyLen : nnfLen (dualNNF (.or (.or (dualNNF p0) (.or (dualNNF p1) (dualNNF p2))) q)) ≤
      3 + nnfLen p0 + nnfLen p1 + nnfLen p2 + 2 * nnfLen q := by
    simp only [dualNNF, dualNNF_involutive, nnfLen]; omega
  have hbodyMul : nnfLen (dualNNF (.or (.or (dualNNF p0) (.or (dualNNF p1) (dualNNF p2))) q)) *
        maxTermLen ts ≤
      3 * maxTermLen ts + nnfLen p0 * maxTermLen ts + nnfLen p1 * maxTermLen ts +
        nnfLen p2 * maxTermLen ts + 2 * (nnfLen q * maxTermLen ts) := by
    calc nnfLen (dualNNF (.or (.or (dualNNF p0) (.or (dualNNF p1) (dualNNF p2))) q)) * maxTermLen ts
        ≤ (3 + nnfLen p0 + nnfLen p1 + nnfLen p2 + 2 * nnfLen q) * maxTermLen ts :=
            Nat.mul_le_mul_right _ hbodyLen
      _ = 3 * maxTermLen ts + nnfLen p0 * maxTermLen ts + nnfLen p1 * maxTermLen ts +
            nnfLen p2 * maxTermLen ts + 2 * (nnfLen q * maxTermLen ts) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  have hstep : ts.length * (320 + 2 * seqWidth (substFrom 0 ts q :: side) + 4 * maxTermLen ts +
        2 * (nnfLen (dualNNF (.or (.or (dualNNF p0) (.or (dualNNF p1) (dualNNF p2))) q)) *
          maxTermLen ts)) ≤
      ts.length * (350 + 2 * seqWidth side + 10 * maxTermLen ts +
        2 * (nnfLen p0 * maxTermLen ts) + 2 * (nnfLen p1 * maxTermLen ts) +
        2 * (nnfLen p2 * maxTermLen ts) + 6 * (nnfLen q * maxTermLen ts)) :=
    Nat.mul_le_mul_left _ (by omega)
  simp only [nnfLen] at hsw2 hsw3 hsw4 ⊢
  omega

/-! ### Equality Transfer, Existential Elimination, and Universal Instantiation in Side Context -/

/-- Backward equality transfer into bank membership `V_0` via a single `RWProof.ax2Subst`:
    from `s = t` and `u[x:=t] ∈ V_0`, derives `u[x:=s] ∈ V_0` (ZERO symmetry needed!). -/
def certMemEqTransferBack {side : List NNFForm} (x : Nat) (u s t : Term)
    (hside : noShadowSeq side)
    (pEq : CertRW (.eq s t :: side))
    (pMem : CertRW (.mem (substTerm x t u) 0 :: side)) :
    CertRW (.mem (substTerm x s u) 0 :: side) :=
  let us := substTerm x s u
  let ut := substTerm x t u
  let pAx : CertRW (.neq s t :: .mem us 0 :: .nmem ut 0 :: side) :=
    ⟨.ax2Subst side x (.nmem u 0) s t rfl,
     noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))⟩
  let pEqW : CertRW (.eq s t :: .mem us 0 :: .nmem ut 0 :: side) :=
    certWkPush2 rfl rfl (noShadowSeq_cons_of rfl hside)
      (certWkPush2 rfl rfl hside pEq)
  let pStep1 : CertRW (.mem us 0 :: .nmem ut 0 :: side) :=
    certCut (.eq s t) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pEqW pAx
  let pStep1S : CertRW (.nmem ut 0 :: .mem us 0 :: side) :=
    certWkSwap2 rfl rfl hside pStep1
  let pMemW : CertRW (.mem ut 0 :: .mem us 0 :: side) :=
    certWkPush2 rfl rfl hside pMem
  certCut (.mem ut 0) (noShadowSeq_cons_of rfl hside) pMemW pStep1S

theorem certMemEqTransferBack_rwLen_le {side : List NNFForm} (x : Nat) (u s t : Term)
    (hside : noShadowSeq side)
    (pEq : CertRW (.eq s t :: side))
    (pMem : CertRW (.mem (substTerm x t u) 0 :: side)) :
    rwLen (certMemEqTransferBack x u s t hside pEq pMem).1 ≤
      rwLen pEq.1 + rwLen pMem.1 + 120 + 6 * seqWidth side + 4 * x +
        8 * termLen s + 8 * termLen t + 4 * termLen u +
        12 * termLen (substTerm x s u) + 12 * termLen (substTerm x t u) := by
  unfold certMemEqTransferBack
  dsimp only
  simp only [certWkPush2, certWkSwap2, certCut_rwLen, certWk_rwLen, dualNNF]
  simp only [rwLen, strLen_Ax2Subst, groupWidth_four, dualNNF, substNNF]
  have h1 := seqWidth_cons_le (.mem (substTerm x s u) 0) side
  have h2 := seqWidth_cons_le (.nmem (substTerm x t u) 0) side
  have h3 := seqWidth_cons_le (.mem (substTerm x s u) 0) (.nmem (substTerm x t u) 0 :: side)
  have h4 := seqWidth_cons_le (.neq s t)
    (.mem (substTerm x s u) 0 :: .nmem (substTerm x t u) 0 :: side)
  simp only [nnfLen] at h1 h2 h3 h4 ⊢
  omega

/-- Forward equality transfer into bank membership `V_0` (from `s = t` and `u[x:=s] ∈ V_0`,
    derives `u[x:=t] ∈ V_0`). -/
def certMemEqTransferFwd {side : List NNFForm} (x : Nat) (u s t : Term)
    (hside : noShadowSeq side)
    (pEq : CertRW (.eq s t :: side))
    (pMem : CertRW (.mem (substTerm x s u) 0 :: side)) :
    CertRW (.mem (substTerm x t u) 0 :: side) :=
  let us := substTerm x s u
  let ut := substTerm x t u
  let pAx : CertRW (.neq s t :: .nmem us 0 :: .mem ut 0 :: side) :=
    ⟨.ax2Subst side x (.mem u 0) s t rfl,
     noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))⟩
  let pEqW : CertRW (.eq s t :: .nmem us 0 :: .mem ut 0 :: side) :=
    certWkPush2 rfl rfl (noShadowSeq_cons_of rfl hside)
      (certWkPush2 rfl rfl hside pEq)
  let pStep1 : CertRW (.nmem us 0 :: .mem ut 0 :: side) :=
    certCut (.eq s t) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pEqW pAx
  let pMemW : CertRW (.mem us 0 :: .mem ut 0 :: side) :=
    certWkPush2 rfl rfl hside pMem
  certCut (.mem us 0) (noShadowSeq_cons_of rfl hside) pMemW pStep1

theorem certMemEqTransferFwd_rwLen_le {side : List NNFForm} (x : Nat) (u s t : Term)
    (hside : noShadowSeq side)
    (pEq : CertRW (.eq s t :: side))
    (pMem : CertRW (.mem (substTerm x s u) 0 :: side)) :
    rwLen (certMemEqTransferFwd x u s t hside pEq pMem).1 ≤
      rwLen pEq.1 + rwLen pMem.1 + 120 + 6 * seqWidth side + 4 * x +
        8 * termLen s + 8 * termLen t + 4 * termLen u +
        12 * termLen (substTerm x s u) + 12 * termLen (substTerm x t u) := by
  unfold certMemEqTransferFwd
  dsimp only
  simp only [certWkPush2, certCut_rwLen, certWk_rwLen, dualNNF]
  simp only [rwLen, strLen_Ax2Subst, groupWidth_four, dualNNF, substNNF]
  have h1 := seqWidth_cons_le (.mem (substTerm x t u) 0) side
  have h2 := seqWidth_cons_le (.nmem (substTerm x s u) 0) (.mem (substTerm x t u) 0 :: side)
  have h3 := seqWidth_cons_le (.neq s t)
    (.nmem (substTerm x s u) 0 :: .mem (substTerm x t u) 0 :: side)
  simp only [nnfLen] at h1 h2 h3 ⊢
  omega

/-- Existential elimination in arbitrary side context (with eigen renaming `z ↦ eigen`). -/
def certExElimMem {side : List NNFForm} (z eigen : Nat) (u : Term) (goal : NNFForm)
    (hgoal : noShadowingNNF [] [] goal = true)
    (he_goal : eigen ∉ freeVarsNNF goal)
    (he_side : ∀ q ∈ side, eigen ∉ freeVarsNNF q)
    (he_u : eigen ≠ z → eigen ∉ termVars u)
    (hside : noShadowSeq side)
    (pEx : CertRW (.ex z (.mem u 0) :: side))
    (pBody : CertRW (.nmem (substTerm z (.var eigen) u) 0 :: goal :: side)) :
    CertRW (goal :: side) :=
  have he_all : eigen ∉ freeVarsNNF (.all z (.nmem u 0)) := by
    simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq, not_and]
    intro hmem hne
    exact he_u hne hmem
  have he_gs : ∀ q ∈ (goal :: side), eigen ∉ freeVarsNNF q := by
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hs
    · exact he_goal
    · exact he_side q hs
  let pAll : CertRW (.all z (.nmem u 0) :: goal :: side) :=
    certAllNumStep z (.nmem u 0) eigen rfl rfl he_gs he_all (noShadowSeq_cons_of hgoal hside) pBody
  let pExW : CertRW (.ex z (.mem u 0) :: goal :: side) :=
    certWkPush2 rfl hgoal hside pEx
  certCut (.ex z (.mem u 0)) (noShadowSeq_cons_of hgoal hside) pExW pAll

theorem certExElimMem_rwLen_le {side : List NNFForm} (z eigen : Nat) (u : Term) (goal : NNFForm)
    (hgoal : noShadowingNNF [] [] goal = true)
    (he_goal : eigen ∉ freeVarsNNF goal)
    (he_side : ∀ q ∈ side, eigen ∉ freeVarsNNF q)
    (he_u : eigen ≠ z → eigen ∉ termVars u)
    (hside : noShadowSeq side)
    (pEx : CertRW (.ex z (.mem u 0) :: side))
    (pBody : CertRW (.nmem (substTerm z (.var eigen) u) 0 :: goal :: side)) :
    rwLen (certExElimMem z eigen u goal hgoal he_goal he_side he_u hside pEx pBody).1 ≤
      rwLen pEx.1 + rwLen pBody.1 + 100 + 4 * seqWidth side + 8 * z + 4 * eigen +
        4 * nnfLen goal + 10 * termLen u := by
  unfold certExElimMem
  dsimp only
  simp only [certCut_rwLen, certWkPush2, certWk_rwLen, certAllNumStep_rwLen, dualNNF, substNNF]
  have h1 := seqWidth_cons_le goal side
  have h2 := seqWidth_cons_le (.all z (.nmem u 0)) (goal :: side)
  simp only [nnfLen] at h1 h2 ⊢
  omega

/-- Tautology for `∃ z, u ∈ V_0` (`[∀ z (u ∉ V_0), ∃ z (u ∈ V_0)]`). -/
def certExMemTaut (z : Nat) (u : Term) :
    CertRW [.all z (.nmem u 0), .ex z (.mem u 0)] :=
  let p0 : CertRW [substNNF z (.var z) (.mem u 0), .nmem u 0] :=
    certCast (by rw [substNNF_self]; rfl)
      (certWkSwap2 rfl rfl noShadowSeq_nil (certLitTaut (.mem u 0) rfl))
  let p1 : CertRW [.ex z (.mem u 0), .nmem u 0] :=
    certExNumStep z (.mem u 0) (.var z) rfl rfl (noShadowSeq_singleton rfl) p0
  let p2 : CertRW [substNNF z (.var z) (.nmem u 0), .ex z (.mem u 0)] :=
    certCast (by rw [substNNF_self]) (certWkSwap2 rfl rfl noShadowSeq_nil p1)
  have hz_ex : ∀ q ∈ [.ex z (.mem u 0)], z ∉ freeVarsNNF q := fun q hq => by
    simp at hq; subst hq; simp [freeVarsNNF]
  certAllNumStep z (.nmem u 0) z rfl rfl hz_ex (by simp [freeVarsNNF])
    (noShadowSeq_singleton rfl) p2

theorem certExMemTaut_rwLen_le (z : Nat) (u : Term) :
    rwLen (certExMemTaut z u).1 ≤ 200 + 20 * z + 20 * termLen u := by
  unfold certExMemTaut
  dsimp only
  rw [certAllNumStep_rwLen, certCast_rwLen, certWkSwap2, certWk_rwLen,
      certExNumStep_rwLen, certCast_rwLen, certWkSwap2, certWk_rwLen]
  have ht := certLitTaut_rwLen_le (.mem u 0) rfl
  simp only [seqWidth_one, seqWidth_two, nnfLen, termLen] at ht ⊢
  omega

/-- Universal instantiation of 1-variable `∀ 0, body` in side context using an explicit tautology! -/
def certAllInst1Side {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hnsAll : noShadowingNNF [] [] (.all x body) = true)
    (hnsInst : noShadowingNNF [] [] (substNNF x t body) = true)
    (hfree : freeForTermNNF x t body = true)
    (hside : noShadowSeq side)
    (pTaut : CertRW [dualNNF (substNNF x t body), substNNF x t body])
    (pAll : CertRW (.all x body :: side)) :
    CertRW (substNNF x t body :: side) :=
  let subB := substNNF x t body
  let pTautW : CertRW (substNNF x t (dualNNF body) :: subB :: side) :=
    certCast (by rw [substNNF_dualNNF])
      (certWk (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
        rcases hf with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
        (noShadowSeq_cons_of (noShadowing_dual hnsInst) (noShadowSeq_cons_of hnsInst hside)) pTaut)
  have hfreeD : freeForTermNNF x t (dualNNF body) = true := by
    rw [freeForTermNNF_dualNNF]; exact hfree
  let pEx : CertRW (.ex x (dualNNF body) :: subB :: side) :=
    certExNumStep x (dualNNF body) t (noShadowing_dual hnsAll) hfreeD
      (noShadowSeq_cons_of hnsInst hside) pTautW
  let pAllW : CertRW (.all x body :: subB :: side) :=
    certWkPush2 hnsAll hnsInst hside pAll
  certCut (.all x body) (noShadowSeq_cons_of hnsInst hside) pAllW pEx

theorem certAllInst1Side_rwLen_le {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hnsAll : noShadowingNNF [] [] (.all x body) = true)
    (hnsInst : noShadowingNNF [] [] (substNNF x t body) = true)
    (hfree : freeForTermNNF x t body = true)
    (hside : noShadowSeq side)
    (pTaut : CertRW [dualNNF (substNNF x t body), substNNF x t body])
    (pAll : CertRW (.all x body :: side)) :
    rwLen (certAllInst1Side x body t hnsAll hnsInst hfree hside pTaut pAll).1 ≤
      rwLen pAll.1 + rwLen pTaut.1 + 80 + 4 * seqWidth side + 4 * x + termLen t +
        8 * nnfLen body + 4 * nnfLen (substNNF x t body) := by
  unfold certAllInst1Side
  dsimp only
  simp only [certCut_rwLen, certWkPush2, certWk_rwLen, certExNumStep_rwLen, certCast_rwLen, dualNNF]
  have h1 := seqWidth_cons_le (substNNF x t body) side
  have h2 := seqWidth_cons_le (.ex x (dualNNF body)) (substNNF x t body :: side)
  have hd := nnfLen_dualNNF_le body
  simp only [nnfLen] at h1 h2 ⊢
  omega

/-- Universal instantiation of 2-variable `∀ 0 ∀ 1, body` in side context (`highVars t0, t1`)! -/
def certAllInst2Side {side : List NNFForm} (body : NNFForm) (t0 t1 : Term)
    (hnsAll : noShadowingNNF [] [] (.all 0 (.all 1 body)) = true)
    (hnsInst : noShadowingNNF [] [] (substNNF 1 t1 (substNNF 0 t0 body)) = true)
    (hfree0 : freeForTermNNF 0 t0 (.all 1 body) = true)
    (hfree1 : freeForTermNNF 1 t1 (substNNF 0 t0 body) = true)
    (hside : noShadowSeq side)
    (pTaut : CertRW [dualNNF (substNNF 1 t1 (substNNF 0 t0 body)),
                     substNNF 1 t1 (substNNF 0 t0 body)])
    (pAll : CertRW (.all 0 (.all 1 body) :: side)) :
    CertRW (substNNF 1 t1 (substNNF 0 t0 body) :: side) :=
  let subB := substNNF 1 t1 (substNNF 0 t0 body)
  let pTautW : CertRW (substNNF 1 t1 (dualNNF (substNNF 0 t0 body)) :: subB :: side) :=
    certCast (by rw [substNNF_dualNNF])
      (certWk (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
        rcases hf with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
        (noShadowSeq_cons_of (noShadowing_dual hnsInst) (noShadowSeq_cons_of hnsInst hside)) pTaut)
  have hfree1D : freeForTermNNF 1 t1 (dualNNF (substNNF 0 t0 body)) = true := by
    rw [freeForTermNNF_dualNNF]; exact hfree1
  have hnsEx1 : noShadowingNNF [] [] (.ex 1 (dualNNF (substNNF 0 t0 body))) = true := by
    have h0 := hnsAll
    simp only [noShadowingNNF, Bool.and_eq_true] at h0
    have h1 := noShadowingNNF_substNNF 0 t0 body [1, 0] [] h0.2.2
    have h1' : noShadowingNNF [1] [] (substNNF 0 t0 body) = true := by
      have hsub : ∀ f bvs1 bvs2 bs, (∀ v ∈ bvs2, v ∈ bvs1) →
          noShadowingNNF bvs1 bs f = true → noShadowingNNF bvs2 bs f = true := by
        intro f; induction f with
        | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => intro _ _ _ _ _; rfl
        | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
          intro bvs1 bvs2 bs hsub h
          simp only [noShadowingNNF, Bool.and_eq_true] at h ⊢
          exact ⟨ih1 bvs1 bvs2 bs hsub h.1, ih2 bvs1 bvs2 bs hsub h.2⟩
        | all x _ ih | ex x _ ih =>
          intro bvs1 bvs2 bs hsub h
          simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at h ⊢
          refine ⟨fun hm => h.1 (hsub x hm), ih (x :: bvs1) (x :: bvs2) bs ?_ h.2⟩
          intro v hv; simp only [List.mem_cons] at hv ⊢
          rcases hv with rfl | ht; exact Or.inl rfl; exact Or.inr (hsub v ht)
        | allSet X _ ih | exSet X _ ih =>
          intro bvs1 bvs2 bs hsub h
          simp only [noShadowingNNF, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, ih bvs1 bvs2 (X :: bs) hsub h.2⟩
      exact hsub (substNNF 0 t0 body) [1, 0] [1] [] (fun v hv => by simp at hv; simp [hv]) h1
    simp only [noShadowingNNF, Bool.and_eq_true, List.not_mem_nil, decide_false, Bool.not_false,
      true_and, noShadowingNNF_dualNNF]
    exact h1'
  let pEx1 : CertRW (.ex 1 (dualNNF (substNNF 0 t0 body)) :: subB :: side) :=
    certExNumStep 1 (dualNNF (substNNF 0 t0 body)) t1 hnsEx1 hfree1D
      (noShadowSeq_cons_of hnsInst hside) pTautW
  have hsub0D : .ex 1 (dualNNF (substNNF 0 t0 body)) =
      substNNF 0 t0 (.ex 1 (dualNNF body)) := by
    simp only [substNNF, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      substNNF_dualNNF]
  let pEx1' : CertRW (substNNF 0 t0 (.ex 1 (dualNNF body)) :: subB :: side) :=
    certCast (by rw [hsub0D]) pEx1
  have hfree0D : freeForTermNNF 0 t0 (.ex 1 (dualNNF body)) = true := by
    have h := freeForTermNNF_dualNNF 0 t0 (.all 1 body)
    simpa [dualNNF] using h.trans hfree0
  let pEx0 : CertRW (.ex 0 (.ex 1 (dualNNF body)) :: subB :: side) :=
    certExNumStep 0 (.ex 1 (dualNNF body)) t0 (noShadowing_dual hnsAll) hfree0D
      (noShadowSeq_cons_of hnsInst hside) pEx1'
  let pAllW : CertRW (.all 0 (.all 1 body) :: subB :: side) :=
    certWkPush2 hnsAll hnsInst hside pAll
  certCut (.all 0 (.all 1 body)) (noShadowSeq_cons_of hnsInst hside) pAllW pEx0

theorem certAllInst2Side_rwLen_le {side : List NNFForm} (body : NNFForm) (t0 t1 : Term)
    (hnsAll : noShadowingNNF [] [] (.all 0 (.all 1 body)) = true)
    (hnsInst : noShadowingNNF [] [] (substNNF 1 t1 (substNNF 0 t0 body)) = true)
    (hfree0 : freeForTermNNF 0 t0 (.all 1 body) = true)
    (hfree1 : freeForTermNNF 1 t1 (substNNF 0 t0 body) = true)
    (hside : noShadowSeq side)
    (pTaut : CertRW [dualNNF (substNNF 1 t1 (substNNF 0 t0 body)),
                     substNNF 1 t1 (substNNF 0 t0 body)])
    (pAll : CertRW (.all 0 (.all 1 body) :: side)) :
    rwLen (certAllInst2Side body t0 t1 hnsAll hnsInst hfree0 hfree1 hside pTaut pAll).1 ≤
      rwLen pAll.1 + rwLen pTaut.1 + 140 + 6 * seqWidth side + termLen t0 + termLen t1 +
        10 * nnfLen body + 6 * nnfLen (substNNF 0 t0 body) +
        6 * nnfLen (substNNF 1 t1 (substNNF 0 t0 body)) := by
  unfold certAllInst2Side
  dsimp only
  simp only [certCut_rwLen, certWkPush2, certWk_rwLen, certExNumStep_rwLen, certCast_rwLen, dualNNF]
  have h1 := seqWidth_cons_le (substNNF 1 t1 (substNNF 0 t0 body)) side
  have h2 := seqWidth_cons_le (.ex 1 (dualNNF (substNNF 0 t0 body)))
    (substNNF 1 t1 (substNNF 0 t0 body) :: side)
  have h3 := seqWidth_cons_le (.ex 0 (.ex 1 (dualNNF body)))
    (substNNF 1 t1 (substNNF 0 t0 body) :: side)
  have hd0 := nnfLen_dualNNF_le body
  have hd1 := nnfLen_dualNNF_le (substNNF 0 t0 body)
  simp only [nnfLen] at h1 h2 h3 ⊢
  omega

/-! ### Self-Contained Bounded Side-Context Induction Combinators (Atomic `.mem` AND Existential `.ex`) -/

private def certTautIndStepSetL (x U : Nat) :
    CertRW [dualNNF (.ex x (.and (.mem (.var x) U) (.nmem (.succ (.var x)) U))),
            .ex x (.and (.mem (.var x) U) (.nmem (.succ (.var x)) U))] :=
  let a2 : NNFForm := .ex x (.and (.mem (.var x) U) (.nmem (.succ (.var x)) U))
  let b1 : NNFForm := .mem (.var x) U
  let b2 : NNFForm := .nmem (.succ (.var x)) U
  let tb1' := certOrIntroLeft (dualNNF b1) (dualNNF b2) rfl rfl (noShadowSeq_singleton rfl)
    (certLitTaut b1 rfl)
  let tb2' := certOrIntroRight (dualNNF b1) (dualNNF b2) rfl rfl (noShadowSeq_singleton rfl)
    (certLitTaut b2 rfl)
  let tAndB := certAndIntro rfl rfl (noShadowSeq_singleton rfl)
    (certWkSwap2 rfl rfl noShadowSeq_nil tb1') (certWkSwap2 rfl rfl noShadowSeq_nil tb2')
  let tExB := certExNumStep x (.and b1 b2) (.var x) rfl rfl (noShadowSeq_singleton rfl)
    (certCast (by rw [substNNF_self]) tAndB)
  have hfresh_side : ∀ q ∈ [a2], x ∉ freeVarsNNF q := fun q hq => by
    simp at hq; subst hq; simp [a2, freeVarsNNF]
  certAllNumStep x (.or (dualNNF b1) (dualNNF b2)) x rfl (freeForTermNNF_self x _)
    hfresh_side (by simp [freeVarsNNF]) (noShadowSeq_singleton rfl)
    (certCast (by rw [substNNF_self]) (certWkSwap2 rfl rfl noShadowSeq_nil tExB))

private theorem certTautIndStepSetL_rwLen_le (x U : Nat) :
    rwLen (certTautIndStepSetL x U).1 ≤ 600 + 80 * x + 80 * U := by
  unfold certTautIndStepSetL
  dsimp only
  have h1 := certLitTaut_rwLen_le (.mem (.var x) U) rfl
  have h2 := certLitTaut_rwLen_le (.nmem (.succ (.var x)) U) rfl
  simp only [certAllNumStep_rwLen, certExNumStep_rwLen, certAndIntro_rwLen,
    certOrIntroLeft_rwLen, certOrIntroRight_rwLen, certWkSwap2, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two, dualNNF, nnfLen, termLen] at h1 h2 ⊢
  omega

private def certTautAllMemSetL (x U : Nat) :
    CertRW [dualNNF (.all x (.mem (.var x) U)), .all x (.mem (.var x) U)] :=
  let t31 := certExNumStep x (.nmem (.var x) U) (.var x) rfl rfl (noShadowSeq_singleton rfl)
    (certCast (by rw [substNNF_self]; rfl) (certLitTaut (.mem (.var x) U) rfl))
  let t32 := certAllNumStep (side := [.ex x (.nmem (.var x) U)]) x (.mem (.var x) U) x rfl rfl
    (fun q hq => by simp at hq; subst hq; simp [freeVarsNNF])
    (by simp [freeVarsNNF])
    (noShadowSeq_singleton rfl)
    (certCast (by rw [substNNF_self]) (certWkSwap2 rfl rfl noShadowSeq_nil t31))
  certWkSwap2 rfl rfl noShadowSeq_nil t32

private theorem certTautAllMemSetL_rwLen_le (x U : Nat) :
    rwLen (certTautAllMemSetL x U).1 ≤ 200 + 30 * x + 30 * U := by
  unfold certTautAllMemSetL
  dsimp only
  have h1 := certLitTaut_rwLen_le (.mem (.var x) U) rfl
  simp only [certAllNumStep_rwLen, certExNumStep_rwLen, certWkSwap2, certWk_rwLen,
    certCast_rwLen, seqWidth_one, seqWidth_two, dualNNF, nnfLen, termLen] at h1 ⊢
  omega

/-- Local unpacked induction axiom for set variable `1` with explicit `rwLen` bound (`≤ 10000 + 1000 * x`). -/
private def certIndUnpack1L (x : Nat) :
    CertRW [.nmem .zero 1, .ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1)),
            .all x (.mem (.var x) 1)] :=
  let a1 : NNFForm := .nmem .zero 1
  let a2 : NNFForm := .ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))
  let a3 : NNFForm := .all x (.mem (.var x) 1)
  let indBody : NNFForm := .or (.or a1 a2) a3
  let pIA : CertRW [.allSet 1 indBody] := certCast (by rfl) (certIndWrap [] x 1 noShadowSeq_nil)
  have hfree : freeForSetNNF 1 1 indBody = true := by simp [indBody, a1, a2, a3, freeForSetNNF]
  have hsub : substSetNNF 1 1 indBody = indBody := by simp [indBody, a1, a2, a3, substSetNNF]
  let t1 := certLitTaut a1 rfl
  let t2 := certTautIndStepSetL x 1
  let t3 := certTautAllMemSetL x 1
  let t12 := certOrTautPub rfl rfl t1 t2
  let tBody := certOrTautPub rfl rfl t12 t3
  let pInst : CertRW [indBody] :=
    certCast (congrArg (· :: []) hsub)
      (certAllSetInstWithTaut 1 (inductionForm_noShadowing x 1) hfree
        (certCast (by rw [hsub]) tBody) pIA)
  let p1 : CertRW [.or a1 a2, a3] :=
    certOrElimWithTaut rfl rfl noShadowSeq_nil t12 t3 pInst
  certOrElimWithTaut rfl rfl (noShadowSeq_singleton rfl) t1 t2 p1

private theorem certIndUnpack1L_rwLen_le (x : Nat) :
    rwLen (certIndUnpack1L x).1 ≤ 10000 + 1000 * x := by
  unfold certIndUnpack1L
  dsimp only
  simp only [certOrElimWithTaut_rwLen, certCast_rwLen, certAllSetInstWithTaut_rwLen,
    certIndWrap_nil_rwLen, seqWidth_two, seqWidth_three]
  have h_all := certTautAllMemSetL_rwLen_le x 1
  have h_step := certTautIndStepSetL_rwLen_le x 1
  have h_f0 := certLitTaut_rwLen_le (.nmem .zero 1) rfl
  have h_or1 := certOrTautPub_rwLen_le (a := .nmem .zero 1)
    (b := .ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))) rfl rfl
    (certLitTaut (.nmem .zero 1) rfl) (certTautIndStepSetL x 1)
  have h_body := certOrTautPub_rwLen_le
    (a := .or (.nmem .zero 1) (.ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))))
    (b := .all x (.mem (.var x) 1)) rfl rfl
    (certOrTautPub rfl rfl (certLitTaut (.nmem .zero 1) rfl) (certTautIndStepSetL x 1))
    (certTautAllMemSetL x 1)
  have hsub : substSetNNF 1 1
      (.or (.or (.nmem .zero 1) (.ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))))
           (.all x (.mem (.var x) 1))) =
      (.or (.or (.nmem .zero 1) (.ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))))
           (.all x (.mem (.var x) 1))) := by simp [substSetNNF]
  have hseq4 : ∀ a b c d : NNFForm,
      seqWidth [a, b, c, d] = 5 + nnfLen a + nnfLen b + nnfLen c + nnfLen d := by
    intro a b c d; simp [seqWidth, groupWidth]; omega
  simp only [hsub, hseq4, inductionForm, nnf, dualNNF, nnfLen, termLen] at h_all h_step h_f0 h_or1 h_body ⊢
  omega

/-- Local forward comprehension helper for `.mem t 0` with explicit `rwLen` bound. -/
private def certMemCompFwdL (x : Nat) (t u : Term) :
    CertRW [.nmem (substTerm x u t) 0, .mem u 1, dualNNF (memCompAll x t)] :=
  let φd := dualNNF (memCompAll x t)
  let tu := substTerm x u t
  let pA : CertRW [.mem tu 0, .nmem tu 0, .mem u 1] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem tu 0) rfl)
  let pU : CertRW [.nmem u 1, .nmem tu 0, .mem u 1] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem u 1) rfl)
  let pAnd := certAndIntro rfl rfl (noShadowSeq_pair rfl rfl) pA pU
  have hsub : substNNF x u (dualNNF (memCompBody x t)) =
      .or (.and (.mem tu 0) (.nmem u 1)) (.and (.mem u 1) (.nmem tu 0)) := by
    change substNNF x u (.or (.and (.mem t 0) (.nmem (.var x) 1))
                             (.and (.mem (.var x) 1) (.nmem t 0))) = _
    simp [substNNF, substTerm, tu]
  let pEx := certExNumStep x (dualNNF (memCompBody x t)) u rfl rfl (noShadowSeq_pair rfl rfl)
    (certCast (by rw [hsub])
      (certOrIntroLeft (.and (.mem tu 0) (.nmem u 1)) (.and (.mem u 1) (.nmem tu 0)) rfl rfl
        (noShadowSeq_pair rfl rfl) pAnd))
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl))
    (noShadowSeq_triple rfl rfl rfl) pEx

private theorem certMemCompFwdL_rwLen_le (x : Nat) (t u : Term) :
    rwLen (certMemCompFwdL x t u).1 ≤ 300 + 24 * x + 20 * termLen t + 32 * termLen u +
      32 * termLen (substTerm x u t) := by
  unfold certMemCompFwdL
  dsimp only
  rw [certWk_rwLen, certExNumStep_rwLen, certCast_rwLen, certOrIntroLeft_rwLen, certAndIntro_rwLen,
      certWk_rwLen, certWk_rwLen]
  have h1 := certLitTaut_rwLen_le (.mem (substTerm x u t) 0) rfl
  have h2 := certLitTaut_rwLen_le (.mem u 1) rfl
  simp only [memCompBody, dualNNF, seqWidth_two, seqWidth_three, nnfLen, termLen] at h1 h2 ⊢
  omega

/-- Local backward comprehension helper for `.mem t 0` with explicit `rwLen` bound. -/
private def certMemCompBwdL (x : Nat) (t u : Term) :
    CertRW [.nmem u 1, .mem (substTerm x u t) 0, dualNNF (memCompAll x t)] :=
  let tu := substTerm x u t
  let pU : CertRW [.mem u 1, .nmem u 1, .mem tu 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem u 1) rfl)
  let pA : CertRW [.nmem tu 0, .nmem u 1, .mem tu 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem tu 0) rfl)
  let pAnd := certAndIntro rfl rfl (noShadowSeq_pair rfl rfl) pU pA
  have hsub : substNNF x u (dualNNF (memCompBody x t)) =
      .or (.and (.mem tu 0) (.nmem u 1)) (.and (.mem u 1) (.nmem tu 0)) := by
    change substNNF x u (.or (.and (.mem t 0) (.nmem (.var x) 1))
                             (.and (.mem (.var x) 1) (.nmem t 0))) = _
    simp [substNNF, substTerm, tu]
  let pEx := certExNumStep x (dualNNF (memCompBody x t)) u rfl rfl (noShadowSeq_pair rfl rfl)
    (certCast (by rw [hsub])
      (certOrIntroRight (.and (.mem tu 0) (.nmem u 1)) (.and (.mem u 1) (.nmem tu 0)) rfl rfl
        (noShadowSeq_pair rfl rfl) pAnd))
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl))
    (noShadowSeq_triple rfl rfl rfl) pEx

private theorem certMemCompBwdL_rwLen_le (x : Nat) (t u : Term) :
    rwLen (certMemCompBwdL x t u).1 ≤ 300 + 24 * x + 20 * termLen t + 32 * termLen u +
      32 * termLen (substTerm x u t) := by
  unfold certMemCompBwdL
  dsimp only
  rw [certWk_rwLen, certExNumStep_rwLen, certCast_rwLen, certOrIntroRight_rwLen, certAndIntro_rwLen,
      certWk_rwLen, certWk_rwLen]
  have h1 := certLitTaut_rwLen_le (.mem (substTerm x u t) 0) rfl
  have h2 := certLitTaut_rwLen_le (.mem u 1) rfl
  simp only [memCompBody, dualNNF, seqWidth_two, seqWidth_three, nnfLen, termLen] at h1 h2 ⊢
  omega

private def certMemCompL (x : Nat) (t : Term) :
    CertRW [.exSet 1 (memCompAll x t)] :=
  ⟨.ca [] x (.mem t 0) 1 rfl (by simp [allSetVars]),
   by simp only [checkDomain]; exact noShadowSeq_singleton rfl⟩

private theorem certMemCompL_rwLen_le (x : Nat) (t : Term) :
    rwLen (certMemCompL x t).1 ≤ 200 + 30 * x + 20 * termLen t := by
  unfold certMemCompL
  simp only [rwLen, strLen_CA, seqWidth_nil, seqWidth_one, groupWidth_three, compForm, nnf,
    asciiLen, nnfLen, termLen]
  omega

/-- Shared induction core in `V_1`: from `0 ∈ V_1` and `∀x (x ∉ V_1 ∨ S(x) ∈ V_1)` in `sideΦ`,
    derives `∀x (x ∈ V_1)` using `certIndUnpack1L x` (ONLY 2 cuts, O(1) RAM!). -/
private def certIndV1Core {sideΦ : List NNFForm} (x : Nat) (hsideΦ : noShadowSeq sideΦ)
    (pU0 : CertRW (.mem .zero 1 :: sideΦ))
    (pUStep : CertRW (.all x (.or (.nmem (.var x) 1) (.mem (.succ (.var x)) 1)) :: sideΦ)) :
    CertRW (.all x (.mem (.var x) 1) :: sideΦ) :=
  let stepDisj : NNFForm := .or (.nmem (.var x) 1) (.mem (.succ (.var x)) 1)
  let fStepEx : NNFForm := .ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))
  let fAllU : NNFForm := .all x (.mem (.var x) 1)
  let pIndW : CertRW (.nmem .zero 1 :: fStepEx :: fAllU :: sideΦ) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp [fStepEx, fAllU])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)))
      (certIndUnpack1L x)
  let pU0W : CertRW (.mem .zero 1 :: fStepEx :: fAllU :: sideΦ) :=
    certWkPush2 rfl rfl (noShadowSeq_cons_of rfl hsideΦ) (certWkPush2 rfl rfl hsideΦ pU0)
  let pInd1 := certCut (.mem .zero 1) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pU0W pIndW
  let pUStepW := certWkPush2 rfl rfl hsideΦ pUStep
  certCut (.all x stepDisj) (noShadowSeq_cons_of rfl hsideΦ) pUStepW pInd1

private theorem certIndV1Core_rwLen_le {sideΦ : List NNFForm} (x : Nat) (hsideΦ : noShadowSeq sideΦ)
    (pU0 : CertRW (.mem .zero 1 :: sideΦ))
    (pUStep : CertRW (.all x (.or (.nmem (.var x) 1) (.mem (.succ (.var x)) 1)) :: sideΦ)) :
    rwLen (certIndV1Core x hsideΦ pU0 pUStep).1 ≤
      rwLen pU0.1 + rwLen pUStep.1 + 11000 + 4 * seqWidth sideΦ + 1060 * x := by
  unfold certIndV1Core; dsimp only
  have hind := certIndUnpack1L_rwLen_le x
  simp only [certCut_rwLen, certWkPush2, certWk_rwLen, dualNNF]
  have h1 := seqWidth_cons_le (.all x (.mem (.var x) 1)) sideΦ
  have h2 := seqWidth_cons_le (.ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1)))
    (.all x (.mem (.var x) 1) :: sideΦ)
  simp only [nnfLen, termLen] at h1 h2 ⊢
  omega

/-- Shared step-packing helper in `V_1`. -/
private def certIndStepPack {sideΦ : List NNFForm} (x : Nat) (hsideΦ : noShadowSeq sideΦ)
    (hx_sideΦ : ∀ q ∈ sideΦ, x ∉ freeVarsNNF q)
    (pUStep0 : CertRW (.nmem (.var x) 1 :: .mem (.succ (.var x)) 1 :: sideΦ)) :
    CertRW (.all x (.or (.nmem (.var x) 1) (.mem (.succ (.var x)) 1)) :: sideΦ) :=
  let stepDisj : NNFForm := .or (.nmem (.var x) 1) (.mem (.succ (.var x)) 1)
  let p1 := certOrIntroLeft (.nmem (.var x) 1) (.mem (.succ (.var x)) 1) rfl rfl
    (noShadowSeq_cons_of rfl hsideΦ) pUStep0
  let p2 := certWkSwap2 rfl rfl hsideΦ p1
  let p3 := certOrIntroRight (.nmem (.var x) 1) (.mem (.succ (.var x)) 1) rfl rfl
    (noShadowSeq_cons_of rfl hsideΦ) p2
  let p4 : CertRW (stepDisj :: sideΦ) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr hs)
      (noShadowSeq_cons_of rfl hsideΦ) p3
  certAllNumStep x stepDisj x rfl (freeForTermNNF_self x stepDisj)
    hx_sideΦ (by simp [freeVarsNNF]) hsideΦ (certCast (by rw [substNNF_self]) p4)

private theorem certIndStepPack_rwLen_le {sideΦ : List NNFForm} (x : Nat) (hsideΦ : noShadowSeq sideΦ)
    (hx_sideΦ : ∀ q ∈ sideΦ, x ∉ freeVarsNNF q)
    (pUStep0 : CertRW (.nmem (.var x) 1 :: .mem (.succ (.var x)) 1 :: sideΦ)) :
    rwLen (certIndStepPack x hsideΦ hx_sideΦ pUStep0).1 ≤
      rwLen pUStep0.1 + 400 + 6 * seqWidth sideΦ + 60 * x := by
  unfold certIndStepPack; dsimp only
  simp only [certAllNumStep_rwLen, certCast_rwLen, certWk_rwLen, certOrIntroRight_rwLen,
    certWkSwap2, certOrIntroLeft_rwLen]
  have h1 := seqWidth_cons_le (.mem (.succ (.var x)) 1) sideΦ
  have h2 := seqWidth_cons_le (.or (.nmem (.var x) 1) (.mem (.succ (.var x)) 1))
    (.mem (.succ (.var x)) 1 :: sideΦ)
  have h3 := seqWidth_cons_le (.or (.nmem (.var x) 1) (.mem (.succ (.var x)) 1)) sideΦ
  have h4 := seqWidth_cons_le (.or (.nmem (.var x) 1) (.mem (.succ (.var x)) 1))
    (.or (.nmem (.var x) 1) (.mem (.succ (.var x)) 1) :: sideΦ)
  have h5 := seqWidth_cons_le (.all x (.or (.nmem (.var x) 1) (.mem (.succ (.var x)) 1))) sideΦ
  simp only [nnfLen, termLen] at h1 h2 h3 h4 h5 ⊢
  omega

/-- Shared closing helper: closes `V_1` on `dualNNF compAll` via `.allSet 1` and cuts against `pComp`. -/
private def certIndCloseSet1 {side : List NNFForm} (compAll goal : NNFForm)
    (hnsComp : noShadowingNNF [] [] (.exSet 1 compAll) = true)
    (hnsΦ : noShadowingNNF [] [] (dualNNF compAll) = true)
    (hnsGoal : noShadowingNNF [] [] goal = true)
    (hside : noShadowSeq side)
    (hsubS : substSetNNF 1 1 (dualNNF compAll) = dualNNF compAll)
    (hfreeS : freeForSetNNF 1 1 (dualNNF compAll) = true)
    (h1_goal : 1 ∉ freeSetVarsNNF goal)
    (h1_side : ∀ q ∈ side, 1 ∉ freeSetVarsNNF q)
    (pComp : CertRW [.exSet 1 compAll])
    (pAlmost : CertRW (goal :: dualNNF compAll :: side)) :
    CertRW (goal :: side) :=
  let φd := dualNNF compAll
  have hnsAllSet : noShadowingNNF [] [] (.allSet 1 φd) = true := noShadowing_dual hnsComp
  have h1_gs : ∀ q ∈ (goal :: side), 1 ∉ freeSetVarsNNF q := by
    intro q hq; simp only [List.mem_cons] at hq
    rcases hq with rfl | hs
    · exact h1_goal
    · exact h1_side q hs
  let pAlmost' := certWkSwap2 hnsGoal hnsΦ hside pAlmost
  let pAllSet : CertRW (.allSet 1 φd :: goal :: side) :=
    ⟨.allSet (goal :: side) 1 φd 1 hfreeS h1_gs (by simp [freeSetVarsNNF])
      (certCast (by rw [hsubS]) pAlmost').1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of hnsAllSet (noShadowSeq_cons_of hnsGoal hside),
        (certCast (by rw [hsubS]) pAlmost').2⟩⟩
  let pCompW : CertRW (.exSet 1 compAll :: goal :: side) :=
    certWk (fun q hq => by simp at hq ⊢; exact Or.inl hq)
      (noShadowSeq_cons_of hnsComp (noShadowSeq_cons_of hnsGoal hside)) pComp
  certCut (.exSet 1 compAll) (noShadowSeq_cons_of hnsGoal hside) pCompW pAllSet

private theorem certIndCloseSet1_rwLen_le {side : List NNFForm} (compAll goal : NNFForm)
    (hnsComp : noShadowingNNF [] [] (.exSet 1 compAll) = true)
    (hnsΦ : noShadowingNNF [] [] (dualNNF compAll) = true)
    (hnsGoal : noShadowingNNF [] [] goal = true)
    (hside : noShadowSeq side)
    (hsubS : substSetNNF 1 1 (dualNNF compAll) = dualNNF compAll)
    (hfreeS : freeForSetNNF 1 1 (dualNNF compAll) = true)
    (h1_goal : 1 ∉ freeSetVarsNNF goal)
    (h1_side : ∀ q ∈ side, 1 ∉ freeSetVarsNNF q)
    (pComp : CertRW [.exSet 1 compAll])
    (pAlmost : CertRW (goal :: dualNNF compAll :: side)) :
    rwLen (certIndCloseSet1 compAll goal hnsComp hnsΦ hnsGoal hside hsubS hfreeS h1_goal h1_side pComp pAlmost).1 ≤
      rwLen pComp.1 + rwLen pAlmost.1 + 80 + 4 * seqWidth side + 4 * nnfLen goal + 8 * nnfLen compAll := by
  unfold certIndCloseSet1; dsimp only
  simp only [certCut_rwLen, certWk_rwLen, dualNNF]
  have hallSet : ∀ (s : List NNFForm) (φ : NNFForm) (hf1 : freeForSetNNF 1 1 φ = true)
      (h1s : ∀ q ∈ s, 1 ∉ freeSetVarsNNF q) (h1f : 1 ∉ freeSetVarsNNF (.allSet 1 φ))
      (q : RWProof (substSetNNF 1 1 φ :: s)),
      rwLen (RWProof.allSet s 1 φ 1 hf1 h1s h1f q) =
        3 + seqWidth s + (3 + 3 + nnfLen (.allSet 1 φ)) + seqWidth (.allSet 1 φ :: s) + 2 + rwLen q := by
    intro s φ hf1 h1s h1f q; simp [rwLen, strLen_All, groupWidth_two]; omega
  rw [hallSet]
  simp only [certCast_rwLen, certWkSwap2, certWk_rwLen]
  have h1 := seqWidth_cons_le goal side
  have h2 := seqWidth_cons_le (.allSet 1 (dualNNF compAll)) (goal :: side)
  have hd := nnfLen_dualNNF_le compAll
  simp only [nnfLen] at h1 h2 ⊢
  omega

private def certMemIndBase {side : List NNFForm} (x : Nat) (t : Term) (hside : noShadowSeq side)
    (pBase : CertRW (.mem (substTerm x .zero t) 0 :: side)) :
    CertRW (.mem .zero 1 :: dualNNF (memCompAll x t) :: side) :=
  let φd : NNFForm := dualNNF (memCompAll x t)
  have hsideΦ : noShadowSeq (φd :: side) := noShadowSeq_cons_of rfl hside
  let pFwd0 : CertRW (.nmem (substTerm x .zero t) 0 :: .mem .zero 1 :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp [φd])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) (certMemCompFwdL x t .zero)
  let pBaseW := certWkPush2 rfl rfl hsideΦ (certWkPush2 rfl rfl hside pBase)
  certCut (.mem (substTerm x .zero t) 0) (noShadowSeq_cons_of rfl hsideΦ) pBaseW pFwd0

private theorem certMemIndBase_rwLen_le {side : List NNFForm} (x : Nat) (t : Term) (hside : noShadowSeq side)
    (pBase : CertRW (.mem (substTerm x .zero t) 0 :: side)) :
    rwLen (certMemIndBase x t hside pBase).1 ≤
      rwLen pBase.1 + 500 + 2 * seqWidth side + 40 * x + 30 * termLen t +
        40 * termLen (substTerm x .zero t) := by
  unfold certMemIndBase; dsimp only
  have hfwd0 := certMemCompFwdL_rwLen_le x t .zero
  simp only [certCut_rwLen, certWkPush2, certWk_rwLen, dualNNF]
  have h1 := seqWidth_cons_le (dualNNF (memCompAll x t)) side
  have h2 := seqWidth_cons_le (.mem .zero 1) (dualNNF (memCompAll x t) :: side)
  have hphi : nnfLen (dualNNF (memCompAll x t)) ≤ 40 + 4 * x + 4 * termLen t := by
    simp [memCompAll, memCompBody, dualNNF, nnfLen, termLen]; omega
  simp only [nnfLen, termLen] at h1 h2 hfwd0 ⊢
  omega

private def certMemIndStepRaw {side : List NNFForm} (x : Nat) (t : Term) (hside : noShadowSeq side)
    (pStep : CertRW (.nmem t 0 :: .mem (substTerm x (.succ (.var x)) t) 0 :: side)) :
    CertRW (.nmem (.var x) 1 :: .mem (.succ (.var x)) 1 :: dualNNF (memCompAll x t) :: side) :=
  let φd : NNFForm := dualNNF (memCompAll x t)
  let ts := substTerm x (.succ (.var x)) t
  have hsideΦ : noShadowSeq (φd :: side) := noShadowSeq_cons_of rfl hside
  have hsub_id : substTerm x (.var x) t = t := substTerm_self x t
  let pBwdX_raw : CertRW [.nmem (.var x) 1, .mem t 0, φd] :=
    certCast (by simp only [φd, hsub_id]) (certMemCompBwdL x t (.var x))
  let pBwdXW : CertRW (.mem t 0 :: .mem ts 0 :: .nmem (.var x) 1 :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))) pBwdX_raw
  let pStepW : CertRW (.nmem t 0 :: .mem ts 0 :: .nmem (.var x) 1 :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hs))))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))) pStep
  let pMid := certCut (.mem t 0) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pBwdXW pStepW
  let pFwdS : CertRW (.nmem ts 0 :: .nmem (.var x) 1 :: .mem (.succ (.var x)) 1 :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp [φd, ts])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)))
      (certMemCompFwdL x t (.succ (.var x)))
  let pMidW : CertRW (.mem ts 0 :: .nmem (.var x) 1 :: .mem (.succ (.var x)) 1 :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hs))))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))) pMid
  certCut (.mem ts 0) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pMidW pFwdS

private theorem certMemIndStepRaw_rwLen_le {side : List NNFForm} (x : Nat) (t : Term) (hside : noShadowSeq side)
    (pStep : CertRW (.nmem t 0 :: .mem (substTerm x (.succ (.var x)) t) 0 :: side)) :
    rwLen (certMemIndStepRaw x t hside pStep).1 ≤
      rwLen pStep.1 + 1200 + 4 * seqWidth side + 160 * x + 100 * termLen t +
        50 * termLen (substTerm x (.succ (.var x)) t) := by
  unfold certMemIndStepRaw; dsimp only
  have hfwdS := certMemCompFwdL_rwLen_le x t (.succ (.var x))
  have hbwdX := certMemCompBwdL_rwLen_le x t (.var x)
  have hlenId : termLen (substTerm x (.var x) t) = termLen t := congrArg termLen (substTerm_self x t)
  simp only [certCut_rwLen, certWk_rwLen, certCast_rwLen, dualNNF]
  have h1 := seqWidth_cons_le (dualNNF (memCompAll x t)) side
  have h2 := seqWidth_cons_le (.nmem (.var x) 1) (dualNNF (memCompAll x t) :: side)
  have h3 := seqWidth_cons_le (.mem (substTerm x (.succ (.var x)) t) 0) (.nmem (.var x) 1 :: dualNNF (memCompAll x t) :: side)
  have h4 := seqWidth_cons_le (.mem (.succ (.var x)) 1) (dualNNF (memCompAll x t) :: side)
  have h5 := seqWidth_cons_le (.nmem (.var x) 1) (.mem (.succ (.var x)) 1 :: dualNNF (memCompAll x t) :: side)
  have hphi : nnfLen (dualNNF (memCompAll x t)) ≤ 40 + 4 * x + 4 * termLen t := by
    simp [memCompAll, memCompBody, dualNNF, nnfLen, termLen]; omega
  simp only [nnfLen, termLen, hlenId] at h1 h2 h3 h4 h5 hfwdS hbwdX ⊢
  omega

private def certMemIndTransfer {side : List NNFForm} (x : Nat) (t : Term) (hside : noShadowSeq side)
    (pUAll : CertRW (.all x (.mem (.var x) 1) :: dualNNF (memCompAll x t) :: side)) :
    CertRW (.all x (.mem t 0) :: dualNNF (memCompAll x t) :: side) :=
  let φd : NNFForm := dualNNF (memCompAll x t)
  have hsideΦ : noShadowSeq (φd :: side) := noShadowSeq_cons_of rfl hside
  have hsub_id : substTerm x (.var x) t = t := substTerm_self x t
  let pBwdX_raw : CertRW [.nmem (.var x) 1, .mem t 0, φd] :=
    certCast (by simp only [φd, hsub_id]) (certMemCompBwdL x t (.var x))
  let pExU := certExNumStep x (.nmem (.var x) 1) (.var x) rfl rfl (noShadowSeq_pair rfl rfl)
    (certCast (by rw [substNNF_self]) pBwdX_raw)
  have hx_not_s2 : ∀ q ∈ [.ex x (.nmem (.var x) 1), φd], x ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp [freeVarsNNF]
    · simp [φd, memCompAll, dualNNF, freeVarsNNF]
  let pTrans := certAllNumStep x (.mem t 0) x rfl rfl hx_not_s2 (by simp [freeVarsNNF])
    (noShadowSeq_pair rfl rfl)
    (certCast (by rw [substNNF_self]) (certWkSwap2 rfl rfl (noShadowSeq_singleton rfl) pExU))
  let pTransW : CertRW (.ex x (.nmem (.var x) 1) :: .all x (.mem t 0) :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pTrans
  certCut (.all x (.mem (.var x) 1)) (noShadowSeq_cons_of rfl hsideΦ)
    (certWkPush2 rfl rfl hsideΦ pUAll) pTransW

private theorem certMemIndTransfer_rwLen_le {side : List NNFForm} (x : Nat) (t : Term) (hside : noShadowSeq side)
    (pUAll : CertRW (.all x (.mem (.var x) 1) :: dualNNF (memCompAll x t) :: side)) :
    rwLen (certMemIndTransfer x t hside pUAll).1 ≤
      rwLen pUAll.1 + 1000 + 2 * seqWidth side + 120 * x + 120 * termLen t := by
  unfold certMemIndTransfer; dsimp only
  have hbwdX := certMemCompBwdL_rwLen_le x t (.var x)
  have hlenId : termLen (substTerm x (.var x) t) = termLen t := congrArg termLen (substTerm_self x t)
  simp only [certCut_rwLen, certWkPush2, certWkSwap2, certWk_rwLen, certAllNumStep_rwLen,
    certExNumStep_rwLen, certCast_rwLen, dualNNF]
  have h1 := seqWidth_cons_le (dualNNF (memCompAll x t)) side
  have h2 := seqWidth_cons_le (.all x (.mem t 0)) (dualNNF (memCompAll x t) :: side)
  have hphi : nnfLen (dualNNF (memCompAll x t)) ≤ 40 + 4 * x + 4 * termLen t := by
    simp [memCompAll, memCompBody, dualNNF, nnfLen, termLen]; omega
  simp only [seqWidth_two, seqWidth_three, nnfLen, termLen, hlenId] at h1 h2 hbwdX ⊢
  omega

/-- Bounded side-context atomic `.mem` induction combinator (mirrors `D4Geometry221ClausesRW.certMemIndSide`
    with modular O(1)-RAM sub-lemmas and an explicit closed-form algebraic `rwLen` upper bound!). -/
def certMemIndSideBound {side : List NNFForm} (x : Nat) (t : Term)
    (hside : noShadowSeq side)
    (hx_side : ∀ q ∈ side, x ∉ freeVarsNNF q)
    (h1_side : ∀ q ∈ side, 1 ∉ freeSetVarsNNF q)
    (pBase : CertRW (.mem (substTerm x .zero t) 0 :: side))
    (pStep : CertRW (.nmem t 0 :: .mem (substTerm x (.succ (.var x)) t) 0 :: side)) :
    CertRW (.all x (.mem t 0) :: side) :=
  let φd : NNFForm := dualNNF (memCompAll x t)
  have hsideΦ : noShadowSeq (φd :: side) := noShadowSeq_cons_of rfl hside
  have hx_not_sideΦ : ∀ q ∈ (φd :: side), x ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_cons] at hq
    rcases hq with rfl | hs
    · simp [φd, memCompAll, dualNNF, freeVarsNNF]
    · exact hx_side q hs
  let pU0 := certMemIndBase x t hside pBase
  let pUStep := certIndStepPack x hsideΦ hx_not_sideΦ (certMemIndStepRaw x t hside pStep)
  let pUAll := certIndV1Core x hsideΦ pU0 pUStep
  let pAlmost := certMemIndTransfer x t hside pUAll
  certIndCloseSet1 (memCompAll x t) (.all x (.mem t 0)) rfl rfl rfl hside
    (by simp [memCompAll, memCompBody, dualNNF, substSetNNF])
    (by simp [memCompAll, memCompBody, dualNNF, freeForSetNNF])
    (by simp [freeSetVarsNNF]) h1_side (certMemCompL x t) pAlmost

theorem certMemIndSideBound_rwLen_le {side : List NNFForm} (x : Nat) (t : Term)
    (hside : noShadowSeq side)
    (hx_side : ∀ q ∈ side, x ∉ freeVarsNNF q)
    (h1_side : ∀ q ∈ side, 1 ∉ freeSetVarsNNF q)
    (pBase : CertRW (.mem (substTerm x .zero t) 0 :: side))
    (pStep : CertRW (.nmem t 0 :: .mem (substTerm x (.succ (.var x)) t) 0 :: side)) :
    rwLen (certMemIndSideBound x t hside hx_side h1_side pBase pStep).1 ≤
      rwLen pBase.1 + rwLen pStep.1 + 16000 + 22 * seqWidth side + 1600 * x +
        400 * termLen t + 60 * termLen (substTerm x .zero t) +
        60 * termLen (substTerm x (.succ (.var x)) t) := by
  unfold certMemIndSideBound; dsimp only
  refine Nat.le_trans (certIndCloseSet1_rwLen_le _ _ _ _ _ _ _ _ _ _ _ _) ?_
  have hxΦ : ∀ q ∈ (dualNNF (memCompAll x t) :: side), x ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_cons] at hq
    rcases hq with rfl | hs
    · simp [memCompAll, dualNNF, freeVarsNNF]
    · exact hx_side q hs
  let pUStep := certIndStepPack x (noShadowSeq_cons_of rfl hside) hxΦ (certMemIndStepRaw x t hside pStep)
  let pUAll := certIndV1Core x (noShadowSeq_cons_of rfl hside) (certMemIndBase x t hside pBase) pUStep
  have htr := certMemIndTransfer_rwLen_le x t hside pUAll
  have hcore := certIndV1Core_rwLen_le x (noShadowSeq_cons_of rfl hside) (certMemIndBase x t hside pBase) pUStep
  have hpack := certIndStepPack_rwLen_le x (noShadowSeq_cons_of rfl hside) hxΦ (certMemIndStepRaw x t hside pStep)
  have hbase := certMemIndBase_rwLen_le x t hside pBase
  have hstep := certMemIndStepRaw_rwLen_le x t hside pStep
  have hcomp := certMemCompL_rwLen_le x t
  have hswΦ := seqWidth_cons_le (dualNNF (memCompAll x t)) side
  have hlen_ex : nnfLen (memCompAll x t) ≤ 40 + 4 * x + 4 * termLen t := by
    simp [memCompAll, memCompBody, nnfLen, termLen]; omega
  have hlen_phi : nnfLen (dualNNF (memCompAll x t)) ≤ 40 + 4 * x + 4 * termLen t := by
    simp [memCompAll, memCompBody, dualNNF, nnfLen, termLen]; omega
  simp only [nnfLen] at htr hcore hpack hbase hstep hcomp hswΦ ⊢
  dsimp only [pUAll, pUStep] at htr hcore
  omega

/-! #### Existential Side-Context Induction Combinator (`certExIndSide`) for `h27, h50, h63, h99, h131` -/

/-- ACA0 comprehension body for `∃ z, t ∈ V_0` in set variable `1`. -/
def exCompBody (x z : Nat) (t : Term) : NNFForm :=
  .and (.or (.all z (.nmem t 0)) (.mem (.var x) 1))
       (.or (.nmem (.var x) 1) (.ex z (.mem t 0)))

def exCompAll (x z : Nat) (t : Term) : NNFForm :=
  .all x (exCompBody x z t)

theorem exComp_noShadowing {x z : Nat} (hne : z ≠ x) (t : Term) :
    noShadowingNNF [] [] (.exSet 1 (exCompAll x z t)) = true := by
  simp [exCompAll, exCompBody, noShadowingNNF, hne]

/-- Single-step ACA0 comprehension axiom for `matrix := ∃ z, t ∈ V_0` (`U = 1`). -/
def certExComp (x z : Nat) (t : Term) (hne : z ≠ x) :
    CertRW [.exSet 1 (exCompAll x z t)] :=
  ⟨.ca [] x (.ex z (.mem t 0)) 1 rfl (by simp [allSetVars]),
   by simp only [checkDomain]; exact noShadowSeq_singleton (exComp_noShadowing hne t)⟩

private theorem certExComp_rwLen_le (x z : Nat) (t : Term) (hne : z ≠ x) :
    rwLen (certExComp x z t hne).1 ≤ 140 + 20 * x + 20 * z + 12 * termLen t := by
  unfold certExComp
  simp only [rwLen, strLen_CA, seqWidth_nil, seqWidth_one, groupWidth_three, compForm, nnf,
    asciiLen, nnfLen, termLen]
  omega

/-- Forward existential comprehension: `⊢ ∀ z (t[x:=u] ∉ V_0), u ∈ V_1, dual(exCompAll x z t)`. -/
private def certExCompFwd (x z : Nat) (t u : Term) (hne : z ≠ x) (hz_u : z ∉ termVars u) :
    CertRW [.all z (.nmem (substTerm x u t) 0), .mem u 1, dualNNF (exCompAll x z t)] :=
  let φd := dualNNF (exCompAll x z t)
  have hnsΦ : noShadowingNNF [] [] φd = true := by
    have h := noShadowing_dual (exComp_noShadowing hne t)
    simpa [φd, dualNNF, noShadowingNNF] using h
  let tu := substTerm x u t
  -- Build `[∃ z (tu ∈ V_0), tu ∉ V_0, u ∈ V_1]`
  let p0 : CertRW [substNNF z (.var z) (.mem tu 0), .nmem tu 0, .mem u 1] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
        (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem tu 0) rfl))
  let pExA : CertRW [.ex z (.mem tu 0), .nmem tu 0, .mem u 1] :=
    certExNumStep z (.mem tu 0) (.var z) rfl rfl (noShadowSeq_pair rfl rfl) p0
  let pU : CertRW [.nmem u 1, .nmem tu 0, .mem u 1] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem u 1) rfl)
  let pAnd := certAndIntro rfl rfl (noShadowSeq_pair rfl rfl) pExA pU
  have hneB : (z == x) = false := beq_false_of_ne hne
  have hfree : freeForTermNNF x u (dualNNF (exCompBody x z t)) = true := by
    simp [exCompBody, dualNNF, freeForTermNNF, hneB, hz_u]
  have hsub : substNNF x u (dualNNF (exCompBody x z t)) =
      .or (.and (.ex z (.mem tu 0)) (.nmem u 1))
          (.and (.mem u 1) (.all z (.nmem tu 0))) := by
    change substNNF x u (.or (.and (.ex z (.mem t 0)) (.nmem (.var x) 1))
                             (.and (.mem (.var x) 1) (.all z (.nmem t 0)))) = _
    simp [substNNF, substTerm, hneB, tu]
  let pEx := certExNumStep x (dualNNF (exCompBody x z t)) u hnsΦ hfree (noShadowSeq_pair rfl rfl)
    (certCast (by rw [hsub])
      (certOrIntroLeft (.and (.ex z (.mem tu 0)) (.nmem u 1))
                       (.and (.mem u 1) (.all z (.nmem tu 0))) rfl rfl
        (noShadowSeq_pair rfl rfl) pAnd))
  let pSwap : CertRW [substNNF z (.var z) (.nmem tu 0), .mem u 1, φd] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
        rcases hf with rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
        (noShadowSeq_triple rfl rfl hnsΦ) pEx)
  have hz_side : ∀ q ∈ [.mem u 1, φd], z ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hz_u
    · simp [φd, exCompAll, exCompBody, dualNNF, freeVarsNNF, termVars]
  certAllNumStep z (.nmem tu 0) z rfl rfl hz_side (by simp [freeVarsNNF])
    (noShadowSeq_pair rfl hnsΦ) pSwap

private theorem certExCompFwd_rwLen_le (x z : Nat) (t u : Term) (hne : z ≠ x) (hz_u : z ∉ termVars u) :
    rwLen (certExCompFwd x z t u hne hz_u).1 ≤ 520 + 48 * x + 48 * z + 32 * termLen t +
      40 * termLen u + 52 * termLen (substTerm x u t) := by
  unfold certExCompFwd
  dsimp only
  rw [certAllNumStep_rwLen, certCast_rwLen, certWk_rwLen, certExNumStep_rwLen, certCast_rwLen,
      certOrIntroLeft_rwLen, certAndIntro_rwLen, certExNumStep_rwLen, certCast_rwLen,
      certWk_rwLen, certWk_rwLen]
  have h1 := certLitTaut_rwLen_le (.mem (substTerm x u t) 0) rfl
  have h2 := certLitTaut_rwLen_le (.mem u 1) rfl
  simp only [exCompAll, exCompBody, dualNNF, seqWidth_two, seqWidth_three, nnfLen, termLen] at h1 h2 ⊢
  omega

/-- Backward existential comprehension: `⊢ u ∉ V_1, ∃ z (t[x:=u] ∈ V_0), dual(exCompAll x z t)`. -/
private def certExCompBwd (x z : Nat) (t u : Term) (hne : z ≠ x) (hz_u : z ∉ termVars u) :
    CertRW [.nmem u 1, .ex z (.mem (substTerm x u t) 0), dualNNF (exCompAll x z t)] :=
  let φd := dualNNF (exCompAll x z t)
  have hnsΦ : noShadowingNNF [] [] φd = true := by
    have h := noShadowing_dual (exComp_noShadowing hne t)
    simpa [φd, dualNNF, noShadowingNNF] using h
  let tu := substTerm x u t
  let pU : CertRW [.mem u 1, .nmem u 1, .ex z (.mem tu 0)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem u 1) rfl)
  let pA : CertRW [.all z (.nmem tu 0), .nmem u 1, .ex z (.mem tu 0)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl rfl rfl) (certExMemTaut z tu)
  let pAnd := certAndIntro rfl rfl (noShadowSeq_pair rfl rfl) pU pA
  have hneB : (z == x) = false := beq_false_of_ne hne
  have hfree : freeForTermNNF x u (dualNNF (exCompBody x z t)) = true := by
    simp [exCompBody, dualNNF, freeForTermNNF, hneB, hz_u]
  have hsub : substNNF x u (dualNNF (exCompBody x z t)) =
      .or (.and (.ex z (.mem tu 0)) (.nmem u 1))
          (.and (.mem u 1) (.all z (.nmem tu 0))) := by
    change substNNF x u (.or (.and (.ex z (.mem t 0)) (.nmem (.var x) 1))
                             (.and (.mem (.var x) 1) (.all z (.nmem t 0)))) = _
    simp [substNNF, substTerm, hneB, tu]
  let pEx := certExNumStep x (dualNNF (exCompBody x z t)) u hnsΦ hfree (noShadowSeq_pair rfl rfl)
    (certCast (by rw [hsub])
      (certOrIntroRight (.and (.ex z (.mem tu 0)) (.nmem u 1))
                        (.and (.mem u 1) (.all z (.nmem tu 0))) rfl rfl
        (noShadowSeq_pair rfl rfl) pAnd))
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl))
    (noShadowSeq_triple rfl rfl hnsΦ) pEx

private theorem certExCompBwd_rwLen_le (x z : Nat) (t u : Term) (hne : z ≠ x) (hz_u : z ∉ termVars u) :
    rwLen (certExCompBwd x z t u hne hz_u).1 ≤ 480 + 40 * x + 40 * z + 24 * termLen t +
      32 * termLen u + 44 * termLen (substTerm x u t) := by
  unfold certExCompBwd
  dsimp only
  rw [certWk_rwLen, certExNumStep_rwLen, certCast_rwLen, certOrIntroRight_rwLen, certAndIntro_rwLen,
      certWk_rwLen, certWk_rwLen]
  have h1 := certExMemTaut_rwLen_le z (substTerm x u t)
  have h2 := certLitTaut_rwLen_le (.mem u 1) rfl
  simp only [exCompBody, dualNNF, seqWidth_two, seqWidth_three, nnfLen, termLen] at h1 h2 ⊢
  omega

private def certExIndBase {side : List NNFForm} (x z : Nat) (t : Term) (hne : z ≠ x)
    (hside : noShadowSeq side)
    (pBase : CertRW (.ex z (.mem (substTerm x .zero t) 0) :: side)) :
    CertRW (.mem .zero 1 :: dualNNF (exCompAll x z t) :: side) :=
  let φd : NNFForm := dualNNF (exCompAll x z t)
  have hnsΦ : noShadowingNNF [] [] φd = true := by
    have h := noShadowing_dual (exComp_noShadowing hne t)
    simpa [φd, dualNNF, noShadowingNNF] using h
  have hsideΦ : noShadowSeq (φd :: side) := noShadowSeq_cons_of hnsΦ hside
  let pFwd0 : CertRW (.all z (.nmem (substTerm x .zero t) 0) :: .mem .zero 1 :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp [φd])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))
      (certExCompFwd x z t .zero hne (by simp [termVars]))
  let pBaseW := certWkPush2 rfl rfl hsideΦ (certWkPush2 rfl hnsΦ hside pBase)
  certCut (.ex z (.mem (substTerm x .zero t) 0)) (noShadowSeq_cons_of rfl hsideΦ) pBaseW pFwd0

private theorem certExIndBase_rwLen_le {side : List NNFForm} (x z : Nat) (t : Term) (hne : z ≠ x)
    (hside : noShadowSeq side)
    (pBase : CertRW (.ex z (.mem (substTerm x .zero t) 0) :: side)) :
    rwLen (certExIndBase x z t hne hside pBase).1 ≤
      rwLen pBase.1 + 800 + 2 * seqWidth side + 70 * x + 70 * z + 50 * termLen t +
        60 * termLen (substTerm x .zero t) := by
  unfold certExIndBase; dsimp only
  have hfwd0 := certExCompFwd_rwLen_le x z t .zero hne (by simp [termVars])
  simp only [certCut_rwLen, certWkPush2, certWk_rwLen, dualNNF]
  have h1 := seqWidth_cons_le (dualNNF (exCompAll x z t)) side
  have h2 := seqWidth_cons_le (.mem .zero 1) (dualNNF (exCompAll x z t) :: side)
  have hphi : nnfLen (dualNNF (exCompAll x z t)) ≤ 60 + 4 * x + 6 * z + 4 * termLen t := by
    simp [exCompAll, exCompBody, dualNNF, nnfLen, termLen]; omega
  simp only [nnfLen, termLen] at h1 h2 hfwd0 ⊢
  omega

private def certExIndStepRaw {side : List NNFForm} (x z : Nat) (t : Term) (hne : z ≠ x)
    (hside : noShadowSeq side) (hz_side : ∀ q ∈ side, z ∉ freeVarsNNF q)
    (pStep : CertRW (.nmem t 0 :: .ex z (.mem (substTerm x (.succ (.var x)) t) 0) :: side)) :
    CertRW (.nmem (.var x) 1 :: .mem (.succ (.var x)) 1 :: dualNNF (exCompAll x z t) :: side) :=
  let φd : NNFForm := dualNNF (exCompAll x z t)
  have hnsΦ : noShadowingNNF [] [] φd = true := by
    have h := noShadowing_dual (exComp_noShadowing hne t)
    simpa [φd, dualNNF, noShadowingNNF] using h
  let ts := substTerm x (.succ (.var x)) t
  have hsideΦ : noShadowSeq (φd :: side) := noShadowSeq_cons_of hnsΦ hside
  have hz_x : z ∉ termVars (.var x) := by simp [termVars]; exact hne
  have hz_sx : z ∉ termVars (.succ (.var x)) := by simp [termVars]; exact hne
  have hz_stepSide : ∀ q ∈ (.ex z (.mem ts 0) :: side), z ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_cons] at hq
    rcases hq with rfl | hs
    · simp [freeVarsNNF]
    · exact hz_side q hs
  let pStepAll : CertRW (.all z (.nmem t 0) :: .ex z (.mem ts 0) :: side) :=
    certAllNumStep z (.nmem t 0) z rfl rfl hz_stepSide (by simp [freeVarsNNF])
      (noShadowSeq_cons_of rfl hside) (certCast (by rw [substNNF_self]) pStep)
  have hsub_id : substTerm x (.var x) t = t := substTerm_self x t
  let pBwdX_raw : CertRW [.nmem (.var x) 1, .ex z (.mem t 0), φd] :=
    certCast (by simp only [φd, hsub_id]) (certExCompBwd x z t (.var x) hne hz_x)
  let pBwdXW : CertRW (.ex z (.mem t 0) :: .ex z (.mem ts 0) :: .nmem (.var x) 1 :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))) pBwdX_raw
  let pStepW : CertRW (.all z (.nmem t 0) :: .ex z (.mem ts 0) :: .nmem (.var x) 1 :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hs))))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))) pStepAll
  let pMid := certCut (.ex z (.mem t 0))
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pBwdXW pStepW
  let pFwdS : CertRW (.all z (.nmem ts 0) :: .nmem (.var x) 1 :: .mem (.succ (.var x)) 1 :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp [φd, ts])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)))
      (certExCompFwd x z t (.succ (.var x)) hne hz_sx)
  let pMidW : CertRW (.ex z (.mem ts 0) :: .nmem (.var x) 1 :: .mem (.succ (.var x)) 1 :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hs))))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))) pMid
  certCut (.ex z (.mem ts 0)) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pMidW pFwdS

private theorem certExIndStepRaw_rwLen_le {side : List NNFForm} (x z : Nat) (t : Term) (hne : z ≠ x)
    (hside : noShadowSeq side) (hz_side : ∀ q ∈ side, z ∉ freeVarsNNF q)
    (pStep : CertRW (.nmem t 0 :: .ex z (.mem (substTerm x (.succ (.var x)) t) 0) :: side)) :
    rwLen (certExIndStepRaw x z t hne hside hz_side pStep).1 ≤
      rwLen pStep.1 + 1600 + 6 * seqWidth side + 200 * x + 160 * z + 140 * termLen t +
        70 * termLen (substTerm x (.succ (.var x)) t) := by
  unfold certExIndStepRaw; dsimp only
  have hfwdS := certExCompFwd_rwLen_le x z t (.succ (.var x)) hne (by simp [termVars]; exact hne)
  have hbwdX := certExCompBwd_rwLen_le x z t (.var x) hne (by simp [termVars]; exact hne)
  have hlenId : termLen (substTerm x (.var x) t) = termLen t := congrArg termLen (substTerm_self x t)
  simp only [certCut_rwLen, certAllNumStep_rwLen, certWk_rwLen, certCast_rwLen, dualNNF]
  have h0 := seqWidth_cons_le (.ex z (.mem (substTerm x (.succ (.var x)) t) 0)) side
  have h0b := seqWidth_cons_le (.all z (.nmem t 0)) (.ex z (.mem (substTerm x (.succ (.var x)) t) 0) :: side)
  have h1 := seqWidth_cons_le (dualNNF (exCompAll x z t)) side
  have h2 := seqWidth_cons_le (.nmem (.var x) 1) (dualNNF (exCompAll x z t) :: side)
  have h3 := seqWidth_cons_le (.ex z (.mem (substTerm x (.succ (.var x)) t) 0))
    (.nmem (.var x) 1 :: dualNNF (exCompAll x z t) :: side)
  have h4 := seqWidth_cons_le (.mem (.succ (.var x)) 1) (dualNNF (exCompAll x z t) :: side)
  have h5 := seqWidth_cons_le (.nmem (.var x) 1) (.mem (.succ (.var x)) 1 :: dualNNF (exCompAll x z t) :: side)
  have hphi : nnfLen (dualNNF (exCompAll x z t)) ≤ 60 + 4 * x + 6 * z + 4 * termLen t := by
    simp [exCompAll, exCompBody, dualNNF, nnfLen, termLen]; omega
  simp only [nnfLen, termLen, hlenId] at h0 h0b h1 h2 h3 h4 h5 hfwdS hbwdX ⊢
  omega

private def certExIndTransfer {side : List NNFForm} (x z : Nat) (t : Term) (hne : z ≠ x)
    (hside : noShadowSeq side)
    (pUAll : CertRW (.all x (.mem (.var x) 1) :: dualNNF (exCompAll x z t) :: side)) :
    CertRW (.all x (.ex z (.mem t 0)) :: dualNNF (exCompAll x z t) :: side) :=
  let φd : NNFForm := dualNNF (exCompAll x z t)
  have hnsΦ : noShadowingNNF [] [] φd = true := by
    have h := noShadowing_dual (exComp_noShadowing hne t)
    simpa [φd, dualNNF, noShadowingNNF] using h
  have hnsGoal : noShadowingNNF [] [] (.all x (.ex z (.mem t 0))) = true := by
    simp [noShadowingNNF, hne]
  have hsideΦ : noShadowSeq (φd :: side) := noShadowSeq_cons_of hnsΦ hside
  have hz_x : z ∉ termVars (.var x) := by simp [termVars]; exact hne
  have hsub_id : substTerm x (.var x) t = t := substTerm_self x t
  let pBwdX_raw : CertRW [.nmem (.var x) 1, .ex z (.mem t 0), φd] :=
    certCast (by simp only [φd, hsub_id]) (certExCompBwd x z t (.var x) hne hz_x)
  let pExU := certExNumStep x (.nmem (.var x) 1) (.var x) rfl rfl (noShadowSeq_pair rfl hnsΦ)
    (certCast (by rw [substNNF_self]) pBwdX_raw)
  have hx_not_s2 : ∀ q ∈ [.ex x (.nmem (.var x) 1), φd], x ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp [freeVarsNNF]
    · simp [φd, exCompAll, exCompBody, dualNNF, freeVarsNNF]
  let pTrans := certAllNumStep x (.ex z (.mem t 0)) x hnsGoal
    (freeForTermNNF_self x _) hx_not_s2 (by simp [freeVarsNNF])
    (noShadowSeq_pair rfl hnsΦ)
    (certCast (by rw [substNNF_self]) (certWkSwap2 rfl rfl (noShadowSeq_singleton hnsΦ) pExU))
  let pTransW : CertRW (.ex x (.nmem (.var x) 1) :: .all x (.ex z (.mem t 0)) :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hnsGoal hsideΦ)) pTrans
  certCut (.all x (.mem (.var x) 1)) (noShadowSeq_cons_of hnsGoal hsideΦ)
    (certWkPush2 rfl hnsGoal hsideΦ pUAll) pTransW

private theorem certExIndTransfer_rwLen_le {side : List NNFForm} (x z : Nat) (t : Term) (hne : z ≠ x)
    (hside : noShadowSeq side)
    (pUAll : CertRW (.all x (.mem (.var x) 1) :: dualNNF (exCompAll x z t) :: side)) :
    rwLen (certExIndTransfer x z t hne hside pUAll).1 ≤
      rwLen pUAll.1 + 1200 + 2 * seqWidth side + 140 * x + 120 * z + 140 * termLen t := by
  unfold certExIndTransfer; dsimp only
  have hbwdX := certExCompBwd_rwLen_le x z t (.var x) hne (by simp [termVars]; exact hne)
  have hlenId : termLen (substTerm x (.var x) t) = termLen t := congrArg termLen (substTerm_self x t)
  simp only [certCut_rwLen, certWkPush2, certWkSwap2, certWk_rwLen, certAllNumStep_rwLen,
    certExNumStep_rwLen, certCast_rwLen, dualNNF]
  have h1 := seqWidth_cons_le (dualNNF (exCompAll x z t)) side
  have h2 := seqWidth_cons_le (.all x (.ex z (.mem t 0))) (dualNNF (exCompAll x z t) :: side)
  have hphi : nnfLen (dualNNF (exCompAll x z t)) ≤ 60 + 4 * x + 6 * z + 4 * termLen t := by
    simp [exCompAll, exCompBody, dualNNF, nnfLen, termLen]; omega
  simp only [seqWidth_two, seqWidth_three, nnfLen, termLen, hlenId] at h1 h2 hbwdX ⊢
  omega

/-- **Side-Context Existential Induction Combinator (`certExIndSide`)**:
    Genuine ACA0 induction for primitive-recursive graph totality `∀ x, ∃ z, t(x, z) ∈ V_0`
    (powers `h27`, `h50`, `h63`, `h99`, `h131` in `D4GeometryRead706`!), with modular O(1)-RAM
    sub-lemmas and explicit closed-form algebraic `rwLen` bound! -/
def certExIndSide {side : List NNFForm} (x z : Nat) (t : Term) (hne : z ≠ x)
    (hside : noShadowSeq side)
    (hx_side : ∀ q ∈ side, x ∉ freeVarsNNF q)
    (hz_side : ∀ q ∈ side, z ∉ freeVarsNNF q)
    (h1_side : ∀ q ∈ side, 1 ∉ freeSetVarsNNF q)
    (pBase : CertRW (.ex z (.mem (substTerm x .zero t) 0) :: side))
    (pStep : CertRW (.nmem t 0 :: .ex z (.mem (substTerm x (.succ (.var x)) t) 0) :: side)) :
    CertRW (.all x (.ex z (.mem t 0)) :: side) :=
  let φd : NNFForm := dualNNF (exCompAll x z t)
  have hnsΦ : noShadowingNNF [] [] φd = true := by
    have h := noShadowing_dual (exComp_noShadowing hne t)
    simpa [φd, dualNNF, noShadowingNNF] using h
  have hnsGoal : noShadowingNNF [] [] (.all x (.ex z (.mem t 0))) = true := by
    simp [noShadowingNNF, hne]
  have hsideΦ : noShadowSeq (φd :: side) := noShadowSeq_cons_of hnsΦ hside
  have hx_not_sideΦ : ∀ q ∈ (φd :: side), x ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_cons] at hq
    rcases hq with rfl | hs
    · simp [φd, exCompAll, exCompBody, dualNNF, freeVarsNNF]
    · exact hx_side q hs
  let pU0 := certExIndBase x z t hne hside pBase
  let pUStep := certIndStepPack x hsideΦ hx_not_sideΦ (certExIndStepRaw x z t hne hside hz_side pStep)
  let pUAll := certIndV1Core x hsideΦ pU0 pUStep
  let pAlmost := certExIndTransfer x z t hne hside pUAll
  certIndCloseSet1 (exCompAll x z t) (.all x (.ex z (.mem t 0)))
    (exComp_noShadowing hne t) hnsΦ hnsGoal hside
    (by simp [exCompAll, exCompBody, dualNNF, substSetNNF])
    (by simp [exCompAll, exCompBody, dualNNF, freeForSetNNF])
    (by simp [freeSetVarsNNF]) h1_side (certExComp x z t hne) pAlmost

theorem certExIndSide_rwLen_le {side : List NNFForm} (x z : Nat) (t : Term) (hne : z ≠ x)
    (hside : noShadowSeq side)
    (hx_side : ∀ q ∈ side, x ∉ freeVarsNNF q)
    (hz_side : ∀ q ∈ side, z ∉ freeVarsNNF q)
    (h1_side : ∀ q ∈ side, 1 ∉ freeSetVarsNNF q)
    (pBase : CertRW (.ex z (.mem (substTerm x .zero t) 0) :: side))
    (pStep : CertRW (.nmem t 0 :: .ex z (.mem (substTerm x (.succ (.var x)) t) 0) :: side)) :
    rwLen (certExIndSide x z t hne hside hx_side hz_side h1_side pBase pStep).1 ≤
      rwLen pBase.1 + rwLen pStep.1 + 20000 + 24 * seqWidth side + 1700 * x + 500 * z +
        450 * termLen t + 80 * termLen (substTerm x .zero t) +
        80 * termLen (substTerm x (.succ (.var x)) t) := by
  unfold certExIndSide; dsimp only
  refine Nat.le_trans (certIndCloseSet1_rwLen_le _ _ _ _ _ _ _ _ _ _ _ _) ?_
  have hnsΦ : noShadowingNNF [] [] (dualNNF (exCompAll x z t)) = true := by
    have h := noShadowing_dual (exComp_noShadowing hne t)
    simpa [dualNNF, noShadowingNNF] using h
  have hsideΦ : noShadowSeq (dualNNF (exCompAll x z t) :: side) := noShadowSeq_cons_of hnsΦ hside
  have hxΦ : ∀ q ∈ (dualNNF (exCompAll x z t) :: side), x ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_cons] at hq
    rcases hq with rfl | hs
    · simp [exCompAll, exCompBody, dualNNF, freeVarsNNF]
    · exact hx_side q hs
  let pUStep := certIndStepPack x hsideΦ hxΦ (certExIndStepRaw x z t hne hside hz_side pStep)
  let pUAll := certIndV1Core x hsideΦ (certExIndBase x z t hne hside pBase) pUStep
  have htr := certExIndTransfer_rwLen_le x z t hne hside pUAll
  have hcore := certIndV1Core_rwLen_le x hsideΦ (certExIndBase x z t hne hside pBase) pUStep
  have hpack := certIndStepPack_rwLen_le x hsideΦ hxΦ (certExIndStepRaw x z t hne hside hz_side pStep)
  have hbase := certExIndBase_rwLen_le x z t hne hside pBase
  have hstep := certExIndStepRaw_rwLen_le x z t hne hside hz_side pStep
  have hcomp := certExComp_rwLen_le x z t hne
  have hswΦ := seqWidth_cons_le (dualNNF (exCompAll x z t)) side
  have hlen_ex : nnfLen (exCompAll x z t) ≤ 60 + 4 * x + 6 * z + 4 * termLen t := by
    simp [exCompAll, exCompBody, nnfLen, termLen]; omega
  have hlen_phi : nnfLen (dualNNF (exCompAll x z t)) ≤ 60 + 4 * x + 6 * z + 4 * termLen t := by
    simp [exCompAll, exCompBody, dualNNF, nnfLen, termLen]; omega
  simp only [nnfLen] at htr hcore hpack hbase hstep hcomp hswΦ ⊢
  dsimp only [pUAll, pUStep] at htr hcore
  omega

/-! ## Part 2: Exact 51-Clause W1 Bank (`w1Clauses51`) & All 44 W1 Arithmetic Graph Theorems -/

/-! ### Part 2.1: Reusable `W1ClauseOK` Bundle & Exact 51 Clauses Matching `D4FiniteHorizonLiteral` -/

private structure W1ClauseOK (c : NNFForm) : Prop where
  ns : noShadowingNNF [] [] c = true
  closed : ∀ x, x ∉ freeVarsNNF c
  noSet1 : 1 ∉ freeSetVarsNNF c
  lenLe : nnfLen c ≤ 4000

private theorem w1OK_c0 {m : Nat} {u : Term} (hm : m ≤ 6) (hu : varsLt m u)
    (hlen : termLen u ≤ 3800) : W1ClauseOK (clause0 m (.mem u 0)) where
  ns := noShadowing_allN_of_qf m (.mem u 0) (fun _ _ => rfl)
  closed := closed_allN (fun v hv => hu v hv)
  noSet1 := noSet1_allN (by simp [freeSetVarsNNF])
  lenLe := by
    have h := nnfLen_allFrom_le 0 m (.mem u 0)
    have hm2 : m * (0 + m + 3) ≤ 54 := Nat.le_trans (Nat.mul_le_mul hm (show 0 + m + 3 ≤ 9 by omega)) (by decide)
    simp only [clause0, allN, nnfLen] at h ⊢
    omega

private theorem w1OK_c1 {m : Nat} {u0 uq : Term} (hm : m ≤ 6)
    (h0 : varsLt m u0) (hq : varsLt m uq) (hlen : termLen u0 + termLen uq ≤ 3800) :
    W1ClauseOK (clause1 m (.mem u0 0) (.mem uq 0)) where
  ns := noShadowing_allN_of_qf m _ (fun _ _ => rfl)
  closed := closed_allN (fun v hv => by
    simp only [dualNNF, freeVarsNNF, List.mem_append] at hv
    rcases hv with ha | hb; exact h0 v ha; exact hq v hb)
  noSet1 := noSet1_allN (by simp [dualNNF, freeSetVarsNNF])
  lenLe := by
    have h := nnfLen_allFrom_le 0 m (.or (dualNNF (.mem u0 0)) (.mem uq 0))
    have hm2 : m * (0 + m + 3) ≤ 54 := Nat.le_trans (Nat.mul_le_mul hm (show 0 + m + 3 ≤ 9 by omega)) (by decide)
    simp only [clause1, allN, dualNNF, nnfLen] at h ⊢
    omega

private theorem w1OK_c2 {m : Nat} {u0 u1 uq : Term} (hm : m ≤ 6)
    (h0 : varsLt m u0) (h1 : varsLt m u1) (hq : varsLt m uq)
    (hlen : termLen u0 + termLen u1 + termLen uq ≤ 3800) :
    W1ClauseOK (clause2 m (.mem u0 0) (.mem u1 0) (.mem uq 0)) where
  ns := noShadowing_allN_of_qf m _ (fun _ _ => rfl)
  closed := closed_allN (fun v hv => by
    simp only [dualNNF, freeVarsNNF, List.mem_append] at hv
    rcases hv with (ha | hb) | hc
    · exact h0 v ha
    · exact h1 v hb
    · exact hq v hc)
  noSet1 := noSet1_allN (by simp [dualNNF, freeSetVarsNNF])
  lenLe := by
    have h := nnfLen_allFrom_le 0 m (.or (.or (dualNNF (.mem u0 0)) (dualNNF (.mem u1 0))) (.mem uq 0))
    have hm2 : m * (0 + m + 3) ≤ 54 := Nat.le_trans (Nat.mul_le_mul hm (show 0 + m + 3 ≤ 9 by omega)) (by decide)
    simp only [clause2, allN, dualNNF, nnfLen] at h ⊢
    omega

private theorem w1OK_c3 {m : Nat} {u0 u1 u2 uq : Term} (hm : m ≤ 6)
    (h0 : varsLt m u0) (h1 : varsLt m u1) (h2 : varsLt m u2) (hq : varsLt m uq)
    (hlen : termLen u0 + termLen u1 + termLen u2 + termLen uq ≤ 3800) :
    W1ClauseOK (clause3 m (.mem u0 0) (.mem u1 0) (.mem u2 0) (.mem uq 0)) where
  ns := noShadowing_allN_of_qf m _ (fun _ _ => rfl)
  closed := closed_allN (fun v hv => by
    simp only [dualNNF, freeVarsNNF, List.mem_append] at hv
    rcases hv with (ha | hb | hc) | hd
    · exact h0 v ha
    · exact h1 v hb
    · exact h2 v hc
    · exact hq v hd)
  noSet1 := noSet1_allN (by simp [dualNNF, freeSetVarsNNF])
  lenLe := by
    have h := nnfLen_allFrom_le 0 m
      (.or (.or (dualNNF (.mem u0 0)) (.or (dualNNF (.mem u1 0)) (dualNNF (.mem u2 0)))) (.mem uq 0))
    have hm2 : m * (0 + m + 3) ≤ 54 := Nat.le_trans (Nat.mul_le_mul hm (show 0 + m + 3 ≤ 9 by omega)) (by decide)
    simp only [clause3, allN, dualNNF, nnfLen] at h ⊢
    omega

/-! #### Exact 51 W1 Bank Clauses (Matching `D4FiniteHorizonLiteral.clauses[i]` Verbatim!) -/

def w1c_0 : NNFForm := clause0 0 (gAtom0 105 .zero)
def w1c_1 : NNFForm := clause1 1 (gAtom0 105 (.var 0)) (gAtom1 27 .zero (.var 0))
def w1c_2 : NNFForm := clause0 2 (gAtom2 60 (.var 0) (.var 1) (.var 0))
def w1c_3 : NNFForm :=
  clause2 3 (gAtom1 27 (.var 0) (.var 1)) (gAtom2 60 (.var 0) (.var 1) (.var 2))
    (gAtom1 27 (.succ (.var 0)) (.var 2))
def w1c_4 : NNFForm := clause0 1 (gAtom1 15 (.var 0) (.var 0))
def w1c_5 : NNFForm := clause1 2 (gAtom1 15 (.var 0) (.var 1)) (gAtom2 63 (.var 0) .zero (.var 1))
def w1c_6 : NNFForm := clause0 3 (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 2))
def w1c_7 : NNFForm :=
  clause2 5 (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 3)) (gAtom1 27 (.var 3) (.var 4))
    (gAtom3 70 (.var 0) (.var 1) (.var 2) (.var 4))
def w1c_8 : NNFForm :=
  clause2 4 (gAtom2 63 (.var 0) (.var 1) (.var 2)) (gAtom3 70 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom2 63 (.var 0) (.succ (.var 1)) (.var 3))
def w1c_9 : NNFForm := clause0 1 (gAtom1 25 (.var 0) (.succ (.var 0)))
def w1c_10 : NNFForm :=
  clause2 2 (gAtom0 105 (.var 0)) (gAtom1 25 (.var 0) (.var 1)) (gAtom0 16 (.var 1))
def w1c_11 : NNFForm := clause1 1 (gAtom0 16 (.var 0)) (gAtom1 50 .zero (.var 0))
def w1c_12 : NNFForm :=
  clause2 4 (gAtom2 63 (.var 0) (.var 1) (.var 2)) (gAtom1 50 (.var 2) (.var 3))
    (gAtom2 30 (.var 0) (.var 1) (.var 3))
def w1c_13 : NNFForm := clause1 2 (gAtom1 15 (.var 0) (.var 1)) (gAtom2 67 (.var 0) .zero (.var 1))
def w1c_14 : NNFForm :=
  clause2 5 (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 3)) (gAtom1 25 (.var 3) (.var 4))
    (gAtom3 71 (.var 0) (.var 1) (.var 2) (.var 4))
def w1c_15 : NNFForm :=
  clause2 4 (gAtom2 67 (.var 0) (.var 1) (.var 2)) (gAtom3 71 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom2 67 (.var 0) (.succ (.var 1)) (.var 3))
def w1c_16 : NNFForm := clause0 1 (gAtom1 28 (.var 0) .zero)
def w1c_17 : NNFForm := clause1 2 (gAtom1 28 (.var 0) (.var 1)) (gAtom2 157 (.var 0) .zero (.var 1))
def w1c_18 : NNFForm := clause0 3 (gAtom3 72 (.var 0) (.var 1) (.var 2) (.var 0))
def w1c_19 : NNFForm :=
  clause3 6 (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom3 72 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 67 (.var 3) (.var 4) (.var 5))
    (gAtom3 62 (.var 0) (.var 1) (.var 2) (.var 5))
def w1c_20 : NNFForm :=
  clause2 4 (gAtom2 157 (.var 0) (.var 1) (.var 2)) (gAtom3 62 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom2 157 (.var 0) (.succ (.var 1)) (.var 3))
def w1c_21 : NNFForm := clause0 2 (gAtom2 185 (.var 0) (.var 1) .zero)
def w1c_22 : NNFForm :=
  clause2 3 (gAtom1 50 (.var 0) (.var 1)) (gAtom2 185 (.var 0) (.var 1) (.var 2))
    (gAtom1 50 (.succ (.var 0)) (.var 2))
def w1c_23 : NNFForm := clause0 2 (gAtom2 69 (.var 0) (.var 1) (.var 1))
def w1c_24 : NNFForm :=
  clause3 5 (gAtom2 69 (.var 0) (.var 1) (.var 2))
    (gAtom2 60 (.var 0) (.var 1) (.var 3)) (gAtom2 63 (.var 2) (.var 3) (.var 4))
    (gAtom2 64 (.var 0) (.var 1) (.var 4))
def w1c_25 : NNFForm :=
  clause3 5 (gAtom2 63 (.var 0) (.var 1) (.var 2))
    (gAtom2 64 (.var 0) (.var 1) (.var 3)) (gAtom2 67 (.var 2) (.var 3) (.var 4))
    (gAtom2 65 (.var 0) (.var 1) (.var 4))
def w1c_26 : NNFForm :=
  clause2 4 (gAtom2 65 (.var 0) (.var 1) (.var 2)) (gAtom1 50 (.var 2) (.var 3))
    (gAtom2 66 (.var 0) (.var 1) (.var 3))
def w1c_29 : NNFForm :=
  clause2 3 (gAtom1 28 (.var 0) (.var 1)) (gAtom1 25 (.var 1) (.var 2))
    (gAtom1 98 (.var 0) (.var 2))
def w1c_30 : NNFForm := clause1 2 (gAtom1 98 (.var 0) (.var 1)) (gAtom2 99 (.var 0) .zero (.var 1))
def w1c_31 : NNFForm :=
  clause3 6 (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom3 72 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 157 (.var 3) (.var 4) (.var 5))
    (gAtom3 155 (.var 0) (.var 1) (.var 2) (.var 5))
def w1c_32 : NNFForm :=
  clause2 4 (gAtom2 99 (.var 0) (.var 1) (.var 2)) (gAtom3 155 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom2 99 (.var 0) (.succ (.var 1)) (.var 3))
def w1c_34 : NNFForm := clause1 2 (gAtom1 28 (.var 0) (.var 1)) (gAtom2 131 (.var 0) .zero (.var 1))
def w1c_35 : NNFForm :=
  clause2 3 (gAtom1 50 (.var 0) (.var 1)) (gAtom1 50 (.var 1) (.var 2))
    (gAtom1 17 (.var 0) (.var 2))
def w1c_36 : NNFForm :=
  clause2 5 (gAtom3 72 (.var 0) (.var 1) (.var 2) (.var 3)) (gAtom1 17 (.var 3) (.var 4))
    (gAtom3 18 (.var 0) (.var 1) (.var 2) (.var 4))
def w1c_37 : NNFForm :=
  clause3 6 (gAtom3 72 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom3 71 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 157 (.var 3) (.var 4) (.var 5))
    (gAtom3 154 (.var 0) (.var 1) (.var 2) (.var 5))
def w1c_38 : NNFForm := clause0 3 (gAtom3 73 (.var 0) (.var 1) (.var 2) (.var 1))
def w1c_39 : NNFForm :=
  clause2 5 (gAtom3 73 (.var 0) (.var 1) (.var 2) (.var 3)) (gAtom1 25 (.var 3) (.var 4))
    (gAtom3 68 (.var 0) (.var 1) (.var 2) (.var 4))
def w1c_40 : NNFForm :=
  clause3 6 (gAtom3 154 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom3 68 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 30 (.var 3) (.var 4) (.var 5))
    (gAtom3 33 (.var 0) (.var 1) (.var 2) (.var 5))
def w1c_41 : NNFForm :=
  clause3 6 (gAtom3 18 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom3 33 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 157 (.var 3) (.var 4) (.var 5))
    (gAtom3 132 (.var 0) (.var 1) (.var 2) (.var 5))
def w1c_42 : NNFForm :=
  clause3 6 (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom3 132 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 67 (.var 3) (.var 4) (.var 5))
    (gAtom3 111 (.var 0) (.var 1) (.var 2) (.var 5))
def w1c_43 : NNFForm :=
  clause2 4 (gAtom2 131 (.var 0) (.var 1) (.var 2)) (gAtom3 111 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom2 131 (.var 0) (.succ (.var 1)) (.var 3))
def w1c_44 : NNFForm :=
  clause3 5 (gAtom2 69 (.var 0) (.var 1) (.var 2))
    (gAtom2 60 (.var 0) (.var 1) (.var 3)) (gAtom2 131 (.var 2) (.var 3) (.var 4))
    (gAtom2 129 (.var 0) (.var 1) (.var 4))
def w1c_45 : NNFForm :=
  clause3 5 (gAtom2 69 (.var 0) (.var 1) (.var 2))
    (gAtom2 129 (.var 0) (.var 1) (.var 3)) (gAtom2 157 (.var 2) (.var 3) (.var 4))
    (gAtom2 128 (.var 0) (.var 1) (.var 4))
def w1c_46 : NNFForm :=
  clause3 5 (gAtom2 60 (.var 0) (.var 1) (.var 2))
    (gAtom2 128 (.var 0) (.var 1) (.var 3)) (gAtom2 63 (.var 2) (.var 3) (.var 4))
    (gAtom2 124 (.var 0) (.var 1) (.var 4))
def w1c_59 : NNFForm :=
  clause3 6 (gAtom3 18 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom3 73 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 157 (.var 3) (.var 4) (.var 5))
    (gAtom3 149 (.var 0) (.var 1) (.var 2) (.var 5))
def w1c_60 : NNFForm :=
  clause2 5 (gAtom3 72 (.var 0) (.var 1) (.var 2) (.var 3)) (gAtom1 50 (.var 3) (.var 4))
    (gAtom3 61 (.var 0) (.var 1) (.var 2) (.var 4))
def w1c_61 : NNFForm :=
  clause3 6 (gAtom3 61 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 157 (.var 3) (.var 4) (.var 5))
    (gAtom3 156 (.var 0) (.var 1) (.var 2) (.var 5))
def w1c_62 : NNFForm :=
  clause3 6 (gAtom3 149 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom3 156 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 67 (.var 3) (.var 4) (.var 5))
    (gAtom3 148 (.var 0) (.var 1) (.var 2) (.var 5))
def w1c_152 : NNFForm :=
  clause3 6 (gAtom3 73 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 99 (.var 3) (.var 4) (.var 5))
    (gAtom3 100 (.var 0) (.var 1) (.var 2) (.var 5))
def w1c_153 : NNFForm :=
  clause3 6 (gAtom3 72 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom3 100 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 129 (.var 3) (.var 4) (.var 5))
    (gAtom3 112 (.var 0) (.var 1) (.var 2) (.var 5))
def w1c_154 : NNFForm :=
  clause3 6 (gAtom3 112 (.var 0) (.var 1) (.var 2) (.var 3))
    (gAtom3 73 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 124 (.var 3) (.var 4) (.var 5))
    (gAtom3 115 (.var 0) (.var 1) (.var 2) (.var 5))

/-- Exact 51-clause W1 bank (`0..26, 29..32, 34..46, 59..62, 152..154`) in sorted index order. -/
def w1Clauses51 : List NNFForm :=
  [w1c_0, w1c_1, w1c_2, w1c_3, w1c_4, w1c_5, w1c_6, w1c_7, w1c_8, w1c_9,
   w1c_10, w1c_11, w1c_12, w1c_13, w1c_14, w1c_15, w1c_16, w1c_17, w1c_18, w1c_19,
   w1c_20, w1c_21, w1c_22, w1c_23, w1c_24, w1c_25, w1c_26, w1c_29, w1c_30, w1c_31,
   w1c_32, w1c_34, w1c_35, w1c_36, w1c_37, w1c_38, w1c_39, w1c_40, w1c_41, w1c_42,
   w1c_43, w1c_44, w1c_45, w1c_46, w1c_59, w1c_60, w1c_61, w1c_62, w1c_152, w1c_153, w1c_154]

theorem w1Clauses51_length : w1Clauses51.length = 51 := rfl

/-- Exact W1 side context `w1Side := w1Clauses51.map dualNNF` (51 dualized bank clauses). -/
def w1Side : List NNFForm := w1Clauses51.map dualNNF

private theorem w1Clauses51_allOK : ∀ c ∈ w1Clauses51, W1ClauseOK c := by
  have v0 : ∀ m, 0 < m → varsLt m (.var 0) := fun _ h => varsLt_var h
  have v1 : ∀ m, 1 < m → varsLt m (.var 1) := fun _ h => varsLt_var h
  have v2 : ∀ m, 2 < m → varsLt m (.var 2) := fun _ h => varsLt_var h
  have v3 : ∀ m, 3 < m → varsLt m (.var 3) := fun _ h => varsLt_var h
  have v4 : ∀ m, 4 < m → varsLt m (.var 4) := fun _ h => varsLt_var h
  have v5 : ∀ m, 5 < m → varsLt m (.var 5) := fun _ h => varsLt_var h
  intro c hc
  simp only [w1Clauses51, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w1OK_c0 (by omega) (varsLt_gTerm0 (varsLt_zero 0)) (by simp only [termLen_gTerm0, termLen]; omega)
  · exact w1OK_c1 (by omega) (varsLt_gTerm0 (v0 1 (by omega))) (varsLt_gTerm1 (varsLt_zero 1) (v0 1 (by omega))) (by simp only [termLen_gTerm0, termLen_gTerm1, termLen]; omega)
  · exact w1OK_c0 (by omega) (varsLt_gTerm2 (v0 2 (by omega)) (v1 2 (by omega)) (v0 2 (by omega))) (by simp only [termLen_gTerm2, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm1 (v0 3 (by omega)) (v1 3 (by omega))) (varsLt_gTerm2 (v0 3 (by omega)) (v1 3 (by omega)) (v2 3 (by omega))) (varsLt_gTerm1 (varsLt_succ (v0 3 (by omega))) (v2 3 (by omega))) (by simp only [termLen_gTerm1, termLen_gTerm2, termLen]; omega)
  · exact w1OK_c0 (by omega) (varsLt_gTerm1 (v0 1 (by omega)) (v0 1 (by omega))) (by simp only [termLen_gTerm1, termLen]; omega)
  · exact w1OK_c1 (by omega) (varsLt_gTerm1 (v0 2 (by omega)) (v1 2 (by omega))) (varsLt_gTerm2 (v0 2 (by omega)) (varsLt_zero 2) (v1 2 (by omega))) (by simp only [termLen_gTerm1, termLen_gTerm2, termLen]; omega)
  · exact w1OK_c0 (by omega) (varsLt_gTerm3 (v0 3 (by omega)) (v1 3 (by omega)) (v2 3 (by omega)) (v2 3 (by omega))) (by simp only [termLen_gTerm3, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm3 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega)) (v3 5 (by omega))) (varsLt_gTerm1 (v3 5 (by omega)) (v4 5 (by omega))) (varsLt_gTerm3 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega)) (v4 5 (by omega))) (by simp only [termLen_gTerm1, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm2 (v0 4 (by omega)) (v1 4 (by omega)) (v2 4 (by omega))) (varsLt_gTerm3 (v0 4 (by omega)) (v1 4 (by omega)) (v2 4 (by omega)) (v3 4 (by omega))) (varsLt_gTerm2 (v0 4 (by omega)) (varsLt_succ (v1 4 (by omega))) (v3 4 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c0 (by omega) (varsLt_gTerm1 (v0 1 (by omega)) (varsLt_succ (v0 1 (by omega)))) (by simp only [termLen_gTerm1, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm0 (v0 2 (by omega))) (varsLt_gTerm1 (v0 2 (by omega)) (v1 2 (by omega))) (varsLt_gTerm0 (v1 2 (by omega))) (by simp only [termLen_gTerm0, termLen_gTerm1, termLen]; omega)
  · exact w1OK_c1 (by omega) (varsLt_gTerm0 (v0 1 (by omega))) (varsLt_gTerm1 (varsLt_zero 1) (v0 1 (by omega))) (by simp only [termLen_gTerm0, termLen_gTerm1, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm2 (v0 4 (by omega)) (v1 4 (by omega)) (v2 4 (by omega))) (varsLt_gTerm1 (v2 4 (by omega)) (v3 4 (by omega))) (varsLt_gTerm2 (v0 4 (by omega)) (v1 4 (by omega)) (v3 4 (by omega))) (by simp only [termLen_gTerm1, termLen_gTerm2, termLen]; omega)
  · exact w1OK_c1 (by omega) (varsLt_gTerm1 (v0 2 (by omega)) (v1 2 (by omega))) (varsLt_gTerm2 (v0 2 (by omega)) (varsLt_zero 2) (v1 2 (by omega))) (by simp only [termLen_gTerm1, termLen_gTerm2, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm3 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega)) (v3 5 (by omega))) (varsLt_gTerm1 (v3 5 (by omega)) (v4 5 (by omega))) (varsLt_gTerm3 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega)) (v4 5 (by omega))) (by simp only [termLen_gTerm1, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm2 (v0 4 (by omega)) (v1 4 (by omega)) (v2 4 (by omega))) (varsLt_gTerm3 (v0 4 (by omega)) (v1 4 (by omega)) (v2 4 (by omega)) (v3 4 (by omega))) (varsLt_gTerm2 (v0 4 (by omega)) (varsLt_succ (v1 4 (by omega))) (v3 4 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c0 (by omega) (varsLt_gTerm1 (v0 1 (by omega)) (varsLt_zero 1)) (by simp only [termLen_gTerm1, termLen]; omega)
  · exact w1OK_c1 (by omega) (varsLt_gTerm1 (v0 2 (by omega)) (v1 2 (by omega))) (varsLt_gTerm2 (v0 2 (by omega)) (varsLt_zero 2) (v1 2 (by omega))) (by simp only [termLen_gTerm1, termLen_gTerm2, termLen]; omega)
  · exact w1OK_c0 (by omega) (varsLt_gTerm3 (v0 3 (by omega)) (v1 3 (by omega)) (v2 3 (by omega)) (v0 3 (by omega))) (by simp only [termLen_gTerm3, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v3 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v4 6 (by omega))) (varsLt_gTerm2 (v3 6 (by omega)) (v4 6 (by omega)) (v5 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v5 6 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm2 (v0 4 (by omega)) (v1 4 (by omega)) (v2 4 (by omega))) (varsLt_gTerm3 (v0 4 (by omega)) (v1 4 (by omega)) (v2 4 (by omega)) (v3 4 (by omega))) (varsLt_gTerm2 (v0 4 (by omega)) (varsLt_succ (v1 4 (by omega))) (v3 4 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c0 (by omega) (varsLt_gTerm2 (v0 2 (by omega)) (v1 2 (by omega)) (varsLt_zero 2)) (by simp only [termLen_gTerm2, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm1 (v0 3 (by omega)) (v1 3 (by omega))) (varsLt_gTerm2 (v0 3 (by omega)) (v1 3 (by omega)) (v2 3 (by omega))) (varsLt_gTerm1 (varsLt_succ (v0 3 (by omega))) (v2 3 (by omega))) (by simp only [termLen_gTerm1, termLen_gTerm2, termLen]; omega)
  · exact w1OK_c0 (by omega) (varsLt_gTerm2 (v0 2 (by omega)) (v1 2 (by omega)) (v1 2 (by omega))) (by simp only [termLen_gTerm2, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega))) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v3 5 (by omega))) (varsLt_gTerm2 (v2 5 (by omega)) (v3 5 (by omega)) (v4 5 (by omega))) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v4 5 (by omega))) (by simp only [termLen_gTerm2, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega))) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v3 5 (by omega))) (varsLt_gTerm2 (v2 5 (by omega)) (v3 5 (by omega)) (v4 5 (by omega))) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v4 5 (by omega))) (by simp only [termLen_gTerm2, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm2 (v0 4 (by omega)) (v1 4 (by omega)) (v2 4 (by omega))) (varsLt_gTerm1 (v2 4 (by omega)) (v3 4 (by omega))) (varsLt_gTerm2 (v0 4 (by omega)) (v1 4 (by omega)) (v3 4 (by omega))) (by simp only [termLen_gTerm1, termLen_gTerm2, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm1 (v0 3 (by omega)) (v1 3 (by omega))) (varsLt_gTerm1 (v1 3 (by omega)) (v2 3 (by omega))) (varsLt_gTerm1 (v0 3 (by omega)) (v2 3 (by omega))) (by simp only [termLen_gTerm1, termLen]; omega)
  · exact w1OK_c1 (by omega) (varsLt_gTerm1 (v0 2 (by omega)) (v1 2 (by omega))) (varsLt_gTerm2 (v0 2 (by omega)) (varsLt_zero 2) (v1 2 (by omega))) (by simp only [termLen_gTerm1, termLen_gTerm2, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v3 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v4 6 (by omega))) (varsLt_gTerm2 (v3 6 (by omega)) (v4 6 (by omega)) (v5 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v5 6 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm2 (v0 4 (by omega)) (v1 4 (by omega)) (v2 4 (by omega))) (varsLt_gTerm3 (v0 4 (by omega)) (v1 4 (by omega)) (v2 4 (by omega)) (v3 4 (by omega))) (varsLt_gTerm2 (v0 4 (by omega)) (varsLt_succ (v1 4 (by omega))) (v3 4 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c1 (by omega) (varsLt_gTerm1 (v0 2 (by omega)) (v1 2 (by omega))) (varsLt_gTerm2 (v0 2 (by omega)) (varsLt_zero 2) (v1 2 (by omega))) (by simp only [termLen_gTerm1, termLen_gTerm2, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm1 (v0 3 (by omega)) (v1 3 (by omega))) (varsLt_gTerm1 (v1 3 (by omega)) (v2 3 (by omega))) (varsLt_gTerm1 (v0 3 (by omega)) (v2 3 (by omega))) (by simp only [termLen_gTerm1, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm3 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega)) (v3 5 (by omega))) (varsLt_gTerm1 (v3 5 (by omega)) (v4 5 (by omega))) (varsLt_gTerm3 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega)) (v4 5 (by omega))) (by simp only [termLen_gTerm1, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v3 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v4 6 (by omega))) (varsLt_gTerm2 (v3 6 (by omega)) (v4 6 (by omega)) (v5 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v5 6 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c0 (by omega) (varsLt_gTerm3 (v0 3 (by omega)) (v1 3 (by omega)) (v2 3 (by omega)) (v1 3 (by omega))) (by simp only [termLen_gTerm3, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm3 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega)) (v3 5 (by omega))) (varsLt_gTerm1 (v3 5 (by omega)) (v4 5 (by omega))) (varsLt_gTerm3 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega)) (v4 5 (by omega))) (by simp only [termLen_gTerm1, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v3 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v4 6 (by omega))) (varsLt_gTerm2 (v3 6 (by omega)) (v4 6 (by omega)) (v5 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v5 6 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v3 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v4 6 (by omega))) (varsLt_gTerm2 (v3 6 (by omega)) (v4 6 (by omega)) (v5 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v5 6 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v3 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v4 6 (by omega))) (varsLt_gTerm2 (v3 6 (by omega)) (v4 6 (by omega)) (v5 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v5 6 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm2 (v0 4 (by omega)) (v1 4 (by omega)) (v2 4 (by omega))) (varsLt_gTerm3 (v0 4 (by omega)) (v1 4 (by omega)) (v2 4 (by omega)) (v3 4 (by omega))) (varsLt_gTerm2 (v0 4 (by omega)) (varsLt_succ (v1 4 (by omega))) (v3 4 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega))) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v3 5 (by omega))) (varsLt_gTerm2 (v2 5 (by omega)) (v3 5 (by omega)) (v4 5 (by omega))) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v4 5 (by omega))) (by simp only [termLen_gTerm2, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega))) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v3 5 (by omega))) (varsLt_gTerm2 (v2 5 (by omega)) (v3 5 (by omega)) (v4 5 (by omega))) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v4 5 (by omega))) (by simp only [termLen_gTerm2, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega))) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v3 5 (by omega))) (varsLt_gTerm2 (v2 5 (by omega)) (v3 5 (by omega)) (v4 5 (by omega))) (varsLt_gTerm2 (v0 5 (by omega)) (v1 5 (by omega)) (v4 5 (by omega))) (by simp only [termLen_gTerm2, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v3 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v4 6 (by omega))) (varsLt_gTerm2 (v3 6 (by omega)) (v4 6 (by omega)) (v5 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v5 6 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c2 (by omega) (varsLt_gTerm3 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega)) (v3 5 (by omega))) (varsLt_gTerm1 (v3 5 (by omega)) (v4 5 (by omega))) (varsLt_gTerm3 (v0 5 (by omega)) (v1 5 (by omega)) (v2 5 (by omega)) (v4 5 (by omega))) (by simp only [termLen_gTerm1, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v3 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v4 6 (by omega))) (varsLt_gTerm2 (v3 6 (by omega)) (v4 6 (by omega)) (v5 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v5 6 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v3 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v4 6 (by omega))) (varsLt_gTerm2 (v3 6 (by omega)) (v4 6 (by omega)) (v5 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v5 6 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v3 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v4 6 (by omega))) (varsLt_gTerm2 (v3 6 (by omega)) (v4 6 (by omega)) (v5 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v5 6 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v3 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v4 6 (by omega))) (varsLt_gTerm2 (v3 6 (by omega)) (v4 6 (by omega)) (v5 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v5 6 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)
  · exact w1OK_c3 (by omega) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v3 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v4 6 (by omega))) (varsLt_gTerm2 (v3 6 (by omega)) (v4 6 (by omega)) (v5 6 (by omega))) (varsLt_gTerm3 (v0 6 (by omega)) (v1 6 (by omega)) (v2 6 (by omega)) (v5 6 (by omega))) (by simp only [termLen_gTerm2, termLen_gTerm3, termLen]; omega)

theorem w1Clauses51_noShadowing : ∀ c ∈ w1Clauses51, noShadowingNNF [] [] c = true :=
  fun c hc => (w1Clauses51_allOK c hc).ns

theorem w1Side_noShadowSeq : noShadowSeq w1Side := fun q hq => by
  rcases List.mem_map.mp hq with ⟨c, hc, rfl⟩
  exact noShadowing_dual (w1Clauses51_noShadowing c hc)

theorem w1Side_closed (x : Nat) : ∀ q ∈ w1Side, x ∉ freeVarsNNF q := fun q hq => by
  rcases List.mem_map.mp hq with ⟨c, hc, rfl⟩
  rw [mem_freeVarsNNF_dual]
  exact (w1Clauses51_allOK c hc).closed x

theorem w1Side_noSet1 : ∀ q ∈ w1Side, 1 ∉ freeSetVarsNNF q := fun q hq => by
  rcases List.mem_map.mp hq with ⟨c, hc, rfl⟩
  rw [mem_freeSetVarsNNF_dual]
  exact (w1Clauses51_allOK c hc).noSet1

private theorem seqWidth_map_dual_le (ls : List NNFForm) (B : Nat) (hB : ∀ f ∈ ls, nnfLen f ≤ B) :
    seqWidth (ls.map dualNNF) ≤ 2 + ls.length * (2 * B + 1) := by
  induction ls with
  | nil => simp [seqWidth_nil]
  | cons f rest ih =>
    simp only [List.map_cons, List.length_cons]
    have hsw := seqWidth_cons_le (dualNNF f) (rest.map dualNNF)
    have hrec := ih (fun g hg => hB g (List.mem_cons_of_mem f hg))
    have hd := nnfLen_dualNNF_le f
    have hf := hB f List.mem_cons_self
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem bankLenSum_le_of_bound (ls : List NNFForm) (B : Nat) (hB : ∀ f ∈ ls, nnfLen f ≤ B) :
    bankLenSum ls ≤ ls.length * (3 + 2 * B) := by
  induction ls with
  | nil => simp [bankLenSum]
  | cons f rest ih =>
    have hfold : bankLenSum (f :: rest) = 3 + 2 * nnfLen f + bankLenSum rest := rfl
    rw [hfold, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hrec := ih (fun g hg => hB g (List.mem_cons_of_mem f hg))
    have hf := hB f List.mem_cons_self
    omega

theorem seqWidth_w1Side_le : seqWidth w1Side ≤ 410000 := by
  have h := seqWidth_map_dual_le w1Clauses51 4000 (fun c hc => (w1Clauses51_allOK c hc).lenLe)
  rw [w1Clauses51_length] at h
  exact Nat.le_trans h (by decide)

theorem bankLenSum_w1Clauses51_le : bankLenSum w1Clauses51 ≤ 410000 := by
  have h := bankLenSum_le_of_bound w1Clauses51 4000 (fun c hc => (w1Clauses51_allOK c hc).lenLe)
  rw [w1Clauses51_length] at h
  exact Nat.le_trans h (by decide)

/-! ### Part 2.2: Exact Substitution Evaluators & Uniform Clause-Use Helpers on `w1Side` -/

private theorem mem_w1Side {c : NNFForm} (h : c ∈ w1Clauses51) : dualNNF c ∈ w1Side :=
  List.mem_map_of_mem h

private theorem substFrom_mem (k : Nat) (ts : List Term) (u : Term) :
    substFrom k ts (.mem u 0) = .mem (substTermFrom k ts u) 0 := by
  induction ts generalizing k u with
  | nil => rfl
  | cons t rest ih => simp only [substFrom, substTermFrom, substNNF]; exact ih (k + 1) _

private theorem substTermFrom_zero (k : Nat) (ts : List Term) : substTermFrom k ts .zero = .zero := by
  induction ts generalizing k with
  | nil => rfl
  | cons t rest ih => simp only [substTermFrom, substTerm]; exact ih (k + 1)

private theorem substTermFrom_succ (k : Nat) (ts : List Term) (u : Term) :
    substTermFrom k ts (.succ u) = .succ (substTermFrom k ts u) := by
  induction ts generalizing k u with
  | nil => rfl
  | cons t rest ih => simp only [substTermFrom, substTerm]; exact ih (k + 1) _

private theorem substTermFrom_gTerm0 (k : Nat) (ts : List Term) (tag : Nat) (z : Term) :
    substTermFrom k ts (gTerm0 tag z) = gTerm0 tag (substTermFrom k ts z) := by
  induction ts generalizing k z with
  | nil => rfl
  | cons t rest ih => simp only [substTermFrom, substTerm_gTerm0]; exact ih (k + 1) _

private theorem substTermFrom_gTerm1 (k : Nat) (ts : List Term) (tag : Nat) (x0 z : Term) :
    substTermFrom k ts (gTerm1 tag x0 z) =
      gTerm1 tag (substTermFrom k ts x0) (substTermFrom k ts z) := by
  induction ts generalizing k x0 z with
  | nil => rfl
  | cons t rest ih => simp only [substTermFrom, substTerm_gTerm1]; exact ih (k + 1) _ _

private theorem substTermFrom_gTerm2 (k : Nat) (ts : List Term) (tag : Nat) (x0 x1 z : Term) :
    substTermFrom k ts (gTerm2 tag x0 x1 z) =
      gTerm2 tag (substTermFrom k ts x0) (substTermFrom k ts x1) (substTermFrom k ts z) := by
  induction ts generalizing k x0 x1 z with
  | nil => rfl
  | cons t rest ih => simp only [substTermFrom, substTerm_gTerm2]; exact ih (k + 1) _ _ _

private theorem substTermFrom_gTerm3 (k : Nat) (ts : List Term) (tag : Nat) (x0 x1 x2 z : Term) :
    substTermFrom k ts (gTerm3 tag x0 x1 x2 z) =
      gTerm3 tag (substTermFrom k ts x0) (substTermFrom k ts x1) (substTermFrom k ts x2)
        (substTermFrom k ts z) := by
  induction ts generalizing k x0 x1 x2 z with
  | nil => rfl
  | cons t rest ih => simp only [substTermFrom, substTerm_gTerm3]; exact ih (k + 1) _ _ _ _

private theorem substTermFrom_0 {t0 : Term} {rest : List Term}
    (hts : ∀ t ∈ (t0 :: rest), highVars t) (hb : 0 + (t0 :: rest).length ≤ 10) :
    substTermFrom 0 (t0 :: rest) (.var 0) = t0 := by
  simp only [substTermFrom, substTerm, beq_self_eq_true, ↓reduceIte]
  exact substTermFrom_highVars 1 rest t0 (hts t0 List.mem_cons_self) (by simp at hb; omega)

private theorem substTermFrom_1 {t0 t1 : Term} {rest : List Term}
    (hts : ∀ t ∈ (t0 :: t1 :: rest), highVars t) (hb : 0 + (t0 :: t1 :: rest).length ≤ 10) :
    substTermFrom 0 (t0 :: t1 :: rest) (.var 1) = t1 := by
  simp only [substTermFrom, substTerm, show (1 == 0) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, beq_self_eq_true]
  exact substTermFrom_highVars 2 rest t1 (hts t1 (List.mem_cons_of_mem _ List.mem_cons_self))
    (by simp at hb; omega)

private theorem substTermFrom_2 {t0 t1 t2 : Term} {rest : List Term}
    (hts : ∀ t ∈ (t0 :: t1 :: t2 :: rest), highVars t) (hb : 0 + (t0 :: t1 :: t2 :: rest).length ≤ 10) :
    substTermFrom 0 (t0 :: t1 :: t2 :: rest) (.var 2) = t2 := by
  simp only [substTermFrom, substTerm, show (2 == 0) = false from rfl,
    show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact substTermFrom_highVars 3 rest t2
    (hts t2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (by simp at hb; omega)

private theorem substTermFrom_3 {t0 t1 t2 t3 : Term} {rest : List Term}
    (hts : ∀ t ∈ (t0 :: t1 :: t2 :: t3 :: rest), highVars t)
    (hb : 0 + (t0 :: t1 :: t2 :: t3 :: rest).length ≤ 10) :
    substTermFrom 0 (t0 :: t1 :: t2 :: t3 :: rest) (.var 3) = t3 := by
  simp only [substTermFrom, substTerm, show (3 == 0) = false from rfl,
    show (3 == 1) = false from rfl, show (3 == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact substTermFrom_highVars 4 rest t3
    (hts t3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    (by simp at hb; omega)

private theorem substTermFrom_4 {t0 t1 t2 t3 t4 : Term} {rest : List Term}
    (hts : ∀ t ∈ (t0 :: t1 :: t2 :: t3 :: t4 :: rest), highVars t)
    (hb : 0 + (t0 :: t1 :: t2 :: t3 :: t4 :: rest).length ≤ 10) :
    substTermFrom 0 (t0 :: t1 :: t2 :: t3 :: t4 :: rest) (.var 4) = t4 := by
  simp only [substTermFrom, substTerm, show (4 == 0) = false from rfl,
    show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
    show (4 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact substTermFrom_highVars 5 rest t4
    (hts t4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))
    (by simp at hb; omega)

private theorem substTermFrom_5 {t0 t1 t2 t3 t4 t5 : Term} {rest : List Term}
    (hts : ∀ t ∈ (t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: rest), highVars t)
    (hb : 0 + (t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: rest).length ≤ 10) :
    substTermFrom 0 (t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: rest) (.var 5) = t5 := by
  simp only [substTermFrom, substTerm, show (5 == 0) = false from rfl,
    show (5 == 1) = false from rfl, show (5 == 2) = false from rfl,
    show (5 == 3) = false from rfl, show (5 == 4) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  exact substTermFrom_highVars 6 rest t5
    (hts t5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    (by simp at hb; omega)

private theorem maxTermLen_le_of_all {ts : List Term} {M : Nat} (hM : 1 ≤ M)
    (h : ∀ t ∈ ts, termLen t ≤ M) : maxTermLen ts ≤ M := by
  induction ts with
  | nil => exact hM
  | cons t rest ih =>
    simp only [maxTermLen]
    exact Nat.max_le.mpr ⟨h t List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem t hu))⟩

private theorem w1_c0_bound {ts : List Term} {q : NNFForm}
    (hqLit : isLiteralNNF q = true) (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hmem : dualNNF (clause0 ts.length q) ∈ w1Side)
    (hlenTs : ts.length ≤ 3) (hM : maxTermLen ts ≤ 40) (hqLen : nnfLen q ≤ 1000) :
    rwLen (certClause0Use ts q hqLit hts hbound hmem w1Side_noShadowSeq).1 ≤ 4000000 := by
  refine Nat.le_trans (certClause0Use_rwLen_le ts q hqLit hts hbound hmem w1Side_noShadowSeq) ?_
  have hsw := seqWidth_w1Side_le
  have hqM : nnfLen q * maxTermLen ts ≤ 40000 := Nat.mul_le_mul hqLen hM
  have hmul : ts.length * (340 + 2 * seqWidth w1Side + 4 * maxTermLen ts + 6 * (nnfLen q * maxTermLen ts)) ≤
      3 * 1100000 := Nat.mul_le_mul hlenTs (by omega)
  omega

private theorem w1_c1_bound {ts : List Term} {p0 q : NNFForm}
    (hp0Lit : isLiteralNNF p0 = true) (hqLit : isLiteralNNF q = true)
    (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hmem : dualNNF (clause1 ts.length p0 q) ∈ w1Side)
    (h0 : CertRW (substFrom 0 ts p0 :: w1Side))
    (hlenTs : ts.length ≤ 2) (hM : maxTermLen ts ≤ 40)
    (hp0Len : nnfLen p0 ≤ 1000) (hqLen : nnfLen q ≤ 1000) :
    rwLen (certClause1Use ts p0 q hp0Lit hqLit hts hbound hmem w1Side_noShadowSeq h0).1 ≤
      rwLen h0.1 + 5000000 := by
  refine Nat.le_trans (certClause1Use_rwLen_le ts p0 q hp0Lit hqLit hts hbound hmem w1Side_noShadowSeq h0) ?_
  have hsw := seqWidth_w1Side_le
  have hp0M : nnfLen p0 * maxTermLen ts ≤ 40000 := Nat.mul_le_mul hp0Len hM
  have hqM : nnfLen q * maxTermLen ts ≤ 40000 := Nat.mul_le_mul hqLen hM
  have hmul : ts.length * (340 + 2 * seqWidth w1Side + 6 * maxTermLen ts +
        2 * (nnfLen p0 * maxTermLen ts) + 6 * (nnfLen q * maxTermLen ts)) ≤ 2 * 1300000 :=
    Nat.mul_le_mul hlenTs (by omega)
  omega

private theorem w1_c2_bound {ts : List Term} {p0 p1 q : NNFForm}
    (hp0Lit : isLiteralNNF p0 = true) (hp1Lit : isLiteralNNF p1 = true) (hqLit : isLiteralNNF q = true)
    (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hmem : dualNNF (clause2 ts.length p0 p1 q) ∈ w1Side)
    (h0 : CertRW (substFrom 0 ts p0 :: w1Side)) (h1 : CertRW (substFrom 0 ts p1 :: w1Side))
    (hlenTs : ts.length ≤ 5) (hM : maxTermLen ts ≤ 50)
    (hp0Len : nnfLen p0 ≤ 1000) (hp1Len : nnfLen p1 ≤ 1000) (hqLen : nnfLen q ≤ 1000) :
    rwLen (certClause2Use ts p0 p1 q hp0Lit hp1Lit hqLit hts hbound hmem w1Side_noShadowSeq h0 h1).1 ≤
      rwLen h0.1 + rwLen h1.1 + 12000000 := by
  refine Nat.le_trans (certClause2Use_rwLen_le ts p0 p1 q hp0Lit hp1Lit hqLit hts hbound hmem w1Side_noShadowSeq h0 h1) ?_
  have hsw := seqWidth_w1Side_le
  have hp0M : nnfLen p0 * maxTermLen ts ≤ 50000 := Nat.mul_le_mul hp0Len hM
  have hp1M : nnfLen p1 * maxTermLen ts ≤ 50000 := Nat.mul_le_mul hp1Len hM
  have hqM : nnfLen q * maxTermLen ts ≤ 50000 := Nat.mul_le_mul hqLen hM
  have hmul : ts.length * (340 + 2 * seqWidth w1Side + 8 * maxTermLen ts +
        2 * (nnfLen p0 * maxTermLen ts) + 2 * (nnfLen p1 * maxTermLen ts) +
        6 * (nnfLen q * maxTermLen ts)) ≤ 5 * 1400000 :=
    Nat.mul_le_mul hlenTs (by omega)
  omega

private theorem w1_c3_bound {ts : List Term} {p0 p1 p2 q : NNFForm}
    (hp0Lit : isLiteralNNF p0 = true) (hp1Lit : isLiteralNNF p1 = true)
    (hp2Lit : isLiteralNNF p2 = true) (hqLit : isLiteralNNF q = true)
    (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hmem : dualNNF (clause3 ts.length p0 p1 p2 q) ∈ w1Side)
    (h0 : CertRW (substFrom 0 ts p0 :: w1Side))
    (h1 : CertRW (substFrom 0 ts p1 :: w1Side))
    (h2 : CertRW (substFrom 0 ts p2 :: w1Side))
    (hlenTs : ts.length ≤ 6) (hM : maxTermLen ts ≤ 50)
    (hp0Len : nnfLen p0 ≤ 1000) (hp1Len : nnfLen p1 ≤ 1000)
    (hp2Len : nnfLen p2 ≤ 1000) (hqLen : nnfLen q ≤ 1000) :
    rwLen (certClause3Use ts p0 p1 p2 q hp0Lit hp1Lit hp2Lit hqLit hts hbound hmem w1Side_noShadowSeq h0 h1 h2).1 ≤
      rwLen h0.1 + rwLen h1.1 + rwLen h2.1 + 16000000 := by
  refine Nat.le_trans (certClause3Use_rwLen_le ts p0 p1 p2 q hp0Lit hp1Lit hp2Lit hqLit hts hbound hmem w1Side_noShadowSeq h0 h1 h2) ?_
  have hsw := seqWidth_w1Side_le
  have hp0M : nnfLen p0 * maxTermLen ts ≤ 50000 := Nat.mul_le_mul hp0Len hM
  have hp1M : nnfLen p1 * maxTermLen ts ≤ 50000 := Nat.mul_le_mul hp1Len hM
  have hp2M : nnfLen p2 * maxTermLen ts ≤ 50000 := Nat.mul_le_mul hp2Len hM
  have hqM : nnfLen q * maxTermLen ts ≤ 50000 := Nat.mul_le_mul hqLen hM
  have hmul : ts.length * (350 + 2 * seqWidth w1Side + 10 * maxTermLen ts +
        2 * (nnfLen p0 * maxTermLen ts) + 2 * (nnfLen p1 * maxTermLen ts) +
        2 * (nnfLen p2 * maxTermLen ts) + 6 * (nnfLen q * maxTermLen ts)) ≤ 6 * 1500000 :=
    Nat.mul_le_mul hlenTs (by omega)
  omega

private theorem hv10 : highVars (.var 10) := highVars_var (by omega)
private theorem hv11 : highVars (.var 11) := highVars_var (by omega)
private theorem hv12 : highVars (.var 12) := highVars_var (by omega)
private theorem hv13 : highVars (.var 13) := highVars_var (by omega)
private theorem hv14 : highVars (.var 14) := highVars_var (by omega)
private theorem hv15 : highVars (.var 15) := highVars_var (by omega)

private theorem side_c2_bound {side : List NNFForm} {ts : List Term} {p0 p1 q : NNFForm}
    (hp0Lit : isLiteralNNF p0 = true) (hp1Lit : isLiteralNNF p1 = true) (hqLit : isLiteralNNF q = true)
    (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hmem : dualNNF (clause2 ts.length p0 p1 q) ∈ side) (hside : noShadowSeq side)
    (h0 : CertRW (substFrom 0 ts p0 :: side)) (h1 : CertRW (substFrom 0 ts p1 :: side))
    (hsw : seqWidth side ≤ 430000) (hlenTs : ts.length ≤ 5) (hM : maxTermLen ts ≤ 50)
    (hp0Len : nnfLen p0 ≤ 1000) (hp1Len : nnfLen p1 ≤ 1000) (hqLen : nnfLen q ≤ 1000) :
    rwLen (certClause2Use ts p0 p1 q hp0Lit hp1Lit hqLit hts hbound hmem hside h0 h1).1 ≤
      rwLen h0.1 + rwLen h1.1 + 14000000 := by
  refine Nat.le_trans (certClause2Use_rwLen_le ts p0 p1 q hp0Lit hp1Lit hqLit hts hbound hmem hside h0 h1) ?_
  have hp0M : nnfLen p0 * maxTermLen ts ≤ 50000 := Nat.mul_le_mul hp0Len hM
  have hp1M : nnfLen p1 * maxTermLen ts ≤ 50000 := Nat.mul_le_mul hp1Len hM
  have hqM : nnfLen q * maxTermLen ts ≤ 50000 := Nat.mul_le_mul hqLen hM
  have hmul : ts.length * (340 + 2 * seqWidth side + 8 * maxTermLen ts +
        2 * (nnfLen p0 * maxTermLen ts) + 2 * (nnfLen p1 * maxTermLen ts) +
        6 * (nnfLen q * maxTermLen ts)) ≤ 5 * 1500000 :=
    Nat.mul_le_mul hlenTs (by omega)
  omega

private theorem side_c3_bound {side : List NNFForm} {ts : List Term} {p0 p1 p2 q : NNFForm}
    (hp0Lit : isLiteralNNF p0 = true) (hp1Lit : isLiteralNNF p1 = true)
    (hp2Lit : isLiteralNNF p2 = true) (hqLit : isLiteralNNF q = true)
    (hts : ∀ t ∈ ts, highVars t) (hbound : 0 + ts.length ≤ 10)
    (hmem : dualNNF (clause3 ts.length p0 p1 p2 q) ∈ side) (hside : noShadowSeq side)
    (h0 : CertRW (substFrom 0 ts p0 :: side)) (h1 : CertRW (substFrom 0 ts p1 :: side))
    (h2 : CertRW (substFrom 0 ts p2 :: side))
    (hsw : seqWidth side ≤ 430000) (hlenTs : ts.length ≤ 6) (hM : maxTermLen ts ≤ 50)
    (hp0Len : nnfLen p0 ≤ 1000) (hp1Len : nnfLen p1 ≤ 1000)
    (hp2Len : nnfLen p2 ≤ 1000) (hqLen : nnfLen q ≤ 1000) :
    rwLen (certClause3Use ts p0 p1 p2 q hp0Lit hp1Lit hp2Lit hqLit hts hbound hmem hside h0 h1 h2).1 ≤
      rwLen h0.1 + rwLen h1.1 + rwLen h2.1 + 18000000 := by
  refine Nat.le_trans (certClause3Use_rwLen_le ts p0 p1 p2 q hp0Lit hp1Lit hp2Lit hqLit hts hbound hmem hside h0 h1 h2) ?_
  have hp0M : nnfLen p0 * maxTermLen ts ≤ 50000 := Nat.mul_le_mul hp0Len hM
  have hp1M : nnfLen p1 * maxTermLen ts ≤ 50000 := Nat.mul_le_mul hp1Len hM
  have hp2M : nnfLen p2 * maxTermLen ts ≤ 50000 := Nat.mul_le_mul hp2Len hM
  have hqM : nnfLen q * maxTermLen ts ≤ 50000 := Nat.mul_le_mul hqLen hM
  have hmul : ts.length * (350 + 2 * seqWidth side + 10 * maxTermLen ts +
        2 * (nnfLen p0 * maxTermLen ts) + 2 * (nnfLen p1 * maxTermLen ts) +
        2 * (nnfLen p2 * maxTermLen ts) + 6 * (nnfLen q * maxTermLen ts)) ≤ 6 * 1600000 :=
    Nat.mul_le_mul hlenTs (by omega)
  omega

/-! ### Part 2.3: All 10 W1 Base 0-Premise Axioms (`h105, h60, h15, h74, h25, h28, h72, h185, h69, h73`) -/

def certH105 : CertRW (gAtom0 105 .zero :: w1Side) :=
  certClause0Use [] (gAtom0 105 .zero) rfl (fun _ h => by cases h) (by decide)
    (mem_w1Side (by simp [w1Clauses51, w1c_0])) w1Side_noShadowSeq

theorem certH105_rwLen_le : rwLen certH105.1 ≤ 4000000 :=
  w1_c0_bound rfl _ _ _ (by decide) (by decide) (by rw [nnfLen_gAtom0]; simp [termLen])

def certH60 (a b : Term) (ha : highVars a) (hb : highVars b) :
    CertRW (gAtom2 60 a b a :: w1Side) :=
  let ts := [a, b]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; rcases ht with rfl | rfl; exact ha; exact hb
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  certCast (by simp only [ts, gAtom2, substFrom_mem, substTermFrom_gTerm2,
    substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
    (certClause0Use ts (gAtom2 60 (.var 0) (.var 1) (.var 0)) rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_2])) w1Side_noShadowSeq)

theorem certH60_rwLen_le (a b : Term) (ha : highVars a) (hb : highVars b)
    (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) :
    rwLen (certH60 a b ha hb).1 ≤ 4000000 := by
  unfold certH60; dsimp only; rw [certCast_rwLen]
  exact w1_c0_bound rfl _ _ _ (by simp)
    (maxTermLen_le_of_all (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> omega))
    (by rw [nnfLen_gAtom2]; simp [termLen])

def certH15 (a : Term) (ha : highVars a) : CertRW (gAtom1 15 a a :: w1Side) :=
  let ts := [a]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; subst ht; exact ha
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1,
    substTermFrom_0 hts hbl])
    (certClause0Use ts (gAtom1 15 (.var 0) (.var 0)) rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_4])) w1Side_noShadowSeq)

theorem certH15_rwLen_le (a : Term) (ha : highVars a) (hla : termLen a ≤ 40) :
    rwLen (certH15 a ha).1 ≤ 4000000 := by
  unfold certH15; dsimp only; rw [certCast_rwLen]
  exact w1_c0_bound rfl _ _ _ (by simp)
    (maxTermLen_le_of_all (by omega) (fun t ht => by simp at ht; subst ht; exact hla))
    (by rw [nnfLen_gAtom1]; simp [termLen])

def certH74 (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c) :
    CertRW (gAtom3 74 a b c c :: w1Side) :=
  let ts := [a, b, c]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; rcases ht with rfl | rfl | rfl; exact ha; exact hb; exact hc
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  certCast (by simp only [ts, gAtom3, substFrom_mem, substTermFrom_gTerm3,
    substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl])
    (certClause0Use ts (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 2)) rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_6])) w1Side_noShadowSeq)

theorem certH74_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) (hlc : termLen c ≤ 40) :
    rwLen (certH74 a b c ha hb hc).1 ≤ 4000000 := by
  unfold certH74; dsimp only; rw [certCast_rwLen]
  exact w1_c0_bound rfl _ _ _ (by simp)
    (maxTermLen_le_of_all (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> omega))
    (by rw [nnfLen_gAtom3]; simp [termLen])

def certH25 (a : Term) (ha : highVars a) : CertRW (gAtom1 25 a (.succ a) :: w1Side) :=
  let ts := [a]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; subst ht; exact ha
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1, substTermFrom_succ,
    substTermFrom_0 hts hbl])
    (certClause0Use ts (gAtom1 25 (.var 0) (.succ (.var 0))) rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_9])) w1Side_noShadowSeq)

theorem certH25_rwLen_le (a : Term) (ha : highVars a) (hla : termLen a ≤ 40) :
    rwLen (certH25 a ha).1 ≤ 4000000 := by
  unfold certH25; dsimp only; rw [certCast_rwLen]
  exact w1_c0_bound rfl _ _ _ (by simp)
    (maxTermLen_le_of_all (by omega) (fun t ht => by simp at ht; subst ht; exact hla))
    (by rw [nnfLen_gAtom1]; simp [termLen])

def certH28 (a : Term) (ha : highVars a) : CertRW (gAtom1 28 a .zero :: w1Side) :=
  let ts := [a]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; subst ht; exact ha
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1, substTermFrom_zero,
    substTermFrom_0 hts hbl])
    (certClause0Use ts (gAtom1 28 (.var 0) .zero) rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_16])) w1Side_noShadowSeq)

theorem certH28_rwLen_le (a : Term) (ha : highVars a) (hla : termLen a ≤ 40) :
    rwLen (certH28 a ha).1 ≤ 4000000 := by
  unfold certH28; dsimp only; rw [certCast_rwLen]
  exact w1_c0_bound rfl _ _ _ (by simp)
    (maxTermLen_le_of_all (by omega) (fun t ht => by simp at ht; subst ht; exact hla))
    (by rw [nnfLen_gAtom1]; simp [termLen])

def certH72 (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c) :
    CertRW (gAtom3 72 a b c a :: w1Side) :=
  let ts := [a, b, c]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; rcases ht with rfl | rfl | rfl; exact ha; exact hb; exact hc
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  certCast (by simp only [ts, gAtom3, substFrom_mem, substTermFrom_gTerm3,
    substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl])
    (certClause0Use ts (gAtom3 72 (.var 0) (.var 1) (.var 2) (.var 0)) rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_18])) w1Side_noShadowSeq)

theorem certH72_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) (hlc : termLen c ≤ 40) :
    rwLen (certH72 a b c ha hb hc).1 ≤ 4000000 := by
  unfold certH72; dsimp only; rw [certCast_rwLen]
  exact w1_c0_bound rfl _ _ _ (by simp)
    (maxTermLen_le_of_all (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> omega))
    (by rw [nnfLen_gAtom3]; simp [termLen])

def certH185 (a b : Term) (ha : highVars a) (hb : highVars b) :
    CertRW (gAtom2 185 a b .zero :: w1Side) :=
  let ts := [a, b]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; rcases ht with rfl | rfl; exact ha; exact hb
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  certCast (by simp only [ts, gAtom2, substFrom_mem, substTermFrom_gTerm2, substTermFrom_zero,
    substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
    (certClause0Use ts (gAtom2 185 (.var 0) (.var 1) .zero) rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_21])) w1Side_noShadowSeq)

theorem certH185_rwLen_le (a b : Term) (ha : highVars a) (hb : highVars b)
    (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) :
    rwLen (certH185 a b ha hb).1 ≤ 4000000 := by
  unfold certH185; dsimp only; rw [certCast_rwLen]
  exact w1_c0_bound rfl _ _ _ (by simp)
    (maxTermLen_le_of_all (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> omega))
    (by rw [nnfLen_gAtom2]; simp [termLen])

def certH69 (a b : Term) (ha : highVars a) (hb : highVars b) :
    CertRW (gAtom2 69 a b b :: w1Side) :=
  let ts := [a, b]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; rcases ht with rfl | rfl; exact ha; exact hb
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  certCast (by simp only [ts, gAtom2, substFrom_mem, substTermFrom_gTerm2,
    substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
    (certClause0Use ts (gAtom2 69 (.var 0) (.var 1) (.var 1)) rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_23])) w1Side_noShadowSeq)

theorem certH69_rwLen_le (a b : Term) (ha : highVars a) (hb : highVars b)
    (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) :
    rwLen (certH69 a b ha hb).1 ≤ 4000000 := by
  unfold certH69; dsimp only; rw [certCast_rwLen]
  exact w1_c0_bound rfl _ _ _ (by simp)
    (maxTermLen_le_of_all (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> omega))
    (by rw [nnfLen_gAtom2]; simp [termLen])

def certH73 (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c) :
    CertRW (gAtom3 73 a b c b :: w1Side) :=
  let ts := [a, b, c]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; rcases ht with rfl | rfl | rfl; exact ha; exact hb; exact hc
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  certCast (by simp only [ts, gAtom3, substFrom_mem, substTermFrom_gTerm3,
    substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl])
    (certClause0Use ts (gAtom3 73 (.var 0) (.var 1) (.var 2) (.var 1)) rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_38])) w1Side_noShadowSeq)

theorem certH73_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) (hlc : termLen c ≤ 40) :
    rwLen (certH73 a b c ha hb hc).1 ≤ 4000000 := by
  unfold certH73; dsimp only; rw [certCast_rwLen]
  exact w1_c0_bound rfl _ _ _ (by simp)
    (maxTermLen_le_of_all (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> omega))
    (by rw [nnfLen_gAtom3]; simp [termLen])

/-! ### Part 2.4: Inductions 1 & 2 (`h67` = `add`, `h157` = `mul`) + Exact PA Term Realization -/

/-- `h71`: `g71 a b c (S c)` (clause 14 from `h74, h25`). -/
def certH71 (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c) :
    CertRW (gAtom3 71 a b c (.succ c) :: w1Side) :=
  let ts := [a, b, c, c, .succ c]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl | rfl; exact ha; exact hb; exact hc; exact highVars_succ hc
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  have h0 : CertRW (substFrom 0 ts (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 3)) :: w1Side) :=
    certCast (by simp only [ts, gAtom3, substFrom_mem, substTermFrom_gTerm3,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl,
      substTermFrom_2 hts hbl, substTermFrom_3 hts hbl]) (certH74 a b c ha hb hc)
  have h1 : CertRW (substFrom 0 ts (gAtom1 25 (.var 3) (.var 4)) :: w1Side) :=
    certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_3 hts hbl, substTermFrom_4 hts hbl]) (certH25 c hc)
  certCast (by simp only [ts, gAtom3, substFrom_mem, substTermFrom_gTerm3,
    substTermFrom_0 hts hbl, substTermFrom_1 hts hbl,
    substTermFrom_2 hts hbl, substTermFrom_4 hts hbl])
    (certClause2Use ts (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 3)) (gAtom1 25 (.var 3) (.var 4))
      (gAtom3 71 (.var 0) (.var 1) (.var 2) (.var 4)) rfl rfl rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_14])) w1Side_noShadowSeq h0 h1)

theorem certH71_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) (hlc : termLen c ≤ 40) :
    rwLen (certH71 a b c ha hb hc).1 ≤ 20000000 := by
  unfold certH71; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (w1_c2_bound rfl rfl rfl _ _ _ _ _ (by simp)
    (maxTermLen_le_of_all (by omega) (fun t ht => by
      simp at ht; rcases ht with rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · simp only [termLen]; omega))
    (by rw [nnfLen_gAtom3]; simp [termLen]) (by rw [nnfLen_gAtom1]; simp [termLen])
    (by rw [nnfLen_gAtom3]; simp [termLen])) ?_
  rw [certCast_rwLen, certCast_rwLen]
  have h0 := certH74_rwLen_le a b c ha hb hc hla hlb hlc
  have h1 := certH25_rwLen_le c hc hlc
  omega

/-- Single-step PA axioms in `w1Side` (`addzero`, `addsucc`, `mulzero`, `mulsucc`). -/
private def certAddZeroW1 (x : Nat) : CertRW (.eq (.add (.var x) .zero) (.var x) :: w1Side) :=
  ⟨.addzero w1Side x, noShadowSeq_cons_of rfl w1Side_noShadowSeq⟩

private def certAddSuccW1 (x y : Nat) :
    CertRW (.eq (.add (.var x) (.succ (.var y))) (.succ (.add (.var x) (.var y))) :: w1Side) :=
  ⟨.addsucc w1Side x y, noShadowSeq_cons_of rfl w1Side_noShadowSeq⟩

private def certMulZeroW1 (x : Nat) : CertRW (.eq (.mul (.var x) .zero) .zero :: w1Side) :=
  ⟨.mulzero w1Side x, noShadowSeq_cons_of rfl w1Side_noShadowSeq⟩

private def certMulSuccW1 (x y : Nat) :
    CertRW (.eq (.mul (.var x) (.succ (.var y))) (.add (.mul (.var x) (.var y)) (.var x)) :: w1Side) :=
  ⟨.mulsucc w1Side x y, noShadowSeq_cons_of rfl w1Side_noShadowSeq⟩

private theorem certAddZeroW1_rwLen_le (x : Nat) (hx : x ≤ 20) :
    rwLen (certAddZeroW1 x).1 ≤ 1000000 := by
  unfold certAddZeroW1; simp only [rwLen, strLen_addzero, groupWidth_one]
  have hsw := seqWidth_w1Side_le
  have h1 := seqWidth_cons_le (.eq (.add (.var x) .zero) (.var x)) w1Side
  simp only [nnfLen, termLen] at h1 ⊢; omega

private theorem certAddSuccW1_rwLen_le (x y : Nat) (hx : x ≤ 20) (hy : y ≤ 20) :
    rwLen (certAddSuccW1 x y).1 ≤ 1000000 := by
  unfold certAddSuccW1; simp only [rwLen, strLen_addsucc, groupWidth_two]
  have hsw := seqWidth_w1Side_le
  have h1 := seqWidth_cons_le (.eq (.add (.var x) (.succ (.var y))) (.succ (.add (.var x) (.var y)))) w1Side
  simp only [nnfLen, termLen] at h1 ⊢; omega

private theorem certMulZeroW1_rwLen_le (x : Nat) (hx : x ≤ 20) :
    rwLen (certMulZeroW1 x).1 ≤ 1000000 := by
  unfold certMulZeroW1; simp only [rwLen, strLen_mulzero, groupWidth_one]
  have hsw := seqWidth_w1Side_le
  have h1 := seqWidth_cons_le (.eq (.mul (.var x) .zero) .zero) w1Side
  simp only [nnfLen, termLen] at h1 ⊢; omega

private theorem certMulSuccW1_rwLen_le (x y : Nat) (hx : x ≤ 20) (hy : y ≤ 20) :
    rwLen (certMulSuccW1 x y).1 ≤ 1000000 := by
  unfold certMulSuccW1; simp only [rwLen, strLen_mulsucc, groupWidth_two]
  have hsw := seqWidth_w1Side_le
  have h1 := seqWidth_cons_le (.eq (.mul (.var x) (.succ (.var y))) (.add (.mul (.var x) (.var y)) (.var x))) w1Side
  simp only [nnfLen, termLen] at h1 ⊢; omega

private theorem mem_termVars_substTerm (x : Nat) (s u : Term) (w : Nat) :
    w ∈ termVars (substTerm x s u) → w ∈ termVars s ∨ w ∈ termVars u := by
  induction u with
  | zero => intro hw; cases hw
  | var y =>
    simp only [substTerm]; split
    · intro hw; exact Or.inl hw
    · intro hw; exact Or.inr hw
  | succ a ih => exact ih
  | add a b iha ihb | mul a b iha ihb =>
    simp only [substTerm, termVars, List.mem_append]
    rintro (h1 | h2)
    · rcases iha h1 with h' | h'; exact Or.inl h'; exact Or.inr (Or.inl h')
    · rcases ihb h2 with h' | h'; exact Or.inl h'; exact Or.inr (Or.inr h')

/-- Helper: close `∀ 11, u(10, 11) ∈ V_0` in `w1Side` into canonical `∀ 0 ∀ 1, u(0, 1) ∈ V_0`. -/
private def certCloseAll2Mem (u : Term)
    (h10_u : 10 ∉ termVars u) (h11_u : 11 ∉ termVars u)
    (pAll11 : CertRW (.all 11 (.mem (substTerm 1 (.var 11) (substTerm 0 (.var 10) u)) 0) :: w1Side)) :
    CertRW (.all 0 (.all 1 (.mem u 0)) :: w1Side) :=
  let u10_11 := substTerm 1 (.var 11) (substTerm 0 (.var 10) u)
  let pOpen : CertRW (.mem u10_11 0 :: w1Side) :=
    certCast (by rw [substNNF_self])
      (certAllInst1Side 11 (.mem u10_11 0) (.var 11) rfl rfl rfl w1Side_noShadowSeq
        (certLitTaut (substNNF 11 (.var 11) (.mem u10_11 0)) rfl) pAll11)
  have h11_sub : 11 ∉ freeVarsNNF (.all 1 (.mem (substTerm 0 (.var 10) u) 0)) := by
    simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
    intro h
    rcases mem_termVars_substTerm 0 (.var 10) u 11 h.1 with hm | hm
    · simp [termVars] at hm
    · exact h11_u hm
  let pAll1 : CertRW (.all 1 (.mem (substTerm 0 (.var 10) u) 0) :: w1Side) :=
    certAllNumStep 1 (.mem (substTerm 0 (.var 10) u) 0) 11 rfl rfl (w1Side_closed 11) h11_sub
      w1Side_noShadowSeq (certCast (by rfl) pOpen)
  have h10_all : 10 ∉ freeVarsNNF (.all 0 (.all 1 (.mem u 0))) := by
    simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
    intro h; exact h10_u h.1.1
  have hfree0 : freeForTermNNF 0 (.var 10) (.all 1 (.mem u 0)) = true := by
    simp [freeForTermNNF, termVars]
  certAllNumStep 0 (.all 1 (.mem u 0)) 10 rfl hfree0 (w1Side_closed 10) h10_all w1Side_noShadowSeq
    (certCast (by simp [substNNF]) pAll1)

private theorem certCloseAll2Mem_rwLen_le (u : Term)
    (h10_u : 10 ∉ termVars u) (h11_u : 11 ∉ termVars u)
    (huLen : termLen u ≤ 1500)
    (pAll11 : CertRW (.all 11 (.mem (substTerm 1 (.var 11) (substTerm 0 (.var 10) u)) 0) :: w1Side)) :
    rwLen (certCloseAll2Mem u h10_u h11_u pAll11).1 ≤ rwLen pAll11.1 + 6000000 := by
  unfold certCloseAll2Mem
  rw [certAllNumStep_rwLen, certCast_rwLen, certAllNumStep_rwLen, certCast_rwLen, certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (certAllInst1Side_rwLen_le _ _ _ _ _ _ _ _ _) _) _) ?_
  have ht := certLitTaut_rwLen_le (substNNF 11 (.var 11) (.mem (substTerm 1 (.var 11) (substTerm 0 (.var 10) u)) 0)) rfl
  have hsw := seqWidth_w1Side_le
  have hsub1 : termLen (substTerm 0 (.var 10) u) ≤ termLen u * 12 := by
    have h := termLen_substTermFrom_le 0 [.var 10] u (fun t ht => by simp at ht; subst ht; exact highVars_var (by omega)) (by decide)
    simpa [substTermFrom, maxTermLen, termLen] using h
  have hsub2 : termLen (substTerm 1 (.var 11) (substTerm 0 (.var 10) u)) ≤ termLen u * 13 := by
    have h := termLen_substTermFrom_le 0 [.var 10, .var 11] u
      (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> exact highVars_var (by omega)) (by decide)
    simpa [substTermFrom, maxTermLen, termLen] using h
  have hsw1 := seqWidth_cons_le (.all 0 (.all 1 (.mem u 0))) w1Side
  have hsw2 := seqWidth_cons_le (.all 1 (.mem (substTerm 0 (.var 10) u) 0)) w1Side
  simp only [substNNF, substTerm_self, nnfLen, termLen] at ht hsw1 hsw2 ⊢
  omega

/-- **Induction 1 (`h67` / `D4GeometryArithmetic.add`)**:
    `∀ v0 ∀ v1, gAtom2 67 v0 v1 (v0 + v1)` derived directly from `w1Side` (`clauses 4, 6, 9, 13, 14, 15`)
    + PA `addzero`/`addsucc` via `certMemIndSideBound`! -/
def h67AddForm : NNFForm := .all 0 (.all 1 (gAtom2 67 (.var 0) (.var 1) (.add (.var 0) (.var 1))))

private def certH67_base : CertRW (gAtom2 67 (.var 10) .zero (.add (.var 10) .zero) :: w1Side) :=
  let h10 : highVars (.var 10) := highVars_var (by omega)
  let ts := [.var 10, .var 10]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; subst ht; exact h10
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  have hp0 : CertRW (substFrom 0 ts (gAtom1 15 (.var 0) (.var 1)) :: w1Side) :=
    certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl]) (certH15 (.var 10) h10)
  let pRaw : CertRW (gAtom2 67 (.var 10) .zero (.var 10) :: w1Side) :=
    certCast (by simp only [ts, gAtom2, substFrom_mem, substTermFrom_gTerm2, substTermFrom_zero,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certClause1Use ts (gAtom1 15 (.var 0) (.var 1)) (gAtom2 67 (.var 0) .zero (.var 1))
        rfl rfl hts hbl (mem_w1Side (by simp [ts, w1Clauses51, w1c_13])) w1Side_noShadowSeq hp0)
  certCast (by simp [gAtom2, substTerm_gTerm2, substTerm])
    (certMemEqTransferBack 17 (gTerm2 67 (.var 10) .zero (.var 17)) (.add (.var 10) .zero) (.var 10)
      w1Side_noShadowSeq (certAddZeroW1 10)
      (certCast (by simp [gAtom2, substTerm_gTerm2, substTerm]) pRaw))

private theorem certH67_base_rwLen_le : rwLen certH67_base.1 ≤ 14000000 := by
  unfold certH67_base; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (certMemEqTransferBack_rwLen_le _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certCast_rwLen]
  simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right
    (w1_c1_bound rfl rfl _ _ _ _ (by simp) (by decide)
      (by rw [nnfLen_gAtom1]; simp [termLen]) (by rw [nnfLen_gAtom2]; simp [termLen])) _) _) ?_
  rw [certCast_rwLen]
  have h15 := certH15_rwLen_le (.var 10) (highVars_var (by omega)) (by decide)
  have haz := certAddZeroW1_rwLen_le 10 (by omega)
  have hsw := seqWidth_w1Side_le
  have ht1 : termLen (gTerm2 67 (.var 10) .zero (.var 17)) ≤ 800 := by rw [termLen_gTerm2]; simp [termLen]
  have ht2 : termLen (substTerm 17 (.add (.var 10) .zero) (gTerm2 67 (.var 10) .zero (.var 17))) ≤ 900 := by
    simp only [substTerm_gTerm2, substTerm, show (10 == 17) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]; rw [termLen_gTerm2]; simp [termLen]
  have ht3 : termLen (substTerm 17 (.var 10) (gTerm2 67 (.var 10) .zero (.var 17))) ≤ 900 := by
    simp only [substTerm_gTerm2, substTerm, show (10 == 17) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]; rw [termLen_gTerm2]; simp [termLen]
  generalize rwLen (certAddZeroW1 10).1 = r1 at haz ⊢
  generalize rwLen (certH15 (.var 10) _).1 = r2 at h15 ⊢
  simp only [termLen] at ht1 ht2 ht3 ⊢
  omega

private def certH67_step :
    CertRW (.nmem (gTerm2 67 (.var 10) (.var 11) (.add (.var 10) (.var 11))) 0 ::
            gAtom2 67 (.var 10) (.succ (.var 11)) (.add (.var 10) (.succ (.var 11))) :: w1Side) :=
  let v10 := Term.var 10; let v11 := Term.var 11
  let s := Term.add v10 v11
  have h10 : highVars v10 := highVars_var (by omega)
  have h11 : highVars v11 := highVars_var (by omega)
  have hs : highVars s := highVars_add h10 h11
  let ihAtom := gAtom2 67 v10 v11 s
  let side' := .nmem (gTerm2 67 v10 v11 s) 0 :: w1Side
  have hside' : noShadowSeq side' := noShadowSeq_cons_of rfl w1Side_noShadowSeq
  let ts := [v10, v11, s, .succ s]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl | rfl
    · exact h10
    · exact h11
    · exact hs
    · exact highVars_succ hs
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  let pIH : CertRW (substFrom 0 ts (gAtom2 67 (.var 0) (.var 1) (.var 2)) :: side') :=
    certCast (by simp only [ts, ihAtom, gAtom2, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl])
      (show CertRW (ihAtom :: side') from
        certWk (fun f hf => by simp [side', ihAtom, gAtom2, dualNNF] at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
          (noShadowSeq_cons_of rfl hside') (certLitTaut ihAtom rfl))
  let p71 : CertRW (substFrom 0 ts (gAtom3 71 (.var 0) (.var 1) (.var 2) (.var 3)) :: side') :=
    certCast (by simp only [ts, gAtom3, substFrom_mem, substTermFrom_gTerm3,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl,
      substTermFrom_2 hts hbl, substTermFrom_3 hts hbl])
      (show CertRW (gAtom3 71 v10 v11 s (.succ s) :: side') from
        certWkPush2 rfl rfl w1Side_noShadowSeq (certH71 v10 v11 s h10 h11 hs))
  let pRaw : CertRW (gAtom2 67 v10 (.succ v11) (.succ s) :: side') :=
    certCast (by simp only [ts, side', gAtom2, substFrom_mem, substTermFrom_gTerm2, substTermFrom_succ,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_3 hts hbl])
      (certClause2Use ts (gAtom2 67 (.var 0) (.var 1) (.var 2))
        (gAtom3 71 (.var 0) (.var 1) (.var 2) (.var 3))
        (gAtom2 67 (.var 0) (.succ (.var 1)) (.var 3))
        rfl rfl rfl hts hbl
        (List.mem_cons_of_mem _ (mem_w1Side (by simp [ts, w1Clauses51, w1c_15]))) hside' pIH p71)
  let pStepRes : CertRW (gAtom2 67 v10 (.succ v11) (.add v10 (.succ v11)) :: side') :=
    certCast (by simp [gAtom2, substTerm_gTerm2, substTerm, v10, v11])
      (certMemEqTransferBack 17 (gTerm2 67 v10 (.succ v11) (.var 17))
        (.add v10 (.succ v11)) (.succ s) hside'
        (show CertRW (.eq (.add v10 (.succ v11)) (.succ s) :: side') from
          certWkPush2 rfl rfl w1Side_noShadowSeq (certAddSuccW1 10 11))
        (certCast (by simp [gAtom2, substTerm_gTerm2, substTerm, v10, v11]) pRaw))
  certWkSwap2 rfl rfl w1Side_noShadowSeq pStepRes

private theorem certH67_step_rwLen_le : rwLen certH67_step.1 ≤ 42000000 := by
  unfold certH67_step; dsimp only
  rw [certWkSwap2, certWk_rwLen, certCast_rwLen]
  refine Nat.le_trans (certMemEqTransferBack_rwLen_le _ _ _ _ _ _ _) ?_
  rw [certWkPush2, certWk_rwLen, certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have hsw0 := seqWidth_w1Side_le
  have hsw1 := seqWidth_cons_le (.nmem (gTerm2 67 (.var 10) (.var 11) (.add (.var 10) (.var 11))) 0) w1Side
  have hgt_ih : termLen (gTerm2 67 (.var 10) (.var 11) (.add (.var 10) (.var 11))) ≤ 700 := by
    rw [termLen_gTerm2]; simp [termLen]
  have hsw1' : seqWidth (.nmem (gTerm2 67 (.var 10) (.var 11) (.add (.var 10) (.var 11))) 0 :: w1Side) ≤ 430000 := by
    simp only [nnfLen] at hsw1; omega
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right
    (side_c2_bound rfl rfl rfl _ _ _ _ _ _ hsw1' (by simp)
      (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> decide))
      (by rw [nnfLen_gAtom2]; simp [termLen]) (by rw [nnfLen_gAtom3]; simp [termLen])
      (by rw [nnfLen_gAtom2]; simp [termLen])) _) _) ?_
  rw [certCast_rwLen, certWk_rwLen, certCast_rwLen, certWkPush2, certWk_rwLen]
  have htaut := certLitTaut_rwLen_le (gAtom2 67 (.var 10) (.var 11) (.add (.var 10) (.var 11))) rfl
  have h71 := certH71_rwLen_le (.var 10) (.var 11) (.add (.var 10) (.var 11))
    (highVars_var (by omega)) (highVars_var (by omega))
    (highVars_add (highVars_var (by omega)) (highVars_var (by omega)))
    (by decide) (by decide) (by decide)
  have has := certAddSuccW1_rwLen_le 10 11 (by omega) (by omega)
  have hgt_u : termLen (gTerm2 67 (.var 10) (.succ (.var 11)) (.var 17)) ≤ 700 := by
    rw [termLen_gTerm2]; simp [termLen]
  have hgt_s : termLen (substTerm 17 (.add (.var 10) (.succ (.var 11))) (gTerm2 67 (.var 10) (.succ (.var 11)) (.var 17))) ≤ 900 := by
    simp only [substTerm_gTerm2, substTerm, show (10 == 17) = false from rfl,
      show (11 == 17) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [termLen_gTerm2]; simp [termLen]
  have hgt_t : termLen (substTerm 17 (.succ (.add (.var 10) (.var 11))) (gTerm2 67 (.var 10) (.succ (.var 11)) (.var 17))) ≤ 900 := by
    simp only [substTerm_gTerm2, substTerm, show (10 == 17) = false from rfl,
      show (11 == 17) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [termLen_gTerm2]; simp [termLen]
  have hlen71 : nnfLen (gAtom3 71 (.var 10) (.var 11) (.add (.var 10) (.var 11)) (.succ (.add (.var 10) (.var 11)))) ≤ 1300 := by
    rw [nnfLen_gAtom3]; simp [termLen]
  have hlen_ih : nnfLen (gAtom2 67 (.var 10) (.var 11) (.add (.var 10) (.var 11))) ≤ 710 := by
    rw [nnfLen_gAtom2]; simp [termLen]
  generalize rwLen (certAddSuccW1 10 11).1 = r_as at has ⊢
  generalize rwLen (certH71 _ _ _ _ _ _).1 = r_71 at h71 ⊢
  generalize rwLen (certLitTaut (gAtom2 67 (.var 10) (.var 11) (.add (.var 10) (.var 11))) rfl).1 = r_lt at htaut ⊢
  generalize termLen (gTerm2 67 (.var 10) (.succ (.var 11)) (.var 17)) = tu at hgt_u ⊢
  generalize termLen (substTerm 17 (.add (.var 10) (.succ (.var 11))) (gTerm2 67 (.var 10) (.succ (.var 11)) (.var 17))) = ts_ at hgt_s ⊢
  generalize termLen (substTerm 17 (.succ (.add (.var 10) (.var 11))) (gTerm2 67 (.var 10) (.succ (.var 11)) (.var 17))) = tt_ at hgt_t ⊢
  generalize seqWidth (.nmem (gTerm2 67 (.var 10) (.var 11) (.add (.var 10) (.var 11))) 0 :: w1Side) = sw1 at hsw1' ⊢
  generalize nnfLen (gAtom2 67 (.var 10) (.var 11) (.add (.var 10) (.var 11))) = n_ih at htaut hlen_ih ⊢
  generalize nnfLen (gAtom3 71 (.var 10) (.var 11) (.add (.var 10) (.var 11)) (.succ (.add (.var 10) (.var 11)))) = n_71 at hlen71 ⊢
  simp only [termLen] at ⊢
  omega

/-- **Certified Universal `add` Graph Realization (`h67`)**: `∀ v0 ∀ v1, gAtom2 67 v0 v1 (v0 + v1)`. -/
def certH67_all : CertRW (h67AddForm :: w1Side) :=
  let t := gTerm2 67 (.var 10) (.var 11) (.add (.var 10) (.var 11))
  let pInd : CertRW (.all 11 (.mem t 0) :: w1Side) :=
    certMemIndSideBound 11 t w1Side_noShadowSeq (w1Side_closed 11) w1Side_noSet1
      (certCast (by simp [t, gAtom2, substTerm_gTerm2, substTerm]) certH67_base)
      (certCast (by simp [t, gAtom2, substTerm_gTerm2, substTerm]) certH67_step)
  certCloseAll2Mem (gTerm2 67 (.var 0) (.var 1) (.add (.var 0) (.var 1)))
    (not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [t, substTerm_gTerm2, substTerm]) pInd)

/-- Direct compatibility witness showing `h67` also builds directly via `D4Geometry221ClausesRW.certMemIndSide`! -/
def certH67_via_D4MemIndSide : CertRW (h67AddForm :: w1Side) :=
  let t := gTerm2 67 (.var 10) (.var 11) (.add (.var 10) (.var 11))
  let pInd : CertRW (.all 11 (.mem t 0) :: w1Side) :=
    certMemIndSide 11 t w1Side_noShadowSeq (w1Side_closed 11) w1Side_noSet1
      (certCast (by simp [t, gAtom2, substTerm_gTerm2, substTerm]) certH67_base)
      (certCast (by simp [t, gAtom2, substTerm_gTerm2, substTerm]) certH67_step)
  certCloseAll2Mem (gTerm2 67 (.var 0) (.var 1) (.add (.var 0) (.var 1)))
    (not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [t, substTerm_gTerm2, substTerm]) pInd)

theorem certH67_all_rwLen_le : rwLen certH67_all.1 ≤ 75000000 := by
  unfold certH67_all; dsimp only
  refine Nat.le_trans (certCloseAll2Mem_rwLen_le _ _ _ (by rw [termLen_gTerm2]; simp [termLen]) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (certMemIndSideBound_rwLen_le _ _ _ _ _ _ _) _) ?_
  rw [certCast_rwLen, certCast_rwLen]
  have hb := certH67_base_rwLen_le
  have hs := certH67_step_rwLen_le
  have hsw := seqWidth_w1Side_le
  have ht1 : termLen (gTerm2 67 (.var 10) (.var 11) (.add (.var 10) (.var 11))) ≤ 700 := by
    rw [termLen_gTerm2]; simp [termLen]
  have ht2 : termLen (substTerm 11 .zero (gTerm2 67 (.var 10) (.var 11) (.add (.var 10) (.var 11)))) ≤ 700 := by
    simp only [substTerm_gTerm2, substTerm, show (10 == 11) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]; rw [termLen_gTerm2]; simp [termLen]
  have ht3 : termLen (substTerm 11 (.succ (.var 11)) (gTerm2 67 (.var 10) (.var 11) (.add (.var 10) (.var 11)))) ≤ 750 := by
    simp only [substTerm_gTerm2, substTerm, show (10 == 11) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]; rw [termLen_gTerm2]; simp [termLen]
  generalize rwLen certH67_base.1 = rb at hb ⊢
  generalize rwLen certH67_step.1 = rs at hs ⊢
  omega

/-- Parametric instantiation of `h67` (`add`): `gAtom2 67 a b (a + b)` for any `highVars a, b`. -/
def certH67 (a b : Term) (ha : highVars a) (_hb : highVars b) :
    CertRW (gAtom2 67 a b (.add a b) :: w1Side) :=
  have hsubEq : substNNF 1 b (substNNF 0 a (gAtom2 67 (.var 0) (.var 1) (.add (.var 0) (.var 1)))) =
      gAtom2 67 a b (.add a b) := by
    simp only [gAtom2, substNNF, substTerm_gTerm2, substTerm, beq_self_eq_true,
      show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      substTerm_highVars (by omega : 1 < 10) ha]
  have hfree0 : freeForTermNNF 0 a (.all 1 (gAtom2 67 (.var 0) (.var 1) (.add (.var 0) (.var 1)))) = true := by
    simp only [gAtom2, freeForTermNNF]
    split
    · rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨fun hm => by have := ha 1 hm; omega, trivial⟩
  certCast (by rw [hsubEq])
    (certAllInst2Side (gAtom2 67 (.var 0) (.var 1) (.add (.var 0) (.var 1))) a b
      rfl rfl hfree0 rfl w1Side_noShadowSeq
      (certLitTaut (substNNF 1 b (substNNF 0 a (gAtom2 67 (.var 0) (.var 1) (.add (.var 0) (.var 1))))) rfl)
      certH67_all)

theorem certH67_rwLen_le (a b : Term) (ha : highVars a) (hb : highVars b)
    (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) :
    rwLen (certH67 a b ha hb).1 ≤ 80000000 := by
  unfold certH67; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (certAllInst2Side_rwLen_le _ _ _ _ _ _ _ _ _ _) ?_
  have hall : rwLen certH67_all.1 ≤ 75000000 := certH67_all_rwLen_le
  rw [show rwLen (Γ := .all 0 (.all 1 (gAtom2 67 (.var 0) (.var 1) (.add (.var 0) (.var 1)))) :: w1Side) certH67_all.1 =
      rwLen certH67_all.1 from rfl]
  have hsw := seqWidth_w1Side_le
  have ht := certLitTaut_rwLen_le (substNNF 1 b (substNNF 0 a (gAtom2 67 (.var 0) (.var 1) (.add (.var 0) (.var 1))))) rfl
  have h1 : nnfLen (gAtom2 67 (.var 0) (.var 1) (.add (.var 0) (.var 1))) ≤ 400 := by
    rw [nnfLen_gAtom2]; simp [termLen]
  have h2 : nnfLen (substNNF 0 a (gAtom2 67 (.var 0) (.var 1) (.add (.var 0) (.var 1)))) ≤ 1500 := by
    simp only [substNNF, substTerm_gTerm2, substTerm, beq_self_eq_true,
      show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    change nnfLen (gAtom2 67 a (.var 1) (.add a (.var 1))) ≤ 1500
    rw [nnfLen_gAtom2]; simp [termLen]; omega
  have h3 : nnfLen (substNNF 1 b (substNNF 0 a (gAtom2 67 (.var 0) (.var 1) (.add (.var 0) (.var 1))))) ≤ 2000 := by
    simp only [substNNF, substTerm_gTerm2, substTerm, beq_self_eq_true,
      show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      substTerm_highVars (by omega : 1 < 10) ha]
    change nnfLen (gAtom2 67 a b (.add a b)) ≤ 2000
    rw [nnfLen_gAtom2]; simp [termLen]; omega
  omega

/-! ### Part 2.5: Compact Reusable W1 Side-Context & Quantifier Combinators -/

private theorem termLen_substTerm_le (x : Nat) (s u : Term) :
    termLen (substTerm x s u) ≤ termLen u * max (termLen s) 1 := by
  induction u with
  | zero => simp only [substTerm, termLen]; have := Nat.le_max_right (termLen s) 1; omega
  | var y =>
    simp only [substTerm]; split
    · have h1 := Nat.le_max_left (termLen s) 1
      have h2 : 1 ≤ termLen (.var y) := by simp [termLen]
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
    · have h1 := Nat.le_max_right (termLen s) 1
      exact Nat.le_mul_of_pos_right _ (by omega)
  | succ a ih =>
    simp only [substTerm, termLen, Nat.add_mul, Nat.one_mul]
    have := Nat.le_max_right (termLen s) 1; omega
  | add a b iha ihb | mul a b iha ihb =>
    simp only [substTerm, termLen, Nat.add_mul]
    have h1 := Nat.le_max_right (termLen s) 1
    have h2 : 3 ≤ 3 * max (termLen s) 1 := by omega
    omega

private def certExIntro {side : List NNFForm} (z : Nat) (u w : Term) (hside : noShadowSeq side)
    (p : CertRW (.mem (substTerm z w u) 0 :: side)) : CertRW (.ex z (.mem u 0) :: side) :=
  certExNumStep z (.mem u 0) w rfl rfl hside p

private theorem certExIntro_rwLen_le {side : List NNFForm} (z : Nat) (u w : Term) (hside : noShadowSeq side)
    (p : CertRW (.mem (substTerm z w u) 0 :: side)) :
    rwLen (certExIntro z u w hside p).1 ≤ rwLen p.1 + 80 + 2 * seqWidth side + 4 * z + 4 * termLen u + termLen w := by
  unfold certExIntro; rw [certExNumStep_rwLen]
  rw [show rwLen (Γ := substNNF z w (.mem u 0) :: side) p.1 = rwLen p.1 from rfl]
  have h1 := seqWidth_cons_le (.ex z (.mem u 0)) side
  simp only [nnfLen] at h1 ⊢; omega

private def certLitInSide {side : List NNFForm} (u : Term) (hmem : .nmem u 0 ∈ side)
    (hside : noShadowSeq side) : CertRW (.mem u 0 :: side) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl
    · exact Or.inr hmem
    · exact Or.inl rfl)
    (noShadowSeq_cons_of rfl hside) (certLitTaut (.mem u 0) rfl)

private theorem certLitInSide_rwLen_le {side : List NNFForm} (u : Term) (hmem : .nmem u 0 ∈ side)
    (hside : noShadowSeq side) :
    rwLen (certLitInSide u hmem hside).1 ≤ 60 + seqWidth side + 10 * termLen u := by
  unfold certLitInSide; rw [certWk_rwLen]
  have ht := certLitTaut_rwLen_le (.mem u 0) rfl
  have h1 := seqWidth_cons_le (.mem u 0) side
  simp only [nnfLen] at ht h1 ⊢; omega

private def certLiftW1 {side : List NNFForm} (a : NNFForm) (hns : noShadowingNNF [] [] a = true)
    (hside : noShadowSeq side) (hsub : ∀ q ∈ w1Side, q ∈ side)
    (p : CertRW (a :: w1Side)) : CertRW (a :: side) :=
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf ⊢
    rcases hf with rfl | hm; exact Or.inl rfl; exact Or.inr (hsub f hm))
    (noShadowSeq_cons_of hns hside) p

private theorem certLiftW1_rwLen_le {side : List NNFForm} (a : NNFForm) (hns : noShadowingNNF [] [] a = true)
    (hside : noShadowSeq side) (hsub : ∀ q ∈ w1Side, q ∈ side)
    (p : CertRW (a :: w1Side)) :
    rwLen (certLiftW1 a hns hside hsub p).1 ≤ rwLen p.1 + 30 + seqWidth side + nnfLen a := by
  unfold certLiftW1; rw [certWk_rwLen]
  have h1 := seqWidth_cons_le a side
  omega

private def certLiftEmpty {side : List NNFForm} (a : NNFForm) (hns : noShadowingNNF [] [] a = true)
    (hside : noShadowSeq side) (p : CertRW [a]) : CertRW (a :: side) :=
  certWk (fun f hf => by simp at hf; subst hf; exact List.mem_cons_self)
    (noShadowSeq_cons_of hns hside) p

private theorem certLiftEmpty_rwLen_le {side : List NNFForm} (a : NNFForm) (hns : noShadowingNNF [] [] a = true)
    (hside : noShadowSeq side) (p : CertRW [a]) :
    rwLen (certLiftEmpty a hns hside p).1 ≤ rwLen p.1 + 30 + seqWidth side + nnfLen a := by
  unfold certLiftEmpty; rw [certWk_rwLen]
  have h1 := seqWidth_cons_le a side
  omega

/-- Generic `∀ 0` closer on `w1Side` for any body `f` with `10 ∉ freeVarsNNF f`. -/
private def certCloseAll1 (f : NNFForm) (hns : noShadowingNNF [] [] (.all 0 f) = true)
    (hfree : freeForTermNNF 0 (.var 10) f = true) (h10 : 10 ∉ freeVarsNNF f)
    (p : CertRW (substNNF 0 (.var 10) f :: w1Side)) : CertRW (.all 0 f :: w1Side) :=
  certAllNumStep 0 f 10 hns hfree (w1Side_closed 10)
    (by simp [freeVarsNNF]; exact h10) w1Side_noShadowSeq p

private theorem certCloseAll1_rwLen_le (f : NNFForm) (hns : noShadowingNNF [] [] (.all 0 f) = true)
    (hfree : freeForTermNNF 0 (.var 10) f = true) (h10 : 10 ∉ freeVarsNNF f)
    (hfLen : nnfLen f ≤ 2000) (p : CertRW (substNNF 0 (.var 10) f :: w1Side)) :
    rwLen (certCloseAll1 f hns hfree h10 p).1 ≤ rwLen p.1 + 1000000 := by
  unfold certCloseAll1; rw [certAllNumStep_rwLen]
  have hsw := seqWidth_w1Side_le
  have h1 := seqWidth_cons_le (.all 0 f) w1Side
  simp only [nnfLen] at h1 ⊢; omega

/-- Generic `∀ 0 ∀ 1` closer on `w1Side` for any body `f` with `10, 11 ∉ freeVarsNNF f`. -/
private def certCloseAll2 (f : NNFForm) (hns : noShadowingNNF [] [] (.all 0 (.all 1 f)) = true)
    (hns1 : noShadowingNNF [] [] (.all 1 (substNNF 0 (.var 10) f)) = true)
    (hfree0 : freeForTermNNF 0 (.var 10) (.all 1 f) = true)
    (hfree1 : freeForTermNNF 1 (.var 11) (substNNF 0 (.var 10) f) = true)
    (h10 : 10 ∉ freeVarsNNF f) (h11 : 11 ∉ freeVarsNNF (substNNF 0 (.var 10) f))
    (p : CertRW (substNNF 1 (.var 11) (substNNF 0 (.var 10) f) :: w1Side)) :
    CertRW (.all 0 (.all 1 f) :: w1Side) :=
  let p1 : CertRW (.all 1 (substNNF 0 (.var 10) f) :: w1Side) :=
    certAllNumStep 1 (substNNF 0 (.var 10) f) 11 hns1 hfree1 (w1Side_closed 11)
      (by simp [freeVarsNNF]; exact h11) w1Side_noShadowSeq p
  certAllNumStep 0 (.all 1 f) 10 hns hfree0 (w1Side_closed 10)
    (by simp [freeVarsNNF]; exact h10) w1Side_noShadowSeq
    (certCast (by simp [substNNF]) p1)

private theorem certCloseAll2_rwLen_le (f : NNFForm)
    (hns : noShadowingNNF [] [] (.all 0 (.all 1 f)) = true)
    (hns1 : noShadowingNNF [] [] (.all 1 (substNNF 0 (.var 10) f)) = true)
    (hfree0 : freeForTermNNF 0 (.var 10) (.all 1 f) = true)
    (hfree1 : freeForTermNNF 1 (.var 11) (substNNF 0 (.var 10) f) = true)
    (h10 : 10 ∉ freeVarsNNF f) (h11 : 11 ∉ freeVarsNNF (substNNF 0 (.var 10) f))
    (hfLen : nnfLen f ≤ 2000) (hf1Len : nnfLen (substNNF 0 (.var 10) f) ≤ 25000)
    (p : CertRW (substNNF 1 (.var 11) (substNNF 0 (.var 10) f) :: w1Side)) :
    rwLen (certCloseAll2 f hns hns1 hfree0 hfree1 h10 h11 p).1 ≤ rwLen p.1 + 2000000 := by
  unfold certCloseAll2; dsimp only
  rw [certAllNumStep_rwLen, certCast_rwLen, certAllNumStep_rwLen]
  have hsw := seqWidth_w1Side_le
  have h1 := seqWidth_cons_le (.all 0 (.all 1 f)) w1Side
  have h2 := seqWidth_cons_le (.all 1 (substNNF 0 (.var 10) f)) w1Side
  simp only [nnfLen] at h1 h2 ⊢; omega

/-- Generic `∀ 0 ∀ 1 ∀ 2` closer on `w1Side` for `.ex 5 (.mem u 0)`. -/
private def certCloseAll3Ex (u : Term)
    (h10 : 10 ∉ termVars u) (h11 : 11 ∉ termVars u) (h12 : 12 ∉ termVars u)
    (p : CertRW (.ex 5 (.mem (substTerm 2 (.var 12) (substTerm 1 (.var 11) (substTerm 0 (.var 10) u))) 0) :: w1Side)) :
    CertRW (.all 0 (.all 1 (.all 2 (.ex 5 (.mem u 0)))) :: w1Side) :=
  let u1 := substTerm 0 (.var 10) u
  let u2 := substTerm 1 (.var 11) u1
  have h11_u1 : 11 ∉ termVars u1 := fun h => by
    rcases mem_termVars_substTerm 0 (.var 10) u 11 h with hm | hm
    · simp [termVars] at hm
    · exact h11 hm
  have h12_u2 : 12 ∉ termVars u2 := fun h => by
    rcases mem_termVars_substTerm 1 (.var 11) u1 12 h with hm | hm
    · simp [termVars] at hm
    · rcases mem_termVars_substTerm 0 (.var 10) u 12 hm with hm' | hm'
      · simp [termVars] at hm'
      · exact h12 hm'
  let p2 : CertRW (.all 2 (.ex 5 (.mem u2 0)) :: w1Side) :=
    certAllNumStep 2 (.ex 5 (.mem u2 0)) 12 rfl (by simp [freeForTermNNF, termVars]) (w1Side_closed 12)
      (by simp [freeVarsNNF]; exact h12_u2) w1Side_noShadowSeq
      (certCast (by simp [substNNF, u2, u1]) p)
  let p1 : CertRW (.all 1 (.all 2 (.ex 5 (.mem u1 0))) :: w1Side) :=
    certAllNumStep 1 (.all 2 (.ex 5 (.mem u1 0))) 11 rfl (by simp [freeForTermNNF, termVars]) (w1Side_closed 11)
      (by simp [freeVarsNNF]; exact h11_u1) w1Side_noShadowSeq
      (certCast (by simp [substNNF, u2]) p2)
  certAllNumStep 0 (.all 1 (.all 2 (.ex 5 (.mem u 0)))) 10 rfl (by simp [freeForTermNNF, termVars])
    (w1Side_closed 10) (by simp [freeVarsNNF]; exact h10) w1Side_noShadowSeq
    (certCast (by simp [substNNF, u1]) p1)

private theorem certCloseAll3Ex_rwLen_le (u : Term)
    (h10 : 10 ∉ termVars u) (h11 : 11 ∉ termVars u) (h12 : 12 ∉ termVars u)
    (huLen : termLen u ≤ 1000)
    (p : CertRW (.ex 5 (.mem (substTerm 2 (.var 12) (substTerm 1 (.var 11) (substTerm 0 (.var 10) u))) 0) :: w1Side)) :
    rwLen (certCloseAll3Ex u h10 h11 h12 p).1 ≤ rwLen p.1 + 3500000 := by
  unfold certCloseAll3Ex; dsimp only
  rw [certAllNumStep_rwLen, certCast_rwLen, certAllNumStep_rwLen, certCast_rwLen,
      certAllNumStep_rwLen, certCast_rwLen]
  have hsw := seqWidth_w1Side_le
  have hu1 : termLen (substTerm 0 (.var 10) u) ≤ termLen u * 12 := by
    have h := termLen_substTermFrom_le 0 [.var 10] u
      (fun t ht => by simp at ht; subst ht; exact highVars_var (by omega)) (by decide)
    simpa [substTermFrom, maxTermLen, termLen] using h
  have hu2 : termLen (substTerm 1 (.var 11) (substTerm 0 (.var 10) u)) ≤ termLen u * 13 := by
    have h := termLen_substTermFrom_le 0 [.var 10, .var 11] u
      (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> exact highVars_var (by omega)) (by decide)
    simpa [substTermFrom, maxTermLen, termLen] using h
  have h1 := seqWidth_cons_le (.all 0 (.all 1 (.all 2 (.ex 5 (.mem u 0))))) w1Side
  have h2 := seqWidth_cons_le (.all 1 (.all 2 (.ex 5 (.mem (substTerm 0 (.var 10) u) 0)))) w1Side
  have h3 := seqWidth_cons_le (.all 2 (.ex 5 (.mem (substTerm 1 (.var 11) (substTerm 0 (.var 10) u)) 0))) w1Side
  simp only [nnfLen] at h1 h2 h3 ⊢; omega

/-- Instantiate `∀ 0, ∃ 5, u(0, 5) ∈ V_0` to any `highVars a` in `w1Side`. -/
private def certInstAll1Ex (u a : Term) (ha : highVars a)
    (pAll : CertRW (.all 0 (.ex 5 (.mem u 0)) :: w1Side)) :
    CertRW (.ex 5 (.mem (substTerm 0 a u) 0) :: w1Side) :=
  have hfree : freeForTermNNF 0 a (.ex 5 (.mem u 0)) = true := by
    simp only [freeForTermNNF]; split
    · rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨fun hm => by have := ha 5 hm; omega, trivial⟩
  certCast (by simp [substNNF])
    (certAllInst1Side 0 (.ex 5 (.mem u 0)) a rfl rfl hfree w1Side_noShadowSeq
      (certCast (by simp [substNNF, dualNNF]) (certExMemTaut 5 (substTerm 0 a u))) pAll)

private theorem certInstAll1Ex_rwLen_le (u a : Term) (ha : highVars a)
    (huLen : termLen u ≤ 1000) (haLen : termLen a ≤ 40)
    (pAll : CertRW (.all 0 (.ex 5 (.mem u 0)) :: w1Side)) :
    rwLen (certInstAll1Ex u a ha pAll).1 ≤ rwLen pAll.1 + 3000000 := by
  unfold certInstAll1Ex; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (certAllInst1Side_rwLen_le _ _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen]
  have hsw := seqWidth_w1Side_le
  have ht := certExMemTaut_rwLen_le 5 (substTerm 0 a u)
  have hsub := termLen_substTerm_le 0 a u
  have hmul : termLen u * max (termLen a) 1 ≤ 40000 :=
    Nat.mul_le_mul huLen (show max (termLen a) 1 ≤ 40 by omega)
  simp only [substNNF, show (5 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, nnfLen] at ht ⊢; omega

/-- Instantiate `∀ 0 ∀ 1, ∃ 5, u(0, 1, 5) ∈ V_0` to any `highVars a, b` in `w1Side`. -/
private def certInstAll2Ex (u a b : Term) (ha : highVars a) (hb : highVars b)
    (pAll : CertRW (.all 0 (.all 1 (.ex 5 (.mem u 0))) :: w1Side)) :
    CertRW (.ex 5 (.mem (substTerm 1 b (substTerm 0 a u)) 0) :: w1Side) :=
  have hfree0 : freeForTermNNF 0 a (.all 1 (.ex 5 (.mem u 0))) = true := by
    simp only [freeForTermNNF]; split
    · rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨fun hm => by have := ha 1 hm; omega, ?_⟩
      split
      · rfl
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨fun hm => by have := ha 5 hm; omega, trivial⟩
  have hfree1 : freeForTermNNF 1 b (substNNF 0 a (.ex 5 (.mem u 0))) = true := by
    simp only [substNNF, show (5 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, freeForTermNNF]
    split
    · rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨fun hm => by have := hb 5 hm; omega, trivial⟩
  certCast (by simp [substNNF])
    (certAllInst2Side (.ex 5 (.mem u 0)) a b rfl rfl hfree0 hfree1 w1Side_noShadowSeq
      (certCast (by simp [substNNF, dualNNF]) (certExMemTaut 5 (substTerm 1 b (substTerm 0 a u)))) pAll)

private theorem certInstAll2Ex_rwLen_le (u a b : Term) (ha : highVars a) (hb : highVars b)
    (huLen : termLen u ≤ 1000) (haLen : termLen a ≤ 40) (hbLen : termLen b ≤ 40)
    (pAll : CertRW (.all 0 (.all 1 (.ex 5 (.mem u 0))) :: w1Side)) :
    rwLen (certInstAll2Ex u a b ha hb pAll).1 ≤ rwLen pAll.1 + 4500000 := by
  unfold certInstAll2Ex; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (certAllInst2Side_rwLen_le _ _ _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen]
  have hsw := seqWidth_w1Side_le
  have ht := certExMemTaut_rwLen_le 5 (substTerm 1 b (substTerm 0 a u))
  have hsub1 : termLen (substTerm 0 a u) ≤ 40000 := by
    have h := termLen_substTerm_le 0 a u
    have hm : termLen u * max (termLen a) 1 ≤ 40000 :=
      Nat.mul_le_mul huLen (show max (termLen a) 1 ≤ 40 by omega)
    omega
  have hsub2 : termLen (substTerm 1 b (substTerm 0 a u)) ≤ 40000 := by
    have h := termLen_substTermFrom_le 0 [a, b] u
      (fun t ht => by simp at ht; rcases ht with rfl | rfl; exact ha; exact hb) (by simp)
    have hM : maxTermLen [a, b] ≤ 40 :=
      maxTermLen_le_of_all (M := 40) (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> omega)
    have hm : termLen u * maxTermLen [a, b] ≤ 40000 := Nat.mul_le_mul huLen hM
    simpa [substTermFrom] using Nat.le_trans h hm
  simp only [substNNF, show (5 == 0) = false from rfl, show (5 == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, nnfLen] at ht ⊢
  omega

/-- Lifted PA semiring identities into `w1Side` for any term `t`:
    `0 + t = t`, `0 * t = 0`, `1 * t = t`, `t + 0 = t`, `t * 0 = 0`. -/
private def certAddZeroLeftW1 (t : Term) : CertRW (.eq (.add .zero t) t :: w1Side) :=
  certCast (by simp [substNNF, substTerm])
    (certAllInst1Side 0 (.eq (.add .zero (.var 0)) (.var 0)) t rfl rfl rfl w1Side_noShadowSeq
      (certLitTaut _ rfl)
      (certLiftEmpty _ rfl w1Side_noShadowSeq certAddZeroLeft))

private theorem certAddZeroLeftW1_rwLen_le (t : Term) (ht : termLen t ≤ 40) :
    rwLen (certAddZeroLeftW1 t).1 ≤ 2500000 := by
  unfold certAddZeroLeftW1; rw [certCast_rwLen]
  refine Nat.le_trans (certAllInst1Side_rwLen_le _ _ _ _ _ _ _ _ _) ?_
  simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLiftEmpty_rwLen_le _ _ _ _) _) ?_
  have hp := certAddZeroLeft_rwLen_lt
  rw [show rwLen (Γ := [.all 0 (.eq (.add .zero (.var 0)) (.var 0))]) certAddZeroLeft.1 =
      rwLen certAddZeroLeft.1 from rfl]
  have hsw := seqWidth_w1Side_le
  have hlt := certLitTaut_rwLen_le (substNNF 0 t (.eq (.add .zero (.var 0)) (.var 0))) rfl
  generalize rwLen certAddZeroLeft.1 = r0 at hp ⊢
  simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at hlt ⊢; omega

private def certMulZeroLeftW1 (t : Term) : CertRW (.eq (.mul .zero t) .zero :: w1Side) :=
  certCast (by simp [substNNF, substTerm])
    (certAllInst1Side 0 (.eq (.mul .zero (.var 0)) .zero) t rfl rfl rfl w1Side_noShadowSeq
      (certLitTaut _ rfl)
      (certLiftEmpty _ rfl w1Side_noShadowSeq certMulZeroLeft))

private theorem certMulZeroLeftW1_rwLen_le (t : Term) (ht : termLen t ≤ 40) :
    rwLen (certMulZeroLeftW1 t).1 ≤ 2500000 := by
  unfold certMulZeroLeftW1; rw [certCast_rwLen]
  refine Nat.le_trans (certAllInst1Side_rwLen_le _ _ _ _ _ _ _ _ _) ?_
  simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLiftEmpty_rwLen_le _ _ _ _) _) ?_
  have hp := certMulZeroLeft_rwLen_lt
  rw [show rwLen (Γ := [.all 0 (.eq (.mul .zero (.var 0)) .zero)]) certMulZeroLeft.1 =
      rwLen certMulZeroLeft.1 from rfl]
  have hsw := seqWidth_w1Side_le
  have hlt := certLitTaut_rwLen_le (substNNF 0 t (.eq (.mul .zero (.var 0)) .zero)) rfl
  generalize rwLen certMulZeroLeft.1 = r0 at hp ⊢
  simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at hlt ⊢; omega

private def certMulOneLeftW1 (t : Term) : CertRW (.eq (.mul (.succ .zero) t) t :: w1Side) :=
  certCast (by simp [substNNF, substTerm])
    (certAllInst1Side 0 (.eq (.mul (.succ .zero) (.var 0)) (.var 0)) t rfl rfl rfl w1Side_noShadowSeq
      (certLitTaut _ rfl)
      (certLiftEmpty _ rfl w1Side_noShadowSeq certMulOneLeft))

private theorem certMulOneLeftW1_rwLen_le (t : Term) (ht : termLen t ≤ 40) :
    rwLen (certMulOneLeftW1 t).1 ≤ 4500000 := by
  unfold certMulOneLeftW1; rw [certCast_rwLen]
  refine Nat.le_trans (certAllInst1Side_rwLen_le _ _ _ _ _ _ _ _ _) ?_
  simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLiftEmpty_rwLen_le _ _ _ _) _) ?_
  have hp := certMulOneLeft_rwLen_lt
  rw [show rwLen (Γ := [.all 0 (.eq (.mul (.succ .zero) (.var 0)) (.var 0))]) certMulOneLeft.1 =
      rwLen certMulOneLeft.1 from rfl]
  have hsw := seqWidth_w1Side_le
  have hlt := certLitTaut_rwLen_le (substNNF 0 t (.eq (.mul (.succ .zero) (.var 0)) (.var 0))) rfl
  generalize rwLen certMulOneLeft.1 = r0 at hp ⊢
  simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at hlt ⊢; omega

/-! ### Part 2.6: Induction 2 (`h157` = `mul`), Induction 3 (`h27` = `pred`), Induction 4 (`h50` = `zero`, `h17` = `positive`) -/

/-- `h62`: `g62 a b c (c + a)` (clause 19 from `h74, h72, h67`). -/
def certH62 (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c) :
    CertRW (gAtom3 62 a b c (.add c a) :: w1Side) :=
  let ts := [a, b, c, c, a, .add c a]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact ha
    · exact highVars_add hc ha
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  have h0 : CertRW (substFrom 0 ts (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 3)) :: w1Side) :=
    certCast (by simp only [ts, gAtom3, substFrom_mem, substTermFrom_gTerm3,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl, substTermFrom_3 hts hbl])
      (certH74 a b c ha hb hc)
  have h1 : CertRW (substFrom 0 ts (gAtom3 72 (.var 0) (.var 1) (.var 2) (.var 4)) :: w1Side) :=
    certCast (by simp only [ts, gAtom3, substFrom_mem, substTermFrom_gTerm3,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl, substTermFrom_4 hts hbl])
      (certH72 a b c ha hb hc)
  have h2 : CertRW (substFrom 0 ts (gAtom2 67 (.var 3) (.var 4) (.var 5)) :: w1Side) :=
    certCast (by simp only [ts, gAtom2, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_3 hts hbl, substTermFrom_4 hts hbl, substTermFrom_5 hts hbl])
      (certH67 c a hc ha)
  certCast (by simp only [ts, gAtom3, substFrom_mem, substTermFrom_gTerm3,
    substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl, substTermFrom_5 hts hbl])
    (certClause3Use ts (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom3 72 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 67 (.var 3) (.var 4) (.var 5))
      (gAtom3 62 (.var 0) (.var 1) (.var 2) (.var 5)) rfl rfl rfl rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_19])) w1Side_noShadowSeq h0 h1 h2)

theorem certH62_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 18) (hlb : termLen b ≤ 18) (hlc : termLen c ≤ 29) :
    rwLen (certH62 a b c ha hb hc).1 ≤ 105000000 := by
  unfold certH62; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (w1_c3_bound rfl rfl rfl rfl _ _ _ _ _ _ (by simp)
    (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by
      simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · simp only [termLen]; omega))
    (by rw [nnfLen_gAtom3]; simp [termLen]) (by rw [nnfLen_gAtom3]; simp [termLen])
    (by rw [nnfLen_gAtom2]; simp [termLen]) (by rw [nnfLen_gAtom3]; simp [termLen])) ?_
  rw [certCast_rwLen, certCast_rwLen, certCast_rwLen]
  have r0 := certH74_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)
  have r1 := certH72_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)
  have r2 := certH67_rwLen_le c a hc ha (by omega) (by omega)
  generalize rwLen (certH74 a b c ha hb hc).1 = n0 at r0 ⊢
  generalize rwLen (certH72 a b c ha hb hc).1 = n1 at r1 ⊢
  generalize rwLen (certH67 c a hc ha).1 = n2 at r2 ⊢
  omega

/-- **Induction 2 (`h157` / `D4GeometryArithmetic.mul`)**:
    `∀ v0 ∀ v1, gAtom2 157 v0 v1 (v0 * v1)` derived directly from `w1Side` + PA `mulzero`/`mulsucc`! -/
def h157MulForm : NNFForm := .all 0 (.all 1 (gAtom2 157 (.var 0) (.var 1) (.mul (.var 0) (.var 1))))

private def certH157_base : CertRW (gAtom2 157 (.var 10) .zero (.mul (.var 10) .zero) :: w1Side) :=
  let h10 : highVars (.var 10) := highVars_var (by omega)
  let ts := [.var 10, .zero]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; rcases ht with rfl | rfl; exact h10; exact highVars_zero
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  have hp0 : CertRW (substFrom 0 ts (gAtom1 28 (.var 0) (.var 1)) :: w1Side) :=
    certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl]) (certH28 (.var 10) h10)
  let pRaw : CertRW (gAtom2 157 (.var 10) .zero .zero :: w1Side) :=
    certCast (by simp only [ts, gAtom2, substFrom_mem, substTermFrom_gTerm2, substTermFrom_zero,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certClause1Use ts (gAtom1 28 (.var 0) (.var 1)) (gAtom2 157 (.var 0) .zero (.var 1))
        rfl rfl hts hbl (mem_w1Side (by simp [ts, w1Clauses51, w1c_17])) w1Side_noShadowSeq hp0)
  certCast (by simp [gAtom2, substTerm_gTerm2, substTerm])
    (certMemEqTransferBack 17 (gTerm2 157 (.var 10) .zero (.var 17)) (.mul (.var 10) .zero) .zero
      w1Side_noShadowSeq (certMulZeroW1 10)
      (certCast (by simp [gAtom2, substTerm_gTerm2, substTerm]) pRaw))

private theorem certH157_base_rwLen_le : rwLen certH157_base.1 ≤ 14000000 := by
  unfold certH157_base; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (certMemEqTransferBack_rwLen_le _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right
    (w1_c1_bound rfl rfl _ _ _ _ (by simp) (by decide)
      (by rw [nnfLen_gAtom1]; simp [termLen]) (by rw [nnfLen_gAtom2]; simp [termLen])) _) _) ?_
  rw [certCast_rwLen]
  have h28 := certH28_rwLen_le (.var 10) (highVars_var (by omega)) (by decide)
  have hmz := certMulZeroW1_rwLen_le 10 (by omega)
  have hsw := seqWidth_w1Side_le
  have ht1 : termLen (gTerm2 157 (.var 10) .zero (.var 17)) ≤ 1100 := by rw [termLen_gTerm2]; simp [termLen]
  have ht2 : termLen (substTerm 17 (.mul (.var 10) .zero) (gTerm2 157 (.var 10) .zero (.var 17))) ≤ 1200 := by
    simp only [substTerm_gTerm2, substTerm, show (10 == 17) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]; rw [termLen_gTerm2]; simp [termLen]
  have ht3 : termLen (substTerm 17 .zero (gTerm2 157 (.var 10) .zero (.var 17))) ≤ 1200 := by
    simp only [substTerm_gTerm2, substTerm, show (10 == 17) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]; rw [termLen_gTerm2]; simp [termLen]
  generalize rwLen (certMulZeroW1 10).1 = r1 at hmz ⊢
  generalize rwLen (certH28 (.var 10) _).1 = r2 at h28 ⊢
  simp only [termLen] at ht1 ht2 ht3 ⊢; omega

private def certH157_step :
    CertRW (.nmem (gTerm2 157 (.var 10) (.var 11) (.mul (.var 10) (.var 11))) 0 ::
            gAtom2 157 (.var 10) (.succ (.var 11)) (.mul (.var 10) (.succ (.var 11))) :: w1Side) :=
  let v10 := Term.var 10; let v11 := Term.var 11; let p := Term.mul v10 v11
  have h10 : highVars v10 := highVars_var (by omega)
  have h11 : highVars v11 := highVars_var (by omega)
  have hp : highVars p := highVars_mul h10 h11
  let side' := .nmem (gTerm2 157 v10 v11 p) 0 :: w1Side
  have hside' : noShadowSeq side' := noShadowSeq_cons_of rfl w1Side_noShadowSeq
  let ts := [v10, v11, p, .add p v10]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl | rfl; exact h10; exact h11; exact hp; exact highVars_add hp h10
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  let pIH : CertRW (substFrom 0 ts (gAtom2 157 (.var 0) (.var 1) (.var 2)) :: side') :=
    certCast (by simp only [ts, side', gAtom2, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl])
      (certLitInSide (gTerm2 157 v10 v11 p) List.mem_cons_self hside')
  let p62 : CertRW (substFrom 0 ts (gAtom3 62 (.var 0) (.var 1) (.var 2) (.var 3)) :: side') :=
    certCast (by simp only [ts, gAtom3, substFrom_mem, substTermFrom_gTerm3,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl, substTermFrom_3 hts hbl])
      (certLiftW1 _ rfl hside' (fun _ h => List.mem_cons_of_mem _ h) (certH62 v10 v11 p h10 h11 hp))
  let pRaw : CertRW (gAtom2 157 v10 (.succ v11) (.add p v10) :: side') :=
    certCast (by simp only [ts, side', gAtom2, substFrom_mem, substTermFrom_gTerm2, substTermFrom_succ,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_3 hts hbl])
      (certClause2Use ts (gAtom2 157 (.var 0) (.var 1) (.var 2))
        (gAtom3 62 (.var 0) (.var 1) (.var 2) (.var 3))
        (gAtom2 157 (.var 0) (.succ (.var 1)) (.var 3)) rfl rfl rfl hts hbl
        (List.mem_cons_of_mem _ (mem_w1Side (by simp [ts, w1Clauses51, w1c_20]))) hside' pIH p62)
  let pRes : CertRW (gAtom2 157 v10 (.succ v11) (.mul v10 (.succ v11)) :: side') :=
    certCast (by simp [gAtom2, substTerm_gTerm2, substTerm, v10, v11])
      (certMemEqTransferBack 17 (gTerm2 157 v10 (.succ v11) (.var 17))
        (.mul v10 (.succ v11)) (.add p v10) hside'
        (certLiftW1 _ rfl hside' (fun _ h => List.mem_cons_of_mem _ h) (certMulSuccW1 10 11))
        (certCast (by simp [gAtom2, substTerm_gTerm2, substTerm, v10, v11]) pRaw))
  certWkSwap2 rfl rfl w1Side_noShadowSeq pRes

private theorem certH157_step_rwLen_le : rwLen certH157_step.1 ≤ 130000000 := by
  unfold certH157_step; dsimp only
  rw [certWkSwap2, certWk_rwLen, certCast_rwLen]
  refine Nat.le_trans (certMemEqTransferBack_rwLen_le _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have hsw0 := seqWidth_w1Side_le
  have hsw1 := seqWidth_cons_le (.nmem (gTerm2 157 (.var 10) (.var 11) (.mul (.var 10) (.var 11))) 0) w1Side
  have hgt_ih : termLen (gTerm2 157 (.var 10) (.var 11) (.mul (.var 10) (.var 11))) ≤ 1100 := by
    rw [termLen_gTerm2]; simp [termLen]
  have hsw1' : seqWidth (.nmem (gTerm2 157 (.var 10) (.var 11) (.mul (.var 10) (.var 11))) 0 :: w1Side) ≤ 430000 := by
    simp only [nnfLen] at hsw1; omega
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right
    (side_c2_bound rfl rfl rfl _ _ _ _ _ _ hsw1' (by simp)
      (maxTermLen_le_of_all (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> decide))
      (by rw [nnfLen_gAtom2]; simp [termLen]) (by rw [nnfLen_gAtom3]; simp [termLen])
      (by rw [nnfLen_gAtom2]; simp [termLen])) _) _) ?_
  rw [certCast_rwLen, certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (certLiftW1_rwLen_le _ _ _ _ _) _) ?_
  have hlit := certLitInSide_rwLen_le (gTerm2 157 (.var 10) (.var 11) (.mul (.var 10) (.var 11)))
    List.mem_cons_self (noShadowSeq_cons_of rfl w1Side_noShadowSeq)
  have hlift62 := certLiftW1_rwLen_le
    (gAtom3 62 (.var 10) (.var 11) (.mul (.var 10) (.var 11)) (.add (.mul (.var 10) (.var 11)) (.var 10)))
    rfl (noShadowSeq_cons_of (f := .nmem (gTerm2 157 (.var 10) (.var 11) (.mul (.var 10) (.var 11))) 0) rfl w1Side_noShadowSeq)
    (fun _ h => List.mem_cons_of_mem _ h)
    (certH62 (.var 10) (.var 11) (.mul (.var 10) (.var 11))
      (highVars_var (by omega)) (highVars_var (by omega))
      (highVars_mul (highVars_var (by omega)) (highVars_var (by omega))))
  have h62 := certH62_rwLen_le (.var 10) (.var 11) (.mul (.var 10) (.var 11))
    (highVars_var (by omega)) (highVars_var (by omega))
    (highVars_mul (highVars_var (by omega)) (highVars_var (by omega)))
    (by decide) (by decide) (by decide)
  have hms := certMulSuccW1_rwLen_le 10 11 (by omega) (by omega)
  have hgt_u : termLen (gTerm2 157 (.var 10) (.succ (.var 11)) (.var 17)) ≤ 1100 := by
    rw [termLen_gTerm2]; simp [termLen]
  have hgt_s : termLen (substTerm 17 (.mul (.var 10) (.succ (.var 11))) (gTerm2 157 (.var 10) (.succ (.var 11)) (.var 17))) ≤ 1300 := by
    simp only [substTerm_gTerm2, substTerm, show (10 == 17) = false from rfl, show (11 == 17) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rw [termLen_gTerm2]; simp [termLen]
  have hgt_t : termLen (substTerm 17 (.add (.mul (.var 10) (.var 11)) (.var 10)) (gTerm2 157 (.var 10) (.succ (.var 11)) (.var 17))) ≤ 1300 := by
    simp only [substTerm_gTerm2, substTerm, show (10 == 17) = false from rfl, show (11 == 17) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rw [termLen_gTerm2]; simp [termLen]
  have hlen62 : nnfLen (gAtom3 62 (.var 10) (.var 11) (.mul (.var 10) (.var 11)) (.add (.mul (.var 10) (.var 11)) (.var 10))) ≤ 1500 := by
    rw [nnfLen_gAtom3]; simp [termLen]
  generalize rwLen (certMulSuccW1 10 11).1 = r1 at hms ⊢
  generalize rwLen (certLitInSide (gTerm2 157 (.var 10) (.var 11) (.mul (.var 10) (.var 11))) _ _).1 = rlit at hlit ⊢
  generalize rwLen (certLiftW1 _ _ _ _ (certH62 _ _ _ _ _ _)).1 = rlift62 at hlift62 ⊢
  generalize rwLen (certH62 _ _ _ _ _ _).1 = r2 at h62 hlift62
  simp only [nnfLen, termLen] at hgt_ih hgt_u hgt_s hgt_t hlen62 hlit hlift62 ⊢
  omega

/-- **Certified Universal `mul` Graph Realization (`h157`)**: `∀ v0 ∀ v1, gAtom2 157 v0 v1 (v0 * v1)`. -/
def certH157_all : CertRW (h157MulForm :: w1Side) :=
  let t := gTerm2 157 (.var 10) (.var 11) (.mul (.var 10) (.var 11))
  let pInd : CertRW (.all 11 (.mem t 0) :: w1Side) :=
    certMemIndSideBound 11 t w1Side_noShadowSeq (w1Side_closed 11) w1Side_noSet1
      (certCast (by simp [t, gAtom2, substTerm_gTerm2, substTerm]) certH157_base)
      (certCast (by simp [t, gAtom2, substTerm_gTerm2, substTerm]) certH157_step)
  certCloseAll2Mem (gTerm2 157 (.var 0) (.var 1) (.mul (.var 0) (.var 1)))
    (not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [t, substTerm_gTerm2, substTerm]) pInd)

def certH157_via_D4MemIndSide : CertRW (h157MulForm :: w1Side) :=
  let t := gTerm2 157 (.var 10) (.var 11) (.mul (.var 10) (.var 11))
  let pInd : CertRW (.all 11 (.mem t 0) :: w1Side) :=
    certMemIndSide 11 t w1Side_noShadowSeq (w1Side_closed 11) w1Side_noSet1
      (certCast (by simp [t, gAtom2, substTerm_gTerm2, substTerm]) certH157_base)
      (certCast (by simp [t, gAtom2, substTerm_gTerm2, substTerm]) certH157_step)
  certCloseAll2Mem (gTerm2 157 (.var 0) (.var 1) (.mul (.var 0) (.var 1)))
    (not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [t, substTerm_gTerm2, substTerm]) pInd)

theorem certH157_all_rwLen_le : rwLen certH157_all.1 ≤ 170000000 := by
  unfold certH157_all; dsimp only
  refine Nat.le_trans (certCloseAll2Mem_rwLen_le _ _ _ (by rw [termLen_gTerm2]; simp [termLen]) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (certMemIndSideBound_rwLen_le _ _ _ _ _ _ _) _) ?_
  rw [certCast_rwLen, certCast_rwLen]
  have hb := certH157_base_rwLen_le
  have hs := certH157_step_rwLen_le
  have hsw := seqWidth_w1Side_le
  have ht1 : termLen (gTerm2 157 (.var 10) (.var 11) (.mul (.var 10) (.var 11))) ≤ 1100 := by
    rw [termLen_gTerm2]; simp [termLen]
  have ht2 : termLen (substTerm 11 .zero (gTerm2 157 (.var 10) (.var 11) (.mul (.var 10) (.var 11)))) ≤ 1100 := by
    simp only [substTerm_gTerm2, substTerm, show (10 == 11) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]; rw [termLen_gTerm2]; simp [termLen]
  have ht3 : termLen (substTerm 11 (.succ (.var 11)) (gTerm2 157 (.var 10) (.var 11) (.mul (.var 10) (.var 11)))) ≤ 1200 := by
    simp only [substTerm_gTerm2, substTerm, show (10 == 11) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]; rw [termLen_gTerm2]; simp [termLen]
  generalize rwLen certH157_base.1 = rb at hb ⊢
  generalize rwLen certH157_step.1 = rs at hs ⊢
  omega

/-- Parametric instantiation of `h157` (`mul`): `gAtom2 157 a b (a * b)` for any `highVars a, b`. -/
def certH157 (a b : Term) (ha : highVars a) (_hb : highVars b) :
    CertRW (gAtom2 157 a b (.mul a b) :: w1Side) :=
  have hsubEq : substNNF 1 b (substNNF 0 a (gAtom2 157 (.var 0) (.var 1) (.mul (.var 0) (.var 1)))) =
      gAtom2 157 a b (.mul a b) := by
    simp only [gAtom2, substNNF, substTerm_gTerm2, substTerm, beq_self_eq_true,
      show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      substTerm_highVars (by omega : 1 < 10) ha]
  have hfree0 : freeForTermNNF 0 a (.all 1 (gAtom2 157 (.var 0) (.var 1) (.mul (.var 0) (.var 1)))) = true := by
    simp only [gAtom2, freeForTermNNF]; split
    · rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨fun hm => by have := ha 1 hm; omega, trivial⟩
  certCast (by rw [hsubEq])
    (certAllInst2Side (gAtom2 157 (.var 0) (.var 1) (.mul (.var 0) (.var 1))) a b
      rfl rfl hfree0 rfl w1Side_noShadowSeq
      (certLitTaut (substNNF 1 b (substNNF 0 a (gAtom2 157 (.var 0) (.var 1) (.mul (.var 0) (.var 1))))) rfl)
      certH157_all)

theorem certH157_rwLen_le (a b : Term) (ha : highVars a) (hb : highVars b)
    (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) :
    rwLen (certH157 a b ha hb).1 ≤ 175000000 := by
  unfold certH157; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (certAllInst2Side_rwLen_le _ _ _ _ _ _ _ _ _ _) ?_
  have hall : rwLen certH157_all.1 ≤ 170000000 := certH157_all_rwLen_le
  rw [show rwLen (Γ := .all 0 (.all 1 (gAtom2 157 (.var 0) (.var 1) (.mul (.var 0) (.var 1)))) :: w1Side) certH157_all.1 =
      rwLen certH157_all.1 from rfl]
  have hsw := seqWidth_w1Side_le
  have ht := certLitTaut_rwLen_le (substNNF 1 b (substNNF 0 a (gAtom2 157 (.var 0) (.var 1) (.mul (.var 0) (.var 1))))) rfl
  have h1 : nnfLen (gAtom2 157 (.var 0) (.var 1) (.mul (.var 0) (.var 1))) ≤ 700 := by
    rw [nnfLen_gAtom2]; simp [termLen]
  have h2 : nnfLen (substNNF 0 a (gAtom2 157 (.var 0) (.var 1) (.mul (.var 0) (.var 1)))) ≤ 1800 := by
    simp only [substNNF, substTerm_gTerm2, substTerm, beq_self_eq_true,
      show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    change nnfLen (gAtom2 157 a (.var 1) (.mul a (.var 1))) ≤ 1800
    rw [nnfLen_gAtom2]; simp [termLen]; omega
  have h3 : nnfLen (substNNF 1 b (substNNF 0 a (gAtom2 157 (.var 0) (.var 1) (.mul (.var 0) (.var 1))))) ≤ 2300 := by
    simp only [substNNF, substTerm_gTerm2, substTerm, beq_self_eq_true,
      show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      substTerm_highVars (by omega : 1 < 10) ha]
    change nnfLen (gAtom2 157 a b (.mul a b)) ≤ 2300
    rw [nnfLen_gAtom2]; simp [termLen]; omega
  omega

/-- **Induction 3 (`h27` / `D4GeometryArithmetic.pred`)**:
    `g27 0 0`, `∀ v0, ∃ v5, g27 v0 v5` (via `certExIndSide`), and `∀ v0, g27 (S v0) v0`! -/
def certH27_zero : CertRW (gAtom1 27 .zero .zero :: w1Side) :=
  let ts := [Term.zero]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; subst ht; exact highVars_zero
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  have hp0 : CertRW (substFrom 0 ts (gAtom0 105 (.var 0)) :: w1Side) :=
    certCast (by simp only [ts, gAtom0, substFrom_mem, substTermFrom_gTerm0, substTermFrom_0 hts hbl]) certH105
  certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1, substTermFrom_zero,
    substTermFrom_0 hts hbl])
    (certClause1Use ts (gAtom0 105 (.var 0)) (gAtom1 27 .zero (.var 0)) rfl rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_1])) w1Side_noShadowSeq hp0)

theorem certH27_zero_rwLen_le : rwLen certH27_zero.1 ≤ 10000000 := by
  unfold certH27_zero; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (w1_c1_bound rfl rfl _ _ _ _ (by simp) (by decide)
    (by rw [nnfLen_gAtom0]; simp [termLen]) (by rw [nnfLen_gAtom1]; simp [termLen])) ?_
  rw [certCast_rwLen]; exact Nat.le_trans (Nat.add_le_add_right certH105_rwLen_le _) (by decide)

def h27PredForm : NNFForm := .all 0 (.ex 5 (gAtom1 27 (.var 0) (.var 5)))

/-- Rename `.ex 15 (.mem u15 0)` to `.ex 5 (.mem u5 0)` in `w1Side` (where `u15 = substTerm 5 (.var 15) u5`). -/
private def certRenameEx15To5 (u5 : Term) (h15_u5 : 15 ∉ termVars u5)
    (pEx15 : CertRW (.ex 15 (.mem (substTerm 5 (.var 15) u5) 0) :: w1Side)) :
    CertRW (.ex 5 (.mem u5 0) :: w1Side) :=
  let u15 := substTerm 5 (.var 15) u5
  have h15_ex5 : 15 ∉ freeVarsNNF (.ex 5 (.mem u5 0)) := by
    simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
    intro h; exact h15_u5 h.1
  let side' := .nmem u15 0 :: w1Side
  have hside' : noShadowSeq side' := noShadowSeq_cons_of rfl w1Side_noShadowSeq
  let pEx5 : CertRW (.ex 5 (.mem u5 0) :: side') :=
    certExIntro 5 u5 (.var 15) hside' (certLitInSide u15 List.mem_cons_self hside')
  certExElimMem 15 15 u15 (.ex 5 (.mem u5 0)) rfl h15_ex5 (w1Side_closed 15) (fun h => (h rfl).elim)
    w1Side_noShadowSeq pEx15
    (certCast (by rw [substTerm_self]) (certWkSwap2 rfl rfl w1Side_noShadowSeq pEx5))

private theorem certRenameEx15To5_rwLen_le (u5 : Term) (h15_u5 : 15 ∉ termVars u5)
    (huLen : termLen u5 ≤ 15000)
    (pEx15 : CertRW (.ex 15 (.mem (substTerm 5 (.var 15) u5) 0) :: w1Side)) :
    rwLen (certRenameEx15To5 u5 h15_u5 pEx15).1 ≤ rwLen pEx15.1 + 9500000 := by
  unfold certRenameEx15To5; dsimp only
  refine Nat.le_trans (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (certExIntro_rwLen_le _ _ _ _ _) _) _) ?_
  simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (certLitInSide_rwLen_le _ _ _) _) _) ?_
  have hsw := seqWidth_w1Side_le
  have hu15 : termLen (substTerm 5 (.var 15) u5) ≤ termLen u5 * 17 := by
    have h := termLen_substTerm_le 5 (.var 15) u5
    rw [show max (termLen (.var 15)) 1 = 17 from rfl] at h; exact h
  have hsw1 := seqWidth_cons_le (.nmem (substTerm 5 (.var 15) u5) 0) w1Side
  simp only [nnfLen, termLen] at hsw1 ⊢; omega

/-- Close `∀ 10, ∃ 15, u(10, 15) ∈ V_0` into canonical `∀ 0, ∃ 5, u(0, 5) ∈ V_0` in `w1Side`. -/
private def certCloseAll1Ex15 (u : Term) (h10_u : 10 ∉ termVars u) (h15_u : 15 ∉ termVars u)
    (pAll10 : CertRW (.all 10 (.ex 15 (.mem (substTerm 5 (.var 15) (substTerm 0 (.var 10) u)) 0)) :: w1Side)) :
    CertRW (.all 0 (.ex 5 (.mem u 0)) :: w1Side) :=
  let u10 := substTerm 0 (.var 10) u
  let u10_15 := substTerm 5 (.var 15) u10
  have h15_u10 : 15 ∉ termVars u10 := fun h => by
    rcases mem_termVars_substTerm 0 (.var 10) u 15 h with hm | hm
    · simp [termVars] at hm
    · exact h15_u hm
  let pEx15 : CertRW (.ex 15 (.mem u10_15 0) :: w1Side) :=
    certCast (by rw [substNNF_self])
      (certAllInst1Side 10 (.ex 15 (.mem u10_15 0)) (.var 10) rfl rfl
        (by simp [freeForTermNNF, termVars]) w1Side_noShadowSeq
        (certCast (by rw [substNNF_self]; rfl) (certExMemTaut 15 u10_15)) pAll10)
  let pEx5 : CertRW (.ex 5 (.mem u10 0) :: w1Side) := certRenameEx15To5 u10 h15_u10 pEx15
  certCloseAll1 (.ex 5 (.mem u 0)) rfl (by simp [freeForTermNNF, termVars])
    (by simp [freeVarsNNF]; exact h10_u)
    (certCast (by simp [substNNF, u10]) pEx5)

private theorem certCloseAll1Ex15_rwLen_le (u : Term) (h10_u : 10 ∉ termVars u) (h15_u : 15 ∉ termVars u)
    (huLen : termLen u ≤ 1000)
    (pAll10 : CertRW (.all 10 (.ex 15 (.mem (substTerm 5 (.var 15) (substTerm 0 (.var 10) u)) 0)) :: w1Side)) :
    rwLen (certCloseAll1Ex15 u h10_u h15_u pAll10).1 ≤ rwLen pAll10.1 + 19000000 := by
  unfold certCloseAll1Ex15; dsimp only
  have hu10 : termLen (substTerm 0 (.var 10) u) ≤ termLen u * 12 := by
    have h := termLen_substTerm_le 0 (.var 10) u
    rw [show max (termLen (.var 10)) 1 = 12 from rfl] at h; exact h
  have hu10_15 : termLen (substTerm 5 (.var 15) (substTerm 0 (.var 10) u)) ≤ termLen (substTerm 0 (.var 10) u) * 17 := by
    have h := termLen_substTerm_le 5 (.var 15) (substTerm 0 (.var 10) u)
    rw [show max (termLen (.var 15)) 1 = 17 from rfl] at h; exact h
  refine Nat.le_trans (certCloseAll1_rwLen_le _ _ _ _ (by simp [nnfLen]; omega) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (certRenameEx15To5_rwLen_le _ _ (by omega) _) _) ?_
  rw [certCast_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certAllInst1Side_rwLen_le _ _ _ _ _ _ _ _ _) _) ?_
  rw [certCast_rwLen]
  have ht := certExMemTaut_rwLen_le 15 (substTerm 5 (.var 15) (substTerm 0 (.var 10) u))
  have hsw := seqWidth_w1Side_le
  simp only [substNNF_self, nnfLen, termLen] at ht ⊢; omega

/-- Close `∀ 11, ∃ 15, u(10, 11, 15) ∈ V_0` into canonical `∀ 0 ∀ 1, ∃ 5, u(0, 1, 5) ∈ V_0` in `w1Side`. -/
private def certCloseAll2Ex15 (u : Term)
    (h10_u : 10 ∉ termVars u) (h11_u : 11 ∉ termVars u) (h15_u : 15 ∉ termVars u)
    (pAll11 : CertRW (.all 11 (.ex 15 (.mem (substTerm 5 (.var 15) (substTerm 1 (.var 11) (substTerm 0 (.var 10) u))) 0)) :: w1Side)) :
    CertRW (.all 0 (.all 1 (.ex 5 (.mem u 0))) :: w1Side) :=
  let u10 := substTerm 0 (.var 10) u
  let u10_11 := substTerm 1 (.var 11) u10
  let u10_11_15 := substTerm 5 (.var 15) u10_11
  have h11_u10 : 11 ∉ termVars u10 := fun h => by
    rcases mem_termVars_substTerm 0 (.var 10) u 11 h with hm | hm
    · simp [termVars] at hm
    · exact h11_u hm
  have h15_u10_11 : 15 ∉ termVars u10_11 := fun h => by
    rcases mem_termVars_substTerm 1 (.var 11) u10 15 h with hm | hm
    · simp [termVars] at hm
    · rcases mem_termVars_substTerm 0 (.var 10) u 15 hm with hm' | hm'
      · simp [termVars] at hm'
      · exact h15_u hm'
  let pEx15 : CertRW (.ex 15 (.mem u10_11_15 0) :: w1Side) :=
    certCast (by rw [substNNF_self])
      (certAllInst1Side 11 (.ex 15 (.mem u10_11_15 0)) (.var 11) rfl rfl
        (by simp [freeForTermNNF, termVars]) w1Side_noShadowSeq
        (certCast (by rw [substNNF_self]; rfl) (certExMemTaut 15 u10_11_15)) pAll11)
  let pEx5 : CertRW (.ex 5 (.mem u10_11 0) :: w1Side) := certRenameEx15To5 u10_11 h15_u10_11 pEx15
  certCloseAll2 (.ex 5 (.mem u 0)) rfl (by simp [substNNF, noShadowingNNF])
    (by simp [freeForTermNNF, termVars]) (by simp [substNNF, freeForTermNNF, termVars])
    (by simp [freeVarsNNF]; exact h10_u)
    (by simp [substNNF, freeVarsNNF]; exact h11_u10)
    (certCast (by simp [substNNF, u10_11, u10]) pEx5)

private theorem certCloseAll2Ex15_rwLen_le (u : Term)
    (h10_u : 10 ∉ termVars u) (h11_u : 11 ∉ termVars u) (h15_u : 15 ∉ termVars u)
    (huLen : termLen u ≤ 1000)
    (pAll11 : CertRW (.all 11 (.ex 15 (.mem (substTerm 5 (.var 15) (substTerm 1 (.var 11) (substTerm 0 (.var 10) u))) 0)) :: w1Side)) :
    rwLen (certCloseAll2Ex15 u h10_u h11_u h15_u pAll11).1 ≤ rwLen pAll11.1 + 22000000 := by
  unfold certCloseAll2Ex15; dsimp only
  have hu10 : termLen (substTerm 0 (.var 10) u) ≤ termLen u * 12 := by
    have h := termLen_substTerm_le 0 (.var 10) u
    rw [show max (termLen (.var 10)) 1 = 12 from rfl] at h; exact h
  have hu10_11 : termLen (substTerm 1 (.var 11) (substTerm 0 (.var 10) u)) ≤ 13000 := by
    have h := termLen_substTermFrom_le 0 [.var 10, .var 11] u
      (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> exact highVars_var (by omega)) (by decide)
    have h' : termLen (substTerm 1 (.var 11) (substTerm 0 (.var 10) u)) ≤ termLen u * 13 := by
      simpa [substTermFrom, maxTermLen, termLen] using h
    omega
  have hu10_11_15 : termLen (substTerm 5 (.var 15) (substTerm 1 (.var 11) (substTerm 0 (.var 10) u))) ≤ 221000 := by
    have h := termLen_substTerm_le 5 (.var 15) (substTerm 1 (.var 11) (substTerm 0 (.var 10) u))
    rw [show max (termLen (.var 15)) 1 = 17 from rfl] at h; omega
  refine Nat.le_trans (certCloseAll2_rwLen_le _ _ _ _ _ _ _ (by simp [nnfLen]; omega)
    (by simp [substNNF, nnfLen]; omega) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (certRenameEx15To5_rwLen_le _ _ (by omega) _) _) ?_
  rw [certCast_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certAllInst1Side_rwLen_le _ _ _ _ _ _ _ _ _) _) ?_
  rw [certCast_rwLen]
  have ht := certExMemTaut_rwLen_le 15 (substTerm 5 (.var 15) (substTerm 1 (.var 11) (substTerm 0 (.var 10) u)))
  have hsw := seqWidth_w1Side_le
  simp only [substNNF_self, nnfLen, termLen] at ht ⊢; omega

/-- Induction 3 (`h27` = `pred`) step & totality (`∀ v0, ∃ v5, g27 v0 v5`) + exact successor identity `g27 (S v0) v0`. -/
private def certH27_step :
    CertRW (.nmem (gTerm1 27 (.var 10) (.var 15)) 0 ::
            .ex 15 (gAtom1 27 (.succ (.var 10)) (.var 15)) :: w1Side) :=
  let v10 := Term.var 10; let v15 := Term.var 15
  have h10 : highVars v10 := hv10
  have h15 : highVars v15 := hv15
  let side' := .nmem (gTerm1 27 v10 v15) 0 :: w1Side
  have hside' : noShadowSeq side' := noShadowSeq_cons_of rfl w1Side_noShadowSeq
  let ts := [v10, v15, v10]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl; exact h10; exact h15; exact h10
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  let pIH : CertRW (substFrom 0 ts (gAtom1 27 (.var 0) (.var 1)) :: side') :=
    certCast (by simp only [ts, side', gAtom1, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certLitInSide (gTerm1 27 v10 v15) List.mem_cons_self hside')
  let p60 : CertRW (substFrom 0 ts (gAtom2 60 (.var 0) (.var 1) (.var 2)) :: side') :=
    certCast (by simp only [ts, side', gAtom2, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl])
      (certLiftW1 _ rfl hside' (fun _ h => List.mem_cons_of_mem _ h) (certH60 v10 v15 h10 h15))
  let pRaw : CertRW (gAtom1 27 (.succ v10) v10 :: side') :=
    certCast (by simp only [ts, side', gAtom1, substFrom_mem, substTermFrom_gTerm1, substTermFrom_succ,
      substTermFrom_0 hts hbl, substTermFrom_2 hts hbl])
      (certClause2Use ts (gAtom1 27 (.var 0) (.var 1)) (gAtom2 60 (.var 0) (.var 1) (.var 2))
        (gAtom1 27 (.succ (.var 0)) (.var 2)) rfl rfl rfl hts hbl
        (List.mem_cons_of_mem _ (mem_w1Side (by simp [ts, w1Clauses51, w1c_3]))) hside' pIH p60)
  let pEx : CertRW (.ex 15 (gAtom1 27 (.succ v10) (.var 15)) :: side') :=
    certExIntro 15 (gTerm1 27 (.succ v10) (.var 15)) v10 hside'
      (certCast (by simp [gAtom1, substTerm_gTerm1, substTerm, v10]) pRaw)
  certWkSwap2 rfl rfl w1Side_noShadowSeq pEx

private theorem certH27_step_rwLen_le : rwLen certH27_step.1 ≤ 22000000 := by
  unfold certH27_step; dsimp only
  rw [certWkSwap2, certWk_rwLen]
  refine Nat.le_trans (certExIntro_rwLen_le _ _ _ _ _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have hsw0 := seqWidth_w1Side_le
  have hsw1 := seqWidth_cons_le (.nmem (gTerm1 27 (.var 10) (.var 15)) 0) w1Side
  have hgt_ih : termLen (gTerm1 27 (.var 10) (.var 15)) ≤ 300 := by rw [termLen_gTerm1]; simp [termLen]
  have hsw1' : seqWidth (.nmem (gTerm1 27 (.var 10) (.var 15)) 0 :: w1Side) ≤ 430000 := by
    simp only [nnfLen] at hsw1; omega
  refine Nat.le_trans (Nat.add_le_add_right (side_c2_bound rfl rfl rfl _ _ _ _ _ _ hsw1' (by simp)
    (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide))
    (by rw [nnfLen_gAtom1]; simp [termLen]) (by rw [nnfLen_gAtom2]; simp [termLen])
    (by rw [nnfLen_gAtom1]; simp [termLen])) _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLitInSide_rwLen_le _ _ _) _) ?_
  simp only [Nat.add_assoc]
  have hlift := certLiftW1_rwLen_le (gAtom2 60 (.var 10) (.var 15) (.var 10)) rfl
    (noShadowSeq_cons_of (f := .nmem (gTerm1 27 (.var 10) (.var 15)) 0) rfl w1Side_noShadowSeq)
    (fun _ h => List.mem_cons_of_mem _ h)
    (certH60 (.var 10) (.var 15) (highVars_var (by omega)) (highVars_var (by omega)))
  have h60 := certH60_rwLen_le (.var 10) (.var 15) (highVars_var (by omega)) (highVars_var (by omega)) (by decide) (by decide)
  have hlen60 : nnfLen (gAtom2 60 (.var 10) (.var 15) (.var 10)) ≤ 600 := by rw [nnfLen_gAtom2]; simp [termLen]
  have hgt_s : termLen (gTerm1 27 (.succ (.var 10)) (.var 15)) ≤ 300 := by rw [termLen_gTerm1]; simp [termLen]
  generalize rwLen (certLiftW1 _ _ _ _ (certH60 _ _ _ _)).1 = rlift at hlift ⊢
  generalize rwLen (certH60 _ _ _ _).1 = r60 at h60 hlift
  generalize termLen (gTerm1 27 (.var 10) (.var 15)) = t1 at hgt_ih ⊢
  generalize termLen (gTerm1 27 (.succ (.var 10)) (.var 15)) = t2 at hgt_s ⊢
  simp only [termLen] at hlen60 hlift ⊢; omega

def certH27_all : CertRW (h27PredForm :: w1Side) :=
  let t := gTerm1 27 (.var 10) (.var 15)
  let pBase : CertRW (.ex 15 (.mem (substTerm 10 .zero t) 0) :: w1Side) :=
    certExIntro 15 (substTerm 10 .zero t) .zero w1Side_noShadowSeq
      (certCast (by simp [t, gAtom1, substTerm_gTerm1, substTerm]) certH27_zero)
  let pInd : CertRW (.all 10 (.ex 15 (.mem t 0)) :: w1Side) :=
    certExIndSide 10 15 t (by omega) w1Side_noShadowSeq (w1Side_closed 10) (w1Side_closed 15)
      w1Side_noSet1 pBase
      (certCast (by simp [t, gAtom1, substTerm_gTerm1, substTerm]) certH27_step)
  certCloseAll1Ex15 (gTerm1 27 (.var 0) (.var 5))
    (not_mem_termVars_gTerm1 (by simp [termVars]) (by simp [termVars]))
    (not_mem_termVars_gTerm1 (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [t, substTerm_gTerm1, substTerm]) pInd)

theorem certH27_all_rwLen_le : rwLen certH27_all.1 ≤ 65000000 := by
  unfold certH27_all; dsimp only
  refine Nat.le_trans (certCloseAll1Ex15_rwLen_le _ _ _ (by rw [termLen_gTerm1]; simp [termLen]) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (certExIndSide_rwLen_le _ _ _ _ _ _ _ _ _ _) _) ?_
  rw [certCast_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certExIntro_rwLen_le _ _ _ _ _) _) ?_
  rw [certCast_rwLen]
  have hb := certH27_zero_rwLen_le
  have hs := certH27_step_rwLen_le
  have hsw := seqWidth_w1Side_le
  have ht1 : termLen (gTerm1 27 (.var 10) (.var 15)) ≤ 300 := by rw [termLen_gTerm1]; simp [termLen]
  have ht2 : termLen (substTerm 10 .zero (gTerm1 27 (.var 10) (.var 15))) ≤ 300 := by
    simp only [substTerm_gTerm1, substTerm, beq_self_eq_true, show (15 == 10) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]; rw [termLen_gTerm1]; simp [termLen]
  have ht3 : termLen (substTerm 10 (.succ (.var 10)) (gTerm1 27 (.var 10) (.var 15))) ≤ 300 := by
    simp only [substTerm_gTerm1, substTerm, beq_self_eq_true, show (15 == 10) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]; rw [termLen_gTerm1]; simp [termLen]
  generalize rwLen certH27_zero.1 = rb at hb ⊢
  generalize rwLen certH27_step.1 = rs at hs ⊢
  generalize termLen (gTerm1 27 (.var 10) (.var 15)) = t1 at ht1 ⊢
  generalize termLen (substTerm 10 .zero (gTerm1 27 (.var 10) (.var 15))) = t2 at ht2 ⊢
  generalize termLen (substTerm 10 (.succ (.var 10)) (gTerm1 27 (.var 10) (.var 15))) = t3 at ht3 ⊢
  simp only [termLen] at ⊢; omega

def certH27 (a : Term) (ha : highVars a) : CertRW (.ex 5 (gAtom1 27 a (.var 5)) :: w1Side) :=
  certCast (by simp [gAtom1, substTerm_gTerm1, substTerm])
    (certInstAll1Ex (gTerm1 27 (.var 0) (.var 5)) a ha certH27_all)

theorem certH27_rwLen_le (a : Term) (ha : highVars a) (hla : termLen a ≤ 40) :
    rwLen (certH27 a ha).1 ≤ 70000000 := by
  unfold certH27; rw [certCast_rwLen]
  refine Nat.le_trans (certInstAll1Ex_rwLen_le _ _ _ (by rw [termLen_gTerm1]; simp [termLen]) hla _) ?_
  have h : rwLen certH27_all.1 ≤ 65000000 := certH27_all_rwLen_le
  rw [show rwLen (Γ := .all 0 (.ex 5 (.mem (gTerm1 27 (.var 0) (.var 5)) 0)) :: w1Side) certH27_all.1 =
      rwLen certH27_all.1 from rfl]
  exact Nat.le_trans (Nat.add_le_add_right h _) (by decide)

def h27SuccForm : NNFForm := .all 0 (gAtom1 27 (.succ (.var 0)) (.var 0))

def certH27_succ : CertRW (h27SuccForm :: w1Side) :=
  let v10 := Term.var 10; let v15 := Term.var 15
  have h10 : highVars v10 := hv10
  have h15 : highVars v15 := hv15
  let side' := .nmem (gTerm1 27 v10 v15) 0 :: w1Side
  have hside' : noShadowSeq side' := noShadowSeq_cons_of rfl w1Side_noShadowSeq
  let ts := [v10, v15, v10]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl; exact h10; exact h15; exact h10
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  let pIH : CertRW (substFrom 0 ts (gAtom1 27 (.var 0) (.var 1)) :: side') :=
    certCast (by simp only [ts, side', gAtom1, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certLitInSide (gTerm1 27 v10 v15) List.mem_cons_self hside')
  let p60 : CertRW (substFrom 0 ts (gAtom2 60 (.var 0) (.var 1) (.var 2)) :: side') :=
    certCast (by simp only [ts, side', gAtom2, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl])
      (certLiftW1 _ rfl hside' (fun _ h => List.mem_cons_of_mem _ h) (certH60 v10 v15 h10 h15))
  let pRaw : CertRW (gAtom1 27 (.succ v10) v10 :: side') :=
    certCast (by simp only [ts, side', gAtom1, substFrom_mem, substTermFrom_gTerm1, substTermFrom_succ,
      substTermFrom_0 hts hbl, substTermFrom_2 hts hbl])
      (certClause2Use ts (gAtom1 27 (.var 0) (.var 1)) (gAtom2 60 (.var 0) (.var 1) (.var 2))
        (gAtom1 27 (.succ (.var 0)) (.var 2)) rfl rfl rfl hts hbl
        (List.mem_cons_of_mem _ (mem_w1Side (by simp [ts, w1Clauses51, w1c_3]))) hside' pIH p60)
  let pElim : CertRW (gAtom1 27 (.succ v10) v10 :: w1Side) :=
    certExElimMem 5 15 (gTerm1 27 v10 (.var 5)) (gAtom1 27 (.succ v10) v10) rfl
      (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm1 (by simp [termVars, v10]) (by simp [termVars, v10]))
      (w1Side_closed 15) (fun _ => not_mem_termVars_gTerm1 (by simp [termVars, v10]) (by simp [termVars]))
      w1Side_noShadowSeq (certH27 v10 h10)
      (certCast (by simp [gAtom1, substTerm_gTerm1, substTerm, v10, v15])
        (certWkSwap2 rfl rfl w1Side_noShadowSeq pRaw))
  certCloseAll1 (gAtom1 27 (.succ (.var 0)) (.var 0)) rfl rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm1 (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [gAtom1, substNNF, substTerm_gTerm1, substTerm, v10]) pElim)

theorem certH27_succ_rwLen_le : rwLen certH27_succ.1 ≤ 95000000 := by
  unfold certH27_succ; dsimp only
  refine Nat.le_trans (certCloseAll1_rwLen_le _ _ _ _ (by rw [nnfLen_gAtom1]; simp [termLen]) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have hsw0 := seqWidth_w1Side_le
  have hsw1 := seqWidth_cons_le (.nmem (gTerm1 27 (.var 10) (.var 15)) 0) w1Side
  have hgt_ih : termLen (gTerm1 27 (.var 10) (.var 15)) ≤ 300 := by rw [termLen_gTerm1]; simp [termLen]
  have hsw1' : seqWidth (.nmem (gTerm1 27 (.var 10) (.var 15)) 0 :: w1Side) ≤ 430000 := by
    simp only [nnfLen] at hsw1; omega
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right
    (side_c2_bound rfl rfl rfl _ _ _ _ _ _ hsw1' (by simp)
      (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide))
      (by rw [nnfLen_gAtom1]; simp [termLen]) (by rw [nnfLen_gAtom2]; simp [termLen])
      (by rw [nnfLen_gAtom1]; simp [termLen])) _) _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have hlit := certLitInSide_rwLen_le (gTerm1 27 (.var 10) (.var 15))
    List.mem_cons_self (noShadowSeq_cons_of rfl w1Side_noShadowSeq)
  have hlift := certLiftW1_rwLen_le (gAtom2 60 (.var 10) (.var 15) (.var 10)) rfl
    (noShadowSeq_cons_of (f := .nmem (gTerm1 27 (.var 10) (.var 15)) 0) rfl w1Side_noShadowSeq)
    (fun _ h => List.mem_cons_of_mem _ h)
    (certH60 (.var 10) (.var 15) (highVars_var (by omega)) (highVars_var (by omega)))
  have h27 := certH27_rwLen_le (.var 10) hv10 (by decide)
  have h60 := certH60_rwLen_le (.var 10) (.var 15) hv10 hv15 (by decide) (by decide)
  have hlen60 : nnfLen (gAtom2 60 (.var 10) (.var 15) (.var 10)) ≤ 600 := by rw [nnfLen_gAtom2]; simp [termLen]
  have hlenG : nnfLen (gAtom1 27 (.succ (.var 10)) (.var 10)) ≤ 400 := by rw [nnfLen_gAtom1]; simp [termLen]
  have hlenU : termLen (gTerm1 27 (.var 10) (.var 5)) ≤ 300 := by rw [termLen_gTerm1]; simp [termLen]
  generalize rwLen (certH27 (.var 10) hv10).1 = r27 at h27 ⊢
  generalize rwLen (certLitInSide (gTerm1 27 (.var 10) (.var 15)) _ _).1 = rlit at hlit ⊢
  generalize rwLen (certLiftW1 _ _ _ _ (certH60 _ _ _ _)).1 = rlift at hlift ⊢
  generalize rwLen (certH60 (.var 10) (.var 15) _ _).1 = r60 at h60 hlift
  generalize termLen (gTerm1 27 (.var 10) (.var 15)) = t1 at hgt_ih hlit ⊢
  generalize termLen (gTerm1 27 (.var 10) (.var 5)) = t2 at hlenU ⊢
  generalize nnfLen (gAtom1 27 (.succ (.var 10)) (.var 10)) = ng at hlenG ⊢
  omega

/-- **Induction 4 (`h50` = `zero`) + `h16` + `h17` (`positive`)**. -/
def certH16 : CertRW (gAtom0 16 (.succ .zero) :: w1Side) :=
  let ts := [Term.zero, .succ .zero]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl; exact highVars_zero; exact highVars_succ highVars_zero
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  have h0 : CertRW (substFrom 0 ts (gAtom0 105 (.var 0)) :: w1Side) :=
    certCast (by simp only [ts, gAtom0, substFrom_mem, substTermFrom_gTerm0, substTermFrom_0 hts hbl]) certH105
  have h1 : CertRW (substFrom 0 ts (gAtom1 25 (.var 0) (.var 1)) :: w1Side) :=
    certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl]) (certH25 .zero highVars_zero)
  certCast (by simp only [ts, gAtom0, substFrom_mem, substTermFrom_gTerm0, substTermFrom_1 hts hbl])
    (certClause2Use ts (gAtom0 105 (.var 0)) (gAtom1 25 (.var 0) (.var 1)) (gAtom0 16 (.var 1))
      rfl rfl rfl hts hbl (mem_w1Side (by simp [ts, w1Clauses51, w1c_10])) w1Side_noShadowSeq h0 h1)

theorem certH16_rwLen_le : rwLen certH16.1 ≤ 20000000 := by
  unfold certH16; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (w1_c2_bound rfl rfl rfl _ _ _ _ _ (by simp) (by decide)
    (by rw [nnfLen_gAtom0]; simp [termLen]) (by rw [nnfLen_gAtom1]; simp [termLen])
    (by rw [nnfLen_gAtom0]; simp [termLen])) ?_
  rw [certCast_rwLen, certCast_rwLen]
  have h0 := certH105_rwLen_le; have h1 := certH25_rwLen_le .zero highVars_zero (by decide)
  generalize rwLen certH105.1 = r0 at h0 ⊢; generalize rwLen (certH25 .zero _).1 = r1 at h1 ⊢; omega

def certH50_zero : CertRW (gAtom1 50 .zero (.succ .zero) :: w1Side) :=
  let ts := [Term.succ .zero]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; subst ht; exact highVars_succ highVars_zero
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  have hp0 : CertRW (substFrom 0 ts (gAtom0 16 (.var 0)) :: w1Side) :=
    certCast (by simp only [ts, gAtom0, substFrom_mem, substTermFrom_gTerm0, substTermFrom_0 hts hbl]) certH16
  certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1, substTermFrom_zero,
    substTermFrom_0 hts hbl])
    (certClause1Use ts (gAtom0 16 (.var 0)) (gAtom1 50 .zero (.var 0)) rfl rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_11])) w1Side_noShadowSeq hp0)

theorem certH50_zero_rwLen_le : rwLen certH50_zero.1 ≤ 25000000 := by
  unfold certH50_zero; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (w1_c1_bound rfl rfl _ _ _ _ (by simp) (by decide)
    (by rw [nnfLen_gAtom0]; simp [termLen]) (by rw [nnfLen_gAtom1]; simp [termLen])) ?_
  rw [certCast_rwLen]; exact Nat.le_trans (Nat.add_le_add_right certH16_rwLen_le _) (by decide)

def h50ZeroForm : NNFForm := .all 0 (.ex 5 (gAtom1 50 (.var 0) (.var 5)))

private def certH50_step :
    CertRW (.nmem (gTerm1 50 (.var 10) (.var 15)) 0 ::
            .ex 15 (gAtom1 50 (.succ (.var 10)) (.var 15)) :: w1Side) :=
  let v10 := Term.var 10; let v15 := Term.var 15
  have h10 : highVars v10 := hv10
  have h15 : highVars v15 := hv15
  let side' := .nmem (gTerm1 50 v10 v15) 0 :: w1Side
  have hside' : noShadowSeq side' := noShadowSeq_cons_of rfl w1Side_noShadowSeq
  let ts := [v10, v15, .zero]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl; exact h10; exact h15; exact highVars_zero
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  let pIH : CertRW (substFrom 0 ts (gAtom1 50 (.var 0) (.var 1)) :: side') :=
    certCast (by simp only [ts, side', gAtom1, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certLitInSide (gTerm1 50 v10 v15) List.mem_cons_self hside')
  let p185 : CertRW (substFrom 0 ts (gAtom2 185 (.var 0) (.var 1) (.var 2)) :: side') :=
    certCast (by simp only [ts, side', gAtom2, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl])
      (certLiftW1 _ rfl hside' (fun _ h => List.mem_cons_of_mem _ h) (certH185 v10 v15 h10 h15))
  let pRaw : CertRW (gAtom1 50 (.succ v10) .zero :: side') :=
    certCast (by simp only [ts, side', gAtom1, substFrom_mem, substTermFrom_gTerm1, substTermFrom_succ,
      substTermFrom_0 hts hbl, substTermFrom_2 hts hbl])
      (certClause2Use ts (gAtom1 50 (.var 0) (.var 1)) (gAtom2 185 (.var 0) (.var 1) (.var 2))
        (gAtom1 50 (.succ (.var 0)) (.var 2)) rfl rfl rfl hts hbl
        (List.mem_cons_of_mem _ (mem_w1Side (by simp [ts, w1Clauses51, w1c_22]))) hside' pIH p185)
  let pEx : CertRW (.ex 15 (gAtom1 50 (.succ v10) (.var 15)) :: side') :=
    certExIntro 15 (gTerm1 50 (.succ v10) (.var 15)) .zero hside'
      (certCast (by simp [gAtom1, substTerm_gTerm1, substTerm, v10]) pRaw)
  certWkSwap2 rfl rfl w1Side_noShadowSeq pEx

private theorem certH50_step_rwLen_le : rwLen certH50_step.1 ≤ 22000000 := by
  unfold certH50_step; dsimp only
  rw [certWkSwap2, certWk_rwLen]
  refine Nat.le_trans (certExIntro_rwLen_le _ _ _ _ _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have hsw0 := seqWidth_w1Side_le
  have hsw1 := seqWidth_cons_le (.nmem (gTerm1 50 (.var 10) (.var 15)) 0) w1Side
  have hgt_ih : termLen (gTerm1 50 (.var 10) (.var 15)) ≤ 400 := by rw [termLen_gTerm1]; simp [termLen]
  have hsw1' : seqWidth (.nmem (gTerm1 50 (.var 10) (.var 15)) 0 :: w1Side) ≤ 430000 := by
    simp only [nnfLen] at hsw1; omega
  refine Nat.le_trans (Nat.add_le_add_right (side_c2_bound rfl rfl rfl _ _ _ _ _ _ hsw1' (by simp)
    (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide))
    (by rw [nnfLen_gAtom1]; simp [termLen]) (by rw [nnfLen_gAtom2]; simp [termLen])
    (by rw [nnfLen_gAtom1]; simp [termLen])) _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have hlit := certLitInSide_rwLen_le (gTerm1 50 (.var 10) (.var 15))
    List.mem_cons_self (noShadowSeq_cons_of rfl w1Side_noShadowSeq)
  have hlift := certLiftW1_rwLen_le (gAtom2 185 (.var 10) (.var 15) .zero) rfl
    (noShadowSeq_cons_of (f := .nmem (gTerm1 50 (.var 10) (.var 15)) 0) rfl w1Side_noShadowSeq)
    (fun _ h => List.mem_cons_of_mem _ h)
    (certH185 (.var 10) (.var 15) (highVars_var (by omega)) (highVars_var (by omega)))
  have h185 := certH185_rwLen_le (.var 10) (.var 15) (highVars_var (by omega)) (highVars_var (by omega)) (by decide) (by decide)
  have hlen185 : nnfLen (gAtom2 185 (.var 10) (.var 15) .zero) ≤ 1000 := by rw [nnfLen_gAtom2]; simp [termLen]
  have hgt_s : termLen (gTerm1 50 (.succ (.var 10)) (.var 15)) ≤ 400 := by rw [termLen_gTerm1]; simp [termLen]
  generalize rwLen (certLitInSide (gTerm1 50 (.var 10) (.var 15)) _ _).1 = rlit at hlit ⊢
  generalize rwLen (certLiftW1 _ _ _ _ (certH185 _ _ _ _)).1 = rlift at hlift ⊢
  generalize rwLen (certH185 _ _ _ _).1 = r185 at h185 hlift
  generalize termLen (gTerm1 50 (.var 10) (.var 15)) = t1 at hgt_ih hlit ⊢
  generalize termLen (gTerm1 50 (.succ (.var 10)) (.var 15)) = t2 at hgt_s ⊢
  simp only [termLen] at hlen185 hlift ⊢; omega

def certH50_all : CertRW (h50ZeroForm :: w1Side) :=
  let t := gTerm1 50 (.var 10) (.var 15)
  let pBase : CertRW (.ex 15 (.mem (substTerm 10 .zero t) 0) :: w1Side) :=
    certExIntro 15 (substTerm 10 .zero t) (.succ .zero) w1Side_noShadowSeq
      (certCast (by simp [t, gAtom1, substTerm_gTerm1, substTerm]) certH50_zero)
  let pInd : CertRW (.all 10 (.ex 15 (.mem t 0)) :: w1Side) :=
    certExIndSide 10 15 t (by omega) w1Side_noShadowSeq (w1Side_closed 10) (w1Side_closed 15)
      w1Side_noSet1 pBase
      (certCast (by simp [t, gAtom1, substTerm_gTerm1, substTerm]) certH50_step)
  certCloseAll1Ex15 (gTerm1 50 (.var 0) (.var 5))
    (not_mem_termVars_gTerm1 (by simp [termVars]) (by simp [termVars]))
    (not_mem_termVars_gTerm1 (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [t, substTerm_gTerm1, substTerm]) pInd)

theorem certH50_all_rwLen_le : rwLen certH50_all.1 ≤ 80000000 := by
  unfold certH50_all; dsimp only
  refine Nat.le_trans (certCloseAll1Ex15_rwLen_le _ _ _ (by rw [termLen_gTerm1]; simp [termLen]) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (certExIndSide_rwLen_le _ _ _ _ _ _ _ _ _ _) _) ?_
  rw [certCast_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certExIntro_rwLen_le _ _ _ _ _) _) ?_
  rw [certCast_rwLen]
  have hb := certH50_zero_rwLen_le; have hs := certH50_step_rwLen_le; have hsw := seqWidth_w1Side_le
  have ht1 : termLen (gTerm1 50 (.var 10) (.var 15)) ≤ 400 := by rw [termLen_gTerm1]; simp [termLen]
  have ht2 : termLen (substTerm 10 .zero (gTerm1 50 (.var 10) (.var 15))) ≤ 400 := by
    simp only [substTerm_gTerm1, substTerm, beq_self_eq_true, show (15 == 10) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]; rw [termLen_gTerm1]; simp [termLen]
  have ht3 : termLen (substTerm 10 (.succ (.var 10)) (gTerm1 50 (.var 10) (.var 15))) ≤ 400 := by
    simp only [substTerm_gTerm1, substTerm, beq_self_eq_true, show (15 == 10) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]; rw [termLen_gTerm1]; simp [termLen]
  generalize rwLen certH50_zero.1 = rb at hb ⊢
  generalize rwLen certH50_step.1 = rs at hs ⊢
  generalize termLen (gTerm1 50 (.var 10) (.var 15)) = t1 at ht1 ⊢
  generalize termLen (substTerm 10 .zero (gTerm1 50 (.var 10) (.var 15))) = t2 at ht2 ⊢
  generalize termLen (substTerm 10 (.succ (.var 10)) (gTerm1 50 (.var 10) (.var 15))) = t3 at ht3 ⊢
  simp only [termLen] at ⊢; omega

def certH50 (a : Term) (ha : highVars a) : CertRW (.ex 5 (gAtom1 50 a (.var 5)) :: w1Side) :=
  certCast (by simp [gAtom1, substTerm_gTerm1, substTerm])
    (certInstAll1Ex (gTerm1 50 (.var 0) (.var 5)) a ha certH50_all)

theorem certH50_rwLen_le (a : Term) (ha : highVars a) (hla : termLen a ≤ 40) :
    rwLen (certH50 a ha).1 ≤ 85000000 := by
  unfold certH50; rw [certCast_rwLen]
  refine Nat.le_trans (certInstAll1Ex_rwLen_le _ _ _ (by rw [termLen_gTerm1]; simp [termLen]) hla _) ?_
  have h : rwLen certH50_all.1 ≤ 80000000 := certH50_all_rwLen_le
  rw [show rwLen (Γ := .all 0 (.ex 5 (.mem (gTerm1 50 (.var 0) (.var 5)) 0)) :: w1Side) certH50_all.1 =
      rwLen certH50_all.1 from rfl]
  exact Nat.le_trans (Nat.add_le_add_right h _) (by decide)

def h50SuccForm : NNFForm := .all 0 (gAtom1 50 (.succ (.var 0)) .zero)

def certH50_succ : CertRW (h50SuccForm :: w1Side) :=
  let v10 := Term.var 10; let v15 := Term.var 15
  have h10 : highVars v10 := hv10
  have h15 : highVars v15 := hv15
  let side' := .nmem (gTerm1 50 v10 v15) 0 :: w1Side
  have hside' : noShadowSeq side' := noShadowSeq_cons_of rfl w1Side_noShadowSeq
  let ts := [v10, v15, .zero]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl; exact h10; exact h15; exact highVars_zero
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  let pIH : CertRW (substFrom 0 ts (gAtom1 50 (.var 0) (.var 1)) :: side') :=
    certCast (by simp only [ts, side', gAtom1, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certLitInSide (gTerm1 50 v10 v15) List.mem_cons_self hside')
  let p185 : CertRW (substFrom 0 ts (gAtom2 185 (.var 0) (.var 1) (.var 2)) :: side') :=
    certCast (by simp only [ts, side', gAtom2, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl])
      (certLiftW1 _ rfl hside' (fun _ h => List.mem_cons_of_mem _ h) (certH185 v10 v15 h10 h15))
  let pRaw : CertRW (gAtom1 50 (.succ v10) .zero :: side') :=
    certCast (by simp only [ts, side', gAtom1, substFrom_mem, substTermFrom_gTerm1, substTermFrom_succ,
      substTermFrom_0 hts hbl, substTermFrom_2 hts hbl])
      (certClause2Use ts (gAtom1 50 (.var 0) (.var 1)) (gAtom2 185 (.var 0) (.var 1) (.var 2))
        (gAtom1 50 (.succ (.var 0)) (.var 2)) rfl rfl rfl hts hbl
        (List.mem_cons_of_mem _ (mem_w1Side (by simp [ts, w1Clauses51, w1c_22]))) hside' pIH p185)
  let pElim : CertRW (gAtom1 50 (.succ v10) .zero :: w1Side) :=
    certExElimMem 5 15 (gTerm1 50 v10 (.var 5)) (gAtom1 50 (.succ v10) .zero) rfl
      (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm1 (by simp [termVars, v10]) (by simp [termVars]))
      (w1Side_closed 15) (fun _ => not_mem_termVars_gTerm1 (by simp [termVars, v10]) (by simp [termVars]))
      w1Side_noShadowSeq (certH50 v10 h10)
      (certCast (by simp [gAtom1, substTerm_gTerm1, substTerm, v10, v15])
        (certWkSwap2 rfl rfl w1Side_noShadowSeq pRaw))
  certCloseAll1 (gAtom1 50 (.succ (.var 0)) .zero) rfl rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm1 (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [gAtom1, substNNF, substTerm_gTerm1, substTerm, v10]) pElim)

theorem certH50_succ_rwLen_le : rwLen certH50_succ.1 ≤ 110000000 := by
  unfold certH50_succ; dsimp only
  refine Nat.le_trans (certCloseAll1_rwLen_le _ _ _ _ (by rw [nnfLen_gAtom1]; simp [termLen]) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have hsw0 := seqWidth_w1Side_le
  have hsw1 := seqWidth_cons_le (.nmem (gTerm1 50 (.var 10) (.var 15)) 0) w1Side
  have hgt_ih : termLen (gTerm1 50 (.var 10) (.var 15)) ≤ 400 := by rw [termLen_gTerm1]; simp [termLen]
  have hsw1' : seqWidth (.nmem (gTerm1 50 (.var 10) (.var 15)) 0 :: w1Side) ≤ 430000 := by
    simp only [nnfLen] at hsw1; omega
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right
    (side_c2_bound rfl rfl rfl _ _ _ _ _ _ hsw1' (by simp)
      (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide))
      (by rw [nnfLen_gAtom1]; simp [termLen]) (by rw [nnfLen_gAtom2]; simp [termLen])
      (by rw [nnfLen_gAtom1]; simp [termLen])) _) _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have hlit := certLitInSide_rwLen_le (gTerm1 50 (.var 10) (.var 15))
    List.mem_cons_self (noShadowSeq_cons_of rfl w1Side_noShadowSeq)
  have hlift := certLiftW1_rwLen_le (gAtom2 185 (.var 10) (.var 15) .zero) rfl
    (noShadowSeq_cons_of (f := .nmem (gTerm1 50 (.var 10) (.var 15)) 0) rfl w1Side_noShadowSeq)
    (fun _ h => List.mem_cons_of_mem _ h)
    (certH185 (.var 10) (.var 15) (highVars_var (by omega)) (highVars_var (by omega)))
  have h50 := certH50_rwLen_le (.var 10) hv10 (by decide)
  have h185 := certH185_rwLen_le (.var 10) (.var 15) hv10 hv15 (by decide) (by decide)
  have hlen185 : nnfLen (gAtom2 185 (.var 10) (.var 15) .zero) ≤ 1000 := by rw [nnfLen_gAtom2]; simp [termLen]
  have hlenG : nnfLen (gAtom1 50 (.succ (.var 10)) .zero) ≤ 400 := by rw [nnfLen_gAtom1]; simp [termLen]
  have hlenU : termLen (gTerm1 50 (.var 10) (.var 5)) ≤ 400 := by rw [termLen_gTerm1]; simp [termLen]
  generalize rwLen (certH50 (.var 10) hv10).1 = r50 at h50 ⊢
  generalize rwLen (certLitInSide (gTerm1 50 (.var 10) (.var 15)) _ _).1 = rlit at hlit ⊢
  generalize rwLen (certLiftW1 _ _ _ _ (certH185 _ _ _ _)).1 = rlift at hlift ⊢
  generalize rwLen (certH185 (.var 10) (.var 15) _ _).1 = r185 at h185 hlift
  generalize termLen (gTerm1 50 (.var 10) (.var 15)) = t1 at hgt_ih hlit ⊢
  generalize termLen (gTerm1 50 (.var 10) (.var 5)) = t2 at hlenU ⊢
  generalize nnfLen (gAtom1 50 (.succ (.var 10)) .zero) = ng at hlenG ⊢
  omega

def certH50_succ_at (a : Term) : CertRW (gAtom1 50 (.succ a) .zero :: w1Side) :=
  certCast (by simp [gAtom1, substNNF, substTerm_gTerm1, substTerm])
    (certAllInst1Side 0 (gAtom1 50 (.succ (.var 0)) .zero) a rfl rfl rfl w1Side_noShadowSeq
      (certLitTaut _ rfl) certH50_succ)

theorem certH50_succ_at_rwLen_le (a : Term) (hla : termLen a ≤ 40) :
    rwLen (certH50_succ_at a).1 ≤ 115000000 := by
  unfold certH50_succ_at; rw [certCast_rwLen]
  refine Nat.le_trans (certAllInst1Side_rwLen_le _ _ _ _ _ _ _ _ _) ?_
  have h : rwLen certH50_succ.1 ≤ 110000000 := certH50_succ_rwLen_le
  rw [show rwLen (Γ := .all 0 (gAtom1 50 (.succ (.var 0)) .zero) :: w1Side) certH50_succ.1 =
      rwLen certH50_succ.1 from rfl]
  have hsw := seqWidth_w1Side_le
  have ht := certLitTaut_rwLen_le (substNNF 0 a (gAtom1 50 (.succ (.var 0)) .zero)) rfl
  have h1 : nnfLen (gAtom1 50 (.succ (.var 0)) .zero) ≤ 400 := by rw [nnfLen_gAtom1]; simp [termLen]
  have h2 : nnfLen (substNNF 0 a (gAtom1 50 (.succ (.var 0)) .zero)) ≤ 800 := by
    simp only [substNNF, substTerm_gTerm1, substTerm, beq_self_eq_true, ↓reduceIte]
    change nnfLen (gAtom1 50 (.succ a) .zero) ≤ 800
    rw [nnfLen_gAtom1]; simp [termLen]; omega
  generalize rwLen certH50_succ.1 = r0 at h ⊢
  omega

/-- `h17` = `positive` (clause 35 from `h50, h50`): totality + exact `positive 0 = 0`, `positive (S a) = 1`. -/
def h17PosForm : NNFForm := .all 0 (.ex 5 (gAtom1 17 (.var 0) (.var 5)))

private def certH17_inner :
    CertRW (.ex 5 (gAtom1 17 (.var 10) (.var 5)) ::
            .nmem (gTerm1 50 (.var 13) (.var 14)) 0 ::
            .nmem (gTerm1 50 (.var 10) (.var 13)) 0 :: w1Side) :=
  let v10 := Term.var 10; let v13 := Term.var 13; let v14 := Term.var 14
  let side1 := .nmem (gTerm1 50 v10 v13) 0 :: w1Side
  let side2 := .nmem (gTerm1 50 v13 v14) 0 :: side1
  have hside2 : noShadowSeq side2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl w1Side_noShadowSeq)
  let ts := [v10, v13, v14]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl; exact hv10; exact hv13; exact hv14
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  let p0 : CertRW (substFrom 0 ts (gAtom1 50 (.var 0) (.var 1)) :: side2) :=
    certCast (by simp only [ts, side2, side1, v10, v13, v14, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certLitInSide (gTerm1 50 v10 v13) (List.mem_cons_of_mem _ List.mem_cons_self) hside2)
  let p1 : CertRW (substFrom 0 ts (gAtom1 50 (.var 1) (.var 2)) :: side2) :=
    certCast (by simp only [ts, side2, side1, v10, v13, v14, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_1 hts hbl, substTermFrom_2 hts hbl])
      (certLitInSide (gTerm1 50 v13 v14) List.mem_cons_self hside2)
  let pRaw : CertRW (gAtom1 17 v10 v14 :: side2) :=
    certCast (by simp only [ts, side2, side1, v10, v13, v14, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_0 hts hbl, substTermFrom_2 hts hbl])
      (certClause2Use ts (gAtom1 50 (.var 0) (.var 1)) (gAtom1 50 (.var 1) (.var 2))
        (gAtom1 17 (.var 0) (.var 2)) rfl rfl rfl hts hbl
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_w1Side (by simp [ts, w1Clauses51, w1c_35]))))
        hside2 p0 p1)
  certExIntro (side := side2) 5 (gTerm1 17 v10 (.var 5)) v14 hside2
    (certCast (by simp [side2, side1, substTerm_gTerm1, substTerm, v10, v13, v14]) pRaw)

private theorem certH17_inner_rwLen_le : rwLen certH17_inner.1 ≤ 17000000 := by
  unfold certH17_inner; dsimp only
  refine Nat.le_trans (certExIntro_rwLen_le _ _ _ _ _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have hsw0 := seqWidth_w1Side_le
  have ht50a : termLen (gTerm1 50 (.var 10) (.var 13)) ≤ 400 := by rw [termLen_gTerm1]; simp [termLen]
  have ht50b : termLen (gTerm1 50 (.var 13) (.var 14)) ≤ 400 := by rw [termLen_gTerm1]; simp [termLen]
  have hsw1' : seqWidth (.nmem (gTerm1 50 (.var 10) (.var 13)) 0 :: w1Side) ≤ 415000 := by
    have hs1 := seqWidth_cons_le (.nmem (gTerm1 50 (.var 10) (.var 13)) 0) w1Side
    generalize seqWidth w1Side = sw0 at hsw0 hs1; simp only [nnfLen] at hs1; omega
  have hsw2' : seqWidth (.nmem (gTerm1 50 (.var 13) (.var 14)) 0 :: .nmem (gTerm1 50 (.var 10) (.var 13)) 0 :: w1Side) ≤ 430000 := by
    have hs2 := seqWidth_cons_le (.nmem (gTerm1 50 (.var 13) (.var 14)) 0) (.nmem (gTerm1 50 (.var 10) (.var 13)) 0 :: w1Side)
    clear hsw0; generalize seqWidth (.nmem (gTerm1 50 (.var 10) (.var 13)) 0 :: w1Side) = sw1 at hsw1' hs2; simp only [nnfLen] at hs2; omega
  refine Nat.le_trans (Nat.add_le_add_right (side_c2_bound rfl rfl rfl _ _ _ _ _ _ hsw2' (by simp)
    (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> decide))
    (by rw [nnfLen_gAtom1]; simp [termLen]) (by rw [nnfLen_gAtom1]; simp [termLen])
    (by rw [nnfLen_gAtom1]; simp [termLen])) _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLitInSide_rwLen_le _ _ _) _) ?_
  have hs2 : noShadowSeq (.nmem (gTerm1 50 (.var 13) (.var 14)) 0 :: .nmem (gTerm1 50 (.var 10) (.var 13)) 0 :: w1Side) :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl w1Side_noShadowSeq)
  have hl1 := certLitInSide_rwLen_le (gTerm1 50 (.var 13) (.var 14)) List.mem_cons_self hs2
  generalize rwLen (certLitInSide (gTerm1 50 (.var 13) (.var 14)) _ _).1 = r1 at hl1 ⊢
  generalize seqWidth (.nmem (gTerm1 50 (.var 13) (.var 14)) 0 :: .nmem (gTerm1 50 (.var 10) (.var 13)) 0 :: w1Side) = sw2 at hsw2' hl1 ⊢
  clear hsw0 hsw1' ht50a ht50b
  simp only [termLen_gTerm1, termLen] at hl1 ⊢; omega

private def certH17_body :
    CertRW (.ex 5 (gAtom1 17 (.var 10) (.var 5)) :: .nmem (gTerm1 50 (.var 10) (.var 13)) 0 :: w1Side) :=
  let v10 := Term.var 10; let v13 := Term.var 13
  let side1 := .nmem (gTerm1 50 v10 v13) 0 :: w1Side
  have hside1 : noShadowSeq side1 := noShadowSeq_cons_of rfl w1Side_noShadowSeq
  certExElimMem 5 14 (gTerm1 50 v13 (.var 5)) (.ex 5 (gAtom1 17 v10 (.var 5))) rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm1 (by simp [termVars, v10]) (by simp [termVars]))
    (fun q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hm
      · simp [freeVarsNNF]; exact not_mem_termVars_gTerm1 (by simp [termVars]) (by simp [termVars])
      · exact w1Side_closed 14 q hm)
    (fun _ => not_mem_termVars_gTerm1 (by simp [termVars, v13]) (by simp [termVars]))
    hside1 (certLiftW1 _ rfl hside1 (fun _ h => List.mem_cons_of_mem _ h) (certH50 v13 hv13))
    (certCast (by simp [side1, substTerm_gTerm1, substTerm, v10, v13])
      (certWkSwap2 rfl rfl hside1 certH17_inner))

private theorem certH17_body_rwLen_le : rwLen certH17_body.1 ≤ 110000000 := by
  unfold certH17_body; dsimp only
  refine Nat.le_trans (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLiftW1_rwLen_le _ _ _ _ _) _) ?_
  have hsw0 := seqWidth_w1Side_le
  have ht50a : termLen (gTerm1 50 (.var 10) (.var 13)) ≤ 400 := by rw [termLen_gTerm1]; simp [termLen]
  have hsw1' : seqWidth (.nmem (gTerm1 50 (.var 10) (.var 13)) 0 :: w1Side) ≤ 415000 := by
    have hs1 := seqWidth_cons_le (.nmem (gTerm1 50 (.var 10) (.var 13)) 0) w1Side
    generalize seqWidth w1Side = sw0 at hsw0 hs1; simp only [nnfLen] at hs1; omega
  have h50 := certH50_rwLen_le (.var 13) hv13 (by decide)
  have hin := certH17_inner_rwLen_le
  generalize rwLen (certH50 (.var 13) hv13).1 = r50 at h50 ⊢
  generalize rwLen certH17_inner.1 = rin at hin ⊢
  generalize seqWidth (.nmem (gTerm1 50 (.var 10) (.var 13)) 0 :: w1Side) = sw1 at hsw1' ⊢
  clear hsw0 ht50a
  simp only [nnfLen, termLen_gTerm1, termLen]; omega

def certH17_all : CertRW (h17PosForm :: w1Side) :=
  let v10 := Term.var 10
  let pElim1 : CertRW (.ex 5 (gAtom1 17 v10 (.var 5)) :: w1Side) :=
    certExElimMem 5 13 (gTerm1 50 v10 (.var 5)) (.ex 5 (gAtom1 17 v10 (.var 5))) rfl
      (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm1 (by simp [termVars, v10]) (by simp [termVars]))
      (w1Side_closed 13) (fun _ => not_mem_termVars_gTerm1 (by simp [termVars, v10]) (by simp [termVars]))
      w1Side_noShadowSeq (certH50 v10 hv10)
      (certCast (by simp [substTerm_gTerm1, substTerm, v10])
        (certWkSwap2 rfl rfl w1Side_noShadowSeq certH17_body))
  certCloseAll1 (.ex 5 (gAtom1 17 (.var 0) (.var 5))) rfl (by simp [freeForTermNNF, termVars])
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm1 (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [substNNF, substTerm_gTerm1, substTerm, v10]) pElim1)

theorem certH17_all_rwLen_le : rwLen certH17_all.1 ≤ 200000000 := by
  unfold certH17_all; dsimp only
  refine Nat.le_trans (certCloseAll1_rwLen_le _ _ _ _ (by simp only [nnfLen, termLen_gTerm1, termLen]; omega) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]
  have h50 := certH50_rwLen_le (.var 10) hv10 (by decide)
  have hbody := certH17_body_rwLen_le
  have hsw := seqWidth_w1Side_le
  have hgt17 : termLen (gTerm1 17 (.var 10) (.var 5)) ≤ 300 := by rw [termLen_gTerm1]; simp [termLen]
  have hgt50 : termLen (gTerm1 50 (.var 10) (.var 5)) ≤ 400 := by rw [termLen_gTerm1]; simp [termLen]
  simp only [nnfLen] at ⊢
  generalize rwLen (certH50 (.var 10) hv10).1 = r50 at h50 ⊢
  generalize rwLen certH17_body.1 = rb at hbody ⊢
  generalize termLen (gTerm1 17 (.var 10) (.var 5)) = t17 at hgt17 ⊢
  generalize termLen (gTerm1 50 (.var 10) (.var 5)) = t50 at hgt50 ⊢
  omega

def certH17 (a : Term) (ha : highVars a) : CertRW (.ex 5 (gAtom1 17 a (.var 5)) :: w1Side) :=
  certCast (by simp [gAtom1, substTerm_gTerm1, substTerm])
    (certInstAll1Ex (gTerm1 17 (.var 0) (.var 5)) a ha certH17_all)

theorem certH17_rwLen_le (a : Term) (ha : highVars a) (hla : termLen a ≤ 40) :
    rwLen (certH17 a ha).1 ≤ 205000000 := by
  unfold certH17; rw [certCast_rwLen]
  refine Nat.le_trans (certInstAll1Ex_rwLen_le _ _ _ (by rw [termLen_gTerm1]; simp [termLen]) hla _) ?_
  have h : rwLen certH17_all.1 ≤ 200000000 := certH17_all_rwLen_le
  rw [show rwLen (Γ := .all 0 (.ex 5 (.mem (gTerm1 17 (.var 0) (.var 5)) 0)) :: w1Side) certH17_all.1 =
      rwLen certH17_all.1 from rfl]
  exact Nat.le_trans (Nat.add_le_add_right h _) (by decide)

def certH17_zero : CertRW (gAtom1 17 .zero .zero :: w1Side) :=
  let ts := [Term.zero, .succ .zero, .zero]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl; exact highVars_zero; exact highVars_succ highVars_zero; exact highVars_zero
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  have h0 : CertRW (substFrom 0 ts (gAtom1 50 (.var 0) (.var 1)) :: w1Side) :=
    certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl]) certH50_zero
  have h1 : CertRW (substFrom 0 ts (gAtom1 50 (.var 1) (.var 2)) :: w1Side) :=
    certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_1 hts hbl, substTermFrom_2 hts hbl]) (certH50_succ_at .zero)
  certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1,
    substTermFrom_0 hts hbl, substTermFrom_2 hts hbl])
    (certClause2Use ts (gAtom1 50 (.var 0) (.var 1)) (gAtom1 50 (.var 1) (.var 2))
      (gAtom1 17 (.var 0) (.var 2)) rfl rfl rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_35])) w1Side_noShadowSeq h0 h1)

theorem certH17_zero_rwLen_le : rwLen certH17_zero.1 ≤ 155000000 := by
  unfold certH17_zero; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (w1_c2_bound rfl rfl rfl _ _ _ _ _ (by simp) (by decide)
    (by rw [nnfLen_gAtom1]; simp [termLen]) (by rw [nnfLen_gAtom1]; simp [termLen])
    (by rw [nnfLen_gAtom1]; simp [termLen])) ?_
  rw [certCast_rwLen, certCast_rwLen]
  have h0 := certH50_zero_rwLen_le; have h1 := certH50_succ_at_rwLen_le .zero (by decide)
  generalize rwLen certH50_zero.1 = r0 at h0 ⊢; generalize rwLen (certH50_succ_at .zero).1 = r1 at h1 ⊢; omega

def certH17_succ_at (a : Term) (ha : highVars a) : CertRW (gAtom1 17 (.succ a) (.succ .zero) :: w1Side) :=
  let ts := [Term.succ a, .zero, .succ .zero]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl; exact highVars_succ ha; exact highVars_zero; exact highVars_succ highVars_zero
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  have h0 : CertRW (substFrom 0 ts (gAtom1 50 (.var 0) (.var 1)) :: w1Side) :=
    certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl]) (certH50_succ_at a)
  have h1 : CertRW (substFrom 0 ts (gAtom1 50 (.var 1) (.var 2)) :: w1Side) :=
    certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_1 hts hbl, substTermFrom_2 hts hbl]) certH50_zero
  certCast (by simp only [ts, gAtom1, substFrom_mem, substTermFrom_gTerm1,
    substTermFrom_0 hts hbl, substTermFrom_2 hts hbl])
    (certClause2Use ts (gAtom1 50 (.var 0) (.var 1)) (gAtom1 50 (.var 1) (.var 2))
      (gAtom1 17 (.var 0) (.var 2)) rfl rfl rfl hts hbl
      (mem_w1Side (by simp [ts, w1Clauses51, w1c_35])) w1Side_noShadowSeq h0 h1)

theorem certH17_succ_at_rwLen_le (a : Term) (ha : highVars a) (hla : termLen a ≤ 30) :
    rwLen (certH17_succ_at a ha).1 ≤ 155000000 := by
  unfold certH17_succ_at; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (w1_c2_bound rfl rfl rfl _ _ _ _ _ (by simp)
    (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by
      simp at ht; rcases ht with rfl | rfl | rfl
      · simp only [termLen]; omega
      · decide
      · decide))
    (by rw [nnfLen_gAtom1]; simp [termLen]) (by rw [nnfLen_gAtom1]; simp [termLen])
    (by rw [nnfLen_gAtom1]; simp [termLen])) ?_
  rw [certCast_rwLen, certCast_rwLen]
  have h0 := certH50_succ_at_rwLen_le a (by omega); have h1 := certH50_zero_rwLen_le
  generalize rwLen (certH50_succ_at a).1 = r0 at h0 ⊢; generalize rwLen certH50_zero.1 = r1 at h1 ⊢; omega

def h17SuccForm : NNFForm := .all 0 (gAtom1 17 (.succ (.var 0)) (.succ .zero))

def certH17_succ : CertRW (h17SuccForm :: w1Side) :=
  certCloseAll1 (gAtom1 17 (.succ (.var 0)) (.succ .zero)) rfl rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm1 (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [gAtom1, substNNF, substTerm_gTerm1, substTerm])
      (certH17_succ_at (.var 10) (highVars_var (by omega))))

theorem certH17_succ_rwLen_le : rwLen certH17_succ.1 ≤ 160000000 := by
  unfold certH17_succ
  refine Nat.le_trans (certCloseAll1_rwLen_le _ _ _ _ (by rw [nnfLen_gAtom1]; simp [termLen]) _) ?_
  rw [certCast_rwLen]
  exact Nat.le_trans (Nat.add_le_add_right (certH17_succ_at_rwLen_le (.var 10) (highVars_var (by omega)) (by decide)) _) (by decide)

/-! ### Part 2.7: Generic O(1)-Boilerplate W1 Horn & Primitive-Recursion Combinators -/

private theorem hv16 : highVars (.var 16) := highVars_var (by omega)

private theorem mem_w1_idx (i : Nat) {c : NNFForm} (h : w1Clauses51[i]? = some c) :
    dualNNF c ∈ w1Side :=
  List.mem_map_of_mem (List.mem_of_getElem? h)

private theorem termLen_gTerm1_v_le (k : Nat) (hk : k ≤ 200) (x0 z : Term) (hx0 : termLen x0 ≤ 20) (hz : termLen z ≤ 20) :
    termLen (gTerm1 k x0 z) ≤ 900 := by rw [termLen_gTerm1]; omega

private theorem termLen_gTerm2_v_le (k : Nat) (hk : k ≤ 200) (x0 x1 z : Term)
    (hx0 : termLen x0 ≤ 20) (hx1 : termLen x1 ≤ 20) (hz : termLen z ≤ 20) :
    termLen (gTerm2 k x0 x1 z) ≤ 1200 := by rw [termLen_gTerm2]; omega

private theorem termLen_gTerm3_v_le (k : Nat) (hk : k ≤ 200) (x0 x1 x2 z : Term)
    (hx0 : termLen x0 ≤ 20) (hx1 : termLen x1 ≤ 20) (hx2 : termLen x2 ≤ 20) (hz : termLen z ≤ 20) :
    termLen (gTerm3 k x0 x1 x2 z) ≤ 1700 := by rw [termLen_gTerm3]; omega

private theorem seqWidth_w1_c1_le (u1 : Term) (h1 : termLen u1 ≤ 2000) :
    seqWidth (.nmem u1 0 :: w1Side) ≤ 415000 := by
  have h0 := seqWidth_w1Side_le
  have hs1 := seqWidth_cons_le (.nmem u1 0) w1Side
  generalize seqWidth w1Side = sw0 at h0 hs1
  simp only [nnfLen] at hs1; omega

private theorem seqWidth_w1_c2_le (u1 u2 : Term) (h1 : termLen u1 ≤ 2000) (h2 : termLen u2 ≤ 2000) :
    seqWidth (.nmem u2 0 :: .nmem u1 0 :: w1Side) ≤ 420000 := by
  have hs1 := seqWidth_w1_c1_le u1 h1
  have hs2 := seqWidth_cons_le (.nmem u2 0) (.nmem u1 0 :: w1Side)
  generalize seqWidth (.nmem u1 0 :: w1Side) = sw1 at hs1 hs2
  simp only [nnfLen] at hs2; omega

private theorem seqWidth_w1_c3_le (u1 u2 u3 : Term)
    (h1 : termLen u1 ≤ 2000) (h2 : termLen u2 ≤ 2000) (h3 : termLen u3 ≤ 2000) :
    seqWidth (.nmem u3 0 :: .nmem u2 0 :: .nmem u1 0 :: w1Side) ≤ 425000 := by
  have hs2 := seqWidth_w1_c2_le u1 u2 h1 h2
  have hs3 := seqWidth_cons_le (.nmem u3 0) (.nmem u2 0 :: .nmem u1 0 :: w1Side)
  generalize seqWidth (.nmem u2 0 :: .nmem u1 0 :: w1Side) = sw2 at hs2 hs3
  simp only [nnfLen] at hs3; omega

/-- Generic 2-premise composition at arity 2 (`clause2 4`): powers `h30` (`le`) and `h66` (`eq`). -/
private def certW1Comp2A2_inner (k0 k1 kq : Nat)
    (hmem : dualNNF (clause2 4 (gAtom2 k0 (.var 0) (.var 1) (.var 2))
      (gAtom1 k1 (.var 2) (.var 3)) (gAtom2 kq (.var 0) (.var 1) (.var 3))) ∈ w1Side) :
    CertRW (.ex 5 (gAtom2 kq (.var 10) (.var 11) (.var 5)) ::
            .nmem (gTerm1 k1 (.var 13) (.var 14)) 0 ::
            .nmem (gTerm2 k0 (.var 10) (.var 11) (.var 13)) 0 :: w1Side) :=
  let v10 := Term.var 10; let v11 := Term.var 11; let v13 := Term.var 13; let v14 := Term.var 14
  let side1 := .nmem (gTerm2 k0 v10 v11 v13) 0 :: w1Side
  let side2 := .nmem (gTerm1 k1 v13 v14) 0 :: side1
  have hside2 : noShadowSeq side2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl w1Side_noShadowSeq)
  let ts := [v10, v11, v13, v14]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl | rfl; exact hv10; exact hv11; exact hv13; exact hv14
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  let p0 : CertRW (substFrom 0 ts (gAtom2 k0 (.var 0) (.var 1) (.var 2)) :: side2) :=
    certCast (by simp only [ts, side2, side1, v10, v11, v13, v14, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl])
      (certLitInSide (gTerm2 k0 v10 v11 v13) (List.mem_cons_of_mem _ List.mem_cons_self) hside2)
  let p1 : CertRW (substFrom 0 ts (gAtom1 k1 (.var 2) (.var 3)) :: side2) :=
    certCast (by simp only [ts, side2, side1, v10, v11, v13, v14, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_2 hts hbl, substTermFrom_3 hts hbl])
      (certLitInSide (gTerm1 k1 v13 v14) List.mem_cons_self hside2)
  let pRaw : CertRW (gAtom2 kq v10 v11 v14 :: side2) :=
    certCast (by simp only [ts, side2, side1, v10, v11, v13, v14, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_3 hts hbl])
      (certClause2Use ts (gAtom2 k0 (.var 0) (.var 1) (.var 2)) (gAtom1 k1 (.var 2) (.var 3))
        (gAtom2 kq (.var 0) (.var 1) (.var 3)) rfl rfl rfl hts hbl
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)) hside2 p0 p1)
  certExIntro (side := side2) 5 (gTerm2 kq v10 v11 (.var 5)) v14 hside2
    (certCast (by simp [side2, side1, substTerm_gTerm2, substTerm, v10, v11, v13, v14]) pRaw)

private theorem certW1Comp2A2_inner_rwLen_le (k0 k1 kq : Nat) (hk0 : k0 ≤ 200) (hk1 : k1 ≤ 200) (hkq : kq ≤ 200)
    (hmem : dualNNF (clause2 4 (gAtom2 k0 (.var 0) (.var 1) (.var 2))
      (gAtom1 k1 (.var 2) (.var 3)) (gAtom2 kq (.var 0) (.var 1) (.var 3))) ∈ w1Side) :
    rwLen (certW1Comp2A2_inner k0 k1 kq hmem).1 ≤ 17000000 := by
  unfold certW1Comp2A2_inner; dsimp only
  refine Nat.le_trans (certExIntro_rwLen_le _ _ _ _ _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have ht0 := termLen_gTerm2_v_le k0 hk0 (.var 10) (.var 11) (.var 13) (by decide) (by decide) (by decide)
  have ht1 := termLen_gTerm1_v_le k1 hk1 (.var 13) (.var 14) (by decide) (by decide)
  have hsw2' : seqWidth (.nmem (gTerm1 k1 (.var 13) (.var 14)) 0 :: .nmem (gTerm2 k0 (.var 10) (.var 11) (.var 13)) 0 :: w1Side) ≤ 430000 :=
    Nat.le_trans (seqWidth_w1_c2_le (gTerm2 k0 (.var 10) (.var 11) (.var 13)) (gTerm1 k1 (.var 13) (.var 14)) (by omega) (by omega)) (by decide)
  refine Nat.le_trans (Nat.add_le_add_right (side_c2_bound rfl rfl rfl _ _ _ _ _ _ hsw2' (by simp)
    (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> decide))
    (by rw [nnfLen_gAtom2]; simp [termLen]; omega) (by rw [nnfLen_gAtom1]; simp [termLen]; omega)
    (by rw [nnfLen_gAtom2]; simp [termLen]; omega)) _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLitInSide_rwLen_le _ _ _) _) ?_
  have hl1 := certLitInSide_rwLen_le (gTerm1 k1 (.var 13) (.var 14)) List.mem_cons_self
    (noShadowSeq_cons_of (f := .nmem (gTerm1 k1 (.var 13) (.var 14)) 0) rfl
      (noShadowSeq_cons_of (f := .nmem (gTerm2 k0 (.var 10) (.var 11) (.var 13)) 0) rfl w1Side_noShadowSeq))
  generalize rwLen (certLitInSide (gTerm1 k1 (.var 13) (.var 14)) _ _).1 = r1 at hl1 ⊢
  generalize seqWidth (.nmem (gTerm1 k1 (.var 13) (.var 14)) 0 :: .nmem (gTerm2 k0 (.var 10) (.var 11) (.var 13)) 0 :: w1Side) = sw2 at hsw2' hl1 ⊢
  simp only [termLen_gTerm2, termLen] at ⊢; omega

private def certW1Comp2Arity2 (k0 k1 kq : Nat)
    (hmem : dualNNF (clause2 4 (gAtom2 k0 (.var 0) (.var 1) (.var 2))
      (gAtom1 k1 (.var 2) (.var 3)) (gAtom2 kq (.var 0) (.var 1) (.var 3))) ∈ w1Side)
    (p0 : CertRW (.ex 5 (gAtom2 k0 (.var 10) (.var 11) (.var 5)) :: w1Side))
    (p1 : CertRW (.ex 5 (gAtom1 k1 (.var 13) (.var 5)) :: w1Side)) :
    CertRW (.all 0 (.all 1 (.ex 5 (gAtom2 kq (.var 0) (.var 1) (.var 5)))) :: w1Side) :=
  let v10 := Term.var 10; let v11 := Term.var 11; let v13 := Term.var 13
  let side1 := .nmem (gTerm2 k0 v10 v11 v13) 0 :: w1Side
  have hside1 : noShadowSeq side1 := noShadowSeq_cons_of rfl w1Side_noShadowSeq
  let pElim2 : CertRW (.ex 5 (gAtom2 kq v10 v11 (.var 5)) :: side1) :=
    certExElimMem 5 14 (gTerm1 k1 v13 (.var 5)) (.ex 5 (gAtom2 kq v10 v11 (.var 5))) rfl
      (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars, v10]) (by simp [termVars, v11]) (by simp [termVars]))
      (fun q hq => by
        simp only [side1, List.mem_cons] at hq; rcases hq with rfl | hm
        · simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars, v10]) (by simp [termVars, v11]) (by simp [termVars, v13])
        · exact w1Side_closed 14 q hm)
      (fun _ => not_mem_termVars_gTerm1 (by simp [termVars, v13]) (by simp [termVars]))
      hside1 (certLiftW1 _ rfl hside1 (fun _ h => List.mem_cons_of_mem _ h) p1)
      (certCast (by simp [side1, substTerm_gTerm1, substTerm, v10, v11, v13])
        (certWkSwap2 rfl rfl hside1 (certW1Comp2A2_inner k0 k1 kq hmem)))
  let pElim1 : CertRW (.ex 5 (gAtom2 kq v10 v11 (.var 5)) :: w1Side) :=
    certExElimMem 5 13 (gTerm2 k0 v10 v11 (.var 5)) (.ex 5 (gAtom2 kq v10 v11 (.var 5))) rfl
      (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars, v10]) (by simp [termVars, v11]) (by simp [termVars]))
      (w1Side_closed 13) (fun _ => not_mem_termVars_gTerm2 (by simp [termVars, v10]) (by simp [termVars, v11]) (by simp [termVars]))
      w1Side_noShadowSeq p0
      (certCast (by simp [substTerm_gTerm2, substTerm, v10, v11, v13])
        (certWkSwap2 rfl rfl w1Side_noShadowSeq pElim2))
  certCloseAll2 (.ex 5 (gAtom2 kq (.var 0) (.var 1) (.var 5))) rfl (by simp [substNNF, noShadowingNNF])
    (by simp [freeForTermNNF, termVars]) (by simp [substNNF, freeForTermNNF, termVars])
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (by simp [substNNF, freeVarsNNF, substTerm_gTerm2, substTerm]
        exact not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [substNNF, substTerm_gTerm2, substTerm, v10, v11]) pElim1)

private theorem certW1Comp2Arity2_rwLen_le (k0 k1 kq : Nat) (hk0 : k0 ≤ 200) (hk1 : k1 ≤ 200) (hkq : kq ≤ 200)
    (hmem : dualNNF (clause2 4 (gAtom2 k0 (.var 0) (.var 1) (.var 2))
      (gAtom1 k1 (.var 2) (.var 3)) (gAtom2 kq (.var 0) (.var 1) (.var 3))) ∈ w1Side)
    (p0 : CertRW (.ex 5 (gAtom2 k0 (.var 10) (.var 11) (.var 5)) :: w1Side))
    (p1 : CertRW (.ex 5 (gAtom1 k1 (.var 13) (.var 5)) :: w1Side)) :
    rwLen (certW1Comp2Arity2 k0 k1 kq hmem p0 p1).1 ≤ rwLen p0.1 + rwLen p1.1 + 25000000 := by
  unfold certW1Comp2Arity2; dsimp only
  have hlenF : nnfLen (.ex 5 (gAtom2 kq (.var 0) (.var 1) (.var 5))) ≤ 2000 := by
    simp only [nnfLen, termLen_gTerm2, termLen]; omega
  have hlenF1 : nnfLen (substNNF 0 (.var 10) (.ex 5 (gAtom2 kq (.var 0) (.var 1) (.var 5)))) ≤ 25000 := by
    simp only [substNNF, show (5 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      substTerm_gTerm2, substTerm, beq_self_eq_true, show (1 == 0) = false from rfl,
      nnfLen, termLen_gTerm2, termLen]; omega
  refine Nat.le_trans (certCloseAll2_rwLen_le _ _ _ _ _ _ _ hlenF hlenF1 _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) _) _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (certLiftW1_rwLen_le _ _ _ _ _) _) _) ?_
  have hin := certW1Comp2A2_inner_rwLen_le k0 k1 kq hk0 hk1 hkq hmem
  have hsw0 := seqWidth_w1Side_le
  have hsw1 := seqWidth_w1_c1_le (gTerm2 k0 (.var 10) (.var 11) (.var 13))
    (Nat.le_trans (termLen_gTerm2_v_le k0 hk0 (.var 10) (.var 11) (.var 13) (by decide) (by decide) (by decide)) (by decide))
  generalize rwLen p0.1 = rp0
  generalize rwLen p1.1 = rp1
  generalize rwLen (certW1Comp2A2_inner k0 k1 kq hmem).1 = rin at hin ⊢
  generalize seqWidth w1Side = sw0 at hsw0 ⊢
  generalize seqWidth (.nmem (gTerm2 k0 (.var 10) (.var 11) (.var 13)) 0 :: w1Side) = sw1 at hsw1 ⊢
  simp only [nnfLen, termLen_gTerm1, termLen_gTerm2, termLen]; omega

/-- Generic 2-premise composition at arity 3 (`clause2 5`, open args `a b c` avoiding `{13, 14}`):
    powers `h70, h18, h61, h68` at BOTH `(v10, v11, v12)` and `(v10, v11, v15)`! -/
private def certW1Comp2A3_inner (k0 k1 kq : Nat) (a b c : Term)
    (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hmem : dualNNF (clause2 5 (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom1 k1 (.var 3) (.var 4)) (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 4))) ∈ w1Side) :
    CertRW (.ex 5 (gAtom3 kq a b c (.var 5)) ::
            .nmem (gTerm1 k1 (.var 13) (.var 14)) 0 ::
            .nmem (gTerm3 k0 a b c (.var 13)) 0 :: w1Side) :=
  let v13 := Term.var 13; let v14 := Term.var 14
  let side1 := .nmem (gTerm3 k0 a b c v13) 0 :: w1Side
  let side2 := .nmem (gTerm1 k1 v13 v14) 0 :: side1
  have hside2 : noShadowSeq side2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl w1Side_noShadowSeq)
  let ts := [a, b, c, v13, v14]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl; exact ha; exact hb; exact hc; exact hv13; exact hv14
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  let p0 : CertRW (substFrom 0 ts (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3)) :: side2) :=
    certCast (by simp only [ts, side2, side1, v13, v14, substFrom_mem, substTermFrom_gTerm3,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl, substTermFrom_3 hts hbl])
      (certLitInSide (gTerm3 k0 a b c v13) (List.mem_cons_of_mem _ List.mem_cons_self) hside2)
  let p1 : CertRW (substFrom 0 ts (gAtom1 k1 (.var 3) (.var 4)) :: side2) :=
    certCast (by simp only [ts, side2, side1, v13, v14, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_3 hts hbl, substTermFrom_4 hts hbl])
      (certLitInSide (gTerm1 k1 v13 v14) List.mem_cons_self hside2)
  let pRaw : CertRW (gAtom3 kq a b c v14 :: side2) :=
    certCast (by simp only [ts, side2, side1, v13, v14, substFrom_mem, substTermFrom_gTerm3,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl, substTermFrom_4 hts hbl])
      (certClause2Use ts (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3)) (gAtom1 k1 (.var 3) (.var 4))
        (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 4)) rfl rfl rfl hts hbl
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)) hside2 p0 p1)
  certExIntro (side := side2) 5 (gTerm3 kq a b c (.var 5)) v14 hside2
    (certCast (by simp only [side2, side1, substTerm_gTerm3, substTerm, beq_self_eq_true, ↓reduceIte,
      substTerm_highVars (by omega : 5 < 10) ha, substTerm_highVars (by omega : 5 < 10) hb,
      substTerm_highVars (by omega : 5 < 10) hc, v13, v14]) pRaw)

private theorem certW1Comp2A3_inner_rwLen_le (k0 k1 kq : Nat) (hk0 : k0 ≤ 200) (hk1 : k1 ≤ 200) (hkq : kq ≤ 200)
    (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (hmem : dualNNF (clause2 5 (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom1 k1 (.var 3) (.var 4)) (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 4))) ∈ w1Side) :
    rwLen (certW1Comp2A3_inner k0 k1 kq a b c ha hb hc hmem).1 ≤ 17000000 := by
  unfold certW1Comp2A3_inner; dsimp only
  refine Nat.le_trans (certExIntro_rwLen_le _ _ _ _ _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have ht0 := termLen_gTerm3_v_le k0 hk0 a b c (.var 13) hla hlb hlc (by decide)
  have ht1 := termLen_gTerm1_v_le k1 hk1 (.var 13) (.var 14) (by decide) (by decide)
  have hsw2' : seqWidth (.nmem (gTerm1 k1 (.var 13) (.var 14)) 0 :: .nmem (gTerm3 k0 a b c (.var 13)) 0 :: w1Side) ≤ 430000 :=
    Nat.le_trans (seqWidth_w1_c2_le (gTerm3 k0 a b c (.var 13)) (gTerm1 k1 (.var 13) (.var 14)) (by omega) (by omega)) (by decide)
  refine Nat.le_trans (Nat.add_le_add_right (side_c2_bound rfl rfl rfl _ _ _ _ _ _ hsw2' (by simp)
    (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by
      simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · decide
      · decide))
    (by rw [nnfLen_gAtom3]; simp [termLen]; omega) (by rw [nnfLen_gAtom1]; simp [termLen]; omega)
    (by rw [nnfLen_gAtom3]; simp [termLen]; omega)) _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLitInSide_rwLen_le _ _ _) _) ?_
  have hl1 := certLitInSide_rwLen_le (gTerm1 k1 (.var 13) (.var 14)) List.mem_cons_self
    (noShadowSeq_cons_of (f := .nmem (gTerm1 k1 (.var 13) (.var 14)) 0) rfl
      (noShadowSeq_cons_of (f := .nmem (gTerm3 k0 a b c (.var 13)) 0) rfl w1Side_noShadowSeq))
  generalize rwLen (certLitInSide (gTerm1 k1 (.var 13) (.var 14)) _ _).1 = r1 at hl1 ⊢
  generalize seqWidth (.nmem (gTerm1 k1 (.var 13) (.var 14)) 0 :: .nmem (gTerm3 k0 a b c (.var 13)) 0 :: w1Side) = sw2 at hsw2' hl1 ⊢
  simp only [termLen_gTerm3, termLen] at ⊢; omega

private def certW1Comp2A3_elim2 (k0 k1 kq : Nat) (a b c : Term)
    (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (hmem : dualNNF (clause2 5 (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom1 k1 (.var 3) (.var 4)) (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 4))) ∈ w1Side)
    (p1 : CertRW (.ex 5 (gAtom1 k1 (.var 13) (.var 5)) :: w1Side)) :
    CertRW (.ex 5 (gAtom3 kq a b c (.var 5)) :: .nmem (gTerm3 k0 a b c (.var 13)) 0 :: w1Side) :=
  let v13 := Term.var 13
  let side1 := .nmem (gTerm3 k0 a b c v13) 0 :: w1Side
  have hside1 : noShadowSeq side1 := noShadowSeq_cons_of rfl w1Side_noShadowSeq
  certExElimMem 5 14 (gTerm1 k1 v13 (.var 5)) (.ex 5 (gAtom3 kq a b c (.var 5))) rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm3 h14.1 h14.2.1 h14.2.2 (by simp [termVars]))
    (fun q hq => by
      simp only [List.mem_cons] at hq; rcases hq with rfl | hm
      · simp [freeVarsNNF]; exact not_mem_termVars_gTerm3 h14.1 h14.2.1 h14.2.2 (by simp [termVars])
      · exact w1Side_closed 14 q hm)
    (fun _ => not_mem_termVars_gTerm1 (by simp [termVars, v13]) (by simp [termVars]))
    hside1 (certLiftW1 _ rfl hside1 (fun _ h => List.mem_cons_of_mem _ h) p1)
    (certCast (by simp [side1, substTerm_gTerm1, substTerm, v13])
      (certWkSwap2 rfl rfl hside1 (certW1Comp2A3_inner k0 k1 kq a b c ha hb hc hmem)))

private theorem certW1Comp2A3_elim2_rwLen_le (k0 k1 kq : Nat) (hk0 : k0 ≤ 200) (hk1 : k1 ≤ 200) (hkq : kq ≤ 200)
    (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (hmem : dualNNF (clause2 5 (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom1 k1 (.var 3) (.var 4)) (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 4))) ∈ w1Side)
    (p1 : CertRW (.ex 5 (gAtom1 k1 (.var 13) (.var 5)) :: w1Side)) :
    rwLen (certW1Comp2A3_elim2 k0 k1 kq a b c ha hb hc h14 hmem p1).1 ≤ rwLen p1.1 + 21000000 := by
  unfold certW1Comp2A3_elim2; dsimp only
  refine Nat.le_trans (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLiftW1_rwLen_le _ _ _ _ _) _) ?_
  have hin := certW1Comp2A3_inner_rwLen_le k0 k1 kq hk0 hk1 hkq a b c ha hb hc hla hlb hlc hmem
  have hsw1 := seqWidth_w1_c1_le (gTerm3 k0 a b c (.var 13))
    (Nat.le_trans (termLen_gTerm3_v_le k0 hk0 a b c (.var 13) hla hlb hlc (by decide)) (by decide))
  generalize rwLen p1.1 = rp1
  generalize rwLen (certW1Comp2A3_inner k0 k1 kq a b c ha hb hc hmem).1 = rin at hin ⊢
  generalize seqWidth (.nmem (gTerm3 k0 a b c (.var 13)) 0 :: w1Side) = sw1 at hsw1 ⊢
  simp only [nnfLen, termLen_gTerm1, termLen_gTerm3, termLen]; omega

private def certW1Comp2Arity3Open (k0 k1 kq : Nat) (a b c : Term)
    (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (hmem : dualNNF (clause2 5 (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom1 k1 (.var 3) (.var 4)) (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 4))) ∈ w1Side)
    (p0 : CertRW (.ex 5 (gAtom3 k0 a b c (.var 5)) :: w1Side))
    (p1 : CertRW (.ex 5 (gAtom1 k1 (.var 13) (.var 5)) :: w1Side)) :
    CertRW (.ex 5 (gAtom3 kq a b c (.var 5)) :: w1Side) :=
  certExElimMem 5 13 (gTerm3 k0 a b c (.var 5)) (.ex 5 (gAtom3 kq a b c (.var 5))) rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm3 h13.1 h13.2.1 h13.2.2 (by simp [termVars]))
    (w1Side_closed 13) (fun _ => not_mem_termVars_gTerm3 h13.1 h13.2.1 h13.2.2 (by simp [termVars]))
    w1Side_noShadowSeq p0
    (certCast (by simp only [substTerm_gTerm3, substTerm, beq_self_eq_true, ↓reduceIte,
      substTerm_highVars (by omega : 5 < 10) ha, substTerm_highVars (by omega : 5 < 10) hb,
      substTerm_highVars (by omega : 5 < 10) hc])
      (certWkSwap2 rfl rfl w1Side_noShadowSeq (certW1Comp2A3_elim2 k0 k1 kq a b c ha hb hc h14 hmem p1)))

private theorem certW1Comp2Arity3Open_rwLen_le (k0 k1 kq : Nat) (hk0 : k0 ≤ 200) (hk1 : k1 ≤ 200) (hkq : kq ≤ 200)
    (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (hmem : dualNNF (clause2 5 (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom1 k1 (.var 3) (.var 4)) (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 4))) ∈ w1Side)
    (p0 : CertRW (.ex 5 (gAtom3 k0 a b c (.var 5)) :: w1Side))
    (p1 : CertRW (.ex 5 (gAtom1 k1 (.var 13) (.var 5)) :: w1Side)) :
    rwLen (certW1Comp2Arity3Open k0 k1 kq a b c ha hb hc h13 h14 hmem p0 p1).1 ≤
      rwLen p0.1 + rwLen p1.1 + 24000000 := by
  unfold certW1Comp2Arity3Open
  refine Nat.le_trans (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]
  have he2 := certW1Comp2A3_elim2_rwLen_le k0 k1 kq hk0 hk1 hkq a b c ha hb hc hla hlb hlc h14 hmem p1
  have hsw0 := seqWidth_w1Side_le
  generalize rwLen p0.1 = rp0
  generalize rwLen p1.1 = rp1 at he2 ⊢
  generalize rwLen (certW1Comp2A3_elim2 k0 k1 kq a b c ha hb hc h14 hmem p1).1 = re2 at he2 ⊢
  generalize seqWidth w1Side = sw0 at hsw0 ⊢
  simp only [nnfLen, termLen_gTerm3, termLen]; omega

/-- Generic 3-premise composition at arity 2 (`clause3 5`, eigen-vars `13, 14, 16`):
    powers `h64, h65, h129, h128, h124`! -/
private def certW1Comp3A2_inner (k0 k1 k2 kq : Nat)
    (hmem : dualNNF (clause3 5 (gAtom2 k0 (.var 0) (.var 1) (.var 2))
      (gAtom2 k1 (.var 0) (.var 1) (.var 3)) (gAtom2 k2 (.var 2) (.var 3) (.var 4))
      (gAtom2 kq (.var 0) (.var 1) (.var 4))) ∈ w1Side) :
    CertRW (.ex 5 (gAtom2 kq (.var 10) (.var 11) (.var 5)) ::
            .nmem (gTerm2 k2 (.var 13) (.var 14) (.var 16)) 0 ::
            .nmem (gTerm2 k1 (.var 10) (.var 11) (.var 14)) 0 ::
            .nmem (gTerm2 k0 (.var 10) (.var 11) (.var 13)) 0 :: w1Side) :=
  let v10 := Term.var 10; let v11 := Term.var 11; let v13 := Term.var 13; let v14 := Term.var 14; let v16 := Term.var 16
  let side1 := .nmem (gTerm2 k0 v10 v11 v13) 0 :: w1Side
  let side2 := .nmem (gTerm2 k1 v10 v11 v14) 0 :: side1
  let side3 := .nmem (gTerm2 k2 v13 v14 v16) 0 :: side2
  have hside3 : noShadowSeq side3 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl w1Side_noShadowSeq))
  let ts := [v10, v11, v13, v14, v16]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl; exact hv10; exact hv11; exact hv13; exact hv14; exact hv16
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  let p0 : CertRW (substFrom 0 ts (gAtom2 k0 (.var 0) (.var 1) (.var 2)) :: side3) :=
    certCast (by simp only [ts, side3, side2, side1, v10, v11, v13, v14, v16, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl])
      (certLitInSide (gTerm2 k0 v10 v11 v13) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hside3)
  let p1 : CertRW (substFrom 0 ts (gAtom2 k1 (.var 0) (.var 1) (.var 3)) :: side3) :=
    certCast (by simp only [ts, side3, side2, side1, v10, v11, v13, v14, v16, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_3 hts hbl])
      (certLitInSide (gTerm2 k1 v10 v11 v14) (List.mem_cons_of_mem _ List.mem_cons_self) hside3)
  let p2 : CertRW (substFrom 0 ts (gAtom2 k2 (.var 2) (.var 3) (.var 4)) :: side3) :=
    certCast (by simp only [ts, side3, side2, side1, v10, v11, v13, v14, v16, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_2 hts hbl, substTermFrom_3 hts hbl, substTermFrom_4 hts hbl])
      (certLitInSide (gTerm2 k2 v13 v14 v16) List.mem_cons_self hside3)
  let pRaw : CertRW (gAtom2 kq v10 v11 v16 :: side3) :=
    certCast (by simp only [ts, side3, side2, side1, v10, v11, v13, v14, v16, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_4 hts hbl])
      (certClause3Use ts (gAtom2 k0 (.var 0) (.var 1) (.var 2)) (gAtom2 k1 (.var 0) (.var 1) (.var 3))
        (gAtom2 k2 (.var 2) (.var 3) (.var 4)) (gAtom2 kq (.var 0) (.var 1) (.var 4)) rfl rfl rfl rfl hts hbl
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))) hside3 p0 p1 p2)
  certExIntro (side := side3) 5 (gTerm2 kq v10 v11 (.var 5)) v16 hside3
    (certCast (by simp [side3, side2, side1, substTerm_gTerm2, substTerm, v10, v11, v13, v14, v16]) pRaw)

private theorem certW1Comp3A2_inner_rwLen_le (k0 k1 k2 kq : Nat)
    (hk0 : k0 ≤ 200) (hk1 : k1 ≤ 200) (hk2 : k2 ≤ 200) (hkq : kq ≤ 200)
    (hmem : dualNNF (clause3 5 (gAtom2 k0 (.var 0) (.var 1) (.var 2))
      (gAtom2 k1 (.var 0) (.var 1) (.var 3)) (gAtom2 k2 (.var 2) (.var 3) (.var 4))
      (gAtom2 kq (.var 0) (.var 1) (.var 4))) ∈ w1Side) :
    rwLen (certW1Comp3A2_inner k0 k1 k2 kq hmem).1 ≤ 22000000 := by
  unfold certW1Comp3A2_inner; dsimp only
  refine Nat.le_trans (certExIntro_rwLen_le _ _ _ _ _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have ht0 := termLen_gTerm2_v_le k0 hk0 (.var 10) (.var 11) (.var 13) (by decide) (by decide) (by decide)
  have ht1 := termLen_gTerm2_v_le k1 hk1 (.var 10) (.var 11) (.var 14) (by decide) (by decide) (by decide)
  have ht2 := termLen_gTerm2_v_le k2 hk2 (.var 13) (.var 14) (.var 16) (by decide) (by decide) (by decide)
  have hsw3' : seqWidth (.nmem (gTerm2 k2 (.var 13) (.var 14) (.var 16)) 0 ::
      .nmem (gTerm2 k1 (.var 10) (.var 11) (.var 14)) 0 :: .nmem (gTerm2 k0 (.var 10) (.var 11) (.var 13)) 0 :: w1Side) ≤ 430000 :=
    Nat.le_trans (seqWidth_w1_c3_le (gTerm2 k0 (.var 10) (.var 11) (.var 13)) (gTerm2 k1 (.var 10) (.var 11) (.var 14))
      (gTerm2 k2 (.var 13) (.var 14) (.var 16)) (by omega) (by omega) (by omega)) (by decide)
  refine Nat.le_trans (Nat.add_le_add_right (side_c3_bound rfl rfl rfl rfl _ _ _ _ _ _ _ hsw3' (by simp)
    (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide))
    (by rw [nnfLen_gAtom2]; simp [termLen]; omega) (by rw [nnfLen_gAtom2]; simp [termLen]; omega)
    (by rw [nnfLen_gAtom2]; simp [termLen]; omega) (by rw [nnfLen_gAtom2]; simp [termLen]; omega)) _) ?_
  rw [certCast_rwLen, certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLitInSide_rwLen_le _ _ _) _) ?_
  have hs3 : noShadowSeq (.nmem (gTerm2 k2 (.var 13) (.var 14) (.var 16)) 0 ::
      .nmem (gTerm2 k1 (.var 10) (.var 11) (.var 14)) 0 :: .nmem (gTerm2 k0 (.var 10) (.var 11) (.var 13)) 0 :: w1Side) :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl w1Side_noShadowSeq))
  have hl1 := certLitInSide_rwLen_le (gTerm2 k1 (.var 10) (.var 11) (.var 14)) (List.mem_cons_of_mem _ List.mem_cons_self) hs3
  have hl2 := certLitInSide_rwLen_le (gTerm2 k2 (.var 13) (.var 14) (.var 16)) List.mem_cons_self hs3
  generalize rwLen (certLitInSide (gTerm2 k1 (.var 10) (.var 11) (.var 14)) _ _).1 = r1 at hl1 ⊢
  generalize rwLen (certLitInSide (gTerm2 k2 (.var 13) (.var 14) (.var 16)) _ _).1 = r2 at hl2 ⊢
  generalize seqWidth (.nmem (gTerm2 k2 (.var 13) (.var 14) (.var 16)) 0 ::
    .nmem (gTerm2 k1 (.var 10) (.var 11) (.var 14)) 0 :: .nmem (gTerm2 k0 (.var 10) (.var 11) (.var 13)) 0 :: w1Side) = sw3 at hsw3' hl1 hl2 ⊢
  simp only [termLen_gTerm2, termLen] at ⊢; omega

private def certW1Comp3A2_elim3 (k0 k1 k2 kq : Nat)
    (hmem : dualNNF (clause3 5 (gAtom2 k0 (.var 0) (.var 1) (.var 2))
      (gAtom2 k1 (.var 0) (.var 1) (.var 3)) (gAtom2 k2 (.var 2) (.var 3) (.var 4))
      (gAtom2 kq (.var 0) (.var 1) (.var 4))) ∈ w1Side)
    (p2 : CertRW (.ex 5 (gAtom2 k2 (.var 13) (.var 14) (.var 5)) :: w1Side)) :
    CertRW (.ex 5 (gAtom2 kq (.var 10) (.var 11) (.var 5)) ::
            .nmem (gTerm2 k1 (.var 10) (.var 11) (.var 14)) 0 ::
            .nmem (gTerm2 k0 (.var 10) (.var 11) (.var 13)) 0 :: w1Side) :=
  let v10 := Term.var 10; let v11 := Term.var 11; let v13 := Term.var 13; let v14 := Term.var 14
  let side1 := .nmem (gTerm2 k0 v10 v11 v13) 0 :: w1Side
  let side2 := .nmem (gTerm2 k1 v10 v11 v14) 0 :: side1
  have hside2 : noShadowSeq side2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl w1Side_noShadowSeq)
  certExElimMem 5 16 (gTerm2 k2 v13 v14 (.var 5)) (.ex 5 (gAtom2 kq v10 v11 (.var 5))) rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars, v10]) (by simp [termVars, v11]) (by simp [termVars]))
    (fun q hq => by
      simp only [List.mem_cons] at hq; rcases hq with rfl | rfl | hm
      · simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars])
      · simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars])
      · exact w1Side_closed 16 q hm)
    (fun _ => not_mem_termVars_gTerm2 (by simp [termVars, v13]) (by simp [termVars, v14]) (by simp [termVars]))
    hside2 (certLiftW1 _ rfl hside2 (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) p2)
    (certCast (by simp [side2, side1, substTerm_gTerm2, substTerm, v10, v11, v13, v14])
      (certWkSwap2 rfl rfl hside2 (certW1Comp3A2_inner k0 k1 k2 kq hmem)))

private theorem certW1Comp3A2_elim3_rwLen_le (k0 k1 k2 kq : Nat)
    (hk0 : k0 ≤ 200) (hk1 : k1 ≤ 200) (hk2 : k2 ≤ 200) (hkq : kq ≤ 200)
    (hmem : dualNNF (clause3 5 (gAtom2 k0 (.var 0) (.var 1) (.var 2))
      (gAtom2 k1 (.var 0) (.var 1) (.var 3)) (gAtom2 k2 (.var 2) (.var 3) (.var 4))
      (gAtom2 kq (.var 0) (.var 1) (.var 4))) ∈ w1Side)
    (p2 : CertRW (.ex 5 (gAtom2 k2 (.var 13) (.var 14) (.var 5)) :: w1Side)) :
    rwLen (certW1Comp3A2_elim3 k0 k1 k2 kq hmem p2).1 ≤ rwLen p2.1 + 26000000 := by
  unfold certW1Comp3A2_elim3; dsimp only
  refine Nat.le_trans (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLiftW1_rwLen_le _ _ _ _ _) _) ?_
  have hin := certW1Comp3A2_inner_rwLen_le k0 k1 k2 kq hk0 hk1 hk2 hkq hmem
  have ht0 := termLen_gTerm2_v_le k0 hk0 (.var 10) (.var 11) (.var 13) (by decide) (by decide) (by decide)
  have ht1 := termLen_gTerm2_v_le k1 hk1 (.var 10) (.var 11) (.var 14) (by decide) (by decide) (by decide)
  have hsw2 := seqWidth_w1_c2_le (gTerm2 k0 (.var 10) (.var 11) (.var 13)) (gTerm2 k1 (.var 10) (.var 11) (.var 14)) (by omega) (by omega)
  generalize rwLen p2.1 = rp2
  generalize rwLen (certW1Comp3A2_inner k0 k1 k2 kq hmem).1 = rin at hin ⊢
  generalize seqWidth (.nmem (gTerm2 k1 (.var 10) (.var 11) (.var 14)) 0 :: .nmem (gTerm2 k0 (.var 10) (.var 11) (.var 13)) 0 :: w1Side) = sw2 at hsw2 ⊢
  simp only [nnfLen, termLen_gTerm2, termLen]; omega

private def certW1Comp3A2_elim2 (k0 k1 k2 kq : Nat)
    (hmem : dualNNF (clause3 5 (gAtom2 k0 (.var 0) (.var 1) (.var 2))
      (gAtom2 k1 (.var 0) (.var 1) (.var 3)) (gAtom2 k2 (.var 2) (.var 3) (.var 4))
      (gAtom2 kq (.var 0) (.var 1) (.var 4))) ∈ w1Side)
    (p1 : CertRW (.ex 5 (gAtom2 k1 (.var 10) (.var 11) (.var 5)) :: w1Side))
    (p2 : CertRW (.ex 5 (gAtom2 k2 (.var 13) (.var 14) (.var 5)) :: w1Side)) :
    CertRW (.ex 5 (gAtom2 kq (.var 10) (.var 11) (.var 5)) ::
            .nmem (gTerm2 k0 (.var 10) (.var 11) (.var 13)) 0 :: w1Side) :=
  let v10 := Term.var 10; let v11 := Term.var 11; let v13 := Term.var 13
  let side1 := .nmem (gTerm2 k0 v10 v11 v13) 0 :: w1Side
  have hside1 : noShadowSeq side1 := noShadowSeq_cons_of rfl w1Side_noShadowSeq
  certExElimMem 5 14 (gTerm2 k1 v10 v11 (.var 5)) (.ex 5 (gAtom2 kq v10 v11 (.var 5))) rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars, v10]) (by simp [termVars, v11]) (by simp [termVars]))
    (fun q hq => by
      simp only [List.mem_cons] at hq; rcases hq with rfl | hm
      · simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars])
      · exact w1Side_closed 14 q hm)
    (fun _ => not_mem_termVars_gTerm2 (by simp [termVars, v10]) (by simp [termVars, v11]) (by simp [termVars]))
    hside1 (certLiftW1 _ rfl hside1 (fun _ h => List.mem_cons_of_mem _ h) p1)
    (certCast (by simp [side1, substTerm_gTerm2, substTerm, v10, v11, v13])
      (certWkSwap2 rfl rfl hside1 (certW1Comp3A2_elim3 k0 k1 k2 kq hmem p2)))

private theorem certW1Comp3A2_elim2_rwLen_le (k0 k1 k2 kq : Nat)
    (hk0 : k0 ≤ 200) (hk1 : k1 ≤ 200) (hk2 : k2 ≤ 200) (hkq : kq ≤ 200)
    (hmem : dualNNF (clause3 5 (gAtom2 k0 (.var 0) (.var 1) (.var 2))
      (gAtom2 k1 (.var 0) (.var 1) (.var 3)) (gAtom2 k2 (.var 2) (.var 3) (.var 4))
      (gAtom2 kq (.var 0) (.var 1) (.var 4))) ∈ w1Side)
    (p1 : CertRW (.ex 5 (gAtom2 k1 (.var 10) (.var 11) (.var 5)) :: w1Side))
    (p2 : CertRW (.ex 5 (gAtom2 k2 (.var 13) (.var 14) (.var 5)) :: w1Side)) :
    rwLen (certW1Comp3A2_elim2 k0 k1 k2 kq hmem p1 p2).1 ≤ rwLen p1.1 + rwLen p2.1 + 30000000 := by
  unfold certW1Comp3A2_elim2; dsimp only
  refine Nat.le_trans (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLiftW1_rwLen_le _ _ _ _ _) _) ?_
  have he3 := certW1Comp3A2_elim3_rwLen_le k0 k1 k2 kq hk0 hk1 hk2 hkq hmem p2
  have ht0 := termLen_gTerm2_v_le k0 hk0 (.var 10) (.var 11) (.var 13) (by decide) (by decide) (by decide)
  have hsw1 := seqWidth_w1_c1_le (gTerm2 k0 (.var 10) (.var 11) (.var 13)) (by omega)
  generalize rwLen p1.1 = rp1
  generalize rwLen p2.1 = rp2 at he3 ⊢
  generalize rwLen (certW1Comp3A2_elim3 k0 k1 k2 kq hmem p2).1 = re3 at he3 ⊢
  generalize seqWidth (.nmem (gTerm2 k0 (.var 10) (.var 11) (.var 13)) 0 :: w1Side) = sw1 at hsw1 ⊢
  simp only [nnfLen, termLen_gTerm2, termLen]; omega

private def certW1Comp3Arity2 (k0 k1 k2 kq : Nat)
    (hmem : dualNNF (clause3 5 (gAtom2 k0 (.var 0) (.var 1) (.var 2))
      (gAtom2 k1 (.var 0) (.var 1) (.var 3)) (gAtom2 k2 (.var 2) (.var 3) (.var 4))
      (gAtom2 kq (.var 0) (.var 1) (.var 4))) ∈ w1Side)
    (p0 : CertRW (.ex 5 (gAtom2 k0 (.var 10) (.var 11) (.var 5)) :: w1Side))
    (p1 : CertRW (.ex 5 (gAtom2 k1 (.var 10) (.var 11) (.var 5)) :: w1Side))
    (p2 : CertRW (.ex 5 (gAtom2 k2 (.var 13) (.var 14) (.var 5)) :: w1Side)) :
    CertRW (.all 0 (.all 1 (.ex 5 (gAtom2 kq (.var 0) (.var 1) (.var 5)))) :: w1Side) :=
  let v10 := Term.var 10; let v11 := Term.var 11; let v13 := Term.var 13
  let pE1 : CertRW (.ex 5 (gAtom2 kq v10 v11 (.var 5)) :: w1Side) :=
    certExElimMem 5 13 (gTerm2 k0 v10 v11 (.var 5)) (.ex 5 (gAtom2 kq v10 v11 (.var 5))) rfl
      (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars, v10]) (by simp [termVars, v11]) (by simp [termVars]))
      (w1Side_closed 13) (fun _ => not_mem_termVars_gTerm2 (by simp [termVars, v10]) (by simp [termVars, v11]) (by simp [termVars]))
      w1Side_noShadowSeq p0
      (certCast (by simp [substTerm_gTerm2, substTerm, v10, v11])
        (certWkSwap2 rfl rfl w1Side_noShadowSeq (certW1Comp3A2_elim2 k0 k1 k2 kq hmem p1 p2)))
  certCloseAll2 (.ex 5 (gAtom2 kq (.var 0) (.var 1) (.var 5))) rfl (by simp [substNNF, noShadowingNNF])
    (by simp [freeForTermNNF, termVars]) (by simp [substNNF, freeForTermNNF, termVars])
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (by simp [substNNF, freeVarsNNF, substTerm_gTerm2, substTerm]
        exact not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [substNNF, substTerm_gTerm2, substTerm, v10, v11]) pE1)

private theorem certW1Comp3Arity2_rwLen_le (k0 k1 k2 kq : Nat)
    (hk0 : k0 ≤ 200) (hk1 : k1 ≤ 200) (hk2 : k2 ≤ 200) (hkq : kq ≤ 200)
    (hmem : dualNNF (clause3 5 (gAtom2 k0 (.var 0) (.var 1) (.var 2))
      (gAtom2 k1 (.var 0) (.var 1) (.var 3)) (gAtom2 k2 (.var 2) (.var 3) (.var 4))
      (gAtom2 kq (.var 0) (.var 1) (.var 4))) ∈ w1Side)
    (p0 : CertRW (.ex 5 (gAtom2 k0 (.var 10) (.var 11) (.var 5)) :: w1Side))
    (p1 : CertRW (.ex 5 (gAtom2 k1 (.var 10) (.var 11) (.var 5)) :: w1Side))
    (p2 : CertRW (.ex 5 (gAtom2 k2 (.var 13) (.var 14) (.var 5)) :: w1Side)) :
    rwLen (certW1Comp3Arity2 k0 k1 k2 kq hmem p0 p1 p2).1 ≤ rwLen p0.1 + rwLen p1.1 + rwLen p2.1 + 35000000 := by
  unfold certW1Comp3Arity2; dsimp only
  have hlenF : nnfLen (.ex 5 (gAtom2 kq (.var 0) (.var 1) (.var 5))) ≤ 2000 := by
    simp only [nnfLen, termLen_gTerm2, termLen]; omega
  have hlenF1 : nnfLen (substNNF 0 (.var 10) (.ex 5 (gAtom2 kq (.var 0) (.var 1) (.var 5)))) ≤ 25000 := by
    simp only [substNNF, show (5 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      substTerm_gTerm2, substTerm, beq_self_eq_true, show (1 == 0) = false from rfl,
      nnfLen, termLen_gTerm2, termLen]; omega
  refine Nat.le_trans (certCloseAll2_rwLen_le _ _ _ _ _ _ _ hlenF hlenF1 _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]
  have he2 := certW1Comp3A2_elim2_rwLen_le k0 k1 k2 kq hk0 hk1 hk2 hkq hmem p1 p2
  have hsw0 := seqWidth_w1Side_le
  generalize rwLen p0.1 = rp0
  generalize rwLen p1.1 = rp1 at he2 ⊢
  generalize rwLen p2.1 = rp2 at he2 ⊢
  generalize rwLen (certW1Comp3A2_elim2 k0 k1 k2 kq hmem p1 p2).1 = re2 at he2 ⊢
  generalize seqWidth w1Side = sw0 at hsw0 ⊢
  simp only [nnfLen, termLen_gTerm2, termLen]; omega

/-- Generic 3-premise composition at arity 3 (`clause3 6`, eigen-vars `13, 14, 16`, open args `a b c`):
    powers `h149, h156, h148, h33, h132, h111, h100, h112, h115`! -/
private def certW1Comp3A3_inner (k0 k1 k2 kq : Nat) (a b c : Term)
    (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hmem : dualNNF (clause3 6 (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom3 k1 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 k2 (.var 3) (.var 4) (.var 5))
      (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 5))) ∈ w1Side) :
    CertRW (.ex 5 (gAtom3 kq a b c (.var 5)) ::
            .nmem (gTerm2 k2 (.var 13) (.var 14) (.var 16)) 0 ::
            .nmem (gTerm3 k1 a b c (.var 14)) 0 ::
            .nmem (gTerm3 k0 a b c (.var 13)) 0 :: w1Side) :=
  let v13 := Term.var 13; let v14 := Term.var 14; let v16 := Term.var 16
  let side1 := .nmem (gTerm3 k0 a b c v13) 0 :: w1Side
  let side2 := .nmem (gTerm3 k1 a b c v14) 0 :: side1
  let side3 := .nmem (gTerm2 k2 v13 v14 v16) 0 :: side2
  have hside3 : noShadowSeq side3 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl w1Side_noShadowSeq))
  let ts := [a, b, c, v13, v14, v16]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl; exact ha; exact hb; exact hc; exact hv13; exact hv14; exact hv16
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  let p0 : CertRW (substFrom 0 ts (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3)) :: side3) :=
    certCast (by simp only [ts, side3, side2, side1, v13, v14, v16, substFrom_mem, substTermFrom_gTerm3,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl, substTermFrom_3 hts hbl])
      (certLitInSide (gTerm3 k0 a b c v13) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hside3)
  let p1 : CertRW (substFrom 0 ts (gAtom3 k1 (.var 0) (.var 1) (.var 2) (.var 4)) :: side3) :=
    certCast (by simp only [ts, side3, side2, side1, v13, v14, v16, substFrom_mem, substTermFrom_gTerm3,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl, substTermFrom_4 hts hbl])
      (certLitInSide (gTerm3 k1 a b c v14) (List.mem_cons_of_mem _ List.mem_cons_self) hside3)
  let p2 : CertRW (substFrom 0 ts (gAtom2 k2 (.var 3) (.var 4) (.var 5)) :: side3) :=
    certCast (by simp only [ts, side3, side2, side1, v13, v14, v16, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_3 hts hbl, substTermFrom_4 hts hbl, substTermFrom_5 hts hbl])
      (certLitInSide (gTerm2 k2 v13 v14 v16) List.mem_cons_self hside3)
  let pRaw : CertRW (gAtom3 kq a b c v16 :: side3) :=
    certCast (by simp only [ts, side3, side2, side1, v13, v14, v16, substFrom_mem, substTermFrom_gTerm3,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl, substTermFrom_5 hts hbl])
      (certClause3Use ts (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
        (gAtom3 k1 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 k2 (.var 3) (.var 4) (.var 5))
        (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 5)) rfl rfl rfl rfl hts hbl
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))) hside3 p0 p1 p2)
  certExIntro (side := side3) 5 (gTerm3 kq a b c (.var 5)) v16 hside3
    (certCast (by simp only [side3, side2, side1, substTerm_gTerm3, substTerm, beq_self_eq_true, ↓reduceIte,
      substTerm_highVars (by omega : 5 < 10) ha, substTerm_highVars (by omega : 5 < 10) hb,
      substTerm_highVars (by omega : 5 < 10) hc, v13, v14, v16]) pRaw)

private theorem certW1Comp3A3_inner_rwLen_le (k0 k1 k2 kq : Nat)
    (hk0 : k0 ≤ 200) (hk1 : k1 ≤ 200) (hk2 : k2 ≤ 200) (hkq : kq ≤ 200)
    (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (hmem : dualNNF (clause3 6 (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom3 k1 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 k2 (.var 3) (.var 4) (.var 5))
      (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 5))) ∈ w1Side) :
    rwLen (certW1Comp3A3_inner k0 k1 k2 kq a b c ha hb hc hmem).1 ≤ 22000000 := by
  unfold certW1Comp3A3_inner; dsimp only
  refine Nat.le_trans (certExIntro_rwLen_le _ _ _ _ _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have ht0 := termLen_gTerm3_v_le k0 hk0 a b c (.var 13) hla hlb hlc (by decide)
  have ht1 := termLen_gTerm3_v_le k1 hk1 a b c (.var 14) hla hlb hlc (by decide)
  have ht2 := termLen_gTerm2_v_le k2 hk2 (.var 13) (.var 14) (.var 16) (by decide) (by decide) (by decide)
  have hsw3' : seqWidth (.nmem (gTerm2 k2 (.var 13) (.var 14) (.var 16)) 0 ::
      .nmem (gTerm3 k1 a b c (.var 14)) 0 :: .nmem (gTerm3 k0 a b c (.var 13)) 0 :: w1Side) ≤ 430000 :=
    Nat.le_trans (seqWidth_w1_c3_le (gTerm3 k0 a b c (.var 13)) (gTerm3 k1 a b c (.var 14))
      (gTerm2 k2 (.var 13) (.var 14) (.var 16)) (by omega) (by omega) (by omega)) (by decide)
  refine Nat.le_trans (Nat.add_le_add_right (side_c3_bound rfl rfl rfl rfl _ _ _ _ _ _ _ hsw3' (by simp)
    (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by
      simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · decide
      · decide
      · decide))
    (by rw [nnfLen_gAtom3]; simp [termLen]; omega) (by rw [nnfLen_gAtom3]; simp [termLen]; omega)
    (by rw [nnfLen_gAtom2]; simp [termLen]; omega) (by rw [nnfLen_gAtom3]; simp [termLen]; omega)) _) ?_
  rw [certCast_rwLen, certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLitInSide_rwLen_le _ _ _) _) ?_
  have hs3 : noShadowSeq (.nmem (gTerm2 k2 (.var 13) (.var 14) (.var 16)) 0 ::
      .nmem (gTerm3 k1 a b c (.var 14)) 0 :: .nmem (gTerm3 k0 a b c (.var 13)) 0 :: w1Side) :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl w1Side_noShadowSeq))
  have hl1 := certLitInSide_rwLen_le (gTerm3 k1 a b c (.var 14)) (List.mem_cons_of_mem _ List.mem_cons_self) hs3
  have hl2 := certLitInSide_rwLen_le (gTerm2 k2 (.var 13) (.var 14) (.var 16)) List.mem_cons_self hs3
  generalize rwLen (certLitInSide (gTerm3 k1 a b c (.var 14)) _ _).1 = r1 at hl1 ⊢
  generalize rwLen (certLitInSide (gTerm2 k2 (.var 13) (.var 14) (.var 16)) _ _).1 = r2 at hl2 ⊢
  generalize seqWidth (.nmem (gTerm2 k2 (.var 13) (.var 14) (.var 16)) 0 ::
    .nmem (gTerm3 k1 a b c (.var 14)) 0 :: .nmem (gTerm3 k0 a b c (.var 13)) 0 :: w1Side) = sw3 at hsw3' hl1 hl2 ⊢
  simp only [termLen_gTerm3, termLen] at ⊢; omega

private def certW1Comp3A3_elim3 (k0 k1 k2 kq : Nat) (a b c : Term)
    (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c)
    (hmem : dualNNF (clause3 6 (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom3 k1 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 k2 (.var 3) (.var 4) (.var 5))
      (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 5))) ∈ w1Side)
    (p2 : CertRW (.ex 5 (gAtom2 k2 (.var 13) (.var 14) (.var 5)) :: w1Side)) :
    CertRW (.ex 5 (gAtom3 kq a b c (.var 5)) ::
            .nmem (gTerm3 k1 a b c (.var 14)) 0 ::
            .nmem (gTerm3 k0 a b c (.var 13)) 0 :: w1Side) :=
  let v13 := Term.var 13; let v14 := Term.var 14
  let side1 := .nmem (gTerm3 k0 a b c v13) 0 :: w1Side
  let side2 := .nmem (gTerm3 k1 a b c v14) 0 :: side1
  have hside2 : noShadowSeq side2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl w1Side_noShadowSeq)
  certExElimMem 5 16 (gTerm2 k2 v13 v14 (.var 5)) (.ex 5 (gAtom3 kq a b c (.var 5))) rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm3 h16.1 h16.2.1 h16.2.2 (by simp [termVars]))
    (fun q hq => by
      simp only [List.mem_cons] at hq; rcases hq with rfl | rfl | hm
      · simp [freeVarsNNF]; exact not_mem_termVars_gTerm3 h16.1 h16.2.1 h16.2.2 (by simp [termVars])
      · simp [freeVarsNNF]; exact not_mem_termVars_gTerm3 h16.1 h16.2.1 h16.2.2 (by simp [termVars])
      · exact w1Side_closed 16 q hm)
    (fun _ => not_mem_termVars_gTerm2 (by simp [termVars, v13]) (by simp [termVars, v14]) (by simp [termVars]))
    hside2 (certLiftW1 _ rfl hside2 (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) p2)
    (certCast (by simp [side2, side1, substTerm_gTerm2, substTerm, v13, v14])
      (certWkSwap2 rfl rfl hside2 (certW1Comp3A3_inner k0 k1 k2 kq a b c ha hb hc hmem)))

private theorem certW1Comp3A3_elim3_rwLen_le (k0 k1 k2 kq : Nat)
    (hk0 : k0 ≤ 200) (hk1 : k1 ≤ 200) (hk2 : k2 ≤ 200) (hkq : kq ≤ 200)
    (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c)
    (hmem : dualNNF (clause3 6 (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom3 k1 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 k2 (.var 3) (.var 4) (.var 5))
      (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 5))) ∈ w1Side)
    (p2 : CertRW (.ex 5 (gAtom2 k2 (.var 13) (.var 14) (.var 5)) :: w1Side)) :
    rwLen (certW1Comp3A3_elim3 k0 k1 k2 kq a b c ha hb hc h16 hmem p2).1 ≤ rwLen p2.1 + 26000000 := by
  unfold certW1Comp3A3_elim3; dsimp only
  refine Nat.le_trans (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLiftW1_rwLen_le _ _ _ _ _) _) ?_
  have hin := certW1Comp3A3_inner_rwLen_le k0 k1 k2 kq hk0 hk1 hk2 hkq a b c ha hb hc hla hlb hlc hmem
  have ht0 := termLen_gTerm3_v_le k0 hk0 a b c (.var 13) hla hlb hlc (by decide)
  have ht1 := termLen_gTerm3_v_le k1 hk1 a b c (.var 14) hla hlb hlc (by decide)
  have hsw2 := seqWidth_w1_c2_le (gTerm3 k0 a b c (.var 13)) (gTerm3 k1 a b c (.var 14)) (by omega) (by omega)
  generalize rwLen p2.1 = rp2
  generalize rwLen (certW1Comp3A3_inner k0 k1 k2 kq a b c ha hb hc hmem).1 = rin at hin ⊢
  generalize seqWidth (.nmem (gTerm3 k1 a b c (.var 14)) 0 :: .nmem (gTerm3 k0 a b c (.var 13)) 0 :: w1Side) = sw2 at hsw2 ⊢
  simp only [nnfLen, termLen_gTerm2, termLen_gTerm3, termLen]; omega

private def certW1Comp3A3_elim2 (k0 k1 k2 kq : Nat) (a b c : Term)
    (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c)
    (hmem : dualNNF (clause3 6 (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom3 k1 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 k2 (.var 3) (.var 4) (.var 5))
      (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 5))) ∈ w1Side)
    (p1 : CertRW (.ex 5 (gAtom3 k1 a b c (.var 5)) :: w1Side))
    (p2 : CertRW (.ex 5 (gAtom2 k2 (.var 13) (.var 14) (.var 5)) :: w1Side)) :
    CertRW (.ex 5 (gAtom3 kq a b c (.var 5)) :: .nmem (gTerm3 k0 a b c (.var 13)) 0 :: w1Side) :=
  let v13 := Term.var 13
  let side1 := .nmem (gTerm3 k0 a b c v13) 0 :: w1Side
  have hside1 : noShadowSeq side1 := noShadowSeq_cons_of rfl w1Side_noShadowSeq
  certExElimMem 5 14 (gTerm3 k1 a b c (.var 5)) (.ex 5 (gAtom3 kq a b c (.var 5))) rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm3 h14.1 h14.2.1 h14.2.2 (by simp [termVars]))
    (fun q hq => by
      simp only [List.mem_cons] at hq; rcases hq with rfl | hm
      · simp [freeVarsNNF]; exact not_mem_termVars_gTerm3 h14.1 h14.2.1 h14.2.2 (by simp [termVars])
      · exact w1Side_closed 14 q hm)
    (fun _ => not_mem_termVars_gTerm3 h14.1 h14.2.1 h14.2.2 (by simp [termVars]))
    hside1 (certLiftW1 _ rfl hside1 (fun _ h => List.mem_cons_of_mem _ h) p1)
    (certCast (by simp only [side1, v13, substTerm_gTerm3, substTerm, beq_self_eq_true, ↓reduceIte,
      substTerm_highVars (by omega : 5 < 10) ha, substTerm_highVars (by omega : 5 < 10) hb,
      substTerm_highVars (by omega : 5 < 10) hc])
      (certWkSwap2 rfl rfl hside1 (certW1Comp3A3_elim3 k0 k1 k2 kq a b c ha hb hc h16 hmem p2)))

private theorem certW1Comp3A3_elim2_rwLen_le (k0 k1 k2 kq : Nat)
    (hk0 : k0 ≤ 200) (hk1 : k1 ≤ 200) (hk2 : k2 ≤ 200) (hkq : kq ≤ 200)
    (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c)
    (hmem : dualNNF (clause3 6 (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom3 k1 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 k2 (.var 3) (.var 4) (.var 5))
      (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 5))) ∈ w1Side)
    (p1 : CertRW (.ex 5 (gAtom3 k1 a b c (.var 5)) :: w1Side))
    (p2 : CertRW (.ex 5 (gAtom2 k2 (.var 13) (.var 14) (.var 5)) :: w1Side)) :
    rwLen (certW1Comp3A3_elim2 k0 k1 k2 kq a b c ha hb hc h14 h16 hmem p1 p2).1 ≤
      rwLen p1.1 + rwLen p2.1 + 30000000 := by
  unfold certW1Comp3A3_elim2; dsimp only
  refine Nat.le_trans (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLiftW1_rwLen_le _ _ _ _ _) _) ?_
  have he3 := certW1Comp3A3_elim3_rwLen_le k0 k1 k2 kq hk0 hk1 hk2 hkq a b c ha hb hc hla hlb hlc h16 hmem p2
  have ht0 := termLen_gTerm3_v_le k0 hk0 a b c (.var 13) hla hlb hlc (by decide)
  have hsw1 := seqWidth_w1_c1_le (gTerm3 k0 a b c (.var 13)) (by omega)
  generalize rwLen p1.1 = rp1
  generalize rwLen p2.1 = rp2 at he3 ⊢
  generalize rwLen (certW1Comp3A3_elim3 k0 k1 k2 kq a b c ha hb hc h16 hmem p2).1 = re3 at he3 ⊢
  generalize seqWidth (.nmem (gTerm3 k0 a b c (.var 13)) 0 :: w1Side) = sw1 at hsw1 ⊢
  simp only [nnfLen, termLen_gTerm3, termLen]; omega

private def certW1Comp3Arity3Open (k0 k1 k2 kq : Nat) (a b c : Term)
    (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c)
    (hmem : dualNNF (clause3 6 (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom3 k1 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 k2 (.var 3) (.var 4) (.var 5))
      (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 5))) ∈ w1Side)
    (p0 : CertRW (.ex 5 (gAtom3 k0 a b c (.var 5)) :: w1Side))
    (p1 : CertRW (.ex 5 (gAtom3 k1 a b c (.var 5)) :: w1Side))
    (p2 : CertRW (.ex 5 (gAtom2 k2 (.var 13) (.var 14) (.var 5)) :: w1Side)) :
    CertRW (.ex 5 (gAtom3 kq a b c (.var 5)) :: w1Side) :=
  certExElimMem 5 13 (gTerm3 k0 a b c (.var 5)) (.ex 5 (gAtom3 kq a b c (.var 5))) rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm3 h13.1 h13.2.1 h13.2.2 (by simp [termVars]))
    (w1Side_closed 13) (fun _ => not_mem_termVars_gTerm3 h13.1 h13.2.1 h13.2.2 (by simp [termVars]))
    w1Side_noShadowSeq p0
    (certCast (by simp only [substTerm_gTerm3, substTerm, beq_self_eq_true, ↓reduceIte,
      substTerm_highVars (by omega : 5 < 10) ha, substTerm_highVars (by omega : 5 < 10) hb,
      substTerm_highVars (by omega : 5 < 10) hc])
      (certWkSwap2 rfl rfl w1Side_noShadowSeq (certW1Comp3A3_elim2 k0 k1 k2 kq a b c ha hb hc h14 h16 hmem p1 p2)))

private theorem certW1Comp3Arity3Open_rwLen_le (k0 k1 k2 kq : Nat)
    (hk0 : k0 ≤ 200) (hk1 : k1 ≤ 200) (hk2 : k2 ≤ 200) (hkq : kq ≤ 200)
    (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c)
    (hmem : dualNNF (clause3 6 (gAtom3 k0 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom3 k1 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 k2 (.var 3) (.var 4) (.var 5))
      (gAtom3 kq (.var 0) (.var 1) (.var 2) (.var 5))) ∈ w1Side)
    (p0 : CertRW (.ex 5 (gAtom3 k0 a b c (.var 5)) :: w1Side))
    (p1 : CertRW (.ex 5 (gAtom3 k1 a b c (.var 5)) :: w1Side))
    (p2 : CertRW (.ex 5 (gAtom2 k2 (.var 13) (.var 14) (.var 5)) :: w1Side)) :
    rwLen (certW1Comp3Arity3Open k0 k1 k2 kq a b c ha hb hc h13 h14 h16 hmem p0 p1 p2).1 ≤
      rwLen p0.1 + rwLen p1.1 + rwLen p2.1 + 33000000 := by
  unfold certW1Comp3Arity3Open
  refine Nat.le_trans (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]
  have he2 := certW1Comp3A3_elim2_rwLen_le k0 k1 k2 kq hk0 hk1 hk2 hkq a b c ha hb hc hla hlb hlc h14 h16 hmem p1 p2
  have hsw0 := seqWidth_w1Side_le
  generalize rwLen p0.1 = rp0
  generalize rwLen p1.1 = rp1 at he2 ⊢
  generalize rwLen p2.1 = rp2 at he2 ⊢
  generalize rwLen (certW1Comp3A3_elim2 k0 k1 k2 kq a b c ha hb hc h14 h16 hmem p1 p2).1 = re2 at he2 ⊢
  generalize seqWidth w1Side = sw0 at hsw0 ⊢
  simp only [nnfLen, termLen_gTerm3, termLen]; omega

/-- Generic 2-argument existential primitive-recursion induction (`certExIndSide` on var `11`, IH var `15`, step eigen-var `16`):
    powers **Induction 5 (`h63` = `sub`)**, **Induction 6 (`h99` = `power`)**, AND **Induction 7 (`h131` = `divrev`)**! -/
private def certW1PrimRec2_baseInner (kBase kq : Nat)
    (hBaseCl : dualNNF (clause1 2 (gAtom1 kBase (.var 0) (.var 1)) (gAtom2 kq (.var 0) .zero (.var 1))) ∈ w1Side) :
    CertRW (.ex 15 (gAtom2 kq (.var 10) .zero (.var 15)) :: .nmem (gTerm1 kBase (.var 10) (.var 16)) 0 :: w1Side) :=
  let v10 := Term.var 10; let v16 := Term.var 16
  let side1 := .nmem (gTerm1 kBase v10 v16) 0 :: w1Side
  have hside1 : noShadowSeq side1 := noShadowSeq_cons_of rfl w1Side_noShadowSeq
  let ts := [v10, v16]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; rcases ht with rfl | rfl; exact hv10; exact hv16
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  let p0 : CertRW (substFrom 0 ts (gAtom1 kBase (.var 0) (.var 1)) :: side1) :=
    certCast (by simp only [ts, side1, v10, v16, substFrom_mem, substTermFrom_gTerm1,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certLitInSide (gTerm1 kBase v10 v16) List.mem_cons_self hside1)
  let pRaw : CertRW (gAtom2 kq v10 .zero v16 :: side1) :=
    certCast (by simp only [ts, side1, v10, v16, substFrom_mem, substTermFrom_gTerm2, substTermFrom_zero,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certClause1Use ts (gAtom1 kBase (.var 0) (.var 1)) (gAtom2 kq (.var 0) .zero (.var 1))
        rfl rfl hts hbl (List.mem_cons_of_mem _ hBaseCl) hside1 p0)
  certExIntro (side := side1) 15 (gTerm2 kq v10 .zero (.var 15)) v16 hside1
    (certCast (by simp [side1, substTerm_gTerm2, substTerm, v10, v16]) pRaw)

private theorem certW1PrimRec2_baseInner_rwLen_le (kBase kq : Nat) (hkB : kBase ≤ 200) (hkq : kq ≤ 200)
    (hBaseCl : dualNNF (clause1 2 (gAtom1 kBase (.var 0) (.var 1)) (gAtom2 kq (.var 0) .zero (.var 1))) ∈ w1Side) :
    rwLen (certW1PrimRec2_baseInner kBase kq hBaseCl).1 ≤ 7000000 := by
  unfold certW1PrimRec2_baseInner; dsimp only
  refine Nat.le_trans (certExIntro_rwLen_le _ _ _ _ _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certClause1Use_rwLen_le _ _ _ _ _ _ _ _ _ _) _) ?_
  rw [certCast_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLitInSide_rwLen_le _ _ _) _) ?_
  have htB := termLen_gTerm1_v_le kBase hkB (.var 10) (.var 16) (by decide) (by decide)
  have hsw1 := seqWidth_w1_c1_le (gTerm1 kBase (.var 10) (.var 16)) (by omega)
  have hM : maxTermLen [.var 10, .var 16] ≤ 20 := by decide
  have hlenB : nnfLen (gAtom1 kBase (.var 0) (.var 1)) ≤ 700 := by rw [nnfLen_gAtom1]; simp [termLen]; omega
  have hlenQ : nnfLen (gAtom2 kq (.var 0) .zero (.var 1)) ≤ 700 := by rw [nnfLen_gAtom2]; simp [termLen]; omega
  have hmB : nnfLen (gAtom1 kBase (.var 0) (.var 1)) * maxTermLen [.var 10, .var 16] ≤ 14000 := Nat.mul_le_mul hlenB hM
  have hmQ : nnfLen (gAtom2 kq (.var 0) .zero (.var 1)) * maxTermLen [.var 10, .var 16] ≤ 14000 := Nat.mul_le_mul hlenQ hM
  generalize seqWidth (.nmem (gTerm1 kBase (.var 10) (.var 16)) 0 :: w1Side) = sw1 at hsw1 ⊢
  generalize maxTermLen [.var 10, .var 16] = M at hM hmB hmQ ⊢
  simp only [nnfLen, termLen_gTerm1, termLen_gTerm2, termLen, List.length_cons, List.length_nil] at hmB hmQ ⊢; omega

private def certW1PrimRec2_base (kBase kq : Nat)
    (hBaseCl : dualNNF (clause1 2 (gAtom1 kBase (.var 0) (.var 1)) (gAtom2 kq (.var 0) .zero (.var 1))) ∈ w1Side)
    (pBase : CertRW (.ex 5 (gAtom1 kBase (.var 10) (.var 5)) :: w1Side)) :
    CertRW (.ex 15 (gAtom2 kq (.var 10) .zero (.var 15)) :: w1Side) :=
  let v10 := Term.var 10; let v16 := Term.var 16
  certExElimMem 5 16 (gTerm1 kBase v10 (.var 5)) (.ex 15 (gAtom2 kq v10 .zero (.var 15))) rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars, v10]) (by simp [termVars]) (by simp [termVars]))
    (w1Side_closed 16) (fun _ => not_mem_termVars_gTerm1 (by simp [termVars, v10]) (by simp [termVars]))
    w1Side_noShadowSeq pBase
    (certCast (by simp [substTerm_gTerm1, substTerm, v10])
      (certWkSwap2 rfl rfl w1Side_noShadowSeq (certW1PrimRec2_baseInner kBase kq hBaseCl)))

private theorem certW1PrimRec2_base_rwLen_le (kBase kq : Nat) (hkB : kBase ≤ 200) (hkq : kq ≤ 200)
    (hBaseCl : dualNNF (clause1 2 (gAtom1 kBase (.var 0) (.var 1)) (gAtom2 kq (.var 0) .zero (.var 1))) ∈ w1Side)
    (pBase : CertRW (.ex 5 (gAtom1 kBase (.var 10) (.var 5)) :: w1Side)) :
    rwLen (certW1PrimRec2_base kBase kq hBaseCl pBase).1 ≤ rwLen pBase.1 + 10000000 := by
  unfold certW1PrimRec2_base; dsimp only
  refine Nat.le_trans (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]
  have hin := certW1PrimRec2_baseInner_rwLen_le kBase kq hkB hkq hBaseCl
  have hsw0 := seqWidth_w1Side_le
  generalize rwLen pBase.1 = rpB
  generalize rwLen (certW1PrimRec2_baseInner kBase kq hBaseCl).1 = rin at hin ⊢
  generalize seqWidth w1Side = sw0 at hsw0 ⊢
  simp only [nnfLen, termLen_gTerm1, termLen_gTerm2, termLen]; omega

private def certW1PrimRec2_stepInner (kStep kq : Nat)
    (hStepCl : dualNNF (clause2 4 (gAtom2 kq (.var 0) (.var 1) (.var 2))
      (gAtom3 kStep (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom2 kq (.var 0) (.succ (.var 1)) (.var 3))) ∈ w1Side) :
    CertRW (.ex 15 (gAtom2 kq (.var 10) (.succ (.var 11)) (.var 15)) ::
            .nmem (gTerm3 kStep (.var 10) (.var 11) (.var 15) (.var 16)) 0 ::
            .nmem (gTerm2 kq (.var 10) (.var 11) (.var 15)) 0 :: w1Side) :=
  let v10 := Term.var 10; let v11 := Term.var 11; let v15 := Term.var 15; let v16 := Term.var 16
  let side1 := .nmem (gTerm2 kq v10 v11 v15) 0 :: w1Side
  let side2 := .nmem (gTerm3 kStep v10 v11 v15 v16) 0 :: side1
  have hside2 : noShadowSeq side2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl w1Side_noShadowSeq)
  let ts := [v10, v11, v15, v16]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl | rfl; exact hv10; exact hv11; exact hv15; exact hv16
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  let p0 : CertRW (substFrom 0 ts (gAtom2 kq (.var 0) (.var 1) (.var 2)) :: side2) :=
    certCast (by simp only [ts, side2, side1, v10, v11, v15, v16, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl])
      (certLitInSide (gTerm2 kq v10 v11 v15) (List.mem_cons_of_mem _ List.mem_cons_self) hside2)
  let p1 : CertRW (substFrom 0 ts (gAtom3 kStep (.var 0) (.var 1) (.var 2) (.var 3)) :: side2) :=
    certCast (by simp only [ts, side2, side1, v10, v11, v15, v16, substFrom_mem, substTermFrom_gTerm3,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl, substTermFrom_3 hts hbl])
      (certLitInSide (gTerm3 kStep v10 v11 v15 v16) List.mem_cons_self hside2)
  let pRaw : CertRW (gAtom2 kq v10 (.succ v11) v16 :: side2) :=
    certCast (by simp only [ts, side2, side1, v10, v11, v15, v16, substFrom_mem, substTermFrom_gTerm2, substTermFrom_succ,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_3 hts hbl])
      (certClause2Use ts (gAtom2 kq (.var 0) (.var 1) (.var 2))
        (gAtom3 kStep (.var 0) (.var 1) (.var 2) (.var 3))
        (gAtom2 kq (.var 0) (.succ (.var 1)) (.var 3)) rfl rfl rfl hts hbl
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hStepCl)) hside2 p0 p1)
  certExIntro (side := side2) 15 (gTerm2 kq v10 (.succ v11) (.var 15)) v16 hside2
    (certCast (by simp [side2, side1, substTerm_gTerm2, substTerm, v10, v11, v15, v16]) pRaw)

private theorem certW1PrimRec2_stepInner_rwLen_le (kStep kq : Nat) (hkS : kStep ≤ 200) (hkq : kq ≤ 200)
    (hStepCl : dualNNF (clause2 4 (gAtom2 kq (.var 0) (.var 1) (.var 2))
      (gAtom3 kStep (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom2 kq (.var 0) (.succ (.var 1)) (.var 3))) ∈ w1Side) :
    rwLen (certW1PrimRec2_stepInner kStep kq hStepCl).1 ≤ 17000000 := by
  unfold certW1PrimRec2_stepInner; dsimp only
  refine Nat.le_trans (certExIntro_rwLen_le _ _ _ _ _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  have ht0 := termLen_gTerm2_v_le kq hkq (.var 10) (.var 11) (.var 15) (by decide) (by decide) (by decide)
  have ht1 := termLen_gTerm3_v_le kStep hkS (.var 10) (.var 11) (.var 15) (.var 16) (by decide) (by decide) (by decide) (by decide)
  have hsw2' : seqWidth (.nmem (gTerm3 kStep (.var 10) (.var 11) (.var 15) (.var 16)) 0 ::
      .nmem (gTerm2 kq (.var 10) (.var 11) (.var 15)) 0 :: w1Side) ≤ 430000 :=
    Nat.le_trans (seqWidth_w1_c2_le (gTerm2 kq (.var 10) (.var 11) (.var 15)) (gTerm3 kStep (.var 10) (.var 11) (.var 15) (.var 16)) (by omega) (by omega)) (by decide)
  refine Nat.le_trans (Nat.add_le_add_right (side_c2_bound rfl rfl rfl _ _ _ _ _ _ hsw2' (by simp)
    (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> decide))
    (by rw [nnfLen_gAtom2]; simp [termLen]; omega) (by rw [nnfLen_gAtom3]; simp [termLen]; omega)
    (by rw [nnfLen_gAtom2]; simp [termLen]; omega)) _) ?_
  rw [certCast_rwLen, certCast_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLitInSide_rwLen_le _ _ _) _) ?_
  have hs2 : noShadowSeq (.nmem (gTerm3 kStep (.var 10) (.var 11) (.var 15) (.var 16)) 0 ::
      .nmem (gTerm2 kq (.var 10) (.var 11) (.var 15)) 0 :: w1Side) :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl w1Side_noShadowSeq)
  have hl1 := certLitInSide_rwLen_le (gTerm3 kStep (.var 10) (.var 11) (.var 15) (.var 16)) List.mem_cons_self hs2
  generalize rwLen (certLitInSide (gTerm3 kStep (.var 10) (.var 11) (.var 15) (.var 16)) _ _).1 = r1 at hl1 ⊢
  generalize seqWidth (.nmem (gTerm3 kStep (.var 10) (.var 11) (.var 15) (.var 16)) 0 ::
    .nmem (gTerm2 kq (.var 10) (.var 11) (.var 15)) 0 :: w1Side) = sw2 at hsw2' hl1 ⊢
  simp only [termLen_gTerm2, termLen] at ⊢; omega

private def certW1PrimRec2_step (kStep kq : Nat)
    (hStepCl : dualNNF (clause2 4 (gAtom2 kq (.var 0) (.var 1) (.var 2))
      (gAtom3 kStep (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom2 kq (.var 0) (.succ (.var 1)) (.var 3))) ∈ w1Side)
    (pStep : CertRW (.ex 5 (gAtom3 kStep (.var 10) (.var 11) (.var 15) (.var 5)) :: w1Side)) :
    CertRW (.ex 15 (gAtom2 kq (.var 10) (.succ (.var 11)) (.var 15)) ::
            .nmem (gTerm2 kq (.var 10) (.var 11) (.var 15)) 0 :: w1Side) :=
  let v10 := Term.var 10; let v11 := Term.var 11; let v15 := Term.var 15
  let t := gTerm2 kq v10 v11 v15
  let side1 := .nmem t 0 :: w1Side
  have hside1 : noShadowSeq side1 := noShadowSeq_cons_of rfl w1Side_noShadowSeq
  certExElimMem 5 16 (gTerm3 kStep v10 v11 v15 (.var 5)) (.ex 15 (gAtom2 kq v10 (.succ v11) (.var 15))) rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars, v10]) (by simp [termVars, v11]) (by simp [termVars]))
    (fun q hq => by
      simp only [List.mem_cons] at hq; rcases hq with rfl | hm
      · simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars])
      · exact w1Side_closed 16 q hm)
    (fun _ => not_mem_termVars_gTerm3 (by simp [termVars, v10]) (by simp [termVars, v11]) (by simp [termVars, v15]) (by simp [termVars]))
    hside1 (certLiftW1 _ rfl hside1 (fun _ h => List.mem_cons_of_mem _ h) pStep)
    (certCast (by simp [side1, t, substTerm_gTerm3, substTerm, v10, v11, v15])
      (certWkSwap2 rfl rfl hside1 (certW1PrimRec2_stepInner kStep kq hStepCl)))

private theorem certW1PrimRec2_step_rwLen_le (kStep kq : Nat) (hkS : kStep ≤ 200) (hkq : kq ≤ 200)
    (hStepCl : dualNNF (clause2 4 (gAtom2 kq (.var 0) (.var 1) (.var 2))
      (gAtom3 kStep (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom2 kq (.var 0) (.succ (.var 1)) (.var 3))) ∈ w1Side)
    (pStep : CertRW (.ex 5 (gAtom3 kStep (.var 10) (.var 11) (.var 15) (.var 5)) :: w1Side)) :
    rwLen (certW1PrimRec2_step kStep kq hStepCl pStep).1 ≤ rwLen pStep.1 + 21000000 := by
  unfold certW1PrimRec2_step; dsimp only
  refine Nat.le_trans (certExElimMem_rwLen_le _ _ _ _ _ _ _ _ _ _ _) ?_
  rw [certCast_rwLen, certWkSwap2, certWk_rwLen]; simp only [Nat.add_assoc]
  refine Nat.le_trans (Nat.add_le_add_right (certLiftW1_rwLen_le _ _ _ _ _) _) ?_
  have hStepIn := certW1PrimRec2_stepInner_rwLen_le kStep kq hkS hkq hStepCl
  have ht0 := termLen_gTerm2_v_le kq hkq (.var 10) (.var 11) (.var 15) (by decide) (by decide) (by decide)
  have hsw1 := seqWidth_w1_c1_le (gTerm2 kq (.var 10) (.var 11) (.var 15)) (by omega)
  generalize rwLen pStep.1 = rpS
  generalize rwLen (certW1PrimRec2_stepInner kStep kq hStepCl).1 = rin at hStepIn ⊢
  generalize seqWidth (.nmem (gTerm2 kq (.var 10) (.var 11) (.var 15)) 0 :: w1Side) = sw1 at hsw1 ⊢
  simp only [nnfLen, termLen_gTerm2, termLen_gTerm3, termLen]; omega

private def certW1PrimRec2 (kBase kStep kq : Nat)
    (hBaseCl : dualNNF (clause1 2 (gAtom1 kBase (.var 0) (.var 1)) (gAtom2 kq (.var 0) .zero (.var 1))) ∈ w1Side)
    (hStepCl : dualNNF (clause2 4 (gAtom2 kq (.var 0) (.var 1) (.var 2))
      (gAtom3 kStep (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom2 kq (.var 0) (.succ (.var 1)) (.var 3))) ∈ w1Side)
    (pBase : CertRW (.ex 5 (gAtom1 kBase (.var 10) (.var 5)) :: w1Side))
    (pStep : CertRW (.ex 5 (gAtom3 kStep (.var 10) (.var 11) (.var 15) (.var 5)) :: w1Side)) :
    CertRW (.all 0 (.all 1 (.ex 5 (gAtom2 kq (.var 0) (.var 1) (.var 5)))) :: w1Side) :=
  let v10 := Term.var 10; let v11 := Term.var 11; let v15 := Term.var 15
  let t := gTerm2 kq v10 v11 v15
  let pInd : CertRW (.all 11 (.ex 15 (.mem t 0)) :: w1Side) :=
    certExIndSide 11 15 t (by omega) w1Side_noShadowSeq (w1Side_closed 11) (w1Side_closed 15) w1Side_noSet1
      (certCast (by simp [t, substTerm_gTerm2, substTerm, v10, v11, v15]) (certW1PrimRec2_base kBase kq hBaseCl pBase))
      (certCast (by simp [t, substTerm_gTerm2, substTerm, v10, v11, v15])
        (certWkSwap2 rfl rfl w1Side_noShadowSeq (certW1PrimRec2_step kStep kq hStepCl pStep)))
  certCloseAll2Ex15 (gTerm2 kq (.var 0) (.var 1) (.var 5))
    (not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [t, substTerm_gTerm2, substTerm, v10, v11, v15]) pInd)

private theorem certW1PrimRec2_rwLen_le (kBase kStep kq : Nat)
    (hkB : kBase ≤ 200) (hkS : kStep ≤ 200) (hkq : kq ≤ 200)
    (hBaseCl : dualNNF (clause1 2 (gAtom1 kBase (.var 0) (.var 1)) (gAtom2 kq (.var 0) .zero (.var 1))) ∈ w1Side)
    (hStepCl : dualNNF (clause2 4 (gAtom2 kq (.var 0) (.var 1) (.var 2))
      (gAtom3 kStep (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom2 kq (.var 0) (.succ (.var 1)) (.var 3))) ∈ w1Side)
    (pBase : CertRW (.ex 5 (gAtom1 kBase (.var 10) (.var 5)) :: w1Side))
    (pStep : CertRW (.ex 5 (gAtom3 kStep (.var 10) (.var 11) (.var 15) (.var 5)) :: w1Side)) :
    rwLen (certW1PrimRec2 kBase kStep kq hBaseCl hStepCl pBase pStep).1 ≤
      rwLen pBase.1 + rwLen pStep.1 + 65000000 := by
  unfold certW1PrimRec2; dsimp only
  refine Nat.le_trans (certCloseAll2Ex15_rwLen_le _ _ _ _ (by rw [termLen_gTerm2]; simp [termLen]; omega) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (certExIndSide_rwLen_le _ _ _ _ _ _ _ _ _ _) _) ?_
  rw [certCast_rwLen, certCast_rwLen, certWkSwap2, certWk_rwLen]
  have hb := certW1PrimRec2_base_rwLen_le kBase kq hkB hkq hBaseCl pBase
  have hs := certW1PrimRec2_step_rwLen_le kStep kq hkS hkq hStepCl pStep
  have hsw0 := seqWidth_w1Side_le
  generalize rwLen pBase.1 = rpB at hb ⊢
  generalize rwLen pStep.1 = rpS at hs ⊢
  generalize rwLen (certW1PrimRec2_base kBase kq hBaseCl pBase).1 = rb at hb ⊢
  generalize rwLen (certW1PrimRec2_step kStep kq hStepCl pStep).1 = rs at hs ⊢
  generalize seqWidth w1Side = sw0 at hsw0 ⊢
  simp only [substTerm_gTerm2, substTerm, show (10 == 11) = false from rfl,
    show (15 == 11) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    termLen_gTerm2, termLen]; omega

/-! ### Part 2.8: All Remaining 28 W1 Graph Theorems (Ind 5 `sub`, Ind 6 `power`, Ind 7 `divrev`, `le`, `eq`, `choose`, `quot`, `rem`, `digit`) -/

private def certEx1OfMem (k : Nat) (a w : Term) (ha : highVars a)
    (p : CertRW (gAtom1 k a w :: w1Side)) :
    CertRW (.ex 5 (gAtom1 k a (.var 5)) :: w1Side) :=
  certExIntro (side := w1Side) 5 (gTerm1 k a (.var 5)) w w1Side_noShadowSeq
    (certCast (by simp only [substTerm_gTerm1, substTerm, beq_self_eq_true, ↓reduceIte,
      substTerm_highVars (by omega : 5 < 10) ha]) p)

private theorem certEx1OfMem_rwLen_le (k : Nat) (hk : k ≤ 200) (a w : Term) (ha : highVars a)
    (hla : termLen a ≤ 20) (hlw : termLen w ≤ 40) (p : CertRW (gAtom1 k a w :: w1Side)) :
    rwLen (certEx1OfMem k a w ha p).1 ≤ rwLen p.1 + 1000000 := by
  unfold certEx1OfMem
  refine Nat.le_trans (certExIntro_rwLen_le _ _ _ _ _) ?_
  rw [certCast_rwLen]
  have hsw := seqWidth_w1Side_le
  generalize rwLen p.1 = rp; generalize seqWidth w1Side = sw at hsw ⊢
  simp only [termLen_gTerm1, termLen]; omega

private def certEx2OfMem (k : Nat) (a b w : Term) (ha : highVars a) (hb : highVars b)
    (p : CertRW (gAtom2 k a b w :: w1Side)) :
    CertRW (.ex 5 (gAtom2 k a b (.var 5)) :: w1Side) :=
  certExIntro (side := w1Side) 5 (gTerm2 k a b (.var 5)) w w1Side_noShadowSeq
    (certCast (by simp only [substTerm_gTerm2, substTerm, beq_self_eq_true, ↓reduceIte,
      substTerm_highVars (by omega : 5 < 10) ha, substTerm_highVars (by omega : 5 < 10) hb]) p)

private theorem certEx2OfMem_rwLen_le (k : Nat) (hk : k ≤ 200) (a b w : Term)
    (ha : highVars a) (hb : highVars b) (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlw : termLen w ≤ 40)
    (p : CertRW (gAtom2 k a b w :: w1Side)) :
    rwLen (certEx2OfMem k a b w ha hb p).1 ≤ rwLen p.1 + 1000000 := by
  unfold certEx2OfMem
  refine Nat.le_trans (certExIntro_rwLen_le _ _ _ _ _) ?_
  rw [certCast_rwLen]
  have hsw := seqWidth_w1Side_le
  generalize rwLen p.1 = rp; generalize seqWidth w1Side = sw at hsw ⊢
  simp only [termLen_gTerm2, termLen]; omega

private def certEx3OfMem (k : Nat) (a b c w : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (p : CertRW (gAtom3 k a b c w :: w1Side)) :
    CertRW (.ex 5 (gAtom3 k a b c (.var 5)) :: w1Side) :=
  certExIntro (side := w1Side) 5 (gTerm3 k a b c (.var 5)) w w1Side_noShadowSeq
    (certCast (by simp only [substTerm_gTerm3, substTerm, beq_self_eq_true, ↓reduceIte,
      substTerm_highVars (by omega : 5 < 10) ha, substTerm_highVars (by omega : 5 < 10) hb,
      substTerm_highVars (by omega : 5 < 10) hc]) p)

private theorem certEx3OfMem_rwLen_le (k : Nat) (hk : k ≤ 200) (a b c w : Term)
    (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20) (hlw : termLen w ≤ 40)
    (p : CertRW (gAtom3 k a b c w :: w1Side)) :
    rwLen (certEx3OfMem k a b c w ha hb hc p).1 ≤ rwLen p.1 + 1000000 := by
  unfold certEx3OfMem
  refine Nat.le_trans (certExIntro_rwLen_le _ _ _ _ _) ?_
  rw [certCast_rwLen]
  have hsw := seqWidth_w1Side_le
  generalize rwLen p.1 = rp; generalize seqWidth w1Side = sw at hsw ⊢
  simp only [termLen_gTerm3, termLen]; omega

private def certCloseArity3W1 (k : Nat)
    (p : CertRW (.ex 5 (gAtom3 k (.var 10) (.var 11) (.var 12) (.var 5)) :: w1Side)) :
    CertRW (.all 0 (.all 1 (.all 2 (.ex 5 (gAtom3 k (.var 0) (.var 1) (.var 2) (.var 5))))) :: w1Side) :=
  certCloseAll3Ex (gTerm3 k (.var 0) (.var 1) (.var 2) (.var 5))
    (not_mem_termVars_gTerm3 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (not_mem_termVars_gTerm3 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (not_mem_termVars_gTerm3 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [substTerm_gTerm3, substTerm]) p)

private theorem certCloseArity3W1_rwLen_le (k : Nat) (hk : k ≤ 200)
    (p : CertRW (.ex 5 (gAtom3 k (.var 10) (.var 11) (.var 12) (.var 5)) :: w1Side)) :
    rwLen (certCloseArity3W1 k p).1 ≤ rwLen p.1 + 3500000 := by
  unfold certCloseArity3W1
  refine Nat.le_trans (certCloseAll3Ex_rwLen_le _ _ _ _ (by rw [termLen_gTerm3]; simp [termLen]; omega) _) ?_
  rw [certCast_rwLen]; exact Nat.le_refl _

private def certInstArity2W1 (k : Nat) (a b : Term) (ha : highVars a) (hb : highVars b)
    (pAll : CertRW (.all 0 (.all 1 (.ex 5 (gAtom2 k (.var 0) (.var 1) (.var 5)))) :: w1Side)) :
    CertRW (.ex 5 (gAtom2 k a b (.var 5)) :: w1Side) :=
  certCast (by simp only [substTerm_gTerm2, substTerm, show (1 == 0) = false from rfl,
    show (5 == 0) = false from rfl, show (5 == 1) = false from rfl, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte, substTerm_highVars (by omega : 1 < 10) ha])
    (certInstAll2Ex (gTerm2 k (.var 0) (.var 1) (.var 5)) a b ha hb pAll)

private theorem certInstArity2W1_rwLen_le (k : Nat) (hk : k ≤ 200) (a b : Term)
    (ha : highVars a) (hb : highVars b) (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40)
    (pAll : CertRW (.all 0 (.all 1 (.ex 5 (gAtom2 k (.var 0) (.var 1) (.var 5)))) :: w1Side)) :
    rwLen (certInstArity2W1 k a b ha hb pAll).1 ≤ rwLen pAll.1 + 4500000 := by
  unfold certInstArity2W1; rw [certCast_rwLen]
  exact certInstAll2Ex_rwLen_le _ _ _ _ _ (by rw [termLen_gTerm2]; simp [termLen]; omega) hla hlb _

private theorem h13_10_11_12 : 13 ∉ termVars (.var 10) ∧ 13 ∉ termVars (.var 11) ∧ 13 ∉ termVars (.var 12) := by simp [termVars]
private theorem h14_10_11_12 : 14 ∉ termVars (.var 10) ∧ 14 ∉ termVars (.var 11) ∧ 14 ∉ termVars (.var 12) := by simp [termVars]
private theorem h16_10_11_12 : 16 ∉ termVars (.var 10) ∧ 16 ∉ termVars (.var 11) ∧ 16 ∉ termVars (.var 12) := by simp [termVars]
private theorem h13_10_11_15 : 13 ∉ termVars (.var 10) ∧ 13 ∉ termVars (.var 11) ∧ 13 ∉ termVars (.var 15) := by simp [termVars]
private theorem h14_10_11_15 : 14 ∉ termVars (.var 10) ∧ 14 ∉ termVars (.var 11) ∧ 14 ∉ termVars (.var 15) := by simp [termVars]
private theorem h16_10_11_15 : 16 ∉ termVars (.var 10) ∧ 16 ∉ termVars (.var 11) ∧ 16 ∉ termVars (.var 15) := by simp [termVars]

/-! #### Group D: Induction 5 (`h63` = `sub`), `h70`, `h30` (`le`), `h64`, `h65`, `h66` (`eq`) -/

def certH70_open (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c) :
    CertRW (.ex 5 (gAtom3 70 a b c (.var 5)) :: w1Side) :=
  certW1Comp2Arity3Open 74 27 70 a b c ha hb hc h13 h14 (mem_w1_idx 7 rfl)
    (certEx3OfMem 74 a b c c ha hb hc (certH74 a b c ha hb hc)) (certH27 (.var 13) hv13)

theorem certH70_open_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c) :
    rwLen (certH70_open a b c ha hb hc h13 h14).1 ≤ 100000000 := by
  unfold certH70_open
  refine Nat.le_trans (certW1Comp2Arity3Open_rwLen_le 74 27 70 (by decide) (by decide) (by decide)
    a b c ha hb hc hla hlb hlc h13 h14 _ _ _) ?_
  have h0 : rwLen (certEx3OfMem 74 a b c c ha hb hc (certH74 a b c ha hb hc)).1 ≤ 5000000 :=
    Nat.le_trans (certEx3OfMem_rwLen_le 74 (by decide) a b c c ha hb hc hla hlb hlc (by omega) _)
      (Nat.le_trans (Nat.add_le_add_right (certH74_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)) _) (by decide))
  have h1 := certH27_rwLen_le (.var 13) hv13 (by decide)
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h0 h1) _) (by decide)

def h70Form : NNFForm := .all 0 (.all 1 (.all 2 (.ex 5 (gAtom3 70 (.var 0) (.var 1) (.var 2) (.var 5)))))
def certH70_all : CertRW (h70Form :: w1Side) :=
  certCloseArity3W1 70 (certH70_open (.var 10) (.var 11) (.var 12) hv10 hv11 hv12 h13_10_11_12 h14_10_11_12)
theorem certH70_all_rwLen_le : rwLen certH70_all.1 ≤ 105000000 :=
  Nat.le_trans (certCloseArity3W1_rwLen_le 70 (by decide) _)
    (Nat.le_trans (Nat.add_le_add_right (certH70_open_rwLen_le _ _ _ _ _ _ (by decide) (by decide) (by decide) _ _) _) (by decide))

/-- **Induction 5 (`h63` / `D4GeometryArithmetic.sub`)**: `∀ v0 ∀ v1 ∃ v5, gAtom2 63 v0 v1 v5`. -/
def h63SubForm : NNFForm := .all 0 (.all 1 (.ex 5 (gAtom2 63 (.var 0) (.var 1) (.var 5))))

def certH63_all : CertRW (h63SubForm :: w1Side) :=
  certW1PrimRec2 15 70 63 (mem_w1_idx 5 rfl) (mem_w1_idx 8 rfl)
    (certEx1OfMem 15 (.var 10) (.var 10) hv10 (certH15 (.var 10) hv10))
    (certH70_open (.var 10) (.var 11) (.var 15) hv10 hv11 hv15 h13_10_11_15 h14_10_11_15)

theorem certH63_all_rwLen_le : rwLen certH63_all.1 ≤ 170000000 := by
  unfold certH63_all
  refine Nat.le_trans (certW1PrimRec2_rwLen_le 15 70 63 (by decide) (by decide) (by decide) _ _ _ _) ?_
  have hb : rwLen (certEx1OfMem 15 (.var 10) (.var 10) hv10 (certH15 (.var 10) hv10)).1 ≤ 5000000 :=
    Nat.le_trans (certEx1OfMem_rwLen_le 15 (by decide) (.var 10) (.var 10) hv10 (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH15_rwLen_le (.var 10) hv10 (by decide)) _) (by decide))
  have hs := certH70_open_rwLen_le (.var 10) (.var 11) (.var 15) hv10 hv11 hv15 (by decide) (by decide) (by decide) h13_10_11_15 h14_10_11_15
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hb hs) _) (by decide)

def certH63 (a b : Term) (ha : highVars a) (hb : highVars b) : CertRW (.ex 5 (gAtom2 63 a b (.var 5)) :: w1Side) :=
  certInstArity2W1 63 a b ha hb certH63_all

theorem certH63_rwLen_le (a b : Term) (ha : highVars a) (hb : highVars b) (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) :
    rwLen (certH63 a b ha hb).1 ≤ 175000000 :=
  Nat.le_trans (certInstArity2W1_rwLen_le 63 (by decide) a b ha hb hla hlb _)
    (Nat.le_trans (Nat.add_le_add_right certH63_all_rwLen_le _) (by decide))

/-- Exact PA boundary law for `sub`: `∀ v0, gAtom2 63 v0 0 v0` (`x - 0 = x`, clause 5 from `h15`). -/
def h63ZeroRightForm : NNFForm := .all 0 (gAtom2 63 (.var 0) .zero (.var 0))

def certH63_zero_right : CertRW (h63ZeroRightForm :: w1Side) :=
  let ts := [Term.var 10, .var 10]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by simp [ts] at ht; subst ht; exact hv10
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  have hp0 : CertRW (substFrom 0 ts (gAtom1 15 (.var 0) (.var 1)) :: w1Side) :=
    certCast (by simp only [ts, substFrom_mem, substTermFrom_gTerm1, substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certH15 (.var 10) hv10)
  let pOpen : CertRW (gAtom2 63 (.var 10) .zero (.var 10) :: w1Side) :=
    certCast (by simp only [ts, substFrom_mem, substTermFrom_gTerm2, substTermFrom_zero,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certClause1Use ts (gAtom1 15 (.var 0) (.var 1)) (gAtom2 63 (.var 0) .zero (.var 1))
        rfl rfl hts hbl (mem_w1_idx 5 rfl) w1Side_noShadowSeq hp0)
  certCloseAll1 (gAtom2 63 (.var 0) .zero (.var 0)) rfl rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [substNNF, substTerm_gTerm2, substTerm]) pOpen)

theorem certH63_zero_right_rwLen_le : rwLen certH63_zero_right.1 ≤ 18000000 := by
  unfold certH63_zero_right; dsimp only
  refine Nat.le_trans (certCloseAll1_rwLen_le _ _ _ _ (by rw [nnfLen_gAtom2]; simp [termLen]) _) ?_
  rw [certCast_rwLen, certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (w1_c1_bound rfl rfl _ _ _ _ (by simp) (by decide)
    (by rw [nnfLen_gAtom1]; simp [termLen]) (by rw [nnfLen_gAtom2]; simp [termLen])) _) ?_
  rw [certCast_rwLen]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (certH15_rwLen_le (.var 10) hv10 (by decide)) _) _) (by decide)

/-- **`h30` (`D4GeometryArithmetic.le`)**: `∀ v0 ∀ v1 ∃ v5, gAtom2 30 v0 v1 v5`. -/
def h30LeForm : NNFForm := .all 0 (.all 1 (.ex 5 (gAtom2 30 (.var 0) (.var 1) (.var 5))))

def certH30_all : CertRW (h30LeForm :: w1Side) :=
  certW1Comp2Arity2 63 50 30 (mem_w1_idx 12 rfl) (certH63 (.var 10) (.var 11) hv10 hv11) (certH50 (.var 13) hv13)

theorem certH30_all_rwLen_le : rwLen certH30_all.1 ≤ 285000000 :=
  Nat.le_trans (certW1Comp2Arity2_rwLen_le 63 50 30 (by decide) (by decide) (by decide) _ _ _)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add
      (certH63_rwLen_le _ _ _ _ (by decide) (by decide)) (certH50_rwLen_le _ _ (by decide))) _) (by decide))

def certH30 (a b : Term) (ha : highVars a) (hb : highVars b) : CertRW (.ex 5 (gAtom2 30 a b (.var 5)) :: w1Side) :=
  certInstArity2W1 30 a b ha hb certH30_all

theorem certH30_rwLen_le (a b : Term) (ha : highVars a) (hb : highVars b) (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) :
    rwLen (certH30 a b ha hb).1 ≤ 290000000 :=
  Nat.le_trans (certInstArity2W1_rwLen_le 30 (by decide) a b ha hb hla hlb _)
    (Nat.le_trans (Nat.add_le_add_right certH30_all_rwLen_le _) (by decide))

/-- `h64`, `h65`, **`h66` (`D4GeometryArithmetic.eq`)**: `∀ v0 ∀ v1 ∃ v5, gAtom2 66 v0 v1 v5`. -/
def h64Form : NNFForm := .all 0 (.all 1 (.ex 5 (gAtom2 64 (.var 0) (.var 1) (.var 5))))
def certH64_all : CertRW (h64Form :: w1Side) :=
  certW1Comp3Arity2 69 60 63 64 (mem_w1_idx 24 rfl)
    (certEx2OfMem 69 (.var 10) (.var 11) (.var 11) hv10 hv11 (certH69 (.var 10) (.var 11) hv10 hv11))
    (certEx2OfMem 60 (.var 10) (.var 11) (.var 10) hv10 hv11 (certH60 (.var 10) (.var 11) hv10 hv11))
    (certH63 (.var 13) (.var 14) hv13 hv14)

theorem certH64_all_rwLen_le : rwLen certH64_all.1 ≤ 220000000 := by
  unfold certH64_all
  refine Nat.le_trans (certW1Comp3Arity2_rwLen_le 69 60 63 64 (by decide) (by decide) (by decide) (by decide) _ _ _ _) ?_
  have h0 : rwLen (certEx2OfMem 69 (.var 10) (.var 11) (.var 11) hv10 hv11 (certH69 (.var 10) (.var 11) hv10 hv11)).1 ≤ 5000000 :=
    Nat.le_trans (certEx2OfMem_rwLen_le 69 (by decide) _ _ _ _ _ (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH69_rwLen_le _ _ _ _ (by decide) (by decide)) _) (by decide))
  have h1 : rwLen (certEx2OfMem 60 (.var 10) (.var 11) (.var 10) hv10 hv11 (certH60 (.var 10) (.var 11) hv10 hv11)).1 ≤ 5000000 :=
    Nat.le_trans (certEx2OfMem_rwLen_le 60 (by decide) _ _ _ _ _ (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH60_rwLen_le _ _ _ _ (by decide) (by decide)) _) (by decide))
  have h2 := certH63_rwLen_le (.var 13) (.var 14) hv13 hv14 (by decide) (by decide)
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h0 h1) h2) _) (by decide)

def certH64 (a b : Term) (ha : highVars a) (hb : highVars b) : CertRW (.ex 5 (gAtom2 64 a b (.var 5)) :: w1Side) :=
  certInstArity2W1 64 a b ha hb certH64_all
theorem certH64_rwLen_le (a b : Term) (ha : highVars a) (hb : highVars b) (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) :
    rwLen (certH64 a b ha hb).1 ≤ 225000000 :=
  Nat.le_trans (certInstArity2W1_rwLen_le 64 (by decide) a b ha hb hla hlb _)
    (Nat.le_trans (Nat.add_le_add_right certH64_all_rwLen_le _) (by decide))

def h65Form : NNFForm := .all 0 (.all 1 (.ex 5 (gAtom2 65 (.var 0) (.var 1) (.var 5))))
def certH65_all : CertRW (h65Form :: w1Side) :=
  certW1Comp3Arity2 63 64 67 65 (mem_w1_idx 25 rfl)
    (certH63 (.var 10) (.var 11) hv10 hv11) (certH64 (.var 10) (.var 11) hv10 hv11)
    (certEx2OfMem 67 (.var 13) (.var 14) (.add (.var 13) (.var 14)) hv13 hv14 (certH67 (.var 13) (.var 14) hv13 hv14))

theorem certH65_all_rwLen_le : rwLen certH65_all.1 ≤ 520000000 := by
  unfold certH65_all
  refine Nat.le_trans (certW1Comp3Arity2_rwLen_le 63 64 67 65 (by decide) (by decide) (by decide) (by decide) _ _ _ _) ?_
  have h0 := certH63_rwLen_le (.var 10) (.var 11) hv10 hv11 (by decide) (by decide)
  have h1 := certH64_rwLen_le (.var 10) (.var 11) hv10 hv11 (by decide) (by decide)
  have h2 : rwLen (certEx2OfMem 67 (.var 13) (.var 14) (.add (.var 13) (.var 14)) hv13 hv14 (certH67 (.var 13) (.var 14) hv13 hv14)).1 ≤ 81000000 :=
    Nat.le_trans (certEx2OfMem_rwLen_le 67 (by decide) _ _ _ _ _ (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH67_rwLen_le _ _ _ _ (by decide) (by decide)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h0 h1) h2) _) (by decide)

def certH65 (a b : Term) (ha : highVars a) (hb : highVars b) : CertRW (.ex 5 (gAtom2 65 a b (.var 5)) :: w1Side) :=
  certInstArity2W1 65 a b ha hb certH65_all
theorem certH65_rwLen_le (a b : Term) (ha : highVars a) (hb : highVars b) (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) :
    rwLen (certH65 a b ha hb).1 ≤ 525000000 :=
  Nat.le_trans (certInstArity2W1_rwLen_le 65 (by decide) a b ha hb hla hlb _)
    (Nat.le_trans (Nat.add_le_add_right certH65_all_rwLen_le _) (by decide))

def h66EqForm : NNFForm := .all 0 (.all 1 (.ex 5 (gAtom2 66 (.var 0) (.var 1) (.var 5))))
def certH66_all : CertRW (h66EqForm :: w1Side) :=
  certW1Comp2Arity2 65 50 66 (mem_w1_idx 26 rfl) (certH65 (.var 10) (.var 11) hv10 hv11) (certH50 (.var 13) hv13)
theorem certH66_all_rwLen_le : rwLen certH66_all.1 ≤ 635000000 :=
  Nat.le_trans (certW1Comp2Arity2_rwLen_le 65 50 66 (by decide) (by decide) (by decide) _ _ _)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add
      (certH65_rwLen_le _ _ _ _ (by decide) (by decide)) (certH50_rwLen_le _ _ (by decide))) _) (by decide))

/-! #### Group E: `h98`, `h155`, Induction 6 (`h99` = `power`) + Exact PA Base `x^0 = 1` -/

def certH98 (a : Term) (ha : highVars a) : CertRW (gAtom1 98 a (.succ .zero) :: w1Side) :=
  let ts := [a, .zero, .succ .zero]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl; exact ha; exact highVars_zero; exact highVars_succ highVars_zero
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  have h0 : CertRW (substFrom 0 ts (gAtom1 28 (.var 0) (.var 1)) :: w1Side) :=
    certCast (by simp only [ts, substFrom_mem, substTermFrom_gTerm1, substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certH28 a ha)
  have h1 : CertRW (substFrom 0 ts (gAtom1 25 (.var 1) (.var 2)) :: w1Side) :=
    certCast (by simp only [ts, substFrom_mem, substTermFrom_gTerm1, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl])
      (certH25 .zero highVars_zero)
  certCast (by simp only [ts, substFrom_mem, substTermFrom_gTerm1, substTermFrom_0 hts hbl, substTermFrom_2 hts hbl])
    (certClause2Use ts (gAtom1 28 (.var 0) (.var 1)) (gAtom1 25 (.var 1) (.var 2)) (gAtom1 98 (.var 0) (.var 2))
      rfl rfl rfl hts hbl (mem_w1_idx 27 rfl) w1Side_noShadowSeq h0 h1)

theorem certH98_rwLen_le (a : Term) (ha : highVars a) (hla : termLen a ≤ 30) :
    rwLen (certH98 a ha).1 ≤ 20000000 := by
  unfold certH98; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (w1_c2_bound rfl rfl rfl _ _ _ _ _ (by simp)
    (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl; omega; decide; decide))
    (by rw [nnfLen_gAtom1]; simp [termLen]) (by rw [nnfLen_gAtom1]; simp [termLen])
    (by rw [nnfLen_gAtom1]; simp [termLen])) ?_
  rw [certCast_rwLen, certCast_rwLen]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add
    (certH28_rwLen_le a ha (by omega)) (certH25_rwLen_le .zero highVars_zero (by decide))) _) (by decide)

def certH155 (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c) :
    CertRW (gAtom3 155 a b c (.mul c a) :: w1Side) :=
  let ts := [a, b, c, c, a, .mul c a]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact ha
    · exact highVars_mul hc ha
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  have h0 : CertRW (substFrom 0 ts (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 3)) :: w1Side) :=
    certCast (by simp only [ts, substFrom_mem, substTermFrom_gTerm3,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl, substTermFrom_3 hts hbl])
      (certH74 a b c ha hb hc)
  have h1 : CertRW (substFrom 0 ts (gAtom3 72 (.var 0) (.var 1) (.var 2) (.var 4)) :: w1Side) :=
    certCast (by simp only [ts, substFrom_mem, substTermFrom_gTerm3,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl, substTermFrom_4 hts hbl])
      (certH72 a b c ha hb hc)
  have h2 : CertRW (substFrom 0 ts (gAtom2 157 (.var 3) (.var 4) (.var 5)) :: w1Side) :=
    certCast (by simp only [ts, substFrom_mem, substTermFrom_gTerm2,
      substTermFrom_3 hts hbl, substTermFrom_4 hts hbl, substTermFrom_5 hts hbl])
      (certH157 c a hc ha)
  certCast (by simp only [ts, substFrom_mem, substTermFrom_gTerm3,
    substTermFrom_0 hts hbl, substTermFrom_1 hts hbl, substTermFrom_2 hts hbl, substTermFrom_5 hts hbl])
    (certClause3Use ts (gAtom3 74 (.var 0) (.var 1) (.var 2) (.var 3))
      (gAtom3 72 (.var 0) (.var 1) (.var 2) (.var 4)) (gAtom2 157 (.var 3) (.var 4) (.var 5))
      (gAtom3 155 (.var 0) (.var 1) (.var 2) (.var 5)) rfl rfl rfl rfl hts hbl
      (mem_w1_idx 29 rfl) w1Side_noShadowSeq h0 h1 h2)

theorem certH155_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 18) (hlb : termLen b ≤ 18) (hlc : termLen c ≤ 18) :
    rwLen (certH155 a b c ha hb hc).1 ≤ 200000000 := by
  unfold certH155; dsimp only; rw [certCast_rwLen]
  refine Nat.le_trans (w1_c3_bound rfl rfl rfl rfl _ _ _ _ _ _ (by simp)
    (maxTermLen_le_of_all (M := 50) (by omega) (fun t ht => by
      simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · simp only [termLen]; omega))
    (by rw [nnfLen_gAtom3]; simp [termLen]) (by rw [nnfLen_gAtom3]; simp [termLen])
    (by rw [nnfLen_gAtom2]; simp [termLen]) (by rw [nnfLen_gAtom3]; simp [termLen])) ?_
  rw [certCast_rwLen, certCast_rwLen, certCast_rwLen]
  have r0 := certH74_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)
  have r1 := certH72_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)
  have r2 := certH157_rwLen_le c a hc ha (by omega) (by omega)
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add r0 r1) r2) _) (by decide)

/-- **Induction 6 (`h99` / `D4GeometryArithmetic.power`)**: `∀ v0 ∀ v1 ∃ v5, gAtom2 99 v0 v1 v5`. -/
def h99PowerForm : NNFForm := .all 0 (.all 1 (.ex 5 (gAtom2 99 (.var 0) (.var 1) (.var 5))))

def certH99_all : CertRW (h99PowerForm :: w1Side) :=
  certW1PrimRec2 98 155 99 (mem_w1_idx 28 rfl) (mem_w1_idx 30 rfl)
    (certEx1OfMem 98 (.var 10) (.succ .zero) hv10 (certH98 (.var 10) hv10))
    (certEx3OfMem 155 (.var 10) (.var 11) (.var 15) (.mul (.var 15) (.var 10)) hv10 hv11 hv15
      (certH155 (.var 10) (.var 11) (.var 15) hv10 hv11 hv15))

theorem certH99_all_rwLen_le : rwLen certH99_all.1 ≤ 290000000 := by
  unfold certH99_all
  refine Nat.le_trans (certW1PrimRec2_rwLen_le 98 155 99 (by decide) (by decide) (by decide) _ _ _ _) ?_
  have hb : rwLen (certEx1OfMem 98 (.var 10) (.succ .zero) hv10 (certH98 (.var 10) hv10)).1 ≤ 21000000 :=
    Nat.le_trans (certEx1OfMem_rwLen_le 98 (by decide) _ _ _ (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH98_rwLen_le (.var 10) hv10 (by decide)) _) (by decide))
  have hs : rwLen (certEx3OfMem 155 (.var 10) (.var 11) (.var 15) (.mul (.var 15) (.var 10)) hv10 hv11 hv15
      (certH155 (.var 10) (.var 11) (.var 15) hv10 hv11 hv15)).1 ≤ 201000000 :=
    Nat.le_trans (certEx3OfMem_rwLen_le 155 (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH155_rwLen_le _ _ _ _ _ _ (by decide) (by decide) (by decide)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hb hs) _) (by decide)

def certH99 (a b : Term) (ha : highVars a) (hb : highVars b) : CertRW (.ex 5 (gAtom2 99 a b (.var 5)) :: w1Side) :=
  certInstArity2W1 99 a b ha hb certH99_all
theorem certH99_rwLen_le (a b : Term) (ha : highVars a) (hb : highVars b) (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) :
    rwLen (certH99 a b ha hb).1 ≤ 295000000 :=
  Nat.le_trans (certInstArity2W1_rwLen_le 99 (by decide) a b ha hb hla hlb _)
    (Nat.le_trans (Nat.add_le_add_right certH99_all_rwLen_le _) (by decide))

/-- Exact PA base law for `power`: `∀ v0, gAtom2 99 v0 0 1` (`x^0 = 1`, clause 30 from `h98`). -/
def h99BaseForm : NNFForm := .all 0 (gAtom2 99 (.var 0) .zero (.succ .zero))

def certH99_base : CertRW (h99BaseForm :: w1Side) :=
  let ts := [Term.var 10, .succ .zero]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl; exact hv10; exact highVars_succ highVars_zero
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  have hp0 : CertRW (substFrom 0 ts (gAtom1 98 (.var 0) (.var 1)) :: w1Side) :=
    certCast (by simp only [ts, substFrom_mem, substTermFrom_gTerm1, substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certH98 (.var 10) hv10)
  let pOpen : CertRW (gAtom2 99 (.var 10) .zero (.succ .zero) :: w1Side) :=
    certCast (by simp only [ts, substFrom_mem, substTermFrom_gTerm2, substTermFrom_zero,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certClause1Use ts (gAtom1 98 (.var 0) (.var 1)) (gAtom2 99 (.var 0) .zero (.var 1))
        rfl rfl hts hbl (mem_w1_idx 28 rfl) w1Side_noShadowSeq hp0)
  certCloseAll1 (gAtom2 99 (.var 0) .zero (.succ .zero)) rfl rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [substNNF, substTerm_gTerm2, substTerm]) pOpen)

theorem certH99_base_rwLen_le : rwLen certH99_base.1 ≤ 35000000 := by
  unfold certH99_base; dsimp only
  refine Nat.le_trans (certCloseAll1_rwLen_le _ _ _ _ (by rw [nnfLen_gAtom2]; simp [termLen]) _) ?_
  rw [certCast_rwLen, certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (w1_c1_bound rfl rfl _ _ _ _ (by simp) (by decide)
    (by rw [nnfLen_gAtom1]; simp [termLen]) (by rw [nnfLen_gAtom2]; simp [termLen])) _) ?_
  rw [certCast_rwLen]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (certH98_rwLen_le (.var 10) hv10 (by decide)) _) _) (by decide)

/-! #### Group F: `choose` Chain (`h18`, `h149`, `h61`, `h156`, **`h148` = `choose`**) -/

def certH18_open (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c) :
    CertRW (.ex 5 (gAtom3 18 a b c (.var 5)) :: w1Side) :=
  certW1Comp2Arity3Open 72 17 18 a b c ha hb hc h13 h14 (mem_w1_idx 33 rfl)
    (certEx3OfMem 72 a b c a ha hb hc (certH72 a b c ha hb hc)) (certH17 (.var 13) hv13)

theorem certH18_open_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c) :
    rwLen (certH18_open a b c ha hb hc h13 h14).1 ≤ 235000000 := by
  unfold certH18_open
  refine Nat.le_trans (certW1Comp2Arity3Open_rwLen_le 72 17 18 (by decide) (by decide) (by decide)
    a b c ha hb hc hla hlb hlc h13 h14 _ _ _) ?_
  have h0 : rwLen (certEx3OfMem 72 a b c a ha hb hc (certH72 a b c ha hb hc)).1 ≤ 5000000 :=
    Nat.le_trans (certEx3OfMem_rwLen_le 72 (by decide) a b c a ha hb hc hla hlb hlc (by omega) _)
      (Nat.le_trans (Nat.add_le_add_right (certH72_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)) _) (by decide))
  have h1 := certH17_rwLen_le (.var 13) hv13 (by decide)
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h0 h1) _) (by decide)

def h18Form : NNFForm := .all 0 (.all 1 (.all 2 (.ex 5 (gAtom3 18 (.var 0) (.var 1) (.var 2) (.var 5)))))
def certH18_all : CertRW (h18Form :: w1Side) :=
  certCloseArity3W1 18 (certH18_open (.var 10) (.var 11) (.var 12) hv10 hv11 hv12 h13_10_11_12 h14_10_11_12)
theorem certH18_all_rwLen_le : rwLen certH18_all.1 ≤ 240000000 :=
  Nat.le_trans (certCloseArity3W1_rwLen_le 18 (by decide) _)
    (Nat.le_trans (Nat.add_le_add_right (certH18_open_rwLen_le _ _ _ _ _ _ (by decide) (by decide) (by decide) _ _) _) (by decide))

def certH149_open (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    CertRW (.ex 5 (gAtom3 149 a b c (.var 5)) :: w1Side) :=
  certW1Comp3Arity3Open 18 73 157 149 a b c ha hb hc h13 h14 h16 (mem_w1_idx 44 rfl)
    (certH18_open a b c ha hb hc h13 h14)
    (certEx3OfMem 73 a b c b ha hb hc (certH73 a b c ha hb hc))
    (certEx2OfMem 157 (.var 13) (.var 14) (.mul (.var 13) (.var 14)) hv13 hv14 (certH157 (.var 13) (.var 14) hv13 hv14))

theorem certH149_open_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    rwLen (certH149_open a b c ha hb hc h13 h14 h16).1 ≤ 450000000 := by
  unfold certH149_open
  refine Nat.le_trans (certW1Comp3Arity3Open_rwLen_le 18 73 157 149 (by decide) (by decide) (by decide) (by decide)
    a b c ha hb hc hla hlb hlc h13 h14 h16 _ _ _ _) ?_
  have h0 := certH18_open_rwLen_le a b c ha hb hc hla hlb hlc h13 h14
  have h1 : rwLen (certEx3OfMem 73 a b c b ha hb hc (certH73 a b c ha hb hc)).1 ≤ 5000000 :=
    Nat.le_trans (certEx3OfMem_rwLen_le 73 (by decide) a b c b ha hb hc hla hlb hlc (by omega) _)
      (Nat.le_trans (Nat.add_le_add_right (certH73_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)) _) (by decide))
  have h2 : rwLen (certEx2OfMem 157 (.var 13) (.var 14) (.mul (.var 13) (.var 14)) hv13 hv14 (certH157 (.var 13) (.var 14) hv13 hv14)).1 ≤ 176000000 :=
    Nat.le_trans (certEx2OfMem_rwLen_le 157 (by decide) _ _ _ _ _ (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH157_rwLen_le _ _ _ _ (by decide) (by decide)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h0 h1) h2) _) (by decide)

def certH61_open (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c) :
    CertRW (.ex 5 (gAtom3 61 a b c (.var 5)) :: w1Side) :=
  certW1Comp2Arity3Open 72 50 61 a b c ha hb hc h13 h14 (mem_w1_idx 45 rfl)
    (certEx3OfMem 72 a b c a ha hb hc (certH72 a b c ha hb hc)) (certH50 (.var 13) hv13)

theorem certH61_open_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c) :
    rwLen (certH61_open a b c ha hb hc h13 h14).1 ≤ 115000000 := by
  unfold certH61_open
  refine Nat.le_trans (certW1Comp2Arity3Open_rwLen_le 72 50 61 (by decide) (by decide) (by decide)
    a b c ha hb hc hla hlb hlc h13 h14 _ _ _) ?_
  have h0 : rwLen (certEx3OfMem 72 a b c a ha hb hc (certH72 a b c ha hb hc)).1 ≤ 5000000 :=
    Nat.le_trans (certEx3OfMem_rwLen_le 72 (by decide) a b c a ha hb hc hla hlb hlc (by omega) _)
      (Nat.le_trans (Nat.add_le_add_right (certH72_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)) _) (by decide))
  have h1 := certH50_rwLen_le (.var 13) hv13 (by decide)
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h0 h1) _) (by decide)

def certH156_open (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    CertRW (.ex 5 (gAtom3 156 a b c (.var 5)) :: w1Side) :=
  certW1Comp3Arity3Open 61 74 157 156 a b c ha hb hc h13 h14 h16 (mem_w1_idx 46 rfl)
    (certH61_open a b c ha hb hc h13 h14)
    (certEx3OfMem 74 a b c c ha hb hc (certH74 a b c ha hb hc))
    (certEx2OfMem 157 (.var 13) (.var 14) (.mul (.var 13) (.var 14)) hv13 hv14 (certH157 (.var 13) (.var 14) hv13 hv14))

theorem certH156_open_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    rwLen (certH156_open a b c ha hb hc h13 h14 h16).1 ≤ 330000000 := by
  unfold certH156_open
  refine Nat.le_trans (certW1Comp3Arity3Open_rwLen_le 61 74 157 156 (by decide) (by decide) (by decide) (by decide)
    a b c ha hb hc hla hlb hlc h13 h14 h16 _ _ _ _) ?_
  have h0 := certH61_open_rwLen_le a b c ha hb hc hla hlb hlc h13 h14
  have h1 : rwLen (certEx3OfMem 74 a b c c ha hb hc (certH74 a b c ha hb hc)).1 ≤ 5000000 :=
    Nat.le_trans (certEx3OfMem_rwLen_le 74 (by decide) a b c c ha hb hc hla hlb hlc (by omega) _)
      (Nat.le_trans (Nat.add_le_add_right (certH74_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)) _) (by decide))
  have h2 : rwLen (certEx2OfMem 157 (.var 13) (.var 14) (.mul (.var 13) (.var 14)) hv13 hv14 (certH157 (.var 13) (.var 14) hv13 hv14)).1 ≤ 176000000 :=
    Nat.le_trans (certEx2OfMem_rwLen_le 157 (by decide) _ _ _ _ _ (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH157_rwLen_le _ _ _ _ (by decide) (by decide)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h0 h1) h2) _) (by decide)

def certH148_open (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    CertRW (.ex 5 (gAtom3 148 a b c (.var 5)) :: w1Side) :=
  certW1Comp3Arity3Open 149 156 67 148 a b c ha hb hc h13 h14 h16 (mem_w1_idx 47 rfl)
    (certH149_open a b c ha hb hc h13 h14 h16) (certH156_open a b c ha hb hc h13 h14 h16)
    (certEx2OfMem 67 (.var 13) (.var 14) (.add (.var 13) (.var 14)) hv13 hv14 (certH67 (.var 13) (.var 14) hv13 hv14))

theorem certH148_open_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    rwLen (certH148_open a b c ha hb hc h13 h14 h16).1 ≤ 900000000 := by
  unfold certH148_open
  refine Nat.le_trans (certW1Comp3Arity3Open_rwLen_le 149 156 67 148 (by decide) (by decide) (by decide) (by decide)
    a b c ha hb hc hla hlb hlc h13 h14 h16 _ _ _ _) ?_
  have h0 := certH149_open_rwLen_le a b c ha hb hc hla hlb hlc h13 h14 h16
  have h1 := certH156_open_rwLen_le a b c ha hb hc hla hlb hlc h13 h14 h16
  have h2 : rwLen (certEx2OfMem 67 (.var 13) (.var 14) (.add (.var 13) (.var 14)) hv13 hv14 (certH67 (.var 13) (.var 14) hv13 hv14)).1 ≤ 81000000 :=
    Nat.le_trans (certEx2OfMem_rwLen_le 67 (by decide) _ _ _ _ _ (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH67_rwLen_le _ _ _ _ (by decide) (by decide)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h0 h1) h2) _) (by decide)

/-- **`h148` (`D4GeometryArithmetic.choose`)**: `∀ v0 ∀ v1 ∀ v2 ∃ v5, gAtom3 148 v0 v1 v2 v5`. -/
def h148ChooseForm : NNFForm := .all 0 (.all 1 (.all 2 (.ex 5 (gAtom3 148 (.var 0) (.var 1) (.var 2) (.var 5)))))
def certH148_all : CertRW (h148ChooseForm :: w1Side) :=
  certCloseArity3W1 148 (certH148_open (.var 10) (.var 11) (.var 12) hv10 hv11 hv12 h13_10_11_12 h14_10_11_12 h16_10_11_12)
theorem certH148_all_rwLen_le : rwLen certH148_all.1 ≤ 905000000 :=
  Nat.le_trans (certCloseArity3W1_rwLen_le 148 (by decide) _)
    (Nat.le_trans (Nat.add_le_add_right (certH148_open_rwLen_le _ _ _ _ _ _ (by decide) (by decide) (by decide) _ _ _) _) (by decide))

/-! #### Group G: `h154, h68, h33, h132, h111`, Induction 7 (`h131` = `divrev`), `h129` (`quot`), `h128`, `h124` (`rem`) -/

def certH154_open (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    CertRW (.ex 5 (gAtom3 154 a b c (.var 5)) :: w1Side) :=
  certW1Comp3Arity3Open 72 71 157 154 a b c ha hb hc h13 h14 h16 (mem_w1_idx 34 rfl)
    (certEx3OfMem 72 a b c a ha hb hc (certH72 a b c ha hb hc))
    (certEx3OfMem 71 a b c (.succ c) ha hb hc (certH71 a b c ha hb hc))
    (certEx2OfMem 157 (.var 13) (.var 14) (.mul (.var 13) (.var 14)) hv13 hv14 (certH157 (.var 13) (.var 14) hv13 hv14))

theorem certH154_open_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    rwLen (certH154_open a b c ha hb hc h13 h14 h16).1 ≤ 235000000 := by
  unfold certH154_open
  refine Nat.le_trans (certW1Comp3Arity3Open_rwLen_le 72 71 157 154 (by decide) (by decide) (by decide) (by decide)
    a b c ha hb hc hla hlb hlc h13 h14 h16 _ _ _ _) ?_
  have h0 : rwLen (certEx3OfMem 72 a b c a ha hb hc (certH72 a b c ha hb hc)).1 ≤ 5000000 :=
    Nat.le_trans (certEx3OfMem_rwLen_le 72 (by decide) a b c a ha hb hc hla hlb hlc (by omega) _)
      (Nat.le_trans (Nat.add_le_add_right (certH72_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)) _) (by decide))
  have h1 : rwLen (certEx3OfMem 71 a b c (.succ c) ha hb hc (certH71 a b c ha hb hc)).1 ≤ 21000000 :=
    Nat.le_trans (certEx3OfMem_rwLen_le 71 (by decide) a b c (.succ c) ha hb hc hla hlb hlc (by simp [termLen]; omega) _)
      (Nat.le_trans (Nat.add_le_add_right (certH71_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)) _) (by decide))
  have h2 : rwLen (certEx2OfMem 157 (.var 13) (.var 14) (.mul (.var 13) (.var 14)) hv13 hv14 (certH157 (.var 13) (.var 14) hv13 hv14)).1 ≤ 176000000 :=
    Nat.le_trans (certEx2OfMem_rwLen_le 157 (by decide) _ _ _ _ _ (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH157_rwLen_le _ _ _ _ (by decide) (by decide)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h0 h1) h2) _) (by decide)

def certH68_open (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c) :
    CertRW (.ex 5 (gAtom3 68 a b c (.var 5)) :: w1Side) :=
  certW1Comp2Arity3Open 73 25 68 a b c ha hb hc h13 h14 (mem_w1_idx 36 rfl)
    (certEx3OfMem 73 a b c b ha hb hc (certH73 a b c ha hb hc))
    (certEx1OfMem 25 (.var 13) (.succ (.var 13)) hv13 (certH25 (.var 13) hv13))

theorem certH68_open_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c) :
    rwLen (certH68_open a b c ha hb hc h13 h14).1 ≤ 35000000 := by
  unfold certH68_open
  refine Nat.le_trans (certW1Comp2Arity3Open_rwLen_le 73 25 68 (by decide) (by decide) (by decide)
    a b c ha hb hc hla hlb hlc h13 h14 _ _ _) ?_
  have h0 : rwLen (certEx3OfMem 73 a b c b ha hb hc (certH73 a b c ha hb hc)).1 ≤ 5000000 :=
    Nat.le_trans (certEx3OfMem_rwLen_le 73 (by decide) a b c b ha hb hc hla hlb hlc (by omega) _)
      (Nat.le_trans (Nat.add_le_add_right (certH73_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)) _) (by decide))
  have h1 : rwLen (certEx1OfMem 25 (.var 13) (.succ (.var 13)) hv13 (certH25 (.var 13) hv13)).1 ≤ 5000000 :=
    Nat.le_trans (certEx1OfMem_rwLen_le 25 (by decide) _ _ _ (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH25_rwLen_le _ _ (by decide)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h0 h1) _) (by decide)

def certH33_open (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    CertRW (.ex 5 (gAtom3 33 a b c (.var 5)) :: w1Side) :=
  certW1Comp3Arity3Open 154 68 30 33 a b c ha hb hc h13 h14 h16 (mem_w1_idx 37 rfl)
    (certH154_open a b c ha hb hc h13 h14 h16) (certH68_open a b c ha hb hc h13 h14)
    (certH30 (.var 13) (.var 14) hv13 hv14)

theorem certH33_open_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    rwLen (certH33_open a b c ha hb hc h13 h14 h16).1 ≤ 600000000 :=
  Nat.le_trans (certW1Comp3Arity3Open_rwLen_le 154 68 30 33 (by decide) (by decide) (by decide) (by decide)
    a b c ha hb hc hla hlb hlc h13 h14 h16 _ _ _ _)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (certH154_open_rwLen_le a b c ha hb hc hla hlb hlc h13 h14 h16)
      (certH68_open_rwLen_le a b c ha hb hc hla hlb hlc h13 h14))
      (certH30_rwLen_le _ _ _ _ (by decide) (by decide))) _) (by decide))

def certH132_open (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    CertRW (.ex 5 (gAtom3 132 a b c (.var 5)) :: w1Side) :=
  certW1Comp3Arity3Open 18 33 157 132 a b c ha hb hc h13 h14 h16 (mem_w1_idx 38 rfl)
    (certH18_open a b c ha hb hc h13 h14) (certH33_open a b c ha hb hc h13 h14 h16)
    (certEx2OfMem 157 (.var 13) (.var 14) (.mul (.var 13) (.var 14)) hv13 hv14 (certH157 (.var 13) (.var 14) hv13 hv14))

theorem certH132_open_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    rwLen (certH132_open a b c ha hb hc h13 h14 h16).1 ≤ 1050000000 := by
  unfold certH132_open
  refine Nat.le_trans (certW1Comp3Arity3Open_rwLen_le 18 33 157 132 (by decide) (by decide) (by decide) (by decide)
    a b c ha hb hc hla hlb hlc h13 h14 h16 _ _ _ _) ?_
  have h2 : rwLen (certEx2OfMem 157 (.var 13) (.var 14) (.mul (.var 13) (.var 14)) hv13 hv14 (certH157 (.var 13) (.var 14) hv13 hv14)).1 ≤ 176000000 :=
    Nat.le_trans (certEx2OfMem_rwLen_le 157 (by decide) _ _ _ _ _ (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH157_rwLen_le _ _ _ _ (by decide) (by decide)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (certH18_open_rwLen_le a b c ha hb hc hla hlb hlc h13 h14)
    (certH33_open_rwLen_le a b c ha hb hc hla hlb hlc h13 h14 h16)) h2) _) (by decide)

def certH111_open (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    CertRW (.ex 5 (gAtom3 111 a b c (.var 5)) :: w1Side) :=
  certW1Comp3Arity3Open 74 132 67 111 a b c ha hb hc h13 h14 h16 (mem_w1_idx 39 rfl)
    (certEx3OfMem 74 a b c c ha hb hc (certH74 a b c ha hb hc))
    (certH132_open a b c ha hb hc h13 h14 h16)
    (certEx2OfMem 67 (.var 13) (.var 14) (.add (.var 13) (.var 14)) hv13 hv14 (certH67 (.var 13) (.var 14) hv13 hv14))

theorem certH111_open_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    rwLen (certH111_open a b c ha hb hc h13 h14 h16).1 ≤ 1175000000 := by
  unfold certH111_open
  refine Nat.le_trans (certW1Comp3Arity3Open_rwLen_le 74 132 67 111 (by decide) (by decide) (by decide) (by decide)
    a b c ha hb hc hla hlb hlc h13 h14 h16 _ _ _ _) ?_
  have h0 : rwLen (certEx3OfMem 74 a b c c ha hb hc (certH74 a b c ha hb hc)).1 ≤ 5000000 :=
    Nat.le_trans (certEx3OfMem_rwLen_le 74 (by decide) a b c c ha hb hc hla hlb hlc (by omega) _)
      (Nat.le_trans (Nat.add_le_add_right (certH74_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)) _) (by decide))
  have h2 : rwLen (certEx2OfMem 67 (.var 13) (.var 14) (.add (.var 13) (.var 14)) hv13 hv14 (certH67 (.var 13) (.var 14) hv13 hv14)).1 ≤ 81000000 :=
    Nat.le_trans (certEx2OfMem_rwLen_le 67 (by decide) _ _ _ _ _ (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH67_rwLen_le _ _ _ _ (by decide) (by decide)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h0
    (certH132_open_rwLen_le a b c ha hb hc hla hlb hlc h13 h14 h16)) h2) _) (by decide)

/-- **Induction 7 (`h131` / `D4GeometryArithmetic.divrev`)**: `∀ v0 ∀ v1 ∃ v5, gAtom2 131 v0 v1 v5`. -/
def h131DivrevForm : NNFForm := .all 0 (.all 1 (.ex 5 (gAtom2 131 (.var 0) (.var 1) (.var 5))))

def certH131_all : CertRW (h131DivrevForm :: w1Side) :=
  certW1PrimRec2 28 111 131 (mem_w1_idx 31 rfl) (mem_w1_idx 40 rfl)
    (certEx1OfMem 28 (.var 10) .zero hv10 (certH28 (.var 10) hv10))
    (certH111_open (.var 10) (.var 11) (.var 15) hv10 hv11 hv15 h13_10_11_15 h14_10_11_15 h16_10_11_15)

theorem certH131_all_rwLen_le : rwLen certH131_all.1 ≤ 1250000000 := by
  unfold certH131_all
  refine Nat.le_trans (certW1PrimRec2_rwLen_le 28 111 131 (by decide) (by decide) (by decide) _ _ _ _) ?_
  have hb : rwLen (certEx1OfMem 28 (.var 10) .zero hv10 (certH28 (.var 10) hv10)).1 ≤ 5000000 :=
    Nat.le_trans (certEx1OfMem_rwLen_le 28 (by decide) _ _ _ (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH28_rwLen_le (.var 10) hv10 (by decide)) _) (by decide))
  have hs := certH111_open_rwLen_le (.var 10) (.var 11) (.var 15) hv10 hv11 hv15 (by decide) (by decide) (by decide)
    h13_10_11_15 h14_10_11_15 h16_10_11_15
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hb hs) _) (by decide)

def certH131 (a b : Term) (ha : highVars a) (hb : highVars b) : CertRW (.ex 5 (gAtom2 131 a b (.var 5)) :: w1Side) :=
  certInstArity2W1 131 a b ha hb certH131_all
theorem certH131_rwLen_le (a b : Term) (ha : highVars a) (hb : highVars b) (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) :
    rwLen (certH131 a b ha hb).1 ≤ 1255000000 :=
  Nat.le_trans (certInstArity2W1_rwLen_le 131 (by decide) a b ha hb hla hlb _)
    (Nat.le_trans (Nat.add_le_add_right certH131_all_rwLen_le _) (by decide))

/-- Exact PA boundary law for `divrev`: `∀ v0, gAtom2 131 v0 0 0` (`divrev a 0 = 0`, clause 34 from `h28`). -/
def h131ZeroRightForm : NNFForm := .all 0 (gAtom2 131 (.var 0) .zero .zero)

def certH131_zero_right : CertRW (h131ZeroRightForm :: w1Side) :=
  let ts := [Term.var 10, .zero]
  have hts : ∀ t ∈ ts, highVars t := fun t ht => by
    simp [ts] at ht; rcases ht with rfl | rfl; exact hv10; exact highVars_zero
  have hbl : 0 + ts.length ≤ 10 := by simp [ts]
  have hp0 : CertRW (substFrom 0 ts (gAtom1 28 (.var 0) (.var 1)) :: w1Side) :=
    certCast (by simp only [ts, substFrom_mem, substTermFrom_gTerm1, substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certH28 (.var 10) hv10)
  let pOpen : CertRW (gAtom2 131 (.var 10) .zero .zero :: w1Side) :=
    certCast (by simp only [ts, substFrom_mem, substTermFrom_gTerm2, substTermFrom_zero,
      substTermFrom_0 hts hbl, substTermFrom_1 hts hbl])
      (certClause1Use ts (gAtom1 28 (.var 0) (.var 1)) (gAtom2 131 (.var 0) .zero (.var 1))
        rfl rfl hts hbl (mem_w1_idx 31 rfl) w1Side_noShadowSeq hp0)
  certCloseAll1 (gAtom2 131 (.var 0) .zero .zero) rfl rfl
    (by simp [freeVarsNNF]; exact not_mem_termVars_gTerm2 (by simp [termVars]) (by simp [termVars]) (by simp [termVars]))
    (certCast (by simp [substNNF, substTerm_gTerm2, substTerm]) pOpen)

theorem certH131_zero_right_rwLen_le : rwLen certH131_zero_right.1 ≤ 18000000 := by
  unfold certH131_zero_right; dsimp only
  refine Nat.le_trans (certCloseAll1_rwLen_le _ _ _ _ (by rw [nnfLen_gAtom2]; simp [termLen]) _) ?_
  rw [certCast_rwLen, certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (w1_c1_bound rfl rfl _ _ _ _ (by simp) (by decide)
    (by rw [nnfLen_gAtom1]; simp [termLen]) (by rw [nnfLen_gAtom2]; simp [termLen])) _) ?_
  rw [certCast_rwLen]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (certH28_rwLen_le (.var 10) hv10 (by decide)) _) _) (by decide)

/-- **`h129` (`D4GeometryArithmetic.quot`)**, `h128`, **`h124` (`D4GeometryArithmetic.rem`)**. -/
def h129QuotForm : NNFForm := .all 0 (.all 1 (.ex 5 (gAtom2 129 (.var 0) (.var 1) (.var 5))))
def certH129_all : CertRW (h129QuotForm :: w1Side) :=
  certW1Comp3Arity2 69 60 131 129 (mem_w1_idx 41 rfl)
    (certEx2OfMem 69 (.var 10) (.var 11) (.var 11) hv10 hv11 (certH69 (.var 10) (.var 11) hv10 hv11))
    (certEx2OfMem 60 (.var 10) (.var 11) (.var 10) hv10 hv11 (certH60 (.var 10) (.var 11) hv10 hv11))
    (certH131 (.var 13) (.var 14) hv13 hv14)

theorem certH129_all_rwLen_le : rwLen certH129_all.1 ≤ 1300000000 := by
  unfold certH129_all
  refine Nat.le_trans (certW1Comp3Arity2_rwLen_le 69 60 131 129 (by decide) (by decide) (by decide) (by decide) _ _ _ _) ?_
  have h0 : rwLen (certEx2OfMem 69 (.var 10) (.var 11) (.var 11) hv10 hv11 (certH69 (.var 10) (.var 11) hv10 hv11)).1 ≤ 5000000 :=
    Nat.le_trans (certEx2OfMem_rwLen_le 69 (by decide) _ _ _ _ _ (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH69_rwLen_le _ _ _ _ (by decide) (by decide)) _) (by decide))
  have h1 : rwLen (certEx2OfMem 60 (.var 10) (.var 11) (.var 10) hv10 hv11 (certH60 (.var 10) (.var 11) hv10 hv11)).1 ≤ 5000000 :=
    Nat.le_trans (certEx2OfMem_rwLen_le 60 (by decide) _ _ _ _ _ (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH60_rwLen_le _ _ _ _ (by decide) (by decide)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h0 h1)
    (certH131_rwLen_le _ _ _ _ (by decide) (by decide))) _) (by decide)

def certH129 (a b : Term) (ha : highVars a) (hb : highVars b) : CertRW (.ex 5 (gAtom2 129 a b (.var 5)) :: w1Side) :=
  certInstArity2W1 129 a b ha hb certH129_all
theorem certH129_rwLen_le (a b : Term) (ha : highVars a) (hb : highVars b) (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) :
    rwLen (certH129 a b ha hb).1 ≤ 1305000000 :=
  Nat.le_trans (certInstArity2W1_rwLen_le 129 (by decide) a b ha hb hla hlb _)
    (Nat.le_trans (Nat.add_le_add_right certH129_all_rwLen_le _) (by decide))

def h128Form : NNFForm := .all 0 (.all 1 (.ex 5 (gAtom2 128 (.var 0) (.var 1) (.var 5))))
def certH128_all : CertRW (h128Form :: w1Side) :=
  certW1Comp3Arity2 69 129 157 128 (mem_w1_idx 42 rfl)
    (certEx2OfMem 69 (.var 10) (.var 11) (.var 11) hv10 hv11 (certH69 (.var 10) (.var 11) hv10 hv11))
    (certH129 (.var 10) (.var 11) hv10 hv11)
    (certEx2OfMem 157 (.var 13) (.var 14) (.mul (.var 13) (.var 14)) hv13 hv14 (certH157 (.var 13) (.var 14) hv13 hv14))

theorem certH128_all_rwLen_le : rwLen certH128_all.1 ≤ 1525000000 := by
  unfold certH128_all
  refine Nat.le_trans (certW1Comp3Arity2_rwLen_le 69 129 157 128 (by decide) (by decide) (by decide) (by decide) _ _ _ _) ?_
  have h0 : rwLen (certEx2OfMem 69 (.var 10) (.var 11) (.var 11) hv10 hv11 (certH69 (.var 10) (.var 11) hv10 hv11)).1 ≤ 5000000 :=
    Nat.le_trans (certEx2OfMem_rwLen_le 69 (by decide) _ _ _ _ _ (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH69_rwLen_le _ _ _ _ (by decide) (by decide)) _) (by decide))
  have h2 : rwLen (certEx2OfMem 157 (.var 13) (.var 14) (.mul (.var 13) (.var 14)) hv13 hv14 (certH157 (.var 13) (.var 14) hv13 hv14)).1 ≤ 176000000 :=
    Nat.le_trans (certEx2OfMem_rwLen_le 157 (by decide) _ _ _ _ _ (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH157_rwLen_le _ _ _ _ (by decide) (by decide)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h0
    (certH129_rwLen_le _ _ _ _ (by decide) (by decide))) h2) _) (by decide)

def certH128 (a b : Term) (ha : highVars a) (hb : highVars b) : CertRW (.ex 5 (gAtom2 128 a b (.var 5)) :: w1Side) :=
  certInstArity2W1 128 a b ha hb certH128_all
theorem certH128_rwLen_le (a b : Term) (ha : highVars a) (hb : highVars b) (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) :
    rwLen (certH128 a b ha hb).1 ≤ 1530000000 :=
  Nat.le_trans (certInstArity2W1_rwLen_le 128 (by decide) a b ha hb hla hlb _)
    (Nat.le_trans (Nat.add_le_add_right certH128_all_rwLen_le _) (by decide))

def h124RemForm : NNFForm := .all 0 (.all 1 (.ex 5 (gAtom2 124 (.var 0) (.var 1) (.var 5))))
def certH124_all : CertRW (h124RemForm :: w1Side) :=
  certW1Comp3Arity2 60 128 63 124 (mem_w1_idx 43 rfl)
    (certEx2OfMem 60 (.var 10) (.var 11) (.var 10) hv10 hv11 (certH60 (.var 10) (.var 11) hv10 hv11))
    (certH128 (.var 10) (.var 11) hv10 hv11)
    (certH63 (.var 13) (.var 14) hv13 hv14)

theorem certH124_all_rwLen_le : rwLen certH124_all.1 ≤ 1750000000 := by
  unfold certH124_all
  refine Nat.le_trans (certW1Comp3Arity2_rwLen_le 60 128 63 124 (by decide) (by decide) (by decide) (by decide) _ _ _ _) ?_
  have h0 : rwLen (certEx2OfMem 60 (.var 10) (.var 11) (.var 10) hv10 hv11 (certH60 (.var 10) (.var 11) hv10 hv11)).1 ≤ 5000000 :=
    Nat.le_trans (certEx2OfMem_rwLen_le 60 (by decide) _ _ _ _ _ (by decide) (by decide) (by decide) _)
      (Nat.le_trans (Nat.add_le_add_right (certH60_rwLen_le _ _ _ _ (by decide) (by decide)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h0
    (certH128_rwLen_le _ _ _ _ (by decide) (by decide)))
    (certH63_rwLen_le _ _ _ _ (by decide) (by decide))) _) (by decide)

def certH124 (a b : Term) (ha : highVars a) (hb : highVars b) : CertRW (.ex 5 (gAtom2 124 a b (.var 5)) :: w1Side) :=
  certInstArity2W1 124 a b ha hb certH124_all
theorem certH124_rwLen_le (a b : Term) (ha : highVars a) (hb : highVars b) (hla : termLen a ≤ 40) (hlb : termLen b ≤ 40) :
    rwLen (certH124 a b ha hb).1 ≤ 1755000000 :=
  Nat.le_trans (certInstArity2W1_rwLen_le 124 (by decide) a b ha hb hla hlb _)
    (Nat.le_trans (Nat.add_le_add_right certH124_all_rwLen_le _) (by decide))

/-! #### Group H: `digit` Chain (`h100`, `h112`, **`h115` = `digit`**) -/

def certH100_open (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    CertRW (.ex 5 (gAtom3 100 a b c (.var 5)) :: w1Side) :=
  certW1Comp3Arity3Open 73 74 99 100 a b c ha hb hc h13 h14 h16 (mem_w1_idx 48 rfl)
    (certEx3OfMem 73 a b c b ha hb hc (certH73 a b c ha hb hc))
    (certEx3OfMem 74 a b c c ha hb hc (certH74 a b c ha hb hc))
    (certH99 (.var 13) (.var 14) hv13 hv14)

theorem certH100_open_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    rwLen (certH100_open a b c ha hb hc h13 h14 h16).1 ≤ 340000000 := by
  unfold certH100_open
  refine Nat.le_trans (certW1Comp3Arity3Open_rwLen_le 73 74 99 100 (by decide) (by decide) (by decide) (by decide)
    a b c ha hb hc hla hlb hlc h13 h14 h16 _ _ _ _) ?_
  have h0 : rwLen (certEx3OfMem 73 a b c b ha hb hc (certH73 a b c ha hb hc)).1 ≤ 5000000 :=
    Nat.le_trans (certEx3OfMem_rwLen_le 73 (by decide) a b c b ha hb hc hla hlb hlc (by omega) _)
      (Nat.le_trans (Nat.add_le_add_right (certH73_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)) _) (by decide))
  have h1 : rwLen (certEx3OfMem 74 a b c c ha hb hc (certH74 a b c ha hb hc)).1 ≤ 5000000 :=
    Nat.le_trans (certEx3OfMem_rwLen_le 74 (by decide) a b c c ha hb hc hla hlb hlc (by omega) _)
      (Nat.le_trans (Nat.add_le_add_right (certH74_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h0 h1)
    (certH99_rwLen_le _ _ _ _ (by decide) (by decide))) _) (by decide)

def certH112_open (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    CertRW (.ex 5 (gAtom3 112 a b c (.var 5)) :: w1Side) :=
  certW1Comp3Arity3Open 72 100 129 112 a b c ha hb hc h13 h14 h16 (mem_w1_idx 49 rfl)
    (certEx3OfMem 72 a b c a ha hb hc (certH72 a b c ha hb hc))
    (certH100_open a b c ha hb hc h13 h14 h16)
    (certH129 (.var 13) (.var 14) hv13 hv14)

theorem certH112_open_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    rwLen (certH112_open a b c ha hb hc h13 h14 h16).1 ≤ 1690000000 := by
  unfold certH112_open
  refine Nat.le_trans (certW1Comp3Arity3Open_rwLen_le 72 100 129 112 (by decide) (by decide) (by decide) (by decide)
    a b c ha hb hc hla hlb hlc h13 h14 h16 _ _ _ _) ?_
  have h0 : rwLen (certEx3OfMem 72 a b c a ha hb hc (certH72 a b c ha hb hc)).1 ≤ 5000000 :=
    Nat.le_trans (certEx3OfMem_rwLen_le 72 (by decide) a b c a ha hb hc hla hlb hlc (by omega) _)
      (Nat.le_trans (Nat.add_le_add_right (certH72_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h0
    (certH100_open_rwLen_le a b c ha hb hc hla hlb hlc h13 h14 h16))
    (certH129_rwLen_le _ _ _ _ (by decide) (by decide))) _) (by decide)

def certH115_open (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    CertRW (.ex 5 (gAtom3 115 a b c (.var 5)) :: w1Side) :=
  certW1Comp3Arity3Open 112 73 124 115 a b c ha hb hc h13 h14 h16 (mem_w1_idx 50 rfl)
    (certH112_open a b c ha hb hc h13 h14 h16)
    (certEx3OfMem 73 a b c b ha hb hc (certH73 a b c ha hb hc))
    (certH124 (.var 13) (.var 14) hv13 hv14)

theorem certH115_open_rwLen_le (a b c : Term) (ha : highVars a) (hb : highVars b) (hc : highVars c)
    (hla : termLen a ≤ 20) (hlb : termLen b ≤ 20) (hlc : termLen c ≤ 20)
    (h13 : 13 ∉ termVars a ∧ 13 ∉ termVars b ∧ 13 ∉ termVars c)
    (h14 : 14 ∉ termVars a ∧ 14 ∉ termVars b ∧ 14 ∉ termVars c)
    (h16 : 16 ∉ termVars a ∧ 16 ∉ termVars b ∧ 16 ∉ termVars c) :
    rwLen (certH115_open a b c ha hb hc h13 h14 h16).1 ≤ 3500000000 := by
  unfold certH115_open
  refine Nat.le_trans (certW1Comp3Arity3Open_rwLen_le 112 73 124 115 (by decide) (by decide) (by decide) (by decide)
    a b c ha hb hc hla hlb hlc h13 h14 h16 _ _ _ _) ?_
  have h1 : rwLen (certEx3OfMem 73 a b c b ha hb hc (certH73 a b c ha hb hc)).1 ≤ 5000000 :=
    Nat.le_trans (certEx3OfMem_rwLen_le 73 (by decide) a b c b ha hb hc hla hlb hlc (by omega) _)
      (Nat.le_trans (Nat.add_le_add_right (certH73_rwLen_le a b c ha hb hc (by omega) (by omega) (by omega)) _) (by decide))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (certH112_open_rwLen_le a b c ha hb hc hla hlb hlc h13 h14 h16) h1)
    (certH124_rwLen_le _ _ _ _ (by decide) (by decide))) _) (by decide)

/-- **`h115` (`D4GeometryArithmetic.digit`)**: `∀ v0 ∀ v1 ∀ v2 ∃ v5, gAtom3 115 v0 v1 v2 v5`. -/
def h115DigitForm : NNFForm := .all 0 (.all 1 (.all 2 (.ex 5 (gAtom3 115 (.var 0) (.var 1) (.var 2) (.var 5)))))
def certH115_all : CertRW (h115DigitForm :: w1Side) :=
  certCloseArity3W1 115 (certH115_open (.var 10) (.var 11) (.var 12) hv10 hv11 hv12 h13_10_11_12 h14_10_11_12 h16_10_11_12)
theorem certH115_all_rwLen_le : rwLen certH115_all.1 ≤ 3505000000 :=
  Nat.le_trans (certCloseArity3W1_rwLen_le 115 (by decide) _)
    (Nat.le_trans (Nat.add_le_add_right (certH115_open_rwLen_le _ _ _ _ _ _ (by decide) (by decide) (by decide) _ _ _) _) (by decide))

/-! ## Part 3: Closed, Bank-Guarded Master Packet W1 Certificate (`certD4GeomW1ArithBlock`) -/

/-- Set-quantifier-free predicate enabling O(1) `noShadowingNNF [] [0]`, `freeForSetNNF 0 0`,
    and `substSetNNF 0 0 = id` proofs over `bankNNF w1Clauses51 w1ArithSummaryForm`. -/
private def noSetQuantNNF : NNFForm → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | .mem _ _ => true
  | .nmem _ _ => true
  | .and a b => noSetQuantNNF a && noSetQuantNNF b
  | .or a b => noSetQuantNNF a && noSetQuantNNF b
  | .all _ a => noSetQuantNNF a
  | .ex _ a => noSetQuantNNF a
  | .allSet _ _ => false
  | .exSet _ _ => false

private theorem noSetQuant_dual (f : NNFForm) (h : noSetQuantNNF f = true) :
    noSetQuantNNF (dualNNF f) = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and a b iha ihb | or a b iha ihb =>
    simp only [noSetQuantNNF, Bool.and_eq_true] at h
    simp only [dualNNF, noSetQuantNNF, Bool.and_eq_true]
    exact ⟨iha h.1, ihb h.2⟩
  | all _ a iha | ex _ a iha => exact iha h
  | allSet _ _ | exSet _ _ => simp [noSetQuantNNF] at h

private theorem noShadowing_setBound_of_noSetQuant (bs : List Nat) (f : NNFForm)
    (hns : noShadowingNNF bs [] f = true) (hsq : noSetQuantNNF f = true) :
    ∀ ss, noShadowingNNF bs ss f = true := by
  induction f generalizing bs with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => intro _; rfl
  | and a b iha ihb | or a b iha ihb =>
    intro ss
    simp only [noShadowingNNF, Bool.and_eq_true] at hns ⊢
    simp only [noSetQuantNNF, Bool.and_eq_true] at hsq
    exact ⟨iha bs hns.1 hsq.1 ss, ihb bs hns.2 hsq.2 ss⟩
  | all x a iha | ex x a iha =>
    intro ss
    simp only [noShadowingNNF, Bool.and_eq_true] at hns ⊢
    exact ⟨hns.1, iha (x :: bs) hns.2 hsq ss⟩
  | allSet _ _ | exSet _ _ => simp [noSetQuantNNF] at hsq

private theorem freeForSet_0_0_of_noSetQuant (f : NNFForm) (hsq : noSetQuantNNF f = true) :
    freeForSetNNF 0 0 f = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and a b iha ihb | or a b iha ihb =>
    simp only [noSetQuantNNF, Bool.and_eq_true] at hsq
    simp only [freeForSetNNF, Bool.and_eq_true]
    exact ⟨iha hsq.1, ihb hsq.2⟩
  | all _ a iha | ex _ a iha => exact iha hsq
  | allSet _ _ | exSet _ _ => simp [noSetQuantNNF] at hsq

private theorem substSet_0_0_of_noSetQuant (f : NNFForm) (hsq : noSetQuantNNF f = true) :
    substSetNNF 0 0 f = f := by
  induction f with
  | eq _ _ | neq _ _ => rfl
  | mem t U | nmem t U =>
    simp only [substSetNNF]; split <;> rename_i h
    · simp only [beq_iff_eq] at h; subst h; rfl
    · rfl
  | and a b iha ihb | or a b iha ihb =>
    simp only [noSetQuantNNF, Bool.and_eq_true] at hsq
    simp only [substSetNNF, iha hsq.1, ihb hsq.2]
  | all _ a iha | ex _ a iha =>
    simp only [substSetNNF, iha hsq]
  | allSet _ _ | exSet _ _ => simp [noSetQuantNNF] at hsq

private theorem noSetQuant_bankNNF (ls : List NNFForm) (out : NNFForm)
    (hls : ∀ c ∈ ls, noSetQuantNNF c = true) (hout : noSetQuantNNF out = true) :
    noSetQuantNNF (bankNNF ls out) = true := by
  induction ls with
  | nil => exact hout
  | cons f rest ih =>
    rw [bankNNF_cons]
    simp only [noSetQuantNNF, Bool.and_eq_true]
    exact ⟨noSetQuant_dual f (hls f List.mem_cons_self),
           ih (fun c hc => hls c (List.mem_cons_of_mem f hc))⟩

private theorem noSetQuant_allFrom (k m : Nat) (f : NNFForm) (h : noSetQuantNNF f = true) :
    noSetQuantNNF (allFrom k m f) = true := by
  induction m generalizing k with
  | zero => exact h
  | succ m ih => exact ih (k + 1)

private theorem w1Clauses51_noSetQuant : ∀ c ∈ w1Clauses51, noSetQuantNNF c = true := by
  intro c hc
  simp only [w1Clauses51, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact noSetQuant_allFrom _ _ _ rfl

/-- Compact bundle for binary conjunction accumulation over `w1Side`. -/
private def certAndW1 {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW (a :: w1Side)) (pb : CertRW (b :: w1Side)) :
    CertRW (.and a b :: w1Side) :=
  certAndIntro ha hb w1Side_noShadowSeq pa pb

private theorem certAndW1_rwLen_le {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hla : nnfLen a ≤ 20000) (hlb : nnfLen b ≤ 20000)
    (pa : CertRW (a :: w1Side)) (pb : CertRW (b :: w1Side)) :
    rwLen (certAndW1 ha hb pa pb).1 ≤ rwLen pa.1 + rwLen pb.1 + 1000000 := by
  unfold certAndW1
  rw [certAndIntro_rwLen]
  have hsw0 := seqWidth_w1Side_le
  have hsw1 := seqWidth_cons_le (.and a b) w1Side
  generalize rwLen pa.1 = rpa; generalize rwLen pb.1 = rpb
  generalize seqWidth w1Side = sw0 at hsw0 hsw1 ⊢
  generalize seqWidth (.and a b :: w1Side) = sw1 at hsw1 ⊢
  simp only [nnfLen] at hsw1 ⊢; omega

/-- Complete 20-component Packet W1 arithmetic summary formula:
    - All `14` `D4GeometryArithmetic` graph-realization theorems
      (`add=67, mul=157, pred=27, zero=50, positive=17, sub=63, le=30, eq=66,
        power=99, choose=148, divrev=131, quot=129, rem=124, digit=115`),
    - Exact PA-term identities for `add` (`v0 + v1`) and `mul` (`v0 * v1`),
    - Exact PA boundary laws for `pred (S v0) = v0`, `zero (S v0) = 0`, `positive (S v0) = 1`,
      `sub v0 0 = v0`, `power v0 0 = 1`, and `divrev v0 0 = 0`! -/
def w1ArithPartA : NNFForm :=
  .and (.and (.and (.and h67AddForm h157MulForm) (.and h27PredForm h27SuccForm))
             (.and (.and h50ZeroForm h50SuccForm) (.and h17PosForm h17SuccForm)))
       (.and (.and h63SubForm h63ZeroRightForm) (.and h30LeForm h66EqForm))

def w1ArithPartB : NNFForm :=
  .and (.and (.and h99PowerForm h99BaseForm) (.and h148ChooseForm h131DivrevForm))
       (.and (.and h131ZeroRightForm h129QuotForm) (.and h124RemForm h115DigitForm))

def w1ArithSummaryForm : NNFForm := .and w1ArithPartA w1ArithPartB

private theorem w1ArithPartA_ns : noShadowingNNF [] [] w1ArithPartA = true := by
  simp [w1ArithPartA, h67AddForm, h157MulForm, h27PredForm, h27SuccForm,
    h50ZeroForm, h50SuccForm, h17PosForm, h17SuccForm, h63SubForm, h63ZeroRightForm,
    h30LeForm, h66EqForm, noShadowingNNF]

private theorem w1ArithPartB_ns : noShadowingNNF [] [] w1ArithPartB = true := by
  simp [w1ArithPartB, h99PowerForm, h99BaseForm, h148ChooseForm, h131DivrevForm,
    h131ZeroRightForm, h129QuotForm, h124RemForm, h115DigitForm, noShadowingNNF]

theorem w1ArithSummaryForm_noShadowing : noShadowingNNF [] [] w1ArithSummaryForm = true := by
  simp [w1ArithSummaryForm, noShadowingNNF, w1ArithPartA_ns, w1ArithPartB_ns]

private theorem w1ArithSummaryForm_noSetQuant : noSetQuantNNF w1ArithSummaryForm = true := by
  simp [w1ArithSummaryForm, w1ArithPartA, w1ArithPartB,
    h67AddForm, h157MulForm, h27PredForm, h27SuccForm, h50ZeroForm, h50SuccForm,
    h17PosForm, h17SuccForm, h63SubForm, h63ZeroRightForm, h30LeForm, h66EqForm,
    h99PowerForm, h99BaseForm, h148ChooseForm, h131DivrevForm, h131ZeroRightForm,
    h129QuotForm, h124RemForm, h115DigitForm, noSetQuantNNF]

private theorem w1ArithPartA_len : nnfLen w1ArithPartA ≤ 12000 := by
  simp only [w1ArithPartA, h67AddForm, h157MulForm, h27PredForm, h27SuccForm,
    h50ZeroForm, h50SuccForm, h17PosForm, h17SuccForm, h63SubForm, h63ZeroRightForm,
    h30LeForm, h66EqForm, nnfLen, termLen_gTerm1, termLen_gTerm2, termLen]; omega

private theorem w1ArithPartB_len : nnfLen w1ArithPartB ≤ 12000 := by
  simp only [w1ArithPartB, h99PowerForm, h99BaseForm, h148ChooseForm, h131DivrevForm,
    h131ZeroRightForm, h129QuotForm, h124RemForm, h115DigitForm,
    nnfLen, termLen_gTerm2, termLen_gTerm3, termLen]; omega

theorem w1ArithSummaryForm_len : nnfLen w1ArithSummaryForm ≤ 25000 := by
  have hA := w1ArithPartA_len; have hB := w1ArithPartB_len
  simp only [w1ArithSummaryForm, nnfLen]; omega

private def certW1ArithPartA : CertRW (w1ArithPartA :: w1Side) :=
  let c1 := certAndW1 (by rfl) (by rfl) certH67_all certH157_all
  let c2 := certAndW1 (by rfl) (by rfl) certH27_all certH27_succ
  let c3 := certAndW1 (by rfl) (by rfl) certH50_all certH50_succ
  let c4 := certAndW1 (by rfl) (by rfl) certH17_all certH17_succ
  let c5 := certAndW1 (by rfl) (by rfl) certH63_all certH63_zero_right
  let c6 := certAndW1 (by rfl) (by rfl) certH30_all certH66_all
  let c12 := certAndW1 (by rfl) (by rfl) c1 c2
  let c34 := certAndW1 (by rfl) (by rfl) c3 c4
  let c56 := certAndW1 (by rfl) (by rfl) c5 c6
  let c14 := certAndW1 (by rfl) (by rfl) c12 c34
  certAndW1 (by rfl) (by rfl) c14 c56

private theorem nnfLen_and_le {a b : NNFForm} {na nb : Nat} (ha : nnfLen a ≤ na) (hb : nnfLen b ≤ nb) :
    nnfLen (.and a b) ≤ na + nb + 1 := by simp only [nnfLen]; omega

private theorem certW1ArithPartA_rwLen_le : rwLen certW1ArithPartA.1 ≤ 2120000000 := by
  unfold certW1ArithPartA; dsimp only
  have n67 : nnfLen h67AddForm ≤ 1000 := by simp only [h67AddForm, nnfLen, termLen_gTerm2, termLen]; omega
  have n157 : nnfLen h157MulForm ≤ 1000 := by simp only [h157MulForm, nnfLen, termLen_gTerm2, termLen]; omega
  have n27 : nnfLen h27PredForm ≤ 1000 := by simp only [h27PredForm, nnfLen, termLen_gTerm1, termLen]; omega
  have n27s : nnfLen h27SuccForm ≤ 1000 := by simp only [h27SuccForm, nnfLen, termLen_gTerm1, termLen]; omega
  have n50 : nnfLen h50ZeroForm ≤ 1000 := by simp only [h50ZeroForm, nnfLen, termLen_gTerm1, termLen]; omega
  have n50s : nnfLen h50SuccForm ≤ 1000 := by simp only [h50SuccForm, nnfLen, termLen_gTerm1, termLen]; omega
  have n17 : nnfLen h17PosForm ≤ 1000 := by simp only [h17PosForm, nnfLen, termLen_gTerm1, termLen]; omega
  have n17s : nnfLen h17SuccForm ≤ 1000 := by simp only [h17SuccForm, nnfLen, termLen_gTerm1, termLen]; omega
  have n63 : nnfLen h63SubForm ≤ 1000 := by simp only [h63SubForm, nnfLen, termLen_gTerm2, termLen]; omega
  have n63z : nnfLen h63ZeroRightForm ≤ 1000 := by simp only [h63ZeroRightForm, nnfLen, termLen_gTerm2, termLen]; omega
  have n30 : nnfLen h30LeForm ≤ 1000 := by simp only [h30LeForm, nnfLen, termLen_gTerm2, termLen]; omega
  have n66 : nnfLen h66EqForm ≤ 1000 := by simp only [h66EqForm, nnfLen, termLen_gTerm2, termLen]; omega
  have m1 := nnfLen_and_le n67 n157
  have m2 := nnfLen_and_le n27 n27s
  have m3 := nnfLen_and_le n50 n50s
  have m4 := nnfLen_and_le n17 n17s
  have m5 := nnfLen_and_le n63 n63z
  have m6 := nnfLen_and_le n30 n66
  have m12 := nnfLen_and_le m1 m2
  have m34 := nnfLen_and_le m3 m4
  have m56 := nnfLen_and_le m5 m6
  have m14 := nnfLen_and_le m12 m34
  refine Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (b := 990000000) (d := 1120000000) ?_ ?_) _) (by decide))
  · refine Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (b := 420000000) (d := 565000000) ?_ ?_) _) (by decide))
    · refine Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (b := 250000000) (d := 165000000) ?_ ?_) _) (by decide))
      · exact Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
          (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add certH67_all_rwLen_le certH157_all_rwLen_le) _) (by decide))
      · exact Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
          (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add certH27_all_rwLen_le certH27_succ_rwLen_le) _) (by decide))
    · refine Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (b := 195000000) (d := 365000000) ?_ ?_) _) (by decide))
      · exact Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
          (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add certH50_all_rwLen_le certH50_succ_rwLen_le) _) (by decide))
      · exact Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
          (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add certH17_all_rwLen_le certH17_succ_rwLen_le) _) (by decide))
  · refine Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (b := 190000000) (d := 925000000) ?_ ?_) _) (by decide))
    · exact Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add certH63_all_rwLen_le certH63_zero_right_rwLen_le) _) (by decide))
    · exact Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add certH30_all_rwLen_le certH66_all_rwLen_le) _) (by decide))

private def certW1ArithPartB : CertRW (w1ArithPartB :: w1Side) :=
  let c1 := certAndW1 (by rfl) (by rfl) certH99_all certH99_base
  let c2 := certAndW1 (by rfl) (by rfl) certH148_all certH131_all
  let c3 := certAndW1 (by rfl) (by rfl) certH131_zero_right certH129_all
  let c4 := certAndW1 (by rfl) (by rfl) certH124_all certH115_all
  let c12 := certAndW1 (by rfl) (by rfl) c1 c2
  let c34 := certAndW1 (by rfl) (by rfl) c3 c4
  certAndW1 (by rfl) (by rfl) c12 c34

private theorem certW1ArithPartB_rwLen_le : rwLen certW1ArithPartB.1 ≤ 9150000000 := by
  unfold certW1ArithPartB; dsimp only
  have n99 : nnfLen h99PowerForm ≤ 1000 := by simp only [h99PowerForm, nnfLen, termLen_gTerm2, termLen]; omega
  have n99b : nnfLen h99BaseForm ≤ 1000 := by simp only [h99BaseForm, nnfLen, termLen_gTerm2, termLen]; omega
  have n148 : nnfLen h148ChooseForm ≤ 1000 := by simp only [h148ChooseForm, nnfLen, termLen_gTerm3, termLen]; omega
  have n131 : nnfLen h131DivrevForm ≤ 1000 := by simp only [h131DivrevForm, nnfLen, termLen_gTerm2, termLen]; omega
  have n131z : nnfLen h131ZeroRightForm ≤ 1000 := by simp only [h131ZeroRightForm, nnfLen, termLen_gTerm2, termLen]; omega
  have n129 : nnfLen h129QuotForm ≤ 1000 := by simp only [h129QuotForm, nnfLen, termLen_gTerm2, termLen]; omega
  have n124 : nnfLen h124RemForm ≤ 1000 := by simp only [h124RemForm, nnfLen, termLen_gTerm2, termLen]; omega
  have n115 : nnfLen h115DigitForm ≤ 1000 := by simp only [h115DigitForm, nnfLen, termLen_gTerm3, termLen]; omega
  have m1 := nnfLen_and_le n99 n99b
  have m2 := nnfLen_and_le n148 n131
  have m3 := nnfLen_and_le n131z n129
  have m4 := nnfLen_and_le n124 n115
  have m12 := nnfLen_and_le m1 m2
  have m34 := nnfLen_and_le m3 m4
  refine Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (b := 2495000000) (d := 6585000000) ?_ ?_) _) (by decide))
  · refine Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (b := 330000000) (d := 2160000000) ?_ ?_) _) (by decide))
    · exact Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add certH99_all_rwLen_le certH99_base_rwLen_le) _) (by decide))
    · exact Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add certH148_all_rwLen_le certH131_all_rwLen_le) _) (by decide))
  · refine Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (b := 1320000000) (d := 5260000000) ?_ ?_) _) (by decide))
    · exact Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add certH131_zero_right_rwLen_le certH129_all_rwLen_le) _) (by decide))
    · exact Nat.le_trans (certAndW1_rwLen_le _ _ (by omega) (by omega) _ _)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add certH124_all_rwLen_le certH115_all_rwLen_le) _) (by decide))

/-- Combined `CertRW` derivation of all 20 W1 arithmetic formulas from the 51-clause W1 bank `w1Side`. -/
def certW1ArithSummary : CertRW (w1ArithSummaryForm :: w1Side) :=
  certAndW1 w1ArithPartA_ns w1ArithPartB_ns certW1ArithPartA certW1ArithPartB

theorem certW1ArithSummary_rwLen_le : rwLen certW1ArithSummary.1 ≤ 11300000000 :=
  Nat.le_trans (certAndW1_rwLen_le w1ArithPartA_ns w1ArithPartB_ns
    (Nat.le_trans w1ArithPartA_len (by decide)) (Nat.le_trans w1ArithPartB_len (by decide)) _ _)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add certW1ArithPartA_rwLen_le certW1ArithPartB_rwLen_le) _) (by decide))

/-- Exact closed, bank-guarded Packet W1 target formula:
    `∀ X_0, (⋀_{c ∈ w1Clauses51} c(X_0)) → w1ArithSummaryForm(X_0)`. -/
def d4GeomW1ArithTarget : NNFForm :=
  .allSet 0 (bankNNF w1Clauses51 w1ArithSummaryForm)

theorem d4GeomW1ArithTarget_noShadowing :
    noShadowingNNF [] [] d4GeomW1ArithTarget = true := by
  simp only [d4GeomW1ArithTarget, noShadowingNNF, List.not_mem_nil, decide_false,
    Bool.not_false, Bool.true_and]
  exact noShadowing_setBound_of_noSetQuant [] (bankNNF w1Clauses51 w1ArithSummaryForm)
    (bankNNF_noShadowing w1Clauses51 w1ArithSummaryForm w1Clauses51_noShadowing w1ArithSummaryForm_noShadowing)
    (noSetQuant_bankNNF w1Clauses51 w1ArithSummaryForm w1Clauses51_noSetQuant w1ArithSummaryForm_noSetQuant) [0]

/-- **MASTER PACKET W1 CERTIFICATE (`certD4GeomW1ArithBlock`)**:
    A single closed, bank-guarded, `checkDomain`-certified, `noShadowingNNF`-clean
    `TargetCalculus.RWProof` deriving ALL 14 `D4GeometryArithmetic` functions (all 7 ACA₀
    primitive-recursion inductions + all 51 exact W1 clauses + exact PA identities) in one shot! -/
def certD4GeomW1ArithBlock : CertRW [d4GeomW1ArithTarget] :=
  let body := bankNNF w1Clauses51 w1ArithSummaryForm
  have hsq : noSetQuantNNF body = true :=
    noSetQuant_bankNNF w1Clauses51 w1ArithSummaryForm w1Clauses51_noSetQuant w1ArithSummaryForm_noSetQuant
  let pBank : CertRW [body] :=
    certBankIntro w1Clauses51 w1ArithSummaryForm w1Clauses51_noShadowing
      w1ArithSummaryForm_noShadowing noShadowSeq_nil
      (certCast (by simp [w1Side]) certW1ArithSummary)
  certAllSetIntro0 body d4GeomW1ArithTarget_noShadowing
    (freeForSet_0_0_of_noSetQuant body hsq)
    (by simp [freeSetVarsNNF])
    (certCast (by rw [substSet_0_0_of_noSetQuant body hsq]) pBank)

theorem certD4GeomW1ArithBlock_checkDomain : checkDomain certD4GeomW1ArithBlock.1 :=
  certD4GeomW1ArithBlock.2

theorem certD4GeomW1ArithBlock_sound (ρ : Env) :
    holdsNNF ρ d4GeomW1ArithTarget := by
  have h := rwProof_sound_sequent certD4GeomW1ArithBlock.1 ρ
  rcases h with ⟨f, hf, hholds⟩
  simp only [List.mem_singleton] at hf
  subst hf
  exact hholds

theorem certD4GeomW1ArithBlock_rwLen_le : rwLen certD4GeomW1ArithBlock.1 ≤ 12000000000 := by
  unfold certD4GeomW1ArithBlock; dsimp only
  have h0 : rwLen (Γ := [d4GeomW1ArithTarget])
      (certAllSetIntro0 (bankNNF w1Clauses51 w1ArithSummaryForm) d4GeomW1ArithTarget_noShadowing
        (freeForSet_0_0_of_noSetQuant _ (noSetQuant_bankNNF w1Clauses51 w1ArithSummaryForm w1Clauses51_noSetQuant w1ArithSummaryForm_noSetQuant))
        (by simp [freeSetVarsNNF])
        (certCast (by rw [substSet_0_0_of_noSetQuant _ (noSetQuant_bankNNF w1Clauses51 w1ArithSummaryForm w1Clauses51_noSetQuant w1ArithSummaryForm_noSetQuant)])
          (certBankIntro w1Clauses51 w1ArithSummaryForm w1Clauses51_noShadowing w1ArithSummaryForm_noShadowing noShadowSeq_nil
            (certCast (by simp [w1Side]) certW1ArithSummary)))).1 =
      14 + 2 * nnfLen (.allSet 0 (bankNNF w1Clauses51 w1ArithSummaryForm)) +
        rwLen (certBankIntro w1Clauses51 w1ArithSummaryForm w1Clauses51_noShadowing w1ArithSummaryForm_noShadowing noShadowSeq_nil
          (certCast (by simp [w1Side]) certW1ArithSummary)).1 := by
    change rwLen (certAllSetIntro0 _ _ _ _ _).1 = _
    rw [certAllSetIntro0_rwLen, certCast_rwLen]
  rw [h0]
  refine Nat.le_trans (Nat.add_le_add_left (certBankIntro_rwLen_le w1Clauses51 [] w1ArithSummaryForm _ _ _ _) _) ?_
  rw [certCast_rwLen, w1Clauses51_length]
  have hsum := certW1ArithSummary_rwLen_le
  have hbank := bankLenSum_w1Clauses51_le
  have hlenOut := w1ArithSummaryForm_len
  have hlenBody := nnfLen_bankNNF_le w1Clauses51 w1ArithSummaryForm
  have hswNil : seqWidth [] = 2 := rfl
  rw [hswNil]
  have hAllLen : nnfLen (.allSet 0 (bankNNF w1Clauses51 w1ArithSummaryForm)) ≤
      4 + nnfLen (bankNNF w1Clauses51 w1ArithSummaryForm) := by
    generalize bankNNF w1Clauses51 w1ArithSummaryForm = b
    simp only [nnfLen]; omega
  clear h0 hswNil
  generalize rwLen certW1ArithSummary.1 = rs at hsum ⊢
  generalize bankLenSum w1Clauses51 = bs at hbank hlenBody ⊢
  generalize nnfLen w1ArithSummaryForm = no at hlenOut hlenBody ⊢
  generalize nnfLen (.allSet 0 (bankNNF w1Clauses51 w1ArithSummaryForm)) = na at hAllLen ⊢
  generalize nnfLen (bankNNF w1Clauses51 w1ArithSummaryForm) = nb at hlenBody hAllLen ⊢
  omega

theorem certD4GeomW1ArithBlock_rwLen_lt_2_34 : rwLen certD4GeomW1ArithBlock.1 < 2 ^ 34 :=
  Nat.lt_of_le_of_lt certD4GeomW1ArithBlock_rwLen_le (by decide)

theorem certD4GeomW1ArithBlock_rwLen_lt_2_35 : rwLen certD4GeomW1ArithBlock.1 < 2 ^ 35 :=
  Nat.lt_trans certD4GeomW1ArithBlock_rwLen_lt_2_34 (by decide)

theorem certD4GeomW1ArithBlock_rwLen_lt_tower5 : rwLen certD4GeomW1ArithBlock.1 < tower 5 :=
  Nat.lt_trans certD4GeomW1ArithBlock_rwLen_lt_2_35 (Nat.lt_trans (by decide : 2 ^ 35 < 2 ^ 40) pow2_40_lt_tower5)

end ProtocolC.D4GeometryArithBlockRW

