/-
  Protocol C — Unconditional Discharge of `A2BoundedRankDescentContract` at Rank 28
  and Zero-Contract `RWProof → I_sat_arith u ∧ u < TREE(3)` Theorem.

  Pure Lean 4 (`Init` + existing pure-`Init` `ProtocolC.*` modules ONLY —
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms).
-/
import ProtocolC.TargetCalculus
import ProtocolC.TargetIFormula
import ProtocolC.A2ControlledDescent
import ProtocolC.RWToClosedH0
import ProtocolC.A2LifetimeRank28
import ProtocolC.ThreeLetterCombBridge
import ProtocolC.PureIntegration

namespace ProtocolC.A2Discharged

open ProtocolC.A2ControlledDescent
open ProtocolC.RWToClosedH0
open ProtocolC.FriedmanBridge
open ProtocolC.Tree3Def
open ProtocolC.PublishedAssumptions
open ProtocolC.ThreeLetterCombBridge
open ProtocolC.PureIntegration

abbrev R28Ord := ProtocolC.A2LifetimeRank28.Ord

/-! ## Section 1: Exact Order-Isomorphic Reflection `NFOrd → A2LifetimeRank28.Ord` -/

/-- Translate a raw `A2ControlledDescent` ordinal list into an `A2LifetimeRank28.Ord`. -/
def toR28Raw : RawOrd → R28Ord
  | [] => .zero
  | .omegaPow α :: rest => .cons .zero (toR28Raw α) (toR28Raw rest)
  | .phi1 α :: rest => .cons ProtocolC.A2LifetimeRank28.ordOne (toR28Raw α) (toR28Raw rest)

theorem toR28Raw_nil : toR28Raw [] = .zero := by unfold toR28Raw; rfl
theorem toR28Raw_omegaPow (α rest : RawOrd) :
    toR28Raw (.omegaPow α :: rest) = .cons .zero (toR28Raw α) (toR28Raw rest) := by
  conv => lhs; unfold toR28Raw
theorem toR28Raw_phi1 (α rest : RawOrd) :
    toR28Raw (.phi1 α :: rest) = .cons ProtocolC.A2LifetimeRank28.ordOne (toR28Raw α) (toR28Raw rest) := by
  conv => lhs; unfold toR28Raw

/-- Translate a single principal term `PTerm` into a principal `A2LifetimeRank28.Ord`. -/
def toR28Term : PTerm → R28Ord
  | .omegaPow α => .cons .zero (toR28Raw α) .zero
  | .phi1 α => .cons ProtocolC.A2LifetimeRank28.ordOne (toR28Raw α) .zero

theorem toR28Raw_singleton (t : PTerm) : toR28Raw [t] = toR28Term t := by
  cases t with
  | omegaPow α => rw [toR28Raw_omegaPow, toR28Raw_nil]; rfl
  | phi1 α => rw [toR28Raw_phi1, toR28Raw_nil]; rfl

/-- Translate a normal-form ordinal `NFOrd` into `A2LifetimeRank28.Ord`. -/
def toR28 (x : NFOrd) : R28Ord := toR28Raw x.val

private theorem r28_ordCmp_zero_one :
    ProtocolC.A2LifetimeRank28.ordCmp .zero ProtocolC.A2LifetimeRank28.ordOne = .lt := by
  unfold ProtocolC.A2LifetimeRank28.ordOne
  rw [ProtocolC.A2LifetimeRank28.ordCmp]

private theorem r28_ordCmp_one_zero :
    ProtocolC.A2LifetimeRank28.ordCmp ProtocolC.A2LifetimeRank28.ordOne .zero = .gt := by
  unfold ProtocolC.A2LifetimeRank28.ordOne
  rw [ProtocolC.A2LifetimeRank28.ordCmp]

private theorem r28_ordCmp_cons (i a r1 j b r2 : R28Ord) :
    ProtocolC.A2LifetimeRank28.ordCmp (.cons i a r1) (.cons j b r2) =
    match ProtocolC.A2LifetimeRank28.ordCmp i j with
    | .lt =>
      match ProtocolC.A2LifetimeRank28.ordCmp a (.cons j b .zero) with
      | .lt => .lt
      | _ => .gt
    | .gt =>
      match ProtocolC.A2LifetimeRank28.ordCmp (.cons i a .zero) b with
      | .gt => .gt
      | _ => .lt
    | .eq =>
      match ProtocolC.A2LifetimeRank28.ordCmp a b with
      | .eq => ProtocolC.A2LifetimeRank28.ordCmp r1 r2
      | other => other := by
  rw [ProtocolC.A2LifetimeRank28.ordCmp]
  rfl

/-- Exact comparison isomorphism between `A2ControlledDescent.{cmpOrd, cmpTerm}` and
    `A2LifetimeRank28.ordCmp` on all normal-form ordinals below `φ₂(0)`. -/
theorem toR28_cmp_iso :
    ∀ n : Nat,
      (∀ x y : RawOrd, listWt x + listWt y ≤ n →
        isNF x = true → isNF y = true →
        ProtocolC.A2LifetimeRank28.ordCmp (toR28Raw x) (toR28Raw y) = cmpOrd x y) ∧
      (∀ a b : PTerm, a.wt + b.wt ≤ n →
        isNFTerm a = true → isNFTerm b = true →
        ProtocolC.A2LifetimeRank28.ordCmp (toR28Term a) (toR28Term b) = cmpTerm a b) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hTerm : ∀ a b : PTerm, a.wt + b.wt ≤ n →
        isNFTerm a = true → isNFTerm b = true →
        ProtocolC.A2LifetimeRank28.ordCmp (toR28Term a) (toR28Term b) = cmpTerm a b := by
      intro a b hwt ha hb
      cases a with
      | omegaPow x =>
        simp only [isNFTerm, Bool.and_eq_true] at ha
        cases b with
        | omegaPow y =>
          simp only [isNFTerm, Bool.and_eq_true] at hb
          simp only [toR28Term, cmpTerm_omegaPow_omegaPow]
          rw [r28_ordCmp_cons, ProtocolC.A2LifetimeRank28.ordCmp_refl]
          simp only [PTerm.wt] at hwt
          have hxy := (ih (listWt x + listWt y) (by omega)).1 x y (Nat.le_refl _) ha.2 hb.2
          dsimp only
          rw [hxy]
          cases cmpOrd x y <;> first | rfl | exact ProtocolC.A2LifetimeRank28.ordCmp_refl .zero
        | phi1 y =>
          simp only [isNFTerm] at hb
          simp only [toR28Term, cmpTerm_omegaPow_phi1]
          rw [r28_ordCmp_cons, r28_ordCmp_zero_one]
          simp only [PTerm.wt] at hwt
          have hnfY : isNF [.phi1 y] = true := by simp [isNF, isNFTerm, hb]
          have hw : listWt x + listWt [.phi1 y] < n := by simp only [listWt, PTerm.wt]; omega
          have hxy := (ih _ hw).1 x [.phi1 y] (Nat.le_refl _) ha.2 hnfY
          rw [toR28Raw_phi1, toR28Raw_nil] at hxy
          dsimp only
          rw [hxy]
          cases hc : cmpOrd x [.phi1 y] with
          | lt => rfl
          | gt => rfl
          | eq =>
            have heq : x = [.phi1 y] := (cmpOrd_eq_iff ha.2 hnfY).mp hc
            rw [heq] at ha
            simp [notSingletonPhi1] at ha
      | phi1 x =>
        simp only [isNFTerm] at ha
        cases b with
        | omegaPow y =>
          simp only [isNFTerm, Bool.and_eq_true] at hb
          simp only [toR28Term, cmpTerm_phi1_omegaPow]
          rw [r28_ordCmp_cons, r28_ordCmp_one_zero]
          simp only [PTerm.wt] at hwt
          have hnfX : isNF [.phi1 x] = true := by simp [isNF, isNFTerm, ha]
          have hw : listWt [.phi1 x] + listWt y < n := by simp only [listWt, PTerm.wt]; omega
          have hxy := (ih _ hw).1 [.phi1 x] y (Nat.le_refl _) hnfX hb.2
          rw [toR28Raw_phi1, toR28Raw_nil] at hxy
          dsimp only
          rw [hxy]
          cases hc : cmpOrd [.phi1 x] y with
          | lt => rfl
          | gt => rfl
          | eq =>
            have heq : [.phi1 x] = y := (cmpOrd_eq_iff hnfX hb.2).mp hc
            rw [← heq] at hb
            simp [notSingletonPhi1] at hb
        | phi1 y =>
          simp only [isNFTerm] at hb
          simp only [toR28Term, cmpTerm_phi1_phi1]
          rw [r28_ordCmp_cons, ProtocolC.A2LifetimeRank28.ordCmp_refl]
          simp only [PTerm.wt] at hwt
          have hxy := (ih (listWt x + listWt y) (by omega)).1 x y (Nat.le_refl _) ha hb
          dsimp only
          rw [hxy]
          cases cmpOrd x y <;> first | rfl | exact ProtocolC.A2LifetimeRank28.ordCmp_refl .zero
    have hOrd : ∀ x y : RawOrd, listWt x + listWt y ≤ n →
        isNF x = true → isNF y = true →
        ProtocolC.A2LifetimeRank28.ordCmp (toR28Raw x) (toR28Raw y) = cmpOrd x y := by
      intro x y hwt hx hy
      cases x with
      | nil =>
        cases y with
        | nil => rw [toR28Raw_nil, cmpOrd_nil_nil]; exact ProtocolC.A2LifetimeRank28.ordCmp_refl .zero
        | cons b bs =>
          rw [toR28Raw_nil, cmpOrd_nil_cons]
          cases b with
          | omegaPow _ => rw [toR28Raw_omegaPow, ProtocolC.A2LifetimeRank28.ordCmp]
          | phi1 _ => rw [toR28Raw_phi1, ProtocolC.A2LifetimeRank28.ordCmp]
      | cons a as =>
        cases y with
        | nil =>
          rw [toR28Raw_nil, cmpOrd_cons_nil]
          cases a with
          | omegaPow _ => rw [toR28Raw_omegaPow, ProtocolC.A2LifetimeRank28.ordCmp]
          | phi1 _ => rw [toR28Raw_phi1, ProtocolC.A2LifetimeRank28.ordCmp]
        | cons b bs =>
          have hinvA := isNF_cons_inv hx
          have hinvB := isNF_cons_inv hy
          simp only [listWt] at hwt
          have hrest := (ih (listWt as + listWt bs) (by omega)).1 as bs (Nat.le_refl _) hinvA.2.1 hinvB.2.1
          have hab := hTerm a b (by omega) hinvA.1 hinvB.1
          rw [cmpOrd_cons_cons]
          cases a with
          | omegaPow xa =>
            cases b with
            | omegaPow xb =>
              rw [toR28Raw_omegaPow, toR28Raw_omegaPow, r28_ordCmp_cons,
                  ProtocolC.A2LifetimeRank28.ordCmp_refl]
              simp only [toR28Term, cmpTerm_omegaPow_omegaPow] at hab ⊢
              rw [r28_ordCmp_cons, ProtocolC.A2LifetimeRank28.ordCmp_refl] at hab
              have hxab : ProtocolC.A2LifetimeRank28.ordCmp (toR28Raw xa) (toR28Raw xb) = cmpOrd xa xb := by
                cases hc : ProtocolC.A2LifetimeRank28.ordCmp (toR28Raw xa) (toR28Raw xb) with
                | lt => simp [hc] at hab; exact hab
                | eq => rw [hc] at hab; simp at hab; exact hab
                | gt => simp [hc] at hab; exact hab
              rw [hxab]
              cases cmpOrd xa xb <;> simp [hrest]
            | phi1 xb =>
              rw [toR28Raw_omegaPow, toR28Raw_phi1, r28_ordCmp_cons, r28_ordCmp_zero_one]
              simp only [toR28Term] at hab
              rw [r28_ordCmp_cons, r28_ordCmp_zero_one] at hab
              dsimp only at hab ⊢
              rw [hab]
              cases hc : cmpTerm (.omegaPow xa) (.phi1 xb) with
              | lt => rfl
              | gt => rfl
              | eq =>
                have hxa := hinvA.1; simp only [isNFTerm, Bool.and_eq_true] at hxa
                have hxb := hinvB.1; simp only [isNFTerm] at hxb
                rw [cmpTerm_omegaPow_phi1] at hc
                have heq := (cmpOrd_eq_iff hxa.2 (by simp [isNF, isNFTerm, hxb])).mp hc
                rw [heq] at hxa; simp [notSingletonPhi1] at hxa
          | phi1 xa =>
            cases b with
            | omegaPow xb =>
              rw [toR28Raw_phi1, toR28Raw_omegaPow, r28_ordCmp_cons, r28_ordCmp_one_zero]
              simp only [toR28Term] at hab
              rw [r28_ordCmp_cons, r28_ordCmp_one_zero] at hab
              dsimp only at hab ⊢
              rw [hab]
              cases hc : cmpTerm (.phi1 xa) (.omegaPow xb) with
              | lt => rfl
              | gt => rfl
              | eq =>
                have hxa := hinvA.1; simp only [isNFTerm] at hxa
                have hxb := hinvB.1; simp only [isNFTerm, Bool.and_eq_true] at hxb
                rw [cmpTerm_phi1_omegaPow] at hc
                have heq := (cmpOrd_eq_iff (by simp [isNF, isNFTerm, hxa]) hxb.2).mp hc
                rw [← heq] at hxb; simp [notSingletonPhi1] at hxb
            | phi1 xb =>
              rw [toR28Raw_phi1, toR28Raw_phi1, r28_ordCmp_cons,
                  ProtocolC.A2LifetimeRank28.ordCmp_refl]
              simp only [toR28Term, cmpTerm_phi1_phi1] at hab ⊢
              rw [r28_ordCmp_cons, ProtocolC.A2LifetimeRank28.ordCmp_refl] at hab
              have hxab : ProtocolC.A2LifetimeRank28.ordCmp (toR28Raw xa) (toR28Raw xb) = cmpOrd xa xb := by
                cases hc : ProtocolC.A2LifetimeRank28.ordCmp (toR28Raw xa) (toR28Raw xb) with
                | lt => simp [hc] at hab; exact hab
                | eq => rw [hc] at hab; simp [ProtocolC.A2LifetimeRank28.ordCmp_refl] at hab; exact hab
                | gt => simp [hc] at hab; exact hab
              rw [hxab]
              cases cmpOrd xa xb <;> simp [hrest]
    exact ⟨hOrd, hTerm⟩

theorem toR28Raw_ordCmp {x y : RawOrd} (hx : isNF x = true) (hy : isNF y = true) :
    ProtocolC.A2LifetimeRank28.ordCmp (toR28Raw x) (toR28Raw y) = cmpOrd x y :=
  (toR28_cmp_iso (listWt x + listWt y)).1 x y (Nat.le_refl _) hx hy

theorem toR28Term_ordCmp {a b : PTerm} (ha : isNFTerm a = true) (hb : isNFTerm b = true) :
    ProtocolC.A2LifetimeRank28.ordCmp (toR28Term a) (toR28Term b) = cmpTerm a b :=
  (toR28_cmp_iso (a.wt + b.wt)).2 a b (Nat.le_refl _) ha hb

/-- Strict order preservation: `A2ControlledDescent.ordLt x y → A2LifetimeRank28.ordLt (toR28 x) (toR28 y)`. -/
theorem toR28_ordLt {x y : NFOrd} (h : ordLt x y) :
    ProtocolC.A2LifetimeRank28.ordLt (toR28 x) (toR28 y) := by
  unfold ProtocolC.A2LifetimeRank28.ordLt toR28
  rw [toR28Raw_ordCmp x.hNF y.hNF]
  exact h

private theorem r28_isNormal_ordOne :
    ProtocolC.A2LifetimeRank28.IsNormal ProtocolC.A2LifetimeRank28.ordOne := by
  unfold ProtocolC.A2LifetimeRank28.ordOne ProtocolC.A2LifetimeRank28.IsNormal
  refine ⟨trivial, trivial, trivial, ?_, trivial⟩
  intro _ _ h; cases h

theorem r28_isNormal_ordOmega :
    ProtocolC.A2LifetimeRank28.IsNormal ProtocolC.A2LifetimeRank28.ordOmega := by
  unfold ProtocolC.A2LifetimeRank28.ordOmega ProtocolC.A2LifetimeRank28.IsNormal
  refine ⟨trivial, r28_isNormal_ordOne, trivial, fun j b h => ?_, trivial⟩
  unfold ProtocolC.A2LifetimeRank28.ordOne at h
  cases h
  exact ProtocolC.A2LifetimeRank28.ordLt_irrefl .zero

theorem toR28Raw_isNormal : ∀ (x : RawOrd), isNF x = true →
    ProtocolC.A2LifetimeRank28.IsNormal (toR28Raw x) := by
  intro x
  induction hlen : listWt x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    intro hx
    cases x with
    | nil => rw [toR28Raw_nil]; trivial
    | cons t rest =>
      have hinv := isNF_cons_inv hx
      have hrestN : ProtocolC.A2LifetimeRank28.IsNormal (toR28Raw rest) := by
        apply ih (listWt rest) (by subst hlen; simp only [listWt]; have := t.wt_pos; omega) rest rfl hinv.2.1
      have htail :
          match toR28Raw rest with
          | .zero => True
          | .cons j b _ => ProtocolC.A2LifetimeRank28.ordLe (.cons j b .zero) (toR28Term t) := by
        cases hrv : rest with
        | nil => rw [toR28Raw_nil]; trivial
        | cons u us =>
          have hinvR := isNF_cons_inv (hrv ▸ hinv.2.1)
          have hut : termLe u t := hinv.2.2 u (hrv ▸ List.mem_cons_self ..)
          have hcmp : ProtocolC.A2LifetimeRank28.ordCmp (toR28Term u) (toR28Term t) = cmpTerm u t :=
            toR28Term_ordCmp hinvR.1 hinv.1
          have hle : ProtocolC.A2LifetimeRank28.ordLe (toR28Term u) (toR28Term t) := by
            unfold ProtocolC.A2LifetimeRank28.ordLe
            rw [hcmp]
            rcases hut with hlt | rfl
            · rw [hlt]; decide
            · rw [cmpTerm_refl]; decide
          cases u with
          | omegaPow _ => rw [toR28Raw_omegaPow]; exact hle
          | phi1 _ => rw [toR28Raw_phi1]; exact hle
      cases t with
      | omegaPow α =>
        have hα := hinv.1; simp only [isNFTerm, Bool.and_eq_true] at hα
        have hαN : ProtocolC.A2LifetimeRank28.IsNormal (toR28Raw α) := by
          apply ih (listWt α) (by subst hlen; simp only [listWt, PTerm.wt]; omega) α rfl hα.2
        rw [toR28Raw_omegaPow]
        refine ⟨trivial, hαN, hrestN, ?_, htail⟩
        intro j b hEq
        cases α with
        | nil => rw [toR28Raw_nil] at hEq; cases hEq
        | cons u us =>
          cases us with
          | nil =>
            cases u with
            | omegaPow γ =>
              rw [toR28Raw_omegaPow, toR28Raw_nil] at hEq
              cases hEq
              exact ProtocolC.A2LifetimeRank28.ordLt_irrefl .zero
            | phi1 γ =>
              simp [notSingletonPhi1] at hα
          | cons v vs =>
            cases u <;> cases v <;> simp only [toR28Raw_omegaPow, toR28Raw_phi1] at hEq <;> cases hEq
      | phi1 α =>
        have hα := hinv.1; simp only [isNFTerm] at hα
        have hαN : ProtocolC.A2LifetimeRank28.IsNormal (toR28Raw α) := by
          apply ih (listWt α) (by subst hlen; simp only [listWt, PTerm.wt]; omega) α rfl hα
        rw [toR28Raw_phi1]
        refine ⟨r28_isNormal_ordOne, hαN, hrestN, ?_, htail⟩
        intro j b hEq
        cases α with
        | nil => rw [toR28Raw_nil] at hEq; cases hEq
        | cons u us =>
          cases us with
          | nil =>
            cases u with
            | omegaPow γ =>
              rw [toR28Raw_omegaPow, toR28Raw_nil] at hEq
              cases hEq
              unfold ProtocolC.A2LifetimeRank28.ordLt
              rw [r28_ordCmp_one_zero]; decide
            | phi1 γ =>
              rw [toR28Raw_phi1, toR28Raw_nil] at hEq
              cases hEq
              exact ProtocolC.A2LifetimeRank28.ordLt_irrefl _
          | cons v vs =>
            cases u <;> cases v <;> simp only [toR28Raw_omegaPow, toR28Raw_phi1] at hEq <;> cases hEq

theorem toR28_isNormal (x : NFOrd) : ProtocolC.A2LifetimeRank28.IsNormal (toR28 x) :=
  toR28Raw_isNormal x.val x.hNF

/-! ### Exact Algebraic Homomorphism Properties of `toR28` & `gallierN` Bounds -/

theorem toR28_O_zero : toR28 O_zero = .zero := toR28Raw_nil

theorem toR28_O_one : toR28 O_one = ProtocolC.A2LifetimeRank28.ordOne := by
  unfold toR28 O_one mkOmegaPow O_zero mkOmegaPowRaw
  rw [toR28Raw_omegaPow, toR28Raw_nil]; rfl

theorem toR28_mkOmegaPow (x : NFOrd) :
    toR28 (mkOmegaPow x) = ProtocolC.A2LifetimeRank28.omegaPow (toR28 x) := by
  rcases x with ⟨xv, hxv⟩
  unfold toR28 mkOmegaPow ProtocolC.A2LifetimeRank28.omegaPow ProtocolC.A2LifetimeRank28.phi
  dsimp only
  cases xv with
  | nil =>
    simp only [mkOmegaPowRaw, toR28Raw_omegaPow, toR28Raw_nil]
  | cons t rest =>
    cases rest with
    | nil =>
      cases t with
      | omegaPow γ =>
        simp only [mkOmegaPowRaw, toR28Raw_omegaPow, toR28Raw_nil,
          ProtocolC.A2LifetimeRank28.ordCmp_refl]
        rfl
      | phi1 γ =>
        simp only [mkOmegaPowRaw, toR28Raw_phi1, toR28Raw_nil, r28_ordCmp_zero_one]
        rfl
    | cons u us =>
      cases t <;> cases u <;>
        simp [mkOmegaPowRaw, toR28Raw_omegaPow, toR28Raw_phi1, toR28Raw_nil]

theorem toR28_mkPhi1 (x : NFOrd) :
    toR28 (mkPhi1 x) = ProtocolC.A2LifetimeRank28.ordEps (toR28 x) := by
  rcases x with ⟨xv, hxv⟩
  unfold toR28 mkPhi1 ProtocolC.A2LifetimeRank28.ordEps ProtocolC.A2LifetimeRank28.phi
  dsimp only
  cases xv with
  | nil =>
    rw [toR28Raw_phi1, toR28Raw_nil]
  | cons t rest =>
    cases rest with
    | nil =>
      cases t with
      | omegaPow γ =>
        simp only [toR28Raw_phi1, toR28Raw_omegaPow, toR28Raw_nil, r28_ordCmp_one_zero]
        rfl
      | phi1 γ =>
        simp only [toR28Raw_phi1, toR28Raw_nil, ProtocolC.A2LifetimeRank28.ordCmp_refl]
        rfl
    | cons u us =>
      cases t <;> cases u <;>
        simp [toR28Raw_omegaPow, toR28Raw_phi1, toR28Raw_nil]

theorem toR28_maxOrd (x y : NFOrd) :
    toR28 (maxOrd x y) = ProtocolC.A2LifetimeRank28.ordMax (toR28 x) (toR28 y) := by
  unfold maxOrd ProtocolC.A2LifetimeRank28.ordMax toR28
  rw [toR28Raw_ordCmp x.hNF y.hNF]
  unfold ordLt rawLt
  by_cases h : cmpOrd x.val y.val = .lt
  · simp [h]
  · have hne : (cmpOrd x.val y.val == .lt) = false := beq_false_of_ne h
    simp [h, hne]

private theorem toR28Raw_insertTerm {t : PTerm} {l : RawOrd}
    (ht : isNFTerm t = true) (hl : isNF l = true) :
    toR28Raw (insertTerm t l) =
    ProtocolC.A2LifetimeRank28.ordNSum (toR28Term t) (toR28Raw l) := by
  induction l with
  | nil =>
    cases t <;> simp [insertTerm, toR28Raw_omegaPow, toR28Raw_phi1, toR28Raw_nil,
                      toR28Term, ProtocolC.A2LifetimeRank28.ordNSum]
  | cons u us ih =>
    have hinv := isNF_cons_inv hl
    have hcmp := toR28Term_ordCmp ht hinv.1
    have hswap := cmpTerm_swap t u
    simp only [insertTerm]
    cases hc : cmpTerm u t with
    | gt =>
      have htu : cmpTerm t u = .lt := by rw [hswap, hc]; rfl
      have hr28 : ProtocolC.A2LifetimeRank28.ordCmp (toR28Term t) (toR28Term u) = .lt := by
        rw [hcmp, htu]
      have hrec := ih hinv.2.1
      cases t <;> cases u <;>
        simp only [toR28Raw_omegaPow, toR28Raw_phi1, toR28Term,
                   ProtocolC.A2LifetimeRank28.ordNSum] at hr28 hrec ⊢ <;>
        simp [hr28, hrec]
    | lt =>
      have htu : cmpTerm t u = .gt := by rw [hswap, hc]; rfl
      have hr28 : ProtocolC.A2LifetimeRank28.ordCmp (toR28Term t) (toR28Term u) = .gt := by
        rw [hcmp, htu]
      cases t <;> cases u <;>
        simp only [toR28Raw_omegaPow, toR28Raw_phi1, toR28Term,
                   ProtocolC.A2LifetimeRank28.ordNSum] at hr28 ⊢ <;>
        simp [hr28]
    | eq =>
      have htu : cmpTerm t u = .eq := by rw [hswap, hc]; rfl
      have hr28 : ProtocolC.A2LifetimeRank28.ordCmp (toR28Term t) (toR28Term u) = .eq := by
        rw [hcmp, htu]
      cases t <;> cases u <;>
        simp only [toR28Raw_omegaPow, toR28Raw_phi1, toR28Term,
                   ProtocolC.A2LifetimeRank28.ordNSum] at hr28 ⊢ <;>
        simp [hr28]

private theorem gallierN_toR28Raw_cons (t : PTerm) (u : PTerm) (us : RawOrd) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28Raw (t :: u :: us)) =
    1 + ProtocolC.A2LifetimeRank28.gallierN (toR28Term t) +
        ProtocolC.A2LifetimeRank28.gallierN (toR28Raw (u :: us)) := by
  have hne1 : toR28Raw (t :: u :: us) ≠ .zero := by
    cases t with
    | omegaPow _ => rw [toR28Raw_omegaPow]; intro h; cases h
    | phi1 _ => rw [toR28Raw_phi1]; intro h; cases h
  have hne2 : toR28Raw (u :: us) ≠ .zero := by
    cases u with
    | omegaPow _ => rw [toR28Raw_omegaPow]; intro h; cases h
    | phi1 _ => rw [toR28Raw_phi1]; intro h; cases h
  rw [ProtocolC.A2LifetimeRank28.gallierN_eq_sumN _ hne1,
      ProtocolC.A2LifetimeRank28.gallierN_eq_sumN _ hne2]
  cases t <;> cases u <;>
    simp [toR28Raw_omegaPow, toR28Raw_phi1, toR28Term, ProtocolC.A2LifetimeRank28.gallierSumN,
          ProtocolC.A2LifetimeRank28.gallierN_principal]

private theorem gallierN_toR28Raw_mergeRaw_le (x y : RawOrd) (hx : isNF x = true) (hy : isNF y = true) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28Raw (mergeRaw x y)) ≤
    ProtocolC.A2LifetimeRank28.gallierN (toR28Raw x) +
    ProtocolC.A2LifetimeRank28.gallierN (toR28Raw y) + 1 := by
  induction x with
  | nil =>
    rw [mergeRaw, toR28Raw_nil, ProtocolC.A2LifetimeRank28.gallierN_zero]; omega
  | cons a as ih =>
    have hinv := isNF_cons_inv hx
    have hmy : isNF (mergeRaw as y) = true := mergeRaw_isNF hinv.2.1 hy
    have hins : toR28Raw (insertTerm a (mergeRaw as y)) =
        ProtocolC.A2LifetimeRank28.ordNSum (toR28Term a) (toR28Raw (mergeRaw as y)) :=
      toR28Raw_insertTerm hinv.1 hmy
    have h1 := ProtocolC.A2LifetimeRank28.gallierN_nsum_le (toR28Term a) (toR28Raw (mergeRaw as y))
    rw [← hins] at h1
    cases as with
    | nil =>
      rw [mergeRaw, toR28Raw_singleton]
      exact h1
    | cons b bs =>
      have h2 := ih hinv.2.1
      rw [mergeRaw]
      rw [gallierN_toR28Raw_cons a b bs]
      omega

theorem gallierN_toR28_nsum_le (x y : NFOrd) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28 (nsum x y)) ≤
    ProtocolC.A2LifetimeRank28.gallierN (toR28 x) +
    ProtocolC.A2LifetimeRank28.gallierN (toR28 y) + 1 :=
  gallierN_toR28Raw_mergeRaw_le x.val y.val x.hNF y.hNF

theorem gallierN_toR28_mkOmegaPow_le (x : NFOrd) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28 (mkOmegaPow x)) ≤
    ProtocolC.A2LifetimeRank28.gallierN (toR28 x) + 2 := by
  rw [toR28_mkOmegaPow]
  exact ProtocolC.A2LifetimeRank28.gallierN_omegaPow_le (toR28 x)

theorem gallierN_toR28_mkPhi1_le (x : NFOrd) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28 (mkPhi1 x)) ≤
    ProtocolC.A2LifetimeRank28.gallierN (toR28 x) + 4 := by
  rw [toR28_mkPhi1]
  exact ProtocolC.A2LifetimeRank28.gallierN_ordEps_le (toR28 x)

theorem gallierN_toR28_max_nsum_one_le (x y : NFOrd) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28 (nsum (maxOrd x y) O_one)) ≤
    max (ProtocolC.A2LifetimeRank28.gallierN (toR28 x))
        (ProtocolC.A2LifetimeRank28.gallierN (toR28 y)) + 4 := by
  have h1 := gallierN_toR28_nsum_le (maxOrd x y) O_one
  rw [toR28_O_one, ProtocolC.A2LifetimeRank28.gallierN_one] at h1
  unfold maxOrd at h1 ⊢
  by_cases hlt : ordLt x y
  · simp only [hlt, ↓reduceIte] at h1 ⊢; omega
  · simp only [hlt, ↓reduceIte] at h1 ⊢; omega

private theorem O_nat_val_eq (k : Nat) : (O_nat k).val = List.replicate k (.omegaPow []) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show mergeRaw (O_nat k).val [.omegaPow []] = .omegaPow [] :: List.replicate k (.omegaPow [])
    rw [ih]
    clear ih
    induction k with
    | zero => rfl
    | succ k ihk =>
      simp only [List.replicate, mergeRaw] at ihk ⊢
      rw [ihk]
      simp [insertTerm, cmpTerm_refl]

theorem toR28_O_nat (n : Nat) : toR28 (O_nat n) = ProtocolC.A2LifetimeRank28.ordNat n := by
  unfold toR28
  rw [O_nat_val_eq n]
  induction n with
  | zero => simp [List.replicate, toR28Raw_nil, ProtocolC.A2LifetimeRank28.ordNat]
  | succ k ih =>
    simp only [List.replicate, toR28Raw_omegaPow, toR28Raw_nil, ProtocolC.A2LifetimeRank28.ordNat, ih]

theorem toR28_O_omegaPowTimes_nat (e m : Nat) :
    toR28 (O_omegaPowTimes (O_nat e) m) = ProtocolC.A2LifetimeRank28.omegaPowMul e m := by
  have hmk : (mkOmegaPow (O_nat e)).val = [.omegaPow (O_nat e).val] := by
    unfold mkOmegaPow
    dsimp only
    rw [O_nat_val_eq e]
    cases e with
    | zero => rfl
    | succ k => cases k <;> rfl
  have hrep : ∀ k, (O_omegaPowTimes (O_nat e) k).val = List.replicate k (.omegaPow (O_nat e).val) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show mergeRaw (O_omegaPowTimes (O_nat e) k).val (mkOmegaPow (O_nat e)).val =
        .omegaPow (O_nat e).val :: List.replicate k (.omegaPow (O_nat e).val)
      rw [ih, hmk]
      clear ih
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [List.replicate, mergeRaw] at ihk ⊢
        rw [ihk]; simp [insertTerm, cmpTerm_refl]
  unfold toR28 ProtocolC.A2LifetimeRank28.omegaPowMul
  rw [hrep m]
  induction m with
  | zero => simp [List.replicate, toR28Raw_nil, ProtocolC.A2LifetimeRank28.repeatPrincipal]
  | succ k ih =>
    simp only [List.replicate, toR28Raw_omegaPow, ProtocolC.A2LifetimeRank28.repeatPrincipal]
    rw [ih]
    exact congrArg (fun a => ProtocolC.A2LifetimeRank28.Ord.cons .zero a _) (toR28_O_nat e)

theorem gallierN_toR28_O_nat_le (n : Nat) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28 (O_nat n)) ≤ 4 * n + 1 := by
  rw [toR28_O_nat]
  cases n with
  | zero => simp [ProtocolC.A2LifetimeRank28.ordNat, ProtocolC.A2LifetimeRank28.gallierN_zero]
  | succ k =>
    rw [ProtocolC.A2LifetimeRank28.gallierN_ordNat (k + 1) (by omega)]
    omega

theorem gallierN_toR28_omegaPowTimes_le (e m : Nat) (he : 1 ≤ e) (hm : 1 ≤ m) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28 (O_omegaPowTimes (O_nat e) m)) ≤ (4 * e + 2) * m := by
  rw [toR28_O_omegaPowTimes_nat, ProtocolC.A2LifetimeRank28.gallierN_omegaPowMul e m he hm]
  omega

theorem toR28_O_omega : toR28 (mkOmegaPow O_one) = ProtocolC.A2LifetimeRank28.ordOmega := by
  rw [toR28_mkOmegaPow, toR28_O_one]
  unfold ProtocolC.A2LifetimeRank28.omegaPow ProtocolC.A2LifetimeRank28.phi ProtocolC.A2LifetimeRank28.ordOne
    ProtocolC.A2LifetimeRank28.ordOmega
  simp [ProtocolC.A2LifetimeRank28.ordCmp_refl]
  rfl

theorem gallierN_toR28_omega_plus_le (c : Nat) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28 (nsum (mkOmegaPow O_one) (O_nat c))) ≤ 4 * c + 7 := by
  have h1 := gallierN_toR28_nsum_le (mkOmegaPow O_one) (O_nat c)
  rw [toR28_O_omega, ProtocolC.A2LifetimeRank28.gallierN_omega] at h1
  have h2 := gallierN_toR28_O_nat_le c
  omega

theorem r28_ordAdd_omega_strict_mono {x y : R28Ord}
    (hlt : ProtocolC.A2LifetimeRank28.ordLt x y) :
    ProtocolC.A2LifetimeRank28.ordLt
      (ProtocolC.A2LifetimeRank28.ordAdd ProtocolC.A2LifetimeRank28.ordOmega x)
      (ProtocolC.A2LifetimeRank28.ordAdd ProtocolC.A2LifetimeRank28.ordOmega y) := by
  cases x with
  | zero =>
    cases y with
    | zero => exact False.elim (ProtocolC.A2LifetimeRank28.ordLt_irrefl .zero hlt)
    | cons j b ry =>
      simp only [ProtocolC.A2LifetimeRank28.ordAdd, ProtocolC.A2LifetimeRank28.ordOmega,
                 ProtocolC.A2LifetimeRank28.ordAddAux]
      by_cases hcmp : ProtocolC.A2LifetimeRank28.ordCmp (.cons .zero ProtocolC.A2LifetimeRank28.ordOne .zero)
          (.cons j b .zero) = .lt
      · simp only [hcmp, beq_self_eq_true, ↓reduceIte]
        exact ProtocolC.A2LifetimeRank28.ordLt_of_head_lt hcmp
      · have hne : (ProtocolC.A2LifetimeRank28.ordCmp (.cons .zero ProtocolC.A2LifetimeRank28.ordOne .zero)
            (.cons j b .zero) == .lt) = false := beq_false_of_ne hcmp
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        unfold ProtocolC.A2LifetimeRank28.ordLt
        rw [r28_ordCmp_cons, ProtocolC.A2LifetimeRank28.ordCmp_refl, ProtocolC.A2LifetimeRank28.ordCmp_refl]
        simp [ProtocolC.A2LifetimeRank28.ordCmp]
  | cons i a rx =>
    cases y with
    | zero => unfold ProtocolC.A2LifetimeRank28.ordLt at hlt; simp [ProtocolC.A2LifetimeRank28.ordCmp] at hlt
    | cons j b ry =>
      have hp_le : ProtocolC.A2LifetimeRank28.ordLe (.cons i a .zero) (.cons j b .zero) := by
        cases hc : ProtocolC.A2LifetimeRank28.ordCmp (.cons i a .zero) (.cons j b .zero) with
        | lt => exact ProtocolC.A2LifetimeRank28.ordLe_of_lt hc
        | eq => rw [(ProtocolC.A2LifetimeRank28.ordCmp_eq_iff _ _).mp hc]; exact ProtocolC.A2LifetimeRank28.ordLe_refl _
        | gt =>
          have hgt : ProtocolC.A2LifetimeRank28.ordLt (.cons j b .zero) (.cons i a .zero) := by
            unfold ProtocolC.A2LifetimeRank28.ordLt
            rw [ProtocolC.A2LifetimeRank28.ordCmp_swap (.cons i a .zero), hc]; rfl
          exact False.elim (ProtocolC.A2LifetimeRank28.ordLt_asymm hlt
            (ProtocolC.A2LifetimeRank28.ordLt_of_head_lt hgt))
      simp only [ProtocolC.A2LifetimeRank28.ordAdd, ProtocolC.A2LifetimeRank28.ordOmega,
                 ProtocolC.A2LifetimeRank28.ordAddAux]
      by_cases h1 : ProtocolC.A2LifetimeRank28.ordCmp (.cons .zero ProtocolC.A2LifetimeRank28.ordOne .zero)
          (.cons i a .zero) = .lt
      · have h2 : ProtocolC.A2LifetimeRank28.ordCmp (.cons .zero ProtocolC.A2LifetimeRank28.ordOne .zero)
            (.cons j b .zero) = .lt :=
          ProtocolC.A2LifetimeRank28.ordLt_of_lt_of_le h1 hp_le
        simp [h1, h2, hlt]
      · have h1f : (ProtocolC.A2LifetimeRank28.ordCmp (.cons .zero ProtocolC.A2LifetimeRank28.ordOne .zero)
            (.cons i a .zero) == .lt) = false := beq_false_of_ne h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : ProtocolC.A2LifetimeRank28.ordCmp (.cons .zero ProtocolC.A2LifetimeRank28.ordOne .zero)
            (.cons j b .zero) = .lt
        · simp only [h2, beq_self_eq_true, ↓reduceIte]
          exact ProtocolC.A2LifetimeRank28.ordLt_of_head_lt h2
        · have h2f : (ProtocolC.A2LifetimeRank28.ordCmp (.cons .zero ProtocolC.A2LifetimeRank28.ordOne .zero)
              (.cons j b .zero) == .lt) = false := beq_false_of_ne h2
          simp only [h2f, Bool.false_eq_true, ↓reduceIte]
          unfold ProtocolC.A2LifetimeRank28.ordLt at hlt ⊢
          rw [r28_ordCmp_cons, ProtocolC.A2LifetimeRank28.ordCmp_refl, ProtocolC.A2LifetimeRank28.ordCmp_refl]
          exact hlt

theorem r28_ordNat_lt_ordAdd_omega (n : Nat) (x : R28Ord) :
    ProtocolC.A2LifetimeRank28.ordLt
      (ProtocolC.A2LifetimeRank28.ordNat n)
      (ProtocolC.A2LifetimeRank28.ordAdd ProtocolC.A2LifetimeRank28.ordOmega x) := by
  have h1 : ProtocolC.A2LifetimeRank28.ordLt (ProtocolC.A2LifetimeRank28.ordNat n)
      ProtocolC.A2LifetimeRank28.ordOmega := by
    cases n with
    | zero => simp [ProtocolC.A2LifetimeRank28.ordNat, ProtocolC.A2LifetimeRank28.ordOmega,
                    ProtocolC.A2LifetimeRank28.ordLt, ProtocolC.A2LifetimeRank28.ordCmp]
    | succ k =>
      apply ProtocolC.A2LifetimeRank28.ordLt_of_head_lt
      unfold ProtocolC.A2LifetimeRank28.ordLt
      rw [r28_ordCmp_cons, ProtocolC.A2LifetimeRank28.ordCmp_refl, r28_ordCmp_zero_one]
  exact ProtocolC.A2LifetimeRank28.ordLt_of_lt_of_le h1
    (ProtocolC.A2LifetimeRank28.ordLe_ordAdd_left ProtocolC.A2LifetimeRank28.ordOmega x)

theorem r28_ordNat_lt {a b : Nat} (h : a < b) :
    ProtocolC.A2LifetimeRank28.ordLt
      (ProtocolC.A2LifetimeRank28.ordNat a)
      (ProtocolC.A2LifetimeRank28.ordNat b) := by
  rw [← toR28_O_nat a, ← toR28_O_nat b]
  exact toR28_ordLt (nat_ord_lt h)

theorem r28_ordNat_isNormal (n : Nat) :
    ProtocolC.A2LifetimeRank28.IsNormal (ProtocolC.A2LifetimeRank28.ordNat n) := by
  rw [← toR28_O_nat n]
  exact toR28_isNormal (O_nat n)

/-! ## Section 2: Unshared Charge Functions & Bounded-Gap Fragment `BoundedGapC` -/

/-- Unshared numeric-term charge: `.num n` costs `n + 1`, every AST node costs `1`. -/
def chCTerm : CTerm → Nat
  | .num n => n + 1
  | .var _ => 1
  | .succ t => 1 + chCTerm t
  | .add a b => 1 + chCTerm a + chCTerm b
  | .mul a b => 1 + chCTerm a + chCTerm b

theorem chCTerm_pos (t : CTerm) : 1 ≤ chCTerm t := by
  cases t <;> simp [chCTerm] <;> omega

/-- Fundamental unshared-term evaluation bound: `evalTerm t + 1 ≤ 2 ^ chCTerm t`. -/
theorem evalTerm_succ_le_two_pow_chCTerm (t : CTerm) :
    evalTerm t + 1 ≤ 2 ^ chCTerm t := by
  induction t with
  | num n =>
    simp only [evalTerm, chCTerm]
    have hlt := lt_two_pow n
    rw [Nat.pow_succ 2 n]
    omega
  | var _ => simp [evalTerm, chCTerm]
  | succ t ih =>
    simp only [evalTerm, chCTerm]
    rw [Nat.add_comm 1 (chCTerm t), Nat.pow_succ 2 (chCTerm t)]
    omega
  | add a b iha ihb =>
    simp only [evalTerm, chCTerm]
    have h1 : evalTerm a + evalTerm b + 1 ≤ (evalTerm a + 1) * (evalTerm b + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have h2 : (evalTerm a + 1) * (evalTerm b + 1) ≤ 2 ^ chCTerm a * 2 ^ chCTerm b :=
      Nat.mul_le_mul iha ihb
    rw [← Nat.pow_add] at h2
    exact Nat.le_trans h1 (Nat.le_trans h2 (two_pow_mono (by omega)))
  | mul a b iha ihb =>
    simp only [evalTerm, chCTerm]
    have h1 : evalTerm a * evalTerm b + 1 ≤ (evalTerm a + 1) * (evalTerm b + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have h2 : (evalTerm a + 1) * (evalTerm b + 1) ≤ 2 ^ chCTerm a * 2 ^ chCTerm b :=
      Nat.mul_le_mul iha ihb
    rw [← Nat.pow_add] at h2
    exact Nat.le_trans h1 (Nat.le_trans h2 (two_pow_mono (by omega)))

theorem chCTerm_substTerm_le (x k : Nat) (t : CTerm) :
    chCTerm (substTerm x k t) ≤ chCTerm t * (k + 1) := by
  induction t with
  | num n =>
    simp only [substTerm, chCTerm]
    exact Nat.le_mul_of_pos_right _ (by omega)
  | var y =>
    simp only [substTerm, chCTerm]
    split <;> simp [chCTerm] <;> omega
  | succ t ih =>
    simp only [substTerm, chCTerm]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | add a b iha ihb | mul a b iha ihb =>
    simp only [substTerm, chCTerm]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

/- Unshared formula charge `chCForm` (including numeral values) and
   numeral-invariant structural rank-size `rkSizeC` (ignoring numeral values). -/
mutual
  def chSetRef : SetRef → Nat
    | .var _ => 1
    | .pred _ φ => 1 + chCForm φ

  def chCForm : CForm → Nat
    | .eq s t => 1 + chCTerm s + chCTerm t
    | .neq s t => 1 + chCTerm s + chCTerm t
    | .mem t r => 1 + chCTerm t + chSetRef r
    | .nmem t r => 1 + chCTerm t + chSetRef r
    | .conj a b => 1 + chCForm a + chCForm b
    | .disj a b => 1 + chCForm a + chCForm b
    | .allNum _ f => 1 + chCForm f
    | .exNum _ f => 1 + chCForm f
    | .allSet _ f => 1 + chCForm f
    | .exSet _ f => 1 + chCForm f
end

mutual
  def rkSizeRef : SetRef → Nat
    | .var _ => 1
    | .pred _ φ => 1 + rkSizeC φ

  def rkSizeC : CForm → Nat
    | .eq _ _ => 1
    | .neq _ _ => 1
    | .mem _ r => 1 + rkSizeRef r
    | .nmem _ r => 1 + rkSizeRef r
    | .conj a b => 1 + rkSizeC a + rkSizeC b
    | .disj a b => 1 + rkSizeC a + rkSizeC b
    | .allNum _ f => 1 + rkSizeC f
    | .exNum _ f => 1 + rkSizeC f
    | .allSet _ f => 1 + rkSizeC f
    | .exSet _ f => 1 + rkSizeC f
end

/-- Index charge: `num k` costs `k + 1`, `pred j φ` costs `1 + rkSizeC φ`, tags cost `1`. -/
def chIdx : Idx → Nat
  | .unit => 1
  | .bit _ => 1
  | .num k => k + 1
  | .pred _ φ => 1 + rkSizeC φ

theorem chIdx_pos (ξ : Idx) : 1 ≤ chIdx ξ := by
  cases ξ <;> simp [chIdx] <;> omega

theorem rkSizeRef_pos (r : SetRef) : 1 ≤ rkSizeRef r := by
  cases r <;> simp [rkSizeRef] <;> omega

theorem rkSizeC_pos (f : CForm) : 1 ≤ rkSizeC f := by
  cases f <;> simp [rkSizeC] <;> omega

theorem chCForm_pos (f : CForm) : 1 ≤ chCForm f := by
  cases f <;> simp [chCForm] <;> omega

theorem chCForm_negC (f : CForm) : chCForm (negC f) = chCForm f := by
  match f with
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .conj a b => simp only [negC, chCForm, chCForm_negC a, chCForm_negC b]
  | .disj a b => simp only [negC, chCForm, chCForm_negC a, chCForm_negC b]
  | .allNum _ a => simp only [negC, chCForm, chCForm_negC a]
  | .exNum _ a => simp only [negC, chCForm, chCForm_negC a]
  | .allSet _ a => simp only [negC, chCForm, chCForm_negC a]
  | .exSet _ a => simp only [negC, chCForm, chCForm_negC a]

theorem rkSizeC_negC (f : CForm) : rkSizeC (negC f) = rkSizeC f := by
  match f with
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .conj a b => simp only [negC, rkSizeC, rkSizeC_negC a, rkSizeC_negC b]
  | .disj a b => simp only [negC, rkSizeC, rkSizeC_negC a, rkSizeC_negC b]
  | .allNum _ a => simp only [negC, rkSizeC, rkSizeC_negC a]
  | .exNum _ a => simp only [negC, rkSizeC, rkSizeC_negC a]
  | .allSet _ a => simp only [negC, rkSizeC, rkSizeC_negC a]
  | .exSet _ a => simp only [negC, rkSizeC, rkSizeC_negC a]

mutual
  theorem refRank_le_rkSizeRef : ∀ r : SetRef, refRank r ≤ rkSizeRef r
    | .var _ => by simp [refRank, rkSizeRef]
    | .pred _ φ => by
      simp only [refRank, rkSizeRef]
      have := arRank_le_rkSizeC φ
      omega

  theorem arRank_le_rkSizeC : ∀ f : CForm, arRank f ≤ rkSizeC f
    | .eq _ _ | .neq _ _ => by simp [arRank, rkSizeC]
    | .mem _ r | .nmem _ r => by
      simp only [arRank, rkSizeC]
      have := refRank_le_rkSizeRef r
      omega
    | .conj a b | .disj a b => by
      simp only [arRank, rkSizeC]
      have := arRank_le_rkSizeC a
      have := arRank_le_rkSizeC b
      omega
    | .allNum _ f | .exNum _ f => by
      simp only [arRank, rkSizeC]
      have := arRank_le_rkSizeC f
      omega
    | .allSet _ f | .exSet _ f => by
      simp only [arRank, rkSizeC]
      have := arRank_le_rkSizeC f
      omega
end

theorem rkSizeC_substNumC (x k : Nat) : ∀ f : CForm,
    rkSizeC (substNumC x k f) = rkSizeC f
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .conj a b | .disj a b => by
    simp only [substNumC, rkSizeC, rkSizeC_substNumC x k a, rkSizeC_substNumC x k b]
  | .allNum y f | .exNum y f => by
    simp only [substNumC]
    split
    · rfl
    · simp only [rkSizeC, rkSizeC_substNumC x k f]
  | .allSet _ f | .exSet _ f => by
    simp only [substNumC, rkSizeC, rkSizeC_substNumC x k f]

theorem rkSizeC_substSetC_le (X : Nat) (P : SetRef) : ∀ f : CForm,
    rkSizeC (substSetC X P f) ≤ rkSizeC f * rkSizeRef P
  | .eq _ _ | .neq _ _ => by
    simp only [substSetC, rkSizeC]
    exact Nat.le_mul_of_pos_right 1 (rkSizeRef_pos P)
  | .mem _ r | .nmem _ r => by
    have hp := rkSizeRef_pos P
    cases r with
    | var Y =>
      simp only [substSetC, rkSizeC, rkSizeRef]
      split
      · rw [Nat.add_mul, Nat.one_mul]; omega
      · simp only [rkSizeRef]; rw [Nat.add_mul, Nat.one_mul]; omega
    | pred j φ =>
      simp only [substSetC, rkSizeC]
      exact Nat.le_mul_of_pos_right _ hp
  | .conj a b | .disj a b => by
    simp only [substSetC, rkSizeC]
    have ha := rkSizeC_substSetC_le X P a
    have hb := rkSizeC_substSetC_le X P b
    have hp := rkSizeRef_pos P
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  | .allNum _ f | .exNum _ f => by
    simp only [substSetC, rkSizeC]
    have hf := rkSizeC_substSetC_le X P f
    have hp := rkSizeRef_pos P
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | .allSet Y f | .exSet Y f => by
    simp only [substSetC]
    have hp := rkSizeRef_pos P
    split
    · exact Nat.le_mul_of_pos_right _ hp
    · simp only [rkSizeC]
      have hf := rkSizeC_substSetC_le X P f
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem rkSizeC_compC_le (A : CForm) (ξ : Idx) :
    rkSizeC (compC A ξ) ≤ rkSizeC A * chIdx ξ := by
  cases A with
  | eq _ _ | neq _ _ =>
    simp only [compC]; exact Nat.le_mul_of_pos_right _ (chIdx_pos ξ)
  | mem t r | nmem t r =>
    cases r with
    | var _ => simp only [compC]; exact Nat.le_mul_of_pos_right _ (chIdx_pos ξ)
    | pred j φ =>
      simp only [compC, rkSizeC_negC, rkSizeC_substNumC, rkSizeC, rkSizeRef]
      have hpos := chIdx_pos ξ
      have h1 : rkSizeC φ ≤ 1 + (1 + rkSizeC φ) := by omega
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hpos)
  | conj a b | disj a b =>
    cases ξ with
    | bit fl =>
      cases fl <;> simp only [compC, chIdx, rkSizeC] <;> omega
    | _ => simp only [compC]; exact Nat.le_mul_of_pos_right _ (chIdx_pos _)
  | allNum x f | exNum x f =>
    cases ξ with
    | num k =>
      simp only [compC, chIdx, rkSizeC]
      rw [rkSizeC_substNumC]
      have := Nat.le_mul_of_pos_right (1 + rkSizeC f) (by omega : 0 < k + 1)
      omega
    | _ => simp only [compC]; exact Nat.le_mul_of_pos_right _ (chIdx_pos _)
  | allSet X f | exSet X f =>
    cases ξ with
    | pred j φ =>
      simp only [compC, chIdx, rkSizeC]
      have h := rkSizeC_substSetC_le X (.pred j φ) f
      simp only [rkSizeRef] at h
      rw [Nat.add_mul, Nat.one_mul]
      omega
    | _ => simp only [compC]; exact Nat.le_mul_of_pos_right _ (chIdx_pos _)

theorem chCForm_substNumC_le (x k : Nat) : ∀ f : CForm,
    chCForm (substNumC x k f) ≤ chCForm f * (k + 1)
  | .eq s t | .neq s t => by
    simp only [substNumC, chCForm]
    have hs := chCTerm_substTerm_le x k s
    have ht := chCTerm_substTerm_le x k t
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .mem t r | .nmem t r => by
    simp only [substNumC, chCForm]
    have ht := chCTerm_substTerm_le x k t
    have hr : chSetRef r ≤ chSetRef r * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .conj a b | .disj a b => by
    simp only [substNumC, chCForm]
    have ha := chCForm_substNumC_le x k a
    have hb := chCForm_substNumC_le x k b
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .allNum y f | .exNum y f => by
    simp only [substNumC]
    split
    · exact Nat.le_mul_of_pos_right _ (by omega)
    · simp only [chCForm]
      have hf := chCForm_substNumC_le x k f
      rw [Nat.add_mul, Nat.one_mul]; omega
  | .allSet _ f | .exSet _ f => by
    simp only [substNumC, chCForm]
    have hf := chCForm_substNumC_le x k f
    rw [Nat.add_mul, Nat.one_mul]; omega

/-! ### Bounded-Gap Fragment `BoundedGapC` on `exists_u_I_form` -/

/-- Check if variable `x` occurs in `t : CTerm`. -/
def ctermHasVar (x : Nat) : CTerm → Bool
  | .num _ => false
  | .var y => y == x
  | .succ t => ctermHasVar x t
  | .add a b => ctermHasVar x a || ctermHasVar x b
  | .mul a b => ctermHasVar x a || ctermHasVar x b

theorem ctermHasVar_substTerm_false {x y k : Nat} {t : CTerm}
    (h : ctermHasVar x t = false) :
    ctermHasVar x (substTerm y k t) = false := by
  induction t with
  | num _ => rfl
  | var z =>
    simp only [ctermHasVar] at h
    simp only [substTerm]
    split
    · rfl
    · exact h
  | succ _ ih => exact ih h
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
    simp only [ctermHasVar, Bool.or_eq_false_iff] at h
    simp only [substTerm, ctermHasVar, ih1 h.1, ih2 h.2, Bool.or_self]

theorem substTerm_of_ctermHasVar_false {x k : Nat} {t : CTerm}
    (h : ctermHasVar x t = false) :
    substTerm x k t = t := by
  induction t with
  | num _ => rfl
  | var z =>
    simp only [ctermHasVar] at h
    simp only [substTerm, h, Bool.false_eq_true, ↓reduceIte]
  | succ _ ih => exact congrArg CTerm.succ (ih h)
  | add _ _ ih1 ih2 =>
    simp only [ctermHasVar, Bool.or_eq_false_iff] at h
    rw [substTerm, ih1 h.1, ih2 h.2]
  | mul _ _ ih1 ih2 =>
    simp only [ctermHasVar, Bool.or_eq_false_iff] at h
    rw [substTerm, ih1 h.1, ih2 h.2]

/-- **Bounded-Gap Fragment `BoundedGapC`**:
    Purely structural arithmetic fragment closed under `substNumC` and `compC`, in which
    every universal quantifier is either an explicit lowered inequality `∀ g (a + (g + 1) ≠ b)`
    or a bounded universal quantifier `∀ v ((∀ g (v + (g + 1) ≠ lim)) ∨ body)` (`v, g` fresh in `lim`). -/
def BoundedGapC : CForm → Prop
  | .eq _ _ => True
  | .neq _ _ => True
  | .conj a b => BoundedGapC a ∧ BoundedGapC b
  | .disj a b => BoundedGapC a ∧ BoundedGapC b
  | .exNum _ f => BoundedGapC f
  | .allNum g (.neq (.add a (.succ (.var g'))) b) =>
      g = g' ∧ ctermHasVar g a = false ∧ ctermHasVar g b = false
  | .allNum v (.disj (.allNum g (.neq (.add (.var v') (.succ (.var g'))) lim)) body) =>
      v = v' ∧ g = g' ∧ g ≠ v ∧ ctermHasVar v lim = false ∧ ctermHasVar g lim = false ∧
      BoundedGapC body
  | _ => False

theorem boundedGap_substNumC {f : CForm} (y k : Nat) (h : BoundedGapC f) :
    BoundedGapC (substNumC y k f) := by
  match f with
  | .eq _ _ | .neq _ _ => trivial
  | .conj a b =>
    exact ⟨boundedGap_substNumC y k h.1, boundedGap_substNumC y k h.2⟩
  | .disj a b =>
    exact ⟨boundedGap_substNumC y k h.1, boundedGap_substNumC y k h.2⟩
  | .exNum x body =>
    simp only [substNumC]
    by_cases hxy : x = y
    · subst hxy; simp only [beq_self_eq_true, ↓reduceIte]; exact h
    · have hne : (x == y) = false := beq_false_of_ne hxy
      simp only [hne, Bool.false_eq_true, ↓reduceIte, BoundedGapC]
      exact boundedGap_substNumC y k h
  | .allNum g (.neq (.add a (.succ (.var g'))) b) =>
    rcases h with ⟨rfl, ha, hb⟩
    simp only [substNumC]
    by_cases hgy : g = y
    · subst hgy; simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨rfl, ha, hb⟩
    · have hne : (g == y) = false := beq_false_of_ne hgy
      simp only [hne, Bool.false_eq_true, ↓reduceIte, substTerm, BoundedGapC]
      exact ⟨trivial, ctermHasVar_substTerm_false ha, ctermHasVar_substTerm_false hb⟩
  | .allNum v (.disj (.allNum g (.neq (.add (.var v') (.succ (.var g'))) lim)) body) =>
    rcases h with ⟨rfl, rfl, hgv, hvlim, hglim, hbody⟩
    simp only [substNumC]
    by_cases hvy : v = y
    · subst hvy; simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨rfl, rfl, hgv, hvlim, hglim, hbody⟩
    · have hvyf : (v == y) = false := beq_false_of_ne hvy
      simp only [hvyf, Bool.false_eq_true, ↓reduceIte]
      by_cases hgy : g = y
      · subst hgy
        simp only [beq_self_eq_true, ↓reduceIte, BoundedGapC]
        exact ⟨trivial, trivial, hgv, hvlim, hglim, boundedGap_substNumC g k hbody⟩
      · have hgyf : (g == y) = false := beq_false_of_ne hgy
        simp only [hgyf, Bool.false_eq_true, ↓reduceIte, substTerm, hvyf, BoundedGapC]
        exact ⟨trivial, trivial, hgv, ctermHasVar_substTerm_false hvlim,
               ctermHasVar_substTerm_false hglim, boundedGap_substNumC y k hbody⟩
  | .mem _ _ | .nmem _ _ | .allSet _ _ | .exSet _ _ => exact False.elim h
  | .allNum _ (.eq _ _) | .allNum _ (.mem _ _) | .allNum _ (.nmem _ _)
  | .allNum _ (.conj _ _) | .allNum _ (.allNum _ _) | .allNum _ (.exNum _ _)
  | .allNum _ (.allSet _ _) | .allNum _ (.exSet _ _) => exact False.elim h
  | .allNum _ (.neq (.num _) _) | .allNum _ (.neq (.var _) _)
  | .allNum _ (.neq (.succ _) _) | .allNum _ (.neq (.mul _ _) _) => exact False.elim h
  | .allNum _ (.neq (.add _ (.num _)) _) | .allNum _ (.neq (.add _ (.var _)) _)
  | .allNum _ (.neq (.add _ (.add _ _)) _) | .allNum _ (.neq (.add _ (.mul _ _)) _) => exact False.elim h
  | .allNum _ (.neq (.add _ (.succ (.num _))) _) | .allNum _ (.neq (.add _ (.succ (.succ _))) _)
  | .allNum _ (.neq (.add _ (.succ (.add _ _))) _) | .allNum _ (.neq (.add _ (.succ (.mul _ _))) _) =>
      exact False.elim h
  | .allNum _ (.disj (.eq _ _) _) | .allNum _ (.disj (.neq _ _) _)
  | .allNum _ (.disj (.mem _ _) _) | .allNum _ (.disj (.nmem _ _) _)
  | .allNum _ (.disj (.conj _ _) _) | .allNum _ (.disj (.disj _ _) _)
  | .allNum _ (.disj (.exNum _ _) _) | .allNum _ (.disj (.allSet _ _) _)
  | .allNum _ (.disj (.exSet _ _) _) => exact False.elim h
  | .allNum _ (.disj (.allNum _ (.eq _ _)) _) | .allNum _ (.disj (.allNum _ (.mem _ _)) _)
  | .allNum _ (.disj (.allNum _ (.nmem _ _)) _) | .allNum _ (.disj (.allNum _ (.conj _ _)) _)
  | .allNum _ (.disj (.allNum _ (.disj _ _)) _) | .allNum _ (.disj (.allNum _ (.allNum _ _)) _)
  | .allNum _ (.disj (.allNum _ (.exNum _ _)) _) | .allNum _ (.disj (.allNum _ (.allSet _ _)) _)
  | .allNum _ (.disj (.allNum _ (.exSet _ _)) _) => exact False.elim h
  | .allNum _ (.disj (.allNum _ (.neq (.num _) _)) _) | .allNum _ (.disj (.allNum _ (.neq (.var _) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.succ _) _)) _) | .allNum _ (.disj (.allNum _ (.neq (.mul _ _) _)) _) =>
      exact False.elim h
  | .allNum _ (.disj (.allNum _ (.neq (.add (.num _) _) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.succ _) _) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.add _ _) _) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.mul _ _) _) _)) _) => exact False.elim h
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.num _)) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.var _)) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.add _ _)) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.mul _ _)) _)) _) => exact False.elim h
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.succ (.num _))) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.succ (.succ _))) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.succ (.add _ _))) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.succ (.mul _ _))) _)) _) => exact False.elim h

/-- `BoundedGapC` is preserved by `compC` on EVERY well-typed index `ξ`. -/
theorem boundedGap_compC {A : CForm} {ξ : Idx} (h : BoundedGapC A) (hWT : WellTypedIdx A ξ) :
    BoundedGapC (compC A ξ) := by
  match A with
  | .eq _ _ | .neq _ _ => cases ξ <;> cases hWT
  | .conj a b | .disj a b =>
    cases ξ with
    | bit fl => cases fl; exact h.1; exact h.2
    | _ => cases hWT
  | .exNum x body =>
    cases ξ with
    | num k => exact boundedGap_substNumC x k h
    | _ => cases hWT
  | .allNum g (.neq (.add a (.succ (.var g'))) b) =>
    cases ξ with
    | num k => trivial
    | _ => cases hWT
  | .allNum v (.disj (.allNum g (.neq (.add (.var v') (.succ (.var g'))) lim)) body) =>
    rcases h with ⟨rfl, rfl, hgv, hvlim, hglim, hbody⟩
    cases ξ with
    | num k =>
      have hgvf : (g == v) = false := beq_false_of_ne hgv
      simp only [compC, substNumC, hgvf, Bool.false_eq_true, ↓reduceIte, substTerm,
                 beq_self_eq_true, substTerm_of_ctermHasVar_false hvlim]
      exact ⟨⟨rfl, rfl, hglim⟩, boundedGap_substNumC v k hbody⟩
    | _ => cases hWT
  | .mem _ _ | .nmem _ _ | .allSet _ _ | .exSet _ _ => exact False.elim h
  | .allNum _ (.eq _ _) | .allNum _ (.mem _ _) | .allNum _ (.nmem _ _)
  | .allNum _ (.conj _ _) | .allNum _ (.allNum _ _) | .allNum _ (.exNum _ _)
  | .allNum _ (.allSet _ _) | .allNum _ (.exSet _ _) => exact False.elim h
  | .allNum _ (.neq (.num _) _) | .allNum _ (.neq (.var _) _)
  | .allNum _ (.neq (.succ _) _) | .allNum _ (.neq (.mul _ _) _) => exact False.elim h
  | .allNum _ (.neq (.add _ (.num _)) _) | .allNum _ (.neq (.add _ (.var _)) _)
  | .allNum _ (.neq (.add _ (.add _ _)) _) | .allNum _ (.neq (.add _ (.mul _ _)) _) => exact False.elim h
  | .allNum _ (.neq (.add _ (.succ (.num _))) _) | .allNum _ (.neq (.add _ (.succ (.succ _))) _)
  | .allNum _ (.neq (.add _ (.succ (.add _ _))) _) | .allNum _ (.neq (.add _ (.succ (.mul _ _))) _) =>
      exact False.elim h
  | .allNum _ (.disj (.eq _ _) _) | .allNum _ (.disj (.neq _ _) _)
  | .allNum _ (.disj (.mem _ _) _) | .allNum _ (.disj (.nmem _ _) _)
  | .allNum _ (.disj (.conj _ _) _) | .allNum _ (.disj (.disj _ _) _)
  | .allNum _ (.disj (.exNum _ _) _) | .allNum _ (.disj (.allSet _ _) _)
  | .allNum _ (.disj (.exSet _ _) _) => exact False.elim h
  | .allNum _ (.disj (.allNum _ (.eq _ _)) _) | .allNum _ (.disj (.allNum _ (.mem _ _)) _)
  | .allNum _ (.disj (.allNum _ (.nmem _ _)) _) | .allNum _ (.disj (.allNum _ (.conj _ _)) _)
  | .allNum _ (.disj (.allNum _ (.disj _ _)) _) | .allNum _ (.disj (.allNum _ (.allNum _ _)) _)
  | .allNum _ (.disj (.allNum _ (.exNum _ _)) _) | .allNum _ (.disj (.allNum _ (.allSet _ _)) _)
  | .allNum _ (.disj (.allNum _ (.exSet _ _)) _) => exact False.elim h
  | .allNum _ (.disj (.allNum _ (.neq (.num _) _)) _) | .allNum _ (.disj (.allNum _ (.neq (.var _) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.succ _) _)) _) | .allNum _ (.disj (.allNum _ (.neq (.mul _ _) _)) _) =>
      exact False.elim h
  | .allNum _ (.disj (.allNum _ (.neq (.add (.num _) _) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.succ _) _) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.add _ _) _) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.mul _ _) _) _)) _) => exact False.elim h
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.num _)) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.var _)) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.add _ _)) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.mul _ _)) _)) _) => exact False.elim h
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.succ (.num _))) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.succ (.succ _))) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.succ (.add _ _))) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.succ (.mul _ _))) _)) _) => exact False.elim h

/-- **Bounded False-Premise Selection (`exists_bounded_false_premise`)**:
    For ANY false conjunctive formula `A` in `BoundedGapC`, there exists a well-typed
    false component `ξ` whose charge is bounded explicitly by `2 ^ chCForm A`! -/
theorem exists_bounded_false_premise {A : CForm}
    (hBG : BoundedGapC A) (hC2 : isConj2 A = true) (hFalse : ¬ holds A) :
    ∃ ξ : Idx, WellTypedIdx A ξ ∧ ¬ holds (compC A ξ) ∧ chIdx ξ ≤ 2 ^ chCForm A := by
  match A with
  | .conj a b =>
    unfold holds at hFalse
    have hpow : 1 ≤ 2 ^ chCForm (.conj a b) := two_pow_pos _
    cases Classical.em (holds a) with
    | inl ha => exact ⟨.bit true, trivial, fun hb => hFalse ⟨ha, hb⟩, hpow⟩
    | inr hna => exact ⟨.bit false, trivial, hna, hpow⟩
  | .allNum g (.neq (.add a (.succ (.var g'))) b) =>
    rcases hBG with ⟨rfl, ha, hb⟩
    unfold holds at hFalse
    have hex : ∃ k : Nat, ¬ holds (substNumC g k (.neq (.add a (.succ (.var g))) b)) := by
      apply Classical.byContradiction
      intro hnex
      apply hFalse
      intro k
      exact Classical.byContradiction (fun hnk => hnex ⟨k, hnk⟩)
    obtain ⟨k, hnk⟩ := hex
    refine ⟨.num k, trivial, hnk, ?_⟩
    have hEq : evalTerm a + (k + 1) = evalTerm b := by
      simp only [substNumC, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_ctermHasVar_false ha, substTerm_of_ctermHasVar_false hb] at hnk
      unfold holds at hnk
      simp only [evalTerm] at hnk
      exact Classical.byContradiction hnk
    have hkb : k + 1 ≤ evalTerm b + 1 := by omega
    have hpow := evalTerm_succ_le_two_pow_chCTerm b
    have hch : chCTerm b ≤ chCForm (.allNum g (.neq (.add a (.succ (.var g))) b)) := by
      simp [chCForm]; omega
    exact Nat.le_trans hkb (Nat.le_trans hpow (two_pow_mono hch))
  | .allNum v (.disj (.allNum g (.neq (.add (.var v') (.succ (.var g'))) lim)) body) =>
    rcases hBG with ⟨rfl, rfl, hgv, hvlim, hglim, _⟩
    unfold holds at hFalse
    have hex : ∃ k : Nat, ¬ holds (substNumC v k (.disj (.allNum g (.neq (.add (.var v) (.succ (.var g))) lim)) body)) := by
      apply Classical.byContradiction
      intro hnex
      apply hFalse
      intro k
      exact Classical.byContradiction (fun hnk => hnex ⟨k, hnk⟩)
    obtain ⟨k, hnk⟩ := hex
    refine ⟨.num k, trivial, hnk, ?_⟩
    have hgvf : (g == v) = false := beq_false_of_ne hgv
    have hnk' := hnk
    simp only [substNumC, hgvf, Bool.false_eq_true, ↓reduceIte, substTerm, beq_self_eq_true,
      substTerm_of_ctermHasVar_false hvlim] at hnk'
    unfold holds at hnk'
    have hnotLeft : ¬ ∀ j : Nat, holds (substNumC g j (.neq (.add (.num k) (.succ (.var g))) lim)) := by
      intro hL
      apply hnk'
      left
      unfold holds
      exact hL
    have hexj : ∃ j : Nat, ¬ holds (substNumC g j (.neq (.add (.num k) (.succ (.var g))) lim)) := by
      apply Classical.byContradiction
      intro hnex
      apply hnotLeft
      intro j
      exact Classical.byContradiction (fun hnj => hnex ⟨j, hnj⟩)
    obtain ⟨j, hnj⟩ := hexj
    have hEq : k + (j + 1) = evalTerm lim := by
      simp only [substNumC, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_ctermHasVar_false hglim] at hnj
      unfold holds at hnj
      simp only [evalTerm] at hnj
      exact Classical.byContradiction hnj
    have hkl : k + 1 ≤ evalTerm lim + 1 := by omega
    have hpow := evalTerm_succ_le_two_pow_chCTerm lim
    have hch : chCTerm lim ≤
        chCForm (.allNum v (.disj (.allNum g (.neq (.add (.var v) (.succ (.var g))) lim)) body)) := by
      simp [chCForm]; omega
    exact Nat.le_trans hkl (Nat.le_trans hpow (two_pow_mono hch))
  | .eq _ _ | .neq _ _ | .disj _ _ | .exNum _ _ | .nmem _ _ | .exSet _ _ =>
    simp [isConj2] at hC2
  | .mem _ _ | .allSet _ _ => exact False.elim hBG
  | .allNum _ (.eq _ _) | .allNum _ (.mem _ _) | .allNum _ (.nmem _ _)
  | .allNum _ (.conj _ _) | .allNum _ (.allNum _ _) | .allNum _ (.exNum _ _)
  | .allNum _ (.allSet _ _) | .allNum _ (.exSet _ _) => exact False.elim hBG
  | .allNum _ (.neq (.num _) _) | .allNum _ (.neq (.var _) _)
  | .allNum _ (.neq (.succ _) _) | .allNum _ (.neq (.mul _ _) _) => exact False.elim hBG
  | .allNum _ (.neq (.add _ (.num _)) _) | .allNum _ (.neq (.add _ (.var _)) _)
  | .allNum _ (.neq (.add _ (.add _ _)) _) | .allNum _ (.neq (.add _ (.mul _ _)) _) => exact False.elim hBG
  | .allNum _ (.neq (.add _ (.succ (.num _))) _) | .allNum _ (.neq (.add _ (.succ (.succ _))) _)
  | .allNum _ (.neq (.add _ (.succ (.add _ _))) _) | .allNum _ (.neq (.add _ (.succ (.mul _ _))) _) =>
      exact False.elim hBG
  | .allNum _ (.disj (.eq _ _) _) | .allNum _ (.disj (.neq _ _) _)
  | .allNum _ (.disj (.mem _ _) _) | .allNum _ (.disj (.nmem _ _) _)
  | .allNum _ (.disj (.conj _ _) _) | .allNum _ (.disj (.disj _ _) _)
  | .allNum _ (.disj (.exNum _ _) _) | .allNum _ (.disj (.allSet _ _) _)
  | .allNum _ (.disj (.exSet _ _) _) => exact False.elim hBG
  | .allNum _ (.disj (.allNum _ (.eq _ _)) _) | .allNum _ (.disj (.allNum _ (.mem _ _)) _)
  | .allNum _ (.disj (.allNum _ (.nmem _ _)) _) | .allNum _ (.disj (.allNum _ (.conj _ _)) _)
  | .allNum _ (.disj (.allNum _ (.disj _ _)) _) | .allNum _ (.disj (.allNum _ (.allNum _ _)) _)
  | .allNum _ (.disj (.allNum _ (.exNum _ _)) _) | .allNum _ (.disj (.allNum _ (.allSet _ _)) _)
  | .allNum _ (.disj (.allNum _ (.exSet _ _)) _) => exact False.elim hBG
  | .allNum _ (.disj (.allNum _ (.neq (.num _) _)) _) | .allNum _ (.disj (.allNum _ (.neq (.var _) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.succ _) _)) _) | .allNum _ (.disj (.allNum _ (.neq (.mul _ _) _)) _) =>
      exact False.elim hBG
  | .allNum _ (.disj (.allNum _ (.neq (.add (.num _) _) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.succ _) _) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.add _ _) _) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.mul _ _) _) _)) _) => exact False.elim hBG
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.num _)) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.var _)) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.add _ _)) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.mul _ _)) _)) _) => exact False.elim hBG
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.succ (.num _))) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.succ (.succ _))) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.succ (.add _ _))) _)) _)
  | .allNum _ (.disj (.allNum _ (.neq (.add (.var _) (.succ (.mul _ _))) _)) _) => exact False.elim hBG

/-- `BoundedGapC` formulas have charge bounded under `compC` by `chCForm A * chIdx ξ`. -/
theorem chCForm_compC_boundedGap {A : CForm} {ξ : Idx}
    (hBG : BoundedGapC A) (hWT : WellTypedIdx A ξ) :
    chCForm (compC A ξ) ≤ chCForm A * chIdx ξ := by
  cases A with
  | eq _ _ | neq _ _ => cases ξ <;> cases hWT
  | mem _ _ | nmem _ _ | allSet _ _ | exSet _ _ => exact False.elim hBG
  | conj a b | disj a b =>
    cases ξ with
    | bit fl => cases fl <;> simp [compC, chIdx, chCForm] <;> omega
    | _ => cases hWT
  | allNum x f | exNum x f =>
    cases ξ with
    | num k =>
      simp only [compC, chIdx, chCForm]
      have h := chCForm_substNumC_le x k f
      rw [Nat.add_mul, Nat.one_mul]
      omega
    | _ => cases hWT

/-- Syntactic bounded-`∀` check on `<`-language `LtForm`. -/
def isBoundedLt : ProtocolC.TargetCalculus.LtForm → Bool
  | .eq _ _ => true
  | .lt _ _ => true
  | .neg (.eq _ _) => true
  | .and a b => isBoundedLt a && isBoundedLt b
  | .or a b => isBoundedLt a && isBoundedLt b
  | .ex _ f => isBoundedLt f
  | .all v (.or (.neg (.lt (.var v') lim)) body) =>
      (v == v') && !(v ∈ ProtocolC.TargetCalculus.termVars lim) && isBoundedLt body
  | _ => false

theorem ctermHasVar_termToCTerm (x : Nat) (t : TC_Term) :
    ctermHasVar x (termToCTerm t) = decide (x ∈ ProtocolC.TargetCalculus.termVars t) := by
  induction t with
  | zero => rfl
  | var y =>
    simp only [termToCTerm, closeTerm, ctermHasVar, ProtocolC.TargetCalculus.termVars,
      List.mem_singleton]
    by_cases h : y = x
    · subst h; simp
    · have h1 : (y == x) = false := beq_false_of_ne h
      have h2 : ¬ (x = y) := fun heq => h heq.symm
      simp [h1, h2]
  | succ _ ih => exact ih
  | add t1 t2 ih1 ih2 =>
    change (ctermHasVar x (termToCTerm t1) || ctermHasVar x (termToCTerm t2)) =
           decide (x ∈ ProtocolC.TargetCalculus.termVars t1 ++ ProtocolC.TargetCalculus.termVars t2)
    rw [ih1, ih2]
    by_cases h1 : x ∈ ProtocolC.TargetCalculus.termVars t1 <;>
      by_cases h2 : x ∈ ProtocolC.TargetCalculus.termVars t2 <;>
      simp [List.mem_append, h1, h2]
  | mul t1 t2 ih1 ih2 =>
    change (ctermHasVar x (termToCTerm t1) || ctermHasVar x (termToCTerm t2)) =
           decide (x ∈ ProtocolC.TargetCalculus.termVars t1 ++ ProtocolC.TargetCalculus.termVars t2)
    rw [ih1, ih2]
    by_cases h1 : x ∈ ProtocolC.TargetCalculus.termVars t1 <;>
      by_cases h2 : x ∈ ProtocolC.TargetCalculus.termVars t2 <;>
      simp [List.mem_append, h1, h2]

/-- Every `isBoundedLt` `<`-formula with fresh gap `41` lowers into `BoundedGapC`! -/
theorem boundedGap_of_isBoundedLt (f : ProtocolC.TargetCalculus.LtForm)
    (hb : isBoundedLt f = true) (h41 : ProtocolC.TargetCalculus.ltHasVar 41 f = false) :
    BoundedGapC (nnfToCForm (ProtocolC.TargetCalculus.nnf (ProtocolC.TargetCalculus.lowerLt 41 f) .pos)) := by
  match f with
  | .eq _ _ => trivial
  | .lt t1 t2 =>
    simp only [ProtocolC.TargetCalculus.lowerLt, ProtocolC.TargetCalculus.nnf,
      nnfToCForm_ex, BoundedGapC]
    trivial
  | .neg (.eq _ _) => trivial
  | .and a b =>
    simp only [isBoundedLt, Bool.and_eq_true] at hb
    simp only [ProtocolC.TargetCalculus.ltHasVar, Bool.or_eq_false_iff] at h41
    exact ⟨boundedGap_of_isBoundedLt a hb.1 h41.1, boundedGap_of_isBoundedLt b hb.2 h41.2⟩
  | .or a b =>
    simp only [isBoundedLt, Bool.and_eq_true] at hb
    simp only [ProtocolC.TargetCalculus.ltHasVar, Bool.or_eq_false_iff] at h41
    exact ⟨boundedGap_of_isBoundedLt a hb.1 h41.1, boundedGap_of_isBoundedLt b hb.2 h41.2⟩
  | .ex x body =>
    simp only [isBoundedLt] at hb
    simp only [ProtocolC.TargetCalculus.ltHasVar, Bool.or_eq_false_iff] at h41
    simp only [ProtocolC.TargetCalculus.lowerLt, ProtocolC.TargetCalculus.nnf,
      nnfToCForm_ex, BoundedGapC]
    exact boundedGap_of_isBoundedLt body hb h41.2
  | .all v (.or (.neg (.lt (.var v') lim)) body) =>
    simp only [isBoundedLt, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hb
    rcases hb with ⟨⟨rfl, hvlim⟩, hbody⟩
    simp only [ProtocolC.TargetCalculus.ltHasVar, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne, decide_eq_false_iff_not] at h41
    rcases h41 with ⟨hv41, ⟨_, h41lim⟩, h41body⟩
    have hMask : ∀ (z : Nat), maskN (fun _ => none) z = (fun _ => none) := by
      intro z; funext w; by_cases h : w = z <;> simp [maskN, h]
    have hEq : nnfToCForm (ProtocolC.TargetCalculus.nnf
        (ProtocolC.TargetCalculus.lowerLt 41 (.all v (.or (.neg (.lt (.var v) lim)) body))) .pos) =
        .allNum v (.disj (.allNum 41 (.neq (.add (.var v) (.succ (.var 41))) (termToCTerm lim)))
          (nnfToCForm (ProtocolC.TargetCalculus.nnf (ProtocolC.TargetCalculus.lowerLt 41 body) .pos))) := by
      simp only [ProtocolC.TargetCalculus.lowerLt, ProtocolC.TargetCalculus.nnf,
        ProtocolC.TargetCalculus.Polarity.flip, nnfToCForm, termToCTerm, closeNNF, hMask, closeTerm]
    rw [hEq]
    refine ⟨rfl, rfl, Ne.symm hv41, ?_, ?_, ?_⟩
    · rw [ctermHasVar_termToCTerm]; exact decide_eq_false hvlim
    · rw [ctermHasVar_termToCTerm]; exact decide_eq_false h41lim
    · exact boundedGap_of_isBoundedLt body hbody h41body
  | .neg (.lt _ _) | .neg (.neg _) | .neg (.and _ _) | .neg (.or _ _)
  | .neg (.all _ _) | .neg (.ex _ _) => simp [isBoundedLt] at hb
  | .all _ (.eq _ _) | .all _ (.lt _ _) | .all _ (.neg _) | .all _ (.and _ _)
  | .all _ (.all _ _) | .all _ (.ex _ _) => simp [isBoundedLt] at hb
  | .all _ (.or (.eq _ _) _) | .all _ (.or (.lt _ _) _) | .all _ (.or (.and _ _) _)
  | .all _ (.or (.or _ _) _) | .all _ (.or (.all _ _) _) | .all _ (.or (.ex _ _) _) =>
      simp [isBoundedLt] at hb
  | .all _ (.or (.neg (.eq _ _)) _) | .all _ (.or (.neg (.neg _)) _)
  | .all _ (.or (.neg (.and _ _)) _) | .all _ (.or (.neg (.or _ _)) _)
  | .all _ (.or (.neg (.all _ _)) _) | .all _ (.or (.neg (.ex _ _)) _) =>
      simp [isBoundedLt] at hb
  | .all _ (.or (.neg (.lt .zero _)) _) | .all _ (.or (.neg (.lt (.succ _) _)) _)
  | .all _ (.or (.neg (.lt (.add _ _) _)) _) | .all _ (.or (.neg (.lt (.mul _ _) _)) _) =>
      simp [isBoundedLt] at hb

private theorem isBoundedLt_existsBelow (vs : List Nat) (lim : TC_Term) (body : ProtocolC.TargetCalculus.LtForm)
    (h : isBoundedLt body = true) :
    isBoundedLt (ProtocolC.TargetCalculus.existsBelow vs lim body) = true := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    unfold ProtocolC.TargetCalculus.existsBelow at ih ⊢
    simp only [List.foldr, isBoundedLt, Bool.true_and]
    exact ih

private theorem isBoundedLt_joinAnd (fs : List ProtocolC.TargetCalculus.LtForm)
    (h : ∀ f ∈ fs, isBoundedLt f = true) :
    isBoundedLt (ProtocolC.TargetCalculus.joinAnd fs) = true := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    cases rest with
    | nil => exact h f List.mem_cons_self
    | cons g gs =>
      simp only [ProtocolC.TargetCalculus.joinAnd, isBoundedLt, Bool.and_eq_true]
      exact ⟨h f List.mem_cons_self, ih (fun q hq => h q (List.mem_cons_of_mem f hq))⟩

private theorem isBoundedLt_iBeta (a b c d : TC_Term) :
    isBoundedLt (ProtocolC.TargetCalculus.iBeta a b c d) = true := by
  unfold ProtocolC.TargetCalculus.iBeta
  apply isBoundedLt_existsBelow
  apply isBoundedLt_joinAnd
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> rfl

private theorem isBoundedLt_iRead (ps : List TC_Term) (body : List TC_Term → ProtocolC.TargetCalculus.LtForm)
    (hb : isBoundedLt (body (((List.range ps.length).map (· + 20)).map ProtocolC.TargetCalculus.Term.var)) = true) :
    isBoundedLt (ProtocolC.TargetCalculus.iRead ps body) = true := by
  unfold ProtocolC.TargetCalculus.iRead
  apply isBoundedLt_existsBelow
  apply isBoundedLt_joinAnd
  intro f hf
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf
  rcases hf with ⟨p, _, rfl⟩ | rfl
  · exact isBoundedLt_iBeta _ _ _ _
  · exact hb

private theorem isBoundedLt_iPower (last base num stride : TC_Term)
    (h13 : 13 ∉ ProtocolC.TargetCalculus.termVars last) :
    isBoundedLt (ProtocolC.TargetCalculus.iPower last base num stride) = true := by
  unfold ProtocolC.TargetCalculus.iPower
  apply isBoundedLt_joinAnd
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact isBoundedLt_iBeta _ _ _ _
  · simp only [ProtocolC.TargetCalculus.forallBelow, List.zip, List.zipWith, List.foldr,
      isBoundedLt, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨h13, isBoundedLt_existsBelow _ _ _ (isBoundedLt_joinAnd _ ?_)⟩
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact isBoundedLt_iBeta _ _ _ _

private theorem isBoundedLt_iInitialize : isBoundedLt ProtocolC.TargetCalculus.iInitialize = true := by
  unfold ProtocolC.TargetCalculus.iInitialize ProtocolC.TargetCalculus.iTail
  apply isBoundedLt_joinAnd
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> exact isBoundedLt_iBeta _ _ _ _

private theorem isBoundedLt_iRecurrence : isBoundedLt ProtocolC.TargetCalculus.iRecurrence = true := by
  unfold ProtocolC.TargetCalculus.iRecurrence ProtocolC.TargetCalculus.forallBelow
  simp only [List.zip, List.zipWith, List.foldr, isBoundedLt, beq_self_eq_true, Bool.true_and,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨by decide, isBoundedLt_iRead _ _ ?_⟩
  unfold ProtocolC.TargetCalculus.iRecursion
  rfl

private theorem isBoundedLt_iSign : isBoundedLt ProtocolC.TargetCalculus.iSign = true := by
  unfold ProtocolC.TargetCalculus.iSign
  exact isBoundedLt_iRead _ _ rfl

private theorem isBoundedLt_iCoordinates : isBoundedLt ProtocolC.TargetCalculus.iCoordinates = true := by
  unfold ProtocolC.TargetCalculus.iCoordinates ProtocolC.TargetCalculus.forallBelow
  simp only [List.zip, List.zipWith, List.foldr, isBoundedLt, beq_self_eq_true, Bool.true_and,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨by decide, isBoundedLt_existsBelow _ _ _ (isBoundedLt_joinAnd _ ?_)⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact isBoundedLt_iBeta _ _ _ _
  · simp only [isBoundedLt, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨by decide, isBoundedLt_joinAnd _ ?_⟩
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact isBoundedLt_iInitialize
    · exact isBoundedLt_iRecurrence
    · exact isBoundedLt_iSign

private theorem isBoundedLt_iDigit (idx : TC_Term) :
    isBoundedLt (ProtocolC.TargetCalculus.iDigit idx) = true := by
  unfold ProtocolC.TargetCalculus.iDigit
  apply isBoundedLt_existsBelow
  apply isBoundedLt_joinAnd
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact isBoundedLt_iBeta _ _ _ _
  · rfl
  · rfl

private theorem isBoundedLt_iMono : isBoundedLt ProtocolC.TargetCalculus.iMono = true := by
  unfold ProtocolC.TargetCalculus.iMono
  apply isBoundedLt_existsBelow
  apply isBoundedLt_existsBelow
  apply isBoundedLt_joinAnd
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · rfl
  · exact isBoundedLt_iDigit _
  · exact isBoundedLt_iDigit _
  · exact isBoundedLt_iRead _ _ rfl

theorem isBoundedLt_exists_u_I_lt : isBoundedLt ProtocolC.TargetCalculus.exists_u_I_lt = true := by
  unfold ProtocolC.TargetCalculus.exists_u_I_lt
  simp only [isBoundedLt]
  apply isBoundedLt_existsBelow
  unfold ProtocolC.TargetCalculus.iBody
  apply isBoundedLt_joinAnd
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · exact isBoundedLt_iPower _ _ _ _ (by decide)
  · apply isBoundedLt_existsBelow
    apply isBoundedLt_joinAnd
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact isBoundedLt_iBeta _ _ _ _
    · rfl
  · exact isBoundedLt_iPower _ _ _ _ (by decide)
  · exact isBoundedLt_iCoordinates
  · apply isBoundedLt_existsBelow
    apply isBoundedLt_joinAnd
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact isBoundedLt_iBeta _ _ _ _
    · simp only [ProtocolC.TargetCalculus.forallBelow, List.zip, List.zipWith, List.foldr,
        isBoundedLt, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨by decide, isBoundedLt_iMono⟩

private theorem ltHasVar41_exists_u_I_lt :
    ProtocolC.TargetCalculus.ltHasVar 41 ProtocolC.TargetCalculus.exists_u_I_lt = false := by
  have h1 : 41 ∉ ProtocolC.TargetCalculus.ltAllVars ProtocolC.TargetCalculus.exists_u_I_lt :=
    ProtocolC.TargetCalculus.exists_u_I_lt_fresh41
  have hiff : ∀ (x : Nat) (f : ProtocolC.TargetCalculus.LtForm),
      ProtocolC.TargetCalculus.ltHasVar x f = true → x ∈ ProtocolC.TargetCalculus.ltAllVars f := by
    intro x f
    induction f with
    | eq t1 t2 | lt t1 t2 =>
      intro h; simp [ProtocolC.TargetCalculus.ltHasVar] at h
      simp [ProtocolC.TargetCalculus.ltAllVars, h]
    | neg _ ih => exact ih
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      intro h; simp [ProtocolC.TargetCalculus.ltHasVar] at h
      simp [ProtocolC.TargetCalculus.ltAllVars]
      rcases h with h1' | h2'; exact Or.inl (ih1 h1'); exact Or.inr (ih2 h2')
    | all y _ ih | ex y _ ih =>
      intro h; simp [ProtocolC.TargetCalculus.ltHasVar] at h
      simp [ProtocolC.TargetCalculus.ltAllVars]
      rcases h with heq | h2'; exact Or.inl heq.symm; exact Or.inr (ih h2')
  cases hv : ProtocolC.TargetCalculus.ltHasVar 41 ProtocolC.TargetCalculus.exists_u_I_lt
  · rfl
  · exact False.elim (h1 (hiff 41 _ hv))

/-- **Target Bounded-Gap Certificate (`boundedGap_exists_u_I`)**:
    The canonical NNF target `nnfToCForm (nnf exists_u_I_form .pos)` lies in `BoundedGapC`! -/
theorem boundedGap_exists_u_I :
    BoundedGapC (nnfToCForm (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos)) :=
  boundedGap_of_isBoundedLt ProtocolC.TargetCalculus.exists_u_I_lt
    isBoundedLt_exists_u_I_lt ltHasVar41_exists_u_I_lt

/-- Exact syntactic upper bound `chCTerm (termToCTerm t) ≤ termLen t`. -/
theorem chCTerm_termToCTerm_le (t : TC_Term) :
    chCTerm (termToCTerm t) ≤ ProtocolC.TargetCalculus.termLen t := by
  induction t with
  | zero => simp [termToCTerm, closeTerm, chCTerm, ProtocolC.TargetCalculus.termLen]
  | var k => simp [termToCTerm, closeTerm, chCTerm, ProtocolC.TargetCalculus.termLen]
  | succ t ih =>
    change 1 + chCTerm (termToCTerm t) ≤ 1 + ProtocolC.TargetCalculus.termLen t
    omega
  | add t1 t2 ih1 ih2 =>
    change 1 + chCTerm (termToCTerm t1) + chCTerm (termToCTerm t2) ≤
      1 + ProtocolC.TargetCalculus.termLen t1 + ProtocolC.TargetCalculus.termLen t2
    omega
  | mul t1 t2 ih1 ih2 =>
    change 1 + chCTerm (termToCTerm t1) + chCTerm (termToCTerm t2) ≤
      1 + ProtocolC.TargetCalculus.termLen t1 + ProtocolC.TargetCalculus.termLen t2
    omega

/-- Exact syntactic upper bound `chCForm (nnfToCForm f) ≤ nnfLen f`. -/
theorem chCForm_nnfToCForm_le (f : TC_NNFForm) :
    chCForm (nnfToCForm f) ≤ ProtocolC.TargetCalculus.nnfLen f := by
  have hMask : ∀ z, maskN (fun _ => none) z = (fun _ => none) := by
    intro z; funext w; by_cases h : w = z <;> simp [maskN, h]
  have hMaskS : ∀ Z, maskS (fun _ => none) Z = (fun _ => none) := by
    intro Z; funext W; by_cases h : W = Z <;> simp [maskS, h]
  induction f with
  | eq t1 t2 | neq t1 t2 =>
    have h1 := chCTerm_termToCTerm_le t1
    have h2 := chCTerm_termToCTerm_le t2
    simp only [nnfToCForm, closeNNF, chCForm, ProtocolC.TargetCalculus.nnfLen]
    change 1 + chCTerm (termToCTerm t1) + chCTerm (termToCTerm t2) ≤ _
    omega
  | mem t X | nmem t X =>
    have h1 := chCTerm_termToCTerm_le t
    simp only [nnfToCForm, closeNNF, chCForm, chSetRef, ProtocolC.TargetCalculus.nnfLen]
    change 1 + chCTerm (termToCTerm t) + 1 ≤ _
    omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [nnfToCForm, closeNNF, chCForm, ProtocolC.TargetCalculus.nnfLen] at ih1 ih2 ⊢
    omega
  | all x _ ih | ex x _ ih =>
    simp only [nnfToCForm, closeNNF, hMask, chCForm, ProtocolC.TargetCalculus.nnfLen] at ih ⊢
    omega
  | allSet X _ ih | exSet X _ ih =>
    simp only [nnfToCForm, closeNNF, hMaskS, chCForm, ProtocolC.TargetCalculus.nnfLen] at ih ⊢
    omega

/-- Exact target charge bound: `chCForm (nnfToCForm (nnf exists_u_I_form .pos)) ≤ 22991 ≤ z_init L`! -/
theorem chCForm_exists_u_I_le (L : Nat) :
    chCForm (nnfToCForm (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos)) ≤
    z_init L := by
  have h1 := chCForm_nnfToCForm_le
    (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos)
  have h2 : ProtocolC.TargetCalculus.nnfLen
      (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos) = 22991 :=
    ProtocolC.TargetCalculus.exists_u_I_nnf_len
  have h3 : 22991 ≤ z_init L := by
    unfold z_init
    have hbase : 163783684840000 ≤ L + 163783684840000 + 64 := by omega
    have hsq : 163783684840000 ≤ (L + 163783684840000 + 64) ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.le_trans hbase (Nat.le_mul_of_pos_right _ (by omega))
    omega
  omega

/-! ## Section 3: Envelope Arithmetic, `ClosedH0Charged`, Charged Compilation & `H1`/`H2` Bounds -/

abbrev P_env := ProtocolC.A2LifetimeRank28.P_env
abbrev G_env := ProtocolC.A2LifetimeRank28.G_env
abbrev A_step := ProtocolC.A2LifetimeRank28.A_step
abbrev f_pure := ProtocolC.A2LifetimeRank28.f_pure
abbrev D_cubic := ProtocolC.A2LifetimeRank28.D_cubic

theorem P_env_ge_self (v : Nat) : v ≤ P_env v :=
  Nat.le_of_lt (ProtocolC.A2LifetimeRank28.P_env_gt_self v)

private theorem quad_le_two_pow_shift64 (v : Nat) : v * (v + 2) + 4 * v + 10 ≤ 2 ^ (v + 64) := by
  induction v with
  | zero =>
    have h1 : 10 ≤ 2 ^ 4 := by decide
    exact Nat.le_trans h1 (two_pow_mono (by decide : 4 ≤ 64))
  | succ v ih =>
    have hm1 : (v + 1) * (v + 1 + 2) = v * (v + 2) + 2 * v + 3 := by
      have h1 : v + 1 + 2 = (v + 2) + 1 := by omega
      rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have hpow : 2 ^ (v + 1 + 64) = 2 * 2 ^ (v + 64) := by
      have : v + 1 + 64 = (v + 64) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    omega

theorem two_pow_quad_le_P_env (v : Nat) : 2 ^ (v * (v + 2) + 4 * v + 10) ≤ P_env v :=
  two_pow_mono (quad_le_two_pow_shift64 v)

theorem two_pow_le_P_env (v : Nat) : 2 ^ v ≤ P_env v :=
  Nat.le_trans (two_pow_mono (by omega)) (two_pow_quad_le_P_env v)

theorem four_pow_le_P_env (v : Nat) : 4 ^ v ≤ P_env v := by
  have h4 : 4 ^ v = 2 ^ (2 * v) := by
    have : (4 : Nat) = 2 ^ 2 := rfl
    rw [this, ← Nat.pow_mul]
  rw [h4]
  exact Nat.le_trans (two_pow_mono (by omega)) (two_pow_quad_le_P_env v)

theorem mul_le_P_env {a b v : Nat} (ha : a ≤ v) (hb : b ≤ v) : a * b ≤ P_env v := by
  have h1 : a * b ≤ 2 ^ v * 2 ^ v :=
    Nat.mul_le_mul (Nat.le_trans ha (Nat.le_of_lt (lt_two_pow v)))
                   (Nat.le_trans hb (Nat.le_of_lt (lt_two_pow v)))
  rw [← Nat.pow_add] at h1
  exact Nat.le_trans h1 (Nat.le_trans (two_pow_mono (by omega)) (two_pow_quad_le_P_env v))

theorem four_mul_sq_le_P_env (v : Nat) : 4 * v * v + 10 ≤ P_env v := by
  have h1 : 4 * v * v + 10 ≤ 2 ^ (2 * v + 4) := by
    have hv : v ≤ 2 ^ v := Nat.le_of_lt (lt_two_pow v)
    have hvv : v * v ≤ 2 ^ v * 2 ^ v := Nat.mul_le_mul hv hv
    rw [← Nat.pow_add] at hvv
    have h4vv : 4 * (v * v) ≤ 4 * 2 ^ (v + v) := Nat.mul_le_mul_left 4 hvv
    have h4p : 2 ^ (2 * v + 4) = 16 * 2 ^ (v + v) := by
      have : 2 * v + 4 = (v + v) + 4 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (v + v) := two_pow_pos _
    rw [Nat.mul_assoc]
    omega
  exact Nat.le_trans h1 (Nat.le_trans (two_pow_mono (by omega)) (two_pow_quad_le_P_env v))

theorem pow_plus2_le_P_env (v : Nat) : (v + 2) ^ v ≤ P_env v := by
  have h1 : v + 2 ≤ 2 ^ (v + 2) := Nat.le_of_lt (lt_two_pow (v + 2))
  have h2 : (v + 2) ^ v ≤ (2 ^ (v + 2)) ^ v := Nat.pow_le_pow_left h1 v
  rw [← Nat.pow_mul, Nat.mul_comm (v + 2) v] at h2
  exact Nat.le_trans h2 (Nat.le_trans (two_pow_mono (by omega)) (two_pow_quad_le_P_env v))

theorem iter_P_env_mono_arg (n : Nat) {a b : Nat} (hab : a ≤ b) :
    iter P_env n a ≤ iter P_env n b :=
  iter_mono (fun _ _ h => ProtocolC.A2LifetimeRank28.P_env_mono h) n hab

theorem iter_P_env_mono_steps {m n : Nat} (hmn : m ≤ n) (x : Nat) :
    iter P_env m x ≤ iter P_env n x := by
  induction hmn with
  | refl => exact Nat.le_refl _
  | @step k _ ih => rw [iter_succ]; exact Nat.le_trans ih (P_env_ge_self _)

theorem iter_P_env_le_G_env {n x s : Nat} (hn : n ≤ 2 ^ (32 * (s + 64))) (hx : x ≤ s + 64) :
    iter P_env n x ≤ G_env s := by
  unfold G_env ProtocolC.A2LifetimeRank28.G_env
  exact Nat.le_trans (iter_P_env_mono_arg n hx) (iter_P_env_mono_steps hn (s + 64))

theorem G_env_mono {a b : Nat} (hab : a ≤ b) : G_env a ≤ G_env b := by
  apply iter_P_env_le_G_env
  · exact two_pow_mono (by omega)
  · omega

theorem G_env_ge_self (s : Nat) : s ≤ G_env s :=
  Nat.le_trans (P_env_ge_self s) (ProtocolC.A2LifetimeRank28.G_env_ge_P s)

theorem A_step_mono {a b : Nat} (hab : a ≤ b) : A_step a ≤ A_step b :=
  iter_mono (fun _ _ h => G_env_mono h) 8 hab

theorem A_step_ge_self (s : Nat) : s ≤ A_step s :=
  Nat.le_trans (G_env_ge_self s) (ProtocolC.A2LifetimeRank28.A_step_ge_G s)

theorem iter_G_env_le_A_step (k : Nat) (hk : k ≤ 8) (s : Nat) :
    iter G_env k s ≤ A_step s := by
  have hmono : ∀ {m n} (hmn : m ≤ n) x, iter G_env m x ≤ iter G_env n x := by
    intro m n hmn x
    induction hmn with
    | refl => exact Nat.le_refl _
    | @step j _ ih => rw [iter_succ]; exact Nat.le_trans ih (G_env_ge_self _)
  exact hmono hk s

theorem D_cubic_mono {a b : Nat} (hab : a ≤ b) : D_cubic a ≤ D_cubic b := by
  unfold D_cubic ProtocolC.A2LifetimeRank28.D_cubic
  have h1 : 4 * a + 6 ≤ 4 * b + 6 := by omega
  have h2 : (a + 6) * (a + 1) + 8 ≤ (b + 6) * (b + 1) + 8 := by
    have := Nat.mul_le_mul (by omega : a + 6 ≤ b + 6) (by omega : a + 1 ≤ b + 1)
    omega
  have h3 := Nat.mul_le_mul h1 h2
  omega

theorem gallierN_O_nat_le_D_cubic {r c s : Nat} (_hs : 2 ≤ s) (hr : r ≤ s) (hc : c ≤ 8) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28 (O_nat (2 * r + c))) ≤ D_cubic s := by
  have h1 := gallierN_toR28_O_nat_le (2 * r + c)
  unfold D_cubic ProtocolC.A2LifetimeRank28.D_cubic
  omega

theorem gallierN_iaChain_le_D_cubic {r n s : Nat} (_hs : 2 ≤ s) (hr : r ≤ s) (hn : n ≤ s) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28 (O_nat (2 * r + 3 + 2 * n))) ≤ D_cubic s := by
  have h1 := gallierN_toR28_O_nat_le (2 * r + 3 + 2 * n)
  unfold D_cubic ProtocolC.A2LifetimeRank28.D_cubic
  have hbase : 8 * s ≤ (4 * s + 6) * ((s + 6) * (s + 1) + 8) := by
    have h2 : 2 * (4 * s + 6) ≤ (4 * s + 6) * ((s + 6) * (s + 1) + 8) := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left (4 * s + 6) (by omega)
    omega
  omega

theorem gallierN_omega_plus_le_D_cubic {c s : Nat} (hc : c ≤ 8) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28 (nsum (mkOmegaPow O_one) (O_nat c))) ≤ D_cubic s := by
  have h1 := gallierN_toR28_omega_plus_le c
  unfold D_cubic ProtocolC.A2LifetimeRank28.D_cubic
  omega

theorem gallierN_omegaPowTimes_le_D_cubic {b h k c s : Nat}
    (hb : b ≤ s) (hh : h ≤ s) (hk : k ≤ s) (hc : c ≤ 8) :
    ProtocolC.A2LifetimeRank28.gallierN
      (toR28 (O_omegaPowTimes (O_nat (b + 1)) ((h + 6) * (k + 1) + c))) ≤ D_cubic s := by
  have hm_pos : 1 ≤ (h + 6) * (k + 1) + c := by
    have : 6 * 1 ≤ (h + 6) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h1 := gallierN_toR28_omegaPowTimes_le (b + 1) ((h + 6) * (k + 1) + c) (by omega) hm_pos
  have h2 : 4 * (b + 1) + 2 ≤ 4 * s + 6 := by omega
  have h3 : (h + 6) * (k + 1) + c ≤ (s + 6) * (s + 1) + 8 := by
    have := Nat.mul_le_mul (by omega : h + 6 ≤ s + 6) (by omega : k + 1 ≤ s + 1)
    omega
  have hprod := Nat.mul_le_mul h2 h3
  unfold D_cubic ProtocolC.A2LifetimeRank28.D_cubic
  omega

theorem gallierN_raw_ord_le_D_cubic {b h s : Nat} (hb : b ≤ s) (hh : h ≤ s) :
    ProtocolC.A2LifetimeRank28.gallierN
      (toR28 (O_omegaPowTimes (O_nat (b + 1)) (h + 2))) ≤ D_cubic s := by
  have h1 := gallierN_toR28_omegaPowTimes_le (b + 1) (h + 2) (by omega) (by omega)
  have h2 : 4 * (b + 1) + 2 ≤ 4 * s + 6 := by omega
  have h3 : h + 2 ≤ (s + 6) * (s + 1) + 8 := by
    have : s + 6 ≤ (s + 6) * (s + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hprod := Nat.mul_le_mul h2 h3
  unfold D_cubic ProtocolC.A2LifetimeRank28.D_cubic
  omega

theorem gallierN_omegaPowTimes_bi_le_D_cubic {b h k c s : Nat}
    (hb : b ≤ s) (hh : h ≤ s) (hk : k ≤ s) (hc : c ≤ 8) :
    ProtocolC.A2LifetimeRank28.gallierN
      (toR28 (O_omegaPowTimes (O_nat (b + 1)) ((h + 6) * k + c))) ≤ D_cubic s := by
  cases hc0 : (h + 6) * k + c with
  | zero =>
    simp only [O_omegaPowTimes, toR28_O_zero, ProtocolC.A2LifetimeRank28.gallierN_zero]
    unfold D_cubic ProtocolC.A2LifetimeRank28.D_cubic; omega
  | succ m' =>
    have h1 := gallierN_toR28_omegaPowTimes_le (b + 1) (m' + 1) (by omega) (by omega)
    have h2 : 4 * (b + 1) + 2 ≤ 4 * s + 6 := by omega
    have h3 : m' + 1 ≤ (s + 6) * (s + 1) + 8 := by
      have : (h + 6) * k ≤ (s + 6) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hprod := Nat.mul_le_mul h2 h3
    unfold D_cubic ProtocolC.A2LifetimeRank28.D_cubic
    omega

theorem linear_quad_le_P_env {s a b : Nat} (ha : a ≤ s) (hb : b ≤ s + 1) :
    1 + a * b ≤ P_env s := by
  have h1 : a * b ≤ s * (s + 1) := Nat.mul_le_mul ha hb
  have h2 : s * (s + 1) = s * s + s := by rw [Nat.mul_add, Nat.mul_one]
  have hs : s ≤ s * s := by
    cases s with
    | zero => decide
    | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
  have h3 := four_mul_sq_le_P_env s
  have h4 : 4 * s * s = 4 * (s * s) := Nat.mul_assoc 4 s s
  omega

theorem bi_counter_quad_le_P_env {s : Nat} (hs : 2 ≤ s) :
    (4 + 2 * s) * (s + 1) ≤ P_env s := by
  have h1 : (4 + 2 * s) * (s + 1) = 4 + 6 * s + 2 * (s * s) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one, Nat.mul_assoc]; omega
  have h3 := four_mul_sq_le_P_env s
  have h4 : 4 * s * s = 4 * (s * s) := Nat.mul_assoc 4 s s
  by_cases hs2 : s = 2
  · subst hs2; omega
  · have h3s : 3 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
    omega

theorem iter_P_env_succ_right (n x : Nat) :
    iter P_env n (P_env x) = iter P_env (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iter, ih]

theorem self_le_iter_P_env (k x : Nat) : x ≤ iter P_env k x :=
  iter_P_env_mono_steps (Nat.zero_le k) x

/-! ### 3.1 Structural Charge Invariant `ClosedH0Charged` on `ClosedH0` -/

/-- Purely structural charge invariant on `A2ControlledDescent.ClosedH0 Γ b α`:
    tracks `gallierN (toR28 α) ≤ D_cubic s`, witness/cut sizes `≤ P_env s`, and
    recursive child charge propagation under `P_env`. -/
def ClosedH0Charged : ∀ {Γ : List CForm} {b : Nat} {α : NFOrd}, ClosedH0 Γ b α → Nat → Prop
  | _, _, _, .ax _ _ _, s => 2 ≤ s
  | _, _, _, .id A _ _ _ _, s => 2 ≤ s ∧ arRank A ≤ s
  | _, _, _, .idS A ξ _ _ _ _ _ _, s => 2 ≤ s ∧ arRank A ≤ s ∧ chIdx ξ ≤ s
  | _, _, β, .rep c _ _ _ _, s =>
      2 ≤ s ∧ ProtocolC.A2LifetimeRank28.gallierN (toR28 β) ≤ D_cubic s ∧
      ClosedH0Charged c (P_env s)
  | _, _, β, .conj A _ _ _ _ children _ _ _, s =>
      2 ≤ s ∧ ProtocolC.A2LifetimeRank28.gallierN (toR28 β) ≤ D_cubic s ∧
      ∀ ξ (hWT : WellTypedIdx A ξ), ClosedH0Charged (children ξ hWT) (P_env (s + chIdx ξ))
  | _, _, β, .disj _ ζ _ _ _ _ c _ _ _, s =>
      2 ≤ s ∧ ProtocolC.A2LifetimeRank28.gallierN (toR28 β) ≤ D_cubic s ∧
      chIdx ζ ≤ P_env s ∧ ClosedH0Charged c (P_env s)
  | _, _, β, .cut C _ _ c0 c1 _ _ _ _ _ _, s =>
      2 ≤ s ∧ ProtocolC.A2LifetimeRank28.gallierN (toR28 β) ≤ D_cubic s ∧
      rkSizeC C ≤ P_env s ∧
      ClosedH0Charged c0 (P_env s) ∧ ClosedH0Charged c1 (P_env s)

theorem closedH0Charged_ge_two {Γ b α} {d : ClosedH0 Γ b α} {s : Nat}
    (h : ClosedH0Charged d s) : 2 ≤ s := by
  cases d with
  | ax _ _ _ => exact h
  | _ => exact h.1

theorem closedH0Charged_mono {Γ b α} (d : ClosedH0 Γ b α) {s s' : Nat}
    (h : ClosedH0Charged d s) (hle : s ≤ s') : ClosedH0Charged d s' := by
  induction d generalizing s s' with
  | ax _ _ _ => exact Nat.le_trans h hle
  | id _ _ _ _ _ => exact ⟨Nat.le_trans h.1 hle, Nat.le_trans h.2 hle⟩
  | idS _ _ _ _ _ _ _ _ => exact ⟨Nat.le_trans h.1 hle, Nat.le_trans h.2.1 hle, Nat.le_trans h.2.2 hle⟩
  | rep c _ _ _ _ ih =>
    exact ⟨Nat.le_trans h.1 hle, Nat.le_trans h.2.1 (D_cubic_mono hle),
           ih h.2.2 (ProtocolC.A2LifetimeRank28.P_env_mono hle)⟩
  | conj A _ _ _ _ children _ _ _ ih =>
    exact ⟨Nat.le_trans h.1 hle, Nat.le_trans h.2.1 (D_cubic_mono hle),
           fun ξ hWT => ih ξ hWT (h.2.2 ξ hWT)
             (ProtocolC.A2LifetimeRank28.P_env_mono (by omega))⟩
  | disj A ζ _ _ _ _ c _ _ _ ih =>
    exact ⟨Nat.le_trans h.1 hle, Nat.le_trans h.2.1 (D_cubic_mono hle),
           Nat.le_trans h.2.2.1 (ProtocolC.A2LifetimeRank28.P_env_mono hle),
           ih h.2.2.2 (ProtocolC.A2LifetimeRank28.P_env_mono hle)⟩
  | cut C _ _ c0 c1 _ _ _ _ _ _ ih0 ih1 =>
    exact ⟨Nat.le_trans h.1 hle, Nat.le_trans h.2.1 (D_cubic_mono hle),
           Nat.le_trans h.2.2.1 (ProtocolC.A2LifetimeRank28.P_env_mono hle),
           ih0 h.2.2.2.1 (ProtocolC.A2LifetimeRank28.P_env_mono hle),
           ih1 h.2.2.2.2 (ProtocolC.A2LifetimeRank28.P_env_mono hle)⟩

theorem closedH0Charged_gallierN {Γ b α} {d : ClosedH0 Γ b α} {s : Nat}
    (h : ClosedH0Charged d s) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28 α) ≤ D_cubic s := by
  cases d with
  | ax _ _ _ =>
    rw [toR28_O_zero, ProtocolC.A2LifetimeRank28.gallierN_zero]
    unfold D_cubic ProtocolC.A2LifetimeRank28.D_cubic; omega
  | id A _ _ _ _ =>
    exact gallierN_O_nat_le_D_cubic h.1 h.2 (by decide)
  | idS A _ _ _ _ _ _ _ =>
    exact gallierN_O_nat_le_D_cubic h.1 h.2.1 (by decide)
  | rep _ _ _ _ _ => exact h.2.1
  | conj _ _ _ _ _ _ _ _ _ => exact h.2.1
  | disj _ _ _ _ _ _ _ _ _ _ => exact h.2.1
  | cut _ _ _ _ _ _ _ _ _ _ _ => exact h.2.1

/-- Helper: `O_nat m < O_nat n → m < n`. -/
theorem nat_lt_of_ordLt {m n : Nat} (h : ordLt (O_nat m) (O_nat n)) : m < n := by
  cases Nat.lt_or_ge m n with
  | inl hlt => exact hlt
  | inr hge =>
    exfalso
    by_cases heq : n = m
    · subst heq; exact ordLt_irrefl _ h
    · exact ordLt_irrefl _ (ordLt_trans h (nat_ord_lt (by omega : n < m)))

/-- `ClosedH0Node` single-step charge transition theorem for `concreteH0System`. -/
theorem closedH0Node_step_charged (n : ClosedH0Node) (s : Nat)
    (h : ClosedH0Charged n.deriv s) :
    (∀ A ζ, n.rule = .disj A ζ → chIdx ζ ≤ P_env s) ∧
    (∀ C, n.rule = .cut C → rkSizeC C ≤ P_env s) ∧
    (∀ ξ, ClosedH0Charged (n.child ξ).deriv (P_env (s + chIdx ξ))) := by
  rcases n with ⟨Γ, b, α, hEps, d⟩
  cases d with
  | ax L hIn hTrue =>
    refine ⟨fun _ _ hr => (by cases hr), fun _ hr => (by cases hr), fun ξ => ?_⟩
    exact Nat.le_trans h (Nat.le_trans (by omega) (P_env_ge_self _))
  | id A hAr hCl hA hNeg =>
    let n0 : ClosedH0Node := ⟨Γ, 0, O_nat (2 * arRank A + 2), hEps, .id A hAr hCl hA hNeg⟩
    refine ⟨fun A' ζ hr => ?_, fun C hr => ?_, fun ξ => ?_⟩
    · by_cases hLit : (isTrueLit A || isTrueLit (negC A)) = true <;>
        simp [ClosedH0Node.rule, hLit] at hr
    · by_cases hLit : (isTrueLit A || isTrueLit (negC A)) = true <;>
        simp [ClosedH0Node.rule, hLit] at hr
    · simp only [ClosedH0Node.child]
      by_cases hLit : (isTrueLit A || isTrueLit (negC A)) = true
      · rw [dif_pos hLit]
        exact closedH0Charged_mono _ h (Nat.le_trans (by omega) (P_env_ge_self _))
      · rw [dif_neg hLit]
        have hLitF : (isTrueLit A || isTrueLit (negC A)) = false := Bool.eq_false_iff.mpr hLit
        have hLC := concreteH0System.hLC n0 trivial
        unfold LC at hLC
        simp only [n0, concreteH0System, ClosedH0Node.rule, hLitF, Bool.false_eq_true, ↓reduceIte] at hLC
        let A' : CForm := match n0.rule with | .conj X => X | _ => A
        have hA'def : A' = match (if (isTrueLit A || isTrueLit (negC A)) = true then Rule.ax else n0.rule) with | .conj X => X | _ => A := by
          simp only [hLitF, Bool.false_eq_true, ↓reduceIte, A']
        by_cases hWT : WellTypedIdx A' ξ
        · have hWT' := hWT
          simp only [A', n0, ClosedH0Node.rule, hLitF, Bool.false_eq_true, ↓reduceIte] at hWT'
          rw [dif_pos hWT']
          have hOrdLt := (hLC.2.2.2 ξ hWT').2.2
          simp only [ClosedH0Node.child, hLitF, Bool.false_eq_true, ↓reduceDIte, hWT'] at hOrdLt
          have hArLe : arRank A' ≤ arRank A := by
            have hlt := nat_lt_of_ordLt hOrdLt
            simp only [A', n0, ClosedH0Node.rule, hLitF, Bool.false_eq_true, ↓reduceIte]
            omega
          have hArLe' : arRank (match n0.rule with | .conj X => X | _ => A) ≤ arRank A := hArLe
          simp only [n0, ClosedH0Node.rule, hLitF, Bool.false_eq_true, ↓reduceIte] at hArLe'
          refine ⟨Nat.le_trans h.1 (Nat.le_trans (by omega) (P_env_ge_self _)),
                  Nat.le_trans (Nat.le_trans hArLe' h.2) (Nat.le_trans (by omega) (P_env_ge_self _)),
                  Nat.le_trans (by omega) (P_env_ge_self _)⟩
        · have hWT' := hWT
          simp only [A', n0, ClosedH0Node.rule, hLitF, Bool.false_eq_true, ↓reduceIte] at hWT'
          rw [dif_neg hWT']
          exact closedH0Charged_mono _ h (Nat.le_trans (by omega) (P_env_ge_self _))
  | idS A ξ0 hAr hCl hC2 hWT hNeg hComp =>
    refine ⟨fun A' ζ hr => ?_, fun C hr => (by cases hr), fun ξ => ?_⟩
    · simp only [ClosedH0Node.rule] at hr
      cases hr
      exact Nat.le_trans h.2.2 (P_env_ge_self s)
    · simp only [ClosedH0Node.child]
      have hArLt : arRank (compC A ξ0) < arRank A := ar_part hAr hWT
      refine ⟨Nat.le_trans h.1 (Nat.le_trans (by omega) (P_env_ge_self _)), ?_⟩
      exact Nat.le_trans (by omega : arRank (compC A ξ0) ≤ arRank A)
        (Nat.le_trans h.2.1 (Nat.le_trans (by omega) (P_env_ge_self _)))
  | rep c _ _ _ _ =>
    refine ⟨fun _ _ hr => (by cases hr), fun _ hr => (by cases hr), fun ξ => ?_⟩
    simp only [ClosedH0Node.child]
    exact closedH0Charged_mono c h.2.2 (ProtocolC.A2LifetimeRank28.P_env_mono (by omega))
  | conj A _ _ _ _ children _ _ _ =>
    refine ⟨fun _ _ hr => (by cases hr), fun _ hr => (by cases hr), fun ξ => ?_⟩
    simp only [ClosedH0Node.child]
    by_cases hWT : WellTypedIdx A ξ
    · rw [dif_pos hWT]
      exact h.2.2 ξ hWT
    · rw [dif_neg hWT]
      exact closedH0Charged_mono _ h (Nat.le_trans (by omega) (P_env_ge_self _))
  | disj A ζ _ _ _ _ c _ _ _ =>
    refine ⟨fun A' ζ' hr => ?_, fun _ hr => (by cases hr), fun ξ => ?_⟩
    · simp only [ClosedH0Node.rule] at hr; cases hr; exact h.2.2.1
    · simp only [ClosedH0Node.child]
      exact closedH0Charged_mono c h.2.2.2 (ProtocolC.A2LifetimeRank28.P_env_mono (by omega))
  | cut C _ _ c0 c1 _ _ _ _ _ _ =>
    refine ⟨fun _ _ hr => (by cases hr), fun C' hr => ?_, fun ξ => ?_⟩
    · simp only [ClosedH0Node.rule] at hr; cases hr; exact h.2.2.1
    · simp only [ClosedH0Node.child]
      cases ξ with
      | bit b0 =>
        cases b0
        · exact closedH0Charged_mono c0 h.2.2.2.1 (ProtocolC.A2LifetimeRank28.P_env_mono (by omega))
        · exact closedH0Charged_mono c1 h.2.2.2.2 (ProtocolC.A2LifetimeRank28.P_env_mono (by omega))
      | _ =>
        exact closedH0Charged_mono c0 h.2.2.2.1 (ProtocolC.A2LifetimeRank28.P_env_mono (by omega))

/-- `arTermEquivId` is ALWAYS `ClosedH0Charged` at any `s ≥ max 2 (arRank A)`! -/
theorem closedH0Charged_arTermEquivId :
    ∀ (n : Nat) {Γ : List CForm} (A B : CForm)
      (hr : arRank A ≤ n) (hAr : highRank A = 0) (hCl : noFreeSetVar A = true)
      (hTE : TermEquiv A B) (hA : A ∈ Γ) (hNegB : negC B ∈ Γ)
      (s : Nat), 2 ≤ s → arRank A ≤ s →
      ClosedH0Charged (arTermEquivId n A B hr hAr hCl hTE hA hNegB) s
  | n, Γ, A, B, hr, hAr, hCl, hTE, hA, hNegB, s, hs2, hRank => by
    unfold arTermEquivId
    by_cases hC2 : isConj2 A = true
    · simp only [hC2, ↓reduceDIte]
      cases n with
      | zero => exact False.elim (by cases A <;> simp [isConj2, arRank] at hC2 hr)
      | succ n' =>
        refine ⟨hs2, gallierN_O_nat_le_D_cubic hs2 hRank (by decide), fun ξ hWT => ?_⟩
        have hs1 : 2 ≤ P_env (s + chIdx ξ) := Nat.le_trans hs2 (Nat.le_trans (by omega) (P_env_ge_self _))
        have hr1 : arRank A ≤ P_env (s + chIdx ξ) := Nat.le_trans hRank (Nat.le_trans (by omega) (P_env_ge_self _))
        have hchξ : chIdx ξ ≤ P_env (P_env (s + chIdx ξ)) :=
          Nat.le_trans (by omega : chIdx ξ ≤ s + chIdx ξ)
            (Nat.le_trans (P_env_ge_self _) (P_env_ge_self _))
        refine ⟨hs1, gallierN_O_nat_le_D_cubic hs1 hr1 (by decide), hchξ, ?_⟩
        have hArComp : arRank (compC A ξ) < arRank A := ar_part hAr hWT
        exact closedH0Charged_arTermEquivId n' (compC A ξ) (compC B ξ)
          (by omega) _ _ _ _ _ (P_env (P_env (s + chIdx ξ)))
          (Nat.le_trans hs1 (P_env_ge_self _))
          (Nat.le_trans (by omega : arRank (compC A ξ) ≤ arRank A) (Nat.le_trans hr1 (P_env_ge_self _)))
    · simp only [hC2]
      by_cases hD2 : isDisj2 A = true
      · simp only [hD2, ↓reduceDIte]
        cases n with
        | zero => exact False.elim (by cases A <;> simp [isDisj2, arRank] at hD2 hr)
        | succ n' =>
          refine ⟨hs2, gallierN_O_nat_le_D_cubic hs2 hRank (by decide), fun ξ hWTNB => ?_⟩
          have hs1 : 2 ≤ P_env (s + chIdx ξ) := Nat.le_trans hs2 (Nat.le_trans (by omega) (P_env_ge_self _))
          have hr1 : arRank A ≤ P_env (s + chIdx ξ) := Nat.le_trans hRank (Nat.le_trans (by omega) (P_env_ge_self _))
          have hchξ : chIdx ξ ≤ P_env (P_env (s + chIdx ξ)) :=
            Nat.le_trans (by omega : chIdx ξ ≤ s + chIdx ξ)
              (Nat.le_trans (P_env_ge_self _) (P_env_ge_self _))
          refine ⟨hs1, gallierN_O_nat_le_D_cubic hs1 hr1 (by decide), hchξ, ?_⟩
          have hWTB : WellTypedIdx B ξ := (wellTypedIdx_negC B ξ).mp hWTNB
          have hWTA : WellTypedIdx A ξ := (termEquiv_wellTypedIdx hTE ξ).mpr hWTB
          have hArComp : arRank (compC (negC B) ξ) < arRank A := by
            rw [← dual_part hWTB, arRank_negC, ← termEquiv_arRank (termEquiv_compC hTE hWTA)]
            exact ar_part hAr hWTA
          exact closedH0Charged_arTermEquivId n' (compC (negC B) ξ) (negC (compC A ξ))
            (by omega) _ _ _ _ _ (P_env (P_env (s + chIdx ξ)))
            (Nat.le_trans hs1 (P_env_ge_self _))
            (Nat.le_trans (by omega : arRank (compC (negC B) ξ) ≤ arRank A) (Nat.le_trans hr1 (P_env_ge_self _)))
      · simp only [hD2]
        by_cases hTrueA : isTrueLit A = true
        · simp only [hTrueA, ↓reduceDIte]
          exact ⟨hs2, gallierN_O_nat_le_D_cubic hs2 hRank (by decide),
                 Nat.le_trans hs2 (P_env_ge_self _)⟩
        · simp only [hTrueA]
          exact ⟨hs2, gallierN_O_nat_le_D_cubic hs2 hRank (by decide),
                 Nat.le_trans hs2 (P_env_ge_self _)⟩

/-- `closedH0MapTermEquiv` (and `closedH0Weaken`) preserves `ClosedH0Charged d s` AT THE EXACT SAME `s`! -/
theorem closedH0Charged_mapTermEquiv {Γ Δ : List CForm} {b : Nat} {α : NFOrd}
    (hSub : SubseqTE Γ Δ) (d : ClosedH0 Γ b α) (s : Nat)
    (h : ClosedH0Charged d s) :
    ClosedH0Charged (closedH0MapTermEquiv hSub d) s := by
  induction d generalizing Δ s with
  | ax _ _ _ => exact h
  | id A hAr hCl hA hNeg =>
    simp only [closedH0MapTermEquiv]
    have hRankEq : arRank (Classical.choose (hSub A hA)) = arRank A :=
      (termEquiv_arRank (Classical.choose_spec (hSub A hA)).2).symm
    have hCast : ∀ {n1 n2 : Nat} (heq : n1 = n2) (c : ClosedH0 Δ 0 (O_nat (2 * n1 + 2))),
        ClosedH0Charged c s → ClosedH0Charged (heq ▸ c) s := by
      intro n1 n2 heq c hc; subst heq; exact hc
    apply hCast
    exact closedH0Charged_arTermEquivId (arRank (Classical.choose (hSub A hA)))
      (Classical.choose (hSub A hA)) (negC (Classical.choose (hSub (negC A) hNeg)))
      (Nat.le_refl _) _ _ _ _ _ s h.1 (by rw [hRankEq]; exact h.2)
  | idS A ξ hAr hCl hC2 hWT hNeg hComp =>
    simp only [closedH0MapTermEquiv]
    have hRankLt : arRank (Classical.choose (hSub (compC A ξ) hComp)) < arRank A := by
      rw [← termEquiv_arRank (Classical.choose_spec (hSub (compC A ξ) hComp)).2]
      exact ar_part hAr hWT
    refine ⟨h.1, gallierN_O_nat_le_D_cubic h.1 h.2.1 (by decide),
            Nat.le_trans h.2.2 (P_env_ge_self s), ?_⟩
    exact closedH0Charged_arTermEquivId _ _ _ (Nat.le_refl _) _ _ _ _ _ (P_env s)
      (Nat.le_trans h.1 (P_env_ge_self s))
      (Nat.le_trans (by omega) (Nat.le_trans h.2.1 (P_env_ge_self s)))
  | rep c _ _ _ _ ih =>
    exact ⟨h.1, h.2.1, ih _ (P_env s) h.2.2⟩
  | conj A hIn hC2 hPos childSpec children hSubC hB hOrd ih =>
    exact ⟨h.1, h.2.1, fun ξ hWT' => ih ξ _ _ (P_env (s + chIdx ξ)) (h.2.2 ξ _)⟩
  | disj A ζ hIn hD2 hWT hPos c hSubC hB hOrd ih =>
    exact ⟨h.1, h.2.1, h.2.2.1, ih _ (P_env s) h.2.2.2⟩
  | cut C hC hPos c0 c1 hSub0 hSub1 hB0 hB1 hOrd0 hOrd1 ih0 ih1 =>
    exact ⟨h.1, h.2.1, h.2.2.1, ih0 _ (P_env s) h.2.2.2.1, ih1 _ (P_env s) h.2.2.2.2⟩

theorem closedH0Charged_weaken {Γ Δ : List CForm} {b : Nat} {α : NFOrd}
    (hSub : Subseq Γ Δ) (d : ClosedH0 Γ b α) (s : Nat) (h : ClosedH0Charged d s) :
    ClosedH0Charged (closedH0Weaken hSub d) s :=
  closedH0Charged_mapTermEquiv (subseqTE_of_subseq hSub) d s h

/-! ### 3.2 Environment Charge & Charged Compilation `chargedRWToClosedH0` -/

/-- Structural AST size of `TargetCalculus.NNFForm` (ignoring term lengths). -/
def rkSizeNNF : TC_NNFForm → Nat
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => 1
  | .and a b | .or a b => 1 + rkSizeNNF a + rkSizeNNF b
  | .all _ f | .ex _ f | .allSet _ f | .exSet _ f => 1 + rkSizeNNF f

theorem rkSizeNNF_le_nnfLen (f : TC_NNFForm) :
    rkSizeNNF f ≤ ProtocolC.TargetCalculus.nnfLen f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ =>
    simp [rkSizeNNF, ProtocolC.TargetCalculus.nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [rkSizeNNF, ProtocolC.TargetCalculus.nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
    simp only [rkSizeNNF, ProtocolC.TargetCalculus.nnfLen]; omega

theorem rkSizeNNF_dualNNF (f : TC_NNFForm) :
    rkSizeNNF (ProtocolC.TargetCalculus.dualNNF f) = rkSizeNNF f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [ProtocolC.TargetCalculus.dualNNF, rkSizeNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
    simp [ProtocolC.TargetCalculus.dualNNF, rkSizeNNF, ih]

theorem rkSizeNNF_substNNF (x : Nat) (t : TC_Term) (f : TC_NNFForm) :
    rkSizeNNF (ProtocolC.TargetCalculus.substNNF x t f) = rkSizeNNF f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [ProtocolC.TargetCalculus.substNNF, rkSizeNNF, ih1, ih2]
  | all y _ ih | ex y _ ih =>
    simp only [ProtocolC.TargetCalculus.substNNF]
    split
    · rfl
    · simp [rkSizeNNF, ih]
  | allSet _ _ ih | exSet _ _ ih =>
    simp [ProtocolC.TargetCalculus.substNNF, rkSizeNNF, ih]

theorem rkSizeNNF_substSetNNF (X Y : Nat) (f : TC_NNFForm) :
    rkSizeNNF (ProtocolC.TargetCalculus.substSetNNF X Y f) = rkSizeNNF f := by
  induction f with
  | eq _ _ | neq _ _ => rfl
  | mem _ _ | nmem _ _ =>
    simp only [ProtocolC.TargetCalculus.substSetNNF]; split <;> rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [ProtocolC.TargetCalculus.substSetNNF, rkSizeNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih =>
    simp [ProtocolC.TargetCalculus.substSetNNF, rkSizeNNF, ih]
  | allSet Z _ ih | exSet Z _ ih =>
    simp only [ProtocolC.TargetCalculus.substSetNNF]
    split
    · rfl
    · simp [rkSizeNNF, ih]

theorem rkSizeNNF_nnf_le (f : TC_Form) (pol : TC_Polarity) :
    rkSizeNNF (ProtocolC.TargetCalculus.nnf f pol) ≤ ProtocolC.TargetCalculus.asciiLen f := by
  induction f generalizing pol with
  | eq _ _ | mem _ _ =>
    cases pol <;> simp [ProtocolC.TargetCalculus.nnf, rkSizeNNF, ProtocolC.TargetCalculus.asciiLen] <;> omega
  | neg _ ih =>
    have := ih pol.flip
    simp only [ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.asciiLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
    have h1p := ih1 .pos; have h1n := ih1 .neg
    have h2p := ih2 .pos; have h2n := ih2 .neg
    cases pol <;> simp only [ProtocolC.TargetCalculus.nnf, rkSizeNNF, ProtocolC.TargetCalculus.asciiLen] <;> omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
    have hp := ih .pos; have hn := ih .neg
    cases pol <;> simp only [ProtocolC.TargetCalculus.nnf, rkSizeNNF, ProtocolC.TargetCalculus.asciiLen] <;> omega

theorem rkSizeNNF_substForm_le (x : Nat) (y : Nat) (f : TC_Form) :
    rkSizeNNF (ProtocolC.TargetCalculus.nnf (ProtocolC.TargetCalculus.substForm x (.var y) f) .pos) ≤
    ProtocolC.TargetCalculus.asciiLen f := by
  have hgen : ∀ (f : TC_Form) (pol : TC_Polarity),
      rkSizeNNF (ProtocolC.TargetCalculus.nnf (ProtocolC.TargetCalculus.substForm x (.var y) f) pol) ≤
      ProtocolC.TargetCalculus.asciiLen f := by
    intro f
    induction f with
    | eq _ _ | mem _ _ =>
      intro pol; cases pol <;>
        simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.nnf, rkSizeNNF,
              ProtocolC.TargetCalculus.asciiLen] <;> omega
    | neg _ ih =>
      intro pol; have := ih pol.flip
      simp only [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.nnf,
                 ProtocolC.TargetCalculus.asciiLen]; omega
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      intro pol
      have h1p := ih1 .pos; have h1n := ih1 .neg
      have h2p := ih2 .pos; have h2n := ih2 .neg
      cases pol <;>
        simp only [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.nnf, rkSizeNNF,
                   ProtocolC.TargetCalculus.asciiLen] <;> omega
    | all z _ ih | ex z _ ih =>
      intro pol
      have hp := ih .pos; have hn := ih .neg
      simp only [ProtocolC.TargetCalculus.substForm]
      split
      · exact rkSizeNNF_nnf_le _ pol
      · cases pol <;>
          simp only [ProtocolC.TargetCalculus.nnf, rkSizeNNF, ProtocolC.TargetCalculus.asciiLen] <;> omega
    | allSet _ _ ih | exSet _ _ ih =>
      intro pol
      have hp := ih .pos; have hn := ih .neg
      cases pol <;>
        simp only [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.nnf, rkSizeNNF,
                   ProtocolC.TargetCalculus.asciiLen] <;> omega
  exact hgen f .pos

/-- Bounding invariant on closing environments `(ηN, ηS)` at charge `s`. -/
def EnvBounded (ηN : NumEnv) (ηS : SetEnv) (s : Nat) : Prop :=
  (∀ x k, ηN x = some k → k + 1 ≤ s) ∧
  (∀ X P, ηS X = some P → rkSizeRef P ≤ s)

theorem envBounded_mono {ηN ηS s s'} (h : EnvBounded ηN ηS s) (hle : s ≤ s') :
    EnvBounded ηN ηS s' :=
  ⟨fun x k hk => Nat.le_trans (h.1 x k hk) hle,
   fun X P hP => Nat.le_trans (h.2 X P hP) hle⟩

theorem envBounded_default {s : Nat} (hs : 2 ≤ s) :
    EnvBounded defaultNumEnv defaultSetEnv s := by
  refine ⟨fun x k hk => ?_, fun X P hP => ?_⟩
  · simp [defaultNumEnv] at hk; subst hk; omega
  · simp [defaultSetEnv] at hP; subst hP; simp [EMPTY_PRED, rkSizeRef, rkSizeC]; omega

theorem envBounded_setN {ηN ηS s} (h : EnvBounded ηN ηS s) (x k : Nat) :
    EnvBounded (setN ηN x k) ηS (max s (k + 1)) := by
  refine ⟨fun y m hm => ?_, fun X P hP => Nat.le_trans (h.2 X P hP) (Nat.le_max_left _ _)⟩
  unfold setN at hm
  split at hm
  · cases hm; exact Nat.le_max_right _ _
  · exact Nat.le_trans (h.1 y m hm) (Nat.le_max_left _ _)

theorem envBounded_setS {ηN ηS s} (h : EnvBounded ηN ηS s) (X : Nat) (P : SetRef) :
    EnvBounded ηN (setS ηS X P) (max s (rkSizeRef P)) := by
  refine ⟨fun y m hm => Nat.le_trans (h.1 y m hm) (Nat.le_max_left _ _), fun Y Q hQ => ?_⟩
  unfold setS at hQ
  split at hQ
  · cases hQ; exact Nat.le_max_right _ _
  · exact Nat.le_trans (h.2 Y Q hQ) (Nat.le_max_left _ _)

theorem envBounded_maskN {ηN ηS s} (h : EnvBounded ηN ηS s) (x : Nat) :
    EnvBounded (maskN ηN x) ηS s := by
  refine ⟨fun y m hm => ?_, h.2⟩
  unfold maskN at hm
  split at hm
  · cases hm
  · exact h.1 y m hm

theorem envBounded_maskS {ηN ηS s} (h : EnvBounded ηN ηS s) (X : Nat) :
    EnvBounded ηN (maskS ηS X) s := by
  refine ⟨h.1, fun Y Q hQ => ?_⟩
  unfold maskS at hQ
  split at hQ
  · cases hQ
  · exact h.2 Y Q hQ

/-- Structural `rkSizeC` bound for `closeNNF` under bounded `ηS`:
    `rkSizeC (closeNNF ηN ηS f) ≤ rkSizeNNF f * (s + 1)`. -/
theorem rkSizeC_closeNNF_le {ηN : NumEnv} {ηS : SetEnv} {s : Nat}
    (hs1 : 1 ≤ s) (hS : ∀ X P, ηS X = some P → rkSizeRef P ≤ s) (f : TC_NNFForm) :
    rkSizeC (closeNNF ηN ηS f) ≤ rkSizeNNF f * (s + 1) := by
  induction f generalizing ηN ηS with
  | eq _ _ | neq _ _ =>
    simp only [closeNNF, rkSizeC, rkSizeNNF, Nat.one_mul]; omega
  | mem t X | nmem t X =>
    cases hX : ηS X with
    | none => simp [closeNNF, hX, rkSizeC, rkSizeRef, rkSizeNNF]; omega
    | some P => simp [closeNNF, hX, rkSizeC, rkSizeNNF]; have := hS X P hX; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    have h1 := ih1 (ηN := ηN) hS
    have h2 := ih2 (ηN := ηN) hS
    simp only [closeNNF, rkSizeC, rkSizeNNF]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | all x _ ih | ex x _ ih =>
    have h1 := ih (ηN := maskN ηN x) hS
    simp only [closeNNF, rkSizeC, rkSizeNNF]
    rw [Nat.add_mul, Nat.one_mul]; omega
  | allSet X _ ih | exSet X _ ih =>
    have hS' : ∀ Y P, maskS ηS X Y = some P → rkSizeRef P ≤ s := by
      intro Y P hP; unfold maskS at hP; split at hP; cases hP; exact hS Y P hP
    have h1 := ih (ηN := ηN) hS'
    simp only [closeNNF, rkSizeC, rkSizeNNF]
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Exact unshared evaluation bound on closed `TargetCalculus.Term`:
    `evalTerm (closeTerm ηN t) + 1 ≤ (s + 2) ^ (termLen t)`! -/
theorem evalTerm_closeTerm_le {ηN : NumEnv} {s : Nat}
    (hN : ∀ x k, ηN x = some k → k + 1 ≤ s) (t : TC_Term) :
    evalTerm (closeTerm ηN t) + 1 ≤ (s + 2) ^ ProtocolC.TargetCalculus.termLen t := by
  induction t with
  | zero =>
    simp [closeTerm, evalTerm, ProtocolC.TargetCalculus.termLen]
  | var x =>
    have hpos : 1 ≤ ProtocolC.TargetCalculus.termLen (.var x) :=
      ProtocolC.TargetCalculus.termLen_pos (.var x)
    have hpow : s + 2 ≤ (s + 2) ^ ProtocolC.TargetCalculus.termLen (.var x) := by
      calc s + 2 = (s + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (s + 2) ^ ProtocolC.TargetCalculus.termLen (.var x) :=
          Nat.pow_le_pow_right (by omega) hpos
    simp only [closeTerm]
    cases hx : ηN x with
    | none => simp only [evalTerm]; omega
    | some k =>
      have hk := hN x k hx
      simp only [evalTerm]; omega
  | succ t ih =>
    simp only [closeTerm, evalTerm, ProtocolC.TargetCalculus.termLen]
    rw [Nat.add_comm 1 (ProtocolC.TargetCalculus.termLen t), Nat.pow_succ]
    have h2 : evalTerm (closeTerm ηN t) + 1 + 1 ≤ (evalTerm (closeTerm ηN t) + 1) * (s + 2) := by
      have hmul : (evalTerm (closeTerm ηN t) + 1) * 2 ≤ (evalTerm (closeTerm ηN t) + 1) * (s + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    exact Nat.le_trans h2 (Nat.mul_le_mul_right (s + 2) ih)
  | add t1 t2 ih1 ih2 =>
    simp only [closeTerm, evalTerm, ProtocolC.TargetCalculus.termLen]
    have h1 : evalTerm (closeTerm ηN t1) + evalTerm (closeTerm ηN t2) + 1 ≤
        (evalTerm (closeTerm ηN t1) + 1) * (evalTerm (closeTerm ηN t2) + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have h2 := Nat.mul_le_mul ih1 ih2
    rw [← Nat.pow_add] at h2
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.pow_le_pow_right (by omega) (by omega)))
  | mul t1 t2 ih1 ih2 =>
    simp only [closeTerm, evalTerm, ProtocolC.TargetCalculus.termLen]
    have h1 : evalTerm (closeTerm ηN t1) * evalTerm (closeTerm ηN t2) + 1 ≤
        (evalTerm (closeTerm ηN t1) + 1) * (evalTerm (closeTerm ηN t2) + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have h2 := Nat.mul_le_mul ih1 ih2
    rw [← Nat.pow_add] at h2
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Bundled charged `ClosedH0` derivation `{ deriv // ClosedH0Charged deriv s }`. -/
abbrev ChargedH0 (Γ : List CForm) (b : Nat) (α : NFOrd) (s : Nat) :=
  { d : ClosedH0 Γ b α // ClosedH0Charged d s }

private theorem groupWidth_mem_le {w : Nat} {ws : List Nat} (hw : w ∈ ws) :
    w ≤ ProtocolC.TargetCalculus.groupWidth ws := by
  have hfold : ∀ (l : List Nat) (acc : Nat), w ∈ l → w ≤ l.foldl (· + ·) acc := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons a as ih =>
      intro acc h
      have hge : ∀ (xs : List Nat) (x : Nat), x ≤ xs.foldl (· + ·) x := by
        intro xs
        induction xs with
        | nil => intro x; exact Nat.le_refl _
        | cons y ys ihy => intro x; simp only [List.foldl]; exact Nat.le_trans (by omega) (ihy (x + y))
      simp only [List.foldl]
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.le_trans (by omega : w ≤ acc + w) (hge as (acc + w))
      · exact ih (acc + a) hm
  unfold ProtocolC.TargetCalculus.groupWidth
  have := hfold ws 0 hw
  omega

/-- Helper: `omega` + `O_omegaPowTimes` positivity & strict order lemmas reused from `RWToClosedH0`. -/
private theorem ch_omega_times_pos (b h : Nat) :
    ordLt O_zero (O_omegaPowTimes (O_nat (b + 1)) (h + 2)) :=
  omegaPowTimes_lt_exp (nat_ord_lt (by omega : 0 < b + 1)) 0 (by omega)

private theorem ch_omega_plus_pos (c : Nat) :
    ordLt O_zero (nsum (mkOmegaPow O_one) (O_nat c)) := by
  apply O_zero_lt_of_nonempty
  intro hnil
  have hne := ordLt_insertTerm_self (t := .omegaPow [.omegaPow []]) (l := (O_nat c).val) (O_nat c).hNF
  have hEq : (nsum (mkOmegaPow O_one) (O_nat c)).val =
             insertTerm (.omegaPow [.omegaPow []]) (O_nat c).val := rfl
  rw [hnil] at hEq
  rw [← hEq] at hne
  unfold rawLt at hne
  cases hv : (O_nat c).val with
  | nil => rw [hv, cmpOrd_nil_nil] at hne; cases hne
  | cons _ _ => rw [hv, cmpOrd_cons_nil] at hne; cases hne

private theorem ch_nat_lt_omega_plus (m c : Nat) :
    ordLt (O_nat m) (nsum (mkOmegaPow O_one) (O_nat c)) := by
  have h1 := nat_lt_omega m
  cases c with
  | zero =>
    change ordLt (O_nat m) (nsum (mkOmegaPow O_one) O_zero)
    rw [nsum_zero_right]; exact h1
  | succ k => exact ordLt_trans h1 (lt_nsum_of_pos (mkOmegaPow O_one) (nat_ord_lt (by omega : 0 < k + 1)))

private theorem ch_omega_plus_lt_omega_two (c : Nat) :
    ordLt (nsum (mkOmegaPow O_one) (O_nat c)) (O_omegaPowTimes (O_nat 1) 2) := by
  have hEq : O_omegaPowTimes (O_nat 1) 2 = nsum (mkOmegaPow O_one) (mkOmegaPow O_one) := by
    have hO1 : O_nat 1 = O_one := by
      cases h1 : O_nat 1; cases h2 : O_one
      have hv : (O_nat 1).val = O_one.val := rfl
      rw [h1, h2] at hv; simp only at hv; subst hv; rfl
    change nsum (nsum O_zero (mkOmegaPow (O_nat 1))) (mkOmegaPow (O_nat 1)) = _
    rw [nsum_zero_left, hO1]
  rw [hEq]
  exact nsum_lt_right (mkOmegaPow O_one) (nat_lt_omega c)

private theorem ch_omega_plus_lt_omegaPowTimes (c e m : Nat) (he : 1 ≤ e) (hm : 2 ≤ m) :
    ordLt (nsum (mkOmegaPow O_one) (O_nat c)) (O_omegaPowTimes (O_nat e) m) := by
  have h1 := ch_omega_plus_lt_omega_two c
  by_cases he1 : e = 1
  · subst he1
    by_cases hm2 : m = 2
    · subst hm2; exact h1
    · exact ordLt_trans h1 (omegaPowTimes_lt_coeff (O_nat 1) (by omega))
  · have h2 : ordLt (O_omegaPowTimes (O_nat 1) 2) (O_omegaPowTimes (O_nat e) m) :=
      omegaPowTimes_lt_exp (nat_ord_lt (by omega)) 2 (by omega)
    exact ordLt_trans h1 h2

/-- **Charged `CA` Gadget**: produces `ClosedH0` + `ClosedH0Charged` simultaneously! -/
def charged_ca {Γ : List CForm} {ηN : NumEnv} {ηS : SetEnv} {s : Nat}
    (hVal : ValidEnv ηN ηS) (hEnv : EnvBounded ηN ηS s) (hs : 2 ≤ s)
    (x : Nat) (matrix : TC_Form) (U : Nat)
    (harith : ProtocolC.TargetCalculus.isArithmetic matrix = true)
    (hU_fresh : U ∉ ProtocolC.TargetCalculus.allSetVars matrix)
    (hMatLen : ProtocolC.TargetCalculus.asciiLen matrix ≤ s)
    (hIn : closeNNF ηN ηS (ProtocolC.TargetCalculus.nnf (ProtocolC.TargetCalculus.compForm x matrix U) .pos) ∈ Γ) :
    ChargedH0 Γ 0 (O_omegaPowTimes (O_nat 1) 2) s := by
  let M_nnf := ProtocolC.TargetCalculus.nnf matrix .pos
  let M_x := closeNNF (maskN ηN x) ηS M_nnf
  let P : SetRef := .pred x M_x
  have hM_arith : ProtocolC.TargetCalculus.isArithmeticNNF M_nnf = true := by
    dsimp [M_nnf]; rw [isArithmeticNNF_nnf]; exact harith
  have hHighMx : highRank M_x = 0 := by
    dsimp [M_x]; rw [highRank_closeNNF]; exact highRankNNF_eq_zero_of_isArithmetic hM_arith
  have hNoFreeMx : noFreeSetVar M_x = true :=
    noFreeSetVar_closeNNF_arith hM_arith (fun W _ => hVal.2 W)
  have hRkMx : rkSizeC M_x ≤ s * (s + 1) := by
    have h1 := rkSizeC_closeNNF_le (ηN := maskN ηN x) (by omega) hEnv.2 M_nnf
    have h2 := rkSizeNNF_nnf_le matrix .pos
    exact Nat.le_trans h1 (Nat.mul_le_mul_right (s + 1) (Nat.le_trans h2 hMatLen))
  have hChP : chIdx (.pred x M_x) ≤ P_env s := by
    simp only [chIdx]
    exact Nat.le_trans (by omega : 1 + rkSizeC M_x ≤ 1 + s * (s + 1))
      (linear_quad_le_P_env (Nat.le_refl s) (Nat.le_refl (s + 1)))
  let c_ca := closeNNF ηN ηS (ProtocolC.TargetCalculus.nnf (ProtocolC.TargetCalculus.compForm x matrix U) .pos)
  have hU_not_free : U ∉ ProtocolC.TargetCalculus.freeSetVarsNNF M_nnf := by
    intro hmem
    rw [ProtocolC.TargetCalculus.mem_freeSetVarsNNF_nnf] at hmem
    exact hU_fresh (ProtocolC.TargetCalculus.freeSetVars_subset_allSetVars hmem)
  have hMaskU : closeNNF (maskN ηN x) (maskS ηS U) M_nnf = M_x := by
    apply closeNNF_coincide
    · intro _ _; rfl
    · intro Y hY
      have hYU : Y ≠ U := fun heq => hU_not_free (heq ▸ hY)
      simp [maskS, hYU]
  have hc_ca_eq : c_ca = .exSet U (.allNum x (.conj
      (.disj (negC M_x) (.mem (.var x) (.var U)))
      (.disj (.nmem (.var x) (.var U)) M_x))) := by
    dsimp [c_ca, ProtocolC.TargetCalculus.compForm, ProtocolC.TargetCalculus.nnf, closeNNF]
    have hNeg : ProtocolC.TargetCalculus.nnf matrix .neg = ProtocolC.TargetCalculus.dualNNF M_nnf := by
      dsimp [M_nnf]; rw [ProtocolC.TargetCalculus.dualNNF_nnf]; rfl
    have hXm : maskN ηN x x = none := by simp [maskN]
    have hUm : maskS ηS U U = none := by simp [maskS]
    rw [hNeg, closeNNF_dualNNF, hMaskU]
    simp [closeTerm, hXm, hUm]
  have hSubstU_Mx : substSetC U P M_x = M_x := by
    calc substSetC U P M_x
        = substSetC U P (closeNNF (maskN ηN x) (maskS ηS U) M_nnf) := by rw [hMaskU]
      _ = closeNNF (maskN ηN x) (setS ηS U P) M_nnf :=
          closeNNF_substSetC (maskN ηN x) (validEnv_onlyPreds hVal) U P M_nnf
      _ = M_x := closeNNF_setS_not_mem hU_not_free
  have hComp0 : compC c_ca (.pred x M_x) =
      .allNum x (.conj (.disj (negC M_x) (.mem (.var x) P))
                       (.disj (.nmem (.var x) P) M_x)) := by
    rw [hc_ca_eq]
    simp only [compC, substSetC, beq_self_eq_true, ↓reduceIte, ← negC_substSetC, hSubstU_Mx, P]
  let c_all := compC c_ca (.pred x M_x)
  have hD2_ca : isDisj2 c_ca = true := by rw [hc_ca_eq]; rfl
  have hWT_ca : WellTypedIdx c_ca (.pred x M_x) := by rw [hc_ca_eq]; exact ⟨hHighMx, hNoFreeMx⟩
  have hC2_all : isConj2 c_all = true := by dsimp [c_all]; rw [hComp0]; rfl
  -- Step 1: Build `.rep` (ω·2 → ω+7)
  refine ⟨.rep (.disj c_ca (.pred x M_x) hIn hD2_ca hWT_ca (ch_omega_plus_pos 7)
    (.conj c_all (List.mem_cons_self ..) hC2_all (ch_omega_plus_pos 6)
      (fun ξ => match ξ with
        | .num n => (compC c_all (.num n) :: c_all :: Γ, 0, O_nat (2 * arRank (substNumC x n M_x) + 8))
        | _ => (c_all :: Γ, 0, O_zero))
      (fun ξ hWT1 => by
        dsimp [c_all] at hWT1; rw [hComp0] at hWT1
        cases ξ with
        | num n =>
          let M_n := substNumC x n M_x
          have hHighMn : highRank M_n = 0 := by dsimp [M_n]; rw [highRank_substNumC]; exact hHighMx
          have hNoFreeMn : noFreeSetVar M_n = true := by dsimp [M_n]; rw [noFreeSetVar_substNumC]; exact hNoFreeMx
          have hComp1 : compC c_all (.num n) =
              .conj (.disj (negC M_n) (.mem (.num n) P)) (.disj (.nmem (.num n) P) M_n) := by
            dsimp [c_all]; rw [hComp0]
            simp [compC, substNumC, substTerm, negC_substNumC, M_n]
          let c_iff := compC c_all (.num n)
          have hC2_iff : isConj2 c_iff = true := by dsimp [c_iff]; rw [hComp1]; rfl
          let Γ2 := c_iff :: c_all :: Γ
          refine .conj c_iff (List.mem_cons_self ..) hC2_iff
            (nat_ord_lt (by dsimp [M_n]; omega : 0 < 2 * arRank M_n + 8))
            (fun ξ2 => (compC c_iff ξ2 :: Γ2, 0, O_nat (2 * arRank M_n + 7)))
            (fun ξ2 hWT2 => ?_)
            (fun _ _ => subseq_refl _)
            (fun _ _ => Nat.le_refl 0)
            (fun _ _ => nat_ord_lt (by dsimp [M_n]; omega))
          dsimp [c_iff] at hWT2; rw [hComp1] at hWT2
          cases ξ2 with
          | bit d =>
            cases d with
            | false =>
              let imp0 := compC c_iff (.bit false)
              have hImp0 : imp0 = .disj (negC M_n) (.mem (.num n) P) := by
                dsimp [imp0, c_iff]; rw [hComp1]; rfl
              have hD2_0 : isDisj2 imp0 = true := by rw [hImp0]; rfl
              have hWT_0a : WellTypedIdx imp0 (.bit false) := by rw [hImp0]; trivial
              have hWT_0b : WellTypedIdx imp0 (.bit true) := by rw [hImp0]; trivial
              have hComp0a : compC imp0 (.bit false) = negC M_n := by rw [hImp0]; rfl
              have hComp0b : compC imp0 (.bit true) = .mem (.num n) P := by rw [hImp0]; rfl
              exact .disj imp0 (.bit false) (List.mem_cons_self ..) hD2_0 hWT_0a
                (nat_ord_lt (by omega : 0 < 2 * arRank M_n + 7))
                (.disj imp0 (.bit true) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hD2_0 hWT_0b
                  (nat_ord_lt (by omega : 0 < 2 * arRank M_n + 6))
                  (.conj (.mem (.num n) P)
                    (by rw [← hComp0b]; exact List.mem_cons_self ..) rfl
                    (nat_ord_lt (by omega : 0 < 2 * arRank M_n + 5))
                    (fun _ => (M_n :: compC imp0 (.bit true) :: compC imp0 (.bit false) :: imp0 :: Γ2,
                               0, O_nat (2 * arRank M_n + 2)))
                    (fun _ _ => .id M_n hHighMn hNoFreeMn (List.mem_cons_self ..)
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rw [← hComp0a]; exact List.mem_cons_self ..))))
                    (fun ξ3 hWT3 => by
                      cases ξ3 <;> simp [P, WellTypedIdx] at hWT3
                      simp [compC, P, evalTerm, M_n]; exact subseq_refl _)
                    (fun _ _ => Nat.le_refl 0)
                    (fun _ _ => nat_ord_lt (by omega)))
                  (subseq_refl _) (Nat.le_refl 0) (nat_ord_lt (by omega)))
                (subseq_refl _) (Nat.le_refl 0) (nat_ord_lt (by omega))
            | true =>
              let imp1 := compC c_iff (.bit true)
              have hImp1 : imp1 = .disj (.nmem (.num n) P) M_n := by
                dsimp [imp1, c_iff]; rw [hComp1]; rfl
              have hD2_1 : isDisj2 imp1 = true := by rw [hImp1]; rfl
              have hWT_1a : WellTypedIdx imp1 (.bit false) := by rw [hImp1]; trivial
              have hWT_1b : WellTypedIdx imp1 (.bit true) := by rw [hImp1]; trivial
              have hComp1a : compC imp1 (.bit false) = .nmem (.num n) P := by rw [hImp1]; rfl
              have hComp1b : compC imp1 (.bit true) = M_n := by rw [hImp1]; rfl
              exact .disj imp1 (.bit false) (List.mem_cons_self ..) hD2_1 hWT_1a
                (nat_ord_lt (by omega : 0 < 2 * arRank M_n + 7))
                (.disj imp1 (.bit true) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hD2_1 hWT_1b
                  (nat_ord_lt (by omega : 0 < 2 * arRank M_n + 6))
                  (.disj (.nmem (.num n) P) .unit
                    (by rw [← hComp1a]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl hHighMx
                    (nat_ord_lt (by omega : 0 < 2 * arRank M_n + 5))
                    (.id (Γ := compC (.nmem (.num n) P) .unit :: compC imp1 (.bit true) :: compC imp1 (.bit false) :: imp1 :: Γ2)
                      M_n hHighMn hNoFreeMn
                      (List.mem_cons_of_mem _ (by rw [← hComp1b]; exact List.mem_cons_self ..))
                      (by
                        have hEqN : compC (.nmem (.num n) P) .unit = negC M_n := by
                          simp [compC, P, evalTerm, M_n]
                        rw [← hEqN]; exact List.mem_cons_self ..))
                    (subseq_refl _)
                    (Nat.le_refl 0) (nat_ord_lt (by omega)))
                  (subseq_refl _) (Nat.le_refl 0) (nat_ord_lt (by omega)))
                (subseq_refl _) (Nat.le_refl 0) (nat_ord_lt (by omega))
          | _ => simp [WellTypedIdx] at hWT2
        | _ => simp [WellTypedIdx] at hWT1)
      (fun ξ hWT1 => by dsimp [c_all] at hWT1; rw [hComp0] at hWT1; cases ξ <;> simp [WellTypedIdx] at hWT1; exact subseq_refl _)
      (fun ξ hWT1 => by dsimp [c_all] at hWT1; rw [hComp0] at hWT1; cases ξ <;> simp [WellTypedIdx] at hWT1; exact Nat.le_refl 0)
      (fun ξ hWT1 => by dsimp [c_all] at hWT1; rw [hComp0] at hWT1; cases ξ <;> simp [WellTypedIdx] at hWT1; exact ch_nat_lt_omega_plus _ 6))
    (subseq_refl _) (Nat.le_refl 0) (nsum_lt_right _ (nat_ord_lt (by omega : 6 < 7))))
    (subseq_refl Γ) (Nat.le_refl 0) (ch_omega_plus_lt_omega_two 7) (ch_omega_times_pos 0 0), ?_⟩
  -- Prove `ClosedH0Charged` directly!
  have hs1 : 2 ≤ P_env s := Nat.le_trans hs (P_env_ge_self _)
  have hs2 : 2 ≤ P_env (P_env s) := Nat.le_trans hs1 (P_env_ge_self _)
  refine ⟨hs, gallierN_raw_ord_le_D_cubic (by omega) (by omega),
          hs1, gallierN_omega_plus_le_D_cubic (by decide),
          Nat.le_trans hChP (P_env_ge_self _),
          hs2, gallierN_omega_plus_le_D_cubic (by decide), fun ξ hWT1 => ?_⟩
  dsimp [c_all] at hWT1; rw [hComp0] at hWT1
  cases ξ with
  | num n =>
    have hs3 : 2 ≤ P_env (P_env (P_env s) + chIdx (.num n)) :=
      Nat.le_trans hs2 (Nat.le_trans (by omega) (P_env_ge_self _))
    have hArMn : arRank (substNumC x n M_x) ≤ P_env (P_env (P_env s) + chIdx (.num n)) := by
      rw [arRank_substNumC]
      have h1 := arRank_le_rkSizeC M_x
      have h2 : rkSizeC M_x ≤ P_env s := by
        simp only [chIdx] at hChP; omega
      exact Nat.le_trans h1 (Nat.le_trans h2
        (Nat.le_trans (P_env_ge_self _) (Nat.le_trans (by omega) (P_env_ge_self _))))
    refine ⟨hs3, gallierN_O_nat_le_D_cubic hs3 hArMn (by decide), fun ξ2 hWT2 => ?_⟩
    have hComp1 : compC c_all (.num n) =
        .conj (.disj (negC (substNumC x n M_x)) (.mem (.num n) P))
              (.disj (.nmem (.num n) P) (substNumC x n M_x)) := by
      dsimp [c_all]; rw [hComp0]; simp [compC, substNumC, substTerm, negC_substNumC]
    dsimp [c_all] at hWT2; rw [hComp1] at hWT2
    cases ξ2 with
    | bit d =>
      have hs4 : 2 ≤ P_env (P_env (P_env (P_env s) + chIdx (.num n)) + chIdx (.bit d)) :=
        Nat.le_trans hs3 (Nat.le_trans (by omega) (P_env_ge_self _))
      have hAr4 : arRank (substNumC x n M_x) ≤
          P_env (P_env (P_env (P_env s) + chIdx (.num n)) + chIdx (.bit d)) :=
        Nat.le_trans hArMn (Nat.le_trans (by omega) (P_env_ge_self _))
      have hs5 : 2 ≤ P_env (P_env (P_env (P_env (P_env s) + chIdx (.num n)) + chIdx (.bit d))) :=
        Nat.le_trans hs4 (P_env_ge_self _)
      have hAr5 := Nat.le_trans hAr4 (P_env_ge_self _)
      have hs6 : 2 ≤ P_env (P_env (P_env (P_env (P_env (P_env s) + chIdx (.num n)) + chIdx (.bit d)))) :=
        Nat.le_trans hs5 (P_env_ge_self _)
      have hAr6 := Nat.le_trans hAr5 (P_env_ge_self _)
      cases d with
      | false =>
        refine ⟨hs4, gallierN_O_nat_le_D_cubic hs4 hAr4 (by decide),
                Nat.le_trans (by decide : 1 ≤ 2) hs5,
                hs5, gallierN_O_nat_le_D_cubic hs5 hAr5 (by decide),
                Nat.le_trans (by decide : 1 ≤ 2) hs6,
                hs6, gallierN_O_nat_le_D_cubic hs6 hAr6 (by decide), fun ξ3 _ => ?_⟩
        exact ⟨Nat.le_trans hs6 (Nat.le_trans (by omega) (P_env_ge_self _)),
               Nat.le_trans hAr6 (Nat.le_trans (by omega) (P_env_ge_self _))⟩
      | true =>
        have hs7 := Nat.le_trans hs6 (P_env_ge_self _)
        have hAr7 := Nat.le_trans hAr6 (P_env_ge_self _)
        exact ⟨hs4, gallierN_O_nat_le_D_cubic hs4 hAr4 (by decide),
               Nat.le_trans (by decide : 1 ≤ 2) hs5,
               hs5, gallierN_O_nat_le_D_cubic hs5 hAr5 (by decide),
               Nat.le_trans (by decide : 1 ≤ 2) hs6,
               hs6, gallierN_O_nat_le_D_cubic hs6 hAr6 (by decide),
               Nat.le_trans (by decide : 1 ≤ 2) hs7,
               hs7, hAr7⟩
    | _ => simp [WellTypedIdx] at hWT2
  | _ => simp [WellTypedIdx] at hWT1

/-- **Charged `IA` Chain Helper** (`IA_Chain → IA_And → Id`). -/
private def charged_iaChain (x : Nat) (P : SetRef) (hArP : isArPredRef P = true) :
    ∀ (n s : Nat) {Γ : List CForm},
      2 ≤ s → arRank (.mem (.num 0) P) ≤ s → n ≤ s →
      CForm.nmem (.num 0) P ∈ Γ →
      CForm.exNum x (.conj (.mem (.var x) P) (.nmem (.succ (.var x)) P)) ∈ Γ →
      CForm.mem (.num n) P ∈ Γ →
      ChargedH0 Γ 0 (O_nat (2 * arRank (.mem (.num 0) P) + 3 + 2 * n)) s
  | 0, s, Γ, hs, hrP, _, h0, _, hMem =>
    ⟨.rep (.id (.mem (.num 0) P) rfl hArP hMem h0)
      (subseq_refl Γ) (Nat.le_refl 0)
      (nat_ord_lt (by omega : 2 * arRank (.mem (.num 0) P) + 2 < 2 * arRank (.mem (.num 0) P) + 3 + 2 * 0))
      (nat_ord_lt (by omega : 0 < 2 * arRank (.mem (.num 0) P) + 3 + 2 * 0)),
     by refine ⟨hs, gallierN_iaChain_le_D_cubic hs hrP (by omega),
          Nat.le_trans hs (P_env_ge_self _), Nat.le_trans hrP (P_env_ge_self _)⟩⟩
  | k + 1, s, Γ, hs, hrP, hk, h0, hStep, hMem => by
    let rP := arRank (.mem (.num 0) P)
    let negStep := CForm.exNum x (.conj (.mem (.var x) P) (.nmem (.succ (.var x)) P))
    let inst := CForm.conj (.mem (.num k) P) (.nmem (.succ (.num k)) P)
    have hCompStep : compC negStep (.num k) = inst := by
      simp [negStep, inst, compC, substNumC, substTerm]
    have hs1 : 2 ≤ P_env s := Nat.le_trans hs (P_env_ge_self _)
    have hrP1 : rP ≤ P_env s := Nat.le_trans hrP (P_env_ge_self _)
    have hk1 : k + 1 ≤ P_env s := Nat.le_trans hk (P_env_ge_self _)
    have hRec := charged_iaChain x P hArP k (P_env (P_env s + chIdx (.bit false)))
      (Γ := .mem (.num k) P :: compC negStep (.num k) :: Γ)
      (Nat.le_trans hs1 (Nat.le_trans (by omega) (P_env_ge_self _)))
      (Nat.le_trans hrP1 (Nat.le_trans (by omega) (P_env_ge_self _)))
      (Nat.le_trans (by omega : k ≤ k + 1) (Nat.le_trans hk1 (Nat.le_trans (by omega) (P_env_ge_self _))))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h0))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hStep))
      (List.mem_cons_self ..)
    have hTE : TermEquiv (.mem (.num (k + 1)) P) (.mem (.succ (.num k)) P) :=
      ⟨fun _ => rfl, setRefEquiv_refl P⟩
    let hRight : ClosedH0 (.nmem (.succ (.num k)) P :: compC negStep (.num k) :: Γ) 0 (O_nat (2 * rP + 2)) :=
      arTermEquivId (arRank (.mem (.num (k + 1)) P))
        (.mem (.num (k + 1)) P) (.mem (.succ (.num k)) P) (Nat.le_refl _) rfl hArP hTE
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hMem))
        (List.mem_cons_self ..)
    refine ⟨.disj negStep (.num k) hStep rfl trivial
      (nat_ord_lt (by omega : 0 < 2 * rP + 3 + 2 * (k + 1)))
      (.conj inst (by rw [← hCompStep]; exact List.mem_cons_self ..) rfl
        (nat_ord_lt (by omega : 0 < 2 * rP + 2 + 2 * (k + 1)))
        (fun ξ => match ξ with
          | .bit false => (.mem (.num k) P :: compC negStep (.num k) :: Γ, 0, O_nat (2 * rP + 3 + 2 * k))
          | .bit true => (.nmem (.succ (.num k)) P :: compC negStep (.num k) :: Γ, 0, O_nat (2 * rP + 2))
          | _ => (Γ, 0, O_zero))
        (fun ξ hWT => match ξ with
          | .bit false => hRec.1
          | .bit true => hRight
          | .num _ | .pred _ _ | .unit => False.elim hWT)
        (fun ξ hWT => by cases ξ with | bit b => cases b <;> simp [inst, compC, subseq_refl] | _ => cases hWT)
        (fun ξ hWT => by cases ξ with | bit b => cases b <;> exact Nat.le_refl 0 | _ => cases hWT)
        (fun ξ hWT => by cases ξ with | bit b => cases b <;> exact nat_ord_lt (by omega) | _ => cases hWT))
      (subseq_refl _) (Nat.le_refl 0)
      (nat_ord_lt (by omega : 2 * rP + 2 + 2 * (k + 1) < 2 * rP + 3 + 2 * (k + 1))), ?_⟩
    have hGallAnd : ProtocolC.A2LifetimeRank28.gallierN (toR28 (O_nat (2 * rP + 2 + 2 * (k + 1)))) ≤ D_cubic (P_env s) := by
      have hlt := gallierN_toR28_O_nat_le (2 * rP + 2 + 2 * (k + 1))
      have hge := gallierN_iaChain_le_D_cubic hs1 hrP1 hk1
      have hlt2 := gallierN_toR28_O_nat_le (2 * rP + 3 + 2 * (k + 1))
      unfold D_cubic ProtocolC.A2LifetimeRank28.D_cubic at hge ⊢
      have hbase : 8 * P_env s ≤ (4 * P_env s + 6) * ((P_env s + 6) * (P_env s + 1) + 8) := by
        have h2 : 2 * (4 * P_env s + 6) ≤ (4 * P_env s + 6) * ((P_env s + 6) * (P_env s + 1) + 8) := by
          rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      omega
    refine ⟨hs, gallierN_iaChain_le_D_cubic hs hrP hk, hk1,
            hs1, hGallAnd, fun ξ hWT => ?_⟩
    cases ξ with
    | bit b =>
      cases b
      · exact hRec.2
      · dsimp only
        dsimp only [hRight]
        exact closedH0Charged_arTermEquivId (arRank (.mem (.num (k + 1)) P))
          (.mem (.num (k + 1)) P) (.mem (.succ (.num k)) P) (Nat.le_refl _) rfl hArP hTE _ _ _
          (Nat.le_trans hs1 (Nat.le_trans (by omega) (P_env_ge_self _)))
          (Nat.le_trans hrP1 (Nat.le_trans (by omega) (P_env_ge_self _)))
    | _ => cases hWT

/-- **Charged `IA` Gadget**: produces `ClosedH0` + `ClosedH0Charged` simultaneously! -/
def charged_ia {Γ : List CForm} {ηN : NumEnv} {ηS : SetEnv} {s : Nat} (hs : 2 ≤ s)
    (x U : Nat) (hIn : closeNNF ηN ηS (ProtocolC.TargetCalculus.inductionForm x U) ∈ Γ) :
    ChargedH0 Γ 0 (O_omegaPowTimes (O_nat 1) 2) s := by
  let c_ia := closeNNF ηN ηS (ProtocolC.TargetCalculus.inductionForm x U)
  have hc_ia_eq : c_ia =
      .allSet U (.disj (.disj (.nmem (.num 0) (.var U))
                              (.exNum x (.conj (.mem (.var x) (.var U))
                                               (.nmem (.succ (.var x)) (.var U)))))
                       (.allNum x (.mem (.var x) (.var U)))) := by
    dsimp [c_ia, ProtocolC.TargetCalculus.inductionForm, ProtocolC.TargetCalculus.nnf,
           ProtocolC.TargetCalculus.Polarity.flip, closeNNF]
    have hXm : maskN ηN x x = none := by simp [maskN]
    have hU : maskS ηS U U = none := by simp [maskS]
    simp [closeTerm, hXm, hU]
  have hC2_ia : isConj2 c_ia = true := by rw [hc_ia_eq]; rfl
  let buildChild : ∀ (ξ : Idx) (hWT : WellTypedIdx c_ia ξ),
      ChargedH0 (compC c_ia ξ :: Γ) 0 (nsum (mkOmegaPow O_one) (O_nat 6)) (P_env (P_env s + chIdx ξ)) := by
    intro ξ hWT
    rw [hc_ia_eq] at hWT
    cases ξ with
    | pred j φ =>
      let P : SetRef := .pred j φ
      have hArP : isArPredRef P = true := by simp [P, isArPredRef, hWT.1, hWT.2]
      let d1 := compC c_ia (.pred j φ)
      let d2 := CForm.disj (.nmem (.num 0) P)
                  (.exNum x (.conj (.mem (.var x) P) (.nmem (.succ (.var x)) P)))
      let aAll := CForm.allNum x (.mem (.var x) P)
      have hd1 : d1 = .disj d2 aAll := by
        dsimp [d1]; rw [hc_ia_eq]; simp [d2, aAll, P, compC, substSetC]
      have hD2_1 : isDisj2 d1 = true := by rw [hd1]; rfl
      have hWT_1a : WellTypedIdx d1 (.bit false) := by rw [hd1]; trivial
      have hWT_1b : WellTypedIdx d1 (.bit true) := by rw [hd1]; trivial
      have hComp1a : compC d1 (.bit false) = d2 := by rw [hd1]; rfl
      have hComp1b : compC d1 (.bit true) = aAll := by rw [hd1]; rfl
      let Γ5 := compC d2 (.bit true) :: compC d2 (.bit false) :: compC d1 (.bit true) ::
                compC d1 (.bit false) :: d1 :: Γ
      have hAllIn : aAll ∈ Γ5 := by
        dsimp [Γ5]; rw [← hComp1b]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h0In : CForm.nmem (.num 0) P ∈ Γ5 := List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hStepIn : CForm.exNum x (.conj (.mem (.var x) P) (.nmem (.succ (.var x)) P)) ∈ Γ5 := List.mem_cons_self ..
      let s1 := P_env (P_env s + chIdx (.pred j φ))
      let s2 := P_env s1
      let s3 := P_env s2
      let s4 := P_env s3
      let s5 := P_env s4
      have hs1 : 2 ≤ s1 := Nat.le_trans hs (Nat.le_trans (P_env_ge_self _) (Nat.le_trans (by omega) (P_env_ge_self _)))
      have hs2 : 2 ≤ s2 := Nat.le_trans hs1 (P_env_ge_self _)
      have hs3 : 2 ≤ s3 := Nat.le_trans hs2 (P_env_ge_self _)
      have hs4 : 2 ≤ s4 := Nat.le_trans hs3 (P_env_ge_self _)
      have hs5 : 2 ≤ s5 := Nat.le_trans hs4 (P_env_ge_self _)
      have hrP5 : arRank (.mem (.num 0) P) ≤ s5 := by
        have h1 : arRank (.mem (.num 0) P) ≤ chIdx (.pred j φ) := by
          simp only [arRank, refRank, P, chIdx]; have := arRank_le_rkSizeC φ; omega
        have h2 : chIdx (.pred j φ) ≤ s1 := Nat.le_trans (by omega) (P_env_ge_self _)
        exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans (P_env_ge_self _)
          (Nat.le_trans (P_env_ge_self _) (Nat.le_trans (P_env_ge_self _) (P_env_ge_self _)))))
      refine ⟨.disj d1 (.bit false) (List.mem_cons_self ..) hD2_1 hWT_1a (ch_omega_plus_pos 6)
        (.disj d1 (.bit true) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hD2_1 hWT_1b (ch_omega_plus_pos 5)
          (.disj d2 (.bit false) (by rw [← hComp1a]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rfl trivial (ch_omega_plus_pos 4)
            (.disj d2 (.bit true) (by rw [← hComp1a]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
              rfl trivial (ch_omega_plus_pos 3)
              (.conj aAll hAllIn rfl (ch_omega_plus_pos 2)
                (fun ξ2 => match ξ2 with
                  | .num n => (.mem (.num n) P :: Γ5, 0, O_nat (2 * arRank (.mem (.num 0) P) + 3 + 2 * n))
                  | _ => (Γ5, 0, O_zero))
                (fun ξ2 hWT2 => match ξ2 with
                  | .num n =>
                    (charged_iaChain x P hArP n (P_env (s5 + chIdx (.num n)))
                      (Nat.le_trans hs5 (Nat.le_trans (by omega) (P_env_ge_self _)))
                      (Nat.le_trans hrP5 (Nat.le_trans (by omega) (P_env_ge_self _)))
                      (Nat.le_trans (by simp [chIdx]; omega) (P_env_ge_self _))
                      (List.mem_cons_of_mem _ h0In) (List.mem_cons_of_mem _ hStepIn)
                      (List.mem_cons_self ..)).1
                  | .bit _ | .pred _ _ | .unit => False.elim hWT2)
                (fun ξ2 hWT2 => by
                  cases ξ2 with
                  | num n => simp only [aAll, compC, substNumC, substTerm, beq_self_eq_true, ↓reduceIte]; exact subseq_refl _
                  | _ => cases hWT2)
                (fun ξ2 hWT2 => by cases ξ2 with | num _ => exact Nat.le_refl 0 | _ => cases hWT2)
                (fun ξ2 hWT2 => by cases ξ2 with | num _ => exact ch_nat_lt_omega_plus _ 2 | _ => cases hWT2))
              (subseq_refl _) (Nat.le_refl 0) (nsum_lt_right _ (nat_ord_lt (by omega : 2 < 3))))
            (subseq_refl _) (Nat.le_refl 0) (nsum_lt_right _ (nat_ord_lt (by omega : 3 < 4))))
          (subseq_refl _) (Nat.le_refl 0) (nsum_lt_right _ (nat_ord_lt (by omega : 4 < 5))))
        (subseq_refl _) (Nat.le_refl 0) (nsum_lt_right _ (nat_ord_lt (by omega : 5 < 6))), ?_⟩
      refine ⟨hs1, gallierN_omega_plus_le_D_cubic (by decide), Nat.le_trans (by decide : 1 ≤ 2) hs2,
              hs2, gallierN_omega_plus_le_D_cubic (by decide), Nat.le_trans (by decide : 1 ≤ 2) hs3,
              hs3, gallierN_omega_plus_le_D_cubic (by decide), Nat.le_trans (by decide : 1 ≤ 2) hs4,
              hs4, gallierN_omega_plus_le_D_cubic (by decide), Nat.le_trans (by decide : 1 ≤ 2) hs5,
              hs5, gallierN_omega_plus_le_D_cubic (by decide), fun ξ2 hWT2 => ?_⟩
      cases ξ2 with
      | num n =>
        exact (charged_iaChain x P hArP n (P_env (s5 + chIdx (.num n)))
          (Nat.le_trans hs5 (Nat.le_trans (by omega) (P_env_ge_self _)))
          (Nat.le_trans hrP5 (Nat.le_trans (by omega) (P_env_ge_self _)))
          (Nat.le_trans (by simp [chIdx]; omega) (P_env_ge_self _))
          (List.mem_cons_of_mem _ h0In) (List.mem_cons_of_mem _ hStepIn)
          (List.mem_cons_self ..)).2
      | _ => cases hWT2
    | _ => cases hWT
  exact ⟨.rep (.conj c_ia hIn hC2_ia (ch_omega_plus_pos 7)
      (fun ξ => (compC c_ia ξ :: Γ, 0, nsum (mkOmegaPow O_one) (O_nat 6)))
      (fun ξ hWT => (buildChild ξ hWT).1)
      (fun _ _ => subseq_refl _) (fun _ _ => Nat.le_refl 0)
      (fun _ _ => nsum_lt_right _ (nat_ord_lt (by omega : 6 < 7))))
    (subseq_refl Γ) (Nat.le_refl 0) (ch_omega_plus_lt_omega_two 7) (ch_omega_times_pos 0 0),
    by refine ⟨hs, gallierN_raw_ord_le_D_cubic (by omega) (by omega),
         Nat.le_trans hs (P_env_ge_self _), gallierN_omega_plus_le_D_cubic (by decide),
         fun ξ hWT => (buildChild ξ hWT).2⟩⟩

private theorem naturalRelation_counter_ge_local
    {x y a k j : Nat} {rel : TC_Form} {ηN : NumEnv} {ηS : SetEnv}
    (hNat : ProtocolC.TargetCalculus.naturalRelation rel y x = true)
    (hfree_a : ProtocolC.TargetCalculus.freeForTerm x (.var a) rel = true)
    (hya : y ≠ a) (hjk : k ≤ j) :
    let atA := ProtocolC.TargetCalculus.nnf (ProtocolC.TargetCalculus.substForm x (.var a) rel) .pos
    let negAtA := negC (closeNNF (setN (setN ηN a k) y j) ηS atA)
    isConj2 negAtA = true ∧
    ∀ ξ, WellTypedIdx negAtA ξ → isTrueLit (compC negAtA ξ) = true := by
  unfold ProtocolC.TargetCalculus.naturalRelation at hNat
  by_cases hxy : x = y
  · subst hxy; simp at hNat
  · have hxyb : (x == y) = false := beq_false_of_ne hxy
    simp only [hxyb, Bool.false_eq_true, ↓reduceIte] at hNat
    cases rel with
    | ex g body =>
      cases body with
      | eq lhs rhs =>
        cases rhs with
        | var x' =>
          by_cases hbad : (x' != x || g == x || g == y) = true
          · simp [hbad] at hNat
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hNat
            simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or] at hbad
            have hx' : x' = x := Classical.byContradiction hbad.1.1
            have hgx : g ≠ x := hbad.1.2
            have hgy : g ≠ y := hbad.2
            cases hx'
            have hga : g ≠ a := by
              have hgx_b : (g == x) = false := beq_false_of_ne hgx
              have hxin : x ∈ ProtocolC.TargetCalculus.freeVars (.eq lhs (.var x)) := by
                simp [ProtocolC.TargetCalculus.freeVars, ProtocolC.TargetCalculus.termVars]
              simp [ProtocolC.TargetCalculus.freeForTerm, hgx_b, hxin,
                ProtocolC.TargetCalculus.termVars] at hfree_a
              exact hfree_a
            simp only [Bool.or_eq_true, beq_iff_eq] at hNat
            have hgxb : (g == x) = false := beq_false_of_ne hgx
            have hyxb : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
            have hEqA : maskN (setN (setN ηN a k) y j) g a = some k := by
              simp [maskN, setN, Ne.symm hga, Ne.symm hya]
            have hEqY : maskN (setN (setN ηN a k) y j) g y = some j := by
              simp [maskN, setN, Ne.symm hgy]
            have hEqG : maskN (setN (setN ηN a k) y j) g g = none := by simp [maskN]
            rcases hNat with ((rfl | rfl) | rfl) | rfl <;>
            · refine ⟨by simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, negC, isConj2], fun ξ hWT => ?_⟩
              cases ξ with
              | num gv =>
                simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                  hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, closeTerm, negC,
                  hEqA, hEqY, hEqG, compC, substNumC, substTerm, isTrueLit, evalTerm]
                omega
              | _ =>
                simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                  hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, negC, WellTypedIdx] at hWT
        | _ => simp at hNat
      | _ => simp at hNat
    | _ => simp at hNat

/-- **Charged Natural-Order `BI` Unfolding Gadget**:
    produces `ClosedH0` + `ClosedH0Charged` simultaneously at any `s` bounding `b2 + 1, h2 + 1, rel, B, env`! -/
noncomputable def charged_bi
    {side : List TC_NNFForm} {x Y Z y : Nat} {rel : TC_Form} {B : TC_NNFForm}
    {a U b V b2 h2 d2 s : Nat}
    {ηN : NumEnv} {ηS : SetEnv}
    (hVal : ValidEnv ηN ηS) (hEnv : EnvBounded ηN ηS s) (hs : 2 ≤ s)
    (hb2 : b2 + 1 ≤ s) (hh2 : h2 + 1 ≤ s)
    (hRelLen : ProtocolC.TargetCalculus.asciiLen rel ≤ s)
    (hBLen : ProtocolC.TargetCalculus.nnfLen B ≤ s)
    (hya : y ≠ a) (hYZ : Y ≠ Z) (hZU : Z ≠ U) (hZV : Z ≠ V)
    (hrel_arith : ProtocolC.TargetCalculus.isArithmetic rel = true)
    (hB_arith : ProtocolC.TargetCalculus.isArithmeticNNF B = true)
    (hNat : ProtocolC.TargetCalculus.naturalRelation rel y x = true)
    (hy_B : y ∉ ProtocolC.TargetCalculus.freeVarsNNF B)
    (ha_side : ∀ q ∈ side, a ∉ ProtocolC.TargetCalculus.freeVarsNNF q)
    (hU_side : ∀ q ∈ side, U ∉ ProtocolC.TargetCalculus.freeSetVarsNNF q)
    (ha_B : a ∉ ProtocolC.TargetCalculus.freeVarsNNF B)
    (hU_B : U ∉ ProtocolC.TargetCalculus.freeSetVarsNNF B)
    (hfree_rel_a : ProtocolC.TargetCalculus.freeForTerm x (.var a) rel = true)
    (hfree_B_y : ProtocolC.TargetCalculus.freeForTermNNF x (.var y) B = true)
    (hfree_B_a : ProtocolC.TargetCalculus.freeForTermNNF x (.var a) B = true)
    (hfree_B_b : ProtocolC.TargetCalculus.freeForTermNNF x (.var b) B = true)
    (hfree_B_aU : ProtocolC.TargetCalculus.freeForSetNNF Y U (ProtocolC.TargetCalculus.substNNF x (.var a) B) = true)
    (hfree_B_bV : ProtocolC.TargetCalculus.freeForSetNNF Y V (ProtocolC.TargetCalculus.substNNF x (.var b) B) = true)
    (mkP2 : ∀ (k : Nat) (Q : SetRef) (s' : Nat),
      isArPredRef Q = true → s ≤ s' → k + 1 ≤ s' → rkSizeRef Q ≤ s' →
      ChargedH0 (closeSeq (setN ηN a k) (setS ηS U Q)
        (ProtocolC.TargetCalculus.biCounter x Y Z y a rel B ::
         ProtocolC.TargetCalculus.biValue x Y Z a U B :: side))
        d2 (O_omegaPowTimes (O_nat (b2 + 1)) (h2 + 2)) s') :
    ChargedH0 (closeSeq ηN ηS (ProtocolC.TargetCalculus.biValue x Y Z b V B :: side))
      (max 5 d2) (O_omegaPowTimes (O_nat (b2 + 2)) (h2 + 3)) s := by
  let Γ := closeSeq ηN ηS side
  let γ := b2 + 1
  let H := h2 + 6
  let bp := max 5 d2
  let valC (k : Nat) (Q : SetRef) : CForm :=
    .exSet Z (closeNNF (setN ηN x k) (maskS (setS ηS Y Q) Z) B)
  have hValAU : ∀ (k : Nat) (Q : SetRef),
      closeNNF (setN ηN a k) (setS ηS U Q) (ProtocolC.TargetCalculus.biValue x Y Z a U B) = valC k Q := by
    intro k Q
    dsimp [ProtocolC.TargetCalculus.biValue, closeNNF, valC]
    congr 1
    have hU_eq : maskS (setS ηS U Q) Z U = some Q := by simp [maskS, setS, Ne.symm hZU]
    have ha_eq : setN ηN a k a = some k := by simp [setN]
    rw [closeNNF_substSetNNF_var hU_eq hfree_B_aU, closeNNF_substNNF_var ha_eq hfree_B_a]
    apply closeNNF_coincide
    · intro z hz
      have hza : z ≠ a := fun heq => ha_B (heq ▸ hz)
      by_cases hzx : z = x <;> simp [setN, hzx, hza]
    · intro W hW
      have hWU : W ≠ U := fun heq => hU_B (heq ▸ hW)
      by_cases hWZ : W = Z
      · subst hWZ; simp [setS, maskS, hYZ.symm]
      · by_cases hWY : W = Y
        · subst hWY; simp [setS, maskS, hYZ]
        · simp [setS, maskS, hWZ, hWY, hWU]
  have hValBV : ∀ (kb : Nat) (QV : SetRef), ηN b = some kb → ηS V = some QV →
      closeNNF ηN ηS (ProtocolC.TargetCalculus.biValue x Y Z b V B) = valC kb QV := by
    intro kb QV hkb hQV
    dsimp [ProtocolC.TargetCalculus.biValue, closeNNF, valC]
    congr 1
    have hV_eq : maskS ηS Z V = some QV := by simp [maskS, Ne.symm hZV, hQV]
    rw [closeNNF_substSetNNF_var hV_eq hfree_B_bV, closeNNF_substNNF_var hkb hfree_B_b]
    apply closeNNF_coincide
    · intro _ _; rfl
    · intro W _
      by_cases hWZ : W = Z
      · subst hWZ; simp [setS, maskS, hYZ.symm]
      · by_cases hWY : W = Y
        · subst hWY; simp [setS, maskS, hYZ]
        · simp [setS, maskS, hWZ, hWY]
  have hSideEq : ∀ (k : Nat) (Q : SetRef),
      closeSeq (setN ηN a k) (setS ηS U Q) side = Γ := by
    intro k Q
    dsimp [Γ, closeSeq]
    apply List.map_congr_left
    intro q hq
    rw [closeNNF_setS_not_mem (hU_side q hq), closeNNF_setN_not_mem (ha_side q hq)]
  have hHighB : highRankNNF B = 0 := highRankNNF_eq_zero_of_isArithmetic hB_arith
  have hHighVal : ∀ k Q, highRank (valC k Q) = 1 := by
    intro k Q; dsimp [valC]; simp [highRank, highRank_closeNNF, hHighB]
  let counterC (k : Nat) (Q : SetRef) : CForm :=
    closeNNF (setN ηN a k) (setS ηS U Q) (ProtocolC.TargetCalculus.biCounter x Y Z y a rel B)
  have hHighAtA : highRankNNF (ProtocolC.TargetCalculus.nnf
      (ProtocolC.TargetCalculus.substForm x (.var a) rel) .pos) = 0 := by
    apply highRankNNF_eq_zero_of_isArithmetic
    rw [isArithmeticNNF_nnf]
    have hSubAr : ∀ (f : TC_Form), ProtocolC.TargetCalculus.isArithmetic f = true →
        ProtocolC.TargetCalculus.isArithmetic (ProtocolC.TargetCalculus.substForm x (.var a) f) = true := by
      intro f hf
      induction f with
      | eq _ _ | mem _ _ => rfl
      | neg _ ih => exact ih hf
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
        simp [ProtocolC.TargetCalculus.isArithmetic] at hf
        simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.isArithmetic, ih1 hf.1, ih2 hf.2]
      | all z _ ih | ex z _ ih =>
        simp [ProtocolC.TargetCalculus.isArithmetic] at hf
        simp only [ProtocolC.TargetCalculus.substForm]; split; exact hf; exact ih hf
      | allSet _ _ | exSet _ _ => simp [ProtocolC.TargetCalculus.isArithmetic] at hf
    exact hSubAr rel hrel_arith
  have hHighCounter : ∀ k Q, highRank (counterC k Q) = 3 := by
    intro k Q
    dsimp [counterC, ProtocolC.TargetCalculus.biCounter]
    simp only [closeNNF, highRank, highRank_closeNNF, closeNNF_dualNNF, highRank_negC, hHighAtA]
    have hSubB : highRankNNF (ProtocolC.TargetCalculus.substNNF x (.var y) B) = 0 := by
      apply highRankNNF_eq_zero_of_isArithmetic
      have hSubArN : ∀ (f : TC_NNFForm), ProtocolC.TargetCalculus.isArithmeticNNF f = true →
          ProtocolC.TargetCalculus.isArithmeticNNF (ProtocolC.TargetCalculus.substNNF x (.var y) f) = true := by
        intro f hf
        induction f with
        | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
        | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
          simp [ProtocolC.TargetCalculus.isArithmeticNNF] at hf
          simp [ProtocolC.TargetCalculus.substNNF, ProtocolC.TargetCalculus.isArithmeticNNF, ih1 hf.1, ih2 hf.2]
        | all _ _ ih | ex _ _ ih =>
          simp [ProtocolC.TargetCalculus.isArithmeticNNF] at hf
          simp only [ProtocolC.TargetCalculus.substNNF]; split; exact hf; exact ih hf
        | allSet _ _ | exSet _ _ => simp [ProtocolC.TargetCalculus.isArithmeticNNF] at hf
      exact hSubArN B hB_arith
    rw [hSubB]; rfl
  -- Size bounds on `counterC` and `valC`
  have hRkCounter : ∀ (k : Nat) (Q : SetRef) (s' : Nat),
      s ≤ s' → rkSizeRef Q ≤ s' → rkSizeC (counterC k Q) ≤ P_env s' := by
    intro k Q s' hss' hQ'
    have hS' : ∀ W R, setS ηS U Q W = some R → rkSizeRef R ≤ s' := by
      intro W R hR; unfold setS at hR; split at hR
      · cases hR; exact hQ'
      · exact Nat.le_trans (hEnv.2 W R hR) hss'
    have h1 := rkSizeC_closeNNF_le (ηN := setN ηN a k) (by omega) hS'
      (ProtocolC.TargetCalculus.biCounter x Y Z y a rel B)
    have h2 : rkSizeNNF (ProtocolC.TargetCalculus.biCounter x Y Z y a rel B) ≤ 4 + 2 * s' := by
      simp only [ProtocolC.TargetCalculus.biCounter, rkSizeNNF, rkSizeNNF_dualNNF, rkSizeNNF_substNNF]
      have ha := rkSizeNNF_substForm_le x a rel
      have hb := rkSizeNNF_le_nnfLen B
      omega
    have h3 : rkSizeC (counterC k Q) ≤ (4 + 2 * s') * (s' + 1) :=
      Nat.le_trans h1 (Nat.mul_le_mul_right (s' + 1) h2)
    exact Nat.le_trans h3 (bi_counter_quad_le_P_env (Nat.le_trans hs hss'))
  have hRkVal : ∀ (k : Nat) (Q : SetRef) (s' : Nat),
      s ≤ s' → rkSizeRef Q ≤ s' → rkSizeC (valC k Q) ≤ P_env s' := by
    intro k Q s' hss' hQ'
    have hS' : ∀ W R, maskS (setS ηS Y Q) Z W = some R → rkSizeRef R ≤ s' := by
      intro W R hR; unfold maskS at hR; split at hR
      · cases hR
      · unfold setS at hR; split at hR
        · cases hR; exact hQ'
        · exact Nat.le_trans (hEnv.2 W R hR) hss'
    have h1 := rkSizeC_closeNNF_le (ηN := setN ηN x k) (by omega) hS' B
    have h2 := rkSizeNNF_le_nnfLen B
    have h3 : 1 + rkSizeC (closeNNF (setN ηN x k) (maskS (setS ηS Y Q) Z) B) ≤ 1 + s' * (s' + 1) := by
      have := Nat.mul_le_mul_right (s' + 1) (Nat.le_trans h2 (Nat.le_trans hBLen hss'))
      omega
    exact Nat.le_trans h3 (linear_quad_le_P_env (Nat.le_refl s') (Nat.le_refl (s' + 1)))
  -- Strong recursion `unfoldBI` returning `ChargedH0`!
  have unfoldBI : ∀ (k : Nat) (Q : SetRef) (s' : Nat),
      isArPredRef Q = true → s ≤ s' → k + 1 ≤ s' → rkSizeRef Q ≤ s' →
      ChargedH0 (valC k Q :: Γ) bp (O_omegaPowTimes (O_nat γ) (H * (k + 1) + 1)) s' := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro Q s' hQ hss' hk' hQ'
      have hs'2 : 2 ≤ s' := Nat.le_trans hs hss'
      let Γ_k := valC k Q :: Γ
      have hPosU : ordLt O_zero (O_omegaPowTimes (O_nat γ) (H * (k + 1) + 1)) :=
        omegaPowTimes_lt_exp (nat_ord_lt (by dsimp [γ]; omega : 0 < γ)) 0 (by omega)
      have hMulK : H * (k + 1) = H * k + H := Nat.mul_succ H k
      have hLeft := mkP2 k Q (P_env s') hQ
        (Nat.le_trans hss' (P_env_ge_self _))
        (Nat.le_trans hk' (P_env_ge_self _))
        (Nat.le_trans hQ' (P_env_ge_self _))
      have hSeqEq : closeSeq (setN ηN a k) (setS ηS U Q)
          (ProtocolC.TargetCalculus.biCounter x Y Z y a rel B ::
           ProtocolC.TargetCalculus.biValue x Y Z a U B :: side) =
          counterC k Q :: Γ_k := by
        simp only [closeSeq, List.map_cons]
        rw [hValAU k Q]
        have hS := hSideEq k Q; dsimp [closeSeq] at hS; rw [hS]
      have hLeft' : ChargedH0 (counterC k Q :: Γ_k) d2 (O_omegaPowTimes (O_nat γ) (h2 + 2)) (P_env s') :=
        hSeqEq ▸ hLeft
      -- Build Right child (`CounterBI`) as `ChargedH0` at `s1 = P_env s'`
      let s1 := P_env s'
      have hs1_ge : s' ≤ s1 := P_env_ge_self s'
      let atA := ProtocolC.TargetCalculus.nnf (ProtocolC.TargetCalculus.substForm x (.var a) rel) .pos
      let negCnt := negC (counterC k Q)
      have hNegCntEq : negCnt = .allNum y (.allSet Y (.exSet Z (.disj
          (negC (closeNNF (maskN (setN ηN a k) y) (maskS (maskS (setS ηS U Q) Y) Z) atA))
          (closeNNF (maskN (setN ηN a k) y) (maskS (maskS (setS ηS U Q) Y) Z)
            (ProtocolC.TargetCalculus.substNNF x (.var y) B))))) := by
        dsimp [negCnt, counterC, atA, ProtocolC.TargetCalculus.biCounter]
        simp [closeNNF, negC, closeNNF_dualNNF, negC_involutive]
      have hPos5 : ordLt O_zero (O_omegaPowTimes (O_nat γ) (H * k + 5)) :=
        omegaPowTimes_lt_exp (nat_ord_lt (by dsimp [γ]; omega : 0 < γ)) 0 (by omega)
      have hPos4 : ordLt O_zero (O_omegaPowTimes (O_nat γ) (H * k + 4)) :=
        omegaPowTimes_lt_exp (nat_ord_lt (by dsimp [γ]; omega : 0 < γ)) 0 (by omega)
      -- Build CounterBI_Y child for each `ξ1`
      let buildY : ∀ (ξ1 : Idx) (hWT1 : WellTypedIdx negCnt ξ1),
          ChargedH0 (compC negCnt ξ1 :: negCnt :: Γ_k) bp (O_omegaPowTimes (O_nat γ) (H * k + 4))
            (P_env (s1 + chIdx ξ1)) := by
        intro ξ1 hWT1
        rw [hNegCntEq] at hWT1
        cases ξ1 with
        | num j =>
          let s2 := P_env (s1 + chIdx (.num j))
          have hs2_ge : s1 ≤ s2 := Nat.le_trans (by omega) (P_env_ge_self _)
          let negCntY := compC negCnt (.num j)
          have hNegCntYEq : negCntY = .allSet Y (.exSet Z (.disj
              (negC (closeNNF (setN (setN ηN a k) y j) (maskS (maskS (setS ηS U Q) Y) Z) atA))
              (closeNNF (setN (setN ηN a k) y j) (maskS (maskS (setS ηS U Q) Y) Z)
                (ProtocolC.TargetCalculus.substNNF x (.var y) B)))) := by
            dsimp [negCntY]; rw [hNegCntEq]
            simp only [compC, substNumC, ← negC_substNumC, closeNNF_substNumC]
          let Γ_y := negCntY :: negCnt :: Γ_k
          let buildQ' : ∀ (ξ2 : Idx) (hWT2 : WellTypedIdx negCntY ξ2),
              ChargedH0 (compC negCntY ξ2 :: Γ_y)
                (if j < k then bp else 0)
                (if j < k then O_omegaPowTimes (O_nat γ) (H * k + 3) else O_nat 4)
                (P_env (s2 + chIdx ξ2)) := by
            intro ξ2 hWT2
            rw [hNegCntYEq] at hWT2
            cases ξ2 with
            | pred jP φP =>
              let s3 := P_env (s2 + chIdx (.pred jP φP))
              have hs3_ge : s2 ≤ s3 := Nat.le_trans (by omega) (P_env_ge_self _)
              have hs3_2 : 2 ≤ s3 := Nat.le_trans hs'2 (Nat.le_trans hs1_ge (Nat.le_trans hs2_ge hs3_ge))
              let Q' : SetRef := .pred jP φP
              have hQ'Ar : isArPredRef Q' = true := by simp [Q', isArPredRef, hWT2.1, hWT2.2]
              have hQ'Rk : rkSizeRef Q' ≤ s3 := by
                have : rkSizeRef Q' = chIdx (.pred jP φP) := rfl
                rw [this]; exact Nat.le_trans (by omega) (P_env_ge_self _)
              have hPredS : OnlyPreds (maskS (setS ηS U Q) Z) :=
                onlyPreds_maskS (onlyPreds_setS (validEnv_onlyPreds hVal) U hQ) Z
              let exZForm := compC negCntY (.pred jP φP)
              have hExZEq : exZForm = .exSet Z (.disj
                  (negC (closeNNF (setN (setN ηN a k) y j) (maskS (setS (setS ηS U Q) Y Q') Z) atA))
                  (closeNNF (setN (setN ηN a k) y j) (maskS (setS (setS ηS U Q) Y Q') Z)
                    (ProtocolC.TargetCalculus.substNNF x (.var y) B))) := by
                dsimp [exZForm]; rw [hNegCntYEq]
                simp only [compC, substSetC, beq_false_of_ne hYZ.symm,
                  Bool.false_eq_true, ↓reduceIte, ← negC_substSetC]
                rw [maskS_comm (setS ηS U Q) Y Z,
                    closeNNF_substSetC _ hPredS Y Q' atA,
                    closeNNF_substSetC _ hPredS Y Q' (ProtocolC.TargetCalculus.substNNF x (.var y) B),
                    setS_maskS_comm (setS ηS U Q) hYZ.symm Q']
              by_cases hjk : j < k
              · simp only [hjk, ↓reduceIte]
                have hPos3 : ordLt O_zero (O_omegaPowTimes (O_nat γ) (H * k + 3)) :=
                  omegaPowTimes_lt_exp (nat_ord_lt (by dsimp [γ]; omega : 0 < γ)) 0 (by omega)
                have hIH := ih j hjk Q' (P_env s3) hQ'Ar
                  (Nat.le_trans hss' (Nat.le_trans hs1_ge (Nat.le_trans hs2_ge (Nat.le_trans hs3_ge (P_env_ge_self _)))))
                  (Nat.le_trans (by omega : j + 1 ≤ k + 1)
                    (Nat.le_trans hk' (Nat.le_trans hs1_ge (Nat.le_trans hs2_ge (Nat.le_trans hs3_ge (P_env_ge_self _))))))
                  (Nat.le_trans hQ'Rk (P_env_ge_self _))
                let hSubWk : Subseq (valC j Q' :: Γ) (valC j Q' :: exZForm :: Γ_y) := fun F hF => by
                  rcases List.mem_cons.mp hF with rfl | hG
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hG))))
                let Γ_br := negC (valC j Q') :: exZForm :: Γ_y
                let s4 := P_env s3
                have hs4_2 : 2 ≤ s4 := Nat.le_trans hs3_2 (P_env_ge_self _)
                let buildBr : ∀ (ξ3 : Idx) (hWT3 : WellTypedIdx (negC (valC j Q')) ξ3),
                    ChargedH0 (compC (negC (valC j Q')) ξ3 :: Γ_br) 0
                      (match ξ3 with
                       | .pred jR φR => O_nat (2 * arRank (closeNNF (setN ηN x j) (setS (setS ηS Y Q') Z (.pred jR φR)) B) + 4)
                       | _ => O_zero)
                      (P_env (s4 + chIdx ξ3)) := by
                  intro ξ3 hWT3
                  cases ξ3 with
                  | pred jR φR =>
                    let R : SetRef := .pred jR φR
                    have hR : isArPredRef R = true := by
                      simp [valC, negC, WellTypedIdx] at hWT3; simp [R, isArPredRef, hWT3.1, hWT3.2]
                    let B_jQR := closeNNF (setN ηN x j) (setS (setS ηS Y Q') Z R) B
                    have hPredVal : OnlyPreds (setS ηS Y Q') :=
                      onlyPreds_setS (validEnv_onlyPreds hVal) Y hQ'Ar
                    have hCompVal : compC (negC (valC j Q')) (.pred jR φR) = negC B_jQR := by
                      dsimp [valC, negC, compC, B_jQR]
                      rw [← negC_substSetC, closeNNF_substSetC _ hPredVal Z R B]
                    have hPredCnt : OnlyPreds (setS (setS ηS U Q) Y Q') :=
                      onlyPreds_setS (onlyPreds_setS (validEnv_onlyPreds hVal) U hQ) Y hQ'Ar
                    have hCompExZ : compC exZForm (.pred jR φR) = .disj
                        (negC (closeNNF (setN (setN ηN a k) y j) (setS (setS (setS ηS U Q) Y Q') Z R) atA))
                        B_jQR := by
                      rw [hExZEq]
                      simp only [compC, substSetC, ← negC_substSetC]
                      rw [closeNNF_substSetC _ hPredCnt Z (.pred jR φR) atA,
                          closeNNF_substSetC _ hPredCnt Z (.pred jR φR) (ProtocolC.TargetCalculus.substNNF x (.var y) B)]
                      congr 1
                      have hy_eq : setN (setN ηN a k) y j y = some j := by simp [setN]
                      rw [closeNNF_substNNF_var hy_eq hfree_B_y]
                      apply closeNNF_coincide
                      · intro z hz
                        have hza : z ≠ a := fun heq => ha_B (heq ▸ hz)
                        have hzy : z ≠ y := fun heq => hy_B (heq ▸ hz)
                        by_cases hzx : z = x <;> simp [setN, hzx, hzy, hza]
                      · intro W hW
                        have hWU : W ≠ U := fun heq => hU_B (heq ▸ hW)
                        dsimp [R]
                        by_cases hWZ : W = Z
                        · subst hWZ; simp [setS]
                        · by_cases hWY : W = Y
                          · subst hWY; simp [setS, hYZ]
                          · simp [setS, hWZ, hWY, hWU]
                    have hD2_exZ : isDisj2 exZForm = true := by rw [hExZEq]; rfl
                    have hWT_exZ : WellTypedIdx exZForm (.pred jR φR) := by
                      rw [hExZEq]; simp [valC, negC, WellTypedIdx] at hWT3; exact hWT3
                    let orR := compC exZForm (.pred jR φR)
                    have hD2_orR : isDisj2 orR = true := by dsimp [orR]; rw [hCompExZ]; rfl
                    have hWT_orR : WellTypedIdx orR (.bit true) := by dsimp [orR]; rw [hCompExZ]; trivial
                    have hHighBj : highRank B_jQR = 0 := by
                      dsimp [B_jQR]; rw [highRank_closeNNF]; exact hHighB
                    have hNoFreeBj : noFreeSetVar B_jQR = true :=
                      noFreeSetVar_closeNNF_arith hB_arith (fun W _ =>
                        by by_cases h1 : W = Z
                           · exact ⟨R, by simp [setS, h1], hR⟩
                           · by_cases h2 : W = Y
                             · exact ⟨Q', by simp [setS, h2, hYZ], hQ'Ar⟩
                             · rcases hVal.2 W with ⟨PW, hPW, hArPW⟩
                               exact ⟨PW, by simp [setS, h1, h2, hPW], hArPW⟩)
                    let s5 := P_env (s4 + chIdx (.pred jR φR))
                    have hs5_2 : 2 ≤ s5 := Nat.le_trans hs4_2 (Nat.le_trans (by omega) (P_env_ge_self _))
                    have hArBj : arRank B_jQR ≤ s5 := by
                      have hS5 : ∀ W PW, setS (setS ηS Y Q') Z R W = some PW →
                          rkSizeRef PW ≤ s4 + chIdx (.pred jR φR) := by
                        intro W PW hPW
                        unfold setS at hPW; split at hPW
                        · cases hPW; change chIdx (.pred jR φR) ≤ _; omega
                        · split at hPW
                          · cases hPW; exact Nat.le_trans hQ'Rk (Nat.le_trans (P_env_ge_self _) (by omega))
                          · exact Nat.le_trans (hEnv.2 W PW hPW)
                              (Nat.le_trans hss' (Nat.le_trans hs1_ge (Nat.le_trans hs2_ge
                                (Nat.le_trans hs3_ge (Nat.le_trans (P_env_ge_self _) (by omega))))))
                      have h1 := arRank_le_rkSizeC B_jQR
                      have h2 := rkSizeC_closeNNF_le (ηN := setN ηN x j) (by omega) hS5 B
                      have h3 := rkSizeNNF_le_nnfLen B
                      have hBs4 : rkSizeNNF B ≤ s4 + chIdx (.pred jR φR) :=
                        Nat.le_trans h3 (Nat.le_trans hBLen (Nat.le_trans hss'
                          (Nat.le_trans hs1_ge (Nat.le_trans hs2_ge (Nat.le_trans hs3_ge
                            (Nat.le_trans (P_env_ge_self _) (by omega)))))))
                      have h4 := linear_quad_le_P_env hBs4 (Nat.le_refl (s4 + chIdx (.pred jR φR) + 1))
                      exact Nat.le_trans h1 (Nat.le_trans h2 (by omega))
                    have hs6_2 : 2 ≤ P_env s5 := Nat.le_trans hs5_2 (P_env_ge_self _)
                    have hAr6 := Nat.le_trans hArBj (P_env_ge_self _)
                    have hs7_2 : 2 ≤ P_env (P_env s5) := Nat.le_trans hs6_2 (P_env_ge_self _)
                    have hAr7 := Nat.le_trans hAr6 (P_env_ge_self _)
                    refine ⟨.disj exZForm (.pred jR φR)
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
                      hD2_exZ hWT_exZ (nat_ord_lt (by omega : 0 < 2 * arRank B_jQR + 4))
                      (.disj orR (.bit true) (List.mem_cons_self ..) hD2_orR hWT_orR
                        (nat_ord_lt (by omega : 0 < 2 * arRank B_jQR + 3))
                        (.id B_jQR hHighBj hNoFreeBj
                          (by have : compC orR (.bit true) = B_jQR := by dsimp [orR]; rw [hCompExZ]; rfl
                              rw [← this]; exact List.mem_cons_self ..)
                          (by rw [← hCompVal]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
                        (subseq_refl _) (Nat.le_refl 0) (nat_ord_lt (by omega)))
                      (subseq_refl _) (Nat.le_refl 0)
                      (nat_ord_lt (by omega : 2 * arRank B_jQR + 3 < 2 * arRank B_jQR + 4)),
                      by refine ⟨hs5_2, gallierN_O_nat_le_D_cubic hs5_2 hArBj (by decide),
                           Nat.le_trans (by omega : chIdx (.pred jR φR) ≤ s4 + chIdx (.pred jR φR))
                             (Nat.le_trans (P_env_ge_self _) (P_env_ge_self _)),
                           hs6_2, gallierN_O_nat_le_D_cubic hs6_2 hAr6 (by decide),
                           Nat.le_trans (by decide : 1 ≤ 2) hs7_2,
                           hs7_2, hAr7⟩⟩
                  | _ => simp [valC, negC, WellTypedIdx] at hWT3
                exact ⟨.cut (b0 := bp) (b1 := 0)
                  (α0 := O_omegaPowTimes (O_nat γ) (H * (j + 1) + 1))
                  (α1 := nsum (mkOmegaPow O_one) (O_nat 3))
                  (valC j Q') (by rw [hHighVal]; dsimp [bp]; omega) hPos3
                  (closedH0Weaken hSubWk hIH.1)
                  (.conj (negC (valC j Q')) (List.mem_cons_self ..) rfl (ch_omega_plus_pos 3)
                    (fun ξ3 => (compC (negC (valC j Q')) ξ3 :: Γ_br, 0,
                      match ξ3 with
                      | .pred jR φR =>
                        O_nat (2 * arRank (closeNNF (setN ηN x j) (setS (setS ηS Y Q') Z (.pred jR φR)) B) + 4)
                      | _ => O_zero))
                    (fun ξ3 hWT3 => match ξ3, hWT3 with
                      | .pred jR φR, hWT3 => (buildBr (.pred jR φR) hWT3).1
                      | .num _, hWT3 | .bit _, hWT3 | .unit, hWT3 => False.elim (by simp [valC, negC, WellTypedIdx] at hWT3))
                    (fun ξ3 hWT3 => by cases ξ3 <;> simp [valC, negC, WellTypedIdx] at hWT3; exact subseq_refl _)
                    (fun ξ3 hWT3 => by cases ξ3 <;> simp [valC, negC, WellTypedIdx] at hWT3; exact Nat.le_refl 0)
                    (fun ξ3 hWT3 => by cases ξ3 <;> simp [valC, negC, WellTypedIdx] at hWT3; exact ch_nat_lt_omega_plus _ 3))
                  (subseq_refl _) (subseq_refl _)
                  (Nat.le_refl bp) (Nat.zero_le bp)
                  (omegaPowTimes_lt_coeff (O_nat γ) (by have : H * (j + 1) ≤ H * k := Nat.mul_le_mul_left H hjk; omega))
                  (ch_omega_plus_lt_omegaPowTimes 3 γ (H * k + 3) (by dsimp [γ]; omega) (by omega)),
                  by refine ⟨hs3_2,
                       gallierN_omegaPowTimes_bi_le_D_cubic
                         (by omega : b2 ≤ s3) (by omega : h2 ≤ s3) (by omega : k ≤ s3) (by decide),
                       hRkVal j Q' s3 (Nat.le_trans hss' (Nat.le_trans hs1_ge (Nat.le_trans hs2_ge hs3_ge))) hQ'Rk,
                       closedH0Charged_weaken hSubWk hIH.1 s4 hIH.2,
                       hs4_2, gallierN_omega_plus_le_D_cubic (by decide),
                       fun ξ3 hWT3 => by
                         cases ξ3 with
                         | pred jR φR => exact (buildBr (.pred jR φR) hWT3).2
                         | _ => simp [valC, negC, WellTypedIdx] at hWT3⟩⟩
              · -- Branch `j ≥ k`: `CounterBI_ge → ge1 → ge2 → AxNode` (4 → 3 → 2 → 0)
                simp only [hjk, ↓reduceIte]
                have hge : k ≤ j := by omega
                have hD2_exZ : isDisj2 exZForm = true := by rw [hExZEq]; rfl
                have hWT_exZ_emp : WellTypedIdx exZForm (.pred 0 (.neq (.num 0) (.num 0))) := by
                  rw [hExZEq]; exact ⟨rfl, rfl⟩
                let orEmp := compC exZForm (.pred 0 (.neq (.num 0) (.num 0)))
                have hPredCnt : OnlyPreds (setS (setS ηS U Q) Y Q') :=
                  onlyPreds_setS (onlyPreds_setS (validEnv_onlyPreds hVal) U hQ) Y hQ'Ar
                have hOrEmpEq : orEmp = .disj
                    (negC (closeNNF (setN (setN ηN a k) y j) (setS (setS (setS ηS U Q) Y Q') Z EMPTY_PRED) atA))
                    (closeNNF (setN (setN ηN a k) y j) (setS (setS (setS ηS U Q) Y Q') Z EMPTY_PRED)
                      (ProtocolC.TargetCalculus.substNNF x (.var y) B)) := by
                  dsimp [orEmp]; rw [hExZEq]
                  simp only [compC, substSetC, ← negC_substSetC, EMPTY_PRED,
                    closeNNF_substSetC _ hPredCnt Z _ atA,
                    closeNNF_substSetC _ hPredCnt Z _ (ProtocolC.TargetCalculus.substNNF x (.var y) B)]
                have hD2_orE : isDisj2 orEmp = true := by rw [hOrEmpEq]; rfl
                have hWT_orE : WellTypedIdx orEmp (.bit false) := by rw [hOrEmpEq]; trivial
                have hNegAtAEq : compC orEmp (.bit false) =
                    negC (closeNNF (setN (setN ηN a k) y j) (setS (setS (setS ηS U Q) Y Q') Z EMPTY_PRED) atA) := by
                  rw [hOrEmpEq]; rfl
                have hGap := naturalRelation_counter_ge_local
                  (ηN := ηN) (ηS := setS (setS (setS ηS U Q) Y Q') Z EMPTY_PRED)
                  hNat hfree_rel_a hya hge
                have hs4 : 2 ≤ P_env s3 := Nat.le_trans hs3_2 (P_env_ge_self _)
                have hs5 : 2 ≤ P_env (P_env s3) := Nat.le_trans hs4 (P_env_ge_self _)
                exact ⟨.disj exZForm (.pred 0 (.neq (.num 0) (.num 0))) (List.mem_cons_self ..)
                  hD2_exZ hWT_exZ_emp (nat_ord_lt (by omega : 0 < 4))
                  (.disj orEmp (.bit false) (List.mem_cons_self ..) hD2_orE hWT_orE
                    (nat_ord_lt (by omega : 0 < 3))
                    (.conj (compC orEmp (.bit false)) (List.mem_cons_self ..)
                      (by rw [hNegAtAEq]; exact hGap.1) (nat_ord_lt (by omega : 0 < 2))
                      (fun ξ3 => (compC (compC orEmp (.bit false)) ξ3 :: compC orEmp (.bit false) :: orEmp :: exZForm :: Γ_y, 0, O_zero))
                      (fun ξ3 hWT3 => .ax (compC (compC orEmp (.bit false)) ξ3) (List.mem_cons_self ..)
                        (by rw [hNegAtAEq] at hWT3 ⊢; exact hGap.2 ξ3 hWT3))
                      (fun _ _ => subseq_refl _) (fun _ _ => Nat.le_refl 0)
                      (fun _ _ => nat_ord_lt (by omega : 0 < 2)))
                    (subseq_refl _) (Nat.le_refl 0) (nat_ord_lt (by omega : 2 < 3)))
                  (subseq_refl _) (Nat.le_refl 0) (nat_ord_lt (by omega : 3 < 4)),
                  by refine ⟨hs3_2, gallierN_O_nat_le_D_cubic (r := 0) (c := 4) hs3_2 (Nat.zero_le s3) (by decide),
                       by simp only [chIdx, rkSizeC]; exact hs4,
                       hs4, gallierN_O_nat_le_D_cubic (r := 0) (c := 3) hs4 (Nat.zero_le _) (by decide),
                       Nat.le_trans (by decide : 1 ≤ 2) hs5,
                       hs5, gallierN_O_nat_le_D_cubic (r := 0) (c := 2) hs5 (Nat.zero_le _) (by decide),
                       fun ξ3 _ => Nat.le_trans hs5 (Nat.le_trans (Nat.le_add_right _ _) (P_env_ge_self _))⟩⟩
            | _ => cases hWT2
          exact ⟨.conj negCntY (List.mem_cons_self ..) (by rw [hNegCntYEq]; rfl) hPos4
            (fun ξ2 => (compC negCntY ξ2 :: Γ_y,
              if j < k then bp else 0,
              if j < k then O_omegaPowTimes (O_nat γ) (H * k + 3) else O_nat 4))
            (fun ξ2 hWT2 => (buildQ' ξ2 hWT2).1)
            (fun _ _ => subseq_refl _)
            (fun _ _ => by split; exact Nat.le_refl bp; exact Nat.zero_le bp)
            (fun _ _ => by
              split
              · exact omegaPowTimes_lt_coeff (O_nat γ) (by omega : H * k + 3 < H * k + 4)
              · exact omegaPowTimes_lt_exp (nat_ord_lt (by dsimp [γ]; omega : 0 < γ)) 4 (by omega)),
            by refine ⟨Nat.le_trans hs'2 (Nat.le_trans hs1_ge hs2_ge),
                 gallierN_omegaPowTimes_bi_le_D_cubic
                   (by omega : b2 ≤ s2) (by omega : h2 ≤ s2) (by omega : k ≤ s2) (by decide),
                 fun ξ2 hWT2 => (buildQ' ξ2 hWT2).2⟩⟩
        | _ => cases hWT1
      exact ⟨.cut (b0 := d2) (b1 := bp)
        (α0 := O_omegaPowTimes (O_nat γ) (h2 + 2))
        (α1 := O_omegaPowTimes (O_nat γ) (H * k + 5))
        (counterC k Q) (by rw [hHighCounter]; dsimp [bp]; omega) hPosU
        hLeft'.1
        (.conj negCnt (List.mem_cons_self ..) (by rw [hNegCntEq]; rfl) hPos5
          (fun ξ1 => (compC negCnt ξ1 :: negCnt :: Γ_k, bp, O_omegaPowTimes (O_nat γ) (H * k + 4)))
          (fun ξ1 hWT1 => (buildY ξ1 hWT1).1)
          (fun _ _ => subseq_refl _) (fun _ _ => Nat.le_refl bp)
          (fun _ _ => omegaPowTimes_lt_coeff (O_nat γ) (by omega : H * k + 4 < H * k + 5)))
        (subseq_refl _) (subseq_refl _)
        (by dsimp [bp]; omega) (Nat.le_refl bp)
        (omegaPowTimes_lt_coeff (O_nat γ) (by rw [hMulK]; dsimp [H]; omega))
        (omegaPowTimes_lt_coeff (O_nat γ) (by rw [hMulK]; dsimp [H]; omega)),
        by refine ⟨hs'2,
             gallierN_omegaPowTimes_le_D_cubic (by omega : b2 ≤ s') (by omega : h2 ≤ s')
               (by omega : k ≤ s') (by decide),
             hRkCounter k Q s' hss' hQ',
             hLeft'.2,
             Nat.le_trans hs'2 hs1_ge,
             gallierN_omegaPowTimes_bi_le_D_cubic
               (by omega : b2 ≤ s1) (by omega : h2 ≤ s1) (by omega : k ≤ s1) (by decide),
             fun ξ1 hWT1 => (buildY ξ1 hWT1).2⟩⟩
  -- Top of `BI`: step via `.rep` into `unfoldBI kb QV` at `P_env s`!
  let kb := Classical.choose (hVal.1 b)
  let hkb := Classical.choose_spec (hVal.1 b)
  let QV := Classical.choose (hVal.2 V)
  let hSpecV := Classical.choose_spec (hVal.2 V)
  have hTopEq : closeSeq ηN ηS (ProtocolC.TargetCalculus.biValue x Y Z b V B :: side) = valC kb QV :: Γ := by
    simp only [closeSeq, List.map_cons, hValBV kb QV hkb hSpecV.1]; rfl
  have hUnf := unfoldBI kb QV (P_env s) hSpecV.2 (P_env_ge_self s)
    (Nat.le_trans (hEnv.1 b kb hkb) (P_env_ge_self s))
    (Nat.le_trans (hEnv.2 V QV hSpecV.1) (P_env_ge_self s))
  rw [hTopEq]
  exact ⟨.rep hUnf.1 (subseq_refl _) (Nat.le_refl bp)
    (omegaPowTimes_lt_exp (nat_ord_lt (by omega : γ < b2 + 2)) (H * (kb + 1) + 1) (by omega))
    (ch_omega_times_pos (b2 + 1) (h2 + 1)),
    by refine ⟨hs, gallierN_raw_ord_le_D_cubic hb2 hh2, hUnf.2⟩⟩

private theorem ch_ax {Γ s} {A : CForm} {hIn : A ∈ Γ} {hT : isTrueLit A = true}
    (h1 : 2 ≤ s) : ClosedH0Charged (.ax A hIn hT) s := h1

private theorem ch_id {Γ s} {A : CForm} {hAr : highRank A = 0} {hCl : noFreeSetVar A = true}
    {hIn1 : A ∈ Γ} {hIn2 : negC A ∈ Γ}
    (h1 : 2 ≤ s) (hRk : arRank A ≤ s) : ClosedH0Charged (.id A hAr hCl hIn1 hIn2) s := ⟨h1, hRk⟩

private theorem ch_rep {Γ b β Γ' b' α' s} {c : ClosedH0 Γ' b' α'}
    {hSub : Subseq Γ' Γ} {hB : b' ≤ b} {hOrd : ordLt α' β} {hPos : ordLt O_zero β}
    (h1 : 2 ≤ s) (h2 : ProtocolC.A2LifetimeRank28.gallierN (toR28 β) ≤ D_cubic s)
    (hc : ClosedH0Charged c (P_env s)) :
    ClosedH0Charged (.rep c hSub hB hOrd hPos) s := ⟨h1, h2, hc⟩

private theorem ch_conj {Γ b β s} {A : CForm} {hIn : A ∈ Γ} {hC2 : isConj2 A = true}
    {hPos : ordLt O_zero β}
    {childSpec : Idx → List CForm × Nat × NFOrd}
    {children : ∀ ξ, WellTypedIdx A ξ → ClosedH0 (childSpec ξ).1 (childSpec ξ).2.1 (childSpec ξ).2.2}
    {hSubC : ∀ ξ, WellTypedIdx A ξ → Subseq (childSpec ξ).1 (compC A ξ :: Γ)}
    {hB : ∀ ξ, WellTypedIdx A ξ → (childSpec ξ).2.1 ≤ b}
    {hOrd : ∀ ξ, WellTypedIdx A ξ → ordLt (childSpec ξ).2.2 β}
    (h1 : 2 ≤ s) (h2 : ProtocolC.A2LifetimeRank28.gallierN (toR28 β) ≤ D_cubic s)
    (hc : ∀ ξ (hWT : WellTypedIdx A ξ), ClosedH0Charged (children ξ hWT) (P_env (s + chIdx ξ))) :
    ClosedH0Charged (.conj A hIn hC2 hPos childSpec children hSubC hB hOrd) s := ⟨h1, h2, hc⟩

private theorem ch_disj {Γ b β Γ' b' α' s} {A : CForm} {ζ : Idx}
    {hIn : A ∈ Γ} {hD2 : isDisj2 A = true} {hWT : WellTypedIdx A ζ} {hPos : ordLt O_zero β}
    {c : ClosedH0 Γ' b' α'} {hSubC : Subseq Γ' (compC A ζ :: Γ)} {hB : b' ≤ b} {hOrd : ordLt α' β}
    (h1 : 2 ≤ s) (h2 : ProtocolC.A2LifetimeRank28.gallierN (toR28 β) ≤ D_cubic s)
    (hζ : chIdx ζ ≤ P_env s) (hc : ClosedH0Charged c (P_env s)) :
    ClosedH0Charged (.disj A ζ hIn hD2 hWT hPos c hSubC hB hOrd) s := ⟨h1, h2, hζ, hc⟩

private theorem ch_cut {Γ b β Γ0 Γ1 b0 b1 α0 α1 s} {C : CForm}
    {hC : highRank C ≤ b} {hPos : ordLt O_zero β}
    {c0 : ClosedH0 Γ0 b0 α0} {c1 : ClosedH0 Γ1 b1 α1}
    {hSub0 : Subseq Γ0 (C :: Γ)} {hSub1 : Subseq Γ1 (negC C :: Γ)}
    {hB0 : b0 ≤ b} {hB1 : b1 ≤ b} {hOrd0 : ordLt α0 β} {hOrd1 : ordLt α1 β}
    (h1 : 2 ≤ s) (h2 : ProtocolC.A2LifetimeRank28.gallierN (toR28 β) ≤ D_cubic s)
    (hRk : rkSizeC C ≤ P_env s) (hc0 : ClosedH0Charged c0 (P_env s)) (hc1 : ClosedH0Charged c1 (P_env s)) :
    ClosedH0Charged (.cut C hC hPos c0 c1 hSub0 hSub1 hB0 hB1 hOrd0 hOrd1) s := ⟨h1, h2, hRk, hc0, hc1⟩

private theorem gallierN_omega_two_le_D_cubic {s : Nat} :
    ProtocolC.A2LifetimeRank28.gallierN (toR28 (O_omegaPowTimes (O_nat 1) 2)) ≤ D_cubic s :=
  gallierN_raw_ord_le_D_cubic (b := 0) (h := 0) (Nat.zero_le s) (Nat.zero_le s)

private noncomputable def charged_and_step
    {side : List TC_NNFForm} {a b : TC_NNFForm}
    {p1 : TC_RWProof (a :: side)} {p2 : TC_RWProof (b :: side)}
    {ηN : NumEnv} {ηS : SetEnv} {s : Nat}
    (hs : 2 ≤ s) (hLen : ProtocolC.TargetCalculus.rwLen (.and side a b p1 p2) ≤ s)
    (d1 : ChargedH0 (closeSeq ηN ηS (a :: side)) (proofHighBound p1) (initialH0Ord p1) (P_env (s + 1)))
    (d2 : ChargedH0 (closeSeq ηN ηS (b :: side)) (proofHighBound p2) (initialH0Ord p2) (P_env (s + 1))) :
    ChargedH0 (closeSeq ηN ηS (.and a b :: side))
      (proofHighBound (.and side a b p1 p2)) (initialH0Ord (.and side a b p1 p2)) s := by
  have hOrd1 : ordLt (initialH0Ord p1) (initialH0Ord (.and side a b p1 p2)) := by
    dsimp [initialH0Ord, proofBIDepth, proofHeight]
    by_cases hlt : proofBIDepth p1 < max (proofBIDepth p1) (proofBIDepth p2)
    · exact omegaPowTimes_lt_exp (nat_ord_lt (by omega)) _ (by omega)
    · have heq : max (proofBIDepth p1) (proofBIDepth p2) = proofBIDepth p1 := by omega
      rw [heq]; exact omegaPowTimes_lt_coeff _ (by omega)
  have hOrd2 : ordLt (initialH0Ord p2) (initialH0Ord (.and side a b p1 p2)) := by
    dsimp [initialH0Ord, proofBIDepth, proofHeight]
    by_cases hlt : proofBIDepth p2 < max (proofBIDepth p1) (proofBIDepth p2)
    · exact omegaPowTimes_lt_exp (nat_ord_lt (by omega)) _ (by omega)
    · have heq : max (proofBIDepth p1) (proofBIDepth p2) = proofBIDepth p2 := by omega
      rw [heq]; exact omegaPowTimes_lt_coeff _ (by omega)
  exact ⟨.conj (closeNNF ηN ηS (.and a b)) (List.mem_cons_self ..) rfl
    (ch_omega_times_pos _ _)
    (fun ξ => match ξ with
      | .bit false => (closeSeq ηN ηS (a :: side), proofHighBound p1, initialH0Ord p1)
      | .bit true => (closeSeq ηN ηS (b :: side), proofHighBound p2, initialH0Ord p2)
      | _ => (closeSeq ηN ηS (.and a b :: side), 0, O_zero))
    (fun ξ hWT => match ξ with
      | .bit false => d1.1
      | .bit true => d2.1
      | .num _ | .pred _ _ | .unit => False.elim hWT)
    (fun ξ hWT => by
      cases ξ with
      | bit fl =>
        cases fl <;> intro F hF <;> rcases List.mem_cons.mp hF with rfl | hS <;>
          first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS)
      | _ => cases hWT)
    (fun ξ hWT => by cases ξ with | bit fl => cases fl <;> simp [proofHighBound] <;> omega | _ => cases hWT)
    (fun ξ hWT => by cases ξ with | bit fl => (cases fl; exact hOrd1; exact hOrd2) | _ => cases hWT),
   ch_conj hs (gallierN_raw_ord_le_D_cubic
      (Nat.le_trans (proofBIDepth_le_rwLen (.and side a b p1 p2)) hLen)
      (Nat.le_trans (proofHeight_le_rwLen (.and side a b p1 p2)) hLen))
    (fun ξ hWT => by cases ξ with | bit fl => (cases fl; exact d1.2; exact d2.2) | _ => cases hWT)⟩

private noncomputable def charged_allNum_step
    {side : List TC_NNFForm} {x : Nat} {body : TC_NNFForm} {eigen : Nat}
    {hfree : ProtocolC.TargetCalculus.freeForTermNNF x (.var eigen) body = true}
    {he_side : ∀ f ∈ side, eigen ∉ ProtocolC.TargetCalculus.freeVarsNNF f}
    {he_f : eigen ∉ ProtocolC.TargetCalculus.freeVarsNNF (.all x body)}
    {p : TC_RWProof (ProtocolC.TargetCalculus.substNNF x (.var eigen) body :: side)}
    {ηN : NumEnv} {ηS : SetEnv} {s : Nat}
    (hs : 2 ≤ s) (hLen : ProtocolC.TargetCalculus.rwLen (.allNum side x body eigen hfree he_side he_f p) ≤ s)
    (mkC : ∀ k : Nat, ChargedH0 (closeSeq (setN ηN eigen k) ηS
      (ProtocolC.TargetCalculus.substNNF x (.var eigen) body :: side))
      (proofHighBound p) (initialH0Ord p) (P_env (s + chIdx (.num k)))) :
    ChargedH0 (closeSeq ηN ηS (.all x body :: side))
      (proofHighBound (.allNum side x body eigen hfree he_side he_f p))
      (initialH0Ord (.allNum side x body eigen hfree he_side he_f p)) s :=
  ⟨.conj (closeNNF ηN ηS (.all x body)) (List.mem_cons_self ..) rfl
    (ch_omega_times_pos (proofBIDepth p) (proofHeight p + 1))
    (fun ξ => match ξ with
      | .num k => (closeSeq (setN ηN eigen k) ηS (ProtocolC.TargetCalculus.substNNF x (.var eigen) body :: side),
                   proofHighBound p, initialH0Ord p)
      | _ => (closeSeq ηN ηS (.all x body :: side), 0, O_zero))
    (fun ξ hWT => match ξ with
      | .num k => (mkC k).1
      | .bit _ | .pred _ _ | .unit => False.elim hWT)
    (fun ξ hWT => by
      cases ξ with
      | num k =>
        have hSubEq : closeNNF (setN ηN eigen k) ηS (ProtocolC.TargetCalculus.substNNF x (.var eigen) body) =
            compC (closeNNF ηN ηS (.all x body)) (.num k) := by
          simp only [closeNNF, compC, closeNNF_substNumC]
          have he_eq : setN ηN eigen k eigen = some k := by simp [setN]
          rw [closeNNF_substNNF_var he_eq hfree]
          apply closeNNF_coincide
          · intro z hz
            by_cases hzx : z = x
            · subst hzx; simp [setN]
            · have hze : z ≠ eigen := fun heq => he_f (by subst heq; simp [ProtocolC.TargetCalculus.freeVarsNNF, hz, hzx])
              simp [setN, hzx, hze]
          · intro _ _; rfl
        have hSideEq : closeSeq (setN ηN eigen k) ηS side = closeSeq ηN ηS side := by
          dsimp [closeSeq]; apply List.map_congr_left; intro q hq; exact closeNNF_setN_not_mem (he_side q hq)
        intro F hF
        simp only [closeSeq, List.map_cons] at hF
        rcases List.mem_cons.mp hF with rfl | hS
        · rw [hSubEq]; exact List.mem_cons_self ..
        · have hS' : F ∈ closeSeq ηN ηS side := by rw [← hSideEq]; exact hS
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS')
      | _ => cases hWT)
    (fun ξ hWT => by cases ξ with | num _ => exact Nat.le_refl _ | _ => cases hWT)
    (fun ξ hWT => by cases ξ with | num _ => exact omegaPowTimes_lt_coeff _ (by simp [proofHeight]) | _ => cases hWT),
   ch_conj hs (gallierN_raw_ord_le_D_cubic
      (Nat.le_trans (proofBIDepth_le_rwLen (.allNum side x body eigen hfree he_side he_f p)) hLen)
      (Nat.le_trans (proofHeight_le_rwLen (.allNum side x body eigen hfree he_side he_f p)) hLen))
    (fun ξ hWT => by cases ξ with | num k => exact (mkC k).2 | _ => cases hWT)⟩

private noncomputable def charged_allSet_step
    {side : List TC_NNFForm} {X : Nat} {body : TC_NNFForm} {eigen : Nat}
    {hfree : ProtocolC.TargetCalculus.freeForSetNNF X eigen body = true}
    {he_side : ∀ f ∈ side, eigen ∉ ProtocolC.TargetCalculus.freeSetVarsNNF f}
    {he_f : eigen ∉ ProtocolC.TargetCalculus.freeSetVarsNNF (.allSet X body)}
    {p : TC_RWProof (ProtocolC.TargetCalculus.substSetNNF X eigen body :: side)}
    {ηN : NumEnv} {ηS : SetEnv} {s : Nat}
    (hVal : ValidEnv ηN ηS) (hs : 2 ≤ s)
    (hLen : ProtocolC.TargetCalculus.rwLen (.allSet side X body eigen hfree he_side he_f p) ≤ s)
    (mkC : ∀ j φ, isArPredRef (.pred j φ) = true →
      ChargedH0 (closeSeq ηN (setS ηS eigen (.pred j φ))
        (ProtocolC.TargetCalculus.substSetNNF X eigen body :: side))
        (proofHighBound p) (initialH0Ord p) (P_env (s + chIdx (.pred j φ)))) :
    ChargedH0 (closeSeq ηN ηS (.allSet X body :: side))
      (proofHighBound (.allSet side X body eigen hfree he_side he_f p))
      (initialH0Ord (.allSet side X body eigen hfree he_side he_f p)) s :=
  ⟨.conj (closeNNF ηN ηS (.allSet X body)) (List.mem_cons_self ..) rfl
    (ch_omega_times_pos (proofBIDepth p) (proofHeight p + 1))
    (fun ξ => match ξ with
      | .pred j φ =>
        (closeSeq ηN (setS ηS eigen (.pred j φ)) (ProtocolC.TargetCalculus.substSetNNF X eigen body :: side),
         proofHighBound p, initialH0Ord p)
      | _ => (closeSeq ηN ηS (.allSet X body :: side), 0, O_zero))
    (fun ξ hWT => match ξ with
      | .pred j φ =>
        have hArP : isArPredRef (.pred j φ) = true := by
          simp [closeNNF, WellTypedIdx] at hWT; simp [isArPredRef, hWT.1, hWT.2]
        (mkC j φ hArP).1
      | .bit _ | .num _ | .unit => False.elim hWT)
    (fun ξ hWT => by
      cases ξ with
      | pred j φ =>
        have hSubEq : closeNNF ηN (setS ηS eigen (.pred j φ)) (ProtocolC.TargetCalculus.substSetNNF X eigen body) =
            compC (closeNNF ηN ηS (.allSet X body)) (.pred j φ) := by
          simp only [closeNNF, compC, closeNNF_substSetC ηN (validEnv_onlyPreds hVal)]
          have he_eq : setS ηS eigen (.pred j φ) eigen = some (.pred j φ) := by simp [setS]
          rw [closeNNF_substSetNNF_var he_eq hfree]
          apply closeNNF_coincide
          · intro _ _; rfl
          · intro W hW
            by_cases hWX : W = X
            · subst hWX; simp [setS]
            · have hWe : W ≠ eigen := fun heq => he_f (by subst heq; simp [ProtocolC.TargetCalculus.freeSetVarsNNF, hW, hWX])
              simp [setS, hWX, hWe]
        have hSideEq : closeSeq ηN (setS ηS eigen (.pred j φ)) side = closeSeq ηN ηS side := by
          dsimp [closeSeq]; apply List.map_congr_left; intro q hq; exact closeNNF_setS_not_mem (he_side q hq)
        intro F hF
        simp only [closeSeq, List.map_cons] at hF
        rcases List.mem_cons.mp hF with rfl | hS
        · rw [hSubEq]; exact List.mem_cons_self ..
        · have hS' : F ∈ closeSeq ηN ηS side := by rw [← hSideEq]; exact hS
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS')
      | _ => cases hWT)
    (fun ξ hWT => by cases ξ with | pred _ _ => exact Nat.le_refl _ | _ => cases hWT)
    (fun ξ hWT => by cases ξ with | pred _ _ => exact omegaPowTimes_lt_coeff _ (by simp [proofHeight]) | _ => cases hWT),
   ch_conj hs (gallierN_raw_ord_le_D_cubic
      (Nat.le_trans (proofBIDepth_le_rwLen (.allSet side X body eigen hfree he_side he_f p)) hLen)
      (Nat.le_trans (proofHeight_le_rwLen (.allSet side X body eigen hfree he_side he_f p)) hLen))
    (fun ξ hWT => by
      cases ξ with
      | pred j φ =>
        have hArP : isArPredRef (.pred j φ) = true := by
          simp [closeNNF, WellTypedIdx] at hWT; simp [isArPredRef, hWT.1, hWT.2]
        exact (mkC j φ hArP).2
      | _ => cases hWT)⟩

private noncomputable def charged_exNum_step
    {side : List TC_NNFForm} {x : Nat} {body : TC_NNFForm} {t : TC_Term}
    {hfree : ProtocolC.TargetCalculus.freeForTermNNF x t body = true}
    {p : TC_RWProof (ProtocolC.TargetCalculus.substNNF x t body :: side)}
    {ηN : NumEnv} {ηS : SetEnv} {s : Nat}
    (hVal : ValidEnv ηN ηS) (hEnv : EnvBounded ηN ηS s) (hs : 2 ≤ s)
    (hLen : ProtocolC.TargetCalculus.rwLen (.exNum side x body t hfree p) ≤ s)
    (dp : ChargedH0 (closeSeq ηN ηS (ProtocolC.TargetCalculus.substNNF x t body :: side))
      (proofHighBound p) (initialH0Ord p) (P_env s)) :
    ChargedH0 (closeSeq ηN ηS (.ex x body :: side))
      (proofHighBound (.exNum side x body t hfree p))
      (initialH0Ord (.exNum side x body t hfree p)) s := by
  have hLt : ProtocolC.TargetCalculus.termLen t ≤ s := by
    have hgw := groupWidth_mem_le (w := ProtocolC.TargetCalculus.termLen t)
      (ws := [ProtocolC.TargetCalculus.nnfLen (.ex x body), ProtocolC.TargetCalculus.termLen t])
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
  let k := evalTerm (closeTerm ηN t)
  have hkLe : chIdx (.num k) ≤ P_env s := by
    simp only [chIdx, k]
    have h1 := evalTerm_closeTerm_le hEnv.1 t
    have h2 := Nat.pow_le_pow_right (by omega : 0 < s + 2) hLt
    exact Nat.le_trans h1 (Nat.le_trans h2 (pow_plus2_le_P_env s))
  have hTE : TermEquiv (closeNNF ηN ηS (ProtocolC.TargetCalculus.substNNF x t body))
                       (compC (closeNNF ηN ηS (.ex x body)) (.num k)) := by
    simp only [closeNNF, compC, closeNNF_substNumC]
    exact closeNNF_substNNF_termEquiv (fun z _ => hVal.1 z) hfree
  let hSubTE : SubseqTE (closeSeq ηN ηS (ProtocolC.TargetCalculus.substNNF x t body :: side))
      (compC (closeNNF ηN ηS (.ex x body)) (.num k) :: closeSeq ηN ηS (.ex x body :: side)) :=
    subseqTE_cons hTE (subseqTE_of_subseq (fun F hF => List.mem_cons_of_mem _ hF))
  exact ⟨.disj (closeNNF ηN ηS (.ex x body)) (.num k) (List.mem_cons_self ..) rfl trivial
    (ch_omega_times_pos (proofBIDepth p) (proofHeight p + 1))
    (closedH0MapTermEquiv hSubTE dp.1) (subseq_refl _) (Nat.le_refl _)
    (omegaPowTimes_lt_coeff (O_nat (proofBIDepth p + 1)) (by simp [proofHeight])),
   ch_disj hs (gallierN_raw_ord_le_D_cubic
      (Nat.le_trans (proofBIDepth_le_rwLen (.exNum side x body t hfree p)) hLen)
      (Nat.le_trans (proofHeight_le_rwLen (.exNum side x body t hfree p)) hLen))
    hkLe (closedH0Charged_mapTermEquiv hSubTE dp.1 (P_env s) dp.2)⟩

private noncomputable def charged_exSet_step
    {side : List TC_NNFForm} {X : Nat} {body : TC_NNFForm} {Y : Nat}
    {hfree : ProtocolC.TargetCalculus.freeForSetNNF X Y body = true}
    {p : TC_RWProof (ProtocolC.TargetCalculus.substSetNNF X Y body :: side)}
    {ηN : NumEnv} {ηS : SetEnv} {s : Nat}
    (hVal : ValidEnv ηN ηS) (hEnv : EnvBounded ηN ηS s) (hs : 2 ≤ s)
    (hLen : ProtocolC.TargetCalculus.rwLen (.exSet side X body Y hfree p) ≤ s)
    (dp : ChargedH0 (closeSeq ηN ηS (ProtocolC.TargetCalculus.substSetNNF X Y body :: side))
      (proofHighBound p) (initialH0Ord p) (P_env s)) :
    ChargedH0 (closeSeq ηN ηS (.exSet X body :: side))
      (proofHighBound (.exSet side X body Y hfree p))
      (initialH0Ord (.exSet side X body Y hfree p)) s := by
  let hExY := hVal.2 Y
  let hSpec := Classical.choose_spec hExY
  cases hP : Classical.choose hExY with
  | var _ => exact False.elim (by have := hSpec.2; rw [hP] at this; simp [isArPredRef] at this)
  | pred j φ =>
    have hWT : WellTypedIdx (closeNNF ηN ηS (.exSet X body)) (.pred j φ) := by
      have hAr := hSpec.2; rw [hP] at hAr
      simp only [isArPredRef, Bool.and_eq_true, beq_iff_eq] at hAr; exact hAr
    have hSubEq : closeNNF ηN ηS (ProtocolC.TargetCalculus.substSetNNF X Y body) =
        compC (closeNNF ηN ηS (.exSet X body)) (.pred j φ) := by
      simp only [closeNNF, compC, closeNNF_substSetC ηN (validEnv_onlyPreds hVal)]
      exact closeNNF_substSetNNF_var (hP ▸ hSpec.1) hfree
    have hChP : chIdx (.pred j φ) ≤ P_env s := by
      have h1 : rkSizeRef (.pred j φ) ≤ s := hEnv.2 Y (.pred j φ) (hP ▸ hSpec.1)
      exact Nat.le_trans h1 (P_env_ge_self s)
    exact ⟨.disj (closeNNF ηN ηS (.exSet X body)) (.pred j φ) (List.mem_cons_self ..) rfl hWT
      (ch_omega_times_pos (proofBIDepth p) (proofHeight p + 1)) dp.1
      (fun F hF => by rcases List.mem_cons.mp hF with rfl | hS; rw [hSubEq]; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS))
      (Nat.le_refl _) (omegaPowTimes_lt_coeff (O_nat (proofBIDepth p + 1)) (by simp [proofHeight])),
     ch_disj hs (gallierN_raw_ord_le_D_cubic
        (Nat.le_trans (proofBIDepth_le_rwLen (.exSet side X body Y hfree p)) hLen)
        (Nat.le_trans (proofHeight_le_rwLen (.exSet side X body Y hfree p)) hLen))
      hChP dp.2⟩

private noncomputable def charged_cut_step
    {side : List TC_NNFForm} {f : TC_NNFForm}
    {p1 : TC_RWProof (f :: side)} {p2 : TC_RWProof (ProtocolC.TargetCalculus.dualNNF f :: side)}
    {ηN : NumEnv} {ηS : SetEnv} {s : Nat}
    (hEnv : EnvBounded ηN ηS s) (hs : 2 ≤ s)
    (hLen : ProtocolC.TargetCalculus.rwLen (.cut side f p1 p2) ≤ s)
    (d1 : ChargedH0 (closeSeq ηN ηS (f :: side)) (proofHighBound p1) (initialH0Ord p1) (P_env s))
    (d2 : ChargedH0 (closeSeq ηN ηS (ProtocolC.TargetCalculus.dualNNF f :: side)) (proofHighBound p2) (initialH0Ord p2) (P_env s)) :
    ChargedH0 (closeSeq ηN ηS side)
      (proofHighBound (.cut side f p1 p2)) (initialH0Ord (.cut side f p1 p2)) s := by
  have hLf : ProtocolC.TargetCalculus.nnfLen f ≤ s := by
    have hgw := groupWidth_mem_le (w := ProtocolC.TargetCalculus.nnfLen f)
      (ws := [ProtocolC.TargetCalculus.nnfLen f]) (List.mem_cons_self ..)
    simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
  have hRkF : rkSizeC (closeNNF ηN ηS f) ≤ P_env s := by
    have h1 := rkSizeC_closeNNF_le (ηN := ηN) (by omega) hEnv.2 f
    have h2 := rkSizeNNF_le_nnfLen f
    have h3 := linear_quad_le_P_env (Nat.le_trans h2 hLf) (Nat.le_refl (s + 1))
    omega
  have hOrd1 : ordLt (initialH0Ord p1) (initialH0Ord (.cut side f p1 p2)) := by
    dsimp [initialH0Ord, proofBIDepth, proofHeight]
    by_cases hlt : proofBIDepth p1 < max (proofBIDepth p1) (proofBIDepth p2)
    · exact omegaPowTimes_lt_exp (nat_ord_lt (by omega)) _ (by omega)
    · have heq : max (proofBIDepth p1) (proofBIDepth p2) = proofBIDepth p1 := by omega
      rw [heq]; exact omegaPowTimes_lt_coeff _ (by omega)
  have hOrd2 : ordLt (initialH0Ord p2) (initialH0Ord (.cut side f p1 p2)) := by
    dsimp [initialH0Ord, proofBIDepth, proofHeight]
    by_cases hlt : proofBIDepth p2 < max (proofBIDepth p1) (proofBIDepth p2)
    · exact omegaPowTimes_lt_exp (nat_ord_lt (by omega)) _ (by omega)
    · have heq : max (proofBIDepth p1) (proofBIDepth p2) = proofBIDepth p2 := by omega
      rw [heq]; exact omegaPowTimes_lt_coeff _ (by omega)
  exact ⟨.cut (closeNNF ηN ηS f)
    (by rw [highRank_closeNNF]; simp [proofHighBound]; omega)
    (ch_omega_times_pos _ _) d1.1 d2.1
    (subseq_refl _)
    (by simp only [closeSeq, List.map_cons, closeNNF_dualNNF]; exact subseq_refl _)
    (by simp [proofHighBound]; omega) (by simp [proofHighBound]; omega) hOrd1 hOrd2,
   ch_cut hs (gallierN_raw_ord_le_D_cubic
      (Nat.le_trans (proofBIDepth_le_rwLen (.cut side f p1 p2)) hLen)
      (Nat.le_trans (proofHeight_le_rwLen (.cut side f p1 p2)) hLen))
    hRkF d1.2 d2.2⟩

/-- **Master Charged Compiler (`chargedRWToClosedH0`)**:
    Compiles ANY checked `TargetCalculus.RWProof` into a `ClosedH0` derivation TOGETHER WITH
    its verified `ClosedH0Charged` certificate at any `s ≥ max 2 (rwLen p)` bounding `(ηN, ηS)`! -/
noncomputable def chargedRWToClosedH0 {Γ : List TC_NNFForm} (p : TC_RWProof Γ)
    (hDom : ProtocolC.TargetCalculus.checkDomain p)
    (ηN : NumEnv) (ηS : SetEnv) (s : Nat)
    (hVal : ValidEnv ηN ηS) (hEnv : EnvBounded ηN ηS s)
    (hs : 2 ≤ s) (hLen : ProtocolC.TargetCalculus.rwLen p ≤ s) :
    ChargedH0 (closeSeq ηN ηS Γ) (proofHighBound p) (initialH0Ord p) s := by
  induction p generalizing ηN ηS s with
  | ax1 side atom hatom =>
    cases atom with
    | eq t1 t2 =>
      let s1 := closeTerm ηN t1
      let s2 := closeTerm ηN t2
      by_cases hEq : evalTerm s1 = evalTerm s2
      · exact ⟨.rep (.ax (.eq s1 s2) (List.mem_cons_self ..) (by simp [isTrueLit, hEq]))
          (subseq_refl _) (Nat.le_refl 0) (ch_omega_times_pos 0 0) (ch_omega_times_pos 0 0),
          ch_rep hs gallierN_omega_two_le_D_cubic (ch_ax (Nat.le_trans hs (P_env_ge_self _)))⟩
      · exact ⟨.rep (.ax (.neq s1 s2) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by simp [isTrueLit, hEq]))
          (subseq_refl _) (Nat.le_refl 0) (ch_omega_times_pos 0 0) (ch_omega_times_pos 0 0),
          ch_rep hs gallierN_omega_two_le_D_cubic (ch_ax (Nat.le_trans hs (P_env_ge_self _)))⟩
    | mem t X =>
      have hArA : highRank (closeNNF ηN ηS (.mem t X)) = 0 := rfl
      have hClA : noFreeSetVar (closeNNF ηN ηS (.mem t X)) = true :=
        noFreeSetVar_closeNNF_arith rfl (fun Y _ => hVal.2 Y)
      have hRankA : arRank (closeNNF ηN ηS (.mem t X)) ≤ P_env s := by
        have h1 := arRank_le_rkSizeC (closeNNF ηN ηS (.mem t X))
        have h2 := rkSizeC_closeNNF_le (ηN := ηN) (by omega) hEnv.2 (.mem t X)
        simp only [rkSizeNNF, Nat.one_mul] at h2
        have h3 := linear_quad_le_P_env (s := s) (a := 1) (b := s + 1) (by omega) (Nat.le_refl _)
        simp only [Nat.one_mul] at h3; omega
      exact ⟨.rep (.id (closeNNF ηN ηS (.mem t X)) hArA hClA
            (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (subseq_refl _) (Nat.le_refl 0)
        (ordLt_trans (nat_lt_omega _) (omegaPowTimes_lt_coeff (O_nat 1) (by omega : 1 < 2)))
        (ch_omega_times_pos 0 0),
       ch_rep hs gallierN_omega_two_le_D_cubic (ch_id (Nat.le_trans hs (P_env_ge_self _)) hRankA)⟩
    | neq _ _ | nmem _ _ | and _ _ | or _ _ | all _ _ | ex _ _ | allSet _ _ | exSet _ _ =>
      exact False.elim (by simp [ProtocolC.TargetCalculus.isAtomNNF] at hatom)
  | ax2Subst side x lit s0 t0 hlit =>
    let cs := closeTerm ηN s0
    let ct := closeTerm ηN t0
    by_cases hNeq : evalTerm cs ≠ evalTerm ct
    · exact ⟨.rep (.ax (.neq cs ct) (List.mem_cons_self ..) (by simp [isTrueLit, hNeq]))
        (subseq_refl _) (Nat.le_refl 0) (ch_omega_times_pos 0 0) (ch_omega_times_pos 0 0),
       ch_rep hs gallierN_omega_two_le_D_cubic (ch_ax (Nat.le_trans hs (P_env_ge_self _)))⟩
    · have hEqST : evalTerm cs = evalTerm ct := by omega
      have hFreeS : ProtocolC.TargetCalculus.freeForTermNNF x s0 lit = true := by
        cases lit <;> simp [ProtocolC.TargetCalculus.isLiteralNNF] at hlit <;> rfl
      have hFreeT : ProtocolC.TargetCalculus.freeForTermNNF x t0 lit = true := by
        cases lit <;> simp [ProtocolC.TargetCalculus.isLiteralNNF] at hlit <;> rfl
      have hTE : TermEquiv (closeNNF ηN ηS (ProtocolC.TargetCalculus.substNNF x t0 lit))
                           (closeNNF ηN ηS (ProtocolC.TargetCalculus.substNNF x s0 lit)) := by
        have h1 := closeNNF_substNNF_termEquiv (ηN := ηN) (ηS := ηS) (fun z _ => hVal.1 z) hFreeT
        have h2 := closeNNF_substNNF_termEquiv (ηN := ηN) (ηS := ηS) (fun z _ => hVal.1 z) hFreeS
        rw [← hEqST] at h1
        exact termEquiv_trans h1 (termEquiv_symm h2)
      have hArL : ProtocolC.TargetCalculus.isArithmeticNNF (ProtocolC.TargetCalculus.substNNF x t0 lit) = true := by
        cases lit <;> simp [ProtocolC.TargetCalculus.isLiteralNNF] at hlit <;> rfl
      let cT := closeNNF ηN ηS (ProtocolC.TargetCalculus.substNNF x t0 lit)
      let cS := closeNNF ηN ηS (ProtocolC.TargetCalculus.substNNF x s0 lit)
      have hHighT : highRank cT = 0 := by
        dsimp [cT]; rw [highRank_closeNNF]; exact highRankNNF_eq_zero_of_isArithmetic hArL
      have hClT : noFreeSetVar cT = true :=
        noFreeSetVar_closeNNF_arith hArL (fun X _ => hVal.2 X)
      have hRankT : arRank cT ≤ P_env s := by
        have h1 := arRank_le_rkSizeC cT
        have h2 := rkSizeC_closeNNF_le (ηN := ηN) (by omega) hEnv.2 (ProtocolC.TargetCalculus.substNNF x t0 lit)
        rw [rkSizeNNF_substNNF] at h2
        have hLitRk : rkSizeNNF lit = 1 := by
          cases lit <;> simp [ProtocolC.TargetCalculus.isLiteralNNF] at hlit <;> rfl
        rw [hLitRk, Nat.one_mul] at h2
        change rkSizeC cT ≤ s + 1 at h2
        have h3 := linear_quad_le_P_env (s := s) (a := 1) (b := s + 1) (by omega) (Nat.le_refl _)
        simp only [Nat.one_mul] at h3; omega
      exact ⟨.rep (arTermEquivId (arRank cT) cT cS (Nat.le_refl _) hHighT hClT hTE
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            (by rw [← closeNNF_dualNNF]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (subseq_refl _) (Nat.le_refl 0)
        (ordLt_trans (nat_lt_omega _) (omegaPowTimes_lt_coeff (O_nat 1) (by omega : 1 < 2)))
        (ch_omega_times_pos 0 0),
       ch_rep hs gallierN_omega_two_le_D_cubic
         (closedH0Charged_arTermEquivId _ _ _ (Nat.le_refl _) hHighT hClT hTE _ _ (P_env s)
           (Nat.le_trans hs (P_env_ge_self _)) hRankT)⟩
  | ia side x U =>
    exact charged_ia hs x U (List.mem_cons_self ..)
  | ca side x matrix U harith hU_fresh =>
    have hMatLen : ProtocolC.TargetCalculus.asciiLen matrix ≤ s := by
      have hgw := groupWidth_mem_le (w := ProtocolC.TargetCalculus.asciiLen matrix)
        (ws := [x + 2, ProtocolC.TargetCalculus.asciiLen matrix, U + 2])
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [ProtocolC.TargetCalculus.rwLen] at hLen
      omega
    exact charged_ca hVal hEnv hs x matrix U harith hU_fresh hMatLen (List.mem_cons_self ..)
  | reflex side t =>
    exact ⟨.rep (.ax (.eq (closeTerm ηN t) (closeTerm ηN t)) (List.mem_cons_self ..) (by simp [isTrueLit]))
      (subseq_refl _) (Nat.le_refl 0) (ch_omega_times_pos 0 0) (ch_omega_times_pos 0 0),
     ch_rep hs gallierN_omega_two_le_D_cubic (ch_ax (Nat.le_trans hs (P_env_ge_self _)))⟩
  | addzero side x =>
    exact ⟨.rep (.ax (closeNNF ηN ηS (.eq (.add (.var x) .zero) (.var x))) (List.mem_cons_self ..)
          (by rcases hVal.1 x with ⟨k, hk⟩; simp [closeNNF, closeTerm, hk, isTrueLit, evalTerm]))
      (subseq_refl _) (Nat.le_refl 0) (ch_omega_times_pos 0 0) (ch_omega_times_pos 0 0),
     ch_rep hs gallierN_omega_two_le_D_cubic (ch_ax (Nat.le_trans hs (P_env_ge_self _)))⟩
  | addsucc side x y =>
    exact ⟨.rep (.ax (closeNNF ηN ηS (.eq (.add (.var x) (.succ (.var y))) (.succ (.add (.var x) (.var y)))))
          (List.mem_cons_self ..)
          (by rcases hVal.1 x with ⟨kx, hkx⟩; rcases hVal.1 y with ⟨ky, hky⟩
              simp [closeNNF, closeTerm, hkx, hky, isTrueLit, evalTerm]; omega))
      (subseq_refl _) (Nat.le_refl 0) (ch_omega_times_pos 0 0) (ch_omega_times_pos 0 0),
     ch_rep hs gallierN_omega_two_le_D_cubic (ch_ax (Nat.le_trans hs (P_env_ge_self _)))⟩
  | mulzero side x =>
    exact ⟨.rep (.ax (closeNNF ηN ηS (.eq (.mul (.var x) .zero) .zero)) (List.mem_cons_self ..)
          (by rcases hVal.1 x with ⟨k, hk⟩; simp [closeNNF, closeTerm, hk, isTrueLit, evalTerm]))
      (subseq_refl _) (Nat.le_refl 0) (ch_omega_times_pos 0 0) (ch_omega_times_pos 0 0),
     ch_rep hs gallierN_omega_two_le_D_cubic (ch_ax (Nat.le_trans hs (P_env_ge_self _)))⟩
  | mulsucc side x y =>
    exact ⟨.rep (.ax (closeNNF ηN ηS (.eq (.mul (.var x) (.succ (.var y))) (.add (.mul (.var x) (.var y)) (.var x))))
          (List.mem_cons_self ..)
          (by rcases hVal.1 x with ⟨kx, hkx⟩; rcases hVal.1 y with ⟨ky, hky⟩
              simp [closeNNF, closeTerm, hkx, hky, isTrueLit, evalTerm, Nat.mul_succ]))
      (subseq_refl _) (Nat.le_refl 0) (ch_omega_times_pos 0 0) (ch_omega_times_pos 0 0),
     ch_rep hs gallierN_omega_two_le_D_cubic (ch_ax (Nat.le_trans hs (P_env_ge_self _)))⟩
  | succinj side x y =>
    let vx := closeTerm ηN (.var x)
    let vy := closeTerm ηN (.var y)
    by_cases hEq : evalTerm vx = evalTerm vy
    · exact ⟨.rep (.ax (.eq vx vy) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by simp [isTrueLit, hEq]))
        (subseq_refl _) (Nat.le_refl 0) (ch_omega_times_pos 0 0) (ch_omega_times_pos 0 0),
       ch_rep hs gallierN_omega_two_le_D_cubic (ch_ax (Nat.le_trans hs (P_env_ge_self _)))⟩
    · exact ⟨.rep (.ax (.neq (.succ vx) (.succ vy)) (List.mem_cons_self ..)
            (by simp [isTrueLit, evalTerm]; omega))
        (subseq_refl _) (Nat.le_refl 0) (ch_omega_times_pos 0 0) (ch_omega_times_pos 0 0),
       ch_rep hs gallierN_omega_two_le_D_cubic (ch_ax (Nat.le_trans hs (P_env_ge_self _)))⟩
  | succnonzero side x =>
    exact ⟨.rep (.ax (closeNNF ηN ηS (.neq (.succ (.var x)) .zero)) (List.mem_cons_self ..)
          (by rcases hVal.1 x with ⟨k, hk⟩; simp [closeNNF, closeTerm, hk, isTrueLit, evalTerm]))
      (subseq_refl _) (Nat.le_refl 0) (ch_omega_times_pos 0 0) (ch_omega_times_pos 0 0),
     ch_rep hs gallierN_omega_two_le_D_cubic (ch_ax (Nat.le_trans hs (P_env_ge_self _)))⟩
  | or0 side a b p ih =>
    have hLp : ProtocolC.TargetCalculus.rwLen p ≤ s := by
      simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
    have hSub := ih hDom.2 ηN ηS (P_env s) hVal
      (envBounded_mono hEnv (P_env_ge_self _)) (Nat.le_trans hs (P_env_ge_self _))
      (Nat.le_trans hLp (P_env_ge_self _))
    exact ⟨.disj (closeNNF ηN ηS (.or a b)) (.bit false) (List.mem_cons_self ..) rfl trivial
      (ch_omega_times_pos (proofBIDepth p) (proofHeight p + 1)) hSub.1
      (fun F hF => by rcases List.mem_cons.mp hF with rfl | hS; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS))
      (Nat.le_refl _) (omegaPowTimes_lt_coeff (O_nat (proofBIDepth p + 1)) (by simp [proofHeight])),
     ch_disj hs (gallierN_raw_ord_le_D_cubic
        (Nat.le_trans (proofBIDepth_le_rwLen (.or0 side a b p)) hLen)
        (Nat.le_trans (proofHeight_le_rwLen (.or0 side a b p)) hLen))
      (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans hs (P_env_ge_self _))) hSub.2⟩
  | or1 side a b p ih =>
    have hLp : ProtocolC.TargetCalculus.rwLen p ≤ s := by
      simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
    have hSub := ih hDom.2 ηN ηS (P_env s) hVal
      (envBounded_mono hEnv (P_env_ge_self _)) (Nat.le_trans hs (P_env_ge_self _))
      (Nat.le_trans hLp (P_env_ge_self _))
    exact ⟨.disj (closeNNF ηN ηS (.or a b)) (.bit true) (List.mem_cons_self ..) rfl trivial
      (ch_omega_times_pos (proofBIDepth p) (proofHeight p + 1)) hSub.1
      (fun F hF => by rcases List.mem_cons.mp hF with rfl | hS; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS))
      (Nat.le_refl _) (omegaPowTimes_lt_coeff (O_nat (proofBIDepth p + 1)) (by simp [proofHeight])),
     ch_disj hs (gallierN_raw_ord_le_D_cubic
        (Nat.le_trans (proofBIDepth_le_rwLen (.or1 side a b p)) hLen)
        (Nat.le_trans (proofHeight_le_rwLen (.or1 side a b p)) hLen))
      (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans hs (P_env_ge_self _))) hSub.2⟩
  | and side a b p1 p2 ih1 ih2 =>
    have hLp1 : ProtocolC.TargetCalculus.rwLen p1 ≤ s := by
      simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
    have hLp2 : ProtocolC.TargetCalculus.rwLen p2 ≤ s := by
      simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
    exact charged_and_step hs hLen
      (ih1 hDom.2.1 ηN ηS (P_env (s + 1)) hVal
        (envBounded_mono hEnv (Nat.le_trans (by omega) (P_env_ge_self _)))
        (Nat.le_trans hs (Nat.le_trans (by omega) (P_env_ge_self _)))
        (Nat.le_trans hLp1 (Nat.le_trans (by omega) (P_env_ge_self _))))
      (ih2 hDom.2.2 ηN ηS (P_env (s + 1)) hVal
        (envBounded_mono hEnv (Nat.le_trans (by omega) (P_env_ge_self _)))
        (Nat.le_trans hs (Nat.le_trans (by omega) (P_env_ge_self _)))
        (Nat.le_trans hLp2 (Nat.le_trans (by omega) (P_env_ge_self _))))
  | allNum side x body eigen hfree he_side he_f p ih =>
    have hLp : ProtocolC.TargetCalculus.rwLen p ≤ s := by
      simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
    exact charged_allNum_step hs hLen (fun k =>
      ih hDom.2 (setN ηN eigen k) ηS
        (P_env (s + chIdx (.num k))) (validEnv_setN hVal eigen k)
        (envBounded_mono (envBounded_setN hEnv eigen k)
          (Nat.le_trans (by simp [chIdx]; omega) (P_env_ge_self _)))
        (Nat.le_trans hs (Nat.le_trans (by omega) (P_env_ge_self _)))
        (Nat.le_trans hLp (Nat.le_trans (by omega) (P_env_ge_self _))))
  | allSet side X body eigen hfree he_side he_f p ih =>
    have hLp : ProtocolC.TargetCalculus.rwLen p ≤ s := by
      simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
    exact charged_allSet_step hVal hs hLen (fun j φ hArP =>
      ih hDom.2 ηN (setS ηS eigen (.pred j φ))
        (P_env (s + chIdx (.pred j φ))) (validEnv_setS hVal eigen hArP)
        (envBounded_mono (envBounded_setS hEnv eigen (.pred j φ))
          (Nat.le_trans (by simp [chIdx, rkSizeRef]; omega) (P_env_ge_self _)))
        (Nat.le_trans hs (Nat.le_trans (by omega) (P_env_ge_self _)))
        (Nat.le_trans hLp (Nat.le_trans (by omega) (P_env_ge_self _))))
  | exNum side x body t hfree p ih =>
    have hLp : ProtocolC.TargetCalculus.rwLen p ≤ s := by
      simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
    exact charged_exNum_step hVal hEnv hs hLen
      (ih hDom.2 ηN ηS (P_env s) hVal
        (envBounded_mono hEnv (P_env_ge_self _)) (Nat.le_trans hs (P_env_ge_self _))
        (Nat.le_trans hLp (P_env_ge_self _)))
  | exSet side X body Y hfree p ih =>
    have hLp : ProtocolC.TargetCalculus.rwLen p ≤ s := by
      simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
    exact charged_exSet_step hVal hEnv hs hLen
      (ih hDom.2 ηN ηS (P_env s) hVal
        (envBounded_mono hEnv (P_env_ge_self _)) (Nat.le_trans hs (P_env_ge_self _))
        (Nat.le_trans hLp (P_env_ge_self _)))
  | cut side f p1 p2 ih1 ih2 =>
    have hLp1 : ProtocolC.TargetCalculus.rwLen p1 ≤ s := by
      simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
    have hLp2 : ProtocolC.TargetCalculus.rwLen p2 ≤ s := by
      simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
    exact charged_cut_step hEnv hs hLen
      (ih1 hDom.2.1 ηN ηS (P_env s) hVal
        (envBounded_mono hEnv (P_env_ge_self _)) (Nat.le_trans hs (P_env_ge_self _))
        (Nat.le_trans hLp1 (P_env_ge_self _)))
      (ih2 hDom.2.2 ηN ηS (P_env s) hVal
        (envBounded_mono hEnv (P_env_ge_self _)) (Nat.le_trans hs (P_env_ge_self _))
        (Nat.le_trans hLp2 (P_env_ge_self _)))
  | wk hsub p ih =>
    let dp := ih hDom.2 ηN ηS s hVal hEnv hs hLen
    let hSubC : Subseq (closeSeq ηN ηS _) (closeSeq ηN ηS _) := fun F hF => by
      rcases List.mem_map.mp hF with ⟨g, hg, rfl⟩
      exact List.mem_map.mpr ⟨g, hsub g hg, rfl⟩
    exact ⟨closedH0Weaken hSubC dp.1, closedH0Charged_weaken hSubC dp.1 s dp.2⟩
  | bi side x Y Z y rel B a U b V wfSet
      h1 h2 h3 hya h5 h6 hYZ h8 h9 h10 hZU hZV h13 h14 h15 h16
      hrel_arith hB_arith hy_B ha_side hU_side ha_B hU_B h24 h25 h26 h27 h28
      hfree_rel_a hfree_B_y hfree_B_a hfree_B_b hfree_B_aU hfree_B_bV p1 p2 _ih1 ih2 =>
    have hLp2 : ProtocolC.TargetCalculus.rwLen p2 ≤ s := by
      simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
    have hRelLen : ProtocolC.TargetCalculus.asciiLen rel ≤ s := by
      have hgw := groupWidth_mem_le (w := ProtocolC.TargetCalculus.asciiLen rel)
        (ws := [x + 2, Y + 2, Z + 2, y + 2, ProtocolC.TargetCalculus.asciiLen rel,
                ProtocolC.TargetCalculus.nnfLen B, a + 2, U + 2, b + 2, V + 2, wfSet + 2])
        (by simp)
      simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
    have hBLen : ProtocolC.TargetCalculus.nnfLen B ≤ s := by
      have hgw := groupWidth_mem_le (w := ProtocolC.TargetCalculus.nnfLen B)
        (ws := [x + 2, Y + 2, Z + 2, y + 2, ProtocolC.TargetCalculus.asciiLen rel,
                ProtocolC.TargetCalculus.nnfLen B, a + 2, U + 2, b + 2, V + 2, wfSet + 2])
        (by simp)
      simp only [ProtocolC.TargetCalculus.rwLen] at hLen; omega
    have hb2 : proofBIDepth p2 + 1 ≤ s := by
      have hbp := proofBIDepth_le_rwLen (.bi side x Y Z y rel B a U b V wfSet
        h1 h2 h3 hya h5 h6 hYZ h8 h9 h10 hZU hZV h13 h14 h15 h16
        hrel_arith hB_arith hy_B ha_side hU_side ha_B hU_B h24 h25 h26 h27 h28
        hfree_rel_a hfree_B_y hfree_B_a hfree_B_b hfree_B_aU hfree_B_bV p1 p2)
      simp only [proofBIDepth] at hbp
      omega
    have hh2 : proofHeight p2 + 1 ≤ s := by
      have hhp := proofHeight_le_rwLen (.bi side x Y Z y rel B a U b V wfSet
        h1 h2 h3 hya h5 h6 hYZ h8 h9 h10 hZU hZV h13 h14 h15 h16
        hrel_arith hB_arith hy_B ha_side hU_side ha_B hU_B h24 h25 h26 h27 h28
        hfree_rel_a hfree_B_y hfree_B_a hfree_B_b hfree_B_aU hfree_B_bV p1 p2)
      simp only [proofHeight] at hhp
      omega
    exact charged_bi hVal hEnv hs hb2 hh2 hRelLen hBLen hya hYZ hZU hZV
      hrel_arith hB_arith hDom.2.1 hy_B ha_side hU_side ha_B hU_B
      hfree_rel_a hfree_B_y hfree_B_a hfree_B_b hfree_B_aU hfree_B_bV
      (fun k Q s' hQ hss' hk' hQ' =>
        ih2 hDom.2.2.2.2 (setN ηN a k) (setS ηS U Q) s'
          (validEnv_setS (validEnv_setN hVal a k) U hQ)
          (envBounded_mono (envBounded_setS (envBounded_setN hEnv a k) U Q) (by omega))
          (Nat.le_trans hs hss') (Nat.le_trans hLp2 hss'))

/-! ### 3.3 Stage-1 (`H1`) and Stage-2 (`H2`) Node Counts, Charge Propagation & Shifted Vertex Bounds -/

def h1Nodes : H1 concreteH0System → Nat
  | .h0 _ => 1
  | .i1 _ _ s => 1 + h1Nodes s
  | .r1 _ L R => 1 + h1Nodes L + h1Nodes R
  | .e1 s => 1 + h1Nodes s

def h2Nodes : H2 concreteH0System → Nat
  | .f s => 1 + h1Nodes s
  | .cut2 _ t0 t1 => 1 + h2Nodes t0 + h2Nodes t1
  | .i2 _ _ t => 1 + h2Nodes t
  | .r2 _ L R => 1 + h2Nodes L + h2Nodes R
  | .e2 t => 1 + h2Nodes t

theorem h1Nodes_pos (s : H1 concreteH0System) : 1 ≤ h1Nodes s := by
  cases s <;> simp [h1Nodes] <;> omega

theorem h2Nodes_pos (t : H2 concreteH0System) : 1 ≤ h2Nodes t := by
  cases t <;> simp [h2Nodes] <;> omega

theorem h1Nodes_wrapE1 (d : Nat) (s : H1 concreteH0System) :
    h1Nodes (wrapE1 concreteH0System d s) = d + h1Nodes s := by
  induction d with
  | zero => simp [wrapE1]
  | succ d ih => simp [wrapE1, h1Nodes, ih]; omega

theorem h2Nodes_wrapE2 (n : Nat) (t : H2 concreteH0System) :
    h2Nodes (wrapE2 concreteH0System n t) = n + h2Nodes t := by
  induction n with
  | zero => simp [wrapE2]
  | succ n ih => simp [wrapE2, h2Nodes, ih]; omega

def H1Charged : H1 concreteH0System → Nat → Prop
  | .h0 h, c => ClosedH0Charged h.deriv c
  | .i1 ξ A s, c => 2 ≤ c ∧ chIdx ξ ≤ c ∧ rkSizeC A ≤ c ∧ H1Charged s c
  | .r1 C L R, c => 2 ≤ c ∧ rkSizeC C ≤ c ∧ H1Charged L c ∧ H1Charged R c
  | .e1 s, c => 2 ≤ c ∧ H1Charged s c

def H2Charged : H2 concreteH0System → Nat → Prop
  | .f s, c => 2 ≤ c ∧ H1Charged s c
  | .cut2 C t0 t1, c => 2 ≤ c ∧ rkSizeC C ≤ c ∧ H2Charged t0 c ∧ H2Charged t1 c
  | .i2 ξ A t, c => 2 ≤ c ∧ chIdx ξ ≤ c ∧ rkSizeC A ≤ c ∧ H2Charged t c
  | .r2 C L R, c => 2 ≤ c ∧ rkSizeC C ≤ c ∧ H2Charged L c ∧ H2Charged R c
  | .e2 t, c => 2 ≤ c ∧ H2Charged t c

theorem h1Charged_ge_two {s : H1 concreteH0System} {c : Nat} (h : H1Charged s c) : 2 ≤ c := by
  cases s with
  | h0 x => exact closedH0Charged_ge_two h
  | _ => exact h.1

theorem h2Charged_ge_two {t : H2 concreteH0System} {c : Nat} (h : H2Charged t c) : 2 ≤ c := by
  cases t <;> exact h.1

theorem h1Charged_mono {s : H1 concreteH0System} {c c' : Nat}
    (h : H1Charged s c) (hle : c ≤ c') : H1Charged s c' := by
  induction s with
  | h0 x => exact closedH0Charged_mono x.deriv h hle
  | i1 _ _ _ ih => exact ⟨Nat.le_trans h.1 hle, Nat.le_trans h.2.1 hle, Nat.le_trans h.2.2.1 hle, ih h.2.2.2⟩
  | r1 _ _ _ ihL ihR => exact ⟨Nat.le_trans h.1 hle, Nat.le_trans h.2.1 hle, ihL h.2.2.1, ihR h.2.2.2⟩
  | e1 _ ih => exact ⟨Nat.le_trans h.1 hle, ih h.2⟩

theorem h2Charged_mono {t : H2 concreteH0System} {c c' : Nat}
    (h : H2Charged t c) (hle : c ≤ c') : H2Charged t c' := by
  induction t with
  | f _ => exact ⟨Nat.le_trans h.1 hle, h1Charged_mono h.2 hle⟩
  | cut2 _ _ _ ih0 ih1 => exact ⟨Nat.le_trans h.1 hle, Nat.le_trans h.2.1 hle, ih0 h.2.2.1, ih1 h.2.2.2⟩
  | i2 _ _ _ ih => exact ⟨Nat.le_trans h.1 hle, Nat.le_trans h.2.1 hle, Nat.le_trans h.2.2.1 hle, ih h.2.2.2⟩
  | r2 _ _ _ ihL ihR => exact ⟨Nat.le_trans h.1 hle, Nat.le_trans h.2.1 hle, ihL h.2.2.1, ihR h.2.2.2⟩
  | e2 _ ih => exact ⟨Nat.le_trans h.1 hle, ih h.2⟩

theorem h1Charged_wrapE1 (d : Nat) {s : H1 concreteH0System} {c : Nat}
    (h : H1Charged s c) : H1Charged (wrapE1 concreteH0System d s) c := by
  induction d with
  | zero => exact h
  | succ d ih => exact ⟨h1Charged_ge_two ih, ih⟩

theorem h2Charged_wrapE2 (n : Nat) {t : H2 concreteH0System} {c : Nat}
    (h : H2Charged t c) : H2Charged (wrapE2 concreteH0System n t) c := by
  induction n with
  | zero => exact h
  | succ n ih => exact ⟨h2Charged_ge_two ih, ih⟩

/-- **Stage-1 Gallier Syntax-Node Bound (`h1_ord_gallierN_le`)** (Manuscript Prop 3.5). -/
theorem h1_ord_gallierN_le (s : H1 concreteH0System) (c : Nat) (h : H1Charged s c) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28 (h1_ord concreteH0System s)) ≤
    (D_cubic c + 4) * h1Nodes s - 4 := by
  induction s with
  | h0 x =>
    simp only [h1_ord, concreteH0System, h1Nodes, Nat.mul_one]
    have := closedH0Charged_gallierN h
    omega
  | i1 _ _ s0 ih =>
    have h1 := ih h.2.2.2
    simp only [h1_ord, h1Nodes]
    rw [Nat.mul_add, Nat.mul_one]
    have hpos : 4 ≤ (D_cubic c + 4) * h1Nodes s0 := by
      have := Nat.mul_le_mul (by omega : 4 ≤ D_cubic c + 4) (h1Nodes_pos s0); omega
    omega
  | r1 _ L R ihL ihR =>
    have h1 := ihL h.2.2.1
    have h2 := ihR h.2.2.2
    have h3 := gallierN_toR28_nsum_le (h1_ord concreteH0System L) (h1_ord concreteH0System R)
    simp only [h1_ord, h1Nodes]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hpl : 4 ≤ (D_cubic c + 4) * h1Nodes L := by
      have := Nat.mul_le_mul (by omega : 4 ≤ D_cubic c + 4) (h1Nodes_pos L); omega
    have hpr : 4 ≤ (D_cubic c + 4) * h1Nodes R := by
      have := Nat.mul_le_mul (by omega : 4 ≤ D_cubic c + 4) (h1Nodes_pos R); omega
    omega
  | e1 s0 ih =>
    have h1 := ih h.2
    have h2 := gallierN_toR28_mkOmegaPow_le (h1_ord concreteH0System s0)
    simp only [h1_ord, h1Nodes]
    rw [Nat.mul_add, Nat.mul_one]
    have hpos : 4 ≤ (D_cubic c + 4) * h1Nodes s0 := by
      have := Nat.mul_le_mul (by omega : 4 ≤ D_cubic c + 4) (h1Nodes_pos s0); omega
    omega

/-- **Stage-2 Gallier Syntax-Node Bound (`h2_ord_gallierN_le`)** (Manuscript Prop 3.5). -/
theorem h2_ord_gallierN_le (t : H2 concreteH0System) (c : Nat) (h : H2Charged t c) :
    ProtocolC.A2LifetimeRank28.gallierN (toR28 (h2_ord concreteH0System t)) ≤
    (D_cubic c + 4) * h2Nodes t - 4 := by
  induction t with
  | f s =>
    have h1 := h1_ord_gallierN_le s c h.2
    have h2 := gallierN_toR28_mkPhi1_le (h1_ord concreteH0System s)
    simp only [h2_ord, h2Nodes]
    rw [Nat.mul_add, Nat.mul_one]
    have hpos : 4 ≤ (D_cubic c + 4) * h1Nodes s := by
      have := Nat.mul_le_mul (by omega : 4 ≤ D_cubic c + 4) (h1Nodes_pos s); omega
    omega
  | cut2 _ t0 t1 ih0 ih1 =>
    have h1 := ih0 h.2.2.1
    have h2 := ih1 h.2.2.2
    have h3 := gallierN_toR28_max_nsum_one_le (h2_ord concreteH0System t0) (h2_ord concreteH0System t1)
    simp only [h2_ord, h2Nodes]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hp0 : 4 ≤ (D_cubic c + 4) * h2Nodes t0 := by
      have := Nat.mul_le_mul (by omega : 4 ≤ D_cubic c + 4) (h2Nodes_pos t0); omega
    have hp1 : 4 ≤ (D_cubic c + 4) * h2Nodes t1 := by
      have := Nat.mul_le_mul (by omega : 4 ≤ D_cubic c + 4) (h2Nodes_pos t1); omega
    omega
  | i2 _ _ t0 ih =>
    have h1 := ih h.2.2.2
    simp only [h2_ord, h2Nodes]
    rw [Nat.mul_add, Nat.mul_one]
    have hpos : 4 ≤ (D_cubic c + 4) * h2Nodes t0 := by
      have := Nat.mul_le_mul (by omega : 4 ≤ D_cubic c + 4) (h2Nodes_pos t0); omega
    omega
  | r2 _ L R ihL ihR =>
    have h1 := ihL h.2.2.1
    have h2 := ihR h.2.2.2
    have h3 := gallierN_toR28_nsum_le (h2_ord concreteH0System L) (h2_ord concreteH0System R)
    simp only [h2_ord, h2Nodes]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hpl : 4 ≤ (D_cubic c + 4) * h2Nodes L := by
      have := Nat.mul_le_mul (by omega : 4 ≤ D_cubic c + 4) (h2Nodes_pos L); omega
    have hpr : 4 ≤ (D_cubic c + 4) * h2Nodes R := by
      have := Nat.mul_le_mul (by omega : 4 ≤ D_cubic c + 4) (h2Nodes_pos R); omega
    omega
  | e2 t0 ih =>
    have h1 := ih h.2
    have h2 := gallierN_toR28_mkOmegaPow_le (h2_ord concreteH0System t0)
    simp only [h2_ord, h2Nodes]
    rw [Nat.mul_add, Nat.mul_one]
    have hpos : 4 ≤ (D_cubic c + 4) * h2Nodes t0 := by
      have := Nat.mul_le_mul (by omega : 4 ≤ D_cubic c + 4) (h2Nodes_pos t0); omega
    omega

/-- **Shifted Gallier Tree Vertex Bound for `H2`** (combining `h2_ord_gallierN_le` with `P_env_dominates_h12_vertex`):
    `V(ω + toR28 (h2_ord t)) ≤ P_env c` whenever `H2Charged t c` and `h2Nodes t ≤ c`! -/
theorem h2_shifted_vertex_le_P_env (t : H2 concreteH0System) (c : Nat)
    (h : H2Charged t c) (hk : h2Nodes t ≤ c) :
    (ProtocolC.A2LifetimeRank28.ordToTree
      (ProtocolC.A2LifetimeRank28.ordAdd ProtocolC.A2LifetimeRank28.ordOmega
        (toR28 (h2_ord concreteH0System t)))).size ≤ P_env c := by
  have h1 := ProtocolC.A2LifetimeRank28.ordToTree_size_le
    (ProtocolC.A2LifetimeRank28.ordAdd ProtocolC.A2LifetimeRank28.ordOmega (toR28 (h2_ord concreteH0System t)))
  have h2 := ProtocolC.A2LifetimeRank28.gallierN_ordAdd_omega_le (toR28 (h2_ord concreteH0System t))
  have h3 := h2_ord_gallierN_le t c h
  have h4 : (D_cubic c + 4) * h2Nodes t ≤ (D_cubic c + 4) * c := Nat.mul_le_mul_left _ hk
  have h5 : 2 * ((D_cubic c + 4) * c) = 2 * (D_cubic c + 4) * c := by rw [Nat.mul_assoc]
  have h6 := ProtocolC.A2LifetimeRank28.P_env_dominates_h12_vertex c
  calc (ProtocolC.A2LifetimeRank28.ordToTree
          (ProtocolC.A2LifetimeRank28.ordAdd ProtocolC.A2LifetimeRank28.ordOmega
            (toR28 (h2_ord concreteH0System t)))).size
      ≤ 2 * ProtocolC.A2LifetimeRank28.gallierN
          (ProtocolC.A2LifetimeRank28.ordAdd ProtocolC.A2LifetimeRank28.ordOmega
            (toR28 (h2_ord concreteH0System t))) - 1 := h1
    _ ≤ 2 * (ProtocolC.A2LifetimeRank28.gallierN (toR28 (h2_ord concreteH0System t)) + 6) - 1 := by omega
    _ ≤ 2 * ((D_cubic c + 4) * h2Nodes t) + 11 := by omega
    _ ≤ 2 * ((D_cubic c + 4) * c) + 11 := by have := Nat.mul_le_mul_left 2 h4; omega
    _ = 2 * (D_cubic c + 4) * c + 11 := by rw [h5]
    _ ≤ P_env c := h6

theorem add_chIdx_bit_le (c : Nat) (b : Bool) (ξ : Idx) : c + chIdx (.bit b) ≤ c + chIdx ξ :=
  Nat.add_le_add_left (chIdx_pos ξ) c

/-- **Stage-1 One-Step Charge & Node-Count Theorem (`h1_step_charged`)**:
    For ANY `s : H1 concreteH0System` with `H1Charged s c`:
    1. Any `.disj` witness satisfies `chIdx ζ ≤ iter P_env (2 * h1Nodes s) c`,
    2. Any `.cut` formula satisfies `rkSizeC C ≤ iter P_env (2 * h1Nodes s) c`,
    3. Every child satisfies `H1Charged (h1_child s ξ) (iter P_env (2 * h1Nodes s) (c + chIdx ξ))`
       and `h1Nodes (h1_child s ξ) ≤ 4 ^ (h1Nodes s)`! -/
theorem h1_step_charged (s : H1 concreteH0System) :
    ∀ c : Nat, H1Charged s c →
      (∀ A ζ, h1_rule concreteH0System s = .disj A ζ → chIdx ζ ≤ iter P_env (2 * h1Nodes s) c) ∧
      (∀ C, h1_rule concreteH0System s = .cut C → rkSizeC C ≤ iter P_env (2 * h1Nodes s) c) ∧
      (∀ ξ, H1Charged (h1_child concreteH0System s ξ) (iter P_env (2 * h1Nodes s) (c + chIdx ξ)) ∧
            h1Nodes (h1_child concreteH0System s ξ) ≤ 4 ^ h1Nodes s) := by
  induction s with
  | h0 x =>
    intro c h
    have hx := closedH0Node_step_charged x c h
    refine ⟨fun A ζ hr => ?_, fun C hr => ?_, fun ξ => ?_⟩
    · exact Nat.le_trans (hx.1 A ζ hr) (iter_P_env_mono_steps (by decide : 1 ≤ 2) c)
    · exact Nat.le_trans (hx.2.1 C hr) (iter_P_env_mono_steps (by decide : 1 ≤ 2) c)
    · refine ⟨closedH0Charged_mono _ (hx.2.2 ξ) (iter_P_env_mono_steps (by decide : 1 ≤ 2) _),
              by simp [h1_child, h1Nodes]⟩
  | i1 ξ0 A s0 ih =>
    intro c ⟨hc2, hξ0, hA, hs0⟩
    obtain ⟨hDisj, hCut, hCh⟩ := ih c hs0
    have hNodes : h1Nodes (.i1 ξ0 A s0) = 1 + h1Nodes s0 := rfl
    refine ⟨fun A' ζ hr => ?_, fun C hr => ?_, fun ξ => ?_⟩
    · simp only [h1_rule] at hr
      cases hrs : h1_rule concreteH0System s0 <;> rw [hrs] at hr
      · cases hr
      · cases hr
      · rename_i A0; by_cases hEq : (A0 == A) = true <;> simp [hEq] at hr
      · cases hr
        exact Nat.le_trans (hDisj _ _ hrs) (iter_P_env_mono_steps (by rw [hNodes]; omega) c)
      · cases hr
    · simp only [h1_rule] at hr
      cases hrs : h1_rule concreteH0System s0 <;> rw [hrs] at hr
      · cases hr
      · cases hr
      · rename_i A0; by_cases hEq : (A0 == A) = true <;> simp [hEq] at hr
      · cases hr
      · cases hr
        exact Nat.le_trans (hCut _ hrs) (iter_P_env_mono_steps (by rw [hNodes]; omega) c)
    · have hstep : ∀ ξ', chIdx ξ' ≤ c + chIdx ξ →
          H1Charged (.i1 ξ0 A (h1_child concreteH0System s0 ξ'))
            (iter P_env (2 * h1Nodes (.i1 ξ0 A s0)) (c + chIdx ξ)) ∧
          h1Nodes (.i1 ξ0 A (h1_child concreteH0System s0 ξ')) ≤ 4 ^ h1Nodes (.i1 ξ0 A s0) := by
        intro ξ' hξ'
        have hArg : c + chIdx ξ' ≤ P_env (c + chIdx ξ) := by
          have := four_mul_sq_le_P_env (c + chIdx ξ)
          have hpos : 1 ≤ c + chIdx ξ := by omega
          have hsq : c + chIdx ξ ≤ (c + chIdx ξ) * (c + chIdx ξ) := Nat.le_mul_of_pos_right _ hpos
          rw [Nat.mul_assoc] at this; omega
        have hIter : iter P_env (2 * h1Nodes s0) (c + chIdx ξ') ≤
            iter P_env (2 * h1Nodes (.i1 ξ0 A s0)) (c + chIdx ξ) := by
          have h1 := iter_P_env_mono_arg (2 * h1Nodes s0) hArg
          rw [iter_P_env_succ_right] at h1
          exact Nat.le_trans h1 (iter_P_env_mono_steps (by rw [hNodes]; omega) _)
        have hGe : c ≤ iter P_env (2 * h1Nodes (.i1 ξ0 A s0)) (c + chIdx ξ) :=
          Nat.le_trans (by omega : c ≤ c + chIdx ξ) (self_le_iter_P_env _ _)
        refine ⟨⟨Nat.le_trans hc2 hGe, Nat.le_trans hξ0 hGe, Nat.le_trans hA hGe,
                 h1Charged_mono (hCh ξ').1 hIter⟩, ?_⟩
        simp only [h1Nodes]
        have h4 := (hCh ξ').2
        rw [Nat.add_comm 1 (h1Nodes s0), Nat.pow_succ]
        have hpos : 1 ≤ 4 ^ h1Nodes s0 := Nat.one_le_pow _ 4 (by decide)
        omega
      simp only [h1_child]
      cases hrs : h1_rule concreteH0System s0
      · exact hstep ξ (by omega)
      · exact hstep ξ (by omega)
      · rename_i A0
        by_cases hEq : (A0 == A) = true
        · simp only [hEq, ↓reduceIte]; exact hstep ξ0 (by omega)
        · simp only [hEq]; exact hstep ξ (by omega)
      · exact hstep ξ (by omega)
      · exact hstep ξ (by omega)
  | r1 C L R ihL ihR =>
    intro c ⟨hc2, hC, hL, hR⟩
    obtain ⟨hDisjR, hCutR, hChR⟩ := ihR c hR
    have hNodes : h1Nodes (.r1 C L R) = 1 + h1Nodes L + h1Nodes R := rfl
    refine ⟨fun A' ζ hr => ?_, fun D hr => ?_, fun ξ => ?_⟩
    · simp only [h1_rule] at hr
      cases hrR : h1_rule concreteH0System R <;> rw [hrR] at hr
      · cases hr
      · cases hr
      · cases hr
      · rename_i C' ξ0
        by_cases hEq : (C' == C) = true
        · simp [hEq] at hr
        · simp only [hEq] at hr; cases hr
          exact Nat.le_trans (hDisjR _ _ hrR) (iter_P_env_mono_steps (by rw [hNodes]; omega) c)
      · cases hr
    · simp only [h1_rule] at hr
      cases hrR : h1_rule concreteH0System R <;> rw [hrR] at hr
      · cases hr
      · cases hr
      · cases hr
      · rename_i C' ξ0
        by_cases hEq : (C' == C) = true
        · simp only [hEq, ↓reduceIte] at hr; cases hr
          have hξ0 := hDisjR C' ξ0 hrR
          have hRk := rkSizeC_compC_le C ξ0
          have hC_le : rkSizeC C ≤ iter P_env (2 * h1Nodes R) c :=
            Nat.le_trans hC (self_le_iter_P_env _ c)
          have hMul := mul_le_P_env hC_le hξ0
          have hStep : P_env (iter P_env (2 * h1Nodes R) c) = iter P_env (2 * h1Nodes R + 1) c := rfl
          rw [hStep] at hMul
          exact Nat.le_trans hRk (Nat.le_trans hMul (iter_P_env_mono_steps (by rw [hNodes]; omega) c))
        · simp [hEq] at hr
      · cases hr
        exact Nat.le_trans (hCutR _ hrR) (iter_P_env_mono_steps (by rw [hNodes]; omega) c)
    · have hPass : ∀ ξ0 ξ', chIdx ξ' ≤ c + chIdx ξ0 →
          H1Charged (.r1 C L (h1_child concreteH0System R ξ'))
            (iter P_env (2 * h1Nodes (.r1 C L R)) (c + chIdx ξ0)) ∧
          h1Nodes (.r1 C L (h1_child concreteH0System R ξ')) ≤ 4 ^ h1Nodes (.r1 C L R) := by
        intro ξ0 ξ' hξ'
        have hArg : c + chIdx ξ' ≤ P_env (c + chIdx ξ0) := by
          have := four_mul_sq_le_P_env (c + chIdx ξ0)
          have hsq : c + chIdx ξ0 ≤ (c + chIdx ξ0) * (c + chIdx ξ0) := Nat.le_mul_of_pos_right _ (by omega)
          rw [Nat.mul_assoc] at this; omega
        have hIter : iter P_env (2 * h1Nodes R) (c + chIdx ξ') ≤
            iter P_env (2 * h1Nodes (.r1 C L R)) (c + chIdx ξ0) := by
          have h1 := iter_P_env_mono_arg (2 * h1Nodes R) hArg
          rw [iter_P_env_succ_right] at h1
          exact Nat.le_trans h1 (iter_P_env_mono_steps (by rw [hNodes]; omega) _)
        have hGe : c ≤ iter P_env (2 * h1Nodes (.r1 C L R)) (c + chIdx ξ0) :=
          Nat.le_trans (by omega : c ≤ c + chIdx ξ0) (self_le_iter_P_env _ _)
        refine ⟨⟨Nat.le_trans hc2 hGe, Nat.le_trans hC hGe, h1Charged_mono hL hGe,
                 h1Charged_mono (hChR ξ').1 hIter⟩, ?_⟩
        simp only [h1Nodes]
        have h4 := (hChR ξ').2
        have hL4 : h1Nodes L ≤ 4 ^ h1Nodes L := by
          have := lt_two_pow (h1Nodes L)
          have h24 : 2 ^ h1Nodes L ≤ 4 ^ h1Nodes L := Nat.pow_le_pow_left (by decide) _
          omega
        have hPowSum : 4 ^ h1Nodes L + 4 ^ h1Nodes R ≤ 2 * 4 ^ (h1Nodes L + h1Nodes R) := by
          have h1 := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_add_right (h1Nodes L) (h1Nodes R))
          have h2 := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_add_left (h1Nodes R) (h1Nodes L))
          omega
        have hPow1 : 4 ^ (1 + h1Nodes L + h1Nodes R) = 4 * 4 ^ (h1Nodes L + h1Nodes R) := by
          have : 1 + h1Nodes L + h1Nodes R = (h1Nodes L + h1Nodes R) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        have hpos : 1 ≤ 4 ^ (h1Nodes L + h1Nodes R) := Nat.one_le_pow _ 4 (by decide)
        rw [hPow1]; omega
      simp only [h1_child]
      cases hrR : h1_rule concreteH0System R with
      | disj C' ξ0 =>
        by_cases hEq : (C' == C) = true
        · simp only [hEq, ↓reduceIte]
          cases ξ with
          | bit b0 =>
            cases b0
            · exact hPass (.bit false) .unit (by simp [chIdx])
            · have hξ0 := hDisjR C' ξ0 hrR
              have hGe : c ≤ iter P_env (2 * h1Nodes (.r1 C L R)) (c + chIdx (.bit true)) :=
                Nat.le_trans (by omega : c ≤ c + chIdx (.bit true)) (self_le_iter_P_env _ _)
              have hξ0' : chIdx ξ0 ≤ iter P_env (2 * h1Nodes (.r1 C L R)) (c + chIdx (.bit true)) :=
                Nat.le_trans hξ0 (Nat.le_trans (iter_P_env_mono_arg _ (by omega))
                  (iter_P_env_mono_steps (by rw [hNodes]; omega) _))
              refine ⟨⟨Nat.le_trans hc2 hGe, hξ0', by rw [rkSizeC_negC]; exact Nat.le_trans hC hGe,
                       h1Charged_mono hL hGe⟩, ?_⟩
              simp only [h1Nodes]
              have hlt := lt_two_pow (1 + h1Nodes L)
              have h24 : 2 ^ (1 + h1Nodes L) ≤ 4 ^ (1 + h1Nodes L) := Nat.pow_le_pow_left (by decide) _
              have h4m := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 1 + h1Nodes L ≤ 1 + h1Nodes L + h1Nodes R)
              omega
          | num k => exact hPass (.num k) .unit (by simp [chIdx]; omega)
          | pred j φ => exact hPass (.pred j φ) .unit (by simp [chIdx]; omega)
          | unit => exact hPass .unit .unit (by simp [chIdx])
        · simp only [hEq]; exact hPass ξ ξ (by omega)
      | _ => exact hPass ξ ξ (by omega)
  | e1 s0 ih =>
    intro c ⟨hc2, hs0⟩
    obtain ⟨hDisj, hCut, hCh⟩ := ih c hs0
    have hNodes : h1Nodes (.e1 s0) = 1 + h1Nodes s0 := rfl
    refine ⟨fun A' ζ hr => ?_, fun D hr => ?_, fun ξ => ?_⟩
    · simp only [h1_rule] at hr
      cases hrs : h1_rule concreteH0System s0 <;> rw [hrs] at hr
      · cases hr
      · cases hr
      · cases hr
      · cases hr
        exact Nat.le_trans (hDisj _ _ hrs) (iter_P_env_mono_steps (by rw [hNodes]; omega) c)
      · rename_i C; by_cases hH : 0 < highRank C <;> simp [hH] at hr
    · simp only [h1_rule] at hr
      cases hrs : h1_rule concreteH0System s0 <;> rw [hrs] at hr
      · cases hr
      · cases hr
      · cases hr
      · cases hr
      · rename_i C
        by_cases hH : 0 < highRank C
        · simp [hH] at hr
        · simp only [hH, ↓reduceIte] at hr; cases hr
          exact Nat.le_trans (hCut _ hrs) (iter_P_env_mono_steps (by rw [hNodes]; omega) c)
    · have hPass : H1Charged (.e1 (h1_child concreteH0System s0 ξ))
            (iter P_env (2 * h1Nodes (.e1 s0)) (c + chIdx ξ)) ∧
          h1Nodes (.e1 (h1_child concreteH0System s0 ξ)) ≤ 4 ^ h1Nodes (.e1 s0) := by
        have hIter := iter_P_env_mono_steps (by rw [hNodes]; omega : 2 * h1Nodes s0 ≤ 2 * h1Nodes (.e1 s0)) (c + chIdx ξ)
        have hGe : 2 ≤ iter P_env (2 * h1Nodes (.e1 s0)) (c + chIdx ξ) :=
          Nat.le_trans hc2 (Nat.le_trans (by omega : c ≤ c + chIdx ξ) (self_le_iter_P_env _ _))
        refine ⟨⟨hGe, h1Charged_mono (hCh ξ).1 hIter⟩, ?_⟩
        simp only [h1Nodes]
        have h4 := (hCh ξ).2
        rw [Nat.add_comm 1 (h1Nodes s0), Nat.pow_succ]
        have hpos : 1 ≤ 4 ^ h1Nodes s0 := Nat.one_le_pow _ 4 (by decide)
        omega
      simp only [h1_child]
      cases hrs : h1_rule concreteH0System s0 with
      | cut C =>
        by_cases hH : 0 < highRank C
        · simp only [hH, ↓reduceIte]
          have hC := hCut C hrs
          have hIter0 : iter P_env (2 * h1Nodes s0) (c + chIdx (.bit false)) ≤
              iter P_env (2 * h1Nodes (.e1 s0)) (c + chIdx ξ) :=
            Nat.le_trans (iter_P_env_mono_arg (2 * h1Nodes s0) (add_chIdx_bit_le c false ξ))
              (iter_P_env_mono_steps (by rw [hNodes]; omega) _)
          have hIter1 : iter P_env (2 * h1Nodes s0) (c + chIdx (.bit true)) ≤
              iter P_env (2 * h1Nodes (.e1 s0)) (c + chIdx ξ) :=
            Nat.le_trans (iter_P_env_mono_arg (2 * h1Nodes s0) (add_chIdx_bit_le c true ξ))
              (iter_P_env_mono_steps (by rw [hNodes]; omega) _)
          have hC' : rkSizeC C ≤ iter P_env (2 * h1Nodes (.e1 s0)) (c + chIdx ξ) :=
            Nat.le_trans hC (Nat.le_trans (iter_P_env_mono_arg _ (by omega))
              (iter_P_env_mono_steps (by rw [hNodes]; omega) _))
          have hGe : 2 ≤ iter P_env (2 * h1Nodes (.e1 s0)) (c + chIdx ξ) :=
            Nat.le_trans hc2 (Nat.le_trans (by omega : c ≤ c + chIdx ξ) (self_le_iter_P_env _ _))
          have hN : 3 + h1Nodes (h1_child concreteH0System s0 (.bit true)) +
              h1Nodes (h1_child concreteH0System s0 (.bit false)) ≤ 4 ^ (1 + h1Nodes s0) := by
            have ha := (hCh (.bit true)).2
            have hb := (hCh (.bit false)).2
            rw [Nat.add_comm 1 (h1Nodes s0), Nat.pow_succ]
            have hpos : 4 ≤ 4 ^ h1Nodes s0 :=
              Nat.pow_le_pow_right (by decide : 0 < 4) (h1Nodes_pos s0)
            omega
          by_cases hD1 : isDisj1 C = true
          · rw [if_pos hD1]
            refine ⟨⟨hGe, hC', ⟨hGe, h1Charged_mono (hCh (.bit true)).1 hIter1⟩,
                     ⟨hGe, h1Charged_mono (hCh (.bit false)).1 hIter0⟩⟩, ?_⟩
            simp only [h1Nodes]; omega
          · rw [if_neg hD1]
            refine ⟨⟨hGe, by rw [rkSizeC_negC]; exact hC',
                     ⟨hGe, h1Charged_mono (hCh (.bit false)).1 hIter0⟩,
                     ⟨hGe, h1Charged_mono (hCh (.bit true)).1 hIter1⟩⟩, ?_⟩
            simp only [h1Nodes]
            exact Nat.le_trans (by omega) hN
        · simp only [hH, ↓reduceIte]; exact hPass
      | _ => exact hPass

/-- **Stage-2 One-Step Charge & Node-Count Theorem (`h2_step_charged`)**:
    For ANY `t : H2 concreteH0System` with `H2Charged t c` and `h2Nodes t ≤ c`:
    1. Any `.disj` witness satisfies `chIdx ζ ≤ iter P_env (3 * h2Nodes t) c`,
    2. Any `.cut` formula satisfies `rkSizeC C ≤ iter P_env (3 * h2Nodes t) c`,
    3. Every child satisfies BOTH `H2Charged (h2_child t ξ) (iter P_env (3 * h2Nodes t) (c + chIdx ξ))`
       AND `h2Nodes (h2_child t ξ) ≤ iter P_env (3 * h2Nodes t) (c + chIdx ξ)`! -/
theorem h2_step_charged (t : H2 concreteH0System) :
    ∀ c : Nat, H2Charged t c → h2Nodes t ≤ c →
      (∀ A ζ, h2_rule concreteH0System t = .disj A ζ → chIdx ζ ≤ iter P_env (3 * h2Nodes t) c) ∧
      (∀ C, h2_rule concreteH0System t = .cut C → rkSizeC C ≤ iter P_env (3 * h2Nodes t) c) ∧
      (∀ ξ, H2Charged (h2_child concreteH0System t ξ) (iter P_env (3 * h2Nodes t) (c + chIdx ξ)) ∧
            h2Nodes (h2_child concreteH0System t ξ) ≤ iter P_env (3 * h2Nodes t) (c + chIdx ξ)) := by
  induction t with
  | f s =>
    intro c ⟨hc2, hs⟩ hk
    obtain ⟨hDisj, hCut, hCh⟩ := h1_step_charged s c hs
    have hNodes : h2Nodes (.f s) = 1 + h1Nodes s := rfl
    refine ⟨fun A ζ hr => ?_, fun C hr => ?_, fun ξ => ?_⟩
    · simp only [h2_rule] at hr
      cases hrs : h1_rule concreteH0System s <;> rw [hrs] at hr
      · cases hr
      · cases hr
      · cases hr
      · cases hr
        exact Nat.le_trans (hDisj _ _ hrs) (iter_P_env_mono_steps (by rw [hNodes]; omega) c)
      · cases hr
    · simp only [h2_rule] at hr
      cases hrs : h1_rule concreteH0System s <;> rw [hrs] at hr <;> cases hr
    · simp only [h2_child]
      cases hrs : h1_rule concreteH0System s with
      | cut C =>
        have hC := hCut C hrs
        have hIter0 : iter P_env (2 * h1Nodes s) (c + chIdx (.bit false)) ≤
            iter P_env (2 * h1Nodes s) (c + chIdx ξ) :=
          iter_P_env_mono_arg (2 * h1Nodes s) (add_chIdx_bit_le c false ξ)
        have hIter1 : iter P_env (2 * h1Nodes s) (c + chIdx (.bit true)) ≤
            iter P_env (2 * h1Nodes s) (c + chIdx ξ) :=
          iter_P_env_mono_arg (2 * h1Nodes s) (add_chIdx_bit_le c true ξ)
        let B := iter P_env (2 * h1Nodes s) (c + chIdx ξ)
        have hB_le : B ≤ iter P_env (3 * h2Nodes (.f s)) (c + chIdx ξ) :=
          iter_P_env_mono_steps (by rw [hNodes]; omega) _
        have hPB_le : P_env B ≤ iter P_env (3 * h2Nodes (.f s)) (c + chIdx ξ) := by
          have hEq : P_env B = iter P_env (2 * h1Nodes s + 1) (c + chIdx ξ) := rfl
          rw [hEq]
          exact iter_P_env_mono_steps (by rw [hNodes]; omega) _
        have hC_B : rkSizeC C ≤ B := Nat.le_trans hC (iter_P_env_mono_arg _ (by omega))
        have hGeB : 2 ≤ B := Nat.le_trans hc2 (Nat.le_trans (by omega : c ≤ c + chIdx ξ) (self_le_iter_P_env _ _))
        refine ⟨?_, ?_⟩
        · apply h2Charged_wrapE2
          exact h2Charged_mono
            ⟨hGeB, hC_B, ⟨hGeB, h1Charged_mono (hCh (.bit false)).1 hIter0⟩,
             ⟨hGeB, h1Charged_mono (hCh (.bit true)).1 hIter1⟩⟩ hB_le
        · rw [h2Nodes_wrapE2]
          simp only [h2Nodes]
          have hArC : arRank C ≤ B := Nat.le_trans (arRank_le_rkSizeC C) hC_B
          have hN0 : h1Nodes (h1_child concreteH0System s (.bit false)) ≤ P_env c :=
            Nat.le_trans (hCh (.bit false)).2
              (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 4) (by rw [hNodes] at hk; omega))
                (four_pow_le_P_env c))
          have hN1 : h1Nodes (h1_child concreteH0System s (.bit true)) ≤ P_env c :=
            Nat.le_trans (hCh (.bit true)).2
              (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 4) (by rw [hNodes] at hk; omega))
                (four_pow_le_P_env c))
          have hPcB : P_env c ≤ B := by
            have h1 : P_env c ≤ P_env (c + chIdx ξ) := ProtocolC.A2LifetimeRank28.P_env_mono (by omega)
            have h2 := h1Nodes_pos s
            exact Nat.le_trans h1 (iter_P_env_mono_steps (by omega : 1 ≤ 2 * h1Nodes s) _)
          have hSum : arRank C + 1 + (1 + (1 + h1Nodes (h1_child concreteH0System s (.bit false))) +
              (1 + h1Nodes (h1_child concreteH0System s (.bit true)))) ≤ P_env B := by
            have h4 := four_mul_sq_le_P_env B
            have hsq : B ≤ B * B := Nat.le_mul_of_pos_right _ (by omega)
            rw [Nat.mul_assoc] at h4; omega
          exact Nat.le_trans hSum hPB_le
      | _ =>
        have hIter : iter P_env (2 * h1Nodes s) (c + chIdx ξ) ≤
            iter P_env (3 * h2Nodes (.f s)) (c + chIdx ξ) :=
          iter_P_env_mono_steps (by rw [hNodes]; omega) _
        have hGe : 2 ≤ iter P_env (3 * h2Nodes (.f s)) (c + chIdx ξ) :=
          Nat.le_trans hc2 (Nat.le_trans (by omega : c ≤ c + chIdx ξ) (self_le_iter_P_env _ _))
        refine ⟨⟨hGe, h1Charged_mono (hCh ξ).1 hIter⟩, ?_⟩
        simp only [h2Nodes]
        have h4 := Nat.le_trans (hCh ξ).2
          (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 4) (by rw [hNodes] at hk; omega))
            (four_pow_le_P_env c))
        have h1 : 1 + P_env c ≤ P_env (P_env (c + chIdx ξ)) := by
          have ha : P_env c ≤ P_env (c + chIdx ξ) := ProtocolC.A2LifetimeRank28.P_env_mono (by omega)
          have hb : P_env (c + chIdx ξ) < P_env (P_env (c + chIdx ξ)) :=
            ProtocolC.A2LifetimeRank28.P_env_gt_self (P_env (c + chIdx ξ))
          omega
        have h2 : P_env (P_env (c + chIdx ξ)) = iter P_env 2 (c + chIdx ξ) := rfl
        rw [h2] at h1
        exact Nat.le_trans (by omega) (Nat.le_trans h1 (iter_P_env_mono_steps (by have := h1Nodes_pos s; omega) _))
  | cut2 C t0 t1 _ _ =>
    intro c ⟨hc2, hC, ht0, ht1⟩ hk
    have hNodes : h2Nodes (.cut2 C t0 t1) = 1 + h2Nodes t0 + h2Nodes t1 := rfl
    refine ⟨fun _ _ hr => (by cases hr), fun D hr => ?_, fun ξ => ?_⟩
    · simp only [h2_rule] at hr; cases hr
      exact Nat.le_trans hC (self_le_iter_P_env _ c)
    · have hGe : ∀ ξ', c ≤ iter P_env (3 * h2Nodes (.cut2 C t0 t1)) (c + chIdx ξ') :=
        fun ξ' => Nat.le_trans (by omega : c ≤ c + chIdx ξ') (self_le_iter_P_env _ _)
      have ht0_le : h2Nodes t0 ≤ c := by rw [hNodes] at hk; omega
      have ht1_le : h2Nodes t1 ≤ c := by rw [hNodes] at hk; omega
      simp only [h2_child]
      cases ξ with
      | bit b0 =>
        cases b0
        · exact ⟨h2Charged_mono ht0 (hGe _), Nat.le_trans ht0_le (hGe _)⟩
        · exact ⟨h2Charged_mono ht1 (hGe _), Nat.le_trans ht1_le (hGe _)⟩
      | num k => exact ⟨h2Charged_mono ht0 (hGe _), Nat.le_trans ht0_le (hGe _)⟩
      | pred j φ => exact ⟨h2Charged_mono ht0 (hGe _), Nat.le_trans ht0_le (hGe _)⟩
      | unit => exact ⟨h2Charged_mono ht0 (hGe _), Nat.le_trans ht0_le (hGe _)⟩
  | i2 ξ0 A t0 ih =>
    intro c ⟨hc2, hξ0, hA, ht0⟩ hk
    have hNodes : h2Nodes (.i2 ξ0 A t0) = 1 + h2Nodes t0 := rfl
    obtain ⟨hDisj, hCut, hCh⟩ := ih c ht0 (by rw [hNodes] at hk; omega)
    refine ⟨fun A' ζ hr => ?_, fun C hr => ?_, fun ξ => ?_⟩
    · simp only [h2_rule] at hr
      cases hrt : h2_rule concreteH0System t0 <;> rw [hrt] at hr
      · cases hr
      · cases hr
      · rename_i A0; by_cases hEq : (A0 == A) = true <;> simp [hEq] at hr
      · cases hr
        exact Nat.le_trans (hDisj _ _ hrt) (iter_P_env_mono_steps (by rw [hNodes]; omega) c)
      · cases hr
    · simp only [h2_rule] at hr
      cases hrt : h2_rule concreteH0System t0 <;> rw [hrt] at hr
      · cases hr
      · cases hr
      · rename_i A0; by_cases hEq : (A0 == A) = true <;> simp [hEq] at hr
      · cases hr
      · cases hr
        exact Nat.le_trans (hCut _ hrt) (iter_P_env_mono_steps (by rw [hNodes]; omega) c)
    · have hstep : ∀ ξ', chIdx ξ' ≤ c + chIdx ξ →
          H2Charged (.i2 ξ0 A (h2_child concreteH0System t0 ξ'))
            (iter P_env (3 * h2Nodes (.i2 ξ0 A t0)) (c + chIdx ξ)) ∧
          h2Nodes (.i2 ξ0 A (h2_child concreteH0System t0 ξ')) ≤
            iter P_env (3 * h2Nodes (.i2 ξ0 A t0)) (c + chIdx ξ) := by
        intro ξ' hξ'
        have hArg : c + chIdx ξ' ≤ P_env (c + chIdx ξ) := by
          have := four_mul_sq_le_P_env (c + chIdx ξ)
          have hsq : c + chIdx ξ ≤ (c + chIdx ξ) * (c + chIdx ξ) := Nat.le_mul_of_pos_right _ (by omega)
          rw [Nat.mul_assoc] at this; omega
        let B1 := iter P_env (3 * h2Nodes t0 + 1) (c + chIdx ξ)
        have hIter : iter P_env (3 * h2Nodes t0) (c + chIdx ξ') ≤ B1 := by
          have h1 := iter_P_env_mono_arg (3 * h2Nodes t0) hArg
          rw [iter_P_env_succ_right] at h1; exact h1
        have hB1_le : B1 ≤ iter P_env (3 * h2Nodes (.i2 ξ0 A t0)) (c + chIdx ξ) :=
          iter_P_env_mono_steps (by rw [hNodes]; omega) _
        have hPB1_le : P_env B1 ≤ iter P_env (3 * h2Nodes (.i2 ξ0 A t0)) (c + chIdx ξ) := by
          have hEq : P_env B1 = iter P_env (3 * h2Nodes t0 + 2) (c + chIdx ξ) := rfl
          rw [hEq]; exact iter_P_env_mono_steps (by rw [hNodes]; omega) _
        have hGe : c ≤ iter P_env (3 * h2Nodes (.i2 ξ0 A t0)) (c + chIdx ξ) :=
          Nat.le_trans (by omega : c ≤ c + chIdx ξ) (self_le_iter_P_env _ _)
        refine ⟨⟨Nat.le_trans hc2 hGe, Nat.le_trans hξ0 hGe, Nat.le_trans hA hGe,
                 h2Charged_mono (hCh ξ').1 (Nat.le_trans hIter hB1_le)⟩, ?_⟩
        simp only [h2Nodes]
        have hN := Nat.le_trans (hCh ξ').2 hIter
        have hlt := ProtocolC.A2LifetimeRank28.P_env_gt_self B1
        exact Nat.le_trans (by rw [Nat.add_comm]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hN hlt)) hPB1_le
      simp only [h2_child]
      cases hrt : h2_rule concreteH0System t0
      · exact hstep ξ (by omega)
      · exact hstep ξ (by omega)
      · rename_i A0
        by_cases hEq : (A0 == A) = true
        · simp only [hEq, ↓reduceIte]; exact hstep ξ0 (by omega)
        · simp only [hEq]; exact hstep ξ (by omega)
      · exact hstep ξ (by omega)
      · exact hstep ξ (by omega)
  | r2 C L R ihL ihR =>
    intro c ⟨hc2, hC, hL, hR⟩ hk
    have hNodes : h2Nodes (.r2 C L R) = 1 + h2Nodes L + h2Nodes R := rfl
    obtain ⟨hDisjR, hCutR, hChR⟩ := ihR c hR (by rw [hNodes] at hk; omega)
    refine ⟨fun A' ζ hr => ?_, fun D hr => ?_, fun ξ => ?_⟩
    · simp only [h2_rule] at hr
      cases hrR : h2_rule concreteH0System R <;> rw [hrR] at hr
      · cases hr
      · cases hr
      · cases hr
      · rename_i C' ξ0
        by_cases hEq : (C' == C) = true
        · simp [hEq] at hr
        · simp only [hEq] at hr; cases hr
          exact Nat.le_trans (hDisjR _ _ hrR) (iter_P_env_mono_steps (by rw [hNodes]; omega) c)
      · cases hr
    · simp only [h2_rule] at hr
      cases hrR : h2_rule concreteH0System R <;> rw [hrR] at hr
      · cases hr
      · cases hr
      · cases hr
      · rename_i C' ξ0
        by_cases hEq : (C' == C) = true
        · simp only [hEq, ↓reduceIte] at hr; cases hr
          have hξ0 := hDisjR C' ξ0 hrR
          have hRk := rkSizeC_compC_le C ξ0
          have hC_le : rkSizeC C ≤ iter P_env (3 * h2Nodes R) c :=
            Nat.le_trans hC (self_le_iter_P_env _ c)
          have hMul := mul_le_P_env hC_le hξ0
          have hStep : P_env (iter P_env (3 * h2Nodes R) c) = iter P_env (3 * h2Nodes R + 1) c := rfl
          rw [hStep] at hMul
          exact Nat.le_trans hRk (Nat.le_trans hMul (iter_P_env_mono_steps (by rw [hNodes]; omega) c))
        · simp [hEq] at hr
      · cases hr
        exact Nat.le_trans (hCutR _ hrR) (iter_P_env_mono_steps (by rw [hNodes]; omega) c)
    · have hPass : ∀ ξ0 ξ', chIdx ξ' ≤ c + chIdx ξ0 →
          H2Charged (.r2 C L (h2_child concreteH0System R ξ'))
            (iter P_env (3 * h2Nodes (.r2 C L R)) (c + chIdx ξ0)) ∧
          h2Nodes (.r2 C L (h2_child concreteH0System R ξ')) ≤
            iter P_env (3 * h2Nodes (.r2 C L R)) (c + chIdx ξ0) := by
        intro ξ0 ξ' hξ'
        have hArg : c + chIdx ξ' ≤ P_env (c + chIdx ξ0) := by
          have := four_mul_sq_le_P_env (c + chIdx ξ0)
          have hsq : c + chIdx ξ0 ≤ (c + chIdx ξ0) * (c + chIdx ξ0) := Nat.le_mul_of_pos_right _ (by omega)
          rw [Nat.mul_assoc] at this; omega
        let B1 := iter P_env (3 * h2Nodes R + 1) (c + chIdx ξ0)
        have hIter : iter P_env (3 * h2Nodes R) (c + chIdx ξ') ≤ B1 := by
          have h1 := iter_P_env_mono_arg (3 * h2Nodes R) hArg
          rw [iter_P_env_succ_right] at h1; exact h1
        have hB1_le : B1 ≤ iter P_env (3 * h2Nodes (.r2 C L R)) (c + chIdx ξ0) :=
          iter_P_env_mono_steps (by rw [hNodes]; omega) _
        have hPB1_le : P_env B1 ≤ iter P_env (3 * h2Nodes (.r2 C L R)) (c + chIdx ξ0) := by
          have hEq : P_env B1 = iter P_env (3 * h2Nodes R + 2) (c + chIdx ξ0) := rfl
          rw [hEq]; exact iter_P_env_mono_steps (by rw [hNodes]; omega) _
        have hGe : c ≤ B1 := Nat.le_trans (by omega : c ≤ c + chIdx ξ0) (self_le_iter_P_env _ _)
        refine ⟨⟨Nat.le_trans hc2 (Nat.le_trans hGe hB1_le), Nat.le_trans hC (Nat.le_trans hGe hB1_le),
                 h2Charged_mono hL (Nat.le_trans hGe hB1_le),
                 h2Charged_mono (hChR ξ').1 (Nat.le_trans hIter hB1_le)⟩, ?_⟩
        simp only [h2Nodes]
        have hN := Nat.le_trans (hChR ξ').2 hIter
        have hL_le : h2Nodes L ≤ B1 := Nat.le_trans (by rw [hNodes] at hk; omega) hGe
        have h4 := four_mul_sq_le_P_env B1
        have hsq : B1 ≤ B1 * B1 := Nat.le_mul_of_pos_right _ (by omega)
        rw [Nat.mul_assoc] at h4
        exact Nat.le_trans (by omega : 1 + h2Nodes L + h2Nodes (h2_child concreteH0System R ξ') ≤ P_env B1) hPB1_le
      simp only [h2_child]
      cases hrR : h2_rule concreteH0System R with
      | disj C' ξ0 =>
        by_cases hEq : (C' == C) = true
        · simp only [hEq, ↓reduceIte]
          cases ξ with
          | bit b0 =>
            cases b0
            · exact hPass (.bit false) .unit (by simp [chIdx])
            · have hξ0 := hDisjR C' ξ0 hrR
              have hGe : c ≤ iter P_env (3 * h2Nodes (.r2 C L R)) (c + chIdx (.bit true)) :=
                Nat.le_trans (by omega : c ≤ c + chIdx (.bit true)) (self_le_iter_P_env _ _)
              have hξ0' : chIdx ξ0 ≤ iter P_env (3 * h2Nodes (.r2 C L R)) (c + chIdx (.bit true)) :=
                Nat.le_trans hξ0 (Nat.le_trans (iter_P_env_mono_arg _ (by omega))
                  (iter_P_env_mono_steps (by rw [hNodes]; omega) _))
              refine ⟨⟨Nat.le_trans hc2 hGe, hξ0', by rw [rkSizeC_negC]; exact Nat.le_trans hC hGe,
                       h2Charged_mono hL hGe⟩, ?_⟩
              simp only [h2Nodes]
              exact Nat.le_trans (by rw [hNodes] at hk; omega) hGe
          | num k => exact hPass (.num k) .unit (by simp [chIdx]; omega)
          | pred j φ => exact hPass (.pred j φ) .unit (by simp [chIdx]; omega)
          | unit => exact hPass .unit .unit (by simp [chIdx])
        · simp only [hEq]; exact hPass ξ ξ (by omega)
      | _ => exact hPass ξ ξ (by omega)
  | e2 t0 ih =>
    intro c ⟨hc2, ht0⟩ hk
    have hNodes : h2Nodes (.e2 t0) = 1 + h2Nodes t0 := rfl
    obtain ⟨hDisj, hCut, hCh⟩ := ih c ht0 (by rw [hNodes] at hk; omega)
    refine ⟨fun A' ζ hr => ?_, fun D hr => ?_, fun ξ => ?_⟩
    · simp only [h2_rule] at hr
      cases hrt : h2_rule concreteH0System t0 <;> rw [hrt] at hr
      · cases hr
      · cases hr
      · cases hr
      · cases hr
        exact Nat.le_trans (hDisj _ _ hrt) (iter_P_env_mono_steps (by rw [hNodes]; omega) c)
      · cases hr
    · simp only [h2_rule] at hr
      cases hrt : h2_rule concreteH0System t0 <;> rw [hrt] at hr <;> cases hr
    · let B0 := iter P_env (3 * h2Nodes t0) (c + chIdx ξ)
      have hB0_le : B0 ≤ iter P_env (3 * h2Nodes (.e2 t0)) (c + chIdx ξ) :=
        iter_P_env_mono_steps (by rw [hNodes]; omega) _
      have hPB0_le : P_env B0 ≤ iter P_env (3 * h2Nodes (.e2 t0)) (c + chIdx ξ) := by
        have hEq : P_env B0 = iter P_env (3 * h2Nodes t0 + 1) (c + chIdx ξ) := rfl
        rw [hEq]; exact iter_P_env_mono_steps (by rw [hNodes]; omega) _
      have hGeB0 : 2 ≤ B0 := Nat.le_trans hc2 (Nat.le_trans (by omega : c ≤ c + chIdx ξ) (self_le_iter_P_env _ _))
      have hPass : H2Charged (.e2 (h2_child concreteH0System t0 ξ))
            (iter P_env (3 * h2Nodes (.e2 t0)) (c + chIdx ξ)) ∧
          h2Nodes (.e2 (h2_child concreteH0System t0 ξ)) ≤
            iter P_env (3 * h2Nodes (.e2 t0)) (c + chIdx ξ) := by
        refine ⟨⟨Nat.le_trans hGeB0 hB0_le, h2Charged_mono (hCh ξ).1 hB0_le⟩, ?_⟩
        simp only [h2Nodes]
        have hN := (hCh ξ).2
        have hlt := ProtocolC.A2LifetimeRank28.P_env_gt_self B0
        exact Nat.le_trans (by rw [Nat.add_comm]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hN hlt)) hPB0_le
      simp only [h2_child]
      cases hrt : h2_rule concreteH0System t0 with
      | cut C =>
        have hC := hCut C hrt
        have hIter0 : iter P_env (3 * h2Nodes t0) (c + chIdx (.bit false)) ≤ B0 :=
          iter_P_env_mono_arg (3 * h2Nodes t0) (add_chIdx_bit_le c false ξ)
        have hIter1 : iter P_env (3 * h2Nodes t0) (c + chIdx (.bit true)) ≤ B0 :=
          iter_P_env_mono_arg (3 * h2Nodes t0) (add_chIdx_bit_le c true ξ)
        have hC_B0 : rkSizeC C ≤ B0 := Nat.le_trans hC (iter_P_env_mono_arg _ (by omega))
        have hN0 : h2Nodes (h2_child concreteH0System t0 (.bit false)) ≤ B0 :=
          Nat.le_trans (hCh (.bit false)).2 hIter0
        have hN1 : h2Nodes (h2_child concreteH0System t0 (.bit true)) ≤ B0 :=
          Nat.le_trans (hCh (.bit true)).2 hIter1
        have h4 := four_mul_sq_le_P_env B0
        have hsq : B0 ≤ B0 * B0 := Nat.le_mul_of_pos_right _ (by omega)
        rw [Nat.mul_assoc] at h4
        by_cases hW0 : isW0For C = true
        · simp only [hW0, ↓reduceIte]
          refine ⟨⟨Nat.le_trans hGeB0 hB0_le, Nat.le_trans hC_B0 hB0_le,
                   ⟨Nat.le_trans hGeB0 hB0_le, h2Charged_mono (hCh (.bit true)).1 (Nat.le_trans hIter1 hB0_le)⟩,
                   ⟨Nat.le_trans hGeB0 hB0_le, h2Charged_mono (hCh (.bit false)).1 (Nat.le_trans hIter0 hB0_le)⟩⟩, ?_⟩
          simp only [h2Nodes]
          exact Nat.le_trans (by omega : 1 + (1 + h2Nodes (h2_child concreteH0System t0 (.bit true))) +
            (1 + h2Nodes (h2_child concreteH0System t0 (.bit false))) ≤ P_env B0) hPB0_le
        · simp only [hW0]
          refine ⟨⟨Nat.le_trans hGeB0 hB0_le, by rw [rkSizeC_negC]; exact Nat.le_trans hC_B0 hB0_le,
                   ⟨Nat.le_trans hGeB0 hB0_le, h2Charged_mono (hCh (.bit false)).1 (Nat.le_trans hIter0 hB0_le)⟩,
                   ⟨Nat.le_trans hGeB0 hB0_le, h2Charged_mono (hCh (.bit true)).1 (Nat.le_trans hIter1 hB0_le)⟩⟩, ?_⟩
          simp only [h2Nodes]
          exact Nat.le_trans (by omega : 1 + (1 + h2Nodes (h2_child concreteH0System t0 (.bit false))) +
            (1 + h2Nodes (h2_child concreteH0System t0 (.bit true))) ≤ P_env B0) hPB0_le
      | _ => exact hPass

/-- Corollary: `G_env` absorbs `iter P_env (3 * h2Nodes t)` whenever `h2Nodes t ≤ c`! -/
theorem h2_step_G_env (t : H2 concreteH0System) (c : Nat)
    (h : H2Charged t c) (hk : h2Nodes t ≤ c) :
    (∀ A ζ, h2_rule concreteH0System t = .disj A ζ → chIdx ζ ≤ G_env c) ∧
    (∀ ξ, H2Charged (h2_child concreteH0System t ξ) (G_env (c + chIdx ξ)) ∧
          h2Nodes (h2_child concreteH0System t ξ) ≤ G_env (c + chIdx ξ)) := by
  obtain ⟨hDisj, _, hCh⟩ := h2_step_charged t c h hk
  have hSteps : ∀ d, 3 * h2Nodes t ≤ 2 ^ (32 * (c + d + 64)) := by
    intro d
    have hlt := lt_two_pow (32 * (c + d + 64))
    omega
  refine ⟨fun A ζ hr => Nat.le_trans (hDisj A ζ hr)
            (iter_P_env_le_G_env (by simpa using hSteps 0) (by omega)),
          fun ξ => ?_⟩
  have hle : iter P_env (3 * h2Nodes t) (c + chIdx ξ) ≤ G_env (c + chIdx ξ) :=
    iter_P_env_le_G_env (hSteps (chIdx ξ)) (by omega)
  exact ⟨h2Charged_mono (hCh ξ).1 hle, Nat.le_trans (hCh ξ).2 hle⟩

/-! ## Section 4: Pointwise `I_sat_arith` Extraction, Bounded-Charge Descent Trace & Full `A2BoundedRankDescentContract` Discharge -/

/-! ### 4.1 Pointwise Semantic Equivalence `holds (substNumC 0 u (nnfToCForm exists_u_I_body_nnf)) ↔ I_sat_arith u` -/

section PointwiseISatBridge

open ProtocolC.TargetCalculus

private theorem pw_holdsLt_or_not_lt {env : Env} {x : Nat} {lim : Term} {body : LtForm}
    (hx : x ∉ termVars lim) :
    holdsLt env (.all x (.or (.neg (.lt (.var x) lim)) body)) ↔
    ∀ v < TargetCalculus.evalTerm env.1 lim, holdsLt (envUpdateNum env x v) body := by
  simp only [holdsLt, TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  constructor
  · intro h v hv
    have hv' := h v
    rw [evalTerm_updateNum_not_mem hx] at hv'
    cases hv' with
    | inl hnot => exact False.elim (hnot hv)
    | inr hb => exact hb
  · intro h v
    rw [evalTerm_updateNum_not_mem hx]
    cases Classical.em (v < TargetCalculus.evalTerm env.1 lim) with
    | inl hv => exact Or.inr (h v hv)
    | inr hnv => exact Or.inl hnv

private theorem pw_holdsLt_ex_lt {env : Env} {x : Nat} {lim : Term} {body : LtForm}
    (hx : x ∉ termVars lim) :
    holdsLt env (.ex x (.and (.lt (.var x) lim) body)) ↔
    ∃ v < TargetCalculus.evalTerm env.1 lim, holdsLt (envUpdateNum env x v) body := by
  simp only [holdsLt, TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr
  intro v
  rw [evalTerm_updateNum_not_mem hx]

private theorem pw_holdsLt_iBeta {env : Env} {index val num stride : Term}
    (h1 : 40 ∉ termVars index) (h2 : 40 ∉ termVars val)
    (h3 : 40 ∉ termVars num) (h4 : 40 ∉ termVars stride) :
    holdsLt env (iBeta index val num stride) ↔
    betaRel (TargetCalculus.evalTerm env.1 index) (TargetCalculus.evalTerm env.1 val)
      (TargetCalculus.evalTerm env.1 num) (TargetCalculus.evalTerm env.1 stride) := by
  unfold iBeta existsBelow betaRel
  simp only [List.foldr, joinAnd, holdsLt, TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr
  intro t
  rw [evalTerm_updateNum_not_mem h1, evalTerm_updateNum_not_mem h2,
      evalTerm_updateNum_not_mem h3, evalTerm_updateNum_not_mem h4]

private theorem pw_holdsLt_and_iff (env : Env) (a b : LtForm) :
    holdsLt env (.and a b) ↔ holdsLt env a ∧ holdsLt env b := Iff.rfl

private theorem pw_holdsLt_iPower {env : Env} {last base num stride : Term}
    (h13 : 13 ∉ termVars last ∧ 13 ∉ termVars base ∧ 13 ∉ termVars num ∧ 13 ∉ termVars stride)
    (h32 : 32 ∉ termVars base ∧ 32 ∉ termVars num ∧ 32 ∉ termVars stride)
    (h40 : 40 ∉ termVars base ∧ 40 ∉ termVars num ∧ 40 ∉ termVars stride) :
    holdsLt env (iPower last base num stride) ↔
    powerTable (env.1 0) (TargetCalculus.evalTerm env.1 last) (TargetCalculus.evalTerm env.1 base)
               (TargetCalculus.evalTerm env.1 num) (TargetCalculus.evalTerm env.1 stride) := by
  unfold iPower powerTable forallBelow existsBelow
  simp only [List.zip, List.zipWith, List.foldr, joinAnd]
  rw [pw_holdsLt_and_iff]
  apply and_congr
  · rw [pw_holdsLt_iBeta (by simp [termVars]) (by simp [numeral, termVars]) h40.2.1 h40.2.2]
    simp [TargetCalculus.evalTerm, numeral]
  · rw [pw_holdsLt_or_not_lt h13.1]
    apply forall_congr'; intro k
    apply imp_congr Iff.rfl
    rw [pw_holdsLt_ex_lt (by simp [termVars])]
    simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
    apply exists_congr; intro b
    apply and_congr Iff.rfl
    rw [pw_holdsLt_and_iff]
    apply and_congr
    · rw [pw_holdsLt_iBeta (by simp [termVars]) (by simp [termVars]) h40.2.1 h40.2.2]
      simp only [TargetCalculus.evalTerm, updateNum, ↓reduceIte]
      rw [evalTerm_updateNum_not_mem h32.2.1, evalTerm_updateNum_not_mem h13.2.2.1,
          evalTerm_updateNum_not_mem h32.2.2, evalTerm_updateNum_not_mem h13.2.2.2]
      simp
    · rw [pw_holdsLt_iBeta (by simp [termVars]) (by simp [termVars, h40.1]) h40.2.1 h40.2.2]
      simp only [TargetCalculus.evalTerm, updateNum, ↓reduceIte]
      rw [evalTerm_updateNum_not_mem h32.1, evalTerm_updateNum_not_mem h13.2.1,
          evalTerm_updateNum_not_mem h32.2.1, evalTerm_updateNum_not_mem h13.2.2.1,
          evalTerm_updateNum_not_mem h32.2.2, evalTerm_updateNum_not_mem h13.2.2.2]
      simp

private theorem pw_evalTerm_iAddress (ρ : Nat → Nat) (index col slot : Term) :
    TargetCalculus.evalTerm ρ (iAddress index col slot) =
    cellAddr (ρ 2) (TargetCalculus.evalTerm ρ index) (TargetCalculus.evalTerm ρ col) (TargetCalculus.evalTerm ρ slot) := by
  simp [iAddress, cellAddr, TargetCalculus.evalTerm, numeral]

private theorem pw_holdsLt_iInitialize (env : Env) :
    holdsLt env iInitialize ↔
    let off := 3 + env.1 15 * 3
    betaRel (cellAddr (env.1 2) (env.1 11) (env.1 2 + 1) (off + 0)) 0 (env.1 5) (env.1 6) ∧
    betaRel (cellAddr (env.1 2) (env.1 11) (env.1 2 + 1) (off + 1)) 0 (env.1 5) (env.1 6) ∧
    betaRel (cellAddr (env.1 2) (env.1 11) (env.1 2 + 1) (off + 2)) 1 (env.1 5) (env.1 6) := by
  unfold iInitialize iTail
  simp only [joinAnd]
  rw [pw_holdsLt_and_iff, pw_holdsLt_and_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, numeral]
  · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, numeral]
  · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, numeral]

private theorem pw_holdsLt_iSign (env : Env) :
    holdsLt env iSign ↔
    let off := 3 + env.1 15 * 3
    ∃ p < env.1 0, ∃ b < env.1 0,
      betaRel (cellAddr (env.1 2) (env.1 11) 0 (off + 0)) p (env.1 5) (env.1 6) ∧
      betaRel (cellAddr (env.1 2) (env.1 11) 0 (off + 1)) b (env.1 5) (env.1 6) ∧
      ((env.1 15 = 0 ∧ p < b) ∨ (env.1 15 = 1 ∧ b < p)) := by
  unfold iSign iTail iRead existsBelow
  simp only [List.take, List.length, List.range, List.range.loop, List.map, List.zip,
    List.zipWith, List.cons_append, List.nil_append, List.foldr, joinAnd, joinOr]
  rw [pw_holdsLt_ex_lt (by decide)]
  simp only [TargetCalculus.evalTerm]
  apply exists_congr; intro p; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]
  simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro b; apply and_congr Iff.rfl
  rw [pw_holdsLt_and_iff, pw_holdsLt_and_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, numeral, updateNum]
  · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, numeral, updateNum]
  · simp [holdsLt, TargetCalculus.evalTerm, numeral, updateNum]

private theorem pw_holdsLt_iRecurrence (env : Env) :
    holdsLt env iRecurrence ↔
    let off := 3 + env.1 15 * 3
    ∀ j < env.1 2 + 1,
      ∃ p < env.1 0, ∃ b < env.1 0,
      ∃ pos < env.1 0, ∃ neg < env.1 0, ∃ fac < env.1 0,
      ∃ npos < env.1 0, ∃ nneg < env.1 0, ∃ nfac < env.1 0,
        betaRel (cellAddr (env.1 2) (env.1 11) j 1) p (env.1 5) (env.1 6) ∧
        betaRel (cellAddr (env.1 2) (env.1 11) j 2) b (env.1 5) (env.1 6) ∧
        betaRel (cellAddr (env.1 2) (env.1 11) j (off + 0)) pos (env.1 5) (env.1 6) ∧
        betaRel (cellAddr (env.1 2) (env.1 11) j (off + 1)) neg (env.1 5) (env.1 6) ∧
        betaRel (cellAddr (env.1 2) (env.1 11) j (off + 2)) fac (env.1 5) (env.1 6) ∧
        betaRel (cellAddr (env.1 2) (env.1 11) (j + 1) (off + 0)) npos (env.1 5) (env.1 6) ∧
        betaRel (cellAddr (env.1 2) (env.1 11) (j + 1) (off + 1)) nneg (env.1 5) (env.1 6) ∧
        betaRel (cellAddr (env.1 2) (env.1 11) (j + 1) (off + 2)) nfac (env.1 5) (env.1 6) ∧
        hornerRecRel (env.1 3) (env.1 4) (env.1 14) (env.1 15) p b pos neg fac npos nneg nfac := by
  unfold iRecurrence forallBelow iRead iTail iRecursion iEndpoint existsBelow
  simp only [List.zip, List.zipWith, List.cons_append, List.nil_append, List.length, List.range,
    List.range.loop, List.map, List.foldr, joinAnd]
  rw [pw_holdsLt_or_not_lt (by decide)]
  simp only [TargetCalculus.evalTerm]
  apply forall_congr'; intro j; apply imp_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro p; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro b; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro pos; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro neg; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro fac; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro npos; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro nneg; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro nfac; apply and_congr Iff.rfl
  repeat rw [pw_holdsLt_and_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))))))
  · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, numeral, updateNum]
  · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, numeral, updateNum]
  · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, numeral, updateNum]
  · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, numeral, updateNum]
  · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, numeral, updateNum]
  · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, numeral, updateNum]
  · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, numeral, updateNum]
  · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, numeral, updateNum]
  · simp [hornerRecRel, holdsLt, TargetCalculus.evalTerm, numeral, updateNum]

private theorem pw_holdsLt_iCoordinates (env : Env) :
    holdsLt env iCoordinates ↔
    ∀ i < env.1 1 + env.1 1,
      coordOk (env.1 0) (env.1 2) (env.1 3) (env.1 4) (env.1 5) (env.1 6) i := by
  unfold iCoordinates forallBelow existsBelow coordOk
  simp only [List.zip, List.zipWith, List.foldr, joinAnd]
  rw [pw_holdsLt_or_not_lt (by decide)]
  simp only [TargetCalculus.evalTerm]
  apply forall_congr'; intro i; apply imp_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]
  simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro a; apply and_congr Iff.rfl
  rw [pw_holdsLt_and_iff]
  apply and_congr
  · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, updateNum]
  · rw [pw_holdsLt_or_not_lt (by decide)]
    simp only [evalTerm_numeral]
    apply forall_congr'; intro side; apply imp_congr Iff.rfl
    rw [pw_holdsLt_and_iff, pw_holdsLt_and_iff]
    rw [pw_holdsLt_iInitialize, pw_holdsLt_iRecurrence, pw_holdsLt_iSign]
    simp [envUpdateNum, updateNum]

private theorem pw_holdsLt_iDigit {env : Env} {idx : Term}
    (h33 : 33 ∉ termVars idx) (h34 : 34 ∉ termVars idx)
    (h35 : 35 ∉ termVars idx) (h40 : 40 ∉ termVars idx) :
    holdsLt env (iDigit idx) ↔
    hasColorDigit (env.1 0) (env.1 7) (env.1 8) (env.1 16) (env.1 19) (TargetCalculus.evalTerm env.1 idx) := by
  unfold iDigit hasColorDigit existsBelow
  simp only [List.foldr, joinAnd]
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm]
  apply exists_congr; intro p; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro d; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro r; apply and_congr Iff.rfl
  rw [pw_holdsLt_and_iff, pw_holdsLt_and_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [pw_holdsLt_iBeta h40 (by decide) (by decide) (by decide)]
    simp only [TargetCalculus.evalTerm, updateNum, ↓reduceIte]
    rw [evalTerm_updateNum_not_mem h35, evalTerm_updateNum_not_mem h34,
        evalTerm_updateNum_not_mem h33]
    simp
  · simp [holdsLt, TargetCalculus.evalTerm, updateNum]
  · simp [holdsLt, TargetCalculus.evalTerm, numeral, updateNum]

private theorem pw_holdsLt_iMono (env : Env) :
    holdsLt env iMono ↔
    monoPairRel (env.1 0) (env.1 1) (env.1 2) (env.1 3) (env.1 4)
                (env.1 5) (env.1 6) (env.1 7) (env.1 8) (env.1 16) := by
  unfold iMono monoPairRel iRead iNearby existsBelow
  simp only [List.range, List.range.loop, List.map, List.zip, List.zipWith,
    List.cons_append, List.nil_append, List.foldr, joinAnd]
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm]
  apply exists_congr; intro v; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro w; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [evalTerm_numeral]
  apply exists_congr; intro col; apply and_congr Iff.rfl
  rw [pw_holdsLt_and_iff, pw_holdsLt_and_iff, pw_holdsLt_and_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · simp [holdsLt, TargetCalculus.evalTerm, envUpdateNum, updateNum]
  · rw [pw_holdsLt_iDigit (by decide) (by decide) (by decide) (by decide)]
    simp [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  · rw [pw_holdsLt_iDigit (by decide) (by decide) (by decide) (by decide)]
    simp [TargetCalculus.evalTerm, envUpdateNum, updateNum]
  · rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
    apply exists_congr; intro x; apply and_congr Iff.rfl
    rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
    apply exists_congr; intro X; apply and_congr Iff.rfl
    rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
    apply exists_congr; intro y; apply and_congr Iff.rfl
    rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum]
    apply exists_congr; intro Y; apply and_congr Iff.rfl
    repeat rw [pw_holdsLt_and_iff]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
      simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, updateNum]
    · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
      simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, updateNum]
    · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
      simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, updateNum]
    · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
      simp [pw_evalTerm_iAddress, TargetCalculus.evalTerm, updateNum]
    · simp [edgeNearbyRel, holdsLt, TargetCalculus.evalTerm, evalTerm_numeral, updateNum]

/-- Pointwise equivalence for ANY concrete witness `u : Nat`! -/
theorem holdsLt_exists_u_I_body_iff (env : Env) (u : Nat) :
    holdsLt (envUpdateNum env 0 u)
      (existsBelow [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (.var 0) iBody) ↔
    I_sat_arith u := by
  unfold existsBelow I_sat_arith
  simp only [List.foldr]
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro n; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro m; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro h; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro q; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro table; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro step; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro cp; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro cs; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro tp; apply and_congr Iff.rfl
  rw [pw_holdsLt_ex_lt (by decide)]; simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro ts; apply and_congr Iff.rfl
  unfold iBody
  simp only [joinAnd]
  repeat rw [pw_holdsLt_and_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))))
  · simp [holdsLt, TargetCalculus.evalTerm, updateNum]
  · simp [holdsLt, TargetCalculus.evalTerm, updateNum]
  · simp [holdsLt, TargetCalculus.evalTerm, updateNum]
  · rw [pw_holdsLt_iPower (by decide) (by decide) (by decide)]
    simp [iExp, TargetCalculus.evalTerm, evalTerm_numeral, updateNum]
  · unfold existsBelow
    simp only [List.foldr]
    rw [pw_holdsLt_ex_lt (by decide)]
    simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
    apply exists_congr; intro T; apply and_congr Iff.rfl
    rw [pw_holdsLt_and_iff]
    apply and_congr
    · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
      simp [iExp, TargetCalculus.evalTerm, evalTerm_numeral, updateNum]
    · simp [holdsLt, TargetCalculus.evalTerm, evalTerm_numeral, updateNum]
  · rw [pw_holdsLt_iPower (by decide) (by decide) (by decide)]
    simp [TargetCalculus.evalTerm, evalTerm_numeral, updateNum]
  · rw [pw_holdsLt_iCoordinates]
    simp [updateNum]
  · unfold existsBelow forallBelow
    simp only [List.zip, List.zipWith, List.foldr]
    rw [pw_holdsLt_ex_lt (by decide)]
    simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
    apply exists_congr; intro last; apply and_congr Iff.rfl
    rw [pw_holdsLt_and_iff]
    apply and_congr
    · rw [pw_holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
      simp [TargetCalculus.evalTerm, updateNum]
    · rw [pw_holdsLt_or_not_lt (by decide)]
      simp only [TargetCalculus.evalTerm, envUpdateNum, updateNum, ↓reduceIte]
      apply forall_congr'; intro word; apply imp_congr Iff.rfl
      rw [pw_holdsLt_iMono]
      simp [updateNum]

end PointwiseISatBridge

theorem holds_substNumC_exists_u_I_iff (u : Nat) :
    holds (substNumC 0 u (nnfToCForm exists_u_I_body_nnf)) ↔
    ProtocolC.TargetCalculus.I_sat_arith u := by
  have hAr : ProtocolC.TargetCalculus.isArithmeticNNF exists_u_I_body_nnf = true := by
    have hFull : ProtocolC.TargetCalculus.isArithmeticNNF
        (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos) = true := by
      rw [isArithmeticNNF_nnf]
      exact ProtocolC.TargetCalculus.exists_u_I_form_isArithmetic
    rw [exists_u_I_nnf_eq] at hFull
    exact hFull
  have hNoV : ∀ y, y ∉ ProtocolC.TargetCalculus.freeVarsNNF (.ex 0 exists_u_I_body_nnf) := by
    intro y hy
    rw [← exists_u_I_nnf_eq, ProtocolC.TargetCalculus.mem_freeVarsNNF_nnf] at hy
    exact ProtocolC.TargetCalculus.exists_u_I_form_closed y hy
  have hNoS : ∀ X, X ∉ ProtocolC.TargetCalculus.freeSetVarsNNF exists_u_I_body_nnf := by
    intro X hX
    have hX' : X ∈ ProtocolC.TargetCalculus.freeSetVarsNNF
        (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos) := by
      rw [exists_u_I_nnf_eq]; exact hX
    rw [ProtocolC.TargetCalculus.mem_freeSetVarsNNF_nnf,
        ProtocolC.TargetCalculus.exists_u_I_form_noSetVars] at hX'
    cases hX'
  have hFresh41 : 41 ∉ ProtocolC.TargetCalculus.ltAllVars
      (ProtocolC.TargetCalculus.existsBelow [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (.var 0)
        ProtocolC.TargetCalculus.iBody) := by
    intro hmem
    exact ProtocolC.TargetCalculus.exists_u_I_lt_fresh41 (List.mem_cons_of_mem 0 hmem)
  rw [holds_exNum_witness_iff 0 exists_u_I_body_nnf hAr hNoV hNoS u]
  unfold exists_u_I_body_nnf
  rw [ProtocolC.TargetCalculus.holdsNNF_nnf_iff]
  rw [ProtocolC.TargetCalculus.holds_lowerLt_iff 41 _ hFresh41]
  exact holdsLt_exists_u_I_body_iff defaultEnv u

/-! ### 4.2 Envelope Absorption Lemmas for `G_env` and `A_step` -/

theorem A_step_ge_P (s : Nat) : P_env s ≤ A_step s :=
  Nat.le_trans (ProtocolC.A2LifetimeRank28.G_env_ge_P s) (ProtocolC.A2LifetimeRank28.A_step_ge_G s)

private theorem iter_mono_steps_gen {f : Nat → Nat} (hge : ∀ x, x ≤ f x)
    {i j : Nat} (hij : i ≤ j) (z : Nat) :
    iter f i z ≤ iter f j z := by
  induction hij with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [ProtocolC.FriedmanBridge.iter_succ]
    exact Nat.le_trans ih (hge _)

private theorem iter_succ_right_gen (f : Nat → Nat) (n x : Nat) :
    iter f n (f x) = iter f (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ProtocolC.FriedmanBridge.iter_succ, ProtocolC.FriedmanBridge.iter_succ, ih]

theorem iter_A_step_mono_steps {i j : Nat} (hij : i ≤ j) (z : Nat) :
    iter A_step i z ≤ iter A_step j z :=
  iter_mono_steps_gen A_step_ge_self hij z

theorem iter_A_step_succ_right (n x : Nat) :
    iter A_step n (A_step x) = iter A_step (n + 1) x :=
  iter_succ_right_gen A_step n x

theorem two_pow_le_G_env (s : Nat) : 2 ^ s ≤ G_env s :=
  Nat.le_trans (two_pow_le_P_env s) (ProtocolC.A2LifetimeRank28.G_env_ge_P s)

theorem add_G_env_le_G2 (s : Nat) : s + G_env s ≤ G_env (G_env s) := by
  have h1 : s + G_env s ≤ 2 * G_env s := by have := G_env_ge_self s; omega
  have h2 : 2 * G_env s ≤ P_env (G_env s) := by
    have h4 := four_mul_sq_le_P_env (G_env s)
    have hpos : 1 ≤ G_env s := Nat.le_trans (Nat.one_le_pow s 2 (by decide)) (two_pow_le_G_env s)
    have hsq : G_env s ≤ G_env s * G_env s := Nat.le_mul_of_pos_right _ hpos
    rw [Nat.mul_assoc] at h4; omega
  exact Nat.le_trans h1 (Nat.le_trans h2 (ProtocolC.A2LifetimeRank28.G_env_ge_P _))

private theorem iter_two_eq (f : Nat → Nat) (x : Nat) : iter f 2 x = f (f x) := rfl
private theorem iter_three_eq (f : Nat → Nat) (x : Nat) : iter f 3 x = f (f (f x)) := rfl

theorem G_env_2_le_A_step (s : Nat) : G_env (G_env s) ≤ A_step s := by
  rw [← iter_two_eq G_env s]
  exact iter_G_env_le_A_step 2 (by decide) s

theorem G_env_3_le_A_step (s : Nat) : G_env (G_env (G_env s)) ≤ A_step s := by
  rw [← iter_three_eq G_env s]
  exact iter_G_env_le_A_step 3 (by decide) s

theorem G_env_add_G_env_le_A_step (s : Nat) : G_env (s + G_env s) ≤ A_step s :=
  Nat.le_trans (G_env_mono (add_G_env_le_G2 s)) (G_env_3_le_A_step s)

theorem mul_G_env_le_A_step (s : Nat) : s * G_env s ≤ A_step s := by
  have h1 : s * G_env s ≤ P_env (G_env s) := mul_le_P_env (G_env_ge_self s) (Nat.le_refl _)
  exact Nat.le_trans h1 (Nat.le_trans (ProtocolC.A2LifetimeRank28.G_env_ge_P _) (G_env_2_le_A_step s))

/-! ### 4.3 Initial Charged `H2` Root & Bounded Single-Step Descent -/

theorem z_init_ge_base (L : Nat) : L + 163783684840000 + 64 ≤ ProtocolC.FriedmanBridge.z_init L := by
  unfold ProtocolC.FriedmanBridge.z_init
  have h1 : 1 ≤ (L + 163783684840000 + 64) := by omega
  have hsq : L + 163783684840000 + 64 ≤ (L + 163783684840000 + 64) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ h1
  omega

/-- Target sentence in `CForm` for `exists_u_I_form`: `∃ u. φ(u)`. -/
def targetExistsCForm : CForm :=
  .exNum 0 (nnfToCForm exists_u_I_body_nnf)

theorem closeNNF_exists_u_I_eq_target :
    closeNNF defaultNumEnv defaultSetEnv
      (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos) =
    targetExistsCForm := by
  have hNoV : ∀ y, y ∉ ProtocolC.TargetCalculus.freeVarsNNF
      (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos) := by
    intro y hy
    rw [ProtocolC.TargetCalculus.mem_freeVarsNNF_nnf] at hy
    exact ProtocolC.TargetCalculus.exists_u_I_form_closed y hy
  have hNoS : ∀ X, X ∉ ProtocolC.TargetCalculus.freeSetVarsNNF
      (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos) := by
    intro X hX
    rw [ProtocolC.TargetCalculus.mem_freeSetVarsNNF_nnf,
        ProtocolC.TargetCalculus.exists_u_I_form_noSetVars] at hX
    cases hX
  rw [closeNNF_eq_nnfToCForm defaultNumEnv defaultSetEnv hNoV hNoS, exists_u_I_nnf_eq, nnfToCForm_ex]
  rfl

theorem targetExistsCForm_arith_closed :
    highRank targetExistsCForm = 0 ∧ noFreeSetVar targetExistsCForm = true := by
  have hAr : ProtocolC.TargetCalculus.isArithmeticNNF
      (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos) = true := by
    rw [isArithmeticNNF_nnf]
    exact ProtocolC.TargetCalculus.exists_u_I_form_isArithmetic
  have hNoS : ∀ X, X ∉ ProtocolC.TargetCalculus.freeSetVarsNNF
      (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos) := by
    intro X hX
    rw [ProtocolC.TargetCalculus.mem_freeSetVarsNNF_nnf,
        ProtocolC.TargetCalculus.exists_u_I_form_noSetVars] at hX
    cases hX
  have hEq : targetExistsCForm = nnfToCForm
      (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos) := by
    rw [exists_u_I_nnf_eq, nnfToCForm_ex]; rfl
  rw [hEq]
  refine ⟨?_, noFreeSetVar_nnfToCForm_arith hAr hNoS⟩
  unfold nnfToCForm
  rw [highRank_closeNNF]
  exact highRankNNF_eq_zero_of_isArithmetic hAr

theorem targetExistsCForm_boundedGap_and_charge (L : Nat) :
    BoundedGapC targetExistsCForm ∧ chCForm targetExistsCForm ≤ ProtocolC.FriedmanBridge.z_init L := by
  have hEq : targetExistsCForm = nnfToCForm
      (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos) := by
    rw [exists_u_I_nnf_eq, nnfToCForm_ex]; rfl
  rw [hEq]
  exact ⟨boundedGap_exists_u_I, chCForm_exists_u_I_le L⟩

/-- Single bounded-charge descent step preserving all Stage-2 invariants (`H2.WF`, `ar_bound = 0`,
    `FalseSideInv`, `H2Charged`, `h2Nodes`, `BoundedGapC`, and `chCForm`) while either
    extracting a bounded true witness `u ≤ G_env s` OR strictly descending in `ordLt` at `A_step s`! -/
theorem h2_bounded_descent_step (t : H2 concreteH0System) (s : Nat)
    (hWF : H2.WF concreteH0System t)
    (hB : h2_ar_bound concreteH0System t = 0)
    (hInv : FalseSideInv concreteH0System targetExistsCForm t)
    (hCh : H2Charged t s)
    (hNodes : h2Nodes t ≤ s)
    (hEnd : ∀ F ∈ h2_end concreteH0System t, BoundedGapC F ∧ chCForm F ≤ s) :
    (∃ u : Nat, holds (substNumC 0 u (nnfToCForm exists_u_I_body_nnf)) ∧ u ≤ G_env s) ∨
    (∃ t' : H2 concreteH0System,
      H2.WF concreteH0System t' ∧
      h2_ar_bound concreteH0System t' = 0 ∧
      ordLt (h2_ord concreteH0System t') (h2_ord concreteH0System t) ∧
      FalseSideInv concreteH0System targetExistsCForm t' ∧
      H2Charged t' (A_step s) ∧
      h2Nodes t' ≤ A_step s ∧
      ∀ F ∈ h2_end concreteH0System t', BoundedGapC F ∧ chCForm F ≤ A_step s) := by
  have hBoth := h2_LC_and_WF concreteH0System t hWF
  have hLC := hBoth.1
  have hChildWF := hBoth.2
  have hStep := h2_step_G_env t s hCh hNodes
  unfold LC at hLC
  cases hr : h2_rule concreteH0System t with
  | ax =>
    rw [hr] at hLC
    rcases hLC with ⟨L, hLIn, hLTrue⟩
    have hNe : L ≠ targetExistsCForm := by
      intro heq; subst heq; simp [targetExistsCForm, isTrueLit] at hLTrue
    have hFalse := (hInv L hLIn hNe).2.2
    exact False.elim (hFalse (holds_of_isTrueLit hLTrue))
  | cut C =>
    rw [hr] at hLC
    have hle := hLC.2.1.2
    omega
  | rep =>
    rw [hr] at hLC
    have hSpec := hLC.2 .unit
    have hWF' : H2.WF concreteH0System (h2_child concreteH0System t .unit) := by
      have h := hChildWF .unit; rw [hr] at h; exact h
    have hChN := hStep.2 .unit
    have hG_le : G_env (s + chIdx .unit) ≤ A_step s := by
      have h1 : chIdx .unit ≤ G_env s := Nat.le_trans (Nat.one_le_pow s 2 (by decide)) (two_pow_le_G_env s)
      exact Nat.le_trans (G_env_mono (by omega : s + chIdx .unit ≤ s + G_env s)) (G_env_add_G_env_le_A_step s)
    refine Or.inr ⟨h2_child concreteH0System t .unit, hWF', by omega, hSpec.2.2, ?_,
      h2Charged_mono hChN.1 hG_le, Nat.le_trans hChN.2 hG_le, ?_⟩
    · intro F hF hNe; exact hInv F (hSpec.1 F hF) hNe
    · intro F hF
      have hF' := hEnd F (hSpec.1 F hF)
      exact ⟨hF'.1, Nat.le_trans hF'.2 (A_step_ge_self s)⟩
  | conj A =>
    rw [hr] at hLC
    obtain ⟨_, hAIn, hC2, hChildren⟩ := hLC
    have hNe : A ≠ targetExistsCForm := by
      intro heq; subst heq; simp [targetExistsCForm, isConj2] at hC2
    obtain ⟨hArA, hClA, hFalseA⟩ := hInv A hAIn hNe
    obtain ⟨hBGA, hChA⟩ := hEnd A hAIn
    obtain ⟨ξ, hWT, hFalseC, hChξ⟩ := exists_bounded_false_premise hBGA hC2 hFalseA
    have hSpec := hChildren ξ hWT
    have hWF' : H2.WF concreteH0System (h2_child concreteH0System t ξ) := by
      have h := hChildWF ξ; rw [hr] at h; exact h hWT
    have hξLeG : chIdx ξ ≤ G_env s :=
      Nat.le_trans hChξ (Nat.le_trans (two_pow_mono hChA) (two_pow_le_G_env s))
    have hG_le : G_env (s + chIdx ξ) ≤ A_step s :=
      Nat.le_trans (G_env_mono (by omega : s + chIdx ξ ≤ s + G_env s)) (G_env_add_G_env_le_A_step s)
    have hChN := hStep.2 ξ
    have hArClC := compC_preserves_ar_closed hArA hClA hWT
    have hChComp : chCForm (compC A ξ) ≤ A_step s := by
      have h1 := chCForm_compC_boundedGap hBGA hWT
      have h2 := Nat.mul_le_mul hChA hξLeG
      exact Nat.le_trans h1 (Nat.le_trans h2 (mul_G_env_le_A_step s))
    refine Or.inr ⟨h2_child concreteH0System t ξ, hWF', by omega, hSpec.2.2, ?_,
      h2Charged_mono hChN.1 hG_le, Nat.le_trans hChN.2 hG_le, ?_⟩
    · intro F hF hFNe
      rcases List.mem_cons.mp (hSpec.1 F hF) with rfl | hOld
      · exact ⟨hArClC.1, hArClC.2, hFalseC⟩
      · exact hInv F hOld hFNe
    · intro F hF
      rcases List.mem_cons.mp (hSpec.1 F hF) with rfl | hOld
      · exact ⟨boundedGap_compC hBGA hWT, hChComp⟩
      · have hOld' := hEnd F hOld
        exact ⟨hOld'.1, Nat.le_trans hOld'.2 (A_step_ge_self s)⟩
  | disj A ζ =>
    rw [hr] at hLC
    obtain ⟨_, hAIn, hD2, hWT, hSpecAll⟩ := hLC
    have hSpec := hSpecAll .unit
    have hζLeG : chIdx ζ ≤ G_env s := hStep.1 A ζ hr
    have hWF' : H2.WF concreteH0System (h2_child concreteH0System t .unit) := by
      have h := hChildWF .unit; rw [hr] at h; exact h
    have hG_le : G_env (s + chIdx .unit) ≤ A_step s := by
      have h1 : chIdx .unit ≤ G_env s := Nat.le_trans (Nat.one_le_pow s 2 (by decide)) (two_pow_le_G_env s)
      exact Nat.le_trans (G_env_mono (by omega : s + chIdx .unit ≤ s + G_env s)) (G_env_add_G_env_le_A_step s)
    have hChN := hStep.2 .unit
    obtain ⟨hBGA, hChA⟩ := hEnd A hAIn
    have hChComp : chCForm (compC A ζ) ≤ A_step s := by
      have h1 := chCForm_compC_boundedGap hBGA hWT
      have h2 := Nat.mul_le_mul hChA hζLeG
      exact Nat.le_trans h1 (Nat.le_trans h2 (mul_G_env_le_A_step s))
    by_cases hAT : A = targetExistsCForm
    · subst hAT
      cases ζ with
      | num u =>
        have huLeG : u ≤ G_env s := by simp only [chIdx] at hζLeG; omega
        by_cases hH : holds (substNumC 0 u (nnfToCForm exists_u_I_body_nnf))
        · exact Or.inl ⟨u, hH, huLeG⟩
        · have hArClT := targetExistsCForm_arith_closed
          have hArClC := compC_preserves_ar_closed hArClT.1 hArClT.2 hWT
          refine Or.inr ⟨h2_child concreteH0System t .unit, hWF', by omega, hSpec.2.2, ?_,
            h2Charged_mono hChN.1 hG_le, Nat.le_trans hChN.2 hG_le, ?_⟩
          · intro F hF hFNe
            rcases List.mem_cons.mp (hSpec.1 F hF) with rfl | hOld
            · exact ⟨hArClC.1, hArClC.2, hH⟩
            · exact hInv F hOld hFNe
          · intro F hF
            rcases List.mem_cons.mp (hSpec.1 F hF) with rfl | hOld
            · exact ⟨boundedGap_compC hBGA hWT, hChComp⟩
            · have hOld' := hEnd F hOld
              exact ⟨hOld'.1, Nat.le_trans hOld'.2 (A_step_ge_self s)⟩
      | _ => simp [targetExistsCForm, WellTypedIdx] at hWT
    · obtain ⟨hArA, hClA, hFalseA⟩ := hInv A hAIn hAT
      have hFalseC : ¬ holds (compC A ζ) := holds_disj2_false_comp hD2 hArA hClA hWT hFalseA
      have hArClC := compC_preserves_ar_closed hArA hClA hWT
      refine Or.inr ⟨h2_child concreteH0System t .unit, hWF', by omega, hSpec.2.2, ?_,
        h2Charged_mono hChN.1 hG_le, Nat.le_trans hChN.2 hG_le, ?_⟩
      · intro F hF hFNe
        rcases List.mem_cons.mp (hSpec.1 F hF) with rfl | hOld
        · exact ⟨hArClC.1, hArClC.2, hFalseC⟩
        · exact hInv F hOld hFNe
      · intro F hF
        rcases List.mem_cons.mp (hSpec.1 F hF) with rfl | hOld
        · exact ⟨boundedGap_compC hBGA hWT, hChComp⟩
        · have hOld' := hEnd F hOld
          exact ⟨hOld'.1, Nat.le_trans hOld'.2 (A_step_ge_self s)⟩

/-- **Well-Founded Bounded-Charge Descent Trace Extraction (`extract_bounded_descent_trace`)**:
    By well-founded induction on `ordLt < φ₂(0)`, extracts a finite strictly-descending `H2`
    trace `ts 0, ..., ts (M - 1)` with explicit `iter A_step i s` charge/node bounds and a
    true witness `u ≤ G_env (iter A_step (M - 1) s)`! -/
theorem extract_bounded_descent_trace :
    ∀ (α : NFOrd) (t : H2 concreteH0System) (s : Nat),
      h2_ord concreteH0System t = α →
      H2.WF concreteH0System t →
      h2_ar_bound concreteH0System t = 0 →
      FalseSideInv concreteH0System targetExistsCForm t →
      H2Charged t s →
      h2Nodes t ≤ s →
      (∀ F ∈ h2_end concreteH0System t, BoundedGapC F ∧ chCForm F ≤ s) →
      ∃ (M : Nat) (ts : Nat → H2 concreteH0System) (u : Nat),
        1 ≤ M ∧
        ts 0 = t ∧
        holds (substNumC 0 u (nnfToCForm exists_u_I_body_nnf)) ∧
        u ≤ G_env (iter A_step (M - 1) s) ∧
        (∀ i < M, H2Charged (ts i) (iter A_step i s) ∧ h2Nodes (ts i) ≤ iter A_step i s) ∧
        (∀ i, i + 1 < M → ordLt (h2_ord concreteH0System (ts (i + 1))) (h2_ord concreteH0System (ts i))) := by
  intro α
  induction α using (WellFounded.induction wellFounded_ordLt) with
  | h α ih =>
    intro t s hOrd hWF hB hInv hCh hNodes hEnd
    cases h2_bounded_descent_step t s hWF hB hInv hCh hNodes hEnd with
    | inl hWit =>
      rcases hWit with ⟨u, hH, huLe⟩
      refine ⟨1, fun _ => t, u, Nat.le_refl 1, rfl, hH, huLe, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0; exact ⟨hCh, hNodes⟩
      · intro i hi; omega
    | inr hNext =>
      rcases hNext with ⟨t', hWF', hB', hOrdLt, hInv', hCh', hNodes', hEnd'⟩
      have hOrdLt' : ordLt (h2_ord concreteH0System t') α := hOrd ▸ hOrdLt
      obtain ⟨M', ts', u, hM'1, hTs0, hH, huLe, hTrace, hDec⟩ :=
        ih (h2_ord concreteH0System t') hOrdLt' t' (A_step s) rfl hWF' hB' hInv' hCh' hNodes' hEnd'
      refine ⟨M' + 1, fun i => match i with | 0 => t | k + 1 => ts' k, u, by omega, rfl, hH, ?_, ?_, ?_⟩
      · have hEq : iter A_step (M' - 1) (A_step s) = iter A_step M' s := by
          rw [iter_A_step_succ_right]
          have : M' - 1 + 1 = M' := by omega
          rw [this]
        simpa [hEq] using huLe
      · intro i hi
        cases i with
        | zero => exact ⟨hCh, hNodes⟩
        | succ k =>
          have hk := hTrace k (by omega)
          rw [iter_A_step_succ_right] at hk
          exact hk
      · intro i hi
        cases i with
        | zero =>
          dsimp only
          rw [hTs0]
          exact hOrdLt
        | succ k => exact hDec k (by omega)

/-! ### 4.4 Shifted Ordinal Sequence + Tail → Full Discharge of `A2BoundedRankDescentContract` at Rank 28! -/

private theorem ordNat_tree_size_le_P_env (k : Nat) :
    (ProtocolC.A2LifetimeRank28.ordToTree (ProtocolC.A2LifetimeRank28.ordNat k)).size ≤ P_env k := by
  cases k with
  | zero =>
    have h1 := ProtocolC.A2LifetimeRank28.ordToTree_size_le ProtocolC.A2LifetimeRank28.Ord.zero
    rw [ProtocolC.A2LifetimeRank28.gallierN_zero] at h1
    have h2 := four_mul_sq_le_P_env 0
    exact Nat.le_trans h1 (by omega)
  | succ k' =>
    have h1 := ProtocolC.A2LifetimeRank28.ordToTree_size_le (ProtocolC.A2LifetimeRank28.ordNat (k' + 1))
    have h2 := ProtocolC.A2LifetimeRank28.gallierN_ordNat (k' + 1) (by omega)
    rw [h2] at h1
    have h4 := four_mul_sq_le_P_env (k' + 1)
    have hsq : (k' + 1) ≤ (k' + 1) * (k' + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h8 : 8 * (k' + 1) ≤ 4 * (k' + 1) * (k' + 1) + 10 := by
      have hmul : 4 * (k' + 1) * (k' + 1) = 4 * ((k' + 1) * (k' + 1)) := Nat.mul_assoc 4 _ _
      by_cases hk : k' = 0
      · subst hk; decide
      · have h2le : 2 * (k' + 1) ≤ (k' + 1) * (k' + 1) := Nat.mul_le_mul_right (k' + 1) (by omega)
        omega
    omega

/-- **Core Rank-28 Bounded Bad-Tree-Sequence Extraction for ANY Checked Closed `RWProof`:**
    Zero published axioms (`⊆ {propext, Classical.choice, Quot.sound}`). -/
theorem rwProof_to_rank28_badTreeSeq
    (p : TC_RWProof [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos])
    (hDom : ProtocolC.TargetCalculus.checkDomain p) :
    ∃ (u : Nat) (seq : ProtocolC.FriedmanBridge.PRBoundedBadTreeSeq 28
        (ProtocolC.FriedmanBridge.z_init (ProtocolC.TargetCalculus.rwLen p))),
      ProtocolC.TargetCalculus.I_sat_arith u ∧
      u < seq.len := by
  let L := ProtocolC.TargetCalculus.rwLen p
  let z0 := ProtocolC.FriedmanBridge.z_init L
  have hz0Base := z_init_ge_base L
  have hz0Ge2 : 2 ≤ z0 := by dsimp [z0]; omega
  have hLLeZ0 : L ≤ z0 := by dsimp [z0]; omega
  -- Step 1: Compile `p` into a charged `ClosedH0` derivation at seed `z0`.
  let d0 := chargedRWToClosedH0 p hDom defaultNumEnv defaultSetEnv z0
    validEnv_default (envBounded_default hz0Ge2) hz0Ge2 hLLeZ0
  let n0 : ClosedH0Node :=
    ⟨closeSeq defaultNumEnv defaultSetEnv [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos],
     proofHighBound p, initialH0Ord p,
     omegaPowTimes_nat_lt_eps0 (proofBIDepth p + 1) (proofHeight p + 2), d0.1⟩
  let t0 : H2 concreteH0System := h2Root concreteH0System n0
  have hMain := theorem_2_1_main_LC_and_ordinal concreteH0System n0 trivial
  have hWF0 : H2.WF concreteH0System t0 := hMain.1
  have hB0 : h2_ar_bound concreteH0System t0 = 0 := hMain.2.1
  have hEnd0 : h2_end concreteH0System t0 = [targetExistsCForm] := by
    rw [hMain.2.2.1]
    simp only [concreteH0System, n0, closeSeq, List.map_cons, List.map_nil, closeNNF_exists_u_I_eq_target]
  have hCh0 : H2Charged t0 z0 := ⟨hz0Ge2, h1Charged_wrapE1 (proofHighBound p) d0.2⟩
  have hNodes0 : h2Nodes t0 ≤ z0 := by
    dsimp [t0, h2Root]
    simp only [h2Nodes, h1Nodes_wrapE1, h1Nodes]
    dsimp [concreteH0System, n0]
    have hHB := proofHighBound_le_rwLen p
    dsimp [L, z0] at hLLeZ0 hz0Base ⊢
    omega
  have hInv0 : FalseSideInv concreteH0System targetExistsCForm t0 := by
    intro F hF hNe
    rw [hEnd0] at hF
    simp only [List.mem_singleton] at hF
    exact False.elim (hNe hF)
  have hEndBound0 : ∀ F ∈ h2_end concreteH0System t0, BoundedGapC F ∧ chCForm F ≤ z0 := by
    intro F hF
    rw [hEnd0] at hF
    simp only [List.mem_singleton] at hF
    subst hF
    exact targetExistsCForm_boundedGap_and_charge L
  -- Step 2: Run well-founded bounded-charge controlled descent to extract `(M, ts, u)`.
  obtain ⟨M, ts, u, hM1, _, hHoldU, huLe, hTrace, hDec⟩ :=
    extract_bounded_descent_trace (h2_ord concreteH0System t0) t0 z0 rfl hWF0 hB0 hInv0 hCh0 hNodes0 hEndBound0
  -- Step 3: Build the shifted ordinal sequence `ω + o(ts i)` (`i < M`) followed by tail `ordNat (u - (i - M))` (`M ≤ i ≤ M + u`).
  let m := M + u + 1
  let α : Nat → ProtocolC.A2LifetimeRank28.Ord := fun i =>
    if i < M then
      ProtocolC.A2LifetimeRank28.ordAdd ProtocolC.A2LifetimeRank28.ordOmega
        (toR28 (h2_ord concreteH0System (ts i)))
    else
      ProtocolC.A2LifetimeRank28.ordNat (u - (i - M))
  have hOmegaNorm : ProtocolC.A2LifetimeRank28.IsNormal ProtocolC.A2LifetimeRank28.ordOmega := by
    refine ⟨trivial, ⟨trivial, trivial, trivial, fun _ _ h => (by cases h), trivial⟩, trivial, ?_, trivial⟩
    intro j b h
    cases h
    unfold ProtocolC.A2LifetimeRank28.ordLt ProtocolC.A2LifetimeRank28.ordCmp
    decide
  have hNorm : ∀ i < m, ProtocolC.A2LifetimeRank28.IsNormal (α i) := by
    intro i _
    dsimp [α]
    by_cases hi : i < M
    · rw [if_pos hi]
      exact ProtocolC.A2LifetimeRank28.isNormal_ordAdd hOmegaNorm (toR28_isNormal _)
    · rw [if_neg hi]
      exact r28_ordNat_isNormal _
  have hDecOrd : ∀ i, i + 1 < m → ProtocolC.A2LifetimeRank28.ordLt (α (i + 1)) (α i) := by
    intro i hi
    dsimp [α]
    by_cases h1 : i + 1 < M
    · have h0 : i < M := by omega
      rw [if_pos h1, if_pos h0]
      exact r28_ordAdd_omega_strict_mono (toR28_ordLt (hDec i h1))
    · by_cases h0 : i < M
      · rw [if_neg h1, if_pos h0]
        exact r28_ordNat_lt_ordAdd_omega _ _
      · rw [if_neg h1, if_neg h0]
        exact r28_ordNat_lt (by dsimp [m] at hi; omega)
  have hSz : ∀ i < m, (ProtocolC.A2LifetimeRank28.ordToTree (α i)).size ≤ f_pure z0 i := by
    intro i _
    have hfEq : f_pure z0 i = A_step (iter A_step i z0) :=
      ProtocolC.FriedmanBridge.iter_succ A_step i z0
    rw [hfEq]
    dsimp only [α]
    by_cases hi : i < M
    · rw [if_pos hi]
      have hTi := hTrace i hi
      exact Nat.le_trans (h2_shifted_vertex_le_P_env (ts i) (iter A_step i z0) hTi.1 hTi.2)
        (A_step_ge_P _)
    · rw [if_neg hi]
      let k := u - (i - M)
      have hkLeU : k ≤ u := Nat.sub_le u (i - M)
      have hMleI : M - 1 ≤ i := by omega
      have hUleG : u ≤ G_env (iter A_step i z0) :=
        Nat.le_trans huLe (G_env_mono (iter_A_step_mono_steps hMleI z0))
      have hkLeG : k ≤ G_env (iter A_step i z0) := Nat.le_trans hkLeU hUleG
      have h1 := ordNat_tree_size_le_P_env k
      have h2 := ProtocolC.A2LifetimeRank28.P_env_mono hkLeG
      have h3 := ProtocolC.A2LifetimeRank28.G_env_ge_P (G_env (iter A_step i z0))
      have h4 := G_env_2_le_A_step (iter A_step i z0)
      exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))
  -- Step 4: Package into `PRBoundedBadTreeSeq 28 (z_init L)`!
  let seq := ProtocolC.A2LifetimeRank28.descent_to_PRBoundedBadTreeSeq_rank28
    L m (by dsimp [m]; omega) α hNorm hDecOrd hSz
  exact ⟨u, seq, (holds_substNumC_exists_u_I_iff u).mp hHoldU, by dsimp [seq, ProtocolC.A2LifetimeRank28.descent_to_PRBoundedBadTreeSeq_rank28, m]; omega⟩

/-- **CROWN JEWEL THEOREM 1 — 100% KERNEL-DISCHARGED `A2BoundedRankDescentContract` AT RANK `28`!**
    Uses ONLY standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` — ZERO custom
    axioms, ZERO published axioms, ZERO `sorry`, ZERO `native_decide`! -/
theorem a2BoundedRankDescentContract_discharged :
    ProtocolC.ThreeLetterCombBridge.A2BoundedRankDescentContract
      ProtocolC.PureIntegration.targetCalculusRWSystem 28 := by
  intro d _hClosed hDom hProves hLen
  rcases d with ⟨target, p⟩
  dsimp only [ProtocolC.PureIntegration.targetCalculusRWSystem] at hDom hProves hLen
  subst hProves
  obtain ⟨u, seq, hSat, huLt⟩ := rwProof_to_rank28_badTreeSeq p hDom
  have hzLe : ProtocolC.FriedmanBridge.z_init (ProtocolC.TargetCalculus.rwLen p) ≤
      ProtocolC.FriedmanBridge.tower 1006 :=
    Nat.le_of_lt (Nat.lt_trans
      (ProtocolC.FriedmanBridge.z_init_lt_tower_1001 _ hLen).2
      (ProtocolC.FriedmanBridge.tower_strict_mono (by decide : 1001 < 1006)))
  exact ⟨u, 28, ProtocolC.FriedmanBridge.z_init (ProtocolC.TargetCalculus.rwLen p),
         seq, hSat, Nat.le_refl 28, hzLe, huLt⟩

/-- **CROWN JEWEL THEOREM 2 — 100% KERNEL-DISCHARGED `A2BoundedRankDescentContract` AT RANK `7197`!**
    Direct rank monotonicity lift (`28 ≤ 7197`), ZERO published axioms! -/
theorem a2BoundedRankDescentContract_7197_discharged :
    ProtocolC.ThreeLetterCombBridge.A2BoundedRankDescentContract
      ProtocolC.PureIntegration.targetCalculusRWSystem 7197 :=
  a2BoundedRankDescentContract_discharged.mono (by decide)

/-- **ZERO-CONTRACT CONDITIONAL KRUSKAL-FREE `HasValidTreeSeq 3 (u + 1)` EXTRACTION:**
    **Scope Note (`FABLE-008`):** Conditional on supplying a closed `checkDomain` `RWProof` `p`
    of `exists_u_I_form` with `rwLen p ≤ tower 1000` (still open under Gate D; `unconditional_`
    denotes zero open contract hypotheses, not existence of `p`), produces a true witness `u`
    with `HasValidTreeSeq 3 (u + 1)` and `I_sat_arith u`.
    Axioms: ONLY `{propext, Classical.choice, Quot.sound, friedman_2001_n3_lower_bound}` (ZERO Kruskal, ZERO contracts!). -/
theorem unconditional_rwProof_to_valid_tree3_seq
    (p : TC_RWProof [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos])
    (hDom : ProtocolC.TargetCalculus.checkDomain p)
    (hLen : ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ∃ u : Nat,
      ProtocolC.Tree3Def.HasValidTreeSeq 3 (u + 1) ∧
      ProtocolC.TargetCalculus.I_sat_arith u :=
  ProtocolC.ThreeLetterCombBridge.bounded_rank_valid_tree3_seq_from_n3
    ProtocolC.PureIntegration.targetCalculusRWSystem
    a2BoundedRankDescentContract_7197_discharged
    ⟨ProtocolC.TargetCalculus.exists_u_I_form, p⟩
    ⟨ProtocolC.TargetCalculus.exists_u_I_form_closed,
     fun X hX => by rw [ProtocolC.TargetCalculus.exists_u_I_form_noSetVars] at hX; cases hX⟩
    hDom rfl hLen

/-- **ZERO-CONTRACT CONDITIONAL EXTRACTION THEOREM (`RWProof → ∃ u < TREE(3), I_sat_arith u`):**
    Eliminates the last open contract hypothesis (`A2BoundedRankDescentContract`).
    **Scope Note (`FABLE-008`):** Conditional on supplying a closed `checkDomain`-passing
    `RWProof` of `exists_u_I_form` with `rwLen p ≤ tower 1000` (still open under Gate D;
    `unconditional_` denotes zero open contract hypotheses, not existence of `p`), proves
    `∃ u < TREE3, I_sat_arith u`.
    Axioms: ONLY `{propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960, friedman_2001_n3_lower_bound}`. -/
theorem unconditional_rwProof_to_I_sat_lt_TREE3
    (p : TC_RWProof [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos])
    (hDom : ProtocolC.TargetCalculus.checkDomain p)
    (hLen : ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ∃ u : Nat, u < ProtocolC.PublishedAssumptions.TREE3 ∧ ProtocolC.TargetCalculus.I_sat_arith u :=
  ProtocolC.ThreeLetterCombBridge.rank28_witness_lt_TREE3_from_n3
    ProtocolC.PureIntegration.targetCalculusRWSystem
    a2BoundedRankDescentContract_discharged
    ⟨ProtocolC.TargetCalculus.exists_u_I_form, p⟩
    ⟨ProtocolC.TargetCalculus.exists_u_I_form_closed,
     fun X hX => by rw [ProtocolC.TargetCalculus.exists_u_I_form_noSetVars] at hX; cases hX⟩
    hDom rfl hLen

end ProtocolC.A2Discharged
