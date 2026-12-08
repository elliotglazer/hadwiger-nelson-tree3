/-
  Protocol C — Agent PC-2b: Section 3.1–3.4 Formal Verification
  (Gallier Veblen Ordinal-to-Tree Reflection, Cubic H₀ / Structural H₁–H₂
   Ordinal Size Control, Exact 40-Definition Rank-28 PR Control Table,
   H_d Domination, and Bad Finite Tree Sequence Extraction to TREE(3)).

  Pure Lean 4 (`Init` + `ProtocolC.Tree3Def` + `ProtocolC.FriedmanBridge` ONLY —
  ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).
-/
import ProtocolC.Tree3Def
import ProtocolC.FriedmanBridge

namespace ProtocolC.A2LifetimeRank28

open ProtocolC.Tree3Def
open ProtocolC.PublishedAssumptions
open ProtocolC.FriedmanBridge

/-! ## Part 1: Gallier Normal Ordinals `< Γ₀`, Strict Linear Order & Tree Reflection -/

/-- Veblen ordinal term below `Γ₀`: `zero` is `0`, `cons i a rest` is `φ_i(a) + rest`. -/
inductive Ord : Type where
  | zero : Ord
  | cons : Ord → Ord → Ord → Ord
  deriving DecidableEq, Repr

/-- Structural weight strictly decreasing on every proper subterm. -/
def ordWeight : Ord → Nat
  | .zero => 1
  | .cons i a r => 1 + ordWeight i + ordWeight a + ordWeight r

theorem ordWeight_pos (x : Ord) : 1 ≤ ordWeight x := by
  cases x <;> simp [ordWeight] <;> omega

/-- Exact Veblen ordinal comparison matching `tree3-gamma0-tree-reflection.py :: compare`. -/
def ordCmp (x y : Ord) : Ordering :=
  match x, y with
  | .zero, .zero => .eq
  | .zero, .cons _ _ _ => .lt
  | .cons _ _ _, .zero => .gt
  | .cons i a r1, .cons j b r2 =>
    match ordCmp i j with
    | .lt =>
      match ordCmp a (.cons j b .zero) with
      | .lt => .lt
      | _ => .gt
    | .gt =>
      match ordCmp (.cons i a .zero) b with
      | .gt => .gt
      | _ => .lt
    | .eq =>
      match ordCmp a b with
      | .eq => ordCmp r1 r2
      | o => o
termination_by ordWeight x + ordWeight y
decreasing_by
  all_goals simp only [ordWeight]
  all_goals try (have := ordWeight_pos i; have := ordWeight_pos a; have := ordWeight_pos r1;
                 have := ordWeight_pos j; have := ordWeight_pos b; have := ordWeight_pos r2; omega)

def ordLt (x y : Ord) : Prop := ordCmp x y = .lt
def ordLe (x y : Ord) : Prop := ordCmp x y ≠ .gt

instance : DecidableRel ordLt := fun x y => inferInstanceAs (Decidable (ordCmp x y = .lt))
instance : DecidableRel ordLe := fun x y => inferInstanceAs (Decidable (ordCmp x y ≠ .gt))

def prinCmp (i a j b : Ord) : Ordering :=
  ordCmp (.cons i a .zero) (.cons j b .zero)

theorem ordCmp_refl (x : Ord) : ordCmp x x = .eq := by
  induction x with
  | zero => simp [ordCmp]
  | cons i a r ihi iha ihr =>
    rw [ordCmp]; simp [ihi, iha, ihr]

theorem ordCmp_eq_iff (x y : Ord) : ordCmp x y = .eq ↔ x = y := by
  constructor
  · intro h
    match x, y with
    | .zero, .zero => rfl
    | .zero, .cons _ _ _ => rw [ordCmp] at h; cases h
    | .cons _ _ _, .zero => rw [ordCmp] at h; cases h
    | .cons i a r1, .cons j b r2 =>
      rw [ordCmp] at h
      cases hij : ordCmp i j with
      | lt =>
        rw [hij] at h
        cases h1 : ordCmp a (.cons j b .zero) <;> simp [h1] at h
      | gt =>
        rw [hij] at h
        cases h1 : ordCmp (.cons i a .zero) b <;> simp [h1] at h
      | eq =>
        rw [hij] at h
        have hi : i = j := (ordCmp_eq_iff i j).mp hij
        cases hab : ordCmp a b with
        | lt => rw [hab] at h; cases h
        | gt => rw [hab] at h; cases h
        | eq =>
          rw [hab] at h
          have ha : a = b := (ordCmp_eq_iff a b).mp hab
          have hr : r1 = r2 := (ordCmp_eq_iff r1 r2).mp h
          rw [hi, ha, hr]
  · intro h; subst h; exact ordCmp_refl x
termination_by ordWeight x + ordWeight y
decreasing_by
  all_goals simp only [ordWeight]
  all_goals try (have := ordWeight_pos i; have := ordWeight_pos a; have := ordWeight_pos r1;
                 have := ordWeight_pos j; have := ordWeight_pos b; have := ordWeight_pos r2; omega)

private theorem ordCmp_cons_cons (i a r1 j b r2 : Ord) :
    ordCmp (.cons i a r1) (.cons j b r2) =
    match ordCmp i j with
    | .lt =>
      match ordCmp a (.cons j b .zero) with
      | .lt => .lt
      | _ => .gt
    | .gt =>
      match ordCmp (.cons i a .zero) b with
      | .gt => .gt
      | _ => .lt
    | .eq =>
      match ordCmp a b with
      | .eq => ordCmp r1 r2
      | other => other := by
  rw [ordCmp]

theorem ordCmp_swap (x y : Ord) : ordCmp y x = (ordCmp x y).swap := by
  match x, y with
  | .zero, .zero => simp [ordCmp]
  | .zero, .cons _ _ _ => simp [ordCmp]
  | .cons _ _ _, .zero => simp [ordCmp]
  | .cons i a r1, .cons j b r2 =>
    rw [ordCmp_cons_cons j b r2 i a r1, ordCmp_cons_cons i a r1 j b r2]
    rw [ordCmp_swap i j]
    cases h : ordCmp i j with
    | lt =>
      simp only [Ordering.swap]
      rw [ordCmp_swap a (.cons j b .zero)]
      cases ordCmp a (.cons j b .zero) <;> rfl
    | gt =>
      simp only [Ordering.swap]
      rw [ordCmp_swap (.cons i a .zero) b]
      cases ordCmp (.cons i a .zero) b <;> rfl
    | eq =>
      simp only [Ordering.swap]
      rw [ordCmp_swap a b]
      cases ordCmp a b with
      | eq => exact ordCmp_swap r1 r2
      | lt => rfl
      | gt => rfl
termination_by ordWeight x + ordWeight y
decreasing_by
  all_goals simp only [ordWeight]
  all_goals try (have := ordWeight_pos i; have := ordWeight_pos a; have := ordWeight_pos r1;
                 have := ordWeight_pos j; have := ordWeight_pos b; have := ordWeight_pos r2; omega)

theorem ordLt_irrefl (x : Ord) : ¬ ordLt x x := by
  unfold ordLt; rw [ordCmp_refl]; decide

theorem ordLt_asymm {x y : Ord} (h : ordLt x y) : ¬ ordLt y x := by
  unfold ordLt at *; rw [ordCmp_swap x y, h]; decide

theorem ordLe_iff_lt_or_eq {x y : Ord} : ordLe x y ↔ ordLt x y ∨ x = y := by
  unfold ordLe ordLt
  cases h : ordCmp x y with
  | lt => simp
  | eq => simp [(ordCmp_eq_iff x y).mp h]
  | gt =>
    simp only [ne_eq, not_true_eq_false, reduceCtorEq, false_or, false_iff]
    intro heq; subst heq; rw [ordCmp_refl] at h; cases h

theorem ordLe_refl (x : Ord) : ordLe x x := ordLe_iff_lt_or_eq.mpr (Or.inr rfl)
theorem ordLe_of_lt {x y : Ord} (h : ordLt x y) : ordLe x y := ordLe_iff_lt_or_eq.mpr (Or.inl h)

theorem ordLt_iff_not_le {x y : Ord} : ordLt x y ↔ ¬ ordLe y x := by
  unfold ordLt ordLe; rw [ordCmp_swap x y]; cases ordCmp x y <;> decide

theorem ordLe_iff_not_lt {x y : Ord} : ordLe x y ↔ ¬ ordLt y x := by
  unfold ordLt ordLe; rw [ordCmp_swap x y]; cases ordCmp x y <;> decide

theorem ordLe_total (x y : Ord) : ordLe x y ∨ ordLe y x := by
  unfold ordLe; rw [ordCmp_swap x y]; cases ordCmp x y <;> decide

theorem ordLe_antisym {x y : Ord} (h1 : ordLe x y) (h2 : ordLe y x) : x = y := by
  unfold ordLe at h1 h2; rw [ordCmp_swap x y] at h2
  cases h : ordCmp x y with
  | eq => exact (ordCmp_eq_iff x y).mp h
  | lt => rw [h] at h2; exact False.elim (h2 rfl)
  | gt => exact False.elim (h1 h)

theorem ordLe_zero (x : Ord) : ordLe .zero x := by
  cases x <;> simp [ordLe, ordCmp]

theorem ordLe_head_cons (i a r : Ord) : ordLe (.cons i a .zero) (.cons i a r) := by
  cases r with
  | zero => exact ordLe_refl _
  | cons _ _ _ =>
    apply ordLe_of_lt
    unfold ordLt; rw [ordCmp]; simp [ordCmp_refl, ordCmp]

private theorem ordCmp_cons_eq_prin {i a r1 j b r2 : Ord}
    (hne : prinCmp i a j b ≠ .eq) :
    ordCmp (.cons i a r1) (.cons j b r2) = prinCmp i a j b := by
  unfold prinCmp
  rw [ordCmp_cons_cons i a r1 j b r2, ordCmp_cons_cons i a .zero j b .zero]
  cases hij : ordCmp i j with
  | lt => rfl
  | gt => rfl
  | eq =>
    cases hab : ordCmp a b with
    | lt => rfl
    | gt => rfl
    | eq =>
      exfalso; apply hne; unfold prinCmp; rw [ordCmp_cons_cons, hij, hab, ordCmp]

private theorem ordLt_trans_aux :
    ∀ n (x y z : Ord), ordWeight x + ordWeight y + ordWeight z ≤ n →
      ordLt x y → ordLt y z → ordLt x z := by
  intro n
  induction n with
  | zero => intro x _ _ h; have := ordWeight_pos x; omega
  | succ n ih =>
    intro x y z hw hxy hyz
    have ih_lt : ∀ {u v w : Ord}, ordWeight u + ordWeight v + ordWeight w ≤ n →
        ordLt u v → ordLt v w → ordLt u w := fun h => ih _ _ _ h
    have ih_le_lt : ∀ {u v w : Ord}, ordWeight u + ordWeight v + ordWeight w ≤ n →
        ordLe u v → ordLt v w → ordLt u w := by
      intro u v w h huv hvw
      rcases ordLe_iff_lt_or_eq.mp huv with hlt | rfl
      · exact ih_lt h hlt hvw
      · exact hvw
    have ih_lt_le : ∀ {u v w : Ord}, ordWeight u + ordWeight v + ordWeight w ≤ n →
        ordLt u v → ordLe v w → ordLt u w := by
      intro u v w h huv hvw
      rcases ordLe_iff_lt_or_eq.mp hvw with hlt | rfl
      · exact ih_lt h huv hlt
      · exact huv
    match x, y, z with
    | .zero, y0, .zero =>
      unfold ordLt at hyz; cases y0 <;> rw [ordCmp] at hyz <;> cases hyz
    | .zero, _, .cons _ _ _ => unfold ordLt; rw [ordCmp]
    | .cons _ _ _, .zero, _ => unfold ordLt at hxy; rw [ordCmp] at hxy; cases hxy
    | .cons _ _ _, .cons _ _ _, .zero => unfold ordLt at hyz; rw [ordCmp] at hyz; cases hyz
    | .cons i a r1, .cons j b r2, .cons k c r3 =>
      have hwi := ordWeight_pos i; have hwa := ordWeight_pos a; have hwr1 := ordWeight_pos r1
      have hwj := ordWeight_pos j; have hwb := ordWeight_pos b; have hwr2 := ordWeight_pos r2
      have hwk := ordWeight_pos k; have hwc := ordWeight_pos c; have hwr3 := ordWeight_pos r3
      simp only [ordWeight] at hw
      have hxy' : ordCmp (.cons i a r1) (.cons j b r2) = .lt := hxy
      have hyz' : ordCmp (.cons j b r2) (.cons k c r3) = .lt := hyz
      rw [ordCmp] at hxy' hyz'
      have finish_pr : ordLt (.cons i a .zero) (.cons k c .zero) →
          ordLt (.cons i a r1) (.cons k c r3) := by
        intro hpr
        have hne : prinCmp i a k c ≠ .eq := by
          intro heq; unfold prinCmp at heq; unfold ordLt at hpr; rw [heq] at hpr; cases hpr
        unfold ordLt; rw [ordCmp_cons_eq_prin hne]; exact hpr
      cases hij : ordCmp i j with
      | lt =>
        rw [hij] at hxy'
        have haq : ordLt a (.cons j b .zero) := by
          unfold ordLt; cases h1 : ordCmp a (.cons j b .zero) <;> simp [h1] at hxy' ⊢
        cases hjk : ordCmp j k with
        | lt =>
          rw [hjk] at hyz'
          have hbr : ordLt b (.cons k c .zero) := by
            unfold ordLt; cases h1 : ordCmp b (.cons k c .zero) <;> simp [h1] at hyz' ⊢
          have hqr : ordLt (.cons j b .zero) (.cons k c .zero) := by
            unfold ordLt at hbr ⊢; rw [ordCmp]; simp [hjk, hbr]
          have hik : ordLt i k := ih_lt (by omega) hij hjk
          have har : ordLt a (.cons k c .zero) :=
            ih_lt (by simp [ordWeight]; omega) haq hqr
          apply finish_pr; unfold ordLt at hik har ⊢; rw [ordCmp]; simp [hik, har]
        | eq =>
          rw [hjk] at hyz'
          have hjk_eq : j = k := (ordCmp_eq_iff j k).mp hjk; cases hjk_eq
          have hbc : ordLe b c := by
            unfold ordLe; cases h1 : ordCmp b c <;> simp [h1] at hyz' ⊢
          have hqr : ordLe (.cons j b .zero) (.cons j c .zero) := by
            rcases ordLe_iff_lt_or_eq.mp hbc with hlt | rfl
            · apply ordLe_of_lt; unfold ordLt at hlt ⊢; rw [ordCmp]; simp [ordCmp_refl, hlt]
            · exact ordLe_refl _
          have har : ordLt a (.cons j c .zero) :=
            ih_lt_le (by simp [ordWeight]; omega) haq hqr
          apply finish_pr; unfold ordLt at har ⊢; rw [ordCmp]; simp [hij, har]
        | gt =>
          rw [hjk] at hyz'
          have hqc : ordLe (.cons j b .zero) c := by
            unfold ordLe; cases h1 : ordCmp (.cons j b .zero) c <;> simp [h1] at hyz' ⊢
          have hqr : ordLt (.cons j b .zero) (.cons k c .zero) := by
            unfold ordLt; rw [ordCmp]; simp only [hjk]
            unfold ordLe at hqc; cases h1 : ordCmp (.cons j b .zero) c <;> simp [h1] at hqc ⊢
          have hpq : ordLt (.cons i a .zero) (.cons j b .zero) := by
            unfold ordLt at haq ⊢; rw [ordCmp]; simp [hij, haq]
          apply finish_pr; unfold ordLt; rw [ordCmp]
          cases hik : ordCmp i k with
          | lt =>
            have har : ordLt a (.cons k c .zero) :=
              ih_lt (by simp [ordWeight]; omega) haq hqr
            unfold ordLt at har; simp [har]
          | eq =>
            have hac : ordLt a c := ih_lt_le (by simp [ordWeight]; omega) haq hqc
            unfold ordLt at hac; simp [hac]
          | gt =>
            have hpc : ordLt (.cons i a .zero) c := ih_lt_le (by simp [ordWeight]; omega) hpq hqc
            unfold ordLt at hpc; simp [hpc]
      | eq =>
        rw [hij] at hxy'
        have hij_eq : i = j := (ordCmp_eq_iff i j).mp hij; cases hij_eq
        cases hjk : ordCmp i k with
        | lt =>
          rw [hjk] at hyz'
          have hbr : ordLt b (.cons k c .zero) := by
            unfold ordLt; cases h1 : ordCmp b (.cons k c .zero) <;> simp [h1] at hyz' ⊢
          have hab : ordLe a b := by
            unfold ordLe; cases h1 : ordCmp a b <;> simp [h1] at hxy' ⊢
          have har : ordLt a (.cons k c .zero) :=
            ih_le_lt (by simp [ordWeight]; omega) hab hbr
          apply finish_pr; unfold ordLt at har ⊢; rw [ordCmp]; simp [hjk, har]
        | eq =>
          rw [hjk] at hyz'
          have hik_eq : i = k := (ordCmp_eq_iff i k).mp hjk; cases hik_eq
          cases hab : ordCmp a b with
          | lt =>
            rw [hab] at hxy'
            cases hbc : ordCmp b c with
            | lt =>
              have hac : ordLt a c := ih_lt (by omega) hab hbc
              apply finish_pr; unfold ordLt at hac ⊢; rw [ordCmp]; simp [ordCmp_refl, hac]
            | eq =>
              have hbc_eq : b = c := (ordCmp_eq_iff b c).mp hbc; cases hbc_eq
              apply finish_pr; unfold ordLt; rw [ordCmp]; simp [ordCmp_refl, hab]
            | gt => rw [hbc] at hyz'; cases hyz'
          | gt => rw [hab] at hxy'; cases hxy'
          | eq =>
            rw [hab] at hxy'
            have hab_eq : a = b := (ordCmp_eq_iff a b).mp hab; cases hab_eq
            cases hbc : ordCmp a c with
            | lt =>
              apply finish_pr; unfold ordLt; rw [ordCmp]; simp [ordCmp_refl, hbc]
            | gt => rw [hbc] at hyz'; cases hyz'
            | eq =>
              rw [hbc] at hyz'
              have hac_eq : a = c := (ordCmp_eq_iff a c).mp hbc; cases hac_eq
              unfold ordLt; rw [ordCmp]; simp only [ordCmp_refl]
              exact ih_lt (by omega) hxy' hyz'
        | gt =>
          rw [hjk] at hyz'
          have hqc : ordLe (.cons i b .zero) c := by
            unfold ordLe; cases h1 : ordCmp (.cons i b .zero) c <;> simp [h1] at hyz' ⊢
          have hab : ordLe a b := by
            unfold ordLe; cases h1 : ordCmp a b <;> simp [h1] at hxy' ⊢
          have hpq : ordLe (.cons i a .zero) (.cons i b .zero) := by
            rcases ordLe_iff_lt_or_eq.mp hab with hlt | rfl
            · apply ordLe_of_lt; unfold ordLt at hlt ⊢; rw [ordCmp]; simp [ordCmp_refl, hlt]
            · exact ordLe_refl _
          have hpc : ordLe (.cons i a .zero) c := by
            rcases ordLe_iff_lt_or_eq.mp hpq with hlt | heq
            · exact ordLe_of_lt (ih_lt_le (by simp [ordWeight]; omega) hlt hqc)
            · rw [heq]; exact hqc
          apply finish_pr; unfold ordLt; rw [ordCmp]; simp only [hjk]
          unfold ordLe at hpc; cases h1 : ordCmp (.cons i a .zero) c <;> simp [h1] at hpc ⊢
      | gt =>
        rw [hij] at hxy'
        have hpb : ordLe (.cons i a .zero) b := by
          unfold ordLe; cases h1 : ordCmp (.cons i a .zero) b <;> simp [h1] at hxy' ⊢
        have hpq : ordLt (.cons i a .zero) (.cons j b .zero) := by
          unfold ordLt; rw [ordCmp]; simp only [hij]
          unfold ordLe at hpb; cases h1 : ordCmp (.cons i a .zero) b <;> simp [h1] at hpb ⊢
        cases hjk : ordCmp j k with
        | lt =>
          rw [hjk] at hyz'
          have hbr : ordLt b (.cons k c .zero) := by
            unfold ordLt; cases h1 : ordCmp b (.cons k c .zero) <;> simp [h1] at hyz' ⊢
          exact finish_pr (ih_le_lt (by simp [ordWeight]; omega) hpb hbr)
        | eq =>
          rw [hjk] at hyz'
          have hjk_eq : j = k := (ordCmp_eq_iff j k).mp hjk; cases hjk_eq
          have hbc : ordLe b c := by
            unfold ordLe; cases h1 : ordCmp b c <;> simp [h1] at hyz' ⊢
          have hpc : ordLe (.cons i a .zero) c := by
            rcases ordLe_iff_lt_or_eq.mp hbc with hlt | rfl
            · exact ordLe_of_lt (ih_le_lt (by simp [ordWeight]; omega) hpb hlt)
            · exact hpb
          apply finish_pr; unfold ordLt; rw [ordCmp]; simp only [hij]
          unfold ordLe at hpc; cases h1 : ordCmp (.cons i a .zero) c <;> simp [h1] at hpc ⊢
        | gt =>
          rw [hjk] at hyz'
          have hqc : ordLe (.cons j b .zero) c := by
            unfold ordLe; cases h1 : ordCmp (.cons j b .zero) c <;> simp [h1] at hyz' ⊢
          have hki : ordLt k i := by
            have hkj : ordLt k j := by unfold ordLt; rw [ordCmp_swap j k, hjk]; rfl
            have hji : ordLt j i := by unfold ordLt; rw [ordCmp_swap i j, hij]; rfl
            exact ih_lt (by omega) hkj hji
          have hik : ordCmp i k = .gt := by rw [ordCmp_swap k i, hki]; rfl
          have hpc : ordLt (.cons i a .zero) c := ih_lt_le (by simp [ordWeight]; omega) hpq hqc
          apply finish_pr; unfold ordLt at hpc ⊢; rw [ordCmp]; simp [hik, hpc]

theorem ordLt_trans {x y z : Ord} (hxy : ordLt x y) (hyz : ordLt y z) : ordLt x z :=
  ordLt_trans_aux _ x y z (Nat.le_refl _) hxy hyz

theorem ordLe_trans {x y z : Ord} (hxy : ordLe x y) (hyz : ordLe y z) : ordLe x z := by
  rcases ordLe_iff_lt_or_eq.mp hxy with h1 | rfl
  · rcases ordLe_iff_lt_or_eq.mp hyz with h2 | rfl
    · exact ordLe_of_lt (ordLt_trans h1 h2)
    · exact ordLe_of_lt h1
  · exact hyz

theorem ordLt_of_le_of_lt {x y z : Ord} (hxy : ordLe x y) (hyz : ordLt y z) : ordLt x z := by
  rcases ordLe_iff_lt_or_eq.mp hxy with h1 | rfl
  · exact ordLt_trans h1 hyz
  · exact hyz

theorem ordLt_of_lt_of_le {x y z : Ord} (hxy : ordLt x y) (hyz : ordLe y z) : ordLt x z := by
  rcases ordLe_iff_lt_or_eq.mp hyz with h2 | rfl
  · exact ordLt_trans hxy h2
  · exact hxy

theorem ordLt_cons_of_le_arg (x : Ord) :
    ∀ {i a : Ord}, ordLe x a → ordLt x (.cons i a .zero) := by
  intro i a hxa
  match x with
  | .zero => simp [ordLt, ordCmp]
  | .cons j b s =>
    have hb_lt_x : ordLt b (.cons j b .zero) := ordLt_cons_of_le_arg b (ordLe_refl b)
    have hb_lt_a : ordLt b a :=
      ordLt_of_lt_of_le (ordLt_of_lt_of_le hb_lt_x (ordLe_head_cons j b s)) hxa
    unfold ordLt; rw [ordCmp]
    cases hji : ordCmp j i with
    | lt =>
      have hb_lt_p : ordLt b (.cons i a .zero) := ordLt_cons_of_le_arg b (ordLe_of_lt hb_lt_a)
      unfold ordLt at hb_lt_p; simp [hb_lt_p]
    | eq => unfold ordLt at hb_lt_a; simp [hb_lt_a]
    | gt =>
      have hle : ordLe (.cons j b .zero) a := ordLe_trans (ordLe_head_cons j b s) hxa
      unfold ordLe at hle; cases h1 : ordCmp (.cons j b .zero) a <;> simp [h1] at hle ⊢
termination_by ordWeight x
decreasing_by
  all_goals simp only [ordWeight]
  all_goals (have := ordWeight_pos j; have := ordWeight_pos b; have := ordWeight_pos s; omega)

theorem ordLt_arg_cons (i a : Ord) : ordLt a (.cons i a .zero) :=
  ordLt_cons_of_le_arg a (ordLe_refl a)

theorem ordLt_cons_of_le_idx (x : Ord) :
    ∀ {i a : Ord}, ordLe x i → ordLt x (.cons i a .zero) := by
  intro i a hxi
  match x with
  | .zero => simp [ordLt, ordCmp]
  | .cons j b s =>
    have hj_lt_x : ordLt j (.cons j b .zero) := ordLt_cons_of_le_idx j (ordLe_refl j)
    have hj_lt_i : ordLt j i :=
      ordLt_of_lt_of_le (ordLt_of_lt_of_le hj_lt_x (ordLe_head_cons j b s)) hxi
    have hb_lt_i : ordLt b i :=
      ordLt_of_lt_of_le (ordLt_of_lt_of_le (ordLt_arg_cons j b) (ordLe_head_cons j b s)) hxi
    have hb_lt_p : ordLt b (.cons i a .zero) := ordLt_cons_of_le_idx b (ordLe_of_lt hb_lt_i)
    unfold ordLt at hj_lt_i hb_lt_p ⊢; rw [ordCmp]; simp [hj_lt_i, hb_lt_p]
termination_by ordWeight x
decreasing_by
  all_goals simp only [ordWeight]
  all_goals (have := ordWeight_pos j; have := ordWeight_pos b; have := ordWeight_pos s; omega)

theorem ordLt_idx_cons (i a : Ord) : ordLt i (.cons i a .zero) :=
  ordLt_cons_of_le_idx i (ordLe_refl i)

/-! ### Normal Forms, Veblen `phi`, Ordinal Addition `ordAdd`, and Natural Sum `ordNSum` -/

/-- Gallier Veblen normal-form predicate (`tree3-gamma0-tree-reflection.py`). -/
def IsNormal : Ord → Prop
  | .zero => True
  | .cons i a rest =>
    IsNormal i ∧ IsNormal a ∧ IsNormal rest ∧
    (∀ j b, a = .cons j b .zero → ¬ ordLt i j) ∧
    (match rest with
     | .zero => True
     | .cons j b _ => ordLe (.cons j b .zero) (.cons i a .zero))

def phi (i a : Ord) : Ord :=
  match a with
  | .cons j _ .zero => if ordCmp i j == .lt then a else .cons i a .zero
  | _ => .cons i a .zero

def ordAddAux (j b : Ord) (right : Ord) : Ord → Ord
  | .zero => right
  | .cons i a r =>
    if ordCmp (.cons i a .zero) (.cons j b .zero) == .lt then right
    else .cons i a (ordAddAux j b right r)

def ordAdd (left right : Ord) : Ord :=
  match right with
  | .zero => left
  | .cons j b _ => ordAddAux j b right left

def ordNSum : Ord → Ord → Ord
  | .zero, y => y
  | x, .zero => x
  | .cons i a r1, .cons j b r2 =>
    if ordCmp (.cons i a .zero) (.cons j b .zero) == .lt then
      .cons j b (ordNSum (.cons i a r1) r2)
    else
      .cons i a (ordNSum r1 (.cons j b r2))

def ordMax (x y : Ord) : Ord :=
  if ordCmp x y == .lt then y else x

theorem ordLt_of_head_lt {i a r1 j b r2 : Ord}
    (h : ordLt (.cons i a .zero) (.cons j b .zero)) :
    ordLt (.cons i a r1) (.cons j b r2) := by
  have hne : prinCmp i a j b ≠ .eq := by
    intro heq; unfold prinCmp at heq; unfold ordLt at h; rw [heq] at h; cases h
  unfold ordLt; rw [ordCmp_cons_eq_prin hne]; exact h

theorem ordLt_tail_of_normal {i a r : Ord} (h : IsNormal (.cons i a r)) :
    ordLt r (.cons i a r) := by
  match r with
  | .zero => simp [ordLt, ordCmp]
  | .cons j b r' =>
    have hle : ordLe (.cons j b .zero) (.cons i a .zero) := h.2.2.2.2
    rcases ordLe_iff_lt_or_eq.mp hle with hlt | heq
    · exact ordLt_of_head_lt hlt
    · cases heq
      have hr_lt : ordLt r' (.cons i a r') := ordLt_tail_of_normal h.2.2.1
      unfold ordLt at hr_lt ⊢; rw [ordCmp]; simp [ordCmp_refl, hr_lt]

theorem isNormal_phi {i a : Ord} (hi : IsNormal i) (ha : IsNormal a) : IsNormal (phi i a) := by
  unfold phi
  cases a with
  | zero => exact ⟨hi, ha, trivial, (fun _ _ h => by cases h), trivial⟩
  | cons j b rest =>
    cases rest with
    | zero =>
      by_cases hlt : ordCmp i j = .lt
      · simp [hlt, ha]
      · have hne : (ordCmp i j == .lt) = false := beq_false_of_ne hlt
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hi, ha, trivial, ?_, trivial⟩
        intro j' b' heq; cases heq; exact hlt
    | cons _ _ _ => exact ⟨hi, ha, trivial, (fun _ _ h => by cases h), trivial⟩

theorem isNormal_ordAdd {x y : Ord} (hx : IsNormal x) (hy : IsNormal y) :
    IsNormal (ordAdd x y) := by
  cases y with
  | zero => exact hx
  | cons j b r2 =>
    unfold ordAdd
    induction x with
    | zero => exact hy
    | cons i a r1 _ _ ih =>
      unfold ordAddAux
      by_cases hlt : ordCmp (.cons i a .zero) (.cons j b .zero) = .lt
      · simp [hlt, hy]
      · have hne : (ordCmp (.cons i a .zero) (.cons j b .zero) == .lt) = false := beq_false_of_ne hlt
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hle_ji : ordLe (.cons j b .zero) (.cons i a .zero) := ordLe_iff_not_lt.mpr hlt
        refine ⟨hx.1, hx.2.1, ih hx.2.2.1, hx.2.2.2.1, ?_⟩
        cases r1 with
        | zero => exact hle_ji
        | cons i' a' r1' =>
          unfold ordAddAux
          by_cases hlt' : ordCmp (.cons i' a' .zero) (.cons j b .zero) = .lt
          · simp [hlt', hle_ji]
          · have hne' : (ordCmp (.cons i' a' .zero) (.cons j b .zero) == .lt) = false := beq_false_of_ne hlt'
            simp only [hne', Bool.false_eq_true, ↓reduceIte]
            exact hx.2.2.2.2

theorem ordLe_arg_phi (i a : Ord) : ordLe a (phi i a) := by
  unfold phi
  cases a with
  | zero => exact ordLe_zero _
  | cons j b rest =>
    cases rest with
    | zero =>
      by_cases hlt : ordCmp i j = .lt
      · simp [hlt, ordLe_refl]
      · have hne : (ordCmp i j == .lt) = false := beq_false_of_ne hlt
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ordLe_of_lt (ordLt_arg_cons i _)
    | cons _ _ _ => exact ordLe_of_lt (ordLt_arg_cons i _)

theorem ordLt_idx_phi (i a : Ord) : ordLt i (phi i a) := by
  unfold phi
  cases a with
  | zero => exact ordLt_idx_cons i .zero
  | cons j b rest =>
    cases rest with
    | zero =>
      by_cases hlt : ordCmp i j = .lt
      · simp only [hlt, beq_self_eq_true, ↓reduceIte]
        exact ordLt_trans hlt (ordLt_idx_cons j b)
      · have hne : (ordCmp i j == .lt) = false := beq_false_of_ne hlt
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ordLt_idx_cons i _
    | cons _ _ _ => exact ordLt_idx_cons i _

theorem phi_is_principal (i a : Ord) : ∃ k c, phi i a = .cons k c .zero ∧ ordLe i k := by
  unfold phi
  cases a with
  | zero => exact ⟨i, .zero, rfl, ordLe_refl i⟩
  | cons j b rest =>
    cases rest with
    | zero =>
      by_cases hlt : ordCmp i j = .lt
      · simp only [hlt, beq_self_eq_true, ↓reduceIte]
        exact ⟨j, b, rfl, ordLe_of_lt hlt⟩
      · have hne : (ordCmp i j == .lt) = false := beq_false_of_ne hlt
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨i, .cons j b .zero, rfl, ordLe_refl i⟩
    | cons k c rest2 => exact ⟨i, .cons j b (.cons k c rest2), rfl, ordLe_refl i⟩

theorem ordAdd_lt_principal {x y k c : Ord}
    (hx : ordLt x (.cons k c .zero)) (hy : ordLt y (.cons k c .zero)) :
    ordLt (ordAdd x y) (.cons k c .zero) := by
  cases y with
  | zero => exact hx
  | cons j b r2 =>
    unfold ordAdd
    induction x with
    | zero => exact hy
    | cons i a r1 _ =>
      unfold ordAddAux
      by_cases hlt : ordCmp (.cons i a .zero) (.cons j b .zero) = .lt
      · simp [hlt, hy]
      · have hne : (ordCmp (.cons i a .zero) (.cons j b .zero) == .lt) = false := beq_false_of_ne hlt
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ordLt_of_head_lt (ordLt_of_le_of_lt (ordLe_head_cons i a r1) hx)

theorem ordLe_ordAdd_left (x y : Ord) : ordLe x (ordAdd x y) := by
  cases y with
  | zero => exact ordLe_refl x
  | cons j b r2 =>
    simp only [ordAdd]
    induction x with
    | zero => exact ordLe_zero _
    | cons i a r1 _ _ ih =>
      unfold ordAddAux
      by_cases hlt : ordCmp (.cons i a .zero) (.cons j b .zero) = .lt
      · simp only [hlt, beq_self_eq_true, ↓reduceIte]
        exact ordLe_of_lt (ordLt_of_head_lt hlt)
      · have hne : (ordCmp (.cons i a .zero) (.cons j b .zero) == .lt) = false := beq_false_of_ne hlt
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rcases ordLe_iff_lt_or_eq.mp ih with h1 | h1
        · apply ordLe_of_lt; unfold ordLt at h1 ⊢; rw [ordCmp_cons_cons]; simp [ordCmp_refl, h1]
        · rw [← h1]; exact ordLe_refl _

theorem ordLe_ordAdd_right {x y : Ord} (hy : IsNormal y) : ordLe y (ordAdd x y) := by
  cases y with
  | zero => exact ordLe_zero _
  | cons j b r2 =>
    simp only [ordAdd]
    induction x with
    | zero => exact ordLe_refl _
    | cons i a r1 _ _ ih =>
      unfold ordAddAux
      by_cases hlt : ordCmp (.cons i a .zero) (.cons j b .zero) = .lt
      · simp [hlt, ordLe_refl]
      · have hne : (ordCmp (.cons i a .zero) (.cons j b .zero) == .lt) = false := beq_false_of_ne hlt
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases hcmp : ordCmp (.cons j b .zero) (.cons i a .zero) with
        | lt => exact ordLe_of_lt (ordLt_of_head_lt hcmp)
        | eq =>
          have heq := (ordCmp_eq_iff _ _).mp hcmp
          cases heq
          have hr_lt := ordLt_of_lt_of_le (ordLt_tail_of_normal hy) ih
          apply ordLe_of_lt; unfold ordLt at hr_lt ⊢; rw [ordCmp_cons_cons]; simp [ordCmp_refl, hr_lt]
        | gt =>
          have hswap := ordCmp_swap (.cons j b .zero) (.cons i a .zero)
          rw [hcmp] at hswap
          exact False.elim (hlt hswap)

theorem ordAdd_mono_right {x y1 y2 : Ord} (hy : ordLe y1 y2) :
    ordLe (ordAdd x y1) (ordAdd x y2) := by
  cases y1 with
  | zero => exact ordLe_ordAdd_left x y2
  | cons j1 b1 r1 =>
    cases y2 with
    | zero => simp [ordLe, ordCmp] at hy
    | cons j2 b2 r2 =>
      have hp12 : ordLe (.cons j1 b1 .zero) (.cons j2 b2 .zero) := by
        cases hcmp : ordCmp (.cons j1 b1 .zero) (.cons j2 b2 .zero) with
        | lt => exact ordLe_of_lt hcmp
        | eq => rw [(ordCmp_eq_iff _ _).mp hcmp]; exact ordLe_refl _
        | gt =>
          have hgt : ordLt (.cons j2 b2 .zero) (.cons j1 b1 .zero) := by
            unfold ordLt; rw [ordCmp_swap (.cons j1 b1 .zero), hcmp]; rfl
          exact False.elim (ordLe_iff_not_lt.mp hy (ordLt_of_head_lt hgt))
      simp only [ordAdd]
      induction x with
      | zero => exact hy
      | cons i a rx _ _ ih =>
        unfold ordAddAux
        by_cases h1 : ordCmp (.cons i a .zero) (.cons j1 b1 .zero) = .lt
        · have h2 : ordCmp (.cons i a .zero) (.cons j2 b2 .zero) = .lt :=
            ordLt_of_lt_of_le h1 hp12
          simp [h1, h2, hy]
        · have h1f : (ordCmp (.cons i a .zero) (.cons j1 b1 .zero) == .lt) = false := beq_false_of_ne h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : ordCmp (.cons i a .zero) (.cons j2 b2 .zero) = .lt
          · simp only [h2, beq_self_eq_true, ↓reduceIte]
            exact ordLe_of_lt (ordLt_of_head_lt h2)
          · have h2f : (ordCmp (.cons i a .zero) (.cons j2 b2 .zero) == .lt) = false := beq_false_of_ne h2
            simp only [h2f, Bool.false_eq_true, ↓reduceIte]
            rcases ordLe_iff_lt_or_eq.mp ih with hlt | heq
            · apply ordLe_of_lt; unfold ordLt at hlt ⊢; rw [ordCmp_cons_cons]; simp [ordCmp_refl, hlt]
            · rw [heq]; exact ordLe_refl _

private theorem ordAddAux_cons (j b y i a r : Ord) :
    ordAddAux j b y (.cons i a r) =
    if ordCmp (.cons i a .zero) (.cons j b .zero) == .lt then y
    else .cons i a (ordAddAux j b y r) := rfl

theorem ordAdd_mono_left {x1 x2 y : Ord} (hy : IsNormal y) (hx : ordLe x1 x2) :
    ordLe (ordAdd x1 y) (ordAdd x2 y) := by
  cases y with
  | zero => exact hx
  | cons j b ry =>
    simp only [ordAdd]
    induction x1 generalizing x2 with
    | zero => exact ordLe_ordAdd_right hy
    | cons i1 a1 r1 _ _ ih =>
      rw [ordAddAux_cons]
      by_cases h1 : ordCmp (.cons i1 a1 .zero) (.cons j b .zero) = .lt
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        exact ordLe_ordAdd_right hy
      · have h1f : (ordCmp (.cons i1 a1 .zero) (.cons j b .zero) == .lt) = false := beq_false_of_ne h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        cases x2 with
        | zero => simp [ordLe, ordCmp] at hx
        | cons i2 a2 r2 =>
          have hp12 : ordLe (.cons i1 a1 .zero) (.cons i2 a2 .zero) := by
            cases hcmp : ordCmp (.cons i1 a1 .zero) (.cons i2 a2 .zero) with
            | lt => exact ordLe_of_lt hcmp
            | eq => rw [(ordCmp_eq_iff _ _).mp hcmp]; exact ordLe_refl _
            | gt =>
              have hgt : ordLt (.cons i2 a2 .zero) (.cons i1 a1 .zero) := by
                unfold ordLt; rw [ordCmp_swap (.cons i1 a1 .zero), hcmp]; rfl
              exact False.elim (ordLe_iff_not_lt.mp hx (ordLt_of_head_lt hgt))
          have h2 : ¬ ordCmp (.cons i2 a2 .zero) (.cons j b .zero) = .lt := by
            intro hlt2
            exact h1 (ordLt_of_le_of_lt hp12 hlt2)
          have h2f : (ordCmp (.cons i2 a2 .zero) (.cons j b .zero) == .lt) = false := beq_false_of_ne h2
          rw [ordAddAux_cons]
          simp only [h2f, Bool.false_eq_true, ↓reduceIte]
          rcases ordLe_iff_lt_or_eq.mp hp12 with hlt | heq
          · exact ordLe_of_lt (ordLt_of_head_lt hlt)
          · cases heq
            have hr12 : ordLe r1 r2 := by
              unfold ordLe at hx ⊢
              rw [ordCmp_cons_cons] at hx
              simp only [ordCmp_refl] at hx
              exact hx
            have hrec := ih hr12
            rcases ordLe_iff_lt_or_eq.mp hrec with hlt | heq
            · apply ordLe_of_lt; unfold ordLt at hlt ⊢; rw [ordCmp_cons_cons]; simp [ordCmp_refl, hlt]
            · rw [heq]; exact ordLe_refl _

theorem ordAdd_mono {x1 x2 y1 y2 : Ord} (hy1 : IsNormal y1)
    (hx : ordLe x1 x2) (hy : ordLe y1 y2) :
    ordLe (ordAdd x1 y1) (ordAdd x2 y2) :=
  ordLe_trans (ordAdd_mono_left hy1 hx) (ordAdd_mono_right hy)

theorem phi_mono {i1 i2 a1 a2 : Ord} (hi : ordLe i1 i2) (ha : ordLe a1 a2) :
    ordLe (phi i1 a1) (phi i2 a2) := by
  by_cases h1 : phi i1 a1 = a1
  · rw [h1]; exact ordLe_trans ha (ordLe_arg_phi i2 a2)
  · have hphi1 : phi i1 a1 = .cons i1 a1 .zero := by
      unfold phi at h1 ⊢
      cases a1 with
      | zero => rfl
      | cons j b rest =>
        cases rest with
        | zero =>
          by_cases hlt : ordCmp i1 j = .lt
          · simp [hlt] at h1
          · have hne : (ordCmp i1 j == .lt) = false := beq_false_of_ne hlt
            simp [hne]
        | cons _ _ _ => rfl
    rw [hphi1]
    by_cases h2 : phi i2 a2 = a2
    · rw [h2]
      have ha2 : ∃ k c, a2 = .cons k c .zero ∧ ordLt i2 k := by
        cases a2 with
        | zero => simp [phi] at h2
        | cons k c rest =>
          cases rest with
          | zero =>
            simp only [phi] at h2
            by_cases hlt : ordCmp i2 k = .lt
            · exact ⟨k, c, rfl, hlt⟩
            · have hne : (ordCmp i2 k == .lt) = false := beq_false_of_ne hlt
              simp only [hne, Bool.false_eq_true, ↓reduceIte] at h2
              have hlt' := ordLt_arg_cons i2 (.cons k c .zero)
              rw [h2] at hlt'
              exact False.elim (ordLt_irrefl _ hlt')
          | cons k2 c2 r2 =>
            simp only [phi] at h2
            have hlt' := ordLt_arg_cons i2 (.cons k c (.cons k2 c2 r2))
            rw [h2] at hlt'
            exact False.elim (ordLt_irrefl _ hlt')
      rcases ha2 with ⟨k, c, ha2_eq, hi2k⟩
      subst ha2_eq
      have hi1k : ordLt i1 k := ordLt_of_le_of_lt hi hi2k
      have ha1_lt : ordLt a1 (.cons k c .zero) := by
        rcases ordLe_iff_lt_or_eq.mp ha with hlt | rfl
        · exact hlt
        · exfalso; apply h1; unfold phi; unfold ordLt at hi1k; simp [hi1k]
      apply ordLe_of_lt; unfold ordLt at hi1k ha1_lt ⊢; rw [ordCmp]; simp [hi1k, ha1_lt]
    · have hphi2 : phi i2 a2 = .cons i2 a2 .zero := by
        unfold phi at h2 ⊢
        cases a2 with
        | zero => rfl
        | cons j b rest =>
          cases rest with
          | zero =>
            by_cases hlt : ordCmp i2 j = .lt
            · simp [hlt] at h2
            · have hne : (ordCmp i2 j == .lt) = false := beq_false_of_ne hlt
              simp [hne]
          | cons _ _ _ => rfl
      rw [hphi2]
      rcases ordLe_iff_lt_or_eq.mp hi with hlt | rfl
      · apply ordLe_of_lt
        have hlt2 := ordLt_of_le_of_lt ha (ordLt_arg_cons i2 a2)
        unfold ordLt at hlt hlt2 ⊢; rw [ordCmp]; simp [hlt, hlt2]
      · rcases ordLe_iff_lt_or_eq.mp ha with hlt | rfl
        · apply ordLe_of_lt; unfold ordLt at hlt ⊢; rw [ordCmp]; simp [ordCmp_refl, hlt]
        · exact ordLe_refl _

/-! ### Gallier Valuation `treeValue : LTree 1 → Ord` and Encoding `ordToTree : Ord → LTree 1` -/

/-- Exact 3-child value from `tree3-gamma0-tree-reflection.py :: value`. -/
def val3 (α β : Ord) : Ord :=
  let cand := phi α β
  if cand == β then ordAdd β α else cand

theorem isNormal_val3 {α β : Ord} (hα : IsNormal α) (hβ : IsNormal β) : IsNormal (val3 α β) := by
  unfold val3
  by_cases h : phi α β = β
  · simp [h, isNormal_ordAdd hβ hα]
  · have hne : (phi α β == β) = false := beq_false_of_ne h
    simp [hne, isNormal_phi hα hβ]

theorem ordLe_add_val3 {α β : Ord} (hαβ : ordLe α β) : ordLe (ordAdd β α) (val3 α β) := by
  unfold val3
  by_cases h : phi α β = β
  · simp [h, ordLe_refl]
  · have hne : (phi α β == β) = false := beq_false_of_ne h
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hphi : phi α β = .cons α β .zero := by
      unfold phi at h ⊢
      cases β with
      | zero => rfl
      | cons j b rest =>
        cases rest with
        | zero =>
          by_cases hlt : ordCmp α j = .lt
          · simp [hlt] at h
          · have hltf : (ordCmp α j == .lt) = false := beq_false_of_ne hlt
            simp [hltf]
        | cons _ _ _ => rfl
    rw [hphi]
    have hβ_lt : ordLt β (.cons α β .zero) := ordLt_arg_cons α β
    exact ordLe_of_lt (ordAdd_lt_principal hβ_lt (ordLt_of_le_of_lt hαβ hβ_lt))

theorem ordLe_phi_val3 (α β : Ord) : ordLe (phi α β) (val3 α β) := by
  unfold val3
  by_cases h : phi α β = β
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    exact ordLe_ordAdd_left β α
  · have hne : (phi α β == β) = false := beq_false_of_ne h
    simp [hne, ordLe_refl]

theorem val3_le_of_both {α β z : Ord} (h1 : ordLe (phi α β) z) (h2 : ordLe (ordAdd β α) z) :
    ordLe (val3 α β) z := by
  unfold val3
  by_cases h : phi α β = β
  · simp [h, h2]
  · have hne : (phi α β == β) = false := beq_false_of_ne h
    simp [hne, h1]

theorem val3_mono {α1 β1 α2 β2 : Ord} (hα1 : IsNormal α1) (hα2β2 : ordLe α2 β2)
    (hα : ordLe α1 α2) (hβ : ordLe β1 β2) :
    ordLe (val3 α1 β1) (val3 α2 β2) := by
  apply val3_le_of_both
  · exact ordLe_trans (phi_mono hα hβ) (ordLe_phi_val3 α2 β2)
  · exact ordLe_trans (ordAdd_mono hα1 hβ hα) (ordLe_add_val3 hα2β2)

theorem val3_le_phi_swap {α β : Ord} (hαβ : ordLe α β) :
    ordLe (val3 α β) (phi β α) := by
  rcases phi_is_principal β α with ⟨k, c, hphi_eq, hβk⟩
  have hβ_lt : ordLt β (phi β α) := ordLt_idx_phi β α
  apply val3_le_of_both
  · by_cases h1 : phi α β = β
    · rw [h1]; exact ordLe_of_lt hβ_lt
    · have hphi1 : phi α β = .cons α β .zero := by
        unfold phi at h1 ⊢
        cases β with
        | zero => rfl
        | cons j b rest =>
          cases rest with
          | zero =>
            by_cases hlt : ordCmp α j = .lt
            · simp [hlt] at h1
            · have hltf : (ordCmp α j == .lt) = false := beq_false_of_ne hlt
              simp [hltf]
          | cons _ _ _ => rfl
      rcases ordLe_iff_lt_or_eq.mp hαβ with hlt | rfl
      · have hαk : ordLt α k := ordLt_of_lt_of_le hlt hβk
        rw [hphi1, hphi_eq]
        rw [hphi_eq] at hβ_lt
        apply ordLe_of_lt; unfold ordLt at hαk hβ_lt ⊢; rw [ordCmp_cons_cons]
        simp [hαk, hβ_lt]
      · exact ordLe_refl _
  · rw [hphi_eq] at hβ_lt ⊢
    exact ordLe_of_lt (ordAdd_lt_principal hβ_lt (ordLt_of_le_of_lt hαβ hβ_lt))

/-- Extract the two largest ordinals `(secondMax, firstMax)` from a list of `≥ 2` ordinals. -/
def topTwoAcc (s f : Ord) : List Ord → Ord × Ord
  | [] => (s, f)
  | x :: xs =>
    if ordCmp f x == .lt then topTwoAcc f x xs
    else if ordCmp s x == .lt then topTwoAcc x f xs
    else topTwoAcc s f xs

def topTwo (a b : Ord) (rest : List Ord) : Ord × Ord :=
  if ordCmp a b == .lt then topTwoAcc a b rest else topTwoAcc b a rest

private theorem topTwoAcc_basic (s f : Ord) (xs : List Ord) (hsf : ordLe s f)
    (hsN : IsNormal s) (hfN : IsNormal f) (hxsN : ∀ x ∈ xs, IsNormal x) :
    let p := topTwoAcc s f xs
    ordLe p.1 p.2 ∧ IsNormal p.1 ∧ IsNormal p.2 ∧
    ordLe s p.1 ∧ ordLe f p.2 ∧
    (∀ x ∈ xs, ordLe x p.2) := by
  induction xs generalizing s f with
  | nil =>
    exact ⟨hsf, hsN, hfN, ordLe_refl s, ordLe_refl f, fun _ h => by cases h⟩
  | cons x xs ih =>
    have hxN : IsNormal x := hxsN x List.mem_cons_self
    have hrestN : ∀ y ∈ xs, IsNormal y := fun y hy => hxsN y (List.mem_cons_of_mem x hy)
    unfold topTwoAcc
    by_cases hfx : ordCmp f x = .lt
    · simp only [hfx, beq_self_eq_true, ↓reduceIte]
      have h1 := ih f x (ordLe_of_lt hfx) hfN hxN hrestN
      refine ⟨h1.1, h1.2.1, h1.2.2.1, ordLe_trans hsf h1.2.2.2.1,
              ordLe_trans (ordLe_of_lt hfx) h1.2.2.2.2.1, ?_⟩
      intro y hy; simp only [List.mem_cons] at hy
      rcases hy with rfl | hmem
      · exact h1.2.2.2.2.1
      · exact h1.2.2.2.2.2 y hmem
    · have hfxf : (ordCmp f x == .lt) = false := beq_false_of_ne hfx
      simp only [hfxf, Bool.false_eq_true, ↓reduceIte]
      have hxf : ordLe x f := ordLe_iff_not_lt.mpr hfx
      by_cases hsx : ordCmp s x = .lt
      · simp only [hsx, beq_self_eq_true, ↓reduceIte]
        have h1 := ih x f hxf hxN hfN hrestN
        refine ⟨h1.1, h1.2.1, h1.2.2.1, ordLe_trans (ordLe_of_lt hsx) h1.2.2.2.1,
                h1.2.2.2.2.1, ?_⟩
        intro y hy; simp only [List.mem_cons] at hy
        rcases hy with rfl | hmem
        · exact ordLe_trans hxf h1.2.2.2.2.1
        · exact h1.2.2.2.2.2 y hmem
      · have hsxf : (ordCmp s x == .lt) = false := beq_false_of_ne hsx
        simp only [hsxf, Bool.false_eq_true, ↓reduceIte]
        have h1 := ih s f hsf hsN hfN hrestN
        refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, ?_⟩
        intro y hy; simp only [List.mem_cons] at hy
        rcases hy with rfl | hmem
        · exact ordLe_trans hxf h1.2.2.2.2.1
        · exact h1.2.2.2.2.2 y hmem

private theorem topTwoAcc_second (s f : Ord) (xs : List Ord) (hsf : ordLe s f) (u : Ord) :
    (ordLe u s ∨
     (ordLe u f ∧ ∃ y ∈ xs, ordLe u y) ∨
     (∃ i j : Fin xs.length, i ≠ j ∧ ordLe u xs[i] ∧ ordLe u xs[j])) →
    ordLe u (topTwoAcc s f xs).1 := by
  induction xs generalizing s f with
  | nil =>
    intro h
    rcases h with hus | ⟨_, _, hm, _⟩ | ⟨i, _, _⟩
    · exact hus
    · cases hm
    · exact Fin.elim0 i
  | cons x xs ih =>
    intro h
    unfold topTwoAcc
    by_cases hfx : ordCmp f x = .lt
    · simp only [hfx, beq_self_eq_true, ↓reduceIte]
      apply ih f x (ordLe_of_lt hfx)
      rcases h with hus | ⟨huf, _⟩ | ⟨i, j, hij, hui, hvj⟩
      · exact Or.inl (ordLe_trans hus hsf)
      · exact Or.inl huf
      · cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact False.elim (hij rfl)
          | succ j' =>
            change ordLe u x at hui
            change ordLe u xs[j'] at hvj
            exact Or.inr (Or.inl ⟨hui, xs[j'], List.getElem_mem j'.isLt, hvj⟩)
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            change ordLe u xs[i'] at hui
            change ordLe u x at hvj
            exact Or.inr (Or.inl ⟨hvj, xs[i'], List.getElem_mem i'.isLt, hui⟩)
          | succ j' =>
            change ordLe u xs[i'] at hui
            change ordLe u xs[j'] at hvj
            exact Or.inr (Or.inr ⟨i', j', fun heq => hij (congrArg Fin.succ heq), hui, hvj⟩)
    · have hfxf : (ordCmp f x == .lt) = false := beq_false_of_ne hfx
      simp only [hfxf, Bool.false_eq_true, ↓reduceIte]
      have hxf : ordLe x f := ordLe_iff_not_lt.mpr hfx
      by_cases hsx : ordCmp s x = .lt
      · simp only [hsx, beq_self_eq_true, ↓reduceIte]
        apply ih x f hxf
        rcases h with hus | ⟨huf, y, hy, huy⟩ | ⟨i, j, hij, hui, hvj⟩
        · exact Or.inl (ordLe_trans hus (ordLe_of_lt hsx))
        · simp only [List.mem_cons] at hy
          rcases hy with rfl | hmem
          · exact Or.inl huy
          · exact Or.inr (Or.inl ⟨huf, y, hmem, huy⟩)
        · cases i using Fin.cases with
          | zero =>
            change ordLe u x at hui
            exact Or.inl hui
          | succ i' =>
            cases j using Fin.cases with
            | zero =>
              change ordLe u x at hvj
              exact Or.inl hvj
            | succ j' =>
              change ordLe u xs[i'] at hui
              change ordLe u xs[j'] at hvj
              exact Or.inr (Or.inr ⟨i', j', fun heq => hij (congrArg Fin.succ heq), hui, hvj⟩)
      · have hsxf : (ordCmp s x == .lt) = false := beq_false_of_ne hsx
        simp only [hsxf, Bool.false_eq_true, ↓reduceIte]
        have hxs : ordLe x s := ordLe_iff_not_lt.mpr hsx
        apply ih s f hsf
        rcases h with hus | ⟨huf, y, hy, huy⟩ | ⟨i, j, hij, hui, hvj⟩
        · exact Or.inl hus
        · simp only [List.mem_cons] at hy
          rcases hy with rfl | hmem
          · exact Or.inl (ordLe_trans huy hxs)
          · exact Or.inr (Or.inl ⟨huf, y, hmem, huy⟩)
        · cases i using Fin.cases with
          | zero =>
            change ordLe u x at hui
            exact Or.inl (ordLe_trans hui hxs)
          | succ i' =>
            cases j using Fin.cases with
            | zero =>
              change ordLe u x at hvj
              exact Or.inl (ordLe_trans hvj hxs)
            | succ j' =>
              change ordLe u xs[i'] at hui
              change ordLe u xs[j'] at hvj
              exact Or.inr (Or.inr ⟨i', j', fun heq => hij (congrArg Fin.succ heq), hui, hvj⟩)

/-- Helper: `topTwoAcc s f xs` outputs a pair achieved at two distinct positions in `s :: f :: xs`. -/
private theorem topTwoAcc_achieved (s f : Ord) (xs : List Ord) :
    ∃ i j : Fin (s :: f :: xs).length, i ≠ j ∧
      (s :: f :: xs)[i] = (topTwoAcc s f xs).1 ∧
      (s :: f :: xs)[j] = (topTwoAcc s f xs).2 := by
  induction xs generalizing s f with
  | nil =>
    exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩, (fun h => by cases h), rfl, rfl⟩
  | cons x xs ih =>
    unfold topTwoAcc
    -- Lift any pair of distinct indices in `(s', f', xs)` back into `s :: f :: x :: xs`
    -- via a choice of embedding `g : Fin (s' :: f' :: xs).length → Fin (s :: f :: x :: xs).length`.
    by_cases hfx : ordCmp f x = .lt
    · simp only [hfx, beq_self_eq_true, ↓reduceIte]
      rcases ih f x with ⟨i, j, hij, hi, hj⟩
      let lift : Fin (f :: x :: xs).length → Fin (s :: f :: x :: xs).length :=
        fun k => ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
      refine ⟨lift i, lift j, fun heq => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val heq))), ?_, ?_⟩
      · exact hi
      · exact hj
    · have hfxf : (ordCmp f x == .lt) = false := beq_false_of_ne hfx
      simp only [hfxf, Bool.false_eq_true, ↓reduceIte]
      by_cases hsx : ordCmp s x = .lt
      · simp only [hsx, beq_self_eq_true, ↓reduceIte]
        rcases ih x f with ⟨i, j, hij, hi, hj⟩
        let lift : Fin (x :: f :: xs).length → Fin (s :: f :: x :: xs).length := fun k =>
          match k with
          | ⟨0, _⟩ => ⟨2, by simp⟩
          | ⟨1, _⟩ => ⟨1, by simp⟩
          | ⟨m + 2, hm⟩ => ⟨m + 3, by simp at hm ⊢; omega⟩
        have hlift_get : ∀ k : Fin (x :: f :: xs).length,
            (s :: f :: x :: xs)[lift k] = (x :: f :: xs)[k] := by
          intro ⟨v, hv⟩
          cases v with
          | zero => rfl
          | succ v1 =>
            cases v1 with
            | zero => rfl
            | succ m => rfl
        have hlift_inj : ∀ k1 k2, lift k1 = lift k2 → k1 = k2 := by
          intro ⟨v1, h1⟩ ⟨v2, h2⟩ heq
          have hv : (lift ⟨v1, h1⟩).val = (lift ⟨v2, h2⟩).val := congrArg Fin.val heq
          cases v1 with
          | zero =>
            cases v2 with
            | zero => rfl
            | succ u2 => cases u2 <;> simp [lift] at hv
          | succ u1 =>
            cases u1 with
            | zero =>
              cases v2 with
              | zero => simp [lift] at hv
              | succ u2 => cases u2 <;> simp [lift] at hv; rfl
            | succ m1 =>
              cases v2 with
              | zero => simp [lift] at hv
              | succ u2 =>
                cases u2 with
                | zero => simp [lift] at hv
                | succ m2 => change m1 + 3 = m2 + 3 at hv; exact Fin.ext (show m1 + 1 + 1 = m2 + 1 + 1 by omega)
        exact ⟨lift i, lift j, fun heq => hij (hlift_inj i j heq),
               (hlift_get i).trans hi, (hlift_get j).trans hj⟩
      · have hsxf : (ordCmp s x == .lt) = false := beq_false_of_ne hsx
        simp only [hsxf, Bool.false_eq_true, ↓reduceIte]
        rcases ih s f with ⟨i, j, hij, hi, hj⟩
        let lift : Fin (s :: f :: xs).length → Fin (s :: f :: x :: xs).length := fun k =>
          match k with
          | ⟨0, _⟩ => ⟨0, by simp⟩
          | ⟨1, _⟩ => ⟨1, by simp⟩
          | ⟨m + 2, hm⟩ => ⟨m + 3, by simp at hm ⊢; omega⟩
        have hlift_get : ∀ k : Fin (s :: f :: xs).length,
            (s :: f :: x :: xs)[lift k] = (s :: f :: xs)[k] := by
          intro ⟨v, hv⟩
          cases v with
          | zero => rfl
          | succ v1 => cases v1 with | zero => rfl | succ m => rfl
        have hlift_inj : ∀ k1 k2, lift k1 = lift k2 → k1 = k2 := by
          intro ⟨v1, h1⟩ ⟨v2, h2⟩ heq
          have hv : (lift ⟨v1, h1⟩).val = (lift ⟨v2, h2⟩).val := congrArg Fin.val heq
          cases v1 with
          | zero =>
            cases v2 with
            | zero => rfl
            | succ u2 => cases u2 <;> simp [lift] at hv
          | succ u1 =>
            cases u1 with
            | zero =>
              cases v2 with
              | zero => simp [lift] at hv
              | succ u2 => cases u2 <;> simp [lift] at hv; rfl
            | succ m1 =>
              cases v2 with
              | zero => simp [lift] at hv
              | succ u2 =>
                cases u2 with
                | zero => simp [lift] at hv
                | succ m2 => change m1 + 3 = m2 + 3 at hv; exact Fin.ext (show m1 + 1 + 1 = m2 + 1 + 1 by omega)
        exact ⟨lift i, lift j, fun heq => hij (hlift_inj i j heq),
               (hlift_get i).trans hi, (hlift_get j).trans hj⟩

private theorem topTwo_props (a b : Ord) (rest : List Ord)
    (hN : ∀ x ∈ a :: b :: rest, IsNormal x) :
    let p := topTwo a b rest
    ordLe p.1 p.2 ∧ IsNormal p.1 ∧ IsNormal p.2 ∧
    (∀ x ∈ a :: b :: rest, ordLe x p.2) ∧
    (∃ i j : Fin (a :: b :: rest).length, i ≠ j ∧
      (a :: b :: rest)[i] = p.1 ∧ (a :: b :: rest)[j] = p.2) ∧
    (∀ u, (∃ i j : Fin (a :: b :: rest).length, i ≠ j ∧
      ordLe u (a :: b :: rest)[i] ∧ ordLe u (a :: b :: rest)[j]) → ordLe u p.1) := by
  have haN : IsNormal a := hN a List.mem_cons_self
  have hbN : IsNormal b := hN b (List.mem_cons_of_mem a List.mem_cons_self)
  have hrN : ∀ x ∈ rest, IsNormal x := fun x hx =>
    hN x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
  have from_ordered : ∀ (s f : Ord) (hsf : ordLe s f) (hsN : IsNormal s) (hfN : IsNormal f)
      (hperm : (s = a ∧ f = b) ∨ (s = b ∧ f = a)),
      let p := topTwoAcc s f rest
      ordLe p.1 p.2 ∧ IsNormal p.1 ∧ IsNormal p.2 ∧
      (∀ x ∈ a :: b :: rest, ordLe x p.2) ∧
      (∃ i j : Fin (a :: b :: rest).length, i ≠ j ∧
        (a :: b :: rest)[i] = p.1 ∧ (a :: b :: rest)[j] = p.2) ∧
      (∀ u, (∃ i j : Fin (a :: b :: rest).length, i ≠ j ∧
        ordLe u (a :: b :: rest)[i] ∧ ordLe u (a :: b :: rest)[j]) → ordLe u p.1) := by
    intro s f hsf hsN hfN hperm
    have hb := topTwoAcc_basic s f rest hsf hsN hfN hrN
    have hach := topTwoAcc_achieved s f rest
    have hmax : ∀ x ∈ a :: b :: rest, ordLe x (topTwoAcc s f rest).2 := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hx with rfl | rfl | hm
        · exact ordLe_trans hb.2.2.2.1 hb.1
        · exact hb.2.2.2.2.1
        · exact hb.2.2.2.2.2 x hm
      · rcases hx with rfl | rfl | hm
        · exact hb.2.2.2.2.1
        · exact ordLe_trans hb.2.2.2.1 hb.1
        · exact hb.2.2.2.2.2 x hm
    have hach' : ∃ i j : Fin (a :: b :: rest).length, i ≠ j ∧
        (a :: b :: rest)[i] = (topTwoAcc s f rest).1 ∧
        (a :: b :: rest)[j] = (topTwoAcc s f rest).2 := by
      rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hach
      · rcases hach with ⟨i, j, hij, hi, hj⟩
        let sw : Fin (s :: f :: rest).length → Fin (f :: s :: rest).length := fun k =>
          match k with
          | ⟨0, _⟩ => ⟨1, by simp⟩
          | ⟨1, _⟩ => ⟨0, by simp⟩
          | ⟨m + 2, hm⟩ => ⟨m + 2, hm⟩
        have hsw_get : ∀ k, (f :: s :: rest)[sw k] = (s :: f :: rest)[k] := by
          intro ⟨v, hv⟩; cases v with | zero => rfl | succ v1 => cases v1 <;> rfl
        have hsw_inj : ∀ k1 k2, sw k1 = sw k2 → k1 = k2 := by
          intro ⟨v1, h1⟩ ⟨v2, h2⟩ heq
          have hv := congrArg Fin.val heq
          cases v1 with
          | zero => cases v2 with | zero => rfl | succ u2 => cases u2 <;> simp [sw] at hv
          | succ u1 =>
            cases u1 with
            | zero =>
              cases v2 with
              | zero => simp [sw] at hv
              | succ u2 => cases u2 <;> simp [sw] at hv; rfl
            | succ m1 =>
              cases v2 with
              | zero => simp [sw] at hv
              | succ u2 =>
                cases u2 with
                | zero => simp [sw] at hv
                | succ m2 => change m1 + 2 = m2 + 2 at hv; exact Fin.ext (by omega)
        exact ⟨sw i, sw j, fun heq => hij (hsw_inj i j heq),
               (hsw_get i).trans hi, (hsw_get j).trans hj⟩
    have hsec : ∀ u, (∃ i j : Fin (a :: b :: rest).length, i ≠ j ∧
        ordLe u (a :: b :: rest)[i] ∧ ordLe u (a :: b :: rest)[j]) →
        ordLe u (topTwoAcc s f rest).1 := by
      intro u ⟨i, j, hij, hui, huj⟩
      apply topTwoAcc_second s f rest hsf u
      have pair_in : ∀ (x1 x2 : Ord) (i1 i2 : Fin (x1 :: x2 :: rest).length),
          i1 ≠ i2 → ordLe u (x1 :: x2 :: rest)[i1] → ordLe u (x1 :: x2 :: rest)[i2] →
          ordLe x1 x2 →
          ordLe u x1 ∨ (ordLe u x2 ∧ ∃ y ∈ rest, ordLe u y) ∨
          (∃ p q : Fin rest.length, p ≠ q ∧ ordLe u rest[p] ∧ ordLe u rest[q]) := by
        intro x1 x2 i1 i2 hne hu1 hu2 _
        cases i1 using Fin.cases with
        | zero => exact Or.inl hu1
        | succ i1' =>
          cases i2 using Fin.cases with
          | zero => exact Or.inl hu2
          | succ i2' =>
            have hne' : i1' ≠ i2' := fun h => hne (congrArg Fin.succ h)
            change ordLe u (x2 :: rest)[i1'] at hu1
            change ordLe u (x2 :: rest)[i2'] at hu2
            cases i1' using Fin.cases with
            | zero =>
              cases i2' using Fin.cases with
              | zero => exact False.elim (hne' rfl)
              | succ j2 =>
                change ordLe u x2 at hu1
                change ordLe u rest[j2] at hu2
                exact Or.inr (Or.inl ⟨hu1, rest[j2], List.getElem_mem j2.isLt, hu2⟩)
            | succ j1 =>
              cases i2' using Fin.cases with
              | zero =>
                change ordLe u rest[j1] at hu1
                change ordLe u x2 at hu2
                exact Or.inr (Or.inl ⟨hu2, rest[j1], List.getElem_mem j1.isLt, hu1⟩)
              | succ j2 =>
                change ordLe u rest[j1] at hu1
                change ordLe u rest[j2] at hu2
                exact Or.inr (Or.inr ⟨j1, j2, fun h => hne' (congrArg Fin.succ h), hu1, hu2⟩)
      rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact pair_in s f i j hij hui huj hsf
      · let sw : Fin (f :: s :: rest).length → Fin (s :: f :: rest).length := fun k =>
          match k with
          | ⟨0, _⟩ => ⟨1, by simp⟩
          | ⟨1, _⟩ => ⟨0, by simp⟩
          | ⟨m + 2, hm⟩ => ⟨m + 2, hm⟩
        have hsw_get : ∀ k, (s :: f :: rest)[sw k] = (f :: s :: rest)[k] := by
          intro ⟨v, hv⟩; cases v with | zero => rfl | succ v1 => cases v1 <;> rfl
        have hsw_inj : ∀ k1 k2, sw k1 = sw k2 → k1 = k2 := by
          intro ⟨v1, h1⟩ ⟨v2, h2⟩ heq
          have hv := congrArg Fin.val heq
          cases v1 with
          | zero => cases v2 with | zero => rfl | succ u2 => cases u2 <;> simp [sw] at hv
          | succ u1 =>
            cases u1 with
            | zero =>
              cases v2 with
              | zero => simp [sw] at hv
              | succ u2 => cases u2 <;> simp [sw] at hv; rfl
            | succ m1 =>
              cases v2 with
              | zero => simp [sw] at hv
              | succ u2 =>
                cases u2 with
                | zero => simp [sw] at hv
                | succ m2 => change m1 + 2 = m2 + 2 at hv; exact Fin.ext (by omega)
        exact pair_in s f (sw i) (sw j) (fun heq => hij (hsw_inj i j heq))
          (by rw [hsw_get]; exact hui) (by rw [hsw_get]; exact huj) hsf
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hmax, hach', hsec⟩
  unfold topTwo
  by_cases hab : ordCmp a b = .lt
  · simp only [hab, beq_self_eq_true, ↓reduceIte]
    exact from_ordered a b (ordLe_of_lt hab) haN hbN (Or.inl ⟨rfl, rfl⟩)
  · have habf : (ordCmp a b == .lt) = false := beq_false_of_ne hab
    simp only [habf, Bool.false_eq_true, ↓reduceIte]
    exact from_ordered b a (ordLe_iff_not_lt.mpr hab) hbN haN (Or.inr ⟨rfl, rfl⟩)

/-- Exact Gallier ordinal valuation `value : LTree 1 → Ord` (`tree3-gamma0-tree-reflection.py`). -/
def treeValue : LTree 1 → Ord
  | .node _ cs => evalChildren (treeValueList cs)
where
  treeValueList : List (LTree 1) → List Ord
    | [] => []
    | t :: ts => treeValue t :: treeValueList ts
  evalChildren : List Ord → Ord
    | [] => .zero
    | [a] => a
    | [a, b] =>
      let p := topTwo a b []
      ordAdd p.2 p.1
    | [a, b, c] =>
      let p := topTwo a b [c]
      val3 p.1 p.2
    | a :: b :: c :: d :: rest =>
      let p := topTwo a b (c :: d :: rest)
      phi p.2 p.1

private theorem treeValueList_eq_map (cs : List (LTree 1)) :
    treeValue.treeValueList cs = cs.map treeValue := by
  induction cs with
  | nil => rfl
  | cons t ts ih => simp [treeValue.treeValueList, ih]

theorem treeValue_normal (t : LTree 1) : IsNormal (treeValue t) := by
  match t with
  | .node l cs =>
    have hcsN : ∀ c ∈ cs, IsNormal (treeValue c) := by
      intro c hc
      have _ : c.size < (LTree.node l cs).size := LTree.size_mem_lt l hc
      exact treeValue_normal c
    have hmapN : ∀ x ∈ cs.map treeValue, IsNormal x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      exact hcsN c hc
    simp only [treeValue, treeValueList_eq_map]
    generalize hL : cs.map treeValue = L at hmapN ⊢
    match L with
    | [] => trivial
    | [a] => exact hmapN a List.mem_cons_self
    | [a, b] =>
      have hp := topTwo_props a b [] hmapN
      exact isNormal_ordAdd hp.2.2.1 hp.2.1
    | [a, b, c] =>
      have hp := topTwo_props a b [c] hmapN
      exact isNormal_val3 hp.2.1 hp.2.2.1
    | a :: b :: c :: d :: rest =>
      have hp := topTwo_props a b (c :: d :: rest) hmapN
      exact isNormal_phi hp.2.2.1 hp.2.1
termination_by t.size

/-- Every child's Gallier value is `≤` the parent's Gallier value. -/
theorem treeValue_child_le {l : Fin 1} {cs : List (LTree 1)} {c : LTree 1} (hc : c ∈ cs) :
    ordLe (treeValue c) (treeValue (.node l cs)) := by
  have hmapN : ∀ x ∈ cs.map treeValue, IsNormal x := by
    intro x hx; rcases List.mem_map.mp hx with ⟨t, _, rfl⟩; exact treeValue_normal t
  have hmem : treeValue c ∈ cs.map treeValue := List.mem_map_of_mem hc
  simp only [treeValue, treeValueList_eq_map]
  generalize hL : cs.map treeValue = L at hmapN hmem ⊢
  match L with
  | [] => cases hmem
  | [a] =>
    simp only [List.mem_singleton] at hmem; subst hmem; exact ordLe_refl _
  | [a, b] =>
    have hp := topTwo_props a b [] hmapN
    exact ordLe_trans (hp.2.2.2.1 _ hmem) (ordLe_ordAdd_left _ _)
  | [a, b, c0] =>
    have hp := topTwo_props a b [c0] hmapN
    exact ordLe_trans (hp.2.2.2.1 _ hmem)
      (ordLe_trans (ordLe_ordAdd_left _ _) (ordLe_add_val3 hp.1))
  | a :: b :: c0 :: d0 :: rest =>
    have hp := topTwo_props a b (c0 :: d0 :: rest) hmapN
    exact ordLe_trans (hp.2.2.2.1 _ hmem) (ordLe_of_lt (ordLt_idx_phi _ _))

/-- Helper: injectivity of `Fin m → Fin n` implies `m ≤ n`. -/
private theorem fin_inj_len_le {m n : Nat} (f : Fin m → Fin n)
    (hf : ∀ i j, f i = f j → i = j) : m ≤ n := by
  induction m generalizing n with
  | zero => exact Nat.zero_le n
  | succ m ih =>
    cases n with
    | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
    | succ n =>
      let idx0 := f ⟨0, Nat.zero_lt_succ m⟩
      let g : Fin m → Fin n := fun i =>
        let j := f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        if hlt : j.val < idx0.val then ⟨j.val, by omega⟩
        else ⟨j.val - 1, by
          have hne : j.val ≠ idx0.val := by
            intro heq
            have h0 := hf ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ m⟩ (Fin.ext heq)
            have : i.val + 1 = 0 := congrArg Fin.val h0
            omega
          omega⟩
      have hg_inj : ∀ i1 i2, g i1 = g i2 → i1 = i2 := by
        intro i1 i2 heq
        have hv : (g i1).val = (g i2).val := congrArg Fin.val heq
        let j1 := f ⟨i1.val + 1, Nat.succ_lt_succ i1.isLt⟩
        let j2 := f ⟨i2.val + 1, Nat.succ_lt_succ i2.isLt⟩
        have hne1 : j1.val ≠ idx0.val := by
          intro h0
          have h1 := congrArg Fin.val (hf ⟨i1.val + 1, Nat.succ_lt_succ i1.isLt⟩ ⟨0, Nat.zero_lt_succ m⟩ (Fin.ext h0))
          dsimp only at h1; omega
        have hne2 : j2.val ≠ idx0.val := by
          intro h0
          have h2 := congrArg Fin.val (hf ⟨i2.val + 1, Nat.succ_lt_succ i2.isLt⟩ ⟨0, Nat.zero_lt_succ m⟩ (Fin.ext h0))
          dsimp only at h2; omega
        have hj : j1.val = j2.val := by
          dsimp only [g] at hv
          split at hv <;> split at hv <;> simp at hv <;> omega
        exact Fin.ext (Nat.succ.inj (congrArg Fin.val (hf _ _ (Fin.ext hj))))
      have := ih g hg_inj
      omega

/-- **Gallier Valuation Monotonicity Theorem (1991):**
    Any Kruskal inf-preserving homeomorphic tree embedding `s ≼ t` on `LTree 1`
    preserves Gallier's Veblen ordinal valuation (`treeValue s ≤ treeValue t`). -/
theorem treeValue_mono {s t : LTree 1} (h : Embed s t) :
    ordLe (treeValue s) (treeValue t) := by
  match s, t, h with
  | s, .node l2 cs2, .descend (c := c) hc hsub =>
    have _ : c.size < (LTree.node l2 cs2).size := LTree.size_mem_lt l2 hc
    exact ordLe_trans (treeValue_mono hsub) (treeValue_child_le hc)
  | .node l1 cs1, .node _ cs2, .branch f hf_inj hf_emb =>
    have hval_le : ∀ i : Fin cs1.length, ordLe (treeValue cs1[i]) (treeValue cs2[f i]) := by
      intro i
      have _ : cs2[f i].size < (LTree.node l1 cs2).size :=
        LTree.size_mem_lt l1 (List.getElem_mem (f i).isLt)
      exact treeValue_mono (hf_emb i)
    have hlen_le : cs1.length ≤ cs2.length := fin_inj_len_le f hf_inj
    have hN1 : ∀ x ∈ cs1.map treeValue, IsNormal x := by
      intro x hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; exact treeValue_normal c
    have hN2 : ∀ x ∈ cs2.map treeValue, IsNormal x := by
      intro x hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; exact treeValue_normal c
    simp only [treeValue, treeValueList_eq_map]
    -- Compare lengths of `L1 := cs1.map treeValue` and `L2 := cs2.map treeValue`.
    cases hcs1 : cs1 with
    | nil => simp only [List.map_nil, treeValue.evalChildren]; exact ordLe_zero _
    | cons c10 cs1_t =>
      cases hcs1_t : cs1_t with
      | nil =>
        subst hcs1 hcs1_t
        simp only [List.map_cons, List.map_nil, treeValue.evalChildren]
        have h0 := hval_le ⟨0, by simp⟩
        have hmem : cs2[f ⟨0, by simp⟩] ∈ cs2 := List.getElem_mem (f ⟨0, by simp⟩).isLt
        have hchild := treeValue_child_le (l := l1) hmem
        simp only [treeValue, treeValueList_eq_map] at hchild
        exact ordLe_trans h0 hchild
      | cons c11 cs1_r =>
        -- Both `cs1` and `cs2` have length ≥ 2!
        have hlen2 : 2 ≤ cs2.length := by rw [hcs1, hcs1_t] at hlen_le; simp at hlen_le; omega
        cases hcs2 : cs2 with
        | nil => rw [hcs2] at hlen2; simp at hlen2
        | cons c20 cs2_t =>
          cases hcs2_t : cs2_t with
          | nil => rw [hcs2, hcs2_t] at hlen2; simp at hlen2
          | cons c21 cs2_r =>
            subst hcs1 hcs1_t hcs2 hcs2_t
            let L1 := (c10 :: c11 :: cs1_r).map treeValue
            let L2 := (c20 :: c21 :: cs2_r).map treeValue
            have hp1 := topTwo_props (treeValue c10) (treeValue c11) (cs1_r.map treeValue) hN1
            have hp2 := topTwo_props (treeValue c20) (treeValue c21) (cs2_r.map treeValue) hN2
            let p1 := topTwo (treeValue c10) (treeValue c11) (cs1_r.map treeValue)
            let p2 := topTwo (treeValue c20) (treeValue c21) (cs2_r.map treeValue)
            -- Show `p1.1 ≤ p2.1` and `p1.2 ≤ p2.2` via the injection `f`.
            have hp_le : ordLe p1.1 p2.1 ∧ ordLe p1.2 p2.2 := by
              rcases hp1.2.2.2.2.1 with ⟨i1, i2, hi12, hi1_eq, hi2_eq⟩
              have hlen1_eq : (treeValue c10 :: treeValue c11 :: cs1_r.map treeValue).length =
                              (c10 :: c11 :: cs1_r).length := by simp
              have hlen2_eq : (treeValue c20 :: treeValue c21 :: cs2_r.map treeValue).length =
                              (c20 :: c21 :: cs2_r).length := by simp
              let j1 : Fin (c10 :: c11 :: cs1_r).length := ⟨i1.val, hlen1_eq ▸ i1.isLt⟩
              let j2 : Fin (c10 :: c11 :: cs1_r).length := ⟨i2.val, hlen1_eq ▸ i2.isLt⟩
              have hj12 : j1 ≠ j2 := fun h => by
                apply hi12; exact Fin.ext (by have hv := congrArg Fin.val h; exact hv)
              have hget1 : treeValue (c10 :: c11 :: cs1_r)[j1] = p1.1 := by
                have h := List.getElem_map (f := treeValue) (l := c10 :: c11 :: cs1_r) (i := i1.val) (h := i1.isLt)
                simpa [j1] using h.symm.trans hi1_eq
              have hget2 : treeValue (c10 :: c11 :: cs1_r)[j2] = p1.2 := by
                have h := List.getElem_map (f := treeValue) (l := c10 :: c11 :: cs1_r) (i := i2.val) (h := i2.isLt)
                simpa [j2] using h.symm.trans hi2_eq
              let k1 : Fin (treeValue c20 :: treeValue c21 :: cs2_r.map treeValue).length :=
                ⟨(f j1).val, hlen2_eq.symm ▸ (f j1).isLt⟩
              let k2 : Fin (treeValue c20 :: treeValue c21 :: cs2_r.map treeValue).length :=
                ⟨(f j2).val, hlen2_eq.symm ▸ (f j2).isLt⟩
              have hk12 : k1 ≠ k2 := fun h => by
                apply hj12; apply hf_inj; exact Fin.ext (by have hv := congrArg Fin.val h; exact hv)
              have hk1_eq : (treeValue c20 :: treeValue c21 :: cs2_r.map treeValue)[k1] =
                            treeValue (c20 :: c21 :: cs2_r)[f j1] := by
                have h := List.getElem_map (f := treeValue) (l := c20 :: c21 :: cs2_r) (i := (f j1).val) (h := k1.isLt)
                simpa [k1] using h
              have hk2_eq : (treeValue c20 :: treeValue c21 :: cs2_r.map treeValue)[k2] =
                            treeValue (c20 :: c21 :: cs2_r)[f j2] := by
                have h := List.getElem_map (f := treeValue) (l := c20 :: c21 :: cs2_r) (i := (f j2).val) (h := k2.isLt)
                simpa [k2] using h
              have hp11_k1 : ordLe p1.1 (treeValue c20 :: treeValue c21 :: cs2_r.map treeValue)[k1] := by
                rw [hk1_eq, ← hget1]; exact hval_le j1
              have hp12_k2 : ordLe p1.2 (treeValue c20 :: treeValue c21 :: cs2_r.map treeValue)[k2] := by
                rw [hk2_eq, ← hget2]; exact hval_le j2
              have hp11_k2 : ordLe p1.1 (treeValue c20 :: treeValue c21 :: cs2_r.map treeValue)[k2] :=
                ordLe_trans hp1.1 hp12_k2
              constructor
              · exact hp2.2.2.2.2.2 p1.1 ⟨k1, k2, hk12, hp11_k1, hp11_k2⟩
              · exact ordLe_trans hp12_k2 (hp2.2.2.2.1 _ (List.getElem_mem k2.isLt))
            -- Now finish all 6 length-bucket combinations (`2, 3, ≥4` × `2, 3, ≥4` with `len1 ≤ len2`).
            cases cs1_r with
            | nil =>
              cases cs2_r with
              | nil =>
                simp only [List.map_cons, List.map_nil, treeValue.evalChildren]
                exact ordAdd_mono hp1.2.1 hp_le.2 hp_le.1
              | cons c22 cs2_r2 =>
                cases cs2_r2 with
                | nil =>
                  simp only [List.map_cons, List.map_nil, treeValue.evalChildren]
                  exact ordLe_trans (ordAdd_mono hp1.2.1 hp_le.2 hp_le.1) (ordLe_add_val3 hp2.1)
                | cons c23 cs2_r3 =>
                  simp only [List.map_cons, treeValue.evalChildren]
                  exact ordLe_trans (ordLe_trans (ordAdd_mono hp1.2.1 hp_le.2 hp_le.1)
                    (ordLe_add_val3 hp2.1)) (val3_le_phi_swap hp2.1)
            | cons c12 cs1_r2 =>
              cases cs1_r2 with
              | nil =>
                cases cs2_r with
                | nil => simp at hlen_le
                | cons c22 cs2_r2 =>
                  cases cs2_r2 with
                  | nil =>
                    simp only [List.map_cons, List.map_nil, treeValue.evalChildren]
                    exact val3_mono hp1.2.1 hp2.1 hp_le.1 hp_le.2
                  | cons c23 cs2_r3 =>
                    simp only [List.map_cons, treeValue.evalChildren]
                    exact ordLe_trans (val3_mono hp1.2.1 hp2.1 hp_le.1 hp_le.2)
                      (val3_le_phi_swap hp2.1)
              | cons c13 cs1_r3 =>
                cases cs2_r with
                | nil => simp at hlen_le
                | cons c22 cs2_r2 =>
                  cases cs2_r2 with
                  | nil => simp at hlen_le
                  | cons c23 cs2_r3 =>
                    simp only [List.map_cons, treeValue.evalChildren]
                    exact phi_mono hp_le.2 hp_le.1
termination_by t.size

/-- Split a multi-term ordinal `cons i a (cons j b r)` into `(init, last)`. -/
def splitLast (i a j b : Ord) : Ord → Ord × Ord
  | .zero => (.cons i a .zero, .cons j b .zero)
  | .cons k c r =>
    let p := splitLast j b k c r
    (.cons i a p.1, p.2)

private theorem splitLast_props (i a j b r : Ord) :
    let p := splitLast i a j b r
    ordWeight p.1 < ordWeight (.cons i a (.cons j b r)) ∧
    ordWeight p.2 < ordWeight (.cons i a (.cons j b r)) ∧
    (∃ j0 b0, p.2 = .cons j0 b0 .zero) ∧
    (∃ r1, p.1 = .cons i a r1) ∧
    (IsNormal (.cons i a (.cons j b r)) →
      IsNormal p.1 ∧ IsNormal p.2 ∧
      ordLe p.2 p.1 ∧ ordAdd p.1 p.2 = .cons i a (.cons j b r)) := by
  match r with
  | .zero =>
    refine ⟨by simp [splitLast, ordWeight]; have := ordWeight_pos j; have := ordWeight_pos b; omega,
            by simp [splitLast, ordWeight]; have := ordWeight_pos i; have := ordWeight_pos a; omega,
            ⟨j, b, rfl⟩, ⟨.zero, rfl⟩, ?_⟩
    intro hN
    have hle : ordLe (.cons j b .zero) (.cons i a .zero) := hN.2.2.2.2
    have hnotlt : ¬ ordCmp (.cons i a .zero) (.cons j b .zero) = .lt :=
      ordLe_iff_not_lt.mp hle
    have hne : (ordCmp (.cons i a .zero) (.cons j b .zero) == .lt) = false := beq_false_of_ne hnotlt
    refine ⟨⟨hN.1, hN.2.1, trivial, hN.2.2.2.1, trivial⟩, hN.2.2.1, hle, ?_⟩
    simp [splitLast, ordAdd, ordAddAux, hne]
  | .cons k c r' =>
    have ih := splitLast_props j b k c r'
    let p := splitLast j b k c r'
    rcases ih.2.2.1 with ⟨j0, b0, hp2_eq⟩
    rcases ih.2.2.2.1 with ⟨r1, hp1_eq⟩
    have ih1 := ih.1
    have ih2 := ih.2.1
    refine ⟨by simp only [splitLast, ordWeight] at ih1 ⊢; omega,
            by simp only [splitLast, ordWeight] at ih2 ⊢; have := ordWeight_pos i; have := ordWeight_pos a; omega,
            ⟨j0, b0, hp2_eq⟩, ⟨p.1, rfl⟩, ?_⟩
    intro hN
    have ihN := ih.2.2.2.2 hN.2.2.1
    have hle_ji : ordLe (.cons j b .zero) (.cons i a .zero) := hN.2.2.2.2
    have hle_last_head : ordLe (.cons j0 b0 .zero) (.cons i a .zero) := by
      have hle_j : ordLe (.cons j0 b0 .zero) (.cons j b .zero) := by
        have h1 : ordLe (.cons j0 b0 .zero) (.cons j b r1) := by
          rw [← hp2_eq, ← hp1_eq]; exact ihN.2.2.1
        cases hcmp : ordCmp (.cons j0 b0 .zero) (.cons j b .zero) with
        | lt => exact ordLe_of_lt hcmp
        | eq => rw [(ordCmp_eq_iff _ _).mp hcmp]; exact ordLe_refl _
        | gt =>
          have hgt : ordLt (.cons j b .zero) (.cons j0 b0 .zero) := by
            unfold ordLt; rw [ordCmp_swap (.cons j0 b0 .zero), hcmp]; rfl
          exact False.elim (ordLe_iff_not_lt.mp h1 (ordLt_of_head_lt hgt))
      exact ordLe_trans hle_j hle_ji
    have hnotlt : ¬ ordCmp (.cons i a .zero) (.cons j0 b0 .zero) = .lt :=
      ordLe_iff_not_lt.mp hle_last_head
    have hne : (ordCmp (.cons i a .zero) (.cons j0 b0 .zero) == .lt) = false := beq_false_of_ne hnotlt
    refine ⟨⟨hN.1, hN.2.1, ihN.1, hN.2.2.2.1, by rw [hp1_eq]; exact hle_ji⟩,
            ihN.2.1,
            ordLe_trans (by simp only [splitLast]; rw [hp2_eq]; exact hle_last_head) (ordLe_head_cons i a p.1), ?_⟩
    simp only [splitLast]
    have hadd_p := ihN.2.2.2
    rw [hp2_eq] at hadd_p ⊢
    simp only [ordAdd, ordAddAux, hne, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (Ord.cons i a) hadd_p

/-- Unlabelled leaf (`LTree 1`). -/
def leaf1 : LTree 1 := .node ⟨0, by omega⟩ []

/-- Exact Gallier ordinal-to-unlabelled-tree encoding (`tree3-gamma0-tree-reflection.py :: encode`). -/
def ordToTree (α : Ord) : LTree 1 :=
  match α with
  | .zero => leaf1
  | .cons i a .zero =>
    if ordCmp i a == .gt then
      .node ⟨0, by omega⟩ [ordToTree i, ordToTree a, leaf1, leaf1]
    else
      .node ⟨0, by omega⟩ [ordToTree i, ordToTree a, leaf1]
  | .cons i a (.cons j b r) =>
    let p := splitLast i a j b r
    .node ⟨0, by omega⟩ [ordToTree p.1, ordToTree p.2]
termination_by ordWeight α
decreasing_by
  all_goals try (have hp := splitLast_props i a j b r; exact hp.1)
  all_goals try (have hp := splitLast_props i a j b r; exact hp.2.1)
  all_goals simp only [ordWeight]
  all_goals (have := ordWeight_pos i; have := ordWeight_pos a; omega)

/-- Exact Gallier section property: `treeValue (ordToTree α) = α` for every normal `α < Γ₀`. -/
theorem treeValue_ordToTree (α : Ord) (hN : IsNormal α) :
    treeValue (ordToTree α) = α := by
  match α with
  | .zero => rw [ordToTree]; rfl
  | .cons i a .zero =>
    have hi : treeValue (ordToTree i) = i := treeValue_ordToTree i hN.1
    have ha : treeValue (ordToTree a) = a := treeValue_ordToTree a hN.2.1
    have hleaf : treeValue leaf1 = .zero := rfl
    have hphi_eq : phi i a = .cons i a .zero := by
      unfold phi
      cases a with
      | zero => rfl
      | cons j b rest =>
        cases rest with
        | zero =>
          have hnotlt : ¬ ordLt i j := hN.2.2.2.1 j b rfl
          have hne : (ordCmp i j == .lt) = false := beq_false_of_ne hnotlt
          simp [hne]
        | cons _ _ _ => rfl
    rw [ordToTree]
    by_cases hgt : ordCmp i a = .gt
    · simp only [hgt, beq_self_eq_true, ↓reduceIte, treeValue, treeValue.treeValueList, hi, ha,
        hleaf, treeValue.evalChildren]
      have hiaf : (ordCmp i a == .lt) = false := by rw [hgt]; rfl
      have htop : topTwo i a [.zero, .zero] = (a, i) := by
        unfold topTwo
        simp only [hiaf, Bool.false_eq_true, ↓reduceIte, topTwoAcc]
        have hi0 : (ordCmp i .zero == .lt) = false := by cases i <;> simp [ordCmp]
        have ha0 : (ordCmp a .zero == .lt) = false := by cases a <;> simp [ordCmp]
        simp [hi0, ha0]
      rw [htop, hphi_eq]
    · have hgtf : (ordCmp i a == .gt) = false := beq_false_of_ne hgt
      simp only [hgtf, Bool.false_eq_true, ↓reduceIte, treeValue, treeValue.treeValueList, hi, ha,
        hleaf, treeValue.evalChildren]
      have htop : topTwo i a [.zero] = (i, a) := by
        unfold topTwo
        cases hia : ordCmp i a with
        | lt =>
          simp only [beq_self_eq_true, ↓reduceIte, topTwoAcc]
          have ha0 : (ordCmp a .zero == .lt) = false := by cases a <;> simp [ordCmp]
          have hi0 : (ordCmp i .zero == .lt) = false := by cases i <;> simp [ordCmp]
          simp [ha0, hi0]
        | eq =>
          have hieq : i = a := (ordCmp_eq_iff i a).mp hia
          subst hieq
          simp only [topTwoAcc]
          have hi0 : (ordCmp i .zero == .lt) = false := by cases i <;> simp [ordCmp]
          simp [hi0]
        | gt => exact False.elim (hgt hia)
      rw [htop]
      unfold val3
      rw [hphi_eq]
      have hne : (Ord.cons i a .zero == a) = false := by
        apply beq_false_of_ne
        intro heq
        have hlt := ordLt_arg_cons i a
        rw [heq] at hlt
        exact ordLt_irrefl _ hlt
      simp [hne]
  | .cons i a (.cons j b r) =>
    have hp := splitLast_props i a j b r
    have hpN := hp.2.2.2.2 hN
    have h1 : treeValue (ordToTree (splitLast i a j b r).1) = (splitLast i a j b r).1 :=
      treeValue_ordToTree (splitLast i a j b r).1 hpN.1
    have h2 : treeValue (ordToTree (splitLast i a j b r).2) = (splitLast i a j b r).2 :=
      treeValue_ordToTree (splitLast i a j b r).2 hpN.2.1
    rw [ordToTree]
    simp only [treeValue, treeValue.treeValueList, h1, h2, treeValue.evalChildren]
    have hnotlt : ¬ ordCmp (splitLast i a j b r).1 (splitLast i a j b r).2 = .lt :=
      ordLe_iff_not_lt.mp hpN.2.2.1
    have hne : (ordCmp (splitLast i a j b r).1 (splitLast i a j b r).2 == .lt) = false :=
      beq_false_of_ne hnotlt
    simp only [topTwo, hne, Bool.false_eq_true, ↓reduceIte, topTwoAcc]
    exact hpN.2.2.2
termination_by ordWeight α
decreasing_by
  all_goals try (have hp := splitLast_props i a j b r; exact hp.1)
  all_goals try (have hp := splitLast_props i a j b r; exact hp.2.1)
  all_goals simp only [ordWeight]
  all_goals (have := ordWeight_pos i; have := ordWeight_pos a; omega)

/-- **GALLIER STRICT ORDER-REFLECTION THEOREM (1991):**
    For any two normal Veblen ordinals `α, β < Γ₀`, if `ordToTree α` embeds inf-preservingly
    into `ordToTree β`, then `α ≤ β` (equivalently `¬ ordLt β α`). -/
theorem gallier_order_reflection {α β : Ord} (hα : IsNormal α) (hβ : IsNormal β)
    (hemb : Embed (ordToTree α) (ordToTree β)) : ¬ ordLt β α := by
  have hle : ordLe (treeValue (ordToTree α)) (treeValue (ordToTree β)) := treeValue_mono hemb
  rw [treeValue_ordToTree α hα, treeValue_ordToTree β hβ] at hle
  exact ordLe_iff_not_lt.mp hle

/-- Any strictly decreasing sequence of normal ordinals `α₀ > α₁ > ... > α_{m-1}` maps via
    `ordToTree` to a bad sequence of finite unlabelled trees `LTree 1`. -/
theorem strict_descent_yields_bad_tree_seq (m : Nat) (α : Nat → Ord)
    (hnorm : ∀ i < m, IsNormal (α i))
    (hdec : ∀ i, i + 1 < m → ordLt (α (i + 1)) (α i)) :
    ∀ (i j : Nat) (_hi : i < m) (_hj : j < m), i < j →
      ¬ Embed (ordToTree (α i)) (ordToTree (α j)) := by
  have hlt_all : ∀ i j, i < j → j < m → ordLt (α j) (α i) := by
    intro i j hij hjm
    induction hij with
    | refl => exact hdec i hjm
    | @step k _ ih => exact ordLt_trans (hdec k hjm) (ih (by omega))
  intro i j hi hj hij hemb
  exact gallier_order_reflection (hnorm i hi) (hnorm j hj) hemb (hlt_all i j hij hj)

/-! ## Part 2: Section 3.1–3.2 Exact Gallier Sizes, Initial Ordinal, Cubic `D(s)` & `H₁/H₂` Bounds -/

/-- Exact Gallier binary syntax-node count `N(α)` and padding-leaf count `pad(α)`
    (`tree3-gamma0-tree-reflection.py :: sizes`). -/
def gallierN (α : Ord) : Nat :=
  match α with
  | .zero => 1
  | .cons i a .zero => 1 + gallierN i + gallierN a
  | .cons i a (.cons j b r) =>
    let p := splitLast i a j b r
    1 + gallierN p.1 + gallierN p.2
termination_by ordWeight α
decreasing_by
  all_goals try (have hp := splitLast_props i a j b r; exact hp.1)
  all_goals try (have hp := splitLast_props i a j b r; exact hp.2.1)
  all_goals simp only [ordWeight]
  all_goals (have := ordWeight_pos i; have := ordWeight_pos a; omega)

def gallierPad (α : Ord) : Nat :=
  match α with
  | .zero => 0
  | .cons i a .zero =>
    (if ordCmp i a == .gt then 2 else 1) + gallierPad i + gallierPad a
  | .cons i a (.cons j b r) =>
    let p := splitLast i a j b r
    gallierPad p.1 + gallierPad p.2
termination_by ordWeight α
decreasing_by
  all_goals try (have hp := splitLast_props i a j b r; exact hp.1)
  all_goals try (have hp := splitLast_props i a j b r; exact hp.2.1)
  all_goals simp only [ordWeight]
  all_goals (have := ordWeight_pos i; have := ordWeight_pos a; omega)

theorem gallierN_pos (α : Ord) : 1 ≤ gallierN α := by
  cases α with
  | zero => rw [gallierN]; omega
  | cons i a r =>
    cases r with
    | zero => rw [gallierN]; omega
    | cons j b r' => rw [gallierN]; omega

/-- Exact vertex-count identity `V(α) = (ordToTree α).size = N(α) + pad(α)`. -/
theorem ordToTree_size_eq (α : Ord) : (ordToTree α).size = gallierN α + gallierPad α := by
  match α with
  | .zero => rw [ordToTree, gallierN, gallierPad]; rfl
  | .cons i a .zero =>
    have hi := ordToTree_size_eq i
    have ha := ordToTree_size_eq a
    rw [ordToTree, gallierN, gallierPad]
    cases hgt : (ordCmp i a == .gt) <;> simp [LTree.size, LTree.size.sizeList, leaf1] <;> omega
  | .cons i a (.cons j b r) =>
    have h1 := ordToTree_size_eq (splitLast i a j b r).1
    have h2 := ordToTree_size_eq (splitLast i a j b r).2
    rw [ordToTree, gallierN, gallierPad]
    simp only [LTree.size, LTree.size.sizeList]
    omega
termination_by ordWeight α
decreasing_by
  all_goals try (have hp := splitLast_props i a j b r; exact hp.1)
  all_goals try (have hp := splitLast_props i a j b r; exact hp.2.1)
  all_goals simp only [ordWeight]
  all_goals (have := ordWeight_pos i; have := ordWeight_pos a; omega)

/-- **Manuscript Lemma 3.2(4):** `V(α) ≤ 2 * N(α) - 1` for every ordinal `α`. -/
theorem ordToTree_size_le (α : Ord) : (ordToTree α).size ≤ 2 * gallierN α - 1 := by
  match α with
  | .zero => rw [ordToTree, gallierN]; decide
  | .cons i a .zero =>
    have hi := ordToTree_size_le i
    have ha := ordToTree_size_le a
    have hni := gallierN_pos i
    have hna := gallierN_pos a
    rw [ordToTree, gallierN]
    cases hgt : (ordCmp i a == .gt) <;> simp [LTree.size, LTree.size.sizeList, leaf1] <;> omega
  | .cons i a (.cons j b r) =>
    have h1 := ordToTree_size_le (splitLast i a j b r).1
    have h2 := ordToTree_size_le (splitLast i a j b r).2
    have hn1 := gallierN_pos (splitLast i a j b r).1
    have hn2 := gallierN_pos (splitLast i a j b r).2
    rw [ordToTree, gallierN]
    simp only [LTree.size, LTree.size.sizeList]
    omega
termination_by ordWeight α
decreasing_by
  all_goals try (have hp := splitLast_props i a j b r; exact hp.1)
  all_goals try (have hp := splitLast_props i a j b r; exact hp.2.1)
  all_goals simp only [ordWeight]
  all_goals (have := ordWeight_pos i; have := ordWeight_pos a; omega)

/-- Closed-form sum formula for `gallierN` on a nonempty principal list. -/
def gallierSumN : Ord → Nat
  | .zero => 0
  | .cons i a .zero => 1 + gallierN i + gallierN a
  | .cons i a (.cons j b r) => 1 + (1 + gallierN i + gallierN a) + gallierSumN (.cons j b r)

theorem gallierN_eq_sumN (α : Ord) (h : α ≠ .zero) : gallierN α = gallierSumN α := by
  match α with
  | .zero => exact False.elim (h rfl)
  | .cons i a .zero => rw [gallierN, gallierSumN]
  | .cons i a (.cons j b r) =>
    have haux : ∀ (x y j0 b0 z : Ord),
        let p := splitLast x y j0 b0 z
        gallierSumN (.cons x y (.cons j0 b0 z)) = 1 + gallierSumN p.1 + gallierSumN p.2 := by
      intro x y j0 b0 z
      induction z generalizing x y j0 b0 with
      | zero => simp [splitLast, gallierSumN]
      | cons k0 c0 r0 _ _ ih =>
        have h1 := ih j0 b0 k0 c0
        have hp_cons := (splitLast_props j0 b0 k0 c0 r0).2.2.2.1
        rcases hp_cons with ⟨r1, heq⟩
        simp only [splitLast] at h1 ⊢
        rw [heq] at h1 ⊢
        simp only [gallierSumN] at h1 ⊢
        omega
    have hp := splitLast_props i a j b r
    let p := splitLast i a j b r
    have hp1_ne : p.1 ≠ .zero := by
      rcases hp.2.2.2.1 with ⟨r1, h1⟩; rw [h1]; intro hc; cases hc
    have hp2_ne : p.2 ≠ .zero := by
      rcases hp.2.2.1 with ⟨j0, b0, h2⟩; rw [h2]; intro hc; cases hc
    have h1 := gallierN_eq_sumN p.1 hp1_ne
    have h2 := gallierN_eq_sumN p.2 hp2_ne
    rw [gallierN, h1, h2]
    exact (haux i a j b r).symm
termination_by ordWeight α
decreasing_by
  all_goals try (have hp := splitLast_props i a j b r; exact hp.1)
  all_goals try (have hp := splitLast_props i a j b r; exact hp.2.1)

/-- Standard ordinal constructors: `ordOne`, `ordNat`, `ordOmega`, `omegaPow`, `omegaPowMul`, `ordEps`. -/
def ordOne : Ord := .cons .zero .zero .zero

def ordNat : Nat → Ord
  | 0 => .zero
  | n + 1 => .cons .zero .zero (ordNat n)

def ordOmega : Ord := .cons .zero ordOne .zero

def omegaPow (α : Ord) : Ord := phi .zero α

def ordEps (α : Ord) : Ord := phi ordOne α

def repeatPrincipal (i a : Ord) : Nat → Ord
  | 0 => .zero
  | m + 1 => .cons i a (repeatPrincipal i a m)

def omegaPowMul (e m : Nat) : Ord :=
  repeatPrincipal .zero (ordNat e) m

theorem gallierN_zero : gallierN .zero = 1 := by rw [gallierN]
theorem gallierN_principal (i a : Ord) : gallierN (.cons i a .zero) = 1 + gallierN i + gallierN a := by rw [gallierN]
theorem gallierN_one : gallierN ordOne = 3 := by unfold ordOne; rw [gallierN_principal, gallierN_zero]
theorem gallierN_omega : gallierN ordOmega = 5 := by unfold ordOmega; rw [gallierN_principal, gallierN_zero, gallierN_one]

theorem gallierN_repeatPrincipal (i a : Ord) (m : Nat) (hm : 1 ≤ m) :
    gallierN (repeatPrincipal i a m) = m * (2 + gallierN i + gallierN a) - 1 := by
  have hsum : ∀ k, 1 ≤ k → gallierSumN (repeatPrincipal i a k) = k * (2 + gallierN i + gallierN a) - 1 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        simp only [repeatPrincipal, gallierSumN]
        omega
      | succ k' =>
        have hk' := ih (by omega)
        simp only [repeatPrincipal, gallierSumN] at hk' ⊢
        have hpos : 1 ≤ (k' + 1) * (2 + gallierN i + gallierN a) := by
          have := gallierN_pos i; have := gallierN_pos a
          have : 1 * 4 ≤ (k' + 1) * (2 + gallierN i + gallierN a) := Nat.mul_le_mul (by omega) (by omega)
          omega
        rw [Nat.add_mul, Nat.one_mul]
        omega
  have hne : repeatPrincipal i a m ≠ .zero := by
    cases m with | zero => omega | succ _ => intro h; cases h
  rw [gallierN_eq_sumN _ hne]
  exact hsum m hm

/-- **Manuscript Lemma 3.2(1):** `N(n) = 4*n - 1` for `n ≥ 1`, and `N(ω^e * m) = (4*e + 2)*m - 1`. -/
theorem gallierN_ordNat (n : Nat) (hn : 1 ≤ n) : gallierN (ordNat n) = 4 * n - 1 := by
  have heq : ∀ m, ordNat m = repeatPrincipal .zero .zero m := by
    intro m
    induction m with | zero => rfl | succ k ih => simp [ordNat, repeatPrincipal, ih]
  rw [heq n, gallierN_repeatPrincipal .zero .zero n hn, gallierN_zero]
  rw [Nat.mul_comm]

theorem gallierN_omegaPowMul (e m : Nat) (he : 1 ≤ e) (hm : 1 ≤ m) :
    gallierN (omegaPowMul e m) = (4 * e + 2) * m - 1 := by
  unfold omegaPowMul
  rw [gallierN_repeatPrincipal .zero (ordNat e) m hm, gallierN_ordNat e he, gallierN_zero]
  have : 2 + 1 + (4 * e - 1) = 4 * e + 2 := by omega
  rw [this, Nat.mul_comm]

/-- **Manuscript Lemma 3.2(2):** `N(α # β) ≤ N(α) + N(β) + 1`. -/
theorem gallierN_nsum_le (α β : Ord) : gallierN (ordNSum α β) ≤ gallierN α + gallierN β + 1 := by
  have hsum : ∀ x y : Ord, x ≠ .zero → y ≠ .zero →
      gallierSumN (ordNSum x y) = gallierSumN x + gallierSumN y + 1 := by
    intro x
    induction x with
    | zero => intro _ hx; exact False.elim (hx rfl)
    | cons i a r1 _ _ ih1 =>
      intro y _ hy
      induction y with
      | zero => exact False.elim (hy rfl)
      | cons j b r2 _ _ ih2 =>
        unfold ordNSum
        by_cases hlt : ordCmp (.cons i a .zero) (.cons j b .zero) = .lt
        · simp only [hlt, beq_self_eq_true, ↓reduceIte]
          cases r2 with
          | zero =>
            simp only [ordNSum, gallierSumN]; omega
          | cons j2 b2 r2' =>
            have hne : ordNSum (.cons i a r1) (.cons j2 b2 r2') ≠ .zero := by
              unfold ordNSum; split <;> (intro h; cases h)
            have hstep := ih2 (fun h => by cases h)
            have hcons : ∀ u v w, w ≠ .zero →
                gallierSumN (.cons u v w) = 1 + (1 + gallierN u + gallierN v) + gallierSumN w := by
              intro u v w hw; cases w with | zero => exact False.elim (hw rfl) | cons _ _ _ => rfl
            rw [hcons j b _ hne, hstep, hcons j b (.cons j2 b2 r2') (fun h => by cases h)]
            omega
        · have hne_lt : (ordCmp (.cons i a .zero) (.cons j b .zero) == .lt) = false := beq_false_of_ne hlt
          simp only [hne_lt, Bool.false_eq_true, ↓reduceIte]
          cases r1 with
          | zero =>
            simp only [ordNSum, gallierSumN]; omega
          | cons i2 a2 r1' =>
            have hne : ordNSum (.cons i2 a2 r1') (.cons j b r2) ≠ .zero := by
              unfold ordNSum; split <;> (intro h; cases h)
            have hstep := ih1 (.cons j b r2) (fun h => by cases h) (fun h => by cases h)
            have hcons : ∀ u v w, w ≠ .zero →
                gallierSumN (.cons u v w) = 1 + (1 + gallierN u + gallierN v) + gallierSumN w := by
              intro u v w hw; cases w with | zero => exact False.elim (hw rfl) | cons _ _ _ => rfl
            rw [hcons i a _ hne, hstep, hcons i a (.cons i2 a2 r1') (fun h => by cases h)]
            omega
  cases α with
  | zero => simp [ordNSum]; omega
  | cons i a r1 =>
    cases β with
    | zero => simp [ordNSum]; omega
    | cons j b r2 =>
      have hne : ordNSum (.cons i a r1) (.cons j b r2) ≠ .zero := by
        unfold ordNSum; split <;> (intro h; cases h)
      rw [gallierN_eq_sumN _ hne, gallierN_eq_sumN _ (fun h => by cases h), gallierN_eq_sumN _ (fun h => by cases h)]
      rw [hsum _ _ (fun h => by cases h) (fun h => by cases h)]
      exact Nat.le_refl _

/-- **Manuscript Lemma 3.2(3):** `N(ω^α) ≤ N(α) + 2`, `N(ε_α) ≤ N(α) + 4`,
    and `N(max(α, β) # 1) ≤ max(N(α), N(β)) + 4`. -/
theorem gallierN_omegaPow_le (α : Ord) : gallierN (omegaPow α) ≤ gallierN α + 2 := by
  unfold omegaPow phi
  cases α with
  | zero => rw [gallierN_principal, gallierN_zero]; omega
  | cons j b r =>
    cases r with
    | zero =>
      by_cases hlt : ordCmp .zero j = .lt
      · simp [hlt]
      · have hne : (ordCmp .zero j == .lt) = false := beq_false_of_ne hlt
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [gallierN_principal, gallierN_zero]; omega
    | cons _ _ _ =>
      rw [gallierN_principal, gallierN_zero]; omega

theorem gallierN_ordEps_le (α : Ord) : gallierN (ordEps α) ≤ gallierN α + 4 := by
  unfold ordEps phi
  cases α with
  | zero => rw [gallierN_principal, gallierN_one, gallierN_zero]; omega
  | cons j b r =>
    cases r with
    | zero =>
      by_cases hlt : ordCmp ordOne j = .lt
      · simp [hlt]
      · have hne : (ordCmp ordOne j == .lt) = false := beq_false_of_ne hlt
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [gallierN_principal, gallierN_one]; omega
    | cons _ _ _ =>
      rw [gallierN_principal, gallierN_one]; omega

theorem gallierN_max_nsum_one_le (α β : Ord) :
    gallierN (ordNSum (ordMax α β) ordOne) ≤ max (gallierN α) (gallierN β) + 4 := by
  have h1 := gallierN_nsum_le (ordMax α β) ordOne
  rw [gallierN_one] at h1
  unfold ordMax at h1 ⊢
  cases h : (ordCmp α β == .lt) <;> simp [h] at h1 ⊢ <;> omega

theorem gallierN_ordAdd_omega_le (α : Ord) : gallierN (ordAdd ordOmega α) ≤ gallierN α + 6 := by
  cases α with
  | zero => simp [ordAdd, gallierN_omega, gallierN_zero]
  | cons j b r =>
    unfold ordAdd ordOmega ordAddAux
    by_cases hlt : ordCmp (.cons .zero ordOne .zero) (.cons j b .zero) = .lt
    · simp [hlt]
    · have hne : (ordCmp (.cons .zero ordOne .zero) (.cons j b .zero) == .lt) = false := beq_false_of_ne hlt
      simp only [hne, Bool.false_eq_true, ↓reduceIte, ordAddAux]
      rw [gallierN_eq_sumN _ (fun h => by cases h), gallierN_eq_sumN (.cons j b r) (fun h => by cases h)]
      simp only [gallierSumN]
      rw [gallierN_zero, gallierN_one]
      omega

/-- Exact shifted initial ordinal `α_init = ε_{exp_ω^d(ω^{b+1}(h+2))}` (Proposition 3.3). -/
def expOmegaIter : Nat → Ord → Ord
  | 0, α => α
  | d + 1, α => .cons .zero (expOmegaIter d α) .zero

def alphaInit (b h d : Nat) : Ord :=
  .cons ordOne (expOmegaIter d (omegaPowMul (b + 1) (h + 2))) .zero

/-- **Manuscript Proposition 3.3(2):** Exact Gallier syntax-node identity
    `N(α_init) = (h + 2) * (4 * b + 6) - 1 + 2 * d + 4`. -/
theorem gallierN_alphaInit (b h d : Nat) :
    gallierN (alphaInit b h d) = (h + 2) * (4 * b + 6) - 1 + 2 * d + 4 := by
  have hexp : ∀ k (α : Ord), gallierN (expOmegaIter k α) = gallierN α + 2 * k := by
    intro k α
    induction k with
    | zero => simp [expOmegaIter]
    | succ k ih =>
      simp only [expOmegaIter]
      rw [gallierN_principal, gallierN_zero, ih]
      omega
  unfold alphaInit
  rw [gallierN_principal, gallierN_one, hexp d, gallierN_omegaPowMul (b + 1) (h + 2) (by omega) (by omega)]
  have hm : (4 * (b + 1) + 2) * (h + 2) = (h + 2) * (4 * b + 6) := by
    rw [Nat.mul_comm]
    exact congrArg ((h + 2) * ·) (by omega)
  rw [hm]
  omega

/-- **Manuscript Proposition 3.3(2):** Exact quadratic initial tree vertex bound
    `V(α_init) ≤ 8 * L^2 + 32 * L + 29` for `b, h, d ≤ L`. -/
theorem ordToTree_alphaInit_size_le (L b h d : Nat) (hb : b ≤ L) (hh : h ≤ L) (hd : d ≤ L) :
    (ordToTree (alphaInit b h d)).size ≤ 8 * L ^ 2 + 32 * L + 29 := by
  have h1 := ordToTree_size_le (alphaInit b h d)
  rw [gallierN_alphaInit] at h1
  exact Nat.le_trans h1 (initial_vertex_quad_bound L b h d hb hh hd)

/-- Closed-form sum formula for `gallierPad` on a nonempty principal list. -/
private def gallierSumPad : Ord → Nat
  | .zero => 0
  | .cons i a .zero => (if ordCmp i a == .gt then 2 else 1) + gallierPad i + gallierPad a
  | .cons i a (.cons j b r) =>
      ((if ordCmp i a == .gt then 2 else 1) + gallierPad i + gallierPad a) + gallierSumPad (.cons j b r)

private theorem gallierPad_zero : gallierPad .zero = 0 := by rw [gallierPad]
private theorem gallierPad_principal (i a : Ord) :
    gallierPad (.cons i a .zero) = (if ordCmp i a == .gt then 2 else 1) + gallierPad i + gallierPad a := by
  rw [gallierPad]

private theorem gallierPad_eq_sumPad (α : Ord) (h : α ≠ .zero) : gallierPad α = gallierSumPad α := by
  match α with
  | .zero => exact False.elim (h rfl)
  | .cons i a .zero => rw [gallierPad_principal, gallierSumPad]
  | .cons i a (.cons j b r) =>
    have haux : ∀ (x y j0 b0 z : Ord),
        let p := splitLast x y j0 b0 z
        gallierSumPad (.cons x y (.cons j0 b0 z)) = gallierSumPad p.1 + gallierSumPad p.2 := by
      intro x y j0 b0 z
      induction z generalizing x y j0 b0 with
      | zero => simp [splitLast, gallierSumPad]
      | cons k0 c0 r0 _ _ ih =>
        have h1 := ih j0 b0 k0 c0
        have hp_cons := (splitLast_props j0 b0 k0 c0 r0).2.2.2.1
        rcases hp_cons with ⟨r1, heq⟩
        simp only [splitLast] at h1 ⊢
        rw [heq] at h1 ⊢
        simp only [gallierSumPad] at h1 ⊢
        omega
    have hp := splitLast_props i a j b r
    have hp1_ne : (splitLast i a j b r).1 ≠ .zero := by
      rcases hp.2.2.2.1 with ⟨r1, h1⟩; rw [h1]; intro hc; cases hc
    have hp2_ne : (splitLast i a j b r).2 ≠ .zero := by
      rcases hp.2.2.1 with ⟨j0, b0, h2⟩; rw [h2]; intro hc; cases hc
    have h1 := gallierPad_eq_sumPad (splitLast i a j b r).1 hp1_ne
    have h2 := gallierPad_eq_sumPad (splitLast i a j b r).2 hp2_ne
    rw [gallierPad, h1, h2]
    exact (haux i a j b r).symm
termination_by ordWeight α
decreasing_by
  all_goals try (have hp := splitLast_props i a j b r; exact hp.1)
  all_goals try (have hp := splitLast_props i a j b r; exact hp.2.1)

/-- Exact padding-leaf count `pad(α_init(b, h, d)) = (h + 2) * (b + 2) + d + 2`. -/
theorem gallierPad_alphaInit (b h d : Nat) :
    gallierPad (alphaInit b h d) = (h + 2) * (b + 2) + d + 2 := by
  have hpad_one : gallierPad ordOne = 1 := by
    unfold ordOne; rw [gallierPad_principal, gallierPad_zero]; simp [ordCmp]
  have hpad_nat : ∀ n, 1 ≤ n → gallierPad (ordNat n) = n := by
    intro n hn
    have hs : ∀ k, 1 ≤ k → gallierSumPad (ordNat k) = k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp [ordNat, gallierSumPad, ordCmp, gallierPad_zero]
        | succ k' =>
          have hk' := ih (by omega)
          have hstep : ∀ x, x ≠ .zero → gallierSumPad (.cons .zero .zero x) = 1 + gallierSumPad x := by
            intro x hx
            cases x with
            | zero => exact False.elim (hx rfl)
            | cons _ _ _ => simp [gallierSumPad, ordCmp, gallierPad_zero]
          have hne_k : ordNat (k' + 1) ≠ .zero := fun hc => by cases hc
          rw [ordNat, hstep (ordNat (k' + 1)) hne_k, hk']
          omega
    have hne : ordNat n ≠ .zero := by cases n with | zero => omega | succ _ => intro hc; cases hc
    rw [gallierPad_eq_sumPad _ hne]
    exact hs n hn
  have hpad_wpm : ∀ m, 1 ≤ m → gallierPad (omegaPowMul (b + 1) m) = m * (b + 2) := by
    intro m hm
    have hcmp0 : (ordCmp .zero (ordNat (b + 1)) == .gt) = false := by simp [ordNat, ordCmp]
    have hs : ∀ k, 1 ≤ k → gallierSumPad (omegaPowMul (b + 1) k) = k * (b + 2) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          simp only [omegaPowMul, repeatPrincipal, gallierSumPad, hcmp0, Bool.false_eq_true,
            ↓reduceIte, gallierPad_zero, hpad_nat (b + 1) (by omega)]
          omega
        | succ k' =>
          have hk' := ih (by omega)
          simp only [omegaPowMul, repeatPrincipal, gallierSumPad, hcmp0, Bool.false_eq_true,
            ↓reduceIte, gallierPad_zero, hpad_nat (b + 1) (by omega)] at hk' ⊢
          rw [Nat.add_mul, Nat.one_mul]
          omega
    have hne : omegaPowMul (b + 1) m ≠ .zero := by
      cases m with | zero => omega | succ _ => intro hc; cases hc
    rw [gallierPad_eq_sumPad _ hne]
    exact hs m hm
  have hpad_exp : ∀ k (α : Ord), α ≠ .zero →
      gallierPad (expOmegaIter k α) = gallierPad α + k ∧ expOmegaIter k α ≠ .zero := by
    intro k α hα
    induction k with
    | zero => exact ⟨by simp [expOmegaIter], hα⟩
    | succ k ih =>
      simp only [expOmegaIter]
      have hcmp0 : (ordCmp .zero (expOmegaIter k α) == .gt) = false := by
        cases h : expOmegaIter k α with
        | zero => exact False.elim (ih.2 h)
        | cons _ _ _ => simp [ordCmp]
      refine ⟨?_, fun hc => by cases hc⟩
      rw [gallierPad_principal, hcmp0, gallierPad_zero, ih.1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  have hlt_one : ordCmp ordOne (expOmegaIter d (omegaPowMul (b + 1) (h + 2))) = .lt := by
    cases d with
    | zero =>
      simp only [expOmegaIter, omegaPowMul, repeatPrincipal, ordNat, ordOne]
      rw [ordCmp_cons_cons]; simp [ordCmp]
    | succ d' =>
      simp only [expOmegaIter, ordOne]
      have hne_inner : expOmegaIter d' (omegaPowMul (b + 1) (h + 2)) ≠ .zero :=
        (hpad_exp d' (omegaPowMul (b + 1) (h + 2)) (fun hc => by cases hc)).2
      cases h : expOmegaIter d' (omegaPowMul (b + 1) (h + 2)) with
      | zero => exact False.elim (hne_inner h)
      | cons _ _ _ => rw [ordCmp_cons_cons]; simp [ordCmp]
  have hne_gt : (ordCmp ordOne (expOmegaIter d (omegaPowMul (b + 1) (h + 2))) == .gt) = false := by
    rw [hlt_one]; rfl
  unfold alphaInit
  rw [gallierPad_principal, hne_gt, hpad_one,
      (hpad_exp d (omegaPowMul (b + 1) (h + 2)) (fun hc => by cases hc)).1,
      hpad_wpm (h + 2) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- **Manuscript Proposition 3.3(3):** Exact benchmark verification on `build_closed_bi_proof(2)`:
    `(b, h, d) = (1, 13, 5)` gives `N(α_init) = 163` and `V(α_init) = 215`! -/
theorem alphaInit_benchmark_1_13_5 :
    gallierN (alphaInit 1 13 5) = 163 ∧ (ordToTree (alphaInit 1 13 5)).size = 215 := by
  constructor
  · rw [gallierN_alphaInit]
  · rw [ordToTree_size_eq, gallierN_alphaInit, gallierPad_alphaInit]

/-! ### Section 3.2: Cubic `D(s)` Envelope for all 28 `H₀` Constructors & Structural `H₁/H₂` Bound -/

/-- Exact cubic `H₀` envelope `D(s) = (4s + 6)((s + 6)(s + 1) + 8) + 8s + 64` (Lemma 3.4). -/
def D_cubic (s : Nat) : Nat :=
  (4 * s + 6) * ((s + 6) * (s + 1) + 8) + 8 * s + 64

/-- All 6 ordinal classes covering all 28 `H₀` constructors in Lemma 3.4:
    1. `biStep b2 h2 k c` (`UnfoldBI`, `CounterBI`, `CounterBI_Y`, `CounterBI_lt`, `c ≤ 5`)
    2. `raw b h` (`Raw`)
    3. `rankNat r c` (`Id`, `IdStep`, `CA2`–`CA5`, `BridgeZ1`, `BridgeZ2`, `c ≤ 8`)
    4. `iaChain rP n` (`IA_Chain`, `IA_And`)
    5. `omegaPlus c` (`CA0`, `CA1`, `IA_Unpack`, `IA_U1`–`IA_U5`, `BridgeZ0`, `2 ≤ c ≤ 7`)
    6. `smallConst c` (`AxNode`, `CounterBI_ge`, `CounterBI_ge1`, `CounterBI_ge2`, `c ≤ 4`). -/
inductive H0Class : Type where
  | biStep (b2 h2 k c : Nat) : H0Class
  | raw (b h : Nat) : H0Class
  | rankNat (r c : Nat) : H0Class
  | iaChain (rP n : Nat) : H0Class
  | omegaPlus (c : Nat) : H0Class
  | smallConst (c : Nat) : H0Class

def h0ClassValid (s : Nat) : H0Class → Prop
  | .biStep b2 h2 k c => b2 + 1 ≤ s ∧ h2 + 2 ≤ s ∧ k + 1 ≤ s ∧ c ≤ 5
  | .raw b h => b + 2 ≤ s ∧ h + 2 ≤ s
  | .rankNat r c => r ≤ s ∧ c ≤ 8
  | .iaChain rP n => rP ≤ s ∧ n + 1 ≤ s
  | .omegaPlus c => 1 ≤ c ∧ c ≤ 7
  | .smallConst c => c ≤ 4

def h0ClassOrd : H0Class → Ord
  | .biStep b2 h2 k c => omegaPowMul (b2 + 1) ((h2 + 6) * (k + 1) + c)
  | .raw b h => omegaPowMul (b + 1) (h + 2)
  | .rankNat r c => ordNat (2 * r + c)
  | .iaChain rP n => ordNat (2 * rP + 3 + 2 * n)
  | .omegaPlus c => ordNSum ordOmega (ordNat c)
  | .smallConst c => ordNat c

/-- **Manuscript Lemma 3.4:** Every one of the 28 `H₀` constructors satisfies `N(h0_ord(h)) ≤ D(s)`. -/
theorem h0_ord_N_le_D (s : Nat) (hs : 2 ≤ s) (h : H0Class) (hv : h0ClassValid s h) :
    gallierN (h0ClassOrd h) ≤ D_cubic s := by
  unfold D_cubic
  cases h with
  | biStep b2 h2 k c =>
    rcases hv with ⟨hb, hh, hk, hc⟩
    simp only [h0ClassOrd]
    have hm_pos : 1 ≤ (h2 + 6) * (k + 1) + c := by
      have : 6 * 1 ≤ (h2 + 6) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    rw [gallierN_omegaPowMul (b2 + 1) _ (by omega) hm_pos]
    have h1 : 4 * (b2 + 1) + 2 ≤ 4 * s + 6 := by omega
    have h2 : (h2 + 6) * (k + 1) + c ≤ (s + 6) * (s + 1) + 8 := by
      have hm := Nat.mul_le_mul (by omega : h2 + 6 ≤ s + 6) (by omega : k + 1 ≤ s + 1)
      omega
    have hprod := Nat.mul_le_mul h1 h2
    omega
  | raw b hraw =>
    rcases hv with ⟨hb, hh⟩
    simp only [h0ClassOrd]
    rw [gallierN_omegaPowMul (b + 1) (hraw + 2) (by omega) (by omega)]
    have h1 : 4 * (b + 1) + 2 ≤ 4 * s + 6 := by omega
    have h2 : hraw + 2 ≤ (s + 6) * (s + 1) + 8 := by
      have : s + 6 ≤ (s + 6) * (s + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hprod := Nat.mul_le_mul h1 h2
    omega
  | rankNat r c =>
    rcases hv with ⟨hr, hc⟩
    simp only [h0ClassOrd]
    cases hrc : 2 * r + c with
    | zero => simp [ordNat, gallierN]
    | succ k =>
      rw [gallierN_ordNat (k + 1) (by omega)]
      omega
  | iaChain rP n =>
    rcases hv with ⟨hrP, hn⟩
    simp only [h0ClassOrd]
    rw [gallierN_ordNat (2 * rP + 3 + 2 * n) (by omega)]
    have hbase : 8 * s ≤ (4 * s + 6) * ((s + 6) * (s + 1) + 8) := by
      have h8 : 2 * (4 * s + 6) ≤ (4 * s + 6) * ((s + 6) * (s + 1) + 8) := by
        rw [Nat.mul_comm 2]
        exact Nat.mul_le_mul_left (4 * s + 6) (by omega)
      omega
    omega
  | omegaPlus c =>
    rcases hv with ⟨hc1, hc7⟩
    simp only [h0ClassOrd]
    have h1 := gallierN_nsum_le ordOmega (ordNat c)
    rw [gallierN_omega, gallierN_ordNat c hc1] at h1
    omega
  | smallConst c =>
    simp only [h0ClassValid] at hv
    simp only [h0ClassOrd]
    cases c with
    | zero => simp [ordNat, gallierN_zero]
    | succ k =>
      rw [gallierN_ordNat (k + 1) (by omega)]
      omega

/-- Structural `H₁/H₂` descriptor tree (`H0, I1, R1, E1, F, Cut2, I2, R2, E2`) of Proposition 3.5. -/
inductive H12Desc : Type where
  | h0 (c : H0Class) : H12Desc
  | i1 (sub : H12Desc) : H12Desc
  | i2 (sub : H12Desc) : H12Desc
  | e1 (sub : H12Desc) : H12Desc
  | e2 (sub : H12Desc) : H12Desc
  | fWrap (sub : H12Desc) : H12Desc
  | r1 (left right : H12Desc) : H12Desc
  | r2 (left right : H12Desc) : H12Desc
  | cut2 (left right : H12Desc) : H12Desc

def h12Nodes : H12Desc → Nat
  | .h0 _ => 1
  | .i1 t | .i2 t | .e1 t | .e2 t | .fWrap t => 1 + h12Nodes t
  | .r1 l r | .r2 l r | .cut2 l r => 1 + h12Nodes l + h12Nodes r

def h12Valid (s : Nat) : H12Desc → Prop
  | .h0 c => h0ClassValid s c
  | .i1 t | .i2 t | .e1 t | .e2 t | .fWrap t => h12Valid s t
  | .r1 l r | .r2 l r | .cut2 l r => h12Valid s l ∧ h12Valid s r

def h12Ord : H12Desc → Ord
  | .h0 c => h0ClassOrd c
  | .i1 t | .i2 t => h12Ord t
  | .e1 t | .e2 t => omegaPow (h12Ord t)
  | .fWrap t => ordEps (h12Ord t)
  | .r1 l r | .r2 l r => ordNSum (h12Ord l) (h12Ord r)
  | .cut2 l r => ordNSum (ordMax (h12Ord l) (h12Ord r)) ordOne

theorem h12Nodes_pos (t : H12Desc) : 1 ≤ h12Nodes t := by
  cases t <;> simp [h12Nodes] <;> omega

/-- **Manuscript Proposition 3.5 (Part 1):** `N(o(t)) ≤ (D(s) + 4) * k(t) - 4`. -/
theorem h12_ord_N_le (s : Nat) (hs : 2 ≤ s) (t : H12Desc) (hv : h12Valid s t) :
    gallierN (h12Ord t) ≤ (D_cubic s + 4) * h12Nodes t - 4 := by
  induction t with
  | h0 c =>
    simp only [h12Ord, h12Nodes, Nat.mul_one]
    have := h0_ord_N_le_D s hs c hv
    omega
  | i1 t ih | i2 t ih =>
    have h1 := ih hv
    simp only [h12Ord, h12Nodes]
    rw [Nat.mul_add, Nat.mul_one]
    have hpos : 4 ≤ (D_cubic s + 4) * h12Nodes t := by
      have := h12Nodes_pos t
      have : 4 * 1 ≤ (D_cubic s + 4) * h12Nodes t := Nat.mul_le_mul (by omega) this
      omega
    omega
  | e1 t ih | e2 t ih =>
    have h1 := ih hv
    have h2 := gallierN_omegaPow_le (h12Ord t)
    simp only [h12Ord, h12Nodes]
    rw [Nat.mul_add, Nat.mul_one]
    have hpos : 4 ≤ (D_cubic s + 4) * h12Nodes t := by
      have : 4 * 1 ≤ (D_cubic s + 4) * h12Nodes t := Nat.mul_le_mul (by omega) (h12Nodes_pos t)
      omega
    omega
  | fWrap t ih =>
    have h1 := ih hv
    have h2 := gallierN_ordEps_le (h12Ord t)
    simp only [h12Ord, h12Nodes]
    rw [Nat.mul_add, Nat.mul_one]
    have hpos : 4 ≤ (D_cubic s + 4) * h12Nodes t := by
      have : 4 * 1 ≤ (D_cubic s + 4) * h12Nodes t := Nat.mul_le_mul (by omega) (h12Nodes_pos t)
      omega
    omega
  | r1 l r ihl ihr | r2 l r ihl ihr =>
    have h1 := ihl hv.1
    have h2 := ihr hv.2
    have h3 := gallierN_nsum_le (h12Ord l) (h12Ord r)
    simp only [h12Ord, h12Nodes]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hpl : 4 ≤ (D_cubic s + 4) * h12Nodes l := by
      have : 4 * 1 ≤ (D_cubic s + 4) * h12Nodes l := Nat.mul_le_mul (by omega) (h12Nodes_pos l)
      omega
    have hpr : 4 ≤ (D_cubic s + 4) * h12Nodes r := by
      have : 4 * 1 ≤ (D_cubic s + 4) * h12Nodes r := Nat.mul_le_mul (by omega) (h12Nodes_pos r)
      omega
    omega
  | cut2 l r ihl ihr =>
    have h1 := ihl hv.1
    have h2 := ihr hv.2
    have h3 := gallierN_max_nsum_one_le (h12Ord l) (h12Ord r)
    simp only [h12Ord, h12Nodes]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hpl : 4 ≤ (D_cubic s + 4) * h12Nodes l := by
      have : 4 * 1 ≤ (D_cubic s + 4) * h12Nodes l := Nat.mul_le_mul (by omega) (h12Nodes_pos l)
      omega
    have hpr : 4 ≤ (D_cubic s + 4) * h12Nodes r := by
      have : 4 * 1 ≤ (D_cubic s + 4) * h12Nodes r := Nat.mul_le_mul (by omega) (h12Nodes_pos r)
      omega
    omega

/-- **Manuscript Proposition 3.5 (Part 2):** Shifted Gallier tree vertex bound
    `V(ω + o(t)) ≤ 2 * (D(s) + 4) * s + 11` for `k(t) ≤ s`. -/
theorem h12_shifted_vertex_le (s : Nat) (hs : 2 ≤ s) (t : H12Desc)
    (hv : h12Valid s t) (hk : h12Nodes t ≤ s) :
    (ordToTree (ordAdd ordOmega (h12Ord t))).size ≤ 2 * (D_cubic s + 4) * s + 11 := by
  have h1 := ordToTree_size_le (ordAdd ordOmega (h12Ord t))
  have h2 := gallierN_ordAdd_omega_le (h12Ord t)
  have h3 := h12_ord_N_le s hs t hv
  have h4 : (D_cubic s + 4) * h12Nodes t ≤ (D_cubic s + 4) * s := Nat.mul_le_mul_left _ hk
  have h5 : 2 * ((D_cubic s + 4) * s) = 2 * (D_cubic s + 4) * s := by rw [Nat.mul_assoc]
  omega

/-! ## Part 3: Exact 40-Definition Rank-28 PR Control Table, `P`/`G`/`A`/`f_pure` & `H_d` Domination -/

/-- Exact `pr_syntax` primitive-recursive program AST (`zero`, `succ`, `proj`, `comp`, `primRec`). -/
inductive PRProg : Type where
  | zero (arity : Nat) : PRProg
  | succ : PRProg
  | proj (arity idx : Nat) : PRProg
  | comp (arity : Nat) (outer : PRProg) (inners : List PRProg) : PRProg
  | primRec (arity : Nat) (base step : PRProg) : PRProg

/-- Exact PR rank function matching `tree3_direct_bounded_choice.rank`:
    `zero/succ/proj => 0`, `comp => 1 + max child ranks`, `primRec => 2 + max child ranks`. -/
def prRank : PRProg → Nat
  | .zero _ | .succ | .proj _ _ => 0
  | .comp _ outer inners => 1 + max (prRank outer) (prRankList inners)
  | .primRec _ base step => 2 + max (prRank base) (prRank step)
where
  prRankList : List PRProg → Nat
    | [] => 0
    | p :: ps => max (prRank p) (prRankList ps)

/-- Higher-order primitive recursion loop on `Nat` (keeps `prEval` purely structural on `PRProg`). -/
def prRecLoop (baseVal : Nat) (stepFn : Nat → Nat → Nat) : Nat → Nat
  | 0 => baseVal
  | y + 1 => stepFn y (prRecLoop baseVal stepFn y)

/-- Standard evaluation of a `PRProg` on a list of `Nat` inputs. -/
def prEval : PRProg → List Nat → Nat
  | .zero _, _ => 0
  | .succ, xs => xs.getD 0 0 + 1
  | .proj _ idx, xs => xs.getD idx 0
  | .comp _ outer inners, xs => prEval outer (prEvalList inners xs)
  | .primRec _ base step, xs =>
    match xs.reverse with
    | [] => prEval base []
    | y :: revParams =>
      let params := revParams.reverse
      prRecLoop (prEval base params) (fun k acc => prEval step (params ++ [k, acc])) y
where
  prEvalList : List PRProg → List Nat → List Nat
    | [], _ => []
    | p :: ps, xs => prEval p xs :: prEvalList ps xs

/-! ### Universal `H_iter` Domination of `PRProg` (Exact Section 3.5 Rank Grammar Theorem) -/

private theorem iter_mono' {f : Nat → Nat} (hf : ∀ a b, a ≤ b → f a ≤ f b) :
    ∀ n {a b}, a ≤ b → iter f n a ≤ iter f n b := by
  intro n
  induction n with
  | zero => intro _ _ hab; exact hab
  | succ n ih => intro a b hab; rw [iter_succ, iter_succ]; exact hf _ _ (ih hab)

theorem H_iter_ge_self (j t : Nat) : t ≤ H_iter j t := by
  induction j generalizing t with
  | zero => simp [H_iter]
  | succ j ih =>
    change t ≤ iter (H_iter j) t t
    have hstep : ∀ n x, x ≤ iter (H_iter j) n x := by
      intro n
      induction n with
      | zero => intro x; exact Nat.le_refl x
      | succ n ihn => intro x; rw [iter_succ]; exact Nat.le_trans (ihn x) (ih _)
    exact hstep t t

theorem H_iter_mono_arg (j : Nat) : ∀ {a b : Nat}, a ≤ b → H_iter j a ≤ H_iter j b := by
  induction j with
  | zero => intro a b hab; simp [H_iter]; omega
  | succ j ih =>
    intro a b hab
    change iter (H_iter j) a a ≤ iter (H_iter j) b b
    have h1 : iter (H_iter j) a a ≤ iter (H_iter j) a b :=
      iter_mono' (fun _ _ h => ih h) a hab
    have h2 : ∀ m n x, m ≤ n → iter (H_iter j) m x ≤ iter (H_iter j) n x := by
      intro m n x hmn
      induction hmn with
      | refl => exact Nat.le_refl _
      | @step k _ ihk => rw [iter_succ]; exact Nat.le_trans ihk (H_iter_ge_self j _)
    exact Nat.le_trans h1 (h2 a b b hab)

theorem H_iter_mono_rank_step (j t : Nat) (ht : 1 ≤ t) : H_iter j t ≤ H_iter (j + 1) t := by
  change H_iter j t ≤ iter (H_iter j) t t
  cases t with
  | zero => omega
  | succ t' =>
    rw [iter_succ]
    apply H_iter_mono_arg j
    have hstep : ∀ n x, x ≤ iter (H_iter j) n x := by
      intro n
      induction n with
      | zero => intro x; exact Nat.le_refl x
      | succ n ihn => intro x; rw [iter_succ]; exact Nat.le_trans (ihn x) (H_iter_ge_self j _)
    exact hstep t' (t' + 1)

theorem H_iter_mono_rank {j1 j2 t : Nat} (hj : j1 ≤ j2) (ht : 1 ≤ t) :
    H_iter j1 t ≤ H_iter j2 t := by
  induction hj with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (H_iter_mono_rank_step m t ht)

theorem H_iter_comp_step (k n : Nat) (hn : 2 ≤ n) :
    H_iter k (H_iter k n) ≤ H_iter (k + 1) n := by
  change iter (H_iter k) 2 n ≤ iter (H_iter k) n n
  have hmono : ∀ m1 m2 x, m1 ≤ m2 → iter (H_iter k) m1 x ≤ iter (H_iter k) m2 x := by
    intro m1 m2 x hm
    induction hm with
    | refl => exact Nat.le_refl _
    | @step m _ ihm => rw [iter_succ]; exact Nat.le_trans ihm (H_iter_ge_self k _)
  exact hmono 2 n n hn

private theorem getD_le_of_all_le {xs : List Nat} {n : Nat}
    (h : ∀ x ∈ xs, x ≤ n) (idx : Nat) : xs.getD idx 0 ≤ n := by
  induction xs generalizing idx with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases idx with
    | zero => exact h x List.mem_cons_self
    | succ idx' => exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) idx'

/-- **Universal PR-Rank Domination Theorem:**
    Every `PRProg` of rank `r` evaluated on inputs bounded by `n ≥ 2` outputs at most `H_iter r n`. -/
theorem prEval_le_H_iter (p : PRProg) :
    ∀ (xs : List Nat) (n : Nat), 2 ≤ n → (∀ x ∈ xs, x ≤ n) →
      prEval p xs ≤ H_iter (prRank p) n := by
  match p with
  | .zero _ =>
    intro _ n _ _; simp [prEval, prRank, H_iter]
  | .succ =>
    intro xs n _ hxs
    have h0 := getD_le_of_all_le hxs 0
    simp only [prEval, prRank, H_iter]; omega
  | .proj _ idx =>
    intro xs n _ hxs
    have hi := getD_le_of_all_le hxs idx
    simp only [prEval, prRank, H_iter]; omega
  | .comp _ outer inners =>
    intro xs n hn hxs
    let k := max (prRank outer) (prRank.prRankList inners)
    have hk_out : prRank outer ≤ k := Nat.le_max_left _ _
    have hlist : ∀ (ps : List PRProg),
        (∀ q ∈ ps, ∀ ys m, 2 ≤ m → (∀ y ∈ ys, y ≤ m) → prEval q ys ≤ H_iter (prRank q) m) →
        ∀ v ∈ prEval.prEvalList ps xs, v ≤ H_iter (prRank.prRankList ps) n := by
      intro ps hih v hv
      induction ps with
      | nil => cases hv
      | cons q qs ihqs =>
        simp only [prEval.prEvalList, List.mem_cons] at hv
        rcases hv with rfl | htail
        · exact Nat.le_trans (hih q List.mem_cons_self xs n hn hxs)
            (H_iter_mono_rank (Nat.le_max_left _ _) (by omega))
        · exact Nat.le_trans (ihqs (fun r hr => hih r (List.mem_cons_of_mem q hr)) htail)
            (H_iter_mono_rank (Nat.le_max_right _ _) (by omega))
    have h_in_bound : ∀ v ∈ prEval.prEvalList inners xs, v ≤ H_iter k n := by
      intro v hv
      have h1 := hlist inners (fun q _ => prEval_le_H_iter q) v hv
      exact Nat.le_trans h1 (H_iter_mono_rank (Nat.le_max_right _ _) (by omega))
    have hHn_ge2 : 2 ≤ H_iter k n := Nat.le_trans hn (H_iter_ge_self k n)
    have h_out := prEval_le_H_iter outer (prEval.prEvalList inners xs) (H_iter k n) hHn_ge2 h_in_bound
    have h_out2 : prEval outer (prEval.prEvalList inners xs) ≤ H_iter k (H_iter k n) :=
      Nat.le_trans h_out (H_iter_mono_rank hk_out (by omega))
    simp only [prEval, prRank]
    have hcomm : 1 + k = k + 1 := Nat.add_comm 1 k
    change prEval outer (prEval.prEvalList inners xs) ≤ H_iter (1 + k) n
    rw [hcomm]
    exact Nat.le_trans h_out2 (H_iter_comp_step k n hn)
  | .primRec _ base step =>
    intro xs n hn hxs
    let k := max (prRank base) (prRank step)
    have hk_b : prRank base ≤ k := Nat.le_max_left _ _
    have hk_s : prRank step ≤ k := Nat.le_max_right _ _
    simp only [prEval, prRank]
    cases hrev : xs.reverse with
    | nil =>
      have h0 := prEval_le_H_iter base [] n hn (fun _ h => by cases h)
      exact Nat.le_trans h0 (H_iter_mono_rank (show prRank base ≤ 2 + max (prRank base) (prRank step) by omega) (by omega))
    | cons y revParams =>
      have hmem_rev : ∀ z ∈ xs.reverse, z ≤ n := fun z hz => hxs z (List.mem_reverse.mp hz)
      rw [hrev] at hmem_rev
      have hy : y ≤ n := hmem_rev y List.mem_cons_self
      have hparams : ∀ z ∈ revParams.reverse, z ≤ n := fun z hz =>
        hmem_rev z (List.mem_cons_of_mem y (List.mem_reverse.mp hz))
      have hrec_le : ∀ m, m ≤ n →
          prRecLoop (prEval base revParams.reverse)
            (fun j acc => prEval step (revParams.reverse ++ [j, acc])) m ≤
          iter (H_iter k) (m + 1) n := by
        intro m hm
        induction m with
        | zero =>
          simp only [prRecLoop, iter]
          exact Nat.le_trans (prEval_le_H_iter base revParams.reverse n hn hparams)
            (H_iter_mono_rank hk_b (by omega))
        | succ m ihm =>
          simp only [prRecLoop]
          let B := iter (H_iter k) (m + 1) n
          have hB_ge_n : n ≤ B := by
            have hstep : ∀ j x, x ≤ iter (H_iter k) j x := by
              intro j
              induction j with
              | zero => intro x; exact Nat.le_refl x
              | succ j ihj => intro x; rw [iter_succ]; exact Nat.le_trans (ihj x) (H_iter_ge_self k _)
            exact hstep (m + 1) n
          have hargs : ∀ z ∈ revParams.reverse ++
              [m, prRecLoop (prEval base revParams.reverse)
                    (fun j acc => prEval step (revParams.reverse ++ [j, acc])) m],
              z ≤ B := by
            intro z hz
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with hp | rfl | rfl
            · exact Nat.le_trans (hparams z hp) hB_ge_n
            · exact Nat.le_trans (by omega) hB_ge_n
            · exact ihm (by omega)
          have hst := prEval_le_H_iter step _ B (Nat.le_trans hn hB_ge_n) hargs
          rw [iter_succ]
          exact Nat.le_trans hst (H_iter_mono_rank hk_s (by omega))
      have h1 := hrec_le y hy
      have hmono_iter : ∀ m1 m2 x, m1 ≤ m2 → iter (H_iter k) m1 x ≤ iter (H_iter k) m2 x := by
        intro m1 m2 x hm
        induction hm with
        | refl => exact Nat.le_refl _
        | @step m _ ihm => rw [iter_succ]; exact Nat.le_trans ihm (H_iter_ge_self k _)
      have h2 : iter (H_iter k) (y + 1) n ≤ iter (H_iter k) (n + 1) n :=
        hmono_iter (y + 1) (n + 1) n (by omega)
      have h3 : iter (H_iter k) (n + 1) n = H_iter k (H_iter (k + 1) n) := rfl
      have h4 : H_iter k (H_iter (k + 1) n) ≤ H_iter (k + 1) (H_iter (k + 1) n) :=
        H_iter_mono_rank_step k (H_iter (k + 1) n) (Nat.le_trans (by omega) (H_iter_ge_self (k + 1) n))
      have h5 : H_iter (k + 1) (H_iter (k + 1) n) ≤ H_iter (k + 2) n :=
        H_iter_comp_step (k + 1) n hn
      have h6 : 2 + k = k + 2 := by omega
      change prRecLoop (prEval base revParams.reverse)
        (fun j acc => prEval step (revParams.reverse ++ [j, acc])) y ≤ H_iter (2 + k) n
      rw [h6]
      exact Nat.le_trans h1 (Nat.le_trans h2 (h3 ▸ Nat.le_trans h4 h5))

/-! ### Exact 40-Definition Rank-28 PR Control Table (`tree3_a2_structural_control.py`) -/

/-- Exact flat PR table row matching `pr_syntax.serialize` (`z`, `s`, `p`, `c`, `r`). -/
inductive PRRow : Type where
  | z (arity : Nat) : PRRow
  | s (arity : Nat) : PRRow
  | p (arity idx : Nat) : PRRow
  | c (arity outer : Nat) (inners : List Nat) : PRRow
  | r (arity base step : Nat) : PRRow
  deriving DecidableEq, Repr

def serializePRRow : PRRow → String
  | .z a => "z" ++ toString a
  | .s a => "s" ++ toString a
  | .p a i => "p" ++ toString a ++ "." ++ toString i
  | .c a o ins => "c" ++ toString a ++ "." ++ toString o ++ String.join (ins.map (fun k => "." ++ toString k))
  | .r a b st => "r" ++ toString a ++ "." ++ toString b ++ "." ++ toString st

def serializePRTable (rows : List PRRow) : String :=
  String.intercalate ";" (rows.map serializePRRow)

/-- Exact 40-definition PR control table emitted by `tree3_a2_structural_control.majorant()`
    (`SHA-256 = 9371b8c72686d596c4847da0033f7bdeedf70e950d51755fab4d307b7eed295b`). -/
def a2ControlTable : List PRRow := [
  .p 1 0,             --  0: id(x) = x
  .s 1,               --  1: succ(x) = x + 1
  .z 0,               --  2: 0
  .c 0 1 [2],         --  3: 1 (nullary)
  .p 3 2,             --  4: proj(3, 2) = old
  .c 3 1 [4],         --  5: succ(old)
  .r 2 0 5,           --  6: plus(x, y) = x + y                       [rank 3]
  .c 1 6 [0, 0],      --  7: double(x) = 2*x                          [rank 4]
  .p 2 1,             --  8: proj(2, 1) = old
  .c 2 7 [8],         --  9: double(old)
  .r 1 3 9,           -- 10: exp2(y) = 2^y                            [rank 7]
  .z 1,               -- 11: 0 (unary)
  .c 1 1 [11],        -- 12: 1 (unary)
  .c 1 7 [12],        -- 13: 2
  .c 1 7 [13],        -- 14: 4
  .c 1 7 [14],        -- 15: 8
  .c 1 7 [15],        -- 16: 16
  .c 1 7 [16],        -- 17: 32
  .c 1 7 [17],        -- 18: 64                                       [rank 10]
  .c 1 6 [0, 18],     -- 19: shift(x) = x + 64                        [rank 11]
  .c 1 10 [19],       -- 20: 2^(x + 64)                               [rank 12]
  .c 1 10 [20],       -- 21: elementary(x) = 2^(2^(x + 64)) = P(x)    [rank 13]
  .c 3 21 [4],        -- 22: elementary(old)                          [rank 14]
  .r 2 0 22,          -- 23: iterate(init, n) = P^n(init)             [rank 16]
  .c 1 7 [19],        -- 24: 2*(s + 64)
  .c 1 7 [24],        -- 25: 4*(s + 64)
  .c 1 7 [25],        -- 26: 8*(s + 64)
  .c 1 7 [26],        -- 27: 16*(s + 64)
  .c 1 7 [27],        -- 28: 32*(s + 64)                              [rank 16]
  .c 1 10 [28],       -- 29: rounds(s) = 2^(32*(s + 64))              [rank 17]
  .c 1 23 [19, 29],   -- 30: getter(s) = P^{rounds(s)}(s + 64) = G(s) [rank 18]
  .c 1 30 [30],       -- 31: G^2(s)
  .c 1 30 [31],       -- 32: G^3(s)
  .c 1 30 [32],       -- 33: G^4(s)
  .c 1 30 [33],       -- 34: G^5(s)
  .c 1 30 [34],       -- 35: G^6(s)
  .c 1 30 [35],       -- 36: G^7(s)
  .c 1 30 [36],       -- 37: advance(s) = G^8(s) = A(s)               [rank 25]
  .c 3 37 [4],        -- 38: advance(old)                             [rank 26]
  .r 2 37 38          -- 39: elapsed(z, i) = A^{i+1}(z) = f_pure(z,i) [rank 28]
]

/-- Unfold row `idx` of a well-founded PR table into its exact `PRProg` AST. -/
def tableToProg (rows : List PRRow) (idx : Nat) : PRProg :=
  match idx with
  | 0 => match rows.getD 0 (.z 0) with
    | .z a => .zero a
    | .s _ => .succ
    | .p a i => .proj a i
    | _ => .zero 0
  | k + 1 =>
    match rows.getD (k + 1) (.z 0) with
    | .z a => .zero a
    | .s _ => .succ
    | .p a i => .proj a i
    | .c a o ins =>
      .comp a (if o < k + 1 then tableToProg rows o else .zero 0)
              (ins.map (fun j => if j < k + 1 then tableToProg rows j else .zero 0))
    | .r a b st =>
      .primRec a (if b < k + 1 then tableToProg rows b else .zero 0)
                 (if st < k + 1 then tableToProg rows st else .zero 0)
termination_by idx

/-- Fast table-level rank computation (memoized list accumulator). -/
def prTableRanks (rows : List PRRow) : List Nat :=
  rows.foldl (fun acc row =>
    let r := match row with
      | .z _ | .s _ | .p _ _ => 0
      | .c _ o ins => 1 + max (acc.getD o 0) (ins.foldl (fun m j => max m (acc.getD j 0)) 0)
      | .r _ b st => 2 + max (acc.getD b 0) (acc.getD st 0)
    acc ++ [r]) []

theorem a2ControlTable_len : a2ControlTable.length = 40 := rfl

theorem a2ControlTable_ranks_exact :
    (prTableRanks a2ControlTable).getD 6 0 = 3 ∧
    (prTableRanks a2ControlTable).getD 7 0 = 4 ∧
    (prTableRanks a2ControlTable).getD 10 0 = 7 ∧
    (prTableRanks a2ControlTable).getD 18 0 = 10 ∧
    (prTableRanks a2ControlTable).getD 19 0 = 11 ∧
    (prTableRanks a2ControlTable).getD 21 0 = 13 ∧
    (prTableRanks a2ControlTable).getD 23 0 = 16 ∧
    (prTableRanks a2ControlTable).getD 29 0 = 17 ∧
    (prTableRanks a2ControlTable).getD 30 0 = 18 ∧
    (prTableRanks a2ControlTable).getD 37 0 = 25 ∧
    (prTableRanks a2ControlTable).getD 39 0 = 28 := by
  decide

/-- Direct `PRProg` constructions matching rows `0..39` of `a2ControlTable` with zero unfolding blowup. -/
def progId : PRProg := .proj 1 0
def progSucc : PRProg := .succ
def progZero0 : PRProg := .zero 0
def progOne0 : PRProg := .comp 0 progSucc [progZero0]
def progOld3 : PRProg := .proj 3 2
def progSuccOld : PRProg := .comp 3 progSucc [progOld3]
def progPlus : PRProg := .primRec 2 progId progSuccOld
def progDouble : PRProg := .comp 1 progPlus [progId, progId]
def progOld2 : PRProg := .proj 2 1
def progDoubleOld : PRProg := .comp 2 progDouble [progOld2]
def progExp2 : PRProg := .primRec 1 progOne0 progDoubleOld
def progZero1 : PRProg := .zero 1
def progC1 : PRProg := .comp 1 progSucc [progZero1]
def progC2 : PRProg := .comp 1 progDouble [progC1]
def progC4 : PRProg := .comp 1 progDouble [progC2]
def progC8 : PRProg := .comp 1 progDouble [progC4]
def progC16 : PRProg := .comp 1 progDouble [progC8]
def progC32 : PRProg := .comp 1 progDouble [progC16]
def progC64 : PRProg := .comp 1 progDouble [progC32]
def progShift : PRProg := .comp 1 progPlus [progId, progC64]
def progExpShift : PRProg := .comp 1 progExp2 [progShift]
def progElementary : PRProg := .comp 1 progExp2 [progExpShift]
def progElemOld : PRProg := .comp 3 progElementary [progOld3]
def progIterate : PRProg := .primRec 2 progId progElemOld
def progS2 : PRProg := .comp 1 progDouble [progShift]
def progS4 : PRProg := .comp 1 progDouble [progS2]
def progS8 : PRProg := .comp 1 progDouble [progS4]
def progS16 : PRProg := .comp 1 progDouble [progS8]
def progS32 : PRProg := .comp 1 progDouble [progS16]
def progRounds : PRProg := .comp 1 progExp2 [progS32]
def progGetter : PRProg := .comp 1 progIterate [progShift, progRounds]
def progG2 : PRProg := .comp 1 progGetter [progGetter]
def progG3 : PRProg := .comp 1 progGetter [progG2]
def progG4 : PRProg := .comp 1 progGetter [progG3]
def progG5 : PRProg := .comp 1 progGetter [progG4]
def progG6 : PRProg := .comp 1 progGetter [progG5]
def progG7 : PRProg := .comp 1 progGetter [progG6]
def progAdvance : PRProg := .comp 1 progGetter [progG7]
def progAdvOld : PRProg := .comp 3 progAdvance [progOld3]
def progElapsed : PRProg := .primRec 2 progAdvance progAdvOld

theorem prRank_progPlus : prRank progPlus = 3 := rfl
theorem prRank_progDouble : prRank progDouble = 4 := rfl
theorem prRank_progExp2 : prRank progExp2 = 7 := rfl
theorem prRank_progC64 : prRank progC64 = 10 := rfl
theorem prRank_progShift : prRank progShift = 11 := rfl
theorem prRank_progElementary : prRank progElementary = 13 := rfl
theorem prRank_progIterate : prRank progIterate = 16 := rfl
theorem prRank_progRounds : prRank progRounds = 17 := rfl
theorem prRank_progGetter : prRank progGetter = 18 := rfl
theorem prRank_progAdvance : prRank progAdvance = 25 := rfl
theorem prRank_progElapsed : prRank progElapsed = 28 := rfl

/-- Exact Section 3.3–3.4 bounding functions:
    `P_env(v) = 2^(2^(v + 64))`,
    `G_env(s) = P_env^{2^(32*(s + 64))}(s + 64)`,
    `A_step(s) = G_env^8(s)`,
    `f_pure(z, i) = A_step^{i+1}(z)`. -/
def P_env (v : Nat) : Nat := 2 ^ (2 ^ (v + 64))
def G_env (s : Nat) : Nat := iter P_env (2 ^ (32 * (s + 64))) (s + 64)
def A_step (s : Nat) : Nat := iter G_env 8 s
def f_pure (z i : Nat) : Nat := iter A_step (i + 1) z

private theorem getD_0 (a : Nat) (xs : List Nat) : (a :: xs).getD 0 0 = a := rfl
private theorem getD_1 (a b : Nat) (xs : List Nat) : (a :: b :: xs).getD 1 0 = b := rfl
private theorem getD_2 (a b c : Nat) (xs : List Nat) : (a :: b :: c :: xs).getD 2 0 = c := rfl

private theorem prEval_progPlus (x y : Nat) : prEval progPlus [x, y] = x + y := by
  simp only [progPlus, prEval, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  induction y with
  | zero => simp [prRecLoop, progId, prEval]
  | succ y ih =>
    rw [prRecLoop, ih]
    simp only [progSuccOld, progSucc, progOld3, prEval, prEval.prEvalList, getD_0, getD_2]
    omega

private theorem prEval_progDouble (x : Nat) : prEval progDouble [x] = 2 * x := by
  simp only [progDouble, progId, prEval, prEval.prEvalList, getD_0]
  rw [prEval_progPlus]; omega

private theorem prEval_progExp2 (y : Nat) : prEval progExp2 [y] = 2 ^ y := by
  simp only [progExp2, prEval, List.reverse_cons, List.reverse_nil, List.nil_append]
  induction y with
  | zero => simp [prRecLoop, progOne0, progSucc, progZero0, prEval, prEval.prEvalList]
  | succ y ih =>
    rw [prRecLoop, ih]
    simp only [progDoubleOld, progOld2, prEval, prEval.prEvalList, getD_1]
    rw [prEval_progDouble, Nat.pow_succ, Nat.mul_comm]

private theorem prEval_progC64 (x : Nat) : prEval progC64 [x] = 64 := by
  simp only [progC64, progC32, progC16, progC8, progC4, progC2, progC1, progZero1, progSucc,
    prEval, prEval.prEvalList, getD_0]
  repeat rw [prEval_progDouble]

private theorem prEval_progShift (x : Nat) : prEval progShift [x] = x + 64 := by
  simp only [progShift, progId, prEval, prEval.prEvalList, getD_0]
  rw [prEval_progC64, prEval_progPlus]

theorem prEval_progElementary (x : Nat) : prEval progElementary [x] = P_env x := by
  simp only [progElementary, progExpShift, prEval, prEval.prEvalList, P_env]
  rw [prEval_progShift, prEval_progExp2, prEval_progExp2]

private theorem prEval_progIterate (init n : Nat) : prEval progIterate [init, n] = iter P_env n init := by
  simp only [progIterate, prEval, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  induction n with
  | zero => simp [prRecLoop, progId, prEval, iter_zero]
  | succ n ih =>
    rw [prRecLoop, ih]
    simp only [progElemOld, progOld3, prEval, prEval.prEvalList, getD_2]
    rw [prEval_progElementary, iter_succ]

private theorem prEval_progRounds (s : Nat) : prEval progRounds [s] = 2 ^ (32 * (s + 64)) := by
  simp only [progRounds, progS32, progS16, progS8, progS4, progS2, prEval, prEval.prEvalList]
  rw [prEval_progShift]
  repeat rw [prEval_progDouble]
  rw [prEval_progExp2]
  exact congrArg (2 ^ ·) (by omega)

theorem prEval_progGetter (s : Nat) : prEval progGetter [s] = G_env s := by
  simp only [progGetter, prEval, prEval.prEvalList, G_env]
  rw [prEval_progShift, prEval_progRounds, prEval_progIterate]

theorem prEval_progAdvance (s : Nat) : prEval progAdvance [s] = A_step s := by
  simp only [progAdvance, progG7, progG6, progG5, progG4, progG3, progG2,
    prEval, prEval.prEvalList, A_step]
  repeat rw [prEval_progGetter]
  repeat rw [iter_succ]
  rw [iter_zero]

/-- Exact semantic identity: evaluating the rank-28 `progElapsed` on `[z, i]` equals `f_pure z i`! -/
theorem prEval_progElapsed (z i : Nat) : prEval progElapsed [z, i] = f_pure z i := by
  simp only [progElapsed, prEval, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, f_pure]
  induction i with
  | zero =>
    rw [prRecLoop, iter_succ, iter_zero]
    exact prEval_progAdvance z
  | succ i ih =>
    rw [prRecLoop, ih]
    simp only [progAdvOld, progOld3, prEval, prEval.prEvalList, getD_2]
    rw [prEval_progAdvance]
    exact (iter_succ A_step (i + 1) z).symm

/-- **Manuscript Theorem 3.8(1) + Section 3.5:**
    For ALL seeds `z` and steps `i`, the rank-28 lifetime majorant satisfies
    `f_pure z i ≤ H_iter 28 (max 2 (max z (i + 1)))`! -/
theorem f_pure_le_H_iter_28 (z i : Nat) :
    f_pure z i ≤ H_iter 28 (max 2 (max z (i + 1))) := by
  rw [← prEval_progElapsed z i, ← prRank_progElapsed]
  apply prEval_le_H_iter progElapsed [z, i] (max 2 (max z (i + 1))) (Nat.le_max_left _ _)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> omega

/-- Exact Proposition 3.9 rank reconciliation:
    pure-source structural control (`28`, `40` defs) vs. conditional `E_2/K_{10}` (`20`)
    vs. general `norm_iface` wrapper (`max 20 (r + 9) = 285` at `r = 276`). -/
def normIfaceRank (r : Nat) : Nat := max 20 (r + 9)

theorem pr_rank_reconciliation :
    a2ControlTable.length = 40 ∧
    prRank progElapsed = 28 ∧
    normIfaceRank 9 = 20 ∧
    normIfaceRank 276 = 285 ∧
    28 < 285 ∧
    285 ≤ 2 ^ (2 ^ 1000) := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, pr_rank_control_bound.2.2⟩

/-! ### Helper Envelope Dominations (`P_env`, `G_env`, `A_step`, `f_pure`) -/

theorem P_env_gt_self (v : Nat) : v < P_env v := by
  unfold P_env
  exact Nat.lt_trans (by omega : v < v + 64)
    (Nat.lt_trans (lt_two_pow (v + 64)) (lt_two_pow (2 ^ (v + 64))))

theorem P_env_mono {a b : Nat} (hab : a ≤ b) : P_env a ≤ P_env b :=
  two_pow_mono (two_pow_mono (by omega))

theorem G_env_ge_P (s : Nat) : P_env s ≤ G_env s := by
  unfold G_env
  have hpos : 1 ≤ 2 ^ (32 * (s + 64)) := two_pow_pos _
  have h1 : P_env s ≤ P_env (s + 64) := P_env_mono (by omega)
  have hiter_ge : ∀ n x, 1 ≤ n → P_env x ≤ iter P_env n x := by
    intro n x hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => exact Nat.le_refl _
      | succ n' =>
        rw [iter_succ]
        exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (P_env_gt_self _))
  exact Nat.le_trans h1 (hiter_ge _ _ hpos)

theorem A_step_ge_G (s : Nat) : G_env s ≤ A_step s := by
  unfold A_step
  have hG_ge : ∀ x, x ≤ G_env x := fun x =>
    Nat.le_trans (Nat.le_of_lt (P_env_gt_self x)) (G_env_ge_P x)
  have hiter : ∀ n x, 1 ≤ n → G_env x ≤ iter G_env n x := by
    intro n x hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => rw [iter_succ, iter_zero]; exact Nat.le_refl _
      | succ n' => rw [iter_succ]; exact Nat.le_trans (ih (by omega)) (hG_ge _)
  exact hiter 8 s (by decide)

theorem P_env_dominates_h12_vertex (s : Nat) :
    2 * (D_cubic s + 4) * s + 11 ≤ P_env s := by
  let u := s + 64
  have hu : 64 ≤ u := by omega
  have hD_le : D_cubic s ≤ 8 * u ^ 3 := by
    unfold D_cubic
    have h1 : 4 * s + 6 ≤ 4 * u := by omega
    have h2 : (s + 6) * (s + 1) + 8 ≤ u * u := by
      have hm : (s + 6) * (s + 1) ≤ (s + 6) * (s + 6) := Nat.mul_le_mul_left _ (by omega)
      have hsq : (s + 6) * (s + 6) + 8 ≤ u * u := by
        have hlt1 : s + 8 ≤ u := by omega
        have : (s + 8) * (s + 8) ≤ u * u := Nat.mul_le_mul hlt1 hlt1
        have hexp : (s + 8) * (s + 8) = (s + 6) * (s + 6) + 4 * (s + 6) + 4 := by
          have h8 : s + 8 = (s + 6) + 2 := by omega
          rw [h8, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
      omega
    have hprod : (4 * s + 6) * ((s + 6) * (s + 1) + 8) ≤ (4 * u) * (u * u) :=
      Nat.mul_le_mul h1 h2
    have h4u3 : (4 * u) * (u * u) = 4 * u ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_assoc 4 u (u * u), Nat.mul_assoc u u u]
    have hlin : 8 * s + 64 ≤ 4 * u ^ 3 := by
      have h2u : 2 * u ≤ u ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have h1' : 2 * u ≤ u * u := Nat.mul_le_mul_right u (by omega)
        exact Nat.le_trans h1' (Nat.le_mul_of_pos_right _ (by omega))
      omega
    omega
  have hV_le : 2 * (D_cubic s + 4) * s + 11 ≤ 32 * u ^ 4 := by
    have h1 : D_cubic s + 4 ≤ 9 * u ^ 3 := by
      have : 4 ≤ u ^ 3 := by
        have : 64 ≤ u ^ 3 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          exact Nat.le_trans hu (Nat.le_trans (Nat.le_mul_of_pos_right u (by omega))
            (Nat.le_mul_of_pos_right _ (by omega)))
        omega
      omega
    have h2 : 2 * (D_cubic s + 4) * s ≤ 18 * u ^ 4 := by
      have hm1 : 2 * (D_cubic s + 4) ≤ 18 * u ^ 3 := by omega
      have hm2 := Nat.mul_le_mul hm1 (by omega : s ≤ u)
      have hpow : 18 * u ^ 3 * u = 18 * u ^ 4 := by
        rw [Nat.mul_assoc, ← Nat.pow_succ]
      omega
    have h11 : 11 ≤ 14 * u ^ 4 := by
      have : 1 ≤ u ^ 4 := Nat.one_le_pow 4 u (by omega)
      omega
    omega
  have hpow4 : 32 * u ^ 4 ≤ 2 ^ (5 + 4 * u) := by
    have h32 : (32 : Nat) = 2 ^ 5 := rfl
    have hu4 : u ^ 4 ≤ (2 ^ u) ^ 4 := Nat.pow_le_pow_left (Nat.le_of_lt (lt_two_pow u)) 4
    have hmul : (2 ^ u) ^ 4 = 2 ^ (4 * u) := by rw [← Nat.pow_mul, Nat.mul_comm]
    rw [hmul] at hu4
    rw [h32, Nat.pow_add]
    exact Nat.mul_le_mul_left (2 ^ 5) hu4
  have hexp_le : 5 + 4 * u ≤ 2 ^ u := by
    have h64 : ∀ n, 64 ≤ n → 5 + 4 * n ≤ 2 ^ n := by
      intro n hn
      induction hn with
      | refl => exact Nat.le_trans (by decide : 5 + 4 * 64 ≤ 2 ^ 9) (two_pow_mono (by decide : 9 ≤ 64))
      | @step m hm ih => rw [Nat.pow_succ 2 m]; omega
    exact h64 u hu
  exact Nat.le_trans hV_le (Nat.le_trans hpow4 (two_pow_mono hexp_le))

theorem tail_vertex_le_A (w : Nat) : 8 * w + 1 ≤ A_step w := by
  have h1 : 8 * w + 1 ≤ P_env w := by
    have h2 := P_env_dominates_h12_vertex w
    have hD : 64 ≤ D_cubic w := by unfold D_cubic; omega
    have h3 : 8 * w + 1 ≤ 2 * (D_cubic w + 4) * w + 11 := by
      cases w with
      | zero => omega
      | succ w' =>
        have hmul : 68 * (w' + 1) ≤ (D_cubic (w' + 1) + 4) * (w' + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_assoc]
        omega
    exact Nat.le_trans h3 h2
  exact Nat.le_trans h1 (Nat.le_trans (G_env_ge_P w) (A_step_ge_G w))

/-! ## Part 4: Master Section 3.1–3.4 Extraction Theorems (Ordinal Descent → `TREE(3)`) -/

/-- **Master Theorem 1 (Rank-28 Pure-Source Descent → `PRBoundedBadTreeSeq 28 (z_init L)`):**
    Given any strictly descending sequence of normal Gallier ordinals `α₀ > α₁ > ... > α_{m-1}`
    (`m ≥ 1`) whose Gallier tree vertex counts obey the rank-28 lifetime majorant
    `V(α_i) ≤ f_pure (z_init L) i`, `ordToTree ∘ α` directly constructs a certified
    `PRBoundedBadTreeSeq 28 (z_init L)` of length `m`! -/
def descent_to_PRBoundedBadTreeSeq_rank28
    (L m : Nat) (hm : 0 < m) (α : Nat → Ord)
    (hnorm : ∀ i < m, IsNormal (α i))
    (hdec : ∀ i, i + 1 < m → ordLt (α (i + 1)) (α i))
    (hsz : ∀ i < m, (ordToTree (α i)).size ≤ f_pure (z_init L) i) :
    PRBoundedBadTreeSeq 28 (z_init L) where
  len := m
  len_pos := hm
  trees := (List.range m).map (fun i => ordToTree (α i))
  trees_len := by simp
  is_bad := by
    intro i j hi hj hij
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range]
    exact strict_descent_yields_bad_tree_seq m α hnorm hdec i j hi hj hij
  size_bound := by
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact Nat.le_trans (hsz i hi) (f_pure_le_H_iter_28 (z_init L) i)

/-- **Master Theorem 2 (Linear Growth `scale * (i + z₀)` Descent → `PRBoundedBadTreeSeq 2 (max scale z₀)`):**
    For any linear tree-size growth bound `V(α_i) ≤ c * (i + z₀)`, `c * (i + z₀) ≤ H_iter 2 (max 2 (max (c + z₀) (i + 1)))`,
    directly constructing a rank-2 `PRBoundedBadTreeSeq`! -/
theorem linear_le_H_iter_2 (c z0 i : Nat) :
    c * (i + z0) ≤ H_iter 2 (max 2 (max (c + z0) (i + 1))) := by
  have hH1 : ∀ t, H_iter 1 t = 2 * t := by
    intro t
    change iter (H_iter 0) t t = 2 * t
    have h0 : ∀ n x, iter (H_iter 0) n x = x + n := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; rw [iter_succ, ih]; simp [H_iter]; omega
    rw [h0]; omega
  have hH2 : ∀ t, H_iter 2 t = t * 2 ^ t := by
    intro t
    change iter (H_iter 1) t t = t * 2 ^ t
    have h1 : ∀ n x, iter (H_iter 1) n x = x * 2 ^ n := by
      intro n
      induction n with
      | zero => intro x; simp [iter]
      | succ n ih =>
        intro x; rw [iter_succ, ih, hH1, Nat.pow_succ]; rw [Nat.mul_left_comm 2, Nat.mul_comm 2]
    exact h1 t t
  let n := max 2 (max (c + z0) (i + 1))
  have hn2 : 2 ≤ n := Nat.le_max_left _ _
  have hcz : c + z0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hi : i + 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  rw [hH2 n]
  have h1 : c * (i + z0) ≤ n * (2 * n) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 2 * n ≤ 2 ^ n := by
    cases hn_eq : n with
    | zero => omega
    | succ n' =>
      have hlt := lt_two_pow n'
      rw [Nat.pow_succ 2 n']
      omega
  exact Nat.le_trans h1 (Nat.mul_le_mul_left n h2)

def linear_descent_to_PRBoundedBadTreeSeq
    (c z0 m : Nat) (hm : 0 < m) (α : Nat → Ord)
    (hnorm : ∀ i < m, IsNormal (α i))
    (hdec : ∀ i, i + 1 < m → ordLt (α (i + 1)) (α i))
    (hsz : ∀ i < m, (ordToTree (α i)).size ≤ c * (i + z0)) :
    PRBoundedBadTreeSeq 2 (c + z0) where
  len := m
  len_pos := hm
  trees := (List.range m).map (fun i => ordToTree (α i))
  trees_len := by simp
  is_bad := by
    intro i j hi hj hij
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range]
    exact strict_descent_yields_bad_tree_seq m α hnorm hdec i j hi hj hij
  size_bound := by
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact Nat.le_trans (hsz i hi) (linear_le_H_iter_2 c z0 i)

/-- **Master Theorem 3 (Section 3.1–3.4 → Padding Budget `B_pad 28 (z_init L) ≤ B^5(1)`):**
    Pure axiom-free theorem (`⊆ {propext, Classical.choice, Quot.sound}`). -/
theorem a2_descent_B_pad_le_B5 (L : Nat) (hL : L ≤ tower 1000) :
    B_pad 28 (z_init L) ≤ B_iter 5 1 := by
  have hd : 28 ≤ 2 ^ (2 ^ 1000) := Nat.le_trans (by decide : 28 ≤ 285) pr_rank_control_bound.2.2
  have hx : z_init L ≤ tower 1006 :=
    Nat.le_of_lt (Nat.lt_trans (z_init_lt_tower_1001 L hL).2 (tower_strict_mono (by decide)))
  exact startup_padding_le_B5 28 (z_init L) hd hx

/-- **Master Theorem 4 (Section 3.1–3.4 → Valid `LTree 3` Sequence Witness of Length `u + 1`):**
    Parameterized cleanly by ANY block-bad 4-letter word `w` with `B_pad 28 (z_init L) ≤ 14 + 5 * (w.length / 2)`
    (satisfied BOTH by Friedman's 3-letter `n(3) > A_7198(158386)` lift via `Tree3ThreeLetterStartup`
    and by Friedman's `n(4) > B^5(1)` via `a2_descent_B_pad_le_B5`). ZERO custom axioms! -/
theorem a2_descent_implies_valid_tree3_seq_witness
    (hPad : CombStartupAndPaddingContract)
    (L m u : Nat) (hu : u < m) (α : Nat → Ord)
    (hnorm : ∀ i < m, IsNormal (α i))
    (hdec : ∀ i, i + 1 < m → ordLt (α (i + 1)) (α i))
    (hsz : ∀ i < m, (ordToTree (α i)).size ≤ f_pure (z_init L) i)
    (w : List (Fin 4)) (hbad : IsBlockBadWord 4 w)
    (hpad_le : B_pad 28 (z_init L) ≤ 14 + 5 * (w.length / 2)) :
    HasValidTreeSeq 3 (u + 1) := by
  have hm_pos : 0 < m := by omega
  let seq := descent_to_PRBoundedBadTreeSeq_rank28 L m hm_pos α hnorm hdec hsz
  obtain ⟨ts, hvalid, hts_len⟩ := hPad 28 (z_init L) w seq hbad hpad_le
  have hhas : HasValidTreeSeq 3 ts.length := ⟨ts, hvalid, rfl⟩
  exact hhas.mono (Nat.le_trans (Nat.succ_le_of_lt hu) hts_len)

/-- **Master Theorem 5 (Witness `< T` Form for any `TREE(3)` Upper Bound `T`):**
    Pure axiom-free theorem: instantiate `hBound` with `PublishedAssumptions.hasValidTreeSeq_le_TREE3`
    to obtain `u < TREE3`! -/
theorem a2_descent_implies_witness_lt_bound
    (hPad : CombStartupAndPaddingContract)
    (T : Nat) (hBound : ∀ {k}, HasValidTreeSeq 3 k → k ≤ T)
    (L m u : Nat) (hu : u < m) (α : Nat → Ord)
    (hnorm : ∀ i < m, IsNormal (α i))
    (hdec : ∀ i, i + 1 < m → ordLt (α (i + 1)) (α i))
    (hsz : ∀ i < m, (ordToTree (α i)).size ≤ f_pure (z_init L) i)
    (w : List (Fin 4)) (hbad : IsBlockBadWord 4 w)
    (hpad_le : B_pad 28 (z_init L) ≤ 14 + 5 * (w.length / 2)) :
    u < T := by
  have hhas := a2_descent_implies_valid_tree3_seq_witness hPad L m u hu α hnorm hdec hsz w hbad hpad_le
  have hle := hBound hhas
  omega

/-- Explicit 3-letter Friedman (2001) JCT-A bounded-rank export (`d ≤ 7197`, matching
    `Tree3ThreeLetterStartup.lean` so BOTH pure rank 28 and wrapped rank 285 lift via `n(3)`). -/
theorem rank28_and_285_le_7197 :
    prRank progElapsed = 28 ∧ 28 ≤ 7197 ∧ normIfaceRank 276 = 285 ∧ 285 ≤ 7197 :=
  ⟨rfl, by decide, rfl, by decide⟩

/-- Direct bounded-rank (`d = 28 ≤ 7197`) and seed (`z_init L ≤ tower 1006`) package
    for `Tree3ThreeLetterStartup` integration! -/
theorem a2_descent_bounded_rank_7197
    (L m u : Nat) (hL : L ≤ tower 1000) (hu : u < m) (α : Nat → Ord)
    (hnorm : ∀ i < m, IsNormal (α i))
    (hdec : ∀ i, i + 1 < m → ordLt (α (i + 1)) (α i))
    (hsz : ∀ i < m, (ordToTree (α i)).size ≤ f_pure (z_init L) i) :
    ∃ (seq : PRBoundedBadTreeSeq 28 (z_init L)),
      28 ≤ 7197 ∧ z_init L ≤ tower 1006 ∧ u < seq.len := by
  have hm_pos : 0 < m := by omega
  refine ⟨descent_to_PRBoundedBadTreeSeq_rank28 L m hm_pos α hnorm hdec hsz, by decide, ?_, hu⟩
  exact Nat.le_of_lt (Nat.lt_trans (z_init_lt_tower_1001 L hL).2 (tower_strict_mono (by decide)))

end ProtocolC.A2LifetimeRank28

