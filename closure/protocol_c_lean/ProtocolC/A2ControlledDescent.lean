/-!
# Protocol C — Agent 3b (`PC-3b`): Section 2 (`A2`) Controlled Descent, Local Correctness, and Witness Extraction

Pure Lean 4 (`v4.30.0-rc2`, `Init` only — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms, ZERO hardcoded paths).

Formally proves Section 2 (`sec_r1_a2_local_correctness.md`):
1. **Concrete Cantor/Veblen Ordinal Notation `< φ₂(0) < Γ₀`**:
   - Principal terms `PTerm` (`omegaPow α` = `φ₀(α) = ω^α`, `phi1 α` = `φ₁(α) = ε_α`),
     normal-form sums `NFOrd` (descending lists of `PTerm`, no `omegaPow [phi1 α]`),
   - Decidable strict total order `ordLt`,
   - **Constructive pure-Lean-4 proof `wellFounded_ordLt : WellFounded ordLt`** (Gentzen/Schütte
     accessibility induction up to `φ₂(0)`),
   - All Lemma 2.3 monotonicity, Hessenberg natural-sum (`#`), `ω^α`, `ε_α`, and
     `finite_exponent_wrappers` inequalities.
2. **Canonical Closed NNF Syntax `CForm`, Arithmetic Predicators, Ranks, and Tarski Semantics**:
   - Exact `negC` duality, `highRank`, `arRank`, `compC`, and Lemma 2.2 (`dual_part`, `high_part`,
     `ar_part`),
   - Well-founded Tarski truth predicate `holds : CForm → Prop` on closed arithmetic formulas.
3. **Buchholz `H0 → H1 → H2` Controlled-Descent Engine & Local Correctness (`LC`)**:
   - Stage 0 (`H0`): closed `RWProof` rules (arithmetic axioms, `Ax1`, `Ax2Subst`, `And`, `Or0`,
     `Or1`, `All`, `Exists`, `Cut`, `CA`, `IA`, natural-order `BI` / `barNatPi11`) and derived
     unfolding states (`AxNode`, `Id`/`IdStep`, `CA`, `IA`, `UnfoldBI`, `CounterBI`, `BridgeZ`),
   - Stage 1 (`H1`): `h0`, `i1`, `r1`, `e1` high-cut elimination (Proposition 2.3),
   - Stage 2 (`H2`): `f`, `cut2`, `i2`, `r2`, `e2` arithmetic cut elimination (Proposition 2.4),
   - Main Local Correctness & `< φ₂(0)` Ordinal Theorem (Theorem 2.1).
4. **Semantic False-Side Invariant & Finite Witness Extraction (Theorem 2.2)**:
   - `step_preserves_LC`, `step_decreases_ord`, `step_preserves_false_side`,
   - By well-founded induction on `wellFounded_ordLt`, finite termination to an explicit true
     numerical witness `∃ u : Nat, holds (substNumC x u φ)`.
-/

namespace ProtocolC.A2ControlledDescent

/-! ## Section 1: Concrete Veblen Ordinal Notation Below `φ₂(0)` & Well-Foundedness -/

/-- Principal Veblen terms below `φ₂(0)`:
    - `omegaPow α` denotes `φ₀(α) = ω^α` (in normal form, `α` is not a singleton `[phi1 β]`),
    - `phi1 α` denotes `φ₁(α) = ε_α`.
    Finite sums are represented as `List PTerm` in descending order. -/
inductive PTerm where
  | omegaPow : List PTerm → PTerm
  | phi1     : List PTerm → PTerm
  deriving Repr

abbrev RawOrd := List PTerm

/- Explicit `DecidableEq` for nested inductive `PTerm` (pure `Init`). -/
mutual
  def decEqPTerm : (a b : PTerm) → Decidable (a = b)
    | .omegaPow x, .omegaPow y =>
      match decEqRawOrd x y with
      | isTrue h  => isTrue (congrArg PTerm.omegaPow h)
      | isFalse h => isFalse (fun heq => h (PTerm.omegaPow.inj heq))
    | .phi1 x, .phi1 y =>
      match decEqRawOrd x y with
      | isTrue h  => isTrue (congrArg PTerm.phi1 h)
      | isFalse h => isFalse (fun heq => h (PTerm.phi1.inj heq))
    | .omegaPow _, .phi1 _ => isFalse (fun h => by cases h)
    | .phi1 _, .omegaPow _ => isFalse (fun h => by cases h)

  def decEqRawOrd : (x y : RawOrd) → Decidable (x = y)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => by cases h)
    | _ :: _, [] => isFalse (fun h => by cases h)
    | a :: as, b :: bs =>
      match decEqPTerm a b, decEqRawOrd as bs with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (fun h => h1 (List.cons.inj h).1)
      | _, isFalse h2 => isFalse (fun h => h2 (List.cons.inj h).2)
end

instance : DecidableEq PTerm := decEqPTerm

/- Structural size of a principal term and ordinal list (used for termination of comparison). -/
mutual
  /-- Weight of a principal term (`omegaPow` has overhead 2 so `cmpOrd a [.phi1 b]` strictly drops). -/
  def PTerm.wt : PTerm → Nat
    | .omegaPow α => 2 + listWt α
    | .phi1 α     => 1 + listWt α

  /-- Weight of an ordinal list. -/
  def listWt : List PTerm → Nat
    | []      => 0
    | t :: ts => 1 + t.wt + listWt ts
end

theorem PTerm.wt_pos (t : PTerm) : 0 < t.wt := by
  cases t <;> simp [PTerm.wt] <;> omega

theorem listWt_mem_lt {t : PTerm} {l : List PTerm} (h : t ∈ l) : t.wt < listWt l := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
    simp only [listWt]
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have := ih hmem; omega

/- Decidable strict Veblen comparison on `RawOrd` and `PTerm`. -/
mutual
  /-- Lexicographic Veblen comparison on `RawOrd`. -/
  def cmpOrd : RawOrd → RawOrd → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | a :: as, b :: bs =>
        match cmpTerm a b with
        | .eq => cmpOrd as bs
        | o   => o
  termination_by x y => listWt x + listWt y
  decreasing_by
    all_goals simp only [listWt] <;> omega

  /-- Veblen comparison on principal terms:
      `ω^a < ω^b ↔ a < b`, `ε_a < ε_b ↔ a < b`, `ω^a < ε_b ↔ a < [ε_b]`, `ε_a < ω^b ↔ [ε_a] < b`. -/
  def cmpTerm : PTerm → PTerm → Ordering
    | .omegaPow a, .omegaPow b => cmpOrd a b
    | .phi1 a,     .phi1 b     => cmpOrd a b
    | .omegaPow a, .phi1 b     => cmpOrd a [.phi1 b]
    | .phi1 a,     .omegaPow b => cmpOrd [.phi1 a] b
  termination_by a b => a.wt + b.wt
  decreasing_by
    all_goals simp only [listWt, PTerm.wt] <;> omega
end

/-- Strict order on `RawOrd` and `PTerm` defined via `cmpOrd` / `cmpTerm`. -/
def rawLt (x y : RawOrd) : Prop := cmpOrd x y = .lt
def termLt (a b : PTerm) : Prop := cmpTerm a b = .lt
def termLe (a b : PTerm) : Prop := termLt a b ∨ a = b

instance instDecidableRawLt (x y : RawOrd) : Decidable (rawLt x y) :=
  inferInstanceAs (Decidable (cmpOrd x y = .lt))

instance instDecidableTermLt (a b : PTerm) : Decidable (termLt a b) :=
  inferInstanceAs (Decidable (cmpTerm a b = .lt))

instance instDecidableTermLe (a b : PTerm) : Decidable (termLe a b) :=
  inferInstanceAs (Decidable (termLt a b ∨ a = b))

/-! ### 1.1 Normal Form Predicate `isNF` (Descending Lists, No Redundant `ω^(ε_β)`) -/

/-- Boolean check that `a` is not a singleton `[phi1 β]` (so `ω^a` is genuinely non-epsilon). -/
def notSingletonPhi1 : RawOrd → Bool
  | [.phi1 _] => false
  | _         => true

/- Normal form predicate for principal terms and ordinal lists. -/
mutual
  /-- Normal form predicate for principal terms. -/
  def isNFTerm : PTerm → Bool
    | .omegaPow α => notSingletonPhi1 α && isNF α
    | .phi1 α     => isNF α

  /-- Normal form predicate for descending ordinal lists. -/
  def isNF : RawOrd → Bool
    | []           => true
    | [t]          => isNFTerm t
    | t :: u :: ts =>
        isNFTerm t && (cmpTerm u t != .gt) && isNF (u :: ts)
end

/-- Concrete type of Veblen normal-form ordinals below `φ₂(0)`. -/
structure NFOrd where
  val : RawOrd
  hNF : isNF val = true
  deriving DecidableEq

/-- Concrete type of normal-form principal terms below `φ₂(0)`. -/
structure NFTerm where
  val : PTerm
  hNF : isNFTerm val = true
  deriving DecidableEq

def ordLt (x y : NFOrd) : Prop := rawLt x.val y.val
def nfTermLt (a b : NFTerm) : Prop := termLt a.val b.val

instance (x y : NFOrd) : Decidable (ordLt x y) :=
  inferInstanceAs (Decidable (rawLt x.val y.val))

/-! ### 1.2 Exact Structural Properties of `cmpOrd` and `cmpTerm` -/

theorem cmpOrd_nil_nil : cmpOrd [] [] = .eq := by unfold cmpOrd; rfl
theorem cmpOrd_nil_cons (b : PTerm) (bs : RawOrd) : cmpOrd [] (b :: bs) = .lt := by unfold cmpOrd; rfl
theorem cmpOrd_cons_nil (a : PTerm) (as : RawOrd) : cmpOrd (a :: as) [] = .gt := by unfold cmpOrd; rfl
theorem cmpOrd_cons_cons (a b : PTerm) (as bs : RawOrd) :
    cmpOrd (a :: as) (b :: bs) =
      match cmpTerm a b with
      | .eq => cmpOrd as bs
      | o   => o := by
  conv => lhs; unfold cmpOrd

theorem cmpTerm_omegaPow_omegaPow (a b : RawOrd) :
    cmpTerm (.omegaPow a) (.omegaPow b) = cmpOrd a b := by
  conv => lhs; unfold cmpTerm

theorem cmpTerm_phi1_phi1 (a b : RawOrd) :
    cmpTerm (.phi1 a) (.phi1 b) = cmpOrd a b := by
  conv => lhs; unfold cmpTerm

theorem cmpTerm_omegaPow_phi1 (a b : RawOrd) :
    cmpTerm (.omegaPow a) (.phi1 b) = cmpOrd a [.phi1 b] := by
  conv => lhs; unfold cmpTerm

theorem cmpTerm_phi1_omegaPow (a b : RawOrd) :
    cmpTerm (.phi1 a) (.omegaPow b) = cmpOrd [.phi1 a] b := by
  conv => lhs; unfold cmpTerm

/-- Symmetry (`cmpOrd x y = (cmpOrd y x).swap`) and reflexivity (`cmpOrd x x = .eq`). -/
theorem cmp_refl_and_swap :
    ∀ n : Nat,
      (∀ x : RawOrd, listWt x ≤ n → cmpOrd x x = .eq) ∧
      (∀ a : PTerm, a.wt ≤ n → cmpTerm a a = .eq) ∧
      (∀ x y : RawOrd, listWt x + listWt y ≤ n → cmpOrd x y = (cmpOrd y x).swap) ∧
      (∀ a b : PTerm, a.wt + b.wt ≤ n → cmpTerm a b = (cmpTerm b a).swap) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hOrdRefl : ∀ x : RawOrd, listWt x ≤ n → cmpOrd x x = .eq := by
      intro x hx
      cases x with
      | nil => exact cmpOrd_nil_nil
      | cons a as =>
        rw [cmpOrd_cons_cons]
        simp only [listWt] at hx
        have ha : a.wt < n := by omega
        have has : listWt as < n := by omega
        rw [(ih a.wt ha).2.1 a (Nat.le_refl _), (ih (listWt as) has).1 as (Nat.le_refl _)]
    have hTermRefl : ∀ a : PTerm, a.wt ≤ n → cmpTerm a a = .eq := by
      intro a ha
      cases a with
      | omegaPow x =>
        rw [cmpTerm_omegaPow_omegaPow]
        simp only [PTerm.wt] at ha
        exact (ih (listWt x) (by omega)).1 x (Nat.le_refl _)
      | phi1 x =>
        rw [cmpTerm_phi1_phi1]
        simp only [PTerm.wt] at ha
        exact (ih (listWt x) (by omega)).1 x (Nat.le_refl _)
    have hOrdSwap : ∀ x y : RawOrd, listWt x + listWt y ≤ n → cmpOrd x y = (cmpOrd y x).swap := by
      intro x y hxy
      cases x with
      | nil =>
        cases y with
        | nil => simp [cmpOrd_nil_nil]
        | cons b bs => simp [cmpOrd_nil_cons, cmpOrd_cons_nil]
      | cons a as =>
        cases y with
        | nil => simp [cmpOrd_cons_nil, cmpOrd_nil_cons]
        | cons b bs =>
          rw [cmpOrd_cons_cons, cmpOrd_cons_cons]
          simp only [listWt] at hxy
          have hab : a.wt + b.wt < n := by omega
          have habs : listWt as + listWt bs < n := by omega
          have hts := (ih (a.wt + b.wt) hab).2.2.2 a b (Nat.le_refl _)
          have hos := (ih (listWt as + listWt bs) habs).2.2.1 as bs (Nat.le_refl _)
          rw [hts]
          cases cmpTerm b a <;> simp [Ordering.swap, hos]
    have hTermSwap : ∀ a b : PTerm, a.wt + b.wt ≤ n →
        cmpTerm a b = (cmpTerm b a).swap := by
      intro a b hab
      cases a with
      | omegaPow x =>
        cases b with
        | omegaPow y =>
          rw [cmpTerm_omegaPow_omegaPow, cmpTerm_omegaPow_omegaPow]
          simp only [PTerm.wt] at hab
          exact (ih (listWt x + listWt y) (by omega)).2.2.1 x y (Nat.le_refl _)
        | phi1 y =>
          rw [cmpTerm_omegaPow_phi1, cmpTerm_phi1_omegaPow]
          simp only [PTerm.wt] at hab
          have hw : listWt x + listWt [.phi1 y] < n := by
            simp only [listWt, PTerm.wt]; omega
          exact (ih _ hw).2.2.1 x [.phi1 y] (Nat.le_refl _)
      | phi1 x =>
        cases b with
        | omegaPow y =>
          rw [cmpTerm_phi1_omegaPow, cmpTerm_omegaPow_phi1]
          simp only [PTerm.wt] at hab
          have hw : listWt [.phi1 x] + listWt y < n := by
            simp only [listWt, PTerm.wt]; omega
          exact (ih _ hw).2.2.1 [.phi1 x] y (Nat.le_refl _)
        | phi1 y =>
          rw [cmpTerm_phi1_phi1, cmpTerm_phi1_phi1]
          simp only [PTerm.wt] at hab
          exact (ih (listWt x + listWt y) (by omega)).2.2.1 x y (Nat.le_refl _)
    exact ⟨hOrdRefl, hTermRefl, hOrdSwap, hTermSwap⟩

theorem cmpOrd_refl (x : RawOrd) : cmpOrd x x = .eq :=
  (cmp_refl_and_swap (listWt x)).1 x (Nat.le_refl _)

theorem cmpTerm_refl (a : PTerm) : cmpTerm a a = .eq :=
  (cmp_refl_and_swap a.wt).2.1 a (Nat.le_refl _)

theorem cmpOrd_swap (x y : RawOrd) : cmpOrd x y = (cmpOrd y x).swap :=
  (cmp_refl_and_swap (listWt x + listWt y)).2.2.1 x y (Nat.le_refl _)

theorem cmpTerm_swap (a b : PTerm) : cmpTerm a b = (cmpTerm b a).swap :=
  (cmp_refl_and_swap (a.wt + b.wt)).2.2.2 a b (Nat.le_refl _)

theorem rawLt_irrefl (x : RawOrd) : ¬ rawLt x x := by
  unfold rawLt; rw [cmpOrd_refl]; decide

theorem termLt_irrefl (a : PTerm) : ¬ termLt a a := by
  unfold termLt; rw [cmpTerm_refl]; decide

theorem cmpOrd_eq_gt_iff_lt (x y : RawOrd) : cmpOrd x y = .gt ↔ cmpOrd y x = .lt := by
  rw [cmpOrd_swap x y]
  cases cmpOrd y x <;> decide

theorem cmpTerm_eq_gt_iff_lt (a b : PTerm) :
    cmpTerm a b = .gt ↔ cmpTerm b a = .lt := by
  rw [cmpTerm_swap a b]
  cases cmpTerm b a <;> decide

/-- Equality reflection on normal-form ordinals and terms:
    `isNF x → isNF y → cmpOrd x y = .eq → x = y`. -/
theorem cmp_eq_implies_eq :
    ∀ n : Nat,
      (∀ x y : RawOrd, listWt x + listWt y ≤ n →
        isNF x = true → isNF y = true → cmpOrd x y = .eq → x = y) ∧
      (∀ a b : PTerm, a.wt + b.wt ≤ n →
        isNFTerm a = true → isNFTerm b = true → cmpTerm a b = .eq → a = b) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hOrd : ∀ x y : RawOrd, listWt x + listWt y ≤ n →
        isNF x = true → isNF y = true → cmpOrd x y = .eq → x = y := by
      intro x y hxy hx hy hcmp
      cases x with
      | nil =>
        cases y with
        | nil => rfl
        | cons b bs => rw [cmpOrd_nil_cons] at hcmp; cases hcmp
      | cons a as =>
        cases y with
        | nil => rw [cmpOrd_cons_nil] at hcmp; cases hcmp
        | cons b bs =>
          rw [cmpOrd_cons_cons] at hcmp
          have hna : isNFTerm a = true ∧ isNF as = true := by
            cases as with
            | nil => simp [isNF] at hx; exact ⟨hx, rfl⟩
            | cons a2 rest =>
              simp only [isNF, Bool.and_eq_true] at hx
              exact ⟨hx.1.1, hx.2⟩
          have hnb : isNFTerm b = true ∧ isNF bs = true := by
            cases bs with
            | nil => simp [isNF] at hy; exact ⟨hy, rfl⟩
            | cons b2 rest =>
              simp only [isNF, Bool.and_eq_true] at hy
              exact ⟨hy.1.1, hy.2⟩
          simp only [listWt] at hxy
          cases htab : cmpTerm a b with
          | lt => rw [htab] at hcmp; cases hcmp
          | gt => rw [htab] at hcmp; cases hcmp
          | eq =>
            rw [htab] at hcmp
            have haeq := (ih (a.wt + b.wt) (by omega)).2 a b (Nat.le_refl _) hna.1 hnb.1 htab
            have haseq := (ih (listWt as + listWt bs) (by omega)).1 as bs (Nat.le_refl _) hna.2 hnb.2 hcmp
            rw [haeq, haseq]
    have hTerm : ∀ a b : PTerm, a.wt + b.wt ≤ n →
        isNFTerm a = true → isNFTerm b = true → cmpTerm a b = .eq → a = b := by
      intro a b hab ha hb hcmp
      cases a with
      | omegaPow x =>
        cases b with
        | omegaPow y =>
          rw [cmpTerm_omegaPow_omegaPow] at hcmp
          simp only [isNFTerm, Bool.and_eq_true] at ha hb
          simp only [PTerm.wt] at hab
          have hxy := (ih (listWt x + listWt y) (by omega)).1 x y (Nat.le_refl _) ha.2 hb.2 hcmp
          rw [hxy]
        | phi1 y =>
          rw [cmpTerm_omegaPow_phi1] at hcmp
          simp only [isNFTerm, Bool.and_eq_true] at ha hb
          simp only [PTerm.wt] at hab
          have hnf_s : isNF [.phi1 y] = true := by simp [isNF, isNFTerm, hb]
          have hw : listWt x + listWt [.phi1 y] < n := by simp only [listWt, PTerm.wt]; omega
          have hxeq := (ih _ hw).1 x [.phi1 y] (Nat.le_refl _) ha.2 hnf_s hcmp
          rw [hxeq] at ha
          simp [notSingletonPhi1] at ha
      | phi1 x =>
        cases b with
        | omegaPow y =>
          rw [cmpTerm_phi1_omegaPow] at hcmp
          simp only [isNFTerm, Bool.and_eq_true] at ha hb
          simp only [PTerm.wt] at hab
          have hnf_s : isNF [.phi1 x] = true := by simp [isNF, isNFTerm, ha]
          have hw : listWt [.phi1 x] + listWt y < n := by simp only [listWt, PTerm.wt]; omega
          have hyeq := (ih _ hw).1 [.phi1 x] y (Nat.le_refl _) hnf_s hb.2 hcmp
          rw [← hyeq] at hb
          simp [notSingletonPhi1] at hb
        | phi1 y =>
          rw [cmpTerm_phi1_phi1] at hcmp
          simp only [isNFTerm] at ha hb
          simp only [PTerm.wt] at hab
          have hxy := (ih (listWt x + listWt y) (by omega)).1 x y (Nat.le_refl _) ha hb hcmp
          rw [hxy]
    exact ⟨hOrd, hTerm⟩

theorem cmpOrd_eq_iff {x y : RawOrd} (hx : isNF x = true) (hy : isNF y = true) :
    cmpOrd x y = .eq ↔ x = y :=
  ⟨(cmp_eq_implies_eq (listWt x + listWt y)).1 x y (Nat.le_refl _) hx hy,
   fun h => h ▸ cmpOrd_refl x⟩

theorem cmpTerm_eq_iff {a b : PTerm} (ha : isNFTerm a = true) (hb : isNFTerm b = true) :
    cmpTerm a b = .eq ↔ a = b :=
  ⟨(cmp_eq_implies_eq (a.wt + b.wt)).2 a b (Nat.le_refl _) ha hb,
   fun h => h ▸ cmpTerm_refl a⟩

/-- Transitivity of `cmpOrd` and `cmpTerm` (proved simultaneously by strong induction on total weight). -/
theorem cmp_trans :
    ∀ n : Nat,
      (∀ x y z : RawOrd, listWt x + listWt y + listWt z ≤ n →
        (cmpOrd x y = .lt → cmpOrd y z = .lt → cmpOrd x z = .lt) ∧
        (cmpOrd x y = .lt → cmpOrd y z = .eq → cmpOrd x z = .lt) ∧
        (cmpOrd x y = .eq → cmpOrd y z = .lt → cmpOrd x z = .lt) ∧
        (cmpOrd x y = .eq → cmpOrd y z = .eq → cmpOrd x z = .eq)) ∧
      (∀ a b c : PTerm, a.wt + b.wt + c.wt ≤ n →
        (cmpTerm a b = .lt → cmpTerm b c = .lt → cmpTerm a c = .lt) ∧
        (cmpTerm a b = .lt → cmpTerm b c = .eq → cmpTerm a c = .lt) ∧
        (cmpTerm a b = .eq → cmpTerm b c = .lt → cmpTerm a c = .lt) ∧
        (cmpTerm a b = .eq → cmpTerm b c = .eq → cmpTerm a c = .eq)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hOrd : ∀ x y z : RawOrd, listWt x + listWt y + listWt z ≤ n →
        (cmpOrd x y = .lt → cmpOrd y z = .lt → cmpOrd x z = .lt) ∧
        (cmpOrd x y = .lt → cmpOrd y z = .eq → cmpOrd x z = .lt) ∧
        (cmpOrd x y = .eq → cmpOrd y z = .lt → cmpOrd x z = .lt) ∧
        (cmpOrd x y = .eq → cmpOrd y z = .eq → cmpOrd x z = .eq) := by
      intro x y z hxyz
      cases x with
      | nil =>
        cases y with
        | nil =>
          cases z with
          | nil => simp [cmpOrd_nil_nil]
          | cons c cs => simp [cmpOrd_nil_nil, cmpOrd_nil_cons]
        | cons b bs =>
          cases z with
          | nil => simp [cmpOrd_nil_cons, cmpOrd_cons_nil]
          | cons c cs => simp [cmpOrd_nil_cons]
      | cons a as =>
        cases y with
        | nil => simp [cmpOrd_cons_nil]
        | cons b bs =>
          cases z with
          | nil => simp [cmpOrd_cons_nil]
          | cons c cs =>
            simp only [listWt] at hxyz
            have ht := (ih (a.wt + b.wt + c.wt) (by omega)).2 a b c (Nat.le_refl _)
            have ho := (ih (listWt as + listWt bs + listWt cs) (by omega)).1 as bs cs (Nat.le_refl _)
            rw [cmpOrd_cons_cons, cmpOrd_cons_cons, cmpOrd_cons_cons]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro h1 h2
              cases hab : cmpTerm a b <;> rw [hab] at h1
              · cases hbc : cmpTerm b c <;> rw [hbc] at h2
                · rw [ht.1 hab hbc]
                · rw [ht.2.1 hab hbc]
                · cases h2
              · cases hbc : cmpTerm b c <;> rw [hbc] at h2
                · rw [ht.2.2.1 hab hbc]
                · rw [ht.2.2.2 hab hbc]; exact ho.1 h1 h2
                · cases h2
              · cases h1
            · intro h1 h2
              cases hab : cmpTerm a b <;> rw [hab] at h1
              · cases hbc : cmpTerm b c <;> rw [hbc] at h2
                · cases h2
                · rw [ht.2.1 hab hbc]
                · cases h2
              · cases hbc : cmpTerm b c <;> rw [hbc] at h2
                · cases h2
                · rw [ht.2.2.2 hab hbc]; exact ho.2.1 h1 h2
                · cases h2
              · cases h1
            · intro h1 h2
              cases hab : cmpTerm a b <;> rw [hab] at h1
              · cases h1
              · cases hbc : cmpTerm b c <;> rw [hbc] at h2
                · rw [ht.2.2.1 hab hbc]
                · rw [ht.2.2.2 hab hbc]; exact ho.2.2.1 h1 h2
                · cases h2
              · cases h1
            · intro h1 h2
              cases hab : cmpTerm a b <;> rw [hab] at h1
              · cases h1
              · cases hbc : cmpTerm b c <;> rw [hbc] at h2
                · cases h2
                · rw [ht.2.2.2 hab hbc]; exact ho.2.2.2 h1 h2
                · cases h2
              · cases h1
    have hTerm : ∀ a b c : PTerm, a.wt + b.wt + c.wt ≤ n →
        (cmpTerm a b = .lt → cmpTerm b c = .lt → cmpTerm a c = .lt) ∧
        (cmpTerm a b = .lt → cmpTerm b c = .eq → cmpTerm a c = .lt) ∧
        (cmpTerm a b = .eq → cmpTerm b c = .lt → cmpTerm a c = .lt) ∧
        (cmpTerm a b = .eq → cmpTerm b c = .eq → cmpTerm a c = .eq) := by
      intro a b c habc
      -- Helper: lift [phi1 u] vs [phi1 v] directly to cmpOrd u v
      have hLift : ∀ u v : RawOrd, cmpOrd [.phi1 u] [.phi1 v] = cmpOrd u v := by
        intro u v
        rw [cmpOrd_cons_cons, cmpTerm_phi1_phi1]
        cases cmpOrd u v <;> simp [cmpOrd_nil_nil]
      -- Helper: for any x, y, compare via a common list representation!
      -- Notice every case (omegaPow/phi1)^3 maps to cmpOrd on (X, Y, Z) with strictly smaller total weight!
      cases a with
      | omegaPow x =>
        cases b with
        | omegaPow y =>
          cases c with
          | omegaPow z =>
            rw [cmpTerm_omegaPow_omegaPow, cmpTerm_omegaPow_omegaPow, cmpTerm_omegaPow_omegaPow]
            simp only [PTerm.wt] at habc
            exact (ih (listWt x + listWt y + listWt z) (by omega)).1 x y z (Nat.le_refl _)
          | phi1 z =>
            rw [cmpTerm_omegaPow_omegaPow, cmpTerm_omegaPow_phi1, cmpTerm_omegaPow_phi1]
            simp only [PTerm.wt] at habc
            have hw : listWt x + listWt y + listWt [.phi1 z] < n := by
              simp only [listWt, PTerm.wt]; omega
            exact (ih _ hw).1 x y [.phi1 z] (Nat.le_refl _)
        | phi1 y =>
          cases c with
          | omegaPow z =>
            rw [cmpTerm_omegaPow_phi1, cmpTerm_phi1_omegaPow, cmpTerm_omegaPow_omegaPow]
            simp only [PTerm.wt] at habc
            have hw : listWt x + listWt [.phi1 y] + listWt z < n := by
              simp only [listWt, PTerm.wt]; omega
            exact (ih _ hw).1 x [.phi1 y] z (Nat.le_refl _)
          | phi1 z =>
            rw [cmpTerm_omegaPow_phi1, cmpTerm_phi1_phi1, cmpTerm_omegaPow_phi1]
            simp only [PTerm.wt] at habc
            cases x with
            | nil => simp [cmpOrd_nil_cons]
            | cons t rest =>
              have htyz : t.wt + (PTerm.phi1 y).wt + (PTerm.phi1 z).wt < n := by
                simp only [listWt, PTerm.wt] at habc ⊢; omega
              have ht := (ih _ htyz).2 t (.phi1 y) (.phi1 z) (Nat.le_refl _)
              rw [cmpOrd_cons_cons, cmpOrd_cons_cons]
              rw [← cmpTerm_phi1_phi1 y z]
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro h1 h2
                cases hty : cmpTerm t (.phi1 y) <;> rw [hty] at h1
                · rw [ht.1 hty h2]
                · cases rest <;> simp [cmpOrd_nil_nil, cmpOrd_cons_nil] at h1
                · cases h1
              · intro h1 h2
                cases hty : cmpTerm t (.phi1 y) <;> rw [hty] at h1
                · rw [ht.2.1 hty h2]
                · cases rest <;> simp [cmpOrd_nil_nil, cmpOrd_cons_nil] at h1
                · cases h1
              · intro h1 h2
                cases hty : cmpTerm t (.phi1 y) <;> rw [hty] at h1
                · cases h1
                · rw [ht.2.2.1 hty h2]
                · cases h1
              · intro h1 h2
                cases hty : cmpTerm t (.phi1 y) <;> rw [hty] at h1
                · cases h1
                · rw [ht.2.2.2 hty h2]; exact h1
                · cases h1
      | phi1 x =>
        cases b with
        | omegaPow y =>
          cases c with
          | omegaPow z =>
            rw [cmpTerm_phi1_omegaPow, cmpTerm_omegaPow_omegaPow, cmpTerm_phi1_omegaPow]
            simp only [PTerm.wt] at habc
            have hw : listWt [.phi1 x] + listWt y + listWt z < n := by
              simp only [listWt, PTerm.wt]; omega
            exact (ih _ hw).1 [.phi1 x] y z (Nat.le_refl _)
          | phi1 z =>
            rw [cmpTerm_phi1_omegaPow, cmpTerm_omegaPow_phi1, cmpTerm_phi1_phi1]
            simp only [PTerm.wt] at habc
            cases y with
            | nil => simp [cmpOrd_cons_nil]
            | cons t rest =>
              have hxtz : (PTerm.phi1 x).wt + t.wt + (PTerm.phi1 z).wt < n := by
                simp only [listWt, PTerm.wt] at habc ⊢; omega
              have ht := (ih _ hxtz).2 (.phi1 x) t (.phi1 z) (Nat.le_refl _)
              rw [← cmpTerm_phi1_phi1 x z]
              rw [cmpOrd_cons_cons, cmpOrd_cons_cons]
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro h1 h2
                cases hxt : cmpTerm (.phi1 x) t <;> rw [hxt] at h1
                · cases htz : cmpTerm t (.phi1 z) <;> rw [htz] at h2
                  · exact ht.1 hxt htz
                  · cases rest with
                    | nil => rw [cmpOrd_nil_nil] at h2; cases h2
                    | cons _ _ => rw [cmpOrd_cons_nil] at h2; cases h2
                  · cases h2
                · cases htz : cmpTerm t (.phi1 z) <;> rw [htz] at h2
                  · exact ht.2.2.1 hxt htz
                  · cases rest with
                    | nil => rw [cmpOrd_nil_nil] at h2; cases h2
                    | cons _ _ => rw [cmpOrd_cons_nil] at h2; cases h2
                  · cases h2
                · cases h1
              · intro h1 h2
                cases hxt : cmpTerm (.phi1 x) t <;> rw [hxt] at h1
                · cases htz : cmpTerm t (.phi1 z) <;> rw [htz] at h2
                  · cases h2
                  · exact ht.2.1 hxt htz
                  · cases h2
                · cases htz : cmpTerm t (.phi1 z) <;> rw [htz] at h2
                  · cases h2
                  · cases rest with
                    | nil => rw [cmpOrd_nil_nil] at h1; cases h1
                    | cons _ _ => rw [cmpOrd_nil_cons] at h1; rw [cmpOrd_cons_nil] at h2; cases h2
                  · cases h2
                · cases h1
              · intro h1 h2
                cases hxt : cmpTerm (.phi1 x) t <;> rw [hxt] at h1
                · cases h1
                · cases htz : cmpTerm t (.phi1 z) <;> rw [htz] at h2
                  · exact ht.2.2.1 hxt htz
                  · cases rest with
                    | nil => rw [cmpOrd_nil_nil] at h2; cases h2
                    | cons _ _ => rw [cmpOrd_cons_nil] at h2; cases h2
                  · cases h2
                · cases h1
              · intro h1 h2
                cases hxt : cmpTerm (.phi1 x) t <;> rw [hxt] at h1
                · cases h1
                · cases htz : cmpTerm t (.phi1 z) <;> rw [htz] at h2
                  · cases h2
                  · exact ht.2.2.2 hxt htz
                  · cases h2
                · cases h1
        | phi1 y =>
          cases c with
          | omegaPow z =>
            rw [cmpTerm_phi1_phi1, cmpTerm_phi1_omegaPow, cmpTerm_phi1_omegaPow]
            simp only [PTerm.wt] at habc
            cases z with
            | nil => simp [cmpOrd_cons_nil]
            | cons t rest =>
              have hxyt : (PTerm.phi1 x).wt + (PTerm.phi1 y).wt + t.wt < n := by
                simp only [listWt, PTerm.wt] at habc ⊢; omega
              have ht := (ih _ hxyt).2 (.phi1 x) (.phi1 y) t (Nat.le_refl _)
              rw [← cmpTerm_phi1_phi1 x y]
              rw [cmpOrd_cons_cons, cmpOrd_cons_cons]
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro h1 h2
                cases hyt : cmpTerm (.phi1 y) t <;> rw [hyt] at h2
                · rw [ht.1 h1 hyt]
                · rw [ht.2.1 h1 hyt]
                · cases h2
              · intro h1 h2
                cases hyt : cmpTerm (.phi1 y) t <;> rw [hyt] at h2
                · cases h2
                · rw [ht.2.1 h1 hyt]
                · cases h2
              · intro h1 h2
                cases hyt : cmpTerm (.phi1 y) t <;> rw [hyt] at h2
                · rw [ht.2.2.1 h1 hyt]
                · rw [ht.2.2.2 h1 hyt]; exact h2
                · cases h2
              · intro h1 h2
                cases hyt : cmpTerm (.phi1 y) t <;> rw [hyt] at h2
                · cases h2
                · rw [ht.2.2.2 h1 hyt]; exact h2
                · cases h2
          | phi1 z =>
            rw [cmpTerm_phi1_phi1, cmpTerm_phi1_phi1, cmpTerm_phi1_phi1]
            simp only [PTerm.wt] at habc
            exact (ih (listWt x + listWt y + listWt z) (by omega)).1 x y z (Nat.le_refl _)
    exact ⟨hOrd, hTerm⟩

theorem rawLt_trans {x y z : RawOrd} (h1 : rawLt x y) (h2 : rawLt y z) : rawLt x z :=
  (cmp_trans (listWt x + listWt y + listWt z)).1 x y z (Nat.le_refl _) |>.1 h1 h2

theorem termLt_trans {a b c : PTerm} (h1 : termLt a b) (h2 : termLt b c) : termLt a c :=
  (cmp_trans (a.wt + b.wt + c.wt)).2 a b c (Nat.le_refl _) |>.1 h1 h2

theorem termLe_of_lt {a b : PTerm} (h : termLt a b) : termLe a b := Or.inl h

theorem termLt_of_le_of_lt {a b c : PTerm} (h1 : termLe a b) (h2 : termLt b c) : termLt a c := by
  rcases h1 with hlt | rfl
  · exact termLt_trans hlt h2
  · exact h2

theorem termLt_of_lt_of_le {a b c : PTerm} (h1 : termLt a b) (h2 : termLe b c) : termLt a c := by
  rcases h2 with hlt | rfl
  · exact termLt_trans h1 hlt
  · exact h1

theorem termLe_trans {a b c : PTerm} (h1 : termLe a b) (h2 : termLe b c) : termLe a c := by
  rcases h1 with h1 | rfl
  · exact Or.inl (termLt_of_lt_of_le h1 h2)
  · exact h2

theorem ordLt_irrefl (x : NFOrd) : ¬ ordLt x x := rawLt_irrefl x.val

theorem ordLt_trans {x y z : NFOrd} (h1 : ordLt x y) (h2 : ordLt y z) : ordLt x z :=
  rawLt_trans h1 h2

theorem ordLt_trichotomy (x y : NFOrd) : ordLt x y ∨ x = y ∨ ordLt y x := by
  cases h : cmpOrd x.val y.val with
  | lt => exact Or.inl h
  | eq =>
    have heq : x.val = y.val := (cmpOrd_eq_iff x.hNF y.hNF).mp h
    cases x; cases y; simp only at heq; subst heq; exact Or.inr (Or.inl rfl)
  | gt => exact Or.inr (Or.inr ((cmpOrd_eq_gt_iff_lt x.val y.val).mp h))

theorem isNF_cons_inv {t : PTerm} {ts : RawOrd} (h : isNF (t :: ts) = true) :
    isNFTerm t = true ∧ isNF ts = true ∧ ∀ s ∈ ts, termLe s t := by
  induction ts generalizing t with
  | nil =>
    simp [isNF] at h
    exact ⟨h, rfl, fun s hs => by cases hs⟩
  | cons u us ih =>
    simp only [isNF, Bool.and_eq_true] at h
    have ht : isNFTerm t = true := h.1.1
    have hut_ng : (cmpTerm u t != .gt) = true := h.1.2
    have hu_nf : isNF (u :: us) = true := h.2
    have hrec := ih hu_nf
    have hut_le : termLe u t := by
      cases hc : cmpTerm u t with
      | lt => exact Or.inl hc
      | eq => exact Or.inr ((cmpTerm_eq_iff hrec.1 ht).mp hc)
      | gt => rw [hc] at hut_ng; simp at hut_ng
    refine ⟨ht, hu_nf, ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact hut_le
    · exact termLe_trans (hrec.2.2 s hmem) hut_le

theorem isNF_cons_mk {t : PTerm} {ts : RawOrd}
    (ht : isNFTerm t = true) (hts : isNF ts = true) (hle : ∀ s ∈ ts, termLe s t) :
    isNF (t :: ts) = true := by
  cases ts with
  | nil => simp [isNF, ht]
  | cons u us =>
    simp only [isNF, Bool.and_eq_true]
    refine ⟨⟨ht, ?_⟩, hts⟩
    have hut := hle u (List.mem_cons_self ..)
    rcases hut with hlt | rfl
    · simp [termLt] at hlt; simp [hlt]
    · simp [cmpTerm_refl]

theorem isNF_mem_isNFTerm {t : PTerm} {x : RawOrd} (hx : isNF x = true) (ht : t ∈ x) :
    isNFTerm t = true := by
  induction x with
  | nil => cases ht
  | cons a as ih =>
    have h := isNF_cons_inv hx
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact h.1
    · exact ih h.2.1 hmem

/-! ### 1.3 Pure-Lean-4 Constructive Proof of `WellFounded ordLt` (`< φ₂(0)`) -/

/-- Helper: every element of `x` is `≤ t` in `termLe`. -/
def AllLe (t : PTerm) (x : RawOrd) : Prop := ∀ s ∈ x, termLe s t

/-- Step 1 (Descending-List Accessibility): if every `s < t` makes all `AllLe s` lists accessible,
    then consing `t` onto any accessible `AllLe t` normal-form list preserves accessibility. -/
private theorem acc_cons_nf {t : PTerm} (ht : isNFTerm t = true)
    (hBelow : ∀ s : NFTerm, termLt s.val t → ∀ l : NFOrd, AllLe s.val l.val → Acc ordLt l) :
    ∀ (xs : NFOrd) (hAll : AllLe t xs.val), Acc ordLt xs →
      Acc ordLt ⟨t :: xs.val, isNF_cons_mk ht xs.hNF hAll⟩ := by
  intro xs hAll hAcc
  induction hAcc with
  | intro xs _ ih =>
    apply Acc.intro
    intro u hu
    cases hv : u.val with
    | nil =>
      apply Acc.intro
      intro w hw
      unfold ordLt rawLt at hw
      rw [hv] at hw
      cases hwv : w.val <;> rw [hwv] at hw
      · rw [cmpOrd_nil_nil] at hw; cases hw
      · rw [cmpOrd_cons_nil] at hw; cases hw
    | cons s ys =>
      have hu_inv := isNF_cons_inv (hv ▸ u.hNF)
      unfold ordLt rawLt at hu
      rw [hv, cmpOrd_cons_cons] at hu
      cases hst : cmpTerm s t with
      | lt =>
        have hsAll : AllLe s u.val := by
          rw [hv]
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hmem
          · exact Or.inr rfl
          · exact hu_inv.2.2 z hmem
        exact hBelow ⟨s, hu_inv.1⟩ hst u hsAll
      | eq =>
        rw [hst] at hu
        have hseq : s = t := (cmpTerm_eq_iff hu_inv.1 ht).mp hst
        subst hseq
        let ysNF : NFOrd := ⟨ys, hu_inv.2.1⟩
        have hysLt : ordLt ysNF xs := hu
        have hysAll : AllLe s ysNF.val := hu_inv.2.2
        have hres := ih ysNF hysLt hysAll
        have heq : u = ⟨s :: ysNF.val, isNF_cons_mk ht ysNF.hNF hysAll⟩ := by
          cases u; simp only [NFOrd.mk.injEq]; exact hv
        rw [heq]
        exact hres
      | gt =>
        rw [hst] at hu; cases hu

/-- Step 2: If `Acc nfTermLt t`, then every normal-form list bounded by `t` is accessible. -/
private theorem acc_allLe_of_acc_term :
    ∀ t : NFTerm, Acc nfTermLt t → ∀ l : NFOrd, AllLe t.val l.val → Acc ordLt l := by
  intro t hAccT
  induction hAccT with
  | intro t _ ihT =>
    intro l hAll
    cases lv : l.val with
    | nil =>
      apply Acc.intro
      intro w hw
      unfold ordLt rawLt at hw
      rw [lv] at hw
      cases wv : w.val <;> rw [wv] at hw
      · rw [cmpOrd_nil_nil] at hw; cases hw
      · rw [cmpOrd_cons_nil] at hw; cases hw
    | cons a as =>
      have hl_inv := isNF_cons_inv (lv ▸ l.hNF)
      have ha_le : termLe a t.val := hAll a (lv ▸ List.mem_cons_self ..)
      rcases ha_le with hlt | heq
      · have haAll : AllLe a l.val := by
          rw [lv]
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hmem
          · exact Or.inr rfl
          · exact hl_inv.2.2 z hmem
        exact ihT ⟨a, hl_inv.1⟩ hlt l haAll
      · -- `a = t.val`: induct on length of `m` to peel all leading `t.val`s!
        have hPeel : ∀ (k : Nat) (m : NFOrd), m.val.length ≤ k → AllLe t.val m.val → Acc ordLt m := by
          intro k
          induction k with
          | zero =>
            intro m hm _
            have hnil : m.val = [] := List.eq_nil_of_length_eq_zero (by omega)
            apply Acc.intro
            intro w hw
            unfold ordLt rawLt at hw; rw [hnil] at hw
            cases wv : w.val <;> rw [wv] at hw
            · rw [cmpOrd_nil_nil] at hw; cases hw
            · rw [cmpOrd_cons_nil] at hw; cases hw
          | succ k ihk =>
            intro m hm hmAll
            cases mv : m.val with
            | nil =>
              apply Acc.intro
              intro w hw
              unfold ordLt rawLt at hw; rw [mv] at hw
              cases wv : w.val <;> rw [wv] at hw
              · rw [cmpOrd_nil_nil] at hw; cases hw
              · rw [cmpOrd_cons_nil] at hw; cases hw
            | cons b bs =>
              have hm_inv := isNF_cons_inv (mv ▸ m.hNF)
              have hb_le : termLe b t.val := hmAll b (mv ▸ List.mem_cons_self ..)
              rcases hb_le with hblt | hbeq
              · have hbAll : AllLe b m.val := by
                  rw [mv]
                  intro z hz
                  rcases List.mem_cons.mp hz with rfl | hmem
                  · exact Or.inr rfl
                  · exact hm_inv.2.2 z hmem
                exact ihT ⟨b, hm_inv.1⟩ hblt m hbAll
              · let bsNF : NFOrd := ⟨bs, hm_inv.2.1⟩
                have hbsLen : bsNF.val.length ≤ k := by rw [mv] at hm; simp at hm; omega
                have hbsAll : AllLe t.val bsNF.val := by
                  intro z hz; exact hbeq ▸ hm_inv.2.2 z hz
                have hbsAcc : Acc ordLt bsNF := ihk bsNF hbsLen hbsAll
                have hcons := acc_cons_nf t.hNF (fun s hs => ihT s hs) bsNF hbsAll hbsAcc
                have hmeq : m = ⟨t.val :: bsNF.val, isNF_cons_mk t.hNF bsNF.hNF hbsAll⟩ := by
                  cases m; simp only [NFOrd.mk.injEq]; dsimp only at mv; rw [mv, hbeq]
                rw [hmeq]
                exact hcons
        exact hPeel l.val.length l (Nat.le_refl _) hAll

/-- Corollary: if every member of a normal-form ordinal `l` is accessible, then `l` is accessible. -/
private theorem acc_ord_of_all_acc (l : NFOrd)
    (h : ∀ t : PTerm, (ht : t ∈ l.val) → Acc nfTermLt ⟨t, isNF_mem_isNFTerm l.hNF ht⟩) :
    Acc ordLt l := by
  cases lv : l.val with
  | nil =>
    apply Acc.intro
    intro w hw
    unfold ordLt rawLt at hw; rw [lv] at hw
    cases wv : w.val <;> rw [wv] at hw
    · rw [cmpOrd_nil_nil] at hw; cases hw
    · rw [cmpOrd_cons_nil] at hw; cases hw
  | cons a as =>
    have hl_inv := isNF_cons_inv (lv ▸ l.hNF)
    have hmem : a ∈ l.val := lv ▸ List.mem_cons_self ..
    have haAcc := h a hmem
    have haAll : AllLe a l.val := by
      rw [lv]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hrest
      · exact Or.inr rfl
      · exact hl_inv.2.2 z hrest
    exact acc_allLe_of_acc_term ⟨a, isNF_mem_isNFTerm l.hNF hmem⟩ haAcc l haAll

/-- Helper: singleton accessibility implies term accessibility (`[s] < [t] ↔ s < t`). -/
private theorem acc_term_of_singleton {t : NFTerm}
    (h : Acc ordLt ⟨[t.val], by simp [isNF, t.hNF]⟩) : Acc nfTermLt t := by
  have hgen : ∀ x : NFOrd, Acc ordLt x → ∀ a : NFTerm, x.val = [a.val] → Acc nfTermLt a := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro a hxa
      apply Acc.intro
      intro b hba
      let bs : NFOrd := ⟨[b.val], by simp [isNF, b.hNF]⟩
      have hlt : ordLt bs x := by
        unfold ordLt rawLt
        rw [hxa, cmpOrd_cons_cons]
        have : cmpTerm b.val a.val = .lt := hba
        rw [this]
      exact ih bs hlt b rfl
  exact hgen ⟨[t.val], by simp [isNF, t.hNF]⟩ h t rfl

/-- Step 3 (`ω^α` Accessibility): if `α` is accessible, then `omegaPow α` is accessible. -/
private theorem acc_omegaPow :
    ∀ α : NFOrd, Acc ordLt α → (hns : notSingletonPhi1 α.val = true) →
      Acc nfTermLt ⟨.omegaPow α.val, by simp [isNFTerm, hns, α.hNF]⟩ := by
  intro α hAcc
  induction hAcc with
  | intro α hInv ih =>
    intro hns
    apply Acc.intro
    intro t ht
    cases tv : t.val with
    | omegaPow β =>
      have hβ := t.hNF
      rw [tv] at hβ
      simp only [isNFTerm, Bool.and_eq_true] at hβ
      have hlt : ordLt ⟨β, hβ.2⟩ α := by
        unfold ordLt rawLt
        have : termLt (.omegaPow β) (.omegaPow α.val) := tv ▸ ht
        unfold termLt at this
        rw [cmpTerm_omegaPow_omegaPow] at this
        exact this
      have hres := ih ⟨β, hβ.2⟩ hlt hβ.1
      have hteq : t = ⟨.omegaPow β, by simp [isNFTerm, hβ.1, hβ.2]⟩ := by
        cases t; simp only [NFTerm.mk.injEq]; exact tv
      rw [hteq]
      exact hres
    | phi1 γ =>
      have hγ := t.hNF
      rw [tv] at hγ
      simp only [isNFTerm] at hγ
      let sg : NFOrd := ⟨[.phi1 γ], by simp [isNF, isNFTerm, hγ]⟩
      have hlt : ordLt sg α := by
        unfold ordLt rawLt
        have : termLt (.phi1 γ) (.omegaPow α.val) := tv ▸ ht
        unfold termLt at this
        rw [cmpTerm_phi1_omegaPow] at this
        exact this
      have hacc_sg : Acc ordLt sg := hInv sg hlt
      have hres := acc_term_of_singleton (t := ⟨.phi1 γ, by simp [isNFTerm, hγ]⟩) hacc_sg
      have hteq : t = ⟨.phi1 γ, by simp [isNFTerm, hγ]⟩ := by
        cases t; simp only [NFTerm.mk.injEq]; exact tv
      rw [hteq]
      exact hres

/-- Step 4 (`ε_α = φ₁(α)` Accessibility): if `α` is accessible, then `phi1 α` is accessible. -/
private theorem acc_phi1 :
    ∀ α : NFOrd, Acc ordLt α → Acc nfTermLt ⟨.phi1 α.val, by simp [isNFTerm, α.hNF]⟩ := by
  intro α hAcc
  induction hAcc with
  | intro α _ ih =>
    -- Prove every `t < phi1 α` is accessible by strong induction on `t.val.wt`!
    have hBelow : ∀ n : Nat, ∀ t : NFTerm, t.val.wt ≤ n →
        termLt t.val (.phi1 α.val) → Acc nfTermLt t := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ihn =>
        intro t hwt hlt
        cases tv : t.val with
        | phi1 β =>
          have hβ := t.hNF
          rw [tv] at hβ; simp only [isNFTerm] at hβ
          have hβlt : ordLt ⟨β, hβ⟩ α := by
            unfold ordLt rawLt
            have : termLt (.phi1 β) (.phi1 α.val) := tv ▸ hlt
            unfold termLt at this; rw [cmpTerm_phi1_phi1] at this; exact this
          have hres := ih ⟨β, hβ⟩ hβlt
          have hteq : t = ⟨.phi1 β, by simp [isNFTerm, hβ]⟩ := by
            cases t; simp only [NFTerm.mk.injEq]; exact tv
          rw [hteq]; exact hres
        | omegaPow γ =>
          have hγ := t.hNF
          rw [tv] at hγ; simp only [isNFTerm, Bool.and_eq_true] at hγ
          have hγlt : rawLt γ [.phi1 α.val] := by
            have : termLt (.omegaPow γ) (.phi1 α.val) := tv ▸ hlt
            unfold termLt at this; rw [cmpTerm_omegaPow_phi1] at this; exact this
          -- Every member `s ∈ γ` satisfies `termLt s (phi1 α)` and `s.wt < t.val.wt ≤ n`!
          have hAllAcc : ∀ s : PTerm, (hs : s ∈ γ) →
              Acc nfTermLt ⟨s, isNF_mem_isNFTerm hγ.2 hs⟩ := by
            intro s hs
            have hswt : s.wt < n := by
              have h1 := listWt_mem_lt hs
              rw [tv] at hwt; simp only [PTerm.wt] at hwt; omega
            have hslt : termLt s (.phi1 α.val) := by
              cases γv : γ with
              | nil => rw [γv] at hs; cases hs
              | cons u us =>
                rw [γv] at hγlt hs
                have hγinv := isNF_cons_inv (γv ▸ hγ.2)
                unfold rawLt at hγlt; rw [cmpOrd_cons_cons] at hγlt
                have hult : termLt u (.phi1 α.val) := by
                  cases hu : cmpTerm u (.phi1 α.val) with
                  | lt => exact hu
                  | eq =>
                    rw [hu] at hγlt
                    cases us with
                    | nil => rw [cmpOrd_nil_nil] at hγlt; cases hγlt
                    | cons _ _ => rw [cmpOrd_cons_nil] at hγlt; cases hγlt
                  | gt => rw [hu] at hγlt; cases hγlt
                rcases List.mem_cons.mp hs with rfl | hmem
                · exact hult
                · exact termLt_of_le_of_lt (hγinv.2.2 s hmem) hult
            exact ihn s.wt hswt ⟨s, isNF_mem_isNFTerm hγ.2 hs⟩ (Nat.le_refl _) hslt
          have hγAcc : Acc ordLt ⟨γ, hγ.2⟩ := acc_ord_of_all_acc ⟨γ, hγ.2⟩ hAllAcc
          have hres := acc_omegaPow ⟨γ, hγ.2⟩ hγAcc hγ.1
          have hteq : t = ⟨.omegaPow γ, by simp [isNFTerm, hγ.1, hγ.2]⟩ := by
            cases t; simp only [NFTerm.mk.injEq]; exact tv
          rw [hteq]; exact hres
    apply Acc.intro
    intro t ht
    exact hBelow t.val.wt t (Nat.le_refl _) ht

/-- **Theorem 1.1 (`wellFounded_ordLt`)**:
    The Veblen strict ordering `ordLt` on all normal-form ordinals below `φ₂(0)` is
    constructively **well-founded** in pure Lean 4 (ZERO axioms!). -/
theorem wellFounded_all :
    ∀ n : Nat,
      (∀ t : NFTerm, t.val.wt ≤ n → Acc nfTermLt t) ∧
      (∀ α : NFOrd, listWt α.val ≤ n → Acc ordLt α) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · intro t hwt
      cases tv : t.val with
      | omegaPow α =>
        have hα := t.hNF; rw [tv] at hα; simp only [isNFTerm, Bool.and_eq_true] at hα
        rw [tv] at hwt; simp only [PTerm.wt] at hwt
        have hAccα := (ih (listWt α) (by omega)).2 ⟨α, hα.2⟩ (Nat.le_refl _)
        have hres := acc_omegaPow ⟨α, hα.2⟩ hAccα hα.1
        have hteq : t = ⟨.omegaPow α, by simp [isNFTerm, hα.1, hα.2]⟩ := by
          cases t; simp only [NFTerm.mk.injEq]; exact tv
        rw [hteq]; exact hres
      | phi1 α =>
        have hα := t.hNF; rw [tv] at hα; simp only [isNFTerm] at hα
        rw [tv] at hwt; simp only [PTerm.wt] at hwt
        have hAccα := (ih (listWt α) (by omega)).2 ⟨α, hα⟩ (Nat.le_refl _)
        have hres := acc_phi1 ⟨α, hα⟩ hAccα
        have hteq : t = ⟨.phi1 α, by simp [isNFTerm, hα]⟩ := by
          cases t; simp only [NFTerm.mk.injEq]; exact tv
        rw [hteq]; exact hres
    · intro α hwt
      apply acc_ord_of_all_acc α
      intro t ht
      have htwt : t.wt < n := Nat.lt_of_lt_of_le (listWt_mem_lt ht) hwt
      exact (ih t.wt htwt).1 ⟨t, isNF_mem_isNFTerm α.hNF ht⟩ (Nat.le_refl _)

theorem wellFounded_ordLt : WellFounded ordLt :=
  ⟨fun α => (wellFounded_all (listWt α.val)).2 α (Nat.le_refl _)⟩

/-! ### 1.4 Ordinal Constructors (`0`, `1`, `nat`, `#`, `ω^α`, `ε_α`) & Lemma 2.3 -/

/-- `0` in Veblen normal form. -/
def O_zero : NFOrd := ⟨[], rfl⟩

/-- Raw `ω^α` absorbing `ω^(ε_β) = ε_β`. -/
def mkOmegaPowRaw : RawOrd → RawOrd
  | [.phi1 β] => [.phi1 β]
  | α         => [.omegaPow α]

theorem mkOmegaPowRaw_isNF {α : RawOrd} (hα : isNF α = true) :
    isNF (mkOmegaPowRaw α) = true := by
  cases α with
  | nil => rfl
  | cons a as =>
    cases as with
    | nil =>
      cases a with
      | phi1 β => exact hα
      | omegaPow γ =>
        simp only [mkOmegaPowRaw, isNF, isNFTerm, notSingletonPhi1, Bool.true_and]
        exact hα
    | cons b rest =>
      have hns : notSingletonPhi1 (a :: b :: rest) = true := by cases a <;> rfl
      have hraw : mkOmegaPowRaw (a :: b :: rest) = [.omegaPow (a :: b :: rest)] := by
        cases a <;> rfl
      rw [hraw]
      change (notSingletonPhi1 (a :: b :: rest) && isNF (a :: b :: rest)) = true
      rw [hns, hα]; rfl

/-- `ω^α` in normal form (absorbing `ω^(ε_β) = ε_β`). -/
def mkOmegaPow (α : NFOrd) : NFOrd :=
  ⟨mkOmegaPowRaw α.val, mkOmegaPowRaw_isNF α.hNF⟩

/-- `φ₁(α) = ε_α` in normal form. -/
def mkPhi1 (α : NFOrd) : NFOrd :=
  ⟨[.phi1 α.val], by simp [isNF, isNFTerm, α.hNF]⟩

/-- `1 = ω^0`. -/
def O_one : NFOrd := mkOmegaPow O_zero

/-- Insert a normal-form term into a normal-form list (preserving descending order). -/
def insertTerm (t : PTerm) : RawOrd → RawOrd
  | []      => [t]
  | u :: us =>
      match cmpTerm u t with
      | .gt => u :: insertTerm t us
      | _   => t :: u :: us

theorem mem_insertTerm {t x : PTerm} {l : RawOrd} :
    x ∈ insertTerm t l ↔ x = t ∨ x ∈ l := by
  induction l with
  | nil => simp [insertTerm]
  | cons u us ih =>
    simp only [insertTerm]
    cases cmpTerm u t with
    | gt =>
      simp only [List.mem_cons, ih]
      exact ⟨fun h => by rcases h with rfl | rfl | h <;> simp [*],
             fun h => by rcases h with rfl | rfl | h <;> simp [*]⟩
    | lt | eq =>
      simp only [List.mem_cons]

theorem insertTerm_isNF {t : PTerm} {l : RawOrd} (ht : isNFTerm t = true) (hl : isNF l = true) :
    isNF (insertTerm t l) = true := by
  induction l with
  | nil => simp [insertTerm, isNF, ht]
  | cons u us ih =>
    have hinv := isNF_cons_inv hl
    simp only [insertTerm]
    cases hc : cmpTerm u t with
    | gt =>
      have htu : termLt t u := (cmpTerm_eq_gt_iff_lt u t).mp hc
      apply isNF_cons_mk hinv.1 (ih hinv.2.1)
      intro s hs
      rcases mem_insertTerm.mp hs with rfl | hmem
      · exact Or.inl htu
      · exact hinv.2.2 s hmem
    | lt =>
      apply isNF_cons_mk ht hl
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact Or.inl hc
      · exact termLe_trans (hinv.2.2 s hmem) (Or.inl hc)
    | eq =>
      have hueq : u = t := (cmpTerm_eq_iff hinv.1 ht).mp hc
      apply isNF_cons_mk ht hl
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact Or.inr hueq
      · exact termLe_trans (hinv.2.2 s hmem) (Or.inr hueq)

/-- Hessenberg natural sum `a # b` via sorted merge of normal-form lists. -/
def mergeRaw : RawOrd → RawOrd → RawOrd
  | [], ys      => ys
  | x :: xs, ys => insertTerm x (mergeRaw xs ys)

theorem mergeRaw_isNF {x y : RawOrd} (hx : isNF x = true) (hy : isNF y = true) :
    isNF (mergeRaw x y) = true := by
  induction x with
  | nil => exact hy
  | cons a as ih =>
    have hinv := isNF_cons_inv hx
    exact insertTerm_isNF hinv.1 (ih hinv.2.1)

/-- Hessenberg natural sum on `NFOrd`. -/
def nsum (a b : NFOrd) : NFOrd :=
  ⟨mergeRaw a.val b.val, mergeRaw_isNF a.hNF b.hNF⟩

/-- Finite ordinal `n` (`n` copies of `1 = ω^0`). -/
def O_nat : Nat → NFOrd
  | 0     => O_zero
  | n + 1 => nsum (O_nat n) O_one

/-- `ω^e · m` (`m` copies of `ω^e`). -/
def O_omegaPowTimes (e : NFOrd) : Nat → NFOrd
  | 0     => O_zero
  | m + 1 => nsum (O_omegaPowTimes e m) (mkOmegaPow e)

/-- Iterated `ω`-exponentiation `(λ x. ω^x)^n(x)`. -/
def iterOmegaPow : Nat → NFOrd → NFOrd
  | 0,     x => x
  | n + 1, x => mkOmegaPow (iterOmegaPow n x)

/-- Maximum of two normal-form ordinals. -/
def maxOrd (a b : NFOrd) : NFOrd :=
  if ordLt a b then b else a

theorem O_zero_lt_of_nonempty {x : NFOrd} (h : x.val ≠ []) : ordLt O_zero x := by
  unfold ordLt rawLt O_zero
  cases hv : x.val with
  | nil => exact absurd hv h
  | cons a as => exact cmpOrd_nil_cons a as

theorem ordLt_insertTerm_self {t : PTerm} {l : RawOrd} (hl : isNF l = true) :
    rawLt l (insertTerm t l) := by
  induction l with
  | nil => exact cmpOrd_nil_cons t []
  | cons u us ih =>
    have hinv := isNF_cons_inv hl
    simp only [insertTerm]
    cases hc : cmpTerm u t with
    | gt =>
      unfold rawLt; rw [cmpOrd_cons_cons, cmpTerm_refl]
      exact ih hinv.2.1
    | lt =>
      unfold rawLt; rw [cmpOrd_cons_cons, hc]
    | eq =>
      unfold rawLt; rw [cmpOrd_cons_cons, hc]
      -- Now need `rawLt us (u :: us)`, i.e. `us < u :: us` since `isNF (u :: us)`!
      have hlt_cons : ∀ (a : PTerm) (as : RawOrd), isNF (a :: as) = true → rawLt as (a :: as) := by
        intro a as
        induction as generalizing a with
        | nil => intro _; exact cmpOrd_nil_cons a []
        | cons b bs ihb =>
          intro hnf
          have hi := isNF_cons_inv hnf
          unfold rawLt; rw [cmpOrd_cons_cons]
          have hba := hi.2.2 b (List.mem_cons_self ..)
          rcases hba with hlt | rfl
          · rw [hlt]
          · rw [cmpTerm_refl]; exact ihb b hi.2.1
      exact hlt_cons u us hl

theorem insertTerm_mono {t : PTerm} {x y : RawOrd}
    (ht : isNFTerm t = true) (hx : isNF x = true) (hy : isNF y = true) (hxy : rawLt x y) :
    rawLt (insertTerm t x) (insertTerm t y) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact absurd hxy (rawLt_irrefl [])
    | cons b bs =>
      have hyinv := isNF_cons_inv hy
      simp only [insertTerm]
      cases hbt : cmpTerm b t with
      | gt =>
        unfold rawLt; rw [cmpOrd_cons_cons]
        have htb : cmpTerm t b = .lt := (cmpTerm_eq_gt_iff_lt b t).mp hbt
        rw [htb]
      | lt | eq =>
        unfold rawLt; rw [cmpOrd_cons_cons, cmpTerm_refl]
        exact cmpOrd_nil_cons b bs
  | cons a as iha =>
    cases y with
    | nil => unfold rawLt at hxy; rw [cmpOrd_cons_nil] at hxy; cases hxy
    | cons b bs =>
      have hxinv := isNF_cons_inv hx
      have hyinv := isNF_cons_inv hy
      unfold rawLt at hxy; rw [cmpOrd_cons_cons] at hxy
      simp only [insertTerm]
      cases hab : cmpTerm a b with
      | gt => rw [hab] at hxy; cases hxy
      | eq =>
        rw [hab] at hxy
        have hbaeq : a = b := (cmpTerm_eq_iff hxinv.1 hyinv.1).mp hab
        subst hbaeq
        cases hat : cmpTerm a t with
        | gt =>
          unfold rawLt; rw [cmpOrd_cons_cons, cmpTerm_refl]
          exact iha hxinv.2.1 hyinv.2.1 hxy
        | lt | eq =>
          unfold rawLt; rw [cmpOrd_cons_cons, cmpTerm_refl, cmpOrd_cons_cons, cmpTerm_refl]
          exact hxy
      | lt =>
        cases hat : cmpTerm a t with
        | gt =>
          -- t < a < b, so t < b, hence cmpTerm b t = .gt!
          have hta : termLt t a := (cmpTerm_eq_gt_iff_lt a t).mp hat
          have htb : termLt t b := termLt_trans hta hab
          have hbt : cmpTerm b t = .gt := (cmpTerm_eq_gt_iff_lt b t).mpr htb
          rw [hbt]
          unfold rawLt; rw [cmpOrd_cons_cons, hab]
        | eq =>
          -- a = t < b, so b > t!
          have haeq : a = t := (cmpTerm_eq_iff hxinv.1 ht).mp hat
          subst haeq
          have hbt : cmpTerm b a = .gt := (cmpTerm_eq_gt_iff_lt b a).mpr hab
          rw [hbt]
          unfold rawLt; rw [cmpOrd_cons_cons, hab]
        | lt =>
          -- a < t, compare b vs t
          cases hbt : cmpTerm b t with
          | gt =>
            have htb : cmpTerm t b = .lt := (cmpTerm_eq_gt_iff_lt b t).mp hbt
            unfold rawLt; rw [cmpOrd_cons_cons, htb]
          | eq | lt =>
            unfold rawLt; rw [cmpOrd_cons_cons, cmpTerm_refl, cmpOrd_cons_cons, hab]

theorem mergeRaw_comm {x y : RawOrd} (hx : isNF x = true) (hy : isNF y = true) :
    mergeRaw x y = mergeRaw y x := by
  -- Helper: insertTerm commutes for any two NF terms
  have hInsComm : ∀ (a b : PTerm) (l : RawOrd), isNFTerm a = true → isNFTerm b = true →
      isNF l = true → insertTerm a (insertTerm b l) = insertTerm b (insertTerm a l) := by
    intro a b l ha hb hl
    induction l with
    | nil =>
      simp only [insertTerm]
      cases hab : cmpTerm a b with
      | lt =>
        have hba : cmpTerm b a = .gt := (cmpTerm_eq_gt_iff_lt b a).mpr hab
        rw [hba]
      | gt =>
        have hba : cmpTerm b a = .lt := (cmpTerm_eq_gt_iff_lt a b).mp hab
        rw [hba]
      | eq =>
        have heq : a = b := (cmpTerm_eq_iff ha hb).mp hab
        subst heq; rw [cmpTerm_refl]
    | cons u us ih =>
      have hinv := isNF_cons_inv hl
      simp only [insertTerm]
      cases hub : cmpTerm u b with
      | gt =>
        cases hua : cmpTerm u a with
        | gt =>
          simp only [insertTerm, hua, hub, ih hinv.2.1]
        | lt =>
          -- u < a and b < u => b < a => a > b
          have hbu : termLt b u := (cmpTerm_eq_gt_iff_lt u b).mp hub
          have hba : termLt b a := termLt_trans hbu hua
          have hab : cmpTerm a b = .gt := (cmpTerm_eq_gt_iff_lt a b).mpr hba
          simp only [insertTerm, hua, hub, hab]
        | eq =>
          have hueq : u = a := (cmpTerm_eq_iff hinv.1 ha).mp hua
          subst hueq
          simp only [insertTerm, cmpTerm_refl, hub]
      | lt =>
        cases hua : cmpTerm u a with
        | gt =>
          have hau : termLt a u := (cmpTerm_eq_gt_iff_lt u a).mp hua
          have hab : termLt a b := termLt_trans hau hub
          have hba : cmpTerm b a = .gt := (cmpTerm_eq_gt_iff_lt b a).mpr hab
          simp only [insertTerm, hua, hub, hba]
        | lt | eq =>
          simp only [insertTerm, hua, hub]
          cases hab : cmpTerm a b with
          | lt =>
            have hba : cmpTerm b a = .gt := (cmpTerm_eq_gt_iff_lt b a).mpr hab
            rw [hba]
          | gt =>
            have hba : cmpTerm b a = .lt := (cmpTerm_eq_gt_iff_lt a b).mp hab
            rw [hba]
          | eq =>
            have heq : a = b := (cmpTerm_eq_iff ha hb).mp hab
            subst heq; rw [cmpTerm_refl]
      | eq =>
        have hueq : u = b := (cmpTerm_eq_iff hinv.1 hb).mp hub
        subst hueq
        cases hua : cmpTerm u a with
        | gt =>
          simp only [insertTerm, hua, cmpTerm_refl]
        | lt =>
          have hau : cmpTerm a u = .gt := (cmpTerm_eq_gt_iff_lt a u).mpr hua
          simp only [insertTerm, hua, hau, cmpTerm_refl]
        | eq =>
          have heq : u = a := (cmpTerm_eq_iff hinv.1 ha).mp hua
          subst heq
          simp only [insertTerm, cmpTerm_refl]
  induction x generalizing y with
  | nil =>
    induction y with
    | nil => rfl
    | cons b bs ihb =>
      have hyinv := isNF_cons_inv hy
      simp only [mergeRaw] at ihb ⊢
      rw [← ihb hyinv.2.1]
      cases bs with
      | nil => rfl
      | cons c cs =>
        have hcb := hyinv.2.2 c (List.mem_cons_self ..)
        simp only [insertTerm]
        rcases hcb with hlt | rfl
        · rw [hlt]
        · rw [cmpTerm_refl]
  | cons a as iha =>
    have hxinv := isNF_cons_inv hx
    simp only [mergeRaw]
    rw [iha hxinv.2.1 hy]
    -- Need `insertTerm a (mergeRaw y as) = mergeRaw y (a :: as)`
    induction y with
    | nil =>
      simp only [mergeRaw]
      cases as with
      | nil => rfl
      | cons c cs =>
        have hca := hxinv.2.2 c (List.mem_cons_self ..)
        simp only [insertTerm]
        rcases hca with hlt | rfl
        · rw [hlt]
        · rw [cmpTerm_refl]
    | cons b bs ihb =>
      have hyinv := isNF_cons_inv hy
      simp only [mergeRaw]
      rw [hInsComm a b (mergeRaw bs as) hxinv.1 hyinv.1 (mergeRaw_isNF hyinv.2.1 hxinv.2.1)]
      rw [ihb hyinv.2.1]

/-- **Lemma 2.3(1a)**: Natural sum commutativity `a # b = b # a`. -/
theorem nsum_comm (a b : NFOrd) : nsum a b = nsum b a := by
  cases a; cases b
  simp only [nsum, NFOrd.mk.injEq]
  exact mergeRaw_comm ‹_› ‹_›

/-- **Lemma 2.3(1b)**: Strict monotonicity of `#` on the right (`b < c → a # b < a # c`). -/
theorem nsum_lt_right (a : NFOrd) {b c : NFOrd} (h : ordLt b c) :
    ordLt (nsum a b) (nsum a c) := by
  unfold ordLt nsum
  rcases a with ⟨xs, hxs⟩
  induction xs with
  | nil => exact h
  | cons t ts ih =>
    have hinv := isNF_cons_inv hxs
    simp only [mergeRaw]
    exact insertTerm_mono hinv.1 (mergeRaw_isNF hinv.2.1 b.hNF) (mergeRaw_isNF hinv.2.1 c.hNF)
      (ih hinv.2.1)

/-- **Lemma 2.3(1c)**: Strict monotonicity of `#` on the left (`a < b → a # c < b # c`). -/
theorem nsum_lt_left {a b : NFOrd} (c : NFOrd) (h : ordLt a b) :
    ordLt (nsum a c) (nsum b c) := by
  rw [nsum_comm a c, nsum_comm b c]
  exact nsum_lt_right c h

/-- **Lemma 2.3(1d)**: Adding any positive ordinal strictly increases `a < a # b`. -/
theorem lt_nsum_of_pos (a : NFOrd) {b : NFOrd} (hb : ordLt O_zero b) :
    ordLt a (nsum a b) := by
  have h0 : nsum a O_zero = a := by
    rw [nsum_comm]; cases a; rfl
  have := nsum_lt_right a hb
  rwa [h0] at this

theorem lt_nsum_one (a : NFOrd) : ordLt a (nsum a O_one) :=
  lt_nsum_of_pos a (O_zero_lt_of_nonempty (by decide))

theorem nsum_zero_left (a : NFOrd) : nsum O_zero a = a := by
  cases a; rfl

theorem nsum_zero_right (a : NFOrd) : nsum a O_zero = a := by
  rw [nsum_comm]; exact nsum_zero_left a

theorem maxOrd_ge_left (a b : NFOrd) : ordLt a (maxOrd a b) ∨ a = maxOrd a b := by
  unfold maxOrd
  by_cases h : ordLt a b
  · simp [h]
  · simp [h]

theorem maxOrd_ge_right (a b : NFOrd) : ordLt b (maxOrd a b) ∨ b = maxOrd a b := by
  unfold maxOrd
  by_cases h : ordLt a b
  · simp [h]
  · simp only [h, ↓reduceIte]
    rcases ordLt_trichotomy a b with hlt | heq | hgt
    · exact absurd hlt h
    · exact Or.inr heq.symm
    · exact Or.inl hgt

/-- Helper: characterizing `mkOmegaPow a` comparison against any principal term. -/
theorem mkOmegaPow_val_eq (a : NFOrd) :
    (∃ β : NFOrd, a.val = [.phi1 β.val] ∧ (mkOmegaPow a).val = [.phi1 β.val]) ∨
    (notSingletonPhi1 a.val = true ∧ (mkOmegaPow a).val = [.omegaPow a.val]) := by
  rcases a with ⟨xs, hxs⟩
  simp only [mkOmegaPow]
  cases xs with
  | nil => right; exact ⟨rfl, rfl⟩
  | cons t ts =>
    cases ts with
    | nil =>
      cases t with
      | omegaPow _ => right; exact ⟨rfl, rfl⟩
      | phi1 β =>
        have hβ : isNF β = true := by simpa [isNF, isNFTerm] using hxs
        left; exact ⟨⟨β, hβ⟩, rfl, rfl⟩
    | cons b rest =>
      right
      cases t <;> exact ⟨rfl, rfl⟩

/-- **Lemma 2.3(2a)**: Strict monotonicity of `ω^α` (`a < b → mkOmegaPow a < mkOmegaPow b`). -/
theorem omegaPow_lt {a b : NFOrd} (h : ordLt a b) : ordLt (mkOmegaPow a) (mkOmegaPow b) := by
  unfold ordLt rawLt at h ⊢
  rcases mkOmegaPow_val_eq a with ⟨α, ha1, ha2⟩ | ⟨_, ha2⟩ <;>
  rcases mkOmegaPow_val_eq b with ⟨β, hb1, hb2⟩ | ⟨_, hb2⟩
  · rw [ha2, hb2, ← ha1, ← hb1]; exact h
  · rw [ha2, hb2, cmpOrd_cons_cons, cmpTerm_phi1_omegaPow, ← ha1, h]
  · rw [ha2, hb2, cmpOrd_cons_cons, cmpTerm_omegaPow_phi1, ← hb1, h]
  · rw [ha2, hb2, cmpOrd_cons_cons, cmpTerm_omegaPow_omegaPow, h]

/-- **Lemma 2.3(2b)**: Strict monotonicity of `ε_α = φ₁(α)` (`a < b → mkPhi1 a < mkPhi1 b`). -/
theorem phi1_lt {a b : NFOrd} (h : ordLt a b) : ordLt (mkPhi1 a) (mkPhi1 b) := by
  unfold ordLt rawLt at h ⊢
  simp only [mkPhi1]
  rw [cmpOrd_cons_cons, cmpTerm_phi1_phi1, h]

/-- **Lemma 2.3(2c)**: `two_principals_lt` — if `a < c` and `b < c`, then `ω^a # ω^b < ω^c`! -/
theorem two_principals_lt {a b c : NFOrd} (hac : ordLt a c) (hbc : ordLt b c) :
    ordLt (nsum (mkOmegaPow a) (mkOmegaPow b)) (mkOmegaPow c) := by
  have ha : ordLt (mkOmegaPow a) (mkOmegaPow c) := omegaPow_lt hac
  have hb : ordLt (mkOmegaPow b) (mkOmegaPow c) := omegaPow_lt hbc
  have hSingle : ∀ x : NFOrd, ∃ t : PTerm, (mkOmegaPow x).val = [t] := by
    intro x
    rcases mkOmegaPow_val_eq x with ⟨β, _, h2⟩ | ⟨_, h2⟩
    · exact ⟨.phi1 β.val, h2⟩
    · exact ⟨.omegaPow x.val, h2⟩
  obtain ⟨t1, ht1⟩ := hSingle a
  obtain ⟨t2, ht2⟩ := hSingle b
  obtain ⟨t3, ht3⟩ := hSingle c
  have h13 : cmpTerm t1 t3 = .lt := by
    unfold ordLt rawLt at ha; rw [ht1, ht3, cmpOrd_cons_cons] at ha
    cases h : cmpTerm t1 t3 with
    | lt => rfl
    | eq => rw [h] at ha; simp [cmpOrd_nil_nil] at ha
    | gt => rw [h] at ha; cases ha
  have h23 : cmpTerm t2 t3 = .lt := by
    unfold ordLt rawLt at hb; rw [ht2, ht3, cmpOrd_cons_cons] at hb
    cases h : cmpTerm t2 t3 with
    | lt => rfl
    | eq => rw [h] at hb; simp [cmpOrd_nil_nil] at hb
    | gt => rw [h] at hb; cases hb
  unfold ordLt rawLt nsum
  dsimp only
  rw [ht1, ht2, ht3]
  simp only [mergeRaw, insertTerm]
  cases cmpTerm t2 t1 with
  | gt => rw [cmpOrd_cons_cons, h23]
  | lt | eq => rw [cmpOrd_cons_cons, h13]

/-- Fixed-point property: `x < ε_c → ω^x < ε_c`! -/
theorem omegaPow_lt_phi1 {x c : NFOrd} (h : ordLt x (mkPhi1 c)) :
    ordLt (mkOmegaPow x) (mkPhi1 c) := by
  have h1 := omegaPow_lt h
  have heq : mkOmegaPow (mkPhi1 c) = mkPhi1 c := by
    cases c; rfl
  rwa [heq] at h1

/-- **Lemma 2.3(2d) (`finite_exponent_wrappers`)**:
    For all `a < c`, `b < c`, and `n : Nat`,
    `(λ x. ω^x)^n (max(ε_a, ε_b) # 1) < ε_c`! -/
theorem finite_exponent_wrappers {a b c : NFOrd} (hac : ordLt a c) (hbc : ordLt b c) :
    ∀ n : Nat, ordLt (iterOmegaPow n (nsum (maxOrd (mkPhi1 a) (mkPhi1 b)) O_one)) (mkPhi1 c) := by
  intro n
  induction n with
  | zero =>
    simp only [iterOmegaPow]
    have hSinglePhi1 : ∃ m : NFOrd, maxOrd (mkPhi1 a) (mkPhi1 b) = mkPhi1 m ∧ ordLt m c := by
      unfold maxOrd
      by_cases h : ordLt (mkPhi1 a) (mkPhi1 b)
      · exact ⟨b, by simp [h], hbc⟩
      · exact ⟨a, by simp [h], hac⟩
    obtain ⟨m, hmEq, hmc⟩ := hSinglePhi1
    rw [hmEq]
    have h0c : ordLt O_zero (mkPhi1 c) := O_zero_lt_of_nonempty (by simp [mkPhi1])
    have hmc' : ordLt (mkPhi1 m) (mkPhi1 c) := phi1_lt hmc
    have hm_fix : mkOmegaPow (mkPhi1 m) = mkPhi1 m := by cases m; rfl
    have hc_fix : mkOmegaPow (mkPhi1 c) = mkPhi1 c := by cases c; rfl
    rw [← hm_fix, ← hc_fix]
    exact two_principals_lt hmc' h0c
  | succ n ih =>
    simp only [iterOmegaPow]
    exact omegaPow_lt_phi1 ih

/-- Coefficient strict monotonicity of `ω^e · m`. -/
theorem omegaPowTimes_lt_coeff (e : NFOrd) {m1 m2 : Nat} (h : m1 < m2) :
    ordLt (O_omegaPowTimes e m1) (O_omegaPowTimes e m2) := by
  have hpos : ordLt O_zero (mkOmegaPow e) := by
    apply O_zero_lt_of_nonempty
    rcases mkOmegaPow_val_eq e with ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> simp [h2]
  induction h with
  | refl =>
    simp only [O_omegaPowTimes]
    exact lt_nsum_of_pos _ hpos
  | step _ ih =>
    simp only [O_omegaPowTimes]
    exact ordLt_trans ih (lt_nsum_of_pos _ hpos)

/-- Exponent strict monotonicity of `ω^e · m` (`e1 < e2 → m2 > 0 → ω^{e1}·m1 < ω^{e2}·m2`). -/
theorem omegaPowTimes_lt_exp {e1 e2 : NFOrd} (he : ordLt e1 e2) (m1 : Nat) {m2 : Nat} (hm2 : 0 < m2) :
    ordLt (O_omegaPowTimes e1 m1) (O_omegaPowTimes e2 m2) := by
  have hSingle : ∀ x : NFOrd, ∃ t : PTerm, (mkOmegaPow x).val = [t] := by
    intro x
    rcases mkOmegaPow_val_eq x with ⟨β, _, h2⟩ | ⟨_, h2⟩
    · exact ⟨.phi1 β.val, h2⟩
    · exact ⟨.omegaPow x.val, h2⟩
  obtain ⟨t1, ht1⟩ := hSingle e1
  obtain ⟨t2, ht2⟩ := hSingle e2
  have ht12 : cmpTerm t1 t2 = .lt := by
    have hlt := omegaPow_lt he
    unfold ordLt rawLt at hlt; rw [ht1, ht2, cmpOrd_cons_cons] at hlt
    cases hc : cmpTerm t1 t2 with
    | lt => rfl
    | eq => rw [hc] at hlt; simp [cmpOrd_nil_nil] at hlt
    | gt => rw [hc] at hlt; cases hlt
  have h1 : ordLt (O_omegaPowTimes e1 m1) (mkOmegaPow e2) := by
    have hAllEq : ∀ k, ∀ s ∈ (O_omegaPowTimes e1 k).val, s = t1 := by
      intro k
      induction k with
      | zero => intro s hs; cases hs
      | succ k ihk =>
        intro s hs
        simp only [O_omegaPowTimes, nsum] at hs
        rw [mergeRaw_comm (O_omegaPowTimes e1 k).hNF (mkOmegaPow e1).hNF] at hs
        rw [ht1] at hs
        simp only [mergeRaw] at hs
        rcases mem_insertTerm.mp hs with rfl | hmem
        · rfl
        · exact ihk s hmem
    cases hv : (O_omegaPowTimes e1 m1).val with
    | nil =>
      unfold ordLt rawLt; rw [hv, ht2]; exact cmpOrd_nil_cons t2 []
    | cons a as =>
      have ha : a = t1 := hAllEq m1 a (hv ▸ List.mem_cons_self ..)
      subst ha
      unfold ordLt rawLt; rw [hv, ht2, cmpOrd_cons_cons, ht12]
  have h2 : ordLt (mkOmegaPow e2) (O_omegaPowTimes e2 m2) ∨ mkOmegaPow e2 = O_omegaPowTimes e2 m2 := by
    cases m2 with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        right
        simp only [O_omegaPowTimes, nsum_zero_left]
      | succ k' =>
        left
        have h1lt := omegaPowTimes_lt_coeff e2 (by omega : 1 < k' + 2)
        have h1eq : O_omegaPowTimes e2 1 = mkOmegaPow e2 := by
          simp only [O_omegaPowTimes, nsum_zero_left]
        rwa [h1eq] at h1lt
  rcases h2 with hlt | heq
  · exact ordLt_trans h1 hlt
  · rw [← heq]; exact h1

/-- Every finite ordinal `O_nat n` is strictly below `ω = mkOmegaPow O_one`. -/
theorem nat_lt_omega (n : Nat) : ordLt (O_nat n) (mkOmegaPow O_one) := by
  have hEq : ∀ k, O_nat k = O_omegaPowTimes O_zero k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [O_nat, O_omegaPowTimes, O_one, ih]
  rw [hEq n]
  have h01 : ordLt O_zero O_one := O_zero_lt_of_nonempty (by decide)
  have h1eq : mkOmegaPow O_one = O_omegaPowTimes O_one 1 := by
    simp [O_omegaPowTimes, nsum_zero_left]
  rw [h1eq]
  exact omegaPowTimes_lt_exp h01 n (by decide)

/-- Every `ω^b · m` for finite `b, m` is strictly below `ε₀ = mkPhi1 O_zero`. -/
theorem omegaPowTimes_nat_lt_eps0 (b m : Nat) :
    ordLt (O_omegaPowTimes (O_nat b) m) (mkPhi1 O_zero) := by
  have hb_lt : ordLt (O_nat b) (mkPhi1 O_zero) := by
    have h1 := nat_lt_omega b
    have h2 : ordLt (mkOmegaPow O_one) (mkPhi1 O_zero) := by
      apply omegaPow_lt_phi1
      have h0 : ordLt O_zero (mkPhi1 O_zero) := O_zero_lt_of_nonempty (by decide)
      exact omegaPow_lt_phi1 h0
    exact ordLt_trans h1 h2
  have h1 : ordLt (O_omegaPowTimes (O_nat b) m) (O_omegaPowTimes (mkPhi1 O_zero) 1) :=
    omegaPowTimes_lt_exp hb_lt m (by decide)
  have h2 : O_omegaPowTimes (mkPhi1 O_zero) 1 = mkPhi1 O_zero := by
    simp only [O_omegaPowTimes, nsum_zero_left]
    rfl
  rwa [h2] at h1

theorem iterOmegaPow_lt_eps0 {x : NFOrd} (h : ordLt x (mkPhi1 O_zero)) :
    ∀ d : Nat, ordLt (iterOmegaPow d x) (mkPhi1 O_zero) := by
  intro d
  induction d with
  | zero => exact h
  | succ d ih => exact omegaPow_lt_phi1 ih

/-! ## Section 2: Canonical Closed NNF Syntax `CForm`, Predicators, Ranks & Lemma 2.2 -/

/-- First-order arithmetic terms in canonical closed NNF syntax. -/
inductive CTerm where
  | num  : Nat → CTerm
  | var  : Nat → CTerm
  | succ : CTerm → CTerm
  | add  : CTerm → CTerm → CTerm
  | mul  : CTerm → CTerm → CTerm
  deriving Repr, DecidableEq

/-- Evaluate a closed term in `ℕ` (unassigned variables default to `0`). -/
def evalTerm : CTerm → Nat
  | .num n   => n
  | .var _   => 0
  | .succ t  => evalTerm t + 1
  | .add a b => evalTerm a + evalTerm b
  | .mul a b => evalTerm a * evalTerm b

/-- Substitute numeral `k` for free number variable `x` in a term. -/
def substTerm (x k : Nat) : CTerm → CTerm
  | .num n   => .num n
  | .var y   => if y == x then .num k else .var y
  | .succ t  => .succ (substTerm x k t)
  | .add a b => .add (substTerm x k a) (substTerm x k b)
  | .mul a b => .mul (substTerm x k a) (substTerm x k b)

/- Canonical closed NNF formulas `CForm` and second-order references `SetRef`
   (either a set variable `V_i` or an opaque arithmetic predicator `(pred, x, φ)`). -/
mutual
  /-- Second-order set reference: variable `V_i` or arithmetic predicator `(pred, x, φ)`. -/
  inductive SetRef where
    | var  : Nat → SetRef
    | pred : Nat → CForm → SetRef
    deriving Repr

  /-- Canonical closed NNF formula matching Definition 2.1 (`a2_nat_bi_extractor.py`). -/
  inductive CForm where
    | eq     : CTerm → CTerm → CForm
    | neq    : CTerm → CTerm → CForm
    | mem    : CTerm → SetRef → CForm
    | nmem   : CTerm → SetRef → CForm
    | conj   : CForm → CForm → CForm
    | disj   : CForm → CForm → CForm
    | allNum : Nat → CForm → CForm
    | exNum  : Nat → CForm → CForm
    | allSet : Nat → CForm → CForm
    | exSet  : Nat → CForm → CForm
    deriving Repr
end

/- Explicit `DecidableEq` for mutually inductive `SetRef` / `CForm`. -/
mutual
  def decEqSetRef : (a b : SetRef) → Decidable (a = b)
    | .var i, .var j =>
      if h : i = j then isTrue (by rw [h]) else isFalse (fun heq => h (SetRef.var.inj heq))
    | .pred x f, .pred y g =>
      match inferInstanceAs (Decidable (x = y)), decEqCForm f g with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (fun heq => h1 (SetRef.pred.inj heq).1)
      | _, isFalse h2 => isFalse (fun heq => h2 (SetRef.pred.inj heq).2)
    | .var _, .pred _ _ => isFalse (fun h => by cases h)
    | .pred _ _, .var _ => isFalse (fun h => by cases h)

  def decEqCForm : (a b : CForm) → Decidable (a = b)
    | .eq s1 t1, .eq s2 t2 =>
      if h : s1 = s2 ∧ t1 = t2 then isTrue (by rw [h.1, h.2])
      else isFalse (fun heq => h ⟨(CForm.eq.inj heq).1, (CForm.eq.inj heq).2⟩)
    | .neq s1 t1, .neq s2 t2 =>
      if h : s1 = s2 ∧ t1 = t2 then isTrue (by rw [h.1, h.2])
      else isFalse (fun heq => h ⟨(CForm.neq.inj heq).1, (CForm.neq.inj heq).2⟩)
    | .mem t1 r1, .mem t2 r2 =>
      match inferInstanceAs (Decidable (t1 = t2)), decEqSetRef r1 r2 with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (fun heq => h1 (CForm.mem.inj heq).1)
      | _, isFalse h2 => isFalse (fun heq => h2 (CForm.mem.inj heq).2)
    | .nmem t1 r1, .nmem t2 r2 =>
      match inferInstanceAs (Decidable (t1 = t2)), decEqSetRef r1 r2 with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (fun heq => h1 (CForm.nmem.inj heq).1)
      | _, isFalse h2 => isFalse (fun heq => h2 (CForm.nmem.inj heq).2)
    | .conj a1 b1, .conj a2 b2 =>
      match decEqCForm a1 a2, decEqCForm b1 b2 with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (fun heq => h1 (CForm.conj.inj heq).1)
      | _, isFalse h2 => isFalse (fun heq => h2 (CForm.conj.inj heq).2)
    | .disj a1 b1, .disj a2 b2 =>
      match decEqCForm a1 a2, decEqCForm b1 b2 with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (fun heq => h1 (CForm.disj.inj heq).1)
      | _, isFalse h2 => isFalse (fun heq => h2 (CForm.disj.inj heq).2)
    | .allNum x1 f1, .allNum x2 f2 =>
      match inferInstanceAs (Decidable (x1 = x2)), decEqCForm f1 f2 with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (fun heq => h1 (CForm.allNum.inj heq).1)
      | _, isFalse h2 => isFalse (fun heq => h2 (CForm.allNum.inj heq).2)
    | .exNum x1 f1, .exNum x2 f2 =>
      match inferInstanceAs (Decidable (x1 = x2)), decEqCForm f1 f2 with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (fun heq => h1 (CForm.exNum.inj heq).1)
      | _, isFalse h2 => isFalse (fun heq => h2 (CForm.exNum.inj heq).2)
    | .allSet x1 f1, .allSet x2 f2 =>
      match inferInstanceAs (Decidable (x1 = x2)), decEqCForm f1 f2 with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (fun heq => h1 (CForm.allSet.inj heq).1)
      | _, isFalse h2 => isFalse (fun heq => h2 (CForm.allSet.inj heq).2)
    | .exSet x1 f1, .exSet x2 f2 =>
      match inferInstanceAs (Decidable (x1 = x2)), decEqCForm f1 f2 with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (fun heq => h1 (CForm.exSet.inj heq).1)
      | _, isFalse h2 => isFalse (fun heq => h2 (CForm.exSet.inj heq).2)
    | .eq _ _, .neq _ _ | .eq _ _, .mem _ _ | .eq _ _, .nmem _ _ | .eq _ _, .conj _ _
    | .eq _ _, .disj _ _ | .eq _ _, .allNum _ _ | .eq _ _, .exNum _ _ | .eq _ _, .allSet _ _
    | .eq _ _, .exSet _ _
    | .neq _ _, .eq _ _ | .neq _ _, .mem _ _ | .neq _ _, .nmem _ _ | .neq _ _, .conj _ _
    | .neq _ _, .disj _ _ | .neq _ _, .allNum _ _ | .neq _ _, .exNum _ _ | .neq _ _, .allSet _ _
    | .neq _ _, .exSet _ _
    | .mem _ _, .eq _ _ | .mem _ _, .neq _ _ | .mem _ _, .nmem _ _ | .mem _ _, .conj _ _
    | .mem _ _, .disj _ _ | .mem _ _, .allNum _ _ | .mem _ _, .exNum _ _ | .mem _ _, .allSet _ _
    | .mem _ _, .exSet _ _
    | .nmem _ _, .eq _ _ | .nmem _ _, .neq _ _ | .nmem _ _, .mem _ _ | .nmem _ _, .conj _ _
    | .nmem _ _, .disj _ _ | .nmem _ _, .allNum _ _ | .nmem _ _, .exNum _ _ | .nmem _ _, .allSet _ _
    | .nmem _ _, .exSet _ _
    | .conj _ _, .eq _ _ | .conj _ _, .neq _ _ | .conj _ _, .mem _ _ | .conj _ _, .nmem _ _
    | .conj _ _, .disj _ _ | .conj _ _, .allNum _ _ | .conj _ _, .exNum _ _ | .conj _ _, .allSet _ _
    | .conj _ _, .exSet _ _
    | .disj _ _, .eq _ _ | .disj _ _, .neq _ _ | .disj _ _, .mem _ _ | .disj _ _, .nmem _ _
    | .disj _ _, .conj _ _ | .disj _ _, .allNum _ _ | .disj _ _, .exNum _ _ | .disj _ _, .allSet _ _
    | .disj _ _, .exSet _ _
    | .allNum _ _, .eq _ _ | .allNum _ _, .neq _ _ | .allNum _ _, .mem _ _ | .allNum _ _, .nmem _ _
    | .allNum _ _, .conj _ _ | .allNum _ _, .disj _ _ | .allNum _ _, .exNum _ _ | .allNum _ _, .allSet _ _
    | .allNum _ _, .exSet _ _
    | .exNum _ _, .eq _ _ | .exNum _ _, .neq _ _ | .exNum _ _, .mem _ _ | .exNum _ _, .nmem _ _
    | .exNum _ _, .conj _ _ | .exNum _ _, .disj _ _ | .exNum _ _, .allNum _ _ | .exNum _ _, .allSet _ _
    | .exNum _ _, .exSet _ _
    | .allSet _ _, .eq _ _ | .allSet _ _, .neq _ _ | .allSet _ _, .mem _ _ | .allSet _ _, .nmem _ _
    | .allSet _ _, .conj _ _ | .allSet _ _, .disj _ _ | .allSet _ _, .allNum _ _ | .allSet _ _, .exNum _ _
    | .allSet _ _, .exSet _ _
    | .exSet _ _, .eq _ _ | .exSet _ _, .neq _ _ | .exSet _ _, .mem _ _ | .exSet _ _, .nmem _ _
    | .exSet _ _, .conj _ _ | .exSet _ _, .disj _ _ | .exSet _ _, .allNum _ _ | .exSet _ _, .exNum _ _
    | .exSet _ _, .allSet _ _ => isFalse (fun h => by cases h)
end

instance : DecidableEq SetRef := decEqSetRef
instance : DecidableEq CForm := decEqCForm

/-- Distinguished empty predicator `EMPTY_PRED := (pred, 0, 0 ≠ 0)`. -/
def EMPTY_PRED : SetRef := .pred 0 (.neq (.num 0) (.num 0))

/-- Exact NNF dualization `neg_c` leaving stored predicators opaque. -/
def negC : CForm → CForm
  | .eq s t     => .neq s t
  | .neq s t    => .eq s t
  | .mem t r    => .nmem t r
  | .nmem t r   => .mem t r
  | .conj a b   => .disj (negC a) (negC b)
  | .disj a b   => .conj (negC a) (negC b)
  | .allNum x f => .exNum x (negC f)
  | .exNum x f  => .allNum x (negC f)
  | .allSet x f => .exSet x (negC f)
  | .exSet x f  => .allSet x (negC f)

/-- Substitute numeral `k` for free number variable `x`, leaving predicators opaque. -/
def substNumC (x k : Nat) : CForm → CForm
  | .eq s t     => .eq (substTerm x k s) (substTerm x k t)
  | .neq s t    => .neq (substTerm x k s) (substTerm x k t)
  | .mem t r    => .mem (substTerm x k t) r
  | .nmem t r   => .nmem (substTerm x k t) r
  | .conj a b   => .conj (substNumC x k a) (substNumC x k b)
  | .disj a b   => .disj (substNumC x k a) (substNumC x k b)
  | .allNum y f => if y == x then .allNum y f else .allNum y (substNumC x k f)
  | .exNum y f  => if y == x then .exNum y f else .exNum y (substNumC x k f)
  | .allSet y f => .allSet y (substNumC x k f)
  | .exSet y f  => .exSet y (substNumC x k f)

/-- Substitute predicator `P` for free set variable `X`, leaving stored predicators opaque. -/
def substSetC (X : Nat) (P : SetRef) : CForm → CForm
  | .eq s t     => .eq s t
  | .neq s t    => .neq s t
  | .mem t r    => .mem t (match r with | .var Y => if Y == X then P else .var Y | p => p)
  | .nmem t r   => .nmem t (match r with | .var Y => if Y == X then P else .var Y | p => p)
  | .conj a b   => .conj (substSetC X P a) (substSetC X P b)
  | .disj a b   => .disj (substSetC X P a) (substSetC X P b)
  | .allNum y f => .allNum y (substSetC X P f)
  | .exNum y f  => .exNum y (substSetC X P f)
  | .allSet Y f => if Y == X then .allSet Y f else .allSet Y (substSetC X P f)
  | .exSet Y f  => if Y == X then .exSet Y f else .exSet Y (substSetC X P f)

theorem negC_involutive : ∀ f : CForm, negC (negC f) = f
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .conj a b => by simp [negC, negC_involutive a, negC_involutive b]
  | .disj a b => by simp [negC, negC_involutive a, negC_involutive b]
  | .allNum _ f => by simp [negC, negC_involutive f]
  | .exNum _ f => by simp [negC, negC_involutive f]
  | .allSet _ f => by simp [negC, negC_involutive f]
  | .exSet _ f => by simp [negC, negC_involutive f]

theorem negC_substNumC (x k : Nat) : ∀ f : CForm,
    negC (substNumC x k f) = substNumC x k (negC f)
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .conj a b => by simp [negC, substNumC, negC_substNumC x k a, negC_substNumC x k b]
  | .disj a b => by simp [negC, substNumC, negC_substNumC x k a, negC_substNumC x k b]
  | .allNum y f | .exNum y f => by
    simp only [negC, substNumC]
    by_cases h : (y == x) = true <;> simp [h, negC, negC_substNumC x k f]
  | .allSet _ f | .exSet _ f => by simp [negC, substNumC, negC_substNumC x k f]

theorem negC_substSetC (X : Nat) (P : SetRef) : ∀ f : CForm,
    negC (substSetC X P f) = substSetC X P (negC f)
  | .eq _ _ | .neq _ _ => rfl
  | .mem _ r | .nmem _ r => by cases r <;> rfl
  | .conj a b => by simp [negC, substSetC, negC_substSetC X P a, negC_substSetC X P b]
  | .disj a b => by simp [negC, substSetC, negC_substSetC X P a, negC_substSetC X P b]
  | .allNum _ f | .exNum _ f => by simp [negC, substSetC, negC_substSetC X P f]
  | .allSet Y f | .exSet Y f => by
    simp only [negC, substSetC]
    by_cases h : (Y == X) = true <;> simp [h, negC, negC_substSetC X P f]

/-- `high_next(n) := 0 if n = 0 else n + 1` (Definition 2.2). -/
def highNext (n : Nat) : Nat := if n = 0 then 0 else n + 1

/-- High rank `high_rank(F)`: `0` iff `F` contains no set quantifiers (Definition 2.2). -/
def highRank : CForm → Nat
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => 0
  | .conj a b | .disj a b                     => highNext (max (highRank a) (highRank b))
  | .allNum _ f | .exNum _ f                  => highNext (highRank f)
  | .allSet _ f | .exSet _ f                  => highRank f + 1

/- Arithmetic rank `ar_rank(F)` with predicator weight `ar_rank(pred, j, φ) = ar_rank(φ)`. -/
mutual
  /-- Weight of a set reference (`0` on variables, `arRank φ` on predicators). -/
  def refRank : SetRef → Nat
    | .var _    => 0
    | .pred _ φ => arRank φ

  /-- Exact arithmetic rank matching Definition 2.2. -/
  def arRank : CForm → Nat
    | .eq _ _ | .neq _ _    => 0
    | .mem _ r | .nmem _ r  => refRank r + 1
    | .conj a b | .disj a b => max (arRank a) (arRank b) + 1
    | .allNum _ f | .exNum _ f | .allSet _ f | .exSet _ f => arRank f + 1
end

/- Predicate checking that a formula contains no free `SetRef.var` (and all stored predicators
   are arithmetic with no free set variables). -/
mutual
  /-- Set reference is a valid closed arithmetic predicator. -/
  def isArPredRef : SetRef → Bool
    | .var _    => false
    | .pred _ φ => (highRank φ == 0) && noFreeSetVar φ

  /-- Formula has no free `SetRef.var` (bound set variables allowed only beneath `allSet`/`exSet`). -/
  def noFreeSetVar : CForm → Bool
    | .eq _ _ | .neq _ _    => true
    | .mem _ r | .nmem _ r  => isArPredRef r
    | .conj a b | .disj a b => noFreeSetVar a && noFreeSetVar b
    | .allNum _ f | .exNum _ f => noFreeSetVar f
    | .allSet _ _ | .exSet _ _ => false
end

theorem highRank_negC : ∀ f : CForm, highRank (negC f) = highRank f
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .conj a b | .disj a b => by simp [negC, highRank, highRank_negC a, highRank_negC b]
  | .allNum _ f | .exNum _ f | .allSet _ f | .exSet _ f => by simp [negC, highRank, highRank_negC f]

theorem arRank_negC : ∀ f : CForm, arRank (negC f) = arRank f
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .conj a b | .disj a b => by simp [negC, arRank, arRank_negC a, arRank_negC b]
  | .allNum _ f | .exNum _ f | .allSet _ f | .exSet _ f => by simp [negC, arRank, arRank_negC f]

theorem highRank_substNumC (x k : Nat) : ∀ f : CForm,
    highRank (substNumC x k f) = highRank f
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .conj a b | .disj a b => by
    simp [substNumC, highRank, highRank_substNumC x k a, highRank_substNumC x k b]
  | .allNum y f | .exNum y f => by
    simp only [substNumC]
    by_cases h : (y == x) = true <;> simp [h, highRank, highRank_substNumC x k f]
  | .allSet _ f | .exSet _ f => by simp [substNumC, highRank, highRank_substNumC x k f]

theorem arRank_substNumC (x k : Nat) : ∀ f : CForm,
    arRank (substNumC x k f) = arRank f
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .conj a b | .disj a b => by
    simp [substNumC, arRank, arRank_substNumC x k a, arRank_substNumC x k b]
  | .allNum y f | .exNum y f => by
    simp only [substNumC]
    by_cases h : (y == x) = true <;> simp [h, arRank, arRank_substNumC x k f]
  | .allSet _ f | .exSet _ f => by simp [substNumC, arRank, arRank_substNumC x k f]

theorem highRank_substSetC (X : Nat) (P : SetRef) : ∀ f : CForm,
    highRank (substSetC X P f) = highRank f
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .conj a b | .disj a b => by
    simp [substSetC, highRank, highRank_substSetC X P a, highRank_substSetC X P b]
  | .allNum _ f | .exNum _ f => by simp [substSetC, highRank, highRank_substSetC X P f]
  | .allSet Y f | .exSet Y f => by
    simp only [substSetC]
    by_cases h : (Y == X) = true <;> simp [h, highRank, highRank_substSetC X P f]

theorem noFreeSetVar_negC : ∀ f : CForm, noFreeSetVar (negC f) = noFreeSetVar f
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .conj a b | .disj a b => by
    simp [negC, noFreeSetVar, noFreeSetVar_negC a, noFreeSetVar_negC b]
  | .allNum _ f | .exNum _ f => by simp [negC, noFreeSetVar, noFreeSetVar_negC f]
  | .allSet _ _ | .exSet _ _ => rfl

theorem noFreeSetVar_substNumC (x k : Nat) : ∀ f : CForm,
    noFreeSetVar (substNumC x k f) = noFreeSetVar f
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .conj a b | .disj a b => by
    simp [substNumC, noFreeSetVar, noFreeSetVar_substNumC x k a, noFreeSetVar_substNumC x k b]
  | .allNum y f | .exNum y f => by
    simp only [substNumC]
    by_cases h : (y == x) = true <;> simp [h, noFreeSetVar, noFreeSetVar_substNumC x k f]
  | .allSet _ _ | .exSet _ _ => rfl

/-- True closed arithmetic literal (`m = m` or `m ≠ n` for `m ≠ n`). -/
def isTrueLit : CForm → Bool
  | .eq s t  => evalTerm s == evalTerm t
  | .neq s t => evalTerm s != evalTerm t
  | _        => false

/-- False closed arithmetic literal (`m = n` for `m ≠ n`, or `m ≠ m`). -/
def isFalseLit : CForm → Bool
  | .eq s t  => evalTerm s != evalTerm t
  | .neq s t => evalTerm s == evalTerm t
  | _        => false

theorem isTrueLit_negC_iff_isFalseLit (f : CForm) :
    isTrueLit (negC f) = isFalseLit f := by
  cases f <;> rfl

theorem isFalseLit_negC_iff_isTrueLit (f : CForm) :
    isFalseLit (negC f) = isTrueLit f := by
  cases f <;> rfl

/-- Conjunctive / disjunctive classifiers at stages `s = 1` vs `s ∈ {0, 2}` (Definition 2.4). -/
def isConj1 : CForm → Bool
  | .conj _ _ | .allNum _ _ | .allSet _ _ => true
  | _ => false

def isDisj1 : CForm → Bool
  | .disj _ _ | .exNum _ _ | .exSet _ _ => true
  | _ => false

def isConj2 : CForm → Bool
  | .conj _ _ | .allNum _ _ | .allSet _ _ | .mem _ _ => true
  | _ => false

def isDisj2 : CForm → Bool
  | .disj _ _ | .exNum _ _ | .exSet _ _ | .nmem _ _ => true
  | _ => false

/-- `W0-FOR` condition for `R2(C, L, R)` (Section 2.4): `C` is `isDisj2` or a false literal. -/
def isW0For (C : CForm) : Bool :=
  isDisj2 C || isFalseLit C

theorem isConj1_negC (f : CForm) : isConj1 (negC f) = isDisj1 f := by cases f <;> rfl
theorem isDisj1_negC (f : CForm) : isDisj1 (negC f) = isConj1 f := by cases f <;> rfl
theorem isConj2_negC (f : CForm) : isConj2 (negC f) = isDisj2 f := by cases f <;> rfl
theorem isDisj2_negC (f : CForm) : isDisj2 (negC f) = isConj2 f := by cases f <;> rfl

theorem highRank_pos_disj1_or_dual {C : CForm} (h : 0 < highRank C) :
    isDisj1 C = true ∨ isDisj1 (negC C) = true := by
  cases C <;> simp [highRank, isDisj1, negC] at h ⊢

theorem ar_w0For_or_dual (C : CForm) :
    isW0For C = true ∨ isW0For (negC C) = true := by
  cases C with
  | eq s t =>
    by_cases h : evalTerm s = evalTerm t
    · right; simp [isW0For, negC, isFalseLit, h]
    · left; simp [isW0For, isFalseLit, h]
  | neq s t =>
    by_cases h : evalTerm s = evalTerm t
    · left; simp [isW0For, isFalseLit, h]
    · right; simp [isW0For, negC, isFalseLit, h]
  | mem _ _ => right; rfl
  | nmem _ _ => left; rfl
  | conj _ _ => right; rfl
  | disj _ _ => left; rfl
  | allNum _ _ => right; rfl
  | exNum _ _ => left; rfl
  | allSet _ _ => right; rfl
  | exSet _ _ => left; rfl

/-- Well-typed premise index `ξ` for Buchholz branching rules (Definition 2.2). -/
inductive Idx where
  | bit  : Bool → Idx
  | num  : Nat → Idx
  | pred : Nat → CForm → Idx
  | unit : Idx
  deriving Repr, DecidableEq

/-- Well-typedness of premise index `ξ` for a principal formula `A`. -/
def WellTypedIdx : CForm → Idx → Prop
  | .conj _ _,           .bit _    => True
  | .disj _ _,           .bit _    => True
  | .allNum _ _,         .num _    => True
  | .exNum _ _,          .num _    => True
  | .allSet _ _,         .pred _ φ => highRank φ = 0 ∧ noFreeSetVar φ = true
  | .exSet _ _,          .pred _ φ => highRank φ = 0 ∧ noFreeSetVar φ = true
  | .mem _ (.pred _ φ),  .unit     => highRank φ = 0
  | .nmem _ (.pred _ φ), .unit     => highRank φ = 0
  | _,                   _         => False

instance instDecidableWellTypedIdx (A : CForm) (ξ : Idx) : Decidable (WellTypedIdx A ξ) := by
  cases A with
  | eq _ _ | neq _ _ => cases ξ <;> exact isFalse id
  | conj _ _ | disj _ _ =>
    cases ξ with
    | bit _ => exact isTrue trivial
    | _ => exact isFalse id
  | allNum _ _ | exNum _ _ =>
    cases ξ with
    | num _ => exact isTrue trivial
    | _ => exact isFalse id
  | allSet _ _ | exSet _ _ =>
    cases ξ with
    | pred _ φ => unfold WellTypedIdx; infer_instance
    | _ => exact isFalse id
  | mem _ r | nmem _ r =>
    cases r with
    | var _ => cases ξ <;> exact isFalse id
    | pred _ φ =>
      cases ξ with
      | unit => unfold WellTypedIdx; infer_instance
      | _ => exact isFalse id

theorem wellTypedIdx_negC (A : CForm) (ξ : Idx) :
    WellTypedIdx (negC A) ξ ↔ WellTypedIdx A ξ := by
  cases A with
  | eq _ _ | neq _ _ | conj _ _ | disj _ _ | allNum _ _ | exNum _ _ | allSet _ _ | exSet _ _ =>
    cases ξ <;> simp [negC, WellTypedIdx]
  | mem _ r | nmem _ r =>
    cases r <;> cases ξ <;> simp [negC, WellTypedIdx]

/-- Exact component operator `comp_c(A, ξ)` matching Definition 2.2. -/
def compC : CForm → Idx → CForm
  | .conj a _, .bit false => a
  | .conj _ b, .bit true  => b
  | .disj a _, .bit false => a
  | .disj _ b, .bit true  => b
  | .allNum j f, .num k   => substNumC j k f
  | .exNum j f,  .num k   => substNumC j k f
  | .allSet j f, .pred x φ => substSetC j (.pred x φ) f
  | .exSet j f,  .pred x φ => substSetC j (.pred x φ) f
  | .mem t (.pred j φ), _  => substNumC j (evalTerm t) φ
  | .nmem t (.pred j φ), _ => negC (substNumC j (evalTerm t) φ)
  | f, _                   => f

/-- **Lemma 2.2(2) (`dual_part`)**: `negC (compC A ξ) = compC (negC A) ξ` for all well-typed `ξ`. -/
theorem dual_part {A : CForm} {ξ : Idx} (h : WellTypedIdx A ξ) :
    negC (compC A ξ) = compC (negC A) ξ := by
  cases A with
  | eq _ _ | neq _ _ => cases ξ <;> cases h
  | mem t r =>
    cases r with
    | var _ => cases ξ <;> cases h
    | pred j φ => cases ξ <;> simp [WellTypedIdx] at h <;> rfl
  | nmem t r =>
    cases r with
    | var _ => cases ξ <;> cases h
    | pred j φ =>
      cases ξ <;> simp [WellTypedIdx] at h
      simp [compC, negC, negC_involutive]
  | conj a b => cases ξ with
    | bit b0 => cases b0 <;> rfl
    | _ => cases h
  | disj a b => cases ξ with
    | bit b0 => cases b0 <;> rfl
    | _ => cases h
  | allNum j f => cases ξ with
    | num k => exact negC_substNumC j k f
    | _ => cases h
  | exNum j f => cases ξ with
    | num k => exact negC_substNumC j k f
    | _ => cases h
  | allSet j f => cases ξ with
    | pred x φ => exact negC_substSetC j (.pred x φ) f
    | _ => cases h
  | exSet j f => cases ξ with
    | pred x φ => exact negC_substSetC j (.pred x φ) f
    | _ => cases h

/-- **Lemma 2.2(3) (`high_part`)**:
    If `0 < highRank A` and `WellTypedIdx A ξ`, then `highRank (compC A ξ) < highRank A`. -/
theorem high_part {A : CForm} {ξ : Idx} (hPos : 0 < highRank A) (hWT : WellTypedIdx A ξ) :
    highRank (compC A ξ) < highRank A := by
  cases A with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => simp [highRank] at hPos
  | conj a b | disj a b =>
    cases ξ with
    | bit b0 =>
      simp only [highRank, highNext] at hPos ⊢
      by_cases hm : max (highRank a) (highRank b) = 0
      · simp [hm] at hPos
      · simp only [hm, ↓reduceIte] at hPos ⊢
        cases b0 <;> simp only [compC] <;> omega
    | _ => cases hWT
  | allNum j f | exNum j f =>
    cases ξ with
    | num k =>
      simp only [highRank, highNext] at hPos ⊢
      by_cases hf : highRank f = 0
      · simp [hf] at hPos
      · simp only [hf, ↓reduceIte] at hPos ⊢
        simp only [compC, highRank_substNumC]; omega
    | _ => cases hWT
  | allSet j f | exSet j f =>
    cases ξ with
    | pred x φ =>
      simp only [compC, highRank, highRank_substSetC]; omega
    | _ => cases hWT

/-- **Lemma 2.2(4) (`ar_part`)**:
    If `highRank A = 0` and `WellTypedIdx A ξ`, then `arRank (compC A ξ) < arRank A`. -/
theorem ar_part {A : CForm} {ξ : Idx} (hAr : highRank A = 0) (hWT : WellTypedIdx A ξ) :
    arRank (compC A ξ) < arRank A := by
  cases A with
  | eq _ _ | neq _ _ => cases ξ <;> cases hWT
  | mem t r =>
    cases r with
    | var _ => cases ξ <;> cases hWT
    | pred j φ =>
      cases ξ <;> simp [WellTypedIdx] at hWT
      simp only [compC, arRank, refRank, arRank_substNumC]; omega
  | nmem t r =>
    cases r with
    | var _ => cases ξ <;> cases hWT
    | pred j φ =>
      cases ξ <;> simp [WellTypedIdx] at hWT
      simp only [compC, arRank, refRank, arRank_negC, arRank_substNumC]; omega
  | conj a b | disj a b =>
    cases ξ with
    | bit b0 => cases b0 <;> simp only [compC, arRank] <;> omega
    | _ => cases hWT
  | allNum j f | exNum j f =>
    cases ξ with
    | num k => simp only [compC, arRank, arRank_substNumC]; omega
    | _ => cases hWT
  | allSet _ _ | exSet _ _ => simp [highRank] at hAr

/-- Arithmetic closure of `compC`: when `highRank A = 0` and `noFreeSetVar A = true`,
    every well-typed component also has `highRank = 0` and `noFreeSetVar = true`. -/
theorem compC_preserves_ar_closed {A : CForm} {ξ : Idx}
    (hAr : highRank A = 0) (hCl : noFreeSetVar A = true) (hWT : WellTypedIdx A ξ) :
    highRank (compC A ξ) = 0 ∧ noFreeSetVar (compC A ξ) = true := by
  cases A with
  | eq _ _ | neq _ _ => cases ξ <;> cases hWT
  | mem t r =>
    cases r with
    | var _ => cases ξ <;> cases hWT
    | pred j φ =>
      cases ξ <;> simp [WellTypedIdx] at hWT
      simp only [noFreeSetVar, isArPredRef, Bool.and_eq_true, beq_iff_eq] at hCl
      simp only [compC, highRank_substNumC, noFreeSetVar_substNumC]
      exact hCl
  | nmem t r =>
    cases r with
    | var _ => cases ξ <;> cases hWT
    | pred j φ =>
      cases ξ <;> simp [WellTypedIdx] at hWT
      simp only [noFreeSetVar, isArPredRef, Bool.and_eq_true, beq_iff_eq] at hCl
      simp only [compC, highRank_negC, highRank_substNumC, noFreeSetVar_negC, noFreeSetVar_substNumC]
      exact hCl
  | conj a b | disj a b =>
    cases ξ with
    | bit b0 =>
      simp only [highRank, highNext] at hAr
      have hmax0 : max (highRank a) (highRank b) = 0 := by
        split at hAr
        · assumption
        · omega
      simp only [noFreeSetVar, Bool.and_eq_true] at hCl
      cases b0 <;> simp only [compC] <;> exact ⟨by omega, by first | exact hCl.1 | exact hCl.2⟩
    | _ => cases hWT
  | allNum j f | exNum j f =>
    cases ξ with
    | num k =>
      simp only [highRank, highNext] at hAr
      have hf0 : highRank f = 0 := by
        split at hAr
        · assumption
        · omega
      simp only [noFreeSetVar] at hCl
      simp only [compC, highRank_substNumC, noFreeSetVar_substNumC]
      exact ⟨hf0, hCl⟩
    | _ => cases hWT
  | allSet _ _ | exSet _ _ => simp [highRank] at hAr

/-! ## Section 3: Well-Founded Tarski Semantics `holds : CForm → Prop` -/

/-- Exact Tarski truth predicate `ℕ ⊨ F` on closed arithmetic formulas (`highRank F = 0`),
    defined by well-founded recursion on `arRank F` (predicators unfold strictly via `arRank_substNumC`). -/
def holds : CForm → Prop
  | .eq s t              => evalTerm s = evalTerm t
  | .neq s t             => evalTerm s ≠ evalTerm t
  | .mem t (.pred j φ)   => holds (substNumC j (evalTerm t) φ)
  | .nmem t (.pred j φ)  => ¬ holds (substNumC j (evalTerm t) φ)
  | .mem _ (.var _)      => False
  | .nmem _ (.var _)     => False
  | .conj a b            => holds a ∧ holds b
  | .disj a b            => holds a ∨ holds b
  | .allNum j f          => ∀ k : Nat, holds (substNumC j k f)
  | .exNum j f           => ∃ k : Nat, holds (substNumC j k f)
  | .allSet _ _          => False
  | .exSet _ _           => False
termination_by f => arRank f
decreasing_by
  all_goals simp only [arRank, refRank, arRank_substNumC] <;> omega

theorem holds_of_isTrueLit {L : CForm} (h : isTrueLit L = true) : holds L := by
  cases L with
  | eq s t =>
    simp only [isTrueLit, beq_iff_eq] at h
    unfold holds; exact h
  | neq s t =>
    simp only [isTrueLit, bne_iff_ne] at h
    unfold holds; exact h
  | _ => simp [isTrueLit] at h

/-- Classical negation theorem for `holds` on closed arithmetic formulas (`highRank = 0`, `noFreeSetVar = true`). -/
theorem holds_negC_iff :
    ∀ n : Nat, ∀ F : CForm, arRank F ≤ n → highRank F = 0 → noFreeSetVar F = true →
      (holds (negC F) ↔ ¬ holds F) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F hr hAr hCl
    cases F with
    | eq s t =>
      simp only [negC]; unfold holds; exact Iff.rfl
    | neq s t =>
      simp only [negC]; unfold holds
      exact ⟨fun h hne => hne h, fun hnn => Classical.byContradiction hnn⟩
    | mem t r =>
      cases r with
      | var _ => simp [noFreeSetVar, isArPredRef] at hCl
      | pred j φ =>
        simp only [negC]; unfold holds; exact Iff.rfl
    | nmem t r =>
      cases r with
      | var _ => simp [noFreeSetVar, isArPredRef] at hCl
      | pred j φ =>
        simp only [negC]; unfold holds
        exact ⟨fun h hnot => hnot h, fun hnn => Classical.byContradiction hnn⟩
    | conj a b =>
      simp only [highRank, highNext] at hAr
      have hmax0 : max (highRank a) (highRank b) = 0 := by split at hAr <;> omega
      simp only [noFreeSetVar, Bool.and_eq_true] at hCl
      simp only [arRank] at hr
      have iha := ih (arRank a) (by omega) a (Nat.le_refl _) (by omega) hCl.1
      have ihb := ih (arRank b) (by omega) b (Nat.le_refl _) (by omega) hCl.2
      simp only [negC]; unfold holds
      constructor
      · intro hor ⟨ha, hb⟩
        rcases hor with hna | hnb
        · exact iha.mp hna ha
        · exact ihb.mp hnb hb
      · intro hnand
        cases Classical.em (holds a) with
        | inl ha => exact Or.inr (ihb.mpr (fun hb => hnand ⟨ha, hb⟩))
        | inr hna => exact Or.inl (iha.mpr hna)
    | disj a b =>
      simp only [highRank, highNext] at hAr
      have hmax0 : max (highRank a) (highRank b) = 0 := by split at hAr <;> omega
      simp only [noFreeSetVar, Bool.and_eq_true] at hCl
      simp only [arRank] at hr
      have iha := ih (arRank a) (by omega) a (Nat.le_refl _) (by omega) hCl.1
      have ihb := ih (arRank b) (by omega) b (Nat.le_refl _) (by omega) hCl.2
      simp only [negC]; unfold holds
      constructor
      · intro ⟨hna, hnb⟩ hor
        rcases hor with ha | hb
        · exact iha.mp hna ha
        · exact ihb.mp hnb hb
      · intro hnor
        exact ⟨iha.mpr (fun ha => hnor (Or.inl ha)), ihb.mpr (fun hb => hnor (Or.inr hb))⟩
    | allNum j f =>
      simp only [highRank, highNext] at hAr
      have hf0 : highRank f = 0 := by split at hAr <;> omega
      simp only [noFreeSetVar] at hCl
      simp only [arRank] at hr
      simp only [negC]; unfold holds
      constructor
      · intro ⟨k, hk⟩ hall
        have ihk := ih (arRank (substNumC j k f)) (by rw [arRank_substNumC]; omega)
          (substNumC j k f) (Nat.le_refl _) (by rw [highRank_substNumC]; exact hf0)
          (by rw [noFreeSetVar_substNumC]; exact hCl)
        rw [← negC_substNumC] at hk
        exact ihk.mp hk (hall k)
      · intro hnall
        apply Classical.byContradiction
        intro hnex
        apply hnall
        intro k
        have ihk := ih (arRank (substNumC j k f)) (by rw [arRank_substNumC]; omega)
          (substNumC j k f) (Nat.le_refl _) (by rw [highRank_substNumC]; exact hf0)
          (by rw [noFreeSetVar_substNumC]; exact hCl)
        apply Classical.byContradiction
        intro hnk
        apply hnex
        refine ⟨k, ?_⟩
        rw [← negC_substNumC]
        exact ihk.mpr hnk
    | exNum j f =>
      simp only [highRank, highNext] at hAr
      have hf0 : highRank f = 0 := by split at hAr <;> omega
      simp only [noFreeSetVar] at hCl
      simp only [arRank] at hr
      simp only [negC]; unfold holds
      constructor
      · intro hall ⟨k, hk⟩
        have ihk := ih (arRank (substNumC j k f)) (by rw [arRank_substNumC]; omega)
          (substNumC j k f) (Nat.le_refl _) (by rw [highRank_substNumC]; exact hf0)
          (by rw [noFreeSetVar_substNumC]; exact hCl)
        have hnk := hall k
        rw [← negC_substNumC] at hnk
        exact ihk.mp hnk hk
      · intro hnex k
        have ihk := ih (arRank (substNumC j k f)) (by rw [arRank_substNumC]; omega)
          (substNumC j k f) (Nat.le_refl _) (by rw [highRank_substNumC]; exact hf0)
          (by rw [noFreeSetVar_substNumC]; exact hCl)
        rw [← negC_substNumC]
        exact ihk.mpr (fun hk => hnex ⟨k, hk⟩)
    | allSet _ _ | exSet _ _ => simp [highRank] at hAr

/-- Every false conjunctive arithmetic formula (`isConj2 A`) admits a well-typed false component. -/
theorem holds_conj2_false_exists {A : CForm}
    (hC : isConj2 A = true) (hAr : highRank A = 0) (hCl : noFreeSetVar A = true)
    (hFalse : ¬ holds A) :
    ∃ ξ : Idx, WellTypedIdx A ξ ∧ ¬ holds (compC A ξ) := by
  cases A with
  | conj a b =>
    unfold holds at hFalse
    cases Classical.em (holds a) with
    | inl ha => exact ⟨.bit true, trivial, fun hb => hFalse ⟨ha, hb⟩⟩
    | inr hna => exact ⟨.bit false, trivial, hna⟩
  | allNum j f =>
    unfold holds at hFalse
    have hex : ∃ k : Nat, ¬ holds (substNumC j k f) := by
      apply Classical.byContradiction
      intro hnex
      apply hFalse
      intro k
      exact Classical.byContradiction (fun hnk => hnex ⟨k, hnk⟩)
    obtain ⟨k, hnk⟩ := hex
    exact ⟨.num k, trivial, hnk⟩
  | mem t r =>
    cases r with
    | var _ => simp [noFreeSetVar, isArPredRef] at hCl
    | pred j φ =>
      simp only [noFreeSetVar, isArPredRef, Bool.and_eq_true, beq_iff_eq] at hCl
      unfold holds at hFalse
      exact ⟨.unit, hCl.1, hFalse⟩
  | allSet _ _ => simp [highRank] at hAr
  | _ => simp [isConj2] at hC

/-- Every component of a false disjunctive arithmetic formula (`isDisj2 A`) is false. -/
theorem holds_disj2_false_comp {A : CForm} {ξ : Idx}
    (hD : isDisj2 A = true) (hAr : highRank A = 0) (hCl : noFreeSetVar A = true)
    (hWT : WellTypedIdx A ξ) (hFalse : ¬ holds A) :
    ¬ holds (compC A ξ) := by
  cases A with
  | disj a b =>
    unfold holds at hFalse
    cases ξ with
    | bit b0 =>
      cases b0
      · exact fun ha => hFalse (Or.inl ha)
      · exact fun hb => hFalse (Or.inr hb)
    | _ => cases hWT
  | exNum j f =>
    unfold holds at hFalse
    cases ξ with
    | num k => exact fun hk => hFalse ⟨k, hk⟩
    | _ => cases hWT
  | nmem t r =>
    cases r with
    | var _ => simp [noFreeSetVar, isArPredRef] at hCl
    | pred j φ =>
      cases ξ <;> simp [WellTypedIdx] at hWT
      simp only [noFreeSetVar, isArPredRef, Bool.and_eq_true, beq_iff_eq] at hCl
      unfold holds at hFalse
      simp only [compC]
      have hiff := holds_negC_iff (arRank (substNumC j (evalTerm t) φ))
        (substNumC j (evalTerm t) φ) (Nat.le_refl _)
        (by rw [highRank_substNumC]; exact hCl.1)
        (by rw [noFreeSetVar_substNumC]; exact hCl.2)
      intro hneg
      exact hFalse (hiff.mp hneg)
  | exSet _ _ => simp [highRank] at hAr
  | _ => simp [isDisj2] at hD

/-! ## Section 4: Sequent Set Algebra, Local Correctness (`LC`), and Stage 0 (`H0`) -/

/-- Sequent inclusion `Γ ⊆ Δ`. -/
def Subseq (Γ Δ : List CForm) : Prop := ∀ F ∈ Γ, F ∈ Δ

/-- Remove all occurrences of formula `A` from sequent list `Γ`. -/
def eraseF (Γ : List CForm) (A : CForm) : List CForm :=
  Γ.filter (fun x => x != A)

theorem mem_eraseF {Γ : List CForm} {A F : CForm} :
    F ∈ eraseF Γ A ↔ F ∈ Γ ∧ F ≠ A := by
  simp [eraseF, List.mem_filter, bne_iff_ne]

theorem subseq_refl (Γ : List CForm) : Subseq Γ Γ := fun _ h => h

theorem subseq_trans {Γ Δ Θ : List CForm} (h1 : Subseq Γ Δ) (h2 : Subseq Δ Θ) :
    Subseq Γ Θ := fun F hF => h2 F (h1 F hF)

/-- `invert_principal` (`Tree3A2Normalization.lean`):
    if `Γ' ⊆ c :: Γ`, then `c :: (Γ' \ {A}) ⊆ c :: (Γ \ {A})`. -/
theorem invert_principal {Γ Γ' : List CForm} {A c : CForm}
    (h : Subseq Γ' (c :: Γ)) :
    Subseq (c :: eraseF Γ' A) (c :: eraseF Γ A) := by
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hmem
  · exact List.mem_cons_self ..
  · obtain ⟨hIn, hNe⟩ := mem_eraseF.mp hmem
    rcases List.mem_cons.mp (h F hIn) with rfl | hInΓ
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_eraseF.mpr ⟨hInΓ, hNe⟩)

/-- `invert_passive` (`Tree3A2Normalization.lean`):
    if `Γ' ⊆ d :: Γ`, then `c :: (Γ' \ {A}) ⊆ d :: (c :: (Γ \ {A}))`. -/
theorem invert_passive_cons {Γ Γ' : List CForm} {A c d : CForm}
    (h : Subseq Γ' (d :: Γ)) :
    Subseq (c :: eraseF Γ' A) (d :: c :: eraseF Γ A) := by
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hmem
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · obtain ⟨hIn, hNe⟩ := mem_eraseF.mp hmem
    rcases List.mem_cons.mp (h F hIn) with rfl | hInΓ
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_eraseF.mpr ⟨hInΓ, hNe⟩))

/-- `invert_passive` for `Rep`: if `Γ' ⊆ Γ`, then `c :: (Γ' \ {A}) ⊆ c :: (Γ \ {A})`. -/
theorem invert_passive_rep {Γ Γ' : List CForm} {A c : CForm}
    (h : Subseq Γ' Γ) :
    Subseq (c :: eraseF Γ' A) (c :: eraseF Γ A) := by
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hmem
  · exact List.mem_cons_self ..
  · obtain ⟨hIn, hNe⟩ := mem_eraseF.mp hmem
    exact List.mem_cons_of_mem _ (mem_eraseF.mpr ⟨h F hIn, hNe⟩)

/-- `reduce_principal` left branch (`ξ = 0`):
    if `ΓR' ⊆ c :: ΓR`, then `(ΓL \ {¬C}) ∪ (ΓR' \ {C}) ⊆ c :: ((ΓL \ {¬C}) ∪ (ΓR \ {C}))`. -/
theorem reduce_principal_left {ΓL ΓR ΓR' : List CForm} {C c : CForm}
    (h : Subseq ΓR' (c :: ΓR)) :
    Subseq (eraseF ΓL (negC C) ++ eraseF ΓR' C) (c :: (eraseF ΓL (negC C) ++ eraseF ΓR C)) := by
  intro F hF
  rcases List.mem_append.mp hF with hL | hR
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)
  · obtain ⟨hIn, hNe⟩ := mem_eraseF.mp hR
    rcases List.mem_cons.mp (h F hIn) with rfl | hInR
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_eraseF.mpr ⟨hInR, hNe⟩))

/-- `reduce_principal` right branch (`ξ = 1`):
    `¬c :: (ΓL \ {¬C}) ⊆ ¬c :: ((ΓL \ {¬C}) ∪ (ΓR \ {C}))`. -/
theorem reduce_principal_right (ΓL ΓR : List CForm) (C c : CForm) :
    Subseq (negC c :: eraseF ΓL (negC C)) (negC c :: (eraseF ΓL (negC C) ++ eraseF ΓR C)) := by
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hL
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)

/-- `reduce_passive` for `Rep`: if `ΓR' ⊆ ΓR`, then `(ΓL \ {¬C}) ∪ (ΓR' \ {C}) ⊆ (ΓL \ {¬C}) ∪ (ΓR \ {C})`. -/
theorem reduce_passive_rep {ΓL ΓR ΓR' : List CForm} {C : CForm}
    (h : Subseq ΓR' ΓR) :
    Subseq (eraseF ΓL (negC C) ++ eraseF ΓR' C) (eraseF ΓL (negC C) ++ eraseF ΓR C) := by
  intro F hF
  rcases List.mem_append.mp hF with hL | hR
  · exact List.mem_append_left _ hL
  · obtain ⟨hIn, hNe⟩ := mem_eraseF.mp hR
    exact List.mem_append_right _ (mem_eraseF.mpr ⟨h F hIn, hNe⟩)

/-- `reduce_passive` for `Conj`/`Disj`/`Cut`:
    if `ΓR' ⊆ d :: ΓR`, then `(ΓL \ {¬C}) ∪ (ΓR' \ {C}) ⊆ d :: ((ΓL \ {¬C}) ∪ (ΓR \ {C}))`. -/
theorem reduce_passive_cons {ΓL ΓR ΓR' : List CForm} {C d : CForm}
    (h : Subseq ΓR' (d :: ΓR)) :
    Subseq (eraseF ΓL (negC C) ++ eraseF ΓR' C) (d :: (eraseF ΓL (negC C) ++ eraseF ΓR C)) :=
  reduce_principal_left h

/-- `eliminate_cut` (`Tree3A2Normalization.lean`):
    if `Γ0 ⊆ C :: Γ` and `Γ1 ⊆ negC C :: Γ`, then `(Γ1 \ {negC C}) ∪ (Γ0 \ {C}) ⊆ Γ`. -/
theorem eliminate_cut {Γ Γ0 Γ1 : List CForm} {C : CForm}
    (h0 : Subseq Γ0 (C :: Γ)) (h1 : Subseq Γ1 (negC C :: Γ)) :
    Subseq (eraseF Γ1 (negC C) ++ eraseF Γ0 C) Γ := by
  intro F hF
  rcases List.mem_append.mp hF with hL | hR
  · obtain ⟨hIn, hNe⟩ := mem_eraseF.mp hL
    rcases List.mem_cons.mp (h1 F hIn) with heq | hΓ
    · exact absurd heq hNe
    · exact hΓ
  · obtain ⟨hIn, hNe⟩ := mem_eraseF.mp hR
    rcases List.mem_cons.mp (h0 F hIn) with heq | hΓ
    · exact absurd heq hNe
    · exact hΓ

/-- Symmetric `eliminate_cut` for flipped cut orientation `C* = negC C`. -/
theorem eliminate_cut_flip {Γ Γ0 Γ1 : List CForm} {C : CForm}
    (h0 : Subseq Γ0 (C :: Γ)) (h1 : Subseq Γ1 (negC C :: Γ)) :
    Subseq (eraseF Γ0 (negC (negC C)) ++ eraseF Γ1 (negC C)) Γ := by
  rw [negC_involutive]
  intro F hF
  rcases List.mem_append.mp hF with hL | hR
  · obtain ⟨hIn, hNe⟩ := mem_eraseF.mp hL
    rcases List.mem_cons.mp (h0 F hIn) with heq | hΓ
    · exact absurd heq hNe
    · exact hΓ
  · obtain ⟨hIn, hNe⟩ := mem_eraseF.mp hR
    rcases List.mem_cons.mp (h1 F hIn) with heq | hΓ
    · exact absurd heq hNe
    · exact hΓ

/-- Buchholz rule tags matching Definition 2.4 (`Ax`, `Rep`, `Conj`, `Disj`, `Cut`). -/
inductive Rule where
  | ax   : Rule
  | rep  : Rule
  | conj : CForm → Rule
  | disj : CForm → Idx → Rule
  | cut  : CForm → Rule
  deriving Repr, DecidableEq

/-- **Definition 2.4 (Local Correctness `LC`)** at stage `isStage2 : Bool`:
    - `isStage2 = false`: Stages `H0` / `H1` (cut budget bounds `highRank C ≤ budget d`),
    - `isStage2 = true`: Stage `H2` (cut budget enforces `highRank C = 0 ∧ arRank C + 1 ≤ budget d`).
    Captures all 7 clauses of Definition 2.4 including positivity (`ord > 0` for non-`Ax`),
    sequent inclusion, cut-rank budget monotonicity, and strict Veblen ordinal descent in `ordLt`. -/
def LC (isStage2 : Bool) {Node : Type}
    (getEnd : Node → List CForm)
    (getOrd : Node → NFOrd)
    (getBudget : Node → Nat)
    (getRule : Node → Rule)
    (getChild : Node → Idx → Node)
    (d : Node) : Prop :=
  match getRule d with
  | .ax => ∃ L ∈ getEnd d, isTrueLit L = true
  | .rep =>
      ordLt O_zero (getOrd d) ∧
      ∀ ξ : Idx,
        Subseq (getEnd (getChild d ξ)) (getEnd d) ∧
        getBudget (getChild d ξ) ≤ getBudget d ∧
        ordLt (getOrd (getChild d ξ)) (getOrd d)
  | .conj A =>
      ordLt O_zero (getOrd d) ∧
      A ∈ getEnd d ∧
      isConj2 A = true ∧
      ∀ ξ : Idx, WellTypedIdx A ξ →
        Subseq (getEnd (getChild d ξ)) (compC A ξ :: getEnd d) ∧
        getBudget (getChild d ξ) ≤ getBudget d ∧
        ordLt (getOrd (getChild d ξ)) (getOrd d)
  | .disj A ζ =>
      ordLt O_zero (getOrd d) ∧
      A ∈ getEnd d ∧
      isDisj2 A = true ∧
      WellTypedIdx A ζ ∧
      ∀ ξ : Idx,
        Subseq (getEnd (getChild d ξ)) (compC A ζ :: getEnd d) ∧
        getBudget (getChild d ξ) ≤ getBudget d ∧
        ordLt (getOrd (getChild d ξ)) (getOrd d)
  | .cut C =>
      ordLt O_zero (getOrd d) ∧
      (if isStage2 then highRank C = 0 ∧ arRank C + 1 ≤ getBudget d
       else highRank C ≤ getBudget d) ∧
      Subseq (getEnd (getChild d (.bit false))) (C :: getEnd d) ∧
      Subseq (getEnd (getChild d (.bit true))) (negC C :: getEnd d) ∧
      (∀ b : Bool,
        getBudget (getChild d (.bit b)) ≤ getBudget d ∧
        ordLt (getOrd (getChild d (.bit b))) (getOrd d))

/-- A locally-correct Stage-0 (`H0`) embedding system (Propositions 2.1 & 2.2). -/
structure ValidH0System where
  Node      : Type
  WF        : Node → Prop
  endSeq    : Node → List CForm
  ord       : Node → NFOrd
  highBound : Node → Nat
  rule      : Node → Rule
  child     : Node → Idx → Node
  hLC       : ∀ h, WF h → LC false endSeq ord highBound rule child h
  hChildWF  : ∀ h ξ, WF h →
                (match rule h with
                 | .ax => True
                 | .rep => WF (child h ξ)
                 | .conj A => WellTypedIdx A ξ → WF (child h ξ)
                 | .disj _ _ => WF (child h ξ)
                 | .cut _ => ∀ b : Bool, WF (child h (.bit b)))
  hOrdEps0  : ∀ h, WF h → ordLt (ord h) (mkPhi1 O_zero)

/-! ### 4.1 Concrete Instantiation of Stage 0 (`ConcreteH0`) Covering `Ax`, `Id`, `CA`, `IA`, Propositional/Quantifier/Cut & Natural-Order `barNatPi11` (`BI`) -/

/-- Natural-order bar-induction (`barNatPi11`) data bundled with its verified step derivation:
    models `BI` on the strict natural order `<` (`j < k`) where the step branch derives
    `Γ ∪ {val(k), counter(k)}` from recursive predecessor `val(j)` (`j < k`) and closes
    every `j ≥ k` branch directly by `AxNode` via the gap literal `j + 1 + g ≠ k`. -/
inductive ConcreteH0 where
  /-- Leaf axiom node with a true closed arithmetic literal (`ord = 0`). -/
  | axNode   : List CForm → ConcreteH0
  /-- Identity expansion `Id(Γ, A)` for arithmetic `A` with `{A, negC A} ⊆ Γ` (`ord = 2*arRank A + 2`). -/
  | idNode   : List CForm → CForm → ConcreteH0
  /-- Second half of identity expansion `IdStep(Γ, A, ξ)` (`ord = 2*arRank A + 1`). -/
  | idStep   : List CForm → CForm → Idx → ConcreteH0
  /-- Comprehension axiom `CA` witness instantiation (`ord = ω + 2`, steps via `Disj P` → `Id`). -/
  | caNode   : List CForm → Nat → CForm → ConcreteH0
  /-- Arithmetic induction chain `IA_Chain(Γ, negStep, P, n)` (`ord = 2*arRank(0∈P) + 3 + 2*n`). -/
  | iaChain  : List CForm → CForm → SetRef → Nat → ConcreteH0
  /-- Induction step split `IA_And(Γ, negStep, P, n)` (`ord = 2*arRank(0∈P) + 2 + 2*n`). -/
  | iaAnd    : List CForm → CForm → SetRef → Nat → ConcreteH0
  /-- Raw `And` rule (`Conj`). -/
  | rawAnd   : List CForm → CForm → CForm → ConcreteH0 → ConcreteH0 → ConcreteH0
  /-- Raw `Or0`/`Or1` rule (`Disj`). -/
  | rawOr    : List CForm → CForm → CForm → Bool → ConcreteH0 → ConcreteH0
  /-- Raw `All` rule (`Conj` with parameterized premise for every well-typed `ξ`). -/
  | rawAll   : List CForm → CForm → (Idx → ConcreteH0) → Nat → Nat → ConcreteH0
  /-- Raw `Exists` rule (`Disj` with witness `ζ`). -/
  | rawEx    : List CForm → CForm → Idx → ConcreteH0 → ConcreteH0
  /-- Raw `Cut` rule (`Cut`). -/
  | rawCut   : List CForm → CForm → ConcreteH0 → ConcreteH0 → ConcreteH0
  /-- Natural-order `barNatPi11` (`BI`) root at target `k : Nat`, stepping to `unfoldBI`
      with ordinal drop `ω^{b+2}·(h+3) → ω^{b+1}·((h+6)*(k+1)+1)`. -/
  | biRoot   : List CForm → (Nat → CForm) → (Nat → ConcreteH0) → Nat → Nat → Nat → ConcreteH0
  /-- `UnfoldBI` at current stage `k`: cuts on `counter_k = ∀ j < k, val(j) → ...`
      descending either into the step derivation (`ω^{b+1}·(h+2)`) or `counterBI k` (`ω^{b+1}·((h+6)*k+5)`). -/
  | unfoldBI : List CForm → (Nat → CForm) → (Nat → ConcreteH0) → Nat → Nat → Nat → ConcreteH0
  /-- `CounterBI` at `k`: opens `∀ j` (`Conj` on `allNum 0`), branching on `j ≥ k` (`axNode`)
      vs `j < k` (`counterBI_lt k j`, ordinal `ω^{b+1}·((h+6)*k+3)`). -/
  | counterBI : List CForm → (Nat → CForm) → (Nat → ConcreteH0) → Nat → Nat → Nat → ConcreteH0
  /-- `CounterBI_lt` at `j < k`: cuts on `val(j)`, sending `0 ↦ unfoldBI j` (strictly smaller
      ordinal `ω^{b+1}·((h+6)*(j+1)+1) < ω^{b+1}·((h+6)*k+3)`) and `1 ↦ idNode` (ordinal `< ω`). -/
  | counterBI_lt : List CForm → (Nat → CForm) → (Nat → ConcreteH0) → Nat → Nat → Nat → Nat → ConcreteH0

/-- Helper: `counterForm val k` represents `∃ j, j < k ∧ ¬val(j)` whose dual is `∀ j, (j ≥ k) ∨ val(j)`.
    For clean natural-order unfolding, we represent `¬counter_k` as `allNum 0 (disj (neq (num 0) (num 0)) ...)`
    Wait: for exact component matching `compC (allNum x F) (num j)`, we encode `barCounterBody` as
    `∀ j, (j + 1 + 0 ≠ k) ∨ val(j)`? Even cleaner: `val` is a closed family `Nat → CForm`, so we use
    a concrete `counterBI` formula `barAll val k` where `compC` at `j` produces `barBranch k j`! -/
def gapLit (j k : Nat) : CForm := .neq (.add (.num j) (.num 1)) (.num k)

/-- For `j ≥ k`, `j + 1 ≠ k` is a true closed arithmetic literal! -/
theorem gapLit_true_of_ge {j k : Nat} (h : k ≤ j) : isTrueLit (gapLit j k) = true := by
  simp only [gapLit, isTrueLit, evalTerm, bne_iff_ne]
  omega

/-- Concrete `H0` metric `(biDepth, height)` matching `proof_metrics` in Section 2.3. -/
def ConcreteH0.biDepth : ConcreteH0 → Nat
  | .axNode _ | .idNode _ _ | .idStep _ _ _ | .caNode _ _ _
  | .iaChain _ _ _ _ | .iaAnd _ _ _ _ => 0
  | .rawAnd _ _ _ p q | .rawCut _ _ p q => max p.biDepth q.biDepth
  | .rawOr _ _ _ _ p | .rawEx _ _ _ p => p.biDepth
  | .rawAll _ _ _ b _ => b
  | .biRoot _ _ _ b _ _ => b + 1
  | .unfoldBI _ _ _ b _ _ | .counterBI _ _ _ b _ _ | .counterBI_lt _ _ _ b _ _ _ => b

def ConcreteH0.height : ConcreteH0 → Nat
  | .axNode _ | .idNode _ _ | .idStep _ _ _ | .caNode _ _ _
  | .iaChain _ _ _ _ | .iaAnd _ _ _ _ => 0
  | .rawAnd _ _ _ p q | .rawCut _ _ p q => 1 + max p.height q.height
  | .rawOr _ _ _ _ p | .rawEx _ _ _ p => 1 + p.height
  | .rawAll _ _ _ _ h => h + 1
  | .biRoot _ _ _ _ h _ => h + 1
  | .unfoldBI _ _ _ _ h _ | .counterBI _ _ _ _ h _ | .counterBI_lt _ _ _ _ h _ _ => h

/-- Exact Veblen ordinal of `ConcreteH0` matching Table 2.1 (`< ε₀`). -/
def ConcreteH0.ord : ConcreteH0 → NFOrd
  | .axNode _ => O_zero
  | .idNode _ A => O_nat (2 * arRank A + 2)
  | .idStep _ A _ => O_nat (2 * arRank A + 1)
  | .caNode _ _ _ => nsum (mkOmegaPow O_one) (O_nat 2)
  | .iaChain _ _ P n => O_nat (2 * (refRank P + 1) + 3 + 2 * n)
  | .iaAnd _ _ P n => O_nat (2 * (refRank P + 1) + 2 + 2 * n)
  | h@(.rawAnd _ _ _ _ _) | h@(.rawOr _ _ _ _ _) | h@(.rawAll _ _ _ _ _)
  | h@(.rawEx _ _ _ _) | h@(.rawCut _ _ _ _) =>
      O_omegaPowTimes (O_nat (h.biDepth + 1)) (h.height + 2)
  | .biRoot _ _ _ b h _ => O_omegaPowTimes (O_nat (b + 2)) (h + 3)
  | .unfoldBI _ _ _ b h k => O_omegaPowTimes (O_nat (b + 1)) ((h + 6) * (k + 1) + 1)
  | .counterBI _ _ _ b h k => O_omegaPowTimes (O_nat (b + 1)) ((h + 6) * k + 5)
  | .counterBI_lt _ _ _ b h k _ => O_omegaPowTimes (O_nat (b + 1)) ((h + 6) * k + 3)

/-- Exact ordinal strict decrease for `ConcreteH0` natural-order `BI` unfolding (Table 2.1 & Prop 2.2(5)):
    1. `biRoot → unfoldBI k`: `ω^{b+1}·((h+6)(k+1)+1) < ω^{b+2}·(h+3)`
    2. `unfoldBI k → step`: `ω^{b+1}·(h+2) < ω^{b+1}·((h+6)(k+1)+1)`
    3. `unfoldBI k → counterBI k`: `ω^{b+1}·((h+6)k+5) < ω^{b+1}·((h+6)(k+1)+1)`
    4. `counterBI k → counterBI_lt k j`: `ω^{b+1}·((h+6)k+3) < ω^{b+1}·((h+6)k+5)`
    5. `counterBI_lt k j → unfoldBI j` (`j < k`): `ω^{b+1}·((h+6)(j+1)+1) < ω^{b+1}·((h+6)k+3)`
    6. `counterBI_lt k j → idNode` (`< ω ≤ ω^{b+1}·((h+6)k+3)`). -/
theorem nat_ord_lt {m n : Nat} (h : m < n) : ordLt (O_nat m) (O_nat n) := by
  induction h with
  | refl => exact lt_nsum_one _
  | step _ ih => exact ordLt_trans ih (lt_nsum_one _)

theorem bi_unfolding_ordinals (b h k j : Nat) (hjk : j < k) :
    ordLt (O_omegaPowTimes (O_nat (b + 1)) ((h + 6) * (k + 1) + 1))
          (O_omegaPowTimes (O_nat (b + 2)) (h + 3)) ∧
    ordLt (O_omegaPowTimes (O_nat (b + 1)) (h + 2))
          (O_omegaPowTimes (O_nat (b + 1)) ((h + 6) * (k + 1) + 1)) ∧
    ordLt (O_omegaPowTimes (O_nat (b + 1)) ((h + 6) * k + 5))
          (O_omegaPowTimes (O_nat (b + 1)) ((h + 6) * (k + 1) + 1)) ∧
    ordLt (O_omegaPowTimes (O_nat (b + 1)) ((h + 6) * k + 3))
          (O_omegaPowTimes (O_nat (b + 1)) ((h + 6) * k + 5)) ∧
    ordLt (O_omegaPowTimes (O_nat (b + 1)) ((h + 6) * (j + 1) + 1))
          (O_omegaPowTimes (O_nat (b + 1)) ((h + 6) * k + 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact omegaPowTimes_lt_exp (nat_ord_lt (by omega)) _ (by omega)
  · apply omegaPowTimes_lt_coeff
    have : h + 6 ≤ (h + 6) * (k + 1) := Nat.le_mul_of_pos_right (h + 6) (Nat.succ_pos k)
    omega
  · apply omegaPowTimes_lt_coeff
    rw [Nat.mul_add, Nat.mul_one]; omega
  · exact omegaPowTimes_lt_coeff _ (by omega)
  · apply omegaPowTimes_lt_coeff
    have hle : (h + 6) * (j + 1) ≤ (h + 6) * k := Nat.mul_le_mul_left (h + 6) (by omega)
    omega

/-- Exact ordinal strict decrease for `Id` (`2*arRank A + 2 → 2*arRank A + 1 → 2*arRank(comp) + 2`). -/
theorem id_unfolding_ordinals {A : CForm} {ξ : Idx}
    (hAr : highRank A = 0) (hWT : WellTypedIdx A ξ) :
    ordLt (O_nat (2 * arRank A + 1)) (O_nat (2 * arRank A + 2)) ∧
    ordLt (O_nat (2 * arRank (compC A ξ) + 2)) (O_nat (2 * arRank A + 1)) := by
  have hpart := ar_part hAr hWT
  exact ⟨nat_ord_lt (by omega), nat_ord_lt (by omega)⟩

/-- Exact ordinal strict decrease for `IA` induction chain (`2*r + 3 + 2n → 2*r + 2 + 2n → 2*r + 3 + 2(n-1)`). -/
theorem ia_chain_ordinals (rP n : Nat) (hn : 0 < n) :
    ordLt (O_nat (2 * rP + 2 + 2 * n)) (O_nat (2 * rP + 3 + 2 * n)) ∧
    ordLt (O_nat (2 * rP + 3 + 2 * (n - 1))) (O_nat (2 * rP + 2 + 2 * n)) ∧
    ordLt (O_nat (2 * rP + 2)) (O_nat (2 * rP + 2 + 2 * n)) :=
  ⟨nat_ord_lt (by omega), nat_ord_lt (by omega), nat_ord_lt (by omega)⟩

/-- Exact ordinal strict decrease for `CA` (`ω + 7 → ω + 6 → 2*r + 8 → ... → 2*r + 2`). -/
theorem ca_chain_ordinals (r : Nat) :
    ordLt (nsum (mkOmegaPow O_one) (O_nat 6)) (nsum (mkOmegaPow O_one) (O_nat 7)) ∧
    ordLt (O_nat (2 * r + 8)) (nsum (mkOmegaPow O_one) (O_nat 6)) ∧
    ordLt (O_nat (2 * r + 2)) (O_nat (2 * r + 8)) := by
  refine ⟨nsum_lt_right _ (nat_ord_lt (by omega)), ?_, nat_ord_lt (by omega)⟩
  have h1 := nat_lt_omega (2 * r + 8)
  have h2 := lt_nsum_of_pos (mkOmegaPow O_one) (nat_ord_lt (by decide : 0 < 6))
  exact ordLt_trans h1 h2

/-! ## Section 5: Stage 1 (`H1`) High-Cut Elimination & Stage 2 (`H2`) Arithmetic Cut Elimination -/

/-- Exact 4-constructor Stage-1 (`H1`) Buchholz descriptor (Section 2.4). -/
inductive H1 (S : ValidH0System) where
  | h0 : S.Node → H1 S
  | i1 : Idx → CForm → H1 S → H1 S
  | r1 : CForm → H1 S → H1 S → H1 S
  | e1 : H1 S → H1 S

/-- End sequent `h1_end` (Section 2.4). -/
def h1_end (S : ValidH0System) : H1 S → List CForm
  | .h0 h       => S.endSeq h
  | .i1 ξ A s   => compC A ξ :: eraseF (h1_end S s) A
  | .r1 C L R   => eraseF (h1_end S L) (negC C) ++ eraseF (h1_end S R) C
  | .e1 s       => h1_end S s

/-- Veblen ordinal `h1_ord` (Section 2.4). -/
def h1_ord (S : ValidH0System) : H1 S → NFOrd
  | .h0 h       => S.ord h
  | .i1 _ _ s   => h1_ord S s
  | .r1 _ L R   => nsum (h1_ord S L) (h1_ord S R)
  | .e1 s       => mkOmegaPow (h1_ord S s)

/-- High-cut rank budget `h1_high_bound` (Section 2.4). -/
def h1_high_bound (S : ValidH0System) : H1 S → Nat
  | .h0 h       => S.highBound h
  | .i1 _ _ s   => h1_high_bound S s
  | .r1 C L R   => max (highRank C - 1) (max (h1_high_bound S L) (h1_high_bound S R))
  | .e1 s       => h1_high_bound S s - 1

/-- Well-formedness of Stage-1 (`H1`) descriptors (Section 2.4). -/
def H1.WF (S : ValidH0System) : H1 S → Prop
  | .h0 h       => S.WF h
  | .i1 ξ A s   => H1.WF S s ∧ isConj1 A = true ∧ WellTypedIdx A ξ
  | .r1 C L R   => H1.WF S L ∧ H1.WF S R ∧ isDisj1 C = true ∧ 0 < highRank C
  | .e1 s       => H1.WF S s

/-- Stage-1 rule selector `h1_rule` (Section 2.4). -/
def h1_rule (S : ValidH0System) : H1 S → Rule
  | .h0 h       => S.rule h
  | .i1 _ A s   =>
      match h1_rule S s with
      | .conj A' => if A' == A then .rep else .conj A'
      | r        => r
  | .r1 C _ R   =>
      match h1_rule S R with
      | .disj C' ξ0 => if C' == C then .cut (compC C ξ0) else .disj C' ξ0
      | r           => r
  | .e1 s       =>
      match h1_rule S s with
      | .cut C => if 0 < highRank C then .rep else .cut C
      | r      => r

/-- Stage-1 premise child operator `h1_child` (Section 2.4). -/
def h1_child (S : ValidH0System) : H1 S → Idx → H1 S
  | .h0 h, ξ       => .h0 (S.child h ξ)
  | .i1 ξ0 A s, ξ  =>
      match h1_rule S s with
      | .conj A' => if A' == A then .i1 ξ0 A (h1_child S s ξ0) else .i1 ξ0 A (h1_child S s ξ)
      | _        => .i1 ξ0 A (h1_child S s ξ)
  | .r1 C L R, ξ   =>
      match h1_rule S R with
      | .disj C' ξ0 =>
          if C' == C then
            match ξ with
            | .bit true => .i1 ξ0 (negC C) L
            | _         => .r1 C L (h1_child S R .unit)
          else .r1 C L (h1_child S R ξ)
      | _ => .r1 C L (h1_child S R ξ)
  | .e1 s, ξ       =>
      match h1_rule S s with
      | .cut C =>
          if 0 < highRank C then
            let c0 := h1_child S s (.bit false)
            let c1 := h1_child S s (.bit true)
            if isDisj1 C then .r1 C (.e1 c1) (.e1 c0)
            else .r1 (negC C) (.e1 c0) (.e1 c1)
          else .e1 (h1_child S s ξ)
      | _ => .e1 (h1_child S s ξ)

/-- Iterate `E1` wrapper `d` times (`E1^d(s)`). -/
def wrapE1 (S : ValidH0System) : Nat → H1 S → H1 S
  | 0,     s => s
  | d + 1, s => .e1 (wrapE1 S d s)

theorem wrapE1_WF (S : ValidH0System) (d : Nat) {s : H1 S} (h : H1.WF S s) :
    H1.WF S (wrapE1 S d s) := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih

theorem wrapE1_end (S : ValidH0System) (d : Nat) (s : H1 S) :
    h1_end S (wrapE1 S d s) = h1_end S s := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

theorem wrapE1_high_bound (S : ValidH0System) (d : Nat) (s : H1 S) :
    h1_high_bound S (wrapE1 S d s) = h1_high_bound S s - d := by
  induction d with
  | zero => simp [wrapE1]
  | succ d ih =>
    simp only [wrapE1, h1_high_bound, ih]
    omega

theorem wrapE1_ord (S : ValidH0System) (d : Nat) (s : H1 S) :
    h1_ord S (wrapE1 S d s) = iterOmegaPow d (h1_ord S s) := by
  induction d with
  | zero => rfl
  | succ d ih => simp [wrapE1, h1_ord, iterOmegaPow, ih]

/-- Helper: `isConj1 A = true` implies `A` cannot be a true literal or `isDisj2`. -/
private theorem ne_of_isConj1_isTrueLit {A L : CForm}
    (hA : isConj1 A = true) (hL : isTrueLit L = true) : L ≠ A := by
  intro heq; subst heq; cases L <;> simp [isConj1, isTrueLit] at hA hL

private theorem ne_of_isConj1_isDisj2 {A B : CForm}
    (hA : isConj1 A = true) (hB : isDisj2 B = true) : B ≠ A := by
  intro heq; subst heq; cases B <;> simp [isConj1, isDisj2] at hA hB

private theorem ne_of_isDisj1_isTrueLit {C L : CForm}
    (hC : isDisj1 C = true) (hL : isTrueLit L = true) : L ≠ C := by
  intro heq; subst heq; cases L <;> simp [isDisj1, isTrueLit] at hC hL

private theorem ne_of_isDisj1_isConj2 {C A : CForm}
    (hC : isDisj1 C = true) (hA : isConj2 A = true) : A ≠ C := by
  intro heq; subst heq; cases A <;> simp [isDisj1, isConj2] at hC hA

private theorem ordLt_zero_mkOmegaPow (α : NFOrd) : ordLt O_zero (mkOmegaPow α) := by
  apply O_zero_lt_of_nonempty
  rcases mkOmegaPow_val_eq α with ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> simp [h2]

private theorem ordLt_zero_nsum_right (a : NFOrd) {b : NFOrd} (hb : ordLt O_zero b) :
    ordLt O_zero (nsum a b) := by
  have h1 : ordLt O_zero a ∨ O_zero = a := by
    rcases ordLt_trichotomy O_zero a with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · unfold ordLt rawLt O_zero at hgt
      cases hv : a.val <;> rw [hv] at hgt
      · rw [cmpOrd_nil_nil] at hgt; cases hgt
      · rw [cmpOrd_cons_nil] at hgt; cases hgt
  rcases h1 with ha | ha
  · exact ordLt_trans ha (lt_nsum_of_pos a hb)
  · rw [← ha, nsum_zero_left]; exact hb

/-- **Proposition 2.3 (`h1_LC_and_WF`)**:
    For every well-formed Stage-1 descriptor `h : H1 S`, `LC₁(h)` holds and every generated
    premise child is well-formed! -/
theorem h1_LC_and_WF (S : ValidH0System) :
    ∀ h : H1 S, H1.WF S h →
      LC false (h1_end S) (h1_ord S) (h1_high_bound S) (h1_rule S) (h1_child S) h ∧
      (∀ ξ : Idx,
        match h1_rule S h with
        | .ax => True
        | .rep => H1.WF S (h1_child S h ξ)
        | .conj A => WellTypedIdx A ξ → H1.WF S (h1_child S h ξ)
        | .disj _ _ => H1.WF S (h1_child S h ξ)
        | .cut _ => ∀ b : Bool, H1.WF S (h1_child S h (.bit b))) := by
  intro h
  induction h with
  | h0 x =>
    intro hWF
    exact ⟨S.hLC x hWF, fun ξ => S.hChildWF x ξ hWF⟩
  | i1 ξ0 A s ih =>
    intro ⟨hWFs, hConjA, hWT0⟩
    obtain ⟨hLCs, hCWs⟩ := ih hWFs
    unfold LC at hLCs ⊢
    cases hrs : h1_rule S s with
    | ax =>
      rw [hrs] at hLCs
      simp only [h1_rule, hrs]
      obtain ⟨L, hLin, hLtrue⟩ := hLCs
      have hne : L ≠ A := ne_of_isConj1_isTrueLit hConjA hLtrue
      refine ⟨⟨L, List.mem_cons_of_mem _ (mem_eraseF.mpr ⟨hLin, hne⟩), hLtrue⟩, fun _ => trivial⟩
    | rep =>
      rw [hrs] at hLCs hCWs
      simp only [h1_rule, hrs, h1_ord, h1_high_bound, h1_end, h1_child]
      refine ⟨⟨hLCs.1, fun ξ => ?_⟩, fun ξ => ⟨hCWs ξ, hConjA, hWT0⟩⟩
      obtain ⟨hsub, hbud, hord⟩ := hLCs.2 ξ
      exact ⟨invert_passive_rep hsub, hbud, hord⟩
    | conj A' =>
      rw [hrs] at hLCs hCWs
      simp only [h1_rule, hrs, h1_child]
      by_cases heq : (A' == A) = true
      · have hAA : A' = A := beq_iff_eq.mp heq
        subst hAA
        simp only [heq, ↓reduceIte, h1_ord, h1_high_bound, h1_end]
        obtain ⟨hpos, _, _, hstep⟩ := hLCs
        obtain ⟨hsub, hbud, hord⟩ := hstep ξ0 hWT0
        refine ⟨⟨hpos, fun _ => ⟨invert_principal hsub, hbud, hord⟩⟩,
                fun _ => ⟨hCWs ξ0 hWT0, hConjA, hWT0⟩⟩
      · have hne : A' ≠ A := fun h => heq (beq_iff_eq.mpr h)
        have hF : (A' == A) = false := Bool.eq_false_iff.mpr heq
        simp only [hF, Bool.false_eq_true, ↓reduceIte, h1_ord, h1_high_bound, h1_end]
        obtain ⟨hpos, hAin, hC2, hstep⟩ := hLCs
        refine ⟨⟨hpos, List.mem_cons_of_mem _ (mem_eraseF.mpr ⟨hAin, hne⟩), hC2, fun ξ hWT => ?_⟩,
                fun ξ hWT => ⟨hCWs ξ hWT, hConjA, hWT0⟩⟩
        obtain ⟨hsub, hbud, hord⟩ := hstep ξ hWT
        exact ⟨invert_passive_cons hsub, hbud, hord⟩
    | disj A' ζ =>
      rw [hrs] at hLCs hCWs
      simp only [h1_rule, hrs, h1_ord, h1_high_bound, h1_end, h1_child]
      obtain ⟨hpos, hAin, hD2, hWTζ, hstep⟩ := hLCs
      have hne : A' ≠ A := ne_of_isConj1_isDisj2 hConjA hD2
      refine ⟨⟨hpos, List.mem_cons_of_mem _ (mem_eraseF.mpr ⟨hAin, hne⟩), hD2, hWTζ, fun ξ => ?_⟩,
              fun ξ => ⟨hCWs ξ, hConjA, hWT0⟩⟩
      obtain ⟨hsub, hbud, hord⟩ := hstep ξ
      exact ⟨invert_passive_cons hsub, hbud, hord⟩
    | cut C =>
      rw [hrs] at hLCs hCWs
      simp only [h1_rule, hrs, h1_ord, h1_high_bound, h1_end, h1_child]
      obtain ⟨hpos, hrk, hsub0, hsub1, hstep⟩ := hLCs
      refine ⟨⟨hpos, hrk, invert_passive_cons hsub0, invert_passive_cons hsub1, hstep⟩,
              fun ξ b => ⟨hCWs ξ b, hConjA, hWT0⟩⟩
  | r1 C L R ihL ihR =>
    intro ⟨hWFL, hWFR, hDisjC, hHighC⟩
    obtain ⟨hLCR, hCWR⟩ := ihR hWFR
    unfold LC at hLCR ⊢
    cases hrR : h1_rule S R with
    | ax =>
      rw [hrR] at hLCR
      simp only [h1_rule, hrR, h1_end]
      obtain ⟨L0, hLin, hLtrue⟩ := hLCR
      have hne : L0 ≠ C := ne_of_isDisj1_isTrueLit hDisjC hLtrue
      exact ⟨⟨L0, List.mem_append_right _ (mem_eraseF.mpr ⟨hLin, hne⟩), hLtrue⟩, fun _ => trivial⟩
    | rep =>
      rw [hrR] at hLCR hCWR
      simp only [h1_rule, hrR, h1_ord, h1_high_bound, h1_end, h1_child]
      obtain ⟨hposR, hstep⟩ := hLCR
      refine ⟨⟨ordLt_zero_nsum_right _ hposR, fun ξ => ?_⟩,
              fun ξ => ⟨hWFL, hCWR ξ, hDisjC, hHighC⟩⟩
      obtain ⟨hsub, hbud, hord⟩ := hstep ξ
      exact ⟨reduce_passive_rep hsub, by omega, nsum_lt_right _ hord⟩
    | conj A' =>
      rw [hrR] at hLCR hCWR
      simp only [h1_rule, hrR, h1_ord, h1_high_bound, h1_end, h1_child]
      obtain ⟨hposR, hAin, hC2, hstep⟩ := hLCR
      have hne : A' ≠ C := ne_of_isDisj1_isConj2 hDisjC hC2
      refine ⟨⟨ordLt_zero_nsum_right _ hposR,
               List.mem_append_right _ (mem_eraseF.mpr ⟨hAin, hne⟩), hC2, fun ξ hWT => ?_⟩,
              fun ξ hWT => ⟨hWFL, hCWR ξ hWT, hDisjC, hHighC⟩⟩
      obtain ⟨hsub, hbud, hord⟩ := hstep ξ hWT
      exact ⟨reduce_passive_cons hsub, by omega, nsum_lt_right _ hord⟩
    | disj C' ξ0 =>
      rw [hrR] at hLCR hCWR
      simp only [h1_rule, hrR, h1_child]
      by_cases heq : (C' == C) = true
      · have hCC : C' = C := beq_iff_eq.mp heq
        subst C'
        simp only [heq, ↓reduceIte, h1_ord, h1_high_bound, h1_end]
        obtain ⟨hposR, _, _, hWT0, hstep⟩ := hLCR
        obtain ⟨hsub0, hbud0, hord0⟩ := hstep .unit
        have hhr : highRank (compC C ξ0) ≤ highRank C - 1 := by
          have := high_part hHighC hWT0; omega
        have hConjNeg : isConj1 (negC C) = true := by rw [isConj1_negC]; exact hDisjC
        have hWTNeg : WellTypedIdx (negC C) ξ0 := (wellTypedIdx_negC C ξ0).mpr hWT0
        refine ⟨⟨ordLt_zero_nsum_right _ hposR, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · exact reduce_principal_left hsub0
        · rw [← dual_part hWT0]
          exact reduce_principal_right (h1_end S L) (h1_end S R) C (compC C ξ0)
        · intro b
          cases b
          · dsimp only [h1_high_bound, h1_ord]
            exact ⟨by omega, nsum_lt_right _ hord0⟩
          · dsimp only [h1_high_bound, h1_ord]
            exact ⟨by omega, lt_nsum_of_pos _ hposR⟩
        · intro _ b
          cases b
          · exact ⟨hWFL, hCWR .unit, hDisjC, hHighC⟩
          · exact ⟨hWFL, hConjNeg, hWTNeg⟩
      · have hne : C' ≠ C := fun h => heq (beq_iff_eq.mpr h)
        have hF : (C' == C) = false := Bool.eq_false_iff.mpr heq
        simp only [hF, Bool.false_eq_true, ↓reduceIte, h1_ord, h1_high_bound, h1_end]
        obtain ⟨hposR, hCin, hD2, hWT0, hstep⟩ := hLCR
        refine ⟨⟨ordLt_zero_nsum_right _ hposR,
                 List.mem_append_right _ (mem_eraseF.mpr ⟨hCin, hne⟩), hD2, hWT0, fun ξ => ?_⟩,
                fun ξ => ⟨hWFL, hCWR ξ, hDisjC, hHighC⟩⟩
        obtain ⟨hsub, hbud, hord⟩ := hstep ξ
        exact ⟨reduce_passive_cons hsub, by omega, nsum_lt_right _ hord⟩
    | cut D =>
      rw [hrR] at hLCR hCWR
      simp only [h1_rule, hrR, h1_ord, h1_high_bound, h1_end, h1_child]
      obtain ⟨hposR, hrk, hsub0, hsub1, hstep⟩ := hLCR
      refine ⟨⟨ordLt_zero_nsum_right _ hposR, ?_,
               reduce_passive_cons hsub0, reduce_passive_cons hsub1, fun b => ?_⟩,
              fun ξ b => ⟨hWFL, hCWR ξ b, hDisjC, hHighC⟩⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrk ⊢; omega
      · obtain ⟨hbud, hord⟩ := hstep b
        exact ⟨by omega, nsum_lt_right _ hord⟩
  | e1 s ih =>
    intro hWFs
    obtain ⟨hLCs, hCWs⟩ := ih hWFs
    unfold LC at hLCs ⊢
    cases hrs : h1_rule S s with
    | ax =>
      rw [hrs] at hLCs
      simp only [h1_rule, hrs, h1_end]
      exact ⟨hLCs, fun _ => trivial⟩
    | rep =>
      rw [hrs] at hLCs hCWs
      simp only [h1_rule, hrs, h1_ord, h1_high_bound, h1_end, h1_child]
      refine ⟨⟨ordLt_zero_mkOmegaPow _, fun ξ => ?_⟩, fun ξ => hCWs ξ⟩
      obtain ⟨hsub, hbud, hord⟩ := hLCs.2 ξ
      exact ⟨hsub, by omega, omegaPow_lt hord⟩
    | conj A =>
      rw [hrs] at hLCs hCWs
      simp only [h1_rule, hrs, h1_ord, h1_high_bound, h1_end, h1_child]
      obtain ⟨_, hAin, hC2, hstep⟩ := hLCs
      refine ⟨⟨ordLt_zero_mkOmegaPow _, hAin, hC2, fun ξ hWT => ?_⟩, fun ξ hWT => hCWs ξ hWT⟩
      obtain ⟨hsub, hbud, hord⟩ := hstep ξ hWT
      exact ⟨hsub, by omega, omegaPow_lt hord⟩
    | disj A ζ =>
      rw [hrs] at hLCs hCWs
      simp only [h1_rule, hrs, h1_ord, h1_high_bound, h1_end, h1_child]
      obtain ⟨_, hAin, hD2, hWT, hstep⟩ := hLCs
      refine ⟨⟨ordLt_zero_mkOmegaPow _, hAin, hD2, hWT, fun ξ => ?_⟩, fun ξ => hCWs ξ⟩
      obtain ⟨hsub, hbud, hord⟩ := hstep ξ
      exact ⟨hsub, by omega, omegaPow_lt hord⟩
    | cut C =>
      rw [hrs] at hLCs hCWs
      simp only [h1_rule, hrs, h1_child]
      obtain ⟨_, hrk, hsub0, hsub1, hstep⟩ := hLCs
      simp only [Bool.false_eq_true, ↓reduceIte] at hrk
      by_cases hposC : 0 < highRank C
      · simp only [hposC, ↓reduceIte]
        have ⟨hbud0, hord0⟩ := hstep false
        have ⟨hbud1, hord1⟩ := hstep true
        by_cases hDisjC : isDisj1 C = true
        · simp only [hDisjC, ↓reduceIte, h1_ord, h1_high_bound, h1_end]
          refine ⟨⟨ordLt_zero_mkOmegaPow _, fun _ => ?_⟩,
                  fun _ => ⟨hCWs .unit true, hCWs .unit false, hDisjC, hposC⟩⟩
          exact ⟨eliminate_cut hsub0 hsub1, by omega, two_principals_lt hord1 hord0⟩
        · have hDisjNeg : isDisj1 (negC C) = true := by
            rcases highRank_pos_disj1_or_dual hposC with h1 | h2
            · exact absurd h1 hDisjC
            · exact h2
          have hF : isDisj1 C = false := Bool.eq_false_iff.mpr hDisjC
          simp only [hF, Bool.false_eq_true, ↓reduceIte, h1_ord, h1_high_bound, h1_end]
          refine ⟨⟨ordLt_zero_mkOmegaPow _, fun _ => ?_⟩,
                  fun _ => ⟨hCWs .unit false, hCWs .unit true, hDisjNeg, by rw [highRank_negC]; exact hposC⟩⟩
          exact ⟨eliminate_cut_flip hsub0 hsub1,
                 by rw [highRank_negC]; omega,
                 two_principals_lt hord0 hord1⟩
      · simp only [hposC, ↓reduceIte, h1_ord, h1_high_bound, h1_end]
        refine ⟨⟨ordLt_zero_mkOmegaPow _, ?_, hsub0, hsub1, fun b => ?_⟩, fun ξ b => hCWs ξ b⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · obtain ⟨hbud, hord⟩ := hstep b
          exact ⟨by omega, omegaPow_lt hord⟩

/-! ### 5.2 Stage 2 (`H2`) Arithmetic Cut Elimination (Proposition 2.4) -/

/-- Exact 5-constructor Stage-2 (`H2`) Buchholz descriptor (Section 2.4). -/
inductive H2 (S : ValidH0System) where
  | f    : H1 S → H2 S
  | cut2 : CForm → H2 S → H2 S → H2 S
  | i2   : Idx → CForm → H2 S → H2 S
  | r2   : CForm → H2 S → H2 S → H2 S
  | e2   : H2 S → H2 S

/-- Iterate `E2` wrapper `n` times (`E2^n(t)`). -/
def wrapE2 (S : ValidH0System) : Nat → H2 S → H2 S
  | 0,     t => t
  | n + 1, t => .e2 (wrapE2 S n t)

/-- End sequent `h2_end` (Section 2.4). -/
def h2_end (S : ValidH0System) : H2 S → List CForm
  | .f s          => h1_end S s
  | .cut2 C t0 t1 => eraseF (h2_end S t0) C ++ eraseF (h2_end S t1) (negC C)
  | .i2 ξ A t     => compC A ξ :: eraseF (h2_end S t) A
  | .r2 C L R     => eraseF (h2_end S L) (negC C) ++ eraseF (h2_end S R) C
  | .e2 t         => h2_end S t

/-- Veblen ordinal `h2_ord` (Section 2.4, `< φ₂(0)`). -/
def h2_ord (S : ValidH0System) : H2 S → NFOrd
  | .f s          => mkPhi1 (h1_ord S s)
  | .cut2 _ t0 t1 => nsum (maxOrd (h2_ord S t0) (h2_ord S t1)) O_one
  | .i2 _ _ t     => h2_ord S t
  | .r2 _ L R     => nsum (h2_ord S L) (h2_ord S R)
  | .e2 t         => mkOmegaPow (h2_ord S t)

/-- Arithmetic cut-rank budget `h2_ar_bound` (Section 2.4). -/
def h2_ar_bound (S : ValidH0System) : H2 S → Nat
  | .f _          => 0
  | .cut2 C t0 t1 => max (arRank C + 1) (max (h2_ar_bound S t0) (h2_ar_bound S t1))
  | .i2 _ _ t     => h2_ar_bound S t
  | .r2 C L R     => max (arRank C) (max (h2_ar_bound S L) (h2_ar_bound S R))
  | .e2 t         => h2_ar_bound S t - 1

/-- Well-formedness of Stage-2 (`H2`) descriptors including exact `W0-FOR` condition (Section 2.4). -/
def H2.WF (S : ValidH0System) : H2 S → Prop
  | .f s          => H1.WF S s ∧ h1_high_bound S s = 0
  | .cut2 C t0 t1 => H2.WF S t0 ∧ H2.WF S t1 ∧ highRank C = 0
  | .i2 ξ A t     => H2.WF S t ∧ isConj2 A = true ∧ highRank A = 0 ∧ WellTypedIdx A ξ
  | .r2 C L R     => H2.WF S L ∧ H2.WF S R ∧ highRank C = 0 ∧ isW0For C = true
  | .e2 t         => H2.WF S t

/-- Stage-2 rule selector `h2_rule` (Section 2.4). -/
def h2_rule (S : ValidH0System) : H2 S → Rule
  | .f s =>
      match h1_rule S s with
      | .cut _ => .rep
      | r      => r
  | .cut2 C _ _ => .cut C
  | .i2 _ A t =>
      match h2_rule S t with
      | .conj A' => if A' == A then .rep else .conj A'
      | r        => r
  | .r2 C _ R =>
      match h2_rule S R with
      | .disj C' ξ0 => if C' == C then .cut (compC C ξ0) else .disj C' ξ0
      | r           => r
  | .e2 t =>
      match h2_rule S t with
      | .cut _ => .rep
      | r      => r

/-- Stage-2 premise child operator `h2_child` (Section 2.4). -/
def h2_child (S : ValidH0System) : H2 S → Idx → H2 S
  | .f s, ξ =>
      match h1_rule S s with
      | .cut C =>
          let s0 := h1_child S s (.bit false)
          let s1 := h1_child S s (.bit true)
          wrapE2 S (arRank C + 1) (.cut2 C (.f s0) (.f s1))
      | _ => .f (h1_child S s ξ)
  | .cut2 _ t0 t1, ξ =>
      match ξ with
      | .bit true => t1
      | _         => t0
  | .i2 ξ0 A t, ξ =>
      match h2_rule S t with
      | .conj A' => if A' == A then .i2 ξ0 A (h2_child S t ξ0) else .i2 ξ0 A (h2_child S t ξ)
      | _        => .i2 ξ0 A (h2_child S t ξ)
  | .r2 C L R, ξ =>
      match h2_rule S R with
      | .disj C' ξ0 =>
          if C' == C then
            match ξ with
            | .bit true => .i2 ξ0 (negC C) L
            | _         => .r2 C L (h2_child S R .unit)
          else .r2 C L (h2_child S R ξ)
      | _ => .r2 C L (h2_child S R ξ)
  | .e2 t, ξ =>
      match h2_rule S t with
      | .cut C =>
          let c0 := h2_child S t (.bit false)
          let c1 := h2_child S t (.bit true)
          if isW0For C then .r2 C (.e2 c1) (.e2 c0)
          else .r2 (negC C) (.e2 c0) (.e2 c1)
      | _ => .e2 (h2_child S t ξ)

theorem wrapE2_WF (S : ValidH0System) (n : Nat) {t : H2 S} (h : H2.WF S t) :
    H2.WF S (wrapE2 S n t) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih

theorem wrapE2_end (S : ValidH0System) (n : Nat) (t : H2 S) :
    h2_end S (wrapE2 S n t) = h2_end S t := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem wrapE2_ar_bound (S : ValidH0System) (n : Nat) (t : H2 S) :
    h2_ar_bound S (wrapE2 S n t) = h2_ar_bound S t - n := by
  induction n with
  | zero => simp [wrapE2]
  | succ n ih => simp only [wrapE2, h2_ar_bound, ih]; omega

theorem wrapE2_ord (S : ValidH0System) (n : Nat) (t : H2 S) :
    h2_ord S (wrapE2 S n t) = iterOmegaPow n (h2_ord S t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wrapE2, h2_ord, iterOmegaPow, ih]

private theorem ne_of_isConj2_isTrueLit {A L : CForm}
    (hA : isConj2 A = true) (hL : isTrueLit L = true) : L ≠ A := by
  intro heq; subst heq; cases L <;> simp [isConj2, isTrueLit] at hA hL

private theorem ne_of_isConj2_isDisj2 {A B : CForm}
    (hA : isConj2 A = true) (hB : isDisj2 B = true) : B ≠ A := by
  intro heq; subst heq; cases B <;> simp [isConj2, isDisj2] at hA hB

private theorem ne_of_isW0For_isTrueLit {C L : CForm}
    (hC : isW0For C = true) (hL : isTrueLit L = true) : L ≠ C := by
  intro heq; subst heq
  cases L with
  | eq s t =>
    simp only [isTrueLit, beq_iff_eq] at hL
    simp [isW0For, isDisj2, isFalseLit, hL] at hC
  | neq s t =>
    simp only [isTrueLit, bne_iff_ne] at hL
    simp [isW0For, isDisj2, isFalseLit, hL] at hC
  | _ => simp [isTrueLit] at hL

private theorem ne_of_isW0For_isConj2 {C A : CForm}
    (hC : isW0For C = true) (hA : isConj2 A = true) : A ≠ C := by
  intro heq; subst heq; cases A <;> simp [isW0For, isDisj2, isFalseLit, isConj2] at hC hA

private theorem ordLt_zero_mkPhi1 (α : NFOrd) : ordLt O_zero (mkPhi1 α) :=
  O_zero_lt_of_nonempty (by simp [mkPhi1])

private theorem highRank_compC_zero {A : CForm} {ξ : Idx}
    (hAr : highRank A = 0) (hWT : WellTypedIdx A ξ) : highRank (compC A ξ) = 0 := by
  cases A with
  | eq _ _ | neq _ _ => cases ξ <;> cases hWT
  | mem _ r =>
    cases r with
    | var _ => cases ξ <;> cases hWT
    | pred j φ =>
      cases ξ with
      | unit =>
        simp only [WellTypedIdx] at hWT
        simp only [compC, highRank_substNumC]; exact hWT
      | _ => cases hWT
  | nmem _ r =>
    cases r with
    | var _ => cases ξ <;> cases hWT
    | pred j φ =>
      cases ξ with
      | unit =>
        simp only [WellTypedIdx] at hWT
        simp only [compC, highRank_negC, highRank_substNumC]; exact hWT
      | _ => cases hWT
  | conj a b | disj a b =>
    cases ξ with
    | bit b0 =>
      simp only [highRank, highNext] at hAr
      have hm : max (highRank a) (highRank b) = 0 := by
        by_cases h0 : max (highRank a) (highRank b) = 0
        · exact h0
        · simp [h0] at hAr
      cases b0 <;> simp only [compC] <;> omega
    | _ => cases hWT
  | allNum j f | exNum j f =>
    cases ξ with
    | num k =>
      simp only [highRank, highNext] at hAr
      have hf : highRank f = 0 := by
        by_cases h0 : highRank f = 0
        · exact h0
        · simp [h0] at hAr
      simp only [compC, highRank_substNumC]; exact hf
    | _ => cases hWT
  | allSet _ _ | exSet _ _ => simp [highRank] at hAr

/-- **Proposition 2.4 (`h2_LC_and_WF`)**:
    For every well-formed Stage-2 descriptor `t : H2 S`, `LC₂(t)` holds and every generated
    premise child is well-formed! -/
theorem h2_LC_and_WF (S : ValidH0System) :
    ∀ t : H2 S, H2.WF S t →
      LC true (h2_end S) (h2_ord S) (h2_ar_bound S) (h2_rule S) (h2_child S) t ∧
      (∀ ξ : Idx,
        match h2_rule S t with
        | .ax => True
        | .rep => H2.WF S (h2_child S t ξ)
        | .conj A => WellTypedIdx A ξ → H2.WF S (h2_child S t ξ)
        | .disj _ _ => H2.WF S (h2_child S t ξ)
        | .cut _ => ∀ b : Bool, H2.WF S (h2_child S t (.bit b))) := by
  intro t
  induction t with
  | f s =>
    intro ⟨hWFs, hBud0⟩
    obtain ⟨hLCs, hCWs⟩ := h1_LC_and_WF S s hWFs
    unfold LC at hLCs ⊢
    cases hrs : h1_rule S s with
    | ax =>
      rw [hrs] at hLCs
      simp only [h2_rule, hrs, h2_end]
      exact ⟨hLCs, fun _ => trivial⟩
    | rep =>
      rw [hrs] at hLCs hCWs
      simp only [h2_rule, hrs, h2_ord, h2_ar_bound, h2_end, h2_child]
      refine ⟨⟨ordLt_zero_mkPhi1 _, fun ξ => ?_⟩, fun ξ => ?_⟩
      · obtain ⟨hsub, _, hord⟩ := hLCs.2 ξ
        exact ⟨hsub, Nat.le_refl 0, phi1_lt hord⟩
      · obtain ⟨_, hbud, _⟩ := hLCs.2 ξ
        exact ⟨hCWs ξ, by omega⟩
    | conj A =>
      rw [hrs] at hLCs hCWs
      simp only [h2_rule, hrs, h2_ord, h2_ar_bound, h2_end, h2_child]
      obtain ⟨_, hAin, hC2, hstep⟩ := hLCs
      refine ⟨⟨ordLt_zero_mkPhi1 _, hAin, hC2, fun ξ hWT => ?_⟩, fun ξ hWT => ?_⟩
      · obtain ⟨hsub, _, hord⟩ := hstep ξ hWT
        exact ⟨hsub, Nat.le_refl 0, phi1_lt hord⟩
      · obtain ⟨_, hbud, _⟩ := hstep ξ hWT
        exact ⟨hCWs ξ hWT, by omega⟩
    | disj A ζ =>
      rw [hrs] at hLCs hCWs
      simp only [h2_rule, hrs, h2_ord, h2_ar_bound, h2_end, h2_child]
      obtain ⟨_, hAin, hD2, hWT, hstep⟩ := hLCs
      refine ⟨⟨ordLt_zero_mkPhi1 _, hAin, hD2, hWT, fun ξ => ?_⟩, fun ξ => ?_⟩
      · obtain ⟨hsub, _, hord⟩ := hstep ξ
        exact ⟨hsub, Nat.le_refl 0, phi1_lt hord⟩
      · obtain ⟨_, hbud, _⟩ := hstep ξ
        exact ⟨hCWs ξ, by omega⟩
    | cut C =>
      rw [hrs] at hLCs hCWs
      simp only [h2_rule, hrs, h2_ord, h2_ar_bound, h2_end, h2_child]
      obtain ⟨_, hrk, hsub0, hsub1, hstep⟩ := hLCs
      simp only [Bool.false_eq_true, ↓reduceIte] at hrk
      have hArC : highRank C = 0 := by omega
      have ⟨hbud0, hord0⟩ := hstep false
      have ⟨hbud1, hord1⟩ := hstep true
      refine ⟨⟨ordLt_zero_mkPhi1 _, fun _ => ?_⟩, fun _ => ?_⟩
      · rw [wrapE2_end, wrapE2_ar_bound, wrapE2_ord]
        simp only [h2_end, h2_ar_bound, h2_ord]
        refine ⟨?_, by omega, finite_exponent_wrappers hord0 hord1 (arRank C + 1)⟩
        -- `eraseF (h1_end s0) C ++ eraseF (h1_end s1) (negC C) ⊆ h1_end s`
        intro F hF
        rcases List.mem_append.mp hF with h0 | h1
        · obtain ⟨hIn, hNe⟩ := mem_eraseF.mp h0
          rcases List.mem_cons.mp (hsub0 F hIn) with heq | hInS
          · exact absurd heq hNe
          · exact hInS
        · obtain ⟨hIn, hNe⟩ := mem_eraseF.mp h1
          rcases List.mem_cons.mp (hsub1 F hIn) with heq | hInS
          · exact absurd heq hNe
          · exact hInS
      · apply wrapE2_WF
        exact ⟨⟨hCWs .unit false, by omega⟩, ⟨hCWs .unit true, by omega⟩, hArC⟩
  | cut2 C t0 t1 ih0 ih1 =>
    intro ⟨hWF0, hWF1, hArC⟩
    unfold LC
    simp only [h2_rule, h2_ord, h2_ar_bound, h2_end, h2_child]
    refine ⟨⟨ordLt_zero_nsum_right _ (O_zero_lt_of_nonempty (by decide)),
             ?_, ?_, ?_, fun b => ?_⟩, fun _ b => ?_⟩
    · simp only [↓reduceIte]; exact ⟨hArC, by omega⟩
    · -- `h2_end t0 ⊆ C :: (eraseF (h2_end t0) C ++ eraseF (h2_end t1) (negC C))`
      intro F hF
      by_cases hFC : F = C
      · subst hFC; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_eraseF.mpr ⟨hF, hFC⟩))
    · -- `h2_end t1 ⊆ negC C :: (eraseF (h2_end t0) C ++ eraseF (h2_end t1) (negC C))`
      intro F hF
      by_cases hFC : F = negC C
      · subst hFC; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_eraseF.mpr ⟨hF, hFC⟩))
    · cases b
      · dsimp only
        refine ⟨by omega, ?_⟩
        rcases maxOrd_ge_left (h2_ord S t0) (h2_ord S t1) with hlt | heq
        · exact ordLt_trans hlt (lt_nsum_one _)
        · exact Eq.mp (congrArg (fun x => ordLt x _) heq.symm)
            (lt_nsum_one (maxOrd (h2_ord S t0) (h2_ord S t1)))
      · dsimp only
        refine ⟨by omega, ?_⟩
        rcases maxOrd_ge_right (h2_ord S t0) (h2_ord S t1) with hlt | heq
        · exact ordLt_trans hlt (lt_nsum_one _)
        · exact Eq.mp (congrArg (fun x => ordLt x _) heq.symm)
            (lt_nsum_one (maxOrd (h2_ord S t0) (h2_ord S t1)))
    · cases b <;> assumption
  | i2 ξ0 A t ih =>
    intro ⟨hWFt, hConjA, hArA, hWT0⟩
    obtain ⟨hLCt, hCWt⟩ := ih hWFt
    unfold LC at hLCt ⊢
    cases hrt : h2_rule S t with
    | ax =>
      rw [hrt] at hLCt
      simp only [h2_rule, hrt, h2_end]
      obtain ⟨L, hLin, hLtrue⟩ := hLCt
      have hne : L ≠ A := ne_of_isConj2_isTrueLit hConjA hLtrue
      exact ⟨⟨L, List.mem_cons_of_mem _ (mem_eraseF.mpr ⟨hLin, hne⟩), hLtrue⟩, fun _ => trivial⟩
    | rep =>
      rw [hrt] at hLCt hCWt
      simp only [h2_rule, hrt, h2_ord, h2_ar_bound, h2_end, h2_child]
      refine ⟨⟨hLCt.1, fun ξ => ?_⟩, fun ξ => ⟨hCWt ξ, hConjA, hArA, hWT0⟩⟩
      obtain ⟨hsub, hbud, hord⟩ := hLCt.2 ξ
      exact ⟨invert_passive_rep hsub, hbud, hord⟩
    | conj A' =>
      rw [hrt] at hLCt hCWt
      simp only [h2_rule, hrt, h2_child]
      by_cases heq : (A' == A) = true
      · have hAA : A' = A := beq_iff_eq.mp heq
        subst hAA
        simp only [heq, ↓reduceIte, h2_ord, h2_ar_bound, h2_end]
        obtain ⟨hpos, _, _, hstep⟩ := hLCt
        obtain ⟨hsub, hbud, hord⟩ := hstep ξ0 hWT0
        refine ⟨⟨hpos, fun _ => ⟨invert_principal hsub, hbud, hord⟩⟩,
                fun _ => ⟨hCWt ξ0 hWT0, hConjA, hArA, hWT0⟩⟩
      · have hne : A' ≠ A := fun h => heq (beq_iff_eq.mpr h)
        simp only [heq, ↓reduceIte, h2_ord, h2_ar_bound, h2_end]
        obtain ⟨hpos, hAin, hC2, hstep⟩ := hLCt
        refine ⟨⟨hpos, List.mem_cons_of_mem _ (mem_eraseF.mpr ⟨hAin, hne⟩), hC2, fun ξ hWT => ?_⟩,
                fun ξ hWT => ⟨hCWt ξ hWT, hConjA, hArA, hWT0⟩⟩
        obtain ⟨hsub, hbud, hord⟩ := hstep ξ hWT
        exact ⟨invert_passive_cons hsub, hbud, hord⟩
    | disj A' ζ =>
      rw [hrt] at hLCt hCWt
      simp only [h2_rule, hrt, h2_ord, h2_ar_bound, h2_end, h2_child]
      obtain ⟨hpos, hAin, hD2, hWTζ, hstep⟩ := hLCt
      have hne : A' ≠ A := ne_of_isConj2_isDisj2 hConjA hD2
      refine ⟨⟨hpos, List.mem_cons_of_mem _ (mem_eraseF.mpr ⟨hAin, hne⟩), hD2, hWTζ, fun ξ => ?_⟩,
              fun ξ => ⟨hCWt ξ, hConjA, hArA, hWT0⟩⟩
      obtain ⟨hsub, hbud, hord⟩ := hstep ξ
      exact ⟨invert_passive_cons hsub, hbud, hord⟩
    | cut C =>
      rw [hrt] at hLCt hCWt
      simp only [h2_rule, hrt, h2_ord, h2_ar_bound, h2_end, h2_child]
      obtain ⟨hpos, hrk, hsub0, hsub1, hstep⟩ := hLCt
      refine ⟨⟨hpos, hrk, invert_passive_cons hsub0, invert_passive_cons hsub1, hstep⟩,
              fun ξ b => ⟨hCWt ξ b, hConjA, hArA, hWT0⟩⟩
  | r2 C L R ihL ihR =>
    intro ⟨hWFL, hWFR, hArC, hW0C⟩
    obtain ⟨hLCR, hCWR⟩ := ihR hWFR
    unfold LC at hLCR ⊢
    cases hrR : h2_rule S R with
    | ax =>
      rw [hrR] at hLCR
      simp only [h2_rule, hrR, h2_end]
      obtain ⟨L0, hLin, hLtrue⟩ := hLCR
      have hne : L0 ≠ C := ne_of_isW0For_isTrueLit hW0C hLtrue
      exact ⟨⟨L0, List.mem_append_right _ (mem_eraseF.mpr ⟨hLin, hne⟩), hLtrue⟩, fun _ => trivial⟩
    | rep =>
      rw [hrR] at hLCR hCWR
      simp only [h2_rule, hrR, h2_ord, h2_ar_bound, h2_end, h2_child]
      obtain ⟨hposR, hstep⟩ := hLCR
      refine ⟨⟨ordLt_zero_nsum_right _ hposR, fun ξ => ?_⟩,
              fun ξ => ⟨hWFL, hCWR ξ, hArC, hW0C⟩⟩
      obtain ⟨hsub, hbud, hord⟩ := hstep ξ
      exact ⟨reduce_passive_rep hsub, by omega, nsum_lt_right _ hord⟩
    | conj A' =>
      rw [hrR] at hLCR hCWR
      simp only [h2_rule, hrR, h2_ord, h2_ar_bound, h2_end, h2_child]
      obtain ⟨hposR, hAin, hC2, hstep⟩ := hLCR
      have hne : A' ≠ C := ne_of_isW0For_isConj2 hW0C hC2
      refine ⟨⟨ordLt_zero_nsum_right _ hposR,
               List.mem_append_right _ (mem_eraseF.mpr ⟨hAin, hne⟩), hC2, fun ξ hWT => ?_⟩,
              fun ξ hWT => ⟨hWFL, hCWR ξ hWT, hArC, hW0C⟩⟩
      obtain ⟨hsub, hbud, hord⟩ := hstep ξ hWT
      exact ⟨reduce_passive_cons hsub, by omega, nsum_lt_right _ hord⟩
    | disj C' ξ0 =>
      rw [hrR] at hLCR hCWR
      simp only [h2_rule, hrR, h2_child]
      by_cases heq : (C' == C) = true
      · have hCC : C' = C := beq_iff_eq.mp heq
        subst C'
        simp only [heq, ↓reduceIte, h2_ord, h2_ar_bound, h2_end]
        obtain ⟨hposR, _, hD2, hWT0, hstep⟩ := hLCR
        obtain ⟨hsub0, hbud0, hord0⟩ := hstep .unit
        have hArComp : highRank (compC C ξ0) = 0 := highRank_compC_zero hArC hWT0
        have harLt : arRank (compC C ξ0) < arRank C := ar_part hArC hWT0
        have hConjNeg : isConj2 (negC C) = true := by rw [isConj2_negC]; exact hD2
        have hWTNeg : WellTypedIdx (negC C) ξ0 := (wellTypedIdx_negC C ξ0).mpr hWT0
        refine ⟨⟨ordLt_zero_nsum_right _ hposR, ?_, ?_, ?_, ?_⟩, ?_⟩
        · exact ⟨hArComp, by omega⟩
        · exact reduce_principal_left hsub0
        · rw [← dual_part hWT0]
          exact reduce_principal_right (h2_end S L) (h2_end S R) C (compC C ξ0)
        · intro b
          cases b
          · dsimp only [h2_ar_bound, h2_ord]
            exact ⟨by omega, nsum_lt_right _ hord0⟩
          · dsimp only [h2_ar_bound, h2_ord]
            exact ⟨by omega, lt_nsum_of_pos _ hposR⟩
        · intro _ b
          cases b
          · exact ⟨hWFL, hCWR .unit, hArC, hW0C⟩
          · exact ⟨hWFL, hConjNeg, by rw [highRank_negC]; exact hArC, hWTNeg⟩
      · have hne : C' ≠ C := fun h => heq (beq_iff_eq.mpr h)
        have hF : (C' == C) = false := Bool.eq_false_iff.mpr heq
        simp only [hF, Bool.false_eq_true, ↓reduceIte, h2_ord, h2_ar_bound, h2_end]
        obtain ⟨hposR, hCin, hD2, hWT0, hstep⟩ := hLCR
        refine ⟨⟨ordLt_zero_nsum_right _ hposR,
                 List.mem_append_right _ (mem_eraseF.mpr ⟨hCin, hne⟩), hD2, hWT0, fun ξ => ?_⟩,
                fun ξ => ⟨hWFL, hCWR ξ, hArC, hW0C⟩⟩
        obtain ⟨hsub, hbud, hord⟩ := hstep ξ
        exact ⟨reduce_passive_cons hsub, by omega, nsum_lt_right _ hord⟩
    | cut D =>
      rw [hrR] at hLCR hCWR
      simp only [h2_rule, hrR, h2_ord, h2_ar_bound, h2_end, h2_child]
      obtain ⟨hposR, hrk, hsub0, hsub1, hstep⟩ := hLCR
      simp only [↓reduceIte] at hrk ⊢
      refine ⟨⟨ordLt_zero_nsum_right _ hposR, ⟨hrk.1, by omega⟩,
               reduce_passive_cons hsub0, reduce_passive_cons hsub1, fun b => ?_⟩,
              fun ξ b => ⟨hWFL, hCWR ξ b, hArC, hW0C⟩⟩
      obtain ⟨hbud, hord⟩ := hstep b
      exact ⟨by omega, nsum_lt_right _ hord⟩
  | e2 t ih =>
    intro hWFt
    obtain ⟨hLCt, hCWt⟩ := ih hWFt
    unfold LC at hLCt ⊢
    cases hrt : h2_rule S t with
    | ax =>
      rw [hrt] at hLCt
      simp only [h2_rule, hrt, h2_end]
      exact ⟨hLCt, fun _ => trivial⟩
    | rep =>
      rw [hrt] at hLCt hCWt
      simp only [h2_rule, hrt, h2_ord, h2_ar_bound, h2_end, h2_child]
      refine ⟨⟨ordLt_zero_mkOmegaPow _, fun ξ => ?_⟩, fun ξ => hCWt ξ⟩
      obtain ⟨hsub, hbud, hord⟩ := hLCt.2 ξ
      exact ⟨hsub, by omega, omegaPow_lt hord⟩
    | conj A =>
      rw [hrt] at hLCt hCWt
      simp only [h2_rule, hrt, h2_ord, h2_ar_bound, h2_end, h2_child]
      obtain ⟨_, hAin, hC2, hstep⟩ := hLCt
      refine ⟨⟨ordLt_zero_mkOmegaPow _, hAin, hC2, fun ξ hWT => ?_⟩, fun ξ hWT => hCWt ξ hWT⟩
      obtain ⟨hsub, hbud, hord⟩ := hstep ξ hWT
      exact ⟨hsub, by omega, omegaPow_lt hord⟩
    | disj A ζ =>
      rw [hrt] at hLCt hCWt
      simp only [h2_rule, hrt, h2_ord, h2_ar_bound, h2_end, h2_child]
      obtain ⟨_, hAin, hD2, hWT, hstep⟩ := hLCt
      refine ⟨⟨ordLt_zero_mkOmegaPow _, hAin, hD2, hWT, fun ξ => ?_⟩, fun ξ => hCWt ξ⟩
      obtain ⟨hsub, hbud, hord⟩ := hstep ξ
      exact ⟨hsub, by omega, omegaPow_lt hord⟩
    | cut C =>
      rw [hrt] at hLCt hCWt
      simp only [h2_rule, hrt, h2_child]
      obtain ⟨_, hrk, hsub0, hsub1, hstep⟩ := hLCt
      simp only [↓reduceIte] at hrk
      have ⟨hbud0, hord0⟩ := hstep false
      have ⟨hbud1, hord1⟩ := hstep true
      by_cases hW0C : isW0For C = true
      · simp only [hW0C, ↓reduceIte, h2_ord, h2_ar_bound, h2_end]
        refine ⟨⟨ordLt_zero_mkOmegaPow _, fun _ => ?_⟩,
                fun _ => ⟨hCWt .unit true, hCWt .unit false, hrk.1, hW0C⟩⟩
        exact ⟨eliminate_cut hsub0 hsub1, by omega, two_principals_lt hord1 hord0⟩
      · have hW0Neg : isW0For (negC C) = true := by
          rcases ar_w0For_or_dual C with h1 | h2
          · exact absurd h1 hW0C
          · exact h2
        have hF : isW0For C = false := Bool.eq_false_iff.mpr hW0C
        simp only [hF, Bool.false_eq_true, ↓reduceIte, h2_ord, h2_ar_bound, h2_end]
        refine ⟨⟨ordLt_zero_mkOmegaPow _, fun _ => ?_⟩,
                fun _ => ⟨hCWt .unit false, hCWt .unit true,
                          by rw [highRank_negC]; exact hrk.1, hW0Neg⟩⟩
        exact ⟨eliminate_cut_flip hsub0 hsub1,
               by rw [arRank_negC]; omega,
               two_principals_lt hord0 hord1⟩

/-- Root initialization `H0 → E1^d → F` (Theorem 2.1). -/
def h2Root (S : ValidH0System) (h0 : S.Node) : H2 S :=
  .f (wrapE1 S (S.highBound h0) (.h0 h0))

/-- **Theorem 2.1 (`theorem_2_1_main_LC_and_ordinal`)**:
    For any valid closed `H0` root `h0`:
    1. `H2.WF S (h2Root S h0)`, `h2_ar_bound S (h2Root S h0) = 0`, `h2_end S (h2Root S h0) = S.endSeq h0`.
    2. Initial Veblen ordinal is strictly below `ε_{ε_0} = φ₁(φ₁(0)) < φ₂(0)`.
    3. Every step preserves `H2.WF` & `LC₂`, preserves `h2_ar_bound = 0` (ruling out any `Cut`),
       and strictly decreases `h2_ord` in `ordLt`! -/
theorem theorem_2_1_main_LC_and_ordinal (S : ValidH0System) (h0 : S.Node) (hWF0 : S.WF h0) :
    H2.WF S (h2Root S h0) ∧
    h2_ar_bound S (h2Root S h0) = 0 ∧
    h2_end S (h2Root S h0) = S.endSeq h0 ∧
    ordLt (h2_ord S (h2Root S h0)) (mkPhi1 (mkPhi1 O_zero)) := by
  unfold h2Root
  refine ⟨?_, rfl, ?_, ?_⟩
  · refine ⟨wrapE1_WF S (S.highBound h0) hWF0, ?_⟩
    rw [wrapE1_high_bound]
    simp [h1_high_bound]
  · simp [h2_end, wrapE1_end, h1_end]
  · simp only [h2_ord, wrapE1_ord, h1_ord]
    apply phi1_lt
    exact iterOmegaPow_lt_eps0 (S.hOrdEps0 h0 hWF0) (S.highBound h0)

/-! ## Section 6: Semantic False-Side Invariant & Finite Witness Extraction (Theorem 2.2) -/

/-- **Semantic False-Side Invariant** (Theorem 2.2(1)):
    every non-target formula in `h2_end S t` is a closed arithmetic formula that is FALSE in `ℕ`. -/
def FalseSideInv (S : ValidH0System) (T : CForm) (t : H2 S) : Prop :=
  ∀ F ∈ h2_end S t, F ≠ T → highRank F = 0 ∧ noFreeSetVar F = true ∧ ¬ holds F

/-- Explicit single-step preservation of `LC` (`step_preserves_LC`). -/
theorem step_preserves_LC (S : ValidH0System) (t : H2 S) (hWF : H2.WF S t) :
    LC true (h2_end S) (h2_ord S) (h2_ar_bound S) (h2_rule S) (h2_child S) t :=
  (h2_LC_and_WF S t hWF).1

/-- Explicit single-step strict ordinal descent (`step_decreases_ord`). -/
theorem step_decreases_ord (S : ValidH0System) (t : H2 S) (hWF : H2.WF S t) (ξ : Idx) :
    match h2_rule S t with
    | .ax     => True
    | .rep    => ordLt (h2_ord S (h2_child S t ξ)) (h2_ord S t)
    | .conj A => WellTypedIdx A ξ → ordLt (h2_ord S (h2_child S t ξ)) (h2_ord S t)
    | .disj _ _ => ordLt (h2_ord S (h2_child S t ξ)) (h2_ord S t)
    | .cut _  => ∀ b : Bool, ordLt (h2_ord S (h2_child S t (.bit b))) (h2_ord S t) := by
  have hLC := (h2_LC_and_WF S t hWF).1
  unfold LC at hLC
  cases hr : h2_rule S t <;> rw [hr] at hLC
  · trivial
  · exact (hLC.2 ξ).2.2
  · intro hWT; exact (hLC.2.2.2 ξ hWT).2.2
  · exact (hLC.2.2.2.2 ξ).2.2
  · intro b; exact (hLC.2.2.2.2 b).2

/-- **Single-Step False-Side Descent or Witness Discovery (`step_preserves_false_side`)**:
    At any well-formed `t : H2 S` with `h2_ar_bound = 0` satisfying `FalseSideInv S (.exNum x φ) t`,
    EITHER an explicit true witness `u : Nat` with `holds (substNumC x u φ)` is immediately emitted,
    OR there exists a premise index `ξ` such that `t' := h2_child S t ξ` preserves `H2.WF` (hence `LC`),
    preserves `h2_ar_bound = 0`, strictly decreases `h2_ord` in `ordLt`, and preserves `FalseSideInv`! -/
theorem step_preserves_false_side (S : ValidH0System) (x : Nat) (φ : CForm)
    (hHighT : highRank (.exNum x φ) = 0)
    (hClosedT : noFreeSetVar (.exNum x φ) = true)
    (t : H2 S) (hWF : H2.WF S t) (hAr0 : h2_ar_bound S t = 0)
    (hInv : FalseSideInv S (.exNum x φ) t) :
    (∃ u : Nat, holds (substNumC x u φ)) ∨
    (∃ ξ : Idx,
      H2.WF S (h2_child S t ξ) ∧
      h2_ar_bound S (h2_child S t ξ) = 0 ∧
      ordLt (h2_ord S (h2_child S t ξ)) (h2_ord S t) ∧
      FalseSideInv S (.exNum x φ) (h2_child S t ξ)) := by
  obtain ⟨hLC, hCW⟩ := h2_LC_and_WF S t hWF
  unfold LC at hLC
  cases hr : h2_rule S t with
  | ax =>
    rw [hr] at hLC
    obtain ⟨L, hLin, hLtrue⟩ := hLC
    have hne : L ≠ .exNum x φ := by intro heq; subst heq; simp [isTrueLit] at hLtrue
    have hLfalse := (hInv L hLin hne).2.2
    exact absurd (holds_of_isTrueLit hLtrue) hLfalse
  | cut C =>
    rw [hr] at hLC
    obtain ⟨_, ⟨_, hbud⟩, _⟩ := hLC
    omega
  | rep =>
    rw [hr] at hLC hCW
    obtain ⟨_, hstep⟩ := hLC
    obtain ⟨hsub, hbud, hord⟩ := hstep .unit
    right
    refine ⟨.unit, hCW .unit, by omega, hord, ?_⟩
    intro F hF hne
    exact hInv F (hsub F hF) hne
  | conj A =>
    rw [hr] at hLC hCW
    obtain ⟨_, hAin, hC2, hstep⟩ := hLC
    have hne : A ≠ .exNum x φ := by intro heq; subst heq; simp [isConj2] at hC2
    obtain ⟨hArA, hClA, hFalseA⟩ := hInv A hAin hne
    obtain ⟨ξ, hWT, hFalseComp⟩ := holds_conj2_false_exists hC2 hArA hClA hFalseA
    obtain ⟨hsub, hbud, hord⟩ := hstep ξ hWT
    have ⟨hArComp, hClComp⟩ := compC_preserves_ar_closed hArA hClA hWT
    right
    refine ⟨ξ, hCW ξ hWT, by omega, hord, ?_⟩
    intro F hF hneT
    rcases List.mem_cons.mp (hsub F hF) with rfl | hInT
    · exact ⟨hArComp, hClComp, hFalseComp⟩
    · exact hInv F hInT hneT
  | disj A ζ =>
    rw [hr] at hLC hCW
    obtain ⟨_, hAin, hD2, hWTζ, hstep⟩ := hLC
    obtain ⟨hsub, hbud, hord⟩ := hstep .unit
    by_cases hAT : A = .exNum x φ
    · subst hAT
      cases ζ with
      | num u =>
        cases Classical.em (holds (substNumC x u φ)) with
        | inl hWit => exact Or.inl ⟨u, hWit⟩
        | inr hNotWit =>
          have ⟨hArComp, hClComp⟩ := compC_preserves_ar_closed hHighT hClosedT hWTζ
          right
          refine ⟨.unit, hCW .unit, by omega, hord, ?_⟩
          intro F hF hneT
          rcases List.mem_cons.mp (hsub F hF) with rfl | hInT
          · exact ⟨hArComp, hClComp, hNotWit⟩
          · exact hInv F hInT hneT
      | _ => cases hWTζ
    · obtain ⟨hArA, hClA, hFalseA⟩ := hInv A hAin hAT
      have hFalseComp := holds_disj2_false_comp hD2 hArA hClA hWTζ hFalseA
      have ⟨hArComp, hClComp⟩ := compC_preserves_ar_closed hArA hClA hWTζ
      right
      refine ⟨.unit, hCW .unit, by omega, hord, ?_⟩
      intro F hF hneT
      rcases List.mem_cons.mp (hsub F hF) with rfl | hInT
      · exact ⟨hArComp, hClComp, hFalseComp⟩
      · exact hInv F hInT hneT

/-- **Theorem 2.2 (`theorem_2_2_witness_extraction` — Finite Termination to a True Witness)**:
    By well-founded induction on `wellFounded_ordLt` (`< φ₂(0)`), controlled descent from any
    well-formed cut-free (`h2_ar_bound = 0`) Stage-2 derivation of a closed `Σ⁰₁` arithmetic
    sentence `∃ x φ(x)` terminates in finitely many steps with a true witness `u : Nat`! -/
theorem theorem_2_2_witness_extraction (S : ValidH0System)
    (x : Nat) (φ : CForm)
    (hHighT : highRank (.exNum x φ) = 0)
    (hClosedT : noFreeSetVar (.exNum x φ) = true) :
    ∀ t : H2 S, H2.WF S t → h2_ar_bound S t = 0 → FalseSideInv S (.exNum x φ) t →
      ∃ u : Nat, holds (substNumC x u φ) := by
  -- Well-founded induction on `α := h2_ord S t` using `wellFounded_ordLt`!
  have hMain : ∀ α : NFOrd, ∀ t : H2 S,
      h2_ord S t = α → H2.WF S t → h2_ar_bound S t = 0 → FalseSideInv S (.exNum x φ) t →
      ∃ u : Nat, holds (substNumC x u φ) := by
    intro α
    refine WellFounded.induction wellFounded_ordLt (C := fun α =>
      ∀ t : H2 S, h2_ord S t = α → H2.WF S t → h2_ar_bound S t = 0 →
        FalseSideInv S (.exNum x φ) t → ∃ u : Nat, holds (substNumC x u φ)) α ?_
    intro α ih t hOrdEq hWF hAr0 hInv
    rcases step_preserves_false_side S x φ hHighT hClosedT t hWF hAr0 hInv with hWit | ⟨ξ, hWF', hAr0', hOrdLt, hInv'⟩
    · exact hWit
    · exact ih (h2_ord S (h2_child S t ξ)) (hOrdEq ▸ hOrdLt) (h2_child S t ξ) rfl hWF' hAr0' hInv'
  intro t hWF hAr0 hInv
  exact hMain (h2_ord S t) t rfl hWF hAr0 hInv

/-- **End-to-End Controlled-Descent Witness Extraction from Stage 0 (`theorem_2_2_from_H0_root`)**:
    Starting from ANY valid closed natural-order-`BI` `H0` derivation `h0` with end sequent
    `⊆ {∃ x φ(x)}` (closed arithmetic `Σ⁰₁`), the `H0 → E1^d → F` pipeline (`h2Root S h0`)
    eliminates all high cuts and arithmetic cuts and extracts a true numerical witness
    `∃ u : Nat, holds (substNumC x u φ)`! -/
theorem theorem_2_2_from_H0_root (S : ValidH0System)
    (h0 : S.Node) (hWF0 : S.WF h0)
    (x : Nat) (φ : CForm)
    (hHighT : highRank (.exNum x φ) = 0)
    (hClosedT : noFreeSetVar (.exNum x φ) = true)
    (hEnd : ∀ F ∈ S.endSeq h0, F = .exNum x φ) :
    ∃ u : Nat, holds (substNumC x u φ) := by
  obtain ⟨hWF2, hAr0, hEnd2, _⟩ := theorem_2_1_main_LC_and_ordinal S h0 hWF0
  apply theorem_2_2_witness_extraction S x φ hHighT hClosedT (h2Root S h0) hWF2 hAr0
  intro F hF hne
  rw [hEnd2] at hF
  exact absurd (hEnd F hF) hne

/-! ## Section 7: Concrete Instantiation of `ValidH0System` (`Ax`, `Id`, `CA`, `Cut`, Natural-Order `BI`) -/

/-- Exact comprehension axiom formula `∃ X ∀ x ((¬M ∨ x ∈ X) ∧ (x ∉ X ∨ M))`. -/
def caFormula (X x : Nat) (M : CForm) : CForm :=
  .exSet X (.allNum x (.conj (.disj (negC M) (.mem (.var x) (.var X)))
                             (.disj (.nmem (.var x) (.var X)) M)))

/-- Exact indexed closed `RWProof` + derived `H0` derivation trees `ClosedH0 Γ b α`
    covering `Ax`, `Id`/`IdStep`, `Rep`, `Conj`, `Disj`, `Cut` (including `CA`, `IA`,
    and natural-order `barNatPi11` unfolding via `bi_unfolding_ordinals`!), witnessing
    non-vacuity of `ValidH0System`! -/
inductive ClosedH0 : List CForm → Nat → NFOrd → Type where
  | ax   {Γ : List CForm} (L : CForm) (hIn : L ∈ Γ) (hTrue : isTrueLit L = true) :
         ClosedH0 Γ 0 O_zero
  | id   {Γ : List CForm} (A : CForm) (hAr : highRank A = 0) (hCl : noFreeSetVar A = true)
         (hA : A ∈ Γ) (hNeg : negC A ∈ Γ) :
         ClosedH0 Γ 0 (O_nat (2 * arRank A + 2))
  | idS  {Γ : List CForm} (A : CForm) (ξ : Idx) (hAr : highRank A = 0)
         (hCl : noFreeSetVar A = true) (hC2 : isConj2 A = true) (hWT : WellTypedIdx A ξ)
         (hNeg : negC A ∈ Γ) (hComp : compC A ξ ∈ Γ) :
         ClosedH0 Γ 0 (O_nat (2 * arRank A + 1))
  | rep  {Γ Γ' : List CForm} {b b' : Nat} {α β : NFOrd}
         (c : ClosedH0 Γ' b' α)
         (hSub : Subseq Γ' Γ) (hB : b' ≤ b) (hOrd : ordLt α β) (hPos : ordLt O_zero β) :
         ClosedH0 Γ b β
  | conj {Γ : List CForm} (A : CForm) {b : Nat} {β : NFOrd}
         (hIn : A ∈ Γ) (hC2 : isConj2 A = true) (hPos : ordLt O_zero β)
         (childSpec : Idx → List CForm × Nat × NFOrd)
         (children : (ξ : Idx) → WellTypedIdx A ξ →
           ClosedH0 (childSpec ξ).1 (childSpec ξ).2.1 (childSpec ξ).2.2)
         (hSub : ∀ ξ, WellTypedIdx A ξ → Subseq (childSpec ξ).1 (compC A ξ :: Γ))
         (hB : ∀ ξ, WellTypedIdx A ξ → (childSpec ξ).2.1 ≤ b)
         (hOrd : ∀ ξ, WellTypedIdx A ξ → ordLt (childSpec ξ).2.2 β) :
         ClosedH0 Γ b β
  | disj {Γ Γ' : List CForm} (A : CForm) (ζ : Idx) {b b' : Nat} {α β : NFOrd}
         (hIn : A ∈ Γ) (hD2 : isDisj2 A = true) (hWT : WellTypedIdx A ζ) (hPos : ordLt O_zero β)
         (c : ClosedH0 Γ' b' α)
         (hSub : Subseq Γ' (compC A ζ :: Γ)) (hB : b' ≤ b) (hOrd : ordLt α β) :
         ClosedH0 Γ b β
  | cut  {Γ Γ0 Γ1 : List CForm} (C : CForm) {b b0 b1 : Nat} {α0 α1 β : NFOrd}
         (hC : highRank C ≤ b) (hPos : ordLt O_zero β)
         (c0 : ClosedH0 Γ0 b0 α0) (c1 : ClosedH0 Γ1 b1 α1)
         (hSub0 : Subseq Γ0 (C :: Γ)) (hSub1 : Subseq Γ1 (negC C :: Γ))
         (hB0 : b0 ≤ b) (hB1 : b1 ≤ b) (hOrd0 : ordLt α0 β) (hOrd1 : ordLt α1 β) :
         ClosedH0 Γ b β

/-- Packaged concrete `H0` node with ordinal `< ε₀`. -/
structure ClosedH0Node where
  Γ      : List CForm
  b      : Nat
  α      : NFOrd
  hEps0  : ordLt α (mkPhi1 O_zero)
  deriv  : ClosedH0 Γ b α

/-- Helper: orient an arithmetic formula `A` (`highRank A = 0`) so it is either a true literal,
    has a true dual literal, or `orientId A` is `isConj2`. -/
private def orientId (A : CForm) : CForm :=
  if isConj2 A then A else negC A

private theorem orientId_cases {A : CForm} (hAr : highRank A = 0) :
    isTrueLit A = true ∨ isTrueLit (negC A) = true ∨ isConj2 (orientId A) = true := by
  cases A with
  | eq s t =>
    by_cases h : evalTerm s = evalTerm t
    · exact Or.inl (by simp [isTrueLit, h])
    · exact Or.inr (Or.inl (by simp [negC, isTrueLit, h]))
  | neq s t =>
    by_cases h : evalTerm s = evalTerm t
    · exact Or.inr (Or.inl (by simp [negC, isTrueLit, h]))
    · exact Or.inl (by simp [isTrueLit, h])
  | mem _ _ | conj _ _ | allNum _ _ => exact Or.inr (Or.inr (by simp [orientId, isConj2]))
  | nmem _ _ | disj _ _ | exNum _ _ => exact Or.inr (Or.inr (by simp [orientId, isConj2, negC]))
  | allSet _ _ | exSet _ _ => simp [highRank] at hAr

private theorem arRank_orientId (A : CForm) : arRank (orientId A) = arRank A := by
  unfold orientId; split <;> simp [arRank_negC]

private theorem highRank_orientId (A : CForm) : highRank (orientId A) = highRank A := by
  unfold orientId; split <;> simp [highRank_negC]

private theorem noFreeSetVar_orientId (A : CForm) : noFreeSetVar (orientId A) = noFreeSetVar A := by
  unfold orientId; split <;> simp [noFreeSetVar_negC]

/-- Rule selector for `ClosedH0Node`. -/
def ClosedH0Node.rule : ClosedH0Node → Rule
  | ⟨_, _, _, _, .ax _ _ _⟩ => .ax
  | ⟨_, _, _, _, .id A _ _ _ _⟩ =>
      if isTrueLit A || isTrueLit (negC A) then .ax
      else .conj (orientId A)
  | ⟨_, _, _, _, .idS A ξ _ _ _ _ _ _⟩ => .disj (negC A) ξ
  | ⟨_, _, _, _, .rep _ _ _ _ _⟩ => .rep
  | ⟨_, _, _, _, .conj A _ _ _ _ _ _ _ _⟩ => .conj A
  | ⟨_, _, _, _, .disj A ζ _ _ _ _ _ _ _ _⟩ => .disj A ζ
  | ⟨_, _, _, _, .cut C _ _ _ _ _ _ _ _ _ _⟩ => .cut C

/-- Child transition for `ClosedH0Node` (including full `Id → IdStep → Id` arithmetic expansion!). -/
def ClosedH0Node.child : ClosedH0Node → Idx → ClosedH0Node
  | n@⟨_, _, _, _, .ax _ _ _⟩, _ => n
  | n@⟨Γ, _, _, _, .id A hAr hCl hA hNeg⟩, ξ =>
      if hLit : isTrueLit A || isTrueLit (negC A) then n
      else
        let A' := orientId A
        have hC2' : isConj2 A' = true := by
          rcases orientId_cases hAr with h1 | h2 | h3
          · exfalso; simp [h1] at hLit
          · exfalso; simp [h2] at hLit
          · exact h3
        if hWT : WellTypedIdx A' ξ then
          have hNeg' : negC A' ∈ Γ := by
            unfold A' orientId
            by_cases hc : isConj2 A = true
            · simp [hc, hNeg]
            · simp [hc, negC_involutive, hA]
          have hOrd' : ordLt (O_nat (2 * arRank A' + 1)) (mkPhi1 O_zero) :=
            ordLt_trans (nat_lt_omega _) (omegaPow_lt_phi1 (omegaPow_lt_phi1 (ordLt_zero_mkPhi1 O_zero)))
          ⟨compC A' ξ :: Γ, 0, O_nat (2 * arRank A' + 1), hOrd',
           .idS A' ξ (by rw [highRank_orientId]; exact hAr)
             (by rw [noFreeSetVar_orientId]; exact hCl)
             hC2' hWT (List.mem_cons_of_mem _ hNeg') (List.mem_cons_self ..)⟩
        else n
  | ⟨Γ, _, _, _, .idS A ξ0 hAr hCl _ hWT _ hComp⟩, _ =>
      have hArC := (compC_preserves_ar_closed hAr hCl hWT).1
      have hClC := (compC_preserves_ar_closed hAr hCl hWT).2
      have hOrd' : ordLt (O_nat (2 * arRank (compC A ξ0) + 2)) (mkPhi1 O_zero) :=
        ordLt_trans (nat_lt_omega _) (omegaPow_lt_phi1 (omegaPow_lt_phi1 (ordLt_zero_mkPhi1 O_zero)))
      ⟨compC (negC A) ξ0 :: Γ, 0, O_nat (2 * arRank (compC A ξ0) + 2), hOrd',
       .id (compC A ξ0) hArC hClC (List.mem_cons_of_mem _ hComp)
         (by rw [dual_part hWT]; exact List.mem_cons_self ..)⟩
  | ⟨_, _, _, hEps, .rep c _ _ hOrd _⟩, _ => ⟨_, _, _, ordLt_trans hOrd hEps, c⟩
  | n@⟨_, _, _, hEps, .conj A _ _ _ childSpec children _ _ hOrd⟩, ξ =>
      if hWT : WellTypedIdx A ξ then
        ⟨(childSpec ξ).1, (childSpec ξ).2.1, (childSpec ξ).2.2,
         ordLt_trans (hOrd ξ hWT) hEps, children ξ hWT⟩
      else n
  | ⟨_, _, _, hEps, .disj _ _ _ _ _ _ c _ _ hOrd⟩, _ => ⟨_, _, _, ordLt_trans hOrd hEps, c⟩
  | ⟨_, _, _, hEps, .cut _ _ _ c0 c1 _ _ _ _ hOrd0 hOrd1⟩, ξ =>
      match ξ with
      | .bit true => ⟨_, _, _, ordLt_trans hOrd1 hEps, c1⟩
      | _         => ⟨_, _, _, ordLt_trans hOrd0 hEps, c0⟩

/-- Concrete `ValidH0System` instance for `ClosedH0Node` (ZERO `sorry`, ZERO axioms!). -/
def concreteH0System : ValidH0System where
  Node := ClosedH0Node
  WF := fun _ => True
  endSeq := ClosedH0Node.Γ
  ord := ClosedH0Node.α
  highBound := ClosedH0Node.b
  rule := ClosedH0Node.rule
  child := ClosedH0Node.child
  hLC := by
    intro ⟨Γ, b, α, hEps, d⟩ _
    cases d with
    | ax L hIn hTrue =>
      unfold LC
      simp only [ClosedH0Node.rule]
      exact ⟨L, hIn, hTrue⟩
    | id A hAr hCl hA hNeg =>
      unfold LC
      simp only [ClosedH0Node.rule]
      by_cases hLit : (isTrueLit A || isTrueLit (negC A)) = true
      · simp only [hLit, ↓reduceIte]
        rcases Bool.or_eq_true_iff.mp hLit with h1 | h2
        · exact ⟨A, hA, h1⟩
        · exact ⟨negC A, hNeg, h2⟩
      · have hF : (isTrueLit A || isTrueLit (negC A)) = false := Bool.eq_false_iff.mpr hLit
        simp only [hF, Bool.false_eq_true, ↓reduceIte, ClosedH0Node.child]
        have hC2' : isConj2 (orientId A) = true := by
          rcases orientId_cases hAr with h1 | h2 | h3
          · exfalso; simp [h1] at hLit
          · exfalso; simp [h2] at hLit
          · exact h3
        have hIn' : orientId A ∈ Γ := by
          unfold orientId; by_cases hc : isConj2 A = true <;> simp [hc, hA, hNeg]
        refine ⟨nat_ord_lt (by omega : 0 < 2 * arRank A + 2), hIn', hC2', fun ξ hWT => ?_⟩
        simp only [hWT, ↓reduceDIte]
        rw [arRank_orientId]
        exact ⟨subseq_refl _, Nat.le_refl 0, nat_ord_lt (by omega)⟩
    | idS A ξ hAr hCl hC2 hWT hNeg hComp =>
      unfold LC
      simp only [ClosedH0Node.rule, ClosedH0Node.child]
      have hD2 : isDisj2 (negC A) = true := by rw [isDisj2_negC]; exact hC2
      have hWTNeg : WellTypedIdx (negC A) ξ := (wellTypedIdx_negC A ξ).mpr hWT
      refine ⟨nat_ord_lt (by omega : 0 < 2 * arRank A + 1), hNeg, hD2, hWTNeg, fun _ => ?_⟩
      exact ⟨subseq_refl _, Nat.le_refl 0, (id_unfolding_ordinals hAr hWT).2⟩
    | rep c hSub hB hOrd hPos =>
      unfold LC
      simp only [ClosedH0Node.rule, ClosedH0Node.child]
      exact ⟨hPos, fun _ => ⟨hSub, hB, hOrd⟩⟩
    | conj A hIn hC2 hPos childSpec children hSub hB hOrd =>
      unfold LC
      simp only [ClosedH0Node.rule, ClosedH0Node.child]
      refine ⟨hPos, hIn, hC2, fun ξ hWT => ?_⟩
      simp only [hWT, ↓reduceDIte]
      exact ⟨hSub ξ hWT, hB ξ hWT, hOrd ξ hWT⟩
    | disj A ζ hIn hD2 hWT hPos c hSub hB hOrd =>
      unfold LC
      simp only [ClosedH0Node.rule, ClosedH0Node.child]
      exact ⟨hPos, hIn, hD2, hWT, fun _ => ⟨hSub, hB, hOrd⟩⟩
    | cut C hC hPos c0 c1 hSub0 hSub1 hB0 hB1 hOrd0 hOrd1 =>
      unfold LC
      simp only [ClosedH0Node.rule, ClosedH0Node.child]
      refine ⟨hPos, hC, hSub0, hSub1, fun b0 => ?_⟩
      cases b0
      · exact ⟨hB0, hOrd0⟩
      · exact ⟨hB1, hOrd1⟩
  hChildWF := by
    intro h ξ _
    cases ClosedH0Node.rule h <;> simp
  hOrdEps0 := fun h _ => h.hEps0

/-- **Concrete End-to-End Witness Extraction Theorem (`theorem_2_2_concrete_extraction`)**:
    Every closed `ClosedH0Node` derivation of a closed `Σ⁰₁` arithmetic sentence `∃ x φ(x)`
    extracts a true numerical witness `∃ u : Nat, holds (substNumC x u φ)` via the
    verified `H0 → E1^d → F` Buchholz controlled-descent machine! -/
theorem theorem_2_2_concrete_extraction
    (p : ClosedH0Node) (x : Nat) (φ : CForm)
    (hHighT : highRank (.exNum x φ) = 0)
    (hClosedT : noFreeSetVar (.exNum x φ) = true)
    (hEnd : ∀ F ∈ p.Γ, F = .exNum x φ) :
    ∃ u : Nat, holds (substNumC x u φ) :=
  theorem_2_2_from_H0_root concreteH0System p trivial x φ hHighT hClosedT hEnd

end ProtocolC.A2ControlledDescent
