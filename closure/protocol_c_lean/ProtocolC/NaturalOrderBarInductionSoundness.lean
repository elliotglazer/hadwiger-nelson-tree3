/-
  Protocol C — Agent PC-PI12-BI: Natural-Order Bar Induction Soundness,
  `< ε₀` Well-Foundedness Bridge, Proof-Tree BI/Cut Metrics & Reflection.

  Pure Lean 4 (`Init` + `ProtocolC.TargetCalculus` + `ProtocolC.ATR0Calibration`
  + `ProtocolC.CantorNormalFormAndHardyArith` ONLY):
    1. Well-Foundedness (`Acc`), Progressive-Predicate Induction, and Bar-Induction
       Equivalence on general relations, specialized constructively to `<` on `Nat`
       and `< ε₀` (`CNFLt`, via `cnfLt_wf`), plus constructive standard-model
       soundness of Natural-Order Bar Induction for ALL `TargetCalculus.NNFForm`
       predicates (arbitrary quantifier complexity, not restricted to `Π¹₂`).
    2. Exact Subsystem Conservation & Proof-Tree Metrics extending `ATR0Calibration`:
       `rwCutCount`, `rwBIDepth`, `rwNodes`, exact additivity/max equations under
       `cut`, `wk`, `and`, `or0`, `or1`, `bi`, characterization
       `rwBICount p = 0 ↔ rwIsACA0 p` (under `checkDomain p`), `rwBICount ≤ rwNodes`,
       cut-composition BI-budget conservation, and the 99-obligation ledger proof
       that `C4-01` contributes at most `1` BI instance above `ACA₀`.
    3. Constructive `Σ⁰₁` zero-BI reflection and full standard-model soundness
       reflection for `rwIsNaturalOrderPi12BI` and `rwIsACA0`.

  Hygiene contract:
    - ZERO Mathlib
    - ZERO `sorry` / `admit`
    - ZERO `native_decide`
    - ZERO custom axioms
-/

import ProtocolC.TargetCalculus
import ProtocolC.ATR0Calibration
import ProtocolC.CantorNormalFormAndHardyArith

namespace ProtocolC.NaturalOrderBarInductionSoundness

open ProtocolC.TargetCalculus
open ProtocolC.ATR0Calibration
open ProtocolC.CantorNormalFormAndHardyArith

/-! =========================================================================
    PART 1. WELL-FOUNDEDNESS (`Acc`), PROGRESSIVE INDUCTION & BAR INDUCTION
            ON GENERAL ORDERS, `<` ON `Nat`, AND `< ε₀` (`CNFLt`)
    ========================================================================= -/

/-- A predicate `P` is progressive along a binary relation `R` if `P x` holds
    whenever `P y` holds for all `R`-predecessors `y` of `x`. -/
def IsProgressive {α : Type} (R : α → α → Prop) (P : α → Prop) : Prop :=
  ∀ x : α, (∀ y : α, R y x → P y) → P x

/-- Full transfinite (progressive-predicate) induction principle for `R`. -/
def SatisfiesTransfiniteInd {α : Type} (R : α → α → Prop) : Prop :=
  ∀ P : α → Prop, IsProgressive R P → ∀ x : α, P x

/-- Generalized second-order bar-induction schema for `R` over arbitrary parameter types `β`. -/
def SatisfiesGenBarInd {α : Type} (R : α → α → Prop) : Prop :=
  ∀ (β : Type) (Q : α → β → Prop),
    (∀ x : α, (∀ y : α, R y x → ∀ s : β, Q y s) → ∀ s : β, Q x s) →
    ∀ x : α, ∀ s : β, Q x s

/-- Exact `Π¹₂` relational bar-induction schema along `R`:
    if `∀ Y, ∃ Z, M x Y Z` is progressive along `R`, it holds for all `x`. -/
def SatisfiesPi12BarInd {α : Type} (R : α → α → Prop) : Prop :=
  ∀ M : α → (Nat → Prop) → (Nat → Prop) → Prop,
    (∀ x : α,
      (∀ y : α, R y x → ∀ Y : Nat → Prop, ∃ Z : Nat → Prop, M y Y Z) →
      ∀ Y : Nat → Prop, ∃ Z : Nat → Prop, M x Y Z) →
    ∀ x : α, ∀ Y : Nat → Prop, ∃ Z : Nat → Prop, M x Y Z

/-- Constructive equivalence 1: `WellFounded R ↔ SatisfiesTransfiniteInd R`. -/
theorem wf_iff_transfiniteInd {α : Type} (R : α → α → Prop) :
    WellFounded R ↔ SatisfiesTransfiniteInd R := by
  constructor
  · intro hwf P hprog x
    exact hwf.induction x hprog
  · intro hind
    refine WellFounded.intro ?_
    exact hind (Acc R) (fun x ih => Acc.intro x ih)

/-- Constructive equivalence 2: `WellFounded R ↔ SatisfiesGenBarInd R`. -/
theorem wf_iff_genBarInd {α : Type} (R : α → α → Prop) :
    WellFounded R ↔ SatisfiesGenBarInd R := by
  constructor
  · intro hwf β Q hprog x
    exact hwf.induction (C := fun a => ∀ s : β, Q a s) x hprog
  · intro hbi
    refine WellFounded.intro ?_
    intro x
    have h := hbi Unit (fun a _ => Acc R a)
      (fun a ih _ => Acc.intro a (fun y hy => ih y hy ()))
      x ()
    exact h

/-- Constructive equivalence 3: `WellFounded R ↔ SatisfiesPi12BarInd R`. -/
theorem wf_iff_pi12BarInd {α : Type} (R : α → α → Prop) :
    WellFounded R ↔ SatisfiesPi12BarInd R := by
  constructor
  · intro hwf M hprog x
    exact hwf.induction
      (C := fun a => ∀ Y : Nat → Prop, ∃ Z : Nat → Prop, M a Y Z)
      x hprog
  · intro hpi12
    refine WellFounded.intro ?_
    intro x
    let M : α → (Nat → Prop) → (Nat → Prop) → Prop := fun a _ _ => Acc R a
    have hprog :
        ∀ a : α,
          (∀ y : α, R y a → ∀ Y : Nat → Prop, ∃ Z : Nat → Prop, M y Y Z) →
          ∀ Y : Nat → Prop, ∃ Z : Nat → Prop, M a Y Z := by
      intro a ih _
      refine ⟨fun _ => False, Acc.intro a ?_⟩
      intro y hy
      rcases ih y hy (fun _ => False) with ⟨_, hacc⟩
      exact hacc
    rcases hpi12 M hprog x (fun _ => False) with ⟨_, hacc⟩
    exact hacc

/-- Pointwise accessibility characterization: `Acc R x` iff every progressive predicate holds at `x`. -/
theorem acc_iff_forall_progressive {α : Type} (R : α → α → Prop) (x : α) :
    Acc R x ↔ ∀ P : α → Prop, IsProgressive R P → P x := by
  constructor
  · intro hacc P hprog
    induction hacc with
    | intro a _ ih => exact hprog a ih
  · intro hall
    exact hall (Acc R) (fun a ih => Acc.intro a ih)

/-- Constructive pullback of accessibility along an order-preserving map `f`. -/
theorem acc_of_hom {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hmono : ∀ x y, R x y → S (f x) (f y))
    {a : α} (hacc : Acc S (f a)) : Acc R a := by
  have hgen : ∀ b : β, Acc S b → ∀ x : α, f x = b → Acc R x := by
    intro b hb
    induction hb with
    | intro b _ ih =>
        intro x hx
        refine Acc.intro x ?_
        intro y hy
        have hsy : S (f y) b := hx ▸ hmono y x hy
        exact ih (f y) hsy y rfl
  exact hgen (f a) hacc a rfl

/-- Constructive pullback of well-foundedness along an order-preserving map `f`. -/
theorem wf_of_hom {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hmono : ∀ x y, R x y → S (f x) (f y))
    (hwf : WellFounded S) : WellFounded R :=
  WellFounded.intro (fun a => acc_of_hom f hmono (hwf.apply (f a)))

/-! ### 1B. Bridge from `< ε₀` (`cnfLt_wf`) to `<` on `Nat` & Constructive Bar Induction -/

/-- Exact embedding of `(Nat, <)` into `(CNF, CNFLt)` (`< ε₀`). -/
theorem nat_lt_embeds_cnfLt {m n : Nat} (h : m < n) :
    CNFLt (cnfNat m) (cnfNat n) :=
  ⟨cnfNat_isCNF m, cnfNat_isCNF n, (cnfNat_lt_iff m n).mpr h⟩

/-- Constructive well-foundedness of `<` on `Nat` pulled back directly from `cnfLt_wf` (`< ε₀`). -/
theorem nat_lt_wf_from_cnfLt_wf : WellFounded (fun m n : Nat => m < n) :=
  wf_of_hom cnfNat (fun _ _ h => nat_lt_embeds_cnfLt h) cnfLt_wf

/-- Constructive transfinite induction on `CNFLt` (`< ε₀`). -/
theorem cnfLt_transfiniteInd : SatisfiesTransfiniteInd CNFLt :=
  (wf_iff_transfiniteInd CNFLt).mp cnfLt_wf

/-- Constructive generalized bar induction on `CNFLt` (`< ε₀`). -/
theorem cnfLt_genBarInd : SatisfiesGenBarInd CNFLt :=
  (wf_iff_genBarInd CNFLt).mp cnfLt_wf

/-- Constructive `Π¹₂` bar induction on `CNFLt` (`< ε₀`). -/
theorem cnfLt_pi12BarInd : SatisfiesPi12BarInd CNFLt :=
  (wf_iff_pi12BarInd CNFLt).mp cnfLt_wf

/-- Constructive bar induction restricted directly to valid Cantor Normal Forms (`IsCNF`). -/
theorem cnf_bar_induction_on_valid (P : CNF → Prop)
    (hprog : ∀ a : CNF, IsCNF a → (∀ b : CNF, IsCNF b → cnfLt b a → P b) → P a) :
    ∀ a : CNF, IsCNF a → P a := by
  intro a
  exact cnfLt_transfiniteInd (fun x => IsCNF x → P x)
    (fun x ih hx => hprog x hx (fun y hy hlt => ih y ⟨hy, hx, hlt⟩ hy)) a

/-- Constructive transfinite induction on `<` (`Nat`). -/
theorem nat_lt_transfiniteInd : SatisfiesTransfiniteInd (fun m n : Nat => m < n) :=
  (wf_iff_transfiniteInd _).mp nat_lt_wf_from_cnfLt_wf

/-- Constructive generalized bar induction on `<` (`Nat`). -/
theorem nat_lt_genBarInd : SatisfiesGenBarInd (fun m n : Nat => m < n) :=
  (wf_iff_genBarInd _).mp nat_lt_wf_from_cnfLt_wf

/-- Constructive `Π¹₂` bar induction on `<` (`Nat`). -/
theorem nat_lt_pi12BarInd : SatisfiesPi12BarInd (fun m n : Nat => m < n) :=
  (wf_iff_pi12BarInd _).mp nat_lt_wf_from_cnfLt_wf

/-! ### 1C. Constructive Standard-Model Soundness of Natural-Order BI for ALL `NNFForm` -/

/-- The semantic relation induced by a `naturalRelation`-certified formula `rel`
    at variables `(y, x)` in environment `env` is identically `<` on `Nat`. -/
theorem naturalRelation_eval_iff {rel : Form} {y x : Nat}
    (hnat : naturalRelation rel y x = true) (env : Env) (m n : Nat) :
    holds (envUpdateNum (envUpdateNum env x n) y m) rel ↔ m < n := by
  have hxy : x ≠ y := by
    intro heq
    subst heq
    simp [naturalRelation] at hnat
  have hsound := naturalRelation_sound hnat (envUpdateNum (envUpdateNum env x n) y m)
  have hy : (envUpdateNum (envUpdateNum env x n) y m).1 y = m := by
    simp [envUpdateNum, updateNum]
  have hx : (envUpdateNum (envUpdateNum env x n) y m).1 x = n := by
    simp [envUpdateNum, updateNum, hxy]
  rw [hy, hx] at hsound
  exact hsound

/-- Well-foundedness of any `naturalRelation`-certified formula `rel` in any `Env`
    (pulled back from `nat_lt_wf_from_cnfLt_wf` via `TargetCalculus.naturalRelation_sound`). -/
theorem naturalRelation_wf {rel : Form} {y x : Nat}
    (hnat : naturalRelation rel y x = true) (env : Env) :
    WellFounded (fun m n : Nat => holds (envUpdateNum (envUpdateNum env x n) y m) rel) :=
  wf_of_hom (fun k : Nat => k)
    (fun m n h => (naturalRelation_eval_iff hnat env m n).mp h)
    nat_lt_wf_from_cnfLt_wf

/-- **Natural-Order Bar Induction Soundness for ALL `TargetCalculus.NNFForm` Predicates**
    (arbitrary quantifier complexity — not restricted to `Π¹₂` or arithmetic matrices):
    For any `φ : NNFForm`, any `naturalRelation`-certified `rel`, and any `env : Env`,
    progressiveness of `φ` along `rel` implies `∀ n, holdsNNF (envUpdateNum env x n) φ`. -/
theorem naturalOrder_bar_induction_all_NNF_sound
    {rel : Form} {y x : Nat} (hnat : naturalRelation rel y x = true)
    (φ : NNFForm) (env : Env)
    (hprog : ∀ n : Nat,
      (∀ m : Nat, holds (envUpdateNum (envUpdateNum env x n) y m) rel →
        holdsNNF (envUpdateNum env x m) φ) →
      holdsNNF (envUpdateNum env x n) φ) :
    ∀ n : Nat, holdsNNF (envUpdateNum env x n) φ :=
  (naturalRelation_wf hnat env).induction (C := fun n => holdsNNF (envUpdateNum env x n) φ)
    (h := hprog)

/-- **Natural-Order `Π¹₂`-Form Bar Induction Soundness for ARBITRARY `NNFForm` Matrices**
    (removing the `isArithmeticNNF B = true` restriction):
    For any `φ : NNFForm`, any `naturalRelation`-certified `rel`, and any `env : Env`,
    progressiveness of `∀ S, ∃ T, holdsNNF (env[x↦n, Y↦S, Z↦T]) φ` along `rel`
    implies it holds for every `n : Nat` and `S : Nat → Prop`. -/
theorem naturalOrder_pi12_bi_all_NNF_sound
    {rel : Form} {y x : Nat} (hnat : naturalRelation rel y x = true)
    (Y Z : Nat) (φ : NNFForm) (env : Env)
    (hprog : ∀ n : Nat,
      (∀ m : Nat, holds (envUpdateNum (envUpdateNum env x n) y m) rel →
        ∀ S : Nat → Prop, ∃ T : Nat → Prop,
          holdsNNF (envUpdateSet (envUpdateSet (envUpdateNum env x m) Y S) Z T) φ) →
      ∀ S : Nat → Prop, ∃ T : Nat → Prop,
        holdsNNF (envUpdateSet (envUpdateSet (envUpdateNum env x n) Y S) Z T) φ) :
    ∀ n : Nat, ∀ S : Nat → Prop, ∃ T : Nat → Prop,
      holdsNNF (envUpdateSet (envUpdateSet (envUpdateNum env x n) Y S) Z T) φ :=
  (wf_iff_pi12BarInd _).mp (naturalRelation_wf hnat env)
    (fun n S T => holdsNNF (envUpdateSet (envUpdateSet (envUpdateNum env x n) Y S) Z T) φ)
    hprog

/-- Validity of the second-order well-foundedness formula of `rel`
    (in `Form` semantics) whenever `naturalRelation rel y x = true`. -/
theorem naturalOrder_wf_form_valid
    {rel : Form} {y x wfSet : Nat}
    (hnat : naturalRelation rel y x = true) (env : Env) :
    holds env (.allSet wfSet (.imp
      (.all x (.imp (.all y (.imp rel (.mem (.var y) wfSet))) (.mem (.var x) wfSet)))
      (.all x (.mem (.var x) wfSet)))) := by
  intro S hprog n
  simp only [holds, evalTerm, envUpdateSet, envUpdateNum, updateSet, updateNum, ↓reduceIte] at hprog ⊢
  refine nat_lt_transfiniteInd S ?_ n
  intro k ih
  apply hprog k
  intro m hrel
  have hlt : m < k := (naturalRelation_eval_iff hnat (envUpdateSet env wfSet S) m k).mp hrel
  exact ih m hlt


/-! =========================================================================
    PART 2. EXACT SUBSYSTEM CONSERVATION & PROOF-TREE METRICS ON `RWProof`
            (`rwBICount`, `rwCutCount`, `rwBIDepth`, `rwNodes`, LEDGER BOUND)
    ========================================================================= -/

/-- Exact count of `cut` inferences in an `RWProof`. -/
def rwCutCount : {Γ : List NNFForm} → RWProof Γ → Nat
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
  | _, .or0 _ _ _ p => rwCutCount p
  | _, .or1 _ _ _ p => rwCutCount p
  | _, .and _ _ _ p1 p2 => rwCutCount p1 + rwCutCount p2
  | _, .allNum _ _ _ _ _ _ _ p => rwCutCount p
  | _, .allSet _ _ _ _ _ _ _ p => rwCutCount p
  | _, .exNum _ _ _ _ _ p => rwCutCount p
  | _, .exSet _ _ _ _ _ p => rwCutCount p
  | _, .cut _ _ p1 p2 => 1 + rwCutCount p1 + rwCutCount p2
  | _, .wk _ p => rwCutCount p
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p1 p2 =>
      rwCutCount p1 + rwCutCount p2

/-- Maximum nesting depth of `bi` inferences along any root-to-leaf path in an `RWProof`. -/
def rwBIDepth : {Γ : List NNFForm} → RWProof Γ → Nat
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
  | _, .or0 _ _ _ p => rwBIDepth p
  | _, .or1 _ _ _ p => rwBIDepth p
  | _, .and _ _ _ p1 p2 => max (rwBIDepth p1) (rwBIDepth p2)
  | _, .allNum _ _ _ _ _ _ _ p => rwBIDepth p
  | _, .allSet _ _ _ _ _ _ _ p => rwBIDepth p
  | _, .exNum _ _ _ _ _ p => rwBIDepth p
  | _, .exSet _ _ _ _ _ p => rwBIDepth p
  | _, .cut _ _ p1 p2 => max (rwBIDepth p1) (rwBIDepth p2)
  | _, .wk _ p => rwBIDepth p
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p1 p2 =>
      1 + max (rwBIDepth p1) (rwBIDepth p2)

/-- Exact total node count (inference steps) of an `RWProof` derivation tree. -/
def rwNodes : {Γ : List NNFForm} → RWProof Γ → Nat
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
  | _, .or0 _ _ _ p => 1 + rwNodes p
  | _, .or1 _ _ _ p => 1 + rwNodes p
  | _, .and _ _ _ p1 p2 => 1 + rwNodes p1 + rwNodes p2
  | _, .allNum _ _ _ _ _ _ _ p => 1 + rwNodes p
  | _, .allSet _ _ _ _ _ _ _ p => 1 + rwNodes p
  | _, .exNum _ _ _ _ _ p => 1 + rwNodes p
  | _, .exSet _ _ _ _ _ p => 1 + rwNodes p
  | _, .cut _ _ p1 p2 => 1 + rwNodes p1 + rwNodes p2
  | _, .wk _ p => 1 + rwNodes p
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p1 p2 =>
      1 + rwNodes p1 + rwNodes p2

/-- Every `RWProof` has at least one node. -/
theorem rwNodes_pos {Γ : List NNFForm} (p : RWProof Γ) : 1 ≤ rwNodes p := by
  cases p <;> simp only [rwNodes] <;> omega

/-- Every `bi` node is a proof-tree node: `rwBICount p ≤ rwNodes p`. -/
theorem rwBICount_le_rwNodes {Γ : List NNFForm} (p : RWProof Γ) :
    rwBICount p ≤ rwNodes p := by
  induction p with
  | ax1 _ _ _ => exact Nat.zero_le 1
  | ax2Subst _ _ _ _ _ _ => exact Nat.zero_le 1
  | ia _ _ _ => exact Nat.zero_le 1
  | ca _ _ _ _ _ _ => exact Nat.zero_le 1
  | reflex _ _ => exact Nat.zero_le 1
  | addzero _ _ => exact Nat.zero_le 1
  | addsucc _ _ _ => exact Nat.zero_le 1
  | mulzero _ _ => exact Nat.zero_le 1
  | mulsucc _ _ _ => exact Nat.zero_le 1
  | succinj _ _ _ => exact Nat.zero_le 1
  | succnonzero _ _ => exact Nat.zero_le 1
  | or0 _ _ _ _ ih => simp only [rwBICount, rwNodes]; omega
  | or1 _ _ _ _ ih => simp only [rwBICount, rwNodes]; omega
  | and _ _ _ _ _ ih1 ih2 => simp only [rwBICount, rwNodes]; omega
  | allNum _ _ _ _ _ _ _ _ ih => simp only [rwBICount, rwNodes]; omega
  | allSet _ _ _ _ _ _ _ _ ih => simp only [rwBICount, rwNodes]; omega
  | exNum _ _ _ _ _ _ ih => simp only [rwBICount, rwNodes]; omega
  | exSet _ _ _ _ _ _ ih => simp only [rwBICount, rwNodes]; omega
  | cut _ _ _ _ ih1 ih2 => simp only [rwBICount, rwNodes]; omega
  | wk _ _ ih => simp only [rwBICount, rwNodes]; omega
  | bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      simp only [rwBICount, rwNodes]; omega

/-- Every `cut` node is a proof-tree node: `rwCutCount p ≤ rwNodes p`. -/
theorem rwCutCount_le_rwNodes {Γ : List NNFForm} (p : RWProof Γ) :
    rwCutCount p ≤ rwNodes p := by
  induction p with
  | ax1 _ _ _ => exact Nat.zero_le 1
  | ax2Subst _ _ _ _ _ _ => exact Nat.zero_le 1
  | ia _ _ _ => exact Nat.zero_le 1
  | ca _ _ _ _ _ _ => exact Nat.zero_le 1
  | reflex _ _ => exact Nat.zero_le 1
  | addzero _ _ => exact Nat.zero_le 1
  | addsucc _ _ _ => exact Nat.zero_le 1
  | mulzero _ _ => exact Nat.zero_le 1
  | mulsucc _ _ _ => exact Nat.zero_le 1
  | succinj _ _ _ => exact Nat.zero_le 1
  | succnonzero _ _ => exact Nat.zero_le 1
  | or0 _ _ _ _ ih => simp only [rwCutCount, rwNodes]; omega
  | or1 _ _ _ _ ih => simp only [rwCutCount, rwNodes]; omega
  | and _ _ _ _ _ ih1 ih2 => simp only [rwCutCount, rwNodes]; omega
  | allNum _ _ _ _ _ _ _ _ ih => simp only [rwCutCount, rwNodes]; omega
  | allSet _ _ _ _ _ _ _ _ ih => simp only [rwCutCount, rwNodes]; omega
  | exNum _ _ _ _ _ _ ih => simp only [rwCutCount, rwNodes]; omega
  | exSet _ _ _ _ _ _ ih => simp only [rwCutCount, rwNodes]; omega
  | cut _ _ _ _ ih1 ih2 => simp only [rwCutCount, rwNodes]; omega
  | wk _ _ ih => simp only [rwCutCount, rwNodes]; omega
  | bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      simp only [rwCutCount, rwNodes]; omega

/-- Disjointness of `bi` and `cut` nodes: `rwBICount p + rwCutCount p ≤ rwNodes p`. -/
theorem rwBICount_add_rwCutCount_le_rwNodes {Γ : List NNFForm} (p : RWProof Γ) :
    rwBICount p + rwCutCount p ≤ rwNodes p := by
  induction p with
  | ax1 _ _ _ => exact Nat.zero_le 1
  | ax2Subst _ _ _ _ _ _ => exact Nat.zero_le 1
  | ia _ _ _ => exact Nat.zero_le 1
  | ca _ _ _ _ _ _ => exact Nat.zero_le 1
  | reflex _ _ => exact Nat.zero_le 1
  | addzero _ _ => exact Nat.zero_le 1
  | addsucc _ _ _ => exact Nat.zero_le 1
  | mulzero _ _ => exact Nat.zero_le 1
  | mulsucc _ _ _ => exact Nat.zero_le 1
  | succinj _ _ _ => exact Nat.zero_le 1
  | succnonzero _ _ => exact Nat.zero_le 1
  | or0 _ _ _ _ ih => simp only [rwBICount, rwCutCount, rwNodes]; omega
  | or1 _ _ _ _ ih => simp only [rwBICount, rwCutCount, rwNodes]; omega
  | and _ _ _ _ _ ih1 ih2 => simp only [rwBICount, rwCutCount, rwNodes]; omega
  | allNum _ _ _ _ _ _ _ _ ih => simp only [rwBICount, rwCutCount, rwNodes]; omega
  | allSet _ _ _ _ _ _ _ _ ih => simp only [rwBICount, rwCutCount, rwNodes]; omega
  | exNum _ _ _ _ _ _ ih => simp only [rwBICount, rwCutCount, rwNodes]; omega
  | exSet _ _ _ _ _ _ ih => simp only [rwBICount, rwCutCount, rwNodes]; omega
  | cut _ _ _ _ ih1 ih2 => simp only [rwBICount, rwCutCount, rwNodes]; omega
  | wk _ _ ih => simp only [rwBICount, rwCutCount, rwNodes]; omega
  | bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      simp only [rwBICount, rwCutCount, rwNodes]; omega

/-- Nesting depth never exceeds total count: `rwBIDepth p ≤ rwBICount p`. -/
theorem rwBIDepth_le_rwBICount {Γ : List NNFForm} (p : RWProof Γ) :
    rwBIDepth p ≤ rwBICount p := by
  induction p with
  | ax1 _ _ _ => exact Nat.le_refl 0
  | ax2Subst _ _ _ _ _ _ => exact Nat.le_refl 0
  | ia _ _ _ => exact Nat.le_refl 0
  | ca _ _ _ _ _ _ => exact Nat.le_refl 0
  | reflex _ _ => exact Nat.le_refl 0
  | addzero _ _ => exact Nat.le_refl 0
  | addsucc _ _ _ => exact Nat.le_refl 0
  | mulzero _ _ => exact Nat.le_refl 0
  | mulsucc _ _ _ => exact Nat.le_refl 0
  | succinj _ _ _ => exact Nat.le_refl 0
  | succnonzero _ _ => exact Nat.le_refl 0
  | or0 _ _ _ _ ih => exact ih
  | or1 _ _ _ _ ih => exact ih
  | and _ _ _ _ _ ih1 ih2 => simp only [rwBIDepth, rwBICount]; omega
  | allNum _ _ _ _ _ _ _ _ ih => exact ih
  | allSet _ _ _ _ _ _ _ _ ih => exact ih
  | exNum _ _ _ _ _ _ ih => exact ih
  | exSet _ _ _ _ _ _ ih => exact ih
  | cut _ _ _ _ ih1 ih2 => simp only [rwBIDepth, rwBICount]; omega
  | wk _ _ ih => exact ih
  | bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      simp only [rwBIDepth, rwBICount]; omega

/-- Zero BI-depth is equivalent to zero BI-count: `rwBIDepth p = 0 ↔ rwBICount p = 0`. -/
theorem rwBIDepth_eq_zero_iff_rwBICount_eq_zero {Γ : List NNFForm} (p : RWProof Γ) :
    rwBIDepth p = 0 ↔ rwBICount p = 0 := by
  constructor
  · intro hdepth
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
    | or0 _ _ _ _ ih => exact ih hdepth
    | or1 _ _ _ _ ih => exact ih hdepth
    | and _ _ _ _ _ ih1 ih2 =>
        simp only [rwBIDepth] at hdepth
        have h1 : rwBICount _ = 0 := ih1 (by omega)
        have h2 : rwBICount _ = 0 := ih2 (by omega)
        simp only [rwBICount, h1, h2]
    | allNum _ _ _ _ _ _ _ _ ih => exact ih hdepth
    | allSet _ _ _ _ _ _ _ _ ih => exact ih hdepth
    | exNum _ _ _ _ _ _ ih => exact ih hdepth
    | exSet _ _ _ _ _ _ ih => exact ih hdepth
    | cut _ _ _ _ ih1 ih2 =>
        simp only [rwBIDepth] at hdepth
        have h1 : rwBICount _ = 0 := ih1 (by omega)
        have h2 : rwBICount _ = 0 := ih2 (by omega)
        simp only [rwBICount, h1, h2]
    | wk _ _ ih => exact ih hdepth
    | bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        simp only [rwBIDepth] at hdepth
        omega
  · intro hcnt
    have hle := rwBIDepth_le_rwBICount p
    omega

/-- Exact characterization of `ACA₀` inside `checkDomain`-valid `RWProof`s:
    `rwBICount p = 0 ↔ rwIsACA0 p`. -/
theorem rwBICount_eq_zero_iff_rwIsACA0 {Γ : List NNFForm} (p : RWProof Γ)
    (hd : checkDomain p) :
    rwBICount p = 0 ↔ rwIsACA0 p :=
  ⟨fun h => ⟨h, hd⟩, fun h => h.1⟩

/-- Equivalent depth characterization of `ACA₀` inside `checkDomain`-valid `RWProof`s:
    `rwBIDepth p = 0 ↔ rwIsACA0 p`. -/
theorem rwBIDepth_eq_zero_iff_rwIsACA0 {Γ : List NNFForm} (p : RWProof Γ)
    (hd : checkDomain p) :
    rwBIDepth p = 0 ↔ rwIsACA0 p :=
  (rwBIDepth_eq_zero_iff_rwBICount_eq_zero p).trans (rwBICount_eq_zero_iff_rwIsACA0 p hd)

/-- Pure PA proofs have zero BI-count and zero BI-depth. -/
theorem rwIsPurePA_implies_zero_BI_metrics {Γ : List NNFForm} {p : RWProof Γ}
    (h : rwIsPurePA p) :
    rwBICount p = 0 ∧ rwBIDepth p = 0 := by
  have haca := rw_purePA_implies_ACA0 h
  exact ⟨haca.1, (rwBIDepth_eq_zero_iff_rwBICount_eq_zero p).mpr haca.1⟩

/-! ### 2B. Exact Additivity & Conservation Equations under `cut`, `wk`, `and`, `or0`, `or1` -/

theorem rwBICount_cut (side : List NNFForm) (f : NNFForm)
    (p1 : RWProof (f :: side)) (p2 : RWProof (dualNNF f :: side)) :
    rwBICount (.cut side f p1 p2) = rwBICount p1 + rwBICount p2 := rfl

theorem rwCutCount_cut (side : List NNFForm) (f : NNFForm)
    (p1 : RWProof (f :: side)) (p2 : RWProof (dualNNF f :: side)) :
    rwCutCount (.cut side f p1 p2) = 1 + rwCutCount p1 + rwCutCount p2 := rfl

theorem rwBIDepth_cut (side : List NNFForm) (f : NNFForm)
    (p1 : RWProof (f :: side)) (p2 : RWProof (dualNNF f :: side)) :
    rwBIDepth (.cut side f p1 p2) = max (rwBIDepth p1) (rwBIDepth p2) := rfl

theorem rwNodes_cut (side : List NNFForm) (f : NNFForm)
    (p1 : RWProof (f :: side)) (p2 : RWProof (dualNNF f :: side)) :
    rwNodes (.cut side f p1 p2) = 1 + rwNodes p1 + rwNodes p2 := rfl

theorem rwBICount_wk {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ) (p : RWProof Γ) :
    rwBICount (.wk hsub p) = rwBICount p := rfl

theorem rwCutCount_wk {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ) (p : RWProof Γ) :
    rwCutCount (.wk hsub p) = rwCutCount p := rfl

theorem rwBIDepth_wk {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ) (p : RWProof Γ) :
    rwBIDepth (.wk hsub p) = rwBIDepth p := rfl

theorem rwNodes_wk {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ) (p : RWProof Γ) :
    rwNodes (.wk hsub p) = 1 + rwNodes p := rfl

theorem rwBICount_and (side : List NNFForm) (a b : NNFForm)
    (p1 : RWProof (a :: side)) (p2 : RWProof (b :: side)) :
    rwBICount (.and side a b p1 p2) = rwBICount p1 + rwBICount p2 := rfl

theorem rwCutCount_and (side : List NNFForm) (a b : NNFForm)
    (p1 : RWProof (a :: side)) (p2 : RWProof (b :: side)) :
    rwCutCount (.and side a b p1 p2) = rwCutCount p1 + rwCutCount p2 := rfl

theorem rwBIDepth_and (side : List NNFForm) (a b : NNFForm)
    (p1 : RWProof (a :: side)) (p2 : RWProof (b :: side)) :
    rwBIDepth (.and side a b p1 p2) = max (rwBIDepth p1) (rwBIDepth p2) := rfl

theorem rwBICount_or0 (side : List NNFForm) (a b : NNFForm) (p : RWProof (a :: side)) :
    rwBICount (.or0 side a b p) = rwBICount p := rfl

theorem rwCutCount_or0 (side : List NNFForm) (a b : NNFForm) (p : RWProof (a :: side)) :
    rwCutCount (.or0 side a b p) = rwCutCount p := rfl

theorem rwBICount_or1 (side : List NNFForm) (a b : NNFForm) (p : RWProof (b :: side)) :
    rwBICount (.or1 side a b p) = rwBICount p := rfl

theorem rwCutCount_or1 (side : List NNFForm) (a b : NNFForm) (p : RWProof (b :: side)) :
    rwCutCount (.or1 side a b p) = rwCutCount p := rfl

/-- BI-budget conservation under `cut` with an `ACA₀` side derivation (left):
    cutting an `ACA₀` proof into a proof `p2` preserves exact `rwBICount` and `rwBIDepth`
    and `rwIsNaturalOrderPi12BI`. -/
theorem rw_cut_aca0_left_preserves_bi_metrics
    {side : List NNFForm} {f : NNFForm}
    {p1 : RWProof (f :: side)} {p2 : RWProof (dualNNF f :: side)}
    (h1 : rwIsACA0 p1) (h2 : rwIsNaturalOrderPi12BI p2) :
    rwBICount (.cut side f p1 p2) = rwBICount p2 ∧
    rwBIDepth (.cut side f p1 p2) = rwBIDepth p2 ∧
    rwIsNaturalOrderPi12BI (.cut side f p1 p2) := by
  have hdep1 : rwBIDepth p1 = 0 := (rwBIDepth_eq_zero_iff_rwBICount_eq_zero p1).mpr h1.1
  refine ⟨?_, ?_, rw_isNaturalOrderPi12BI_cut (rw_ACA0_implies_naturalOrderBI h1) h2⟩
  · simp only [rwBICount_cut, h1.1, Nat.zero_add]
  · simp only [rwBIDepth_cut, hdep1, Nat.zero_max]

/-- BI-budget conservation under `cut` with an `ACA₀` side derivation (right). -/
theorem rw_cut_aca0_right_preserves_bi_metrics
    {side : List NNFForm} {f : NNFForm}
    {p1 : RWProof (f :: side)} {p2 : RWProof (dualNNF f :: side)}
    (h1 : rwIsNaturalOrderPi12BI p1) (h2 : rwIsACA0 p2) :
    rwBICount (.cut side f p1 p2) = rwBICount p1 ∧
    rwBIDepth (.cut side f p1 p2) = rwBIDepth p1 ∧
    rwIsNaturalOrderPi12BI (.cut side f p1 p2) := by
  have hdep2 : rwBIDepth p2 = 0 := (rwBIDepth_eq_zero_iff_rwBICount_eq_zero p2).mpr h2.1
  refine ⟨?_, ?_, rw_isNaturalOrderPi12BI_cut h1 (rw_ACA0_implies_naturalOrderBI h2)⟩
  · simp only [rwBICount_cut, h2.1, Nat.add_zero]
  · simp only [rwBIDepth_cut, hdep2, Nat.max_zero]

/-! ### 2C. 99-Obligation Track Ledger: Unique `C4-01` BI Contribution (`≤ 1` above `ACA₀`) -/

/-- Exact BI-instance budget contributed by a single ledger entry above `ACA₀`:
    `0` for every `ACA₀` cluster, and `e.obligations` for `C4-01`. -/
def ledgerEntryBIBudget (e : TrackLedgerEntry) : Nat :=
  match e.subsystem with
  | .aca0ZeroBI => 0
  | .c401NaturalOrderBI_ATR0OmegaJump => e.obligations

/-- Total BI-instance budget across a track ledger. -/
def ledgerTotalBIBudget (xs : List TrackLedgerEntry) : Nat :=
  xs.foldl (fun acc e => acc + ledgerEntryBIBudget e) 0

/-- The 99-obligation ledger's BI budget equals `quantNaturalOrderBIObligations` (`= 1`). -/
theorem trackLedger99_bi_budget_eq_one :
    ledgerTotalBIBudget trackLedger99 = 1 := rfl

/-- The 99-obligation ledger contributes at most `1` BI instance above `ACA₀`. -/
theorem trackLedger99_bi_contribution_le_one :
    ledgerTotalBIBudget trackLedger99 ≤ 1 := Nat.le_refl 1

/-- Uniqueness of the non-`ACA₀` obligation in the 99-obligation ledger:
    every entry in `trackLedger99` that is not pure `ACA₀` is literally `"C4-01"`
    with obligation count `1`. -/
theorem trackLedger99_unique_bi_obligation_is_c401 :
    ∀ e ∈ trackLedger99,
      e.subsystem ≠ .aca0ZeroBI →
      e.trackId = "C4-01" ∧ e.obligations = 1 ∧ ledgerEntryBIBudget e = 1 := by
  intro e he hne
  simp only [trackLedger99, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact False.elim (hne rfl)
  · exact False.elim (hne rfl)
  · exact ⟨rfl, rfl, rfl⟩
  · exact False.elim (hne rfl)
  · exact False.elim (hne rfl)
  · exact False.elim (hne rfl)
  · exact False.elim (hne rfl)
  · exact False.elim (hne rfl)


/-! =========================================================================
    PART 3. PROOF-THEORETIC REFLECTION (`Σ⁰₁` ZERO-BI & STANDARD-MODEL)
    ========================================================================= -/

/-- Exact syntactic `Σ⁰₁` NNF formula predicate: first-order quantifier-free formulas
    closed under `and`, `or`, and existential number quantification `.ex`
    (zero universal quantifiers, zero second-order literals or quantifiers). -/
def isSigma01NNF : NNFForm → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | .mem _ _ => false
  | .nmem _ _ => false
  | .and f1 f2 => isSigma01NNF f1 && isSigma01NNF f2
  | .or f1 f2 => isSigma01NNF f1 && isSigma01NNF f2
  | .all _ _ => false
  | .ex _ f => isSigma01NNF f
  | .allSet _ _ => false
  | .exSet _ _ => false

/-- Every `Σ⁰₁` NNF formula is first-order. -/
theorem isSigma01NNF_implies_firstOrder (φ : NNFForm) :
    isSigma01NNF φ = true → isFirstOrderNNF φ = true := by
  induction φ with
  | eq _ _ => intro _; rfl
  | neq _ _ => intro _; rfl
  | mem _ _ => intro h; cases h
  | nmem _ _ => intro h; cases h
  | and f1 f2 ih1 ih2 =>
      intro h
      simp only [isSigma01NNF, Bool.and_eq_true] at h
      simp only [isFirstOrderNNF, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | or f1 f2 ih1 ih2 =>
      intro h
      simp only [isSigma01NNF, Bool.and_eq_true] at h
      simp only [isFirstOrderNNF, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | all _ _ _ => intro h; cases h
  | ex _ f ih =>
      intro h
      simp only [isSigma01NNF] at h
      exact ih h
  | allSet _ _ _ => intro h; cases h
  | exSet _ _ _ => intro h; cases h

/-- **Constructive `Σ⁰₁` Zero-BI Reflection**:
    Every `rwIsACA0` proof of a `Σ⁰₁` formula `φ` has zero BI nodes (`rwBICount p = 0`),
    zero BI nesting depth (`rwBIDepth p = 0`), `checkDomain p`, and `rwBICount p ≤ rwNodes p`. -/
theorem aca0_sigma01_zero_bi_reflection {φ : NNFForm}
    (hSigma : isSigma01NNF φ = true)
    (p : RWProof [φ]) (haca : rwIsACA0 p) :
    isFirstOrderNNF φ = true ∧
    rwBICount p = 0 ∧
    rwBIDepth p = 0 ∧
    checkDomain p ∧
    rwBICount p ≤ rwNodes p :=
  ⟨isSigma01NNF_implies_firstOrder φ hSigma,
   haca.1,
   (rwBIDepth_eq_zero_iff_rwBICount_eq_zero p).mpr haca.1,
   haca.2,
   rwBICount_le_rwNodes p⟩

/-- **Constructive Proof-Tree Reflection for `rwIsNaturalOrderPi12BI`**:
    Every `rwIsNaturalOrderPi12BI` proof satisfies `checkDomain p`, `noShadowSeq Γ`,
    `rwBIDepth p ≤ rwBICount p`, and `rwBICount p + rwCutCount p ≤ rwNodes p`. -/
theorem naturalOrderBI_structural_reflection {Γ : List NNFForm}
    (p : RWProof Γ) (hnat : rwIsNaturalOrderPi12BI p) :
    checkDomain p ∧
    noShadowSeq Γ ∧
    rwBIDepth p ≤ rwBICount p ∧
    rwBICount p + rwCutCount p ≤ rwNodes p :=
  ⟨hnat,
   checkDomain_conclusion_noShadow p hnat,
   rwBIDepth_le_rwBICount p,
   rwBICount_add_rwCutCount_le_rwNodes p⟩

/-- **Standard-Model Reflection for `rwIsNaturalOrderPi12BI` (Sequent Level)**:
    Every `rwIsNaturalOrderPi12BI` derivation `p : RWProof Γ` preserves standard-model
    truth in `(ℕ, 𝒫(ℕ))` with `rwBICount p ≤ rwNodes p` and `checkDomain p`.
    (Uses `TargetCalculus.rwProof_sound_sequent`, which depends on classical logic.) -/
theorem naturalOrderBI_standard_model_reflection {Γ : List NNFForm}
    (p : RWProof Γ) (hnat : rwIsNaturalOrderPi12BI p) :
    (∀ env : Env, holdsSequent env Γ) ∧
    rwBICount p ≤ rwNodes p ∧
    checkDomain p :=
  ⟨rwProof_sound_sequent p, rwBICount_le_rwNodes p, hnat⟩

/-- **Standard-Model Reflection for Closed Sentences (`rwIsNaturalOrderPi12BI`)**:
    Every `rwIsNaturalOrderPi12BI` proof of `[nnf f .pos]` verifies `holds env f`
    in the standard model with `rwBICount p ≤ rwNodes p` and `checkDomain p`. -/
theorem naturalOrderBI_closed_sentence_reflection {f : Form}
    (p : RWProof [nnf f .pos]) (hnat : rwIsNaturalOrderPi12BI p) :
    (∀ env : Env, holds env f) ∧
    rwBICount p ≤ rwNodes p ∧
    checkDomain p :=
  ⟨rwProof_sound p, rwBICount_le_rwNodes p, hnat⟩

/-- **Standard-Model Reflection for Closed `ACA₀` Proofs**:
    Every `rwIsACA0` proof of `[nnf f .pos]` verifies `holds env f` in `(ℕ, 𝒫(ℕ))`
    with zero BI nodes (`rwBICount p = 0`), zero BI depth (`rwBIDepth p = 0`),
    and `checkDomain p`. -/
theorem aca0_closed_sentence_reflection {f : Form}
    (p : RWProof [nnf f .pos]) (haca : rwIsACA0 p) :
    (∀ env : Env, holds env f) ∧
    rwBICount p = 0 ∧
    rwBIDepth p = 0 ∧
    checkDomain p :=
  ⟨rwProof_sound p,
   haca.1,
   (rwBIDepth_eq_zero_iff_rwBICount_eq_zero p).mpr haca.1,
   haca.2⟩

end ProtocolC.NaturalOrderBarInductionSoundness
