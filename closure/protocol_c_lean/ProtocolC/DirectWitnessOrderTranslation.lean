/-
  Protocol C — Order Translation & Classical DNE Bridge (`PC-ORD`)
  ================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — ZERO Mathlib, ZERO `sorry`,
  ZERO `native_decide`, ZERO custom axioms: `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Eliminates the external Python attestation for `tree3_direct_witness_order_translation.py`
  (Theorem 8.1(iii): `3,357` native lines, `41,610,886` unshared characters, `< 2^26`) by
  formally proving inside Lean 4:
    1. Exact syntactic & semantic order-lowering bridge `lowerLt 41` ↔ `recoverLt 41`
       connecting the 12,934-char `<`-language sentence `exists_u_I_lt` (`6f73d38e...`,
       exactly `113` `<`-atoms) to the 22,991-char equality-language sentence `exists_u_I_form`
       (`12934 + 89 * 113 = 22991`), with `recoverLt 41 exists_u_I_form = some exists_u_I_lt`.
    2. Constructive structural order-translation derivation inside `TargetCalculus.NatDed`
       mirroring `tree3_direct_witness_order_translation.py :: arrows` (for general
       relation maps and specifically instantiated on `pairOrderRel 83 quadPairTerm` with
       `ORDER = V(83)`, `X = v(43)`, `Y = v(44)`, `G = v(41)` and `exists_u_I_lt`).
    3. Classical double-negation elimination (`DNE`) and refutation-to-direct-witness closure
       in BOTH `NatDed` (`natDed_dne`, `natDed_dne_closed`, `natDed_of_neg_imp_bot`) and
       one-sided Tait `RWProof` (`rwProof_dne` with EXACT `0` `rwLen` overhead,
       `rwProof_cut_right` with exact single-cut `rwLen`, built-in `RWProof` refutations of
       `¬(0 = 0)` and `s(0) = 0`, generalized `checkDomain`-preserving Tait tautology
       `rw_taut` with explicit cubic `rwLen` bound `< 2^50`, and `rwProof_of_neg_imp_bot`).
    4. Exact `< 2^26` order-translation symbol-length certificate (`41,610,886 < 2^26`),
       `< tower 5` RW compilation headroom via `ReceiptComposition` and `CalculusConversion`,
       and end-to-end refutation-to-`exists_u_I_form` soundness (`∃ u, I_sat_arith u`).
-/

import ProtocolC.TargetCalculus
import ProtocolC.TargetIFormula
import ProtocolC.CalculusConversion
import ProtocolC.ReceiptComposition

namespace ProtocolC.DirectWitnessOrderTranslation

open ProtocolC.TargetCalculus

/-! ## Section 1: Exact Order-Lowering, `<`-Atom Counting, and Round-Trip Recovery -/

/-- Exact count of strict-order atomic subformulas (`<`) in an `LtForm`. -/
def ltCount : LtForm → Nat
  | .eq _ _   => 0
  | .lt _ _   => 1
  | .neg f    => ltCount f
  | .and a b  => ltCount a + ltCount b
  | .or a b   => ltCount a + ltCount b
  | .all _ f  => ltCount f
  | .ex _ f   => ltCount f

/-- Exact ASCII expansion identity for `lowerLt gap`:
    each `<`-atom `a < b` expands by exactly `2 * gap + 7` ASCII characters
    (`E v<gap>. = + a s v<gap>. b`). -/
theorem asciiLen_lowerLt (gap : Nat) (f : LtForm) :
    asciiLen (lowerLt gap f) = ltAsciiLen f + (2 * gap + 7) * ltCount f := by
  induction f with
  | eq t1 t2 =>
      simp [lowerLt, asciiLen, ltAsciiLen, ltCount]
  | lt t1 t2 =>
      simp [lowerLt, asciiLen, termLen, ltAsciiLen, ltCount]
      omega
  | neg _ ih =>
      simp [lowerLt, asciiLen, ltAsciiLen, ltCount, ih]
      omega
  | and _ _ ih1 ih2 =>
      simp [lowerLt, asciiLen, ltAsciiLen, ltCount, ih1, ih2, Nat.mul_add]
      omega
  | or _ _ ih1 ih2 =>
      simp [lowerLt, asciiLen, ltAsciiLen, ltCount, ih1, ih2, Nat.mul_add]
      omega
  | all _ _ ih =>
      simp [lowerLt, asciiLen, ltAsciiLen, ltCount, ih]
      omega
  | ex _ _ ih =>
      simp [lowerLt, asciiLen, ltAsciiLen, ltCount, ih]
      omega

/-- Exact count of `<`-atoms in the pinned 12,934-char sentence `exists_u_I_lt` (`113`),
    proved in O(1) kernel time from `asciiLen_lowerLt`, `exists_u_I_lt_len`, and
    `exists_u_I_form_len`. -/
theorem ltCount_exists_u_I_lt : ltCount exists_u_I_lt = 113 := by
  have h1 := asciiLen_lowerLt 41 exists_u_I_lt
  have h2 : asciiLen (lowerLt 41 exists_u_I_lt) = 22991 := exists_u_I_form_len
  have h3 : ltAsciiLen exists_u_I_lt = 12934 := exists_u_I_lt_len
  rw [h2, h3] at h1
  omega

/-- Combined exact expansion certificate for `exists_u_I_lt → exists_u_I_form`. -/
theorem exists_u_I_lt_expansion_exact :
    ltAsciiLen exists_u_I_lt = 12934 ∧
    asciiLen exists_u_I_form = 22991 ∧
    ltCount exists_u_I_lt = 113 ∧
    asciiLen exists_u_I_form = ltAsciiLen exists_u_I_lt + 89 * ltCount exists_u_I_lt := by
  refine ⟨exists_u_I_lt_len, exists_u_I_form_len, ltCount_exists_u_I_lt, ?_⟩
  rw [exists_u_I_form_len, exists_u_I_lt_len, ltCount_exists_u_I_lt]

/-- Exact inverse `recoverLt` mirroring `tree3_direct_witness_order_translation.py :: recover`:
    recovers `a < b` from `∃ g, a + s(g) = b` whenever `g = gap` and `gap ∉ termVars a ∪ termVars b`. -/
def recoverLt (gap : Nat := 41) : Form → Option LtForm
  | .eq t1 t2 => some (.eq t1 t2)
  | .neg f    => (recoverLt gap f).map .neg
  | .and a b  =>
      match recoverLt gap a, recoverLt gap b with
      | some a', some b' => some (.and a' b')
      | _, _             => none
  | .or a b   =>
      match recoverLt gap a, recoverLt gap b with
      | some a', some b' => some (.or a' b')
      | _, _             => none
  | .all x f  =>
      if x == gap then none
      else (recoverLt gap f).map (.all x)
  | .ex x f   =>
      if x == gap then
        match f with
        | .eq (.add a (.succ (.var g))) b =>
            if g == gap && !(gap ∈ termVars a) && !(gap ∈ termVars b) then
              some (.lt a b)
            else none
        | _ => none
      else
        (recoverLt gap f).map (.ex x)
  | .mem _ _ | .imp _ _ | .allSet _ _ | .exSet _ _ => none

/-- Exact syntactic round-trip theorem: `recoverLt gap (lowerLt gap f) = some f`
    whenever `gap` does not occur in `f`. -/
theorem recoverLt_lowerLt (gap : Nat) (f : LtForm) (hfresh : gap ∉ ltAllVars f) :
    recoverLt gap (lowerLt gap f) = some f := by
  induction f with
  | eq t1 t2 => rfl
  | lt t1 t2 =>
      simp only [ltAllVars, List.mem_append, not_or] at hfresh
      have h1 : decide (gap ∈ termVars t1) = false := decide_eq_false hfresh.1
      have h2 : decide (gap ∈ termVars t2) = false := decide_eq_false hfresh.2
      simp [lowerLt, recoverLt, h1, h2]
  | neg _ ih =>
      simp [lowerLt, recoverLt, ih hfresh]
  | and _ _ ih1 ih2 =>
      simp only [ltAllVars, List.mem_append, not_or] at hfresh
      simp [lowerLt, recoverLt, ih1 hfresh.1, ih2 hfresh.2]
  | or _ _ ih1 ih2 =>
      simp only [ltAllVars, List.mem_append, not_or] at hfresh
      simp [lowerLt, recoverLt, ih1 hfresh.1, ih2 hfresh.2]
  | all x _ ih =>
      simp only [ltAllVars, List.mem_cons, not_or] at hfresh
      have hne : (x == gap) = false := beq_false_of_ne (fun h => hfresh.1 h.symm)
      simp [lowerLt, recoverLt, hne, ih hfresh.2]
  | ex x _ ih =>
      simp only [ltAllVars, List.mem_cons, not_or] at hfresh
      have hne : (x == gap) = false := beq_false_of_ne (fun h => hfresh.1 h.symm)
      simp [lowerLt, recoverLt, hne, ih hfresh.2]

/-- Injectivity of `lowerLt gap` on `<`-formulas avoiding `gap`. -/
theorem lowerLt_injective {gap : Nat} {f1 f2 : LtForm}
    (h1 : gap ∉ ltAllVars f1) (h2 : gap ∉ ltAllVars f2)
    (heq : lowerLt gap f1 = lowerLt gap f2) : f1 = f2 := by
  have hr1 := recoverLt_lowerLt gap f1 h1
  have hr2 := recoverLt_lowerLt gap f2 h2
  rw [heq] at hr1
  rw [hr1] at hr2
  injection hr2

/-- Exact syntactic round-trip on the pinned sentence `exists_u_I_lt` / `exists_u_I_form`
    (matching `assert recover(gap_form(literal)) == literal` in `tree3_direct_witness_order_translation.py`). -/
theorem recoverLt_exists_u_I_form :
    recoverLt 41 exists_u_I_form = some exists_u_I_lt :=
  recoverLt_lowerLt 41 exists_u_I_lt exists_u_I_lt_fresh41

/-- Semantic equivalence of `exists_u_I_form` and `exists_u_I_lt` in every standard-model environment. -/
theorem exists_u_I_order_equiv (env : Env) :
    holds env exists_u_I_form ↔ holdsLt env exists_u_I_lt :=
  holds_lowerLt_iff 41 exists_u_I_lt exists_u_I_lt_fresh41 env

/-- Full three-way semantic equivalence:
    `holdsLt env exists_u_I_lt ↔ holds env exists_u_I_form ↔ ∃ u, I_sat_arith u`. -/
theorem exists_u_I_three_way_equiv (env : Env) :
    (holdsLt env exists_u_I_lt ↔ holds env exists_u_I_form) ∧
    (holds env exists_u_I_form ↔ ∃ u : Nat, I_sat_arith u) :=
  ⟨(exists_u_I_order_equiv env).symm, holds_exists_u_I_iff env⟩

/-! ## Section 2: Constructive Structural Order-Translation Derivation Inside `NatDed` -/

private theorem ltHasVar_43_iInitialize : ltHasVar 43 iInitialize = false := rfl
private theorem ltHasVar_43_iSign : ltHasVar 43 iSign = false := rfl
private theorem ltHasVar_43_iRecurrence : ltHasVar 43 iRecurrence = false := rfl
private theorem ltHasVar_43_iMono : ltHasVar 43 iMono = false := rfl

private theorem ltHasVar_43_iCoordinates : ltHasVar 43 iCoordinates = false := by
  unfold iCoordinates forallBelow existsBelow
  simp only [List.zip, List.zipWith, List.foldr, joinAnd, ltHasVar,
    ltHasVar_43_iInitialize, ltHasVar_43_iRecurrence, ltHasVar_43_iSign]
  rfl

/-- Freshness of `X = v(43)` in `exists_u_I_lt`. -/
theorem exists_u_I_lt_fresh43 : 43 ∉ ltAllVars exists_u_I_lt := by
  apply ltHasVar_false_imp
  unfold exists_u_I_lt existsBelow iBody
  simp only [List.foldr, joinAnd, ltHasVar, ltHasVar_43_iCoordinates]
  unfold existsBelow forallBelow
  simp only [List.zip, List.zipWith, List.foldr, ltHasVar, ltHasVar_43_iMono]
  rfl

private theorem ltHasVar_44_iInitialize : ltHasVar 44 iInitialize = false := rfl
private theorem ltHasVar_44_iSign : ltHasVar 44 iSign = false := rfl
private theorem ltHasVar_44_iRecurrence : ltHasVar 44 iRecurrence = false := rfl
private theorem ltHasVar_44_iMono : ltHasVar 44 iMono = false := rfl

private theorem ltHasVar_44_iCoordinates : ltHasVar 44 iCoordinates = false := by
  unfold iCoordinates forallBelow existsBelow
  simp only [List.zip, List.zipWith, List.foldr, joinAnd, ltHasVar,
    ltHasVar_44_iInitialize, ltHasVar_44_iRecurrence, ltHasVar_44_iSign]
  rfl

/-- Freshness of `Y = v(44)` in `exists_u_I_lt`. -/
theorem exists_u_I_lt_fresh44 : 44 ∉ ltAllVars exists_u_I_lt := by
  apply ltHasVar_false_imp
  unfold exists_u_I_lt existsBelow iBody
  simp only [List.foldr, joinAnd, ltHasVar, ltHasVar_44_iCoordinates]
  unfold existsBelow forallBelow
  simp only [List.zip, List.zipWith, List.foldr, ltHasVar, ltHasVar_44_iMono]
  rfl

/-- Translation of an `LtForm` replacing every `a < b` by an arbitrary relation `rel a b`. -/
def translateLt (rel : Term → Term → Form) : LtForm → Form
  | .eq a b  => .eq a b
  | .lt a b  => rel a b
  | .neg f   => .neg (translateLt rel f)
  | .and a b => .and (translateLt rel a) (translateLt rel b)
  | .or a b  => .or (translateLt rel a) (translateLt rel b)
  | .all x f => .all x (translateLt rel f)
  | .ex x f  => .ex x (translateLt rel f)

/-- Exact gap-order atom `∃ gap, a + s(gap) = b`. -/
def gapAtom (gap : Nat) (a b : Term) : Form :=
  .ex gap (.eq (.add a (.succ (.var gap))) b)

private def natDedCastConcl {Γ : List Form} {f1 f2 : Form} (h : f1 = f2)
    (d : NatDed Γ f1) : NatDed Γ f2 :=
  h ▸ d

private def natDedCastCtx {Γ1 Γ2 : List Form} {f : Form} (h : Γ1 = Γ2)
    (d : NatDed Γ1 f) : NatDed Γ2 f :=
  h ▸ d

private theorem substTerm_var_self (x : Nat) (t : Term) :
    substTerm x (.var x) t = t := by
  induction t with
  | zero => rfl
  | var y =>
      by_cases h : y = x
      · subst h; simp [substTerm]
      · have hne : (y == x) = false := beq_false_of_ne h
        simp [substTerm, hne]
  | succ _ ih => simp [substTerm, ih]
  | add _ _ ih1 ih2 => simp [substTerm, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [substTerm, ih1, ih2]

private theorem freeForTerm_var_self (x : Nat) (f : Form) :
    freeForTerm x (.var x) f = true := by
  induction f with
  | eq _ _ | mem _ _ => rfl
  | neg _ ih | allSet _ _ ih | exSet _ _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp [freeForTerm, ih1, ih2]
  | all y g ih | ex y g ih =>
      by_cases h : y = x
      · subst h; simp [freeForTerm]
      · have hne : (y == x) = false := beq_false_of_ne h
        have hnot : (y ∈ termVars (.var x)) = False := by simp [termVars, h]
        simp [freeForTerm, hne, hnot, ih]

private theorem substForm_var_self (x : Nat) (f : Form) :
    substForm x (.var x) f = f := by
  induction f with
  | eq a b => simp [substForm, substTerm_var_self]
  | mem t X => simp [substForm, substTerm_var_self]
  | neg _ ih => simp [substForm, ih]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => simp [substForm, ih1, ih2]
  | all y g ih =>
      by_cases h : y = x
      · subst h; simp [substForm]
      · have hne : (y == x) = false := beq_false_of_ne h
        simp [substForm, hne, ih]
  | ex y g ih =>
      by_cases h : y = x
      · subst h; simp [substForm]
      · have hne : (y == x) = false := beq_false_of_ne h
        simp [substForm, hne, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [substForm, ih]

/-- Predicate asserting every hypothesis in `Γ` is syntactically equal to `law`. -/
def OnlyHyp (law : Form) (Γ : List Form) : Prop :=
  ∀ g ∈ Γ, g = law

private theorem onlyHyp_nil (law : Form) : OnlyHyp law [] :=
  fun _ h => nomatch h

private theorem onlyHyp_append {law : Form} {Γ1 Γ2 : List Form}
    (h1 : OnlyHyp law Γ1) (h2 : OnlyHyp law Γ2) : OnlyHyp law (Γ1 ++ Γ2) := by
  intro g hg
  rcases List.mem_append.mp hg with hm | hm
  · exact h1 g hm
  · exact h2 g hm

private theorem onlyHyp_filter_drop {law h : Form} {Γ : List Form}
    (hΓ : ∀ g ∈ Γ, g = law ∨ g = h) : OnlyHyp law (Γ.filter (· != h)) := by
  intro g hg
  have ⟨hm, hne⟩ := List.mem_filter.mp hg
  simp only [bne_iff_ne] at hne
  rcases hΓ g hm with rfl | rfl
  · rfl
  · exact False.elim (hne rfl)

private theorem filter_eq_nil_of_onlyHyp {law : Form} {Γ : List Form}
    (hΓ : OnlyHyp law Γ) : Γ.filter (· != law) = [] := by
  induction Γ with
  | nil => rfl
  | cons a rest ih =>
      have ha : a = law := hΓ a (List.mem_cons_self ..)
      have hrest : OnlyHyp law rest := fun g hg => hΓ g (List.mem_cons_of_mem _ hg)
      subst ha
      simp [List.filter, ih hrest]

/-- Packaged `NatDed` derivation whose only possible open hypothesis is `law`. -/
structure DedUnder (law : Form) (concl : Form) : Type where
  ctx   : List Form
  deriv : NatDed ctx concl
  hOnly : OnlyHyp law ctx

/-- Close a `DedUnder law concl` into an unconditionally closed `NatDed [] (law → concl)`. -/
def DedUnder.close {law concl : Form} (d : DedUnder law concl) :
    NatDed [] (.imp law concl) :=
  natDedCastCtx (filter_eq_nil_of_onlyHyp d.hOnly) (NatDed.intro law d.deriv)

/-- Constructive `NatDed` combinator mirroring `tree3_direct_witness_order_translation.py :: arrows`:
    given atomic biconditionals `gapAtom gap a b ↔ rel a b` under a number-closed `law`
    for all terms avoiding `gap` and an extra fresh variable `avoid` (e.g., `Y = v(44)`),
    inductively constructs BOTH arrows `lowerLt gap f → translateLt rel f` and
    `translateLt rel f → lowerLt gap f` inside `NatDed`! -/
def natDedOrderArrows (gap avoid : Nat) (rel : Term → Term → Form) (law : Form)
    (hLawClosed : ∀ x, x ∉ freeVars law)
    (hAtom : ∀ a b : Term, gap ∉ termVars a → gap ∉ termVars b → avoid ∉ termVars a →
      DedUnder law (.imp (gapAtom gap a b) (rel a b)) ×
      DedUnder law (.imp (rel a b) (gapAtom gap a b))) :
    ∀ (f : LtForm), gap ∉ ltAllVars f → avoid ∉ ltAllVars f →
      DedUnder law (.imp (lowerLt gap f) (translateLt rel f)) ×
      DedUnder law (.imp (translateLt rel f) (lowerLt gap f))
  | .eq a b, _, _ =>
      let eqF : Form := .eq a b
      have hnil : [eqF].filter (· != eqF) = [] := by simp
      let idD : DedUnder law (.imp eqF eqF) :=
        ⟨[], natDedCastCtx hnil (NatDed.intro eqF (NatDed.hyp eqF)), onlyHyp_nil law⟩
      (idD, idD)
  | .lt a b, hgap, havoid =>
      hAtom a b
        (fun hm => hgap (List.mem_append_left _ hm))
        (fun hm => hgap (List.mem_append_right _ hm))
        (fun hm => havoid (List.mem_append_left _ hm))
  | .neg f, hgap, havoid =>
      let (fwd, bwd) := natDedOrderArrows gap avoid rel law hLawClosed hAtom f hgap havoid
      let F := lowerLt gap f
      let G := translateLt rel f
      let nF : Form := Form.neg F
      let nG : Form := Form.neg G
      let dFwd : DedUnder law (.imp nF nG) :=
        { ctx := ((bwd.ctx ++ [G] ++ [nF]).filter (· != G)).filter (· != nF)
          deriv := NatDed.intro nF
            (NatDed.notintro G (NatDed.apply bwd.deriv (NatDed.hyp G)) (NatDed.hyp nF))
          hOnly := onlyHyp_filter_drop (fun g hg => by
            have ⟨hm, hneG⟩ := List.mem_filter.mp hg
            simp only [bne_iff_ne] at hneG
            rcases List.mem_append.mp hm with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact Or.inl (bwd.hOnly g h1)
              · exact False.elim (hneG (List.mem_singleton.mp h2))
            · exact Or.inr (List.mem_singleton.mp h3)) }
      let dBwd : DedUnder law (.imp nG nF) :=
        { ctx := ((fwd.ctx ++ [F] ++ [nG]).filter (· != F)).filter (· != nG)
          deriv := NatDed.intro nG
            (NatDed.notintro F (NatDed.apply fwd.deriv (NatDed.hyp F)) (NatDed.hyp nG))
          hOnly := onlyHyp_filter_drop (fun g hg => by
            have ⟨hm, hneF⟩ := List.mem_filter.mp hg
            simp only [bne_iff_ne] at hneF
            rcases List.mem_append.mp hm with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact Or.inl (fwd.hOnly g h1)
              · exact False.elim (hneF (List.mem_singleton.mp h2))
            · exact Or.inr (List.mem_singleton.mp h3)) }
      (dFwd, dBwd)
  | .and a b, hgap, havoid =>
      let (fa, ba) := natDedOrderArrows gap avoid rel law hLawClosed hAtom a
        (fun hm => hgap (List.mem_append_left _ hm))
        (fun hm => havoid (List.mem_append_left _ hm))
      let (fb, bb) := natDedOrderArrows gap avoid rel law hLawClosed hAtom b
        (fun hm => hgap (List.mem_append_right _ hm))
        (fun hm => havoid (List.mem_append_right _ hm))
      let Fa := lowerLt gap a; let Fb := lowerLt gap b
      let Ga := translateLt rel a; let Gb := translateLt rel b
      let aF : Form := Form.and Fa Fb
      let aG : Form := Form.and Ga Gb
      let dFwd : DedUnder law (.imp aF aG) :=
        { ctx := ((fa.ctx ++ [aF]) ++ (fb.ctx ++ [aF])).filter (· != aF)
          deriv := NatDed.intro aF
            (NatDed.both
              (NatDed.apply fa.deriv (NatDed.left (NatDed.hyp aF)))
              (NatDed.apply fb.deriv (NatDed.right (NatDed.hyp aF))))
          hOnly := onlyHyp_filter_drop (fun g hg => by
            rcases List.mem_append.mp hg with hL | hR
            · rcases List.mem_append.mp hL with h1 | h2
              · exact Or.inl (fa.hOnly g h1)
              · exact Or.inr (List.mem_singleton.mp h2)
            · rcases List.mem_append.mp hR with h1 | h2
              · exact Or.inl (fb.hOnly g h1)
              · exact Or.inr (List.mem_singleton.mp h2)) }
      let dBwd : DedUnder law (.imp aG aF) :=
        { ctx := ((ba.ctx ++ [aG]) ++ (bb.ctx ++ [aG])).filter (· != aG)
          deriv := NatDed.intro aG
            (NatDed.both
              (NatDed.apply ba.deriv (NatDed.left (NatDed.hyp aG)))
              (NatDed.apply bb.deriv (NatDed.right (NatDed.hyp aG))))
          hOnly := onlyHyp_filter_drop (fun g hg => by
            rcases List.mem_append.mp hg with hL | hR
            · rcases List.mem_append.mp hL with h1 | h2
              · exact Or.inl (ba.hOnly g h1)
              · exact Or.inr (List.mem_singleton.mp h2)
            · rcases List.mem_append.mp hR with h1 | h2
              · exact Or.inl (bb.hOnly g h1)
              · exact Or.inr (List.mem_singleton.mp h2)) }
      (dFwd, dBwd)
  | .or a b, hgap, havoid =>
      let (fa, ba) := natDedOrderArrows gap avoid rel law hLawClosed hAtom a
        (fun hm => hgap (List.mem_append_left _ hm))
        (fun hm => havoid (List.mem_append_left _ hm))
      let (fb, bb) := natDedOrderArrows gap avoid rel law hLawClosed hAtom b
        (fun hm => hgap (List.mem_append_right _ hm))
        (fun hm => havoid (List.mem_append_right _ hm))
      let Fa := lowerLt gap a; let Fb := lowerLt gap b
      let Ga := translateLt rel a; let Gb := translateLt rel b
      let oF : Form := Form.or Fa Fb
      let oG : Form := Form.or Ga Gb
      let dFwd : DedUnder law (.imp oF oG) :=
        { ctx := ([oF] ++ (fa.ctx ++ [Fa]).filter (· != Fa) ++
                  (fb.ctx ++ [Fb]).filter (· != Fb)).filter (· != oF)
          deriv := NatDed.intro oF
            (NatDed.cases (NatDed.hyp oF)
              (NatDed.orleft Gb (NatDed.apply fa.deriv (NatDed.hyp Fa)))
              (NatDed.orright Ga (NatDed.apply fb.deriv (NatDed.hyp Fb))))
          hOnly := onlyHyp_filter_drop (fun g hg => by
            rcases List.mem_append.mp hg with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact Or.inr (List.mem_singleton.mp h1)
              · have ⟨hm, hne⟩ := List.mem_filter.mp h2
                simp only [bne_iff_ne] at hne
                rcases List.mem_append.mp hm with hfa | hFa
                · exact Or.inl (fa.hOnly g hfa)
                · exact False.elim (hne (List.mem_singleton.mp hFa))
            · have ⟨hm, hne⟩ := List.mem_filter.mp h3
              simp only [bne_iff_ne] at hne
              rcases List.mem_append.mp hm with hfb | hFb
              · exact Or.inl (fb.hOnly g hfb)
              · exact False.elim (hne (List.mem_singleton.mp hFb))) }
      let dBwd : DedUnder law (.imp oG oF) :=
        { ctx := ([oG] ++ (ba.ctx ++ [Ga]).filter (· != Ga) ++
                  (bb.ctx ++ [Gb]).filter (· != Gb)).filter (· != oG)
          deriv := NatDed.intro oG
            (NatDed.cases (NatDed.hyp oG)
              (NatDed.orleft Fb (NatDed.apply ba.deriv (NatDed.hyp Ga)))
              (NatDed.orright Fa (NatDed.apply bb.deriv (NatDed.hyp Gb))))
          hOnly := onlyHyp_filter_drop (fun g hg => by
            rcases List.mem_append.mp hg with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact Or.inr (List.mem_singleton.mp h1)
              · have ⟨hm, hne⟩ := List.mem_filter.mp h2
                simp only [bne_iff_ne] at hne
                rcases List.mem_append.mp hm with hba | hGa
                · exact Or.inl (ba.hOnly g hba)
                · exact False.elim (hne (List.mem_singleton.mp hGa))
            · have ⟨hm, hne⟩ := List.mem_filter.mp h3
              simp only [bne_iff_ne] at hne
              rcases List.mem_append.mp hm with hbb | hGb
              · exact Or.inl (bb.hOnly g hbb)
              · exact False.elim (hne (List.mem_singleton.mp hGb))) }
      (dFwd, dBwd)
  | .all x f, hgap, havoid =>
      let (fwd, bwd) := natDedOrderArrows gap avoid rel law hLawClosed hAtom f
        (fun hm => hgap (List.mem_cons_of_mem _ hm))
        (fun hm => havoid (List.mem_cons_of_mem _ hm))
      let F := lowerLt gap f; let G := translateLt rel f
      let allF : Form := Form.all x F
      let allG : Form := Form.all x G
      let dFwd : DedUnder law (.imp allF allG) :=
        { ctx := (fwd.ctx ++ [allF]).filter (· != allF)
          deriv :=
            have hSpec : NatDed [allF] F :=
              natDedCastConcl (substForm_var_self x F)
                (NatDed.specNum (.var x) (freeForTerm_var_self x F) (NatDed.hyp allF))
            have hApp : NatDed (fwd.ctx ++ [allF]) G := NatDed.apply fwd.deriv hSpec
            have hFr : ∀ g ∈ fwd.ctx ++ [allF], x ∉ freeVars g := by
              intro g hg
              rcases List.mem_append.mp hg with h1 | h2
              · rw [fwd.hOnly g h1]; exact hLawClosed x
              · rw [List.mem_singleton.mp h2]; simp [allF, freeVars]
            NatDed.intro allF (NatDed.genNum x hFr hApp)
          hOnly := onlyHyp_filter_drop (fun g hg => by
            rcases List.mem_append.mp hg with h1 | h2
            · exact Or.inl (fwd.hOnly g h1)
            · exact Or.inr (List.mem_singleton.mp h2)) }
      let dBwd : DedUnder law (.imp allG allF) :=
        { ctx := (bwd.ctx ++ [allG]).filter (· != allG)
          deriv :=
            have hSpec : NatDed [allG] G :=
              natDedCastConcl (substForm_var_self x G)
                (NatDed.specNum (.var x) (freeForTerm_var_self x G) (NatDed.hyp allG))
            have hApp : NatDed (bwd.ctx ++ [allG]) F := NatDed.apply bwd.deriv hSpec
            have hFr : ∀ g ∈ bwd.ctx ++ [allG], x ∉ freeVars g := by
              intro g hg
              rcases List.mem_append.mp hg with h1 | h2
              · rw [bwd.hOnly g h1]; exact hLawClosed x
              · rw [List.mem_singleton.mp h2]; simp [allG, freeVars]
            NatDed.intro allG (NatDed.genNum x hFr hApp)
          hOnly := onlyHyp_filter_drop (fun g hg => by
            rcases List.mem_append.mp hg with h1 | h2
            · exact Or.inl (bwd.hOnly g h1)
            · exact Or.inr (List.mem_singleton.mp h2)) }
      (dFwd, dBwd)
  | .ex x f, hgap, havoid =>
      let (fwd, bwd) := natDedOrderArrows gap avoid rel law hLawClosed hAtom f
        (fun hm => hgap (List.mem_cons_of_mem _ hm))
        (fun hm => havoid (List.mem_cons_of_mem _ hm))
      let F := lowerLt gap f; let G := translateLt rel f
      let exF : Form := Form.ex x F
      let exG : Form := Form.ex x G
      let dFwd : DedUnder law (.imp exF exG) :=
        { ctx := ([exF] ++ (fwd.ctx ++ [F]).filter (· != substForm x (.var x) F)).filter (· != exF)
          deriv :=
            have hWit : NatDed (fwd.ctx ++ [F]) exG :=
              NatDed.witnessNum x G (.var x) (freeForTerm_var_self x G)
                (natDedCastConcl (substForm_var_self x G).symm (NatDed.apply fwd.deriv (NatDed.hyp F)))
            have hCtxFr : ∀ g ∈ [exF] ++ (fwd.ctx ++ [F]).filter (· != substForm x (.var x) F),
                x ∉ freeVars g := by
              intro g hg
              rcases List.mem_append.mp hg with h1 | h2
              · rw [List.mem_singleton.mp h1]; simp [exF, freeVars]
              · have ⟨hm, hne⟩ := List.mem_filter.mp h2
                rw [substForm_var_self] at hne
                simp only [bne_iff_ne] at hne
                rcases List.mem_append.mp hm with hfwd | hF
                · rw [fwd.hOnly g hfwd]; exact hLawClosed x
                · exact False.elim (hne (List.mem_singleton.mp hF))
            NatDed.intro exF
              (NatDed.openNum x (freeForTerm_var_self x F) (by simp [freeVars]) (by simp [exG, freeVars])
                hCtxFr (NatDed.hyp exF) hWit)
          hOnly := onlyHyp_filter_drop (fun g hg => by
            rcases List.mem_append.mp hg with h1 | h2
            · exact Or.inr (List.mem_singleton.mp h1)
            · have ⟨hm, hne⟩ := List.mem_filter.mp h2
              rw [substForm_var_self] at hne
              simp only [bne_iff_ne] at hne
              rcases List.mem_append.mp hm with hfwd | hF
              · exact Or.inl (fwd.hOnly g hfwd)
              · exact False.elim (hne (List.mem_singleton.mp hF))) }
      let dBwd : DedUnder law (.imp exG exF) :=
        { ctx := ([exG] ++ (bwd.ctx ++ [G]).filter (· != substForm x (.var x) G)).filter (· != exG)
          deriv :=
            have hWit : NatDed (bwd.ctx ++ [G]) exF :=
              NatDed.witnessNum x F (.var x) (freeForTerm_var_self x F)
                (natDedCastConcl (substForm_var_self x F).symm (NatDed.apply bwd.deriv (NatDed.hyp G)))
            have hCtxFr : ∀ g ∈ [exG] ++ (bwd.ctx ++ [G]).filter (· != substForm x (.var x) G),
                x ∉ freeVars g := by
              intro g hg
              rcases List.mem_append.mp hg with h1 | h2
              · rw [List.mem_singleton.mp h1]; simp [exG, freeVars]
              · have ⟨hm, hne⟩ := List.mem_filter.mp h2
                rw [substForm_var_self] at hne
                simp only [bne_iff_ne] at hne
                rcases List.mem_append.mp hm with hbwd | hG
                · rw [bwd.hOnly g hbwd]; exact hLawClosed x
                · exact False.elim (hne (List.mem_singleton.mp hG))
            NatDed.intro exG
              (NatDed.openNum x (freeForTerm_var_self x G) (by simp [freeVars]) (by simp [exF, freeVars])
                hCtxFr (NatDed.hyp exG) hWit)
          hOnly := onlyHyp_filter_drop (fun g hg => by
            rcases List.mem_append.mp hg with h1 | h2
            · exact Or.inr (List.mem_singleton.mp h1)
            · have ⟨hm, hne⟩ := List.mem_filter.mp h2
              rw [substForm_var_self] at hne
              simp only [bne_iff_ne] at hne
              rcases List.mem_append.mp hm with hbwd | hG
              · exact Or.inl (bwd.hOnly g hbwd)
              · exact False.elim (hne (List.mem_singleton.mp hG))) }
      (dFwd, dBwd)

/-- Quantifier-free binary relation term-template matching
    `ORDER = V(83)`, `X = v(43)`, `Y = v(44)`, `G = v(41)` in
    `tree3_direct_witness_order_translation.py`. -/
def pairOrderRel (orderSet : Nat) (pairTerm : Term → Term → Term) (a b : Term) : Form :=
  .mem (pairTerm a b) orderSet

/-- Injective quadratic pairing polynomial `((a + b) * (a + b) + 3 * a + b)`. -/
def quadPairTerm (a b : Term) : Term :=
  .add (.mul (.add a b) (.add a b)) (.add (.mul (.succ (.succ (.succ .zero))) a) b)

/-- The universal biconditional hypothesis `law` matching lines 56–57 of
    `tree3_direct_witness_order_translation.py`:
    `∀ v(43) ∀ v(44), (gap(v(43), v(44)) → m(pair(v(43), v(44)), V(83))) ∧
                      (m(pair(v(43), v(44)), V(83)) → gap(v(43), v(44)))`. -/
def pairOrderLaw (orderSet : Nat := 83) : Form :=
  let gapXY := gapAtom 41 (.var 43) (.var 44)
  let relXY := pairOrderRel orderSet quadPairTerm (.var 43) (.var 44)
  .all 43 (.all 44 (.and (.imp gapXY relXY) (.imp relXY gapXY)))

private theorem pairOrderLaw_closed (orderSet : Nat) :
    ∀ x, x ∉ freeVars (pairOrderLaw orderSet) := by
  intro x hx
  simp only [pairOrderLaw, gapAtom, pairOrderRel, quadPairTerm, freeVars, termVars,
    List.nil_append, List.mem_filter, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, bne_iff_ne] at hx
  rcases hx with ⟨⟨hbody, hne44⟩, hne43⟩
  rcases hbody with (h1 | h2) | (h3 | h4)
  · rcases h1 with ⟨(rfl | rfl) | rfl, hne41⟩ <;> contradiction
  · rcases h2 with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;> contradiction
  · rcases h3 with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;> contradiction
  · rcases h4 with ⟨(rfl | rfl) | rfl, hne41⟩ <;> contradiction

private theorem substTerm_quadPair (a b : Term) (h44a : 44 ∉ termVars a) :
    substTerm 44 b (substTerm 43 a (quadPairTerm (.var 43) (.var 44))) = quadPairTerm a b := by
  simp [quadPairTerm, substTerm, substTerm_of_not_mem h44a]

private theorem substForm_gapAtom_43_44 (a b : Term) (h44a : 44 ∉ termVars a) :
    substForm 44 b (substForm 43 a (gapAtom 41 (.var 43) (.var 44))) = gapAtom 41 a b := by
  simp [gapAtom, substForm, substTerm, substTerm_of_not_mem h44a]

/-- Constructive `NatDed` instantiation of `pairOrderLaw` for any terms `a, b` avoiding
    `{41, 44}`. -/
def pairOrderLaw_spec (orderSet : Nat) (a b : Term)
    (h41a : 41 ∉ termVars a) (h41b : 41 ∉ termVars b) (h44a : 44 ∉ termVars a) :
    DedUnder (pairOrderLaw orderSet)
      (.imp (gapAtom 41 a b) (pairOrderRel orderSet quadPairTerm a b)) ×
    DedUnder (pairOrderLaw orderSet)
      (.imp (pairOrderRel orderSet quadPairTerm a b) (gapAtom 41 a b)) := by
  have hfree1 :
      freeForTerm 43 a
        (.all 44 (.and (.imp (gapAtom 41 (.var 43) (.var 44))
                             (pairOrderRel orderSet quadPairTerm (.var 43) (.var 44)))
                       (.imp (pairOrderRel orderSet quadPairTerm (.var 43) (.var 44))
                             (gapAtom 41 (.var 43) (.var 44))))) = true := by
    have h1 : decide (41 ∈ termVars a) = false := decide_eq_false h41a
    have h2 : decide (44 ∈ termVars a) = false := decide_eq_false h44a
    simp [freeForTerm, gapAtom, pairOrderRel, quadPairTerm, freeVars, termVars, h1, h2]
  have hstep1 := NatDed.specNum a hfree1 (NatDed.hyp (pairOrderLaw orderSet))
  have hfree2 :
      freeForTerm 44 b
        (substForm 43 a
          (.and (.imp (gapAtom 41 (.var 43) (.var 44))
                      (pairOrderRel orderSet quadPairTerm (.var 43) (.var 44)))
                (.imp (pairOrderRel orderSet quadPairTerm (.var 43) (.var 44))
                      (gapAtom 41 (.var 43) (.var 44))))) = true := by
    have h1 : decide (41 ∈ termVars b) = false := decide_eq_false h41b
    simp [substForm, substTerm, freeForTerm, gapAtom, pairOrderRel, quadPairTerm, freeVars, termVars, h1]
  have hstep2 :
      NatDed [pairOrderLaw orderSet]
        (.and (.imp (gapAtom 41 a b) (pairOrderRel orderSet quadPairTerm a b))
              (.imp (pairOrderRel orderSet quadPairTerm a b) (gapAtom 41 a b))) := by
    have hs := NatDed.specNum b hfree2 (by simpa [substForm] using hstep1)
    have heq :
        substForm 44 b (substForm 43 a
          (.and (.imp (gapAtom 41 (.var 43) (.var 44))
                      (pairOrderRel orderSet quadPairTerm (.var 43) (.var 44)))
                (.imp (pairOrderRel orderSet quadPairTerm (.var 43) (.var 44))
                      (gapAtom 41 (.var 43) (.var 44))))) =
        .and (.imp (gapAtom 41 a b) (pairOrderRel orderSet quadPairTerm a b))
             (.imp (pairOrderRel orderSet quadPairTerm a b) (gapAtom 41 a b)) := by
      simp only [substForm, pairOrderRel, substTerm_quadPair a b h44a,
        substForm_gapAtom_43_44 a b h44a]
    exact natDedCastConcl heq hs
  exact
    (⟨[pairOrderLaw orderSet], NatDed.left hstep2, fun _ hm => List.mem_singleton.mp hm⟩,
     ⟨[pairOrderLaw orderSet], NatDed.right hstep2, fun _ hm => List.mem_singleton.mp hm⟩)

/-- The ordered-relation translation of `exists_u_I_lt` using `ORDER = V(83)`. -/
def ordered_exists_u_I : Form :=
  translateLt (pairOrderRel 83 quadPairTerm) exists_u_I_lt

/-- **Constructive Closed `NatDed` Order-Translation Theorem for `exists_u_I_lt`**
    (exact Lean 4 counterpart of `tree3_direct_witness_order_translation.py :: proof()`):
    builds a genuine, closed (`Γ = []`) `NatDed` derivation of
    `∀ V(83), pairOrderLaw 83 → (exists_u_I_form → ordered_exists_u_I) ∧ (ordered_exists_u_I → exists_u_I_form)`! -/
def natDed_exists_u_I_order_translation :
    NatDed [] (.allSet 83 (.imp (pairOrderLaw 83)
      (.and (.imp exists_u_I_form ordered_exists_u_I)
            (.imp ordered_exists_u_I exists_u_I_form)))) :=
  let (fwd, bwd) :=
    natDedOrderArrows 41 44 (pairOrderRel 83 quadPairTerm) (pairOrderLaw 83)
      (pairOrderLaw_closed 83) (pairOrderLaw_spec 83)
      exists_u_I_lt exists_u_I_lt_fresh41 exists_u_I_lt_fresh44
  let bothD : DedUnder (pairOrderLaw 83)
      (.and (.imp exists_u_I_form ordered_exists_u_I)
            (.imp ordered_exists_u_I exists_u_I_form)) :=
    ⟨fwd.ctx ++ bwd.ctx, NatDed.both fwd.deriv bwd.deriv, onlyHyp_append fwd.hOnly bwd.hOnly⟩
  NatDed.genSet 83 (fun _ h => nomatch h) bothD.close

/-! ## Section 3: Classical Double-Negation Elimination & Refutation Closure in `NatDed` -/

/-- Classical double-negation elimination in `NatDed` (general context):
    from `NatDed Γ (¬¬f)` derives `NatDed (Γ.filter (· != ¬f)) f`. -/
def natDed_dne {Γ : List Form} {f : Form} (d : NatDed Γ (Form.neg (Form.neg f))) :
    NatDed (Γ.filter (· != Form.neg f)) f := by
  have hcase :=
    NatDed.cases (NatDed.em f) (NatDed.hyp f)
      (NatDed.explode f (NatDed.hyp (Form.neg f)) d)
  have hctx :
      [] ++ [f].filter (· != f) ++ ([Form.neg f] ++ Γ).filter (· != Form.neg f) =
      Γ.filter (· != Form.neg f) := by
    simp
  exact natDedCastCtx hctx hcase

/-- Closed classical double-negation elimination in `NatDed`:
    `NatDed [] (¬¬f) → NatDed [] f`. -/
def natDed_dne_closed {f : Form} (d : NatDed [] (Form.neg (Form.neg f))) : NatDed [] f :=
  natDed_dne d

/-- Built-in closed `NatDed` refutation of the PA contradiction `s(0) = 0`. -/
def natDed_not_succ_zero_eq_zero : NatDed [] (Form.neg (.eq (.succ .zero) .zero)) :=
  NatDed.specNum .zero rfl NatDed.succnonzero

/-- Classical refutation-to-direct-witness rule in `NatDed`:
    from closed `NatDed [] (¬f → bot)` and `NatDed [] (¬bot)`, derives closed `NatDed [] f`. -/
def natDed_of_neg_imp_bot {f bot : Form}
    (dImp : NatDed [] (.imp (Form.neg f) bot))
    (dNotBot : NatDed [] (Form.neg bot)) : NatDed [] f := by
  have hnn : NatDed [] (Form.neg (Form.neg f)) := by
    have hni := NatDed.notintro (Form.neg f) (NatDed.apply dImp (NatDed.hyp (Form.neg f))) dNotBot
    have hctx : ([] ++ [Form.neg f] ++ []).filter (· != Form.neg f) = [] := by simp
    exact natDedCastCtx hctx hni
  exact natDed_dne_closed hnn

/-- Specialized `NatDed` closure onto `exists_u_I_form`:
    any closed derivation of `¬ exists_u_I_form → s(0) = 0` yields a closed derivation of
    `exists_u_I_form` and therefore a true witness `∃ u, I_sat_arith u`. -/
def natDed_refutation_to_exists_u_I
    (dImp : NatDed [] (.imp (Form.neg exists_u_I_form) (.eq (.succ .zero) .zero))) :
    NatDed [] exists_u_I_form :=
  natDed_of_neg_imp_bot dImp natDed_not_succ_zero_eq_zero

theorem natDed_refutation_implies_arith
    (dImp : NatDed [] (.imp (Form.neg exists_u_I_form) (.eq (.succ .zero) .zero))) :
    ∃ u : Nat, I_sat_arith u :=
  natDed_exists_u_I_implies_arith (natDed_refutation_to_exists_u_I dImp)

/-! ## Section 4: Classical DNE, Generalized Tait Tautology `rw_taut`, and Refutation Closure in `RWProof` -/

private def castRW {Γ1 Γ2 : List NNFForm} (h : Γ1 = Γ2) (p : RWProof Γ1) : RWProof Γ2 :=
  h ▸ p

private theorem rwLen_castRW {Γ1 Γ2 : List NNFForm} (h : Γ1 = Γ2) (p : RWProof Γ1) :
    rwLen (castRW h p) = rwLen p := by
  subst h; rfl

private theorem checkDomain_castRW {Γ1 Γ2 : List NNFForm} (h : Γ1 = Γ2) (p : RWProof Γ1) :
    checkDomain (castRW h p) ↔ checkDomain p := by
  subst h; exact Iff.rfl

/-- In the one-sided Tait NNF calculus, double negation vanishes definitionally! -/
theorem nnf_neg_neg (f : Form) (p : Polarity) :
    nnf (Form.neg (Form.neg f)) p = nnf f p := by
  cases p <;> rfl

/-- **Exact Zero-Cost Double-Negation Elimination in `RWProof`**:
    `RWProof [nnf (¬¬f) .pos] → RWProof [nnf f .pos]` with **ZERO (`0`)** `rwLen` overhead! -/
def rwProof_dne {f : Form} (p : RWProof [nnf (Form.neg (Form.neg f)) .pos]) :
    RWProof [nnf f .pos] := p

theorem rwProof_dne_rwLen {f : Form} (p : RWProof [nnf (Form.neg (Form.neg f)) .pos]) :
    rwLen (rwProof_dne p) = rwLen p := rfl

theorem rwProof_dne_checkDomain {f : Form} (p : RWProof [nnf (Form.neg (Form.neg f)) .pos])
    (h : checkDomain p) : checkDomain (rwProof_dne p) := h

/-- Clean single-cut refutation elimination in `RWProof` (`RWProof [A, B]` + `RWProof [dualNNF B]` → `RWProof [A]`). -/
def rwProof_cut_right {A B : NNFForm}
    (p : RWProof [A, B]) (pDual : RWProof [dualNNF B]) : RWProof [A] :=
  let h1 : RWProof (B :: [A]) :=
    RWProof.wk (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl) p
  let h2 : RWProof (dualNNF B :: [A]) :=
    RWProof.wk (fun g hg => by
      rw [List.mem_singleton.mp hg]
      exact List.mem_cons_self ..) pDual
  RWProof.cut [A] B h1 h2

/-- Exact `rwLen` formula for `rwProof_cut_right`:
    overhead is literally `2 * nnfLen A + nnfLen B + 12` characters (O(1) formula copies)! -/
theorem rwProof_cut_right_rwLen {A B : NNFForm}
    (p : RWProof [A, B]) (pDual : RWProof [dualNNF B]) :
    rwLen (rwProof_cut_right p pDual) =
    rwLen p + rwLen pDual + 2 * nnfLen A + nnfLen B + 12 := by
  simp only [rwProof_cut_right, rwLen, seqWidth, groupWidth, List.map, List.length, List.foldl]
  have hcut : "Cut".length = 3 := rfl
  rw [hcut]
  omega

/-- `rwProof_cut_right` preserves `checkDomain` unconditionally whenever `A` and `B` satisfy no-shadowing. -/
theorem rwProof_cut_right_checkDomain {A B : NNFForm}
    (p : RWProof [A, B]) (pDual : RWProof [dualNNF B])
    (h1 : checkDomain p) (h2 : checkDomain pDual)
    (hNoShA : noShadowingNNF [] [] A = true)
    (hNoShB : noShadowingNNF [] [] B = true) :
    checkDomain (rwProof_cut_right p pDual) := by
  have hDualNoSh : noShadowingNNF [] [] (dualNNF B) = true := by
    have : ∀ (ns ss : List Nat) (g : NNFForm),
        noShadowingNNF ns ss (dualNNF g) = noShadowingNNF ns ss g := by
      intro ns ss g
      induction g generalizing ns ss with
      | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, noShadowingNNF, ih1, ih2]
      | all _ _ ih | ex _ _ ih => simp [dualNNF, noShadowingNNF, ih]
      | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, noShadowingNNF, ih]
    rw [this]; exact hNoShB
  refine ⟨?_, ⟨?_, h1⟩, ⟨?_, h2⟩⟩
  · intro g hg; rw [List.mem_singleton.mp hg]; exact hNoShA
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> assumption
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> assumption

/-- Built-in closed `RWProof` refutation of `bot0 := ¬(0 = 0)` (`nnf (¬bot0) .pos = (0 = 0)`). -/
def rwProof_not_bot0 : RWProof [nnf (Form.neg (Form.neg (.eq .zero .zero))) .pos] :=
  RWProof.reflex [] .zero

theorem rwProof_not_bot0_rwLen : rwLen rwProof_not_bot0 = 18 := rfl

theorem rwProof_not_bot0_checkDomain : checkDomain rwProof_not_bot0 := by
  intro g hg
  rw [List.mem_singleton.mp hg]
  rfl

/-- Built-in closed `RWProof` refutation of the PA contradiction `s(0) = 0`
    (`nnf (¬(s(0) = 0)) .pos = (s(0) ≠ 0)`), derived purely from `RWProof.succnonzero` + `All` + `Exists` + `Cut`. -/
def rwProof_not_succ_zero_eq_zero :
    RWProof [nnf (Form.neg (.eq (.succ .zero) .zero)) .pos] :=
  let f0 : NNFForm := .neq (.succ (.var 0)) .zero
  let all0 : NNFForm := .all 0 f0
  let pAll : RWProof [all0] :=
    RWProof.allNum [] 0 f0 0 rfl (fun _ h => nomatch h) (by simp [freeVarsNNF])
      (RWProof.succnonzero [] 0)
  let pAx : RWProof [.eq (.succ .zero) .zero, .neq (.succ .zero) .zero] :=
    RWProof.ax1 [] (.eq (.succ .zero) .zero) rfl
  let pEx : RWProof [dualNNF all0, .neq (.succ .zero) .zero] :=
    RWProof.exNum [.neq (.succ .zero) .zero] 0 (dualNNF f0) .zero rfl pAx
  let pAllW : RWProof [all0, .neq (.succ .zero) .zero] :=
    RWProof.wk (fun g hg => by rw [List.mem_singleton.mp hg]; exact List.mem_cons_self ..) pAll
  RWProof.cut [.neq (.succ .zero) .zero] all0 pAllW pEx

theorem rwProof_not_succ_zero_eq_zero_rwLen :
    rwLen rwProof_not_succ_zero_eq_zero ≤ 200 := by
  decide

theorem rwProof_not_succ_zero_eq_zero_checkDomain :
    checkDomain rwProof_not_succ_zero_eq_zero := by
  refine ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
  · intro g hg; rw [List.mem_singleton.mp hg]; rfl
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  · intro g hg; rw [List.mem_singleton.mp hg]; rfl
  · intro g hg; rw [List.mem_singleton.mp hg]; rfl
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rfl

/-! ### Generalized Tait Tautology `rw_taut` (`RWProof (dualNNF A :: A :: side)`) -/

/-- Structural connective/quantifier size of an `NNFForm` (invariant under term/set substitution). -/
def nnfSize : NNFForm → Nat
  | .eq _ _      => 1
  | .neq _ _     => 1
  | .mem _ _     => 1
  | .nmem _ _    => 1
  | .and a b     => 1 + nnfSize a + nnfSize b
  | .or a b      => 1 + nnfSize a + nnfSize b
  | .all _ f     => 1 + nnfSize f
  | .ex _ f      => 1 + nnfSize f
  | .allSet _ f  => 1 + nnfSize f
  | .exSet _ f   => 1 + nnfSize f

/-- Total AST node count including term nodes (invariant under variable-for-variable substitution). -/
def termNodes : Term → Nat
  | .zero     => 1
  | .var _    => 1
  | .succ t   => 1 + termNodes t
  | .add a b  => 1 + termNodes a + termNodes b
  | .mul a b  => 1 + termNodes a + termNodes b

def nnfNodes : NNFForm → Nat
  | .eq a b     => 1 + termNodes a + termNodes b
  | .neq a b    => 1 + termNodes a + termNodes b
  | .mem t _    => 2 + termNodes t
  | .nmem t _   => 2 + termNodes t
  | .and a b    => 1 + nnfNodes a + nnfNodes b
  | .or a b     => 1 + nnfNodes a + nnfNodes b
  | .all _ f    => 1 + nnfNodes f
  | .ex _ f     => 1 + nnfNodes f
  | .allSet _ f => 1 + nnfNodes f
  | .exSet _ f  => 1 + nnfNodes f

/-- Strict upper bound on all number variable indices occurring in a `Term`. -/
def maxTermVar : Term → Nat
  | .zero    => 0
  | .var x   => x + 1
  | .succ t  => maxTermVar t
  | .add a b => max (maxTermVar a) (maxTermVar b)
  | .mul a b => max (maxTermVar a) (maxTermVar b)

/-- Strict upper bound on all number variable indices (free OR bound) in an `NNFForm`. -/
def maxAllNumNNF : NNFForm → Nat
  | .eq a b     => max (maxTermVar a) (maxTermVar b)
  | .neq a b    => max (maxTermVar a) (maxTermVar b)
  | .mem t _    => maxTermVar t
  | .nmem t _   => maxTermVar t
  | .and a b    => max (maxAllNumNNF a) (maxAllNumNNF b)
  | .or a b     => max (maxAllNumNNF a) (maxAllNumNNF b)
  | .all x f    => max (x + 1) (maxAllNumNNF f)
  | .ex x f     => max (x + 1) (maxAllNumNNF f)
  | .allSet _ f => maxAllNumNNF f
  | .exSet _ f  => maxAllNumNNF f

/-- Strict upper bound on all set variable indices (free OR bound) in an `NNFForm`. -/
def maxAllSetNNF : NNFForm → Nat
  | .eq _ _     => 0
  | .neq _ _    => 0
  | .mem _ X    => X + 1
  | .nmem _ X   => X + 1
  | .and a b    => max (maxAllSetNNF a) (maxAllSetNNF b)
  | .or a b     => max (maxAllSetNNF a) (maxAllSetNNF b)
  | .all _ f    => maxAllSetNNF f
  | .ex _ f     => maxAllSetNNF f
  | .allSet X f => max (X + 1) (maxAllSetNNF f)
  | .exSet X f  => max (X + 1) (maxAllSetNNF f)

def maxAllNumList : List NNFForm → Nat
  | []      => 0
  | f :: fs => max (maxAllNumNNF f) (maxAllNumList fs)

def maxAllSetList : List NNFForm → Nat
  | []      => 0
  | f :: fs => max (maxAllSetNNF f) (maxAllSetList fs)

private theorem nnfSize_substNNF (x : Nat) (t : Term) (f : NNFForm) :
    nnfSize (substNNF x t f) = nnfSize f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substNNF, nnfSize, ih1, ih2]
  | all y g ih | ex y g ih =>
      by_cases h : y = x
      · subst h; simp [substNNF]
      · have hne : (y == x) = false := beq_false_of_ne h
        simp [substNNF, hne, nnfSize, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [substNNF, nnfSize, ih]

private theorem nnfSize_substSetNNF (X Y : Nat) (f : NNFForm) :
    nnfSize (substSetNNF X Y f) = nnfSize f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substSetNNF, nnfSize, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [substSetNNF, nnfSize, ih]
  | allSet Z g ih | exSet Z g ih =>
      by_cases h : Z = X
      · subst h; simp [substSetNNF]
      · have hne : (Z == X) = false := beq_false_of_ne h
        simp [substSetNNF, hne, nnfSize, ih]

private theorem dualNNF_substNNF (x : Nat) (t : Term) (f : NNFForm) :
    dualNNF (substNNF x t f) = substNNF x t (dualNNF f) := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, substNNF, ih1, ih2]
  | all y g ih | ex y g ih =>
      by_cases h : y = x
      · subst h; simp [dualNNF, substNNF]
      · have hne : (y == x) = false := beq_false_of_ne h
        simp [dualNNF, substNNF, hne, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, substNNF, ih]

private theorem dualNNF_substSetNNF (X Y : Nat) (f : NNFForm) :
    dualNNF (substSetNNF X Y f) = substSetNNF X Y (dualNNF f) := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, substSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [dualNNF, substSetNNF, ih]
  | allSet Z g ih | exSet Z g ih =>
      by_cases h : Z = X
      · subst h; simp [dualNNF, substSetNNF]
      · have hne : (Z == X) = false := beq_false_of_ne h
        simp [dualNNF, substSetNNF, hne, ih]

private theorem lt_maxTermVar_of_mem {t : Term} {v : Nat} (hv : v ∈ termVars t) :
    v < maxTermVar t := by
  induction t with
  | zero => cases hv
  | var x =>
      simp only [termVars, List.mem_singleton] at hv
      subst hv; simp [maxTermVar]
  | succ _ ih => exact ih hv
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
      simp only [termVars, List.mem_append] at hv
      simp only [maxTermVar]
      rcases hv with h1 | h2
      · exact Nat.lt_of_lt_of_le (ih1 h1) (Nat.le_max_left ..)
      · exact Nat.lt_of_lt_of_le (ih2 h2) (Nat.le_max_right ..)

private theorem not_mem_freeVarsNNF_of_ge {f : NNFForm} {e : Nat} (he : maxAllNumNNF f ≤ e) :
    e ∉ freeVarsNNF f := by
  induction f with
  | eq a b | neq a b =>
      simp only [maxAllNumNNF] at he
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · have := lt_maxTermVar_of_mem h1; omega
      · have := lt_maxTermVar_of_mem h2; omega
  | mem t _ | nmem t _ =>
      intro hm
      have := lt_maxTermVar_of_mem hm
      simp only [maxAllNumNNF] at he; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [maxAllNumNNF] at he
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact ih1 (Nat.le_trans (Nat.le_max_left ..) he) h1
      · exact ih2 (Nat.le_trans (Nat.le_max_right ..) he) h2
  | all y g ih | ex y g ih =>
      simp only [maxAllNumNNF] at he
      intro hm
      exact ih (Nat.le_trans (Nat.le_max_right ..) he) (List.mem_filter.mp hm).1
  | allSet _ _ ih | exSet _ _ ih =>
      exact ih he

private theorem not_mem_freeSetVarsNNF_of_ge {f : NNFForm} {E : Nat} (hE : maxAllSetNNF f ≤ E) :
    E ∉ freeSetVarsNNF f := by
  induction f with
  | eq _ _ | neq _ _ => simp [freeSetVarsNNF]
  | mem _ X | nmem _ X =>
      simp only [maxAllSetNNF, freeSetVarsNNF, List.mem_singleton] at hE ⊢
      omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [maxAllSetNNF] at hE
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact ih1 (Nat.le_trans (Nat.le_max_left ..) hE) h1
      · exact ih2 (Nat.le_trans (Nat.le_max_right ..) hE) h2
  | all _ _ ih | ex _ _ ih =>
      exact ih hE
  | allSet Y g ih | exSet Y g ih =>
      simp only [maxAllSetNNF] at hE
      intro hm
      exact ih (Nat.le_trans (Nat.le_max_right ..) hE) (List.mem_filter.mp hm).1

private theorem freeForTermNNF_of_ge {f : NNFForm} {x e : Nat} (he : maxAllNumNNF f ≤ e) :
    freeForTermNNF x (.var e) f = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [maxAllNumNNF] at he
      simp [freeForTermNNF, ih1 (Nat.le_trans (Nat.le_max_left ..) he),
        ih2 (Nat.le_trans (Nat.le_max_right ..) he)]
  | all y g ih | ex y g ih =>
      simp only [maxAllNumNNF] at he
      have hy : y ≠ e := by omega
      have hnot : (y ∈ termVars (.var e)) = False := by simp [termVars, hy]
      simp [freeForTermNNF, hnot, ih (Nat.le_trans (Nat.le_max_right ..) he)]
  | allSet _ _ ih | exSet _ _ ih => exact ih he

private theorem freeForSetNNF_of_ge {f : NNFForm} {X E : Nat} (hE : maxAllSetNNF f ≤ E) :
    freeForSetNNF X E f = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [maxAllSetNNF] at hE
      simp [freeForSetNNF, ih1 (Nat.le_trans (Nat.le_max_left ..) hE),
        ih2 (Nat.le_trans (Nat.le_max_right ..) hE)]
  | all _ _ ih | ex _ _ ih => exact ih hE
  | allSet Z g ih | exSet Z g ih =>
      simp only [maxAllSetNNF] at hE
      have hZ : (Z != E) = true := bne_iff_ne.mpr (by omega)
      simp [freeForSetNNF, hZ, ih (Nat.le_trans (Nat.le_max_right ..) hE)]

private theorem maxAllNumNNF_dual (f : NNFForm) : maxAllNumNNF (dualNNF f) = maxAllNumNNF f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, maxAllNumNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, maxAllNumNNF, ih]

private theorem maxAllSetNNF_dual (f : NNFForm) : maxAllSetNNF (dualNNF f) = maxAllSetNNF f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, maxAllSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, maxAllSetNNF, ih]

private theorem maxTermVar_subst_le (x e : Nat) (t : Term) :
    maxTermVar (substTerm x (.var e) t) ≤ max (e + 1) (maxTermVar t) := by
  induction t with
  | zero => simp [substTerm, maxTermVar]
  | var y =>
      by_cases h : y = x
      · subst h; simp [substTerm, maxTermVar]; omega
      · have hne : (y == x) = false := beq_false_of_ne h
        simp [substTerm, hne, maxTermVar]; omega
  | succ _ ih => exact ih
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
      simp only [substTerm, maxTermVar]
      omega

private theorem maxAllNumNNF_subst_le (x e : Nat) (f : NNFForm) :
    maxAllNumNNF (substNNF x (.var e) f) ≤ max (e + 1) (maxAllNumNNF f) := by
  induction f with
  | eq a b | neq a b =>
      have h1 := maxTermVar_subst_le x e a
      have h2 := maxTermVar_subst_le x e b
      simp only [substNNF, maxAllNumNNF]; omega
  | mem t _ | nmem t _ =>
      exact maxTermVar_subst_le x e t
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [substNNF, maxAllNumNNF]; omega
  | all y g ih | ex y g ih =>
      by_cases h : y = x
      · subst h; simp only [substNNF, beq_self_eq_true, ↓reduceIte]; exact Nat.le_max_right ..
      · have hne : (y == x) = false := beq_false_of_ne h
        simp only [substNNF, hne, Bool.false_eq_true, ↓reduceIte, maxAllNumNNF]; omega
  | allSet _ _ ih | exSet _ _ ih => exact ih

private theorem maxAllSetNNF_subst_eq (x e : Nat) (f : NNFForm) :
    maxAllSetNNF (substNNF x (.var e) f) = maxAllSetNNF f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substNNF, maxAllSetNNF, ih1, ih2]
  | all y g ih | ex y g ih =>
      by_cases h : y = x
      · subst h; simp [substNNF]
      · have hne : (y == x) = false := beq_false_of_ne h
        simp [substNNF, hne, maxAllSetNNF, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [substNNF, maxAllSetNNF, ih]

private theorem maxAllSetNNF_substSet_le (X E : Nat) (f : NNFForm) :
    maxAllSetNNF (substSetNNF X E f) ≤ max (E + 1) (maxAllSetNNF f) := by
  induction f with
  | eq _ _ | neq _ _ => simp [substSetNNF, maxAllSetNNF]
  | mem _ Z | nmem _ Z =>
      by_cases h : Z = X
      · subst h; simp [substSetNNF, maxAllSetNNF]; omega
      · have hne : (Z == X) = false := beq_false_of_ne h
        simp [substSetNNF, hne, maxAllSetNNF]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [substSetNNF, maxAllSetNNF]; omega
  | all _ _ ih | ex _ _ ih => exact ih
  | allSet Z g ih | exSet Z g ih =>
      by_cases h : Z = X
      · subst h; simp only [substSetNNF, beq_self_eq_true, ↓reduceIte]; exact Nat.le_max_right ..
      · have hne : (Z == X) = false := beq_false_of_ne h
        simp only [substSetNNF, hne, Bool.false_eq_true, ↓reduceIte, maxAllSetNNF]; omega

private theorem maxAllNumNNF_substSet_eq (X E : Nat) (f : NNFForm) :
    maxAllNumNNF (substSetNNF X E f) = maxAllNumNNF f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substSetNNF, maxAllNumNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [substSetNNF, maxAllNumNNF, ih]
  | allSet Z g ih | exSet Z g ih =>
      by_cases h : Z = X
      · subst h; simp [substSetNNF]
      · have hne : (Z == X) = false := beq_false_of_ne h
        simp [substSetNNF, hne, maxAllNumNNF, ih]

private theorem mem_maxAllNumList {q : NNFForm} {side : List NNFForm} (hq : q ∈ side) :
    maxAllNumNNF q ≤ maxAllNumList side := by
  induction side with
  | nil => cases hq
  | cons a rest ih =>
      simp only [List.mem_cons] at hq
      simp only [maxAllNumList]
      rcases hq with rfl | htl
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih htl) (Nat.le_max_right ..)

private theorem mem_maxAllSetList {q : NNFForm} {side : List NNFForm} (hq : q ∈ side) :
    maxAllSetNNF q ≤ maxAllSetList side := by
  induction side with
  | nil => cases hq
  | cons a rest ih =>
      simp only [List.mem_cons] at hq
      simp only [maxAllSetList]
      rcases hq with rfl | htl
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih htl) (Nat.le_max_right ..)

private theorem noShadowingNNF_dual (ns ss : List Nat) (f : NNFForm) :
    noShadowingNNF ns ss (dualNNF f) = noShadowingNNF ns ss f := by
  induction f generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, noShadowingNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [dualNNF, noShadowingNNF, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, noShadowingNNF, ih]

private theorem noShadowingNNF_substNNF (ns ss : List Nat) (x e : Nat) (f : NNFForm) :
    noShadowingNNF ns ss (substNNF x (.var e) f) = noShadowingNNF ns ss f := by
  induction f generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substNNF, noShadowingNNF, ih1, ih2]
  | all y g ih | ex y g ih =>
      by_cases h : y = x
      · subst h; simp [substNNF]
      · have hne : (y == x) = false := beq_false_of_ne h
        simp [substNNF, hne, noShadowingNNF, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [substNNF, noShadowingNNF, ih]

private theorem noShadowingNNF_substSetNNF (ns ss : List Nat) (X E : Nat) (f : NNFForm) :
    noShadowingNNF ns ss (substSetNNF X E f) = noShadowingNNF ns ss f := by
  induction f generalizing ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substSetNNF, noShadowingNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [substSetNNF, noShadowingNNF, ih]
  | allSet Z g ih | exSet Z g ih =>
      by_cases h : Z = X
      · subst h; simp [substSetNNF]
      · have hne : (Z == X) = false := beq_false_of_ne h
        simp [substSetNNF, hne, noShadowingNNF, ih]

private theorem noShadowingNNF_mono (f : NNFForm) :
    ∀ (ns1 ns2 ss1 ss2 : List Nat),
      (∀ v ∈ ns1, v ∈ ns2) → (∀ V ∈ ss1, V ∈ ss2) →
      noShadowingNNF ns2 ss2 f = true → noShadowingNNF ns1 ss1 f = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => intros; rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      intro ns1 ns2 ss1 ss2 hns hss hf
      simp only [noShadowingNNF, Bool.and_eq_true] at hf ⊢
      exact ⟨ih1 ns1 ns2 ss1 ss2 hns hss hf.1, ih2 ns1 ns2 ss1 ss2 hns hss hf.2⟩
  | all x g ih | ex x g ih =>
      intro ns1 ns2 ss1 ss2 hns hss hf
      simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hf ⊢
      refine ⟨fun hm => hf.1 (hns x hm), ih (x :: ns1) (x :: ns2) ss1 ss2 ?_ hss hf.2⟩
      intro v hv
      simp only [List.mem_cons] at hv ⊢
      rcases hv with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (hns v htl)
  | allSet X g ih | exSet X g ih =>
      intro ns1 ns2 ss1 ss2 hns hss hf
      simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hf ⊢
      refine ⟨fun hm => hf.1 (hss X hm), ih ns1 ns2 (X :: ss1) (X :: ss2) hns ?_ hf.2⟩
      intro V hV
      simp only [List.mem_cons] at hV ⊢
      rcases hV with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (hss V htl)

private theorem noShadowingNNF_mono_empty {ns ss : List Nat} {f : NNFForm}
    (h : noShadowingNNF ns ss f = true) : noShadowingNNF [] [] f = true :=
  noShadowingNNF_mono f [] ns [] ss (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) h

/-- Generalized constructive Tait tautology `RWProof (dualNNF f :: f :: side)` for EVERY
    `NNFForm` `f`, using strictly fresh eigenvariables above `maxAllNum` / `maxAllSet`. -/
def rw_taut (f : NNFForm) (side : List NNFForm) : RWProof (dualNNF f :: f :: side) :=
  match f with
  | .eq t1 t2 =>
      RWProof.wk (fun g hg => by
        simp only [List.mem_cons] at hg ⊢
        rcases hg with rfl | rfl | htl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr htl)) (RWProof.ax1 side (.eq t1 t2) rfl)
  | .neq t1 t2 =>
      RWProof.ax1 side (.eq t1 t2) rfl
  | .mem t X =>
      RWProof.wk (fun g hg => by
        simp only [List.mem_cons] at hg ⊢
        rcases hg with rfl | rfl | htl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr htl)) (RWProof.ax1 side (.mem t X) rfl)
  | .nmem t X =>
      RWProof.ax1 side (.mem t X) rfl
  | .and a b =>
      have _ : nnfSize a < nnfSize (.and a b) := by simp [nnfSize]; omega
      have _ : nnfSize b < nnfSize (.and a b) := by simp [nnfSize]; omega
      RWProof.wk (fun g hg => by
        simp only [List.mem_cons] at hg ⊢
        rcases hg with rfl | rfl | htl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr htl))
        (RWProof.and (dualNNF (.and a b) :: side) a b
          (RWProof.wk (fun g hg => by
            simp only [List.mem_cons] at hg ⊢
            rcases hg with rfl | rfl | htl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htl))
            (RWProof.or0 (a :: side) (dualNNF a) (dualNNF b) (rw_taut a side)))
          (RWProof.wk (fun g hg => by
            simp only [List.mem_cons] at hg ⊢
            rcases hg with rfl | rfl | htl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htl))
            (RWProof.or1 (b :: side) (dualNNF a) (dualNNF b) (rw_taut b side))))
  | .or a b =>
      have _ : nnfSize a < nnfSize (.or a b) := by simp [nnfSize]; omega
      have _ : nnfSize b < nnfSize (.or a b) := by simp [nnfSize]; omega
      let pa := RWProof.or0 (dualNNF a :: side) a b
        (RWProof.wk (fun g hg => by
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | htl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htl)) (rw_taut a side))
      let pb := RWProof.or1 (dualNNF b :: side) a b
        (RWProof.wk (fun g hg => by
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | htl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htl)) (rw_taut b side))
      RWProof.and (.or a b :: side) (dualNNF a) (dualNNF b)
        (RWProof.wk (fun g hg => by
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | htl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htl)) pa)
        (RWProof.wk (fun g hg => by
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | htl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htl)) pb)
  | .all x body =>
      let e := max (maxAllNumNNF (.all x body)) (maxAllNumList side)
      have _ : nnfSize (substNNF x (.var e) body) < nnfSize (.all x body) := by
        rw [nnfSize_substNNF]; simp [nnfSize]
      have hfree_b : freeForTermNNF x (.var e) body = true :=
        freeForTermNNF_of_ge (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..))
      have hfree_d : freeForTermNNF x (.var e) (dualNNF body) = true :=
        freeForTermNNF_of_ge (by
          rw [maxAllNumNNF_dual]
          exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..))
      let hsub := rw_taut (substNNF x (.var e) body) side
      let hsub' : RWProof (substNNF x (.var e) (dualNNF body) :: substNNF x (.var e) body :: side) :=
        castRW (by rw [dualNNF_substNNF]) hsub
      let hEx := RWProof.exNum (substNNF x (.var e) body :: side) x (dualNNF body) (.var e) hfree_d hsub'
      let hExW : RWProof (substNNF x (.var e) body :: .ex x (dualNNF body) :: side) :=
        RWProof.wk (fun g hg => by
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | htl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htl)) hEx
      have he_side : ∀ q ∈ .ex x (dualNNF body) :: side, e ∉ freeVarsNNF q := by
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | htl
        · exact not_mem_freeVarsNNF_of_ge (by
            have : maxAllNumNNF (.ex x (dualNNF body)) = maxAllNumNNF (.all x body) := by
              simp [maxAllNumNNF, maxAllNumNNF_dual]
            rw [this]; exact Nat.le_max_left ..)
        · exact not_mem_freeVarsNNF_of_ge (Nat.le_trans (mem_maxAllNumList htl) (Nat.le_max_right ..))
      have he_f : e ∉ freeVarsNNF (.all x body) :=
        not_mem_freeVarsNNF_of_ge (Nat.le_max_left ..)
      let hAll := RWProof.allNum (.ex x (dualNNF body) :: side) x body e hfree_b he_side he_f hExW
      RWProof.wk (fun g hg => by
        simp only [List.mem_cons] at hg ⊢
        rcases hg with rfl | rfl | htl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr htl)) hAll
  | .ex x body =>
      let e := max (maxAllNumNNF (.ex x body)) (maxAllNumList side)
      have _ : nnfSize (substNNF x (.var e) body) < nnfSize (.ex x body) := by
        rw [nnfSize_substNNF]; simp [nnfSize]
      have hfree_b : freeForTermNNF x (.var e) body = true :=
        freeForTermNNF_of_ge (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..))
      have hfree_d : freeForTermNNF x (.var e) (dualNNF body) = true :=
        freeForTermNNF_of_ge (by
          rw [maxAllNumNNF_dual]
          exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..))
      let hsub := rw_taut (substNNF x (.var e) body) side
      let hsubW : RWProof (substNNF x (.var e) body :: substNNF x (.var e) (dualNNF body) :: side) :=
        RWProof.wk (fun g hg => by
          rw [dualNNF_substNNF] at hg
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | htl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htl)) hsub
      let hEx := RWProof.exNum (substNNF x (.var e) (dualNNF body) :: side) x body (.var e) hfree_b hsubW
      let hExW : RWProof (substNNF x (.var e) (dualNNF body) :: .ex x body :: side) :=
        RWProof.wk (fun g hg => by
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | htl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htl)) hEx
      have he_side : ∀ q ∈ .ex x body :: side, e ∉ freeVarsNNF q := by
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | htl
        · exact not_mem_freeVarsNNF_of_ge (Nat.le_max_left ..)
        · exact not_mem_freeVarsNNF_of_ge (Nat.le_trans (mem_maxAllNumList htl) (Nat.le_max_right ..))
      have he_f : e ∉ freeVarsNNF (.all x (dualNNF body)) :=
        not_mem_freeVarsNNF_of_ge (by
          have : maxAllNumNNF (.all x (dualNNF body)) = maxAllNumNNF (.ex x body) := by
            simp [maxAllNumNNF, maxAllNumNNF_dual]
          rw [this]; exact Nat.le_max_left ..)
      RWProof.allNum (.ex x body :: side) x (dualNNF body) e hfree_d he_side he_f hExW
  | .allSet X body =>
      let E := max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)
      have _ : nnfSize (substSetNNF X E body) < nnfSize (.allSet X body) := by
        rw [nnfSize_substSetNNF]; simp [nnfSize]
      have hfree_b : freeForSetNNF X E body = true :=
        freeForSetNNF_of_ge (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..))
      have hfree_d : freeForSetNNF X E (dualNNF body) = true :=
        freeForSetNNF_of_ge (by
          rw [maxAllSetNNF_dual]
          exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..))
      let hsub := rw_taut (substSetNNF X E body) side
      let hsub' : RWProof (substSetNNF X E (dualNNF body) :: substSetNNF X E body :: side) :=
        castRW (by rw [dualNNF_substSetNNF]) hsub
      let hEx := RWProof.exSet (substSetNNF X E body :: side) X (dualNNF body) E hfree_d hsub'
      let hExW : RWProof (substSetNNF X E body :: .exSet X (dualNNF body) :: side) :=
        RWProof.wk (fun g hg => by
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | htl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htl)) hEx
      have hE_side : ∀ q ∈ .exSet X (dualNNF body) :: side, E ∉ freeSetVarsNNF q := by
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | htl
        · exact not_mem_freeSetVarsNNF_of_ge (by
            have : maxAllSetNNF (.exSet X (dualNNF body)) = maxAllSetNNF (.allSet X body) := by
              simp [maxAllSetNNF, maxAllSetNNF_dual]
            rw [this]; exact Nat.le_max_left ..)
        · exact not_mem_freeSetVarsNNF_of_ge (Nat.le_trans (mem_maxAllSetList htl) (Nat.le_max_right ..))
      have hE_f : E ∉ freeSetVarsNNF (.allSet X body) :=
        not_mem_freeSetVarsNNF_of_ge (Nat.le_max_left ..)
      let hAll := RWProof.allSet (.exSet X (dualNNF body) :: side) X body E hfree_b hE_side hE_f hExW
      RWProof.wk (fun g hg => by
        simp only [List.mem_cons] at hg ⊢
        rcases hg with rfl | rfl | htl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr htl)) hAll
  | .exSet X body =>
      let E := max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)
      have _ : nnfSize (substSetNNF X E body) < nnfSize (.exSet X body) := by
        rw [nnfSize_substSetNNF]; simp [nnfSize]
      have hfree_b : freeForSetNNF X E body = true :=
        freeForSetNNF_of_ge (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..))
      have hfree_d : freeForSetNNF X E (dualNNF body) = true :=
        freeForSetNNF_of_ge (by
          rw [maxAllSetNNF_dual]
          exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..))
      let hsub := rw_taut (substSetNNF X E body) side
      let hsubW : RWProof (substSetNNF X E body :: substSetNNF X E (dualNNF body) :: side) :=
        RWProof.wk (fun g hg => by
          rw [dualNNF_substSetNNF] at hg
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | htl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htl)) hsub
      let hEx := RWProof.exSet (substSetNNF X E (dualNNF body) :: side) X body E hfree_b hsubW
      let hExW : RWProof (substSetNNF X E (dualNNF body) :: .exSet X body :: side) :=
        RWProof.wk (fun g hg => by
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | htl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htl)) hEx
      have hE_side : ∀ q ∈ .exSet X body :: side, E ∉ freeSetVarsNNF q := by
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | htl
        · exact not_mem_freeSetVarsNNF_of_ge (Nat.le_max_left ..)
        · exact not_mem_freeSetVarsNNF_of_ge (Nat.le_trans (mem_maxAllSetList htl) (Nat.le_max_right ..))
      have hE_f : E ∉ freeSetVarsNNF (.allSet X (dualNNF body)) :=
        not_mem_freeSetVarsNNF_of_ge (by
          have : maxAllSetNNF (.allSet X (dualNNF body)) = maxAllSetNNF (.exSet X body) := by
            simp [maxAllSetNNF, maxAllSetNNF_dual]
          rw [this]; exact Nat.le_max_left ..)
      RWProof.allSet (.exSet X body :: side) X (dualNNF body) E hfree_d hE_side hE_f hExW
termination_by nnfSize f

/-- `rw_taut` preserves `checkDomain` (zero BI rules, zero binder shadowing) whenever
    `noShadowingNNF [] [] f = true` and `noShadowSeq side`. -/
theorem rw_taut_checkDomain (f : NNFForm) (side : List NNFForm)
    (hf : noShadowingNNF [] [] f = true) (hs : noShadowSeq side) :
    checkDomain (rw_taut f side) := by
  have hcons : ∀ {x : NNFForm} {xs : List NNFForm},
      noShadowingNNF [] [] x = true → noShadowSeq xs → noShadowSeq (x :: xs) := by
    intro x xs hx hxs g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | htl
    · exact hx
    · exact hxs g htl
  have hdf : noShadowingNNF [] [] (dualNNF f) = true := by
    rw [noShadowingNNF_dual]; exact hf
  match f with
  | .eq t1 t2 =>
      unfold rw_taut
      exact ⟨hcons hdf (hcons hf hs), hcons hf (hcons hdf hs)⟩
  | .neq t1 t2 =>
      unfold rw_taut
      exact hcons hdf (hcons hf hs)
  | .mem t X =>
      unfold rw_taut
      exact ⟨hcons hdf (hcons hf hs), hcons hf (hcons hdf hs)⟩
  | .nmem t X =>
      unfold rw_taut
      exact hcons hdf (hcons hf hs)
  | .and a b =>
      simp only [noShadowingNNF, Bool.and_eq_true] at hf
      have ha := hf.1; have hb := hf.2
      have _ : nnfSize a < nnfSize (.and a b) := by simp [nnfSize]; omega
      have _ : nnfSize b < nnfSize (.and a b) := by simp [nnfSize]; omega
      have iha := rw_taut_checkDomain a side ha hs
      have ihb := rw_taut_checkDomain b side hb hs
      unfold rw_taut
      refine ⟨hcons hdf (hcons (by simp [noShadowingNNF, ha, hb]) hs),
        hcons (by simp [noShadowingNNF, ha, hb]) (hcons hdf hs),
        ⟨hcons ha (hcons hdf hs), hcons hdf (hcons ha hs), iha⟩,
        ⟨hcons hb (hcons hdf hs), hcons hdf (hcons hb hs), ihb⟩⟩
  | .or a b =>
      simp only [noShadowingNNF, Bool.and_eq_true] at hf
      have ha := hf.1; have hb := hf.2
      have hda : noShadowingNNF [] [] (dualNNF a) = true := by rw [noShadowingNNF_dual]; exact ha
      have hdb : noShadowingNNF [] [] (dualNNF b) = true := by rw [noShadowingNNF_dual]; exact hb
      have _ : nnfSize a < nnfSize (.or a b) := by simp [nnfSize]; omega
      have _ : nnfSize b < nnfSize (.or a b) := by simp [nnfSize]; omega
      have iha := rw_taut_checkDomain a side ha hs
      have ihb := rw_taut_checkDomain b side hb hs
      unfold rw_taut
      refine ⟨hcons hdf (hcons (by simp [noShadowingNNF, ha, hb]) hs),
        ⟨hcons hda (hcons (by simp [noShadowingNNF, ha, hb]) hs),
         hcons (by simp [noShadowingNNF, ha, hb]) (hcons hda hs),
         ⟨hcons ha (hcons hda hs), iha⟩⟩,
        ⟨hcons hdb (hcons (by simp [noShadowingNNF, ha, hb]) hs),
         hcons (by simp [noShadowingNNF, ha, hb]) (hcons hdb hs),
         ⟨hcons hb (hcons hdb hs), ihb⟩⟩⟩
  | .all x body =>
      have hfull := hf
      simp only [noShadowingNNF, Bool.and_eq_true] at hf
      have hbody0 : noShadowingNNF [] [] body = true := noShadowingNNF_mono_empty hf.2
      have _ : nnfSize (substNNF x (.var (max (maxAllNumNNF (.all x body)) (maxAllNumList side))) body)
          < nnfSize (.all x body) := by
        rw [nnfSize_substNNF]; simp [nnfSize]
      have hsub_ns : noShadowingNNF [] []
          (substNNF x (.var (max (maxAllNumNNF (.all x body)) (maxAllNumList side))) body) = true := by
        rw [noShadowingNNF_substNNF]; exact hbody0
      have ih := rw_taut_checkDomain
        (substNNF x (.var (max (maxAllNumNNF (.all x body)) (maxAllNumList side))) body) side hsub_ns hs
      unfold rw_taut
      refine ⟨hcons hdf (hcons hfull hs),
        hcons hfull (hcons hdf hs),
        hcons hsub_ns (hcons hdf hs),
        hcons hdf (hcons hsub_ns hs), ?_⟩
      exact (checkDomain_castRW _ _).mpr ih
  | .ex x body =>
      have hfull := hf
      simp only [noShadowingNNF, Bool.and_eq_true] at hf
      have hbody0 : noShadowingNNF [] [] body = true := noShadowingNNF_mono_empty hf.2
      have _ : nnfSize (substNNF x (.var (max (maxAllNumNNF (.ex x body)) (maxAllNumList side))) body)
          < nnfSize (.ex x body) := by
        rw [nnfSize_substNNF]; simp [nnfSize]
      have hsub_ns : noShadowingNNF [] []
          (substNNF x (.var (max (maxAllNumNNF (.ex x body)) (maxAllNumList side))) body) = true := by
        rw [noShadowingNNF_substNNF]; exact hbody0
      have hsub_dns : noShadowingNNF [] []
          (substNNF x (.var (max (maxAllNumNNF (.ex x body)) (maxAllNumList side))) (dualNNF body)) = true := by
        rw [noShadowingNNF_substNNF, noShadowingNNF_dual]; exact hbody0
      have ih := rw_taut_checkDomain
        (substNNF x (.var (max (maxAllNumNNF (.ex x body)) (maxAllNumList side))) body) side hsub_ns hs
      unfold rw_taut
      refine ⟨hcons hdf (hcons hfull hs),
        hcons hsub_dns (hcons hfull hs),
        hcons hfull (hcons hsub_dns hs),
        hcons hsub_ns (hcons hsub_dns hs), ih⟩
  | .allSet X body =>
      have hfull := hf
      simp only [noShadowingNNF, Bool.and_eq_true] at hf
      have hbody0 : noShadowingNNF [] [] body = true := noShadowingNNF_mono_empty hf.2
      have _ : nnfSize (substSetNNF X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body)
          < nnfSize (.allSet X body) := by
        rw [nnfSize_substSetNNF]; simp [nnfSize]
      have hsub_ns : noShadowingNNF [] []
          (substSetNNF X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body) = true := by
        rw [noShadowingNNF_substSetNNF]; exact hbody0
      have ih := rw_taut_checkDomain
        (substSetNNF X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body) side hsub_ns hs
      unfold rw_taut
      refine ⟨hcons hdf (hcons hfull hs),
        hcons hfull (hcons hdf hs),
        hcons hsub_ns (hcons hdf hs),
        hcons hdf (hcons hsub_ns hs), ?_⟩
      exact (checkDomain_castRW _ _).mpr ih
  | .exSet X body =>
      have hfull := hf
      simp only [noShadowingNNF, Bool.and_eq_true] at hf
      have hbody0 : noShadowingNNF [] [] body = true := noShadowingNNF_mono_empty hf.2
      have _ : nnfSize (substSetNNF X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) body)
          < nnfSize (.exSet X body) := by
        rw [nnfSize_substSetNNF]; simp [nnfSize]
      have hsub_ns : noShadowingNNF [] []
          (substSetNNF X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) body) = true := by
        rw [noShadowingNNF_substSetNNF]; exact hbody0
      have hsub_dns : noShadowingNNF [] []
          (substSetNNF X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) (dualNNF body)) = true := by
        rw [noShadowingNNF_substSetNNF, noShadowingNNF_dual]; exact hbody0
      have ih := rw_taut_checkDomain
        (substSetNNF X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) body) side hsub_ns hs
      unfold rw_taut
      refine ⟨hcons hdf (hcons hfull hs),
        hcons hsub_dns (hcons hfull hs),
        hcons hfull (hcons hsub_dns hs),
        hcons hsub_ns (hcons hsub_dns hs), ih⟩
termination_by nnfSize f

/-- **Classical Implication-Refutation Elimination in `RWProof`**:
    Given ANY closed `RWProof [nnf (¬f → bot) .pos]` and `RWProof [nnf (¬bot) .pos]`,
    constructs a closed `RWProof [nnf f .pos]` by cutting `.or (nnf f .pos) (nnf bot .pos)`
    against `RWProof.and` of `rw_taut (nnf f .pos) []` and `pNotBot`! -/
def rwProof_of_neg_imp_bot {f bot : Form}
    (pImp : RWProof [nnf (.imp (Form.neg f) bot) .pos])
    (pNotBot : RWProof [nnf (Form.neg bot) .pos]) :
    RWProof [nnf f .pos] :=
  let A := nnf f .pos
  let B := nnf bot .pos
  let hLeft : RWProof [.or A B, A] :=
    RWProof.wk (fun g hg => by rw [List.mem_singleton.mp hg]; exact List.mem_cons_self ..) pImp
  let hTaut : RWProof [dualNNF A, A] := rw_taut A []
  let hBot : RWProof [dualNNF B, A] :=
    RWProof.wk (fun g hg => by
      have hdual : dualNNF B = nnf (Form.neg bot) .pos := by rw [dualNNF_nnf]; rfl
      rw [List.mem_singleton.mp hg, ← hdual]
      exact List.mem_cons_self ..) pNotBot
  let hRight : RWProof [dualNNF (.or A B), A] :=
    RWProof.and [A] (dualNNF A) (dualNNF B) hTaut hBot
  RWProof.cut [A] (.or A B) hLeft hRight

/-- Exact `rwLen` identity for `rwProof_of_neg_imp_bot`. -/
theorem rwProof_of_neg_imp_bot_rwLen {f bot : Form}
    (pImp : RWProof [nnf (.imp (Form.neg f) bot) .pos])
    (pNotBot : RWProof [nnf (Form.neg bot) .pos]) :
    rwLen (rwProof_of_neg_imp_bot pImp pNotBot) =
    rwLen pImp + rwLen pNotBot + rwLen (rw_taut (nnf f .pos) []) +
      5 * nnfLen (nnf f .pos) + nnfLen (nnf bot .pos) +
      2 * nnfLen (dualNNF (nnf f .pos)) + 2 * nnfLen (dualNNF (nnf bot .pos)) + 28 := by
  simp only [rwProof_of_neg_imp_bot, rwLen, seqWidth, groupWidth, nnfLen,
    List.map, List.length, List.foldl]
  have hcut : "Cut".length = 3 := rfl
  have hand : "And".length = 3 := rfl
  rw [hcut, hand]
  omega

/-- `rwProof_of_neg_imp_bot` preserves `checkDomain` unconditionally whenever `f` and `bot`
    satisfy the no-shadowing discipline. -/
theorem rwProof_of_neg_imp_bot_checkDomain {f bot : Form}
    (pImp : RWProof [nnf (.imp (Form.neg f) bot) .pos])
    (pNotBot : RWProof [nnf (Form.neg bot) .pos])
    (h1 : checkDomain pImp) (h2 : checkDomain pNotBot)
    (hNoShF : noShadowingNNF [] [] (nnf f .pos) = true)
    (hNoShB : noShadowingNNF [] [] (nnf bot .pos) = true) :
    checkDomain (rwProof_of_neg_imp_bot pImp pNotBot) := by
  have hA := hNoShF
  have hB := hNoShB
  have hDA : noShadowingNNF [] [] (dualNNF (nnf f .pos)) = true := by
    rw [noShadowingNNF_dual]; exact hA
  have hDB : noShadowingNNF [] [] (dualNNF (nnf bot .pos)) = true := by
    rw [noShadowingNNF_dual]; exact hB
  refine ⟨?_, ⟨?_, h1⟩, ?_, rw_taut_checkDomain (nnf f .pos) [] hA (fun _ h => nomatch h), ⟨?_, h2⟩⟩
  · intro g hg; rw [List.mem_singleton.mp hg]; exact hA
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · simp [noShadowingNNF, hA, hB]
    · exact hA
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · simp [noShadowingNNF, hDA, hDB]
    · exact hA
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hDB
    · exact hA

/-! ### Explicit Polynomial `rwLen` Upper Bound on `rw_taut` -/

private theorem termNodes_subst (x e : Nat) (t : Term) :
    termNodes (substTerm x (.var e) t) = termNodes t := by
  induction t with
  | zero => rfl
  | var y =>
      by_cases h : y = x
      · subst h; simp [substTerm, termNodes]
      · have hne : (y == x) = false := beq_false_of_ne h
        simp [substTerm, hne, termNodes]
  | succ _ ih => simp [substTerm, termNodes, ih]
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => simp [substTerm, termNodes, ih1, ih2]

private theorem nnfNodes_subst (x e : Nat) (f : NNFForm) :
    nnfNodes (substNNF x (.var e) f) = nnfNodes f := by
  induction f with
  | eq a b | neq a b => simp [substNNF, nnfNodes, termNodes_subst]
  | mem t _ | nmem t _ => simp [substNNF, nnfNodes, termNodes_subst]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substNNF, nnfNodes, ih1, ih2]
  | all y g ih | ex y g ih =>
      by_cases h : y = x
      · subst h; simp [substNNF]
      · have hne : (y == x) = false := beq_false_of_ne h
        simp [substNNF, hne, nnfNodes, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [substNNF, nnfNodes, ih]

private theorem nnfNodes_substSet (X E : Nat) (f : NNFForm) :
    nnfNodes (substSetNNF X E f) = nnfNodes f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substSetNNF, nnfNodes, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [substSetNNF, nnfNodes, ih]
  | allSet Z g ih | exSet Z g ih =>
      by_cases h : Z = X
      · subst h; simp [substSetNNF]
      · have hne : (Z == X) = false := beq_false_of_ne h
        simp [substSetNNF, hne, nnfNodes, ih]

private theorem nnfNodes_dual (f : NNFForm) : nnfNodes (dualNNF f) = nnfNodes f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, nnfNodes, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, nnfNodes, ih]

private theorem termLen_le_mul_nodes {B : Nat} {t : Term} (ht : maxTermVar t ≤ B) :
    termLen t ≤ (B + 2) * termNodes t := by
  induction t with
  | zero => simp [termLen, termNodes]
  | var x =>
      simp only [maxTermVar] at ht
      simp [termLen, termNodes]; omega
  | succ g ih =>
      have h := ih ht
      simp only [termLen, termNodes, Nat.mul_add, Nat.mul_one]; omega
  | add a b iha ihb | mul a b iha ihb =>
      simp only [maxTermVar] at ht
      have ha := iha (Nat.le_trans (Nat.le_max_left ..) ht)
      have hb := ihb (Nat.le_trans (Nat.le_max_right ..) ht)
      simp only [termLen, termNodes, Nat.mul_add, Nat.mul_one]; omega

private theorem nnfLen_le_mul_nodes {B : Nat} {f : NNFForm}
    (hN : maxAllNumNNF f ≤ B) (hS : maxAllSetNNF f ≤ B) :
    nnfLen f ≤ (B + 2) * nnfNodes f := by
  induction f with
  | eq a b | neq a b =>
      simp only [maxAllNumNNF] at hN
      have ha := termLen_le_mul_nodes (Nat.le_trans (Nat.le_max_left ..) hN)
      have hb := termLen_le_mul_nodes (Nat.le_trans (Nat.le_max_right ..) hN)
      simp only [nnfLen, nnfNodes, Nat.mul_add, Nat.mul_one]; omega
  | mem t X | nmem t X =>
      simp only [maxAllNumNNF] at hN
      simp only [maxAllSetNNF] at hS
      have ht := termLen_le_mul_nodes hN
      simp only [nnfLen, nnfNodes, Nat.mul_add]; omega
  | and a b iha ihb | or a b iha ihb =>
      simp only [maxAllNumNNF] at hN; simp only [maxAllSetNNF] at hS
      have ha := iha (Nat.le_trans (Nat.le_max_left ..) hN) (Nat.le_trans (Nat.le_max_left ..) hS)
      have hb := ihb (Nat.le_trans (Nat.le_max_right ..) hN) (Nat.le_trans (Nat.le_max_right ..) hS)
      simp only [nnfLen, nnfNodes, Nat.mul_add, Nat.mul_one]; omega
  | all x g ih | ex x g ih =>
      simp only [maxAllNumNNF] at hN
      have hg := ih (Nat.le_trans (Nat.le_max_right ..) hN) hS
      simp only [nnfLen, nnfNodes, Nat.mul_add, Nat.mul_one]; omega
  | allSet X g ih | exSet X g ih =>
      simp only [maxAllSetNNF] at hS
      have hg := ih hN (Nat.le_trans (Nat.le_max_right ..) hS)
      simp only [nnfLen, nnfNodes, Nat.mul_add, Nat.mul_one]; omega

private theorem termNodes_le_termLen (t : Term) : termNodes t ≤ termLen t := by
  induction t with
  | zero => decide
  | var _ => simp [termNodes, termLen]
  | succ _ ih => simp [termNodes, termLen]; omega
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => simp [termNodes, termLen]; omega

theorem nnfNodes_le_nnfLen (f : NNFForm) : nnfNodes f ≤ nnfLen f := by
  induction f with
  | eq a b | neq a b =>
      have ha := termNodes_le_termLen a; have hb := termNodes_le_termLen b
      simp [nnfNodes, nnfLen]; omega
  | mem t _ | nmem t _ =>
      have ht := termNodes_le_termLen t
      simp [nnfNodes, nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [nnfNodes, nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [nnfNodes, nnfLen]; omega

theorem nnfSize_le_nnfNodes (f : NNFForm) : nnfSize f ≤ nnfNodes f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => simp [nnfSize, nnfNodes]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [nnfSize, nnfNodes]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [nnfSize, nnfNodes]; omega

private theorem foldl_add_eq (xs : List Nat) (init : Nat) :
    xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
      simp only [List.foldl]
      rw [ih (init + a), ih (0 + a)]
      omega

private theorem seqWidth_cons_le (x : NNFForm) (xs : List NNFForm) :
    seqWidth (x :: xs) ≤ nnfLen x + seqWidth xs + 1 := by
  simp only [seqWidth, groupWidth, List.map, List.length, List.foldl]
  rw [foldl_add_eq (xs.map nnfLen) (0 + nnfLen x)]
  omega

/-- Explicit polynomial `rwLen` upper bound for `rw_taut f side`:
    for any upper bound `B` covering `maxAllNum + nnfSize` and `maxAllSet + nnfSize`,
    `rwLen (rw_taut f side) ≤ nnfSize f * (24 * ((B + 2) * nnfNodes f) + 6 * seqWidth side + 64)`. -/
theorem rw_taut_rwLen_le (f : NNFForm) (side : List NNFForm) (B : Nat)
    (hBN : max (maxAllNumNNF f) (maxAllNumList side) + nnfSize f ≤ B)
    (hBS : max (maxAllSetNNF f) (maxAllSetList side) + nnfSize f ≤ B) :
    rwLen (rw_taut f side) ≤
    nnfSize f * (24 * ((B + 2) * nnfNodes f) + 6 * seqWidth side + 64) := by
  have hLf : nnfLen f ≤ (B + 2) * nnfNodes f :=
    nnfLen_le_mul_nodes (B := B)
      (Nat.le_trans (Nat.le_max_left (maxAllNumNNF f) (maxAllNumList side)) (by omega))
      (Nat.le_trans (Nat.le_max_left (maxAllSetNNF f) (maxAllSetList side)) (by omega))
  have hLdf : nnfLen (dualNNF f) ≤ (B + 2) * nnfNodes f := by
    rw [← nnfNodes_dual f]
    exact nnfLen_le_mul_nodes (B := B)
      (by rw [maxAllNumNNF_dual]; exact Nat.le_trans (Nat.le_max_left (maxAllNumNNF f) (maxAllNumList side)) (by omega))
      (by rw [maxAllSetNNF_dual]; exact Nat.le_trans (Nat.le_max_left (maxAllSetNNF f) (maxAllSetList side)) (by omega))
  match f with
  | .eq t1 t2 =>
      unfold rw_taut
      simp only [rwLen, groupWidth, nnfSize, List.length, List.foldl]
      have h1 := seqWidth_cons_le (.eq t1 t2) (dualNNF (.eq t1 t2) :: side)
      have h2 := seqWidth_cons_le (dualNNF (.eq t1 t2)) side
      have hax : "Ax1".length = 3 := rfl
      rw [hax]; omega
  | .neq t1 t2 =>
      unfold rw_taut
      simp only [rwLen, groupWidth, nnfSize, List.length, List.foldl]
      have h1 := seqWidth_cons_le (.eq t1 t2) (dualNNF (.eq t1 t2) :: side)
      have h2 := seqWidth_cons_le (dualNNF (.eq t1 t2)) side
      have hax : "Ax1".length = 3 := rfl
      rw [hax]
      simp only [dualNNF] at hLdf h1 h2 ⊢
      omega
  | .mem t X =>
      unfold rw_taut
      simp only [rwLen, groupWidth, nnfSize, List.length, List.foldl]
      have h1 := seqWidth_cons_le (.mem t X) (dualNNF (.mem t X) :: side)
      have h2 := seqWidth_cons_le (dualNNF (.mem t X)) side
      have hax : "Ax1".length = 3 := rfl
      rw [hax]; omega
  | .nmem t X =>
      unfold rw_taut
      simp only [rwLen, groupWidth, nnfSize, List.length, List.foldl]
      have h1 := seqWidth_cons_le (.mem t X) (dualNNF (.mem t X) :: side)
      have h2 := seqWidth_cons_le (dualNNF (.mem t X)) side
      have hax : "Ax1".length = 3 := rfl
      rw [hax]
      simp only [dualNNF] at hLdf h1 h2 ⊢
      omega
  | .and a b =>
      have _ : nnfSize a < nnfSize (.and a b) := by simp [nnfSize]; omega
      have _ : nnfSize b < nnfSize (.and a b) := by simp [nnfSize]; omega
      have iha := rw_taut_rwLen_le a side B
        (by simp only [maxAllNumNNF, nnfSize] at hBN ⊢; omega)
        (by simp only [maxAllSetNNF, nnfSize] at hBS ⊢; omega)
      have ihb := rw_taut_rwLen_le b side B
        (by simp only [maxAllNumNNF, nnfSize] at hBN ⊢; omega)
        (by simp only [maxAllSetNNF, nnfSize] at hBS ⊢; omega)
      have hna : nnfNodes a ≤ nnfNodes (.and a b) := by simp [nnfNodes]; omega
      have hnb : nnfNodes b ≤ nnfNodes (.and a b) := by simp [nnfNodes]
      have hLa : nnfLen a ≤ (B + 2) * nnfNodes (.and a b) := by
        simp only [nnfLen] at hLf; omega
      have hLb : nnfLen b ≤ (B + 2) * nnfNodes (.and a b) := by
        simp only [nnfLen] at hLf; omega
      have hmul_a : nnfSize a * (24 * ((B + 2) * nnfNodes a) + 6 * seqWidth side + 64)
          ≤ nnfSize a * (24 * ((B + 2) * nnfNodes (.and a b)) + 6 * seqWidth side + 64) :=
        Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left (B + 2) hna; omega)
      have hmul_b : nnfSize b * (24 * ((B + 2) * nnfNodes b) + 6 * seqWidth side + 64)
          ≤ nnfSize b * (24 * ((B + 2) * nnfNodes (.and a b)) + 6 * seqWidth side + 64) :=
        Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left (B + 2) hnb; omega)
      unfold rw_taut
      simp only [rwLen, groupWidth, List.length, List.foldl]
      have hs1 := seqWidth_cons_le (dualNNF (.and a b)) side
      have hs2 := seqWidth_cons_le (.and a b) (dualNNF (.and a b) :: side)
      have hs3 := seqWidth_cons_le a side
      have hs4 := seqWidth_cons_le (.or (dualNNF a) (dualNNF b)) (a :: side)
      have hs5 := seqWidth_cons_le b side
      have hs6 := seqWidth_cons_le (.or (dualNNF a) (dualNNF b)) (b :: side)
      have handL : "And".length = 3 := rfl
      have hor0L : "Or0".length = 3 := rfl
      have hor1L : "Or1".length = 3 := rfl
      rw [handL, hor0L, hor1L]
      have hsz : nnfSize (.and a b) = 1 + nnfSize a + nnfSize b := rfl
      rw [hsz, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      simp only [dualNNF] at hs1 hs2 hLdf ⊢
      omega
  | .or a b =>
      have _ : nnfSize a < nnfSize (.or a b) := by simp [nnfSize]; omega
      have _ : nnfSize b < nnfSize (.or a b) := by simp [nnfSize]; omega
      have iha := rw_taut_rwLen_le a side B
        (by simp only [maxAllNumNNF, nnfSize] at hBN ⊢; omega)
        (by simp only [maxAllSetNNF, nnfSize] at hBS ⊢; omega)
      have ihb := rw_taut_rwLen_le b side B
        (by simp only [maxAllNumNNF, nnfSize] at hBN ⊢; omega)
        (by simp only [maxAllSetNNF, nnfSize] at hBS ⊢; omega)
      have hna : nnfNodes a ≤ nnfNodes (.or a b) := by simp [nnfNodes]; omega
      have hnb : nnfNodes b ≤ nnfNodes (.or a b) := by simp [nnfNodes]
      have hLda : nnfLen (dualNNF a) ≤ (B + 2) * nnfNodes (.or a b) := by
        simp only [dualNNF, nnfLen] at hLdf; omega
      have hLdb : nnfLen (dualNNF b) ≤ (B + 2) * nnfNodes (.or a b) := by
        simp only [dualNNF, nnfLen] at hLdf; omega
      have hmul_a : nnfSize a * (24 * ((B + 2) * nnfNodes a) + 6 * seqWidth side + 64)
          ≤ nnfSize a * (24 * ((B + 2) * nnfNodes (.or a b)) + 6 * seqWidth side + 64) :=
        Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left (B + 2) hna; omega)
      have hmul_b : nnfSize b * (24 * ((B + 2) * nnfNodes b) + 6 * seqWidth side + 64)
          ≤ nnfSize b * (24 * ((B + 2) * nnfNodes (.or a b)) + 6 * seqWidth side + 64) :=
        Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left (B + 2) hnb; omega)
      unfold rw_taut
      simp only [rwLen, groupWidth, List.length, List.foldl]
      have hs1 := seqWidth_cons_le (.or a b) side
      have hs2 := seqWidth_cons_le (.and (dualNNF a) (dualNNF b)) (.or a b :: side)
      have hs3 := seqWidth_cons_le (dualNNF a) side
      have hs4 := seqWidth_cons_le (.or a b) (dualNNF a :: side)
      have hs5 := seqWidth_cons_le (dualNNF b) side
      have hs6 := seqWidth_cons_le (.or a b) (dualNNF b :: side)
      have handL : "And".length = 3 := rfl
      have hor0L : "Or0".length = 3 := rfl
      have hor1L : "Or1".length = 3 := rfl
      rw [handL, hor0L, hor1L]
      have hsz : nnfSize (.or a b) = 1 + nnfSize a + nnfSize b := rfl
      rw [hsz, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      simp only [dualNNF] at hLdf
      omega
  | .all x body =>
      have _ : nnfSize (substNNF x (.var (max (maxAllNumNNF (.all x body)) (maxAllNumList side))) body)
          < nnfSize (.all x body) := by
        rw [nnfSize_substNNF]; simp [nnfSize]
      have hBN' : max (maxAllNumNNF (substNNF x (.var (max (maxAllNumNNF (.all x body)) (maxAllNumList side))) body))
          (maxAllNumList side) +
          nnfSize (substNNF x (.var (max (maxAllNumNNF (.all x body)) (maxAllNumList side))) body) ≤ B := by
        rw [nnfSize_substNNF]
        have hm := maxAllNumNNF_subst_le x (max (maxAllNumNNF (.all x body)) (maxAllNumList side)) body
        simp only [maxAllNumNNF, nnfSize] at hm hBN ⊢
        omega
      have hBS' : max (maxAllSetNNF (substNNF x (.var (max (maxAllNumNNF (.all x body)) (maxAllNumList side))) body))
          (maxAllSetList side) +
          nnfSize (substNNF x (.var (max (maxAllNumNNF (.all x body)) (maxAllNumList side))) body) ≤ B := by
        rw [nnfSize_substNNF, maxAllSetNNF_subst_eq]
        simp only [maxAllSetNNF, nnfSize] at hBS ⊢; omega
      have ih := rw_taut_rwLen_le
        (substNNF x (.var (max (maxAllNumNNF (.all x body)) (maxAllNumList side))) body) side B hBN' hBS'
      rw [nnfSize_substNNF, nnfNodes_subst] at ih
      have hnb : nnfNodes body ≤ nnfNodes (.all x body) := by simp [nnfNodes]
      have hmul_b : nnfSize body * (24 * ((B + 2) * nnfNodes body) + 6 * seqWidth side + 64)
          ≤ nnfSize body * (24 * ((B + 2) * nnfNodes (.all x body)) + 6 * seqWidth side + 64) :=
        Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left (B + 2) hnb; omega)
      have hLsub : nnfLen (substNNF x (.var (max (maxAllNumNNF (.all x body)) (maxAllNumList side))) body)
          ≤ (B + 2) * nnfNodes (.all x body) := by
        have h1 := nnfLen_le_mul_nodes (B := B)
          (f := substNNF x (.var (max (maxAllNumNNF (.all x body)) (maxAllNumList side))) body)
          (by have hm := maxAllNumNNF_subst_le x (max (maxAllNumNNF (.all x body)) (maxAllNumList side)) body
              simp only [maxAllNumNNF, nnfSize] at hm hBN ⊢; omega)
          (by rw [maxAllSetNNF_subst_eq]; simp only [maxAllSetNNF, nnfSize] at hBS ⊢; omega)
        rw [nnfNodes_subst] at h1
        exact Nat.le_trans h1 (Nat.mul_le_mul_left (B + 2) hnb)
      have heB : max (maxAllNumNNF (.all x body)) (maxAllNumList side) + 2 ≤ (B + 2) * nnfNodes (.all x body) := by
        have hpos : 1 ≤ nnfNodes (.all x body) := by simp [nnfNodes]
        have he_le : max (maxAllNumNNF (.all x body)) (maxAllNumList side) ≤ B := by
          simp only [nnfSize] at hBN; omega
        calc max (maxAllNumNNF (.all x body)) (maxAllNumList side) + 2
            ≤ B + 2 := by omega
          _ = (B + 2) * 1 := (Nat.mul_one _).symm
          _ ≤ (B + 2) * nnfNodes (.all x body) := Nat.mul_le_mul_left _ hpos
      unfold rw_taut
      simp only [rwLen, rwLen_castRW, groupWidth, termLen, List.length, List.foldl]
      have hs1 := seqWidth_cons_le (.ex x (dualNNF body)) side
      have hs2 := seqWidth_cons_le (.all x body) (.ex x (dualNNF body) :: side)
      have hs3 := seqWidth_cons_le (substNNF x (.var (max (maxAllNumNNF (.all x body)) (maxAllNumList side))) body) side
      have hs4 := seqWidth_cons_le (.ex x (dualNNF body))
        (substNNF x (.var (max (maxAllNumNNF (.all x body)) (maxAllNumList side))) body :: side)
      have hallL : "All".length = 3 := rfl
      have hexL : "Exists".length = 6 := rfl
      rw [hallL, hexL]
      have hsz : nnfSize (.all x body) = 1 + nnfSize body := rfl
      rw [hsz, Nat.add_mul, Nat.one_mul]
      simp only [dualNNF] at hLdf
      omega
  | .ex x body =>
      have _ : nnfSize (substNNF x (.var (max (maxAllNumNNF (.ex x body)) (maxAllNumList side))) body)
          < nnfSize (.ex x body) := by
        rw [nnfSize_substNNF]; simp [nnfSize]
      have hBN' : max (maxAllNumNNF (substNNF x (.var (max (maxAllNumNNF (.ex x body)) (maxAllNumList side))) body))
          (maxAllNumList side) +
          nnfSize (substNNF x (.var (max (maxAllNumNNF (.ex x body)) (maxAllNumList side))) body) ≤ B := by
        rw [nnfSize_substNNF]
        have hm := maxAllNumNNF_subst_le x (max (maxAllNumNNF (.ex x body)) (maxAllNumList side)) body
        simp only [maxAllNumNNF, nnfSize] at hm hBN ⊢
        omega
      have hBS' : max (maxAllSetNNF (substNNF x (.var (max (maxAllNumNNF (.ex x body)) (maxAllNumList side))) body))
          (maxAllSetList side) +
          nnfSize (substNNF x (.var (max (maxAllNumNNF (.ex x body)) (maxAllNumList side))) body) ≤ B := by
        rw [nnfSize_substNNF, maxAllSetNNF_subst_eq]
        simp only [maxAllSetNNF, nnfSize] at hBS ⊢; omega
      have ih := rw_taut_rwLen_le
        (substNNF x (.var (max (maxAllNumNNF (.ex x body)) (maxAllNumList side))) body) side B hBN' hBS'
      rw [nnfSize_substNNF, nnfNodes_subst] at ih
      have hnb : nnfNodes body ≤ nnfNodes (.ex x body) := by simp [nnfNodes]
      have hmul_b : nnfSize body * (24 * ((B + 2) * nnfNodes body) + 6 * seqWidth side + 64)
          ≤ nnfSize body * (24 * ((B + 2) * nnfNodes (.ex x body)) + 6 * seqWidth side + 64) :=
        Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left (B + 2) hnb; omega)
      have hLsub : nnfLen (substNNF x (.var (max (maxAllNumNNF (.ex x body)) (maxAllNumList side))) (dualNNF body))
          ≤ (B + 2) * nnfNodes (.ex x body) := by
        have h1 := nnfLen_le_mul_nodes (B := B)
          (f := substNNF x (.var (max (maxAllNumNNF (.ex x body)) (maxAllNumList side))) (dualNNF body))
          (by have hm := maxAllNumNNF_subst_le x (max (maxAllNumNNF (.ex x body)) (maxAllNumList side)) (dualNNF body)
              rw [maxAllNumNNF_dual] at hm
              simp only [maxAllNumNNF, nnfSize] at hm hBN ⊢; omega)
          (by rw [maxAllSetNNF_subst_eq, maxAllSetNNF_dual]
              simp only [maxAllSetNNF, nnfSize] at hBS ⊢; omega)
        rw [nnfNodes_subst, nnfNodes_dual] at h1
        exact Nat.le_trans h1 (Nat.mul_le_mul_left (B + 2) hnb)
      have heB : max (maxAllNumNNF (.ex x body)) (maxAllNumList side) + 2 ≤ (B + 2) * nnfNodes (.ex x body) := by
        have hpos : 1 ≤ nnfNodes (.ex x body) := by simp [nnfNodes]
        have he_le : max (maxAllNumNNF (.ex x body)) (maxAllNumList side) ≤ B := by
          simp only [nnfSize] at hBN; omega
        calc max (maxAllNumNNF (.ex x body)) (maxAllNumList side) + 2
            ≤ B + 2 := by omega
          _ = (B + 2) * 1 := (Nat.mul_one _).symm
          _ ≤ (B + 2) * nnfNodes (.ex x body) := Nat.mul_le_mul_left _ hpos
      unfold rw_taut
      simp only [rwLen, groupWidth, termLen, List.length, List.foldl]
      have hs1 := seqWidth_cons_le (.ex x body) side
      have hs2 := seqWidth_cons_le (.all x (dualNNF body)) (.ex x body :: side)
      have hs3 := seqWidth_cons_le
        (substNNF x (.var (max (maxAllNumNNF (.ex x body)) (maxAllNumList side))) (dualNNF body)) side
      have hs4 := seqWidth_cons_le (.ex x body)
        (substNNF x (.var (max (maxAllNumNNF (.ex x body)) (maxAllNumList side))) (dualNNF body) :: side)
      have hallL : "All".length = 3 := rfl
      have hexL : "Exists".length = 6 := rfl
      rw [hallL, hexL]
      have hsz : nnfSize (.ex x body) = 1 + nnfSize body := rfl
      rw [hsz, Nat.add_mul, Nat.one_mul]
      simp only [dualNNF] at hLdf
      omega
  | .allSet X body =>
      have _ : nnfSize (substSetNNF X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body)
          < nnfSize (.allSet X body) := by
        rw [nnfSize_substSetNNF]; simp [nnfSize]
      have hBN' : max (maxAllNumNNF (substSetNNF X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body))
          (maxAllNumList side) +
          nnfSize (substSetNNF X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body) ≤ B := by
        rw [nnfSize_substSetNNF, maxAllNumNNF_substSet_eq]
        simp only [maxAllNumNNF, nnfSize] at hBN ⊢; omega
      have hBS' : max (maxAllSetNNF (substSetNNF X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body))
          (maxAllSetList side) +
          nnfSize (substSetNNF X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body) ≤ B := by
        rw [nnfSize_substSetNNF]
        have hm := maxAllSetNNF_substSet_le X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body
        simp only [maxAllSetNNF, nnfSize] at hm hBS ⊢
        omega
      have ih := rw_taut_rwLen_le
        (substSetNNF X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body) side B hBN' hBS'
      rw [nnfSize_substSetNNF, nnfNodes_substSet] at ih
      have hnb : nnfNodes body ≤ nnfNodes (.allSet X body) := by simp [nnfNodes]
      have hmul_b : nnfSize body * (24 * ((B + 2) * nnfNodes body) + 6 * seqWidth side + 64)
          ≤ nnfSize body * (24 * ((B + 2) * nnfNodes (.allSet X body)) + 6 * seqWidth side + 64) :=
        Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left (B + 2) hnb; omega)
      have hLsub : nnfLen (substSetNNF X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body)
          ≤ (B + 2) * nnfNodes (.allSet X body) := by
        have h1 := nnfLen_le_mul_nodes (B := B)
          (f := substSetNNF X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body)
          (by rw [maxAllNumNNF_substSet_eq]; simp only [maxAllNumNNF, nnfSize] at hBN ⊢; omega)
          (by have hm := maxAllSetNNF_substSet_le X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body
              simp only [maxAllSetNNF, nnfSize] at hm hBS ⊢; omega)
        rw [nnfNodes_substSet] at h1
        exact Nat.le_trans h1 (Nat.mul_le_mul_left (B + 2) hnb)
      have hEB : max (maxAllSetNNF (.allSet X body)) (maxAllSetList side) + 2 ≤ (B + 2) * nnfNodes (.allSet X body) := by
        have hpos : 1 ≤ nnfNodes (.allSet X body) := by simp [nnfNodes]
        have hE_le : max (maxAllSetNNF (.allSet X body)) (maxAllSetList side) ≤ B := by
          simp only [nnfSize] at hBS; omega
        calc max (maxAllSetNNF (.allSet X body)) (maxAllSetList side) + 2
            ≤ B + 2 := by omega
          _ = (B + 2) * 1 := (Nat.mul_one _).symm
          _ ≤ (B + 2) * nnfNodes (.allSet X body) := Nat.mul_le_mul_left _ hpos
      unfold rw_taut
      simp only [rwLen, rwLen_castRW, groupWidth, List.length, List.foldl]
      have hs1 := seqWidth_cons_le (.exSet X (dualNNF body)) side
      have hs2 := seqWidth_cons_le (.allSet X body) (.exSet X (dualNNF body) :: side)
      have hs3 := seqWidth_cons_le
        (substSetNNF X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body) side
      have hs4 := seqWidth_cons_le (.exSet X (dualNNF body))
        (substSetNNF X (max (maxAllSetNNF (.allSet X body)) (maxAllSetList side)) body :: side)
      have hallL : "All".length = 3 := rfl
      have hexL : "Exists".length = 6 := rfl
      rw [hallL, hexL]
      have hsz : nnfSize (.allSet X body) = 1 + nnfSize body := rfl
      rw [hsz, Nat.add_mul, Nat.one_mul]
      simp only [dualNNF] at hLdf
      omega
  | .exSet X body =>
      have _ : nnfSize (substSetNNF X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) body)
          < nnfSize (.exSet X body) := by
        rw [nnfSize_substSetNNF]; simp [nnfSize]
      have hBN' : max (maxAllNumNNF (substSetNNF X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) body))
          (maxAllNumList side) +
          nnfSize (substSetNNF X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) body) ≤ B := by
        rw [nnfSize_substSetNNF, maxAllNumNNF_substSet_eq]
        simp only [maxAllNumNNF, nnfSize] at hBN ⊢; omega
      have hBS' : max (maxAllSetNNF (substSetNNF X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) body))
          (maxAllSetList side) +
          nnfSize (substSetNNF X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) body) ≤ B := by
        rw [nnfSize_substSetNNF]
        have hm := maxAllSetNNF_substSet_le X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) body
        simp only [maxAllSetNNF, nnfSize] at hm hBS ⊢
        omega
      have ih := rw_taut_rwLen_le
        (substSetNNF X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) body) side B hBN' hBS'
      rw [nnfSize_substSetNNF, nnfNodes_substSet] at ih
      have hnb : nnfNodes body ≤ nnfNodes (.exSet X body) := by simp [nnfNodes]
      have hmul_b : nnfSize body * (24 * ((B + 2) * nnfNodes body) + 6 * seqWidth side + 64)
          ≤ nnfSize body * (24 * ((B + 2) * nnfNodes (.exSet X body)) + 6 * seqWidth side + 64) :=
        Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left (B + 2) hnb; omega)
      have hLsub : nnfLen (substSetNNF X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) (dualNNF body))
          ≤ (B + 2) * nnfNodes (.exSet X body) := by
        have h1 := nnfLen_le_mul_nodes (B := B)
          (f := substSetNNF X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) (dualNNF body))
          (by rw [maxAllNumNNF_substSet_eq, maxAllNumNNF_dual]
              simp only [maxAllNumNNF, nnfSize] at hBN ⊢; omega)
          (by have hm := maxAllSetNNF_substSet_le X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) (dualNNF body)
              rw [maxAllSetNNF_dual] at hm
              simp only [maxAllSetNNF, nnfSize] at hm hBS ⊢; omega)
        rw [nnfNodes_substSet, nnfNodes_dual] at h1
        exact Nat.le_trans h1 (Nat.mul_le_mul_left (B + 2) hnb)
      have hEB : max (maxAllSetNNF (.exSet X body)) (maxAllSetList side) + 2 ≤ (B + 2) * nnfNodes (.exSet X body) := by
        have hpos : 1 ≤ nnfNodes (.exSet X body) := by simp [nnfNodes]
        have hE_le : max (maxAllSetNNF (.exSet X body)) (maxAllSetList side) ≤ B := by
          simp only [nnfSize] at hBS; omega
        calc max (maxAllSetNNF (.exSet X body)) (maxAllSetList side) + 2
            ≤ B + 2 := by omega
          _ = (B + 2) * 1 := (Nat.mul_one _).symm
          _ ≤ (B + 2) * nnfNodes (.exSet X body) := Nat.mul_le_mul_left _ hpos
      unfold rw_taut
      simp only [rwLen, groupWidth, List.length, List.foldl]
      have hs1 := seqWidth_cons_le (.exSet X body) side
      have hs2 := seqWidth_cons_le (.allSet X (dualNNF body)) (.exSet X body :: side)
      have hs3 := seqWidth_cons_le
        (substSetNNF X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) (dualNNF body)) side
      have hs4 := seqWidth_cons_le (.exSet X body)
        (substSetNNF X (max (maxAllSetNNF (.exSet X body)) (maxAllSetList side)) (dualNNF body) :: side)
      have hallL : "All".length = 3 := rfl
      have hexL : "Exists".length = 6 := rfl
      rw [hallL, hexL]
      have hsz : nnfSize (.exSet X body) = 1 + nnfSize body := rfl
      rw [hsz, Nat.add_mul, Nat.one_mul]
      simp only [dualNNF] at hLdf
      omega
termination_by nnfSize f

private theorem maxTermVar_le_termLen (t : Term) : maxTermVar t ≤ termLen t := by
  induction t with
  | zero => decide
  | var _ => simp [maxTermVar, termLen]
  | succ _ ih => simp [maxTermVar, termLen]; omega
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => simp [maxTermVar, termLen]; omega

theorem maxAllNumNNF_le_nnfLen (f : NNFForm) : maxAllNumNNF f ≤ nnfLen f := by
  induction f with
  | eq a b | neq a b =>
      have ha := maxTermVar_le_termLen a; have hb := maxTermVar_le_termLen b
      simp [maxAllNumNNF, nnfLen]; omega
  | mem t _ | nmem t _ =>
      have ht := maxTermVar_le_termLen t
      simp [maxAllNumNNF, nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [maxAllNumNNF, nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [maxAllNumNNF, nnfLen]; omega

theorem maxAllSetNNF_le_nnfLen (f : NNFForm) : maxAllSetNNF f ≤ nnfLen f := by
  induction f with
  | eq _ _ | neq _ _ => simp [maxAllSetNNF]
  | mem _ _ | nmem _ _ => simp [maxAllSetNNF, nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [maxAllSetNNF, nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [maxAllSetNNF, nnfLen]; omega

/-- Clean length-only polynomial bound on `rw_taut f []`:
    for ANY `NNFForm` `f`, `rwLen (rw_taut f []) ≤ 48 * (nnfLen f + 2) ^ 3`. -/
theorem rw_taut_empty_rwLen_cubic (f : NNFForm) :
    rwLen (rw_taut f []) ≤ 48 * (nnfLen f + 2) ^ 3 := by
  have h1 := rw_taut_rwLen_le f [] (2 * nnfLen f)
    (by
      have hN := maxAllNumNNF_le_nnfLen f
      have hS := Nat.le_trans (nnfSize_le_nnfNodes f) (nnfNodes_le_nnfLen f)
      simp only [maxAllNumList]; omega)
    (by
      have hM := maxAllSetNNF_le_nnfLen f
      have hS := Nat.le_trans (nnfSize_le_nnfNodes f) (nnfNodes_le_nnfLen f)
      simp only [maxAllSetList]; omega)
  have hsz : nnfSize f ≤ nnfLen f := Nat.le_trans (nnfSize_le_nnfNodes f) (nnfNodes_le_nnfLen f)
  have hnd : nnfNodes f ≤ nnfLen f := nnfNodes_le_nnfLen f
  have hsw : seqWidth [] = 2 := rfl
  rw [hsw] at h1
  generalize hL : nnfLen f = L at h1 hsz hnd ⊢
  have hstep :
      nnfSize f * (24 * ((2 * L + 2) * nnfNodes f) + 6 * 2 + 64)
      ≤ L * (48 * (L + 2) * (L + 2)) := by
    have hinner : 24 * ((2 * L + 2) * nnfNodes f) + 6 * 2 + 64 ≤ 48 * (L + 2) * (L + 2) := by
      have ha : 24 * ((2 * L + 2) * nnfNodes f) ≤ 48 * (L + 1) * L := by
        have hm1 : (2 * L + 2) * nnfNodes f ≤ (2 * L + 2) * L := Nat.mul_le_mul_left _ hnd
        have hm2 : 24 * ((2 * L + 2) * L) = 48 * (L + 1) * L := by
          rw [← Nat.mul_assoc]
          have : 24 * (2 * L + 2) = 48 * (L + 1) := by omega
          rw [this]
        have hm3 := Nat.mul_le_mul_left 24 hm1
        omega
      have hb : 48 * (L + 2) * (L + 2) = 48 * (L + 1) * L + 48 * (L + 1) * 2 + 48 * (L + 2) := by
        have h48 : 48 * (L + 2) = 48 * (L + 1) + 48 := by omega
        calc 48 * (L + 2) * (L + 2)
            = (48 * (L + 1) + 48) * (L + 2) := by rw [h48]
          _ = 48 * (L + 1) * (L + 2) + 48 * (L + 2) := Nat.add_mul ..
          _ = 48 * (L + 1) * L + 48 * (L + 1) * 2 + 48 * (L + 2) := by rw [Nat.mul_add]
      omega
    exact Nat.mul_le_mul hsz hinner
  have hcub : L * (48 * (L + 2) * (L + 2)) ≤ 48 * (L + 2) ^ 3 := by
    have hp3 : (L + 2) ^ 3 = (L + 2) * ((L + 2) * (L + 2)) := by
      simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
    rw [hp3]
    have hL2 : L ≤ L + 2 := by omega
    calc L * (48 * (L + 2) * (L + 2))
        = 48 * (L * ((L + 2) * (L + 2))) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ 48 * ((L + 2) * ((L + 2) * (L + 2))) :=
          Nat.mul_le_mul_left 48 (Nat.mul_le_mul_right _ hL2)
  exact Nat.le_trans h1 (Nat.le_trans hstep hcub)

/-- Concrete cubic bound for `rw_taut (nnf exists_u_I_form .pos) []`: `< 2^50`. -/
theorem rw_taut_exists_u_I_rwLen_lt_pow50 :
    rwLen (rw_taut (nnf exists_u_I_form .pos) []) < 2 ^ 50 := by
  have h1 := rw_taut_empty_rwLen_cubic (nnf exists_u_I_form .pos)
  rw [exists_u_I_nnf_len] at h1
  have h2 : 48 * (22991 + 2) ^ 3 < 2 ^ 50 := by decide
  exact Nat.lt_of_le_of_lt h1 h2

/-! ## Section 5: End-to-End `< 2^26` Order-Translation Receipt Bound & `RWProof` Closure onto `exists_u_I_form` -/

/-- Exact pinned receipt constants from `tree3_direct_witness_order_translation.py` (Theorem 8.1(iii)). -/
def ordTransNativeLines : Nat := 3357
def ordTransUnsharedChars : Nat := 41610886
def ordTransDistinctSubforms : Nat := 332

/-- **Exact `< 2^26` Certificate for `tree3_direct_witness_order_translation.py`**:
    `41,610,886 < 67,108,864 = 2^26`. -/
theorem ordTransUnsharedChars_lt_pow26 : ordTransUnsharedChars < 2 ^ 26 := by
  decide

/-- **Order-Translation One-Sided RW Headroom Theorem (`< 2^422 < tower 5`)**:
    Any closed order-translation derivation with `1 ≤ S ≤ 41,610,886 < 2^26`,
    `C + 14 < 2^7`, and `W + 64 < 2^16` compiles to a one-sided `tree3_rw_bar` proof of
    length `< 2^422 < 2^1000 < tower 5 < tower 1000`. -/
theorem ordTrans_oneSided_lt_tower5 {S C W : Nat}
    (hS1 : 1 ≤ S) (hS : S ≤ ordTransUnsharedChars)
    (hC : C + 14 < 2 ^ 7) (hW : W + 64 < 2 ^ 16) :
    ProtocolC.ReceiptComposition.oneSidedBound S C W < 2 ^ 422 ∧
    2 ^ 422 < 2 ^ 1000 ∧
    2 ^ 1000 < ProtocolC.ReceiptComposition.tower 5 ∧
    ProtocolC.ReceiptComposition.tower 5 < ProtocolC.ReceiptComposition.tower 1000 := by
  have hS26 : S < 2 ^ 26 := Nat.lt_of_le_of_lt hS ordTransUnsharedChars_lt_pow26
  have h1 := ProtocolC.ReceiptComposition.oneSidedBound_lt_pow2 hS1 hS26 hC hW
  have hexp : 8 + 3 * 26 + 4 * max (20 + 4 * 16) (9 + 7 + 16) = 422 := by decide
  rw [hexp] at h1
  have h2 : 2 ^ 422 < 2 ^ 1000 :=
    Nat.pow_lt_pow_right (a := 2) (m := 422) (n := 1000) (by decide) (by omega)
  have h3 : 2 ^ 1000 < ProtocolC.ReceiptComposition.tower 5 := by
    have h4 : 1000 < ProtocolC.ReceiptComposition.tower 4 := by
      rw [ProtocolC.ReceiptComposition.tower_four]; omega
    exact Nat.lt_of_lt_of_eq
      (Nat.pow_lt_pow_right (a := 2) (m := 1000) (n := ProtocolC.ReceiptComposition.tower 4) (by decide) h4)
      (ProtocolC.ReceiptComposition.tower_succ 4).symm
  have h4 : ProtocolC.ReceiptComposition.tower 5 < ProtocolC.ReceiptComposition.tower 1000 :=
    ProtocolC.ReceiptComposition.tower_strictMono (by decide)
  exact ⟨h1, h2, h3, h4⟩

/-- **Order-Translation A3 Master Bound (`< 2^182 < tower 5`)**:
    Under `CalculusConversion.L_RW_A3` with `N_src ≤ 41,610,886 < 2^26` and local scale
    `a3Scale w_loc L_leaf < 2^24`, the compiled RW proof length is strictly `< 2^182 < tower 5`. -/
theorem ordTrans_a3_rw_lt_pow182 {N_src w_loc L_leaf : Nat}
    (hN1 : 1 ≤ N_src) (hN : N_src ≤ ordTransUnsharedChars)
    (hS : ProtocolC.CalculusConversion.a3Scale w_loc L_leaf < 2 ^ 24) :
    ProtocolC.CalculusConversion.L_RW_A3 N_src w_loc L_leaf < 2 ^ 182 := by
  have hN26 : N_src < 2 ^ 26 := Nat.lt_of_le_of_lt hN ordTransUnsharedChars_lt_pow26
  have hm := ProtocolC.CalculusConversion.theorem_1_5_master_A3_bound N_src w_loc L_leaf hN1
  have hN3 : N_src ^ 3 < (2 ^ 26) ^ 3 := Nat.pow_lt_pow_left hN26 (by decide)
  have hS4 : (ProtocolC.CalculusConversion.a3Scale w_loc L_leaf) ^ 4 < (2 ^ 24) ^ 4 :=
    Nat.pow_lt_pow_left hS (by decide)
  have hprod : 256 * N_src ^ 3 * (ProtocolC.CalculusConversion.a3Scale w_loc L_leaf) ^ 4
      < 256 * (2 ^ 26) ^ 3 * (2 ^ 24) ^ 4 :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left hN3 (by decide)) hS4
  have hcap : 256 * (2 ^ 26) ^ 3 * (2 ^ 24) ^ 4 = 2 ^ 182 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.lt_of_le_of_lt hm (hcap ▸ hprod)

/-- **End-to-End Refutation-to-Direct-Witness Theorem in `RWProof`**:
    Given ANY closed `checkDomain` `RWProof` of `¬ exists_u_I_form → (s(0) = 0)` of length
    `L`, constructs a closed `checkDomain` `RWProof [nnf exists_u_I_form .pos]` of certified
    length `< L + 2^51`, establishing BOTH:
    1. Certified `RWProof` closure onto `exists_u_I_form` preserving `checkDomain` and
       `rwLen < L + 2^51` (so any `L ≤ tower 999` stays `≤ tower 1000`), and
    2. True standard-model arithmetic witness `∃ u : Nat, I_sat_arith u` (ZERO custom axioms!). -/
def rwProof_refutation_to_exists_u_I
    (pImp : RWProof [nnf (.imp (Form.neg exists_u_I_form) (.eq (.succ .zero) .zero)) .pos]) :
    RWProof [nnf exists_u_I_form .pos] :=
  rwProof_of_neg_imp_bot pImp rwProof_not_succ_zero_eq_zero

theorem rwProof_refutation_to_exists_u_I_checkDomain
    (pImp : RWProof [nnf (.imp (Form.neg exists_u_I_form) (.eq (.succ .zero) .zero)) .pos])
    (hDom : checkDomain pImp) :
    checkDomain (rwProof_refutation_to_exists_u_I pImp) :=
  rwProof_of_neg_imp_bot_checkDomain pImp rwProof_not_succ_zero_eq_zero
    hDom rwProof_not_succ_zero_eq_zero_checkDomain exists_u_I_form_noShadow rfl

theorem rwProof_refutation_to_exists_u_I_rwLen
    (pImp : RWProof [nnf (.imp (Form.neg exists_u_I_form) (.eq (.succ .zero) .zero)) .pos]) :
    rwLen (rwProof_refutation_to_exists_u_I pImp) < rwLen pImp + 2 ^ 51 := by
  unfold rwProof_refutation_to_exists_u_I
  rw [rwProof_of_neg_imp_bot_rwLen]
  have hnbot := rwProof_not_succ_zero_eq_zero_rwLen
  have htaut := rw_taut_exists_u_I_rwLen_lt_pow50
  have hdual_le : ∀ g : NNFForm, nnfLen (dualNNF g) ≤ 2 * nnfLen g := by
    intro g
    induction g with
    | eq a b | neq a b => simp [dualNNF, nnfLen]; omega
    | mem t _ | nmem t _ => simp [dualNNF, nnfLen]; omega
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, nnfLen]; omega
    | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, nnfLen]; omega
  have hd1 := hdual_le (nnf exists_u_I_form .pos)
  rw [exists_u_I_nnf_len] at hd1 ⊢
  have hbotL : nnfLen (nnf (.eq (.succ .zero) .zero) .pos) = 4 := rfl
  have hd2 : nnfLen (dualNNF (nnf (.eq (.succ .zero) .zero) .pos)) = 5 := rfl
  rw [hbotL, hd2]
  have hpow : 2 ^ 50 + 2 ^ 50 = 2 ^ 51 := by decide
  have hsmall : 200 + 5 * 22991 + 4 + 2 * (2 * 22991) + 2 * 5 + 28 < 2 ^ 50 := by decide
  omega

/-- If `rwLen pImp ≤ tower 999`, the DNE-closed `RWProof` of
    `exists_u_I_form` stays strictly below `tower 1000`! -/
theorem rwProof_refutation_to_exists_u_I_le_tower1000
    (pImp : RWProof [nnf (.imp (Form.neg exists_u_I_form) (.eq (.succ .zero) .zero)) .pos])
    (hLen : rwLen pImp ≤ ProtocolC.ReceiptComposition.tower 999) :
    rwLen (rwProof_refutation_to_exists_u_I pImp) ≤ ProtocolC.ReceiptComposition.tower 1000 := by
  have h1 := rwProof_refutation_to_exists_u_I_rwLen pImp
  have h51 : 2 ^ 51 < ProtocolC.ReceiptComposition.tower 5 := by
    have h4 : 51 < ProtocolC.ReceiptComposition.tower 4 := by
      rw [ProtocolC.ReceiptComposition.tower_four]; omega
    exact Nat.lt_of_lt_of_eq
      (Nat.pow_lt_pow_right (a := 2) (m := 51) (n := ProtocolC.ReceiptComposition.tower 4) (by decide) h4)
      (ProtocolC.ReceiptComposition.tower_succ 4).symm
  have h5_999 : ProtocolC.ReceiptComposition.tower 5 ≤ ProtocolC.ReceiptComposition.tower 999 :=
    ProtocolC.ReceiptComposition.tower_mono (by decide)
  have h999_1000 :
      2 * ProtocolC.ReceiptComposition.tower 999 ≤ ProtocolC.ReceiptComposition.tower 1000 := by
    have hge2 : 2 ≤ ProtocolC.ReceiptComposition.tower 999 := by
      have hm := ProtocolC.ReceiptComposition.tower_mono (by decide : 2 ≤ 999)
      rw [ProtocolC.ReceiptComposition.tower_two] at hm
      omega
    exact Nat.le_trans (ProtocolC.ReceiptComposition.two_mul_le_two_pow hge2)
      (Nat.le_of_eq (ProtocolC.ReceiptComposition.tower_succ 999).symm)
  omega

/-- **Complete Soundness Corollary (ZERO custom axioms)**:
    Any closed `RWProof` of `¬ exists_u_I_form → (s(0) = 0)` implies `∃ u : Nat, I_sat_arith u`! -/
theorem rwProof_refutation_implies_arith
    (pImp : RWProof [nnf (.imp (Form.neg exists_u_I_form) (.eq (.succ .zero) .zero)) .pos]) :
    ∃ u : Nat, I_sat_arith u :=
  rwProof_exists_u_I_implies_arith (rwProof_refutation_to_exists_u_I pImp)

end ProtocolC.DirectWitnessOrderTranslation
