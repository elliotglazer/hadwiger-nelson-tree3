/-
  Protocol C — Critical-Path Slot F (`CP-P2-WITNESS-PROJECTION-RW`):
  `checkDomain`-Certified `TargetCalculus.RWProof` (`CertRW`) Combinators for `k`-Field &
  8-Field Existential Witness Projection, Functional Lifting, `P2.second` Tree Assembly,
  and Zero-Shadowing `scopeAlphaNormNNF` Bridges
  =========================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus, RWProofCombinatorLibrary,
  AlphaNormProofLifting, ScopeDepthAlphaNormalizer}` ONLY — ZERO Mathlib, ZERO `sorry`,
  ZERO `admit`, ZERO `native_decide`, ZERO custom axioms).

  Directly formalizes the target-calculus reduction of the peeled `P2.second` (`n3178`)
  8-field structure (`F1 = n1748` first quantified witness field + 7 projected/derived
  fields `F2..F8 = [n18, n1816, n1985, n2005, n2215, n2486, n3175]`, as well as 8-binder
  existential blocks `[w1, w2, ..., w8]` over both first-order numeric `.ex` and
  second-order set `.exSet` quantifiers):
    1. **Certified Quantifier Primitives (`CertRW`) & Exact `rwLen` Identities**:
       - `substSetNNF_self`, `freeForSetNNF_self`.
       - `certExNumIntro`, `certExSetIntro`, `certAllNumIntroSide`, `certAllSetIntroSide`,
         `certAndElimLeft_rwLen`, `certAndElimRight_rwLen`.
    2. **General `k`-Field & Exact 8-Field Existential Witness Projection (`CertRW`)**:
       - `WitnessBinder` (`.num x` / `.set X`), `wrapExBinders`, `wrapAllBinders`,
         `dualNNF_wrapExBinders`, `noShadowing_wrapExBinders_body`.
       - `certProjectExistentialFirst`: projects `CertRW [∃w1 ∃w2 ... ∃wk, (A1 ∧ Rest)]`
         down to `CertRW [∃w1, A1]` whenever `w2..wk` are not free in `A1`, with exact
         closed-form `rwLen` equality and linear upper bound.
       - `certProject8FieldsToFirst`: exact 8-field specialization (`[w1..w8] → w1`).
    3. **General `k`-Field & Exact 8-Field Functional/Equational Witness Lifting (`CertRW`)**:
       - `ExWitnessSpec`, `peelExChain`, decidable `allowedExChain`, `noShadowing_peelExChain`.
       - `certIntroExChain`: sequentially introduces any `k`-field existential block from its
         peeled witness instantiation with exact `rwLen` charge formula.
       - `certLiftFirstWitnessToKFields` & `certLiftFirstWitnessTo8Fields`: lifts
         `CertRW [∃w1, Φ1]` plus a certified derivation of the 7 functionally/equationally
         projected fields from `Φ1` up to `CertRW [∃w1 ∃w2 ... ∃w8, Matrix]`.
    4. **Exact `P2.second` (`n3178`) 8-Field Conjunction Tree & `scopeAlphaNormNNF` Bridges**:
       - `p2SecondTree8`: exact balanced depth-3 conjunction shape `((F1∧F2)∧(F3∧F4))∧((F5∧F6)∧(F7∧F8))`.
       - `certP2SecondProjectToFirst` & `certP2SecondAssembleFromFirstAndSeven` with explicit
         closed-form `rwLen` bounds.
       - `certProject8FieldsScopeNorm` & `certLiftFirstTo8FieldsScopeNorm`: zero-shadowing
         round-trip bridges through `ScopeDepthAlphaNormalizer.scopeAlphaNormNNF`.
    5. **Live Concrete 8-Field Benchmarks (`checkDomain = true`, `noShadowingNNF = true`, `rwLen < 2^24`)**:
       - Numeric 8-field existential block `[10..17]` (project + lift + `scopeAlphaNormNNF`),
       - Second-order set 8-field existential block `[23, 21, 55, 73, 74, 75, 76, 77]`
         matching `P2.second` (`n1741..n1734`),
       - 8-conjunct `P2.second` tree benchmark (`assemble` + `project`).
-/

import ProtocolC.TargetCalculus
import ProtocolC.RWProofCombinatorLibrary
import ProtocolC.AlphaNormProofLifting
import ProtocolC.ScopeDepthAlphaNormalizer

namespace ProtocolC.P2WitnessProjectionRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.ScopeDepthAlphaNormalizer

/-! ## Section 1: Self-Substitution & Certified Quantifier Primitives (`CertRW`) -/

private theorem strLen_All : "All".length = 3 := rfl
private theorem strLen_Exists : "Exists".length = 6 := rfl
private theorem strLen_Or0 : "Or0".length = 3 := rfl
private theorem strLen_Or1 : "Or1".length = 3 := rfl
private theorem strLen_And : "And".length = 3 := rfl
private theorem strLen_Cut : "Cut".length = 3 := rfl

/-- Substituting a set variable `X` for itself is the identity on every `NNFForm`. -/
theorem substSetNNF_self (X : Nat) (φ : NNFForm) : substSetNNF X X φ = φ := by
  induction φ with
  | eq _ _ | neq _ _ => rfl
  | mem t Z =>
    simp only [substSetNNF]
    by_cases h : Z = X
    · subst h; simp
    · simp [h]
  | nmem t Z =>
    simp only [substSetNNF]
    by_cases h : Z = X
    · subst h; simp
    · simp [h]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [substSetNNF, ih]
  | allSet Z f ih =>
    simp only [substSetNNF]
    by_cases h : Z = X
    · simp [h]
    · simp [h, ih]
  | exSet Z f ih =>
    simp only [substSetNNF]
    by_cases h : Z = X
    · simp [h]
    · simp [h, ih]

/-- Substituting a set variable `X` for itself is unconditionally capture-free. -/
theorem freeForSetNNF_self (X : Nat) (φ : NNFForm) : freeForSetNNF X X φ = true := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [freeForSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => exact ih
  | allSet Z f ih | exSet Z f ih =>
    simp only [freeForSetNNF]
    by_cases h : Z = X
    · simp [h]
    · simp [h, ih]

/-- Extracting `noShadowingNNF [] []` from under a single `.ex` / `.all` / `.exSet` / `.allSet`. -/
theorem noShadowing_of_ex {x : Nat} {body : NNFForm}
    (h : noShadowingNNF [] [] (.ex x body) = true) :
    noShadowingNNF [] [] body = true := by
  simp only [noShadowingNNF, Bool.and_eq_true] at h
  exact noShadowingNNF_mono (fun _ hx => by cases hx) (fun _ hx => by cases hx) h.2

theorem noShadowing_of_all {x : Nat} {body : NNFForm}
    (h : noShadowingNNF [] [] (.all x body) = true) :
    noShadowingNNF [] [] body = true := by
  simp only [noShadowingNNF, Bool.and_eq_true] at h
  exact noShadowingNNF_mono (fun _ hx => by cases hx) (fun _ hx => by cases hx) h.2

theorem noShadowing_of_exSet {X : Nat} {body : NNFForm}
    (h : noShadowingNNF [] [] (.exSet X body) = true) :
    noShadowingNNF [] [] body = true := by
  simp only [noShadowingNNF, Bool.and_eq_true] at h
  exact noShadowingNNF_mono (fun _ hx => by cases hx) (fun _ hx => by cases hx) h.2

theorem noShadowing_of_allSet {X : Nat} {body : NNFForm}
    (h : noShadowingNNF [] [] (.allSet X body) = true) :
    noShadowingNNF [] [] body = true := by
  simp only [noShadowingNNF, Bool.and_eq_true] at h
  exact noShadowingNNF_mono (fun _ hx => by cases hx) (fun _ hx => by cases hx) h.2

/-- Certified numeric existential introduction on arbitrary side sequent `side`. -/
def certExNumIntro {side : List NNFForm} (x : Nat) (t : Term) (body : NNFForm)
    (hns : noShadowingNNF [] [] (.ex x body) = true)
    (hside : noShadowSeq side)
    (hfree : freeForTermNNF x t body = true)
    (p : CertRW (substNNF x t body :: side)) : CertRW (.ex x body :: side) :=
  ⟨.exNum side x body t hfree p.1, ⟨noShadowSeq_cons_of hns hside, p.2⟩⟩

theorem certExNumIntro_rwLen {side : List NNFForm} (x : Nat) (t : Term) (body : NNFForm)
    (hns : noShadowingNNF [] [] (.ex x body) = true)
    (hside : noShadowSeq side) (hfree : freeForTermNNF x t body = true)
    (p : CertRW (substNNF x t body :: side)) :
    rwLen (certExNumIntro x t body hns hside hfree p).1 =
      rwLen p.1 + (8 + seqWidth side + groupWidth [nnfLen (.ex x body), termLen t] +
        seqWidth (.ex x body :: side)) := by
  simp only [certExNumIntro, rwLen, strLen_Exists]
  omega

/-- Certified set existential introduction on arbitrary side sequent `side`. -/
def certExSetIntro {side : List NNFForm} (X Y : Nat) (body : NNFForm)
    (hns : noShadowingNNF [] [] (.exSet X body) = true)
    (hside : noShadowSeq side)
    (hfree : freeForSetNNF X Y body = true)
    (p : CertRW (substSetNNF X Y body :: side)) : CertRW (.exSet X body :: side) :=
  ⟨.exSet side X body Y hfree p.1, ⟨noShadowSeq_cons_of hns hside, p.2⟩⟩

theorem certExSetIntro_rwLen {side : List NNFForm} (X Y : Nat) (body : NNFForm)
    (hns : noShadowingNNF [] [] (.exSet X body) = true)
    (hside : noShadowSeq side) (hfree : freeForSetNNF X Y body = true)
    (p : CertRW (substSetNNF X Y body :: side)) :
    rwLen (certExSetIntro X Y body hns hside hfree p).1 =
      rwLen p.1 + (8 + seqWidth side + groupWidth [nnfLen (.exSet X body), Y + 2] +
        seqWidth (.exSet X body :: side)) := by
  simp only [certExSetIntro, rwLen, strLen_Exists]
  omega

/-- Certified numeric universal generalization on arbitrary side sequent `side`
    using eigenvariable `x` itself (`substNNF x (.var x) body = body`). -/
def certAllNumIntroSide {side : List NNFForm} (x : Nat) (body : NNFForm)
    (hns : noShadowingNNF [] [] (.all x body) = true)
    (hside : noShadowSeq side)
    (he_side : ∀ q ∈ side, x ∉ freeVarsNNF q)
    (p : CertRW (body :: side)) : CertRW (.all x body :: side) :=
  have he_f : x ∉ freeVarsNNF (.all x body) := by simp [freeVarsNNF]
  let p' : CertRW (substNNF x (.var x) body :: side) := certCast (by rw [substNNF_self]) p
  ⟨.allNum side x body x (freeForTermNNF_self x body) he_side he_f p'.1,
   ⟨noShadowSeq_cons_of hns hside, p'.2⟩⟩

theorem certAllNumIntroSide_rwLen {side : List NNFForm} (x : Nat) (body : NNFForm)
    (hns : noShadowingNNF [] [] (.all x body) = true)
    (hside : noShadowSeq side) (he_side : ∀ q ∈ side, x ∉ freeVarsNNF q)
    (p : CertRW (body :: side)) :
    rwLen (certAllNumIntroSide x body hns hside he_side p).1 =
      rwLen p.1 + (5 + seqWidth side + groupWidth [nnfLen (.all x body), x + 2] +
        seqWidth (.all x body :: side)) := by
  unfold certAllNumIntroSide
  dsimp only
  rw [rwLen, certCast_rwLen, strLen_All]
  omega

/-- Certified set universal generalization on arbitrary side sequent `side`
    using eigenvariable `X` itself (`substSetNNF X X body = body`). -/
def certAllSetIntroSide {side : List NNFForm} (X : Nat) (body : NNFForm)
    (hns : noShadowingNNF [] [] (.allSet X body) = true)
    (hside : noShadowSeq side)
    (he_side : ∀ q ∈ side, X ∉ freeSetVarsNNF q)
    (p : CertRW (body :: side)) : CertRW (.allSet X body :: side) :=
  have he_f : X ∉ freeSetVarsNNF (.allSet X body) := by simp [freeSetVarsNNF]
  let p' : CertRW (substSetNNF X X body :: side) := certCast (by rw [substSetNNF_self]) p
  ⟨.allSet side X body X (freeForSetNNF_self X body) he_side he_f p'.1,
   ⟨noShadowSeq_cons_of hns hside, p'.2⟩⟩

theorem certAllSetIntroSide_rwLen {side : List NNFForm} (X : Nat) (body : NNFForm)
    (hns : noShadowingNNF [] [] (.allSet X body) = true)
    (hside : noShadowSeq side) (he_side : ∀ q ∈ side, X ∉ freeSetVarsNNF q)
    (p : CertRW (body :: side)) :
    rwLen (certAllSetIntroSide X body hns hside he_side p).1 =
      rwLen p.1 + (5 + seqWidth side + groupWidth [nnfLen (.allSet X body), X + 2] +
        seqWidth (.allSet X body :: side)) := by
  unfold certAllSetIntroSide
  dsimp only
  rw [rwLen, certCast_rwLen, strLen_All]
  omega

/-- Exact `rwLen` formula for `certAndElimLeft`. -/
theorem certAndElimLeft_rwLen {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (p : CertRW [.and a b]) :
    rwLen (certAndElimLeft ha hb p).1 =
      24 + 4 * nnfLen a + nnfLen (.and a b) + 2 * nnfLen (.or (dualNNF a) (dualNNF b)) +
        rwLen p.1 + rwLen (rwProof_alpha_tautology a ha).1 := by
  unfold certAndElimLeft
  dsimp only
  erw [certCut_rwLen, certWk_rwLen, certOrIntroLeft_rwLen]
  simp only [seqWidth_one, seqWidth_two]
  omega

/-- Exact `rwLen` formula for `certAndElimRight`. -/
theorem certAndElimRight_rwLen {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (p : CertRW [.and a b]) :
    rwLen (certAndElimRight ha hb p).1 =
      24 + 4 * nnfLen b + nnfLen (.and a b) + 2 * nnfLen (.or (dualNNF a) (dualNNF b)) +
        rwLen p.1 + rwLen (rwProof_alpha_tautology b hb).1 := by
  unfold certAndElimRight
  dsimp only
  erw [certCut_rwLen, certWk_rwLen, certOrIntroRight_rwLen]
  simp only [seqWidth_one, seqWidth_two]
  omega

/-! ## Section 2: General `k`-Field & Exact 8-Field Existential Witness Projection (`CertRW`) -/

/-- Unified witness binder (numeric first-order `.num x` or second-order set `.set X`). -/
inductive WitnessBinder where
  | num (x : Nat)
  | set (X : Nat)
  deriving DecidableEq, Repr

/-- Variable ID carried by a `WitnessBinder`. -/
def binderId : WitnessBinder → Nat
  | .num x => x
  | .set X => X

/-- Wrap a single existential quantifier around `body`. -/
def wrapOneEx : WitnessBinder → NNFForm → NNFForm
  | .num x, body => .ex x body
  | .set X, body => .exSet X body

/-- Wrap a single universal quantifier around `body`. -/
def wrapOneAll : WitnessBinder → NNFForm → NNFForm
  | .num x, body => .all x body
  | .set X, body => .allSet X body

/-- Wrap a list of existential witness binders `[w₁, ..., w_k]` around `body`. -/
def wrapExBinders (bs : List WitnessBinder) (body : NNFForm) : NNFForm :=
  bs.foldr wrapOneEx body

/-- Wrap a list of universal witness binders `[w₁, ..., w_k]` around `body`. -/
def wrapAllBinders (bs : List WitnessBinder) (body : NNFForm) : NNFForm :=
  bs.foldr wrapOneAll body

theorem dualNNF_wrapOneEx (b : WitnessBinder) (body : NNFForm) :
    dualNNF (wrapOneEx b body) = wrapOneAll b (dualNNF body) := by
  cases b <;> rfl

theorem dualNNF_wrapExBinders (bs : List WitnessBinder) (body : NNFForm) :
    dualNNF (wrapExBinders bs body) = wrapAllBinders bs (dualNNF body) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [wrapExBinders, wrapAllBinders, List.foldr_cons] at ih ⊢
    rw [dualNNF_wrapOneEx, ih]

theorem noShadowing_wrapOneEx_body {b : WitnessBinder} {body : NNFForm}
    (h : noShadowingNNF [] [] (wrapOneEx b body) = true) :
    noShadowingNNF [] [] body = true := by
  cases b with
  | num x => exact noShadowing_of_ex h
  | set X => exact noShadowing_of_exSet h

theorem noShadowing_wrapOneAll_body {b : WitnessBinder} {body : NNFForm}
    (h : noShadowingNNF [] [] (wrapOneAll b body) = true) :
    noShadowingNNF [] [] body = true := by
  cases b with
  | num x => exact noShadowing_of_all h
  | set X => exact noShadowing_of_allSet h

theorem noShadowing_wrapExBinders_body {bs : List WitnessBinder} {body : NNFForm}
    (h : noShadowingNNF [] [] (wrapExBinders bs body) = true) :
    noShadowingNNF [] [] body = true := by
  induction bs with
  | nil => exact h
  | cons b rest ih =>
    exact ih (noShadowing_wrapOneEx_body h)

/-- Binder freshness condition with respect to a formula `f`. -/
def freshForForm (b : WitnessBinder) (f : NNFForm) : Prop :=
  match b with
  | .num x => x ∉ freeVarsNNF f
  | .set X => X ∉ freeSetVarsNNF f

/-- All binders in `bs` are fresh (not free) in formula `f`. -/
def allFreshForForm (bs : List WitnessBinder) (f : NNFForm) : Prop :=
  ∀ b ∈ bs, freshForForm b f

/-- A binder `b` is never free in `wrapOneEx b A`. -/
theorem freshForForm_self_ex (b : WitnessBinder) (A : NNFForm) :
    freshForForm b (wrapOneEx b A) := by
  cases b with
  | num x => simp [freshForForm, wrapOneEx, freeVarsNNF]
  | set X => simp [freshForForm, wrapOneEx, freeSetVarsNNF]

/-- Freshness of `b` in `A` persists under wrapping another existential binder `w1`. -/
theorem freshForForm_wrapOneEx {b w1 : WitnessBinder} {A : NNFForm}
    (h : freshForForm b A) : freshForForm b (wrapOneEx w1 A) := by
  cases b with
  | num x =>
    cases w1 with
    | num y =>
      simp only [freshForForm, wrapOneEx, freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq, not_and]
      intro hmem; exact False.elim (h hmem)
    | set Y => exact h
  | set X =>
    cases w1 with
    | num y => exact h
    | set Y =>
      simp only [freshForForm, wrapOneEx, freeSetVarsNNF, List.mem_filter, bne_iff_ne, ne_eq, not_and]
      intro hmem; exact False.elim (h hmem)

/-- Exact cost of wrapping one universal binder `b` onto head `body` with side sequent `side`. -/
def allOneCost (b : WitnessBinder) (body : NNFForm) (side : List NNFForm) : Nat :=
  5 + seqWidth side + groupWidth [nnfLen (wrapOneAll b body), binderId b + 2] +
    seqWidth (wrapOneAll b body :: side)

/-- Certified single-step universal generalization over a `WitnessBinder`. -/
def certAllOneIntroSide {side : List NNFForm} (b : WitnessBinder) (body : NNFForm)
    (hns : noShadowingNNF [] [] (wrapOneAll b body) = true)
    (hside : noShadowSeq side)
    (hfresh : ∀ q ∈ side, freshForForm b q)
    (p : CertRW (body :: side)) : CertRW (wrapOneAll b body :: side) :=
  match b with
  | .num x => certAllNumIntroSide x body hns hside hfresh p
  | .set X => certAllSetIntroSide X body hns hside hfresh p

theorem certAllOneIntroSide_rwLen {side : List NNFForm} (b : WitnessBinder) (body : NNFForm)
    (hns : noShadowingNNF [] [] (wrapOneAll b body) = true)
    (hside : noShadowSeq side) (hfresh : ∀ q ∈ side, freshForForm b q)
    (p : CertRW (body :: side)) :
    rwLen (certAllOneIntroSide b body hns hside hfresh p).1 =
      rwLen p.1 + allOneCost b body side := by
  cases b with
  | num x => exact certAllNumIntroSide_rwLen x body hns hside hfresh p
  | set X => exact certAllSetIntroSide_rwLen X body hns hside hfresh p

/-- Exact cost of wrapping a list of universal binders `bs` onto `body` with side sequent `side`. -/
def allBindersCost : List WitnessBinder → NNFForm → List NNFForm → Nat
  | [], _, _ => 0
  | b :: rest, body, side =>
      allBindersCost rest body side + allOneCost b (wrapAllBinders rest body) side

/-- Certified multi-step universal generalization over a list of `WitnessBinder`s. -/
def certAllBindersIntroSide {side : List NNFForm} :
    (bs : List WitnessBinder) → (body : NNFForm) →
    noShadowingNNF [] [] (wrapAllBinders bs body) = true →
    noShadowSeq side →
    (∀ b ∈ bs, ∀ q ∈ side, freshForForm b q) →
    CertRW (body :: side) →
    CertRW (wrapAllBinders bs body :: side)
  | [], _, _, _, _, p => p
  | b :: rest, body, hns, hside, hfresh, p =>
      have hns_rest : noShadowingNNF [] [] (wrapAllBinders rest body) = true :=
        noShadowing_wrapOneAll_body hns
      let pRest := certAllBindersIntroSide rest body hns_rest hside
        (fun b' hb' => hfresh b' (List.mem_cons_of_mem b hb')) p
      certAllOneIntroSide b (wrapAllBinders rest body) hns hside
        (hfresh b List.mem_cons_self) pRest

theorem certAllBindersIntroSide_rwLen {side : List NNFForm}
    (bs : List WitnessBinder) (body : NNFForm)
    (hns : noShadowingNNF [] [] (wrapAllBinders bs body) = true)
    (hside : noShadowSeq side)
    (hfresh : ∀ b ∈ bs, ∀ q ∈ side, freshForForm b q)
    (p : CertRW (body :: side)) :
    rwLen (certAllBindersIntroSide bs body hns hside hfresh p).1 =
      rwLen p.1 + allBindersCost bs body side := by
  induction bs with
  | nil => exact (Nat.add_zero _).symm
  | cons b rest ih =>
    simp only [certAllBindersIntroSide, allBindersCost]
    erw [certAllOneIntroSide_rwLen, ih]
    omega

/-- Monotonicity of `nnfLen` when wrapping universal binders. -/
theorem nnfLen_wrapAllBinders_le (bs : List WitnessBinder) (body : NNFForm) :
    nnfLen body ≤ nnfLen (wrapAllBinders bs body) := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b rest ih =>
    cases b with
    | num x => simp only [wrapAllBinders, List.foldr_cons, wrapOneAll, nnfLen] at ih ⊢; omega
    | set X => simp only [wrapAllBinders, List.foldr_cons, wrapOneAll, nnfLen] at ih ⊢; omega

private theorem foldl_add_shift (a b : Nat) (xs : List Nat) :
    xs.foldl (· + ·) (a + b) = a + xs.foldl (· + ·) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.add_assoc]
    exact ih (b + x)

private theorem seqWidth_cons_le (f : NNFForm) (side : List NNFForm) :
    seqWidth (f :: side) ≤ 1 + nnfLen f + seqWidth side := by
  cases side with
  | nil =>
    rw [seqWidth_one, seqWidth_nil]
    omega
  | cons h t =>
    simp only [seqWidth, groupWidth, List.map_cons, List.foldl_cons, List.length_cons,
      Nat.zero_add]
    rw [foldl_add_shift (nnfLen f) (nnfLen h) (t.map nnfLen)]
    omega

/-- Upper bound on `allOneCost` in terms of the outer wrapped formula length and `side` width. -/
theorem allOneCost_le (b : WitnessBinder) (body : NNFForm) (side : List NNFForm) :
    allOneCost b body side ≤ 12 + 2 * seqWidth side + 2 * nnfLen (wrapOneAll b body) + binderId b := by
  unfold allOneCost
  rw [groupWidth_two]
  have hsw := seqWidth_cons_le (wrapOneAll b body) side
  omega

/-- Maximum binder ID in a list of `WitnessBinder`s. -/
def maxBinderId : List WitnessBinder → Nat
  | [] => 0
  | b :: rest => max (binderId b) (maxBinderId rest)

/-- Closed-form linear upper bound on `allBindersCost bs body side`:
    `allBindersCost bs body side ≤ bs.length * (12 + 2 * seqWidth side + 2 * nnfLen (wrapAllBinders bs body) + maxBinderId bs)`. -/
theorem allBindersCost_le (bs : List WitnessBinder) (body : NNFForm) (side : List NNFForm) :
    allBindersCost bs body side ≤
      bs.length * (12 + 2 * seqWidth side + 2 * nnfLen (wrapAllBinders bs body) + maxBinderId bs) := by
  induction bs with
  | nil => simp [allBindersCost]
  | cons b rest ih =>
    simp only [allBindersCost, List.length_cons, maxBinderId]
    have hstep := allOneCost_le b (wrapAllBinders rest body) side
    have hmono_len : nnfLen (wrapAllBinders rest body) ≤ nnfLen (wrapAllBinders (b :: rest) body) := by
      cases b <;> simp [wrapAllBinders, wrapOneAll, nnfLen] <;> omega
    have hmono_id : maxBinderId rest ≤ max (binderId b) (maxBinderId rest) := Nat.le_max_right _ _
    have hbid : binderId b ≤ max (binderId b) (maxBinderId rest) := Nat.le_max_left _ _
    have hih_lift :
        rest.length * (12 + 2 * seqWidth side + 2 * nnfLen (wrapAllBinders rest body) + maxBinderId rest) ≤
        rest.length * (12 + 2 * seqWidth side + 2 * nnfLen (wrapAllBinders (b :: rest) body) +
          max (binderId b) (maxBinderId rest)) :=
      Nat.mul_le_mul_left rest.length (by omega)
    have hsplit :
        (rest.length + 1) * (12 + 2 * seqWidth side + 2 * nnfLen (wrapAllBinders (b :: rest) body) +
          max (binderId b) (maxBinderId rest)) =
        rest.length * (12 + 2 * seqWidth side + 2 * nnfLen (wrapAllBinders (b :: rest) body) +
          max (binderId b) (maxBinderId rest)) +
        (12 + 2 * seqWidth side + 2 * nnfLen (wrapAllBinders (b :: rest) body) +
          max (binderId b) (maxBinderId rest)) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hstep' : allOneCost b (wrapAllBinders rest body) side ≤
        12 + 2 * seqWidth side + 2 * nnfLen (wrapAllBinders (b :: rest) body) +
          max (binderId b) (maxBinderId rest) := by
      have : wrapOneAll b (wrapAllBinders rest body) = wrapAllBinders (b :: rest) body := rfl
      rw [← this]
      omega
    omega

/-- Certified single-step self-witness existential introduction:
    from `CertRW (body :: side)`, derive `CertRW (wrapOneEx b body :: side)` using witness `b` itself. -/
def certExOneSelfIntro {side : List NNFForm} (b : WitnessBinder) (body : NNFForm)
    (hns : noShadowingNNF [] [] (wrapOneEx b body) = true)
    (hside : noShadowSeq side)
    (p : CertRW (body :: side)) : CertRW (wrapOneEx b body :: side) :=
  match b with
  | .num x =>
      let p' : CertRW (substNNF x (.var x) body :: side) := certCast (by rw [substNNF_self]) p
      certExNumIntro x (.var x) body hns hside (freeForTermNNF_self x body) p'
  | .set X =>
      let p' : CertRW (substSetNNF X X body :: side) := certCast (by rw [substSetNNF_self]) p
      certExSetIntro X X body hns hside (freeForSetNNF_self X body) p'

theorem certExOneSelfIntro_rwLen {side : List NNFForm} (b : WitnessBinder) (body : NNFForm)
    (hns : noShadowingNNF [] [] (wrapOneEx b body) = true)
    (hside : noShadowSeq side) (p : CertRW (body :: side)) :
    rwLen (certExOneSelfIntro b body hns hside p).1 =
      rwLen p.1 + (8 + seqWidth side + groupWidth [nnfLen (wrapOneEx b body), binderId b + 2] +
        seqWidth (wrapOneEx b body :: side)) := by
  cases b with
  | num x =>
    simp only [certExOneSelfIntro, certExNumIntro_rwLen, certCast_rwLen, termLen, binderId, wrapOneEx]
  | set X =>
    simp only [certExOneSelfIntro, certExSetIntro_rwLen, certCast_rwLen, binderId, wrapOneEx]

/-- **General `k`-Field Existential Witness Projection (`certProjectExistentialFirst`):**
    Given ANY shadowing-free proof of an existential block over `w1 :: rest`:
      `p : CertRW [wrapExBinders (w1 :: rest) (.and A1 Rest)]`
    where none of the projected binders `rest` occur free in `A1` (`allFreshForForm rest A1`),
    computably derives a `checkDomain`-certified proof of the first quantified witness field:
      `CertRW [wrapOneEx w1 A1]`! -/
def certProjectExistentialFirst (w1 : WitnessBinder) (rest : List WitnessBinder)
    (A1 Rest : NNFForm)
    (hnsAll : noShadowingNNF [] [] (wrapExBinders (w1 :: rest) (.and A1 Rest)) = true)
    (hnsFirst : noShadowingNNF [] [] (wrapOneEx w1 A1) = true)
    (hfresh : allFreshForForm rest A1)
    (p : CertRW [wrapExBinders (w1 :: rest) (.and A1 Rest)]) :
    CertRW [wrapOneEx w1 A1] :=
  have hnsBody : noShadowingNNF [] [] (.and A1 Rest) = true :=
    noShadowing_wrapExBinders_body hnsAll
  have hnsA1 : noShadowingNNF [] [] A1 = true := by
    simp only [noShadowingNNF, Bool.and_eq_true] at hnsBody; exact hnsBody.1
  have hnsRest : noShadowingNNF [] [] Rest = true := by
    simp only [noShadowingNNF, Bool.and_eq_true] at hnsBody; exact hnsBody.2
  have hnsOr : noShadowingNNF [] [] (.or (dualNNF A1) (dualNNF Rest)) = true := by
    simp only [noShadowingNNF, noShadowing_dual hnsA1, noShadowing_dual hnsRest, Bool.and_self]
  let tautA1 : CertRW [dualNNF A1, A1] := rwProof_alpha_tautology A1 hnsA1
  let pOr : CertRW [.or (dualNNF A1) (dualNNF Rest), A1] :=
    certOrIntroLeft (dualNNF A1) (dualNNF Rest) (noShadowing_dual hnsA1) (noShadowing_dual hnsRest)
      (noShadowSeq_singleton hnsA1) tautA1
  let pSwap1 : CertRW [A1, .or (dualNNF A1) (dualNNF Rest)] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hnsA1 hnsOr) pOr
  let pEx1 : CertRW [wrapOneEx w1 A1, .or (dualNNF A1) (dualNNF Rest)] :=
    certExOneSelfIntro w1 A1 hnsFirst (noShadowSeq_singleton hnsOr) pSwap1
  let pSwap2 : CertRW [.or (dualNNF A1) (dualNNF Rest), wrapOneEx w1 A1] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hnsOr hnsFirst) pEx1
  have hnsDualAll : noShadowingNNF [] [] (wrapAllBinders (w1 :: rest) (.or (dualNNF A1) (dualNNF Rest))) = true := by
    have hd := noShadowing_dual hnsAll
    rw [dualNNF_wrapExBinders] at hd
    exact hd
  have hfreshSide : ∀ b ∈ (w1 :: rest), ∀ q ∈ [wrapOneEx w1 A1], freshForForm b q := by
    intro b hb q hq
    simp only [List.mem_singleton] at hq
    subst hq
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact freshForForm_self_ex b A1
    · exact freshForForm_wrapOneEx (hfresh b hrest)
  let pImpRaw : CertRW [wrapAllBinders (w1 :: rest) (.or (dualNNF A1) (dualNNF Rest)), wrapOneEx w1 A1] :=
    certAllBindersIntroSide (w1 :: rest) (.or (dualNNF A1) (dualNNF Rest))
      hnsDualAll (noShadowSeq_singleton hnsFirst) hfreshSide pSwap2
  let pImp : CertRW [dualNNF (wrapExBinders (w1 :: rest) (.and A1 Rest)), wrapOneEx w1 A1] :=
    certCast (by rw [dualNNF_wrapExBinders]; rfl) pImpRaw
  certMP hnsAll hnsFirst pImp p

/-- **Exact Closed-Form `rwLen` Upper Bound for `certProjectExistentialFirst`:**
    Linear in `(rest.length + 1) * nnfLen (dualNNF (wrapExBinders ...))` plus `rwLen p.1` and
    `rwLen (rwProof_alpha_tautology A1)`! -/
theorem certProjectExistentialFirst_rwLen_le (w1 : WitnessBinder) (rest : List WitnessBinder)
    (A1 Rest : NNFForm)
    (hnsAll : noShadowingNNF [] [] (wrapExBinders (w1 :: rest) (.and A1 Rest)) = true)
    (hnsFirst : noShadowingNNF [] [] (wrapOneEx w1 A1) = true)
    (hfresh : allFreshForForm rest A1)
    (p : CertRW [wrapExBinders (w1 :: rest) (.and A1 Rest)]) :
    let F := wrapExBinders (w1 :: rest) (.and A1 Rest)
    let G := wrapOneEx w1 A1
    let hnsA1 : noShadowingNNF [] [] A1 = true := by
      have hb := noShadowing_wrapExBinders_body hnsAll
      simp only [noShadowingNNF, Bool.and_eq_true] at hb; exact hb.1
    rwLen (certProjectExistentialFirst w1 rest A1 Rest hnsAll hnsFirst hfresh p).1 ≤
      rwLen p.1 + rwLen (rwProof_alpha_tautology A1 hnsA1).1 +
      44 + 4 * nnfLen A1 + 4 * nnfLen G + 4 * nnfLen (dualNNF (.and A1 Rest)) +
      nnfLen F + binderId w1 +
      (rest.length + 1) * (16 + 2 * nnfLen G + 2 * nnfLen (dualNNF F) + maxBinderId (w1 :: rest)) := by
  intro F G hnsA1
  unfold certProjectExistentialFirst
  dsimp only
  erw [certMP_rwLen, certCast_rwLen, certAllBindersIntroSide_rwLen, certWk_rwLen,
      certExOneSelfIntro_rwLen, certWk_rwLen, certOrIntroLeft_rwLen]
  have hall := allBindersCost_le (w1 :: rest) (.or (dualNNF A1) (dualNNF Rest)) [G]
  have hdualF : wrapAllBinders (w1 :: rest) (.or (dualNNF A1) (dualNNF Rest)) = dualNNF F := by
    simpa [F, dualNNF] using (dualNNF_wrapExBinders (w1 :: rest) (.and A1 Rest)).symm
  rw [hdualF, seqWidth_one, List.length_cons] at hall
  have h16 : 12 + 2 * (2 + nnfLen G) + 2 * nnfLen (dualNNF F) + maxBinderId (w1 :: rest) =
      16 + 2 * nnfLen G + 2 * nnfLen (dualNNF F) + maxBinderId (w1 :: rest) := by omega
  rw [h16] at hall
  simp only [seqWidth_one, seqWidth_two, groupWidth_two]
  have hord : nnfLen (.or (dualNNF A1) (dualNNF Rest)) = nnfLen (dualNNF (.and A1 Rest)) := rfl
  rw [hord]
  dsimp only [F, G] at hall ⊢
  omega

/-- **Exact 8-Field Existential Witness Projection (`certProject8FieldsToFirst`):**
    Projects an 8-field existential block `[w1, w2, w3, w4, w5, w6, w7, w8]` directly to the
    first quantified witness field `w1` with `checkDomain = true`! -/
def certProject8FieldsToFirst (w1 w2 w3 w4 w5 w6 w7 w8 : WitnessBinder)
    (A1 Rest : NNFForm)
    (hnsAll : noShadowingNNF [] [] (wrapExBinders [w1, w2, w3, w4, w5, w6, w7, w8] (.and A1 Rest)) = true)
    (hnsFirst : noShadowingNNF [] [] (wrapOneEx w1 A1) = true)
    (hfresh : allFreshForForm [w2, w3, w4, w5, w6, w7, w8] A1)
    (p : CertRW [wrapExBinders [w1, w2, w3, w4, w5, w6, w7, w8] (.and A1 Rest)]) :
    CertRW [wrapOneEx w1 A1] :=
  certProjectExistentialFirst w1 [w2, w3, w4, w5, w6, w7, w8] A1 Rest hnsAll hnsFirst hfresh p

theorem certProject8FieldsToFirst_rwLen_le (w1 w2 w3 w4 w5 w6 w7 w8 : WitnessBinder)
    (A1 Rest : NNFForm)
    (hnsAll : noShadowingNNF [] [] (wrapExBinders [w1, w2, w3, w4, w5, w6, w7, w8] (.and A1 Rest)) = true)
    (hnsFirst : noShadowingNNF [] [] (wrapOneEx w1 A1) = true)
    (hfresh : allFreshForForm [w2, w3, w4, w5, w6, w7, w8] A1)
    (p : CertRW [wrapExBinders [w1, w2, w3, w4, w5, w6, w7, w8] (.and A1 Rest)]) :
    let F := wrapExBinders [w1, w2, w3, w4, w5, w6, w7, w8] (.and A1 Rest)
    let G := wrapOneEx w1 A1
    let hnsA1 : noShadowingNNF [] [] A1 = true := by
      have hb := noShadowing_wrapExBinders_body hnsAll
      simp only [noShadowingNNF, Bool.and_eq_true] at hb; exact hb.1
    rwLen (certProject8FieldsToFirst w1 w2 w3 w4 w5 w6 w7 w8 A1 Rest hnsAll hnsFirst hfresh p).1 ≤
      rwLen p.1 + rwLen (rwProof_alpha_tautology A1 hnsA1).1 +
      44 + 4 * nnfLen A1 + 4 * nnfLen G + 4 * nnfLen (dualNNF (.and A1 Rest)) +
      nnfLen F + binderId w1 +
      8 * (16 + 2 * nnfLen G + 2 * nnfLen (dualNNF F) +
        maxBinderId [w1, w2, w3, w4, w5, w6, w7, w8]) :=
  certProjectExistentialFirst_rwLen_le w1 [w2, w3, w4, w5, w6, w7, w8] A1 Rest hnsAll hnsFirst hfresh p

/-! ## Section 3: General `k`-Field & Exact 8-Field Functional Witness Lifting (`CertRW`) -/

/-- Witness instantiation specification for one existential binder (term `t` for `.num x`,
    set variable `Y` for `.set X`). -/
inductive ExWitnessSpec where
  | num (x : Nat) (t : Term)
  | set (X : Nat) (Y : Nat)
  deriving DecidableEq, Repr

def exSpecBinder : ExWitnessSpec → WitnessBinder
  | .num x _ => .num x
  | .set X _ => .set X

def exSpecTermLen : ExWitnessSpec → Nat
  | .num _ t => termLen t
  | .set _ Y => Y + 2

/-- Peel one matching existential quantifier and apply its witness substitution. -/
def peelOneEx (s : ExWitnessSpec) (f : NNFForm) : NNFForm :=
  match s, f with
  | .num x t, .ex x' body => if x == x' then substNNF x t body else f
  | .set X Y, .exSet X' body => if X == X' then substSetNNF X Y body else f
  | _, f => f

/-- Decidable admissibility check for one existential witness introduction step. -/
def allowedOneEx (s : ExWitnessSpec) (f : NNFForm) : Bool :=
  match s, f with
  | .num x t, .ex x' body => (x == x') && freeForTermNNF x t body
  | .set X Y, .exSet X' body => (X == X') && freeForSetNNF X Y body
  | _, _ => false

/-- Iterated peeling of a chain of existential witness specifications. -/
def peelExChain : List ExWitnessSpec → NNFForm → NNFForm
  | [], f => f
  | s :: rest, f => peelExChain rest (peelOneEx s f)

/-- Decidable admissibility check for an entire existential witness chain. -/
def allowedExChain : List ExWitnessSpec → NNFForm → Bool
  | [], _ => true
  | s :: rest, f => allowedOneEx s f && allowedExChain rest (peelOneEx s f)

theorem noShadowing_peelOneEx (s : ExWitnessSpec) (f : NNFForm)
    (hns : noShadowingNNF [] [] f = true) :
    noShadowingNNF [] [] (peelOneEx s f) = true := by
  cases s with
  | num x t =>
    cases f with
    | ex x' body =>
      simp only [peelOneEx]
      split
      · rw [noShadowingNNF_substNNF]; exact noShadowing_of_ex hns
      · exact hns
    | _ => exact hns
  | set X Y =>
    cases f with
    | exSet X' body =>
      simp only [peelOneEx]
      split
      · rw [noShadowingNNF_substSetNNF]; exact noShadowing_of_exSet hns
      · exact hns
    | _ => exact hns

theorem noShadowing_peelExChain (specs : List ExWitnessSpec) (f : NNFForm)
    (hns : noShadowingNNF [] [] f = true) :
    noShadowingNNF [] [] (peelExChain specs f) = true := by
  induction specs generalizing f with
  | nil => exact hns
  | cons s rest ih =>
    exact ih (peelOneEx s f) (noShadowing_peelOneEx s f hns)

/-- Exact single-step existential introduction cost. -/
def exOneCost (s : ExWitnessSpec) (f : NNFForm) (side : List NNFForm) : Nat :=
  8 + seqWidth side + groupWidth [nnfLen f, exSpecTermLen s] + seqWidth (f :: side)

/-- Exact chain cost for `certIntroExChain`. -/
def exChainCost : List ExWitnessSpec → NNFForm → List NNFForm → Nat
  | [], _, _ => 0
  | s :: rest, f, side => exChainCost rest (peelOneEx s f) side + exOneCost s f side

/-- Certified single-step existential introduction driven by `ExWitnessSpec` (pure term mode). -/
def certIntroExOne {side : List NNFForm} (s : ExWitnessSpec) (f : NNFForm)
    (hns : noShadowingNNF [] [] f = true)
    (hside : noShadowSeq side)
    (hok : allowedOneEx s f = true)
    (p : CertRW (peelOneEx s f :: side)) : CertRW (f :: side) :=
  match s, f, hns, hok, p with
  | .num x t, .ex x' body, hns, hok, p =>
      if heq : x = x' then
        have hfree : freeForTermNNF x t body = true := by
          simp only [allowedOneEx, Bool.and_eq_true] at hok; exact hok.2
        have hpeel : peelOneEx (.num x t) (.ex x' body) = substNNF x' t body := by
          subst heq; simp [peelOneEx]
        certExNumIntro x' t body hns hside (heq ▸ hfree) (certCast (by rw [hpeel]) p)
      else
        False.elim (by simp [allowedOneEx, heq] at hok)
  | .set X Y, .exSet X' body, hns, hok, p =>
      if heq : X = X' then
        have hfree : freeForSetNNF X Y body = true := by
          simp only [allowedOneEx, Bool.and_eq_true] at hok; exact hok.2
        have hpeel : peelOneEx (.set X Y) (.exSet X' body) = substSetNNF X' Y body := by
          subst heq; simp [peelOneEx]
        certExSetIntro X' Y body hns hside (heq ▸ hfree) (certCast (by rw [hpeel]) p)
      else
        False.elim (by simp [allowedOneEx, heq] at hok)
  | .num _ _, .eq _ _, _, hok, _ | .num _ _, .neq _ _, _, hok, _
  | .num _ _, .mem _ _, _, hok, _ | .num _ _, .nmem _ _, _, hok, _
  | .num _ _, .and _ _, _, hok, _ | .num _ _, .or _ _, _, hok, _
  | .num _ _, .all _ _, _, hok, _ | .num _ _, .allSet _ _, _, hok, _
  | .num _ _, .exSet _ _, _, hok, _
  | .set _ _, .eq _ _, _, hok, _ | .set _ _, .neq _ _, _, hok, _
  | .set _ _, .mem _ _, _, hok, _ | .set _ _, .nmem _ _, _, hok, _
  | .set _ _, .and _ _, _, hok, _ | .set _ _, .or _ _, _, hok, _
  | .set _ _, .all _ _, _, hok, _ | .set _ _, .ex _ _, _, hok, _
  | .set _ _, .allSet _ _, _, hok, _ =>
      False.elim (by simp [allowedOneEx] at hok)

theorem certIntroExOne_rwLen {side : List NNFForm} (s : ExWitnessSpec) (f : NNFForm)
    (hns : noShadowingNNF [] [] f = true)
    (hside : noShadowSeq side)
    (hok : allowedOneEx s f = true)
    (p : CertRW (peelOneEx s f :: side)) :
    rwLen (certIntroExOne s f hns hside hok p).1 = rwLen p.1 + exOneCost s f side := by
  cases s with
  | num x t =>
    cases f with
    | ex x' body =>
      have hx : x = x' := by
        simp only [allowedOneEx, Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1
      subst hx
      simp only [certIntroExOne, ↓reduceDIte, certExNumIntro_rwLen, certCast_rwLen,
        exOneCost, exSpecTermLen]
    | _ => simp [allowedOneEx] at hok
  | set X Y =>
    cases f with
    | exSet X' body =>
      have hX : X = X' := by
        simp only [allowedOneEx, Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1
      subst hX
      simp only [certIntroExOne, ↓reduceDIte, certExSetIntro_rwLen, certCast_rwLen,
        exOneCost, exSpecTermLen]
    | _ => simp [allowedOneEx] at hok

/-- Certified multi-step existential introduction driven by `List ExWitnessSpec`. -/
def certIntroExChain {side : List NNFForm} :
    (specs : List ExWitnessSpec) → (f : NNFForm) →
    noShadowingNNF [] [] f = true →
    noShadowSeq side →
    allowedExChain specs f = true →
    CertRW (peelExChain specs f :: side) →
    CertRW (f :: side)
  | [], _, _, _, _, p => p
  | s :: rest, f, hns, hside, hok, p =>
      have hsplit : allowedOneEx s f = true ∧ allowedExChain rest (peelOneEx s f) = true := by
        simpa [allowedExChain, Bool.and_eq_true] using hok
      let pRest := certIntroExChain rest (peelOneEx s f) (noShadowing_peelOneEx s f hns)
        hside hsplit.2 p
      certIntroExOne s f hns hside hsplit.1 pRest

theorem certIntroExChain_rwLen_eq {side : List NNFForm}
    (specs : List ExWitnessSpec) (f : NNFForm)
    (hns : noShadowingNNF [] [] f = true)
    (hside : noShadowSeq side)
    (hok : allowedExChain specs f = true)
    (p : CertRW (peelExChain specs f :: side)) :
    rwLen (certIntroExChain specs f hns hside hok p).1 = rwLen p.1 + exChainCost specs f side := by
  induction specs generalizing f with
  | nil => exact (Nat.add_zero _).symm
  | cons s rest ih =>
    simp only [certIntroExChain, exChainCost]
    erw [certIntroExOne_rwLen, ih]
    exact Nat.add_assoc _ _ _

/-- **General `k`-Field Functional/Equational Witness Lifting (`certLiftFirstWitnessToKFields`):**
    Given:
    - a certified proof of the first quantified witness field `p1 : CertRW [wrapOneEx w1 Φ1]`,
    - functional/equational witness specs `restSpecs` for fields `2..k`, and
    - a certified derivation `pProj : CertRW [dualNNF Φ1, peelExChain restSpecs (wrapExBinders (restSpecs.map exSpecBinder) Matrix)]`
      proving the instantiated `k`-field matrix from `Φ1`,
    computably produces a `checkDomain`-certified proof of the full `k`-field existential sentence:
      `CertRW [wrapExBinders (w1 :: restSpecs.map exSpecBinder) Matrix]`! -/
def certLiftFirstWitnessToKFields (w1 : WitnessBinder) (restSpecs : List ExWitnessSpec)
    (Φ1 Matrix : NNFForm)
    (hnsFirst : noShadowingNNF [] [] (wrapOneEx w1 Φ1) = true)
    (hnsFull : noShadowingNNF [] [] (wrapExBinders (w1 :: restSpecs.map exSpecBinder) Matrix) = true)
    (hok : allowedExChain restSpecs (wrapExBinders (restSpecs.map exSpecBinder) Matrix) = true)
    (p1 : CertRW [wrapOneEx w1 Φ1])
    (pProj : CertRW [dualNNF Φ1, peelExChain restSpecs (wrapExBinders (restSpecs.map exSpecBinder) Matrix)]) :
    CertRW [wrapExBinders (w1 :: restSpecs.map exSpecBinder) Matrix] :=
  let tailForm := wrapExBinders (restSpecs.map exSpecBinder) Matrix
  let fullForm := wrapOneEx w1 tailForm
  have hnsTail : noShadowingNNF [] [] tailForm = true := noShadowing_wrapOneEx_body hnsFull
  have hnsΦ1 : noShadowingNNF [] [] Φ1 = true := noShadowing_wrapOneEx_body hnsFirst
  have hnsDualΦ1 : noShadowingNNF [] [] (dualNNF Φ1) = true := noShadowing_dual hnsΦ1
  have hnsPeel : noShadowingNNF [] [] (peelExChain restSpecs tailForm) = true :=
    noShadowing_peelExChain restSpecs tailForm hnsTail
  let pSwap1 : CertRW [peelExChain restSpecs tailForm, dualNNF Φ1] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hnsPeel hnsDualΦ1) pProj
  let pTail : CertRW [tailForm, dualNNF Φ1] :=
    certIntroExChain restSpecs tailForm hnsTail (noShadowSeq_singleton hnsDualΦ1) hok pSwap1
  let pFull1 : CertRW [fullForm, dualNNF Φ1] :=
    certExOneSelfIntro w1 tailForm hnsFull (noShadowSeq_singleton hnsDualΦ1) pTail
  let pSwap2 : CertRW [dualNNF Φ1, fullForm] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hnsDualΦ1 hnsFull) pFull1
  have hnsAllDual : noShadowingNNF [] [] (wrapOneAll w1 (dualNNF Φ1)) = true := by
    have hd := noShadowing_dual hnsFirst
    rw [dualNNF_wrapOneEx] at hd
    exact hd
  have hfreshFull : ∀ q ∈ [fullForm], freshForForm w1 q := by
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact freshForForm_self_ex w1 tailForm
  let pImpRaw : CertRW [wrapOneAll w1 (dualNNF Φ1), fullForm] :=
    certAllOneIntroSide w1 (dualNNF Φ1) hnsAllDual (noShadowSeq_singleton hnsFull) hfreshFull pSwap2
  let pImp : CertRW [dualNNF (wrapOneEx w1 Φ1), fullForm] :=
    certCast (by rw [dualNNF_wrapOneEx]) pImpRaw
  certMP hnsFirst hnsFull pImp p1

/-- **Exact `rwLen` Identity for `certLiftFirstWitnessToKFields`!** -/
theorem certLiftFirstWitnessToKFields_rwLen_eq (w1 : WitnessBinder) (restSpecs : List ExWitnessSpec)
    (Φ1 Matrix : NNFForm)
    (hnsFirst : noShadowingNNF [] [] (wrapOneEx w1 Φ1) = true)
    (hnsFull : noShadowingNNF [] [] (wrapExBinders (w1 :: restSpecs.map exSpecBinder) Matrix) = true)
    (hok : allowedExChain restSpecs (wrapExBinders (restSpecs.map exSpecBinder) Matrix) = true)
    (p1 : CertRW [wrapOneEx w1 Φ1])
    (pProj : CertRW [dualNNF Φ1, peelExChain restSpecs (wrapExBinders (restSpecs.map exSpecBinder) Matrix)]) :
    let tailForm := wrapExBinders (restSpecs.map exSpecBinder) Matrix
    let fullForm := wrapOneEx w1 tailForm
    rwLen (certLiftFirstWitnessToKFields w1 restSpecs Φ1 Matrix hnsFirst hnsFull hok p1 pProj).1 =
      rwLen p1.1 + rwLen pProj.1 +
      exChainCost restSpecs tailForm [dualNNF Φ1] +
      allOneCost w1 (dualNNF Φ1) [fullForm] +
      (20 + nnfLen (wrapOneEx w1 Φ1) + 2 * nnfLen fullForm +
        seqWidth [dualNNF Φ1] + groupWidth [nnfLen fullForm, binderId w1 + 2] +
        seqWidth [fullForm, dualNNF Φ1]) := by
  intro tailForm fullForm
  unfold certLiftFirstWitnessToKFields
  dsimp only
  erw [certMP_rwLen, certCast_rwLen, certAllOneIntroSide_rwLen, certWk_rwLen,
      certExOneSelfIntro_rwLen, certIntroExChain_rwLen_eq, certWk_rwLen]
  have hfj : nnfLen (wrapExBinders (w1 :: restSpecs.map exSpecBinder) Matrix) = nnfLen fullForm := rfl
  rw [hfj]
  dsimp only [tailForm, fullForm]
  omega

/-- **Exact 8-Field Functional/Equational Lifting (`certLiftFirstWitnessTo8Fields`):**
    Lifts a certified proof of the first quantified witness field `w1` plus 7 functional
    witness specs `[s2, s3, s4, s5, s6, s7, s8]` directly to the full 8-field existential
    block `[w1, w2, w3, w4, w5, w6, w7, w8]` with `checkDomain = true`! -/
def certLiftFirstWitnessTo8Fields (w1 : WitnessBinder)
    (s2 s3 s4 s5 s6 s7 s8 : ExWitnessSpec) (Φ1 Matrix : NNFForm)
    (hnsFirst : noShadowingNNF [] [] (wrapOneEx w1 Φ1) = true)
    (hnsFull : noShadowingNNF [] [] (wrapExBinders (w1 :: [s2, s3, s4, s5, s6, s7, s8].map exSpecBinder) Matrix) = true)
    (hok : allowedExChain [s2, s3, s4, s5, s6, s7, s8]
      (wrapExBinders ([s2, s3, s4, s5, s6, s7, s8].map exSpecBinder) Matrix) = true)
    (p1 : CertRW [wrapOneEx w1 Φ1])
    (pProj : CertRW [dualNNF Φ1,
      peelExChain [s2, s3, s4, s5, s6, s7, s8]
        (wrapExBinders ([s2, s3, s4, s5, s6, s7, s8].map exSpecBinder) Matrix)]) :
    CertRW [wrapExBinders (w1 :: [s2, s3, s4, s5, s6, s7, s8].map exSpecBinder) Matrix] :=
  certLiftFirstWitnessToKFields w1 [s2, s3, s4, s5, s6, s7, s8] Φ1 Matrix hnsFirst hnsFull hok p1 pProj

theorem certLiftFirstWitnessTo8Fields_rwLen_eq (w1 : WitnessBinder)
    (s2 s3 s4 s5 s6 s7 s8 : ExWitnessSpec) (Φ1 Matrix : NNFForm)
    (hnsFirst : noShadowingNNF [] [] (wrapOneEx w1 Φ1) = true)
    (hnsFull : noShadowingNNF [] [] (wrapExBinders (w1 :: [s2, s3, s4, s5, s6, s7, s8].map exSpecBinder) Matrix) = true)
    (hok : allowedExChain [s2, s3, s4, s5, s6, s7, s8]
      (wrapExBinders ([s2, s3, s4, s5, s6, s7, s8].map exSpecBinder) Matrix) = true)
    (p1 : CertRW [wrapOneEx w1 Φ1])
    (pProj : CertRW [dualNNF Φ1,
      peelExChain [s2, s3, s4, s5, s6, s7, s8]
        (wrapExBinders ([s2, s3, s4, s5, s6, s7, s8].map exSpecBinder) Matrix)]) :
    let specs := [s2, s3, s4, s5, s6, s7, s8]
    let tailForm := wrapExBinders (specs.map exSpecBinder) Matrix
    let fullForm := wrapOneEx w1 tailForm
    rwLen (certLiftFirstWitnessTo8Fields w1 s2 s3 s4 s5 s6 s7 s8 Φ1 Matrix hnsFirst hnsFull hok p1 pProj).1 =
      rwLen p1.1 + rwLen pProj.1 +
      exChainCost specs tailForm [dualNNF Φ1] +
      allOneCost w1 (dualNNF Φ1) [fullForm] +
      (20 + nnfLen (wrapOneEx w1 Φ1) + 2 * nnfLen fullForm +
        seqWidth [dualNNF Φ1] + groupWidth [nnfLen fullForm, binderId w1 + 2] +
        seqWidth [fullForm, dualNNF Φ1]) :=
  certLiftFirstWitnessToKFields_rwLen_eq w1 [s2, s3, s4, s5, s6, s7, s8] Φ1 Matrix hnsFirst hnsFull hok p1 pProj

/-! ## Section 4: Exact `P2.second` (`n3178`) 8-Field Tree & `scopeAlphaNormNNF` Bridges -/

/-- Exact balanced 8-field conjunction tree matching `Tree3GramPhase16P2.second` (`n3178`):
    `((f1 ∧ f2) ∧ (f3 ∧ f4)) ∧ ((f5 ∧ f6) ∧ (f7 ∧ f8))`
    where in `Tree3GramPhase16P2`:
    - `f1 = n1748` (first quantified witness field),
    - `f2..f8 = [n18, n1816, n1985, n2005, n2215, n2486, n3175]` (7 projected fields). -/
def p2SecondTree8 (f1 f2 f3 f4 f5 f6 f7 f8 : NNFForm) : NNFForm :=
  .and (.and (.and f1 f2) (.and f3 f4)) (.and (.and f5 f6) (.and f7 f8))

theorem p2SecondTree8_noShadowing {f1 f2 f3 f4 f5 f6 f7 f8 : NNFForm}
    (h1 : noShadowingNNF [] [] f1 = true) (h2 : noShadowingNNF [] [] f2 = true)
    (h3 : noShadowingNNF [] [] f3 = true) (h4 : noShadowingNNF [] [] f4 = true)
    (h5 : noShadowingNNF [] [] f5 = true) (h6 : noShadowingNNF [] [] f6 = true)
    (h7 : noShadowingNNF [] [] f7 = true) (h8 : noShadowingNNF [] [] f8 = true) :
    noShadowingNNF [] [] (p2SecondTree8 f1 f2 f3 f4 f5 f6 f7 f8) = true := by
  simp [p2SecondTree8, noShadowingNNF, h1, h2, h3, h4, h5, h6, h7, h8]

/-- **Exact `P2.second` 8-Field Tree Projection (`certP2SecondProjectToFirst`):**
    Projects ANY `CertRW [p2SecondTree8 f1..f8]` directly to the first quantified witness
    field `CertRW [f1]` in 3 certified `certAndElimLeft` steps! -/
def certP2SecondProjectToFirst {f1 f2 f3 f4 f5 f6 f7 f8 : NNFForm}
    (h1 : noShadowingNNF [] [] f1 = true) (h2 : noShadowingNNF [] [] f2 = true)
    (h3 : noShadowingNNF [] [] f3 = true) (h4 : noShadowingNNF [] [] f4 = true)
    (h5 : noShadowingNNF [] [] f5 = true) (h6 : noShadowingNNF [] [] f6 = true)
    (h7 : noShadowingNNF [] [] f7 = true) (h8 : noShadowingNNF [] [] f8 = true)
    (p : CertRW [p2SecondTree8 f1 f2 f3 f4 f5 f6 f7 f8]) : CertRW [f1] :=
  have h12 : noShadowingNNF [] [] (.and f1 f2) = true := by simp [noShadowingNNF, h1, h2]
  have h34 : noShadowingNNF [] [] (.and f3 f4) = true := by simp [noShadowingNNF, h3, h4]
  have h56 : noShadowingNNF [] [] (.and f5 f6) = true := by simp [noShadowingNNF, h5, h6]
  have h78 : noShadowingNNF [] [] (.and f7 f8) = true := by simp [noShadowingNNF, h7, h8]
  have hL  : noShadowingNNF [] [] (.and (.and f1 f2) (.and f3 f4)) = true := by
    simp [noShadowingNNF, h1, h2, h3, h4]
  have hR  : noShadowingNNF [] [] (.and (.and f5 f6) (.and f7 f8)) = true := by
    simp [noShadowingNNF, h5, h6, h7, h8]
  let pL  : CertRW [.and (.and f1 f2) (.and f3 f4)] := certAndElimLeft hL hR p
  let p12 : CertRW [.and f1 f2] := certAndElimLeft h12 h34 pL
  certAndElimLeft h1 h2 p12

/-- **Exact Closed-Form `rwLen` Identity for `certP2SecondProjectToFirst`:**
    Decomposes the 3-step `P2.second` projection cost into `rwLen p.1` plus exact
    tautology and linear formula-size terms. -/
theorem certP2SecondProjectToFirst_rwLen_eq {f1 f2 f3 f4 f5 f6 f7 f8 : NNFForm}
    (h1 : noShadowingNNF [] [] f1 = true) (h2 : noShadowingNNF [] [] f2 = true)
    (h3 : noShadowingNNF [] [] f3 = true) (h4 : noShadowingNNF [] [] f4 = true)
    (h5 : noShadowingNNF [] [] f5 = true) (h6 : noShadowingNNF [] [] f6 = true)
    (h7 : noShadowingNNF [] [] f7 = true) (h8 : noShadowingNNF [] [] f8 = true)
    (p : CertRW [p2SecondTree8 f1 f2 f3 f4 f5 f6 f7 f8]) :
    rwLen (certP2SecondProjectToFirst h1 h2 h3 h4 h5 h6 h7 h8 p).1 =
      rwLen p.1 +
      rwLen (rwProof_alpha_tautology f1 h1).1 +
      rwLen (rwProof_alpha_tautology (.and f1 f2) (by simp [noShadowingNNF, h1, h2])).1 +
      rwLen (rwProof_alpha_tautology (.and (.and f1 f2) (.and f3 f4)) (by simp [noShadowingNNF, h1, h2, h3, h4])).1 +
      72 + 4 * nnfLen f1 +
      5 * nnfLen (.and f1 f2) +
      5 * nnfLen (.and (.and f1 f2) (.and f3 f4)) +
      nnfLen (p2SecondTree8 f1 f2 f3 f4 f5 f6 f7 f8) +
      2 * nnfLen (.or (dualNNF f1) (dualNNF f2)) +
      2 * nnfLen (.or (dualNNF (.and f1 f2)) (dualNNF (.and f3 f4))) +
      2 * nnfLen (.or (dualNNF (.and (.and f1 f2) (.and f3 f4)))
                      (dualNNF (.and (.and f5 f6) (.and f7 f8)))) := by
  unfold certP2SecondProjectToFirst
  dsimp only
  simp only [certAndElimLeft_rwLen, p2SecondTree8]
  omega

/-- **Exact `P2.second` 8-Field Tree Assembly from First Field + 7 Target-Calculus Projections
    (`certP2SecondAssembleFromFirstAndSeven`):**
    Given a certified proof `p1 : CertRW [f1]` of the first quantified witness field AND
    7 certified target-calculus projections `q2..q8 : CertRW [dualNNF f1, f_i]`, assembles
    the complete 8-field `P2.second` tree `CertRW [p2SecondTree8 f1..f8]`! -/
def certP2SecondAssembleFromFirstAndSeven {f1 f2 f3 f4 f5 f6 f7 f8 : NNFForm}
    (h1 : noShadowingNNF [] [] f1 = true) (h2 : noShadowingNNF [] [] f2 = true)
    (h3 : noShadowingNNF [] [] f3 = true) (h4 : noShadowingNNF [] [] f4 = true)
    (h5 : noShadowingNNF [] [] f5 = true) (h6 : noShadowingNNF [] [] f6 = true)
    (h7 : noShadowingNNF [] [] f7 = true) (h8 : noShadowingNNF [] [] f8 = true)
    (p1 : CertRW [f1])
    (q2 : CertRW [dualNNF f1, f2]) (q3 : CertRW [dualNNF f1, f3])
    (q4 : CertRW [dualNNF f1, f4]) (q5 : CertRW [dualNNF f1, f5])
    (q6 : CertRW [dualNNF f1, f6]) (q7 : CertRW [dualNNF f1, f7])
    (q8 : CertRW [dualNNF f1, f8]) :
    CertRW [p2SecondTree8 f1 f2 f3 f4 f5 f6 f7 f8] :=
  have h12 : noShadowingNNF [] [] (.and f1 f2) = true := by simp [noShadowingNNF, h1, h2]
  have h34 : noShadowingNNF [] [] (.and f3 f4) = true := by simp [noShadowingNNF, h3, h4]
  have h56 : noShadowingNNF [] [] (.and f5 f6) = true := by simp [noShadowingNNF, h5, h6]
  have h78 : noShadowingNNF [] [] (.and f7 f8) = true := by simp [noShadowingNNF, h7, h8]
  have hL  : noShadowingNNF [] [] (.and (.and f1 f2) (.and f3 f4)) = true := by
    simp [noShadowingNNF, h1, h2, h3, h4]
  have hR  : noShadowingNNF [] [] (.and (.and f5 f6) (.and f7 f8)) = true := by
    simp [noShadowingNNF, h5, h6, h7, h8]
  let p2 := certMP h1 h2 q2 p1
  let p3 := certMP h1 h3 q3 p1
  let p4 := certMP h1 h4 q4 p1
  let p5 := certMP h1 h5 q5 p1
  let p6 := certMP h1 h6 q6 p1
  let p7 := certMP h1 h7 q7 p1
  let p8 := certMP h1 h8 q8 p1
  let p12 := certAndIntro h1 h2 noShadowSeq_nil p1 p2
  let p34 := certAndIntro h3 h4 noShadowSeq_nil p3 p4
  let p56 := certAndIntro h5 h6 noShadowSeq_nil p5 p6
  let p78 := certAndIntro h7 h8 noShadowSeq_nil p7 p8
  let pL  := certAndIntro h12 h34 noShadowSeq_nil p12 p34
  let pR  := certAndIntro h56 h78 noShadowSeq_nil p56 p78
  certAndIntro hL hR noShadowSeq_nil pL pR

/-- **Exact Closed-Form `rwLen` Identity for `certP2SecondAssembleFromFirstAndSeven`:**
    Shows `p1` is reused `8` times (once directly + once per projection cut `q2..q8`) plus
    exact linear tree-assembly overhead! -/
theorem certP2SecondAssembleFromFirstAndSeven_rwLen_eq {f1 f2 f3 f4 f5 f6 f7 f8 : NNFForm}
    (h1 : noShadowingNNF [] [] f1 = true) (h2 : noShadowingNNF [] [] f2 = true)
    (h3 : noShadowingNNF [] [] f3 = true) (h4 : noShadowingNNF [] [] f4 = true)
    (h5 : noShadowingNNF [] [] f5 = true) (h6 : noShadowingNNF [] [] f6 = true)
    (h7 : noShadowingNNF [] [] f7 = true) (h8 : noShadowingNNF [] [] f8 = true)
    (p1 : CertRW [f1])
    (q2 : CertRW [dualNNF f1, f2]) (q3 : CertRW [dualNNF f1, f3])
    (q4 : CertRW [dualNNF f1, f4]) (q5 : CertRW [dualNNF f1, f5])
    (q6 : CertRW [dualNNF f1, f6]) (q7 : CertRW [dualNNF f1, f7])
    (q8 : CertRW [dualNNF f1, f8]) :
    rwLen (certP2SecondAssembleFromFirstAndSeven h1 h2 h3 h4 h5 h6 h7 h8 p1 q2 q3 q4 q5 q6 q7 q8).1 =
      8 * rwLen p1.1 +
      (rwLen q2.1 + rwLen q3.1 + rwLen q4.1 + rwLen q5.1 + rwLen q6.1 + rwLen q7.1 + rwLen q8.1) +
      168 + 7 * nnfLen f1 +
      2 * (nnfLen f2 + nnfLen f3 + nnfLen f4 + nnfLen f5 + nnfLen f6 + nnfLen f7 + nnfLen f8) +
      2 * (nnfLen (.and f1 f2) + nnfLen (.and f3 f4) + nnfLen (.and f5 f6) + nnfLen (.and f7 f8)) +
      2 * (nnfLen (.and (.and f1 f2) (.and f3 f4)) + nnfLen (.and (.and f5 f6) (.and f7 f8))) +
      2 * nnfLen (p2SecondTree8 f1 f2 f3 f4 f5 f6 f7 f8) := by
  unfold certP2SecondAssembleFromFirstAndSeven
  dsimp only
  simp only [certAndIntro_rwLen, certMP_rwLen, seqWidth_nil, seqWidth_one, p2SecondTree8]
  omega

/-- **Zero-Shadowing `scopeAlphaNormNNF` Bridge for 8-Field Witness Projection:**
    Given ANY proof in `scopeAlphaNormNNF` coordinates of the 8-field existential block,
    pulls back to raw coordinates via `transfer_from_scope_single_cut`, projects to `w1`
    via `certProject8FieldsToFirst`, and re-normalizes into `scopeAlphaNormNNF` via `scopeBridgeTo`! -/
def certProject8FieldsScopeNorm (w1 w2 w3 w4 w5 w6 w7 w8 : WitnessBinder)
    (A1 Rest : NNFForm)
    (hnsAll : noShadowingNNF [] [] (wrapExBinders [w1, w2, w3, w4, w5, w6, w7, w8] (.and A1 Rest)) = true)
    (hnsFirst : noShadowingNNF [] [] (wrapOneEx w1 A1) = true)
    (hfresh : allFreshForForm [w2, w3, w4, w5, w6, w7, w8] A1)
    (pScope : CertRW [scopeAlphaNormNNF (wrapExBinders [w1, w2, w3, w4, w5, w6, w7, w8] (.and A1 Rest))]) :
    CertRW [scopeAlphaNormNNF (wrapOneEx w1 A1)] :=
  let pRaw := transfer_from_scope_single_cut _ hnsAll pScope.1 pScope.2
  let pFirst := certProject8FieldsToFirst w1 w2 w3 w4 w5 w6 w7 w8 A1 Rest hnsAll hnsFirst hfresh pRaw
  let bTo := scopeBridgeTo (wrapOneEx w1 A1) hnsFirst
  certMP hnsFirst (scopeAlphaNormNNF_noShadowing (wrapOneEx w1 A1)) bTo pFirst

/-- **Zero-Shadowing `scopeAlphaNormNNF` Bridge for 8-Field Functional Lifting:**
    Lifts a `scopeAlphaNormNNF`-normalized proof of the first witness field `w1` into the
    `scopeAlphaNormNNF`-normalized 8-field existential block with `checkDomain = true`! -/
def certLiftFirstTo8FieldsScopeNorm (w1 : WitnessBinder)
    (s2 s3 s4 s5 s6 s7 s8 : ExWitnessSpec) (Φ1 Matrix : NNFForm)
    (hnsFirst : noShadowingNNF [] [] (wrapOneEx w1 Φ1) = true)
    (hnsFull : noShadowingNNF [] [] (wrapExBinders (w1 :: [s2, s3, s4, s5, s6, s7, s8].map exSpecBinder) Matrix) = true)
    (hok : allowedExChain [s2, s3, s4, s5, s6, s7, s8]
      (wrapExBinders ([s2, s3, s4, s5, s6, s7, s8].map exSpecBinder) Matrix) = true)
    (p1Scope : CertRW [scopeAlphaNormNNF (wrapOneEx w1 Φ1)])
    (pProj : CertRW [dualNNF Φ1,
      peelExChain [s2, s3, s4, s5, s6, s7, s8]
        (wrapExBinders ([s2, s3, s4, s5, s6, s7, s8].map exSpecBinder) Matrix)]) :
    CertRW [scopeAlphaNormNNF (wrapExBinders (w1 :: [s2, s3, s4, s5, s6, s7, s8].map exSpecBinder) Matrix)] :=
  let fullForm := wrapExBinders (w1 :: [s2, s3, s4, s5, s6, s7, s8].map exSpecBinder) Matrix
  let p1Raw := transfer_from_scope_single_cut _ hnsFirst p1Scope.1 p1Scope.2
  let pFullRaw := certLiftFirstWitnessTo8Fields w1 s2 s3 s4 s5 s6 s7 s8 Φ1 Matrix
    hnsFirst hnsFull hok p1Raw pProj
  let bTo := scopeBridgeTo fullForm hnsFull
  certMP hnsFull (scopeAlphaNormNNF_noShadowing fullForm) bTo pFullRaw

/-! ## Section 5: Live Concrete 8-Field Benchmarks (`checkDomain = true`, `rwLen < 2^24`) -/

/-! ### Benchmark A: 8-Field Numeric Existential Witness Block (`[10..17]`) -/

def bench8NumBinders : List WitnessBinder :=
  [.num 10, .num 11, .num 12, .num 13, .num 14, .num 15, .num 16, .num 17]

/-- First-field predicate `A₁(w₁)` depending ONLY on `w₁ = 10`. -/
def bench8NumA1 : NNFForm := .eq (.var 10) (.var 10)

/-- Functional projection terms determining `w₂..w₈` from `w₁ = 10`. -/
def bench8NumSpecs : List ExWitnessSpec :=
  [.num 11 (.var 10),
   .num 12 (.succ (.var 10)),
   .num 13 (.add (.var 10) .zero),
   .num 14 (.add (.var 10) (.var 10)),
   .num 15 (.mul (.var 10) (.succ .zero)),
   .num 16 (.succ (.succ (.var 10))),
   .num 17 (.mul (.var 10) (.var 10))]

/-- Remaining 7 equational projection clauses linking `w₂..w₈` directly to `w₁ = 10`. -/
def bench8NumRest : NNFForm :=
  .and (.and (.and (.eq (.var 11) (.var 10)) (.eq (.var 12) (.succ (.var 10))))
             (.and (.eq (.var 13) (.add (.var 10) .zero)) (.eq (.var 14) (.add (.var 10) (.var 10)))))
       (.and (.and (.eq (.var 15) (.mul (.var 10) (.succ .zero))) (.eq (.var 16) (.succ (.succ (.var 10)))))
             (.eq (.var 17) (.mul (.var 10) (.var 10))))

def bench8NumMatrix : NNFForm := .and bench8NumA1 bench8NumRest
def bench8NumFormula : NNFForm := wrapExBinders bench8NumBinders bench8NumMatrix
def bench8NumFirstFormula : NNFForm := wrapOneEx (.num 10) bench8NumA1

theorem bench8Num_noShadow :
    noShadowingNNF [] [] bench8NumFormula = true ∧
    noShadowingNNF [] [] bench8NumFirstFormula = true ∧
    allowedExChain bench8NumSpecs
      (wrapExBinders (bench8NumSpecs.map exSpecBinder) bench8NumMatrix) = true :=
  ⟨rfl, rfl, rfl⟩

/-- Certified proof of the first quantified witness field `∃v10, v10 = v10`. -/
def bench8Num_firstProof : CertRW [bench8NumFirstFormula] :=
  certExOneSelfIntro (.num 10) bench8NumA1 bench8Num_noShadow.2.1 noShadowSeq_nil
    (certEqRefl (.var 10))

/-- Certified proof of the 7 projected fields from `A₁(w₁)` at the functional witnesses `bench8NumSpecs`. -/
def bench8Num_projStep :
    CertRW [dualNNF bench8NumA1,
      peelExChain bench8NumSpecs (wrapExBinders (bench8NumSpecs.map exSpecBinder) bench8NumMatrix)] :=
  let r1  := certEqRefl (.var 10)
  let r2  := certEqRefl (.var 10)
  let r3  := certEqRefl (.succ (.var 10))
  let r4  := certEqRefl (.add (.var 10) .zero)
  let r5  := certEqRefl (.add (.var 10) (.var 10))
  let r6  := certEqRefl (.mul (.var 10) (.succ .zero))
  let r7  := certEqRefl (.succ (.succ (.var 10)))
  let r8  := certEqRefl (.mul (.var 10) (.var 10))
  let p23 := certAndIntro rfl rfl noShadowSeq_nil r2 r3
  let p45 := certAndIntro rfl rfl noShadowSeq_nil r4 r5
  let p67 := certAndIntro rfl rfl noShadowSeq_nil r6 r7
  let p25 := certAndIntro rfl rfl noShadowSeq_nil p23 p45
  let p68 := certAndIntro rfl rfl noShadowSeq_nil p67 r8
  let pRest := certAndIntro rfl rfl noShadowSeq_nil p25 p68
  let pMat := certAndIntro rfl rfl noShadowSeq_nil r1 pRest
  certWk (fun f hf => by simp at hf ⊢; exact Or.inr hf)
    (noShadowSeq_pair rfl rfl) (certCast rfl pMat)

/-- Live certified lift from `w1` to all 8 fields `[10..17]`. -/
def bench8Num_liftedProof : CertRW [bench8NumFormula] :=
  certLiftFirstWitnessTo8Fields (.num 10)
    (.num 11 (.var 10))
    (.num 12 (.succ (.var 10)))
    (.num 13 (.add (.var 10) .zero))
    (.num 14 (.add (.var 10) (.var 10)))
    (.num 15 (.mul (.var 10) (.succ .zero)))
    (.num 16 (.succ (.succ (.var 10))))
    (.num 17 (.mul (.var 10) (.var 10)))
    bench8NumA1 bench8NumMatrix
    bench8Num_noShadow.2.1 bench8Num_noShadow.1 bench8Num_noShadow.2.2
    bench8Num_firstProof bench8Num_projStep

/-- Live certified projection from all 8 fields `[10..17]` back to `w1`. -/
def bench8Num_projectedProof : CertRW [bench8NumFirstFormula] :=
  certProject8FieldsToFirst (.num 10) (.num 11) (.num 12) (.num 13)
    (.num 14) (.num 15) (.num 16) (.num 17)
    bench8NumA1 bench8NumRest
    bench8Num_noShadow.1 bench8Num_noShadow.2.1
    (by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [freshForForm, bench8NumA1, freeVarsNNF, termVars])
    bench8Num_liftedProof

/-- Live `scopeAlphaNormNNF` normalized 8-field lifted proof. -/
def bench8Num_scopeNormProof : CertRW [scopeAlphaNormNNF bench8NumFormula] :=
  let bTo := scopeBridgeTo bench8NumFormula bench8Num_noShadow.1
  certMP bench8Num_noShadow.1 (scopeAlphaNormNNF_noShadowing bench8NumFormula) bTo bench8Num_liftedProof

/-! ### Benchmark B: 8-Field Second-Order Set Witness Block (`[23, 21, 55, 73, 74, 75, 76, 77]` = `P2.second` `n1741..n1734`) -/

def bench8SetBinders : List WitnessBinder :=
  [.set 23, .set 21, .set 55, .set 73, .set 74, .set 75, .set 76, .set 77]

/-- First-field set property on `V23`: `0 ∈ V23 ∨ 0 ∉ V23` (depends ONLY on set binder `23`). -/
def bench8SetA1 : NNFForm := .or (.mem .zero 23) (.nmem .zero 23)

/-- Projected set properties linking `V21, V55, V73..V77` to `V23`. -/
def bench8SetRest : NNFForm :=
  .and (.and (.and (.or (.mem .zero 21) (.nmem .zero 21)) (.or (.mem .zero 55) (.nmem .zero 55)))
             (.and (.or (.mem .zero 73) (.nmem .zero 73)) (.or (.mem .zero 74) (.nmem .zero 74))))
       (.and (.and (.or (.mem .zero 75) (.nmem .zero 75)) (.or (.mem .zero 76) (.nmem .zero 76)))
             (.or (.mem .zero 77) (.nmem .zero 77)))

def bench8SetMatrix : NNFForm := .and bench8SetA1 bench8SetRest
def bench8SetFormula : NNFForm := wrapExBinders bench8SetBinders bench8SetMatrix
def bench8SetFirstFormula : NNFForm := wrapOneEx (.set 23) bench8SetA1

def bench8SetSpecs : List ExWitnessSpec :=
  [.set 21 23, .set 55 23, .set 73 23, .set 74 23, .set 75 23, .set 76 23, .set 77 23]

theorem bench8Set_noShadow :
    noShadowingNNF [] [] bench8SetFormula = true ∧
    noShadowingNNF [] [] bench8SetFirstFormula = true ∧
    allowedExChain bench8SetSpecs
      (wrapExBinders (bench8SetSpecs.map exSpecBinder) bench8SetMatrix) = true :=
  ⟨rfl, rfl, rfl⟩

private def certMemEM (U : Nat) : CertRW [.or (.mem .zero U) (.nmem .zero U)] :=
  let pAx : CertRW [.mem .zero U, .nmem .zero U] :=
    ⟨.ax1 [] (.mem .zero U) rfl, noShadowSeq_pair rfl rfl⟩
  let p1 : CertRW [.or (.mem .zero U) (.nmem .zero U), .nmem .zero U] :=
    certOrIntroLeft (.mem .zero U) (.nmem .zero U) rfl rfl (noShadowSeq_singleton rfl) pAx
  let pSwap : CertRW [.nmem .zero U, .or (.mem .zero U) (.nmem .zero U)] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) p1
  let p2 : CertRW [.or (.mem .zero U) (.nmem .zero U), .or (.mem .zero U) (.nmem .zero U)] :=
    certOrIntroRight (.mem .zero U) (.nmem .zero U) rfl rfl (noShadowSeq_singleton rfl) pSwap
  certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> rfl)
    (noShadowSeq_singleton rfl) p2

def bench8Set_firstProof : CertRW [bench8SetFirstFormula] :=
  certExOneSelfIntro (.set 23) bench8SetA1 bench8Set_noShadow.2.1 noShadowSeq_nil (certMemEM 23)

def bench8Set_projStep :
    CertRW [dualNNF bench8SetA1,
      peelExChain bench8SetSpecs (wrapExBinders (bench8SetSpecs.map exSpecBinder) bench8SetMatrix)] :=
  let r := certMemEM 23
  let p2 := certAndIntro rfl rfl noShadowSeq_nil r r
  let p4 := certAndIntro rfl rfl noShadowSeq_nil p2 p2
  let p3 := certAndIntro rfl rfl noShadowSeq_nil p2 r
  let pRest := certAndIntro rfl rfl noShadowSeq_nil p4 p3
  let pMat := certAndIntro rfl rfl noShadowSeq_nil r pRest
  certWk (fun f hf => by simp at hf ⊢; exact Or.inr hf)
    (noShadowSeq_pair rfl rfl) (certCast rfl pMat)

def bench8Set_liftedProof : CertRW [bench8SetFormula] :=
  certLiftFirstWitnessTo8Fields (.set 23)
    (.set 21 23) (.set 55 23) (.set 73 23) (.set 74 23) (.set 75 23) (.set 76 23) (.set 77 23)
    bench8SetA1 bench8SetMatrix
    bench8Set_noShadow.2.1 bench8Set_noShadow.1 bench8Set_noShadow.2.2
    bench8Set_firstProof bench8Set_projStep

def bench8Set_projectedProof : CertRW [bench8SetFirstFormula] :=
  certProject8FieldsToFirst (.set 23) (.set 21) (.set 55) (.set 73)
    (.set 74) (.set 75) (.set 76) (.set 77)
    bench8SetA1 bench8SetRest
    bench8Set_noShadow.1 bench8Set_noShadow.2.1
    (by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [freshForForm, bench8SetA1, freeSetVarsNNF])
    bench8Set_liftedProof

/-! ### Benchmark C: Exact 8-Conjunct `P2.second` (`n3178`) Balanced Conjunction Tree -/

def benchP2TreeFormula : NNFForm :=
  p2SecondTree8 bench8SetFirstFormula
    (.eq (TargetCalculus.numeral 0) (TargetCalculus.numeral 0))
    (.eq (TargetCalculus.numeral 1) (TargetCalculus.numeral 1))
    (.eq (TargetCalculus.numeral 2) (TargetCalculus.numeral 2))
    (.eq (TargetCalculus.numeral 3) (TargetCalculus.numeral 3))
    (.eq (TargetCalculus.numeral 4) (TargetCalculus.numeral 4))
    (.eq (TargetCalculus.numeral 5) (TargetCalculus.numeral 5))
    (.eq (TargetCalculus.numeral 6) (TargetCalculus.numeral 6))

private def liftTrivField (k : Nat) :
    CertRW [dualNNF bench8SetFirstFormula, .eq (TargetCalculus.numeral k) (TargetCalculus.numeral k)] :=
  certWk (fun f hf => by simp at hf ⊢; exact Or.inr hf)
    (noShadowSeq_pair (noShadowing_dual bench8Set_noShadow.2.1) rfl)
    (certEqRefl (TargetCalculus.numeral k))

def benchP2Tree_assembled : CertRW [benchP2TreeFormula] :=
  certP2SecondAssembleFromFirstAndSeven
    bench8Set_noShadow.2.1 rfl rfl rfl rfl rfl rfl rfl
    bench8Set_firstProof
    (liftTrivField 0) (liftTrivField 1) (liftTrivField 2) (liftTrivField 3)
    (liftTrivField 4) (liftTrivField 5) (liftTrivField 6)

def benchP2Tree_projectedToFirst : CertRW [bench8SetFirstFormula] :=
  certP2SecondProjectToFirst
    bench8Set_noShadow.2.1 rfl rfl rfl rfl rfl rfl rfl
    benchP2Tree_assembled

/-- **Kernel-Verified Live Benchmark Theorem (`p2_witness8_live_benchmark`):**
    Certifies inside Lean 4's kernel (ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms)
    that ALL live 8-field `P2.second` proofs satisfy `checkDomain`, `noShadowingNNF = true`,
    and `rwLen < 2 ^ 24`! -/
theorem p2_witness8_live_benchmark :
    checkDomain bench8Num_liftedProof.1 ∧
    checkDomain bench8Num_projectedProof.1 ∧
    checkDomain bench8Num_scopeNormProof.1 ∧
    checkDomain bench8Set_liftedProof.1 ∧
    checkDomain bench8Set_projectedProof.1 ∧
    checkDomain benchP2Tree_assembled.1 ∧
    checkDomain benchP2Tree_projectedToFirst.1 ∧
    noShadowingNNF [] [] bench8NumFormula = true ∧
    noShadowingNNF [] [] (scopeAlphaNormNNF bench8NumFormula) = true ∧
    noShadowingNNF [] [] bench8SetFormula = true ∧
    noShadowingNNF [] [] benchP2TreeFormula = true ∧
    rwLen bench8Num_liftedProof.1 < 2 ^ 24 ∧
    rwLen bench8Num_projectedProof.1 < 2 ^ 24 ∧
    rwLen bench8Set_liftedProof.1 < 2 ^ 24 ∧
    rwLen bench8Set_projectedProof.1 < 2 ^ 24 ∧
    rwLen benchP2Tree_assembled.1 < 2 ^ 24 ∧
    rwLen benchP2Tree_projectedToFirst.1 < 2 ^ 24 := by
  have hNumLift : rwLen bench8Num_liftedProof.1 < 200000 := by
    unfold bench8Num_liftedProof
    erw [certLiftFirstWitnessTo8Fields_rwLen_eq]
    have h1 : rwLen bench8Num_firstProof.1 < 1000 := by
      unfold bench8Num_firstProof; erw [certExOneSelfIntro_rwLen]; decide
    have h2 : rwLen bench8Num_projStep.1 < 10000 := by
      unfold bench8Num_projStep; erw [certWk_rwLen, certCast_rwLen]
      simp only [certAndIntro_rwLen]; decide
    have h3 : exChainCost bench8NumSpecs
        (wrapExBinders (bench8NumSpecs.map exSpecBinder) bench8NumMatrix) [dualNNF bench8NumA1] < 50000 := by
      decide
    have h4 : allOneCost (.num 10) (dualNNF bench8NumA1) [bench8NumFormula] < 50000 := by decide
    have h5 : 20 + nnfLen bench8NumFirstFormula + 2 * nnfLen bench8NumFormula +
        seqWidth [dualNNF bench8NumA1] + groupWidth [nnfLen bench8NumFormula, binderId (.num 10) + 2] +
        seqWidth [bench8NumFormula, dualNNF bench8NumA1] < 50000 := by decide
    change rwLen bench8Num_firstProof.1 + rwLen bench8Num_projStep.1 +
      exChainCost bench8NumSpecs
        (wrapExBinders (bench8NumSpecs.map exSpecBinder) bench8NumMatrix) [dualNNF bench8NumA1] +
      allOneCost (.num 10) (dualNNF bench8NumA1) [bench8NumFormula] +
      (20 + nnfLen bench8NumFirstFormula + 2 * nnfLen bench8NumFormula +
        seqWidth [dualNNF bench8NumA1] + groupWidth [nnfLen bench8NumFormula, binderId (.num 10) + 2] +
        seqWidth [bench8NumFormula, dualNNF bench8NumA1]) < 200000
    omega
  have hNumProj : rwLen bench8Num_projectedProof.1 < 2 ^ 24 := by
    refine Nat.lt_of_le_of_lt
      (certProject8FieldsToFirst_rwLen_le (.num 10) (.num 11) (.num 12) (.num 13)
        (.num 14) (.num 15) (.num 16) (.num 17) bench8NumA1 bench8NumRest
        bench8Num_noShadow.1 bench8Num_noShadow.2.1 _ bench8Num_liftedProof) ?_
    have htaut : rwLen (rwProof_alpha_tautology bench8NumA1 rfl).1 < 1000 := by decide
    have htail :
        44 + 4 * nnfLen bench8NumA1 + 4 * nnfLen bench8NumFirstFormula +
        4 * nnfLen (dualNNF (.and bench8NumA1 bench8NumRest)) +
        nnfLen bench8NumFormula + binderId (.num 10) +
        8 * (16 + 2 * nnfLen bench8NumFirstFormula + 2 * nnfLen (dualNNF bench8NumFormula) +
          maxBinderId bench8NumBinders) < 100000 := by decide
    change rwLen bench8Num_liftedProof.1 + rwLen (rwProof_alpha_tautology bench8NumA1 rfl).1 +
        (44 + 4 * nnfLen bench8NumA1 + 4 * nnfLen bench8NumFirstFormula +
        4 * nnfLen (dualNNF (.and bench8NumA1 bench8NumRest)) +
        nnfLen bench8NumFormula + binderId (.num 10) +
        8 * (16 + 2 * nnfLen bench8NumFirstFormula + 2 * nnfLen (dualNNF bench8NumFormula) +
          maxBinderId bench8NumBinders)) < 2 ^ 24
    omega
  have hSetLift : rwLen bench8Set_liftedProof.1 < 200000 := by
    unfold bench8Set_liftedProof
    erw [certLiftFirstWitnessTo8Fields_rwLen_eq]
    have h1 : rwLen bench8Set_firstProof.1 < 2000 := by
      unfold bench8Set_firstProof; erw [certExOneSelfIntro_rwLen]; decide
    have h2 : rwLen bench8Set_projStep.1 < 20000 := by
      unfold bench8Set_projStep; erw [certWk_rwLen, certCast_rwLen]
      simp only [certAndIntro_rwLen]; decide
    have h3 : exChainCost bench8SetSpecs
        (wrapExBinders (bench8SetSpecs.map exSpecBinder) bench8SetMatrix) [dualNNF bench8SetA1] < 50000 := by
      decide
    have h4 : allOneCost (.set 23) (dualNNF bench8SetA1) [bench8SetFormula] < 50000 := by decide
    have h5 : 20 + nnfLen bench8SetFirstFormula + 2 * nnfLen bench8SetFormula +
        seqWidth [dualNNF bench8SetA1] + groupWidth [nnfLen bench8SetFormula, binderId (.set 23) + 2] +
        seqWidth [bench8SetFormula, dualNNF bench8SetA1] < 50000 := by decide
    change rwLen bench8Set_firstProof.1 + rwLen bench8Set_projStep.1 +
      exChainCost bench8SetSpecs
        (wrapExBinders (bench8SetSpecs.map exSpecBinder) bench8SetMatrix) [dualNNF bench8SetA1] +
      allOneCost (.set 23) (dualNNF bench8SetA1) [bench8SetFormula] +
      (20 + nnfLen bench8SetFirstFormula + 2 * nnfLen bench8SetFormula +
        seqWidth [dualNNF bench8SetA1] + groupWidth [nnfLen bench8SetFormula, binderId (.set 23) + 2] +
        seqWidth [bench8SetFormula, dualNNF bench8SetA1]) < 200000
    omega
  have hSetProj : rwLen bench8Set_projectedProof.1 < 2 ^ 24 := by
    refine Nat.lt_of_le_of_lt
      (certProject8FieldsToFirst_rwLen_le (.set 23) (.set 21) (.set 55) (.set 73)
        (.set 74) (.set 75) (.set 76) (.set 77) bench8SetA1 bench8SetRest
        bench8Set_noShadow.1 bench8Set_noShadow.2.1 _ bench8Set_liftedProof) ?_
    have htaut : rwLen (rwProof_alpha_tautology bench8SetA1 rfl).1 < 2000 := by decide
    have htail :
        44 + 4 * nnfLen bench8SetA1 + 4 * nnfLen bench8SetFirstFormula +
        4 * nnfLen (dualNNF (.and bench8SetA1 bench8SetRest)) +
        nnfLen bench8SetFormula + binderId (.set 23) +
        8 * (16 + 2 * nnfLen bench8SetFirstFormula + 2 * nnfLen (dualNNF bench8SetFormula) +
          maxBinderId bench8SetBinders) < 100000 := by decide
    change rwLen bench8Set_liftedProof.1 + rwLen (rwProof_alpha_tautology bench8SetA1 rfl).1 +
        (44 + 4 * nnfLen bench8SetA1 + 4 * nnfLen bench8SetFirstFormula +
        4 * nnfLen (dualNNF (.and bench8SetA1 bench8SetRest)) +
        nnfLen bench8SetFormula + binderId (.set 23) +
        8 * (16 + 2 * nnfLen bench8SetFirstFormula + 2 * nnfLen (dualNNF bench8SetFormula) +
          maxBinderId bench8SetBinders)) < 2 ^ 24
    omega
  have hTreeAsm : rwLen benchP2Tree_assembled.1 < 200000 := by
    unfold benchP2Tree_assembled
    erw [certP2SecondAssembleFromFirstAndSeven_rwLen_eq]
    have h1 : rwLen bench8Set_firstProof.1 < 2000 := by
      unfold bench8Set_firstProof; erw [certExOneSelfIntro_rwLen]; decide
    have hq : ∀ k, rwLen (liftTrivField k).1 = rwLen (certEqRefl (TargetCalculus.numeral k)).1 :=
      fun _ => certWk_rwLen _ _ _
    have hqsum :
        rwLen (liftTrivField 0).1 + rwLen (liftTrivField 1).1 + rwLen (liftTrivField 2).1 +
        rwLen (liftTrivField 3).1 + rwLen (liftTrivField 4).1 + rwLen (liftTrivField 5).1 +
        rwLen (liftTrivField 6).1 < 10000 := by
      simp only [hq]; decide
    have htail :
        168 + 7 * nnfLen bench8SetFirstFormula +
        2 * (nnfLen (.eq (TargetCalculus.numeral 0) (TargetCalculus.numeral 0)) +
             nnfLen (.eq (TargetCalculus.numeral 1) (TargetCalculus.numeral 1)) +
             nnfLen (.eq (TargetCalculus.numeral 2) (TargetCalculus.numeral 2)) +
             nnfLen (.eq (TargetCalculus.numeral 3) (TargetCalculus.numeral 3)) +
             nnfLen (.eq (TargetCalculus.numeral 4) (TargetCalculus.numeral 4)) +
             nnfLen (.eq (TargetCalculus.numeral 5) (TargetCalculus.numeral 5)) +
             nnfLen (.eq (TargetCalculus.numeral 6) (TargetCalculus.numeral 6))) +
        2 * (nnfLen (.and bench8SetFirstFormula (.eq (TargetCalculus.numeral 0) (TargetCalculus.numeral 0))) +
             nnfLen (.and (.eq (TargetCalculus.numeral 1) (TargetCalculus.numeral 1)) (.eq (TargetCalculus.numeral 2) (TargetCalculus.numeral 2))) +
             nnfLen (.and (.eq (TargetCalculus.numeral 3) (TargetCalculus.numeral 3)) (.eq (TargetCalculus.numeral 4) (TargetCalculus.numeral 4))) +
             nnfLen (.and (.eq (TargetCalculus.numeral 5) (TargetCalculus.numeral 5)) (.eq (TargetCalculus.numeral 6) (TargetCalculus.numeral 6)))) +
        2 * (nnfLen (.and (.and bench8SetFirstFormula (.eq (TargetCalculus.numeral 0) (TargetCalculus.numeral 0)))
                          (.and (.eq (TargetCalculus.numeral 1) (TargetCalculus.numeral 1)) (.eq (TargetCalculus.numeral 2) (TargetCalculus.numeral 2)))) +
             nnfLen (.and (.and (.eq (TargetCalculus.numeral 3) (TargetCalculus.numeral 3)) (.eq (TargetCalculus.numeral 4) (TargetCalculus.numeral 4)))
                          (.and (.eq (TargetCalculus.numeral 5) (TargetCalculus.numeral 5)) (.eq (TargetCalculus.numeral 6) (TargetCalculus.numeral 6))))) +
        2 * nnfLen benchP2TreeFormula < 50000 := by decide
    have htreeEq :
        nnfLen (p2SecondTree8 bench8SetFirstFormula
          (.eq (TargetCalculus.numeral 0) (TargetCalculus.numeral 0))
          (.eq (TargetCalculus.numeral 1) (TargetCalculus.numeral 1))
          (.eq (TargetCalculus.numeral 2) (TargetCalculus.numeral 2))
          (.eq (TargetCalculus.numeral 3) (TargetCalculus.numeral 3))
          (.eq (TargetCalculus.numeral 4) (TargetCalculus.numeral 4))
          (.eq (TargetCalculus.numeral 5) (TargetCalculus.numeral 5))
          (.eq (TargetCalculus.numeral 6) (TargetCalculus.numeral 6))) =
        nnfLen benchP2TreeFormula := rfl
    omega
  have hTreeProj : rwLen benchP2Tree_projectedToFirst.1 < 2 ^ 24 := by
    unfold benchP2Tree_projectedToFirst
    erw [certP2SecondProjectToFirst_rwLen_eq]
    have ht1 : rwLen (rwProof_alpha_tautology bench8SetFirstFormula bench8Set_noShadow.2.1).1 < 10000 := by
      decide
    have ht2 : rwLen (rwProof_alpha_tautology (.and bench8SetFirstFormula
        (.eq (TargetCalculus.numeral 0) (TargetCalculus.numeral 0))) (by decide)).1 < 10000 := by
      decide
    have ht3 : rwLen (rwProof_alpha_tautology (.and (.and bench8SetFirstFormula
        (.eq (TargetCalculus.numeral 0) (TargetCalculus.numeral 0)))
        (.and (.eq (TargetCalculus.numeral 1) (TargetCalculus.numeral 1))
              (.eq (TargetCalculus.numeral 2) (TargetCalculus.numeral 2)))) (by decide)).1 < 50000 := by
      decide
    have hrem :
        72 + 4 * nnfLen bench8SetFirstFormula +
        5 * nnfLen (.and bench8SetFirstFormula (.eq (TargetCalculus.numeral 0) (TargetCalculus.numeral 0))) +
        5 * nnfLen (.and (.and bench8SetFirstFormula (.eq (TargetCalculus.numeral 0) (TargetCalculus.numeral 0)))
                         (.and (.eq (TargetCalculus.numeral 1) (TargetCalculus.numeral 1)) (.eq (TargetCalculus.numeral 2) (TargetCalculus.numeral 2)))) +
        nnfLen (p2SecondTree8 bench8SetFirstFormula
          (.eq (TargetCalculus.numeral 0) (TargetCalculus.numeral 0))
          (.eq (TargetCalculus.numeral 1) (TargetCalculus.numeral 1))
          (.eq (TargetCalculus.numeral 2) (TargetCalculus.numeral 2))
          (.eq (TargetCalculus.numeral 3) (TargetCalculus.numeral 3))
          (.eq (TargetCalculus.numeral 4) (TargetCalculus.numeral 4))
          (.eq (TargetCalculus.numeral 5) (TargetCalculus.numeral 5))
          (.eq (TargetCalculus.numeral 6) (TargetCalculus.numeral 6))) +
        2 * nnfLen (.or (dualNNF bench8SetFirstFormula) (dualNNF (.eq (TargetCalculus.numeral 0) (TargetCalculus.numeral 0)))) +
        2 * nnfLen (.or (dualNNF (.and bench8SetFirstFormula (.eq (TargetCalculus.numeral 0) (TargetCalculus.numeral 0))))
                        (dualNNF (.and (.eq (TargetCalculus.numeral 1) (TargetCalculus.numeral 1)) (.eq (TargetCalculus.numeral 2) (TargetCalculus.numeral 2))))) +
        2 * nnfLen (.or (dualNNF (.and (.and bench8SetFirstFormula (.eq (TargetCalculus.numeral 0) (TargetCalculus.numeral 0)))
                                       (.and (.eq (TargetCalculus.numeral 1) (TargetCalculus.numeral 1)) (.eq (TargetCalculus.numeral 2) (TargetCalculus.numeral 2)))))
                        (dualNNF (.and (.and (.eq (TargetCalculus.numeral 3) (TargetCalculus.numeral 3)) (.eq (TargetCalculus.numeral 4) (TargetCalculus.numeral 4)))
                                       (.and (.eq (TargetCalculus.numeral 5) (TargetCalculus.numeral 5)) (.eq (TargetCalculus.numeral 6) (TargetCalculus.numeral 6)))))) < 50000 := by
      decide
    have hTreeAsm' :
        rwLen (@Subtype.val (RWProof [p2SecondTree8 bench8SetFirstFormula
          (.eq (TargetCalculus.numeral 0) (TargetCalculus.numeral 0))
          (.eq (TargetCalculus.numeral 1) (TargetCalculus.numeral 1))
          (.eq (TargetCalculus.numeral 2) (TargetCalculus.numeral 2))
          (.eq (TargetCalculus.numeral 3) (TargetCalculus.numeral 3))
          (.eq (TargetCalculus.numeral 4) (TargetCalculus.numeral 4))
          (.eq (TargetCalculus.numeral 5) (TargetCalculus.numeral 5))
          (.eq (TargetCalculus.numeral 6) (TargetCalculus.numeral 6))]) _ benchP2Tree_assembled) < 200000 :=
      hTreeAsm
    omega
  exact ⟨bench8Num_liftedProof.2, bench8Num_projectedProof.2, bench8Num_scopeNormProof.2,
   bench8Set_liftedProof.2, bench8Set_projectedProof.2,
   benchP2Tree_assembled.2, benchP2Tree_projectedToFirst.2,
   bench8Num_noShadow.1, scopeAlphaNormNNF_noShadowing bench8NumFormula,
   bench8Set_noShadow.1,
   p2SecondTree8_noShadowing bench8Set_noShadow.2.1 rfl rfl rfl rfl rfl rfl rfl,
   by omega, hNumProj, by omega, hSetProj, by omega, hTreeProj⟩

end ProtocolC.P2WitnessProjectionRW
