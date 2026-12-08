/-
  Protocol C — Agent PC-2: Exact Canonical AST of `∃ u I(u)` (`6f73d38e...`,
  12,934 ASCII chars), Lowering to Equality-Language `Form` (`22,991` ASCII
  chars), Pure-`Nat` Arithmetic Semantics `I_sat_arith`, Semantic Bridge
  `holds_exists_u_I_iff`, and End-to-End Proof-Calculus Soundness.

  Pure Lean 4 (`Init` + `ProtocolC.TargetCalculus` ONLY — ZERO Mathlib,
  ZERO `sorry`, ZERO `native_decide`).
-/
import ProtocolC.TargetCalculus

namespace ProtocolC.TargetCalculus

/-! ## 1. First-Order `<`-Language Prefix AST & Lowering (`tree3_independent_coordinates.py`) -/

inductive LtForm : Type where
  | eq  : Term → Term → LtForm
  | lt  : Term → Term → LtForm
  | neg : LtForm → LtForm
  | and : LtForm → LtForm → LtForm
  | or  : LtForm → LtForm → LtForm
  | all : Nat → LtForm → LtForm
  | ex  : Nat → LtForm → LtForm
  deriving DecidableEq, Repr

def encodeLt : LtForm → String
  | .eq t1 t2 => "=" ++ encodeTerm t1 ++ encodeTerm t2
  | .lt t1 t2 => "<" ++ encodeTerm t1 ++ encodeTerm t2
  | .neg f => "!" ++ encodeLt f
  | .and f1 f2 => "&" ++ encodeLt f1 ++ encodeLt f2
  | .or f1 f2 => "|" ++ encodeLt f1 ++ encodeLt f2
  | .all x f => "A" ++ encodeVar x ++ encodeLt f
  | .ex x f => "E" ++ encodeVar x ++ encodeLt f

def ltAsciiLen : LtForm → Nat
  | .eq t1 t2 => 1 + termLen t1 + termLen t2
  | .lt t1 t2 => 1 + termLen t1 + termLen t2
  | .neg f => 1 + ltAsciiLen f
  | .and f1 f2 => 1 + ltAsciiLen f1 + ltAsciiLen f2
  | .or f1 f2 => 1 + ltAsciiLen f1 + ltAsciiLen f2
  | .all x f => 1 + (x + 2) + ltAsciiLen f
  | .ex x f => 1 + (x + 2) + ltAsciiLen f

private theorem ltStrLen_eq : "=".length = 1 := rfl
private theorem ltStrLen_lt : "<".length = 1 := rfl
private theorem ltStrLen_neg : "!".length = 1 := rfl
private theorem ltStrLen_and : "&".length = 1 := rfl
private theorem ltStrLen_or : "|".length = 1 := rfl
private theorem ltStrLen_all : "A".length = 1 := rfl
private theorem ltStrLen_ex : "E".length = 1 := rfl

theorem encodeLt_length (f : LtForm) : (encodeLt f).length = ltAsciiLen f := by
  induction f with
  | eq t1 t2 => simp [encodeLt, ltAsciiLen, String.length_append, ltStrLen_eq, encodeTerm_length]
  | lt t1 t2 => simp [encodeLt, ltAsciiLen, String.length_append, ltStrLen_lt, encodeTerm_length]
  | neg f ih => simp [encodeLt, ltAsciiLen, String.length_append, ltStrLen_neg, ih]
  | and f1 f2 ih1 ih2 => simp [encodeLt, ltAsciiLen, String.length_append, ltStrLen_and, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp [encodeLt, ltAsciiLen, String.length_append, ltStrLen_or, ih1, ih2]
  | all x f ih => simp [encodeLt, ltAsciiLen, String.length_append, ltStrLen_all, encodeVar_length, ih]
  | ex x f ih => simp [encodeLt, ltAsciiLen, String.length_append, ltStrLen_ex, encodeVar_length, ih]

def ltAllVars : LtForm → List Nat
  | .eq t1 t2 => termVars t1 ++ termVars t2
  | .lt t1 t2 => termVars t1 ++ termVars t2
  | .neg f => ltAllVars f
  | .and f1 f2 => ltAllVars f1 ++ ltAllVars f2
  | .or f1 f2 => ltAllVars f1 ++ ltAllVars f2
  | .all x f => x :: ltAllVars f
  | .ex x f => x :: ltAllVars f

def ltFreeVars : LtForm → List Nat
  | .eq t1 t2 => termVars t1 ++ termVars t2
  | .lt t1 t2 => termVars t1 ++ termVars t2
  | .neg f => ltFreeVars f
  | .and f1 f2 => ltFreeVars f1 ++ ltFreeVars f2
  | .or f1 f2 => ltFreeVars f1 ++ ltFreeVars f2
  | .all x f => (ltFreeVars f).filter (· != x)
  | .ex x f => (ltFreeVars f).filter (· != x)

def holdsLt (env : Env) : LtForm → Prop
  | .eq t1 t2 => evalTerm env.1 t1 = evalTerm env.1 t2
  | .lt t1 t2 => evalTerm env.1 t1 < evalTerm env.1 t2
  | .neg f => ¬ holdsLt env f
  | .and f1 f2 => holdsLt env f1 ∧ holdsLt env f2
  | .or f1 f2 => holdsLt env f1 ∨ holdsLt env f2
  | .all x f => ∀ n : Nat, holdsLt (envUpdateNum env x n) f
  | .ex x f => ∃ n : Nat, holdsLt (envUpdateNum env x n) f

/-- Exact lowering from `<`-language to equality-language `Form`, matching
    `tree3-search-halting-induction.py :: source_formula` (`gap = 41`). -/
def lowerLt (gap : Nat := 41) : LtForm → Form
  | .eq t1 t2 => .eq t1 t2
  | .lt t1 t2 => .ex gap (.eq (.add t1 (.succ (.var gap))) t2)
  | .neg f => .neg (lowerLt gap f)
  | .and f1 f2 => .and (lowerLt gap f1) (lowerLt gap f2)
  | .or f1 f2 => .or (lowerLt gap f1) (lowerLt gap f2)
  | .all x f => .all x (lowerLt gap f)
  | .ex x f => .ex x (lowerLt gap f)

/-- Exact semantic preservation of `lowerLt` whenever `gap` is fresh. -/
theorem holds_lowerLt_iff (gap : Nat) (f : LtForm) (hfresh : gap ∉ ltAllVars f) (env : Env) :
    holds env (lowerLt gap f) ↔ holdsLt env f := by
  induction f generalizing env with
  | eq t1 t2 => exact Iff.rfl
  | lt t1 t2 =>
    simp only [ltAllVars, List.mem_append, not_or] at hfresh
    simp only [lowerLt, holds, holdsLt, evalTerm, envUpdateNum, updateNum, ↓reduceIte]
    constructor
    · intro ⟨g, hg⟩
      rw [evalTerm_updateNum_not_mem hfresh.1, evalTerm_updateNum_not_mem hfresh.2] at hg
      omega
    · intro hlt
      refine ⟨evalTerm env.1 t2 - evalTerm env.1 t1 - 1, ?_⟩
      rw [evalTerm_updateNum_not_mem hfresh.1, evalTerm_updateNum_not_mem hfresh.2]
      omega
  | neg f ih => exact not_congr (ih hfresh env)
  | and f1 f2 ih1 ih2 =>
    simp only [ltAllVars, List.mem_append, not_or] at hfresh
    exact and_congr (ih1 hfresh.1 env) (ih2 hfresh.2 env)
  | or f1 f2 ih1 ih2 =>
    simp only [ltAllVars, List.mem_append, not_or] at hfresh
    exact or_congr (ih1 hfresh.1 env) (ih2 hfresh.2 env)
  | all x f ih =>
    simp only [ltAllVars, List.mem_cons, not_or] at hfresh
    exact forall_congr' (fun n => ih hfresh.2 (envUpdateNum env x n))
  | ex x f ih =>
    simp only [ltAllVars, List.mem_cons, not_or] at hfresh
    exact exists_congr (fun n => ih hfresh.2 (envUpdateNum env x n))

/-! ## 2. Exact Canonical `exists_u_I` AST (`tree3_independent_coordinates.py`) -/

def numeral : Nat → Term
  | 0 => .zero
  | k + 1 => .succ (numeral k)

theorem evalTerm_numeral (ρ : Nat → Nat) (k : Nat) : evalTerm ρ (numeral k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [numeral, evalTerm, ih]

def joinAnd : List LtForm → LtForm
  | [] => .eq .zero .zero
  | [f] => f
  | f :: rest => .and f (joinAnd rest)

def joinOr : List LtForm → LtForm
  | [] => .neg (.eq .zero .zero)
  | [f] => f
  | f :: rest => .or f (joinOr rest)

def existsBelow (vars : List Nat) (lim : Term) (body : LtForm) : LtForm :=
  vars.foldr (fun v acc => .ex v (.and (.lt (.var v) lim) acc)) body

def forallBelow (vars : List Nat) (lims : List Term) (body : LtForm) : LtForm :=
  (vars.zip lims).foldr (fun p acc => .all p.1 (.or (.neg (.lt (.var p.1) p.2)) acc)) body

/-- Gödel β-predicate formula (`tree3_independent_coordinates.py :: beta`). -/
def iBeta (index val num stride : Term) : LtForm :=
  let modulus := Term.succ (.mul (.succ index) stride)
  existsBelow [40] (.succ num)
    (joinAnd [.lt val modulus, .eq num (.add (.mul (.var 40) modulus) val)])

/-- Power-table formula (`tree3_independent_coordinates.py :: power`). -/
def iPower (last base num stride : Term) : LtForm :=
  joinAnd [
    iBeta .zero (numeral 1) num stride,
    forallBelow [13] [last] (existsBelow [32] (.var 0)
      (joinAnd [iBeta (.var 13) (.var 32) num stride,
                iBeta (.succ (.var 13)) (.mul base (.var 32)) num stride]))
  ]

/-- Table cell address (`tree3_independent_coordinates.py :: address`). -/
def iAddress (index column slot : Term) : Term :=
  .add (.mul (.add (.mul index (.succ (.succ (.var 2)))) column) (numeral 9)) slot

/-- Table reader (`tree3_independent_coordinates.py :: read`). -/
def iRead (pairs : List Term) (body : List Term → LtForm) : LtForm :=
  let vs := (List.range pairs.length).map (· + 20)
  let vTerms := vs.map Term.var
  let reads := (pairs.zip vTerms).map (fun p => iBeta p.1 p.2 (.var 5) (.var 6))
  existsBelow vs (.var 0) (joinAnd (reads ++ [body vTerms]))

/-- Horner tail slot addresses (`tree3_independent_coordinates.py :: tail`). -/
def iTail (index depth sideT : Term) : List Term :=
  let offset := Term.add (numeral 3) (.mul sideT (numeral 3))
  [iAddress index depth (.add offset (numeral 0)),
   iAddress index depth (.add offset (numeral 1)),
   iAddress index depth (.add offset (numeral 2))]

def iEndpoint : Term :=
  .add (.var 14) (.mul (numeral 2) (.var 15))

def iRecursion (vs : List Term) : LtForm :=
  match vs with
  | [p, b, positive, negative, factor, nextPos, nextNeg, nextFactor] =>
      joinAnd [
        .lt p (.var 3),
        .lt b (.var 3),
        .eq factor (.mul (.var 4) nextFactor),
        .eq (.add positive (.add (.mul iEndpoint nextNeg) (.mul b nextFactor)))
            (.add negative (.add (.mul iEndpoint nextPos) (.mul p nextFactor)))
      ]
  | _ => .eq .zero .zero

def iInitialize : LtForm :=
  match iTail (.var 11) (.succ (.var 2)) (.var 15) with
  | [t0, t1, t2] =>
      joinAnd [
        iBeta t0 (numeral 0) (.var 5) (.var 6),
        iBeta t1 (numeral 0) (.var 5) (.var 6),
        iBeta t2 (numeral 1) (.var 5) (.var 6)
      ]
  | _ => .eq .zero .zero

def iRecurrence : LtForm :=
  forallBelow [12] [.succ (.var 2)] (iRead
    ([iAddress (.var 11) (.var 12) (numeral 1),
      iAddress (.var 11) (.var 12) (numeral 2)]
      ++ iTail (.var 11) (.var 12) (.var 15)
      ++ iTail (.var 11) (.succ (.var 12)) (.var 15))
    iRecursion)

def iSign : LtForm :=
  iRead ((iTail (.var 11) .zero (.var 15)).take 2) (fun vs =>
    match vs with
    | [p, b] =>
        joinOr [
          joinAnd [.eq (.var 15) .zero, .lt p b],
          joinAnd [.eq (.var 15) (numeral 1), .lt b p]
        ]
    | _ => .eq .zero .zero)

def iCoordinates : LtForm :=
  forallBelow [11] [.add (.var 1) (.var 1)] (existsBelow [14] (.var 0)
    (joinAnd [
      iBeta (iAddress (.var 11) .zero .zero) (.var 14) (.var 5) (.var 6),
      forallBelow [15] [numeral 2] (joinAnd [iInitialize, iRecurrence, iSign])
    ]))

def iDigit (index : Term) : LtForm :=
  existsBelow [33, 34, 35] (.var 0)
    (joinAnd [
      iBeta index (.var 33) (.var 7) (.var 8),
      .lt (.var 35) (.var 33),
      .eq (.var 16) (.add (.mul (.add (.mul (numeral 5) (.var 34)) (.var 19)) (.var 33)) (.var 35))
    ])

def iNearby (vs : List Term) : LtForm :=
  match vs with
  | [x, X, y, Y] =>
      let l := Term.add (.add (.mul x x) (.mul X X)) (.add (.mul y y) (.mul Y Y))
      let r := Term.add (.mul (.var 4) (.var 4)) (.mul (numeral 2) (.add (.mul x X) (.mul y Y)))
      let slack := Term.mul (numeral 32) (.mul (.var 3) (.var 4))
      joinAnd [.lt l (.add r slack), .lt r (.add l slack)]
  | _ => .eq .zero .zero

def iMono : LtForm :=
  existsBelow [17, 18] (.var 1) (existsBelow [19] (numeral 5)
    (joinAnd [
      .lt (.var 17) (.var 18),
      iDigit (.var 17),
      iDigit (.var 18),
      iRead [iAddress (.var 17) .zero .zero,
             iAddress (.var 18) .zero .zero,
             iAddress (.add (.var 1) (.var 17)) .zero .zero,
             iAddress (.add (.var 1) (.var 18)) .zero .zero]
            iNearby
    ]))

def iExp : Term :=
  .mul (numeral 10) (.mul (.mul (.var 2) (.var 2)) (.mul (.var 2) (.var 2)))

def iBody : LtForm :=
  joinAnd [
    .lt .zero (.var 1),
    .lt .zero (.var 2),
    .lt (.var 2) (.var 3),
    iPower iExp (.mul (numeral 4) (.var 3)) (.var 9) (.var 10),
    existsBelow [37] (.var 0)
      (joinAnd [iBeta iExp (.var 37) (.var 9) (.var 10),
                .lt (.mul (numeral 128) (.mul (.var 3) (.var 37))) (.var 4)]),
    iPower (.var 1) (numeral 5) (.var 7) (.var 8),
    iCoordinates,
    existsBelow [36] (.var 0)
      (joinAnd [iBeta (.var 1) (.var 36) (.var 7) (.var 8),
                forallBelow [16] [.var 36] iMono])
  ]

/-- Exact canonical 12,934-char `<`-language sentence `∃ u I(u)`
    (SHA-256 `6f73d38e1d9caa5ccbcd4e9f24a03f38e90d9848925b2221c3935a4939514822`). -/
def exists_u_I_lt : LtForm :=
  .ex 0 (existsBelow [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (.var 0) iBody)

/-- Exact equality-language `Form` of `∃ u I(u)` (`22,991` ASCII chars, matching
    `tree3-search-halting-induction.py :: source_formula`). -/
def exists_u_I_form : Form :=
  lowerLt 41 exists_u_I_lt

/-! ### Pure-Kernel Compositional Syntactic Certificates (Zero `native_decide`, Zero Axioms!) -/

def ltHasVar (x : Nat) : LtForm → Bool
  | .eq t1 t2 => (x ∈ termVars t1) || (x ∈ termVars t2)
  | .lt t1 t2 => (x ∈ termVars t1) || (x ∈ termVars t2)
  | .neg f => ltHasVar x f
  | .and f1 f2 => ltHasVar x f1 || ltHasVar x f2
  | .or f1 f2 => ltHasVar x f1 || ltHasVar x f2
  | .all y f => (y == x) || ltHasVar x f
  | .ex y f => (y == x) || ltHasVar x f

theorem ltHasVar_false_imp {x : Nat} {f : LtForm} (h : ltHasVar x f = false) :
    x ∉ ltAllVars f := by
  induction f with
  | eq t1 t2 | lt t1 t2 =>
    simp [ltHasVar] at h
    simp [ltAllVars, h.1, h.2]
  | neg _ ih => exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [ltHasVar] at h
    simp [ltAllVars, ih1 h.1, ih2 h.2]
  | all y _ ih | ex y _ ih =>
    simp [ltHasVar] at h
    simp [ltAllVars]
    exact ⟨fun heq => h.1 heq.symm, ih h.2⟩

def ltFreeInSet (allowed : List Nat) : LtForm → Bool
  | .eq t1 t2 => (termVars t1).all (· ∈ allowed) && (termVars t2).all (· ∈ allowed)
  | .lt t1 t2 => (termVars t1).all (· ∈ allowed) && (termVars t2).all (· ∈ allowed)
  | .neg f => ltFreeInSet allowed f
  | .and f1 f2 => ltFreeInSet allowed f1 && ltFreeInSet allowed f2
  | .or f1 f2 => ltFreeInSet allowed f1 && ltFreeInSet allowed f2
  | .all x f => ltFreeInSet (x :: allowed) f
  | .ex x f => ltFreeInSet (x :: allowed) f

theorem ltFreeInSet_sound {allowed : List Nat} {f : LtForm}
    (h : ltFreeInSet allowed f = true) : ∀ x ∈ ltFreeVars f, x ∈ allowed := by
  induction f generalizing allowed with
  | eq t1 t2 | lt t1 t2 =>
    simp [ltFreeInSet] at h
    intro x hx
    simp only [ltFreeVars, List.mem_append] at hx
    cases hx with
    | inl h1 => exact h.1 x h1
    | inr h2 => exact h.2 x h2
  | neg _ ih => exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [ltFreeInSet] at h
    intro x hx
    simp only [ltFreeVars, List.mem_append] at hx
    cases hx with
    | inl h1 => exact ih1 h.1 x h1
    | inr h2 => exact ih2 h.2 x h2
  | all y _ ih | ex y _ ih =>
    intro x hx
    simp only [ltFreeVars, List.mem_filter, bne_iff_ne] at hx
    have hm := ih h x hx.1
    simp only [List.mem_cons] at hm
    cases hm with
    | inl heq => exact False.elim (hx.2 heq)
    | inr hall => exact hall

private theorem ltAsciiLen_iInitialize : ltAsciiLen iInitialize = 931 := rfl
private theorem ltAsciiLen_iSign : ltAsciiLen iSign = 922 := rfl
private theorem ltAsciiLen_iRecurrence : ltAsciiLen iRecurrence = 3812 := rfl

private theorem ltAsciiLen_iCoordinates : ltAsciiLen iCoordinates = 6056 := by
  unfold iCoordinates forallBelow existsBelow
  simp only [List.zip, List.zipWith, List.foldr, joinAnd, ltAsciiLen,
    ltAsciiLen_iInitialize, ltAsciiLen_iRecurrence, ltAsciiLen_iSign]
  rfl

private theorem ltAsciiLen_iMono : ltAsciiLen iMono = 3837 := rfl

theorem termLen_numeral (k : Nat) : termLen (numeral k) = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [numeral, termLen, ih]; omega

theorem exists_u_I_lt_len : ltAsciiLen exists_u_I_lt = 12934 := by
  unfold exists_u_I_lt iBody
  simp only [existsBelow, forallBelow, iPower, iBeta, iExp, List.zip, List.zipWith, List.foldr,
    joinAnd, ltAsciiLen, ltAsciiLen_iCoordinates, ltAsciiLen_iMono, termLen, termLen_numeral]

theorem exists_u_I_lt_encode_len : (encodeLt exists_u_I_lt).length = 12934 := by
  rw [encodeLt_length, exists_u_I_lt_len]

private theorem asciiLen_lowerLt_iInitialize : asciiLen (lowerLt 41 iInitialize) = 1465 := rfl
private theorem asciiLen_lowerLt_iSign : asciiLen (lowerLt 41 iSign) = 1634 := rfl
private theorem asciiLen_lowerLt_iRecurrence : asciiLen (lowerLt 41 iRecurrence) = 6215 := rfl

private theorem asciiLen_lowerLt_iCoordinates : asciiLen (lowerLt 41 iCoordinates) = 10150 := by
  unfold iCoordinates forallBelow existsBelow
  simp only [List.zip, List.zipWith, List.foldr, joinAnd, lowerLt, asciiLen,
    asciiLen_lowerLt_iInitialize, asciiLen_lowerLt_iRecurrence, asciiLen_lowerLt_iSign]
  rfl

private theorem asciiLen_lowerLt_iMono : asciiLen (lowerLt 41 iMono) = 6507 := rfl

theorem exists_u_I_form_len : asciiLen exists_u_I_form = 22991 := by
  unfold exists_u_I_form exists_u_I_lt iBody
  simp only [existsBelow, forallBelow, iPower, iBeta, iExp, List.zip, List.zipWith, List.foldr,
    joinAnd, lowerLt, asciiLen, asciiLen_lowerLt_iCoordinates, asciiLen_lowerLt_iMono,
    termLen, termLen_numeral]

theorem exists_u_I_form_encode_len : (encodeForm exists_u_I_form).length = 22991 := by
  rw [encodeForm_length, exists_u_I_form_len]

private theorem nnfLen_lowerLt_iInitialize : nnfLen (nnf (lowerLt 41 iInitialize) .pos) = 1465 := rfl
private theorem nnfLen_lowerLt_iSign : nnfLen (nnf (lowerLt 41 iSign) .pos) = 1634 := rfl
private theorem nnfLen_lowerLt_iRecurrence : nnfLen (nnf (lowerLt 41 iRecurrence) .pos) = 6215 := rfl

private theorem nnfLen_lowerLt_iCoordinates : nnfLen (nnf (lowerLt 41 iCoordinates) .pos) = 10150 := by
  unfold iCoordinates forallBelow existsBelow
  simp only [List.zip, List.zipWith, List.foldr, joinAnd, lowerLt, nnf, nnfLen,
    nnfLen_lowerLt_iInitialize, nnfLen_lowerLt_iRecurrence, nnfLen_lowerLt_iSign]
  rfl

private theorem nnfLen_lowerLt_iMono : nnfLen (nnf (lowerLt 41 iMono) .pos) = 6507 := rfl

theorem exists_u_I_nnf_len : nnfLen (nnf exists_u_I_form .pos) = 22991 := by
  unfold exists_u_I_form exists_u_I_lt iBody
  simp only [existsBelow, forallBelow, iPower, iBeta, iExp, List.zip, List.zipWith, List.foldr,
    joinAnd, lowerLt, nnf, Polarity.flip, nnfLen, nnfLen_lowerLt_iCoordinates, nnfLen_lowerLt_iMono,
    termLen, termLen_numeral]

private theorem ltHasVar_41_iInitialize : ltHasVar 41 iInitialize = false := rfl
private theorem ltHasVar_41_iSign : ltHasVar 41 iSign = false := rfl
private theorem ltHasVar_41_iRecurrence : ltHasVar 41 iRecurrence = false := rfl
private theorem ltHasVar_41_iMono : ltHasVar 41 iMono = false := rfl

private theorem ltHasVar_41_iCoordinates : ltHasVar 41 iCoordinates = false := by
  unfold iCoordinates forallBelow existsBelow
  simp only [List.zip, List.zipWith, List.foldr, joinAnd, ltHasVar,
    ltHasVar_41_iInitialize, ltHasVar_41_iRecurrence, ltHasVar_41_iSign]
  rfl

theorem exists_u_I_lt_fresh41 : 41 ∉ ltAllVars exists_u_I_lt := by
  apply ltHasVar_false_imp
  unfold exists_u_I_lt existsBelow iBody
  simp only [List.foldr, joinAnd, ltHasVar, ltHasVar_41_iCoordinates]
  unfold existsBelow forallBelow
  simp only [List.zip, List.zipWith, List.foldr, ltHasVar, ltHasVar_41_iMono]
  rfl

private theorem lowerLt_freeSetVars (gap : Nat) (f : LtForm) :
    freeSetVars (lowerLt gap f) = [] := by
  induction f with
  | eq _ _ => rfl
  | lt _ _ => rfl
  | neg _ ih => exact ih
  | and _ _ ih1 ih2 => simp [lowerLt, freeSetVars, ih1, ih2]
  | or _ _ ih1 ih2 => simp [lowerLt, freeSetVars, ih1, ih2]
  | all _ _ ih => exact ih
  | ex _ _ ih => exact ih

private theorem lowerLt_isArithmetic (gap : Nat) (f : LtForm) :
    isArithmetic (lowerLt gap f) = true := by
  induction f with
  | eq _ _ => rfl
  | lt _ _ => rfl
  | neg _ ih => exact ih
  | and _ _ ih1 ih2 => simp [lowerLt, isArithmetic, ih1, ih2]
  | or _ _ ih1 ih2 => simp [lowerLt, isArithmetic, ih1, ih2]
  | all _ _ ih => exact ih
  | ex _ _ ih => exact ih

theorem exists_u_I_form_noSetVars : freeSetVars exists_u_I_form = [] :=
  lowerLt_freeSetVars 41 exists_u_I_lt

theorem exists_u_I_form_isArithmetic : isArithmetic exists_u_I_form = true :=
  lowerLt_isArithmetic 41 exists_u_I_lt

private theorem freeVars_lowerLt_subset (gap : Nat) (f : LtForm) :
    ∀ x ∈ freeVars (lowerLt gap f), x ∈ ltFreeVars f := by
  induction f with
  | eq _ _ => intro x hx; exact hx
  | lt t1 t2 =>
    intro x hx
    simp only [lowerLt, freeVars, termVars, List.mem_filter, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, bne_iff_ne] at hx
    rcases hx with ⟨(h1 | hgap) | h2, hne⟩
    · exact List.mem_append_left _ h1
    · exact False.elim (hne hgap)
    · exact List.mem_append_right _ h2
  | neg _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    intro x hx
    simp only [lowerLt, freeVars, ltFreeVars, List.mem_append] at hx ⊢
    cases hx with
    | inl h1 => exact Or.inl (ih1 x h1)
    | inr h2 => exact Or.inr (ih2 x h2)
  | all y _ ih | ex y _ ih =>
    intro x hx
    simp only [lowerLt, freeVars, ltFreeVars, List.mem_filter, bne_iff_ne] at hx ⊢
    exact ⟨ih x hx.1, hx.2⟩

private theorem ltFreeInSet_iInitialize :
    ltFreeInSet [15, 14, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] iInitialize = true := rfl
private theorem ltFreeInSet_iSign :
    ltFreeInSet [15, 14, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] iSign = true := rfl
private theorem ltFreeInSet_iRecurrence :
    ltFreeInSet [15, 14, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] iRecurrence = true := rfl
private theorem ltFreeInSet_iMono :
    ltFreeInSet [16, 36, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] iMono = true := rfl

private theorem ltFreeInSet_iCoordinates :
    ltFreeInSet [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] iCoordinates = true := by
  unfold iCoordinates forallBelow existsBelow
  simp only [List.zip, List.zipWith, List.foldr, joinAnd, ltFreeInSet,
    ltFreeInSet_iInitialize, ltFreeInSet_iRecurrence, ltFreeInSet_iSign]
  rfl

theorem exists_u_I_lt_closed : ∀ x, x ∉ ltFreeVars exists_u_I_lt := by
  have h : ltFreeInSet [] exists_u_I_lt = true := by
    unfold exists_u_I_lt existsBelow iBody
    simp only [List.foldr, joinAnd, ltFreeInSet, ltFreeInSet_iCoordinates]
    unfold existsBelow forallBelow
    simp only [List.zip, List.zipWith, List.foldr, ltFreeInSet, ltFreeInSet_iMono]
    rfl
  intro x hx
  exact List.not_mem_nil (ltFreeInSet_sound h x hx)

theorem exists_u_I_form_closed : ∀ x, x ∉ freeVars exists_u_I_form := by
  intro x hx
  exact exists_u_I_lt_closed x (freeVars_lowerLt_subset 41 exists_u_I_lt x hx)

private theorem noShadow_iInitialize :
    noShadowingNNF [15, 14, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [] (nnf (lowerLt 41 iInitialize) .pos) = true := rfl
private theorem noShadow_iSign :
    noShadowingNNF [15, 14, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [] (nnf (lowerLt 41 iSign) .pos) = true := rfl
private theorem noShadow_iRecurrence :
    noShadowingNNF [15, 14, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [] (nnf (lowerLt 41 iRecurrence) .pos) = true := rfl
private theorem noShadow_iMono :
    noShadowingNNF [16, 36, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [] (nnf (lowerLt 41 iMono) .pos) = true := rfl

private theorem noShadow_iCoordinates :
    noShadowingNNF [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] [] (nnf (lowerLt 41 iCoordinates) .pos) = true := by
  unfold iCoordinates forallBelow existsBelow
  simp only [List.zip, List.zipWith, List.foldr, joinAnd, lowerLt, nnf, noShadowingNNF,
    noShadow_iInitialize, noShadow_iRecurrence, noShadow_iSign]
  rfl

theorem exists_u_I_form_noShadow :
    noShadowingNNF [] [] (nnf exists_u_I_form .pos) = true := by
  unfold exists_u_I_form exists_u_I_lt existsBelow iBody
  simp only [List.foldr, joinAnd, lowerLt, nnf, noShadowingNNF, noShadow_iCoordinates]
  unfold existsBelow forallBelow
  simp only [List.zip, List.zipWith, List.foldr, lowerLt, nnf, noShadowingNNF, noShadow_iMono]
  rfl

/-! ## 3. Pure-`Nat` Arithmetic Predicate `I_sat_arith` (Definition 1.1) -/

/-- Exact Gödel β-predicate relation on `Nat`:
    `∃ t < num + 1, val < 1 + (index + 1) * stride ∧ num = t * (1 + (index + 1) * stride) + val`. -/
def betaRel (index val num stride : Nat) : Prop :=
  let m := (index + 1) * stride + 1
  ∃ t : Nat, t < num + 1 ∧ val < m ∧ num = t * m + val

/-- `betaRel` is equivalent to exact Euclidean remainder decoding `val = num % (1 + (index + 1) * stride)`. -/
theorem betaRel_iff_mod (index val num stride : Nat) :
    betaRel index val num stride ↔ val = num % ((index + 1) * stride + 1) := by
  unfold betaRel
  have hm : 0 < (index + 1) * stride + 1 := by omega
  constructor
  · intro ⟨t, _, hlt, heq⟩
    have hmod : (t * ((index + 1) * stride + 1) + val) % ((index + 1) * stride + 1) =
                val % ((index + 1) * stride + 1) := by
      rw [Nat.mul_comm, Nat.mul_add_mod]
    rw [heq, hmod, Nat.mod_eq_of_lt hlt]
  · intro hval
    refine ⟨num / ((index + 1) * stride + 1), ?_, ?_, ?_⟩
    · have : num / ((index + 1) * stride + 1) ≤ num := Nat.div_le_self num _
      omega
    · rw [hval]; exact Nat.mod_lt num hm
    · rw [hval, Nat.mul_comm]
      exact (Nat.div_add_mod num _).symm

/-- Power-table relation `table[0] = 1` and `∀ k < last, table[k+1] = base * table[k]` with entries `< u`. -/
def powerTable (u last base num stride : Nat) : Prop :=
  betaRel 0 1 num stride ∧
  ∀ k : Nat, k < last →
    ∃ b : Nat, b < u ∧ betaRel k b num stride ∧ betaRel (k + 1) (base * b) num stride

/-- Table slot addressing `((index * (m + 2) + col) * 9) + slot`. -/
def cellAddr (m index col slot : Nat) : Nat :=
  ((index * (m + 2) + col) * 9) + slot

/-- Homogeneous Horner recurrence relation on signed `(pos, neg, factor)` triples. -/
def hornerRecRel (h q a side p b pos neg fac npos nneg nfac : Nat) : Prop :=
  let ep := a + 2 * side
  p < h ∧ b < h ∧ fac = q * nfac ∧
  pos + (ep * nneg + b * nfac) = neg + (ep * npos + p * nfac)

/-- Coordinate record check for coordinate `i < 2n`. -/
def coordOk (u m h q table step i : Nat) : Prop :=
  ∃ a : Nat, a < u ∧
    betaRel (cellAddr m i 0 0) a table step ∧
    ∀ side : Nat, side < 2 →
      let off := 3 + side * 3
      -- Initialize at depth `m + 1`: `(0, 0, 1)`
      (betaRel (cellAddr m i (m + 1) (off + 0)) 0 table step ∧
       betaRel (cellAddr m i (m + 1) (off + 1)) 0 table step ∧
       betaRel (cellAddr m i (m + 1) (off + 2)) 1 table step) ∧
      -- Homogeneous Horner recurrence for `j < m + 1`
      (∀ j : Nat, j < m + 1 →
        ∃ p < u, ∃ b < u,
        ∃ pos < u, ∃ neg < u, ∃ fac < u,
        ∃ npos < u, ∃ nneg < u, ∃ nfac < u,
          betaRel (cellAddr m i j 1) p table step ∧
          betaRel (cellAddr m i j 2) b table step ∧
          betaRel (cellAddr m i j (off + 0)) pos table step ∧
          betaRel (cellAddr m i j (off + 1)) neg table step ∧
          betaRel (cellAddr m i j (off + 2)) fac table step ∧
          betaRel (cellAddr m i (j + 1) (off + 0)) npos table step ∧
          betaRel (cellAddr m i (j + 1) (off + 1)) nneg table step ∧
          betaRel (cellAddr m i (j + 1) (off + 2)) nfac table step ∧
          hornerRecRel h q a side p b pos neg fac npos nneg nfac) ∧
      -- Strict opposite signs at `a/q` (`side = 0`: `p < b`) and `(a+2)/q` (`side = 1`: `b < p`)
      (∃ p < u, ∃ b < u,
        betaRel (cellAddr m i 0 (off + 0)) p table step ∧
        betaRel (cellAddr m i 0 (off + 1)) b table step ∧
        ((side = 0 ∧ p < b) ∨ (side = 1 ∧ b < p)))

/-- Base-5 digit extraction check for vertex `idx` in colouring word `word`. -/
def hasColorDigit (u cp cs word col idx : Nat) : Prop :=
  ∃ p < u, ∃ d < u, ∃ r < u,
    betaRel idx p cp cs ∧ r < p ∧ word = ((5 * d + col) * p) + r

/-- Near-unit-distance inequality `|(x - X)² + (y - Y)² - q²| < 32 H q` in pure `Nat`. -/
def edgeNearbyRel (h q x X y Y : Nat) : Prop :=
  let l := (x * x + X * X) + (y * y + Y * Y)
  let r := q * q + 2 * (x * X + y * Y)
  let slack := 32 * (h * q)
  l < r + slack ∧ r < l + slack

/-- Monochromatic near-unit-distance pair witnessing failure of 5-colouring `word`. -/
def monoPairRel (u n m h q table step cp cs word : Nat) : Prop :=
  ∃ v < n, ∃ w < n, ∃ col < 5,
    v < w ∧
    hasColorDigit u cp cs word col v ∧
    hasColorDigit u cp cs word col w ∧
    ∃ x < u, ∃ X < u, ∃ y < u, ∃ Y < u,
      betaRel (cellAddr m v 0 0) x table step ∧
      betaRel (cellAddr m w 0 0) X table step ∧
      betaRel (cellAddr m (n + v) 0 0) y table step ∧
      betaRel (cellAddr m (n + w) 0 0) Y table step ∧
      edgeNearbyRel h q x X y Y

/-- Exact pure-`Nat` arithmetic predicate `I(u)` (Definition 1.1). -/
def I_sat_arith (u : Nat) : Prop :=
  ∃ n < u, ∃ m < u, ∃ h < u, ∃ q < u,
  ∃ table < u, ∃ step < u, ∃ cp < u, ∃ cs < u, ∃ tp < u, ∃ ts < u,
    let exp := 10 * ((m * m) * (m * m))
    0 < n ∧ 0 < m ∧ m < h ∧
    powerTable u exp (4 * h) tp ts ∧
    (∃ T < u, betaRel exp T tp ts ∧ 128 * (h * T) < q) ∧
    powerTable u n 5 cp cs ∧
    (∀ i < n + n, coordOk u m h q table step i) ∧
    (∃ last < u, betaRel n last cp cs ∧
      ∀ word < last, monoPairRel u n m h q table step cp cs word)

/-! ## 4. Compositional Semantic Bridge: `holds env exists_u_I_form ↔ ∃ u, I_sat_arith u` -/

private theorem holdsLt_or_not_lt {env : Env} {x : Nat} {lim : Term} {body : LtForm}
    (hx : x ∉ termVars lim) :
    holdsLt env (.all x (.or (.neg (.lt (.var x) lim)) body)) ↔
    ∀ v < evalTerm env.1 lim, holdsLt (envUpdateNum env x v) body := by
  simp only [holdsLt, evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  constructor
  · intro h v hv
    have hv' := h v
    rw [evalTerm_updateNum_not_mem hx] at hv'
    cases hv' with
    | inl hnot => exact False.elim (hnot hv)
    | inr hb => exact hb
  · intro h v
    rw [evalTerm_updateNum_not_mem hx]
    cases Classical.em (v < evalTerm env.1 lim) with
    | inl hv => exact Or.inr (h v hv)
    | inr hnv => exact Or.inl hnv

private theorem holdsLt_ex_lt {env : Env} {x : Nat} {lim : Term} {body : LtForm}
    (hx : x ∉ termVars lim) :
    holdsLt env (.ex x (.and (.lt (.var x) lim) body)) ↔
    ∃ v < evalTerm env.1 lim, holdsLt (envUpdateNum env x v) body := by
  simp only [holdsLt, evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr
  intro v
  rw [evalTerm_updateNum_not_mem hx]

private theorem holdsLt_iBeta {env : Env} {index val num stride : Term}
    (h1 : 40 ∉ termVars index) (h2 : 40 ∉ termVars val)
    (h3 : 40 ∉ termVars num) (h4 : 40 ∉ termVars stride) :
    holdsLt env (iBeta index val num stride) ↔
    betaRel (evalTerm env.1 index) (evalTerm env.1 val) (evalTerm env.1 num) (evalTerm env.1 stride) := by
  unfold iBeta existsBelow betaRel
  simp only [List.foldr, joinAnd, holdsLt, evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr
  intro t
  rw [evalTerm_updateNum_not_mem h1, evalTerm_updateNum_not_mem h2,
      evalTerm_updateNum_not_mem h3, evalTerm_updateNum_not_mem h4]

private theorem holdsLt_and_iff (env : Env) (a b : LtForm) :
    holdsLt env (.and a b) ↔ holdsLt env a ∧ holdsLt env b := Iff.rfl

private theorem holdsLt_iPower {env : Env} {last base num stride : Term}
    (h13 : 13 ∉ termVars last ∧ 13 ∉ termVars base ∧ 13 ∉ termVars num ∧ 13 ∉ termVars stride)
    (h32 : 32 ∉ termVars base ∧ 32 ∉ termVars num ∧ 32 ∉ termVars stride)
    (h40 : 40 ∉ termVars base ∧ 40 ∉ termVars num ∧ 40 ∉ termVars stride) :
    holdsLt env (iPower last base num stride) ↔
    powerTable (env.1 0) (evalTerm env.1 last) (evalTerm env.1 base)
               (evalTerm env.1 num) (evalTerm env.1 stride) := by
  unfold iPower powerTable forallBelow existsBelow
  simp only [List.zip, List.zipWith, List.foldr, joinAnd]
  rw [holdsLt_and_iff]
  apply and_congr
  · rw [holdsLt_iBeta (by simp [termVars]) (by simp [numeral, termVars]) h40.2.1 h40.2.2]
    simp [evalTerm, numeral]
  · rw [holdsLt_or_not_lt h13.1]
    apply forall_congr'
    intro k
    apply imp_congr Iff.rfl
    rw [holdsLt_ex_lt (by simp [termVars])]
    simp only [evalTerm, envUpdateNum, updateNum]
    apply exists_congr
    intro b
    apply and_congr Iff.rfl
    rw [holdsLt_and_iff]
    apply and_congr
    · rw [holdsLt_iBeta (by simp [termVars]) (by simp [termVars]) h40.2.1 h40.2.2]
      simp only [evalTerm, updateNum, ↓reduceIte]
      rw [evalTerm_updateNum_not_mem h32.2.1, evalTerm_updateNum_not_mem h13.2.2.1,
          evalTerm_updateNum_not_mem h32.2.2, evalTerm_updateNum_not_mem h13.2.2.2]
      simp
    · rw [holdsLt_iBeta (by simp [termVars]) (by simp [termVars, h40.1]) h40.2.1 h40.2.2]
      simp only [evalTerm, updateNum, ↓reduceIte]
      rw [evalTerm_updateNum_not_mem h32.1, evalTerm_updateNum_not_mem h13.2.1,
          evalTerm_updateNum_not_mem h32.2.1, evalTerm_updateNum_not_mem h13.2.2.1,
          evalTerm_updateNum_not_mem h32.2.2, evalTerm_updateNum_not_mem h13.2.2.2]
      simp

private theorem evalTerm_iAddress (ρ : Nat → Nat) (index col slot : Term) :
    evalTerm ρ (iAddress index col slot) =
    cellAddr (ρ 2) (evalTerm ρ index) (evalTerm ρ col) (evalTerm ρ slot) := by
  simp [iAddress, cellAddr, evalTerm, numeral]

private theorem holdsLt_iInitialize (env : Env) :
    holdsLt env iInitialize ↔
    let off := 3 + env.1 15 * 3
    betaRel (cellAddr (env.1 2) (env.1 11) (env.1 2 + 1) (off + 0)) 0 (env.1 5) (env.1 6) ∧
    betaRel (cellAddr (env.1 2) (env.1 11) (env.1 2 + 1) (off + 1)) 0 (env.1 5) (env.1 6) ∧
    betaRel (cellAddr (env.1 2) (env.1 11) (env.1 2 + 1) (off + 2)) 1 (env.1 5) (env.1 6) := by
  unfold iInitialize iTail
  simp only [joinAnd]
  rw [holdsLt_and_iff, holdsLt_and_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm_iAddress, evalTerm, numeral]
  · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm_iAddress, evalTerm, numeral]
  · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm_iAddress, evalTerm, numeral]

private theorem holdsLt_iSign (env : Env) :
    holdsLt env iSign ↔
    let off := 3 + env.1 15 * 3
    ∃ p < env.1 0, ∃ b < env.1 0,
      betaRel (cellAddr (env.1 2) (env.1 11) 0 (off + 0)) p (env.1 5) (env.1 6) ∧
      betaRel (cellAddr (env.1 2) (env.1 11) 0 (off + 1)) b (env.1 5) (env.1 6) ∧
      ((env.1 15 = 0 ∧ p < b) ∨ (env.1 15 = 1 ∧ b < p)) := by
  unfold iSign iTail iRead existsBelow
  simp only [List.take, List.length, List.range, List.range.loop, List.map, List.zip,
    List.zipWith, List.cons_append, List.nil_append, List.foldr, joinAnd, joinOr]
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm]
  apply exists_congr; intro p
  apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro b
  apply and_congr Iff.rfl
  rw [holdsLt_and_iff, holdsLt_and_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm_iAddress, evalTerm, numeral, updateNum]
  · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm_iAddress, evalTerm, numeral, updateNum]
  · simp [holdsLt, evalTerm, numeral, updateNum]

private theorem holdsLt_iRecurrence (env : Env) :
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
  rw [holdsLt_or_not_lt (by decide)]
  simp only [evalTerm]
  apply forall_congr'; intro j
  apply imp_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro p; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro b; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro pos; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro neg; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro fac; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro npos; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro nneg; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro nfac; apply and_congr Iff.rfl
  repeat rw [holdsLt_and_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))))))
  · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm_iAddress, evalTerm, numeral, updateNum]
  · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm_iAddress, evalTerm, numeral, updateNum]
  · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm_iAddress, evalTerm, numeral, updateNum]
  · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm_iAddress, evalTerm, numeral, updateNum]
  · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm_iAddress, evalTerm, numeral, updateNum]
  · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm_iAddress, evalTerm, numeral, updateNum]
  · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm_iAddress, evalTerm, numeral, updateNum]
  · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm_iAddress, evalTerm, numeral, updateNum]
  · simp [hornerRecRel, holdsLt, evalTerm, numeral, updateNum]

private theorem holdsLt_iCoordinates (env : Env) :
    holdsLt env iCoordinates ↔
    ∀ i < env.1 1 + env.1 1,
      coordOk (env.1 0) (env.1 2) (env.1 3) (env.1 4) (env.1 5) (env.1 6) i := by
  unfold iCoordinates forallBelow existsBelow coordOk
  simp only [List.zip, List.zipWith, List.foldr, joinAnd]
  rw [holdsLt_or_not_lt (by decide)]
  simp only [evalTerm]
  apply forall_congr'; intro i
  apply imp_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro a
  apply and_congr Iff.rfl
  rw [holdsLt_and_iff]
  apply and_congr
  · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm_iAddress, evalTerm, updateNum]
  · rw [holdsLt_or_not_lt (by decide)]
    simp only [evalTerm_numeral]
    apply forall_congr'; intro side
    apply imp_congr Iff.rfl
    rw [holdsLt_and_iff, holdsLt_and_iff]
    rw [holdsLt_iInitialize, holdsLt_iRecurrence, holdsLt_iSign]
    simp [envUpdateNum, updateNum]

private theorem holdsLt_iDigit {env : Env} {idx : Term}
    (h33 : 33 ∉ termVars idx) (h34 : 34 ∉ termVars idx)
    (h35 : 35 ∉ termVars idx) (h40 : 40 ∉ termVars idx) :
    holdsLt env (iDigit idx) ↔
    hasColorDigit (env.1 0) (env.1 7) (env.1 8) (env.1 16) (env.1 19) (evalTerm env.1 idx) := by
  unfold iDigit hasColorDigit existsBelow
  simp only [List.foldr, joinAnd]
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm]
  apply exists_congr; intro p; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro d; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro r; apply and_congr Iff.rfl
  rw [holdsLt_and_iff, holdsLt_and_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [holdsLt_iBeta h40 (by decide) (by decide) (by decide)]
    simp only [evalTerm, updateNum, ↓reduceIte]
    rw [evalTerm_updateNum_not_mem h35, evalTerm_updateNum_not_mem h34,
        evalTerm_updateNum_not_mem h33]
    simp
  · simp [holdsLt, evalTerm, updateNum]
  · simp [holdsLt, evalTerm, numeral, updateNum]

private theorem holdsLt_iMono (env : Env) :
    holdsLt env iMono ↔
    monoPairRel (env.1 0) (env.1 1) (env.1 2) (env.1 3) (env.1 4)
                (env.1 5) (env.1 6) (env.1 7) (env.1 8) (env.1 16) := by
  unfold iMono monoPairRel iRead iNearby existsBelow
  simp only [List.range, List.range.loop, List.map, List.zip, List.zipWith,
    List.cons_append, List.nil_append, List.foldr, joinAnd]
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm]
  apply exists_congr; intro v; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm, envUpdateNum, updateNum]
  apply exists_congr; intro w; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]
  simp only [evalTerm_numeral]
  apply exists_congr; intro col; apply and_congr Iff.rfl
  rw [holdsLt_and_iff, holdsLt_and_iff, holdsLt_and_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · simp [holdsLt, evalTerm, envUpdateNum, updateNum]
  · rw [holdsLt_iDigit (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm, envUpdateNum, updateNum]
  · rw [holdsLt_iDigit (by decide) (by decide) (by decide) (by decide)]
    simp [evalTerm, envUpdateNum, updateNum]
  · rw [holdsLt_ex_lt (by decide)]
    simp only [evalTerm, envUpdateNum, updateNum]
    apply exists_congr; intro x; apply and_congr Iff.rfl
    rw [holdsLt_ex_lt (by decide)]
    simp only [evalTerm, envUpdateNum, updateNum]
    apply exists_congr; intro X; apply and_congr Iff.rfl
    rw [holdsLt_ex_lt (by decide)]
    simp only [evalTerm, envUpdateNum, updateNum]
    apply exists_congr; intro y; apply and_congr Iff.rfl
    rw [holdsLt_ex_lt (by decide)]
    simp only [evalTerm, envUpdateNum, updateNum]
    apply exists_congr; intro Y; apply and_congr Iff.rfl
    repeat rw [holdsLt_and_iff]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
      simp [evalTerm_iAddress, evalTerm, updateNum]
    · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
      simp [evalTerm_iAddress, evalTerm, updateNum]
    · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
      simp [evalTerm_iAddress, evalTerm, updateNum]
    · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
      simp [evalTerm_iAddress, evalTerm, updateNum]
    · simp [edgeNearbyRel, holdsLt, evalTerm, evalTerm_numeral, updateNum]

/-- Semantic equivalence for the canonical 12,934-char `<`-language sentence `∃ u I(u)`. -/
theorem holdsLt_exists_u_I_lt_iff (env : Env) :
    holdsLt env exists_u_I_lt ↔ ∃ u : Nat, I_sat_arith u := by
  unfold exists_u_I_lt existsBelow I_sat_arith
  simp only [List.foldr]
  change (∃ u : Nat, holdsLt (envUpdateNum env 0 u) _) ↔ _
  apply exists_congr; intro u
  rw [holdsLt_ex_lt (by decide)]; simp only [evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro n; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]; simp only [evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro m; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]; simp only [evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro h; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]; simp only [evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro q; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]; simp only [evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro table; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]; simp only [evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro step; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]; simp only [evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro cp; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]; simp only [evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro cs; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]; simp only [evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro tp; apply and_congr Iff.rfl
  rw [holdsLt_ex_lt (by decide)]; simp only [evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  apply exists_congr; intro ts; apply and_congr Iff.rfl
  unfold iBody
  simp only [joinAnd]
  repeat rw [holdsLt_and_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))))
  · simp [holdsLt, evalTerm, updateNum]
  · simp [holdsLt, evalTerm, updateNum]
  · simp [holdsLt, evalTerm, updateNum]
  · rw [holdsLt_iPower (by decide) (by decide) (by decide)]
    simp [iExp, evalTerm, evalTerm_numeral, updateNum]
  · unfold existsBelow
    simp only [List.foldr]
    rw [holdsLt_ex_lt (by decide)]
    simp only [evalTerm, envUpdateNum, updateNum, ↓reduceIte]
    apply exists_congr; intro T; apply and_congr Iff.rfl
    rw [holdsLt_and_iff]
    apply and_congr
    · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
      simp [iExp, evalTerm, evalTerm_numeral, updateNum]
    · simp [holdsLt, evalTerm, evalTerm_numeral, updateNum]
  · rw [holdsLt_iPower (by decide) (by decide) (by decide)]
    simp [evalTerm, evalTerm_numeral, updateNum]
  · rw [holdsLt_iCoordinates]
    simp [updateNum]
  · unfold existsBelow forallBelow
    simp only [List.zip, List.zipWith, List.foldr]
    rw [holdsLt_ex_lt (by decide)]
    simp only [evalTerm, envUpdateNum, updateNum, ↓reduceIte]
    apply exists_congr; intro last; apply and_congr Iff.rfl
    rw [holdsLt_and_iff]
    apply and_congr
    · rw [holdsLt_iBeta (by decide) (by decide) (by decide) (by decide)]
      simp [evalTerm, updateNum]
    · rw [holdsLt_or_not_lt (by decide)]
      simp only [evalTerm, envUpdateNum, updateNum, ↓reduceIte]
      apply forall_congr'; intro word
      apply imp_congr Iff.rfl
      rw [holdsLt_iMono]
      simp [updateNum]

/-- Main Semantic Bridge Theorem: for every standard-model environment `env`,
    `exists_u_I_form` holds iff `∃ u : Nat, I_sat_arith u`. -/
theorem holds_exists_u_I_iff (env : Env) :
    holds env exists_u_I_form ↔ ∃ u : Nat, I_sat_arith u := by
  rw [exists_u_I_form, holds_lowerLt_iff 41 exists_u_I_lt exists_u_I_lt_fresh41 env]
  exact holdsLt_exists_u_I_lt_iff env

/-! ## 5. End-to-End Proof-Calculus Soundness for `∃ u I(u)` -/

/-- Any closed `RWProof` derivation of `[nnf exists_u_I_form .pos]` implies `∃ u, I_sat_arith u`. -/
theorem rwProof_exists_u_I_implies_arith (p : RWProof [nnf exists_u_I_form .pos]) :
    ∃ u : Nat, I_sat_arith u := by
  let env0 : Env := (fun _ => 0, fun _ _ => False)
  exact (holds_exists_u_I_iff env0).mp (rwProof_sound p env0)

/-- Any closed `NatDed` derivation of `exists_u_I_form` implies `∃ u, I_sat_arith u`. -/
theorem natDed_exists_u_I_implies_arith (d : NatDed [] exists_u_I_form) :
    ∃ u : Nat, I_sat_arith u := by
  let env0 : Env := (fun _ => 0, fun _ _ => False)
  exact (holds_exists_u_I_iff env0).mp (natDed_sound_closed d env0)

end ProtocolC.TargetCalculus
