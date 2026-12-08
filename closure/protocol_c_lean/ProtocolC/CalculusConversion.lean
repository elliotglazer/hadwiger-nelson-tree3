/-!
# Protocol C — Agent 3 (`PC-3`): Calculus Conversions, RW Expansion Bounds, and Tower Conversion

Pure Lean 4 (`v4.30.0-rc2`, `Init` only — zero Mathlib, zero `sorry`, zero `native_decide`).

Formally proves:
1. **Lemma 1.4**: Prefix AST (`0, s, +, *, =, m, !, &, |, >, A, E`) NNF length bounds
   `3 * nnfLen f pol ≤ 4 * formLen f` and `nnfLen f pol ≤ 2 * formLen f`, NNF idempotence,
   and the `check_logical_window` local scaffolding bound `localScaffold ≤ 32 * w + 512`.
2. **Theorem 1.5**:
   - Master Ordered/Set-LK → `tree3_rw_bar` bound `L_RW_A3 N_src w_loc L_leaf ≤ 256 * N_src ^ 3 * S ^ 4`,
     plus the 107-deduction (`< 2^170`) and 123-deduction (`< 2^178`) corpus corollaries.
   - Indexed postorder flat codec (`tree3_flat_proof_codec`) expression bound `flatFormLen ≤ 4 * formLen`
     and tree bound `flatTreeLen ≤ 4 * rawTreeLen + n + (n - 1) * bitlength n`, plus `< 2^186` corollary.
   - Literal-cut two-sided LK simulation bound (`L ≥ 8`, `d = L + 1`):
     `simLines < 16 * d^3`, `simLineLen < 64 * d^2`, total `< 1024 * (L + 1)^5`.
3. **Theorem 1.6**: A4 `Cut+CA` reuse bound, exact crossover inequality, and exponential tree vs.
   linear DAG blowup.
4. **Lemma 8.2 & Theorem 8.3**: Exponential tower conversion bound
   `iterExp r (c * (N + 1) ^ d) ≤ tower (h + r + 2)` for all `h ≥ 3`, `c, N, d < tower h`,
   the exact `h = 5, r = 20` subtotal corollary (`≤ tower 27 < tower 1000`), paper ordered rollup
   `< 2^156`, quadratic initializer `< tower 1001`, and sentinel Gödel code `< tower 1002 < tower 1006`.
-/

namespace ProtocolC.CalculusConversion

/-! ## Section 0: Binary Bitlength and Arithmetic Helpers -/

/-- Exact binary bitlength matching Python's `int.bit_length()`. -/
def bitlength (n : Nat) : Nat :=
  if h : n = 0 then 0 else 1 + bitlength (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem bitlength_zero : bitlength 0 = 0 := by
  unfold bitlength
  simp

theorem bitlength_pos_eq {n : Nat} (hn : 0 < n) :
    bitlength n = 1 + bitlength (n / 2) := by
  conv => lhs; unfold bitlength
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp [hne]

theorem bitlength_one : bitlength 1 = 1 := by
  rw [bitlength_pos_eq (by decide)]
  simp [bitlength_zero]

theorem bitlength_le_self : ∀ n : Nat, bitlength n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst h; simp [bitlength_zero]
    · have hpos : 0 < n := Nat.pos_of_ne_zero h
      rw [bitlength_pos_eq hpos]
      have hdiv : n / 2 < n := Nat.div_lt_self hpos (by decide)
      have hih := ih (n / 2) hdiv
      omega

theorem bitlength_mono : ∀ {a b : Nat}, a ≤ b → bitlength a ≤ bitlength b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    by_cases ha : a = 0
    · subst ha; rw [bitlength_zero]; exact Nat.zero_le _
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
      have hb_pos : 0 < b := Nat.lt_of_lt_of_le ha_pos hab
      rw [bitlength_pos_eq ha_pos, bitlength_pos_eq hb_pos]
      have hdiv_lt : a / 2 < a := Nat.div_lt_self ha_pos (by decide)
      have hdiv_le : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
      exact Nat.add_le_add_left (ih (a / 2) hdiv_lt hdiv_le) 1

theorem lt_two_pow_bitlength : ∀ n : Nat, n < 2 ^ bitlength n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst h; simp [bitlength_zero]
    · have hpos : 0 < n := Nat.pos_of_ne_zero h
      rw [bitlength_pos_eq hpos]
      have hdiv_lt : n / 2 < n := Nat.div_lt_self hpos (by decide)
      have hih := ih (n / 2) hdiv_lt
      rw [Nat.pow_add, Nat.pow_one]
      omega

theorem bitlength_le_of_lt_pow2 : ∀ {k n : Nat}, n < 2 ^ k → bitlength n ≤ k := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0; simp [bitlength_zero]
  | succ k ih =>
    intro n hn
    by_cases h : n = 0
    · subst h; rw [bitlength_zero]; exact Nat.zero_le _
    · have hpos : 0 < n := Nat.pos_of_ne_zero h
      rw [bitlength_pos_eq hpos]
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
      have hdiv : n / 2 < 2 ^ k := by omega
      have hih := ih hdiv
      omega

theorem bitlength_pow2_eq (k : Nat) : bitlength (2 ^ k) = k + 1 := by
  induction k with
  | zero => simp [bitlength_one]
  | succ k ih =>
    have hpos : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
    rw [bitlength_pos_eq hpos]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ]
      exact Nat.mul_div_cancel (2 ^ k) (by decide)
    rw [hdiv, ih]
    omega

theorem lt_two_pow_self : ∀ n : Nat, n < 2 ^ n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
    omega

theorem two_mul_le_two_pow : ∀ {m : Nat}, 2 ≤ m → 2 * m ≤ 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1; decide
    · have hk2 : 2 ≤ k := by omega
      have hih := ih hk2
      have h2 : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k)
        simpa using this
      rw [Nat.pow_succ]
      omega

/-! ## Section 1: Lemma 1.4 — Prefix AST, NNF Length Bounds, and Local Window Scaffolding -/

/-- First-order arithmetic terms in prefix syntax (`0, v<i>., s, +, *`). -/
inductive Term where
  | zero : Term
  | var  : Nat → Term
  | succ : Term → Term
  | add  : Term → Term → Term
  | mul  : Term → Term → Term
  deriving Repr, DecidableEq

/-- Quantified variable tag (`v<i>.` or `V<i>.`). -/
inductive QuantVar where
  | numVar : Nat → QuantVar
  | setVar : Nat → QuantVar
  deriving Repr, DecidableEq

/-- Second-order arithmetic formulas in prefix syntax (`=, m, !, &, |, >, A, E`). -/
inductive Form where
  | eq   : Term → Term → Form
  | mem  : Term → Nat → Form
  | neg  : Form → Form
  | conj : Form → Form → Form
  | disj : Form → Form → Form
  | imp  : Form → Form → Form
  | all  : QuantVar → Form → Form
  | ex   : QuantVar → Form → Form
  deriving Repr, DecidableEq

/-- Exact ASCII length of `encode(t)` from `tree3_recurrence_proof.py`. -/
def termLen : Term → Nat
  | .zero     => 1
  | .var i    => i + 2
  | .succ t   => 1 + termLen t
  | .add a b  => 1 + termLen a + termLen b
  | .mul a b  => 1 + termLen a + termLen b

/-- Exact ASCII length of a quantified variable token `v<i>.` or `V<i>.`. -/
def qvarLen : QuantVar → Nat
  | .numVar i => i + 2
  | .setVar i => i + 2

/-- Exact ASCII length of `encode(f)` from `tree3_recurrence_proof.py`. -/
def formLen : Form → Nat
  | .eq a b     => 1 + termLen a + termLen b
  | .mem a s    => 1 + termLen a + (s + 2)
  | .neg f      => 1 + formLen f
  | .conj a b   => 1 + formLen a + formLen b
  | .disj a b   => 1 + formLen a + formLen b
  | .imp a b    => 1 + formLen a + formLen b
  | .all v f    => 1 + qvarLen v + formLen f
  | .ex v f     => 1 + qvarLen v + formLen f

theorem termLen_pos (t : Term) : 1 ≤ termLen t := by
  cases t <;> simp [termLen] <;> omega

theorem formLen_ge_three (f : Form) : 3 ≤ formLen f := by
  induction f with
  | eq a b =>
    have ha := termLen_pos a
    have hb := termLen_pos b
    simp [formLen]; omega
  | mem a s =>
    have ha := termLen_pos a
    simp [formLen]; omega
  | neg f ih => simp [formLen]; omega
  | conj a b iha ihb => simp [formLen]; omega
  | disj a b iha ihb => simp [formLen]; omega
  | imp a b iha ihb => simp [formLen]; omega
  | all v f ih =>
    cases v <;> simp [formLen, qvarLen] <;> omega
  | ex v f ih =>
    cases v <;> simp [formLen, qvarLen] <;> omega

/-- Exact Negation Normal Form translation `nnf(f, negative)` matching `tree3_rw_bar.py`.
    `pol = false` is positive polarity; `pol = true` is negative polarity. -/
def nnf : Form → Bool → Form
  | .eq a b,   false => .eq a b
  | .eq a b,   true  => .neg (.eq a b)
  | .mem a s,  false => .mem a s
  | .mem a s,  true  => .neg (.mem a s)
  | .neg f,    pol   => nnf f (!pol)
  | .conj a b, false => .conj (nnf a false) (nnf b false)
  | .conj a b, true  => .disj (nnf a true) (nnf b true)
  | .disj a b, false => .disj (nnf a false) (nnf b false)
  | .disj a b, true  => .conj (nnf a true) (nnf b true)
  | .imp a b,  false => .disj (nnf a true) (nnf b false)
  | .imp a b,  true  => .conj (nnf a false) (nnf b true)
  | .all v f,  false => .all v (nnf f false)
  | .all v f,  true  => .ex v (nnf f true)
  | .ex v f,   false => .ex v (nnf f false)
  | .ex v f,   true  => .all v (nnf f true)

/-- Predicate asserting a formula is in Negation Normal Form (no `>` and `!` only on atoms). -/
def isNNF : Form → Bool
  | .eq _ _          => true
  | .mem _ _         => true
  | .neg (.eq _ _)   => true
  | .neg (.mem _ _)  => true
  | .neg _           => false
  | .conj a b        => isNNF a && isNNF b
  | .disj a b        => isNNF a && isNNF b
  | .imp _ _         => false
  | .all _ f         => isNNF f
  | .ex _ f          => isNNF f

theorem nnf_isNNF (f : Form) : ∀ pol : Bool, isNNF (nnf f pol) = true := by
  induction f with
  | eq a b => intro pol; cases pol <;> rfl
  | mem a s => intro pol; cases pol <;> rfl
  | neg f ih => intro pol; exact ih (!pol)
  | conj a b iha ihb => intro pol; cases pol <;> simp [nnf, isNNF, iha, ihb]
  | disj a b iha ihb => intro pol; cases pol <;> simp [nnf, isNNF, iha, ihb]
  | imp a b iha ihb => intro pol; cases pol <;> simp [nnf, isNNF, iha, ihb]
  | all v f ih => intro pol; cases pol <;> simp [nnf, isNNF, ih]
  | ex v f ih => intro pol; cases pol <;> simp [nnf, isNNF, ih]

theorem nnf_idempotent (f : Form) : ∀ pol : Bool, nnf (nnf f pol) false = nnf f pol := by
  induction f with
  | eq a b => intro pol; cases pol <;> rfl
  | mem a s => intro pol; cases pol <;> rfl
  | neg f ih => intro pol; exact ih (!pol)
  | conj a b iha ihb => intro pol; cases pol <;> simp [nnf, iha, ihb]
  | disj a b iha ihb => intro pol; cases pol <;> simp [nnf, iha, ihb]
  | imp a b iha ihb => intro pol; cases pol <;> simp [nnf, iha, ihb]
  | all v f ih => intro pol; cases pol <;> simp [nnf, ih]
  | ex v f ih => intro pol; cases pol <;> simp [nnf, ih]

/-- Encoded ASCII length of `nnf(f, pol)`. -/
def nnfLen (f : Form) (pol : Bool) : Nat :=
  formLen (nnf f pol)

/-- **Lemma 1.4 (Tight NNF Length Bound)**: `3 * |nnf(f, pol)| ≤ 4 * |f|` for all `f, pol`. -/
theorem lemma_1_4_nnf_bound_4_3 (f : Form) :
    ∀ pol : Bool, 3 * nnfLen f pol ≤ 4 * formLen f := by
  induction f with
  | eq a b =>
    intro pol
    have ha := termLen_pos a
    have hb := termLen_pos b
    cases pol <;> simp [nnfLen, nnf, formLen] <;> omega
  | mem a s =>
    intro pol
    have ha := termLen_pos a
    cases pol <;> simp [nnfLen, nnf, formLen] <;> omega
  | neg f ih =>
    intro pol
    have h := ih (!pol)
    simp only [nnfLen, nnf, formLen] at h ⊢
    omega
  | conj a b iha ihb =>
    intro pol
    cases pol
    · have ha := iha false; have hb := ihb false
      simp only [nnfLen, nnf, formLen] at ha hb ⊢; omega
    · have ha := iha true; have hb := ihb true
      simp only [nnfLen, nnf, formLen] at ha hb ⊢; omega
  | disj a b iha ihb =>
    intro pol
    cases pol
    · have ha := iha false; have hb := ihb false
      simp only [nnfLen, nnf, formLen] at ha hb ⊢; omega
    · have ha := iha true; have hb := ihb true
      simp only [nnfLen, nnf, formLen] at ha hb ⊢; omega
  | imp a b iha ihb =>
    intro pol
    cases pol
    · have ha := iha true; have hb := ihb false
      simp only [nnfLen, nnf, formLen] at ha hb ⊢; omega
    · have ha := iha false; have hb := ihb true
      simp only [nnfLen, nnf, formLen] at ha hb ⊢; omega
  | all v f ih =>
    intro pol
    cases pol
    · have hf := ih false
      simp only [nnfLen, nnf, formLen] at hf ⊢; omega
    · have hf := ih true
      simp only [nnfLen, nnf, formLen] at hf ⊢; omega
  | ex v f ih =>
    intro pol
    cases pol
    · have hf := ih false
      simp only [nnfLen, nnf, formLen] at hf ⊢; omega
    · have hf := ih true
      simp only [nnfLen, nnf, formLen] at hf ⊢; omega

/-- **Lemma 1.4 (Doubling Corollary)**: `|nnf(f, pol)| ≤ 2 * |f|` for all `f, pol`. -/
theorem lemma_1_4_nnf_bound_2 (f : Form) (pol : Bool) :
    nnfLen f pol ≤ 2 * formLen f := by
  have h := lemma_1_4_nnf_bound_4_3 f pol
  omega

/-- Source logical rules verified by `check_logical_window` in `tree3_rw_bar.py`. -/
inductive LogicalRule where
  | Wl | Wr | LNeg | RNeg
  | cut
  | RA | LA | RE | LE
  | RImp | LAnd | ROr
  | RAnd | LOr | LImp
  deriving Repr, DecidableEq

/-- Exact number of target `tree3_rw_bar` inferences emitted per logical rule. -/
def targetRuleCount : LogicalRule → Nat
  | .Wl | .Wr | .LNeg | .RNeg => 0
  | .cut | .RA | .LA | .RE | .LE | .RAnd | .LOr | .LImp => 1
  | .RImp | .LAnd | .ROr => 2

theorem targetRuleCount_le_two (r : LogicalRule) : targetRuleCount r ≤ 2 := by
  cases r <;> decide

/-- Encoded length of a serialized formula list `[f_1,...,f_m]` in `tree3_rw_bar.py`. -/
def groupSerializedLen (fs : List (Form × Bool)) : Nat :=
  2 + fs.length + (fs.map (fun p => nnfLen p.1 p.2)).sum

/-- Source-width contribution of a formula list in `audit()` (`sum(len(encode(f)) + 2)`). -/
def groupSourceWidth (fs : List (Form × Bool)) : Nat :=
  (fs.map (fun p => formLen p.1 + 2)).sum

theorem groupSerializedLen_le (fs : List (Form × Bool)) :
    groupSerializedLen fs ≤ 2 * groupSourceWidth fs + 2 := by
  induction fs with
  | nil => simp [groupSerializedLen, groupSourceWidth]
  | cons hd tl ih =>
    simp only [groupSerializedLen, groupSourceWidth, List.length_cons, List.map_cons,
      List.sum_cons] at ih ⊢
    have hhd := lemma_1_4_nnf_bound_2 hd.1 hd.2
    omega

/-- Local scaffolding model for one `check_logical_window` expansion step:
    at most `targetRuleCount r ≤ 2` RW records, each serializing
    `rule[side][data][result]{...}` with rule name ≤ 6 chars and delimiters ≤ 4 chars. -/
structure LocalWindow where
  rule        : LogicalRule
  sideForms   : List (Form × Bool)
  dataForms   : List (Form × Bool)
  resultForms : List (Form × Bool)
  windowWidth : Nat
  hSide       : groupSourceWidth sideForms ≤ windowWidth
  hData       : groupSourceWidth dataForms ≤ windowWidth
  hResult     : groupSourceWidth resultForms ≤ windowWidth

/-- Upper bound on the exact ASCII scaffolding emitted for one `LocalWindow`.
    Each of the ≤ 2 emitted target nodes prints rule tag (≤ 6), `[side]` (plus at most
    one auxiliary formula of width ≤ `2 * windowWidth`), `[data]`, `[result]`, and `{...}` (≤ 4). -/
def localScaffold (W : LocalWindow) : Nat :=
  targetRuleCount W.rule *
    (6 + (groupSerializedLen W.sideForms + 2 * W.windowWidth + 2)
       + groupSerializedLen W.dataForms
       + groupSerializedLen W.resultForms
       + 4)

/-- **Lemma 1.4 (Local `check_logical_window` Scaffolding Bound)**:
    `localScaffold W ≤ 32 * W.windowWidth + 512`. -/
theorem lemma_1_4_local_scaffold (W : LocalWindow) :
    localScaffold W ≤ 32 * W.windowWidth + 512 := by
  unfold localScaffold
  have hr : targetRuleCount W.rule ≤ 2 := targetRuleCount_le_two W.rule
  have hs := groupSerializedLen_le W.sideForms
  have hd := groupSerializedLen_le W.dataForms
  have hres := groupSerializedLen_le W.resultForms
  have hS := W.hSide
  have hD := W.hData
  have hR := W.hResult
  have hnode :
      6 + (groupSerializedLen W.sideForms + 2 * W.windowWidth + 2)
        + groupSerializedLen W.dataForms
        + groupSerializedLen W.resultForms + 4
      ≤ 8 * W.windowWidth + 18 := by omega
  have hmul :
      targetRuleCount W.rule *
        (6 + (groupSerializedLen W.sideForms + 2 * W.windowWidth + 2)
           + groupSerializedLen W.dataForms
           + groupSerializedLen W.resultForms + 4)
      ≤ 2 * (8 * W.windowWidth + 18) :=
    Nat.mul_le_mul hr hnode
  omega

/-! ## Section 2: Theorem 1.5 — Master A3 RW Bound, Flat Codec, and Literal-Cut Simulation -/

/-- Exact A3 local leaf/window ceiling `S = max L_leaf (32 * w_loc + 512)`. -/
def a3Scale (w_loc L_leaf : Nat) : Nat :=
  max L_leaf (32 * w_loc + 512)

/-- Exact A3 master Ordered/Set-LK → `tree3_rw_bar` symbol bound (Equation 1.2). -/
def L_RW_A3 (N_src w_loc L_leaf : Nat) : Nat :=
  let S := a3Scale w_loc L_leaf
  let N_RW := N_src * S
  16 * N_RW * (8 * N_RW * S + 2 * S) * ((S + 2 * N_RW + 2) / 2 + 1)

/-- Parametric version of Equation (1.2) for any explicit scale `S`. -/
def L_RW_A3_param (N_src S : Nat) : Nat :=
  let N_RW := N_src * S
  16 * N_RW * (8 * N_RW * S + 2 * S) * ((S + 2 * N_RW + 2) / 2 + 1)

theorem a3Scale_ge_512 (w_loc L_leaf : Nat) : 512 ≤ a3Scale w_loc L_leaf := by
  unfold a3Scale
  have h1 : 512 ≤ 32 * w_loc + 512 := by omega
  exact Nat.le_trans h1 (Nat.le_max_right L_leaf (32 * w_loc + 512))

/-- Core algebraic inequality for Equation (1.2) valid for all `N_src ≥ 1` and `S ≥ 5`. -/
theorem L_RW_A3_param_le (N_src S : Nat) (hN : 1 ≤ N_src) (hS : 5 ≤ S) :
    L_RW_A3_param N_src S ≤ 256 * N_src ^ 3 * S ^ 4 := by
  unfold L_RW_A3_param
  dsimp only
  generalize hN_def : N_src * S = N
  have hS_le_N : S ≤ N := by
    rw [← hN_def]
    calc S = 1 * S := (Nat.one_mul S).symm
      _ ≤ N_src * S := Nat.mul_le_mul_right S hN
  have hN_ge_5 : 5 ≤ N := Nat.le_trans hS hS_le_N
  -- Step 1: bound the halved unary growth factor cleanly without fractions:
  -- 2 * ((S + 2 * N + 2) / 2 + 1) ≤ S + 2 * N + 4 ≤ 3 * N + 4
  have h2u : 2 * ((S + 2 * N + 2) / 2 + 1) ≤ 3 * N + 4 := by omega
  -- Step 2: rewrite 16 * N = 8 * N * 2 so we can absorb the factor of 2 into h2u
  have hstep1 :
      16 * N * (8 * N * S + 2 * S) * ((S + 2 * N + 2) / 2 + 1)
      ≤ 8 * N * (8 * N * S + 2 * S) * (3 * N + 4) := by
    have hrearr :
        16 * N * (8 * N * S + 2 * S) * ((S + 2 * N + 2) / 2 + 1)
        = 8 * N * (8 * N * S + 2 * S) * (2 * ((S + 2 * N + 2) / 2 + 1)) := by
      have : 16 * N = 8 * N * 2 := by omega
      rw [this]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [hrearr]
    exact Nat.mul_le_mul_left _ h2u
  -- Step 3: factor S out of (8 * N * S + 2 * S) = S * (8 * N + 2)
  have hfacS : 8 * N * S + 2 * S = S * (8 * N + 2) := by
    rw [Nat.mul_add, Nat.mul_comm S (8 * N), Nat.mul_comm S 2]
  -- Step 4: compare (8 * N) * (8 * N + 2) * (3 * N + 4) ≤ 256 * N^3 for N ≥ 5
  have hpoly : 8 * N * (8 * N + 2) * (3 * N + 4) ≤ 256 * N ^ 3 := by
    have hlin : 304 * N + 64 ≤ 64 * (N * N) := by
      have h1 : 320 * N ≤ 64 * (N * N) := by
        calc 320 * N = (64 * 5) * N := rfl
          _ ≤ (64 * N) * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_left 64 hN_ge_5)
          _ = 64 * (N * N) := Nat.mul_assoc 64 N N
      omega
    have hquad : 304 * (N * N) + 64 * N ≤ 64 * (N * N * N) := by
      have hm := Nat.mul_le_mul_right N hlin
      rw [Nat.add_mul] at hm
      have hassoc1 : 304 * N * N = 304 * (N * N) := Nat.mul_assoc 304 N N
      have hassoc2 : 64 * (N * N) * N = 64 * (N * N * N) := Nat.mul_assoc 64 (N * N) N
      rw [hassoc1, hassoc2] at hm
      exact hm
    have hexp :
        8 * N * (8 * N + 2) * (3 * N + 4)
        = 192 * (N * N * N) + (304 * (N * N) + 64 * N) := by
      have h1 : 8 * N * (8 * N + 2) = 64 * (N * N) + 16 * N := by
        rw [Nat.mul_add]
        have ha : 8 * N * (8 * N) = 64 * (N * N) := by
          calc 8 * N * (8 * N) = (8 * 8) * (N * N) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm N 8 N, ← Nat.mul_assoc]
            _ = 64 * (N * N) := rfl
        have hb : 8 * N * 2 = 16 * N := by omega
        rw [ha, hb]
      rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have ha : 64 * (N * N) * (3 * N) = 192 * (N * N * N) := by
        calc 64 * (N * N) * (3 * N) = (64 * 3) * (N * N * N) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (N * N) 3 N, ← Nat.mul_assoc]
          _ = 192 * (N * N * N) := rfl
      have hb : 64 * (N * N) * 4 = 256 * (N * N) := by omega
      have hc : 16 * N * (3 * N) = 48 * (N * N) := by
        calc 16 * N * (3 * N) = (16 * 3) * (N * N) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm N 3 N, ← Nat.mul_assoc]
          _ = 48 * (N * N) := rfl
      have hd : 16 * N * 4 = 64 * N := by omega
      rw [ha, hb, hc, hd]
      omega
    have hpow3 : N ^ 3 = N * N * N := by
      simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
    rw [hexp, hpow3]
    omega
  -- Step 5: combine with S and match 256 * N_src^3 * S^4 = S * (256 * N^3)
  have hstep2 :
      8 * N * (8 * N * S + 2 * S) * (3 * N + 4)
      = S * (8 * N * (8 * N + 2) * (3 * N + 4)) := by
    rw [hfacS]
    simp only [Nat.mul_left_comm, Nat.mul_assoc]
  have hstep3 : S * (256 * N ^ 3) = 256 * N_src ^ 3 * S ^ 4 := by
    rw [← hN_def, Nat.mul_pow]
    have hS4 : S ^ 4 = S * S ^ 3 := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hS4]
    simp only [Nat.mul_left_comm, Nat.mul_assoc]
  calc
    16 * N * (8 * N * S + 2 * S) * ((S + 2 * N + 2) / 2 + 1)
      ≤ 8 * N * (8 * N * S + 2 * S) * (3 * N + 4) := hstep1
    _ = S * (8 * N * (8 * N + 2) * (3 * N + 4)) := hstep2
    _ ≤ S * (256 * N ^ 3) := Nat.mul_le_mul_left S hpoly
    _ = 256 * N_src ^ 3 * S ^ 4 := hstep3

/-- **Theorem 1.5(2) (Master Ordered/Set-LK → `tree3_rw_bar` Bound)**:
    For all `N_src ≥ 1` and all `w_loc, L_leaf`,
    `L_RW_A3 N_src w_loc L_leaf ≤ 256 * N_src ^ 3 * S ^ 4` where `S = max L_leaf (32 * w_loc + 512)`. -/
theorem theorem_1_5_master_A3_bound (N_src w_loc L_leaf : Nat) (hN : 1 ≤ N_src) :
    L_RW_A3 N_src w_loc L_leaf ≤ 256 * N_src ^ 3 * (a3Scale w_loc L_leaf) ^ 4 := by
  have hS : 5 ≤ a3Scale w_loc L_leaf :=
    Nat.le_trans (by decide : 5 ≤ 512) (a3Scale_ge_512 w_loc L_leaf)
  exact L_RW_A3_param_le N_src (a3Scale w_loc L_leaf) hN hS

/-- **Theorem 1.5(2) Corollary (107-Deduction Corpus `< 2^170`)**. -/
theorem theorem_1_5_corpus_107_bound {N_src w_loc L_leaf : Nat}
    (hN1 : 1 ≤ N_src) (hN : N_src < 2 ^ 24) (hS : a3Scale w_loc L_leaf < 2 ^ 22) :
    L_RW_A3 N_src w_loc L_leaf < 2 ^ 170 := by
  have hm := theorem_1_5_master_A3_bound N_src w_loc L_leaf hN1
  have hN3 : N_src ^ 3 < (2 ^ 24) ^ 3 :=
    Nat.pow_lt_pow_left hN (by decide)
  have hS4 : (a3Scale w_loc L_leaf) ^ 4 < (2 ^ 22) ^ 4 :=
    Nat.pow_lt_pow_left hS (by decide)
  have hprod : 256 * N_src ^ 3 * (a3Scale w_loc L_leaf) ^ 4
      < 256 * (2 ^ 24) ^ 3 * (2 ^ 22) ^ 4 := by
    have h1 : 256 * N_src ^ 3 < 256 * (2 ^ 24) ^ 3 :=
      Nat.mul_lt_mul_of_pos_left hN3 (by decide)
    exact Nat.mul_lt_mul'' h1 hS4
  have hcap : 256 * (2 ^ 24) ^ 3 * (2 ^ 22) ^ 4 ≤ 2 ^ 170 := by
    have h256 : (256 : Nat) = 2 ^ 8 := by decide
    rw [h256, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  exact Nat.lt_of_le_of_lt hm (Nat.lt_of_lt_of_le hprod hcap)

/-- **Theorem 1.5(2) Corollary (123-Deduction Corpus `< 2^178`)**. -/
theorem theorem_1_5_corpus_123_bound {N_src w_loc L_leaf : Nat}
    (hN1 : 1 ≤ N_src) (hN : N_src < 2 ^ 24) (hS : a3Scale w_loc L_leaf < 2 ^ 24) :
    L_RW_A3 N_src w_loc L_leaf < 2 ^ 178 := by
  have hm := theorem_1_5_master_A3_bound N_src w_loc L_leaf hN1
  have hN3 : N_src ^ 3 < (2 ^ 24) ^ 3 :=
    Nat.pow_lt_pow_left hN (by decide)
  have hS4 : (a3Scale w_loc L_leaf) ^ 4 < (2 ^ 24) ^ 4 :=
    Nat.pow_lt_pow_left hS (by decide)
  have hprod : 256 * N_src ^ 3 * (a3Scale w_loc L_leaf) ^ 4
      < 256 * (2 ^ 24) ^ 3 * (2 ^ 24) ^ 4 := by
    have h1 : 256 * N_src ^ 3 < 256 * (2 ^ 24) ^ 3 :=
      Nat.mul_lt_mul_of_pos_left hN3 (by decide)
    exact Nat.mul_lt_mul'' h1 hS4
  have hcap : 256 * (2 ^ 24) ^ 3 * (2 ^ 24) ^ 4 ≤ 2 ^ 178 := by
    have h256 : (256 : Nat) = 2 ^ 8 := by decide
    rw [h256, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  exact Nat.lt_of_le_of_lt hm (Nat.lt_of_lt_of_le hprod hcap)

/-! ### Theorem 1.5(3): Flat Postorder Line Codec (`tree3_flat_proof_codec`) -/

/-- Exact printed binary variable length `len(tag + format(j, "b") + ".")`. -/
def flatVarLen (j : Nat) : Nat :=
  (if j = 0 then 1 else bitlength j) + 2

theorem flatVarLen_le_two_mul (j : Nat) : flatVarLen j ≤ 2 * (j + 2) := by
  unfold flatVarLen
  by_cases hj : j = 0
  · subst hj; decide
  · simp only [hj, ↓reduceIte]
    have hbl := bitlength_le_self j
    omega

/-- Exact printed expression length for `print_expression(t)` in `tree3_flat_proof_codec.py`. -/
def flatTermLen : Term → Nat
  | .zero     => 1
  | .var j    => flatVarLen j
  | .succ t   => 3 + flatTermLen t
  | .add a b  => 4 + flatTermLen a + flatTermLen b
  | .mul a b  => 4 + flatTermLen a + flatTermLen b

/-- Exact printed length of a quantified variable token in flat codec. -/
def flatQVarLen : QuantVar → Nat
  | .numVar j => flatVarLen j
  | .setVar j => flatVarLen j

/-- Exact printed expression length for `print_expression(f)` in `tree3_flat_proof_codec.py`. -/
def flatFormLen : Form → Nat
  | .eq a b   => 4 + flatTermLen a + flatTermLen b
  | .mem a s  => 4 + flatTermLen a + flatVarLen s
  | .neg f    => 3 + flatFormLen f
  | .conj a b => 4 + flatFormLen a + flatFormLen b
  | .disj a b => 4 + flatFormLen a + flatFormLen b
  | .imp a b  => 4 + flatFormLen a + flatFormLen b
  | .all v f  => 4 + flatQVarLen v + flatFormLen f
  | .ex v f   => 4 + flatQVarLen v + flatFormLen f

theorem flatTermLen_le_four_mul (t : Term) : flatTermLen t ≤ 4 * termLen t := by
  induction t with
  | zero => decide
  | var j =>
    have h := flatVarLen_le_two_mul j
    simp only [flatTermLen, termLen]; omega
  | succ t ih => simp only [flatTermLen, termLen]; omega
  | add a b iha ihb => simp only [flatTermLen, termLen]; omega
  | mul a b iha ihb => simp only [flatTermLen, termLen]; omega

theorem flatFormLen_le_four_mul (f : Form) : flatFormLen f ≤ 4 * formLen f := by
  induction f with
  | eq a b =>
    have ha := flatTermLen_le_four_mul a
    have hb := flatTermLen_le_four_mul b
    simp only [flatFormLen, formLen]; omega
  | mem a s =>
    have ha := flatTermLen_le_four_mul a
    have hs := flatVarLen_le_two_mul s
    simp only [flatFormLen, formLen]; omega
  | neg f ih => simp only [flatFormLen, formLen]; omega
  | conj a b iha ihb => simp only [flatFormLen, formLen]; omega
  | disj a b iha ihb => simp only [flatFormLen, formLen]; omega
  | imp a b iha ihb => simp only [flatFormLen, formLen]; omega
  | all v f ih =>
    cases v with
    | numVar j =>
      have hj := flatVarLen_le_two_mul j
      simp only [flatFormLen, formLen, flatQVarLen, qvarLen]; omega
    | setVar j =>
      have hj := flatVarLen_le_two_mul j
      simp only [flatFormLen, formLen, flatQVarLen, qvarLen]; omega
  | ex v f ih =>
    cases v with
    | numVar j =>
      have hj := flatVarLen_le_two_mul j
      simp only [flatFormLen, formLen, flatQVarLen, qvarLen]; omega
    | setVar j =>
      have hj := flatVarLen_le_two_mul j
      simp only [flatFormLen, formLen, flatQVarLen, qvarLen]; omega

/-- Abstract unshared `tree3_rw_bar` proof tree storing each node's raw header length,
    flat header length (guaranteed `≤ 4 * rawHeader` by `flatFormLen_le_four_mul`),
    and its list of child subtrees. -/
inductive RWProofTree where
  | node (rawHeader flatHeader : Nat) (hHdr : flatHeader ≤ 4 * rawHeader)
      (children : List RWProofTree) : RWProofTree

/- Number of inference nodes in an unshared proof tree (and forest). -/
mutual
  /-- Number of inference nodes in an unshared proof tree. -/
  def RWProofTree.nodes : RWProofTree → Nat
    | .node _ _ _ cs => 1 + RWProofTree.forestNodes cs

  /-- Total inference nodes across a list of child subtrees. -/
  def RWProofTree.forestNodes : List RWProofTree → Nat
    | []      => 0
    | c :: cs => c.nodes + RWProofTree.forestNodes cs
end

/- Raw unshared ASCII length: header + `{` + `,`-separated child streams + `}`. -/
mutual
  /-- Raw unshared ASCII length of a proof tree. -/
  def RWProofTree.rawLen : RWProofTree → Nat
    | .node rawH _ _ cs =>
        rawH + 2 + (if cs.length = 0 then 0 else cs.length - 1) + RWProofTree.forestRawLen cs

  /-- Total raw unshared ASCII length across a list of child subtrees. -/
  def RWProofTree.forestRawLen : List RWProofTree → Nat
    | []      => 0
    | c :: cs => c.rawLen + RWProofTree.forestRawLen cs
end

/- Flat postorder line length with binary child indices `< totalNodes`. -/
mutual
  /-- Flat postorder line length of a proof tree. -/
  def RWProofTree.flatLen (totalNodes : Nat) : RWProofTree → Nat
    | .node _ flatH _ cs =>
        flatH + 2 + (if cs.length = 0 then 0 else cs.length - 1) + 1
          + cs.length * bitlength totalNodes
          + RWProofTree.forestFlatLen totalNodes cs

  /-- Total flat postorder line length across a list of child subtrees. -/
  def RWProofTree.forestFlatLen (totalNodes : Nat) : List RWProofTree → Nat
    | []      => 0
    | c :: cs => c.flatLen totalNodes + RWProofTree.forestFlatLen totalNodes cs
end

/-- Closed-form flat codec upper bound `4 * L + n + (n - 1) * bitlength n`. -/
def flatCodecBound (L n : Nat) : Nat :=
  4 * L + n + (n - 1) * bitlength n

theorem RWProofTree.nodes_pos (t : RWProofTree) : 1 ≤ t.nodes := by
  cases t with
  | node _ _ _ cs => simp [RWProofTree.nodes]

/- Auxiliary mutual induction for the flat postorder codec bound. -/
mutual
  /-- Tree bound for any global node cap `M`. -/
  theorem RWProofTree.flatLen_le_aux (M : Nat) :
      ∀ (t : RWProofTree),
        t.flatLen M ≤ 4 * t.rawLen + t.nodes + (t.nodes - 1) * bitlength M
    | .node rawH flatH hHdr cs => by
      have hcs := RWProofTree.forestFlatLen_le_aux M cs
      simp only [RWProofTree.flatLen, RWProofTree.rawLen, RWProofTree.nodes]
      have hsub : 1 + RWProofTree.forestNodes cs - 1 = RWProofTree.forestNodes cs := by omega
      rw [hsub]
      omega

  /-- Forest bound for any global node cap `M`. -/
  theorem RWProofTree.forestFlatLen_le_aux (M : Nat) :
      ∀ (cs : List RWProofTree),
        RWProofTree.forestFlatLen M cs + cs.length * bitlength M
          ≤ 4 * RWProofTree.forestRawLen cs
            + RWProofTree.forestNodes cs
            + RWProofTree.forestNodes cs * bitlength M
    | [] => by simp [RWProofTree.forestFlatLen, RWProofTree.forestRawLen, RWProofTree.forestNodes]
    | c :: rest => by
      have hc := RWProofTree.flatLen_le_aux M c
      have hrest := RWProofTree.forestFlatLen_le_aux M rest
      have hcpos : 1 ≤ c.nodes := c.nodes_pos
      simp only [RWProofTree.forestFlatLen, RWProofTree.forestRawLen, RWProofTree.forestNodes,
        List.length_cons]
      have hmul_c : (c.nodes - 1) * bitlength M + bitlength M = c.nodes * bitlength M := by
        have h1 : c.nodes - 1 + 1 = c.nodes := by omega
        rw [← Nat.add_one_mul, h1]
      have hmul_sum :
          (c.nodes + RWProofTree.forestNodes rest) * bitlength M
          = c.nodes * bitlength M + RWProofTree.forestNodes rest * bitlength M :=
        Nat.add_mul ..
      have hmul_len : (rest.length + 1) * bitlength M = rest.length * bitlength M + bitlength M :=
        Nat.add_one_mul rest.length (bitlength M)
      rw [hmul_sum, hmul_len]
      omega
end

/-- **Theorem 1.5(3) (Flat Postorder Codec Bound)**:
    `flatLen ≤ 4 * L + n + (n - 1) * bitlength n`. -/
theorem theorem_1_5_flat_codec_bound (t : RWProofTree) :
    t.flatLen t.nodes ≤ flatCodecBound t.rawLen t.nodes :=
  t.flatLen_le_aux t.nodes

/-- **Theorem 1.5(3) Corollary (`< 2^186` for the 113/123-deduction corpus)**:
    Whenever `L < 2^178` and `1 ≤ n ≤ L`, `flatCodecBound L n < 2^186`. -/
theorem theorem_1_5_flat_corpus_bound {L n : Nat} (hL : L < 2 ^ 178) (hn : n ≤ L) :
    flatCodecBound L n < 2 ^ 186 := by
  unfold flatCodecBound
  have hn_lt : n < 2 ^ 178 := Nat.lt_of_le_of_lt hn hL
  have hbl : bitlength n ≤ 178 := bitlength_le_of_lt_pow2 hn_lt
  have h1 : (n - 1) * bitlength n ≤ n * 178 :=
    Nat.mul_le_mul (Nat.sub_le n 1) hbl
  have h2 : 4 * L + n + (n - 1) * bitlength n ≤ 183 * L := by omega
  have h3 : 183 * L < 183 * 2 ^ 178 := Nat.mul_lt_mul_of_pos_left hL (by decide)
  have h4 : 183 * 2 ^ 178 ≤ 2 ^ 186 := by
    have h256 : 183 ≤ 2 ^ 8 := by decide
    calc 183 * 2 ^ 178 ≤ 2 ^ 8 * 2 ^ 178 := Nat.mul_le_mul_right _ h256
      _ = 2 ^ 186 := by rw [← Nat.pow_add]
  exact Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le h3 h4)

/-! ### Theorem 1.5(4): Literal-Cut Two-Sided LK Simulation Bound -/

/-- Lines emitted per simulated cut block at `d = L + 1` (`s_max = 2 * d + 2`). -/
def cutBlockLines (d : Nat) : Nat :=
  let s := 2 * d + 2
  2 + 2 * d + 1 + s * (s - 1) / 2 + s

/-- Lines emitted per simulated identity block at `d = L + 1`. -/
def idBlockLines (d : Nat) : Nat :=
  1 + d + d * (d - 1) / 2

theorem cutBlockLines_closed (d : Nat) : cutBlockLines d = 2 * d ^ 2 + 7 * d + 6 := by
  unfold cutBlockLines
  dsimp only
  have hdiv : (2 * d + 2) * (2 * d + 1) / 2 = (d + 1) * (2 * d + 1) := by
    have h2 : 2 * d + 2 = 2 * (d + 1) := by omega
    have hmul : (2 * d + 2) * (2 * d + 1) = 2 * ((d + 1) * (2 * d + 1)) := by
      rw [h2, Nat.mul_assoc]
    rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
  have hsub : 2 * d + 2 - 1 = 2 * d + 1 := by omega
  rw [hsub, hdiv]
  have hpow : d ^ 2 = d * d := by rw [Nat.pow_two]
  rw [hpow]
  have hexp : (d + 1) * (2 * d + 1) = 2 * (d * d) + 3 * d + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have hcomm : d * (2 * d) = 2 * (d * d) := by
      rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
    rw [hcomm]
    omega
  rw [hexp]
  omega

theorem cutBlockLines_lt {d : Nat} (hd : 9 ≤ d) : cutBlockLines d < 16 * d ^ 2 := by
  rw [cutBlockLines_closed, Nat.pow_two]
  have h1 : 14 * (d * d) ≥ 14 * (9 * d) := by
    have : 9 * d ≤ d * d := Nat.mul_le_mul_right d hd
    exact Nat.mul_le_mul_left 14 this
  omega

theorem idBlockLines_lt {d : Nat} (hd : 9 ≤ d) : idBlockLines d < 16 * d ^ 2 := by
  unfold idBlockLines
  rw [Nat.pow_two]
  have h1 : d * (d - 1) / 2 ≤ d * d := by
    have : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le d 1)
    exact Nat.le_trans (Nat.div_le_self _ 2) this
  have h2 : 9 * d ≤ d * d := Nat.mul_le_mul_right d hd
  omega

/-- Bitlength of the line-count cap `16 * d^3` is at most `5 + 3 * d` for all `d`. -/
theorem bitlength_simLines_cap (d : Nat) :
    bitlength (16 * d ^ 3) ≤ 5 + 3 * d := by
  apply bitlength_le_of_lt_pow2
  have hlt : d < 2 ^ d := lt_two_pow_self d
  have hlt3 : d ^ 3 < (2 ^ d) ^ 3 := Nat.pow_lt_pow_left hlt (by decide)
  have hpow3 : (2 ^ d) ^ 3 = 2 ^ (3 * d) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  rw [hpow3] at hlt3
  have h16 : (16 : Nat) = 2 ^ 4 := by decide
  calc
    16 * d ^ 3 < 16 * 2 ^ (3 * d) := Nat.mul_lt_mul_of_pos_left hlt3 (by decide)
    _ = 2 ^ (4 + 3 * d) := by rw [h16, ← Nat.pow_add]
    _ ≤ 2 ^ (5 + 3 * d) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Worst-case total lines across at most `L` source nodes (`d = L + 1`). -/
def litCutSimLines (L : Nat) : Nat :=
  L * cutBlockLines (L + 1)

/-- Worst-case character width of a simulated literal-cut line at length `L`. -/
def litCutSimLineLen (L : Nat) : Nat :=
  let d := L + 1
  (2 * d + 2) * (4 * L + 1) + (4 * L + 2) + 3 * bitlength (16 * d ^ 3) + 21

/-- **Theorem 1.5(4) (Literal-Cut Two-Sided LK Simulation Bounds)**:
    For all `L ≥ 8` (`d = L + 1`),
    `lines < 16 * d^3`, `lineLen < 64 * d^2`, and `lines * lineLen < 1024 * (L + 1)^5`. -/
theorem theorem_1_5_lit_cut_lines {L : Nat} (hL : 8 ≤ L) :
    litCutSimLines L < 16 * (L + 1) ^ 3 := by
  unfold litCutSimLines
  have hd : 9 ≤ L + 1 := by omega
  have hblk := cutBlockLines_lt hd
  have h1 : L * cutBlockLines (L + 1) ≤ (L + 1) * cutBlockLines (L + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_succ L)
  have h2 : (L + 1) * cutBlockLines (L + 1) < (L + 1) * (16 * (L + 1) ^ 2) :=
    Nat.mul_lt_mul_of_pos_left hblk (by omega)
  have h3 : (L + 1) * (16 * (L + 1) ^ 2) = 16 * (L + 1) ^ 3 := by
    rw [Nat.pow_succ (L + 1) 2]
    rw [Nat.mul_left_comm (L + 1) 16 ((L + 1) ^ 2), Nat.mul_comm (L + 1) ((L + 1) ^ 2)]
  rw [h3] at h2
  exact Nat.lt_of_le_of_lt h1 h2

theorem theorem_1_5_lit_cut_lineLen {L : Nat} (hL : 8 ≤ L) :
    litCutSimLineLen L < 64 * (L + 1) ^ 2 := by
  unfold litCutSimLineLen
  dsimp only
  generalize hd_def : L + 1 = d
  have hd : 9 ≤ d := by omega
  have hbl : bitlength (16 * d ^ 3) ≤ 5 + 3 * d := bitlength_simLines_cap d
  have h4L : 4 * L + 1 ≤ 4 * d := by omega
  have hterm1 : (2 * d + 2) * (4 * L + 1) ≤ (2 * d + 2) * (4 * d) :=
    Nat.mul_le_mul_left _ h4L
  have hexp1 : (2 * d + 2) * (4 * d) = 8 * (d * d) + 8 * d := by
    rw [Nat.add_mul]
    have ha : 2 * d * (4 * d) = 8 * (d * d) := by
      calc 2 * d * (4 * d) = (2 * 4) * (d * d) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm d 4 d, ← Nat.mul_assoc]
        _ = 8 * (d * d) := rfl
    have hb : 2 * (4 * d) = 8 * d := by omega
    rw [ha, hb]
  have hpow2 : d ^ 2 = d * d := Nat.pow_two d
  have hdd : 9 * d ≤ d * d := Nat.mul_le_mul_right d hd
  rw [hpow2]
  omega

theorem theorem_1_5_lit_cut_total {L : Nat} (hL : 8 ≤ L) :
    litCutSimLines L * litCutSimLineLen L < 1024 * (L + 1) ^ 5 := by
  have h1 := theorem_1_5_lit_cut_lines hL
  have h2 := theorem_1_5_lit_cut_lineLen hL
  have hprod := Nat.mul_lt_mul'' h1 h2
  have hcomb : 16 * (L + 1) ^ 3 * (64 * (L + 1) ^ 2) = 1024 * (L + 1) ^ 5 := by
    have hpow : (L + 1) ^ 3 * (L + 1) ^ 2 = (L + 1) ^ 5 := (Nat.pow_add (L + 1) 3 2).symm
    calc
      16 * (L + 1) ^ 3 * (64 * (L + 1) ^ 2)
        = (16 * 64) * ((L + 1) ^ 3 * (L + 1) ^ 2) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = 1024 * (L + 1) ^ 5 := by rw [hpow]
  rw [hcomb] at hprod
  exact hprod

/-! ## Section 3: Theorem 1.6 — A4 `Cut+CA` Reuse Bound & Crossover -/

/-- Per-instantiation RW cost under root `Cut + CA`:
    identity/cut elimination (`2 |Λ|^2`) + specialization (`4 c_sub |Λ|`)
    + CA witness (`|φ_CA|`) + instantiation window (`4 |Λ|`). -/
def a4PerUseCost (lamLen c_sub caLen : Nat) : Nat :=
  2 * lamLen ^ 2 + 4 * c_sub * lamLen + caLen + 4 * lamLen

/-- Closed-form A4 `Cut+CA` reuse bound from Theorem 1.6(2). -/
def L_Cut_RW (S_Lambda N_main lamLen k c_sub caLen : Nat) : Nat :=
  S_Lambda + N_main * lamLen + k * a4PerUseCost lamLen c_sub caLen

/-- Unshared macro-inlining cost for `k` invocations of `Λ` in context `W_ctx`. -/
def L_inline (S_Lambda n_Lambda W_ctx k c_sub : Nat) : Nat :=
  k * (c_sub * S_Lambda + n_Lambda * W_ctx)

/-- **Theorem 1.6(2) (A4 Cut+CA Reuse Bound)**:
    Given one closed proof of `Λ` (`≤ S_Lambda`), context-carry across `N_main` nodes
    (`≤ N_main * lamLen`), and `k` instantiation sites each bounded by `a4PerUseCost`,
    the total RW proof length is bounded by `L_Cut_RW`. -/
theorem theorem_1_6_cut_ca_bound
    {proofLam ctxCarry : Nat} {siteCosts : List Nat}
    {S_Lambda N_main lamLen c_sub caLen : Nat}
    (hLam : proofLam ≤ S_Lambda)
    (hCtx : ctxCarry ≤ N_main * lamLen)
    (hSites : ∀ c ∈ siteCosts, c ≤ a4PerUseCost lamLen c_sub caLen) :
    proofLam + ctxCarry + siteCosts.sum
      ≤ L_Cut_RW S_Lambda N_main lamLen siteCosts.length c_sub caLen := by
  unfold L_Cut_RW
  have hsum : siteCosts.sum ≤ siteCosts.length * a4PerUseCost lamLen c_sub caLen := by
    induction siteCosts with
    | nil => simp
    | cons x xs ih =>
      simp only [List.sum_cons, List.length_cons]
      have hx := hSites x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hSites y (List.mem_cons_of_mem x hy))
      rw [Nat.add_one_mul]
      omega
  omega

/-- **Theorem 1.6(2) (Exact Crossover Inequality)**:
    Root `Cut+CA` strictly beats unshared macro-inlining iff
    `S_Lambda + N_main * lamLen + k * perUse < k * (c_sub * S_Lambda + n_Lambda * W_ctx)`. -/
theorem theorem_1_6_crossover_iff
    (S_Lambda N_main lamLen n_Lambda W_ctx k c_sub caLen : Nat) :
    L_Cut_RW S_Lambda N_main lamLen k c_sub caLen
      < L_inline S_Lambda n_Lambda W_ctx k c_sub
    ↔ S_Lambda + N_main * lamLen + k * a4PerUseCost lamLen c_sub caLen
      < k * (c_sub * S_Lambda + n_Lambda * W_ctx) :=
  Iff.rfl

/-- **Theorem 1.6(2) (Sufficient Crossover Criterion)**:
    Whenever `k * c_sub * S_Lambda > S_Lambda + N_main * lamLen` AND
    the per-use `Cut+CA` overhead fits inside the context-carry savings
    `a4PerUseCost lamLen c_sub caLen ≤ n_Lambda * W_ctx`,
    `L_Cut_RW < L_inline` holds strictly! -/
theorem theorem_1_6_crossover_sufficient
    {S_Lambda N_main lamLen n_Lambda W_ctx k c_sub caLen : Nat}
    (hMain : S_Lambda + N_main * lamLen < k * (c_sub * S_Lambda))
    (hPerUse : a4PerUseCost lamLen c_sub caLen ≤ n_Lambda * W_ctx) :
    L_Cut_RW S_Lambda N_main lamLen k c_sub caLen
      < L_inline S_Lambda n_Lambda W_ctx k c_sub := by
  unfold L_Cut_RW L_inline
  rw [Nat.mul_add]
  have h2 : k * a4PerUseCost lamLen c_sub caLen ≤ k * (n_Lambda * W_ctx) :=
    Nat.mul_le_mul_left k hPerUse
  omega

/-- **Theorem 1.6(1) (Exponential Tree vs. Linear DAG)**:
    Unshared nesting of fanout `m` across `h` levels has size `≥ m ^ h`, whereas DAG sharing
    has `h + 1` nodes, and `h + 1 ≤ m ^ h` for all `m ≥ 2` (strict `<` for `h ≥ 2`). -/
def nestedTreeSize (m : Nat) : Nat → Nat
  | 0     => 1
  | h + 1 => 1 + m * nestedTreeSize m h

theorem nestedTreeSize_ge_pow (m h : Nat) : m ^ h ≤ nestedTreeSize m h := by
  induction h with
  | zero => simp [nestedTreeSize]
  | succ h ih =>
    simp only [nestedTreeSize, Nat.pow_succ, Nat.mul_comm (m ^ h) m]
    have hm := Nat.mul_le_mul_left m ih
    omega

theorem dag_lt_nestedTree {m h : Nat} (hm : 2 ≤ m) (hh : 2 ≤ h) :
    h + 1 < m ^ h := by
  induction h with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1
      have hm2 : 4 ≤ m * m := Nat.mul_le_mul hm hm
      have hpow : m ^ 2 = m * m := Nat.pow_two m
      rw [hpow]; omega
    · have hih := ih (by omega)
      have hge1 : 1 ≤ m ^ k := Nat.pow_pos (by omega)
      rw [Nat.pow_succ]
      have h2m : 2 * m ^ k ≤ m ^ k * m := by
        rw [Nat.mul_comm (m ^ k) m]
        exact Nat.mul_le_mul_right (m ^ k) hm
      omega

/-! ## Section 4: Lemma 8.2 (Exponential Tower Conversion Bound) & Theorem 8.3 Arithmetic -/

/-- Base-2 exponential tower: `tower 0 = 1`, `tower (k + 1) = 2 ^ (tower k)`. -/
def tower : Nat → Nat
  | 0     => 1
  | k + 1 => 2 ^ tower k

/-- Iterated base-2 exponentiation: `iterExp 0 x = x`, `iterExp (r + 1) x = 2 ^ (iterExp r x)`. -/
def iterExp : Nat → Nat → Nat
  | 0,     x => x
  | r + 1, x => 2 ^ iterExp r x

theorem tower_zero : tower 0 = 1 := rfl
theorem tower_one : tower 1 = 2 := rfl
theorem tower_two : tower 2 = 4 := rfl
theorem tower_three : tower 3 = 16 := rfl
theorem tower_four : tower 4 = 65536 := by
  simp [tower]

theorem tower_pos (k : Nat) : 0 < tower k := by
  cases k with
  | zero => decide
  | succ k => exact Nat.pow_pos (by decide)

theorem tower_lt_succ (k : Nat) : tower k < tower (k + 1) := by
  simp only [tower]
  exact lt_two_pow_self (tower k)

theorem tower_strictMono {a b : Nat} (h : a < b) : tower a < tower b := by
  induction h with
  | refl => exact tower_lt_succ a
  | step _ ih => exact Nat.lt_trans ih (tower_lt_succ _)

theorem tower_mono {a b : Nat} (h : a ≤ b) : tower a ≤ tower b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (tower_strictMono hlt)

theorem iterExp_mono (r : Nat) {a b : Nat} (h : a ≤ b) : iterExp r a ≤ iterExp r b := by
  induction r with
  | zero => exact h
  | succ r ih =>
    simp only [iterExp]
    exact Nat.pow_le_pow_right (by decide) ih

theorem iterExp_strictMono (r : Nat) {a b : Nat} (h : a < b) : iterExp r a < iterExp r b := by
  induction r with
  | zero => exact h
  | succ r ih =>
    simp only [iterExp]
    exact Nat.pow_lt_pow_right (by decide) ih

theorem iterExp_tower (r k : Nat) : iterExp r (tower k) = tower (k + r) := by
  induction r with
  | zero => simp [iterExp]
  | succ r ih =>
    simp only [iterExp, ih, Nat.add_succ]
    rfl

/-- Base case (`r = 0`) of Lemma 8.2: for `h ≥ 3` and `c, N, d < tower h`,
    `c * (N + 1) ^ d < tower (h + 2)`. -/
theorem lemma_8_2_base {h c N d : Nat} (hh : 3 ≤ h)
    (hc : c < tower h) (hN : N < tower h) (hd : d < tower h) :
    c * (N + 1) ^ d < tower (h + 2) := by
  -- Write h = k + 1 with k ≥ 2 so tower h = 2 ^ m where m = tower k ≥ 4.
  cases h with
  | zero => omega
  | succ k =>
    have hk : 2 ≤ k := by omega
    have hm_ge_4 : 4 ≤ tower k := by
      have := tower_mono hk
      simpa [tower_two] using this
    have hth : tower (k + 1) = 2 ^ tower k := rfl
    rw [hth] at hc hN hd
    change c * (N + 1) ^ d < 2 ^ (2 ^ (2 ^ tower k))
    generalize tower k = m at hm_ge_4 hc hN hd ⊢
    have hN1 : N + 1 ≤ 2 ^ m := hN
    have hd1 : d + 1 ≤ 2 ^ m := hd
    -- c * (N + 1) ^ d < 2^m * (2^m)^d = 2^(m * (d + 1))
    have hpow_le : (N + 1) ^ d ≤ (2 ^ m) ^ d := Nat.pow_le_pow_left hN1 d
    have hmul_lt : c * (N + 1) ^ d < 2 ^ m * (2 ^ m) ^ d := by
      have hpos : 0 < (2 ^ m) ^ d := Nat.pow_pos (Nat.pow_pos (by decide))
      calc
        c * (N + 1) ^ d ≤ c * (2 ^ m) ^ d := Nat.mul_le_mul_left c hpow_le
        _ < 2 ^ m * (2 ^ m) ^ d := Nat.mul_lt_mul_of_pos_right hc hpos
    have hcombine : 2 ^ m * (2 ^ m) ^ d = 2 ^ (m * (d + 1)) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hcombine] at hmul_lt
    -- Bound exponent: m * (d + 1) ≤ m * 2^m ≤ 2^m * 2^m = 2^(2*m) ≤ 2^(2^m)
    have hexp_le : m * (d + 1) ≤ 2 ^ (2 ^ m) := by
      have h1 : m * (d + 1) ≤ m * 2 ^ m := Nat.mul_le_mul_left m hd1
      have h2 : m ≤ 2 ^ m := Nat.le_of_lt (lt_two_pow_self m)
      have h3 : m * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) h2
      have h4 : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by
        rw [← Nat.pow_add, Nat.two_mul]
      have h5 : 2 * m ≤ 2 ^ m := two_mul_le_two_pow (by omega)
      have h6 : 2 ^ (2 * m) ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide) h5
      omega
    have hfinal : 2 ^ (m * (d + 1)) ≤ 2 ^ (2 ^ (2 ^ m)) :=
      Nat.pow_le_pow_right (by decide) hexp_le
    exact Nat.lt_of_lt_of_le hmul_lt hfinal

/-- **Lemma 8.2 (Exponential Tower Conversion Bound — Strict Form)**:
    For all `h ≥ 3`, `c, N, d < tower h`, and `r : Nat`,
    `iterExp r (c * (N + 1) ^ d) < tower (h + r + 2)`. -/
theorem lemma_8_2_tower_conversion_lt {h c N d : Nat} (r : Nat)
    (hh : 3 ≤ h) (hc : c < tower h) (hN : N < tower h) (hd : d < tower h) :
    iterExp r (c * (N + 1) ^ d) < tower (h + r + 2) := by
  have hbase := lemma_8_2_base hh hc hN hd
  have hstep := iterExp_strictMono r hbase
  rw [iterExp_tower] at hstep
  have hidx : h + 2 + r = h + r + 2 := by omega
  rw [hidx] at hstep
  exact hstep

/-- **Lemma 8.2 (Exponential Tower Conversion Bound — Manuscript Form)**:
    For all `h ≥ 3`, `c, N, d < tower h`, and `r : Nat`,
    `iterExp r (c * (N + 1) ^ d) ≤ tower (h + r + 2)`. -/
theorem lemma_8_2_tower_conversion {h c N d : Nat} (r : Nat)
    (hh : 3 ≤ h) (hc : c < tower h) (hN : N < tower h) (hd : d < tower h) :
    iterExp r (c * (N + 1) ^ d) ≤ tower (h + r + 2) :=
  Nat.le_of_lt (lemma_8_2_tower_conversion_lt r hh hc hN hd)

/-- **Theorem 8.3(i) Paper Ordered Rollup**:
    `2^155 + 2^34 + 2^69 + 2^33 + 2^80 + 2^69 + 2^85 + 2^92 + 2^26 + 2^33 < 2^156`. -/
theorem theorem_8_3_paper_ordered_rollup :
    2 ^ 155 + 2 ^ 34 + 2 ^ 69 + 2 ^ 33 + 2 ^ 80 + 2 ^ 69 + 2 ^ 85 + 2 ^ 92 + 2 ^ 26 + 2 ^ 33
      < 2 ^ 156 := by
  have hle : ∀ k, k ≤ 92 → 2 ^ k ≤ 2 ^ 92 := fun k hk => Nat.pow_le_pow_right (by decide) hk
  have h34 := hle 34 (by decide)
  have h69 := hle 69 (by decide)
  have h33 := hle 33 (by decide)
  have h80 := hle 80 (by decide)
  have h85 := hle 85 (by decide)
  have h26 := hle 26 (by decide)
  have h9 : 9 * 2 ^ 92 < 2 ^ 155 := by
    have h16 : 9 * 2 ^ 92 < 2 ^ 4 * 2 ^ 92 :=
      Nat.mul_lt_mul_of_pos_right (by decide : 9 < 2 ^ 4) (Nat.pow_pos (by decide))
    have h96 : 2 ^ 4 * 2 ^ 92 ≤ 2 ^ 155 := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    exact Nat.lt_of_lt_of_le h16 h96
  have h156 : 2 ^ 156 = 2 ^ 155 * 2 := Nat.pow_succ 2 155
  omega

theorem tower_succ (k : Nat) : tower (k + 1) = 2 ^ tower k := rfl

private theorem two_pow_mul_pow_eq (a b c d : Nat) (h : a + b * c = d) :
    2 ^ a * (2 ^ b) ^ c = 2 ^ d := by
  rw [← Nat.pow_mul, ← Nat.pow_add, h]

/-- **Theorem 8.3(ii) Exact Base Parameter Bound**:
    With `c = 2^186`, `N < 2^156`, `d = 5`, we have `c * (N + 1)^d < 2^967 < tower 5`. -/
theorem theorem_8_3_base_lt_tower5 {N : Nat} (hN : N < 2 ^ 156) :
    2 ^ 186 * (N + 1) ^ 5 < 2 ^ 967 ∧ 2 ^ 967 < tower 5 := by
  constructor
  · have hN1 : N + 1 ≤ 2 ^ 156 := hN
    have h5 : (N + 1) ^ 5 ≤ (2 ^ 156) ^ 5 := Nat.pow_le_pow_left hN1 5
    have hmul : 2 ^ 186 * (N + 1) ^ 5 ≤ 2 ^ 186 * (2 ^ 156) ^ 5 :=
      Nat.mul_le_mul_left _ h5
    have h966 : 2 ^ 186 * (2 ^ 156) ^ 5 = 2 ^ 966 :=
      two_pow_mul_pow_eq 186 156 5 966 (by decide)
    have hlt : 2 ^ 966 < 2 ^ 967 := Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.lt_of_le_of_lt (Nat.le_trans hmul (Nat.le_of_eq h966)) hlt
  · rw [show (5 : Nat) = 4 + 1 from rfl, tower_succ]
    have hlt : 967 < tower 4 := by rw [tower_four]; omega
    exact Nat.pow_lt_pow_right (by decide) hlt

/-- **Theorem 8.3(iii) Exact Subtotal Corollary (`h = 5, r = 20`)**:
    For `c = 2^186`, `N < 2^156`, `d = 5`,
    `iterExp 20 (c * (N + 1)^d) ≤ tower 27` and `tower 27 < tower 1000`. -/
theorem theorem_8_3_subtotal_corollary {N : Nat} (hN : N < 2 ^ 156) :
    iterExp 20 (2 ^ 186 * (N + 1) ^ 5) ≤ tower 27 ∧ tower 27 < tower 1000 := by
  have ht5 : tower 5 = 2 ^ tower 4 := rfl
  have hc5 : 2 ^ 186 < tower 5 := by
    rw [ht5]
    have hlt : 186 < tower 4 := by rw [tower_four]; omega
    exact Nat.pow_lt_pow_right (by decide) hlt
  have hN5 : N < tower 5 := by
    have h156 : 2 ^ 156 < tower 5 := by
      rw [ht5]
      have hlt : 156 < tower 4 := by rw [tower_four]; omega
      exact Nat.pow_lt_pow_right (by decide) hlt
    exact Nat.lt_trans hN h156
  have hd5 : 5 < tower 5 := by
    have h5lt : 5 < 2 ^ 186 := by
      have h3 : 5 < 2 ^ 3 := by decide
      exact Nat.lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.lt_trans h5lt hc5
  constructor
  · exact lemma_8_2_tower_conversion 20 (by omega : 3 ≤ 5) hc5 hN5 hd5
  · exact tower_strictMono (by omega : 27 < 1000)

/-- **Theorem 1.3 / Theorem 8.3 Startup & Sentinel Gödel Code Bounds**:
    For any `L_full ≤ tower 1000`:
    1. Quadratic initializer: `1024 * L_full ^ 2 < tower 1001`.
    2. Sentinel Gödel code: `2 ^ (8 * L_full + 1) < tower 1002 < tower 1006`. -/
theorem eight_mul_add_one_lt_pow2 : ∀ {x : Nat}, 6 ≤ x → 8 * x + 1 < 2 ^ x := by
  intro x hx
  induction x with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 6
    · have hk5 : k = 5 := by omega
      subst hk5; decide
    · have hih := ih (by omega)
      rw [Nat.pow_succ 2 k]
      omega

theorem sentinel_godel_bound_gen {k L_full : Nat} (hk : 3 ≤ k) (hL : L_full ≤ tower k) :
    2 ^ (8 * L_full + 1) < tower (k + 2) := by
  have htk_ge : 6 ≤ tower k :=
    Nat.le_trans (by decide : 6 ≤ 16) (tower_three ▸ tower_mono hk)
  have hexp : 8 * L_full + 1 < tower (k + 1) := by
    rw [tower_succ]
    have h1 : 8 * L_full + 1 ≤ 8 * tower k + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 8 hL) 1
    exact Nat.lt_of_le_of_lt h1 (eight_mul_add_one_lt_pow2 htk_ge)
  rw [show k + 2 = (k + 1) + 1 from rfl, tower_succ]
  exact Nat.pow_lt_pow_right (by decide) hexp

theorem theorem_8_3_sentinel_godel_bound {L_full : Nat} (hL : L_full ≤ tower 1000) :
    2 ^ (8 * L_full + 1) < tower 1002 ∧ tower 1002 < tower 1006 :=
  ⟨sentinel_godel_bound_gen (by omega : 3 ≤ 1000) hL,
   tower_strictMono (by omega : 1002 < 1006)⟩

theorem quad_init_lt_pow2 : ∀ {x : Nat}, 20 ≤ x → 1024 * x ^ 2 < 2 ^ x := by
  intro x hx
  induction x with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 20
    · have hk19 : k = 19 := by omega
      subst hk19; decide
    · have hk20 : 20 ≤ k := by omega
      have hih := ih hk20
      have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]
        have h1 : 2 * k + 1 ≤ k * k := by
          have : 20 * k ≤ k * k := Nat.mul_le_mul_right k hk20
          omega
        simp only [Nat.mul_add, Nat.add_mul]
        omega
      rw [Nat.pow_succ 2 k]
      have hmul : 1024 * (k + 1) ^ 2 ≤ 1024 * (2 * k ^ 2) := Nat.mul_le_mul_left 1024 hsq
      omega

theorem quadratic_initializer_gen {k L_full : Nat} (hk : 4 ≤ k) (hL : L_full ≤ tower k) :
    1024 * L_full ^ 2 < tower (k + 1) := by
  have htk_ge : 20 ≤ tower k :=
    Nat.le_trans (by decide : 20 ≤ 65536) (tower_four ▸ tower_mono hk)
  have hsq : L_full ^ 2 ≤ (tower k) ^ 2 := Nat.pow_le_pow_left hL 2
  have h1 : 1024 * L_full ^ 2 ≤ 1024 * (tower k) ^ 2 := Nat.mul_le_mul_left 1024 hsq
  rw [tower_succ]
  exact Nat.lt_of_le_of_lt h1 (quad_init_lt_pow2 htk_ge)

theorem theorem_8_3_quadratic_initializer {L_full : Nat} (hL : L_full ≤ tower 1000) :
    1024 * L_full ^ 2 < tower 1001 :=
  quadratic_initializer_gen (by omega : 4 ≤ 1000) hL

end ProtocolC.CalculusConversion
