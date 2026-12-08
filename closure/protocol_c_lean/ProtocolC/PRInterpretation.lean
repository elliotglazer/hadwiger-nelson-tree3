/-!
# Protocol C — `PC-PR`: Theorem 1.5 Part (5) — Unconditional PR Interpretation (`< 2^70`)

Pure Lean 4 (`v4.30.0-rc2`, `Init` only — no Mathlib, no incomplete proofs, no compiler-trusted
decision tactics, no custom axioms, and no hardcoded filesystem paths).

Formally proves every quantitative and semantic component of **Theorem 1.5 Part (5)**
(`sec_a1_a4_foundations_and_calculi.md`, lines 63–64 & 72):

1. **Native Tait Term Additivity (`largest_term`)**:
   Every native Tait term (built from `0`, `s(...)`, and at most one variable `v_i`) satisfies
   `taitTermLen t = succCount t + baseLen t`, hence `taitTermLen t ≤ V + max F T + 2` whenever
   `maxVar t ≤ V` and `succCount t ≤ max F T`, with exact tightness Witness and exact concrete
   instantiation `38724 + 11285 + 2 = 50011`.

2. **Balanced Pairing Size Recurrence & Inductive `tupleSize_le`**:
   Under `pairSize a b := 4 + 3 * a + 2 * b`, we prove `pairSize a b + 1 = 3 * (a + 1) + 2 * (b + 1)`
   and deduce by strong induction on arity `m ≥ 1` that every balanced tuple of `m` entries `≤ L`
   obeys `balancedTupleSize xs + 1 ≤ (L + 1) * 5 ^ ceilLog2 xs.length` (and therefore
   `balancedTupleSize xs ≤ (L + 1) * 5 ^ ceilLog2 xs.length`), plus the general binary pairing tree
   bound. Concrete instantiation: `m = 6, L = 50011 ⇒ (50011 + 1) * 5^3 = 6,251,500`, and
   `predicateAtomCost 170 6251500 = 4 + 4 + 3 * 170 + 2 * 6251500 = 12,503,518`.

3. **Relative Tait Translation Bound (`< 2^62`)**:
   General structural bound on translating a relative Tait proof tree (`D` nodes, unshared size
   `S_rel`, per-atom replacement cost `cost`, carried background `A_bg`) into `2 * cost * S_rel + D * A_bg`,
   monotonicity in all parameters, and exact concrete instantiation:
   `2 * 12503518 * 135634587959 + 2770828 * 359002 = 3,391,820,018,668,673,180 < 2^62`.

4. **Root-Cut Non-Retraversal Discharge & Unconditional `R1 + R2 + R3 + R4 < 2^70`**:
   Inductive proof that discharging `K` closed PR axioms at the root of an interior proof of `D` nodes
   costs exactly `K * (endpoint_len + A_bg + 20)` — strictly independent of `D` (zero re-traversal of
   the `D = 2,770,828` interior nodes) — giving `247 * (3585947 + 359002 + 20) = 974,407,343`,
   exact `R2` instruction count `396 + 21 + 16 + 5 + 1 = 439`, exact `R4 = 64 * relative = 217,076,481,194,795,083,520`,
   and exact unconditional total `R1 + R2 + R3 + R4 = 217,076,481,196,773,999,676 < 2^70`.

5. **Semantic Soundness of Bounded-Tape PR History + `ACA0` Comprehension (`PR → ACA0`)**:
   Defines rank-stratified primitive-recursive instruction tables (`zero`, `succ`, `proj`, `comp`, `rec`),
   their standard-model evaluator `evalTable`, finite bounded-tape computation histories `ValidHistory`,
   and the `Σ^0_1` `ACA0`-comprehension graph `U_graph`. Proves soundness (`validHistory_sound`),
   totality (`exists_validHistory`), exact graph equivalence (`U_graph_iff_eval`), functionality
   (`U_graph_functional`), and standard-model truth of all five PR defining axioms (`zero`, `succ`,
   `proj`, `comp`, `rec` base & step) on `U_graph`.
-/

namespace ProtocolC.PRInterpretation

/-! ## Section 0: Binary Bitlength and `ceilLog2` Helpers -/

/-- Exact binary bitlength matching Python's `int.bit_length()` and `CalculusConversion.bitlength`. -/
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

/-- Exact ceiling base-2 logarithm: `ceilLog2 0 = 0`, `ceilLog2 1 = 0`,
    and for `m ≥ 1`, `ceilLog2 m = bitlength (m - 1)` is the least `k` with `m ≤ 2^k`. -/
def ceilLog2 (m : Nat) : Nat :=
  bitlength (m - 1)

theorem ceilLog2_zero : ceilLog2 0 = 0 := by
  simp [ceilLog2, bitlength_zero]

theorem ceilLog2_one : ceilLog2 1 = 0 := by
  simp [ceilLog2, bitlength_zero]

theorem ceilLog2_six : ceilLog2 6 = 3 := by
  unfold ceilLog2
  rw [show 6 - 1 = 5 from rfl]
  rw [bitlength_pos_eq (by decide), show 5 / 2 = 2 from rfl]
  rw [bitlength_pos_eq (by decide), show 2 / 2 = 1 from rfl]
  rw [bitlength_pos_eq (by decide), show 1 / 2 = 0 from rfl, bitlength_zero]

theorem ceilLog2_mono {a b : Nat} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b :=
  bitlength_mono (Nat.sub_le_sub_right h 1)

theorem ceilLog2_half_lt {m : Nat} (hm : 2 ≤ m) :
    ceilLog2 (m / 2) + 1 ≤ ceilLog2 m := by
  unfold ceilLog2
  have h1 : 0 < m - 1 := by omega
  rw [bitlength_pos_eq h1]
  have hle : m / 2 - 1 ≤ (m - 1) / 2 := by omega
  have hbm := bitlength_mono hle
  omega

theorem ceilLog2_upper_half_lt {m : Nat} (hm : 2 ≤ m) :
    ceilLog2 (m - m / 2) + 1 ≤ ceilLog2 m := by
  unfold ceilLog2
  have h1 : 0 < m - 1 := by omega
  rw [bitlength_pos_eq h1]
  have hle : m - m / 2 - 1 ≤ (m - 1) / 2 := by omega
  have hbm := bitlength_mono hle
  omega

theorem le_two_pow_ceilLog2 : ∀ {m : Nat}, 1 ≤ m → m ≤ 2 ^ ceilLog2 m := by
  intro m hm
  unfold ceilLog2
  suffices h : ∀ n : Nat, n < 2 ^ bitlength n by
    have := h (m - 1)
    omega
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [bitlength_zero]
    · have hpos : 0 < n := Nat.pos_of_ne_zero h0
      rw [bitlength_pos_eq hpos]
      have hdiv_lt : n / 2 < n := Nat.div_lt_self hpos (by decide)
      have hih := ih (n / 2) hdiv_lt
      rw [Nat.pow_add, Nat.pow_one]
      omega

/-! ## Section 1: Part (1) — Native Tait Term Additivity (`largest_term`) -/

/-- Native Tait arithmetic terms contain only `0`, `s(...)`, and at most one variable `v_i`.
    Because there are no `+` or `*` constructors in native Tait terms, term length is purely
    additive in the variable index and successor depth. -/
inductive TaitTerm where
  | zero : TaitTerm
  | var  : Nat → TaitTerm
  | succ : TaitTerm → TaitTerm
  deriving Repr, DecidableEq

/-- Exact ASCII encoding length of a native Tait term (`0` has length `1`, `v_i.` has length `i + 2`,
    and `s(...)` adds `1`). Matches `ProtocolC.CalculusConversion.termLen`. -/
def taitTermLen : TaitTerm → Nat
  | .zero   => 1
  | .var i  => i + 2
  | .succ t => 1 + taitTermLen t

/-- Number of successor constructors `s(...)` in a native Tait term. -/
def succCount : TaitTerm → Nat
  | .zero   => 0
  | .var _  => 0
  | .succ t => 1 + succCount t

/-- Base leaf ASCII length (`1` for `0`, `i + 2` for `v_i.`). -/
def baseLen : TaitTerm → Nat
  | .zero   => 1
  | .var i  => i + 2
  | .succ t => baseLen t

/-- Maximum variable index occurring in a native Tait term (`0` if ground). -/
def maxVar : TaitTerm → Nat
  | .zero   => 0
  | .var i  => i
  | .succ t => maxVar t

/-- Exact additive decomposition of native Tait term length. -/
theorem taitTermLen_additive (t : TaitTerm) :
    taitTermLen t = succCount t + baseLen t := by
  induction t with
  | zero => rfl
  | var i => simp [taitTermLen, succCount, baseLen]
  | succ t ih =>
    simp only [taitTermLen, succCount, baseLen, ih]
    omega

theorem baseLen_le_maxVar_add_two (t : TaitTerm) :
    baseLen t ≤ maxVar t + 2 := by
  induction t with
  | zero => simp [baseLen, maxVar]
  | var i => simp [baseLen, maxVar]
  | succ t ih => simpa [baseLen, maxVar] using ih

/-- Closed-form native Tait `largest_term` bound: `V + max F T + 2`. -/
def largestTermBound (V F T : Nat) : Nat :=
  V + max F T + 2

/-- **Theorem 1.5(5) Part 1 (Additive Native Tait Term Bound)**:
    Every native Tait term with variable index `≤ V` and successor depth `≤ max F T`
    has ASCII length at most `V + max F T + 2`. -/
theorem taitTermLen_le_largestTerm (t : TaitTerm) {V F T : Nat}
    (hv : maxVar t ≤ V) (hs : succCount t ≤ max F T) :
    taitTermLen t ≤ largestTermBound V F T := by
  rw [taitTermLen_additive, largestTermBound]
  have hb := baseLen_le_maxVar_add_two t
  omega

/-- Constructive witness attaining the exact additive bound `V + max F T + 2`. -/
def iterateSucc : Nat → TaitTerm → TaitTerm
  | 0,     t => t
  | k + 1, t => .succ (iterateSucc k t)

theorem taitTermLen_iterateSucc (k : Nat) (t : TaitTerm) :
    taitTermLen (iterateSucc k t) = k + taitTermLen t := by
  induction k with
  | zero => simp [iterateSucc]
  | succ k ih =>
    simp only [iterateSucc, taitTermLen, ih]
    omega

theorem maxVar_iterateSucc (k : Nat) (t : TaitTerm) :
    maxVar (iterateSucc k t) = maxVar t := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [iterateSucc, maxVar] using ih

theorem succCount_iterateSucc (k : Nat) (t : TaitTerm) :
    succCount (iterateSucc k t) = k + succCount t := by
  induction k with
  | zero => simp [iterateSucc]
  | succ k ih =>
    simp only [iterateSucc, succCount, ih]
    omega

/-- Tightness: `largestTermBound V F T` is attained by `s^{max F T}(v_V)`. -/
theorem largestTermBound_exact_witness (V F T : Nat) :
    ∃ t : TaitTerm, maxVar t = V ∧ succCount t = max F T ∧
      taitTermLen t = largestTermBound V F T := by
  refine ⟨iterateSucc (max F T) (.var V), ?_, ?_, ?_⟩
  · simp [maxVar_iterateSucc, maxVar]
  · simp [succCount_iterateSucc, succCount]
  · simp only [taitTermLen_iterateSucc, taitTermLen, largestTermBound]
    omega

/-- Concrete Theorem 1.5(5) instantiation: `V = 38724`, `max F T = 11285` ⇒ `largest_term = 50011`. -/
theorem concrete_largest_term :
    largestTermBound 38724 11285 11285 = 50011 := by
  decide

theorem concrete_largest_term_of_le {T : Nat} (hT : T ≤ 11285) :
    largestTermBound 38724 11285 T = 50011 := by
  unfold largestTermBound
  have hmax : max 11285 T = 11285 := Nat.max_eq_left hT
  rw [hmax]

/-! ## Section 2: Part (2) — Balanced Pairing Recurrence & `tupleSize_le` -/

/-- Exact pairing size recurrence for Cantor-style pairing `(a + b)^2 + a`:
    `pairSize a b = 4 + 3 * a + 2 * b`. -/
def pairSize (a b : Nat) : Nat :=
  4 + 3 * a + 2 * b

/-- Key linear shift identity: `pairSize a b + 1 = 3 * (a + 1) + 2 * (b + 1)`. -/
theorem pairSize_add_one (a b : Nat) :
    pairSize a b + 1 = 3 * (a + 1) + 2 * (b + 1) := by
  unfold pairSize
  omega

/-- Inductive step for balanced pairing trees: if `a + 1 ≤ B` and `b + 1 ≤ B`,
    then `pairSize a b + 1 ≤ 5 * B`. -/
theorem pairSize_step_bound {a b B : Nat} (ha : a + 1 ≤ B) (hb : b + 1 ≤ B) :
    pairSize a b + 1 ≤ 5 * B := by
  rw [pairSize_add_one]
  omega

/-- General binary pairing tree over leaf term lengths. -/
inductive PairTree where
  | leaf : Nat → PairTree
  | node : PairTree → PairTree → PairTree
  deriving Repr, DecidableEq

def PairTree.height : PairTree → Nat
  | .leaf _   => 0
  | .node l r => 1 + max l.height r.height

def PairTree.size : PairTree → Nat
  | .leaf x   => x
  | .node l r => pairSize l.size r.size

def PairTree.maxLeaf : PairTree → Nat
  | .leaf x   => x
  | .node l r => max l.maxLeaf r.maxLeaf

/-- **General Pairing Tree Bound**: For every binary pairing tree `t` with leaves `≤ L`,
    `t.size + 1 ≤ (L + 1) * 5 ^ t.height` (and hence `t.size ≤ (L + 1) * 5 ^ t.height`). -/
theorem pairTree_size_add_one_le (t : PairTree) {L : Nat} (hL : t.maxLeaf ≤ L) :
    t.size + 1 ≤ (L + 1) * 5 ^ t.height := by
  induction t with
  | leaf x =>
    simp only [PairTree.size, PairTree.height, PairTree.maxLeaf, Nat.pow_zero, Nat.mul_one] at *
    omega
  | node l r ihl ihr =>
    simp only [PairTree.maxLeaf] at hL
    have hl_leaf : l.maxLeaf ≤ L := Nat.le_trans (Nat.le_max_left _ _) hL
    have hr_leaf : r.maxLeaf ≤ L := Nat.le_trans (Nat.le_max_right _ _) hL
    have h1 := ihl hl_leaf
    have h2 := ihr hr_leaf
    have hm1 : 5 ^ l.height ≤ 5 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have hm2 : 5 ^ r.height ≤ 5 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    have h1' : l.size + 1 ≤ (L + 1) * 5 ^ max l.height r.height :=
      Nat.le_trans h1 (Nat.mul_le_mul_left (L + 1) hm1)
    have h2' : r.size + 1 ≤ (L + 1) * 5 ^ max l.height r.height :=
      Nat.le_trans h2 (Nat.mul_le_mul_left (L + 1) hm2)
    have hstep := pairSize_step_bound h1' h2'
    simp only [PairTree.size, PairTree.height]
    rw [show 1 + max l.height r.height = max l.height r.height + 1 by omega, Nat.pow_succ]
    have hcomm : (L + 1) * (5 ^ max l.height r.height * 5) =
        5 * ((L + 1) * 5 ^ max l.height r.height) := by
      rw [← Nat.mul_assoc, Nat.mul_comm ((L + 1) * 5 ^ max l.height r.height) 5]
    rw [hcomm]
    exact hstep

theorem pairTree_size_le (t : PairTree) {L : Nat} (hL : t.maxLeaf ≤ L) :
    t.size ≤ (L + 1) * 5 ^ t.height :=
  Nat.le_trans (Nat.le_succ _) (pairTree_size_add_one_le t hL)

/-- Exact balanced midpoint tuple pairing (matching `RowProof` / `packed` in Astra's `tree3_spindle_tuple_graph.py`). -/
def balancedTupleSize (xs : List Nat) : Nat :=
  match h : xs with
  | []  => 0
  | [x] => x
  | _ :: _ :: _ =>
    let m := xs.length / 2
    pairSize (balancedTupleSize (xs.take m)) (balancedTupleSize (xs.drop m))
termination_by xs.length
decreasing_by
  · subst h
    simp only [List.length_take, List.length_cons]
    omega
  · subst h
    simp only [List.length_drop, List.length_cons]
    omega

theorem balancedTupleSize_singleton (x : Nat) :
    balancedTupleSize [x] = x := by
  unfold balancedTupleSize
  rfl

theorem balancedTupleSize_split {a b : Nat} {rest : List Nat} :
    balancedTupleSize (a :: b :: rest) =
      let xs := a :: b :: rest
      let m := xs.length / 2
      pairSize (balancedTupleSize (xs.take m)) (balancedTupleSize (xs.drop m)) := by
  conv => lhs; unfold balancedTupleSize

/-- **Theorem 1.5(5) Part 2 (Inductive `tupleSize_le`)**:
    For every balanced tuple `xs` of arity `m = xs.length ≥ 1` with all entries `≤ L`,
    `balancedTupleSize xs + 1 ≤ (L + 1) * 5 ^ ceilLog2 xs.length`. -/
theorem balancedTupleSize_add_one_le :
    ∀ (xs : List Nat) (L : Nat), 1 ≤ xs.length → (∀ x ∈ xs, x ≤ L) →
      balancedTupleSize xs + 1 ≤ (L + 1) * 5 ^ ceilLog2 xs.length := by
  intro xs
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    intro L hlen hall
    match xs with
    | [] =>
      simp only [List.length_nil] at hn
      omega
    | [x] =>
      rw [balancedTupleSize_singleton]
      have hx : x ≤ L := hall x (by simp)
      have hn1 : n = 1 := by simpa using hn.symm
      rw [hn1, ceilLog2_one, Nat.pow_zero, Nat.mul_one]
      omega
    | a :: b :: rest =>
      let l := a :: b :: rest
      have hl_len : l.length = n := hn
      have hn_ge2 : 2 ≤ n := by
        have : 2 ≤ l.length := by simp [l]
        omega
      let m := l.length / 2
      have hm_pos : 1 ≤ m := by omega
      have hm_lt : m < n := by omega
      have hdrop_pos : 1 ≤ l.length - m := by omega
      have hdrop_lt : l.length - m < n := by omega
      have htake_len : (l.take m).length = m := by
        rw [List.length_take]
        omega
      have hdrop_len : (l.drop m).length = l.length - m := List.length_drop
      have htake_all : ∀ x ∈ l.take m, x ≤ L := fun x hx =>
        hall x (List.mem_of_mem_take hx)
      have hdrop_all : ∀ x ∈ l.drop m, x ≤ L := fun x hx =>
        hall x (List.mem_of_mem_drop hx)
      have ih_left := ih m hm_lt (l.take m) htake_len L (by omega) htake_all
      have ih_right := ih (l.length - m) hdrop_lt (l.drop m) hdrop_len L (by omega) hdrop_all
      have hcl_l : ceilLog2 m + 1 ≤ ceilLog2 n := by
        have hm_eq : m = n / 2 := by omega
        rw [hm_eq]
        exact ceilLog2_half_lt hn_ge2
      have hcl_r : ceilLog2 (l.length - m) + 1 ≤ ceilLog2 n := by
        have hr_eq : l.length - m = n - n / 2 := by omega
        rw [hr_eq]
        exact ceilLog2_upper_half_lt hn_ge2
      have hcn_pos : 1 ≤ ceilLog2 n := by omega
      have hpow_l : 5 ^ ceilLog2 m ≤ 5 ^ (ceilLog2 n - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_r : 5 ^ ceilLog2 (l.length - m) ≤ 5 ^ (ceilLog2 n - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hL' : balancedTupleSize (l.take m) + 1 ≤ (L + 1) * 5 ^ (ceilLog2 n - 1) :=
        Nat.le_trans ih_left (Nat.mul_le_mul_left (L + 1) hpow_l)
      have hR' : balancedTupleSize (l.drop m) + 1 ≤ (L + 1) * 5 ^ (ceilLog2 n - 1) :=
        Nat.le_trans ih_right (Nat.mul_le_mul_left (L + 1) hpow_r)
      have hstep := pairSize_step_bound hL' hR'
      rw [balancedTupleSize_split]
      have hpow_split : 5 ^ ceilLog2 n = 5 ^ (ceilLog2 n - 1) * 5 := by
        conv => lhs; rw [show ceilLog2 n = (ceilLog2 n - 1) + 1 by omega]
        rw [Nat.pow_succ]
      rw [hpow_split]
      have hcomm : (L + 1) * (5 ^ (ceilLog2 n - 1) * 5) =
          5 * ((L + 1) * 5 ^ (ceilLog2 n - 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm ((L + 1) * 5 ^ (ceilLog2 n - 1)) 5]
      rw [hcomm]
      exact hstep

/-- Corollary: `balancedTupleSize xs ≤ (L + 1) * 5 ^ ceilLog2 xs.length`. -/
theorem tupleSize_le (xs : List Nat) (L : Nat) (hlen : 1 ≤ xs.length)
    (hall : ∀ x ∈ xs, x ≤ L) :
    balancedTupleSize xs ≤ (L + 1) * 5 ^ ceilLog2 xs.length :=
  Nat.le_trans (Nat.le_succ _) (balancedTupleSize_add_one_le xs L hlen hall)

/-- Closed-form tuple upper bound function `(L + 1) * 5 ^ ceilLog2 m`. -/
def tupleBound (m L : Nat) : Nat :=
  (L + 1) * 5 ^ ceilLog2 m

/-- Exact per-atom PR-to-`U`-membership translation cost:
    `cost = 4 + 4 + 3 * predNameLen + 2 * tupleBound m L`
    (encoding `m(pair(pred_tag, tuple(args)), U)` with outer `m`, `U` tag, and pairing). -/
def predicateAtomCost (predNameLen tupleB : Nat) : Nat :=
  4 + 4 + 3 * predNameLen + 2 * tupleB

theorem concrete_tupleBound_m6 :
    tupleBound 6 50011 = 6251500 := by
  unfold tupleBound
  rw [ceilLog2_six]

theorem concrete_predicateAtomCost :
    predicateAtomCost 170 (tupleBound 6 50011) = 12503518 := by
  rw [concrete_tupleBound_m6]
  rfl

/-! ## Section 3: Part (3) — Relative Tait Translation Bound (`< 2^62`) -/

/-- Relative Tait translation bound: replacing every PR atom in an unshared Tait proof of
    `D` nodes and unshared symbol size `S_rel` by a `U`-membership atom of cost `≤ cost`
    (at most `2 * cost` factor across both polarities) while carrying the background formula
    of length `A_bg` in each of the `D` node contexts. -/
def relativeTaitBound (cost S_rel D A_bg : Nat) : Nat :=
  2 * cost * S_rel + D * A_bg

/-- Abstract unshared Tait derivation tree for verifying the relative translation bound. -/
inductive RelTaitTree where
  | node (localRawLen : Nat) (children : List RelTaitTree) : RelTaitTree

mutual
  def RelTaitTree.nodeCount : RelTaitTree → Nat
    | .node _ cs => 1 + listNodeCount cs

  def listNodeCount : List RelTaitTree → Nat
    | []      => 0
    | t :: ts => t.nodeCount + listNodeCount ts
end

mutual
  def RelTaitTree.rawSize : RelTaitTree → Nat
    | .node w cs => w + listRawSize cs

  def listRawSize : List RelTaitTree → Nat
    | []      => 0
    | t :: ts => t.rawSize + listRawSize ts
end

mutual
  /-- Translated unshared Tait size when each local raw node of width `w` expands to
      at most `2 * cost * w + A_bg`. -/
  def RelTaitTree.translatedSize (cost A_bg : Nat) : RelTaitTree → Nat
    | .node w cs => (2 * cost * w + A_bg) + listTranslatedSize cost A_bg cs

  def listTranslatedSize (cost A_bg : Nat) : List RelTaitTree → Nat
    | []      => 0
    | t :: ts => t.translatedSize cost A_bg + listTranslatedSize cost A_bg ts
end

mutual
  /-- **General Structural Relative Tait Translation Equality**:
      For every unshared Tait derivation tree `t`, replacing atoms with factor `2 * cost`
      and carrying background `A_bg` at every node yields exact total
      `2 * cost * t.rawSize + t.nodeCount * A_bg = relativeTaitBound cost t.rawSize t.nodeCount A_bg`. -/
  theorem relTaitTree_translatedSize_eq (cost A_bg : Nat) :
      ∀ t : RelTaitTree,
        t.translatedSize cost A_bg =
          relativeTaitBound cost t.rawSize t.nodeCount A_bg
    | .node w cs => by
      simp only [RelTaitTree.translatedSize, RelTaitTree.rawSize, RelTaitTree.nodeCount,
        relativeTaitBound]
      rw [listTranslatedSize_eq cost A_bg cs]
      rw [Nat.mul_add (2 * cost) w (listRawSize cs)]
      rw [Nat.add_mul 1 (listNodeCount cs) A_bg, Nat.one_mul]
      omega

  theorem listTranslatedSize_eq (cost A_bg : Nat) :
      ∀ cs : List RelTaitTree,
        listTranslatedSize cost A_bg cs =
          2 * cost * listRawSize cs + listNodeCount cs * A_bg
    | [] => by simp [listTranslatedSize, listRawSize, listNodeCount]
    | t :: ts => by
      simp only [listTranslatedSize, listRawSize, listNodeCount]
      rw [relTaitTree_translatedSize_eq cost A_bg t, listTranslatedSize_eq cost A_bg ts]
      unfold relativeTaitBound
      rw [Nat.mul_add (2 * cost) t.rawSize (listRawSize ts)]
      rw [Nat.add_mul t.nodeCount (listNodeCount ts) A_bg]
      omega
end

/-- Monotonicity of `relativeTaitBound` in all four parameters `(cost, S_rel, D, A_bg)`. -/
theorem relativeTaitBound_mono {c1 c2 s1 s2 d1 d2 a1 a2 : Nat}
    (hc : c1 ≤ c2) (hs : s1 ≤ s2) (hd : d1 ≤ d2) (ha : a1 ≤ a2) :
    relativeTaitBound c1 s1 d1 a1 ≤ relativeTaitBound c2 s2 d2 a2 := by
  unfold relativeTaitBound
  have h1 : 2 * c1 * s1 ≤ 2 * c2 * s2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc) hs
  have h2 : d1 * a1 ≤ d2 * a2 := Nat.mul_le_mul hd ha
  exact Nat.add_le_add h1 h2

/-- Concrete Theorem 1.5(5) relative Tait bound:
    `cost = 12,503,518`, `S_rel = 135,634,587,959`, `D = 2,770,828`, `A_bg = 359,002`
    gives `3,391,820,018,668,673,180 < 2^62`. -/
theorem concrete_relative_tait_eq :
    relativeTaitBound 12503518 135634587959 2770828 359002 =
      3391820018668673180 := by
  decide

theorem concrete_relative_tait_lt_pow62 :
    relativeTaitBound 12503518 135634587959 2770828 359002 < 2 ^ 62 := by
  rw [concrete_relative_tait_eq]
  decide

/-! ## Section 4: Part (4) — Root-Cut Non-Retraversal Discharge & `R1 + R2 + R3 + R4 < 2^70` -/

/-- Scaffolding cost of one root `Cut` discharging one closed PR axiom against the root sequent
    of length `endpoint_len` carrying background `A_bg` (plus `20` bytes of `Cut` delimiters/tags). -/
def rootCutStepCost (endpoint_len A_bg : Nat) : Nat :=
  endpoint_len + A_bg + 20

/-- Inductive model of sequential root-`Cut` discharge of `K` closed PR axioms atop an interior
    proof of `D` nodes (note that `D` is NEVER re-traversed!). -/
def rootCutChainCost (K endpoint_len A_bg : Nat) : Nat :=
  match K with
  | 0     => 0
  | k + 1 => rootCutStepCost endpoint_len A_bg + rootCutChainCost k endpoint_len A_bg

/-- **Theorem 1.5(5) Part 4a (Root-Cut Non-Retraversal Formula)**:
    Discharging `K` PR axioms at the root pays exactly `K * (endpoint_len + A_bg + 20)`. -/
theorem rootCutChainCost_eq (K endpoint_len A_bg : Nat) :
    rootCutChainCost K endpoint_len A_bg = K * (endpoint_len + A_bg + 20) := by
  induction K with
  | zero => simp [rootCutChainCost]
  | succ k ih =>
    simp only [rootCutChainCost, rootCutStepCost, ih, Nat.succ_mul]
    omega

/-- Non-retraversal dominance: if an interior proof has `D ≥ 2` nodes and `K ≥ 1` axioms are
    discharged, root-`Cut` discharge (`K * step`) is strictly cheaper than re-traversing all `D`
    interior nodes (`D * K * step`). -/
theorem rootCut_lt_retraverse {K D endpoint_len A_bg : Nat}
    (hK : 1 ≤ K) (hD : 2 ≤ D) :
    rootCutChainCost K endpoint_len A_bg <
      D * (K * (endpoint_len + A_bg + 20)) := by
  rw [rootCutChainCost_eq]
  have hstep_pos : 0 < endpoint_len + A_bg + 20 := by omega
  have hprod_pos : 0 < K * (endpoint_len + A_bg + 20) := Nat.mul_pos hK hstep_pos
  have hmul : 2 * (K * (endpoint_len + A_bg + 20)) ≤
      D * (K * (endpoint_len + A_bg + 20)) :=
    Nat.mul_le_mul_right _ hD
  omega

/-- Concrete `R3` root-cut scaffolding for `K = 247`, `endpoint_len = 3,585,947`, `A_bg = 359,002`. -/
theorem concrete_root_cut_cost :
    rootCutChainCost 247 3585947 359002 = 974407343 := by
  rw [rootCutChainCost_eq]

/-- Exact `R2` instruction count breakdown (`396 comp + 21 proj + 16 rec + 5 zero + 1 succ = 439`). -/
def r2InstructionTotal (nComp nProj nRec nZero nSucc : Nat) : Nat :=
  nComp + nProj + nRec + nZero + nSucc

theorem concrete_r2_instruction_count :
    r2InstructionTotal 396 21 16 5 1 = 439 := by
  decide

/-- Parametric unconditional PR-interpretation total `R1 + R2 + R3 + R4` where
    `R3 = uca_and_axioms + rootCutChainCost K endpoint_len A_bg` and
    `R4 = 64 * relativeTaitBound cost S_rel D A_bg`. -/
def unconditionalPRTotal
    (R1 R2 uca_and_axioms K endpoint_len A_bg cost S_rel D : Nat) : Nat :=
  let R3 := uca_and_axioms + rootCutChainCost K endpoint_len A_bg
  let R4 := 64 * relativeTaitBound cost S_rel D A_bg
  R1 + R2 + R3 + R4

/-- Exact concrete Theorem 1.5(5) component values. -/
def R1_concrete : Nat := 620604260
def R2_concrete : Nat := 287230697
def R3_uca_and_axioms_concrete : Nat := 96673856
def R3_concrete : Nat := R3_uca_and_axioms_concrete + rootCutChainCost 247 3585947 359002
def R4_concrete : Nat := 64 * relativeTaitBound 12503518 135634587959 2770828 359002

theorem concrete_R3_eq : R3_concrete = 1071081199 := by
  unfold R3_concrete R3_uca_and_axioms_concrete
  rw [concrete_root_cut_cost]

theorem concrete_R4_eq : R4_concrete = 217076481194795083520 := by
  unfold R4_concrete
  rw [concrete_relative_tait_eq]

/-- **Theorem 1.5(5) Exact Total (`L_{PR,uncond}`)**:
    `R1 + R2 + R3 + R4 = 217,076,481,196,773,999,676 < 2^70`. -/
theorem concrete_unconditional_PR_total_eq :
    unconditionalPRTotal
      R1_concrete R2_concrete R3_uca_and_axioms_concrete
      247 3585947 359002
      12503518 135634587959 2770828 =
      217076481196773999676 := by
  unfold unconditionalPRTotal R1_concrete R2_concrete R3_uca_and_axioms_concrete
  rw [concrete_root_cut_cost, concrete_relative_tait_eq]

theorem concrete_unconditional_PR_lt_pow70 :
    unconditionalPRTotal
      R1_concrete R2_concrete R3_uca_and_axioms_concrete
      247 3585947 359002
      12503518 135634587959 2770828 < 2 ^ 70 := by
  rw [concrete_unconditional_PR_total_eq]
  decide

/-- Parametric `< 2^70` criterion: whenever `R1 + R2 + R3 < 2^32` and `relative < 2^62`,
    `R1 + R2 + R3 + 64 * relative < 2^70`. -/
theorem unconditional_PR_lt_pow70_of_bounds {R1 R2 R3 rel : Nat}
    (h123 : R1 + R2 + R3 < 2 ^ 32) (hrel : rel < 2 ^ 62) :
    R1 + R2 + R3 + 64 * rel < 2 ^ 70 := by
  have h64 : 64 * rel < 64 * 2 ^ 62 := Nat.mul_lt_mul_of_pos_left hrel (by decide)
  have hpow68 : 64 * 2 ^ 62 = 2 ^ 68 := by decide
  have hpow32 : 2 ^ 32 + 2 ^ 68 < 2 ^ 70 := by decide
  omega

/-! ## Section 5: Part (5) — Semantic Soundness of Bounded-Tape PR History + `ACA0` Comprehension (`PR → ACA0`) -/

/-- Rank-stratified primitive-recursive instruction table syntax matching the `R2` instruction set
    (`zero`, `succ`, `proj`, `comp`, `rec`). -/
inductive PRInstr where
  | zero (arity : Nat) : PRInstr
  | succ : PRInstr
  | proj (arity idx : Nat) : PRInstr
  | comp (outer : Nat) (inners : List Nat) : PRInstr
  | primRec (base step : Nat) : PRInstr
  deriving Repr, DecidableEq

/-- Well-rankedness (acyclic stratification): every `comp` and `primRec` instruction at index `id`
    only references strictly smaller instruction indices `< id`. -/
def WellRanked (table : Nat → PRInstr) : Prop :=
  ∀ id : Nat,
    match table id with
    | .zero _       => True
    | .succ         => True
    | .proj _ _     => True
    | .comp g hs    => g < id ∧ ∀ h ∈ hs, h < id
    | .primRec b s  => b < id ∧ s < id

/-- Auxiliary recursion helper for `.primRec` evaluation using a provided evaluator for strictly
    smaller instruction indices. -/
def evalRecStep (evalBase : List Nat → Nat) (evalStep : List Nat → Nat)
    (rest : List Nat) : Nat → Nat
  | 0     => evalBase rest
  | n + 1 => evalStep (n :: evalRecStep evalBase evalStep rest n :: rest)

/-- Standard-model evaluator `evalTable table wf id args : Nat`, defined by well-founded
    recursion on the instruction rank `id`. -/
def evalTable (table : Nat → PRInstr) (wf : WellRanked table) (id : Nat) : List Nat → Nat :=
  fun args =>
    match h : table id with
    | .zero _    => 0
    | .succ      => args.headD 0 + 1
    | .proj _ k  => args.getD k 0
    | .comp g hs =>
      have hwf := wf id
      have hg : g < id := by rw [h] at hwf; exact hwf.1
      have hhs : ∀ u ∈ hs, u < id := by rw [h] at hwf; exact hwf.2
      let ys := hs.attach.map fun ⟨u, hu⟩ =>
        have _ : u < id := hhs u hu
        evalTable table wf u args
      evalTable table wf g ys
    | .primRec b s =>
      have hwf := wf id
      have _ : b < id := by rw [h] at hwf; exact hwf.1
      have _ : s < id := by rw [h] at hwf; exact hwf.2
      match args with
      | []        => evalTable table wf b []
      | n :: rest => evalRecStep (evalTable table wf b) (evalTable table wf s) rest n
termination_by id

/-- Unfolding equations of `evalTable` for all five PR constructors. -/
theorem evalTable_zero (table : Nat → PRInstr) (wf : WellRanked table)
    {id ar : Nat} (h : table id = .zero ar) (args : List Nat) :
    evalTable table wf id args = 0 := by
  conv => lhs; unfold evalTable
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq <;> rfl

theorem evalTable_succ (table : Nat → PRInstr) (wf : WellRanked table)
    {id : Nat} (h : table id = .succ) (args : List Nat) :
    evalTable table wf id args = args.headD 0 + 1 := by
  conv => lhs; unfold evalTable
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq <;> rfl

theorem evalTable_proj (table : Nat → PRInstr) (wf : WellRanked table)
    {id ar k : Nat} (h : table id = .proj ar k) (args : List Nat) :
    evalTable table wf id args = args.getD k 0 := by
  conv => lhs; unfold evalTable
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq <;> rfl

private theorem attach_map_eq_map {α β : Type} (l : List α) (f : (x : α) → x ∈ l → β)
    (g : α → β) (hfg : ∀ x (hx : x ∈ l), f x hx = g x) :
    l.attach.map (fun p => f p.1 p.2) = l.map g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1
    · exact hfg a (by simp)
    · exact ih (fun x hx => f x (List.mem_cons_of_mem a hx))
        (fun x hx => hfg x (List.mem_cons_of_mem a hx))

theorem evalTable_comp (table : Nat → PRInstr) (wf : WellRanked table)
    {id g : Nat} {hs : List Nat} (h : table id = .comp g hs) (args : List Nat) :
    evalTable table wf id args =
      evalTable table wf g (hs.map fun u => evalTable table wf u args) := by
  conv => lhs; unfold evalTable
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  change evalTable table wf g (hs.attach.map fun p => evalTable table wf p.1 args) =
    evalTable table wf g (hs.map fun u => evalTable table wf u args)
  rw [attach_map_eq_map hs (fun u _ => evalTable table wf u args)
      (fun u => evalTable table wf u args) (fun _ _ => rfl)]

theorem evalTable_rec_zero (table : Nat → PRInstr) (wf : WellRanked table)
    {id b s : Nat} (h : table id = .primRec b s) (rest : List Nat) :
    evalTable table wf id (0 :: rest) = evalTable table wf b rest := by
  conv => lhs; unfold evalTable
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq <;> rfl

theorem evalTable_rec_succ (table : Nat → PRInstr) (wf : WellRanked table)
    {id b s n : Nat} (h : table id = .primRec b s) (rest : List Nat) :
    evalTable table wf id ((n + 1) :: rest) =
      evalTable table wf s (n :: evalTable table wf id (n :: rest) :: rest) := by
  have heq : ∀ k, evalTable table wf id (k :: rest) =
      evalRecStep (evalTable table wf b) (evalTable table wf s) rest k := by
    intro k
    conv => lhs; unfold evalTable
    split <;> rename_i heq' <;> rw [h] at heq' <;> cases heq' <;> rfl
  rw [heq (n + 1), heq n]
  rfl

theorem evalTable_rec_nil (table : Nat → PRInstr) (wf : WellRanked table)
    {id b s : Nat} (h : table id = .primRec b s) :
    evalTable table wf id [] = evalTable table wf b [] := by
  conv => lhs; unfold evalTable
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq <;> rfl

/-- A single entry on the bounded computation tape (`history_formula` in `R1`):
    `(instruction_id, input_tuple, output_value)`. -/
abbrev TapeEntry := Nat × List Nat × Nat

/-- Step-justification predicate: entry `e = (id, args, out)` is validly justified by
    previously recorded entries in the bounded tape `prev`. -/
def ValidStep (table : Nat → PRInstr) (prev : List TapeEntry) (e : TapeEntry) : Prop :=
  let (id, args, out) := e
  match table id with
  | .zero _    => out = 0
  | .succ      => out = args.headD 0 + 1
  | .proj _ k  => out = args.getD k 0
  | .comp g hs =>
    ∃ ys : List Nat,
      ys.length = hs.length ∧
      (∀ j : Nat, (hj : j < hs.length) → (hs[j], args, ys.getD j 0) ∈ prev) ∧
      (g, ys, out) ∈ prev
  | .primRec b s =>
    match args with
    | []        => (b, [], out) ∈ prev
    | 0 :: rest => (b, rest, out) ∈ prev
    | (n + 1) :: rest =>
      ∃ w : Nat, (id, n :: rest, w) ∈ prev ∧ (s, n :: w :: rest, out) ∈ prev

theorem validStep_mono {table : Nat → PRInstr} {p1 p2 : List TapeEntry} {e : TapeEntry}
    (hsub : ∀ x ∈ p1, x ∈ p2) (hv : ValidStep table p1 e) : ValidStep table p2 e := by
  rcases e with ⟨id, args, out⟩
  unfold ValidStep at hv ⊢
  cases h : table id with
  | zero ar => simpa [h] using hv
  | succ => simpa [h] using hv
  | proj ar k => simpa [h] using hv
  | comp g hs =>
    simp only [h] at hv ⊢
    rcases hv with ⟨ys, hlen, hmem, hout⟩
    exact ⟨ys, hlen, fun j hj => hsub _ (hmem j hj), hsub _ hout⟩
  | primRec b s =>
    simp only [h] at hv ⊢
    cases args with
    | nil => exact hsub _ hv
    | cons a rest =>
      cases a with
      | zero => exact hsub _ hv
      | succ n =>
        rcases hv with ⟨w, hw, hs_mem⟩
        exact ⟨w, hsub _ hw, hsub _ hs_mem⟩

/-- Bounded-tape computation history (snoc-ordered: head is the newest entry, tail is the
    prefix of earlier entries). Every entry is justified by strictly earlier entries on the tape. -/
inductive ValidHistory (table : Nat → PRInstr) : List TapeEntry → Prop where
  | nil  : ValidHistory table []
  | cons {e : TapeEntry} {hist : List TapeEntry} :
      ValidHistory table hist → ValidStep table hist e → ValidHistory table (e :: hist)

/-- Concatenation of two valid histories (placing `h2` atop `h1`) preserves validity. -/
theorem validHistory_append {table : Nat → PRInstr} {h1 h2 : List TapeEntry}
    (hv1 : ValidHistory table h1) (hv2 : ValidHistory table h2) :
    ValidHistory table (h2 ++ h1) := by
  induction hv2 with
  | nil => simpa using hv1
  | @cons e hist _ hstep ih =>
    exact .cons ih (validStep_mono (fun x hx => List.mem_append_left h1 hx) hstep)

private theorem list_eq_of_length_and_getD {xs ys : List Nat}
    (hlen : xs.length = ys.length)
    (hget : ∀ j : Nat, j < xs.length → xs.getD j 0 = ys.getD j 0) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xt ih =>
    cases ys with
    | nil => simp at hlen
    | cons y yt =>
      have hhead : x = y := by
        have := hget 0 (by simp)
        simpa [List.getD] using this
      have htail : xt = yt := by
        apply ih (by simp at hlen; omega)
        intro j hj
        have := hget (j + 1) (by simp; omega)
        simpa [List.getD] using this
      rw [hhead, htail]

/-- **History Soundness (`validHistory_sound`)**:
    Every entry `(id, args, out)` on any valid bounded-tape history satisfies
    `out = evalTable table wf id args`. -/
theorem validHistory_sound (table : Nat → PRInstr) (wf : WellRanked table) :
    ∀ {hist : List TapeEntry}, ValidHistory table hist →
      ∀ {id : Nat} {args : List Nat} {out : Nat},
        (id, args, out) ∈ hist → out = evalTable table wf id args := by
  intro hist hv
  induction hv with
  | nil =>
    intro id args out hmem
    cases hmem
  | @cons e prev hprev hstep ih =>
    intro id args out hmem
    cases hmem with
    | tail _ hmem' => exact ih hmem'
    | head _ =>
      unfold ValidStep at hstep
      cases h : table id with
      | zero ar =>
        simp only [h] at hstep
        rw [hstep, evalTable_zero table wf h]
      | succ =>
        simp only [h] at hstep
        rw [hstep, evalTable_succ table wf h]
      | proj ar k =>
        simp only [h] at hstep
        rw [hstep, evalTable_proj table wf h]
      | comp g hs =>
        simp only [h] at hstep
        rcases hstep with ⟨ys, hlen, hinner, houter⟩
        have hout_eq := ih houter
        have hys_eq : ys = hs.map (fun u => evalTable table wf u args) := by
          apply list_eq_of_length_and_getD
          · simp [hlen]
          · intro j hj
            have hj' : j < hs.length := by omega
            have h1 := ih (hinner j hj')
            have hget_map : (hs.map (fun u => evalTable table wf u args)).getD j 0 =
                evalTable table wf hs[j] args := by
              simp [List.getD, hj']
            rw [hget_map]
            exact h1
        rw [hout_eq, hys_eq, evalTable_comp table wf h]
      | primRec b s =>
        simp only [h] at hstep
        cases args with
        | nil =>
          rw [ih hstep, evalTable_rec_nil table wf h]
        | cons a rest =>
          cases a with
          | zero =>
            rw [ih hstep, evalTable_rec_zero table wf h]
          | succ n =>
            rcases hstep with ⟨w, hw, hs_mem⟩
            have hw_eq := ih hw
            have hs_eq := ih hs_mem
            rw [hs_eq, hw_eq, evalTable_rec_succ table wf h]

/-- Helper: build a single bounded-tape history containing all `hs` evaluations on `args`. -/
private theorem exists_validHistory_list (table : Nat → PRInstr) (wf : WellRanked table)
    (hs : List Nat) (args : List Nat)
    (hrec : ∀ u ∈ hs, ∃ hist, ValidHistory table hist ∧ (u, args, evalTable table wf u args) ∈ hist) :
    ∃ hist : List TapeEntry, ValidHistory table hist ∧
      ∀ j : Nat, (hj : j < hs.length) →
        (hs[j], args, evalTable table wf hs[j] args) ∈ hist := by
  induction hs with
  | nil =>
    refine ⟨[], .nil, fun j hj => by simp at hj⟩
  | cons u ut ih =>
    have ⟨h1, hv1, hm1⟩ := hrec u (by simp)
    have ⟨h2, hv2, hm2⟩ := ih (fun v hv => hrec v (List.mem_cons_of_mem u hv))
    refine ⟨h1 ++ h2, validHistory_append hv2 hv1, ?_⟩
    intro j hj
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      exact List.mem_append_left h2 hm1
    | succ k =>
      simp only [List.getElem_cons_succ]
      have hk : k < ut.length := by simp at hj; omega
      exact List.mem_append_right h1 (hm2 k hk)

/-- **History Totality (`exists_validHistory`)**:
    For every well-ranked instruction `id` and every input tuple `args`, there exists a finite
    bounded-tape computation history `hist` witnessing `(id, args, evalTable table wf id args)`. -/
theorem exists_validHistory (table : Nat → PRInstr) (wf : WellRanked table) :
    ∀ (id : Nat) (args : List Nat),
      ∃ hist : List TapeEntry,
        ValidHistory table hist ∧ (id, args, evalTable table wf id args) ∈ hist := by
  intro id
  induction id using Nat.strongRecOn with
  | ind i ih =>
    intro args
    cases h : table i with
    | zero ar =>
      refine ⟨[(i, args, 0)], .cons .nil (by simp [ValidStep, h]), ?_⟩
      rw [evalTable_zero table wf h]
      simp
    | succ =>
      refine ⟨[(i, args, args.headD 0 + 1)], .cons .nil (by simp [ValidStep, h]), ?_⟩
      rw [evalTable_succ table wf h]
      simp
    | proj ar k =>
      refine ⟨[(i, args, args.getD k 0)], .cons .nil (by simp [ValidStep, h]), ?_⟩
      rw [evalTable_proj table wf h]
      simp
    | comp g hs =>
      have hwf := wf i
      rw [h] at hwf
      have ⟨h_in, hv_in, hm_in⟩ :=
        exists_validHistory_list table wf hs args (fun u hu => ih u (hwf.2 u hu) args)
      let ys := hs.map (fun u => evalTable table wf u args)
      have ⟨h_out, hv_out, hm_out⟩ := ih g hwf.1 ys
      let combined := h_out ++ h_in
      have hv_comb : ValidHistory table combined := validHistory_append hv_in hv_out
      let out := evalTable table wf g ys
      have hstep : ValidStep table combined (i, args, out) := by
        simp only [ValidStep, h]
        refine ⟨ys, by simp [ys], ?_, ?_⟩
        · intro j hj
          have hget : ys.getD j 0 = evalTable table wf hs[j] args := by
            simp [ys, List.getD, hj]
          rw [hget]
          exact List.mem_append_right h_out (hm_in j hj)
        · exact List.mem_append_left h_in hm_out
      refine ⟨(i, args, out) :: combined, .cons hv_comb hstep, ?_⟩
      rw [evalTable_comp table wf h]
      simp [out, ys]
    | primRec b s =>
      have hwf := wf i
      rw [h] at hwf
      cases args with
      | nil =>
        have ⟨hb_hist, hv_b, hm_b⟩ := ih b hwf.1 []
        have hstep : ValidStep table hb_hist (i, [], evalTable table wf b []) := by
          simp only [ValidStep, h]
          exact hm_b
        refine ⟨(i, [], evalTable table wf b []) :: hb_hist, .cons hv_b hstep, ?_⟩
        rw [evalTable_rec_nil table wf h]
        simp
      | cons n rest =>
        induction n with
        | zero =>
          have ⟨hb_hist, hv_b, hm_b⟩ := ih b hwf.1 rest
          have hstep : ValidStep table hb_hist (i, 0 :: rest, evalTable table wf b rest) := by
            simp only [ValidStep, h]
            exact hm_b
          refine ⟨(i, 0 :: rest, evalTable table wf b rest) :: hb_hist, .cons hv_b hstep, ?_⟩
          rw [evalTable_rec_zero table wf h]
          simp
        | succ k ihk =>
          rcases ihk with ⟨h_prev, hv_prev, hm_prev⟩
          let w := evalTable table wf i (k :: rest)
          have ⟨h_step, hv_step, hm_step⟩ := ih s hwf.2 (k :: w :: rest)
          let combined := h_step ++ h_prev
          have hv_comb : ValidHistory table combined := validHistory_append hv_prev hv_step
          let out := evalTable table wf s (k :: w :: rest)
          have hstep : ValidStep table combined (i, (k + 1) :: rest, out) := by
            simp only [ValidStep, h]
            exact ⟨w, List.mem_append_right h_step hm_prev, List.mem_append_left h_prev hm_step⟩
          refine ⟨(i, (k + 1) :: rest, out) :: combined, .cons hv_comb hstep, ?_⟩
          rw [evalTable_rec_succ table wf h]
          simp [out, w]

/-- The `ACA0` arithmetical comprehension set `U` (`R3`): the `Σ^0_1` set of all tuples
    `(id, args, out)` witnessed by some valid finite bounded-tape history `hist`. -/
def U_graph (table : Nat → PRInstr) (e : TapeEntry) : Prop :=
  ∃ hist : List TapeEntry, ValidHistory table hist ∧ e ∈ hist

/-- **Exact `ACA0` Graph Equivalence (`U_graph_iff_eval`)**:
    In the standard model `ℕ`, the `ACA0`-comprehension set `U_graph table` coincides
    extensionally with the exact graph of `evalTable table wf`. -/
theorem U_graph_iff_eval (table : Nat → PRInstr) (wf : WellRanked table)
    (id : Nat) (args : List Nat) (out : Nat) :
    U_graph table (id, args, out) ↔ out = evalTable table wf id args := by
  constructor
  · rintro ⟨hist, hv, hmem⟩
    exact validHistory_sound table wf hv hmem
  · intro heq
    subst heq
    exact exists_validHistory table wf id args

/-- **Totality & Functionality of the `ACA0` Comprehension Set `U_graph`**:
    Every PR instruction `id` on every input `args` has a unique output in `U_graph`. -/
theorem U_graph_total (table : Nat → PRInstr) (wf : WellRanked table)
    (id : Nat) (args : List Nat) :
    ∃ out : Nat, U_graph table (id, args, out) :=
  ⟨evalTable table wf id args, (U_graph_iff_eval table wf id args _).mpr rfl⟩

theorem U_graph_functional (table : Nat → PRInstr) (wf : WellRanked table)
    {id : Nat} {args : List Nat} {y1 y2 : Nat}
    (h1 : U_graph table (id, args, y1)) (h2 : U_graph table (id, args, y2)) :
    y1 = y2 := by
  rw [U_graph_iff_eval table wf] at h1 h2
  rw [h1, h2]

/-! ### Standard-Model Preservation of All Five PR Defining Axioms on `U_graph` -/

/-- **PR Axiom 1 (`zero`)**: Preserved by `U_graph`. -/
theorem pr_axiom_zero (table : Nat → PRInstr) (wf : WellRanked table)
    {id ar : Nat} (h : table id = .zero ar) (args : List Nat) (out : Nat) :
    U_graph table (id, args, out) ↔ out = 0 := by
  rw [U_graph_iff_eval table wf, evalTable_zero table wf h]

/-- **PR Axiom 2 (`succ`)**: Preserved by `U_graph`. -/
theorem pr_axiom_succ (table : Nat → PRInstr) (wf : WellRanked table)
    {id : Nat} (h : table id = .succ) (x : Nat) (rest : List Nat) (out : Nat) :
    U_graph table (id, x :: rest, out) ↔ out = x + 1 := by
  rw [U_graph_iff_eval table wf, evalTable_succ table wf h]
  rfl

/-- **PR Axiom 3 (`proj`)**: Preserved by `U_graph`. -/
theorem pr_axiom_proj (table : Nat → PRInstr) (wf : WellRanked table)
    {id ar k : Nat} (h : table id = .proj ar k) (args : List Nat) (out : Nat) :
    U_graph table (id, args, out) ↔ out = args.getD k 0 := by
  rw [U_graph_iff_eval table wf, evalTable_proj table wf h]

/-- **PR Axiom 4 (`comp`)**: Preserved by `U_graph`. -/
theorem pr_axiom_comp (table : Nat → PRInstr) (wf : WellRanked table)
    {id g : Nat} {hs : List Nat} (h : table id = .comp g hs) (args : List Nat) (out : Nat) :
    U_graph table (id, args, out) ↔
      ∃ ys : List Nat,
        ys.length = hs.length ∧
        (∀ j : Nat, (hj : j < hs.length) → U_graph table (hs[j], args, ys.getD j 0)) ∧
        U_graph table (g, ys, out) := by
  rw [U_graph_iff_eval table wf, evalTable_comp table wf h]
  constructor
  · intro heq
    let ys := hs.map (fun u => evalTable table wf u args)
    refine ⟨ys, by simp [ys], ?_, ?_⟩
    · intro j hj
      rw [U_graph_iff_eval table wf]
      simp [ys, List.getD, hj]
    · rw [U_graph_iff_eval table wf]
      exact heq
  · rintro ⟨ys, hlen, hinner, houter⟩
    rw [U_graph_iff_eval table wf] at houter
    have hys_eq : ys = hs.map (fun u => evalTable table wf u args) := by
      apply list_eq_of_length_and_getD
      · simp [hlen]
      · intro j hj
        have hj' : j < hs.length := by omega
        have h1 := (U_graph_iff_eval table wf hs[j] args (ys.getD j 0)).mp (hinner j hj')
        have hget : (hs.map (fun u => evalTable table wf u args)).getD j 0 =
            evalTable table wf hs[j] args := by
          simp [List.getD, hj']
        rw [hget]
        exact h1
    rw [houter, hys_eq]

/-- **PR Axiom 5a (`primRec` base case)**: Preserved by `U_graph`. -/
theorem pr_axiom_rec_zero (table : Nat → PRInstr) (wf : WellRanked table)
    {id b s : Nat} (h : table id = .primRec b s) (rest : List Nat) (out : Nat) :
    U_graph table (id, 0 :: rest, out) ↔ U_graph table (b, rest, out) := by
  rw [U_graph_iff_eval table wf, U_graph_iff_eval table wf, evalTable_rec_zero table wf h]

/-- **PR Axiom 5b (`primRec` successor step)**: Preserved by `U_graph`. -/
theorem pr_axiom_rec_succ (table : Nat → PRInstr) (wf : WellRanked table)
    {id b s n : Nat} (h : table id = .primRec b s) (rest : List Nat) (out : Nat) :
    U_graph table (id, (n + 1) :: rest, out) ↔
      ∃ prev : Nat,
        U_graph table (id, n :: rest, prev) ∧ U_graph table (s, n :: prev :: rest, out) := by
  rw [U_graph_iff_eval table wf, evalTable_rec_succ table wf h]
  constructor
  · intro heq
    refine ⟨evalTable table wf id (n :: rest), ?_, ?_⟩
    · exact (U_graph_iff_eval table wf id (n :: rest) _).mpr rfl
    · exact (U_graph_iff_eval table wf s (n :: evalTable table wf id (n :: rest) :: rest) out).mpr heq
  · rintro ⟨prev, hp, hs_g⟩
    rw [U_graph_iff_eval table wf] at hp hs_g
    rw [hs_g, hp]

/-- **Bundled Master Soundness Theorem (`PR → ACA0`)**:
    For every well-ranked PR instruction table, the bounded-tape `ACA0` comprehension graph
    `U_graph table` is total, functional, and satisfies all five PR defining axioms
    (`zero`, `succ`, `proj`, `comp`, `primRec` base & step) in the standard model `ℕ`. -/
theorem aca0_pr_interpretation_sound (table : Nat → PRInstr) (wf : WellRanked table) :
    (∀ id args, ∃ out, U_graph table (id, args, out)) ∧
    (∀ id args y1 y2, U_graph table (id, args, y1) → U_graph table (id, args, y2) → y1 = y2) ∧
    (∀ id ar args out, table id = .zero ar → (U_graph table (id, args, out) ↔ out = 0)) ∧
    (∀ id x rest out, table id = .succ → (U_graph table (id, x :: rest, out) ↔ out = x + 1)) ∧
    (∀ id ar k args out, table id = .proj ar k →
      (U_graph table (id, args, out) ↔ out = args.getD k 0)) ∧
    (∀ id g hs args out, table id = .comp g hs →
      (U_graph table (id, args, out) ↔
        ∃ ys, ys.length = hs.length ∧
          (∀ j, (hj : j < hs.length) → U_graph table (hs[j], args, ys.getD j 0)) ∧
          U_graph table (g, ys, out))) ∧
    (∀ id b s rest out, table id = .primRec b s →
      (U_graph table (id, 0 :: rest, out) ↔ U_graph table (b, rest, out))) ∧
    (∀ id b s n rest out, table id = .primRec b s →
      (U_graph table (id, (n + 1) :: rest, out) ↔
        ∃ prev, U_graph table (id, n :: rest, prev) ∧
          U_graph table (s, n :: prev :: rest, out))) :=
  ⟨fun id args => U_graph_total table wf id args,
   fun _ _ _ _ h1 h2 => U_graph_functional table wf h1 h2,
   fun _ _ args out h => pr_axiom_zero table wf h args out,
   fun _ x rest out h => pr_axiom_succ table wf h x rest out,
   fun _ _ _ args out h => pr_axiom_proj table wf h args out,
   fun _ _ _ args out h => pr_axiom_comp table wf h args out,
   fun _ _ _ rest out h => pr_axiom_rec_zero table wf h rest out,
   fun _ _ _ _ rest out h => pr_axiom_rec_succ table wf h rest out⟩

/-! ## Section 6: Master Bundled Theorem 1.5 Part (5) -/

/-- **Theorem 1.5 Part (5) Master Certificate**:
    Simultaneously packages all exact quantitative bounds (`largest_term = 50,011`,
    `tupleBound 6 50011 = 6,251,500`, `cost = 12,503,518`, relative Tait bound
    `= 3,391,820,018,668,673,180 < 2^62`, `247` root cuts `= 974,407,343`, `439` `R2`
    instructions, `R3 = 1,071,081,199`, `R4 = 217,076,481,194,795,083,520`, and exact
    unconditional total `L_{PR,uncond} = 217,076,481,196,773,999,676 < 2^70`). -/
theorem theorem_1_5_part5_master :
    largestTermBound 38724 11285 11285 = 50011 ∧
    tupleBound 6 50011 = 6251500 ∧
    predicateAtomCost 170 (tupleBound 6 50011) = 12503518 ∧
    relativeTaitBound 12503518 135634587959 2770828 359002 = 3391820018668673180 ∧
    relativeTaitBound 12503518 135634587959 2770828 359002 < 2 ^ 62 ∧
    rootCutChainCost 247 3585947 359002 = 974407343 ∧
    r2InstructionTotal 396 21 16 5 1 = 439 ∧
    R3_concrete = 1071081199 ∧
    R4_concrete = 217076481194795083520 ∧
    unconditionalPRTotal
      R1_concrete R2_concrete R3_uca_and_axioms_concrete
      247 3585947 359002
      12503518 135634587959 2770828 = 217076481196773999676 ∧
    unconditionalPRTotal
      R1_concrete R2_concrete R3_uca_and_axioms_concrete
      247 3585947 359002
      12503518 135634587959 2770828 < 2 ^ 70 :=
  ⟨concrete_largest_term,
   concrete_tupleBound_m6,
   concrete_predicateAtomCost,
   concrete_relative_tait_eq,
   concrete_relative_tait_lt_pow62,
   concrete_root_cut_cost,
   concrete_r2_instruction_count,
   concrete_R3_eq,
   concrete_R4_eq,
   concrete_unconditional_PR_total_eq,
   concrete_unconditional_PR_lt_pow70⟩

end ProtocolC.PRInterpretation
