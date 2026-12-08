/-!
# Protocol C — Agent 3 (`PC-3`): Verified Cut-Join Soundness & Modular Receipt Composition

Pure Lean 4 (`v4.30.0-rc2`, `Init` only — zero Mathlib, zero `sorry`, zero `native_decide`).

Eliminates the Python cut-composition trusted computing base (`sequent_cut_join`,
`tree3_certificate_segmented_replay.total`, `tree3_d4_native_stream_sequents.run`,
and `tree3_raw_prefix_guarded_cut_price.Receipt`) by formally proving:

1. **Exact Receipt Specification (`ProofReceipt`, `ordCap`, `oneSidedBound`, `cutJoin`, `applyJoin`)**:
   Bit-for-bit formalization of:
   - `ordCap S C W = S * 2048 * (C + 6) ^ 3 * (W + 16)`
   - `oneSidedLeafCap C W = max (2 ^ 20 * (W + 64) ^ 4) (32 * 16 * (C + 14) * (W + 16) + 512)`
   - `oneSidedBound S C W = let L := oneSidedLeafCap C W; let N := S * L; 16 * N * (2 * N * L + L) * (1 + (L + 2 * N + 2) / 2)`
   - `cutJoin` (exact `sequent_cut_join`: `S' = S_out + ∑ S_i + 3k`, `C'`, `W'`)
   - `applyJoin` (conservative `Receipt.apply`: `S' = S_out + ∑ S_i + 12k`, `C'`, `W'`).
2. **Monotonicity & Algebraic Bitlength Bounds**:
   - Monotonicity of `ordCap`, `oneSidedLeafCap`, `oneSidedBound`, and `bitlength` in `(S, C, W)`.
   - Exact relation to A3's Theorem 1.5 master bound (`oneSidedBound S C W ≤ L_RW_A3_param S L`).
   - General power-of-2 bitlength upper bound `oneSidedBound_lt_pow2`.
3. **Cut-Composition Soundness (`sequent_cut_join_sound` & `spliceHyps_sound`)**:
   - Exact sequent-derivation tree model (`SeqDeriv`) tracking unshared sequent count, max context,
     max formula width, and open cut-hypotheses.
   - Formal proof that splicing `k` closed supplier derivations into an outer derivation via
     `id` + `L>` + `Cut` (`sequent_cut_join`) OR via direct cut-hypothesis substitution (`spliceHyps`)
     yields a **closed** derivation (`0` open assumptions) whose `(S, C, W)`, `ordCap`, and
     `oneSidedBound` are certified by `cutJoin`!
4. **Transitive Multi-Stage DAG Composition (`dag_composition_sound`, `hypDAG_composition_sound`)**:
   - Any acyclic DAG of verified receipts whose leaves have `0` open assumptions composes
     inductively into a single closed derivation with certified total `rwBound`!
5. **R1 + Subtotal Headroom Theorems**:
   - Any closed derivation with `rwBound < 2 ^ 1000` (or `< tower 978`) satisfies `L_full ≤ tower 1000`
     (and survives `r = 20` exponential conversion layers with `iterExp 20 ≤ tower 1000`),
     plus an explicit R1 receipt bound (`1 ≤ S < 2^42, C + 14 < 2^18, W + 64 < 2^49 ⟹ oneSidedBound < 2^998 < 2^1000 < tower 5`, covering R1's verified `S = 2,909,950,679,170`, `C = 210,715`, `W = 317,387,904,931,840`, exact RW `< 2^980`).
-/

namespace ProtocolC.ReceiptComposition

/-! ## Section 0: Bitlength, List Maxima, and Tower Helpers -/

/-- Exact binary bitlength matching Python's `int.bit_length()`. -/
def bitlength (n : Nat) : Nat :=
  if h : n = 0 then 0 else 1 + bitlength (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem bitlength_zero : bitlength 0 = 0 := by
  unfold bitlength; simp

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
      exact Nat.add_le_add_left (ih (a / 2) (Nat.div_lt_self ha_pos (by decide))
        (Nat.div_le_div_right hab)) 1

theorem lt_two_pow_bitlength : ∀ n : Nat, n < 2 ^ bitlength n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst h; simp [bitlength_zero]
    · have hpos : 0 < n := Nat.pos_of_ne_zero h
      rw [bitlength_pos_eq hpos]
      have hih := ih (n / 2) (Nat.div_lt_self hpos (by decide))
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
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hdiv : n / 2 < 2 ^ k := by omega
      have hih := ih hdiv
      omega

/-- Maximum element of a list of natural numbers (0 on empty list). -/
def listMax : List Nat → Nat
  | []      => 0
  | x :: xs => max x (listMax xs)

theorem listMax_nil : listMax [] = 0 := rfl

theorem listMax_cons (x : Nat) (xs : List Nat) :
    listMax (x :: xs) = max x (listMax xs) := rfl

theorem le_listMax_of_mem {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    x ≤ listMax xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [listMax_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_max_left x (listMax ys)
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right y (listMax ys))

theorem listMax_le_iff {xs : List Nat} {B : Nat} :
    listMax xs ≤ B ↔ ∀ x ∈ xs, x ≤ B := by
  induction xs with
  | nil => simp [listMax]
  | cons y ys ih =>
    simp only [listMax_cons, Nat.max_le, List.mem_cons, forall_eq_or_imp, ih]

theorem listMax_map_le {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) :
    listMax (xs.map f) ≤ listMax (xs.map g) := by
  rw [listMax_le_iff]
  intro y hy
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact Nat.le_trans (h x hx) (le_listMax_of_mem (List.mem_map_of_mem hx))

theorem listSum_map_le {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (List.mem_cons_self ..)
    have hrest := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem max_le_max {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) :
    max a b ≤ max c d := by
  omega

/-- Base-2 exponential tower: `tower 0 = 1`, `tower (k + 1) = 2 ^ (tower k)`. -/
def tower : Nat → Nat
  | 0     => 1
  | k + 1 => 2 ^ tower k

/-- Iterated base-2 exponentiation: `iterExp 0 x = x`, `iterExp (r + 1) x = 2 ^ (iterExp r x)`. -/
def iterExp : Nat → Nat → Nat
  | 0,     x => x
  | r + 1, x => 2 ^ iterExp r x

theorem tower_succ (k : Nat) : tower (k + 1) = 2 ^ tower k := rfl
theorem tower_two : tower 2 = 4 := rfl
theorem tower_three : tower 3 = 16 := rfl
theorem tower_four : tower 4 = 65536 := by simp [tower]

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
    · have hih := ih (by omega)
      have h2 : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k)
        simpa using this
      rw [Nat.pow_succ]
      omega

theorem tower_lt_succ (k : Nat) : tower k < tower (k + 1) := by
  rw [tower_succ]; exact lt_two_pow_self (tower k)

theorem tower_strictMono {a b : Nat} (h : a < b) : tower a < tower b := by
  induction h with
  | refl => exact tower_lt_succ a
  | step _ ih => exact Nat.lt_trans ih (tower_lt_succ _)

theorem tower_mono {a b : Nat} (h : a ≤ b) : tower a ≤ tower b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (tower_strictMono hlt)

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

/-! ## Section 1: Exact `ProofReceipt`, `ordCap`, `oneSidedBound`, and `cutJoin` -/

/-- Exact ordered-sequent symbol upper bound from `tree3_d4_native_stream_sequents.py`
    and `tree3_certificate_segmented_replay.py`:
    `S * 2048 * (C + 6)^3 * (W + 16)`. -/
def ordCap (S C W : Nat) : Nat :=
  S * 2048 * (C + 6) ^ 3 * (W + 16)

/-- Exact per-leaf / local-window ceiling `L` from `tree3_raw_prefix_guarded_cut_price.py`:
    `max (2^20 * (W + 64)^4) (32 * 16 * (C + 14) * (W + 16) + 512)`. -/
def oneSidedLeafCap (C W : Nat) : Nat :=
  max (2 ^ 20 * (W + 64) ^ 4) (32 * 16 * (C + 14) * (W + 16) + 512)

/-- Exact one-sided `tree3_rw_bar` symbol bound `Receipt(S, C, W).one_sided()` from
    `tree3_raw_prefix_guarded_cut_price.py`:
    `let L := oneSidedLeafCap C W; let N := S * L; 16 * N * (2 * N * L + L) * (1 + (L + 2 * N + 2) / 2)`. -/
def oneSidedBound (S C W : Nat) : Nat :=
  let L := oneSidedLeafCap C W
  let N := S * L
  16 * N * (2 * N * L + L) * (1 + (L + 2 * N + 2) / 2)

/-- Canonical proof receipt mirroring `Receipt(S, C, W)` + `ordCap` + `rw_lt_power`
    used across all R1, R2, and E11 closure scripts. -/
structure ProofReceipt where
  S        : Nat
  C        : Nat
  W        : Nat
  ordBound : Nat
  rwBitCap : Nat
  deriving Repr, DecidableEq

/-- Construct the canonical receipt directly from `(S, C, W)`. -/
def mkReceipt (S C W : Nat) : ProofReceipt :=
  { S        := S
    C        := C
    W        := W
    ordBound := ordCap S C W
    rwBitCap := bitlength (oneSidedBound S C W) }

/-- Exact multi-cut composition matching `sequent_cut_join` in
    `prove_e11_charge_sum_and_translation_cover.py`:
    each supplier cut adds `id` (+1), `L>` (+1 + S_i), and `Cut` (+1), totaling `+ S_i + 3`
    unshared sequent nodes, max context `≥ 2` when `inputs ≠ []`, and max width. -/
def cutJoin (outer : ProofReceipt) (inputs : List ProofReceipt) : ProofReceipt :=
  let S' := outer.S + (inputs.map (·.S)).sum + 3 * inputs.length
  let C' := max (max outer.C (listMax (inputs.map (·.C)))) (if inputs.isEmpty then 0 else 2)
  let W' := max outer.W (listMax (inputs.map (·.W)))
  mkReceipt S' C' W'

/-- Single conservative `Receipt.apply` step matching `tree3_raw_prefix_guarded_cut_price.py`:
    `Receipt(self.S + arg.S + 12, max self.C arg.C, max self.W arg.W)`. -/
def applyReceipt (outer arg : ProofReceipt) : ProofReceipt :=
  mkReceipt (outer.S + arg.S + 12) (max outer.C arg.C) (max outer.W arg.W)

/-- Iterated conservative `Receipt.apply` across a list of supplier receipts. -/
def applyJoin (outer : ProofReceipt) (inputs : List ProofReceipt) : ProofReceipt :=
  let S' := outer.S + (inputs.map (·.S)).sum + 12 * inputs.length
  let C' := max outer.C (listMax (inputs.map (·.C)))
  let W' := max outer.W (listMax (inputs.map (·.W)))
  mkReceipt S' C' W'

theorem mkReceipt_rwBitCap_valid (S C W : Nat) :
    oneSidedBound S C W < 2 ^ (mkReceipt S C W).rwBitCap :=
  lt_two_pow_bitlength (oneSidedBound S C W)

/-! ## Section 2: Monotonicity, A3 Comparison, and Algebraic Bitlength Bounds -/

theorem ordCap_mono {S1 S2 C1 C2 W1 W2 : Nat}
    (hS : S1 ≤ S2) (hC : C1 ≤ C2) (hW : W1 ≤ W2) :
    ordCap S1 C1 W1 ≤ ordCap S2 C2 W2 := by
  unfold ordCap
  have h1 : S1 * 2048 ≤ S2 * 2048 := Nat.mul_le_mul_right 2048 hS
  have h2 : (C1 + 6) ^ 3 ≤ (C2 + 6) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : W1 + 16 ≤ W2 + 16 := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

theorem oneSidedLeafCap_mono {C1 C2 W1 W2 : Nat} (hC : C1 ≤ C2) (hW : W1 ≤ W2) :
    oneSidedLeafCap C1 W1 ≤ oneSidedLeafCap C2 W2 := by
  unfold oneSidedLeafCap
  have h1 : 2 ^ 20 * (W1 + 64) ^ 4 ≤ 2 ^ 20 * (W2 + 64) ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
  have h2 : 32 * 16 * (C1 + 14) * (W1 + 16) + 512
      ≤ 32 * 16 * (C2 + 14) * (W2 + 16) + 512 :=
    Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left (32 * 16) (Nat.add_le_add_right hC 14))
        (Nat.add_le_add_right hW 16)) 512
  exact max_le_max h1 h2

theorem oneSidedLeafCap_ge_512 (C W : Nat) : 512 ≤ oneSidedLeafCap C W := by
  unfold oneSidedLeafCap
  have h1 : 512 ≤ 32 * 16 * (C + 14) * (W + 16) + 512 := by omega
  exact Nat.le_trans h1 (Nat.le_max_right _ _)

theorem oneSidedBound_mono {S1 S2 C1 C2 W1 W2 : Nat}
    (hS : S1 ≤ S2) (hC : C1 ≤ C2) (hW : W1 ≤ W2) :
    oneSidedBound S1 C1 W1 ≤ oneSidedBound S2 C2 W2 := by
  unfold oneSidedBound
  dsimp only
  have hL : oneSidedLeafCap C1 W1 ≤ oneSidedLeafCap C2 W2 := oneSidedLeafCap_mono hC hW
  have hN : S1 * oneSidedLeafCap C1 W1 ≤ S2 * oneSidedLeafCap C2 W2 :=
    Nat.mul_le_mul hS hL
  have hf1 : 16 * (S1 * oneSidedLeafCap C1 W1) ≤ 16 * (S2 * oneSidedLeafCap C2 W2) :=
    Nat.mul_le_mul_left 16 hN
  have hf2 :
      2 * (S1 * oneSidedLeafCap C1 W1) * oneSidedLeafCap C1 W1 + oneSidedLeafCap C1 W1
      ≤ 2 * (S2 * oneSidedLeafCap C2 W2) * oneSidedLeafCap C2 W2 + oneSidedLeafCap C2 W2 := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN) hL
    omega
  have hf3 :
      1 + (oneSidedLeafCap C1 W1 + 2 * (S1 * oneSidedLeafCap C1 W1) + 2) / 2
      ≤ 1 + (oneSidedLeafCap C2 W2 + 2 * (S2 * oneSidedLeafCap C2 W2) + 2) / 2 := by
    have hnum :
        oneSidedLeafCap C1 W1 + 2 * (S1 * oneSidedLeafCap C1 W1) + 2
        ≤ oneSidedLeafCap C2 W2 + 2 * (S2 * oneSidedLeafCap C2 W2) + 2 := by omega
    have hdiv := Nat.div_le_div_right (c := 2) hnum
    omega
  exact Nat.mul_le_mul (Nat.mul_le_mul hf1 hf2) hf3

/-- Astra's `Receipt.one_sided()` is strictly dominated by A3's master formula
    `16 * N * (8 * N * L + 2 * L) * ((L + 2 * N + 2) / 2 + 1)`. -/
theorem oneSidedBound_le_A3_master (S C W : Nat) :
    let L := oneSidedLeafCap C W
    let N := S * L
    oneSidedBound S C W ≤ 16 * N * (8 * N * L + 2 * L) * ((L + 2 * N + 2) / 2 + 1) := by
  unfold oneSidedBound
  dsimp only
  generalize oneSidedLeafCap C W = L
  have hmid : 2 * (S * L) * L + L ≤ 8 * (S * L) * L + 2 * L := by
    rw [Nat.mul_assoc 2 (S * L) L, Nat.mul_assoc 8 (S * L) L]
    omega
  have hcomm : 1 + (L + 2 * (S * L) + 2) / 2 = (L + 2 * (S * L) + 2) / 2 + 1 := Nat.add_comm ..
  rw [hcomm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmid)

/-- Comparing `cutJoin` (`+ 3k`) against conservative `applyJoin` (`+ 12k`) when `outer.C ≥ 2`. -/
theorem cutJoin_le_applyJoin (outer : ProofReceipt) (inputs : List ProofReceipt)
    (hC : 2 ≤ outer.C) :
    (cutJoin outer inputs).S ≤ (applyJoin outer inputs).S ∧
    (cutJoin outer inputs).C ≤ (applyJoin outer inputs).C ∧
    (cutJoin outer inputs).W ≤ (applyJoin outer inputs).W ∧
    oneSidedBound (cutJoin outer inputs).S (cutJoin outer inputs).C (cutJoin outer inputs).W
      ≤ oneSidedBound (applyJoin outer inputs).S (applyJoin outer inputs).C (applyJoin outer inputs).W := by
  have hS : (cutJoin outer inputs).S ≤ (applyJoin outer inputs).S := by
    simp only [cutJoin, applyJoin, mkReceipt]; omega
  have hC' : (cutJoin outer inputs).C ≤ (applyJoin outer inputs).C := by
    simp only [cutJoin, applyJoin, mkReceipt]
    cases inputs.isEmpty <;> simp <;> omega
  have hW : (cutJoin outer inputs).W ≤ (applyJoin outer inputs).W := by
    simp only [cutJoin, applyJoin, mkReceipt]; exact Nat.le_refl _
  exact ⟨hS, hC', hW, oneSidedBound_mono hS hC' hW⟩

/-- General algebraic power-of-2 bitlength upper bound for `oneSidedBound S C W`:
    if `1 ≤ S < 2^s`, `C + 14 < 2^c`, `W + 64 < 2^w`, then
    `oneSidedBound S C W < 2 ^ (8 + 3 * s + 4 * max (20 + 4 * w) (9 + c + w))`. -/
theorem oneSidedBound_lt_pow2 {S C W s c w : Nat}
    (hS1 : 1 ≤ S) (hS : S < 2 ^ s) (hC : C + 14 < 2 ^ c) (hW : W + 64 < 2 ^ w) :
    oneSidedBound S C W < 2 ^ (8 + 3 * s + 4 * max (20 + 4 * w) (9 + c + w)) := by
  unfold oneSidedBound
  dsimp only
  generalize hL_def : oneSidedLeafCap C W = L
  have hL_ge : 512 ≤ L := hL_def ▸ oneSidedLeafCap_ge_512 C W
  generalize hl_def : max (20 + 4 * w) (9 + c + w) = l
  have hl1 : 20 + 4 * w ≤ l := hl_def ▸ Nat.le_max_left ..
  have hl2 : 9 + c + w ≤ l := hl_def ▸ Nat.le_max_right ..
  -- Step 1: L < 2^l
  have hL_lt : L < 2 ^ l := by
    rw [← hL_def]
    unfold oneSidedLeafCap
    have hbranch1 : 2 ^ 20 * (W + 64) ^ 4 < 2 ^ l := by
      have hw4 : (W + 64) ^ 4 < (2 ^ w) ^ 4 := Nat.pow_lt_pow_left hW (by decide)
      have h1 : 2 ^ 20 * (W + 64) ^ 4 < 2 ^ 20 * (2 ^ w) ^ 4 :=
        Nat.mul_lt_mul_of_pos_left hw4 (Nat.pow_pos (by decide))
      have h2 : 2 ^ 20 * (2 ^ w) ^ 4 = 2 ^ (20 + 4 * w) := by
        rw [← Nat.pow_mul, Nat.mul_comm w 4, ← Nat.pow_add]
      have h3 : 2 ^ (20 + 4 * w) ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl1
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq h1 h2) h3
    have hbranch2 : 32 * 16 * (C + 14) * (W + 16) + 512 < 2 ^ l := by
      have hC1 : C + 14 ≤ 2 ^ c - 1 := by omega
      have hW1 : W + 16 ≤ 2 ^ w - 1 := by omega
      have hprod : (C + 14) * (W + 16) + 1 < 2 ^ c * 2 ^ w := by
        have hle : (C + 14) * (W + 16) ≤ (2 ^ c - 1) * (2 ^ w - 1) :=
          Nat.mul_le_mul hC1 hW1
        have hc2 : 2 ≤ 2 ^ c := by omega
        have hw2 : 2 ≤ 2 ^ w := by omega
        have ha : (2 ^ c - 1) * (2 ^ w - 1) + (2 ^ c - 1) = (2 ^ c - 1) * 2 ^ w := by
          have : 2 ^ w - 1 + 1 = 2 ^ w := by omega
          rw [← Nat.mul_add_one, this]
        have hb : (2 ^ c - 1) * 2 ^ w + 2 ^ w = 2 ^ c * 2 ^ w := by
          have : 2 ^ c - 1 + 1 = 2 ^ c := by omega
          rw [← Nat.add_one_mul, this]
        omega
      have h512 : 32 * 16 * (C + 14) * (W + 16) + 512 = 2 ^ 9 * ((C + 14) * (W + 16) + 1) := by
        calc 32 * 16 * (C + 14) * (W + 16) + 512
            = 512 * ((C + 14) * (W + 16)) + 512 := by
                rw [show 32 * 16 = 512 from rfl, Nat.mul_assoc 512 (C + 14) (W + 16)]
          _ = 512 * ((C + 14) * (W + 16) + 1) := (Nat.mul_add_one 512 ((C + 14) * (W + 16))).symm
          _ = 2 ^ 9 * ((C + 14) * (W + 16) + 1) := rfl
      rw [h512]
      have h1 : 2 ^ 9 * ((C + 14) * (W + 16) + 1) < 2 ^ 9 * (2 ^ c * 2 ^ w) :=
        Nat.mul_lt_mul_of_pos_left hprod (Nat.pow_pos (by decide))
      have h2 : 2 ^ 9 * (2 ^ c * 2 ^ w) = 2 ^ (9 + c + w) := by
        rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_assoc]
      have h3 : 2 ^ (9 + c + w) ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl2
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq h1 h2) h3
    exact Nat.max_lt.mpr ⟨hbranch1, hbranch2⟩
  -- Step 2: N = S * L < 2^(s + l)
  generalize hN_def : S * L = N
  have hL_le_N : L ≤ N := by
    rw [← hN_def]
    calc L = 1 * L := (Nat.one_mul L).symm
      _ ≤ S * L := Nat.mul_le_mul_right L hS1
  have hN_lt : N < 2 ^ (s + l) := by
    rw [← hN_def, Nat.pow_add]
    exact Nat.mul_lt_mul'' hS hL_lt
  -- Step 3: 2 * N * L + L < 2^(2 + s + 2*l)
  have hmid_lt : 2 * N * L + L < 2 ^ (2 + s + 2 * l) := by
    have hL_le_NL : L ≤ N * L := by
      calc L = 1 * L := (Nat.one_mul L).symm
        _ ≤ N * L := Nat.mul_le_mul_right L (by omega)
    have hle4 : 2 * N * L + L ≤ 4 * (N * L) := by
      rw [Nat.mul_assoc 2 N L]
      omega
    have h3 : 4 * (N * L) < 4 * (2 ^ (s + l) * 2 ^ l) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hN_lt hL_lt) (by decide)
    have h4 : 4 * (2 ^ (s + l) * 2 ^ l) = 2 ^ (2 + s + 2 * l) := by
      calc 4 * (2 ^ (s + l) * 2 ^ l)
          = 2 ^ 2 * 2 ^ (s + l + l) := by
              rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
        _ = 2 ^ (2 + (s + l + l)) := (Nat.pow_add 2 2 _).symm
        _ = 2 ^ (2 + s + 2 * l) := congrArg (2 ^ ·) (by omega)
    exact Nat.lt_of_le_of_lt hle4 (Nat.lt_of_lt_of_eq h3 h4)
  -- Step 4: 1 + (L + 2 * N + 2) / 2 < 2^(2 + s + l)
  have hlast_lt : 1 + (L + 2 * N + 2) / 2 < 2 ^ (2 + s + l) := by
    have h1 : 1 + (L + 2 * N + 2) / 2 ≤ 4 * N := by omega
    have h2 : 4 * N < 4 * 2 ^ (s + l) := Nat.mul_lt_mul_of_pos_left hN_lt (by decide)
    have h3 : 4 * 2 ^ (s + l) = 2 ^ (2 + s + l) := by
      calc 4 * 2 ^ (s + l)
          = 2 ^ 2 * 2 ^ (s + l) := rfl
        _ = 2 ^ (2 + (s + l)) := (Nat.pow_add 2 2 (s + l)).symm
        _ = 2 ^ (2 + s + l) := congrArg (2 ^ ·) (by omega)
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_eq h2 h3)
  -- Step 5: combine all four factors
  have hf1 : 16 * N < 2 ^ (4 + s + l) := by
    have h1 : 16 * N < 16 * 2 ^ (s + l) := Nat.mul_lt_mul_of_pos_left hN_lt (by decide)
    have h2 : 16 * 2 ^ (s + l) = 2 ^ (4 + s + l) := by
      calc 16 * 2 ^ (s + l)
          = 2 ^ 4 * 2 ^ (s + l) := rfl
        _ = 2 ^ (4 + (s + l)) := (Nat.pow_add 2 4 (s + l)).symm
        _ = 2 ^ (4 + s + l) := congrArg (2 ^ ·) (by omega)
    exact Nat.lt_of_lt_of_eq h1 h2
  have hprod :
      16 * N * (2 * N * L + L) * (1 + (L + 2 * N + 2) / 2)
      < 2 ^ (4 + s + l) * 2 ^ (2 + s + 2 * l) * 2 ^ (2 + s + l) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hf1 hmid_lt) hlast_lt
  have hcomb :
      2 ^ (4 + s + l) * 2 ^ (2 + s + 2 * l) * 2 ^ (2 + s + l)
      = 2 ^ (8 + 3 * s + 4 * l) := by
    calc 2 ^ (4 + s + l) * 2 ^ (2 + s + 2 * l) * 2 ^ (2 + s + l)
        = 2 ^ ((4 + s + l) + (2 + s + 2 * l)) * 2 ^ (2 + s + l) := by rw [← Nat.pow_add]
      _ = 2 ^ (((4 + s + l) + (2 + s + 2 * l)) + (2 + s + l)) := (Nat.pow_add ..).symm
      _ = 2 ^ (8 + 3 * s + 4 * l) := congrArg (2 ^ ·) (by omega)
  exact Nat.lt_of_lt_of_eq hprod hcomb

/-! ## Section 3: Formal Sequent Derivations & Cut-Composition Soundness -/

/-- Two-sided sequent derivation tree mirroring `tree3_sequent_translation.Calculus`
    and `tree3_d4_native_stream_sequents.EndpointRows`, explicitly tracking open
    cut-hypothesis leaves (`openHyp`), context size `ctx = |Γ| + |Δ|`, and max width `wid`. -/
inductive SeqDeriv where
  | leaf    (ctx wid : Nat) : SeqDeriv
  | openHyp (idx ctx wid : Nat) : SeqDeriv
  | unary   (ctx wid : Nat) (p : SeqDeriv) : SeqDeriv
  | binary  (ctx wid : Nat) (p1 p2 : SeqDeriv) : SeqDeriv
  deriving Repr, DecidableEq

/-- Exact unshared sequent node count (matching `counts[j] = 1 + sum(counts[k] for k in parents)`). -/
def SeqDeriv.unshared : SeqDeriv → Nat
  | .leaf _ _        => 1
  | .openHyp _ _ _   => 1
  | .unary _ _ p     => 1 + p.unshared
  | .binary _ _ p q  => 1 + p.unshared + q.unshared

/-- Exact maximum sequent context cardinality `|Γ| + |Δ|` across all nodes in the tree. -/
def SeqDeriv.maxCtx : SeqDeriv → Nat
  | .leaf c _        => c
  | .openHyp _ c _   => c
  | .unary c _ p     => max c p.maxCtx
  | .binary c _ p q  => max c (max p.maxCtx q.maxCtx)

/-- Exact maximum formula/data width across all nodes in the tree. -/
def SeqDeriv.maxWidth : SeqDeriv → Nat
  | .leaf _ w        => w
  | .openHyp _ _ w   => w
  | .unary _ w p     => max w p.maxWidth
  | .binary _ w p q  => max w (max p.maxWidth q.maxWidth)

/-- List of open cut-hypothesis indices occurring in the derivation tree. -/
def SeqDeriv.openHyps : SeqDeriv → List Nat
  | .leaf _ _        => []
  | .openHyp i _ _   => [i]
  | .unary _ _ p     => p.openHyps
  | .binary _ _ p q  => p.openHyps ++ q.openHyps

/-- A derivation is closed iff it has zero open cut-hypothesis assumptions. -/
def SeqDeriv.isClosed (d : SeqDeriv) : Prop :=
  d.openHyps = []

/-- Exact occurrence count of open cut-hypothesis `idx` in `d`. -/
def SeqDeriv.useCount (idx : Nat) : SeqDeriv → Nat
  | .leaf _ _        => 0
  | .openHyp i _ _   => if i = idx then 1 else 0
  | .unary _ _ p     => p.useCount idx
  | .binary _ _ p q  => p.useCount idx + q.useCount idx

theorem SeqDeriv.unshared_pos (d : SeqDeriv) : 1 ≤ d.unshared := by
  cases d <;> simp [SeqDeriv.unshared] <;> omega

/-- A closed derivation certified by a `ProofReceipt`. -/
structure CertifiedDeriv (r : ProofReceipt) where
  deriv   : SeqDeriv
  hClosed : deriv.isClosed
  hS      : deriv.unshared ≤ r.S
  hC      : deriv.maxCtx ≤ r.C
  hW      : deriv.maxWidth ≤ r.W
  hOrd    : ordCap r.S r.C r.W ≤ r.ordBound
  hBit    : oneSidedBound r.S r.C r.W < 2 ^ r.rwBitCap

/-- Any `CertifiedDeriv r` has both its ordered and one-sided `tree3_rw_bar` symbol counts
    strictly bounded by `r.ordBound` and `2 ^ r.rwBitCap`. -/
theorem CertifiedDeriv.bounds {r : ProofReceipt} (cd : CertifiedDeriv r) :
    ordCap cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth ≤ r.ordBound ∧
    oneSidedBound cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth
      ≤ oneSidedBound r.S r.C r.W ∧
    oneSidedBound cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth < 2 ^ r.rwBitCap := by
  have h1 := Nat.le_trans (ordCap_mono cd.hS cd.hC cd.hW) cd.hOrd
  have h2 := oneSidedBound_mono cd.hS cd.hC cd.hW
  have h3 := Nat.lt_of_le_of_lt h2 cd.hBit
  exact ⟨h1, h2, h3⟩

/-! ### 3.1 Exact Soundness of `sequent_cut_join` (`id` + `L>` + `Cut`) -/

/-- One step of `sequent_cut_join` matching `prove_e11_charge_sum_and_translation_cover.py`
    lines 1786–1788:
    `id_n = leaf 2 tailW`, `use_n = binary 2 curW sup id_n`, `cut_n = binary 1 curW cur use_n`. -/
def sequentCutJoinStep (cur sup : SeqDeriv) (tailW curW : Nat) : SeqDeriv :=
  let idNode  := SeqDeriv.leaf 2 tailW
  let useNode := SeqDeriv.binary 2 curW sup idNode
  SeqDeriv.binary 1 curW cur useNode

/-- Multi-cut `sequent_cut_join` over an ordered list of `(supplier, tailW, curW)` steps. -/
def sequentCutJoinDeriv : SeqDeriv → List (SeqDeriv × Nat × Nat) → SeqDeriv
  | cur, []                     => cur
  | cur, (sup, tw, cw) :: rest  =>
      sequentCutJoinDeriv (sequentCutJoinStep cur sup tw cw) rest

theorem sequentCutJoinStep_unshared (cur sup : SeqDeriv) (tw cw : Nat) :
    (sequentCutJoinStep cur sup tw cw).unshared = cur.unshared + sup.unshared + 3 := by
  simp [sequentCutJoinStep, SeqDeriv.unshared]
  omega

theorem sequentCutJoinStep_closed {cur sup : SeqDeriv} (tw cw : Nat)
    (hc : cur.isClosed) (hs : sup.isClosed) :
    (sequentCutJoinStep cur sup tw cw).isClosed := by
  simp only [sequentCutJoinStep, SeqDeriv.isClosed, SeqDeriv.openHyps] at hc hs ⊢
  simp [hc, hs]

theorem sequentCutJoinStep_maxCtx (cur sup : SeqDeriv) (tw cw : Nat) :
    (sequentCutJoinStep cur sup tw cw).maxCtx = max (max cur.maxCtx sup.maxCtx) 2 := by
  simp [sequentCutJoinStep, SeqDeriv.maxCtx]
  omega

theorem sequentCutJoinStep_maxWidth (cur sup : SeqDeriv) (tw cw : Nat) :
    (sequentCutJoinStep cur sup tw cw).maxWidth
      = max (max cur.maxWidth sup.maxWidth) (max tw cw) := by
  simp [sequentCutJoinStep, SeqDeriv.maxWidth]
  omega

theorem sequentCutJoinDeriv_unshared (outer : SeqDeriv)
    (sups : List (SeqDeriv × Nat × Nat)) :
    (sequentCutJoinDeriv outer sups).unshared
      = outer.unshared + (sups.map (fun x => x.1.unshared)).sum + 3 * sups.length := by
  induction sups generalizing outer with
  | nil => simp [sequentCutJoinDeriv]
  | cons hd tl ih =>
    rcases hd with ⟨sup, tw, cw⟩
    simp only [sequentCutJoinDeriv, List.map_cons, List.sum_cons, List.length_cons]
    rw [ih (sequentCutJoinStep outer sup tw cw), sequentCutJoinStep_unshared]
    omega

theorem sequentCutJoinDeriv_closed (outer : SeqDeriv)
    (sups : List (SeqDeriv × Nat × Nat))
    (hOuter : outer.isClosed)
    (hSups : ∀ x ∈ sups, x.1.isClosed) :
    (sequentCutJoinDeriv outer sups).isClosed := by
  induction sups generalizing outer with
  | nil => exact hOuter
  | cons hd tl ih =>
    rcases hd with ⟨sup, tw, cw⟩
    have hsup := hSups (sup, tw, cw) (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x.1.isClosed := fun x hx => hSups x (List.mem_cons_of_mem _ hx)
    exact ih (sequentCutJoinStep outer sup tw cw)
      (sequentCutJoinStep_closed tw cw hOuter hsup) htl

theorem sequentCutJoinDeriv_maxCtx (outer : SeqDeriv)
    (sups : List (SeqDeriv × Nat × Nat)) :
    (sequentCutJoinDeriv outer sups).maxCtx
      = max (max outer.maxCtx (listMax (sups.map (fun x => x.1.maxCtx))))
            (if sups.isEmpty then 0 else 2) := by
  induction sups generalizing outer with
  | nil =>
    simp [sequentCutJoinDeriv, listMax]
  | cons hd tl ih =>
    rcases hd with ⟨sup, tw, cw⟩
    simp only [sequentCutJoinDeriv, List.map_cons, listMax_cons, List.isEmpty_cons]
    rw [ih (sequentCutJoinStep outer sup tw cw), sequentCutJoinStep_maxCtx]
    cases tl.isEmpty <;> simp <;> omega

theorem sequentCutJoinDeriv_maxWidth_le (outer : SeqDeriv)
    (sups : List (SeqDeriv × Nat × Nat))
    (hW : ∀ x ∈ sups, x.2.1 ≤ outer.maxWidth ∧ x.2.2 ≤ outer.maxWidth) :
    (sequentCutJoinDeriv outer sups).maxWidth
      ≤ max outer.maxWidth (listMax (sups.map (fun x => x.1.maxWidth))) := by
  induction sups generalizing outer with
  | nil =>
    simp [sequentCutJoinDeriv, listMax]
  | cons hd tl ih =>
    rcases hd with ⟨sup, tw, cw⟩
    have hhd := hW (sup, tw, cw) (List.mem_cons_self ..)
    dsimp only at hhd
    have hstep_ge : outer.maxWidth ≤ (sequentCutJoinStep outer sup tw cw).maxWidth := by
      rw [sequentCutJoinStep_maxWidth]; omega
    have htl : ∀ x ∈ tl,
        x.2.1 ≤ (sequentCutJoinStep outer sup tw cw).maxWidth ∧
        x.2.2 ≤ (sequentCutJoinStep outer sup tw cw).maxWidth := by
      intro x hx
      have hx' := hW x (List.mem_cons_of_mem _ hx)
      exact ⟨Nat.le_trans hx'.1 hstep_ge, Nat.le_trans hx'.2 hstep_ge⟩
    simp only [sequentCutJoinDeriv, List.map_cons, listMax_cons]
    have hih := ih (sequentCutJoinStep outer sup tw cw) htl
    rw [sequentCutJoinStep_maxWidth] at hih
    omega

/-- **Main Soundness Theorem (`sequent_cut_join_sound`)**:
    Given a certified closed outer wrapper `cdOut : CertifiedDeriv rOut` and certified closed
    supplier derivations for `inputs`, splicing via `sequent_cut_join` produces a certified closed
    derivation `CertifiedDeriv (cutJoin rOut inputs)` with 0 open assumptions and certified
    `ordCap` and `oneSidedBound`! -/
def sequent_cut_join_sound
    {rOut : ProofReceipt} (cdOut : CertifiedDeriv rOut)
    (inputs : List (Sigma fun r : ProofReceipt => CertifiedDeriv r × Nat × Nat))
    (hWidths : ∀ x ∈ inputs, x.2.2.1 ≤ cdOut.deriv.maxWidth ∧ x.2.2.2 ≤ cdOut.deriv.maxWidth) :
    CertifiedDeriv (cutJoin rOut (inputs.map (·.1))) :=
  let supList := inputs.map (fun x => (x.2.1.deriv, x.2.2.1, x.2.2.2))
  { deriv := sequentCutJoinDeriv cdOut.deriv supList
    hClosed := by
      apply sequentCutJoinDeriv_closed cdOut.deriv supList cdOut.hClosed
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
      exact x.2.1.hClosed
    hS := by
      have hun := sequentCutJoinDeriv_unshared cdOut.deriv supList
      rw [hun]
      simp only [cutJoin, mkReceipt, supList, List.map_map, List.length_map, Function.comp_def]
      have hsum :
          (inputs.map (fun x => x.2.1.deriv.unshared)).sum
          ≤ (inputs.map (fun x => x.1.S)).sum :=
        listSum_map_le (fun x _ => x.2.1.hS)
      have hOutS := cdOut.hS
      omega
    hC := by
      have hctx := sequentCutJoinDeriv_maxCtx cdOut.deriv supList
      rw [hctx]
      simp only [cutJoin, mkReceipt, supList, List.map_map, List.isEmpty_map, Function.comp_def]
      have hmaxC :
          listMax (inputs.map (fun x => x.2.1.deriv.maxCtx))
          ≤ listMax (inputs.map (fun x => x.1.C)) :=
        listMax_map_le (fun x _ => x.2.1.hC)
      have hOutC := cdOut.hC
      cases inputs.isEmpty <;> simp <;> omega
    hW := by
      have hwid :
          (sequentCutJoinDeriv cdOut.deriv supList).maxWidth
          ≤ max cdOut.deriv.maxWidth (listMax (supList.map (fun x => x.1.maxWidth))) := by
        apply sequentCutJoinDeriv_maxWidth_le cdOut.deriv supList
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hWidths x hx
      simp only [cutJoin, mkReceipt, supList, List.map_map, Function.comp_def] at hwid ⊢
      have hmaxW :
          listMax (inputs.map (fun x => x.2.1.deriv.maxWidth))
          ≤ listMax (inputs.map (fun x => x.1.W)) :=
        listMax_map_le (fun x _ => x.2.1.hW)
      have hOutW := cdOut.hW
      omega
    hOrd := Nat.le_refl _
    hBit := mkReceipt_rwBitCap_valid .. }

/-! ### 3.2 General Cut-Hypothesis Splicing Soundness (`spliceHyps`) -/

/-- Splice closed sub-derivations `supply i` into every `openHyp i` leaf of `d`. -/
def spliceHyps (supply : Nat → SeqDeriv) : SeqDeriv → SeqDeriv
  | .leaf c w       => .leaf c w
  | .openHyp i _ _  => supply i
  | .unary c w p    => .unary c w (spliceHyps supply p)
  | .binary c w p q => .binary c w (spliceHyps supply p) (spliceHyps supply q)

/-- Splicing closed sub-derivations into every referenced open hypothesis yields a closed derivation. -/
theorem spliceHyps_closed (supply : Nat → SeqDeriv) (d : SeqDeriv)
    (hSup : ∀ i ∈ d.openHyps, (supply i).isClosed) :
    (spliceHyps supply d).isClosed := by
  induction d with
  | leaf c w => rfl
  | openHyp i c w =>
    exact hSup i (List.mem_cons_self ..)
  | unary c w p ih =>
    exact ih hSup
  | binary c w p q ihp ihq =>
    simp only [spliceHyps, SeqDeriv.isClosed, SeqDeriv.openHyps]
    have hp := ihp (fun i hi => hSup i (List.mem_append_left _ hi))
    have hq := ihq (fun i hi => hSup i (List.mem_append_right _ hi))
    simp only [SeqDeriv.isClosed] at hp hq
    simp [hp, hq]

/-- Exact unshared node-count upper bound for general cut-hypothesis splicing across `k` hypotheses
    with arbitrary multiplicities `d.useCount i`:
    `unshared (spliceHyps supply d) ≤ d.unshared + ∑_{i < k} d.useCount i * (supply i).unshared`. -/
def weightedSum (k : Nat) (f : Nat → Nat) : Nat :=
  match k with
  | 0     => 0
  | n + 1 => weightedSum n f + f n

theorem weightedSum_add (k : Nat) (f g : Nat → Nat) :
    weightedSum k (fun i => f i + g i) = weightedSum k f + weightedSum k g := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [weightedSum, ih]
    omega

theorem weightedSum_le (k : Nat) {f g : Nat → Nat} (h : ∀ i < k, f i ≤ g i) :
    weightedSum k f ≤ weightedSum k g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [weightedSum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem weightedSum_single {k i : Nat} (hi : i < k) (g : Nat → Nat) :
    weightedSum k (fun j => (if i = j then 1 else 0) * g j) = g i := by
  induction k with
  | zero => omega
  | succ n ih =>
    simp only [weightedSum]
    by_cases h : i = n
    · subst h
      have hzero : ∀ m, (∀ j < m, i ≠ j) →
          weightedSum m (fun j => (if i = j then 1 else 0) * g j) = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m' ihm =>
          simp only [weightedSum]
          have hne : i ≠ m' := hm m' (Nat.lt_succ_self m')
          have h1 := ihm (fun j hj => hm j (Nat.lt_succ_of_lt hj))
          simp [hne, h1]
      have hz := hzero i (fun j hj => Nat.ne_of_gt hj)
      simp [hz]
    · have hlt : i < n := by omega
      have hih := ih hlt
      simp [h, hih]

theorem spliceHyps_unshared_weighted (supply : Nat → SeqDeriv) (k : Nat) (d : SeqDeriv)
    (hBound : ∀ i ∈ d.openHyps, i < k) :
    (spliceHyps supply d).unshared
      ≤ d.unshared + weightedSum k (fun i => d.useCount i * (supply i).unshared) := by
  induction d with
  | leaf c w =>
    simp [spliceHyps, SeqDeriv.unshared]
  | openHyp i c w =>
    have hi : i < k := hBound i (List.mem_cons_self ..)
    simp only [spliceHyps, SeqDeriv.unshared, SeqDeriv.useCount]
    rw [weightedSum_single hi (fun j => (supply j).unshared)]
    omega
  | unary c w p ih =>
    simp only [spliceHyps, SeqDeriv.unshared, SeqDeriv.useCount]
    have hp := ih hBound
    omega
  | binary c w p q ihp ihq =>
    have hp := ihp (fun i hi => hBound i (List.mem_append_left _ hi))
    have hq := ihq (fun i hi => hBound i (List.mem_append_right _ hi))
    simp only [spliceHyps, SeqDeriv.unshared, SeqDeriv.useCount]
    have hsum :
        weightedSum k (fun i => (p.useCount i + q.useCount i) * (supply i).unshared)
        = weightedSum k (fun i => p.useCount i * (supply i).unshared)
          + weightedSum k (fun i => q.useCount i * (supply i).unshared) := by
      have hpt : (fun i => (p.useCount i + q.useCount i) * (supply i).unshared)
          = (fun i => p.useCount i * (supply i).unshared + q.useCount i * (supply i).unshared) := by
        funext i; exact Nat.add_mul ..
      rw [hpt, weightedSum_add]
    rw [hsum]
    omega

/-- Linear (single-use) cut-hypothesis splicing: when each hypothesis `i < k` is used at most once,
    `unshared (spliceHyps supply d) ≤ d.unshared + ∑_{i < k} (supply i).unshared`. -/
theorem spliceHyps_unshared_linear (supply : Nat → SeqDeriv) (k : Nat) (d : SeqDeriv)
    (hBound : ∀ i ∈ d.openHyps, i < k)
    (hLinear : ∀ i < k, d.useCount i ≤ 1) :
    (spliceHyps supply d).unshared
      ≤ d.unshared + weightedSum k (fun i => (supply i).unshared) := by
  have h1 := spliceHyps_unshared_weighted supply k d hBound
  have h2 : weightedSum k (fun i => d.useCount i * (supply i).unshared)
      ≤ weightedSum k (fun i => (supply i).unshared) := by
    apply weightedSum_le
    intro i hi
    have hlin := hLinear i hi
    calc d.useCount i * (supply i).unshared
        ≤ 1 * (supply i).unshared := Nat.mul_le_mul_right _ hlin
      _ = (supply i).unshared := Nat.one_mul _
  omega

theorem spliceHyps_maxCtx_le (supply : Nat → SeqDeriv) (C_sup : Nat) (d : SeqDeriv)
    (hC : ∀ i ∈ d.openHyps, (supply i).maxCtx ≤ C_sup) :
    (spliceHyps supply d).maxCtx ≤ max d.maxCtx C_sup := by
  induction d with
  | leaf c w => exact Nat.le_max_left c C_sup
  | openHyp i c w =>
    have hi := hC i (List.mem_cons_self ..)
    simp only [spliceHyps, SeqDeriv.maxCtx]
    omega
  | unary c w p ih =>
    have hp := ih hC
    simp only [spliceHyps, SeqDeriv.maxCtx]
    omega
  | binary c w p q ihp ihq =>
    have hp := ihp (fun i hi => hC i (List.mem_append_left _ hi))
    have hq := ihq (fun i hi => hC i (List.mem_append_right _ hi))
    simp only [spliceHyps, SeqDeriv.maxCtx]
    omega

theorem spliceHyps_maxWidth_le (supply : Nat → SeqDeriv) (W_sup : Nat) (d : SeqDeriv)
    (hW : ∀ i ∈ d.openHyps, (supply i).maxWidth ≤ W_sup) :
    (spliceHyps supply d).maxWidth ≤ max d.maxWidth W_sup := by
  induction d with
  | leaf c w => exact Nat.le_max_left w W_sup
  | openHyp i c w =>
    have hi := hW i (List.mem_cons_self ..)
    simp only [spliceHyps, SeqDeriv.maxWidth]
    omega
  | unary c w p ih =>
    have hp := ih hW
    simp only [spliceHyps, SeqDeriv.maxWidth]
    omega
  | binary c w p q ihp ihq =>
    have hp := ihp (fun i hi => hW i (List.mem_append_left _ hi))
    have hq := ihq (fun i hi => hW i (List.mem_append_right _ hi))
    simp only [spliceHyps, SeqDeriv.maxWidth]
    omega

theorem weightedSum_succ_left (n : Nat) (g : Nat → Nat) :
    weightedSum (n + 1) g = g 0 + weightedSum n (fun i => g (i + 1)) := by
  induction n with
  | zero => simp [weightedSum]
  | succ k ih =>
    change weightedSum (k + 1) g + g (k + 1) = g 0 + (weightedSum k (fun i => g (i + 1)) + g (k + 1))
    rw [ih]
    omega

/-- Helper relating `weightedSum` to `List.sum` over any indexed list. -/
theorem weightedSum_eq_listSum {α : Type} (xs : List α) (f : α → Nat) :
    weightedSum xs.length (fun i => if h : i < xs.length then f (xs[i]'h) else 0)
      = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [weightedSum_succ_left]
    have h0 : (if h : 0 < rest.length + 1 then f ((x :: rest)[0]'h) else 0) = f x := by
      simp
    rw [h0]
    have hrest :
        weightedSum rest.length
          (fun i => if h : i + 1 < rest.length + 1 then f ((x :: rest)[i + 1]'h) else 0)
        = weightedSum rest.length
          (fun i => if h : i < rest.length then f (rest[i]'h) else 0) := by
      have hpt :
          (fun i => if h : i + 1 < rest.length + 1 then f ((x :: rest)[i + 1]'h) else 0)
          = (fun i => if h : i < rest.length then f (rest[i]'h) else 0) := by
        funext i
        by_cases hi : i < rest.length
        · have hi1 : i + 1 < rest.length + 1 := Nat.succ_lt_succ hi
          simp [hi, hi1]
        · have hi1 : ¬ (i + 1 < rest.length + 1) := by omega
          simp [hi, hi1]
      rw [hpt]
    rw [hrest, ih]

/-- **General Cut-Hypothesis Splicing Soundness (`spliceHyps_cutJoin_sound`)**:
    If an outer derivation `outer` with `(S_out, C_out, W_out)` uses `k` external cut-hypotheses
    (each at most once) supplied by closed sub-derivations certified by `inputs`, then splicing
    them produces a closed derivation strictly certified by `cutJoin outerReceipt inputs`! -/
def spliceHyps_cutJoin_sound
    (outer : SeqDeriv) (rOut : ProofReceipt)
    (hOutS : outer.unshared ≤ rOut.S)
    (hOutC : outer.maxCtx ≤ rOut.C)
    (hOutW : outer.maxWidth ≤ rOut.W)
    (inputs : List (Sigma fun r : ProofReceipt => CertifiedDeriv r))
    (hBound : ∀ i ∈ outer.openHyps, i < inputs.length)
    (hLinear : ∀ i < inputs.length, outer.useCount i ≤ 1) :
    CertifiedDeriv (cutJoin rOut (inputs.map (·.1))) :=
  let supply : Nat → SeqDeriv := fun i =>
    if h : i < inputs.length then (inputs[i]'h).2.deriv else SeqDeriv.leaf 0 0
  { deriv := spliceHyps supply outer
    hClosed := by
      apply spliceHyps_closed supply outer
      intro i hi
      have hlt := hBound i hi
      simp only [supply, hlt, ↓reduceDIte]
      exact (inputs[i]'hlt).2.hClosed
    hS := by
      have h1 := spliceHyps_unshared_linear supply inputs.length outer hBound hLinear
      have h2 :
          weightedSum inputs.length (fun i => (supply i).unshared)
          ≤ weightedSum inputs.length (fun i => if h : i < inputs.length then (inputs[i]'h).1.S else 0) := by
        apply weightedSum_le
        intro i hi
        simp only [supply, hi, ↓reduceDIte]
        exact (inputs[i]'hi).2.hS
      have h3 :
          weightedSum inputs.length (fun i => if h : i < inputs.length then (inputs[i]'h).1.S else 0)
          = ((inputs.map (·.1)).map (·.S)).sum := by
        have hws := weightedSum_eq_listSum inputs (fun x => x.1.S)
        simp only [List.map_map, Function.comp_def]
        exact hws
      simp only [cutJoin, mkReceipt]
      omega
    hC := by
      have h1 := spliceHyps_maxCtx_le supply (listMax ((inputs.map (·.1)).map (·.C))) outer (by
        intro i hi
        have hlt := hBound i hi
        simp only [supply, hlt, ↓reduceDIte]
        have hci := (inputs[i]'hlt).2.hC
        have hmem : (inputs[i]'hlt).1.C ∈ (inputs.map (·.1)).map (·.C) :=
          List.mem_map_of_mem (List.mem_map_of_mem (List.getElem_mem hlt))
        exact Nat.le_trans hci (le_listMax_of_mem hmem))
      simp only [cutJoin, mkReceipt]
      omega
    hW := by
      have h1 := spliceHyps_maxWidth_le supply (listMax ((inputs.map (·.1)).map (·.W))) outer (by
        intro i hi
        have hlt := hBound i hi
        simp only [supply, hlt, ↓reduceDIte]
        have hwi := (inputs[i]'hlt).2.hW
        have hmem : (inputs[i]'hlt).1.W ∈ (inputs.map (·.1)).map (·.W) :=
          List.mem_map_of_mem (List.mem_map_of_mem (List.getElem_mem hlt))
        exact Nat.le_trans hwi (le_listMax_of_mem hmem))
      simp only [cutJoin, mkReceipt]
      omega
    hOrd := Nat.le_refl _
    hBit := mkReceipt_rwBitCap_valid .. }

/-! ## Section 4: Transitive Multi-Stage Acyclic DAG Composition -/

/-- One stage of a topologically ordered verification DAG.
    Leaves have `deps = []` and `0` open assumptions; internal stages cut-join strictly
    earlier stages `j ∈ deps` (`j < i`). -/
structure DAGStage where
  outer        : SeqDeriv
  outerReceipt : ProofReceipt
  hOuterClosed : outer.isClosed
  hOuterS      : outer.unshared ≤ outerReceipt.S
  hOuterC      : outer.maxCtx ≤ outerReceipt.C
  hOuterW      : outer.maxWidth ≤ outerReceipt.W
  hOuterOrd    : ordCap outerReceipt.S outerReceipt.C outerReceipt.W ≤ outerReceipt.ordBound
  hOuterBit    : oneSidedBound outerReceipt.S outerReceipt.C outerReceipt.W < 2 ^ outerReceipt.rwBitCap
  deps         : List (Nat × Nat × Nat)   -- (earlierStageIdx, tailW, curW)
  hWidths      : ∀ d ∈ deps, d.2.1 ≤ outer.maxWidth ∧ d.2.2 ≤ outer.maxWidth

/-- Acyclic topologically ordered DAG of verified stages:
    every dependency `j` of stage `i` satisfies `j < i`. -/
structure ValidReceiptDAG where
  stages   : List DAGStage
  hAcyclic : ∀ (i : Nat) (hi : i < stages.length),
               ∀ d ∈ (stages[i]'hi).deps, d.1 < i

/-- Helper converting a `DAGStage`'s outer wrapper into a `CertifiedDeriv`. -/
def DAGStage.outerCert (st : DAGStage) : CertifiedDeriv st.outerReceipt :=
  { deriv   := st.outer
    hClosed := st.hOuterClosed
    hS      := st.hOuterS
    hC      := st.hOuterC
    hW      := st.hOuterW
    hOrd    := st.hOuterOrd
    hBit    := st.hOuterBit }

/-- Recursively computed composed receipt for stage `i` of an acyclic `ValidReceiptDAG`. -/
def dagReceipt (G : ValidReceiptDAG) (i : Nat) (hi : i < G.stages.length) : ProofReceipt :=
  let depReceipts : List ProofReceipt :=
    (G.stages[i]'hi).deps.attach.map (fun ⟨d, hd⟩ =>
      have hlt : d.1 < i := G.hAcyclic i hi d hd
      dagReceipt G d.1 (Nat.lt_trans hlt hi))
  cutJoin (G.stages[i]'hi).outerReceipt depReceipts
termination_by i

/-- **Transitive Multi-Stage DAG Composition Theorem (`dag_composition_sound`)**:
    Every stage `i` in an acyclic `ValidReceiptDAG` whose leaves have `0` open assumptions
    inductively composes into a single **closed** derivation (`0` open assumptions)
    certified by `dagReceipt G i hi` with bounded `ordCap` and `oneSidedBound`! -/
noncomputable def dag_composition_sound (G : ValidReceiptDAG) (i : Nat) (hi : i < G.stages.length) :
    CertifiedDeriv (dagReceipt G i hi) :=
  Nat.strongRecOn
    (motive := fun k => ∀ hk : k < G.stages.length, CertifiedDeriv (dagReceipt G k hk))
    i
    (fun k ih hk =>
      let st := G.stages[k]'hk
      let depInputs : List (Sigma fun r : ProofReceipt => CertifiedDeriv r × Nat × Nat) :=
        st.deps.attach.map (fun ⟨d, hd⟩ =>
          have hlt : d.1 < k := G.hAcyclic k hk d hd
          have hdj : d.1 < G.stages.length := Nat.lt_trans hlt hk
          ⟨dagReceipt G d.1 hdj, (ih d.1 hlt hdj, d.2.1, d.2.2)⟩)
      have hMapEq : depInputs.map (·.1) =
          st.deps.attach.map (fun ⟨d, hd⟩ =>
            have hlt : d.1 < k := G.hAcyclic k hk d hd
            dagReceipt G d.1 (Nat.lt_trans hlt hk)) := by
        simp [depInputs, List.map_map]
      have hW : ∀ x ∈ depInputs,
          x.2.2.1 ≤ st.outer.maxWidth ∧ x.2.2.2 ≤ st.outer.maxWidth := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨⟨d, hd⟩, _, rfl⟩
        exact st.hWidths d hd
      have hRes : CertifiedDeriv (cutJoin st.outerReceipt (depInputs.map (·.1))) :=
        sequent_cut_join_sound st.outerCert depInputs hW
      have hRecEq : cutJoin st.outerReceipt (depInputs.map (·.1)) = dagReceipt G k hk := by
        rw [hMapEq]
        conv => rhs; unfold dagReceipt
      hRecEq ▸ hRes)
    hi

/-- Corollary: for any stage `i` of an acyclic `ValidReceiptDAG`, the unfolded derivation is closed
    (`0` open assumptions) and its `tree3_rw_bar` symbol count is strictly below `2 ^ rwBitCap`. -/
theorem dag_stage_closed_and_bounded (G : ValidReceiptDAG) (i : Nat) (hi : i < G.stages.length) :
    let cd := dag_composition_sound G i hi
    let r  := dagReceipt G i hi
    cd.deriv.isClosed ∧
    ordCap cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth ≤ r.ordBound ∧
    oneSidedBound cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth ≤ oneSidedBound r.S r.C r.W ∧
    oneSidedBound cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth < 2 ^ r.rwBitCap := by
  dsimp only
  let cd := dag_composition_sound G i hi
  exact ⟨cd.hClosed, cd.bounds.1, cd.bounds.2.1, cd.bounds.2.2⟩

/-! ## Section 5: R1 + Subtotal Headroom Theorems (`L_full ≤ tower 1000`) -/

/-- Lemma 8.2 base step specialized for headroom verification:
    for `h ≥ 3` and `c, N, d < tower h`, `iterExp r (c * (N + 1) ^ d) ≤ tower (h + r + 2)`. -/
theorem headroom_tower_conversion {h c N d : Nat} (r : Nat)
    (hh : 3 ≤ h) (hc : c < tower h) (hN : N < tower h) (hd : d < tower h) :
    iterExp r (c * (N + 1) ^ d) ≤ tower (h + r + 2) := by
  have hbase : c * (N + 1) ^ d < tower (h + 2) := by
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
      have hpow_le : (N + 1) ^ d ≤ (2 ^ m) ^ d := Nat.pow_le_pow_left hN d
      have hmul_lt : c * (N + 1) ^ d < 2 ^ m * (2 ^ m) ^ d := by
        have hpos : 0 < (2 ^ m) ^ d := Nat.pow_pos (Nat.pow_pos (by decide))
        calc
          c * (N + 1) ^ d ≤ c * (2 ^ m) ^ d := Nat.mul_le_mul_left c hpow_le
          _ < 2 ^ m * (2 ^ m) ^ d := Nat.mul_lt_mul_of_pos_right hc hpos
      have hcombine : 2 ^ m * (2 ^ m) ^ d = 2 ^ (m * (d + 1)) := by
        rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hcombine] at hmul_lt
      have hexp_le : m * (d + 1) ≤ 2 ^ (2 ^ m) := by
        have h1 : m * (d + 1) ≤ m * 2 ^ m := Nat.mul_le_mul_left m hd
        have h2 : m ≤ 2 ^ m := Nat.le_of_lt (lt_two_pow_self m)
        have h3 : m * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) h2
        have h4 : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← Nat.pow_add, Nat.two_mul]
        have h5 : 2 * m ≤ 2 ^ m := two_mul_le_two_pow (by omega)
        have h6 : 2 ^ (2 * m) ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide) h5
        omega
      exact Nat.lt_of_lt_of_le hmul_lt (Nat.pow_le_pow_right (by decide) hexp_le)
  have hstep := iterExp_strictMono r hbase
  rw [iterExp_tower] at hstep
  have hidx : h + 2 + r = h + r + 2 := by omega
  rw [hidx] at hstep
  exact Nat.le_of_lt hstep

/-- **Headroom Theorem Part 1 (`rwBound < 2^1000 ⟹ rwBound < tower 5 < tower 978 ≤ tower 1000`)**:
    Any closed derivation whose certified `oneSidedBound` is `< 2^1000` sits below `tower 5`,
    giving 995 tower levels of direct headroom and 973 tower levels even after `r = 20` layers! -/
theorem headroom_lt_two_pow_1000 {r : ProofReceipt} (cd : CertifiedDeriv r)
    (h1000 : oneSidedBound r.S r.C r.W < 2 ^ 1000) :
    oneSidedBound cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth < tower 5 ∧
    tower 5 < tower 978 ∧
    oneSidedBound cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth ≤ tower 1000 := by
  have hlt5 : 2 ^ 1000 < tower 5 := by
    rw [show (5 : Nat) = 4 + 1 from rfl, tower_succ]
    have h4 : 1000 < tower 4 := by rw [tower_four]; omega
    exact Nat.pow_lt_pow_right (m := 1000) (n := tower 4) Nat.one_lt_two h4
  have hcd := Nat.lt_trans (Nat.lt_of_le_of_lt cd.bounds.2.1 h1000) hlt5
  have h5_978 : tower 5 < tower 978 := tower_strictMono (by omega : 5 < 978)
  have h5_1000 : tower 5 ≤ tower 1000 := tower_mono (by omega : 5 ≤ 1000)
  exact ⟨hcd, h5_978, Nat.le_of_lt (Nat.lt_of_lt_of_le hcd h5_1000)⟩

/-- **Headroom Theorem Part 2 (`rwBound < tower 978 ⟹ L_full ≤ tower 1000`)**:
    Any closed derivation whose certified `rwBound < tower 978` satisfies:
    1. Direct: `rwBound ≤ tower 1000`,
    2. After `r = 20` exponential layers: `iterExp 20 rwBound < tower 998 < tower 1000`,
    3. Even after a polynomial conversion `c * (rwBound + 1)^d` with `c, d < tower 978`
       followed by `r = 20` exponential layers: `iterExp 20 (c * (rwBound + 1)^d) ≤ tower 1000`! -/
theorem headroom_lt_tower_978 {r : ProofReceipt} (cd : CertifiedDeriv r)
    (h978 : oneSidedBound r.S r.C r.W < tower 978) :
    let rw := oneSidedBound cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth
    rw ≤ tower 1000 ∧
    iterExp 20 rw < tower 998 ∧
    (∀ c d : Nat, c < tower 978 → d < tower 978 →
      iterExp 20 (c * (rw + 1) ^ d) ≤ tower 1000) := by
  dsimp only
  have hrw_lt : oneSidedBound cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth < tower 978 :=
    Nat.lt_of_le_of_lt cd.bounds.2.1 h978
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.le_of_lt (Nat.lt_trans hrw_lt (tower_strictMono (by omega : 978 < 1000)))
  · have h20 := iterExp_strictMono 20 hrw_lt
    rw [iterExp_tower] at h20
    exact h20
  · intro c d hc hd
    exact headroom_tower_conversion 20 (by omega : 3 ≤ 978) hc hrw_lt hd

/-- **R1 Concrete Headroom Corollary**:
    Any closed derivation with verified R1-class parameters (`1 ≤ S < 2^42`, `C + 14 < 2^18`,
    `W + 64 < 2^49`, covering R1's verified closed receipt `tree3-r1-closed-raw-g-to-a1-price.json`:
    `S = 2,909,950,679,170`, `C = 210,715`, `W = 317,387,904,931,840`, exact RW `< 2^980`, PR rank `87`)
    satisfies `oneSidedBound S C W < 2^998 < 2^1000 < tower 5 < tower 1000`! -/
theorem r1_concrete_headroom {S C W : Nat}
    (hS1 : 1 ≤ S) (hS : S < 2 ^ 42) (hC : C + 14 < 2 ^ 18) (hW : W + 64 < 2 ^ 49) :
    oneSidedBound S C W < 2 ^ 998 ∧ 2 ^ 998 < 2 ^ 1000 ∧ 2 ^ 1000 < tower 5 := by
  have h1 := oneSidedBound_lt_pow2 hS1 hS hC hW
  have hexp : 8 + 3 * 42 + 4 * max (20 + 4 * 49) (9 + 18 + 49) = 998 := by decide
  rw [hexp] at h1
  have h2 : 2 ^ 998 < 2 ^ 1000 :=
    Nat.pow_lt_pow_right (m := 998) (n := 1000) Nat.one_lt_two
      (Nat.lt_trans (Nat.lt_succ_self 998) (Nat.lt_succ_self 999))
  have h3 : 2 ^ 1000 < tower 5 := by
    rw [show (5 : Nat) = 4 + 1 from rfl, tower_succ]
    have h4 : 1000 < tower 4 := by rw [tower_four]; omega
    exact Nat.pow_lt_pow_right (m := 1000) (n := tower 4) Nat.one_lt_two h4
  exact ⟨h1, h2, h3⟩

/-! ## Section 6: Coupled Target-Proof Length Certification (`F-COST-02` Remediation)

  Addressing Astra's `F-COST-02` formal counterexample (`84ea29ba`, `Tree3ProtocolCostParameters.lean`):
  the numerical ceiling `oneSidedBound S C W ≤ tower 1000` only certifies an actual unshared
  target-calculus proof when explicitly coupled to a literal proof witness `p` via a hypothesis
  `rwLenFn p ≤ oneSidedBound S C W` (or `≤ oneSidedBound cd.deriv.unshared ...`).
  Decoupled `(S, C, W)` parameters (such as `S = 1, C = W = 0` on a large unary binder) cannot
  satisfy `hLen`. -/

/-- Pure-`Init` tower-1000 ceiling helper: any `n ≤ 2 ^ e` with `e ≤ 65536` satisfies
    `n ≤ tower 1000` (since `65536 = tower 4` and `2 ^ tower 4 = tower 5 ≤ tower 1000`). -/
theorem le_tower_1000_of_le_pow2 {n e : Nat} (hn : n ≤ 2 ^ e) (he : e ≤ 65536) :
    n ≤ tower 1000 := by
  have h4 : e ≤ tower 4 := by rw [tower_four]; exact he
  have hpow : 2 ^ e ≤ tower 5 := by
    rw [show (5 : Nat) = 4 + 1 from rfl, tower_succ]
    exact Nat.pow_le_pow_right (by decide) h4
  have h5 : tower 5 ≤ tower 1000 := tower_mono (by omega : 5 ≤ 1000)
  exact Nat.le_trans hn (Nat.le_trans hpow h5)

/-- **Coupled Target-Proof Length Certification (`F-COST-02` Zero-Gap Form)**:
    Given an explicit proof witness `p : P` with unshared target-calculus length `rwLenFn p`,
    a genuine coupling hypothesis `hLen : rwLenFn p ≤ oneSidedBound S C W`, and receipt parameter
    bounds `(hS1, hS, hC, hW, hExp)` keeping `oneSidedBound S C W < 2 ^ 65536 = tower 5`,
    the literal unshared proof length satisfies `rwLenFn p ≤ tower 1000`.
    Unlike a decoupled `(S, C, W)` numerical ceiling, `hLen` prevents choosing artificially small
    `(S, C, W)` (such as `S = 1, C = W = 0`) for an arbitrarily long proof `p`. -/
theorem certified_rwProof_below_tower_1000
    {P : Type u} (rwLenFn : P → Nat) (p : P) {S C W s c w : Nat}
    (hLen : rwLenFn p ≤ oneSidedBound S C W)
    (hS1 : 1 ≤ S) (hS : S < 2 ^ s) (hC : C + 14 < 2 ^ c) (hW : W + 64 < 2 ^ w)
    (hExp : 8 + 3 * s + 4 * max (20 + 4 * w) (9 + c + w) ≤ 65536) :
    rwLenFn p ≤ tower 1000 := by
  have hLt := oneSidedBound_lt_pow2 hS1 hS hC hW
  have hBound : oneSidedBound S C W ≤ tower 1000 :=
    le_tower_1000_of_le_pow2 (Nat.le_of_lt hLt) hExp
  exact Nat.le_trans hLen hBound

/-- **Coupled Direct-Leaf Certification (`F-COST-02` Receipt-Linked Form)**:
    Given a `CertifiedDeriv r` (closed sequent derivation certified by receipt `r`), a literal
    target-calculus proof `p : P` whose unshared length is coupled to the derivation's own
    unshared receipt bound `hLen : rwLenFn p ≤ oneSidedBound cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth`,
    and `h978 : oneSidedBound r.S r.C r.W < tower 978`, the literal unshared proof length
    satisfies both `rwLenFn p ≤ tower 1000` and `iterExp 20 (rwLenFn p) < tower 998`. -/
theorem certified_rwProof_from_direct_leaf
    {P : Type u} (rwLenFn : P → Nat) (p : P) {r : ProofReceipt} (cd : CertifiedDeriv r)
    (hLen : rwLenFn p ≤ oneSidedBound cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth)
    (h978 : oneSidedBound r.S r.C r.W < tower 978) :
    rwLenFn p ≤ tower 1000 ∧ iterExp 20 (rwLenFn p) < tower 998 := by
  have hHead := headroom_lt_tower_978 cd h978
  have hLe1000 : rwLenFn p ≤ tower 1000 := Nat.le_trans hLen hHead.1
  have hIter : iterExp 20 (rwLenFn p) ≤
      iterExp 20 (oneSidedBound cd.deriv.unshared cd.deriv.maxCtx cd.deriv.maxWidth) := by
    rcases Nat.eq_or_lt_of_le hLen with heq | hlt
    · rw [heq]; exact Nat.le_refl _
    · exact Nat.le_of_lt (iterExp_strictMono 20 hlt)
  exact ⟨hLe1000, Nat.lt_of_le_of_lt hIter hHead.2.1⟩

end ProtocolC.ReceiptComposition
