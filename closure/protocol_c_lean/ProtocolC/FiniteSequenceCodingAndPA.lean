/-
  Protocol C — Finite Sequence Coding, Base-2 Prefix Invariance, Constructive CRT, & Bounded Search
  ==================================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — ZERO Mathlib, ZERO external imports, ZERO `sorry`,
  ZERO `native_decide`, ZERO custom axioms: `#print axioms ⊆ {propext, Quot.sound}`).

  Formally proves the foundational PA coding & finite-arithmetic primitives (`STD-01`..`STD-06`
  and `R2` Phases 14–15):
    1. **Cantor Pairing, `Int ↔ Nat` ZigZag, & `k`-Ary Packed vs. Balanced Bijections (`STD-01`)**:
       - `pair`, `unpair`, `unpair_pair`, `pair_unpair`, `pair_inj`, `le_pair_left`, `le_pair_right`.
       - `zigZag`, `unZigZag`, `unZigZag_zigZag`, `zigZag_unZigZag`, `zigZag_inj`.
       - Right-nested `packK` and balanced-tree `balK` encodings for `k = 3, 4, 5, 6, 7, 8` with
         exact round-trips, injectivity, and `packToBalK ↔ balToPackK` bijective equivalence.
    2. **Base-2 `word_digit` Arithmetic & Visible-Prefix Invariance (`R2` Phase 15 / `tag 107` & `195`)**:
       - `bit w j := (w / 2 ^ j) % 2`, `prefixMod w h := w % 2 ^ h`.
       - `bit_lt_two`, `bit_prefixMod_eq`, `prefixMod_eq_iff_bits_eq`, `word_eq_of_all_bits_eq`,
         `bit_of_mul_two_add`, `prefixMod_eq_self`, and geometric sum `pow2Sum n = 2^n - 1`.
    3. **Constructive `List Nat ↔ Nat` Sequence Coding & Bézout / CRT (`STD-02`, `STD-03`)**:
       - `encodeList`, `decodeList`, `decodeList_encodeList`, `encodeList_decodeList`,
         `encodeList_injective`.
       - Constructive extended GCD `extGcd`, `bezout`, two-modulus `crt_two` (existence + exact
         residues + `< m * n` bound), and `crt_two_unique`.
    4. **Constructive `Δ₀` Bounded Least-Witness Search & Quantifier Decidability (`STD-04`..`STD-06`)**:
       - `firstTrue`, `bounded_least_witness`, `bounded_least_witness_unique`,
         `bounded_decidable_exists`, `bounded_decidable_forall`, Boolean reflectors, and
         type-level constructive `leastWitness`.
-/

namespace ProtocolC.FiniteSequenceCodingAndPA

/-! ## Section 1: Cantor Pairing, `Int ↔ Nat` ZigZag, & Packed vs. Balanced `k`-Tuple Bijections -/

/-- Triangular number `tri d = d * (d + 1) / 2`. -/
def tri (d : Nat) : Nat :=
  d * (d + 1) / 2

theorem tri_zero : tri 0 = 0 := rfl

theorem two_dvd_mul_succ (d : Nat) : 2 ∣ d * (d + 1) := by
  induction d with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
      rcases ih with ⟨m, hm⟩
      refine ⟨m + (k + 1), ?_⟩
      have hexp : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      rw [hexp, hm, ← Nat.mul_add]

theorem two_mul_tri (d : Nat) : 2 * tri d = d * (d + 1) := by
  unfold tri
  exact Nat.mul_div_cancel' (two_dvd_mul_succ d)

theorem tri_succ (d : Nat) : tri (d + 1) = tri d + (d + 1) := by
  have h1 := two_mul_tri d
  have h2 := two_mul_tri (d + 1)
  have hexp : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have h3 : 2 * tri (d + 1) = 2 * tri d + 2 * (d + 1) := by
    rw [h2, hexp, ← h1]
  omega

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      rw [tri_succ]
      omega

theorem tri_strictMono {a b : Nat} (h : a < b) : tri a < tri b := by
  have hle : tri (a + 1) ≤ tri b := tri_mono h
  rw [tri_succ] at hle
  omega

theorem le_tri (d : Nat) : d ≤ tri d := by
  induction d with
  | zero => simp [tri]
  | succ k ih =>
      rw [tri_succ]
      omega

theorem lt_tri_succ (z : Nat) : z < tri (z + 1) := by
  rw [tri_succ]
  have := le_tri z
  omega

/-- Cantor pairing function `pair x y = (x + y) * (x + y + 1) / 2 + y`. -/
def pair (x y : Nat) : Nat :=
  tri (x + y) + y

/-- Structural search for the unique diagonal `d ≤ m` with `tri d ≤ z < tri (d + 1)`. -/
def findDiagAux (z : Nat) : Nat → Nat
  | 0     => 0
  | m + 1 => if tri (m + 1) ≤ z then m + 1 else findDiagAux z m

/-- Exact Cantor diagonal `d = ⌊(√(8z + 1) - 1) / 2⌋` computed purely structurally. -/
def findDiag (z : Nat) : Nat :=
  findDiagAux z z

theorem findDiagAux_spec (z m : Nat) (hm : z < tri (m + 1)) :
    tri (findDiagAux z m) ≤ z ∧ z < tri (findDiagAux z m + 1) := by
  induction m with
  | zero =>
      simp only [findDiagAux, tri_zero]
      exact ⟨Nat.zero_le z, hm⟩
  | succ k ih =>
      unfold findDiagAux
      split
      · rename_i hle
        exact ⟨hle, hm⟩
      · rename_i hnot
        have hlt : z < tri (k + 1) := by omega
        exact ih hlt

theorem findDiag_spec (z : Nat) :
    tri (findDiag z) ≤ z ∧ z < tri (findDiag z + 1) :=
  findDiagAux_spec z z (lt_tri_succ z)

theorem diag_unique {d1 d2 z : Nat}
    (h1 : tri d1 ≤ z ∧ z < tri (d1 + 1))
    (h2 : tri d2 ≤ z ∧ z < tri (d2 + 1)) :
    d1 = d2 := by
  by_cases hlt : d1 < d2
  · have hle : tri (d1 + 1) ≤ tri d2 := tri_mono hlt
    omega
  · by_cases hgt : d2 < d1
    · have hle : tri (d2 + 1) ≤ tri d1 := tri_mono hgt
      omega
    · omega

/-- Constructive exact inverse of Cantor pairing `pair`. -/
def unpair (z : Nat) : Nat × Nat :=
  let d := findDiag z
  let y := z - tri d
  (d - y, y)

theorem unpair_pair (x y : Nat) : unpair (pair x y) = (x, y) := by
  unfold unpair
  have hbound : tri (x + y) ≤ pair x y ∧ pair x y < tri (x + y + 1) := by
    refine ⟨Nat.le_add_right _ _, ?_⟩
    unfold pair
    rw [tri_succ]
    exact Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_add_left y x)) (tri (x + y))
  have hd : findDiag (pair x y) = x + y :=
    diag_unique (findDiag_spec (pair x y)) hbound
  dsimp only
  rw [hd]
  unfold pair
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]

theorem pair_unpair (z : Nat) : pair (unpair z).1 (unpair z).2 = z := by
  unfold unpair pair
  have hspec := findDiag_spec z
  have hsucc : tri (findDiag z + 1) = tri (findDiag z) + (findDiag z + 1) := tri_succ _
  dsimp only
  have hy_le : z - tri (findDiag z) ≤ findDiag z := by omega
  have hsum : findDiag z - (z - tri (findDiag z)) + (z - tri (findDiag z)) = findDiag z := by omega
  rw [hsum]
  omega

theorem pair_inj {x1 y1 x2 y2 : Nat} (h : pair x1 y1 = pair x2 y2) :
    x1 = x2 ∧ y1 = y2 := by
  have hu := congrArg unpair h
  rw [unpair_pair, unpair_pair] at hu
  cases hu
  exact ⟨rfl, rfl⟩

theorem le_pair_left (x y : Nat) : x ≤ pair x y := by
  unfold pair
  have h := le_tri (x + y)
  omega

theorem le_pair_right (x y : Nat) : y ≤ pair x y := by
  unfold pair
  omega

theorem lt_pair_right_succ (x y : Nat) : y < pair x y + 1 := by
  have := le_pair_right x y
  omega

/-! ### Exact ZigZag Bijection `Int ↔ Nat` -/

/-- Standard ZigZag bijection `0 ↦ 0, -1 ↦ 1, 1 ↦ 2, -2 ↦ 3, 2 ↦ 4, ...`. -/
def zigZag : Int → Nat
  | Int.ofNat n   => 2 * n
  | Int.negSucc n => 2 * n + 1

/-- Exact inverse of `zigZag`. -/
def unZigZag (n : Nat) : Int :=
  if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

theorem unZigZag_zigZag (i : Int) : unZigZag (zigZag i) = i := by
  cases i with
  | ofNat n =>
      unfold zigZag unZigZag
      have hmod : (2 * n) % 2 = 0 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      simp [hmod, hdiv]
  | negSucc n =>
      unfold zigZag unZigZag
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp [hdiv]

theorem zigZag_unZigZag (n : Nat) : zigZag (unZigZag n) = n := by
  unfold unZigZag
  split
  · rename_i hmod
    simp only [zigZag]
    omega
  · rename_i hmod
    simp only [zigZag]
    omega

theorem zigZag_inj {i j : Int} (h : zigZag i = zigZag j) : i = j := by
  have := congrArg unZigZag h
  rw [unZigZag_zigZag, unZigZag_zigZag] at this
  exact this

theorem unZigZag_inj {m n : Nat} (h : unZigZag m = unZigZag n) : m = n := by
  have := congrArg zigZag h
  rw [zigZag_unZigZag, zigZag_unZigZag] at this
  exact this

/-! ### Packed vs. Balanced `k`-Ary Tuple Bijections (`k = 3, 4, 5, 6, 7, 8`) -/

abbrev Tuple3 := Nat × Nat × Nat
abbrev Tuple4 := Nat × Nat × Nat × Nat
abbrev Tuple5 := Nat × Nat × Nat × Nat × Nat
abbrev Tuple6 := Nat × Nat × Nat × Nat × Nat × Nat
abbrev Tuple7 := Nat × Nat × Nat × Nat × Nat × Nat × Nat
abbrev Tuple8 := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

-- Arity 3: right-nested `pair a (pair b c)` vs left-balanced `pair (pair a b) c`
def pack3 (t : Tuple3) : Nat :=
  let (a, b, c) := t
  pair a (pair b c)

def unpack3 (z : Nat) : Tuple3 :=
  let (a, z1) := unpair z
  let (b, c)  := unpair z1
  (a, b, c)

def bal3 (t : Tuple3) : Nat :=
  let (a, b, c) := t
  pair (pair a b) c

def unbal3 (z : Nat) : Tuple3 :=
  let (z1, c) := unpair z
  let (a, b)  := unpair z1
  (a, b, c)

def packToBal3 (z : Nat) : Nat := bal3 (unpack3 z)
def balToPack3 (z : Nat) : Nat := pack3 (unbal3 z)

theorem unpack3_pack3 (t : Tuple3) : unpack3 (pack3 t) = t := by
  rcases t with ⟨a, b, c⟩
  simp [pack3, unpack3, unpair_pair]

theorem pack3_unpack3 (z : Nat) : pack3 (unpack3 z) = z := by
  simp only [pack3, unpack3, pair_unpair]

theorem pack3_injective {t1 t2 : Tuple3} (h : pack3 t1 = pack3 t2) : t1 = t2 := by
  have := congrArg unpack3 h; rwa [unpack3_pack3, unpack3_pack3] at this

theorem unbal3_bal3 (t : Tuple3) : unbal3 (bal3 t) = t := by
  rcases t with ⟨a, b, c⟩
  simp [bal3, unbal3, unpair_pair]

theorem bal3_unbal3 (z : Nat) : bal3 (unbal3 z) = z := by
  simp only [bal3, unbal3, pair_unpair]

theorem bal3_injective {t1 t2 : Tuple3} (h : bal3 t1 = bal3 t2) : t1 = t2 := by
  have := congrArg unbal3 h; rwa [unbal3_bal3, unbal3_bal3] at this

theorem packToBal3_pack3 (t : Tuple3) : packToBal3 (pack3 t) = bal3 t := by
  unfold packToBal3; rw [unpack3_pack3]

theorem balToPack3_packToBal3 (z : Nat) : balToPack3 (packToBal3 z) = z := by
  unfold balToPack3 packToBal3; rw [unbal3_bal3, pack3_unpack3]

theorem packToBal3_balToPack3 (z : Nat) : packToBal3 (balToPack3 z) = z := by
  unfold packToBal3 balToPack3; rw [unpack3_pack3, bal3_unbal3]

-- Arity 4: right-nested vs balanced `(2 + 2)`
def pack4 (t : Tuple4) : Nat :=
  let (a, b, c, d) := t
  pair a (pair b (pair c d))

def unpack4 (z : Nat) : Tuple4 :=
  let (a, z1) := unpair z
  let (b, z2) := unpair z1
  let (c, d)  := unpair z2
  (a, b, c, d)

def bal4 (t : Tuple4) : Nat :=
  let (a, b, c, d) := t
  pair (pair a b) (pair c d)

def unbal4 (z : Nat) : Tuple4 :=
  let (l, r) := unpair z
  let (a, b) := unpair l
  let (c, d) := unpair r
  (a, b, c, d)

def packToBal4 (z : Nat) : Nat := bal4 (unpack4 z)
def balToPack4 (z : Nat) : Nat := pack4 (unbal4 z)

theorem unpack4_pack4 (t : Tuple4) : unpack4 (pack4 t) = t := by
  rcases t with ⟨a, b, c, d⟩
  simp [pack4, unpack4, unpair_pair]

theorem pack4_unpack4 (z : Nat) : pack4 (unpack4 z) = z := by
  simp only [pack4, unpack4, pair_unpair]

theorem pack4_injective {t1 t2 : Tuple4} (h : pack4 t1 = pack4 t2) : t1 = t2 := by
  have := congrArg unpack4 h; rwa [unpack4_pack4, unpack4_pack4] at this

theorem unbal4_bal4 (t : Tuple4) : unbal4 (bal4 t) = t := by
  rcases t with ⟨a, b, c, d⟩
  simp [bal4, unbal4, unpair_pair]

theorem bal4_unbal4 (z : Nat) : bal4 (unbal4 z) = z := by
  simp only [bal4, unbal4, pair_unpair]

theorem bal4_injective {t1 t2 : Tuple4} (h : bal4 t1 = bal4 t2) : t1 = t2 := by
  have := congrArg unbal4 h; rwa [unbal4_bal4, unbal4_bal4] at this

theorem packToBal4_pack4 (t : Tuple4) : packToBal4 (pack4 t) = bal4 t := by
  unfold packToBal4; rw [unpack4_pack4]

theorem balToPack4_packToBal4 (z : Nat) : balToPack4 (packToBal4 z) = z := by
  unfold balToPack4 packToBal4; rw [unbal4_bal4, pack4_unpack4]

theorem packToBal4_balToPack4 (z : Nat) : packToBal4 (balToPack4 z) = z := by
  unfold packToBal4 balToPack4; rw [unpack4_pack4, bal4_unbal4]

-- Arity 5: right-nested vs balanced `(3 + 2)`
def pack5 (t : Tuple5) : Nat :=
  let (a, b, c, d, e) := t
  pair a (pair b (pair c (pair d e)))

def unpack5 (z : Nat) : Tuple5 :=
  let (a, z1) := unpair z
  let (b, z2) := unpair z1
  let (c, z3) := unpair z2
  let (d, e)  := unpair z3
  (a, b, c, d, e)

def bal5 (t : Tuple5) : Nat :=
  let (a, b, c, d, e) := t
  pair (pair (pair a b) c) (pair d e)

def unbal5 (z : Nat) : Tuple5 :=
  let (l, r)   := unpair z
  let (l1, c)  := unpair l
  let (a, b)   := unpair l1
  let (d, e)   := unpair r
  (a, b, c, d, e)

def packToBal5 (z : Nat) : Nat := bal5 (unpack5 z)
def balToPack5 (z : Nat) : Nat := pack5 (unbal5 z)

theorem unpack5_pack5 (t : Tuple5) : unpack5 (pack5 t) = t := by
  rcases t with ⟨a, b, c, d, e⟩
  simp [pack5, unpack5, unpair_pair]

theorem pack5_unpack5 (z : Nat) : pack5 (unpack5 z) = z := by
  simp only [pack5, unpack5, pair_unpair]

theorem pack5_injective {t1 t2 : Tuple5} (h : pack5 t1 = pack5 t2) : t1 = t2 := by
  have := congrArg unpack5 h; rwa [unpack5_pack5, unpack5_pack5] at this

theorem unbal5_bal5 (t : Tuple5) : unbal5 (bal5 t) = t := by
  rcases t with ⟨a, b, c, d, e⟩
  simp [bal5, unbal5, unpair_pair]

theorem bal5_unbal5 (z : Nat) : bal5 (unbal5 z) = z := by
  simp only [bal5, unbal5, pair_unpair]

theorem bal5_injective {t1 t2 : Tuple5} (h : bal5 t1 = bal5 t2) : t1 = t2 := by
  have := congrArg unbal5 h; rwa [unbal5_bal5, unbal5_bal5] at this

theorem packToBal5_pack5 (t : Tuple5) : packToBal5 (pack5 t) = bal5 t := by
  unfold packToBal5; rw [unpack5_pack5]

theorem balToPack5_packToBal5 (z : Nat) : balToPack5 (packToBal5 z) = z := by
  unfold balToPack5 packToBal5; rw [unbal5_bal5, pack5_unpack5]

theorem packToBal5_balToPack5 (z : Nat) : packToBal5 (balToPack5 z) = z := by
  unfold packToBal5 balToPack5; rw [unpack5_pack5, bal5_unbal5]

-- Arity 6: right-nested vs balanced `(3 + 3)`
def pack6 (t : Tuple6) : Nat :=
  let (a, b, c, d, e, f) := t
  pair a (pair b (pair c (pair d (pair e f))))

def unpack6 (z : Nat) : Tuple6 :=
  let (a, z1) := unpair z
  let (b, z2) := unpair z1
  let (c, z3) := unpair z2
  let (d, z4) := unpair z3
  let (e, f)  := unpair z4
  (a, b, c, d, e, f)

def bal6 (t : Tuple6) : Nat :=
  let (a, b, c, d, e, f) := t
  pair (pair (pair a b) c) (pair (pair d e) f)

def unbal6 (z : Nat) : Tuple6 :=
  let (l, r)  := unpair z
  let (l1, c) := unpair l
  let (a, b)  := unpair l1
  let (r1, f) := unpair r
  let (d, e)  := unpair r1
  (a, b, c, d, e, f)

def packToBal6 (z : Nat) : Nat := bal6 (unpack6 z)
def balToPack6 (z : Nat) : Nat := pack6 (unbal6 z)

theorem unpack6_pack6 (t : Tuple6) : unpack6 (pack6 t) = t := by
  rcases t with ⟨a, b, c, d, e, f⟩
  simp [pack6, unpack6, unpair_pair]

theorem pack6_unpack6 (z : Nat) : pack6 (unpack6 z) = z := by
  simp only [pack6, unpack6, pair_unpair]

theorem pack6_injective {t1 t2 : Tuple6} (h : pack6 t1 = pack6 t2) : t1 = t2 := by
  have := congrArg unpack6 h; rwa [unpack6_pack6, unpack6_pack6] at this

theorem unbal6_bal6 (t : Tuple6) : unbal6 (bal6 t) = t := by
  rcases t with ⟨a, b, c, d, e, f⟩
  simp [bal6, unbal6, unpair_pair]

theorem bal6_unbal6 (z : Nat) : bal6 (unbal6 z) = z := by
  simp only [bal6, unbal6, pair_unpair]

theorem bal6_injective {t1 t2 : Tuple6} (h : bal6 t1 = bal6 t2) : t1 = t2 := by
  have := congrArg unbal6 h; rwa [unbal6_bal6, unbal6_bal6] at this

theorem packToBal6_pack6 (t : Tuple6) : packToBal6 (pack6 t) = bal6 t := by
  unfold packToBal6; rw [unpack6_pack6]

theorem balToPack6_packToBal6 (z : Nat) : balToPack6 (packToBal6 z) = z := by
  unfold balToPack6 packToBal6; rw [unbal6_bal6, pack6_unpack6]

theorem packToBal6_balToPack6 (z : Nat) : packToBal6 (balToPack6 z) = z := by
  unfold packToBal6 balToPack6; rw [unpack6_pack6, bal6_unbal6]

-- Arity 7: right-nested vs balanced `(4 + 3)`
def pack7 (t : Tuple7) : Nat :=
  let (a, b, c, d, e, f, g) := t
  pair a (pair b (pair c (pair d (pair e (pair f g)))))

def unpack7 (z : Nat) : Tuple7 :=
  let (a, z1) := unpair z
  let (b, z2) := unpair z1
  let (c, z3) := unpair z2
  let (d, z4) := unpair z3
  let (e, z5) := unpair z4
  let (f, g)  := unpair z5
  (a, b, c, d, e, f, g)

def bal7 (t : Tuple7) : Nat :=
  let (a, b, c, d, e, f, g) := t
  pair (pair (pair a b) (pair c d)) (pair (pair e f) g)

def unbal7 (z : Nat) : Tuple7 :=
  let (l, r)   := unpair z
  let (l1, l2) := unpair l
  let (a, b)   := unpair l1
  let (c, d)   := unpair l2
  let (r1, g)  := unpair r
  let (e, f)   := unpair r1
  (a, b, c, d, e, f, g)

def packToBal7 (z : Nat) : Nat := bal7 (unpack7 z)
def balToPack7 (z : Nat) : Nat := pack7 (unbal7 z)

theorem unpack7_pack7 (t : Tuple7) : unpack7 (pack7 t) = t := by
  rcases t with ⟨a, b, c, d, e, f, g⟩
  simp [pack7, unpack7, unpair_pair]

theorem pack7_unpack7 (z : Nat) : pack7 (unpack7 z) = z := by
  simp only [pack7, unpack7, pair_unpair]

theorem pack7_injective {t1 t2 : Tuple7} (h : pack7 t1 = pack7 t2) : t1 = t2 := by
  have := congrArg unpack7 h; rwa [unpack7_pack7, unpack7_pack7] at this

theorem unbal7_bal7 (t : Tuple7) : unbal7 (bal7 t) = t := by
  rcases t with ⟨a, b, c, d, e, f, g⟩
  simp [bal7, unbal7, unpair_pair]

theorem bal7_unbal7 (z : Nat) : bal7 (unbal7 z) = z := by
  simp only [bal7, unbal7, pair_unpair]

theorem bal7_injective {t1 t2 : Tuple7} (h : bal7 t1 = bal7 t2) : t1 = t2 := by
  have := congrArg unbal7 h; rwa [unbal7_bal7, unbal7_bal7] at this

theorem packToBal7_pack7 (t : Tuple7) : packToBal7 (pack7 t) = bal7 t := by
  unfold packToBal7; rw [unpack7_pack7]

theorem balToPack7_packToBal7 (z : Nat) : balToPack7 (packToBal7 z) = z := by
  unfold balToPack7 packToBal7; rw [unbal7_bal7, pack7_unpack7]

theorem packToBal7_balToPack7 (z : Nat) : packToBal7 (balToPack7 z) = z := by
  unfold packToBal7 balToPack7; rw [unpack7_pack7, bal7_unbal7]

-- Arity 8: right-nested vs balanced `(4 + 4)`
def pack8 (t : Tuple8) : Nat :=
  let (a, b, c, d, e, f, g, h) := t
  pair a (pair b (pair c (pair d (pair e (pair f (pair g h))))))

def unpack8 (z : Nat) : Tuple8 :=
  let (a, z1) := unpair z
  let (b, z2) := unpair z1
  let (c, z3) := unpair z2
  let (d, z4) := unpair z3
  let (e, z5) := unpair z4
  let (f, z6) := unpair z5
  let (g, h)  := unpair z6
  (a, b, c, d, e, f, g, h)

def bal8 (t : Tuple8) : Nat :=
  let (a, b, c, d, e, f, g, h) := t
  pair (pair (pair a b) (pair c d)) (pair (pair e f) (pair g h))

def unbal8 (z : Nat) : Tuple8 :=
  let (l, r)   := unpair z
  let (l1, l2) := unpair l
  let (a, b)   := unpair l1
  let (c, d)   := unpair l2
  let (r1, r2) := unpair r
  let (e, f)   := unpair r1
  let (g, h)   := unpair r2
  (a, b, c, d, e, f, g, h)

def packToBal8 (z : Nat) : Nat := bal8 (unpack8 z)
def balToPack8 (z : Nat) : Nat := pack8 (unbal8 z)

theorem unpack8_pack8 (t : Tuple8) : unpack8 (pack8 t) = t := by
  rcases t with ⟨a, b, c, d, e, f, g, h⟩
  simp [pack8, unpack8, unpair_pair]

theorem pack8_unpack8 (z : Nat) : pack8 (unpack8 z) = z := by
  simp only [pack8, unpack8, pair_unpair]

theorem pack8_injective {t1 t2 : Tuple8} (h : pack8 t1 = pack8 t2) : t1 = t2 := by
  have := congrArg unpack8 h; rwa [unpack8_pack8, unpack8_pack8] at this

theorem unbal8_bal8 (t : Tuple8) : unbal8 (bal8 t) = t := by
  rcases t with ⟨a, b, c, d, e, f, g, h⟩
  simp [bal8, unbal8, unpair_pair]

theorem bal8_unbal8 (z : Nat) : bal8 (unbal8 z) = z := by
  simp only [bal8, unbal8, pair_unpair]

theorem bal8_injective {t1 t2 : Tuple8} (h : bal8 t1 = bal8 t2) : t1 = t2 := by
  have := congrArg unbal8 h; rwa [unbal8_bal8, unbal8_bal8] at this

theorem packToBal8_pack8 (t : Tuple8) : packToBal8 (pack8 t) = bal8 t := by
  unfold packToBal8; rw [unpack8_pack8]

theorem balToPack8_packToBal8 (z : Nat) : balToPack8 (packToBal8 z) = z := by
  unfold balToPack8 packToBal8; rw [unbal8_bal8, pack8_unpack8]

theorem packToBal8_balToPack8 (z : Nat) : packToBal8 (balToPack8 z) = z := by
  unfold packToBal8 balToPack8; rw [unpack8_pack8, bal8_unbal8]

/-! ## Section 2: Base-2 `word_digit` Arithmetic & Visible-Prefix Invariance (`R2` Phase 15) -/

/-- Exact `j`-th base-2 digit `word_digit(w, 2, j, 1) = (w / 2 ^ j) % 2`. -/
def bit (w j : Nat) : Nat :=
  (w / 2 ^ j) % 2

/-- Visible `h`-bit prefix `prefixMod w h = w % 2 ^ h`. -/
def prefixMod (w h : Nat) : Nat :=
  w % 2 ^ h

/-- Geometric sum `∑_{i=0}^{n-1} 2^i`. -/
def pow2Sum : Nat → Nat
  | 0     => 0
  | n + 1 => pow2Sum n + 2 ^ n

theorem pow2Sum_add_one (n : Nat) : pow2Sum n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [pow2Sum, Nat.pow_succ]
      omega

theorem pow2Sum_eq (n : Nat) : pow2Sum n = 2 ^ n - 1 := by
  have h := pow2Sum_add_one n
  omega

theorem lt_two_pow_self (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      omega

theorem bit_lt_two (w j : Nat) : bit w j < 2 :=
  Nat.mod_lt _ (by decide)

theorem bit_eq_zero_or_one (w j : Nat) : bit w j = 0 ∨ bit w j = 1 := by
  have := bit_lt_two w j
  omega

theorem bit_eq_zero_of_lt_pow2 {w j : Nat} (h : w < 2 ^ j) : bit w j = 0 := by
  unfold bit
  rw [Nat.div_eq_of_lt h]

theorem prefixMod_lt (w h : Nat) : prefixMod w h < 2 ^ h :=
  Nat.mod_lt w (Nat.pow_pos (by decide))

theorem prefixMod_eq_self {w h : Nat} (hw : w < 2 ^ h) : prefixMod w h = w :=
  Nat.mod_eq_of_lt hw

/-- Exact bit shifts under `2 * q + r` (`r < 2`). -/
theorem bit_of_mul_two_add (q r j : Nat) (hr : r < 2) :
    bit (2 * q + r) 0 = r ∧ bit (2 * q + r) (j + 1) = bit q j := by
  constructor
  · unfold bit
    simp only [Nat.pow_zero, Nat.div_one]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · unfold bit
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv : (2 * q + r) / 2 = q := by
      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [hdiv]

theorem bit_div_two (w j : Nat) : bit (w / 2) j = bit w (j + 1) := by
  have h := bit_of_mul_two_add (w / 2) (w % 2) j (Nat.mod_lt w (by decide))
  have hdm : 2 * (w / 2) + w % 2 = w := Nat.div_add_mod w 2
  rw [hdm] at h
  exact h.2.symm

/-- **Visible-Prefix Bit Invariance (`bit_prefixMod_eq`)**:
    For every `j < h`, the `j`-th bit of `prefixMod w h = w % 2^h` equals `bit w j`! -/
theorem bit_prefixMod_eq (w h j : Nat) (hj : j < h) :
    bit (prefixMod w h) j = bit w j := by
  unfold bit prefixMod
  have hpow_j : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hpow_split : 2 ^ h = 2 ^ j * (2 * 2 ^ (h - j - 1)) := by
    have hexp : j + (1 + (h - j - 1)) = h := by omega
    calc 2 ^ h = 2 ^ (j + (1 + (h - j - 1))) := by rw [hexp]
      _ = 2 ^ j * 2 ^ (1 + (h - j - 1)) := Nat.pow_add 2 j _
      _ = 2 ^ j * (2 * 2 ^ (h - j - 1)) := by rw [Nat.pow_add, Nat.pow_one]
  have hdm : 2 ^ h * (w / 2 ^ h) + w % 2 ^ h = w := Nat.div_add_mod w (2 ^ h)
  have hrewrite : w = 2 ^ j * (2 * (2 ^ (h - j - 1) * (w / 2 ^ h))) + w % 2 ^ h := by
    calc w = 2 ^ h * (w / 2 ^ h) + w % 2 ^ h := hdm.symm
      _ = 2 ^ j * (2 * 2 ^ (h - j - 1)) * (w / 2 ^ h) + w % 2 ^ h := by rw [hpow_split]
      _ = 2 ^ j * (2 * (2 ^ (h - j - 1) * (w / 2 ^ h))) + w % 2 ^ h := by
          rw [Nat.mul_assoc (2 ^ j), Nat.mul_assoc 2]
  conv => rhs; rw [hrewrite]
  rw [Nat.mul_add_div hpow_j, Nat.mul_add_mod]

/-- Helper: decomposing `w % 2^(k+1)` into its lowest bit and `(w / 2) % 2^k`. -/
theorem mod_pow2_succ (w k : Nat) :
    w % 2 ^ (k + 1) = 2 * ((w / 2) % 2 ^ k) + w % 2 := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have h1 : 2 * (w / 2) + w % 2 = w := Nat.div_add_mod w 2
  have h2 : 2 ^ k * ((w / 2) / 2 ^ k) + (w / 2) % 2 ^ k = w / 2 := Nat.div_add_mod (w / 2) (2 ^ k)
  have hlt1 : (w / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hlt2 : w % 2 < 2 := Nat.mod_lt _ (by decide)
  have hlt_rhs : 2 * ((w / 2) % 2 ^ k) + w % 2 < 2 ^ (k + 1) := by
    rw [hpow]; omega
  have hdecomp : w = 2 ^ (k + 1) * ((w / 2) / 2 ^ k) + (2 * ((w / 2) % 2 ^ k) + w % 2) := by
    calc w = 2 * (w / 2) + w % 2 := h1.symm
      _ = 2 * (2 ^ k * ((w / 2) / 2 ^ k) + (w / 2) % 2 ^ k) + w % 2 := by rw [h2]
      _ = 2 * (2 ^ k * ((w / 2) / 2 ^ k)) + 2 * ((w / 2) % 2 ^ k) + w % 2 := by rw [Nat.mul_add]
      _ = (2 * 2 ^ k) * ((w / 2) / 2 ^ k) + (2 * ((w / 2) % 2 ^ k) + w % 2) := by
          rw [← Nat.mul_assoc, Nat.add_assoc]
      _ = 2 ^ (k + 1) * ((w / 2) / 2 ^ k) + (2 * ((w / 2) % 2 ^ k) + w % 2) := by rw [← hpow]
  conv => lhs; rw [hdecomp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rhs]

/-- **Visible-Prefix Equality Criterion (`prefixMod_eq_iff_bits_eq`)**:
    Two words agree modulo `2^h` if and only if all bits at positions `j < h` agree! -/
theorem prefixMod_eq_iff_bits_eq (w1 w2 h : Nat) :
    prefixMod w1 h = prefixMod w2 h ↔ ∀ j < h, bit w1 j = bit w2 j := by
  constructor
  · intro heq j hj
    rw [← bit_prefixMod_eq w1 h j hj, ← bit_prefixMod_eq w2 h j hj, heq]
  · induction h generalizing w1 w2 with
    | zero =>
        intro _
        simp [prefixMod, Nat.mod_one]
    | succ k ih =>
        intro hall
        have h0 : w1 % 2 = w2 % 2 := by
          have := hall 0 (Nat.zero_lt_succ k)
          simpa [bit] using this
        have hhi : prefixMod (w1 / 2) k = prefixMod (w2 / 2) k := by
          apply ih
          intro j hj
          rw [bit_div_two, bit_div_two]
          exact hall (j + 1) (Nat.succ_lt_succ hj)
        unfold prefixMod at hhi ⊢
        rw [mod_pow2_succ w1 k, mod_pow2_succ w2 k, hhi, h0]

/-- **Base-2 Extensionality (`word_eq_of_all_bits_eq`)**:
    Two natural numbers with identical base-2 bits at all positions are equal. -/
theorem word_eq_of_all_bits_eq {w1 w2 : Nat} (h : ∀ j : Nat, bit w1 j = bit w2 j) :
    w1 = w2 := by
  let H := max w1 w2
  have h1 : w1 < 2 ^ H :=
    Nat.lt_of_le_of_lt (Nat.le_max_left w1 w2) (lt_two_pow_self H)
  have h2 : w2 < 2 ^ H :=
    Nat.lt_of_le_of_lt (Nat.le_max_right w1 w2) (lt_two_pow_self H)
  have hmod : prefixMod w1 H = prefixMod w2 H :=
    (prefixMod_eq_iff_bits_eq w1 w2 H).mpr (fun j _ => h j)
  rw [prefixMod_eq_self h1, prefixMod_eq_self h2] at hmod
  exact hmod

/-! ## Section 3: Constructive `List Nat ↔ Nat` Coding & Constructive Bézout / CRT (`STD-02`, `STD-03`) -/

/-- Constructive Gödel encoding of arbitrary finite `List Nat` into `Nat`. -/
def encodeList : List Nat → Nat
  | []      => 0
  | x :: xs => pair x (encodeList xs) + 1

/-- Constructive exact decoder `decodeList : Nat → List Nat` via well-founded recursion. -/
def decodeList : Nat → List Nat
  | 0     => []
  | n + 1 =>
      let p := unpair n
      have _ : p.2 < n + 1 := by
        have hle : p.2 ≤ pair p.1 p.2 := le_pair_right p.1 p.2
        rw [pair_unpair] at hle
        omega
      p.1 :: decodeList p.2
termination_by n => n

theorem decodeList_zero : decodeList 0 = [] := by
  unfold decodeList; rfl

theorem decodeList_succ (n : Nat) :
    decodeList (n + 1) = (unpair n).1 :: decodeList (unpair n).2 := by
  conv => lhs; unfold decodeList

/-- **Exact List Round-Trip (`decodeList_encodeList`)**: `decodeList (encodeList xs) = xs`. -/
theorem decodeList_encodeList (xs : List Nat) : decodeList (encodeList xs) = xs := by
  induction xs with
  | nil =>
      exact decodeList_zero
  | cons x xs ih =>
      unfold encodeList
      rw [decodeList_succ, unpair_pair]
      simp only [ih]

/-- **Exact Code Round-Trip (`encodeList_decodeList`)**: `encodeList (decodeList n) = n`. -/
theorem encodeList_decodeList (n : Nat) : encodeList (decodeList n) = n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
      cases m with
      | zero =>
          rw [decodeList_zero]; rfl
      | succ k =>
          rw [decodeList_succ]
          unfold encodeList
          have hlt : (unpair k).2 < k + 1 := by
            have hle : (unpair k).2 ≤ pair (unpair k).1 (unpair k).2 := le_pair_right _ _
            rw [pair_unpair] at hle
            omega
          rw [ih (unpair k).2 hlt, pair_unpair]

/-- **`List Nat → Nat` Injectivity (`encodeList_injective`)**. -/
theorem encodeList_injective {xs ys : List Nat} (h : encodeList xs = encodeList ys) :
    xs = ys := by
  have := congrArg decodeList h
  rwa [decodeList_encodeList, decodeList_encodeList] at this

/-! ### Constructive Extended GCD, Bézout's Identity, & Chinese Remainder Theorem -/

/-- Coprimality predicate `Coprime m n ↔ Nat.gcd m n = 1`. -/
abbrev Coprime (m n : Nat) : Prop := Nat.gcd m n = 1

/-- Constructive extended Euclidean algorithm returning Bézout coefficients `(a, b) : Int × Int`
    satisfying `a * m + b * n = Nat.gcd m n`. -/
def extGcd : Nat → Nat → Int × Int
  | 0,     _ => (0, 1)
  | m + 1, n =>
      let r := n % (m + 1)
      let q := n / (m + 1)
      have _ : r < m + 1 := Nat.mod_lt n (Nat.succ_pos m)
      let p := extGcd r (m + 1)
      (p.2 - (q : Int) * p.1, p.1)
termination_by m _ => m

/-- **Exact Constructive Extended-GCD Identity (`extGcd_spec`)**:
    `(extGcd m n).1 * m + (extGcd m n).2 * n = Nat.gcd m n`. -/
theorem extGcd_spec (m n : Nat) :
    (extGcd m n).1 * (m : Int) + (extGcd m n).2 * (n : Int) = (Nat.gcd m n : Int) := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
      cases m with
      | zero =>
          unfold extGcd
          simp [Nat.gcd_zero_left]
      | succ k =>
          conv => lhs; unfold extGcd
          dsimp only
          have hlt : n % (k + 1) < k + 1 := Nat.mod_lt n (Nat.succ_pos k)
          have hih := ih (n % (k + 1)) hlt (k + 1)
          have hgcd : Nat.gcd (k + 1) n = Nat.gcd (n % (k + 1)) (k + 1) :=
            Nat.gcd_rec (k + 1) n
          have hdm_nat : (k + 1) * (n / (k + 1)) + n % (k + 1) = n :=
            Nat.div_add_mod n (k + 1)
          have hdm_int :
              ((k + 1 : Nat) : Int) * ((n / (k + 1) : Nat) : Int) + ((n % (k + 1) : Nat) : Int) =
              (n : Int) := by
            rw [← Int.natCast_mul, ← Int.natCast_add, hdm_nat]
          rw [hgcd, ← hih]
          let p := extGcd (n % (k + 1)) (k + 1)
          change (p.2 - ((n / (k + 1) : Nat) : Int) * p.1) * ((k + 1 : Nat) : Int) + p.1 * (n : Int) =
            p.1 * ((n % (k + 1) : Nat) : Int) + p.2 * ((k + 1 : Nat) : Int)
          have h1 : (p.2 - ((n / (k + 1) : Nat) : Int) * p.1) * ((k + 1 : Nat) : Int) =
              p.2 * ((k + 1 : Nat) : Int) -
              p.1 * (((k + 1 : Nat) : Int) * ((n / (k + 1) : Nat) : Int)) := by
            rw [Int.sub_mul]
            congr 1
            calc ((n / (k + 1) : Nat) : Int) * p.1 * ((k + 1 : Nat) : Int)
                = ((n / (k + 1) : Nat) : Int) * (p.1 * ((k + 1 : Nat) : Int)) := Int.mul_assoc _ _ _
              _ = ((n / (k + 1) : Nat) : Int) * (((k + 1 : Nat) : Int) * p.1) := by rw [Int.mul_comm p.1]
              _ = (((n / (k + 1) : Nat) : Int) * ((k + 1 : Nat) : Int)) * p.1 := (Int.mul_assoc _ _ _).symm
              _ = p.1 * (((n / (k + 1) : Nat) : Int) * ((k + 1 : Nat) : Int)) := Int.mul_comm _ p.1
              _ = p.1 * (((k + 1 : Nat) : Int) * ((n / (k + 1) : Nat) : Int)) := by rw [Int.mul_comm ((n / (k + 1) : Nat) : Int)]
          have h2 : p.1 * (n : Int) =
              p.1 * (((k + 1 : Nat) : Int) * ((n / (k + 1) : Nat) : Int)) +
              p.1 * ((n % (k + 1) : Nat) : Int) := by
            rw [← Int.mul_add, hdm_int]
          rw [h1, h2]
          omega

/-- **Constructive Bézout's Identity (`bezout`)**:
    For any coprime `m, n : Nat`, there exist explicit `a b : Int` with `a * m + b * n = 1`. -/
theorem bezout {m n : Nat} (hcop : Coprime m n) :
    ∃ a b : Int, a * (m : Int) + b * (n : Int) = 1 := by
  refine ⟨(extGcd m n).1, (extGcd m n).2, ?_⟩
  rw [extGcd_spec, hcop]
  rfl

/-- Helper: integer `Int.emod` congruence when two integers differ by a multiple of `d > 0`. -/
theorem int_emod_eq_of_sub_eq_mul {x y d k : Int} (h : x - y = k * d) :
    Int.emod x d = Int.emod y d := by
  have hx : x = y + k * d := by omega
  rw [hx]
  exact Int.add_mul_emod_self_right y k d

/-- Helper: `Int.emod (Int.emod z (m * n)) m = Int.emod z m`. -/
theorem int_emod_emod_mul_right (z m n : Int) :
    Int.emod (Int.emod z (m * n)) m = Int.emod z m := by
  have hspec : (m * n) * Int.ediv z (m * n) + Int.emod z (m * n) = z :=
    Int.mul_ediv_add_emod z (m * n)
  apply int_emod_eq_of_sub_eq_mul (k := -(n * Int.ediv z (m * n)))
  have hmul : -(n * Int.ediv z (m * n)) * m = -(m * n * Int.ediv z (m * n)) := by
    rw [Int.neg_mul]
    congr 1
    rw [Int.mul_comm (n * Int.ediv z (m * n)) m, ← Int.mul_assoc]
  rw [hmul]
  omega

/-- Helper: `Int.emod (Int.emod z (m * n)) n = Int.emod z n`. -/
theorem int_emod_emod_mul_left (z m n : Int) :
    Int.emod (Int.emod z (m * n)) n = Int.emod z n := by
  rw [Int.mul_comm m n]
  exact int_emod_emod_mul_right z n m

/-- **Constructive Two-Modulus Chinese Remainder Theorem (`crt_two`)**:
    For any `m > 0`, `n > 0` with `Nat.gcd m n = 1` and any residues `r1, r2 : Nat`,
    there exists an explicit `x < m * n` with `x % m = r1 % m` and `x % n = r2 % n`! -/
theorem crt_two {m n : Nat} (hm : 0 < m) (hn : 0 < n) (hcop : Coprime m n) (r1 r2 : Nat) :
    ∃ x : Nat, x < m * n ∧ x % m = r1 % m ∧ x % n = r2 % n := by
  rcases bezout hcop with ⟨a, b, hab⟩
  let z : Int := (r1 : Int) * (b * (n : Int)) + (r2 : Int) * (a * (m : Int))
  let M : Int := ((m * n : Nat) : Int)
  have hM_pos : (0 : Int) < M := Int.ofNat_lt.mpr (Nat.mul_pos hm hn)
  have hmod_nn : 0 ≤ Int.emod z M := Int.emod_nonneg z (by omega)
  have hmod_lt : Int.emod z M < M := Int.emod_lt_of_pos z hM_pos
  let x : Nat := (Int.emod z M).toNat
  have hx_int : (x : Int) = Int.emod z M := Int.toNat_of_nonneg hmod_nn
  have hx_lt : x < m * n := by
    have : (x : Int) < ((m * n : Nat) : Int) := by rw [hx_int]; exact hmod_lt
    exact Int.ofNat_lt.mp this
  have hzm : Int.emod z (m : Int) = Int.emod (r1 : Int) (m : Int) := by
    apply int_emod_eq_of_sub_eq_mul (k := ((r2 : Int) - (r1 : Int)) * a)
    have hbn : b * (n : Int) = 1 - a * (m : Int) := by omega
    dsimp only [z]
    rw [hbn, Int.mul_sub, Int.mul_one, Int.sub_mul]
    have t1 : (r1 : Int) * (a * (m : Int)) = (r1 : Int) * a * (m : Int) := (Int.mul_assoc _ _ _).symm
    have t2 : (r2 : Int) * (a * (m : Int)) = (r2 : Int) * a * (m : Int) := (Int.mul_assoc _ _ _).symm
    rw [t1, t2, Int.sub_mul]
    omega
  have hzn : Int.emod z (n : Int) = Int.emod (r2 : Int) (n : Int) := by
    apply int_emod_eq_of_sub_eq_mul (k := ((r1 : Int) - (r2 : Int)) * b)
    have ham : a * (m : Int) = 1 - b * (n : Int) := by omega
    dsimp only [z]
    rw [ham, Int.mul_sub, Int.mul_one, Int.sub_mul]
    have t1 : (r1 : Int) * (b * (n : Int)) = (r1 : Int) * b * (n : Int) := (Int.mul_assoc _ _ _).symm
    have t2 : (r2 : Int) * (b * (n : Int)) = (r2 : Int) * b * (n : Int) := (Int.mul_assoc _ _ _).symm
    rw [t1, t2, Int.sub_mul]
    omega
  have hxm : x % m = r1 % m := by
    have h1 : Int.emod (x : Int) (m : Int) = Int.emod (r1 : Int) (m : Int) := by
      rw [hx_int]
      have hM_eq : M = (m : Int) * (n : Int) := Int.natCast_mul m n
      rw [hM_eq, int_emod_emod_mul_right, hzm]
    have h2 : ((x % m : Nat) : Int) = ((r1 % m : Nat) : Int) := by
      simpa only [Int.natCast_emod] using h1
    exact Int.ofNat.inj h2
  have hxn : x % n = r2 % n := by
    have h1 : Int.emod (x : Int) (n : Int) = Int.emod (r2 : Int) (n : Int) := by
      rw [hx_int]
      have hM_eq : M = (m : Int) * (n : Int) := Int.natCast_mul m n
      rw [hM_eq, int_emod_emod_mul_left, hzn]
    have h2 : ((x % n : Nat) : Int) = ((r2 % n : Nat) : Int) := by
      simpa only [Int.natCast_emod] using h1
    exact Int.ofNat.inj h2
  exact ⟨x, hx_lt, hxm, hxn⟩

/-- Helper: if `m` and `n` are coprime and both divide `d : Nat`, then `m * n ∣ d`. -/
theorem mul_dvd_of_coprime_dvd {m n d : Nat} (hcop : Coprime m n)
    (hm : m ∣ d) (hn : n ∣ d) : m * n ∣ d := by
  rcases bezout hcop with ⟨a, b, hab⟩
  rcases hm with ⟨k1, hk1⟩
  rcases hn with ⟨k2, hk2⟩
  have hd_int : (d : Int) = (a * (k2 : Int) + b * (k1 : Int)) * ((m * n : Nat) : Int) := by
    have h1 : (d : Int) = (m : Int) * (k1 : Int) := by rw [← Int.natCast_mul, ← hk1]
    have h2 : (d : Int) = (n : Int) * (k2 : Int) := by rw [← Int.natCast_mul, ← hk2]
    have hmn : ((m * n : Nat) : Int) = (m : Int) * (n : Int) := Int.natCast_mul m n
    calc (d : Int) = (d : Int) * 1 := (Int.mul_one _).symm
      _ = (d : Int) * (a * (m : Int) + b * (n : Int)) := by rw [hab]
      _ = (d : Int) * (a * (m : Int)) + (d : Int) * (b * (n : Int)) := Int.mul_add _ _ _
      _ = ((n : Int) * (k2 : Int)) * (a * (m : Int)) +
          ((m : Int) * (k1 : Int)) * (b * (n : Int)) := by
            conv => lhs; arg 1; rw [h2]
            conv => lhs; arg 2; rw [h1]
      _ = (a * (k2 : Int)) * ((m : Int) * (n : Int)) +
          (b * (k1 : Int)) * ((m : Int) * (n : Int)) := by
            congr 1
            · calc ((n : Int) * (k2 : Int)) * (a * (m : Int))
                  = (k2 : Int) * (n : Int) * (a * (m : Int)) := by rw [Int.mul_comm (n : Int) (k2 : Int)]
                _ = (k2 : Int) * ((n : Int) * (a * (m : Int))) := Int.mul_assoc _ _ _
                _ = (k2 : Int) * (a * ((n : Int) * (m : Int))) := by rw [Int.mul_left_comm (n : Int) a (m : Int)]
                _ = (k2 : Int) * (a * ((m : Int) * (n : Int))) := by rw [Int.mul_comm (n : Int) (m : Int)]
                _ = ((k2 : Int) * a) * ((m : Int) * (n : Int)) := (Int.mul_assoc _ _ _).symm
                _ = (a * (k2 : Int)) * ((m : Int) * (n : Int)) := by rw [Int.mul_comm (k2 : Int) a]
            · calc ((m : Int) * (k1 : Int)) * (b * (n : Int))
                  = (k1 : Int) * (m : Int) * (b * (n : Int)) := by rw [Int.mul_comm (m : Int) (k1 : Int)]
                _ = (k1 : Int) * ((m : Int) * (b * (n : Int))) := Int.mul_assoc _ _ _
                _ = (k1 : Int) * (b * ((m : Int) * (n : Int))) := by rw [Int.mul_left_comm (m : Int) b (n : Int)]
                _ = ((k1 : Int) * b) * ((m : Int) * (n : Int)) := (Int.mul_assoc _ _ _).symm
                _ = (b * (k1 : Int)) * ((m : Int) * (n : Int)) := by rw [Int.mul_comm (k1 : Int) b]
      _ = (a * (k2 : Int) + b * (k1 : Int)) * ((m * n : Nat) : Int) := by
            rw [← Int.add_mul, hmn]
  cases hmn0 : m * n with
  | zero =>
      rw [hmn0] at hd_int
      have hd0 : (d : Int) = ((0 : Nat) : Int) := by
        rw [hd_int, Int.natCast_zero, Int.mul_zero]
      exact ⟨0, Int.ofNat.inj hd0⟩
  | succ t =>
      have hq_nn : 0 ≤ a * (k2 : Int) + b * (k1 : Int) := by
        cases hq : a * (k2 : Int) + b * (k1 : Int) with
        | ofNat q => exact Int.natCast_nonneg q
        | negSucc q =>
            exfalso
            rw [hq, hmn0] at hd_int
            have hprod : Int.negSucc q * ((t + 1 : Nat) : Int) =
                Int.negSucc (q * (t + 1) + t) := by
              have h1 : Int.negSucc q = -((q + 1 : Nat) : Int) := rfl
              have h2 : Int.negSucc (q * (t + 1) + t) = -(((q + 1) * (t + 1) : Nat) : Int) := by
                have hnat : q * (t + 1) + t + 1 = (q + 1) * (t + 1) := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
                rw [← hnat]; rfl
              rw [h1, h2, Int.neg_mul, ← Int.natCast_mul]
            rw [hprod] at hd_int
            cases hd_int
      refine ⟨(a * (k2 : Int) + b * (k1 : Int)).toNat, ?_⟩
      have hq_eq : ((a * (k2 : Int) + b * (k1 : Int)).toNat : Int) =
          a * (k2 : Int) + b * (k1 : Int) := Int.toNat_of_nonneg hq_nn
      have hmul_int : (d : Int) = (((m * n) * (a * (k2 : Int) + b * (k1 : Int)).toNat : Nat) : Int) := by
        rw [Int.natCast_mul, hq_eq, Int.mul_comm, ← hd_int]
      rw [← hmn0]
      exact Int.ofNat.inj hmul_int

/-- Helper: if `x % m = y % m` and `y ≤ x`, then `m ∣ (x - y)`. -/
theorem dvd_sub_of_mod_eq {x y m : Nat} (hle : y ≤ x) (hmod : x % m = y % m) :
    m ∣ (x - y) := by
  have hx := Nat.div_add_mod x m
  have hy := Nat.div_add_mod y m
  by_cases hm0 : m = 0
  · subst hm0
    simp at hmod
    exact ⟨0, by omega⟩
  · have hq : y / m ≤ x / m := Nat.div_le_div_right hle
    refine ⟨x / m - y / m, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega

/-- **Uniqueness of Two-Modulus CRT (`crt_two_unique`)**:
    Any two solutions `< m * n` with identical residues mod `m` and mod `n` (`Coprime m n`) are equal! -/
theorem crt_two_unique {m n x y : Nat} (hcop : Coprime m n)
    (hx : x < m * n) (hy : y < m * n)
    (hm : x % m = y % m) (hn : x % n = y % n) :
    x = y := by
  by_cases hle : y ≤ x
  · have hdvd_m : m ∣ (x - y) := dvd_sub_of_mod_eq hle hm
    have hdvd_n : n ∣ (x - y) := dvd_sub_of_mod_eq hle hn
    rcases mul_dvd_of_coprime_dvd hcop hdvd_m hdvd_n with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
        have hge : m * n ≤ (m * n) * (k' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k')
        omega
  · have hle' : x ≤ y := by omega
    have hdvd_m : m ∣ (y - x) := dvd_sub_of_mod_eq hle' hm.symm
    have hdvd_n : n ∣ (y - x) := dvd_sub_of_mod_eq hle' hn.symm
    rcases mul_dvd_of_coprime_dvd hcop hdvd_m hdvd_n with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
        have hge : m * n ≤ (m * n) * (k' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k')
        omega

/-! ## Section 4: Constructive `Δ₀` Bounded Least-Witness Search & Decidability (`STD-04`..`STD-06`) -/

/-- Constructive search returning `some x` for the least `x < n` with `P x = true`, or `none`. -/
def firstTrue (P : Nat → Bool) : Nat → Option Nat
  | 0     => none
  | n + 1 =>
      match firstTrue P n with
      | some k => some k
      | none   => if P n then some n else none

theorem firstTrue_some_spec (P : Nat → Bool) (n x : Nat) (h : firstTrue P n = some x) :
    x < n ∧ P x = true ∧ ∀ y < x, P y = false := by
  induction n with
  | zero =>
      simp [firstTrue] at h
  | succ k ih =>
      unfold firstTrue at h
      cases hprev : firstTrue P k with
      | some m =>
          rw [hprev] at h
          cases h
          rcases ih hprev with ⟨hm_lt, hm_true, hm_min⟩
          exact ⟨Nat.lt_succ_of_lt hm_lt, hm_true, hm_min⟩
      | none =>
          rw [hprev] at h
          cases hPk : P k with
          | false =>
              simp [hPk] at h
          | true =>
              simp [hPk] at h
              subst h
              refine ⟨Nat.lt_succ_self k, hPk, ?_⟩
              intro y hy
              -- Every `y < k` must have `P y = false` since `firstTrue P k = none`
              have hnone : ∀ (m : Nat), firstTrue P m = none → ∀ z < m, P z = false := by
                intro m
                induction m with
                | zero => intro _ z hz; omega
                | succ j ihj =>
                    intro hj z hz
                    unfold firstTrue at hj
                    cases hfj : firstTrue P j with
                    | some _ => rw [hfj] at hj; cases hj
                    | none =>
                        rw [hfj] at hj
                        cases hPj : P j with
                        | true => simp [hPj] at hj
                        | false =>
                            by_cases heq : z = j
                            · subst heq; exact hPj
                            · exact ihj hfj z (by omega)
              exact hnone k hprev y hy

theorem firstTrue_none_spec (P : Nat → Bool) (n : Nat) (h : firstTrue P n = none) :
    ∀ y < n, P y = false := by
  induction n with
  | zero =>
      intro y hy; omega
  | succ k ih =>
      unfold firstTrue at h
      cases hprev : firstTrue P k with
      | some _ =>
          rw [hprev] at h; cases h
      | none =>
          rw [hprev] at h
          cases hPk : P k with
          | true =>
              simp [hPk] at h
          | false =>
              intro y hy
              by_cases heq : y = k
              · subst heq; exact hPk
              · exact ih hprev y (by omega)

/-- **Constructive Bounded Least-Witness Principle (`bounded_least_witness`)**:
    For any decidable/Boolean predicate `P : Nat → Bool` and bound `n`, existence of a witness
    `< n` constructively yields the LEAST witness `< n` (ZERO `Classical.choice`!)! -/
theorem bounded_least_witness (P : Nat → Bool) (n : Nat)
    (hex : ∃ x < n, P x = true) :
    ∃ x < n, P x = true ∧ ∀ y < x, P y = false := by
  cases hf : firstTrue P n with
  | some k =>
      exact ⟨k, firstTrue_some_spec P n k hf⟩
  | none =>
      exfalso
      rcases hex with ⟨x, hxn, hPx⟩
      have hfalse := firstTrue_none_spec P n hf x hxn
      rw [hfalse] at hPx
      cases hPx

/-- Uniqueness of the least witness. -/
theorem bounded_least_witness_unique {P : Nat → Bool} {x1 x2 : Nat}
    (h1 : P x1 = true ∧ ∀ y < x1, P y = false)
    (h2 : P x2 = true ∧ ∀ y < x2, P y = false) :
    x1 = x2 := by
  by_cases hlt : x1 < x2
  · have := h2.2 x1 hlt; rw [h1.1] at this; cases this
  · by_cases hgt : x2 < x1
    · have := h1.2 x2 hgt; rw [h2.1] at this; cases this
    · omega

/-- **Constructive Type-Level Least Witness (`leastWitness`)**:
    Extracts the concrete `Nat` least witness directly in `Type` (computable, ZERO `Classical.choice`). -/
def leastWitness (P : Nat → Bool) (n : Nat) (hex : ∃ x < n, P x = true) :
    { x : Nat // x < n ∧ P x = true ∧ ∀ y < x, P y = false } :=
  match hf : firstTrue P n with
  | some k => ⟨k, firstTrue_some_spec P n k hf⟩
  | none   =>
      False.elim (by
        rcases hex with ⟨x, hxn, hPx⟩
        have hfalse := firstTrue_none_spec P n hf x hxn
        rw [hfalse] at hPx
        cases hPx)

/-- **Constructive Bounded Existential Decidability (`bounded_decidable_exists`)**. -/
def bounded_decidable_exists (P : Nat → Bool) (n : Nat) :
    Decidable (∃ x < n, P x = true) :=
  match hf : firstTrue P n with
  | some k =>
      isTrue (by
        rcases firstTrue_some_spec P n k hf with ⟨hlt, htrue, _⟩
        exact ⟨k, hlt, htrue⟩)
  | none =>
      isFalse (by
        intro ⟨x, hxn, hPx⟩
        have hfalse := firstTrue_none_spec P n hf x hxn
        rw [hfalse] at hPx
        cases hPx)

/-- **Constructive Bounded Universal Decidability (`bounded_decidable_forall`)**. -/
def bounded_decidable_forall (P : Nat → Bool) (n : Nat) :
    Decidable (∀ x < n, P x = true) :=
  match hf : firstTrue (fun x => !(P x)) n with
  | some k =>
      isFalse (by
        intro hall
        rcases firstTrue_some_spec (fun x => !(P x)) n k hf with ⟨hlt, hneg, _⟩
        have htrue := hall k hlt
        simp [htrue] at hneg)
  | none =>
      isTrue (by
        intro x hxn
        have hfalse := firstTrue_none_spec (fun x => !(P x)) n hf x hxn
        cases hPx : P x
        · simp [hPx] at hfalse
        · rfl)

/-- Boolean decision procedures for `Δ₀` bounded quantifiers. -/
def boundedExistsBool (P : Nat → Bool) (n : Nat) : Bool :=
  (firstTrue P n).isSome

def boundedForallBool (P : Nat → Bool) (n : Nat) : Bool :=
  (firstTrue (fun x => !(P x)) n).isNone

theorem boundedExistsBool_iff (P : Nat → Bool) (n : Nat) :
    boundedExistsBool P n = true ↔ ∃ x < n, P x = true := by
  unfold boundedExistsBool
  cases hf : firstTrue P n with
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro ⟨x, hxn, hPx⟩
      have := firstTrue_none_spec P n hf x hxn
      rw [this] at hPx; cases hPx
  | some k =>
      simp only [Option.isSome_some, true_iff]
      rcases firstTrue_some_spec P n k hf with ⟨hlt, htrue, _⟩
      exact ⟨k, hlt, htrue⟩

theorem boundedForallBool_iff (P : Nat → Bool) (n : Nat) :
    boundedForallBool P n = true ↔ ∀ x < n, P x = true := by
  unfold boundedForallBool
  cases hf : firstTrue (fun x => !(P x)) n with
  | none =>
      simp only [Option.isNone_none, true_iff]
      intro x hxn
      have hfalse := firstTrue_none_spec (fun x => !(P x)) n hf x hxn
      cases hPx : P x
      · simp [hPx] at hfalse
      · rfl
  | some k =>
      simp only [Option.isNone_some, Bool.false_eq_true, false_iff]
      intro hall
      rcases firstTrue_some_spec (fun x => !(P x)) n k hf with ⟨hlt, hneg, _⟩
      have htrue := hall k hlt
      simp [htrue] at hneg

end ProtocolC.FiniteSequenceCodingAndPA
