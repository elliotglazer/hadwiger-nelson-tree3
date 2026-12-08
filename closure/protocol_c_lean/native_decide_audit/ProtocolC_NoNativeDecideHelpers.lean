/-
Protocol C Pure-Kernel `native_decide` Replacement Templates (`PC-AUDIT-ND`).

Targets Lean 4.30.0-rc2 (`Init` ONLY — zero Mathlib imports, zero `sorry`, zero `native_decide`,
zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).

Provides drop-in pure-kernel (`by rfl` / computational reflection) replacement lemmas covering
all 5 `native_decide` idioms identified across the 971 occurrences in Astra's `Tree3Seed*` and
`Tree3Joined*` Lean certificates:
  1. Finite register/flag list membership, subset, disjointness, guarded exclusion, and
     O(n + m) sorted-list merge-subset (`subsetBool_sound`, `disjointBool_sound`,
     `filteredDisjointBool_sound`, `sortedSubsetBool_sound`).
  2. O(log N) balanced binary lookup table (`BinTable`) for program instruction rows &
     address-table queries (`BinTable.lookup_batch_sound`).
  3. Reflected counter-machine instruction-row / block trace checker (`checkTraceBool_sound`)
     linking boolean trace verification to small-step `Steps` semantics by pure `rfl`.
  4. Finite `Fin n` universal quantification and finite bijection/inverse reflection
     (`allFinBool_sound`, `bijectionBool_sound`).
  5. Finite bit-word and diagonal-seed table verification (`checkBitSliceBool_sound`).
-/

namespace ProtocolC.NoNativeDecide

/-! ## 1. Finite Register / Flag List Membership, Subset, Disjointness & Sorted Merge -/

def memBool (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memBool x ys

theorem memBool_sound {x : Nat} : ∀ {ys : List Nat}, memBool x ys = true → x ∈ ys
  | [], h => by cases h
  | y :: ys, h => by
      simp only [memBool, Bool.or_eq_true, beq_iff_eq] at h
      cases h with
      | inl heq => subst heq; exact List.Mem.head ys
      | inr htail => exact List.Mem.tail y (memBool_sound htail)

theorem not_memBool_sound {x : Nat} : ∀ {ys : List Nat}, memBool x ys = false → x ∉ ys
  | [], _ => by intro h; cases h
  | y :: ys, h => by
      simp only [memBool, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      intro hmem
      cases hmem with
      | head => exact h.1 rfl
      | tail _ htail => exact not_memBool_sound h.2 htail

def allBool (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => p x && allBool p xs

theorem allBool_sound {p : Nat → Bool} :
    ∀ {xs : List Nat}, allBool p xs = true → ∀ x, x ∈ xs → p x = true
  | [], _, _, hmem => by cases hmem
  | y :: ys, h, x, hmem => by
      simp only [allBool, Bool.and_eq_true] at h
      cases hmem with
      | head => exact h.1
      | tail _ htail => exact allBool_sound h.2 x htail

def subsetBool (xs ys : List Nat) : Bool :=
  allBool (fun x => memBool x ys) xs

theorem subsetBool_sound {xs ys : List Nat} (h : subsetBool xs ys = true) :
    ∀ x, x ∈ xs → x ∈ ys := fun x hx =>
  memBool_sound (allBool_sound h x hx)

def disjointBool (xs ys : List Nat) : Bool :=
  allBool (fun x => !(memBool x ys)) xs

theorem disjointBool_sound {xs ys : List Nat} (h : disjointBool xs ys = true) :
    ∀ x, x ∈ xs → x ∉ ys := fun x hx =>
  not_memBool_sound ((Bool.not_eq_true' _).mp (allBool_sound h x hx))

/-- Replaces guarded flag-separation lemmas such as
    `∀ j ∈ flags, j ∉ allowed → j ∉ dirty` without `native_decide`. -/
def filteredDisjointBool (flags allowed dirty : List Nat) : Bool :=
  allBool (fun j => memBool j allowed || !(memBool j dirty)) flags

theorem filteredDisjointBool_sound {flags allowed dirty : List Nat}
    (h : filteredDisjointBool flags allowed dirty = true) :
    ∀ j, j ∈ flags → j ∉ allowed → j ∉ dirty := by
  intro j hj hnot
  have h1 := allBool_sound h j hj
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
  cases h1 with
  | inl hall => exact False.elim (hnot (memBool_sound hall))
  | inr hnd => exact not_memBool_sound hnd

def nodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !(memBool x xs) && nodupBool xs

inductive NoDupList : List Nat → Prop
  | nil : NoDupList []
  | cons {x xs} : x ∉ xs → NoDupList xs → NoDupList (x :: xs)

theorem nodupBool_sound : ∀ {xs : List Nat}, nodupBool xs = true → NoDupList xs
  | [], _ => NoDupList.nil
  | x :: xs, h => by
      simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact NoDupList.cons (not_memBool_sound h.1) (nodupBool_sound h.2)

/-- O(|xs| + |ys|) linear-time subset check for ascending register/flag lists (avoids O(n*m) kernel blowup). -/
def sortedSubsetBool : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      if x == y then sortedSubsetBool xs ys
      else if y < x then sortedSubsetBool (x :: xs) ys
      else false

theorem sortedSubsetBool_sound :
    ∀ {xs ys : List Nat}, sortedSubsetBool xs ys = true → ∀ z, z ∈ xs → z ∈ ys
  | [], _, _, _, hz => by cases hz
  | _ :: _, [], h, _, _ => by cases h
  | x :: xs, y :: ys, h, z, hz => by
      unfold sortedSubsetBool at h
      by_cases hxy : (x == y) = true
      · rw [if_pos hxy] at h
        have hEq : x = y := beq_iff_eq.mp hxy
        cases hz with
        | head => rw [hEq]; exact List.Mem.head ys
        | tail _ htail => exact List.Mem.tail y (sortedSubsetBool_sound h z htail)
      · rw [if_neg hxy] at h
        by_cases hlt : y < x
        · rw [if_pos hlt] at h
          exact List.Mem.tail y (sortedSubsetBool_sound h z hz)
        · rw [if_neg hlt] at h
          cases h

/-! ## 2. O(log N) Balanced Binary Lookup Table for Instruction Rows & Address Tables -/

inductive BinTable (α : Type) where
  | leaf : BinTable α
  | node (key : Nat) (val : α) (left right : BinTable α) : BinTable α
  deriving Repr

def BinTable.lookup {α : Type} : BinTable α → Nat → Option α
  | .leaf, _ => none
  | .node k v l r, q =>
      if q == k then some v
      else if q < k then l.lookup q
      else r.lookup q

def BinTable.checkBatchBool {α : Type} [BEq α] (t : BinTable α) : List (Nat × α) → Bool
  | [] => true
  | (k, expected) :: rest =>
      match t.lookup k with
      | some actual => (actual == expected) && t.checkBatchBool rest
      | none => false

theorem BinTable.checkBatchBool_sound {α : Type} [BEq α] [LawfulBEq α]
    {t : BinTable α} :
    ∀ {rows : List (Nat × α)}, t.checkBatchBool rows = true →
      ∀ k v, (k, v) ∈ rows → t.lookup k = some v
  | [], _, _, _, hmem => by cases hmem
  | (k0, v0) :: rest, h, k, v, hmem => by
      unfold BinTable.checkBatchBool at h
      cases hlu : t.lookup k0 with
      | none => rw [hlu] at h; cases h
      | some actual =>
          rw [hlu] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          cases hmem with
          | head => rw [hlu, h.1]
          | tail _ htail => exact BinTable.checkBatchBool_sound h.2 k v htail

/-! ## 3. Reflected Counter-Machine Instruction-Row & Block Trace Verifier -/

inductive Instr where
  | go (next : Nat)
  | inc (reg next : Nat)
  | dec (reg zro nz : Nat)
  | halt
  deriving Repr, DecidableEq

def updateReg (st : Nat → Nat) (r val : Nat) : Nat → Nat :=
  fun k => if k == r then val else st k

inductive Step (prog : Nat → Instr) : Nat → (Nat → Nat) → Nat → (Nat → Nat) → Prop
  | go {pc next st} :
      prog pc = .go next →
      Step prog pc st next st
  | inc {pc r next st} :
      prog pc = .inc r next →
      Step prog pc st next (updateReg st r (st r + 1))
  | decZero {pc r zro nz st} :
      prog pc = .dec r zro nz →
      st r = 0 →
      Step prog pc st zro st
  | decPos {pc r zro nz st n} :
      prog pc = .dec r zro nz →
      st r = n + 1 →
      Step prog pc st nz (updateReg st r n)

inductive Steps (prog : Nat → Instr) : Nat → (Nat → Nat) → Nat → (Nat → Nat) → Prop
  | refl {pc st} : Steps prog pc st pc st
  | trans {pc1 st1 pc2 st2 pc3 st3} :
      Step prog pc1 st1 pc2 st2 →
      Steps prog pc2 st2 pc3 st3 →
      Steps prog pc1 st1 pc3 st3

inductive StepKind where
  | go (next : Nat)
  | inc (reg next : Nat)
  | decZero (reg zro nz : Nat)
  | decPos (reg zro nz : Nat)
  deriving Repr, DecidableEq

def checkStepBool (prog : Nat → Instr) (pc : Nat) : StepKind → Option Nat
  | .go next => if prog pc == .go next then some next else none
  | .inc r next => if prog pc == .inc r next then some next else none
  | .decZero r zro nz => if prog pc == .dec r zro nz then some zro else none
  | .decPos r zro nz => if prog pc == .dec r zro nz then some nz else none

def checkTraceBool (prog : Nat → Instr) : Nat → List StepKind → Option Nat
  | pc, [] => some pc
  | pc, s :: rest =>
      match checkStepBool prog pc s with
      | some pc' => checkTraceBool prog pc' rest
      | none => none

def evalStep (st : Nat → Nat) : StepKind → Nat → Nat
  | .go _ => st
  | .inc r _ => updateReg st r (st r + 1)
  | .decZero _ _ _ => st
  | .decPos r _ _ => updateReg st r (st r - 1)

def evalTrace (st : Nat → Nat) : List StepKind → Nat → Nat
  | [] => st
  | s :: rest => evalTrace (evalStep st s) rest

def stepGuard (st : Nat → Nat) : StepKind → Prop
  | .go _ => True
  | .inc _ _ => True
  | .decZero r _ _ => st r = 0
  | .decPos r _ _ => st r ≥ 1

def traceGuards (st : Nat → Nat) : List StepKind → Prop
  | [] => True
  | s :: rest => stepGuard st s ∧ traceGuards (evalStep st s) rest

theorem checkStepBool_sound {prog : Nat → Instr} {pc pc' : Nat} {s : StepKind} {st : Nat → Nat}
    (hchk : checkStepBool prog pc s = some pc') (hg : stepGuard st s) :
    Step prog pc st pc' (evalStep st s) := by
  cases s with
  | go next =>
      simp only [checkStepBool] at hchk
      by_cases heq : (prog pc == .go next) = true
      · rw [if_pos heq] at hchk
        cases hchk
        exact Step.go (beq_iff_eq.mp heq)
      · rw [if_neg heq] at hchk; cases hchk
  | inc r next =>
      simp only [checkStepBool] at hchk
      by_cases heq : (prog pc == .inc r next) = true
      · rw [if_pos heq] at hchk
        cases hchk
        exact Step.inc (beq_iff_eq.mp heq)
      · rw [if_neg heq] at hchk; cases hchk
  | decZero r zro nz =>
      simp only [checkStepBool] at hchk
      by_cases heq : (prog pc == .dec r zro nz) = true
      · rw [if_pos heq] at hchk
        cases hchk
        exact Step.decZero (beq_iff_eq.mp heq) hg
      · rw [if_neg heq] at hchk; cases hchk
  | decPos r zro nz =>
      simp only [checkStepBool] at hchk
      by_cases heq : (prog pc == .dec r zro nz) = true
      · rw [if_pos heq] at hchk
        cases hchk
        have hpos : st r = (st r - 1) + 1 := (Nat.sub_add_cancel hg).symm
        exact Step.decPos (beq_iff_eq.mp heq) hpos
      · rw [if_neg heq] at hchk; cases hchk

/-- Pure-kernel replacement for `checked originalProgram pc0 pc1 block = true := by native_decide`:
    any concrete straight-line / guarded block proof becomes `checkTraceBool_sound rfl guards`. -/
theorem checkTraceBool_sound {prog : Nat → Instr} :
    ∀ {pc0 pc1 : Nat} {steps : List StepKind} {st : Nat → Nat},
      checkTraceBool prog pc0 steps = some pc1 →
      traceGuards st steps →
      Steps prog pc0 st pc1 (evalTrace st steps)
  | pc0, pc1, [], st, hchk, _ => by
      unfold checkTraceBool at hchk
      cases hchk
      exact Steps.refl
  | pc0, pc1, s :: rest, st, hchk, ⟨hg, hrest⟩ => by
      unfold checkTraceBool at hchk
      cases hs : checkStepBool prog pc0 s with
      | none => rw [hs] at hchk; cases hchk
      | some pcMid =>
          rw [hs] at hchk
          exact Steps.trans (checkStepBool_sound hs hg) (checkTraceBool_sound hchk hrest)

/-! ## 4. Reflected `Fin n` Universal Quantification & Finite Bijection Reflection -/

def allFinAux (n : Nat) (p : Fin n → Bool) : ∀ k : Nat, k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk => p ⟨k, hk⟩ && allFinAux n p k (Nat.le_of_succ_le hk)

theorem allFinAux_sound {n : Nat} {p : Fin n → Bool} :
    ∀ {k : Nat} (hk : k ≤ n), allFinAux n p k hk = true →
      ∀ i : Fin n, i.val < k → p i = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, h, i, hi => by
      unfold allFinAux at h
      simp only [Bool.and_eq_true] at h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt => exact allFinAux_sound (Nat.le_of_succ_le hk) h.2 i hlt
      | inr heq =>
          have hfin : i = ⟨k, hk⟩ := Fin.ext heq
          rw [hfin]
          exact h.1

def allFinBool (n : Nat) (p : Fin n → Bool) : Bool :=
  allFinAux n p n (Nat.le_refl n)

/-- Pure-kernel replacement for `∀ i : Fin n, ... := by native_decide`. -/
theorem allFinBool_sound {n : Nat} {p : Fin n → Bool} (h : allFinBool n p = true) :
    ∀ i : Fin n, p i = true :=
  fun i => allFinAux_sound (Nat.le_refl n) h i i.isLt

def bijectionBool {n : Nat} (f g : Fin n → Fin n) : Bool :=
  allFinBool n (fun i => (f (g i) == i) && (g (f i) == i))

/-- Pure-kernel replacement for `(∀ i, forward (back i) = i) ∧ (∀ i, back (forward i) = i) := by native_decide`. -/
theorem bijectionBool_sound {n : Nat} {f g : Fin n → Fin n} (h : bijectionBool f g = true) :
    (∀ i : Fin n, f (g i) = i) ∧ (∀ i : Fin n, g (f i) = i) := by
  have hall := allFinBool_sound h
  constructor
  · intro i
    have hi := hall i
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact hi.1
  · intro i
    have hi := hall i
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact hi.2

/-! ## 5. Reflected Bit-Slice & Diagonal-Seed Table Checkers -/

def natBit (w b : Nat) : Bool :=
  ((w / (2 ^ b)) % 2) == 1

def checkBitSliceBool (w : Nat) : List (Nat × Bool) → Bool
  | [] => true
  | (b, expected) :: rest => (natBit w b == expected) && checkBitSliceBool w rest

theorem checkBitSliceBool_sound {w : Nat} :
    ∀ {spec : List (Nat × Bool)}, checkBitSliceBool w spec = true →
      ∀ b expected, (b, expected) ∈ spec → natBit w b = expected
  | [], _, _, _, hmem => by cases hmem
  | (b0, e0) :: rest, h, b, expected, hmem => by
      simp only [checkBitSliceBool, Bool.and_eq_true, beq_iff_eq] at h
      cases hmem with
      | head => exact h.1
      | tail _ htail => exact checkBitSliceBool_sound h.2 b expected htail

/-! ## 6. Live Pure-Kernel Verification Demos (ZERO `native_decide`, ZERO `sorry`) -/

private def sampleFlags : List Nat := [0, 1247, 1292, 1312, 1562]
private def sampleSuperset : List Nat := [0, 302, 303, 304, 348, 368, 1247, 1292, 1312, 1562]
private def sampleDirty : List Nat := [304, 348, 365, 1557]

theorem demo_sorted_flag_subset : ∀ z, z ∈ sampleFlags → z ∈ sampleSuperset :=
  sortedSubsetBool_sound rfl

theorem demo_flag_dirty_disjoint : ∀ z, z ∈ sampleFlags → z ∉ sampleDirty :=
  disjointBool_sound rfl

theorem demo_guarded_flag_exclusion :
    ∀ j, j ∈ sampleSuperset → j ∉ [304, 348] → j ∉ sampleDirty :=
  filteredDisjointBool_sound rfl

theorem demo_flags_nodup : NoDupList sampleSuperset :=
  nodupBool_sound rfl

private def sampleProgTable : BinTable Instr :=
  .node 2333 (.inc 86 2334)
    (.node 100 (.dec 1 102 101) .leaf (.node 101 (.inc 2 100) .leaf .leaf))
    (.node 3651 (.dec 255 3652 2333) .leaf (.node 3652 .halt .leaf .leaf))

theorem demo_bintable_rows :
    ∀ k v, (k, v) ∈ [(100, Instr.dec 1 102 101), (2333, Instr.inc 86 2334), (3651, Instr.dec 255 3652 2333)] →
      sampleProgTable.lookup k = some v :=
  BinTable.checkBatchBool_sound rfl

private def sampleProg (pc : Nat) : Instr :=
  match sampleProgTable.lookup pc with
  | some ins => ins
  | none => .halt

private def sampleBlock : List StepKind :=
  [.decPos 255 3652 2333, .inc 86 2334]

theorem demo_counter_block_steps (st : Nat → Nat) (hflag : st 255 ≥ 1) :
    Steps sampleProg 3651 st 2334 (evalTrace st sampleBlock) :=
  checkTraceBool_sound (prog := sampleProg) (pc0 := 3651) (pc1 := 2334) (steps := sampleBlock)
    rfl ⟨hflag, trivial, trivial⟩

private def rot3 (i : Fin 16) : Fin 16 := ⟨(i.val + 3) % 16, Nat.mod_lt _ (by decide)⟩
private def rot13 (i : Fin 16) : Fin 16 := ⟨(i.val + 13) % 16, Nat.mod_lt _ (by decide)⟩

theorem demo_fin16_bijection :
    (∀ i : Fin 16, rot3 (rot13 i) = i) ∧ (∀ i : Fin 16, rot13 (rot3 i) = i) :=
  bijectionBool_sound rfl

theorem demo_bit_slice_tag7 :
    ∀ b e, (b, e) ∈ [(0, true), (1, true), (2, true), (3, false)] → natBit 7 b = e :=
  checkBitSliceBool_sound rfl

end ProtocolC.NoNativeDecide

-- Axiom audit: MUST be empty or subset of {propext, Classical.choice, Quot.sound}
-- (ZERO Lean.ofReduceBool, ZERO Lean.trustCompiler, ZERO sorryAx!)
#print axioms ProtocolC.NoNativeDecide.subsetBool_sound
#print axioms ProtocolC.NoNativeDecide.sortedSubsetBool_sound
#print axioms ProtocolC.NoNativeDecide.filteredDisjointBool_sound
#print axioms ProtocolC.NoNativeDecide.BinTable.checkBatchBool_sound
#print axioms ProtocolC.NoNativeDecide.checkTraceBool_sound
#print axioms ProtocolC.NoNativeDecide.allFinBool_sound
#print axioms ProtocolC.NoNativeDecide.bijectionBool_sound
#print axioms ProtocolC.NoNativeDecide.checkBitSliceBool_sound
#print axioms ProtocolC.NoNativeDecide.demo_sorted_flag_subset
#print axioms ProtocolC.NoNativeDecide.demo_bintable_rows
#print axioms ProtocolC.NoNativeDecide.demo_counter_block_steps
#print axioms ProtocolC.NoNativeDecide.demo_fin16_bijection
#print axioms ProtocolC.NoNativeDecide.demo_bit_slice_tag7
