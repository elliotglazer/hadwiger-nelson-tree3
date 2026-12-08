/-
Copyright (c) 2026 Hadwiger-Nelson Protocol C Formalization Team (PC-6).
Pure Lean 4 (`Init` only — zero Mathlib, zero custom axioms, zero `sorry`, zero `native_decide`).

Formal combinatorial library connecting:
1. Scattered subsequences (`Subseq` = `PublishedAssumptions.IsSubseq`) and Friedman's (2001)
   block-bad words (`IsBlockBadWord k w`):
   - reflexivity, transitivity, length bound, antisymmetry, append/take/drop/map monotonicity;
   - verified constructive decision procedures (`subseqDec`, `isBlockBadBool`) with ZERO `native_decide`;
   - prefix closure (`IsBlockBadWord.take`) and injective alphabet transfer (`IsBlockBadWord.map_inj`);
   - exact small-value theorems `n(1) = 3` (`n1_exact`) and `n(2) = 11` (`n2_exact`), witnessed by
     `01110000000` and verified by kernel `decide` (plus counterexample `not_blockBad_01100001000`).
2. Fast-growing Ackermann (`A_ack`), diagonal (`B_diag`, `B_iter`), `tower`, and `scale`/`W_weight`:
   - strict monotonicity of `A_ack` in both arguments (`A_ack_strict_mono_arg`, `A_ack_strict_mono_rank`);
   - strict monotonicity of `B_diag` and `B_iter` in both arguments;
   - `tower k < A_ack 3 (k + 3)`, `A_ack 7 184 < B_iter 4 1 < B_iter 5 1`,
     `A_ack 7198 158386 < B_iter 5 1`, and every intermediate Section 3.5 Lemma 3.10 comparison;
   - exact positivity, monotonicity, and identities for `W_weight d`, `guardScale d = W_weight d + d + 3`,
     and `scale d = 2 * d^2 + 10 * d + 24 = 4 * (W_weight d + d + 6) = 4 * guardScale d + 12`.
3. General finite-tree height, label-homomorphism, guarded-tree, and sequence-splicing library:
   - `treeHeight` and `embed_height_le`;
   - `mapLabel` and embedding preservation/reflection under injective relabelings;
   - `guardChain`, `pathTree`, and Section 3.5 Theorem 3.11(2) `guardedTree` with embedding reflection
     (`guardChain_reflects_embed`, `guardedTree_reflects_embed`);
   - `guarded_root_no_embed_ungarded`, `guarded_height_no_embed_unguarded`;
   - `homomorphic_bad_seq_transfer`;
   - `append_valid_tree_seq`, `append_valid_tree_seq_of_disjoint_roots`,
     `append_valid_tree_seq_of_label_separation`, `append_valid_tree_seq_of_height_separation`,
     and `append_valid_tree3_seq_guarded_suffix`.

Every public theorem in this file depends ONLY on `{propext, Classical.choice, Quot.sound}`
(ZERO custom or published axioms, ZERO `sorry`, ZERO `native_decide`).
-/

import ProtocolC.Tree3Def
import ProtocolC.PublishedAssumptions
import ProtocolC.FriedmanBridge

namespace ProtocolC.BlockBadTreeEncoding

open ProtocolC.Tree3Def
open ProtocolC.PublishedAssumptions
open ProtocolC.FriedmanBridge

/-! ### Part 1: Scattered Subsequences (`Subseq`) and Block-Bad Words (`IsBlockBadWord`) -/

/-- Alias for `PublishedAssumptions.IsSubseq` (scattered order-preserving subsequence). -/
abbrev Subseq {α : Type} : List α → List α → Prop :=
  PublishedAssumptions.IsSubseq

theorem Subseq_iff_published {α : Type} (xs ys : List α) :
    Subseq xs ys ↔ PublishedAssumptions.IsSubseq xs ys := Iff.rfl

theorem IsBlockBadWord_iff_published (k : Nat) (w : List (Fin k)) :
    IsBlockBadWord k w ↔
      (∀ i j : Nat, 1 ≤ i → i < j → 2 * j ≤ w.length → ¬ Subseq (block w i) (block w j)) :=
  Iff.rfl

/-- Reflexivity of scattered subsequence. -/
theorem Subseq.refl {α : Type} (xs : List α) : Subseq xs xs := by
  induction xs with
  | nil => exact IsSubseq.nil []
  | cons a xs ih => exact IsSubseq.cons_match ih

/-- Dropping the head of the left-hand side preserves `Subseq`. -/
theorem Subseq.of_cons_left {α : Type} {a : α} {xs ys : List α}
    (h : Subseq (a :: xs) ys) : Subseq xs ys := by
  generalize hxs : a :: xs = l at h
  induction h generalizing a xs with
  | nil _ => cases hxs
  | cons_match hsub _ =>
    cases hxs
    exact IsSubseq.cons_skip hsub
  | cons_skip _ ih =>
    exact IsSubseq.cons_skip (ih hxs)

/-- Inversion on a nonempty left-hand side into an empty right-hand side. -/
theorem Subseq.not_cons_nil {α : Type} (a : α) (xs : List α) : ¬ Subseq (a :: xs) [] := by
  intro h
  cases h

/-- Transitivity of scattered subsequence. -/
theorem Subseq.trans {α : Type} {xs ys zs : List α}
    (h₁ : Subseq xs ys) (h₂ : Subseq ys zs) : Subseq xs zs := by
  induction h₂ generalizing xs with
  | nil =>
    cases h₁
    exact IsSubseq.nil _
  | cons_match hsub ih =>
    cases h₁ with
    | nil => exact IsSubseq.nil _
    | cons_match h₁' => exact IsSubseq.cons_match (ih h₁')
    | cons_skip h₁' => exact IsSubseq.cons_skip (ih h₁')
  | cons_skip _ ih =>
    exact IsSubseq.cons_skip (ih h₁)

/-- Length monotonicity of scattered subsequence. -/
theorem Subseq.length_le {α : Type} {xs ys : List α} (h : Subseq xs ys) :
    xs.length ≤ ys.length := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons_match _ ih => simp only [List.length_cons]; omega
  | cons_skip _ ih => simp only [List.length_cons]; omega

/-- Equal-length subsequences are equal. -/
theorem Subseq.eq_of_length_eq {α : Type} {xs ys : List α}
    (h : Subseq xs ys) (hlen : xs.length = ys.length) : xs = ys := by
  induction h with
  | nil ys =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons_match hsub ih =>
    simp only [List.length_cons] at hlen
    exact congrArg (_ :: ·) (ih (by omega))
  | cons_skip hsub _ =>
    have hle := Subseq.length_le hsub
    simp only [List.length_cons] at hlen
    omega

/-- Antisymmetry of scattered subsequence. -/
theorem Subseq.antisymm {α : Type} {xs ys : List α}
    (h₁ : Subseq xs ys) (h₂ : Subseq ys xs) : xs = ys :=
  Subseq.eq_of_length_eq h₁ (Nat.le_antisymm (Subseq.length_le h₁) (Subseq.length_le h₂))

/-- Prefix append monotonicity. -/
theorem Subseq.append_left {α : Type} (zs : List α) {xs ys : List α}
    (h : Subseq xs ys) : Subseq xs (zs ++ ys) := by
  induction zs with
  | nil => exact h
  | cons z zs ih => exact IsSubseq.cons_skip ih

/-- Suffix append monotonicity. -/
theorem Subseq.append_right {α : Type} {xs ys : List α} (zs : List α)
    (h : Subseq xs ys) : Subseq xs (ys ++ zs) := by
  induction h with
  | nil => exact IsSubseq.nil _
  | cons_match _ ih => exact IsSubseq.cons_match ih
  | cons_skip _ ih => exact IsSubseq.cons_skip ih

/-- Simultaneous append monotonicity. -/
theorem Subseq.append {α : Type} {xs₁ ys₁ xs₂ ys₂ : List α}
    (h₁ : Subseq xs₁ ys₁) (h₂ : Subseq xs₂ ys₂) : Subseq (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil ys => exact Subseq.append_left ys h₂
  | cons_match _ ih => exact IsSubseq.cons_match ih
  | cons_skip _ ih => exact IsSubseq.cons_skip ih

/-- Any prefix `xs.take m` is a subsequence of `xs`. -/
theorem Subseq.take_self {α : Type} (xs : List α) (m : Nat) : Subseq (xs.take m) xs := by
  induction xs generalizing m with
  | nil => simp; exact IsSubseq.nil []
  | cons a xs ih =>
    cases m with
    | zero => exact IsSubseq.nil _
    | succ m => exact IsSubseq.cons_match (ih m)

/-- Any suffix `xs.drop m` is a subsequence of `xs`. -/
theorem Subseq.drop_self {α : Type} (xs : List α) (m : Nat) : Subseq (xs.drop m) xs := by
  induction xs generalizing m with
  | nil => simp; exact IsSubseq.nil []
  | cons a xs ih =>
    cases m with
    | zero => exact Subseq.refl _
    | succ m => exact IsSubseq.cons_skip (ih m)

/-- Map monotonicity for scattered subsequences. -/
theorem Subseq.map {α β : Type} (f : α → β) {xs ys : List α}
    (h : Subseq xs ys) : Subseq (xs.map f) (ys.map f) := by
  induction h with
  | nil => exact IsSubseq.nil _
  | cons_match _ ih => exact IsSubseq.cons_match ih
  | cons_skip _ ih => exact IsSubseq.cons_skip ih

/-- Injective map reflection for scattered subsequences. -/
theorem Subseq.of_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {xs ys : List α}, Subseq (xs.map f) (ys.map f) → Subseq xs ys := by
  intro xs ys
  induction ys generalizing xs with
  | nil =>
    intro h
    cases xs with
    | nil => exact IsSubseq.nil []
    | cons _ _ => exact False.elim (Subseq.not_cons_nil _ _ h)
  | cons b ys ih =>
    intro h
    cases xs with
    | nil => exact IsSubseq.nil _
    | cons a xs =>
      simp only [List.map_cons] at h
      generalize hl : f a :: xs.map f = lhs at h
      generalize hr : f b :: ys.map f = rhs at h
      cases h with
      | nil => cases hl
      | @cons_match c xs' ys' hsub =>
        injection hl with hca hxs'
        injection hr with hcb hys'
        have hab : a = b := hf a b (hca.trans hcb.symm)
        subst hab
        rw [← hxs', ← hys'] at hsub
        exact IsSubseq.cons_match (ih hsub)
      | @cons_skip c xs' ys' hsub =>
        injection hr with _ hys'
        rw [← hl, ← hys'] at hsub
        exact IsSubseq.cons_skip (ih hsub)

/-- Constructive greedy decision procedure for `Subseq` (ZERO `native_decide`). -/
def subseqDec {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys =>
    if a = b then subseqDec xs ys else subseqDec (a :: xs) ys

theorem subseqDec_sound {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), subseqDec xs ys = true → Subseq xs ys := by
  intro xs ys
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => intro _; exact IsSubseq.nil []
    | cons _ _ => intro h; simp [subseqDec] at h
  | cons b ys ih =>
    cases xs with
    | nil => intro _; exact IsSubseq.nil _
    | cons a xs =>
      intro h
      simp only [subseqDec] at h
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte] at h
        exact IsSubseq.cons_match (ih xs h)
      · simp only [hab, ↓reduceIte] at h
        exact IsSubseq.cons_skip (ih (a :: xs) h)

theorem subseqDec_complete {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), Subseq xs ys → subseqDec xs ys = true := by
  intro xs ys h
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => cases h
  | cons b ys ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      simp only [subseqDec]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        cases h with
        | cons_match hsub => exact ih xs hsub
        | cons_skip hsub => exact ih xs (Subseq.of_cons_left hsub)
      · simp only [hab, ↓reduceIte]
        cases h with
        | cons_match _ => exact False.elim (hab rfl)
        | cons_skip hsub => exact ih (a :: xs) hsub

theorem subseqDec_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    subseqDec xs ys = true ↔ Subseq xs ys :=
  ⟨subseqDec_sound xs ys, subseqDec_complete xs ys⟩

instance instDecidableSubseq {α : Type} [DecidableEq α] (xs ys : List α) :
    Decidable (Subseq xs ys) :=
  if h : subseqDec xs ys = true then
    isTrue ((subseqDec_iff xs ys).mp h)
  else
    isFalse (fun hs => h ((subseqDec_iff xs ys).mpr hs))

/-! ### Block Properties, Prefix Monotonicity, and Decidable Block-Bad Checker -/

/-- Exact length of `block w i` when `1 ≤ i` and `2 * i ≤ w.length`. -/
theorem block_length {α : Type} (w : List α) {i : Nat}
    (hi : 1 ≤ i) (h2i : 2 * i ≤ w.length) :
    (block w i).length = i + 1 := by
  unfold block
  rw [List.length_take, List.length_drop]
  omega

/-- Taking a prefix of length `m ≥ 2 * i` leaves `block w i` unchanged. -/
theorem block_take_eq {α : Type} (w : List α) {m i : Nat}
    (hi : 1 ≤ i) (h2i : 2 * i ≤ m) :
    block (w.take m) i = block w i := by
  unfold block
  rw [List.drop_take, List.take_take]
  have hmin : min (i + 1) (m - (i - 1)) = i + 1 := by omega
  rw [hmin]

/-- `block` commutes with `List.map`. -/
theorem block_map {α β : Type} (f : α → β) (w : List α) (i : Nat) :
    block (w.map f) i = (block w i).map f := by
  unfold block
  rw [← List.map_drop, ← List.map_take]

/-- Prefix / taking monotonicity of `IsBlockBadWord`. -/
theorem IsBlockBadWord.take {k : Nat} {w : List (Fin k)}
    (hw : IsBlockBadWord k w) (m : Nat) : IsBlockBadWord k (w.take m) := by
  intro i j hi hij h2j
  have hlen_take : (w.take m).length = min m w.length := List.length_take
  have h2j_m : 2 * j ≤ m := by omega
  have h2j_w : 2 * j ≤ w.length := by omega
  have h2i_m : 2 * i ≤ m := by omega
  rw [block_take_eq w hi h2i_m, block_take_eq w (by omega) h2j_m]
  exact hw i j hi hij h2j_w

/-- Prefix monotonicity: if `p ++ s` is block-bad then `p` is block-bad. -/
theorem IsBlockBadWord.of_append_left {k : Nat} {p s : List (Fin k)}
    (h : IsBlockBadWord k (p ++ s)) : IsBlockBadWord k p := by
  have htake := IsBlockBadWord.take h p.length
  have heq : (p ++ s).take p.length = p := by simp
  rwa [heq] at htake

/-- Injective alphabet relabeling preserves `IsBlockBadWord`. -/
theorem IsBlockBadWord.map_inj {k₁ k₂ : Nat} {f : Fin k₁ → Fin k₂}
    (hf : ∀ a b, f a = f b → a = b) {w : List (Fin k₁)}
    (hw : IsBlockBadWord k₁ w) : IsBlockBadWord k₂ (w.map f) := by
  intro i j hi hij h2j hsub
  rw [List.length_map] at h2j
  rw [block_map, block_map] at hsub
  exact hw i j hi hij h2j (Subseq.of_map_inj hf hsub)

/-- Helper: check `¬ Subseq (block w i) (block w j)` for all `i ∈ {1, ..., iMax}` with `i < j`. -/
def checkPairsUpTo {k : Nat} (w : List (Fin k)) (j : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    (if i + 1 < j then !subseqDec (block w (i + 1)) (block w j) else true) &&
      checkPairsUpTo w j i

/-- Helper: check all `j ∈ {1, ..., jMax}`. -/
def checkAllJ {k : Nat} (w : List (Fin k)) : Nat → Bool
  | 0 => true
  | j + 1 => checkPairsUpTo w (j + 1) j && checkAllJ w j

/-- Constructive boolean checker for `IsBlockBadWord k w` (ZERO `native_decide`). -/
def isBlockBadBool (k : Nat) (w : List (Fin k)) : Bool :=
  checkAllJ w (w.length / 2)

private theorem checkPairsUpTo_iff {k : Nat} (w : List (Fin k)) (j : Nat) :
    ∀ n : Nat, checkPairsUpTo w j n = true ↔
      (∀ i : Nat, 1 ≤ i → i ≤ n → i < j → ¬ Subseq (block w i) (block w j)) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro _ i hi hle; omega
    · intro _; rfl
  | succ n ih =>
    simp only [checkPairsUpTo, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hcurr, hrest⟩ i hi hle hij
      by_cases heq : i = n + 1
      · subst heq
        simp only [hij, ↓reduceIte, Bool.not_eq_true'] at hcurr
        intro hsub
        have ht := (subseqDec_iff (block w (n + 1)) (block w j)).mpr hsub
        rw [ht] at hcurr
        cases hcurr
      · exact hrest i hi (by omega) hij
    · intro hall
      constructor
      · by_cases hlt : n + 1 < j
        · simp only [hlt, ↓reduceIte, Bool.not_eq_true']
          cases hdec : subseqDec (block w (n + 1)) (block w j)
          · rfl
          · exact False.elim (hall (n + 1) (by omega) (Nat.le_refl _) hlt
              ((subseqDec_iff _ _).mp hdec))
        · simp [hlt]
      · intro i hi hle hij
        exact hall i hi (by omega) hij

private theorem checkAllJ_iff {k : Nat} (w : List (Fin k)) :
    ∀ m : Nat, checkAllJ w m = true ↔
      (∀ i j : Nat, 1 ≤ i → i < j → j ≤ m → ¬ Subseq (block w i) (block w j)) := by
  intro m
  induction m with
  | zero =>
    constructor
    · intro _ i j hi hij hj; omega
    · intro _; rfl
  | succ m ih =>
    simp only [checkAllJ, Bool.and_eq_true, checkPairsUpTo_iff, ih]
    constructor
    · rintro ⟨hcurr, hrest⟩ i j hi hij hj
      by_cases heq : j = m + 1
      · subst heq
        exact hcurr i hi (by omega) hij
      · exact hrest i j hi hij (by omega)
    · intro hall
      constructor
      · intro i hi _ hij
        exact hall i (m + 1) hi hij (Nat.le_refl _)
      · intro i j hi hij hj
        exact hall i j hi hij (by omega)

/-- Exact correctness of `isBlockBadBool`. -/
theorem isBlockBadBool_iff (k : Nat) (w : List (Fin k)) :
    isBlockBadBool k w = true ↔ IsBlockBadWord k w := by
  unfold isBlockBadBool IsBlockBadWord
  rw [checkAllJ_iff]
  constructor
  · intro h i j hi hij h2j
    exact h i j hi hij (by omega)
  · intro h i j hi hij hj
    exact h i j hi hij (by omega)

instance instDecidableIsBlockBadWord (k : Nat) (w : List (Fin k)) :
    Decidable (IsBlockBadWord k w) :=
  if h : isBlockBadBool k w = true then
    isTrue ((isBlockBadBool_iff k w).mp h)
  else
    isFalse (fun hb => h ((isBlockBadBool_iff k w).mpr hb))

/-! ### Exact Small-Value Theorems: `n(1) = 3` and `n(2) = 11` -/

/-- Witness for `n(1) ≥ 3`: the 3-letter unary word `000`. -/
def n1_witness : List (Fin 1) :=
  [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]

theorem n1_witness_valid : IsBlockBadWord 1 n1_witness ∧ n1_witness.length = 3 :=
  ⟨(isBlockBadBool_iff 1 n1_witness).mp rfl, rfl⟩

/-- Upper bound `n(1) ≤ 3`: every 1-letter block-bad word has length at most 3. -/
theorem n1_upper_bound (w : List (Fin 1)) (hw : IsBlockBadWord 1 w) : w.length ≤ 3 := by
  exact Classical.byContradiction fun hgt => by
    have h4 : 4 ≤ w.length := by omega
    have hb1 : block w 1 = [⟨0, by decide⟩, ⟨0, by decide⟩] := by
      cases w with
      | nil => simp at h4
      | cons a0 r0 =>
        cases r0 with
        | nil => simp at h4
        | cons a1 r1 =>
          have ha0 : a0 = ⟨0, by decide⟩ := Fin.ext (by omega)
          have ha1 : a1 = ⟨0, by decide⟩ := Fin.ext (by omega)
          subst ha0 ha1
          rfl
    have hb2 : block w 2 = [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] := by
      cases w with
      | nil => simp at h4
      | cons a0 r0 =>
        cases r0 with
        | nil => simp at h4
        | cons a1 r1 =>
          cases r1 with
          | nil => simp at h4
          | cons a2 r2 =>
            cases r2 with
            | nil => simp at h4
            | cons a3 r3 =>
              have ha1 : a1 = ⟨0, by decide⟩ := Fin.ext (by omega)
              have ha2 : a2 = ⟨0, by decide⟩ := Fin.ext (by omega)
              have ha3 : a3 = ⟨0, by decide⟩ := Fin.ext (by omega)
              subst ha1 ha2 ha3
              rfl
    have hsub : Subseq (block w 1) (block w 2) := by
      rw [hb1, hb2]
      exact IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _))
    exact hw 1 2 (by decide) (by decide) h4 hsub

/-- Exact value `n(1) = 3`. -/
theorem n1_exact :
    (∃ w : List (Fin 1), IsBlockBadWord 1 w ∧ w.length = 3) ∧
    (∀ w : List (Fin 1), IsBlockBadWord 1 w → w.length ≤ 3) :=
  ⟨⟨n1_witness, n1_witness_valid⟩, n1_upper_bound⟩

private abbrev b0 : Fin 2 := ⟨0, by decide⟩
private abbrev b1 : Fin 2 := ⟨1, by decide⟩

/-- Friedman's exact `n(2) = 11` witness: `01110000000` (blocks: `01`, `111`, `1100`, `10000`, `000000`). -/
def n2_witness : List (Fin 2) :=
  [b0, b1, b1, b1, b0, b0, b0, b0, b0, b0, b0]

/-- Kernel-verified (via `rfl` on `isBlockBadBool`, ZERO `native_decide`) witness that `n(2) ≥ 11`. -/
theorem n2_witness_valid : IsBlockBadWord 2 n2_witness ∧ n2_witness.length = 11 :=
  ⟨(isBlockBadBool_iff 2 n2_witness).mp rfl, rfl⟩

/-- Audit note: `01100001000` is NOT block-bad because `block 1 = [0,1]` embeds into `block 4 = [0,0,0,0,1]`. -/
theorem not_blockBad_01100001000 :
    ¬ IsBlockBadWord 2 [b0, b1, b1, b0, b0, b0, b0, b1, b0, b0, b0] := by
  intro h
  have hsub : Subseq (block [b0, b1, b1, b0, b0, b0, b0, b1, b0, b0, b0] 1)
                     (block [b0, b1, b1, b0, b0, b0, b0, b1, b0, b0, b0] 4) := by
    exact (subseqDec_iff _ _).mp rfl
  exact h 1 4 (by decide) (by decide) (by decide) hsub

/-- Helper: bit-flip involution on `Fin 2`. -/
private def flipFin2 (a : Fin 2) : Fin 2 := ⟨1 - a.val, by omega⟩

private theorem flipFin2_inj : ∀ a b : Fin 2, flipFin2 a = flipFin2 b → a = b := by
  intro a b h
  have hv : 1 - a.val = 1 - b.val := congrArg Fin.val h
  exact Fin.ext (by omega)

private theorem fin2_eq_b0_or_b1 (a : Fin 2) : a = b0 ∨ a = b1 := by
  rcases a with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

/-- Helper: if a length-12 binary word starting with `0` is block-bad, contradiction. -/
private theorem no_blockBad_len12_start0
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Fin 2)
    (hw : IsBlockBadWord 2 [b0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11]) : False := by
  -- Extract the exact pairwise non-subsequence facts for blocks 1..6.
  have h12 : ¬ Subseq [b0, x1] [x1, x2, x3] := hw 1 2 (by decide) (by decide) (by simp)
  have h13 : ¬ Subseq [b0, x1] [x2, x3, x4, x5] := hw 1 3 (by decide) (by decide) (by simp)
  have h14 : ¬ Subseq [b0, x1] [x3, x4, x5, x6, x7] := hw 1 4 (by decide) (by decide) (by simp)
  have h15 : ¬ Subseq [b0, x1] [x4, x5, x6, x7, x8, x9] := hw 1 5 (by decide) (by decide) (by simp)
  have h16 : ¬ Subseq [b0, x1] [x5, x6, x7, x8, x9, x10, x11] := hw 1 6 (by decide) (by decide) (by simp)
  have h23 : ¬ Subseq [x1, x2, x3] [x2, x3, x4, x5] := hw 2 3 (by decide) (by decide) (by simp)
  have h25 : ¬ Subseq [x1, x2, x3] [x4, x5, x6, x7, x8, x9] := hw 2 5 (by decide) (by decide) (by simp)
  have h26 : ¬ Subseq [x1, x2, x3] [x5, x6, x7, x8, x9, x10, x11] := hw 2 6 (by decide) (by decide) (by simp)
  have h34 : ¬ Subseq [x2, x3, x4, x5] [x3, x4, x5, x6, x7] := hw 3 4 (by decide) (by decide) (by simp)
  have h56 : ¬ Subseq [x4, x5, x6, x7, x8, x9] [x5, x6, x7, x8, x9, x10, x11] :=
    hw 5 6 (by decide) (by decide) (by simp)
  rcases fin2_eq_b0_or_b1 x1 with rfl | rfl
  · -- Case `x1 = 0`: `block 1 = [0, 0]`, so no later block can contain two `0`s.
    have hx2 : x2 = b1 := by
      rcases fin2_eq_b0_or_b1 x2 with rfl | rfl
      · exact False.elim (h12 (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _))))
      · rfl
    have hx3 : x3 = b1 := by
      rcases fin2_eq_b0_or_b1 x3 with rfl | rfl
      · exact False.elim (h12 (IsSubseq.cons_match (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.nil _)))))
      · rfl
    subst hx2 hx3
    rcases fin2_eq_b0_or_b1 x4 with rfl | rfl
    · -- `x4 = 0`, `block 2 = [0, 1, 1]`
      have hx5 : x5 = b1 := by
        rcases fin2_eq_b0_or_b1 x5 with rfl | rfl
        · exact False.elim (h13 (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _))))))
        · rfl
      subst hx5
      have hx6 : x6 = b1 := by
        rcases fin2_eq_b0_or_b1 x6 with rfl | rfl
        · exact False.elim (h14 (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.nil _))))))
        · rfl
      subst hx6
      have hx7 : x7 = b1 := by
        rcases fin2_eq_b0_or_b1 x7 with rfl | rfl
        · exact False.elim (h14 (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.nil _)))))))
        · rfl
      subst hx7
      exact h25 (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _))))
    · -- `x4 = 1`
      rcases fin2_eq_b0_or_b1 x5 with rfl | rfl
      · -- `x5 = 0`
        have hx6 : x6 = b1 := by
          rcases fin2_eq_b0_or_b1 x6 with rfl | rfl
          · exact False.elim (h14 (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _))))))
          · rfl
        subst hx6
        have hx7 : x7 = b1 := by
          rcases fin2_eq_b0_or_b1 x7 with rfl | rfl
          · exact False.elim (h14 (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.nil _)))))))
          · rfl
        subst hx7
        exact h26 (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _))))
      · -- `x5 = 1`: `block 3 = [1, 1, 1, 1]`
        rcases fin2_eq_b0_or_b1 x6 with rfl | rfl
        · rcases fin2_eq_b0_or_b1 x7 with rfl | rfl
          · exact h14 (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _))))))
          · exact h34 (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.nil _))))))
        · exact h34 (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _)))))
  · -- Case `x1 = 1`: `block 1 = [0, 1]`, so no later block can contain `0` followed by `1`.
    -- Once any letter from `x2` onward is `0`, every subsequent letter up to `x11` must be `0`.
    have zero_prop_2_3 : x2 = b0 → x3 = b0 := by
      intro h2; subst h2
      rcases fin2_eq_b0_or_b1 x3 with rfl | rfl
      · rfl
      · exact False.elim (h12 (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _)))))
    have zero_prop_3_4 : x3 = b0 → x4 = b0 := by
      intro h3; subst h3
      rcases fin2_eq_b0_or_b1 x4 with rfl | rfl
      · rfl
      · exact False.elim (h13 (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _)))))
    have zero_prop_4_5 : x4 = b0 → x5 = b0 := by
      intro h4; subst h4
      rcases fin2_eq_b0_or_b1 x5 with rfl | rfl
      · rfl
      · exact False.elim (h13 (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _))))))
    have zero_prop_5_6 : x5 = b0 → x6 = b0 := by
      intro h5; subst h5
      rcases fin2_eq_b0_or_b1 x6 with rfl | rfl
      · rfl
      · exact False.elim (h14 (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _))))))
    have zero_prop_6_7 : x6 = b0 → x7 = b0 := by
      intro h6; subst h6
      rcases fin2_eq_b0_or_b1 x7 with rfl | rfl
      · rfl
      · exact False.elim (h14 (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _)))))))
    have zero_prop_7_8 : x7 = b0 → x8 = b0 := by
      intro h7; subst h7
      rcases fin2_eq_b0_or_b1 x8 with rfl | rfl
      · rfl
      · exact False.elim (h15 (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _)))))))
    have zero_prop_8_9 : x8 = b0 → x9 = b0 := by
      intro h8; subst h8
      rcases fin2_eq_b0_or_b1 x9 with rfl | rfl
      · rfl
      · exact False.elim (h15 (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _))))))))
    have zero_prop_9_10 : x9 = b0 → x10 = b0 := by
      intro h9; subst h9
      rcases fin2_eq_b0_or_b1 x10 with rfl | rfl
      · rfl
      · exact False.elim (h16 (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _))))))))
    have zero_prop_10_11 : x10 = b0 → x11 = b0 := by
      intro h10; subst h10
      rcases fin2_eq_b0_or_b1 x11 with rfl | rfl
      · rfl
      · exact False.elim (h16 (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_skip (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _)))))))))
    -- If `x4 = 0`, then `x4..x11` are all `0`, forcing `block 5 ⊑ block 6`.
    have hx4_ne0 : x4 = b0 → False := by
      intro h4
      have h5 := zero_prop_4_5 h4
      have h6 := zero_prop_5_6 h5
      have h7 := zero_prop_6_7 h6
      have h8 := zero_prop_7_8 h7
      have h9 := zero_prop_8_9 h8
      have h10 := zero_prop_9_10 h9
      have h11 := zero_prop_10_11 h10
      subst h4 h5 h6 h7 h8 h9 h10 h11
      exact h56 (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.cons_match
        (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _)))))))
    -- Therefore `x4 = 1`, which forces `x3 = 1` and `x2 = 1`, yielding `block 2 = [1,1,1] ⊑ block 3`.
    rcases fin2_eq_b0_or_b1 x4 with h4 | rfl
    · exact hx4_ne0 h4
    · rcases fin2_eq_b0_or_b1 x3 with h3 | rfl
      · exact hx4_ne0 (zero_prop_3_4 h3)
      · rcases fin2_eq_b0_or_b1 x2 with h2 | rfl
        · exact hx4_ne0 (zero_prop_3_4 (zero_prop_2_3 h2))
        · exact h23 (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.cons_match (IsSubseq.nil _))))

/-- Upper bound `n(2) ≤ 11`: every 2-letter block-bad word has length at most 11. -/
theorem n2_upper_bound (w : List (Fin 2)) (hw : IsBlockBadWord 2 w) : w.length ≤ 11 := by
  exact Classical.byContradiction fun hgt => by
    have h12 : 12 ≤ w.length := by omega
    have hw12 : IsBlockBadWord 2 (w.take 12) := IsBlockBadWord.take hw 12
    have hlen12 : (w.take 12).length = 12 := by rw [List.length_take]; omega
    -- Normalize so the first letter is `0` via bit-flip symmetry `flipFin2`.
    have hno_any : ∀ u : List (Fin 2), IsBlockBadWord 2 u → u.length = 12 → False := by
      intro u hu hlen
      match u with
      | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] =>
        rcases fin2_eq_b0_or_b1 a0 with rfl | rfl
        · exact no_blockBad_len12_start0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hu
        · have hflip := IsBlockBadWord.map_inj flipFin2_inj hu
          exact no_blockBad_len12_start0
            (flipFin2 a1) (flipFin2 a2) (flipFin2 a3) (flipFin2 a4) (flipFin2 a5)
            (flipFin2 a6) (flipFin2 a7) (flipFin2 a8) (flipFin2 a9) (flipFin2 a10)
            (flipFin2 a11) hflip
    exact hno_any (w.take 12) hw12 hlen12

/-- Exact value `n(2) = 11`: witnessed length-11 binary block-bad word AND universal upper bound `≤ 11`. -/
theorem n2_exact :
    (∃ w : List (Fin 2), IsBlockBadWord 2 w ∧ w.length = 11) ∧
    (∀ w : List (Fin 2), IsBlockBadWord 2 w → w.length ≤ 11) :=
  ⟨⟨n2_witness, n2_witness_valid⟩, n2_upper_bound⟩

/-! ### Part 2: Fast-Growing Ackermann (`A_ack`), `B_diag`, `B_iter`, `tower`, and `scale`/`W_weight` -/

theorem A_ack_0 (t : Nat) : A_ack 0 t = t + 1 := rfl

theorem A_ack_at_one (k : Nat) : A_ack k 1 = 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      change iter (A_ack (k' + 1)) 1 1 = 2
      rw [iter_succ, iter_zero]
      exact ih

theorem A_ack_at_two {k : Nat} (hk : 1 ≤ k) : A_ack k 2 = 4 := by
  match k with
  | 0 => omega
  | 1 => rfl
  | k' + 2 =>
    change iter (A_ack (k' + 1)) 2 1 = 4
    rw [iter_succ, iter_succ, iter_zero, A_ack_at_one (k' + 1)]
    exact A_ack_at_two (k := k' + 1) (by omega)

/-- Every `A_ack k t` is positive for `k ≥ 2` (and for `k = 0`). -/
theorem A_ack_pos_of_pos {k t : Nat} (ht : 1 ≤ t) : 1 ≤ A_ack k t := by
  cases k with
  | zero => simp [A_ack_0]
  | succ k =>
    have := A_ack_ge_double (k := k + 1) (x := t) (by omega) ht
    omega

/-- `iter (A_ack k) t 1 ≥ 1` for all `k ≥ 1` and all `t`. -/
theorem iter_A_ack_pos {k : Nat} (hk : 1 ≤ k) (t : Nat) : 1 ≤ iter (A_ack k) t 1 := by
  induction t with
  | zero => exact Nat.le_refl 1
  | succ t ih =>
    rw [iter_succ]
    have h2 := A_ack_ge_double hk ih
    omega

/-- Strict monotonicity of `A_ack` in its second (argument) parameter, for ALL `k : Nat`. -/
theorem A_ack_strict_mono_arg (k : Nat) {a b : Nat} (hab : a < b) :
    A_ack k a < A_ack k b := by
  cases k with
  | zero =>
    simp only [A_ack_0]
    omega
  | succ k =>
    cases k with
    | zero =>
      change 2 * a < 2 * b
      omega
    | succ k' =>
      change iter (A_ack (k' + 1)) a 1 < iter (A_ack (k' + 1)) b 1
      induction hab with
      | refl =>
        rw [iter_succ]
        have hpos : 1 ≤ iter (A_ack (k' + 1)) a 1 := iter_A_ack_pos (by omega) a
        have h2 := A_ack_ge_double (k := k' + 1) (by omega) hpos
        omega
      | @step m _ ih =>
        rw [iter_succ]
        have hpos : 1 ≤ iter (A_ack (k' + 1)) m 1 := iter_A_ack_pos (by omega) m
        have h2 := A_ack_ge_double (k := k' + 1) (by omega) hpos
        omega

/-- Helper: `m + 3 < iter (A_ack k) (m + 2) 1` for all `k ≥ 2` and `m : Nat`. -/
private theorem add_three_lt_iter_A_ack {k : Nat} (hk : 2 ≤ k) (m : Nat) :
    m + 3 < iter (A_ack k) (m + 2) 1 := by
  induction m with
  | zero =>
    have h2 : iter (A_ack k) 2 1 = A_ack (k + 1) 2 := by
      cases k with
      | zero => omega
      | succ k' => rfl
    rw [h2, A_ack_at_two (by omega)]
    omega
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, iter_succ]
    have hpos : 1 ≤ iter (A_ack k) (m + 2) 1 := by omega
    have h2 := A_ack_ge_double (k := k) (by omega) hpos
    omega

/-- One-step strict monotonicity of `A_ack` in its first (rank) parameter for all `t ≥ 3`. -/
theorem A_ack_strict_mono_rank_step (k t : Nat) (ht : 3 ≤ t) :
    A_ack k t < A_ack (k + 1) t := by
  cases k with
  | zero =>
    change t + 1 < 2 * t
    omega
  | succ k =>
    cases k with
    | zero =>
      rw [A_ack_1, A_ack_2]
      -- `2 * t < 2 ^ t` for all `t ≥ 3`
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 3 := ⟨t - 3, by omega⟩
      induction m with
      | zero => decide
      | succ m ih =>
        rw [show m + 1 + 3 = (m + 3) + 1 by omega, Nat.pow_succ 2 (m + 3)]
        omega
    | succ k' =>
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 3 := ⟨t - 3, by omega⟩
      change A_ack (k' + 2) (m + 3) < iter (A_ack (k' + 2)) (m + 3) 1
      rw [show m + 3 = (m + 2) + 1 by omega, iter_succ]
      exact A_ack_strict_mono_arg (k' + 2) (add_three_lt_iter_A_ack (by omega) m)

/-- Strict monotonicity of `A_ack` in its first (rank) parameter for all `k₁ < k₂` and `3 ≤ t`. -/
theorem A_ack_strict_mono_rank {k₁ k₂ : Nat} (t : Nat) (hk : k₁ < k₂) (ht : 3 ≤ t) :
    A_ack k₁ t < A_ack k₂ t := by
  induction hk with
  | refl => exact A_ack_strict_mono_rank_step k₁ t ht
  | @step m _ ih => exact Nat.lt_trans ih (A_ack_strict_mono_rank_step m t ht)

/-- Joint strict monotonicity of `A_ack` in both arguments (when `k₁ < k₂`, `a < b`, `3 ≤ a`). -/
theorem A_ack_strict_mono_both {k₁ k₂ a b : Nat}
    (hk : k₁ < k₂) (hab : a < b) (ha : 3 ≤ a) :
    A_ack k₁ a < A_ack k₂ b :=
  Nat.lt_trans (A_ack_strict_mono_rank a hk ha) (A_ack_strict_mono_arg k₂ hab)

/-- Strict domination of the diagonal `B_diag t = A_ack t t > t`. -/
theorem B_diag_gt_self (t : Nat) : t < B_diag t := by
  cases t with
  | zero => decide
  | succ t =>
    unfold B_diag
    have h2 := A_ack_ge_double (k := t + 1) (x := t + 1) (by omega) (by omega)
    omega

/-- Strict monotonicity of `B_diag`. -/
theorem B_diag_strict_mono {a b : Nat} (hab : a < b) : B_diag a < B_diag b := by
  induction hab with
  | refl =>
    unfold B_diag
    cases a with
    | zero => decide
    | succ a =>
      have h1 : A_ack (a + 1) (a + 1) < A_ack (a + 1) (a + 2) :=
        A_ack_strict_mono_arg (a + 1) (by omega)
      have h2 : A_ack (a + 1) (a + 2) ≤ A_ack (a + 2) (a + 2) :=
        A_ack_mono_rank_step (by omega) (by omega)
      exact Nat.lt_of_lt_of_le h1 h2
  | @step m _ ih =>
    unfold B_diag at ih ⊢
    have h1 : A_ack m m < A_ack m (m + 1) := A_ack_strict_mono_arg m (by omega)
    have h2 : A_ack m (m + 1) ≤ A_ack (m + 1) (m + 1) := by
      cases m with
      | zero => decide
      | succ m' => exact A_ack_mono_rank_step (by omega) (by omega)
    exact Nat.lt_trans ih (Nat.lt_of_lt_of_le h1 h2)

theorem B_diag_mono {a b : Nat} (hab : a ≤ b) : B_diag a ≤ B_diag b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (B_diag_strict_mono hlt)

/-- Strict monotonicity of `B_iter m x` in the iteration count `m`. -/
theorem B_iter_strict_mono_steps {m₁ m₂ : Nat} (x : Nat) (hm : m₁ < m₂) :
    B_iter m₁ x < B_iter m₂ x := by
  induction hm with
  | refl =>
    rw [B_iter_succ]
    exact B_diag_gt_self (B_iter m₁ x)
  | @step m _ ih =>
    rw [B_iter_succ]
    exact Nat.lt_trans ih (B_diag_gt_self (B_iter m x))

theorem B_iter_mono_steps {m₁ m₂ : Nat} (x : Nat) (hm : m₁ ≤ m₂) :
    B_iter m₁ x ≤ B_iter m₂ x := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (B_iter_strict_mono_steps x hlt)

/-- Strict monotonicity of `B_iter m x` in the seed `x`. -/
theorem B_iter_strict_mono_arg (m : Nat) {x₁ x₂ : Nat} (hx : x₁ < x₂) :
    B_iter m x₁ < B_iter m x₂ := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [B_iter_succ, B_iter_succ]
    exact B_diag_strict_mono ih

theorem B_iter_mono_arg (m : Nat) {x₁ x₂ : Nat} (hx : x₁ ≤ x₂) :
    B_iter m x₁ ≤ B_iter m x₂ := by
  rcases Nat.eq_or_lt_of_le hx with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (B_iter_strict_mono_arg m hlt)

/-! ### Exact Section 3.5 & Friedman Hierarchy Dominance Lemmas -/

/-- Exact dominance of `tower` by `A_ack 3 (k + 1)` and `A_ack 3 (k + 3)`. -/
theorem tower_lt_A_ack_3_succ (k : Nat) : tower k < A_ack 3 (k + 1) := by
  rw [A_ack_3]
  exact tower_strict_mono (by omega)

theorem tower_lt_A_ack_3_add_3 (k : Nat) : tower k < A_ack 3 (k + 3) := by
  rw [A_ack_3]
  exact tower_strict_mono (by omega)

/-- Parametric dominance: for any `k, t < B_iter 3 1` (with `k ≥ 1`), `A_ack k t < B_iter 4 1`. -/
theorem A_ack_lt_B_iter_4 {k t : Nat} (hk1 : 1 ≤ k) (hk : k < B_iter 3 1) (ht : t < B_iter 3 1) :
    A_ack k t < B_iter 4 1 := by
  rw [B_iter_succ 3 1, B_diag_eq]
  have h1 : A_ack k t < A_ack k (B_iter 3 1) := A_ack_strict_mono_arg k ht
  have h2 : A_ack k (B_iter 3 1) ≤ A_ack (B_iter 3 1) (B_iter 3 1) :=
    A_ack_mono_rank hk1 (Nat.le_of_lt hk) (by omega)
  exact Nat.lt_of_lt_of_le h1 h2

/-- Helper: `65536 < B_iter 3 1` and `2^18 < B_iter 3 1`. -/
theorem tower4_lt_B_iter_3 : 65536 < B_iter 3 1 := by
  rw [B_iter_3, ← tower_4]
  exact tower_strict_mono (by decide)

theorem pow2_18_lt_B_iter_3 : 2 ^ 18 < B_iter 3 1 := by
  have hlt : 18 < tower 4 := by rw [tower_4]; decide
  have h1 : 2 ^ 18 < tower 5 :=
    Nat.lt_of_lt_of_eq (two_pow_strict_mono hlt) (tower_succ 4).symm
  rw [B_iter_3]
  exact Nat.lt_trans h1 (tower_strict_mono (by decide))

/-- Friedman benchmark dominance: `A_ack 7 184 < B_iter 4 1` and `A_ack 7 184 < B_iter 5 1`. -/
theorem A_ack_7_184_lt_B_iter_4 : A_ack 7 184 < B_iter 4 1 := by
  have hM := tower4_lt_B_iter_3
  exact A_ack_lt_B_iter_4 (by decide) (by omega) (by omega)

theorem A_ack_7_184_lt_B_iter_5 : A_ack 7 184 < B_iter 5 1 :=
  Nat.lt_trans A_ack_7_184_lt_B_iter_4 (B_iter_strict_mono_steps 1 (by decide))

/-- Friedman `n(3)` benchmark dominance: `A_ack 7198 158386 < B_iter 4 1 < B_iter 5 1`. -/
theorem A_ack_7198_158386_lt_B_iter_4 : A_ack 7198 158386 < B_iter 4 1 := by
  have hM := pow2_18_lt_B_iter_3
  have h1 : 7198 < 2 ^ 18 := by decide
  have h2 : 158386 < 2 ^ 18 := by decide
  exact A_ack_lt_B_iter_4 (by decide) (by omega) (by omega)

theorem A_ack_7198_158386_lt_B_iter_5 : A_ack 7198 158386 < B_iter 5 1 :=
  Nat.lt_trans A_ack_7198_158386_lt_B_iter_4 (B_iter_strict_mono_steps 1 (by decide))

/-- Exact verification of every intermediate comparison in Section 3.5 Lemma 3.10:
    `B^4(1) = B(B(4)) < B(B(7000)) < B(B(B^3(1))) = B^5(1)`. -/
theorem section_3_5_diagonal_chain :
    B_iter 3 1 = B_diag 4 ∧
    B_iter 4 1 = B_diag (B_diag 4) ∧
    B_diag (B_diag 4) < B_diag (B_diag 7000) ∧
    B_diag (B_diag 7000) < B_diag (B_diag (B_iter 3 1)) ∧
    B_diag (B_diag (B_iter 3 1)) = B_iter 5 1 := by
  have hB3 : B_iter 3 1 = B_diag 4 := by
    rw [B_iter_succ 2 1, B_iter_2]
  have hB4 : B_iter 4 1 = B_diag (B_diag 4) := by
    rw [B_iter_succ 3 1, hB3]
  have hB5 : B_diag (B_diag (B_iter 3 1)) = B_iter 5 1 := by
    rw [B_iter_succ 4 1, B_iter_succ 3 1]
  have h4_lt_7000 : B_diag (B_diag 4) < B_diag (B_diag 7000) :=
    B_diag_strict_mono (B_diag_strict_mono (by decide))
  have h7000_lt_B3 : 7000 < B_iter 3 1 := by
    have := tower4_lt_B_iter_3
    omega
  have h7000_lt_B5 : B_diag (B_diag 7000) < B_diag (B_diag (B_iter 3 1)) :=
    B_diag_strict_mono (B_diag_strict_mono h7000_lt_B3)
  exact ⟨hB3, hB4, h4_lt_7000, h7000_lt_B5, hB5⟩

/-- Full Section 3.5 Lemma 3.10 comparison chain for `d ≤ 2^(2^1000)` and `1 ≤ x ≤ tower 1006`:
    `2*H_d(x) ≤ A_{max(1,d)}(2x) ≤ B^4(1) < B(B(7000)) < B^5(1)` and
    `B_pad d x ≤ B^5(1)`. -/
theorem section_3_5_full_comparison (d x : Nat)
    (hd : d ≤ 2 ^ (2 ^ 1000)) (hx1 : 1 ≤ x) (hx : x ≤ tower 1006) :
    2 * H_iter d x ≤ A_ack (max 1 d) (2 * x) ∧
    A_ack (max 1 d) (2 * x) ≤ B_iter 4 1 ∧
    B_iter 4 1 < B_diag (B_diag 7000) ∧
    B_diag (B_diag 7000) < B_iter 5 1 ∧
    B_pad d x ≤ B_iter 5 1 := by
  have h1 := hierarchy_comparison_lemma_3_10 d x hx1
  obtain ⟨hd_lt, h2mx_lt⟩ := rank_and_seed_lt_M d x hd hx
  have h5 : B_pad d x ≤ B_iter 5 1 := startup_padding_le_B5 d x hd hx
  clear hd hx
  have hM := tower4_lt_B_iter_3
  have hmax_lt : max 1 d < B_iter 3 1 := by omega
  have h2x_lt : 2 * x < B_iter 3 1 := by omega
  have h2 : A_ack (max 1 d) (2 * x) ≤ B_iter 4 1 :=
    Nat.le_of_lt (A_ack_lt_B_iter_4 (by omega) hmax_lt h2x_lt)
  obtain ⟨_, hB4_eq, hlt1, hlt2, hB5_eq⟩ := section_3_5_diagonal_chain
  have h3 : B_iter 4 1 < B_diag (B_diag 7000) := by rw [hB4_eq]; exact hlt1
  have h4 : B_diag (B_diag 7000) < B_iter 5 1 := by rw [← hB5_eq]; exact hlt2
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Exact Arithmetic, Positivity & Monotonicity of `W_weight`, `guardScale`, and `scale` -/

/-- Exact divisibility: `d * (d + 3)` is always even, so `2 * W_weight d = d * (d + 3)`. -/
theorem W_weight_double (d : Nat) : 2 * W_weight d = d * (d + 3) := by
  unfold W_weight
  have heven : d * (d + 3) % 2 = 0 := by
    have hmod : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hd : d = 2 * (d / 2) := by omega
      rw [hd]
      have : 2 * (d / 2) * (2 * (d / 2) + 3) = 2 * ((d / 2) * (2 * (d / 2) + 3)) := by
        rw [Nat.mul_assoc]
      rw [this]
      omega
    · have hd : d + 3 = 2 * ((d + 3) / 2) := by omega
      rw [hd]
      have : d * (2 * ((d + 3) / 2)) = 2 * (d * ((d + 3) / 2)) := by
        rw [Nat.mul_left_comm]
      rw [this]
      omega
  omega

theorem W_weight_strict_mono {d₁ d₂ : Nat} (h : d₁ < d₂) : W_weight d₁ < W_weight d₂ := by
  have h1 := W_weight_double d₁
  have h2 := W_weight_double d₂
  have hmul : d₁ * (d₁ + 3) < d₂ * (d₂ + 3) := by
    have hle1 : d₁ * (d₁ + 3) ≤ d₁ * (d₂ + 3) := Nat.mul_le_mul_left d₁ (by omega)
    have hlt2 : d₁ * (d₂ + 3) < d₂ * (d₂ + 3) := Nat.mul_lt_mul_of_pos_right h (by omega)
    exact Nat.lt_of_le_of_lt hle1 hlt2
  omega

theorem W_weight_mono {d₁ d₂ : Nat} (h : d₁ ≤ d₂) : W_weight d₁ ≤ W_weight d₂ := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (W_weight_strict_mono hlt)

theorem W_weight_pos {d : Nat} (hd : 1 ≤ d) : 0 < W_weight d := by
  have h := W_weight_double d
  have hge : 1 * 4 ≤ d * (d + 3) := Nat.mul_le_mul hd (by omega)
  omega

/-- Guarded-tree linear scale core `guardScale d = W_weight d + d + 3`. -/
def guardScale (d : Nat) : Nat := W_weight d + d + 3

theorem guardScale_ge_three (d : Nat) : 3 ≤ guardScale d := by
  unfold guardScale; omega

theorem guardScale_pos (d : Nat) : 0 < guardScale d := by
  have := guardScale_ge_three d; omega

theorem guardScale_strict_mono {d₁ d₂ : Nat} (h : d₁ < d₂) :
    guardScale d₁ < guardScale d₂ := by
  unfold guardScale
  have hW := W_weight_strict_mono h
  omega

theorem guardScale_mono {d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    guardScale d₁ ≤ guardScale d₂ := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (guardScale_strict_mono hlt)

/-- Exact Section 3.5 Theorem 3.11 identity: `scale d = 4 * (W_weight d + d + 6)`. -/
theorem scale_eq_four_mul (d : Nat) : scale d = 4 * (W_weight d + d + 6) := by
  have hW := W_weight_double d
  unfold scale
  have hsq : d ^ 2 = d * d := by simp [Nat.pow_succ, Nat.pow_zero]
  have hmul : d * (d + 3) = d * d + 3 * d := by rw [Nat.mul_add]; omega
  omega

/-- Exact identity relating `scale d` and `guardScale d = W_weight d + d + 3`:
    `scale d = 4 * guardScale d + 12`. -/
theorem scale_eq_four_guardScale_add_12 (d : Nat) : scale d = 4 * guardScale d + 12 := by
  rw [scale_eq_four_mul]
  unfold guardScale
  omega

theorem scale_ge_24 (d : Nat) : 24 ≤ scale d := by
  unfold scale; omega

theorem scale_pos (d : Nat) : 0 < scale d := by
  have := scale_ge_24 d; omega

theorem scale_strict_mono {d₁ d₂ : Nat} (h : d₁ < d₂) : scale d₁ < scale d₂ := by
  rw [scale_eq_four_guardScale_add_12, scale_eq_four_guardScale_add_12]
  have := guardScale_strict_mono h
  omega

theorem scale_mono {d₁ d₂ : Nat} (h : d₁ ≤ d₂) : scale d₁ ≤ scale d₂ := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (scale_strict_mono hlt)

theorem guardScale_lt_scale (d : Nat) : guardScale d < scale d := by
  rw [scale_eq_four_guardScale_add_12]
  have := guardScale_pos d
  omega

/-! ### Part 3: Tree Height, Relabeling, Guarded Trees & General Sequence Splicing -/

/-- Vertex height of a finite labeled tree (leaves have height 1). -/
def treeHeight {k : Nat} : LTree k → Nat
  | .node _ cs => 1 + heightList cs
where
  heightList {k : Nat} : List (LTree k) → Nat
    | [] => 0
    | t :: ts => max (treeHeight t) (heightList ts)

theorem treeHeight_node {k : Nat} (l : Fin k) (cs : List (LTree k)) :
    treeHeight (.node l cs) = 1 + treeHeight.heightList cs := rfl

theorem treeHeight_pos {k : Nat} (t : LTree k) : 0 < treeHeight t := by
  cases t with
  | node l cs => rw [treeHeight_node]; omega

theorem treeHeight_ge_one {k : Nat} (t : LTree k) : 1 ≤ treeHeight t :=
  treeHeight_pos t

theorem heightList_le_of_forall {k : Nat} (cs : List (LTree k)) (M : Nat)
    (h : ∀ c ∈ cs, treeHeight c ≤ M) : treeHeight.heightList cs ≤ M := by
  induction cs with
  | nil => simp [treeHeight.heightList]
  | cons x xs ih =>
    simp only [treeHeight.heightList]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem mem_le_heightList {k : Nat} {cs : List (LTree k)} {c : LTree k}
    (hc : c ∈ cs) : treeHeight c ≤ treeHeight.heightList cs := by
  induction cs with
  | nil => cases hc
  | cons x xs ih =>
    simp only [List.mem_cons] at hc
    simp only [treeHeight.heightList]
    rcases hc with rfl | htail
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htail) (Nat.le_max_right _ _)

theorem treeHeight_mem_lt {k : Nat} (l : Fin k) {cs : List (LTree k)} {c : LTree k}
    (hc : c ∈ cs) : treeHeight c < treeHeight (.node l cs) := by
  have := mem_le_heightList hc
  rw [treeHeight_node]
  omega

/-- Every tree's height is bounded by its vertex count. -/
theorem treeHeight_le_size {k : Nat} (t : LTree k) : treeHeight t ≤ t.size := by
  match t with
  | .node l cs =>
    rw [treeHeight_node, LTree.size_node]
    suffices h : treeHeight.heightList cs ≤ LTree.size.sizeList cs by omega
    have haux : ∀ (xs : List (LTree k)),
        (∀ x ∈ xs, treeHeight x ≤ x.size) →
        treeHeight.heightList xs ≤ LTree.size.sizeList xs := by
      intro xs hall
      induction xs with
      | nil => simp [treeHeight.heightList, LTree.size.sizeList]
      | cons x xs ih =>
        simp only [treeHeight.heightList, LTree.sizeList_cons]
        have hx := hall x List.mem_cons_self
        have hxs := ih (fun y hy => hall y (List.mem_cons_of_mem x hy))
        omega
    refine haux cs (fun c hc => ?_)
    have _ : c.size < (LTree.node l cs).size := LTree.size_mem_lt l hc
    exact treeHeight_le_size c
termination_by t.size

/-- Kruskal tree embedding is height-monotone (`Embed t₁ t₂ → treeHeight t₁ ≤ treeHeight t₂`). -/
theorem embed_height_le {k : Nat} {t₁ t₂ : LTree k} (h : Embed t₁ t₂) :
    treeHeight t₁ ≤ treeHeight t₂ := by
  match t₁, t₂, h with
  | t₁, .node l₂ cs₂, .descend (c := c) hc hsub =>
    have hlt : c.size < (LTree.node l₂ cs₂).size := LTree.size_mem_lt l₂ hc
    have h1 := embed_height_le hsub
    have h2 := treeHeight_mem_lt l₂ hc
    omega
  | .node l cs₁, .node _ cs₂, .branch f _ hf_emb =>
    rw [treeHeight_node, treeHeight_node]
    have hle : treeHeight.heightList cs₁ ≤ treeHeight.heightList cs₂ := by
      apply heightList_le_of_forall
      intro c hc
      obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hc
      have _ : cs₂[f ⟨idx, hlt⟩].size < (LTree.node l cs₂).size :=
        LTree.size_mem_lt l (List.getElem_mem (f ⟨idx, hlt⟩).isLt)
      have h1 := embed_height_le (hf_emb ⟨idx, hlt⟩)
      have h2 := mem_le_heightList (List.getElem_mem (f ⟨idx, hlt⟩).isLt)
      exact Nat.le_trans h1 h2
    omega
termination_by t₂.size

/-! ### Label Homomorphisms (`mapLabel`) -/

/-- Relabel every vertex of a tree via `f : Fin k₁ → Fin k₂`. -/
def mapLabel {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂) : LTree k₁ → LTree k₂
  | .node l cs => .node (f l) (mapLabelList f cs)
where
  mapLabelList {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂) : List (LTree k₁) → List (LTree k₂)
    | [] => []
    | t :: ts => mapLabel f t :: mapLabelList f ts

theorem mapLabelList_eq_map {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂) (cs : List (LTree k₁)) :
    mapLabel.mapLabelList f cs = cs.map (mapLabel f) := by
  induction cs with
  | nil => rfl
  | cons x xs ih => simp [mapLabel.mapLabelList, ih]

theorem mapLabel_node {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂) (l : Fin k₁) (cs : List (LTree k₁)) :
    mapLabel f (.node l cs) = .node (f l) (cs.map (mapLabel f)) := by
  simp [mapLabel, mapLabelList_eq_map]

theorem size_mapLabel {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂) (t : LTree k₁) :
    (mapLabel f t).size = t.size := by
  match t with
  | .node l cs =>
    rw [mapLabel_node, LTree.size_node, LTree.size_node]
    suffices h : LTree.size.sizeList (cs.map (mapLabel f)) = LTree.size.sizeList cs by omega
    have haux : ∀ xs : List (LTree k₁),
        (∀ x ∈ xs, (mapLabel f x).size = x.size) →
        LTree.size.sizeList (xs.map (mapLabel f)) = LTree.size.sizeList xs := by
      intro xs hall
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, LTree.sizeList_cons]
        rw [hall x List.mem_cons_self, ih (fun y hy => hall y (List.mem_cons_of_mem x hy))]
    refine haux cs (fun c hc => ?_)
    have _ : c.size < (LTree.node l cs).size := LTree.size_mem_lt l hc
    exact size_mapLabel f c
termination_by t.size

theorem hasLabel_mapLabel {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂) (t : LTree k₁) (b : Fin k₂) :
    (mapLabel f t).hasLabel b ↔ ∃ a : Fin k₁, t.hasLabel a ∧ f a = b := by
  match t with
  | .node l cs =>
    rw [mapLabel_node, LTree.hasLabel_node_iff]
    constructor
    · rintro (hl | ⟨c', hc', hc'b⟩)
      · exact ⟨l, by rw [LTree.hasLabel_node_iff]; exact Or.inl rfl, hl⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        have _ : c.size < (LTree.node l cs).size := LTree.size_mem_lt l hc
        obtain ⟨a, hca, hfa⟩ := (hasLabel_mapLabel f c b).mp hc'b
        exact ⟨a, by rw [LTree.hasLabel_node_iff]; exact Or.inr ⟨c, hc, hca⟩, hfa⟩
    · rintro ⟨a, ha, hfa⟩
      rw [LTree.hasLabel_node_iff] at ha
      rcases ha with rfl | ⟨c, hc, hca⟩
      · exact Or.inl hfa
      · have _ : c.size < (LTree.node l cs).size := LTree.size_mem_lt l hc
        exact Or.inr ⟨mapLabel f c, List.mem_map.mpr ⟨c, hc, rfl⟩,
          (hasLabel_mapLabel f c b).mpr ⟨a, hca, hfa⟩⟩
termination_by t.size

/-- Any label map preserves Kruskal embeddings. -/
theorem embed_mapLabel {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂) {t₁ t₂ : LTree k₁}
    (h : Embed t₁ t₂) : Embed (mapLabel f t₁) (mapLabel f t₂) := by
  match t₁, t₂, h with
  | t₁, .node l₂ cs₂, .descend (c := c) hc hsub =>
    have _ : c.size < (LTree.node l₂ cs₂).size := LTree.size_mem_lt l₂ hc
    rw [mapLabel_node]
    exact Embed.descend (List.mem_map.mpr ⟨c, hc, rfl⟩) (embed_mapLabel f hsub)
  | .node l cs₁, .node _ cs₂, .branch g hg_inj hg_emb =>
    rw [mapLabel_node, mapLabel_node]
    let liftIdx : Fin (cs₁.map (mapLabel f)).length → Fin cs₁.length := fun i =>
      ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (List.length_map _)⟩
    let g' : Fin (cs₁.map (mapLabel f)).length → Fin (cs₂.map (mapLabel f)).length := fun i =>
      ⟨(g (liftIdx i)).val, by rw [List.length_map]; exact (g (liftIdx i)).isLt⟩
    refine Embed.branch g' ?_ ?_
    · intro i j hij
      have hval : (g (liftIdx i)).val = (g (liftIdx j)).val := by
        have := congrArg Fin.val hij
        exact this
      have hfin : liftIdx i = liftIdx j := hg_inj (liftIdx i) (liftIdx j) (Fin.ext hval)
      have hv : (liftIdx i).val = (liftIdx j).val := congrArg Fin.val hfin
      exact Fin.ext hv
    · intro i
      have hi : i.val < cs₁.length := (liftIdx i).isLt
      have hgi : (g (liftIdx i)).val < cs₂.length := (g (liftIdx i)).isLt
      have _ : cs₂[g (liftIdx i)].size < (LTree.node l cs₂).size :=
        LTree.size_mem_lt l (List.getElem_mem hgi)
      change Embed ((cs₁.map (mapLabel f))[i.val]'i.isLt)
        ((cs₂.map (mapLabel f))[(g (liftIdx i)).val]'(g' i).isLt)
      rw [List.getElem_map, List.getElem_map]
      exact embed_mapLabel f (hg_emb (liftIdx i))
termination_by t₂.size

/-- Injective label maps reflect Kruskal embeddings. -/
private theorem embed_of_embed_mapLabel_inj_aux {k₁ k₂ : Nat} {f : Fin k₁ → Fin k₂}
    (hf : ∀ a b, f a = f b → a = b) :
    ∀ (n : Nat) (t₁ t₂ : LTree k₁), t₂.size ≤ n →
      Embed (mapLabel f t₁) (mapLabel f t₂) → Embed t₁ t₂ := by
  intro n
  induction n with
  | zero =>
    intro _ t₂ hsz
    have := LTree.size_pos t₂
    omega
  | succ n ih =>
    intro t₁ t₂ hsz h
    cases t₂ with
    | node l₂ cs₂ =>
      cases t₁ with
      | node l₁ cs₁ =>
        rw [mapLabel_node, mapLabel_node] at h
        generalize hL : LTree.node (f l₁) (cs₁.map (mapLabel f)) = L at h
        generalize hR : LTree.node (f l₂) (cs₂.map (mapLabel f)) = R at h
        cases h with
        | @descend _ lR csR c' hc' hsub =>
          injection hR with _ hcsR
          rw [← hcsR] at hc'
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          have hlt : c.size < (LTree.node l₂ cs₂).size := LTree.size_mem_lt l₂ hc
          rw [← hL, ← mapLabel_node] at hsub
          exact Embed.descend hc (ih (.node l₁ cs₁) c (by omega) hsub)
        | @branch lM csL csR g hg_inj hg_emb =>
          injection hL with hl₁ hcs₁
          injection hR with hl₂ hcs₂
          have hl_eq : l₁ = l₂ := hf l₁ l₂ (hl₁.trans hl₂.symm)
          subst hl_eq
          subst hcs₁ hcs₂
          let embIdx : Fin cs₁.length → Fin (cs₁.map (mapLabel f)).length := fun i =>
            ⟨i.val, by rw [List.length_map]; exact i.isLt⟩
          let g' : Fin cs₁.length → Fin cs₂.length := fun i =>
            ⟨(g (embIdx i)).val, Nat.lt_of_lt_of_eq (g (embIdx i)).isLt (List.length_map _)⟩
          refine Embed.branch g' ?_ ?_
          · intro i j hij
            have hval : (g (embIdx i)).val = (g (embIdx j)).val := by
              have := congrArg Fin.val hij
              exact this
            have hfin : embIdx i = embIdx j := hg_inj (embIdx i) (embIdx j) (Fin.ext hval)
            have hv : (embIdx i).val = (embIdx j).val := congrArg Fin.val hfin
            exact Fin.ext hv
          · intro i
            have hi_map : i.val < (cs₁.map (mapLabel f)).length := (embIdx i).isLt
            have hgi_map := (g (embIdx i)).isLt
            have hgi : (g (embIdx i)).val < cs₂.length := (g' i).isLt
            have hlt : (cs₂[(g (embIdx i)).val]'hgi).size < (LTree.node l₁ cs₂).size :=
              LTree.size_mem_lt l₁ (List.getElem_mem hgi)
            have he := hg_emb (embIdx i)
            change Embed ((cs₁.map (mapLabel f))[i.val]'hi_map)
              ((cs₂.map (mapLabel f))[(g (embIdx i)).val]'hgi_map) at he
            rw [List.getElem_map, List.getElem_map] at he
            exact ih (cs₁[i.val]'i.isLt) (cs₂[(g (embIdx i)).val]'hgi) (by omega) he

theorem embed_of_embed_mapLabel_inj {k₁ k₂ : Nat} {f : Fin k₁ → Fin k₂}
    (hf : ∀ a b, f a = f b → a = b) {t₁ t₂ : LTree k₁}
    (h : Embed (mapLabel f t₁) (mapLabel f t₂)) : Embed t₁ t₂ :=
  embed_of_embed_mapLabel_inj_aux hf t₂.size t₁ t₂ (Nat.le_refl _) h

/-! ### Clean Guarded-Tree Constructions & Non-Embedding Invariants -/

/-- Single-child guard chain of length `d` labeled with `c` wrapping tree `t`. -/
def guardChain {k : Nat} (c : Fin k) : Nat → LTree k → LTree k
  | 0, t => t
  | d + 1, t => .node c [guardChain c d t]

theorem size_guardChain {k : Nat} (c : Fin k) (d : Nat) (t : LTree k) :
    (guardChain c d t).size = d + t.size := by
  induction d with
  | zero => simp [guardChain]
  | succ d ih =>
    simp only [guardChain, LTree.size_node, LTree.sizeList_cons, LTree.sizeList_nil, ih]
    omega

theorem treeHeight_guardChain {k : Nat} (c : Fin k) (d : Nat) (t : LTree k) :
    treeHeight (guardChain c d t) = d + treeHeight t := by
  induction d with
  | zero => simp [guardChain]
  | succ d ih =>
    simp only [guardChain, treeHeight_node, treeHeight.heightList, ih]
    omega

theorem hasLabel_guardChain {k : Nat} (c : Fin k) (d : Nat) (t : LTree k) (a : Fin k) :
    (guardChain c d t).hasLabel a ↔ (0 < d ∧ c = a) ∨ t.hasLabel a := by
  induction d with
  | zero => simp [guardChain]
  | succ d ih =>
    simp only [guardChain, LTree.hasLabel_node_iff, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | ⟨_, rfl, h⟩)
      · exact Or.inl ⟨Nat.zero_lt_succ d, rfl⟩
      · rcases ih.mp h with ⟨_, rfl⟩ | ht
        · exact Or.inl ⟨Nat.zero_lt_succ d, rfl⟩
        · exact Or.inr ht
    · rintro (⟨_, rfl⟩ | ht)
      · exact Or.inl rfl
      · exact Or.inr ⟨guardChain c d t, rfl, ih.mpr (Or.inr ht)⟩

theorem embed_self_guardChain {k : Nat} (c : Fin k) (d : Nat) (t : LTree k) :
    Embed t (guardChain c d t) := by
  induction d with
  | zero => exact Embed.refl t
  | succ d ih =>
    exact Embed.descend List.mem_cons_self ih

/-- `guardChain c d` reflects Kruskal embeddings unconditionally. -/
theorem guardChain_reflects_embed {k : Nat} (c : Fin k) (d : Nat) {t₁ t₂ : LTree k}
    (h : Embed (guardChain c d t₁) (guardChain c d t₂)) : Embed t₁ t₂ := by
  induction d with
  | zero => exact h
  | succ d ih =>
    cases h with
    | descend hc hsub =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact ih (Embed.trans (Embed.descend List.mem_cons_self (Embed.refl _)) hsub)
    | branch f _ hf_emb =>
      have h0 := hf_emb ⟨0, Nat.zero_lt_succ 0⟩
      have hf0 : (f ⟨0, Nat.zero_lt_succ 0⟩).val = 0 := by
        have hlt : (f ⟨0, Nat.zero_lt_succ 0⟩).val < 1 := (f ⟨0, Nat.zero_lt_succ 0⟩).isLt
        omega
      change Embed ([guardChain c d t₁][0]'(Nat.zero_lt_succ 0))
        ([guardChain c d t₂][(f ⟨0, Nat.zero_lt_succ 0⟩).val]'((f ⟨0, Nat.zero_lt_succ 0⟩).isLt)) at h0
      simp only [hf0, List.getElem_cons_zero] at h0
      exact ih h0

/-- Linear path tree of `m + 1` vertices labeled `c` (used as side branches in Theorem 3.11(2)). -/
def pathTree {k : Nat} (c : Fin k) : Nat → LTree k
  | 0 => .node c []
  | m + 1 => .node c [pathTree c m]

theorem size_pathTree {k : Nat} (c : Fin k) (m : Nat) :
    (pathTree c m).size = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [pathTree, LTree.size_node, LTree.sizeList_cons, LTree.sizeList_nil, ih]
    omega

theorem treeHeight_pathTree {k : Nat} (c : Fin k) (m : Nat) :
    treeHeight (pathTree c m) = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [pathTree, treeHeight_node, treeHeight.heightList, ih]
    omega

theorem hasLabel_pathTree {k : Nat} (c : Fin k) (m : Nat) (a : Fin k) :
    (pathTree c m).hasLabel a ↔ a = c := by
  induction m with
  | zero =>
    simp only [pathTree, LTree.hasLabel_node_iff, List.not_mem_nil, false_and, exists_false, or_false]
    exact eq_comm
  | succ m ih =>
    simp only [pathTree, LTree.hasLabel_node_iff, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | ⟨_, rfl, h⟩)
      · rfl
      · exact ih.mp h
    · rintro rfl
      exact Or.inl rfl

/-- Section 3.5 Theorem 3.11(2) guarded tree `G(t, sides)`:
    root labeled `c`, guard branch `guardChain c d t`, and side branches `sides`. -/
def guardedTree {k : Nat} (c : Fin k) (d : Nat) (t : LTree k) (sides : List (LTree k)) : LTree k :=
  .node c (guardChain c d t :: sides)

theorem size_guardedTree {k : Nat} (c : Fin k) (d : Nat) (t : LTree k) (sides : List (LTree k)) :
    (guardedTree c d t sides).size = d + 1 + t.size + LTree.size.sizeList sides := by
  simp only [guardedTree, LTree.size_node, LTree.sizeList_cons, size_guardChain]
  omega

theorem treeHeight_guardedTree_ge {k : Nat} (c : Fin k) (d : Nat)
    (t : LTree k) (sides : List (LTree k)) :
    d + 1 + treeHeight t ≤ treeHeight (guardedTree c d t sides) := by
  simp only [guardedTree, treeHeight_node, treeHeight.heightList, treeHeight_guardChain]
  omega

/-- **Root-label guard exclusion (`guarded_root_no_embed_ungarded`)**:
    A tree whose root carries guard label `g` cannot embed into any unguarded tree `u`
    that does not contain label `g`. -/
theorem guarded_root_no_embed_ungarded {k : Nat} {g : Fin k} {t u : LTree k}
    (hroot : t.label = g) (hunguarded : ¬ u.hasLabel g) : ¬ Embed t u := by
  intro hemb
  have ht_has : t.hasLabel g := by
    cases t with
    | node l cs =>
      simp only [LTree.label] at hroot
      rw [LTree.hasLabel_node_iff]
      exact Or.inl hroot
  exact hunguarded (Embed.hasLabel_mono hemb ht_has)

/-- **Height-guard exclusion**: a depth-`d` guarded chain or guarded tree cannot embed into any
    unguarded tree of height at most `d`. -/
theorem guarded_height_no_embed_unguarded {k : Nat} (c : Fin k) (d : Nat)
    (t u : LTree k) (sides : List (LTree k)) (hu : treeHeight u ≤ d) :
    ¬ Embed (guardChain c d t) u ∧ ¬ Embed (guardedTree c d t sides) u := by
  have ht := treeHeight_ge_one t
  constructor
  · intro hemb
    have hle := embed_height_le hemb
    rw [treeHeight_guardChain] at hle
    omega
  · intro hemb
    have hle := embed_height_le hemb
    have hge := treeHeight_guardedTree_ge c d t sides
    omega

/-- **Section 3.5 Theorem 3.11(2) Guarded-Tree Embedding Reflection**:
    Whenever every side branch of `guardedTree c d t₂ sides₂` has height at most `d`,
    any Kruskal embedding `guardedTree c d t₁ sides₁ ≼ guardedTree c d t₂ sides₂`
    forces `t₁ ≼ t₂`! -/
theorem guardedTree_reflects_embed {k : Nat} (c : Fin k) (d : Nat)
    {t₁ t₂ : LTree k} {sides₁ sides₂ : List (LTree k)}
    (hsides₂ : ∀ s ∈ sides₂, treeHeight s ≤ d)
    (h : Embed (guardedTree c d t₁ sides₁) (guardedTree c d t₂ sides₂)) :
    Embed t₁ t₂ := by
  have ht₁ := treeHeight_ge_one t₁
  cases h with
  | descend hc hsub =>
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hmem_side
    · have hchain : Embed (guardChain c d t₁) (guardChain c d t₂) :=
        Embed.trans (Embed.descend List.mem_cons_self (Embed.refl _)) hsub
      exact guardChain_reflects_embed c d hchain
    · have hle := embed_height_le hsub
      have hge := treeHeight_guardedTree_ge c d t₁ sides₁
      have hs := hsides₂ _ hmem_side
      omega
  | branch f _ hf_emb =>
    have h0 := hf_emb ⟨0, Nat.zero_lt_succ _⟩
    change Embed (guardChain c d t₁)
      ((guardChain c d t₂ :: sides₂)[(f ⟨0, Nat.zero_lt_succ _⟩).val]'((f ⟨0, Nat.zero_lt_succ _⟩).isLt)) at h0
    cases hidx : (f ⟨0, Nat.zero_lt_succ _⟩).val with
    | zero =>
      simp only [hidx, List.getElem_cons_zero] at h0
      exact guardChain_reflects_embed c d h0
    | succ m =>
      have hm_lt : m < sides₂.length := by
        have := (f ⟨0, Nat.zero_lt_succ _⟩).isLt
        simp only [List.length_cons] at this
        omega
      have hmem : (guardChain c d t₂ :: sides₂)[m + 1]'(by simp; omega) ∈ sides₂ := by
        simp only [List.getElem_cons_succ]
        exact List.getElem_mem hm_lt
      have hle := embed_height_le h0
      rw [treeHeight_guardChain] at hle
      have hs := hsides₂ _ hmem
      simp only [hidx] at hle
      omega

/-! ### Homomorphic Bad-Sequence Transfer & General Tree-Sequence Splicing -/

/-- Predicate that a finite list of `k`-labeled trees is Kruskal-bad (no earlier tree embeds in a later one). -/
def IsBadTreeSeq (k : Nat) (ts : List (LTree k)) : Prop :=
  ∀ (i j : Nat) (hi : i < ts.length) (hj : j < ts.length),
    i < j → ¬ Embed (ts[i]'hi) (ts[j]'hj)

/-- **General Homomorphic Bad-Sequence Transfer (`homomorphic_bad_seq_transfer`)**:
    Any map `φ : LTree k₁ → LTree k₂` that reflects Kruskal embeddings transfers any bad sequence
    `ts` of `k₁`-labeled trees to a bad sequence `ts.map φ` of `k₂`-labeled trees. -/
theorem homomorphic_bad_seq_transfer {k₁ k₂ : Nat} (φ : LTree k₁ → LTree k₂)
    (hreflect : ∀ t₁ t₂, Embed (φ t₁) (φ t₂) → Embed t₁ t₂)
    {ts : List (LTree k₁)} (hbad : IsBadTreeSeq k₁ ts) :
    IsBadTreeSeq k₂ (ts.map φ) := by
  intro i j hi hj hij hemb
  have hi' : i < ts.length := by simpa using hi
  have hj' : j < ts.length := by simpa using hj
  rw [List.getElem_map, List.getElem_map] at hemb
  exact hbad i j hi' hj' hij (hreflect _ _ hemb)

/-- Valid-sequence transfer when `φ` reflects embeddings and does not increase tree sizes. -/
theorem homomorphic_valid_tree_seq_transfer {k₁ k₂ : Nat} (φ : LTree k₁ → LTree k₂)
    (hreflect : ∀ t₁ t₂, Embed (φ t₁) (φ t₂) → Embed t₁ t₂)
    (hsize : ∀ t, (φ t).size ≤ t.size)
    {ts : List (LTree k₁)} (hvalid : IsValidTreeSeq k₁ ts) :
    IsValidTreeSeq k₂ (ts.map φ) := by
  constructor
  · intro i hi
    have hi' : i < ts.length := by simpa using hi
    rw [List.getElem_map]
    exact Nat.le_trans (hsize _) (hvalid.1 i hi')
  · exact homomorphic_bad_seq_transfer φ hreflect hvalid.2

/-- **General Tree-Sequence Splicing Theorem (`append_valid_tree_seq`)**:
    Appending a bad suffix `suf` obeying the shifted size bound onto a valid prefix `pre`
    yields a valid Kruskal sequence `pre ++ suf` whenever no prefix tree embeds into any suffix tree. -/
theorem append_valid_tree_seq {k : Nat} (pre suf : List (LTree k))
    (hpre : IsValidTreeSeq k pre)
    (hsuf_size : ∀ (j : Nat) (hj : j < suf.length), (suf[j]'hj).size ≤ pre.length + j + 1)
    (hsuf_bad : IsBadTreeSeq k suf)
    (hcross : ∀ (i j : Nat) (hi : i < pre.length) (hj : j < suf.length),
      ¬ Embed (pre[i]'hi) (suf[j]'hj)) :
    IsValidTreeSeq k (pre ++ suf) := by
  constructor
  · intro r hr
    by_cases hlt : r < pre.length
    · rw [List.getElem_append_left hlt]
      exact hpre.1 r hlt
    · have hge : pre.length ≤ r := by omega
      have hj : r - pre.length < suf.length := by
        rw [List.length_append] at hr; omega
      rw [List.getElem_append_right hge]
      have hsz := hsuf_size (r - pre.length) hj
      omega
  · intro r s hr hs hrs
    by_cases hr_pre : r < pre.length
    · by_cases hs_pre : s < pre.length
      · rw [List.getElem_append_left hr_pre, List.getElem_append_left hs_pre]
        exact hpre.2 r s hr_pre hs_pre hrs
      · have hs_ge : pre.length ≤ s := by omega
        have hj : s - pre.length < suf.length := by
          rw [List.length_append] at hs; omega
        rw [List.getElem_append_left hr_pre, List.getElem_append_right hs_ge]
        exact hcross r (s - pre.length) hr_pre hj
    · have hr_ge : pre.length ≤ r := by omega
      have hs_ge : pre.length ≤ s := by omega
      have hi : r - pre.length < suf.length := by
        rw [List.length_append] at hr; omega
      have hj : s - pre.length < suf.length := by
        rw [List.length_append] at hs; omega
      rw [List.getElem_append_right hr_ge, List.getElem_append_right hs_ge]
      exact hsuf_bad (r - pre.length) (s - pre.length) hi hj (by omega)

/-- **Disjoint-Root Splicing Theorem (`append_valid_tree_seq_of_disjoint_roots`)**:
    Appending a bad suffix `suf` obeying the shifted size bound onto a valid prefix `pre`
    preserves `IsValidTreeSeq k` whenever no prefix tree's root label occurs in any suffix tree. -/
theorem append_valid_tree_seq_of_disjoint_roots {k : Nat} (pre suf : List (LTree k))
    (hpre : IsValidTreeSeq k pre)
    (hsuf_size : ∀ (j : Nat) (hj : j < suf.length), (suf[j]'hj).size ≤ pre.length + j + 1)
    (hsuf_bad : IsBadTreeSeq k suf)
    (hdisj : ∀ t ∈ pre, ∀ u ∈ suf, ¬ u.hasLabel t.label) :
    IsValidTreeSeq k (pre ++ suf) :=
  append_valid_tree_seq pre suf hpre hsuf_size hsuf_bad fun _ _ hi hj =>
    guarded_root_no_embed_ungarded rfl (hdisj _ (List.getElem_mem hi) _ (List.getElem_mem hj))

/-- **Label-Separation Splicing Theorem (`append_valid_tree_seq_of_label_separation`)**:
    Exact condition of Section 3.5 Theorem 3.11(1)–(2): if every tree in `pre` contains some label
    absent from every tree in `suf`, splicing preserves `IsValidTreeSeq k`. -/
theorem append_valid_tree_seq_of_label_separation {k : Nat} (pre suf : List (LTree k))
    (hpre : IsValidTreeSeq k pre)
    (hsuf_size : ∀ (j : Nat) (hj : j < suf.length), (suf[j]'hj).size ≤ pre.length + j + 1)
    (hsuf_bad : IsBadTreeSeq k suf)
    (hsep : ∀ t ∈ pre, ∃ a : Fin k, t.hasLabel a ∧ ∀ u ∈ suf, ¬ u.hasLabel a) :
    IsValidTreeSeq k (pre ++ suf) :=
  append_valid_tree_seq pre suf hpre hsuf_size hsuf_bad fun i j hi hj hemb => by
    obtain ⟨a, ha_pre, hno_suf⟩ := hsep _ (List.getElem_mem hi)
    exact hno_suf _ (List.getElem_mem hj) (Embed.hasLabel_mono hemb ha_pre)

/-- **Height-Separation Splicing Theorem (`append_valid_tree_seq_of_height_separation`)**:
    If every prefix tree has strictly greater height than every suffix tree, splicing preserves
    `IsValidTreeSeq k`. -/
theorem append_valid_tree_seq_of_height_separation {k : Nat} (pre suf : List (LTree k))
    (hpre : IsValidTreeSeq k pre)
    (hsuf_size : ∀ (j : Nat) (hj : j < suf.length), (suf[j]'hj).size ≤ pre.length + j + 1)
    (hsuf_bad : IsBadTreeSeq k suf)
    (hht : ∀ t ∈ pre, ∀ u ∈ suf, treeHeight u < treeHeight t) :
    IsValidTreeSeq k (pre ++ suf) :=
  append_valid_tree_seq pre suf hpre hsuf_size hsuf_bad fun i j hi hj hemb => by
    have hle := embed_height_le hemb
    have hlt := hht _ (List.getElem_mem hi) _ (List.getElem_mem hj)
    omega

/-- Label membership characterization for `guardedTree`. -/
theorem hasLabel_guardedTree {k : Nat} (c : Fin k) (d : Nat)
    (t : LTree k) (sides : List (LTree k)) (a : Fin k) :
    (guardedTree c d t sides).hasLabel a ↔
      c = a ∨ t.hasLabel a ∨ ∃ s ∈ sides, s.hasLabel a := by
  unfold guardedTree
  rw [LTree.hasLabel_node_iff]
  constructor
  · rintro (rfl | ⟨x, hx, hxa⟩)
    · exact Or.inl rfl
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hs
      · rcases (hasLabel_guardChain c d t a).mp hxa with ⟨_, rfl⟩ | ht
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr ⟨x, hs, hxa⟩)
  · rintro (rfl | ht | ⟨s, hs, hsa⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨guardChain c d t, List.mem_cons_self,
        (hasLabel_guardChain c d t a).mpr (Or.inr ht)⟩
    · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hsa⟩

/-- Injective label maps transfer bad sequences and valid Kruskal sequences without changing size. -/
theorem homomorphic_bad_seq_transfer_mapLabel {k₁ k₂ : Nat} {f : Fin k₁ → Fin k₂}
    (hf : ∀ a b, f a = f b → a = b) {ts : List (LTree k₁)} (hbad : IsBadTreeSeq k₁ ts) :
    IsBadTreeSeq k₂ (ts.map (mapLabel f)) :=
  homomorphic_bad_seq_transfer (mapLabel f) (fun _ _ => embed_of_embed_mapLabel_inj hf) hbad

theorem homomorphic_valid_tree_seq_transfer_mapLabel {k₁ k₂ : Nat} {f : Fin k₁ → Fin k₂}
    (hf : ∀ a b, f a = f b → a = b) {ts : List (LTree k₁)} (hvalid : IsValidTreeSeq k₁ ts) :
    IsValidTreeSeq k₂ (ts.map (mapLabel f)) :=
  homomorphic_valid_tree_seq_transfer (mapLabel f)
    (fun _ _ => embed_of_embed_mapLabel_inj hf)
    (fun t => by rw [size_mapLabel]; exact Nat.le_refl _) hvalid

/-- **Section 3.5 Theorem 3.11 `LTree 3` Guarded-Suffix Splicing Theorem**:
    Given a valid `LTree 3` starter/comb prefix `pre` (every tree containing a label other than `c0`),
    an unlabelled (`LTree 1`) bad sequence `ts`, a guard depth `d`, and an assignment of all-`c0`
    side-branch forests `sides : LTree 1 → List (LTree 3)` of height at most `d`, lifting each
    `t ∈ ts` to the all-`c0` guarded tree `guardedTree c0 d (mapLabel (fun _ => c0) t) (sides t)`
    and splicing onto `pre` produces a valid `LTree 3` Kruskal sequence whenever the shifted size
    bound holds. -/
theorem append_valid_tree3_seq_guarded_suffix
    (pre : List (LTree 3)) (hpre : IsValidTreeSeq 3 pre)
    (c0 : Fin 3)
    (hpre_marked : ∀ t ∈ pre, ∃ a : Fin 3, a ≠ c0 ∧ t.hasLabel a)
    (d : Nat) (ts : List (LTree 1)) (hts_bad : IsBadTreeSeq 1 ts)
    (sides : LTree 1 → List (LTree 3))
    (hsides_ht : ∀ t ∈ ts, ∀ s ∈ sides t, treeHeight s ≤ d)
    (hsides_lbl : ∀ t ∈ ts, ∀ s ∈ sides t, ∀ a : Fin 3, s.hasLabel a → a = c0)
    (hsz : ∀ (j : Nat) (hj : j < ts.length),
      (guardedTree c0 d (mapLabel (fun _ => c0) (ts[j]'hj)) (sides (ts[j]'hj))).size ≤
        pre.length + j + 1) :
    let lift : LTree 1 → LTree 3 := fun t =>
      guardedTree c0 d (mapLabel (fun _ => c0) t) (sides t)
    IsValidTreeSeq 3 (pre ++ ts.map lift) ∧ (pre ++ ts.map lift).length = pre.length + ts.length := by
  intro lift
  have hconst_inj : ∀ a b : Fin 1, (fun _ : Fin 1 => c0) a = (fun _ : Fin 1 => c0) b → a = b := by
    intro a b _
    exact Fin.ext (by omega)
  have hsuf_size : ∀ (j : Nat) (hj : j < (ts.map lift).length),
      ((ts.map lift)[j]'hj).size ≤ pre.length + j + 1 := by
    intro j hj
    have hj' : j < ts.length := by simpa using hj
    rw [List.getElem_map]
    exact hsz j hj'
  have hsuf_bad : IsBadTreeSeq 3 (ts.map lift) := by
    intro i j hi hj hij hemb
    have hi' : i < ts.length := by simpa using hi
    have hj' : j < ts.length := by simpa using hj
    rw [List.getElem_map, List.getElem_map] at hemb
    have hmap_emb : Embed (mapLabel (fun _ => c0) (ts[i]'hi')) (mapLabel (fun _ => c0) (ts[j]'hj')) :=
      guardedTree_reflects_embed c0 d (hsides_ht _ (List.getElem_mem hj')) hemb
    exact hts_bad i j hi' hj' hij (embed_of_embed_mapLabel_inj hconst_inj hmap_emb)
  have hsep : ∀ t ∈ pre, ∃ a : Fin 3, t.hasLabel a ∧ ∀ u ∈ ts.map lift, ¬ u.hasLabel a := by
    intro t ht
    obtain ⟨a, hne, hta⟩ := hpre_marked t ht
    refine ⟨a, hta, fun u hu hua => ?_⟩
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hu
    rcases (hasLabel_guardedTree c0 d (mapLabel (fun _ => c0) t') (sides t') a).mp hua with
      rfl | hmap | ⟨s, hs, hsa⟩
    · exact hne rfl
    · obtain ⟨_, _, hca⟩ := (hasLabel_mapLabel (fun _ => c0) t' a).mp hmap
      exact hne hca.symm
    · exact hne (hsides_lbl t' ht' s hs a hsa)
  exact ⟨append_valid_tree_seq_of_label_separation pre (ts.map lift) hpre hsuf_size hsuf_bad hsep,
    by simp⟩

end ProtocolC.BlockBadTreeEncoding
