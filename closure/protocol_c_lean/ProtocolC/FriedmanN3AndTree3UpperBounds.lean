import ProtocolC.CalculusConversion
import ProtocolC.Tree3Def
import ProtocolC.PublishedAssumptions
import ProtocolC.FriedmanBridge
import ProtocolC.CombStartup
import ProtocolC.ThreeLetterCombBridge
import ProtocolC.CutEliminationComplexity

/-!
# Protocol C — Label-Lift Monotonicity, Finite `n(k)`/`TREE(k)` Witnesses & Full `tower 28 < ... < TREE(3)` Chain

Pure Lean 4 (`Init` + `ProtocolC.{CalculusConversion, Tree3Def, PublishedAssumptions,
FriedmanBridge, CombStartup, ThreeLetterCombBridge, CutEliminationComplexity}` only —
zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).

## Main Results

1. **Label-Lift Functor & `TREE(k)` Monotonicity (`0` published axioms for finite witness lemmas):**
   - `liftTree (f : Fin k₁ → Fin k₂) : LTree k₁ → LTree k₂`
   - `liftTree_size`, `liftTree_embed_iff` (for injective `f`), `bad_seq_lift`,
     and `hasValidTreeSeq_mono_labels` (`k₁ ≤ k₂ → HasValidTreeSeq k₁ L → HasValidTreeSeq k₂ L`)
   - `tree_monotone_labels` (`k₁ ≤ k₂ → TREE k₁ ≤ TREE k₂`) and `tree1_le_tree2_lt_tree3`
2. **Concrete Kernel-Verified Finite Witnesses (`0` published axioms, `0` `native_decide`):**
   - Exact `n(1) = 3`: `n1_exact_witness` (`IsBlockBadWord 1 [0, 0, 0]`) and
     `n1_exact_upper_bound` (`∀ w : List (Fin 1), IsBlockBadWord 1 w → w.length ≤ 3`)
   - Concrete `n(2) ≥ 11`: Friedman's 11-letter 2-alphabet word
     `wordN2 := [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]` verified via pure kernel `IsBlockBadWord 2 wordN2`
   - Concrete `HasValidTreeSeq 3 39` (zero published axioms, lifting `wordN2` through
     `CombStartup.markedPrefix`) and `thirtyNine_le_TREE3 : 39 ≤ TREE3`
3. **Complete Quantitative Chain `tower 28 < tower 1000 < tower 1006 < A_7198(158386) < n(3) < TREE(3)`:**
   - `tower_eq_friedman` and `ackA_eq_A_ack`: exact definitional alignment across
     `CalculusConversion`, `CutEliminationComplexity`, `PublishedAssumptions`, and `FriedmanBridge`
   - `protocol_c_budget_lt_A7198`: `tower 28 < tower 1000 ∧ tower 1000 < tower 1006 ∧ tower 1006 < ackA 7198 158386`
     (ZERO published axioms — strictly standard axioms only!)
   - `valid_tree3_seq_gt_blockBadWord3`: every 3-letter block-bad word `w` yields a valid
     3-labeled Kruskal sequence of length `14 + 5 * (w.length / 2) > w.length` (ZERO published axioms!)
   - `protocol_c_full_chain_lt_TREE3`:
     `tower 28 < tower 1000 ∧ tower 1000 < tower 1006 ∧ tower 1006 < ackA 7198 158386 ∧ ackA 7198 158386 < TREE3 ∧ tower 1006 < TREE3`
     (strictly `⊆ {propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960, friedman_2001_n3_lower_bound}` — ZERO `n(4)`, ZERO FOM #271–#273!).
-/

namespace ProtocolC.FriedmanN3AndTree3UpperBounds

open ProtocolC.Tree3Def
open ProtocolC.PublishedAssumptions
open ProtocolC.CombStartup
open ProtocolC.ThreeLetterCombBridge
open ProtocolC.CutEliminationComplexity

/-! ## Section 1: Label-Lift Functor & `TREE(k)` Monotonicity -/

/-- Functorial label relabeling `LTree k₁ → LTree k₂` along `f : Fin k₁ → Fin k₂`. -/
def liftTree {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂) : LTree k₁ → LTree k₂
  | .node l cs => .node (f l) (liftTreeList f cs)
where
  liftTreeList {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂) : List (LTree k₁) → List (LTree k₂)
    | []      => []
    | t :: ts => liftTree f t :: liftTreeList f ts

private theorem liftTreeList_eq_map {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂) (cs : List (LTree k₁)) :
    liftTree.liftTreeList f cs = cs.map (liftTree f) := by
  induction cs with
  | nil => rfl
  | cons x xs ih => simp [liftTree.liftTreeList, ih]

theorem liftTree_node {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂) (l : Fin k₁) (cs : List (LTree k₁)) :
    liftTree f (.node l cs) = .node (f l) (cs.map (liftTree f)) := by
  simp [liftTree, liftTreeList_eq_map]

/-- Label relabeling preserves vertex count exactly (`(liftTree f t).size = t.size`). -/
theorem liftTree_size {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂) (t : LTree k₁) :
    (liftTree f t).size = t.size := by
  match t with
  | .node l cs =>
    rw [liftTree_node, LTree.size_node, LTree.size_node]
    congr 1
    have hlist : ∀ (xs : List (LTree k₁)),
        (∀ x ∈ xs, (liftTree f x).size = x.size) →
        LTree.size.sizeList (xs.map (liftTree f)) = LTree.size.sizeList xs := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.map_cons, LTree.sizeList_cons]
        rw [hxs y List.mem_cons_self, ih (fun z hz => hxs z (List.mem_cons_of_mem y hz))]
    apply hlist
    intro x hx
    have _ : x.size < (LTree.node l cs).size := LTree.size_mem_lt l hx
    exact liftTree_size f x
termination_by t.size

/-- Forward direction: any relabeling `f` preserves Kruskal tree embeddings. -/
theorem liftTree_embed_of_embed {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂)
    {s t : LTree k₁} (h : Embed s t) :
    Embed (liftTree f s) (liftTree f t) := by
  induction h with
  | @descend t₁ l₂ cs₂ c hc hsub ih =>
    rw [liftTree_node]
    exact Embed.descend (List.mem_map_of_mem hc) ih
  | @branch l cs₁ cs₂ g hg_inj hg_emb ih =>
    rw [liftTree_node, liftTree_node]
    let g' : Fin (cs₁.map (liftTree f)).length → Fin (cs₂.map (liftTree f)).length :=
      fun i => Fin.cast (List.length_map (f := liftTree f)).symm
                 (g (Fin.cast (List.length_map (f := liftTree f)) i))
    refine Embed.branch g' ?_ ?_
    · intro i j hij
      have h1 : g (Fin.cast (List.length_map (f := liftTree f)) i) =
                g (Fin.cast (List.length_map (f := liftTree f)) j) := by
        have hv := congrArg Fin.val hij
        exact Fin.ext hv
      have h2 := hg_inj _ _ h1
      have hv2 := congrArg Fin.val h2
      exact Fin.ext hv2
    · intro i
      let i' : Fin cs₁.length := Fin.cast (List.length_map (f := liftTree f)) i
      have h1 : (cs₁.map (liftTree f))[i] = liftTree f cs₁[i'] := by
        simp [i', List.getElem_map]
      have h2 : (cs₂.map (liftTree f))[g' i] = liftTree f cs₂[g i'] := by
        simp [g', i', List.getElem_map]
      rw [h1, h2]
      exact ih i'

/-- Backward direction: injective relabelings reflect Kruskal tree embeddings. -/
theorem embed_of_liftTree_embed {k₁ k₂ : Nat} {f : Fin k₁ → Fin k₂}
    (hf_inj : ∀ a b, f a = f b → a = b)
    {s t : LTree k₁} (h : Embed (liftTree f s) (liftTree f t)) :
    Embed s t := by
  match s, t with
  | .node l₁ cs₁, .node l₂ cs₂ =>
    generalize hs' : liftTree f (.node l₁ cs₁) = s' at h
    generalize ht' : liftTree f (.node l₂ cs₂) = t' at h
    cases h with
    | @descend _ l₂' cs₂' c' hc' hsub =>
      rw [liftTree_node] at ht'
      injection ht' with _ hcs2
      rw [← hcs2] at hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      have _ : (LTree.node l₁ cs₁).size + c.size < (LTree.node l₁ cs₁).size + (LTree.node l₂ cs₂).size :=
        Nat.add_lt_add_left (LTree.size_mem_lt l₂ hc) _
      rw [← hs'] at hsub
      exact Embed.descend hc (embed_of_liftTree_embed hf_inj hsub)
    | @branch l cs₁' cs₂' g hg_inj hg_emb =>
      rw [liftTree_node] at hs' ht'
      injection hs' with hl1 hcs1
      injection ht' with hl2 hcs2
      have hl : l₁ = l₂ := hf_inj l₁ l₂ (hl1.trans hl2.symm)
      subst hl
      subst hcs1
      subst hcs2
      let g' : Fin cs₁.length → Fin cs₂.length :=
        fun i => Fin.cast (List.length_map (f := liftTree f))
                   (g (Fin.cast (List.length_map (f := liftTree f)).symm i))
      refine Embed.branch g' ?_ ?_
      · intro i j hij
        have h1 : g (Fin.cast (List.length_map (f := liftTree f)).symm i) =
                  g (Fin.cast (List.length_map (f := liftTree f)).symm j) := by
          have hv := congrArg Fin.val hij
          exact Fin.ext hv
        have h2 := hg_inj _ _ h1
        have hv2 := congrArg Fin.val h2
        exact Fin.ext hv2
      · intro i
        let i' : Fin (cs₁.map (liftTree f)).length :=
          Fin.cast (List.length_map (f := liftTree f)).symm i
        have hsub := hg_emb i'
        have h1 : (cs₁.map (liftTree f))[i'] = liftTree f cs₁[i] := by
          simp [i', List.getElem_map]
        have h2 : (cs₂.map (liftTree f))[g i'] = liftTree f cs₂[g' i] := by
          simp [g', i', List.getElem_map]
        rw [h1, h2] at hsub
        have _ : cs₁[i].size + cs₂[g' i].size < (LTree.node l₁ cs₁).size + (LTree.node l₁ cs₂).size :=
          Nat.add_lt_add (LTree.size_mem_lt l₁ (List.getElem_mem i.isLt))
                         (LTree.size_mem_lt l₁ (List.getElem_mem (g' i).isLt))
        exact embed_of_liftTree_embed hf_inj hsub
termination_by s.size + t.size

/-- **Exact Embedding Equivalence under Injective Relabeling (`liftTree_embed_iff`)**. -/
theorem liftTree_embed_iff {k₁ k₂ : Nat} {f : Fin k₁ → Fin k₂}
    (hf_inj : ∀ a b, f a = f b → a = b) (s t : LTree k₁) :
    Embed (liftTree f s) (liftTree f t) ↔ Embed s t :=
  ⟨embed_of_liftTree_embed hf_inj, liftTree_embed_of_embed f⟩

/-- **Valid Kruskal Bad Sequences Lift Along Injective Label Maps (`bad_seq_lift`)**. -/
theorem bad_seq_lift {k₁ k₂ : Nat} {f : Fin k₁ → Fin k₂}
    (hf_inj : ∀ a b, f a = f b → a = b)
    {ts : List (LTree k₁)} (hval : IsValidTreeSeq k₁ ts) :
    IsValidTreeSeq k₂ (ts.map (liftTree f)) := by
  constructor
  · intro i hi
    have hi' : i < ts.length := by simpa using hi
    rw [List.getElem_map, liftTree_size]
    exact hval.1 i hi'
  · intro i j hi hj hij hemb
    have hi' : i < ts.length := by simpa using hi
    have hj' : j < ts.length := by simpa using hj
    rw [List.getElem_map, List.getElem_map] at hemb
    exact hval.2 i j hi' hj' hij (embed_of_liftTree_embed hf_inj hemb)

/-- **Finite-Witness Monotonicity in Label Count (`hasValidTreeSeq_mono_labels`)**:
    Purely constructive (ZERO published axioms!). -/
theorem hasValidTreeSeq_mono_labels {k₁ k₂ L : Nat} (hk : k₁ ≤ k₂)
    (h : HasValidTreeSeq k₁ L) : HasValidTreeSeq k₂ L := by
  obtain ⟨ts, hval, hlen⟩ := h
  let f : Fin k₁ → Fin k₂ := Fin.castLE hk
  have hf_inj : ∀ a b : Fin k₁, f a = f b → a = b := fun a b hab => by
    have hv : (f a).val = (f b).val := congrArg Fin.val hab
    exact Fin.ext hv
  refine ⟨ts.map (liftTree f), bad_seq_lift hf_inj hval, ?_⟩
  simpa using hlen

/-- **Monotonicity of `TREE(k)` in the Label Count (`tree_monotone_labels`)**:
    Uses ONLY `kruskal_tree_theorem_1960` (plus standard axioms). -/
theorem tree_monotone_labels {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    TREE k₁ ≤ TREE k₂ := by
  have hex : HasValidTreeSeq k₂ (TREE k₁) :=
    hasValidTreeSeq_mono_labels hk (TREE_spec_exists k₁)
  obtain ⟨ts, hval, hlen⟩ := hex
  have hbnd := TREE_spec_bound k₂ ts hval
  omega

/-- Concrete ordering `TREE 1 = 1 ≤ TREE 2 = 3 < 6 ≤ TREE 3`. -/
theorem tree1_le_tree2_lt_tree3 :
    TREE 1 = 1 ∧ TREE 2 = 3 ∧ TREE 1 ≤ TREE 2 ∧ TREE 2 < TREE 3 := by
  have h1 := TREE_one_eq
  have h2 := TREE_two_eq
  have h6 := six_le_TREE3
  unfold TREE3 at h6
  omega

/-! ## Section 2: Concrete Kernel-Verified Finite Witnesses (`n(1) = 3`, `n(2) ≥ 11`, `TREE(3) ≥ 39`) -/

/-- Exact decidable subsequence checker on `List α` (pure `Init`, zero `native_decide`). -/
def isSubseqBool {α : Type} [DecidableEq α] : List α → List α → Bool
  | [],      _       => true
  | _ :: _,  []      => false
  | a :: xs, b :: ys =>
      if a = b then isSubseqBool xs ys else isSubseqBool (a :: xs) ys

/-- Helper: dropping the head of a subsequence preserves `IsSubseq`. -/
private theorem isSubseq_tail_of_cons {α : Type} {a : α} {xs ys : List α}
    (h : IsSubseq (a :: xs) ys) : IsSubseq xs ys := by
  induction ys generalizing xs with
  | nil => cases h
  | cons b ys ih =>
    cases h with
    | cons_match hs => exact IsSubseq.cons_skip hs
    | cons_skip hs => exact IsSubseq.cons_skip (ih hs)

/-- Soundness of `isSubseqBool`: `IsSubseq xs ys → isSubseqBool xs ys = true`. -/
theorem isSubseqBool_of_isSubseq {α : Type} [DecidableEq α] {xs ys : List α}
    (h : IsSubseq xs ys) : isSubseqBool xs ys = true := by
  induction ys generalizing xs with
  | nil =>
    cases h
    rfl
  | cons b ys ih =>
    cases xs with
    | nil => rfl
    | cons a xs' =>
      simp only [isSubseqBool]
      split
      · rename_i hab
        subst hab
        cases h with
        | cons_match hs => exact ih hs
        | cons_skip hs => exact ih (isSubseq_tail_of_cons hs)
      · rename_i hne
        cases h with
        | cons_match _ => exact absurd rfl hne
        | cons_skip hs => exact ih hs

/-- Concrete checker for `IsBlockBadWord k w` over all pairs `1 ≤ i < j ≤ w.length / 2`. -/
def isBlockBadBool {k : Nat} (w : List (Fin k)) : Bool :=
  let m := w.length / 2
  (List.range' 1 m).all fun i =>
    (List.range' (i + 1) (m - i)).all fun j =>
      !isSubseqBool (block w i) (block w j)

/-- Helper: membership in `List.range' start len`. -/
private theorem mem_range'_of_bounds {s len x : Nat} (h1 : s ≤ x) (h2 : x < s + len) :
    x ∈ List.range' s len := by
  induction len generalizing s with
  | zero => omega
  | succ l ih =>
    simp only [List.range', List.mem_cons]
    by_cases heq : x = s
    · exact Or.inl heq
    · exact Or.inr (ih (by omega) (by omega))

/-- Soundness of `isBlockBadBool`: `isBlockBadBool w = true → IsBlockBadWord k w`. -/
theorem isBlockBadWord_of_bool {k : Nat} {w : List (Fin k)}
    (h : isBlockBadBool w = true) : IsBlockBadWord k w := by
  intro i j hi hij hj hsub
  have hm_i : i < 1 + w.length / 2 := by omega
  have hi_mem : i ∈ List.range' 1 (w.length / 2) := mem_range'_of_bounds hi hm_i
  have hj_mem : j ∈ List.range' (i + 1) (w.length / 2 - i) :=
    mem_range'_of_bounds (by omega) (by omega)
  have h1 := List.all_eq_true.mp h i hi_mem
  have h2 := List.all_eq_true.mp h1 j hj_mem
  have htrue := isSubseqBool_of_isSubseq hsub
  rw [htrue] at h2
  cases h2

/-- Concrete 1-letter maximum block-bad word `[0, 0, 0]` of length `3`. -/
def wordN1 : List (Fin 1) := [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]

/-- **Exact `n(1) ≥ 3` Witness**: `wordN1` has length `3` and is block-bad. -/
theorem n1_exact_witness : IsBlockBadWord 1 wordN1 ∧ wordN1.length = 3 :=
  ⟨isBlockBadWord_of_bool rfl, rfl⟩

/-- **Exact `n(1) ≤ 3` Upper Bound**: every 1-letter block-bad word has length `≤ 3`.
    (Combined with `n1_exact_witness`, this proves `n(1) = 3` exactly!) -/
theorem n1_exact_upper_bound (w : List (Fin 1)) (hw : IsBlockBadWord 1 w) :
    w.length ≤ 3 := by
  by_cases hle : w.length ≤ 3
  · exact hle
  · exfalso
    have h4 : 4 ≤ w.length := by omega
    apply hw 1 2 (by decide) (by decide) (by omega)
    match w, h4 with
    | a :: b :: c :: d :: rest, _ =>
      let z : Fin 1 := ⟨0, by decide⟩
      have ha : a = z := Fin.ext (by omega)
      have hb : b = z := Fin.ext (by omega)
      have hc : c = z := Fin.ext (by omega)
      have hd : d = z := Fin.ext (by omega)
      subst ha; subst hb; subst hc; subst hd
      change IsSubseq [z, z] [z, z, z]
      exact .cons_match (.cons_match (.nil _))

/-- Friedman's famous exact 11-letter 2-alphabet block-bad word `[0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]`. -/
def wordN2 : List (Fin 2) :=
  [ ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩
  , ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩
  , ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩
  ]

/-- **Kernel-Verified `n(2) ≥ 11` Witness** (`rfl`, zero `native_decide`, zero custom axioms!). -/
theorem n2_ge_11_witness : IsBlockBadWord 2 wordN2 ∧ wordN2.length = 11 :=
  ⟨isBlockBadWord_of_bool rfl, rfl⟩

/-- Lifting a block-bad word along any injective alphabet embedding `Fin k₁ → Fin k₂`. -/
private theorem isSubseq_map {α β : Type} (f : α → β) {xs ys : List α}
    (h : IsSubseq xs ys) : IsSubseq (xs.map f) (ys.map f) := by
  induction h with
  | nil _ => exact .nil _
  | cons_match _ ih => exact .cons_match ih
  | cons_skip _ ih => exact .cons_skip ih

theorem isBlockBadWord_map_castLE {k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    {w : List (Fin k₁)} (hw : IsBlockBadWord k₁ w) :
    IsBlockBadWord k₂ (w.map (Fin.castLE hk)) := by
  cases k₁ with
  | zero =>
    intro i j hi hij hj
    cases w with
    | nil => simp at hj; omega
    | cons a _ => exact Fin.elim0 a
  | succ k₁' =>
    let back (x : Fin k₂) : Fin (k₁' + 1) := ⟨x.val % (k₁' + 1), Nat.mod_lt _ (Nat.succ_pos k₁')⟩
    have undo (a : Fin (k₁' + 1)) : back (Fin.castLE hk a) = a :=
      Fin.ext (Nat.mod_eq_of_lt a.isLt)
    intro i j hi hij hj hsub
    apply hw i j hi hij (by simpa using hj)
    have hrest := isSubseq_map back hsub
    simpa [block, ← List.map_take, ← List.map_drop, List.map_map, Function.comp_def, undo] using hrest

/-- Concrete zero-axiom 3-labeled Kruskal sequence of exact length `39` (`14 + 5 * 5`),
    constructed directly from `wordN2` via `CombStartup.markedPrefix`. -/
theorem tree3_has_len_39 : HasValidTreeSeq 3 39 := by
  let v : List (Fin 4) := wordN2.map (Fin.castLE (by decide : 2 ≤ 4))
  have hv_bad : IsBlockBadWord 4 v := isBlockBadWord_map_castLE (by decide) n2_ge_11_witness.1
  refine ⟨markedPrefix v, markedPrefix_valid v hv_bad, ?_⟩
  rw [markedPrefix_length]
  have hlen : v.length = 11 := by simp [v, n2_ge_11_witness.2]
  rw [hlen]

/-- Concrete lower bound `39 ≤ TREE 3` (uses ONLY `kruskal_tree_theorem_1960`). -/
theorem thirtyNine_le_TREE3 : 39 ≤ TREE3 := by
  obtain ⟨ts, hval, hlen⟩ := tree3_has_len_39
  have hbnd := TREE_spec_bound 3 ts hval
  unfold TREE3
  omega

/-! ## Section 3: Exact Alignment & Full `tower 28 < tower 1000 < tower 1006 < A_7198(158386) < n(3) < TREE(3)` Chain -/

/-- Exact identity between `CalculusConversion.tower` and `FriedmanBridge.tower`. -/
theorem tower_eq_friedman (n : Nat) :
    CalculusConversion.tower n = FriedmanBridge.tower n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 ^ CalculusConversion.tower n = 2 ^ FriedmanBridge.tower n
    rw [ih]

/-- Exact identity between `CutEliminationComplexity.iter` and `PublishedAssumptions.iter`. -/
private theorem iter_eq_published (f : Nat → Nat) (n x : Nat) :
    CutEliminationComplexity.iter f n x = PublishedAssumptions.iter f n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (CutEliminationComplexity.iter f n x) = f (PublishedAssumptions.iter f n x)
    rw [ih]

/-- Exact identity between `CutEliminationComplexity.ackA` and `PublishedAssumptions.A_ack`. -/
theorem ackA_eq_A_ack : ∀ k n : Nat,
    CutEliminationComplexity.ackA k n = PublishedAssumptions.A_ack k n
  | 0,     _ => rfl
  | 1,     _ => rfl
  | k + 2, n => by
    change CutEliminationComplexity.iter (CutEliminationComplexity.ackA (k + 1)) n 1 =
           PublishedAssumptions.iter (PublishedAssumptions.A_ack (k + 1)) n 1
    rw [iter_eq_published]
    have hfun : CutEliminationComplexity.ackA (k + 1) = PublishedAssumptions.A_ack (k + 1) :=
      funext (ackA_eq_A_ack (k + 1))
    rw [hfun]

/-- **Zero-Published-Axiom Quantitative Chain (`protocol_c_budget_lt_A7198`)**:
    Proves purely constructively (`[propext, Quot.sound]` only — ZERO published axioms!):
    `tower 28 < tower 1000 < tower 1006 < ackA 7198 158386`. -/
theorem protocol_c_budget_lt_A7198 :
    CalculusConversion.tower 28 < CalculusConversion.tower 1000 ∧
    CalculusConversion.tower 1000 < CalculusConversion.tower 1006 ∧
    CalculusConversion.tower 1006 < ackA 7198 158386 := by
  have h1 : CalculusConversion.tower 28 < CalculusConversion.tower 1000 :=
    CalculusConversion.tower_strictMono (by decide : 28 < 1000)
  have h2 : CalculusConversion.tower 1000 < CalculusConversion.tower 1006 :=
    CalculusConversion.tower_strictMono (by decide : 1000 < 1006)
  have h3a : CalculusConversion.tower 1006 = ackA 3 1006 := (ackA_three 1006).symm
  have h3b : ackA 3 1006 < ackA 4 1006 := ackA_three_lt_four (by decide : 3 ≤ 1006)
  have h3c : ackA 4 1006 ≤ ackA 4 158386 := ackA_mono_right 4 (by decide : 1006 ≤ 158386)
  have h3d : ackA 4 158386 ≤ ackA 7198 158386 :=
    ackA_mono_left (by decide : 4 ≤ 7198) (by decide : 1 ≤ 158386)
  have h3 : CalculusConversion.tower 1006 < ackA 7198 158386 := by
    rw [h3a]
    exact Nat.lt_of_lt_of_le h3b (Nat.le_trans h3c h3d)
  exact ⟨h1, h2, h3⟩

/-- **Zero-Published-Axiom 3-Letter Block-Bad Word → Valid `LTree 3` Sequence Bridge**:
    Every 3-letter block-bad word `w` produces a valid 3-labeled Kruskal sequence of length
    `14 + 5 * (w.length / 2) > w.length`, hence `HasValidTreeSeq 3 (w.length + 1)`. -/
theorem valid_tree3_seq_gt_blockBadWord3 {w : List (Fin 3)} (hw : IsBlockBadWord 3 w) :
    HasValidTreeSeq 3 (14 + 5 * (w.length / 2)) ∧ HasValidTreeSeq 3 (w.length + 1) := by
  let v : List (Fin 4) := w.map Fin.castSucc
  have hv_bad : IsBlockBadWord 4 v := lift_three_to_four hw
  have hval : IsValidTreeSeq 3 (markedPrefix v) := markedPrefix_valid v hv_bad
  have hlen : (markedPrefix v).length = 14 + 5 * (w.length / 2) := by
    rw [markedPrefix_length]
    simp [v]
  have hbig : HasValidTreeSeq 3 (14 + 5 * (w.length / 2)) := ⟨markedPrefix v, hval, hlen⟩
  have hle : w.length + 1 ≤ 14 + 5 * (w.length / 2) := by omega
  exact ⟨hbig, hbig.mono hle⟩

/-- **Witnessed `n(3) < TREE(3)` Chain** (from `friedman_2001_n3_lower_bound` + `kruskal_tree_theorem_1960` ONLY):
    There exists a 3-letter block-bad word `w` satisfying
    `ackA 7198 158386 < w.length ∧ w.length < TREE3`. -/
theorem exists_n3_word_lt_TREE3 :
    ∃ w : List (Fin 3), IsBlockBadWord 3 w ∧ ackA 7198 158386 < w.length ∧ w.length < TREE3 := by
  obtain ⟨w, hw, hlen⟩ := friedman_2001_n3_lower_bound
  rw [← ackA_eq_A_ack] at hlen
  have hseq := (valid_tree3_seq_gt_blockBadWord3 hw).2
  have hlt : w.length < TREE3 := (lt_TREE_iff 3 w.length).mpr hseq
  exact ⟨w, hw, hlen, hlt⟩

/-- **Complete Quantitative Chain (`protocol_c_full_chain_lt_TREE3`)**:
    `tower 28 < tower 1000 < tower 1006 < A_7198(158386) < TREE(3)`.
    Strictly depends ONLY on `{propext, Classical.choice, Quot.sound,
    kruskal_tree_theorem_1960, friedman_2001_n3_lower_bound}` — ZERO `n(4)`, ZERO FOM #271–#273! -/
theorem protocol_c_full_chain_lt_TREE3 :
    CalculusConversion.tower 28 < CalculusConversion.tower 1000 ∧
    CalculusConversion.tower 1000 < CalculusConversion.tower 1006 ∧
    CalculusConversion.tower 1006 < ackA 7198 158386 ∧
    ackA 7198 158386 < TREE3 ∧
    CalculusConversion.tower 1006 < TREE3 := by
  have ⟨h1, h2, h3⟩ := protocol_c_budget_lt_A7198
  obtain ⟨_, _, hA_lt_w, hw_lt_T⟩ := exists_n3_word_lt_TREE3
  have h4 : ackA 7198 158386 < TREE3 := Nat.lt_trans hA_lt_w hw_lt_T
  exact ⟨h1, h2, h3, h4, Nat.lt_trans h3 h4⟩

end ProtocolC.FriedmanN3AndTree3UpperBounds
