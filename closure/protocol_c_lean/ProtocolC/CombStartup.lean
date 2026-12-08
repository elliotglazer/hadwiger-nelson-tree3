/-
Copyright (c) 2026 Hadwiger-Nelson Protocol C Formalization Team (PC-5b).
Pure Lean 4 (`Init` only — zero Mathlib, zero custom axioms, zero `sorry`, zero `native_decide`).

Complete formal proof of Section 3.5 (`CombStartupAndPaddingContract` in `ProtocolC.FriedmanBridge`):
1. Kernel-verified sound boolean embedding checker `embedBool` (`Embed t₁ t₂ → embedBool t₁ t₂ = true`).
2. The 14-tree 3-label starter prefix `starter14` (sizes `[1,2,3,4,5,6,7,7,9,8,7,6,5,4]`)
   and 4-tooth antichain `teeth`, with `starter14_valid : IsValidTreeSeq 3 starter14`.
3. The 5-comb encoding `comb w h` (`size = 5 * w.length + h`) of any 4-letter block-bad word `w`
   (`IsBlockBadWord 4 w`), proving:
   - `starter_not_embed_comb` (repaired FOM #272 nonterminal-`c2` & unique-terminal-`c2` invariants),
   - `comb_embed_implies_subseq_and_tail`,
   - `markedPrefix_valid : IsValidTreeSeq 3 (markedPrefix w)` of exact length `14 + 5 * (w.length / 2)`.
4. Guarded-tree all-`c1` PR-padding (`guarded`, `enumerateBlock`, `buildBlocks`):
   - `guarded_embed_payload` (distinct payload separation),
   - `guarded_embed_same_payload_lex` (same-payload reverse-lexicographic badness via pigeonhole),
   - `enumerateBlock` length, vector-length, strict `revLexGt` descent, and coordinate-cap invariants,
   - `combStartupAndPadding_proved : CombStartupAndPaddingContract` (ZERO custom axioms!).
5. Unconditional composition corollaries discharging `CombStartupAndPaddingContract` directly in
   `ProtocolC.FriedmanBridge`.
-/

import ProtocolC.Tree3Def
import ProtocolC.PublishedAssumptions
import ProtocolC.FriedmanBridge

namespace ProtocolC.CombStartup

open ProtocolC.Tree3Def
open ProtocolC.PublishedAssumptions
open ProtocolC.FriedmanBridge

/-! ### Part 1: Sound Boolean Embedding Checker & Label-Counting Invariants -/

/-- Index-shifting helper for `List.eraseIdx` (matches `Tree3Def.Embed.sum_le_of_inj`). -/
private theorem fin_inj_eraseIdx {α : Type} {xs ys : List α} {x : α}
    (f : Fin (x :: xs).length → Fin ys.length)
    (hf_inj : ∀ i j, f i = f j → i = j) :
    let idx0 := f ⟨0, Nat.zero_lt_succ _⟩
    ∃ g : Fin xs.length → Fin (ys.eraseIdx idx0.val).length,
      (∀ i j, g i = g j → i = j) ∧
      (∀ i : Fin xs.length, (ys.eraseIdx idx0.val)[g i] = ys[f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩]) := by
  intro idx0
  have hys'_len : (ys.eraseIdx idx0.val).length = ys.length - 1 := by
    simp [List.length_eraseIdx, idx0.isLt]
  let g : Fin xs.length → Fin (ys.eraseIdx idx0.val).length := fun i =>
    let j := f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    if hlt : j.val < idx0.val then
      ⟨j.val, by omega⟩
    else
      ⟨j.val - 1, by
        have hne : j.val ≠ idx0.val := by
          intro heq
          have h0 := hf_inj ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩ (Fin.ext heq)
          have : i.val + 1 = 0 := congrArg Fin.val h0
          omega
        omega⟩
  have hg_val : ∀ i : Fin xs.length,
      (g i).val = if (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val < idx0.val
        then (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val
        else (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val - 1 := by
    intro i
    dsimp only [g]
    split <;> rfl
  refine ⟨g, ?_, ?_⟩
  · intro i₁ i₂ hEq
    have hval : (g i₁).val = (g i₂).val := congrArg Fin.val hEq
    rw [hg_val i₁, hg_val i₂] at hval
    let j₁ := f ⟨i₁.val + 1, Nat.succ_lt_succ i₁.isLt⟩
    let j₂ := f ⟨i₂.val + 1, Nat.succ_lt_succ i₂.isLt⟩
    have hne₁ : j₁.val ≠ idx0.val := by
      intro heq
      have h0 := hf_inj ⟨i₁.val + 1, Nat.succ_lt_succ i₁.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩ (Fin.ext heq)
      have : i₁.val + 1 = 0 := congrArg Fin.val h0
      omega
    have hne₂ : j₂.val ≠ idx0.val := by
      intro heq
      have h0 := hf_inj ⟨i₂.val + 1, Nat.succ_lt_succ i₂.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩ (Fin.ext heq)
      have : i₂.val + 1 = 0 := congrArg Fin.val h0
      omega
    have hj_eq : j₁.val = j₂.val := by
      change (if j₁.val < idx0.val then j₁.val else j₁.val - 1) =
             (if j₂.val < idx0.val then j₂.val else j₂.val - 1) at hval
      by_cases h1 : j₁.val < idx0.val <;> by_cases h2 : j₂.val < idx0.val
      · simp [h1, h2] at hval; omega
      · simp [h1, h2] at hval; omega
      · simp [h1, h2] at hval; omega
      · simp [h1, h2] at hval; omega
    have hfin := hf_inj ⟨i₁.val + 1, Nat.succ_lt_succ i₁.isLt⟩ ⟨i₂.val + 1, Nat.succ_lt_succ i₂.isLt⟩ (Fin.ext hj_eq)
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val hfin))
  · intro i
    let j := f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hne : j.val ≠ idx0.val := by
      intro heq
      have h0 := hf_inj ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩ (Fin.ext heq)
      have : i.val + 1 = 0 := congrArg Fin.val h0
      omega
    change (ys.eraseIdx idx0.val)[(g i).val]'((g i).isLt) = ys[j.val]'(j.isLt)
    rw [List.getElem_eraseIdx]
    have hv : (g i).val = if j.val < idx0.val then j.val else j.val - 1 := hg_val i
    by_cases hlt : j.val < idx0.val
    · have hv' : (g i).val = j.val := by rw [hv]; simp [hlt]
      simp [hv', hlt]
    · have hv' : (g i).val = j.val - 1 := by rw [hv]; simp [hlt]
      have hge : ¬ ((g i).val < idx0.val) := by omega
      have hplus : (g i).val + 1 = j.val := by omega
      simp [hge, hplus]

/-- Try matching a child list `cs₁` injectively into `cs₂` using predicate `p`. -/
def matchForestGo {α : Type} (p : α → α → Bool) (recF : List α → Bool)
    (x : α) (ys : List α) : Nat → List α → Bool
  | _, [] => false
  | idx, y :: rest =>
    (p x y && recF (ys.eraseIdx idx)) || matchForestGo p recF x ys (idx + 1) rest

def matchForest {α : Type} (p : α → α → Bool) : List α → List α → Bool
  | [], _ => true
  | x :: xs, ys => matchForestGo p (matchForest p xs) x ys 0 ys

private theorem matchForestGo_true {α : Type} (p : α → α → Bool) (recF : List α → Bool)
    (x : α) (ys : List α) :
    ∀ (off : Nat) (rem : List α) (k : Nat) (hk : k < rem.length),
      p x rem[k] = true →
      recF (ys.eraseIdx (off + k)) = true →
      matchForestGo p recF x ys off rem = true := by
  intro off rem
  induction rem generalizing off with
  | nil => intro k hk; simp at hk
  | cons y rest ih =>
    intro k hk hpx hrec
    cases k with
    | zero =>
      simp only [matchForestGo, Nat.add_zero] at hrec ⊢
      simp only [List.getElem_cons_zero] at hpx
      rw [hpx, hrec]
      rfl
    | succ k' =>
      simp only [matchForestGo]
      simp only [List.getElem_cons_succ] at hpx
      have hrec' : recF (ys.eraseIdx ((off + 1) + k')) = true := by
        have heq : (off + 1) + k' = off + (k' + 1) := by omega
        rw [heq]; exact hrec
      have htail := ih (off + 1) k' (by simp at hk; omega) hpx hrec'
      rw [htail]
      simp

theorem matchForest_of_inj {α : Type} (p : α → α → Bool) :
    ∀ (xs ys : List α) (f : Fin xs.length → Fin ys.length),
      (∀ i j, f i = f j → i = j) →
      (∀ i : Fin xs.length, p xs[i] ys[f i] = true) →
      matchForest p xs ys = true := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _; rfl
  | cons x xs ih =>
    intro ys f hf_inj hp
    let idx0 := f ⟨0, Nat.zero_lt_succ _⟩
    obtain ⟨g, hg_inj, hg_eq⟩ := fin_inj_eraseIdx f hf_inj
    have hpx : p x ys[idx0.val] = true := hp ⟨0, Nat.zero_lt_succ _⟩
    have hrec : matchForest p xs (ys.eraseIdx idx0.val) = true := by
      refine ih (ys.eraseIdx idx0.val) g hg_inj ?_
      intro i
      rw [hg_eq i]
      exact hp ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    simp only [matchForest]
    have h0 : 0 + idx0.val = idx0.val := Nat.zero_add _
    exact matchForestGo_true p (matchForest p xs) x ys 0 ys idx0.val idx0.isLt hpx (h0.symm ▸ hrec)

/-- Fuel-indexed sound computable boolean checker for Kruskal tree embedding `Embed`. -/
def embedBoolFuel {k : Nat} : Nat → LTree k → LTree k → Bool
  | 0, _, _ => false
  | fuel + 1, .node l₁ cs₁, .node l₂ cs₂ =>
    cs₂.any (fun c => embedBoolFuel fuel (.node l₁ cs₁) c) ||
    (decide (l₁ = l₂) && matchForest (embedBoolFuel fuel) cs₁ cs₂)

/-- Computable boolean embedding checker with sufficient fuel `t₂.size`. -/
def embedBool {k : Nat} (t₁ t₂ : LTree k) : Bool :=
  embedBoolFuel t₂.size t₁ t₂

private theorem embedBoolFuel_of_embed {k : Nat} :
    ∀ (fuel : Nat) {t₁ t₂ : LTree k}, t₂.size ≤ fuel → Embed t₁ t₂ →
      embedBoolFuel fuel t₁ t₂ = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro t₁ t₂ hle _
    have := LTree.size_pos t₂
    omega
  | succ fuel ih =>
    intro t₁ t₂ hle h
    match t₁, t₂, h with
    | .node l₁ cs₁, .node l₂ cs₂, .descend (c := c) hc hsub =>
      have hlt : c.size < (LTree.node l₂ cs₂).size := LTree.size_mem_lt l₂ hc
      have hsub_b : embedBoolFuel fuel (.node l₁ cs₁) c = true := ih (by omega) hsub
      have hany : cs₂.any (fun x => embedBoolFuel fuel (.node l₁ cs₁) x) = true :=
        List.any_eq_true.mpr ⟨c, hc, hsub_b⟩
      simp only [embedBoolFuel, hany, Bool.true_or]
    | .node l cs₁, .node _ cs₂, .branch f hf_inj hf_emb =>
      have hm : matchForest (embedBoolFuel fuel) cs₁ cs₂ = true := by
        refine matchForest_of_inj (embedBoolFuel fuel) cs₁ cs₂ f hf_inj ?_
        intro i
        have hlt : cs₂[f i].size < (LTree.node l cs₂).size :=
          LTree.size_mem_lt l (List.getElem_mem (f i).isLt)
        exact ih (by omega) (hf_emb i)
      simp only [embedBoolFuel, decide_true, hm, Bool.and_true, Bool.or_true]

/-- Soundness of `embedBool`: if `Embed t₁ t₂`, then `embedBool t₁ t₂ = true`.
    Thus `embedBool t₁ t₂ = false` (discharged by kernel `rfl`, ZERO `native_decide`) proves `¬ Embed t₁ t₂`. -/
theorem embedBool_of_embed {k : Nat} {t₁ t₂ : LTree k} (h : Embed t₁ t₂) :
    embedBool t₁ t₂ = true :=
  embedBoolFuel_of_embed t₂.size (Nat.le_refl _) h

theorem not_embed_of_embedBool_false {k : Nat} {t₁ t₂ : LTree k}
    (hf : embedBool t₁ t₂ = false) : ¬ Embed t₁ t₂ := by
  intro h
  have ht := embedBool_of_embed h
  rw [hf] at ht
  cases ht

/-- Count occurrences of label `a` in tree `t`. -/
def countLabel {k : Nat} (a : Fin k) : LTree k → Nat
  | .node l cs => (if l = a then 1 else 0) + countLabelList a cs
where
  countLabelList {k : Nat} (a : Fin k) : List (LTree k) → Nat
    | [] => 0
    | t :: ts => countLabel a t + countLabelList a ts

private theorem countLabelList_eq_map_sum {k : Nat} (a : Fin k) (cs : List (LTree k)) :
    countLabel.countLabelList a cs = (cs.map (countLabel a)).sum := by
  induction cs with
  | nil => rfl
  | cons x xs ih => simp [countLabel.countLabelList, ih]

private theorem countLabel_mem_le {k : Nat} (a l : Fin k) {cs : List (LTree k)} {c : LTree k}
    (hc : c ∈ cs) : countLabel a c ≤ countLabel a (.node l cs) := by
  have hle : ∀ {ts : List (LTree k)}, c ∈ ts → countLabel a c ≤ countLabel.countLabelList a ts := by
    intro ts hmem
    induction ts with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [List.mem_cons] at hmem
      simp only [countLabel.countLabelList]
      rcases hmem with rfl | htail
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih htail) (Nat.le_add_left _ _)
  have h1 := hle hc
  simp only [countLabel]
  omega

/-- Helper: sum of a function over a list bounded via an injection into another list. -/
private theorem sum_le_of_inj_gen {α : Type} (w : α → Nat) :
    ∀ (xs ys : List α) (f : Fin xs.length → Fin ys.length),
      (∀ i j, f i = f j → i = j) →
      (∀ i, w xs[i] ≤ w ys[f i]) →
      (xs.map w).sum ≤ (ys.map w).sum := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _; simp
  | cons x xs ih =>
    intro ys f hf_inj hf_le
    let idx0 := f ⟨0, Nat.zero_lt_succ _⟩
    obtain ⟨g, hg_inj, hg_eq⟩ := fin_inj_eraseIdx f hf_inj
    have htail : (xs.map w).sum ≤ ((ys.eraseIdx idx0.val).map w).sum := by
      refine ih (ys.eraseIdx idx0.val) g hg_inj ?_
      intro i
      rw [hg_eq i]
      exact hf_le ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hhead : w x ≤ w ys[idx0.val] := hf_le ⟨0, Nat.zero_lt_succ _⟩
    have hsum_split : ∀ (l : List α) (n : Nat) (hn : n < l.length),
        (l.map w).sum = w l[n] + ((l.eraseIdx n).map w).sum := by
      intro l
      induction l with
      | nil => intro n hn; simp at hn
      | cons a as iha =>
        intro n hn
        cases n with
        | zero => simp [List.eraseIdx]
        | succ m =>
          simp only [List.map_cons, List.sum_cons, List.getElem_cons_succ, List.eraseIdx_cons_succ]
          have := iha m (Nat.lt_of_succ_lt_succ hn)
          omega
    have hsplit := hsum_split ys idx0.val idx0.isLt
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Kruskal embedding is monotone in label counts (`countLabel a t₁ ≤ countLabel a t₂`). -/
theorem countLabel_le_of_embed {k : Nat} (a : Fin k) {t₁ t₂ : LTree k} (h : Embed t₁ t₂) :
    countLabel a t₁ ≤ countLabel a t₂ := by
  match t₁, t₂, h with
  | t₁, .node l₂ cs₂, .descend (c := c) hc hsub =>
    have _ : c.size < (LTree.node l₂ cs₂).size := LTree.size_mem_lt l₂ hc
    exact Nat.le_trans (countLabel_le_of_embed a hsub) (countLabel_mem_le a l₂ hc)
  | .node l cs₁, .node _ cs₂, .branch f hf_inj hf_emb =>
    simp only [countLabel, countLabelList_eq_map_sum]
    have hstep : ∀ i : Fin cs₁.length, countLabel a cs₁[i] ≤ countLabel a cs₂[f i] := by
      intro i
      have _ : cs₂[f i].size < (LTree.node l cs₂).size :=
        LTree.size_mem_lt l (List.getElem_mem (f i).isLt)
      exact countLabel_le_of_embed a (hf_emb i)
    have hsum := sum_le_of_inj_gen (countLabel a) cs₁ cs₂ f hf_inj hstep
    omega
termination_by t₂.size

/-- Predicate that `t` contains a non-leaf vertex (one with `children ≠ []`) labeled `a`. -/
def hasNonLeafLabel {k : Nat} (a : Fin k) : LTree k → Prop
  | .node l cs => (l = a ∧ cs ≠ []) ∨ hasNonLeafList a cs
where
  hasNonLeafList {k : Nat} (a : Fin k) : List (LTree k) → Prop
    | [] => False
    | t :: ts => hasNonLeafLabel a t ∨ hasNonLeafList a ts

theorem hasNonLeafList_iff {k : Nat} (a : Fin k) (cs : List (LTree k)) :
    hasNonLeafLabel.hasNonLeafList a cs ↔ ∃ c ∈ cs, hasNonLeafLabel a c := by
  induction cs with
  | nil => simp [hasNonLeafLabel.hasNonLeafList]
  | cons x xs ih => simp [hasNonLeafLabel.hasNonLeafList, ih]

theorem hasNonLeafLabel_node_iff {k : Nat} (a l : Fin k) (cs : List (LTree k)) :
    hasNonLeafLabel a (.node l cs) ↔ (l = a ∧ cs ≠ []) ∨ ∃ c ∈ cs, hasNonLeafLabel a c := by
  simp [hasNonLeafLabel, hasNonLeafList_iff]

/-- Kruskal embedding preserves existence of a non-leaf vertex with label `a`. -/
theorem hasNonLeafLabel_mono {k : Nat} (a : Fin k) {t₁ t₂ : LTree k}
    (h : Embed t₁ t₂) (ha : hasNonLeafLabel a t₁) : hasNonLeafLabel a t₂ := by
  match t₁, t₂, h with
  | t₁, .node l₂ cs₂, .descend (c := c) hc hsub =>
    have _ : c.size < (LTree.node l₂ cs₂).size := LTree.size_mem_lt l₂ hc
    rw [hasNonLeafLabel_node_iff]
    exact Or.inr ⟨c, hc, hasNonLeafLabel_mono a hsub ha⟩
  | .node l cs₁, .node _ cs₂, .branch f _ hf_emb =>
    rw [hasNonLeafLabel_node_iff] at ha ⊢
    rcases ha with ⟨rfl, hne⟩ | ⟨c, hc, hca⟩
    · left
      refine ⟨rfl, ?_⟩
      intro hcs₂
      subst hcs₂
      cases cs₁ with
      | nil => exact hne rfl
      | cons _ _ => exact Nat.not_lt_zero _ (f ⟨0, Nat.zero_lt_succ _⟩).isLt
    · obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hc
      have _ : cs₂[f ⟨idx, hlt⟩].size < (LTree.node l cs₂).size :=
        LTree.size_mem_lt l (List.getElem_mem (f ⟨idx, hlt⟩).isLt)
      exact Or.inr ⟨cs₂[f ⟨idx, hlt⟩], List.getElem_mem (f ⟨idx, hlt⟩).isLt,
        hasNonLeafLabel_mono a (hf_emb ⟨idx, hlt⟩) hca⟩
termination_by t₂.size

/-- Maximum outdegree check: a tree where every vertex has at most 1 child. -/
def isPath {k : Nat} : LTree k → Prop
  | .node _ [] => True
  | .node _ [c] => isPath c
  | .node _ (_ :: _ :: _) => False

theorem not_embed_branch2_into_path {k : Nat} {l : Fin k} {a b : LTree k} {rest : List (LTree k)}
    {t : LTree k} (hp : isPath t) (hemb : Embed (.node l (a :: b :: rest)) t) : False := by
  match t, hp, hemb with
  | .node _ [], _, .descend hc _ => cases hc
  | .node _ [], _, .branch f _ _ =>
    exact Nat.not_lt_zero _ (f ⟨0, Nat.zero_lt_succ _⟩).isLt
  | .node l₂ [c], hp_c, .descend (c := c') hc hsub =>
    have hlt : c'.size < (LTree.node l₂ [c]).size := LTree.size_mem_lt l₂ hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [hc] at hsub
    have hp' : isPath c := hp_c
    have hlt' : c.size < (LTree.node l₂ [c]).size := hc ▸ hlt
    exact not_embed_branch2_into_path hp' hsub
  | .node _ [c], _, .branch f hf_inj _ =>
    have hlen : [c].length = 1 := rfl
    have h0 : (f ⟨0, by simp⟩).val = 0 := by have := (f ⟨0, by simp⟩).isLt; omega
    have h1 : (f ⟨1, by simp⟩).val = 0 := by have := (f ⟨1, by simp⟩).isLt; omega
    have heq := hf_inj ⟨0, by simp⟩ ⟨1, by simp⟩ (Fin.ext (by omega))
    have : (0 : Nat) = 1 := congrArg Fin.val heq
    omega
  | .node _ (_ :: _ :: _), hp_f, _ => exact hp_f
termination_by t.size

/-! ### Part 2: Labels, Paths, 4 Teeth, and the 14 Starter Trees (`tree3-comb-startup.py`) -/

/-- The three labels in `Fin 3`: `c1` ("white"/1), `c2` ("black"/2), `c3` ("red"/3). -/
def c1 : Fin 3 := ⟨0, by decide⟩
def c2 : Fin 3 := ⟨1, by decide⟩
def c3 : Fin 3 := ⟨2, by decide⟩

def white : LTree 3 := .node c1 []
def black : LTree 3 := .node c2 []
def red   : LTree 3 := .node c3 []

/-- Path of `n` vertices all labeled `c1` (for `n ≥ 1`; `path1 0 = white` by convention). -/
def path1 : Nat → LTree 3
  | 0 => white
  | 1 => white
  | n + 2 => .node c1 [path1 (n + 1)]

theorem path1_size (n : Nat) (hn : 1 ≤ n) : (path1 n).size = n := by
  match n with
  | 0 => omega
  | 1 => rfl
  | n + 2 =>
    simp only [path1, LTree.size, LTree.size.sizeList]
    have ih := path1_size (n + 1) (by omega)
    omega

theorem path1_only_c1 (n : Nat) : ∀ a : Fin 3, (path1 n).hasLabel a → a = c1 := by
  match n with
  | 0 =>
    intro a ha
    rw [path1, white, LTree.hasLabel_node_iff] at ha
    rcases ha with rfl | ⟨_, hc, _⟩
    · rfl
    · cases hc
  | 1 =>
    intro a ha
    rw [path1, white, LTree.hasLabel_node_iff] at ha
    rcases ha with rfl | ⟨_, hc, _⟩
    · rfl
    · cases hc
  | n + 2 =>
    intro a ha
    rw [path1, LTree.hasLabel_node_iff] at ha
    rcases ha with rfl | ⟨c, hc, hca⟩
    · rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact path1_only_c1 (n + 1) a hca

/-- Four 4-vertex all-`c1` teeth forming a strict Kruskal antichain (`tree3-comb-startup.py:41-42`). -/
def teeth : Fin 4 → LTree 3
  | ⟨0, _⟩ => path1 4
  | ⟨1, _⟩ => .node c1 [white, white, white]
  | ⟨2, _⟩ => .node c1 [white, .node c1 [white]]
  | ⟨3, _⟩ => .node c1 [.node c1 [white, white]]

theorem teeth_size (a : Fin 4) : (teeth a).size = 4 := by
  rcases a with ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | v
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem teeth_only_c1 (a : Fin 4) : ∀ l : Fin 3, (teeth a).hasLabel l → l = c1 := by
  rcases a with ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | v
  · exact path1_only_c1 4
  · intro l hl
    simp [teeth, white, LTree.hasLabel, LTree.hasLabel.hasLabelList] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> rfl
  · intro l hl
    simp [teeth, white, LTree.hasLabel, LTree.hasLabel.hasLabelList] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> rfl
  · intro l hl
    simp [teeth, white, LTree.hasLabel, LTree.hasLabel.hasLabelList] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> rfl
  · omega

theorem teeth_no_c2 (a : Fin 4) : ¬ (teeth a).hasLabel c2 := by
  intro h
  have := teeth_only_c1 a c2 h
  have : (1 : Nat) = 0 := congrArg Fin.val this
  omega

theorem teeth_no_c3 (a : Fin 4) : ¬ (teeth a).hasLabel c3 := by
  intro h
  have := teeth_only_c1 a c3 h
  have : (2 : Nat) = 0 := congrArg Fin.val this
  omega

theorem teeth_count_c2 (a : Fin 4) : countLabel c2 (teeth a) = 0 := by
  rcases a with ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | v
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem teeth_no_nonLeaf_c2 (a : Fin 4) : ¬ hasNonLeafLabel c2 (teeth a) := by
  rcases a with ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | v
  · simp [teeth, path1, white, hasNonLeafLabel, hasNonLeafLabel.hasNonLeafList, c1, c2]
  · simp [teeth, white, hasNonLeafLabel, hasNonLeafLabel.hasNonLeafList, c1, c2]
  · simp [teeth, white, hasNonLeafLabel, hasNonLeafLabel.hasNonLeafList, c1, c2]
  · simp [teeth, white, hasNonLeafLabel, hasNonLeafLabel.hasNonLeafList, c1, c2]
  · omega

/-- The 4 teeth form a strict antichain (checked in Lean kernel via `embedBool`, ZERO `native_decide`). -/
theorem teeth_antichain (a b : Fin 4) (h : Embed (teeth a) (teeth b)) : a = b := by
  have hb : embedBool (teeth a) (teeth b) = true := embedBool_of_embed h
  rcases a with ⟨va, hva⟩
  rcases b with ⟨vb, hvb⟩
  rcases va with _ | _ | _ | _ | va <;> rcases vb with _ | _ | _ | _ | vb
  all_goals first
    | rfl
    | omega
    | (exfalso; exact Bool.noConfusion (Eq.trans (by rfl : embedBool _ _ = false).symm hb))

/-- Exact 14-tree starter prefix (`tree3-comb-startup.py:45-49`),
    sizes `[1, 2, 3, 4, 5, 6, 7, 7, 9, 8, 7, 6, 5, 4]`. -/
def starter14 : List (LTree 3) :=
  [ red
  , .node c2 [black]
  , .node c2 [white, white]
  , .node c2 [path1 3]
  , .node c1 [black, black, black, black]
  , .node c1 [black, black, black, path1 2]
  , .node c1 [black, black, teeth ⟨1, by decide⟩]
  , .node c1 [black, black, teeth ⟨2, by decide⟩]
  , .node c1 [black, black, path1 6]
  , .node c1 [black, black, path1 5]
  , .node c1 [black, black, path1 4]
  , .node c1 [black, black, path1 3]
  , .node c1 [black, black, path1 2]
  , .node c1 [black, black, path1 1]
  ]

theorem starter14_length : starter14.length = 14 := rfl

/-- Decidable check for size bounds of a concrete list. -/
private def checkSizes (ts : List (LTree 3)) : Bool :=
  (List.range ts.length).all fun i =>
    if h : i < ts.length then decide ((ts[i]'h).size ≤ i + 1) else true

/-- Decidable check for all pairwise `i < j` non-embeddings via `embedBool`. -/
private def checkPairsBad (ts : List (LTree 3)) : Bool :=
  (List.range ts.length).all fun i =>
    (List.range ts.length).all fun j =>
      if h : i < j ∧ j < ts.length then
        !(embedBool (ts[i]'(Nat.lt_trans h.1 h.2)) (ts[j]'h.2))
      else true

private theorem valid_of_checks (ts : List (LTree 3))
    (hs : checkSizes ts = true) (hp : checkPairsBad ts = true) :
    IsValidTreeSeq 3 ts := by
  constructor
  · intro i hi
    have hmem : i ∈ List.range ts.length := List.mem_range.mpr hi
    have h1 := List.all_eq_true.mp hs i hmem
    simp only [hi, dite_true, decide_eq_true_eq] at h1
    exact h1
  · intro i j hi hj hij
    have hi_mem : i ∈ List.range ts.length := List.mem_range.mpr hi
    have hj_mem : j ∈ List.range ts.length := List.mem_range.mpr hj
    have h1 := List.all_eq_true.mp hp i hi_mem
    have h2 := List.all_eq_true.mp h1 j hj_mem
    simp only [hij, hj, and_self, dite_true, Bool.not_eq_true'] at h2
    exact not_embed_of_embedBool_false h2

/-- Kernel-checked proof that `starter14` is a valid 14-tree Kruskal sequence (ZERO `native_decide`!). -/
theorem starter14_valid : IsValidTreeSeq 3 starter14 :=
  valid_of_checks starter14 rfl rfl

/-- Every starter tree has either label `c3`, ≥ 2 copies of `c2`, or a non-leaf `c2` vertex. -/
theorem starter14_obstruction (t : LTree 3) (ht : t ∈ starter14) :
    t.hasLabel c3 ∨ 2 ≤ countLabel c2 t ∨ hasNonLeafLabel c2 t := by
  simp only [starter14, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; simp [red, LTree.hasLabel]
  · right; left; decide
  · right; right; simp [hasNonLeafLabel]
  · right; right; simp [hasNonLeafLabel]
  · right; left; decide
  · right; left; decide
  · right; left; decide
  · right; left; decide
  · right; left; decide
  · right; left; decide
  · right; left; decide
  · right; left; decide
  · right; left; decide
  · right; left; decide

/-- Every starter tree contains either `c2` or `c3` (hence cannot embed into any all-`c1` tree). -/
theorem starter14_has_c2_or_c3 (t : LTree 3) (ht : t ∈ starter14) :
    t.hasLabel c2 ∨ t.hasLabel c3 := by
  simp only [starter14, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right; simp [red, LTree.hasLabel]
  · left; simp [LTree.hasLabel]
  · left; simp [LTree.hasLabel]
  · left; simp [LTree.hasLabel]
  · left; simp [black, LTree.hasLabel, LTree.hasLabel.hasLabelList]
  · left; simp [black, LTree.hasLabel, LTree.hasLabel.hasLabelList]
  · left; simp [black, LTree.hasLabel, LTree.hasLabel.hasLabelList]
  · left; simp [black, LTree.hasLabel, LTree.hasLabel.hasLabelList]
  · left; simp [black, LTree.hasLabel, LTree.hasLabel.hasLabelList]
  · left; simp [black, LTree.hasLabel, LTree.hasLabel.hasLabelList]
  · left; simp [black, LTree.hasLabel, LTree.hasLabel.hasLabelList]
  · left; simp [black, LTree.hasLabel, LTree.hasLabel.hasLabelList]
  · left; simp [black, LTree.hasLabel, LTree.hasLabel.hasLabelList]
  · left; simp [black, LTree.hasLabel, LTree.hasLabel.hasLabelList]

/-! ### Part 3: The 5-Comb Encoding `comb` and Marked 3-Label Prefix `markedPrefix` -/

/-- Inactive tail of a comb: `h - 1` spine vertices of `c1` ending in a unique leaf `c2`. -/
def tailTree : Nat → LTree 3
  | 0 => black
  | 1 => black
  | h + 2 => .node c1 [tailTree (h + 1)]

theorem tailTree_size (h : Nat) (hh : 1 ≤ h) : (tailTree h).size = h := by
  match h with
  | 0 => omega
  | 1 => rfl
  | h + 2 =>
    simp only [tailTree, LTree.size, LTree.size.sizeList]
    have ih := tailTree_size (h + 1) (by omega)
    omega

theorem tailTree_isPath (h : Nat) : isPath (tailTree h) := by
  match h with
  | 0 => trivial
  | 1 => trivial
  | h + 2 => exact tailTree_isPath (h + 1)

theorem tailTree_has_c2 (h : Nat) : (tailTree h).hasLabel c2 := by
  match h with
  | 0 => simp [tailTree, black, LTree.hasLabel]
  | 1 => simp [tailTree, black, LTree.hasLabel]
  | h + 2 =>
    rw [tailTree, LTree.hasLabel_node_iff]
    exact Or.inr ⟨tailTree (h + 1), List.mem_cons_self, tailTree_has_c2 (h + 1)⟩

theorem tailTree_no_c3 (h : Nat) : ¬ (tailTree h).hasLabel c3 := by
  match h with
  | 0 => simp [tailTree, black, LTree.hasLabel, LTree.hasLabel.hasLabelList, c2, c3]
  | 1 => simp [tailTree, black, LTree.hasLabel, LTree.hasLabel.hasLabelList, c2, c3]
  | h + 2 =>
    rw [tailTree, LTree.hasLabel_node_iff]
    rintro (hEq | ⟨c, hc, hca⟩)
    · have : (0 : Nat) = 2 := congrArg Fin.val hEq; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact tailTree_no_c3 (h + 1) hca

theorem tailTree_count_c2 (h : Nat) : countLabel c2 (tailTree h) = 1 := by
  match h with
  | 0 => rfl
  | 1 => rfl
  | h + 2 =>
    simp only [tailTree, countLabel, countLabel.countLabelList]
    have hne : c1 ≠ c2 := by intro heq; have : (0 : Nat) = 1 := congrArg Fin.val heq; omega
    simp [hne, tailTree_count_c2 (h + 1)]

theorem tailTree_no_nonLeaf_c2 (h : Nat) : ¬ hasNonLeafLabel c2 (tailTree h) := by
  match h with
  | 0 => simp [tailTree, black, hasNonLeafLabel, hasNonLeafLabel.hasNonLeafList]
  | 1 => simp [tailTree, black, hasNonLeafLabel, hasNonLeafLabel.hasNonLeafList]
  | h + 2 =>
    rw [tailTree, hasNonLeafLabel_node_iff]
    rintro (⟨hEq, _⟩ | ⟨c, hc, hca⟩)
    · have : (0 : Nat) = 1 := congrArg Fin.val hEq; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact tailTree_no_nonLeaf_c2 (h + 1) hca

/-- 5-comb tree `comb u h` encoding a 4-letter word `u` with tail length `h ≥ 1`. -/
def comb : List (Fin 4) → Nat → LTree 3
  | [], h => tailTree h
  | a :: ws, h => .node c1 [comb ws h, teeth a]

theorem comb_size (u : List (Fin 4)) (h : Nat) (hh : 1 ≤ h) :
    (comb u h).size = 5 * u.length + h := by
  induction u with
  | nil => simp [comb, tailTree_size h hh]
  | cons a ws ih =>
    simp only [comb, LTree.size, LTree.size.sizeList, List.length_cons, teeth_size]
    omega

theorem comb_has_c2 (u : List (Fin 4)) (h : Nat) : (comb u h).hasLabel c2 := by
  induction u with
  | nil => exact tailTree_has_c2 h
  | cons a ws ih =>
    rw [comb, LTree.hasLabel_node_iff]
    exact Or.inr ⟨comb ws h, List.mem_cons_self, ih⟩

theorem comb_no_c3 (u : List (Fin 4)) (h : Nat) : ¬ (comb u h).hasLabel c3 := by
  induction u with
  | nil => exact tailTree_no_c3 h
  | cons a ws ih =>
    rw [comb, LTree.hasLabel_node_iff]
    rintro (hEq | ⟨c, hc, hca⟩)
    · have : (0 : Nat) = 2 := congrArg Fin.val hEq; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ih hca
      · exact teeth_no_c3 a hca

theorem comb_count_c2 (u : List (Fin 4)) (h : Nat) : countLabel c2 (comb u h) = 1 := by
  induction u with
  | nil => exact tailTree_count_c2 h
  | cons a ws ih =>
    simp only [comb, countLabel, countLabel.countLabelList]
    have hne : c1 ≠ c2 := by intro heq; have : (0 : Nat) = 1 := congrArg Fin.val heq; omega
    simp [hne, ih, teeth_count_c2 a]

theorem comb_no_nonLeaf_c2 (u : List (Fin 4)) (h : Nat) : ¬ hasNonLeafLabel c2 (comb u h) := by
  induction u with
  | nil => exact tailTree_no_nonLeaf_c2 h
  | cons a ws ih =>
    rw [comb, hasNonLeafLabel_node_iff]
    rintro (⟨hEq, _⟩ | ⟨c, hc, hca⟩)
    · have : (0 : Nat) = 1 := congrArg Fin.val hEq; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ih hca
      · exact teeth_no_nonLeaf_c2 a hca

/-- No starter tree in `starter14` embeds into any comb `comb u h`. -/
theorem starter_not_embed_comb {t : LTree 3} (ht : t ∈ starter14) (u : List (Fin 4)) (h : Nat) :
    ¬ Embed t (comb u h) := by
  intro hemb
  rcases starter14_obstruction t ht with hc3 | hcnt | hnl
  · exact comb_no_c3 u h (Embed.hasLabel_mono hemb hc3)
  · have hle := countLabel_le_of_embed c2 hemb
    rw [comb_count_c2 u h] at hle
    omega
  · exact comb_no_nonLeaf_c2 u h (hasNonLeafLabel_mono c2 hemb hnl)

/-- Tail-path embedding into a comb bounds the tail height `h ≤ v.length + k`. -/
theorem tailTree_embed_comb :
    ∀ (v : List (Fin 4)) (h k : Nat), 1 ≤ h → 1 ≤ k →
      Embed (tailTree h) (comb v k) → h ≤ v.length + k := by
  intro v
  induction v with
  | nil =>
    intro h k hh hk hemb
    have hsz := Embed.size_le hemb
    rw [tailTree_size h hh, comb_size [] k hk] at hsz
    simp at hsz ⊢
    exact hsz
  | cons b vs ih =>
    intro h k hh hk hemb
    match h, hemb with
    | 0, _ => omega
    | 1, _ => simp; omega
    | h' + 2, .descend (c := c) hc hsub =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · have := ih (h' + 2) k (by omega) hk hsub
        simp; omega
      · exact False.elim (teeth_no_c2 b (Embed.hasLabel_mono hsub (tailTree_has_c2 (h' + 2))))
    | h' + 2, .branch f _ hf_emb =>
      have h0 := hf_emb ⟨0, by simp⟩
      have hmem := List.getElem_mem (f ⟨0, by simp⟩).isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have h0' : Embed (tailTree (h' + 1)) ([comb vs k, teeth b][(f ⟨0, by simp⟩).val]'((f ⟨0, by simp⟩).isLt)) := h0
      rcases hmem with heq | heq
      · rw [heq] at h0'
        have := ih (h' + 1) k (by omega) hk h0'
        simp; omega
      · rw [heq] at h0'
        exact False.elim (teeth_no_c2 b (Embed.hasLabel_mono h0' (tailTree_has_c2 (h' + 1))))

/-- Key structural theorem: `Embed (comb u h) (comb v k)` forces a prefix `v₁` of `v` containing
    `u` as a subsequence with remaining suffix length `v₂.length + k ≥ h`. -/
theorem comb_embed_implies_subseq_and_tail :
    ∀ (u v : List (Fin 4)) (h k : Nat), 1 ≤ h → 1 ≤ k →
      Embed (comb u h) (comb v k) →
      ∃ (v₁ v₂ : List (Fin 4)), v = v₁ ++ v₂ ∧ IsSubseq u v₁ ∧ h ≤ v₂.length + k := by
  intro u
  induction u with
  | nil =>
    intro v h k hh hk hemb
    exact ⟨[], v, rfl, IsSubseq.nil [], tailTree_embed_comb v h k hh hk hemb⟩
  | cons a us ihu =>
    intro v
    induction v with
    | nil =>
      intro h k _ _ hemb
      exact False.elim (not_embed_branch2_into_path (tailTree_isPath k) hemb)
    | cons b vs ihv =>
      intro h k hh hk hemb
      cases hemb with
      | descend hc hsub =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · obtain ⟨v₁, v₂, hsplit, hsubseq, htail⟩ := ihv h k hh hk hsub
          exact ⟨b :: v₁, v₂, by simp [hsplit], IsSubseq.cons_skip hsubseq, htail⟩
        · exact False.elim (teeth_no_c2 b (Embed.hasLabel_mono hsub (comb_has_c2 (a :: us) h)))
      | branch f hf_inj hf_emb =>
        let j0 := f ⟨0, by simp⟩
        let j1 := f ⟨1, by simp⟩
        have hj0_lt : j0.val < 2 := j0.isLt
        have hj1_lt : j1.val < 2 := j1.isLt
        have hj0_eq : j0.val = 0 := by
          by_cases h0 : j0.val = 0
          · exact h0
          · have h1 : j0.val = 1 := by omega
            have hemb0 : Embed (comb us h) ([comb vs k, teeth b][j0.val]'(j0.isLt)) := hf_emb ⟨0, by simp⟩
            have hget : [comb vs k, teeth b][j0.val]'(j0.isLt) = teeth b := by simp [h1]
            rw [hget] at hemb0
            exact False.elim (teeth_no_c2 b (Embed.hasLabel_mono hemb0 (comb_has_c2 us h)))
        have hj1_eq : j1.val = 1 := by
          by_cases h1 : j1.val = 1
          · exact h1
          · have h0 : j1.val = 0 := by omega
            have heq := hf_inj ⟨0, by simp⟩ ⟨1, by simp⟩ (Fin.ext (by omega))
            have : (0 : Nat) = 1 := congrArg Fin.val heq
            omega
        have hemb_comb : Embed (comb us h) (comb vs k) := by
          have hemb0 : Embed (comb us h) ([comb vs k, teeth b][j0.val]'(j0.isLt)) := hf_emb ⟨0, by simp⟩
          have hget : [comb vs k, teeth b][j0.val]'(j0.isLt) = comb vs k := by simp [hj0_eq]
          rw [hget] at hemb0
          exact hemb0
        have hemb_teeth : Embed (teeth a) (teeth b) := by
          have hemb1 : Embed (teeth a) ([comb vs k, teeth b][j1.val]'(j1.isLt)) := hf_emb ⟨1, by simp⟩
          have hget : [comb vs k, teeth b][j1.val]'(j1.isLt) = teeth b := by simp [hj1_eq]
          rw [hget] at hemb1
          exact hemb1
        have hab : a = b := teeth_antichain a b hemb_teeth
        subst hab
        obtain ⟨v₁, v₂, hsplit, hsubseq, htail⟩ := ihu vs h k hh hk hemb_comb
        exact ⟨a :: v₁, v₂, by simp [hsplit], IsSubseq.cons_match hsubseq, htail⟩

theorem isSubseq_append_right {α : Type} {xs ys : List α} (zs : List α)
    (h : IsSubseq xs ys) : IsSubseq xs (ys ++ zs) := by
  induction h with
  | nil _ => exact IsSubseq.nil _
  | cons_match _ ih => exact IsSubseq.cons_match ih
  | cons_skip _ ih => exact IsSubseq.cons_skip ih

theorem isSubseq_length_le {α : Type} {xs ys : List α} (h : IsSubseq xs ys) :
    xs.length ≤ ys.length := by
  induction h with
  | nil _ => simp
  | cons_match _ ih => simp; omega
  | cons_skip _ ih => simp; omega

/-- Distinct-block non-embedding: if `¬ IsSubseq u v`, then `¬ Embed (comb u h) (comb v k)`. -/
theorem comb_not_embed_of_not_subseq {u v : List (Fin 4)} {h k : Nat}
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hnot : ¬ IsSubseq u v) :
    ¬ Embed (comb u h) (comb v k) := by
  intro hemb
  obtain ⟨v₁, v₂, rfl, hsub, _⟩ := comb_embed_implies_subseq_and_tail u v h k hh hk hemb
  exact hnot (isSubseq_append_right v₂ hsub)

/-- Same-block descending-tail non-embedding: if `k < h`, then `¬ Embed (comb u h) (comb u k)`. -/
theorem comb_not_embed_same_word {u : List (Fin 4)} {h k : Nat}
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hkh : k < h) :
    ¬ Embed (comb u h) (comb u k) := by
  intro hemb
  obtain ⟨v₁, v₂, hsplit, hsub, htail⟩ := comb_embed_implies_subseq_and_tail u u h k hh hk hemb
  have hlen1 := isSubseq_length_le hsub
  have hlen2 : u.length = v₁.length + v₂.length := by
    rw [hsplit, List.length_append]
  omega

/-- The 5 combs emitted for block `r` (`1 ≤ r ≤ w.length / 2`): tails `5, 4, 3, 2, 1`. -/
def combBlock5 (w : List (Fin 4)) (r : Nat) : List (LTree 3) :=
  [ comb (block w r) 5
  , comb (block w r) 4
  , comb (block w r) 3
  , comb (block w r) 2
  , comb (block w r) 1
  ]

private theorem combBlock5_getElem (w : List (Fin 4)) (r : Nat) (j : Nat) (hj : j < (combBlock5 w r).length) :
    (combBlock5 w r)[j]'hj = comb (block w r) (5 - j) := by
  rcases j with _ | _ | _ | _ | _ | j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [combBlock5] at hj; omega

/-- All `5 * (w.length / 2)` comb trees for a 4-letter word `w`, indexed by `r = 1, ..., w.length / 2`. -/
def combSeq (w : List (Fin 4)) : List (LTree 3) :=
  (List.range (w.length / 2)).flatMap fun idx => combBlock5 w (idx + 1)

/-- Full 3-label marked prefix `starter14 ++ combSeq w` of exact length `14 + 5 * (w.length / 2)`. -/
def markedPrefix (w : List (Fin 4)) : List (LTree 3) :=
  starter14 ++ combSeq w

private theorem flatMap_length_const {α β : Type} (c : Nat) (f : α → List β)
    (hf : ∀ a, (f a).length = c) (xs : List α) :
    (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hf x, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem combSeq_length (w : List (Fin 4)) : (combSeq w).length = 5 * (w.length / 2) := by
  unfold combSeq
  rw [flatMap_length_const 5 (fun idx => combBlock5 w (idx + 1)) (fun _ => rfl)]
  rw [List.length_range, Nat.mul_comm]

theorem markedPrefix_length (w : List (Fin 4)) :
    (markedPrefix w).length = 14 + 5 * (w.length / 2) := by
  simp [markedPrefix, starter14_length, combSeq_length]

private theorem combSeq_getElem (w : List (Fin 4)) (m : Nat) (hm : m < (combSeq w).length) :
    (combSeq w)[m]'hm = comb (block w (m / 5 + 1)) (5 - m % 5) := by
  have hgen : ∀ (n : Nat) (k : Nat) (hk : k < ((List.range n).flatMap fun idx => combBlock5 w (idx + 1)).length),
      ((List.range n).flatMap fun idx => combBlock5 w (idx + 1))[k]'hk =
        comb (block w (k / 5 + 1)) (5 - k % 5) := by
    intro n
    induction n with
    | zero => intro k hk; simp at hk
    | succ n ih =>
      intro k hk
      have hsplit : List.range (n + 1) = List.range n ++ [n] := List.range_succ
      have hfm : (List.range (n + 1)).flatMap (fun idx => combBlock5 w (idx + 1)) =
          ((List.range n).flatMap fun idx => combBlock5 w (idx + 1)) ++ combBlock5 w (n + 1) := by
        rw [hsplit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hpref_len : ((List.range n).flatMap fun idx => combBlock5 w (idx + 1)).length = 5 * n := by
        rw [flatMap_length_const 5 _ (fun _ => rfl), List.length_range, Nat.mul_comm]
      have hget_eq : ((List.range (n + 1)).flatMap fun idx => combBlock5 w (idx + 1))[k]'hk =
          (((List.range n).flatMap fun idx => combBlock5 w (idx + 1)) ++ combBlock5 w (n + 1))[k]'(hfm ▸ hk) := by
        congr 1
      rw [hget_eq]
      by_cases hlt : k < 5 * n
      · have hlt' : k < ((List.range n).flatMap fun idx => combBlock5 w (idx + 1)).length := by omega
        rw [List.getElem_append_left hlt']
        exact ih k hlt'
      · have hge' : ((List.range n).flatMap fun idx => combBlock5 w (idx + 1)).length ≤ k := by omega
        rw [List.getElem_append_right hge']
        have hk_bound : k < 5 * n + 5 := by
          have htot := hfm ▸ hk
          rw [List.length_append, hpref_len] at htot
          simpa [combBlock5] using htot
        have hdiv : k / 5 = n := by omega
        have hmod : k % 5 = k - 5 * n := by omega
        rw [combBlock5_getElem, hdiv, hmod, hpref_len]
  exact hgen (w.length / 2) m hm

theorem block_length (w : List (Fin 4)) (r : Nat) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ w.length) :
    (block w r).length = r + 1 := by
  unfold block
  rw [List.length_take, List.length_drop]
  omega

/-- Every tree in `markedPrefix w` contains `c2` or `c3` (hence never embeds into any all-`c1` tree). -/
theorem markedPrefix_has_c2_or_c3 (w : List (Fin 4)) (t : LTree 3) (ht : t ∈ markedPrefix w) :
    t.hasLabel c2 ∨ t.hasLabel c3 := by
  simp only [markedPrefix, List.mem_append] at ht
  rcases ht with hs | hc
  · exact starter14_has_c2_or_c3 t hs
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hc
    rw [combSeq_getElem w m hm]
    exact Or.inl (comb_has_c2 _ _)

/-- **Main Prefix Theorem (Section 3.5):**
    For any 4-letter block-bad word `w`, `markedPrefix w = starter14 ++ combSeq w` is a valid
    3-labeled Kruskal sequence of exact length `14 + 5 * (w.length / 2)`. -/
theorem markedPrefix_valid (w : List (Fin 4)) (hbad : IsBlockBadWord 4 w) :
    IsValidTreeSeq 3 (markedPrefix w) := by
  have hlen_mp : (markedPrefix w).length = 14 + 5 * (w.length / 2) := markedPrefix_length w
  have hlen_cs : (combSeq w).length = 5 * (w.length / 2) := combSeq_length w
  constructor
  · intro i hi
    unfold markedPrefix
    by_cases h14 : i < starter14.length
    · rw [List.getElem_append_left h14]
      exact starter14_valid.1 i h14
    · have hge : starter14.length ≤ i := by omega
      rw [List.getElem_append_right hge]
      have hm : i - starter14.length < (combSeq w).length := by
        rw [starter14_length] at hge ⊢; omega
      rw [combSeq_getElem w (i - starter14.length) hm]
      have hst : starter14.length = 14 := starter14_length
      have hr_le : 2 * ((i - 14) / 5 + 1) ≤ w.length := by omega
      have hh_ge : 1 ≤ 5 - (i - 14) % 5 := by omega
      rw [hst, comb_size _ _ hh_ge, block_length w ((i - 14) / 5 + 1) (by omega) hr_le]
      have hdm := Nat.div_add_mod (i - 14) 5
      have hmlt := Nat.mod_lt (i - 14) (by decide : 0 < 5)
      omega
  · intro i j hi hj hij hemb
    by_cases hj14 : j < starter14.length
    · have hi14 : i < starter14.length := Nat.lt_trans hij hj14
      have hemb' : Embed (starter14[i]'hi14) (starter14[j]'hj14) := by
        simpa [markedPrefix, List.getElem_append_left hi14, List.getElem_append_left hj14] using hemb
      exact starter14_valid.2 i j hi14 hj14 hij hemb'
    · have hj_ge : starter14.length ≤ j := by omega
      have hmj : j - starter14.length < (combSeq w).length := by
        rw [starter14_length] at hj_ge ⊢; omega
      have hget_j : (markedPrefix w)[j]'hj =
          comb (block w ((j - 14) / 5 + 1)) (5 - (j - 14) % 5) := by
        unfold markedPrefix
        rw [List.getElem_append_right hj_ge, combSeq_getElem w (j - starter14.length) hmj]
        rfl
      by_cases hi14 : i < starter14.length
      · have hget_i : (markedPrefix w)[i]'hi = starter14[i]'hi14 := by
          unfold markedPrefix
          rw [List.getElem_append_left hi14]
        rw [hget_i, hget_j] at hemb
        exact starter_not_embed_comb (List.getElem_mem hi14) _ _ hemb
      · have hi_ge : starter14.length ≤ i := by omega
        have hmi : i - starter14.length < (combSeq w).length := by
          rw [starter14_length] at hi_ge ⊢; omega
        have hget_i : (markedPrefix w)[i]'hi =
            comb (block w ((i - 14) / 5 + 1)) (5 - (i - 14) % 5) := by
          unfold markedPrefix
          rw [List.getElem_append_right hi_ge, combSeq_getElem w (i - starter14.length) hmi]
          rfl
        rw [hget_i, hget_j] at hemb
        let mi := i - 14
        let mj := j - 14
        have hmij : mi < mj := by rw [starter14_length] at hi_ge; omega
        have hhi : 1 ≤ 5 - mi % 5 := by omega
        have hhj : 1 ≤ 5 - mj % 5 := by omega
        by_cases hsame : mi / 5 = mj / 5
        · rw [hsame] at hemb
          have hmod_lt : mi % 5 < mj % 5 := by omega
          exact comb_not_embed_same_word hhi hhj (by omega) hemb
        · have hdiv_lt : mi / 5 < mj / 5 := by omega
          have hnot : ¬ IsSubseq (block w (mi / 5 + 1)) (block w (mj / 5 + 1)) :=
            hbad (mi / 5 + 1) (mj / 5 + 1) (by omega) (by omega) (by omega)
          exact comb_not_embed_of_not_subseq hhi hhj hnot hemb

/-! ### Part 4: Guarded All-`c1` Trees, Pigeonhole Lex-Badness, and Nested PR Blocks -/

/-- Lift an unlabelled (`LTree 1`) tree to an all-`c1` tree in `LTree 3`. -/
def toAllC1 : LTree 1 → LTree 3
  | .node _ cs => .node c1 (toAllC1List cs)
where
  toAllC1List : List (LTree 1) → List (LTree 3)
    | [] => []
    | t :: ts => toAllC1 t :: toAllC1List ts

private theorem toAllC1List_eq_map (cs : List (LTree 1)) :
    toAllC1.toAllC1List cs = cs.map toAllC1 := by
  induction cs with
  | nil => rfl
  | cons x xs ih => simp [toAllC1.toAllC1List, ih]

theorem toAllC1_node (l : Fin 1) (cs : List (LTree 1)) :
    toAllC1 (.node l cs) = .node c1 (cs.map toAllC1) := by
  simp [toAllC1, toAllC1List_eq_map]

theorem toAllC1_size (t : LTree 1) : (toAllC1 t).size = t.size := by
  match t with
  | .node l cs =>
    rw [toAllC1_node, LTree.size_node, LTree.size_node]
    have hsum : ∀ (ts : List (LTree 1)),
        (∀ x ∈ ts, (toAllC1 x).size = x.size) →
        LTree.size.sizeList (ts.map toAllC1) = LTree.size.sizeList ts := by
      intro ts hts
      induction ts with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, LTree.sizeList_cons]
        rw [hts x List.mem_cons_self, ih (fun y hy => hts y (List.mem_cons_of_mem x hy))]
    rw [hsum cs]
    intro x hx
    have _ : x.size < (LTree.node l cs).size := LTree.size_mem_lt l hx
    exact toAllC1_size x
termination_by t.size

theorem toAllC1_only_c1 (t : LTree 1) : ∀ a : Fin 3, (toAllC1 t).hasLabel a → a = c1 := by
  match t with
  | .node l cs =>
    intro a ha
    rw [toAllC1_node, LTree.hasLabel_node_iff] at ha
    rcases ha with rfl | ⟨c, hc, hca⟩
    · rfl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      have _ : x.size < (LTree.node l cs).size := LTree.size_mem_lt l hx
      exact toAllC1_only_c1 x a hca
termination_by t.size

/-- Embedding reflection for `toAllC1`: `Embed (toAllC1 t₁) (toAllC1 t₂) → Embed t₁ t₂`. -/
theorem embed_of_toAllC1 {t₁ t₂ : LTree 1} (h : Embed (toAllC1 t₁) (toAllC1 t₂)) :
    Embed t₁ t₂ := by
  match t₁, t₂ with
  | .node l₁ cs₁, .node l₂ cs₂ =>
    rw [toAllC1_node, toAllC1_node] at h
    cases h with
    | descend hc hsub =>
      obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hc
      have _ : c.size < (LTree.node l₂ cs₂).size := LTree.size_mem_lt l₂ hc_mem
      exact Embed.descend hc_mem (embed_of_toAllC1 (toAllC1_node l₁ cs₁ ▸ hsub))
    | branch f hf_inj hf_emb =>
      have hl : l₁ = l₂ := Fin.ext (by omega)
      subst hl
      let f' : Fin cs₁.length → Fin cs₂.length := fun i =>
        ⟨(f ⟨i.val, by simp [i.isLt]⟩).val, by
          have := (f ⟨i.val, by simp [i.isLt]⟩).isLt
          simp at this; exact this⟩
      refine Embed.branch f' ?_ ?_
      · intro i j hij
        have hval : (f' i).val = (f' j).val := congrArg Fin.val hij
        have hfeq : f ⟨i.val, by simp [i.isLt]⟩ = f ⟨j.val, by simp [j.isLt]⟩ := Fin.ext hval
        have hfin := hf_inj ⟨i.val, by simp [i.isLt]⟩ ⟨j.val, by simp [j.isLt]⟩ hfeq
        have hval_ij : (⟨i.val, by simp [i.isLt]⟩ : Fin (cs₁.map toAllC1).length).val =
            (⟨j.val, by simp [j.isLt]⟩ : Fin (cs₁.map toAllC1).length).val := congrArg Fin.val hfin
        exact Fin.ext hval_ij
      · intro i
        have hsub := hf_emb ⟨i.val, by simp [i.isLt]⟩
        have hsub' : Embed (toAllC1 cs₁[i]) (toAllC1 cs₂[f' i]) := by
          simpa [f', List.getElem_map] using hsub
        have _ : cs₂[f' i].size < (LTree.node l₁ cs₂).size :=
          LTree.size_mem_lt l₁ (List.getElem_mem (f' i).isLt)
        exact embed_of_toAllC1 hsub'
termination_by t₂.size

/-- Wrap `t` beneath `n` unary `c1`-nodes (`wrapBranch n t` has size `n + t.size`). -/
def wrapBranch : Nat → LTree 3 → LTree 3
  | 0, t => t
  | n + 1, t => .node c1 [wrapBranch n t]

theorem wrapBranch_size (n : Nat) (t : LTree 3) : (wrapBranch n t).size = n + t.size := by
  induction n with
  | zero => simp [wrapBranch]
  | succ n ih =>
    simp only [wrapBranch, LTree.size, LTree.size.sizeList]
    omega

theorem wrapBranch_only_c1 (n : Nat) (t : LTree 3) (ht : ∀ a, t.hasLabel a → a = c1) :
    ∀ a, (wrapBranch n t).hasLabel a → a = c1 := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    intro a ha
    rw [wrapBranch, LTree.hasLabel_node_iff] at ha
    rcases ha with rfl | ⟨c, hc, hca⟩
    · rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact ih a hca

/-- Unwrapping lemma: `Embed (wrapBranch n A) (wrapBranch n B) → Embed A B`. -/
theorem embed_of_wrapBranch :
    ∀ (n : Nat) {A B : LTree 3}, Embed (wrapBranch n A) (wrapBranch n B) → Embed A B := by
  intro n
  induction n with
  | zero => intro A B h; exact h
  | succ n ih =>
    intro A B h
    cases h with
    | descend hc hsub =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      have hself : Embed (wrapBranch n A) (wrapBranch (n + 1) A) :=
        Embed.descend List.mem_cons_self (Embed.refl _)
      exact ih (Embed.trans hself hsub)
    | branch f _ hf_emb =>
      let j0 := f ⟨0, by simp⟩
      have hlen : [wrapBranch n B].length = 1 := rfl
      have hj0 : j0.val = 0 := by have := j0.isLt; omega
      have h0 : Embed (wrapBranch n A) ([wrapBranch n B][j0.val]'(j0.isLt)) := hf_emb ⟨0, by simp⟩
      have hget : [wrapBranch n B][j0.val]'(j0.isLt) = wrapBranch n B := by simp
      rw [hget] at h0
      exact ih h0

/-- Side counter forest for vector `v` starting at path length `len0`:
    for each entry `cnt` at offset `j`, emit `cnt` copies of `path1 (len0 + j)`. -/
def countersFrom : Nat → List Nat → List (LTree 3)
  | _, [] => []
  | len0, cnt :: rest => List.replicate cnt (path1 len0) ++ countersFrom (len0 + 1) rest

/-- Counter forest for vector `v`: `v[j]` copies of `path1 (j + 1)` for `0 ≤ j < v.length`. -/
def counters (v : List Nat) : List (LTree 3) := countersFrom 1 v

/-- Weighted sum `∑_j (len0 + j) * v[j]`. -/
def vecWeightFrom : Nat → List Nat → Nat
  | _, [] => 0
  | len0, cnt :: rest => len0 * cnt + vecWeightFrom (len0 + 1) rest

def vecWeight (v : List Nat) : Nat := vecWeightFrom 1 v

private theorem sizeList_append {k : Nat} (xs ys : List (LTree k)) :
    LTree.size.sizeList (xs ++ ys) = LTree.size.sizeList xs + LTree.size.sizeList ys := by
  induction xs with
  | nil => simp [LTree.size.sizeList]
  | cons x xs ih => simp [LTree.sizeList_cons, ih]; omega

private theorem sizeList_replicate {k : Nat} (n : Nat) (t : LTree k) :
    LTree.size.sizeList (List.replicate n t) = n * t.size := by
  induction n with
  | zero => simp [LTree.size.sizeList]
  | succ n ih =>
    simp only [List.replicate_succ, LTree.sizeList_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

private theorem countersFrom_size (len0 : Nat) (hlen : 1 ≤ len0) (v : List Nat) :
    LTree.size.sizeList (countersFrom len0 v) = vecWeightFrom len0 v := by
  induction v generalizing len0 with
  | nil => rfl
  | cons cnt rest ih =>
    simp only [countersFrom, vecWeightFrom, sizeList_append, sizeList_replicate,
      path1_size len0 hlen, ih (len0 + 1) (by omega), Nat.mul_comm]

theorem countersFrom_only_c1 (len0 : Nat) (v : List Nat) :
    ∀ c ∈ countersFrom len0 v, ∀ a, c.hasLabel a → a = c1 := by
  induction v generalizing len0 with
  | nil => intro _ hc; cases hc
  | cons cnt rest ih =>
    intro c hc
    simp only [countersFrom, List.mem_append, List.mem_replicate] at hc
    rcases hc with ⟨_, rfl⟩ | hrest
    · exact path1_only_c1 len0
    · exact ih (len0 + 1) c hrest

theorem countersFrom_mem_size_le (len0 : Nat) (hlen : 1 ≤ len0) (v : List Nat) :
    ∀ c ∈ countersFrom len0 v, c.size ≤ len0 + v.length - 1 := by
  induction v generalizing len0 with
  | nil => intro _ hc; cases hc
  | cons cnt rest ih =>
    intro c hc
    simp only [countersFrom, List.mem_append, List.mem_replicate] at hc
    rcases hc with ⟨_, rfl⟩ | hrest
    · rw [path1_size len0 hlen]
      simp
    · have h1 := ih (len0 + 1) (by omega) c hrest
      simp; omega

theorem counters_mem_size_le (v : List Nat) :
    ∀ c ∈ counters v, c.size ≤ v.length := by
  intro c hc
  have := countersFrom_mem_size_le 1 (by decide) v c hc
  omega

/-- Guarded tree `G(T, v)` (`tree3_primitive_recursive_padding.py:23-28`):
    root `c1` with guard branch `wrapBranch (d + 1) payload` and side counter paths `counters v`. -/
def guarded (d : Nat) (payload : LTree 3) (v : List Nat) : LTree 3 :=
  .node c1 (wrapBranch (d + 1) payload :: counters v)

theorem guarded_size (d : Nat) (payload : LTree 3) (v : List Nat) :
    (guarded d payload v).size = d + 2 + payload.size + vecWeight v := by
  unfold guarded vecWeight counters
  rw [LTree.size_node, LTree.sizeList_cons, wrapBranch_size, countersFrom_size 1 (by decide) v]
  omega

theorem guarded_only_c1 (d : Nat) (payload : LTree 3) (hp : ∀ a, payload.hasLabel a → a = c1)
    (v : List Nat) : ∀ a, (guarded d payload v).hasLabel a → a = c1 := by
  intro a ha
  rw [guarded, LTree.hasLabel_node_iff] at ha
  rcases ha with rfl | ⟨c, hc, hca⟩
  · rfl
  · simp only [List.mem_cons] at hc
    rcases hc with rfl | hcnt
    · exact wrapBranch_only_c1 (d + 1) payload hp a hca
    · exact countersFrom_only_c1 1 v c hcnt a hca

/-- **Guarded-Tree Payload Reflection (Theorem 3.11(2), across blocks):**
    For vectors `v, w` of length `d + 1`, `Embed (guarded d T₁ v) (guarded d T₂ w) → Embed T₁ T₂`. -/
theorem guarded_embed_payload {d : Nat} {T₁ T₂ : LTree 3} {v w : List Nat}
    (hw : w.length = d + 1) (h : Embed (guarded d T₁ v) (guarded d T₂ w)) :
    Embed T₁ T₂ := by
  cases h with
  | descend hc hsub =>
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hcnt
    · have hself : Embed (wrapBranch (d + 1) T₁) (guarded d T₁ v) :=
        Embed.descend List.mem_cons_self (Embed.refl _)
      exact embed_of_wrapBranch (d + 1) (Embed.trans hself hsub)
    · have hsz := Embed.size_le hsub
      have hc_le := counters_mem_size_le w _ hcnt
      rw [guarded_size] at hsz
      rw [hw] at hc_le
      have hpos := LTree.size_pos T₁
      omega
  | branch f _ hf_emb =>
    let j0 := f ⟨0, Nat.zero_lt_succ _⟩
    have h0 : Embed (wrapBranch (d + 1) T₁) ((wrapBranch (d + 1) T₂ :: counters w)[j0.val]'(j0.isLt)) :=
      hf_emb ⟨0, Nat.zero_lt_succ _⟩
    have hj0 : j0.val = 0 := by
      cases hval : j0.val with
      | zero => rfl
      | succ m =>
        have hlen : (wrapBranch (d + 1) T₂ :: counters w).length = (counters w).length + 1 := rfl
        have hm_lt : m < (counters w).length := by have := j0.isLt; omega
        have hmem : (wrapBranch (d + 1) T₂ :: counters w)[j0.val]'(j0.isLt) ∈ counters w := by
          simp only [hval, List.getElem_cons_succ]
          exact List.getElem_mem hm_lt
        have hsz := Embed.size_le h0
        have hc_le := counters_mem_size_le w _ hmem
        rw [wrapBranch_size] at hsz
        rw [hw] at hc_le
        have hpos := LTree.size_pos T₁
        omega
    have hget : (wrapBranch (d + 1) T₂ :: counters w)[j0.val]'(j0.isLt) = wrapBranch (d + 1) T₂ := by
      simp [hj0]
    rw [hget] at h0
    exact embed_of_wrapBranch (d + 1) h0

/-- Count elements in a list satisfying a predicate `P` (via `Bool`). -/
private def countP_nat {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countP_nat p xs

private theorem countP_nat_eq_map_sum {α : Type} (p : α → Bool) (xs : List α) :
    countP_nat p xs = (xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [countP_nat, ih]

private theorem countP_nat_append {α : Type} (p : α → Bool) (xs ys : List α) :
    countP_nat p (xs ++ ys) = countP_nat p xs + countP_nat p ys := by
  induction xs with
  | nil => simp [countP_nat]
  | cons x xs ih => simp [countP_nat, ih]; omega

private theorem countP_nat_replicate {α : Type} (p : α → Bool) (n : Nat) (x : α) :
    countP_nat p (List.replicate n x) = if p x then n else 0 := by
  induction n with
  | zero => simp [countP_nat]
  | succ n ih =>
    simp only [List.replicate_succ, countP_nat, ih]
    split <;> omega

/-- Suffix sum of a vector starting from index `j₀`: `∑_{j ≥ j₀} v[j]`. -/
def suffixSum (v : List Nat) (j₀ : Nat) : Nat :=
  (v.drop j₀).sum

private theorem countP_countersFrom (thr : Nat) :
    ∀ (len0 : Nat), 1 ≤ len0 → ∀ (v : List Nat),
      countP_nat (fun t : LTree 3 => decide (thr ≤ t.size)) (countersFrom len0 v) =
        suffixSum v (thr - len0) := by
  intro len0 hlen v
  induction v generalizing len0 with
  | nil => simp [countersFrom, countP_nat, suffixSum]
  | cons cnt rest ih =>
    simp only [countersFrom, countP_nat_append, countP_nat_replicate, path1_size len0 hlen]
    rw [ih (len0 + 1) (by omega)]
    by_cases hle : thr ≤ len0
    · have hsub1 : thr - len0 = 0 := by omega
      have hsub2 : thr - (len0 + 1) = 0 := by omega
      simp [hle, hsub1, hsub2, suffixSum]
    · have hsub1 : thr - len0 = (thr - (len0 + 1)) + 1 := by omega
      simp [hle, hsub1, suffixSum]

/-- Reverse-lexicographic strict order (comparing from highest index down to 0). -/
def revLexGt : List Nat → List Nat → Prop
  | [], [] => False
  | x :: xs, y :: ys => revLexGt xs ys ∨ (xs = ys ∧ y < x)
  | _, _ => False

theorem revLexGt_trans {u v w : List Nat} (h₁ : revLexGt u v) (h₂ : revLexGt v w) :
    revLexGt u w := by
  match u, v, w with
  | x :: xs, y :: ys, z :: zs =>
    simp only [revLexGt] at h₁ h₂ ⊢
    rcases h₁ with h1 | ⟨rfl, hxy⟩
    · rcases h₂ with h2 | ⟨rfl, _⟩
      · exact Or.inl (revLexGt_trans h1 h2)
      · exact Or.inl h1
    · rcases h₂ with h2 | ⟨rfl, hyz⟩
      · exact Or.inl h2
      · exact Or.inr ⟨rfl, Nat.lt_trans hyz hxy⟩
  | [], [], _ => cases h₁
  | [], _ :: _, _ => cases h₁
  | _ :: _, [], _ => cases h₁
  | _ :: _, _ :: _, [] => cases h₂

theorem revLexGt_implies_exists_suffixSum_gt :
    ∀ {v w : List Nat}, revLexGt v w → ∃ j₀ : Nat, suffixSum w j₀ < suffixSum v j₀ := by
  intro v
  induction v with
  | nil => intro w h; cases w <;> simp [revLexGt] at h
  | cons x xs ih =>
    intro w h
    cases w with
    | nil => simp [revLexGt] at h
    | cons y ys =>
      simp only [revLexGt] at h
      rcases h with htail | ⟨rfl, hyx⟩
      · obtain ⟨j₀, hj⟩ := ih htail
        exact ⟨j₀ + 1, by simpa [suffixSum] using hj⟩
      · exact ⟨0, by simp [suffixSum]; omega⟩

/-- **Guarded-Tree Same-Payload Lex-Badness (Theorem 3.11(2), within one block):**
    If `v, w` have length `d + 1` and `revLexGt v w`, then `¬ Embed (guarded d T v) (guarded d T w)`. -/
theorem guarded_embed_same_payload_lex {d : Nat} {T : LTree 3} {v w : List Nat}
    (hw : w.length = d + 1) (hgt : revLexGt v w) :
    ¬ Embed (guarded d T v) (guarded d T w) := by
  intro h
  cases h with
  | descend hc hsub =>
    have hsz := Embed.size_le hsub
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hcnt
    · rw [guarded_size, wrapBranch_size] at hsz
      omega
    · have hc_le := counters_mem_size_le w _ hcnt
      rw [guarded_size] at hsz
      rw [hw] at hc_le
      have hpos := LTree.size_pos T
      omega
  | branch f hf_inj hf_emb =>
    let j0_idx := f ⟨0, Nat.zero_lt_succ _⟩
    have hf0 : j0_idx.val = 0 := by
      cases hval : j0_idx.val with
      | zero => rfl
      | succ m =>
        have hlen : (wrapBranch (d + 1) T :: counters w).length = (counters w).length + 1 := rfl
        have hm_lt : m < (counters w).length := by have := j0_idx.isLt; omega
        have hmem : (wrapBranch (d + 1) T :: counters w)[j0_idx.val]'(j0_idx.isLt) ∈ counters w := by
          simp only [hval, List.getElem_cons_succ]
          exact List.getElem_mem hm_lt
        have hsz : (wrapBranch (d + 1) T).size ≤
            ((wrapBranch (d + 1) T :: counters w)[j0_idx.val]'(j0_idx.isLt)).size :=
          Embed.size_le (hf_emb ⟨0, Nat.zero_lt_succ _⟩)
        have hc_le := counters_mem_size_le w _ hmem
        rw [wrapBranch_size] at hsz
        rw [hw] at hc_le
        have hpos := LTree.size_pos T
        omega
    obtain ⟨g, hg_inj, hg_eq⟩ := fin_inj_eraseIdx f hf_inj
    have herase : (wrapBranch (d + 1) T :: counters w).eraseIdx j0_idx.val = counters w := by
      rw [hf0]; rfl
    obtain ⟨j₀, hj_gt⟩ := revLexGt_implies_exists_suffixSum_gt hgt
    let p : LTree 3 → Bool := fun t => decide (j₀ + 1 ≤ t.size)
    let wt : LTree 3 → Nat := fun t => if p t then 1 else 0
    have hsum_le : ((counters v).map wt).sum ≤
        (((wrapBranch (d + 1) T :: counters w).eraseIdx j0_idx.val).map wt).sum := by
      refine sum_le_of_inj_gen wt (counters v) _ g hg_inj ?_
      intro i
      rw [hg_eq i]
      have hsz_i : ((counters v)[i]).size ≤
          ((wrapBranch (d + 1) T :: counters w)[f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩]).size := by
        simpa [List.getElem_cons_succ] using Embed.size_le (hf_emb ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      dsimp only [wt, p]
      by_cases hp1 : j₀ + 1 ≤ ((counters v)[i]).size
      · have hp2 : j₀ + 1 ≤ ((wrapBranch (d + 1) T :: counters w)[f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩]).size :=
          Nat.le_trans hp1 hsz_i
        rw [if_pos (decide_eq_true hp1), if_pos (decide_eq_true hp2)]
        exact Nat.le_refl 1
      · rw [if_neg (fun h => hp1 (of_decide_eq_true h))]
        exact Nat.zero_le _
    rw [herase] at hsum_le
    rw [← countP_nat_eq_map_sum, ← countP_nat_eq_map_sum] at hsum_le
    have hc_v := countP_countersFrom (j₀ + 1) 1 (by decide) v
    have hc_w := countP_countersFrom (j₀ + 1) 1 (by decide) w
    have hsub : (j₀ + 1) - 1 = j₀ := by omega
    rw [hsub] at hc_v hc_w
    change countP_nat p (countersFrom 1 v) ≤ countP_nat p (countersFrom 1 w) at hsum_le
    rw [hc_v, hc_w] at hsum_le
    omega

/-! ### Part 5: Nested Block Enumerator `enumerateBlock` and Full Padding Construction -/

mutual
  /-- Nested PR vector enumerator matching `tree3_primitive_recursive_padding.py:68-80`. -/
  def enumerateBlock : Nat → Nat → Nat → List (List Nat)
    | 0, _, L => (List.range L).reverse.map fun low => [low]
    | r + 1, u, L => enumerateLoop r L u u

  /-- Outer descending loop of `enumerateBlock`. -/
  def enumerateLoop (r L : Nat) : Nat → Nat → List (List Nat)
    | 0, _ => []
    | k + 1, q =>
      ((enumerateBlock r q L).map fun v => v ++ [k]) ++ enumerateLoop r L k (H_iter r q)
end

private theorem H_iter_ge (r t : Nat) : t ≤ H_iter r t := by
  induction r generalizing t with
  | zero => simp [H_iter]
  | succ r ih =>
    change t ≤ iter (H_iter r) t t
    have h1 : ∀ n x, x ≤ iter (H_iter r) n x := by
      intro n
      induction n with
      | zero => intro x; exact Nat.le_refl x
      | succ n ihn => intro x; exact Nat.le_trans (ihn x) (ih _)
    exact h1 t t

private theorem H_iter_strict_pos (r t : Nat) (ht : 1 ≤ t) : t < H_iter r t := by
  induction r generalizing t with
  | zero => simp [H_iter]
  | succ r ih =>
    change t < iter (H_iter r) t t
    cases t with
    | zero => omega
    | succ t' =>
      have h1 : ∀ n x, x ≤ iter (H_iter r) n x := by
        intro n
        induction n with
        | zero => intro x; exact Nat.le_refl x
        | succ n ihn => intro x; exact Nat.le_trans (ihn x) (H_iter_ge r _)
      rw [iter_succ]
      have hge := h1 t' (t' + 1)
      exact Nat.lt_of_le_of_lt hge (ih _ (by omega))

private theorem H_iter_mono (r : Nat) : ∀ {a b : Nat}, a ≤ b → H_iter r a ≤ H_iter r b := by
  induction r with
  | zero => intro a b hab; simp only [H_iter]; omega
  | succ r ih =>
    intro a b hab
    change iter (H_iter r) a a ≤ iter (H_iter r) b b
    have hstep : ∀ m n x, m ≤ n → iter (H_iter r) m x ≤ iter (H_iter r) n x := by
      intro m n x hmn
      induction hmn with
      | refl => exact Nat.le_refl _
      | @step n' _ ihn => exact Nat.le_trans ihn (H_iter_ge r _)
    have h1 : iter (H_iter r) a a ≤ iter (H_iter r) a b := iter_mono (fun _ _ h => ih h) a hab
    have h2 : iter (H_iter r) a b ≤ iter (H_iter r) b b := hstep a b b hab
    exact Nat.le_trans h1 h2

private theorem iter_succ_inner (f : Nat → Nat) (k x : Nat) :
    iter f k (f x) = iter f (k + 1) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ, ih]
    rfl

private theorem iter_H_ge (r k q : Nat) : q ≤ iter (H_iter r) k q := by
  induction k with
  | zero => exact Nat.le_refl q
  | succ k ih => exact Nat.le_trans ih (H_iter_ge r _)

private theorem revLexGt_append_same {u v : List Nat} (k : Nat) (h : revLexGt u v) :
    revLexGt (u ++ [k]) (v ++ [k]) := by
  induction u generalizing v with
  | nil => cases v <;> simp [revLexGt] at h
  | cons x xs ih =>
    cases v with
    | nil => simp [revLexGt] at h
    | cons y ys =>
      simp only [List.cons_append, revLexGt] at h ⊢
      rcases h with htail | ⟨rfl, hyx⟩
      · exact Or.inl (ih htail)
      · exact Or.inr ⟨rfl, hyx⟩

private theorem revLexGt_append_lt {u v : List Nat} {k₁ k₂ : Nat}
    (hlen : u.length = v.length) (hlt : k₂ < k₁) :
    revLexGt (u ++ [k₁]) (v ++ [k₂]) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [revLexGt, hlt]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases v with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, revLexGt]
      exact Or.inl (ih (by simp at hlen; exact hlen))

private theorem split_last_elem : ∀ (xs : List Nat) (h : 1 ≤ xs.length),
    ∃ (init : List Nat) (last : Nat),
      xs = init ++ [last] ∧ init.length = xs.length - 1 ∧ last = xs[xs.length - 1]'(by omega) := by
  intro xs
  induction xs with
  | nil => intro h; simp at h
  | cons x rest ih =>
    intro _
    cases rest with
    | nil => exact ⟨[], x, rfl, rfl, rfl⟩
    | cons y ys =>
      obtain ⟨init, last, hsplit, hlen, hlast⟩ := ih (by simp)
      refine ⟨x :: init, last, by simp [hsplit], by simp [hlen], ?_⟩
      simp only [List.length_cons, Nat.add_sub_cancel] at hlast ⊢
      exact hlast

/-- Combined invariants of `enumerateBlock r u L` (and `enumerateLoop r L k q`):
    1. Exact length `L * (H_iter r u - u)`;
    2. Uniform vector length `r + 1`;
    3. Strict `revLexGt` descent across all `i < j`;
    4. Coordinate cap: `v[0] ≤ L - 1` and for `1 ≤ idx < v.length`, `v[idx] ≤ u + i / L`. -/
private theorem enumerateBlock_spec (L : Nat) (hL : 1 ≤ L) :
    ∀ (r u : Nat),
      (enumerateBlock r u L).length = L * (H_iter r u - u) ∧
      (∀ v ∈ enumerateBlock r u L, v.length = r + 1) ∧
      (∀ (i j : Nat) (hi : i < (enumerateBlock r u L).length) (hj : j < (enumerateBlock r u L).length),
        i < j → revLexGt ((enumerateBlock r u L)[i]'hi) ((enumerateBlock r u L)[j]'hj)) ∧
      (∀ (i : Nat) (hi : i < (enumerateBlock r u L).length),
        let v := (enumerateBlock r u L)[i]'hi
        (∀ h0 : 0 < v.length, v[0]'h0 ≤ L - 1) ∧
        (∀ (idx : Nat) (hidx : idx < v.length), 1 ≤ idx → v[idx]'hidx ≤ u + i / L)) := by
  intro r
  induction r with
  | zero =>
    intro u
    have hdef : enumerateBlock 0 u L = (List.range L).reverse.map fun low => [low] := by
      simp [enumerateBlock]
    have hlen : ((List.range L).reverse.map fun low => [low]).length = L := by simp
    have hH0 : H_iter 0 u - u = 1 := by simp [H_iter]
    have hget : ∀ (i : Nat) (hi : i < ((List.range L).reverse.map fun low => [low]).length),
        ((List.range L).reverse.map fun low => [low])[i]'hi = [L - 1 - i] := by
      intro i hi
      simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
    rw [hdef]
    refine ⟨by rw [hlen, hH0, Nat.mul_one], ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      rfl
    · intro i j hi hj hij
      rw [hget i hi, hget j hj]
      simp only [revLexGt]
      right
      refine ⟨trivial, ?_⟩
      rw [hlen] at hi hj
      omega
    · intro i hi
      dsimp only
      rw [hget i hi]
      constructor
      · intro _; simp
      · intro idx hidx hge
        simp at hidx; omega
  | succ r ih =>
    have hloop : ∀ (k q : Nat), k ≤ q →
        (enumerateLoop r L k q).length = L * (iter (H_iter r) k q - q) ∧
        (∀ v ∈ enumerateLoop r L k q, v.length = r + 2 ∧ ∀ hlast : r + 1 < v.length, v[r + 1]'hlast < k) ∧
        (∀ (i j : Nat) (hi : i < (enumerateLoop r L k q).length) (hj : j < (enumerateLoop r L k q).length),
          i < j → revLexGt ((enumerateLoop r L k q)[i]'hi) ((enumerateLoop r L k q)[j]'hj)) ∧
        (∀ (i : Nat) (hi : i < (enumerateLoop r L k q).length),
          let v := (enumerateLoop r L k q)[i]'hi
          (∀ h0 : 0 < v.length, v[0]'h0 ≤ L - 1) ∧
          (∀ (idx : Nat) (hidx : idx < v.length), 1 ≤ idx → v[idx]'hidx ≤ q + i / L)) := by
      intro k
      induction k with
      | zero =>
        intro q _
        simp [enumerateLoop, iter]
      | succ k ihk =>
        intro q hkq
        have hsub := ih q
        have htail := ihk (H_iter r q) (Nat.le_trans (by omega) (H_iter_ge r q))
        rcases hsub with ⟨hsub_len, hsub_vlen, hsub_lex, hsub_cap⟩
        rcases htail with ⟨htail_len, htail_vlen, htail_lex, htail_cap⟩
        let part1 := (enumerateBlock r q L).map fun v => v ++ [k]
        let part2 := enumerateLoop r L k (H_iter r q)
        have hp1_len : part1.length = L * (H_iter r q - q) := by
          simp [part1, hsub_len]
        have hrows_eq : enumerateLoop r L (k + 1) q = part1 ++ part2 := by
          simp [enumerateLoop, part1, part2]
        have htot_len : (part1 ++ part2).length = L * (iter (H_iter r) (k + 1) q - q) := by
          rw [List.length_append, hp1_len, htail_len, ← Nat.mul_add]
          have h1 : q ≤ H_iter r q := H_iter_ge r q
          have h2 : H_iter r q ≤ iter (H_iter r) k (H_iter r q) := iter_H_ge r k (H_iter r q)
          rw [iter_succ_inner] at h2 ⊢
          congr 1
          omega
        rw [hrows_eq]
        refine ⟨htot_len, ?_, ?_, ?_⟩
        · intro v hv
          rw [List.mem_append] at hv
          rcases hv with hv1 | hv2
          · obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv1
            have hv0_len := hsub_vlen v0 hv0
            refine ⟨by simp [hv0_len], ?_⟩
            intro hlast
            have hget : (v0 ++ [k])[r + 1]'hlast = k := by
              rw [List.getElem_append_right (by omega)]
              simp [hv0_len]
            rw [hget]
            omega
          · obtain ⟨hv2_len, hv2_last⟩ := htail_vlen v hv2
            exact ⟨hv2_len, fun hlast => Nat.lt_trans (hv2_last hlast) (Nat.lt_succ_self k)⟩
        · intro i j hi hj hij
          by_cases hj1 : j < part1.length
          · have hi1 : i < part1.length := Nat.lt_trans hij hj1
            rw [List.getElem_append_left hi1, List.getElem_append_left hj1]
            simp only [part1, List.getElem_map]
            have hi0 : i < (enumerateBlock r q L).length := by simpa [part1] using hi1
            have hj0 : j < (enumerateBlock r q L).length := by simpa [part1] using hj1
            exact revLexGt_append_same k (hsub_lex i j hi0 hj0 hij)
          · have hj_ge : part1.length ≤ j := by omega
            rw [List.getElem_append_right hj_ge]
            have hj2 : j - part1.length < part2.length := by
              rw [List.length_append] at hj; omega
            by_cases hi1 : i < part1.length
            · rw [List.getElem_append_left hi1]
              have hi0 : i < (enumerateBlock r q L).length := by simpa [part1] using hi1
              have hv1_len : ((enumerateBlock r q L)[i]'hi0).length = r + 1 :=
                hsub_vlen _ (List.getElem_mem hi0)
              obtain ⟨hv2_len, hv2_last⟩ := htail_vlen _ (List.getElem_mem hj2)
              obtain ⟨init, last, hsplit, hinit_len, hlast_eq⟩ :=
                split_last_elem (part2[j - part1.length]'hj2) (by omega)
              have hlast_lt : last < k := by
                have hidx_eq : (part2[j - part1.length]'hj2).length - 1 = r + 1 := by omega
                have hget_last : last = (part2[j - part1.length]'hj2)[r + 1]'(by omega) := by
                  rw [hlast_eq]; congr 1
                rw [hget_last]
                exact hv2_last (by omega)
              rw [hsplit]
              simp only [part1, List.getElem_map]
              exact revLexGt_append_lt (by omega) hlast_lt
            · have hi_ge : part1.length ≤ i := by omega
              rw [List.getElem_append_right hi_ge]
              have hi2 : i - part1.length < part2.length := by
                rw [List.length_append] at hi; omega
              exact htail_lex (i - part1.length) (j - part1.length) hi2 hj2 (by omega)
        · intro i hi
          dsimp only
          by_cases hi1 : i < part1.length
          · rw [List.getElem_append_left hi1]
            have hi0 : i < (enumerateBlock r q L).length := by simpa [part1] using hi1
            have hv0_len : ((enumerateBlock r q L)[i]'hi0).length = r + 1 :=
              hsub_vlen _ (List.getElem_mem hi0)
            obtain ⟨hcap0, hcap_ge1⟩ := hsub_cap i hi0
            simp only [part1, List.getElem_map]
            constructor
            · intro h0
              rw [List.getElem_append_left (by omega)]
              exact hcap0 (by omega)
            · intro idx hidx hge1
              by_cases hlt_v0 : idx < ((enumerateBlock r q L)[i]'hi0).length
              · rw [List.getElem_append_left hlt_v0]
                exact hcap_ge1 idx hlt_v0 hge1
              · rw [List.getElem_append_right (by omega)]
                have hidx_eq : idx - ((enumerateBlock r q L)[i]'hi0).length = 0 := by
                  simp [hv0_len] at hidx; omega
                simp only [hidx_eq, List.getElem_cons_zero]
                exact Nat.le_trans (by omega : k ≤ q) (Nat.le_add_right _ _)
          · have hi_ge : part1.length ≤ i := by omega
            rw [List.getElem_append_right hi_ge]
            have hi2 : i - part1.length < part2.length := by
              rw [List.length_append] at hi; omega
            obtain ⟨hcap0, hcap_ge1⟩ := htail_cap (i - part1.length) hi2
            refine ⟨hcap0, fun idx hidx hge1 => ?_⟩
            have h1 : (part2[i - part1.length]'hi2)[idx]'hidx ≤ H_iter r q + (i - part1.length) / L :=
              hcap_ge1 idx hidx hge1
            have hq_le : q ≤ H_iter r q := H_iter_ge r q
            have hdiv_eq : H_iter r q + (i - part1.length) / L = q + i / L := by
              rw [hp1_len]
              have hmul_le : L * (H_iter r q - q) ≤ i := by rw [← hp1_len]; exact hi_ge
              have hrewrite : i = L * (H_iter r q - q) + (i - L * (H_iter r q - q)) := by omega
              have hdiv_add : (L * (H_iter r q - q) + (i - L * (H_iter r q - q))) / L =
                  (H_iter r q - q) + (i - L * (H_iter r q - q)) / L := by
                rw [Nat.mul_add_div (by omega)]
              have hdiv_eq' : i / L = (L * (H_iter r q - q) + (i - L * (H_iter r q - q))) / L :=
                congrArg (· / L) hrewrite
              rw [hdiv_add] at hdiv_eq'
              omega
            omega
    intro u
    have hdef : enumerateBlock (r + 1) u L = enumerateLoop r L u u := by
      simp [enumerateBlock]
    rw [hdef]
    obtain ⟨hl, hv, hlex, hcap⟩ := hloop u u (Nat.le_refl u)
    exact ⟨hl, fun v hmem => (hv v hmem).1, hlex, hcap⟩

/-- Sum `∑_{j=1}^d (j + 1) = d * (d + 3) / 2 = W_weight d`. -/
private theorem sum_weights_eq_W (d : Nat) :
    vecWeightFrom 2 (List.replicate d 1) = W_weight d := by
  have hgen : ∀ (a n : Nat), 2 * vecWeightFrom a (List.replicate n 1) = n * (2 * a + n - 1) := by
    intro a n
    induction n generalizing a with
    | zero => simp [vecWeightFrom]
    | succ n ih =>
      simp only [List.replicate_succ, vecWeightFrom, Nat.mul_one]
      have h1 := ih (a + 1)
      have hmul : (n + 1) * (2 * a + (n + 1) - 1) = 2 * a + n * (2 * (a + 1) + n - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
        have heq : 2 * a + (n + 1) - 1 = 2 * a + n := by omega
        have heq2 : 2 * (a + 1) + n - 1 = (2 * a + n) + 1 := by omega
        rw [heq, heq2, Nat.mul_add n (2 * a + n) 1, Nat.mul_one]
        omega
      omega
  have h2 := hgen 2 d
  have h2W : 2 * W_weight d = d * (d + 3) := by
    unfold W_weight
    have heven : 2 ∣ d * (d + 3) := by
      by_cases hpar : d % 2 = 0
      · refine ⟨(d / 2) * (d + 3), ?_⟩
        have hd2 : d = 2 * (d / 2) := by omega
        calc d * (d + 3) = (2 * (d / 2)) * (d + 3) := by rw [← hd2]
          _ = 2 * ((d / 2) * (d + 3)) := Nat.mul_assoc 2 (d / 2) (d + 3)
      · refine ⟨d * ((d + 3) / 2), ?_⟩
        have hd3 : d + 3 = 2 * ((d + 3) / 2) := by omega
        calc d * (d + 3) = d * (2 * ((d + 3) / 2)) := by rw [← hd3]
          _ = 2 * (d * ((d + 3) / 2)) := Nat.mul_left_comm d 2 ((d + 3) / 2)
    exact Nat.mul_div_cancel' heven
  have h3 : d * (2 * 2 + d - 1) = d * (d + 3) := by congr 1; omega
  omega

/-- Upper bound on `vecWeight v` when `v.length = d + 1`, `v[0] ≤ L - 1`, and `v[j] ≤ q` for `j ≥ 1`. -/
private theorem vecWeight_bound (d L q : Nat) (v : List Nat) (hv : v.length = d + 1)
    (h0 : ∀ h : 0 < v.length, v[0]'h ≤ L - 1)
    (hrest : ∀ (idx : Nat) (hidx : idx < v.length), 1 ≤ idx → v[idx]'hidx ≤ q) :
    vecWeight v ≤ (L - 1) + W_weight d * q := by
  cases v with
  | nil => simp at hv
  | cons v0 vs =>
    have hvs_len : vs.length = d := by simp at hv; exact hv
    have hv0_le : v0 ≤ L - 1 := h0 (Nat.zero_lt_succ _)
    have hvs_le : ∀ (j : Nat) (hj : j < vs.length), vs[j]'hj ≤ q := fun j hj =>
      hrest (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_le_succ (Nat.zero_le _))
    have htail : ∀ (a : Nat) (xs : List Nat),
        (∀ (j : Nat) (hj : j < xs.length), xs[j]'hj ≤ q) →
        vecWeightFrom a xs ≤ vecWeightFrom a (List.replicate xs.length 1) * q := by
      intro a xs
      induction xs generalizing a with
      | nil => intro _; simp [vecWeightFrom]
      | cons x xs ih =>
        intro hxs
        simp only [List.length_cons, List.replicate_succ, vecWeightFrom, Nat.mul_one, Nat.add_mul]
        have hx : x ≤ q := hxs 0 (Nat.zero_lt_succ _)
        have h1 : a * x ≤ a * q := Nat.mul_le_mul_left a hx
        have h2 := ih (a + 1) (fun j hj => hxs (j + 1) (Nat.succ_lt_succ hj))
        omega
    have htail_bound := htail 2 vs hvs_le
    rw [hvs_len, sum_weights_eq_W d] at htail_bound
    change 1 * v0 + vecWeightFrom 2 vs ≤ (L - 1) + W_weight d * q
    omega

/-- Guarded-tree vertex budget for ALL `d ≥ 0` and `u ≥ 2` (extending `guarded_tree_size_budget` to `d = 0`). -/
theorem guarded_tree_size_budget_all (d u : Nat) (hu : 2 ≤ u) :
    d + 2 + u + W_weight d * u + (scale d - 1) ≤ scale d * u := by
  cases d with
  | zero =>
    change 0 + 2 + u + 0 * u + (24 - 1) ≤ 24 * u
    omega
  | succ d' =>
    exact guarded_tree_size_budget (d' + 1) u (by omega) hu

/-- Guarded block for a single payload tree `T : LTree 1` starting at quotient `u`. -/
def guardedBlock (d u : Nat) (T : LTree 1) : List (LTree 3) :=
  (enumerateBlock d u (scale d)).map (guarded d (toAllC1 T))

/-- Sequential concatenation of all guarded blocks for a list of payload trees, starting at quotient `u`. -/
def buildBlocks (d : Nat) : Nat → List (LTree 1) → List (LTree 3)
  | _, [] => []
  | u, T :: rest => guardedBlock d u T ++ buildBlocks d (H_iter d u) rest

private theorem scale_ge_24 (d : Nat) : 24 ≤ scale d := by
  unfold scale; omega

/-- Full validity + badness invariants of `buildBlocks d u ts` starting at 1-indexed position `scale d * u`. -/
private theorem buildBlocks_spec (d : Nat) :
    ∀ (ts : List (LTree 1)) (u : Nat),
      2 ≤ u →
      (∀ (i : Nat) (hi : i < ts.length), (ts[i]'hi).size ≤ iter (H_iter d) i u) →
      (∀ (i j : Nat) (hi : i < ts.length) (hj : j < ts.length), i < j → ¬ Embed (ts[i]'hi) (ts[j]'hj)) →
      (buildBlocks d u ts).length = scale d * (iter (H_iter d) ts.length u - u) ∧
      (∀ t ∈ buildBlocks d u ts, ∀ a, t.hasLabel a → a = c1) ∧
      (∀ (k : Nat) (hk : k < (buildBlocks d u ts).length), ((buildBlocks d u ts)[k]'hk).size ≤ scale d * u + k) ∧
      (∀ (i j : Nat) (hi : i < (buildBlocks d u ts).length) (hj : j < (buildBlocks d u ts).length),
        i < j → ¬ Embed ((buildBlocks d u ts)[i]'hi) ((buildBlocks d u ts)[j]'hj)) ∧
      (∀ t ∈ buildBlocks d u ts, ∃ (idx : Nat) (hidx : idx < ts.length) (v : List Nat),
        v.length = d + 1 ∧ t = guarded d (toAllC1 (ts[idx]'hidx)) v) := by
  intro ts
  induction ts with
  | nil =>
    intro u _ _ _
    simp [buildBlocks, iter]
  | cons T rest ih =>
    intro u hu hsz hbad
    have hL : 1 ≤ scale d := Nat.le_trans (by decide) (scale_ge_24 d)
    obtain ⟨hb_len, hb_vlen, hb_lex, hb_cap⟩ := enumerateBlock_spec (scale d) hL d u
    have hT_sz : T.size ≤ u := hsz 0 (Nat.zero_lt_succ _)
    have hu_next_ge : 2 ≤ H_iter d u := Nat.le_trans hu (H_iter_ge d u)
    have hrest_sz : ∀ (i : Nat) (hi : i < rest.length), (rest[i]'hi).size ≤ iter (H_iter d) i (H_iter d u) := by
      intro i hi
      rw [iter_succ_inner]
      exact hsz (i + 1) (Nat.succ_lt_succ hi)
    have hrest_bad : ∀ (i j : Nat) (hi : i < rest.length) (hj : j < rest.length),
        i < j → ¬ Embed (rest[i]'hi) (rest[j]'hj) := fun i j hi hj hij =>
      hbad (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
    obtain ⟨hr_len, hr_c1, hr_sz, hr_bad, hr_form⟩ := ih (H_iter d u) hu_next_ge hrest_sz hrest_bad
    let part1 := guardedBlock d u T
    let part2 := buildBlocks d (H_iter d u) rest
    have hdef : buildBlocks d u (T :: rest) = part1 ++ part2 := rfl
    have hp1_len : part1.length = scale d * (H_iter d u - u) := by
      simp [part1, guardedBlock, hb_len]
    have htot_len : (part1 ++ part2).length = scale d * (iter (H_iter d) (rest.length + 1) u - u) := by
      rw [List.length_append, hp1_len, hr_len, ← Nat.mul_add]
      have h1 : u ≤ H_iter d u := H_iter_ge d u
      have h2 : H_iter d u ≤ iter (H_iter d) rest.length (H_iter d u) := iter_H_ge d rest.length (H_iter d u)
      rw [iter_succ_inner] at h2 ⊢
      congr 1
      omega
    rw [hdef]
    refine ⟨htot_len, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [List.mem_append] at ht
      rcases ht with ht1 | ht2
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht1
        exact guarded_only_c1 d (toAllC1 T) (toAllC1_only_c1 T) v
      · exact hr_c1 t ht2
    · intro k hk
      by_cases hk1 : k < part1.length
      · rw [List.getElem_append_left hk1]
        have hk0 : k < (enumerateBlock d u (scale d)).length := by simpa [part1, guardedBlock] using hk1
        let v := (enumerateBlock d u (scale d))[k]'hk0
        have hv_len : v.length = d + 1 := hb_vlen v (List.getElem_mem hk0)
        obtain ⟨hcap0, hcap1⟩ := hb_cap k hk0
        have hwt := vecWeight_bound d (scale d) (u + k / scale d) v hv_len hcap0 hcap1
        have hq_ge2 : 2 ≤ u + k / scale d := Nat.le_trans hu (Nat.le_add_right _ _)
        have hbudget := guarded_tree_size_budget_all d (u + k / scale d) hq_ge2
        have hmul_div : scale d * (k / scale d) ≤ k := Nat.mul_div_le k (scale d)
        have hT_le_q : T.size ≤ u + k / scale d := Nat.le_trans hT_sz (Nat.le_add_right _ _)
        simp only [part1, guardedBlock, List.getElem_map]
        rw [guarded_size, toAllC1_size]
        have hexp : scale d * (u + k / scale d) = scale d * u + scale d * (k / scale d) :=
          Nat.mul_add _ _ _
        have hwt' : vecWeight ((enumerateBlock d u (scale d))[k]'hk0) ≤ (scale d - 1) + W_weight d * (u + k / scale d) := hwt
        omega
      · have hk_ge : part1.length ≤ k := by omega
        rw [List.getElem_append_right hk_ge]
        have hk2 : k - part1.length < part2.length := by rw [List.length_append] at hk; omega
        have h2 : (part2[k - part1.length]'hk2).size ≤ scale d * H_iter d u + (k - part1.length) :=
          hr_sz (k - part1.length) hk2
        have h1 : u ≤ H_iter d u := H_iter_ge d u
        have heq : scale d * H_iter d u + (k - part1.length) = scale d * u + k := by
          rw [hp1_len] at hk_ge ⊢
          have hmul : scale d * u + scale d * (H_iter d u - u) = scale d * H_iter d u := by
            rw [← Nat.mul_add, Nat.add_sub_cancel' h1]
          omega
        omega
    · intro i j hi hj hij hemb
      by_cases hj1 : j < part1.length
      · have hi1 : i < part1.length := Nat.lt_trans hij hj1
        rw [List.getElem_append_left hi1, List.getElem_append_left hj1] at hemb
        have hi0 : i < (enumerateBlock d u (scale d)).length := by simpa [part1, guardedBlock] using hi1
        have hj0 : j < (enumerateBlock d u (scale d)).length := by simpa [part1, guardedBlock] using hj1
        have hgt := hb_lex i j hi0 hj0 hij
        have hw_len := hb_vlen _ (List.getElem_mem hj0)
        simp only [part1, guardedBlock, List.getElem_map] at hemb
        exact guarded_embed_same_payload_lex hw_len hgt hemb
      · have hj_ge : part1.length ≤ j := by omega
        have hj2 : j - part1.length < part2.length := by rw [List.length_append] at hj; omega
        rw [List.getElem_append_right hj_ge] at hemb
        by_cases hi1 : i < part1.length
        · rw [List.getElem_append_left hi1] at hemb
          have hi0 : i < (enumerateBlock d u (scale d)).length := by simpa [part1, guardedBlock] using hi1
          obtain ⟨idx, hidx, wv, hwv_len, hform⟩ := hr_form _ (List.getElem_mem hj2)
          rw [hform] at hemb
          simp only [part1, guardedBlock, List.getElem_map] at hemb
          have hp_emb := guarded_embed_payload hwv_len hemb
          have hT_emb := embed_of_toAllC1 hp_emb
          exact hbad 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) (Nat.zero_lt_succ _) hT_emb
        · have hi_ge : part1.length ≤ i := by omega
          have hi2 : i - part1.length < part2.length := by rw [List.length_append] at hi; omega
          rw [List.getElem_append_right hi_ge] at hemb
          exact hr_bad (i - part1.length) (j - part1.length) hi2 hj2 (by omega) hemb
    · intro t ht
      rw [List.mem_append] at ht
      rcases ht with ht1 | ht2
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht1
        exact ⟨0, Nat.zero_lt_succ _, v, hb_vlen v hv, rfl⟩
      · obtain ⟨idx, hidx, v, hv_len, rfl⟩ := hr_form t ht2
        exact ⟨idx + 1, Nat.succ_lt_succ hidx, v, hv_len, rfl⟩

/-- Helper: `H_iter d (max 2 (max x (i + 1))) ≤ iter (H_iter d) i (H_iter d (max 2 x))`. -/
private theorem size_bound_le_iter_u0 (d x : Nat) :
    ∀ i : Nat, H_iter d (max 2 (max x (i + 1))) ≤ iter (H_iter d) i (H_iter d (max 2 x)) := by
  intro i
  cases i with
  | zero =>
    have hmax : max 2 (max x 1) = max 2 x := by omega
    rw [hmax, iter_zero]
    exact Nat.le_refl _
  | succ k =>
    rw [iter_succ]
    apply H_iter_mono d
    have hgrow : ∀ n y, 1 ≤ y → y + n ≤ iter (H_iter d) n y := by
      intro n
      induction n with
      | zero => intro y _; simp [iter]
      | succ n ihn =>
        intro y hy
        rw [iter_succ]
        have h1 := ihn y hy
        have h2 := H_iter_strict_pos d (iter (H_iter d) n y) (by omega)
        omega
    have hu0_gt : max 2 x + 1 ≤ H_iter d (max 2 x) :=
      H_iter_strict_pos d (max 2 x) (by omega)
    have hkn := hgrow k (H_iter d (max 2 x)) (by omega)
    omega

/--
**Theorem 3.11 (Full Formal Discharge of `CombStartupAndPaddingContract` — ZERO Custom Axioms!).**
Given any rank `d`, seed `x`, 4-letter block-bad word `w` with `B_pad d x ≤ 14 + 5 * (w.length / 2)`,
and PR-bounded bad sequence `seq : PRBoundedBadTreeSeq d x`, truncating `markedPrefix w` to length
`B_pad d x - 1` and appending `buildBlocks d (H_iter d (max 2 x)) seq.trees` yields a valid
3-labeled Kruskal sequence of length `≥ seq.len`.
-/
theorem combStartupAndPadding_proved : CombStartupAndPaddingContract := by
  intro d x w seq hbad hpad_le
  let u0 := H_iter d (max 2 x)
  have hu0_ge2 : 2 ≤ u0 := Nat.le_trans (by omega) (H_iter_ge d (max 2 x))
  have hBpad_eq : B_pad d x = scale d * u0 := rfl
  have hBpad_pos : 1 ≤ B_pad d x := by
    have hs := scale_ge_24 d
    rw [hBpad_eq]
    have : 24 * 2 ≤ scale d * u0 := Nat.mul_le_mul hs hu0_ge2
    omega
  let pref := (markedPrefix w).take (B_pad d x - 1)
  have hpref_len : pref.length = B_pad d x - 1 := by
    rw [List.length_take, markedPrefix_length w]
    omega
  have hpref_valid : IsValidTreeSeq 3 pref := (markedPrefix_valid w hbad).take (B_pad d x - 1)
  have hpref_c23 : ∀ t ∈ pref, t.hasLabel c2 ∨ t.hasLabel c3 := fun t ht =>
    markedPrefix_has_c2_or_c3 w t (List.mem_of_mem_take ht)
  have hseq_sz : ∀ (i : Nat) (hi : i < seq.trees.length),
      (seq.trees[i]'hi).size ≤ iter (H_iter d) i u0 := fun i hi =>
    Nat.le_trans (seq.size_bound i hi) (size_bound_le_iter_u0 d x i)
  obtain ⟨hbl_len, hbl_c1, hbl_sz, hbl_bad, _⟩ :=
    buildBlocks_spec d seq.trees u0 hu0_ge2 hseq_sz seq.is_bad
  let suff := buildBlocks d u0 seq.trees
  refine ⟨pref ++ suff, ?_, ?_⟩
  · constructor
    · intro i hi
      by_cases hp : i < pref.length
      · rw [List.getElem_append_left hp]
        exact hpref_valid.1 i hp
      · have hge : pref.length ≤ i := by omega
        rw [List.getElem_append_right hge]
        have hs : i - pref.length < suff.length := by rw [List.length_append] at hi; omega
        have hsz : (suff[i - pref.length]'hs).size ≤ scale d * u0 + (i - pref.length) :=
          hbl_sz (i - pref.length) hs
        omega
    · intro i j hi hj hij hemb
      by_cases hj_p : j < pref.length
      · have hi_p : i < pref.length := Nat.lt_trans hij hj_p
        rw [List.getElem_append_left hi_p, List.getElem_append_left hj_p] at hemb
        exact hpref_valid.2 i j hi_p hj_p hij hemb
      · have hj_ge : pref.length ≤ j := by omega
        have hj_s : j - pref.length < suff.length := by rw [List.length_append] at hj; omega
        rw [List.getElem_append_right hj_ge] at hemb
        by_cases hi_p : i < pref.length
        · rw [List.getElem_append_left hi_p] at hemb
          have hc23 := hpref_c23 _ (List.getElem_mem hi_p)
          have honly := hbl_c1 _ (List.getElem_mem hj_s)
          rcases hc23 with hc2 | hc3
          · have heq := honly c2 (Embed.hasLabel_mono hemb hc2)
            have : (1 : Nat) = 0 := congrArg Fin.val heq; omega
          · have heq := honly c3 (Embed.hasLabel_mono hemb hc3)
            have : (2 : Nat) = 0 := congrArg Fin.val heq; omega
        · have hi_ge : pref.length ≤ i := by omega
          have hi_s : i - pref.length < suff.length := by rw [List.length_append] at hi; omega
          rw [List.getElem_append_right hi_ge] at hemb
          exact hbl_bad (i - pref.length) (j - pref.length) hi_s hj_s (by omega) hemb
  · rw [List.length_append, hpref_len, hbl_len, seq.trees_len]
    have hgrow : ∀ n y, 1 ≤ y → y + n ≤ iter (H_iter d) n y := by
      intro n
      induction n with
      | zero => intro y _; simp [iter]
      | succ n ihn =>
        intro y hy
        rw [iter_succ]
        have h1 := ihn y hy
        have h2 := H_iter_strict_pos d (iter (H_iter d) n y) (by omega)
        omega
    have hiter_ge : u0 + seq.len ≤ iter (H_iter d) seq.len u0 := hgrow seq.len u0 (by omega)
    have hsc := scale_ge_24 d
    have hmul_ge : 24 * seq.len ≤ scale d * (iter (H_iter d) seq.len u0 - u0) :=
      Nat.mul_le_mul hsc (by omega)
    omega

/-! ### Part 6: Discharged Master Bridge Corollaries (Zero `CombStartupAndPaddingContract` Hypothesis!) -/

/--
**Discharged Protocol C Master Bridge (Kruskal-Sequence Form):**
Eliminates `CombStartupAndPaddingContract` completely! Uses ONLY `friedman_2001_n4_lower_bound`.
-/
theorem rw_proof_implies_valid_tree3_seq_witness_discharged
    (sys : RWProofSystem)
    (hA2 : A2ControlledDescentContract sys)
    (p : sys.RWProof)
    (hClosed : sys.isClosed p)
    (hDom : sys.checkDomain p)
    (hProves : sys.proves p sys.exists_u_I)
    (hLen : sys.asciiLength p ≤ tower 1000) :
    ∃ u : Nat, HasValidTreeSeq 3 (u + 1) ∧ sys.I_sat_arith u :=
  rw_proof_implies_valid_tree3_seq_witness sys hA2 combStartupAndPadding_proved
    p hClosed hDom hProves hLen

/--
**Discharged Protocol C Master Bridge (`u < TREE3` Form):**
Eliminates `CombStartupAndPaddingContract` completely! Uses ONLY the two peer-reviewed published
axioms `kruskal_tree_theorem_1960` and `friedman_2001_n4_lower_bound`.
-/
theorem rw_proof_implies_witness_lt_TREE3_discharged
    (sys : RWProofSystem)
    (hA2 : A2ControlledDescentContract sys)
    (p : sys.RWProof)
    (hClosed : sys.isClosed p)
    (hDom : sys.checkDomain p)
    (hProves : sys.proves p sys.exists_u_I)
    (hLen : sys.asciiLength p ≤ tower 1000) :
    ∃ u : Nat, u < TREE3 ∧ sys.I_sat_arith u :=
  rw_proof_implies_witness_lt_TREE3 sys hA2 combStartupAndPadding_proved
    p hClosed hDom hProves hLen

end ProtocolC.CombStartup
