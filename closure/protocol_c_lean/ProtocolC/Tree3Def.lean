/-
Copyright (c) 2026 Hadwiger-Nelson Protocol C Formalization Team (PC-5).
Pure Lean 4 (`Init` only — zero Mathlib, zero custom axioms, zero `sorry`, zero `native_decide`).

Exact formal definitions of:
1. Finite `k`-labeled rooted unordered trees `LTree k`, vertex count `LTree.size`.
2. Kruskal (1960) / Friedman inf-preserving, label-preserving homeomorphic tree embedding `Embed`.
3. Valid finite Kruskal bad sequences `IsValidTreeSeq k ts`, exact length witnesses `HasValidTreeSeq k N`,
   and upper bounds `TreeSeqLenBound k N`.
4. Exact non-vacuity and small-value theorems (zero custom axioms):
   - `tree1_exact : HasValidTreeSeq 1 1 ∧ TreeSeqLenBound 1 1`  (i.e. TREE(1) = 1)
   - `tree2_exact : HasValidTreeSeq 2 3 ∧ TreeSeqLenBound 2 3`  (i.e. TREE(2) = 3)
   - `tree3_has_len_4 : HasValidTreeSeq 3 4`                     (i.e. TREE(3) > 3)
   - `tree3_has_len_6 : HasValidTreeSeq 3 6`                     (i.e. TREE(3) ≥ 6)
5. Finite-size tree enumeration (`treesOfSizeLE`, `mem_treesOfSizeLE`) and prefix closure
   (`IsValidTreeSeq.take`) needed to deduce `∃ N, TreeSeqLenBound k N` from Kruskal's WQO
   theorem via König's Lemma.
-/

namespace ProtocolC.Tree3Def

/-- Finite `k`-labeled rooted unordered tree (nodes labeled in `Fin k`). -/
inductive LTree (k : Nat) : Type where
  | node (label : Fin k) (children : List (LTree k)) : LTree k
  deriving Repr

namespace LTree

/-- Root label of a labeled tree. -/
def label {k : Nat} : LTree k → Fin k
  | .node l _ => l

/-- List of immediate child subtrees. -/
def children {k : Nat} : LTree k → List (LTree k)
  | .node _ cs => cs

/-- Total vertex count of a labeled tree, with mutual forest sum. -/
def size {k : Nat} : LTree k → Nat
  | .node _ cs => 1 + sizeList cs
where
  sizeList {k : Nat} : List (LTree k) → Nat
    | [] => 0
    | t :: ts => size t + sizeList ts

theorem size_node {k : Nat} (l : Fin k) (cs : List (LTree k)) :
    (LTree.node l cs).size = 1 + size.sizeList cs := rfl

theorem sizeList_nil {k : Nat} : size.sizeList ([] : List (LTree k)) = 0 := rfl

theorem sizeList_cons {k : Nat} (t : LTree k) (ts : List (LTree k)) :
    size.sizeList (t :: ts) = t.size + size.sizeList ts := rfl

theorem size_pos {k : Nat} (t : LTree k) : 0 < t.size := by
  cases t with
  | node l cs =>
    rw [size_node]
    omega

theorem size_ge_one {k : Nat} (t : LTree k) : 1 ≤ t.size :=
  size_pos t

theorem size_mem_lt {k : Nat} (l : Fin k) {cs : List (LTree k)} {c : LTree k}
    (hc : c ∈ cs) : c.size < (LTree.node l cs).size := by
  have hle : ∀ {ts : List (LTree k)}, c ∈ ts → c.size ≤ size.sizeList ts := by
    intro ts hmem
    induction ts with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [List.mem_cons] at hmem
      simp only [sizeList_cons]
      rcases hmem with rfl | htail
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih htail) (Nat.le_add_left _ _)
  have h1 := hle hc
  rw [size_node]
  omega

theorem length_le_sizeList {k : Nat} (cs : List (LTree k)) :
    cs.length ≤ size.sizeList cs := by
  induction cs with
  | nil => simp [size.sizeList]
  | cons x xs ih =>
    simp only [List.length_cons, sizeList_cons]
    have hx := size_ge_one x
    omega

/-- Predicate that label `a` occurs somewhere in tree `t`. -/
def hasLabel {k : Nat} (a : Fin k) : LTree k → Prop
  | .node l cs => l = a ∨ hasLabelList a cs
where
  hasLabelList {k : Nat} (a : Fin k) : List (LTree k) → Prop
    | [] => False
    | t :: ts => hasLabel a t ∨ hasLabelList a ts

theorem hasLabelList_iff {k : Nat} (a : Fin k) (cs : List (LTree k)) :
    hasLabel.hasLabelList a cs ↔ ∃ c ∈ cs, hasLabel a c := by
  induction cs with
  | nil => simp [hasLabel.hasLabelList]
  | cons x xs ih =>
    simp [hasLabel.hasLabelList, ih]

theorem hasLabel_node_iff {k : Nat} (a l : Fin k) (cs : List (LTree k)) :
    hasLabel a (.node l cs) ↔ l = a ∨ ∃ c ∈ cs, hasLabel a c := by
  simp [hasLabel, hasLabelList_iff]

end LTree

/--
Kruskal (1960) / Friedman inf-preserving, label-preserving homeomorphic tree embedding
on finite `k`-labeled rooted unordered trees (`Fin k` with discrete label equality).

`Embed t₁ t₂` holds iff there is an injective, label-preserving, infimum-preserving map
`V(t₁) ↪ V(t₂)`, characterized inductively by:
- `descend`: `t₁` embeds into some immediate child `c` of `t₂`;
- `branch`: `t₁` and `t₂` have equal root labels, and there is an injective map `f`
  from the child indices of `t₁` to the child indices of `t₂` such that each child `cs₁[i]`
  embeds into `cs₂[f i]`.
-/
inductive Embed {k : Nat} : LTree k → LTree k → Prop where
  | descend {t₁ : LTree k} {l₂ : Fin k} {cs₂ : List (LTree k)} {c : LTree k}
      (hc : c ∈ cs₂) (h : Embed t₁ c) :
      Embed t₁ (.node l₂ cs₂)
  | branch {l : Fin k} {cs₁ cs₂ : List (LTree k)}
      (f : Fin cs₁.length → Fin cs₂.length)
      (hf_inj : ∀ i j, f i = f j → i = j)
      (hf_emb : ∀ i : Fin cs₁.length, Embed cs₁[i] cs₂[f i]) :
      Embed (.node l cs₁) (.node l cs₂)

namespace Embed

/-- Reflexivity of Kruskal tree embedding. -/
theorem refl {k : Nat} (t : LTree k) : Embed t t := by
  match t with
  | .node l cs =>
    refine Embed.branch id (fun _ _ h => h) ?_
    intro i
    have _ : cs[i].size < (LTree.node l cs).size :=
      LTree.size_mem_lt l (List.getElem_mem i.isLt)
    exact refl cs[i]
termination_by t.size

/-- Transitivity of Kruskal tree embedding. -/
theorem trans {k : Nat} {t₁ t₂ t₃ : LTree k}
    (h₁₂ : Embed t₁ t₂) (h₂₃ : Embed t₂ t₃) : Embed t₁ t₃ := by
  match t₂, t₃, h₂₃ with
  | _, .node l₃ cs₃, .descend (c := c) hc hsub =>
    have _ : c.size < (LTree.node l₃ cs₃).size := LTree.size_mem_lt l₃ hc
    exact Embed.descend hc (trans h₁₂ hsub)
  | .node l₂ cs₂, .node _ cs₃, .branch g hg_inj hg_emb =>
    match t₁, h₁₂ with
    | t₁, .descend (c := c₁) hc₁ hsub₁ =>
      have ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hc₁
      let i : Fin cs₂.length := ⟨idx, hlt⟩
      have hsub₁' : Embed t₁ cs₂[i] := heq ▸ hsub₁
      have h1 : cs₂[idx].size < (LTree.node l₂ cs₂).size :=
        LTree.size_mem_lt l₂ (List.getElem_mem hlt)
      have h2 : cs₃[(g ⟨idx, hlt⟩).val].size < (LTree.node l₂ cs₃).size :=
        LTree.size_mem_lt l₂ (List.getElem_mem (g ⟨idx, hlt⟩).isLt)
      exact Embed.descend (List.getElem_mem (g i).isLt) (trans hsub₁' (hg_emb i))
    | .node _ cs₁, .branch f hf_inj hf_emb =>
      refine Embed.branch (fun i => g (f i)) ?_ ?_
      · intro i j hij
        exact hf_inj i j (hg_inj (f i) (f j) hij)
      · intro i
        have _ : cs₂[(f i).val].size < (LTree.node l₂ cs₂).size :=
          LTree.size_mem_lt l₂ (List.getElem_mem (f i).isLt)
        have _ : cs₃[(g (f i)).val].size < (LTree.node l₂ cs₃).size :=
          LTree.size_mem_lt l₂ (List.getElem_mem (g (f i)).isLt)
        exact trans (hf_emb i) (hg_emb (f i))
termination_by t₂.size + t₃.size

/-- Helper: sum of a function over a list bounded via an injection into another list. -/
private theorem sum_le_of_inj {α : Type} (w : α → Nat) :
    ∀ (xs ys : List α) (f : Fin xs.length → Fin ys.length),
      (∀ i j, f i = f j → i = j) →
      (∀ i, w xs[i] ≤ w ys[f i]) →
      (xs.map w).sum ≤ (ys.map w).sum := by
  intro xs
  induction xs with
  | nil =>
    intro ys f _ _
    simp
  | cons x xs ih =>
    intro ys f hf_inj hf_le
    let idx0 : Fin ys.length := f ⟨0, Nat.zero_lt_succ _⟩
    let ys' : List α := ys.eraseIdx idx0.val
    have hys'_len : ys'.length = ys.length - 1 := by
      simp [ys', List.length_eraseIdx, idx0.isLt]
    let f' : Fin xs.length → Fin ys'.length := fun i =>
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
    have hf'_val : ∀ i : Fin xs.length,
        (f' i).val = if (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val < idx0.val
          then (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val
          else (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val - 1 := by
      intro i
      dsimp only [f']
      split <;> rfl
    have hf'_inj : ∀ i₁ i₂, f' i₁ = f' i₂ → i₁ = i₂ := by
      intro i₁ i₂ hEq
      have hval : (f' i₁).val = (f' i₂).val := congrArg Fin.val hEq
      rw [hf'_val i₁, hf'_val i₂] at hval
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
    have hf'_le : ∀ i : Fin xs.length, w xs[i] ≤ w ys'[f' i] := by
      intro i
      let j := f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      have hne : j.val ≠ idx0.val := by
        intro heq
        have h0 := hf_inj ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩ (Fin.ext heq)
        have : i.val + 1 = 0 := congrArg Fin.val h0
        omega
      have hget : ys'[f' i] = ys[j] := by
        change (ys.eraseIdx idx0.val)[(f' i).val]'((f' i).isLt) = ys[j.val]'(j.isLt)
        rw [List.getElem_eraseIdx]
        have hv : (f' i).val = if j.val < idx0.val then j.val else j.val - 1 := hf'_val i
        by_cases hlt : j.val < idx0.val
        · have hv' : (f' i).val = j.val := by rw [hv]; simp [hlt]
          simp [hv', hlt]
        · have hv' : (f' i).val = j.val - 1 := by rw [hv]; simp [hlt]
          have hge : ¬ ((f' i).val < idx0.val) := by omega
          have hplus : (f' i).val + 1 = j.val := by omega
          simp [hge, hplus]
      rw [hget]
      exact hf_le ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have htail : (xs.map w).sum ≤ (ys'.map w).sum := ih ys' f' hf'_inj hf'_le
    have hhead : w x ≤ w (ys[idx0.val]'(idx0.isLt)) := hf_le ⟨0, Nat.zero_lt_succ _⟩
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
          have hsub := iha m (Nat.lt_of_succ_lt_succ hn)
          omega
    have hsplit : (ys.map w).sum = w (ys[idx0.val]'(idx0.isLt)) + (ys'.map w).sum :=
      hsum_split ys idx0.val idx0.isLt
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sizeList_eq_map_sum {k : Nat} (cs : List (LTree k)) :
    LTree.size.sizeList cs = (cs.map LTree.size).sum := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    simp [LTree.sizeList_cons, ih]

/-- Any Kruskal tree embedding is size-monotone (`t₁ ≼ t₂ → size t₁ ≤ size t₂`). -/
theorem size_le {k : Nat} {t₁ t₂ : LTree k} (h : Embed t₁ t₂) : t₁.size ≤ t₂.size := by
  match t₁, t₂, h with
  | t₁, .node l₂ cs₂, .descend (c := c) hc hsub =>
    have h2 : c.size < (LTree.node l₂ cs₂).size := LTree.size_mem_lt l₂ hc
    have h1 := size_le hsub
    omega
  | .node l cs₁, .node _ cs₂, .branch f hf_inj hf_emb =>
    simp only [LTree.size_node, sizeList_eq_map_sum]
    have hstep : ∀ i : Fin cs₁.length, cs₁[i].size ≤ cs₂[f i].size := by
      intro i
      have _ : cs₂[f i].size < (LTree.node l cs₂).size :=
        LTree.size_mem_lt l (List.getElem_mem (f i).isLt)
      exact size_le (hf_emb i)
    have hsum := sum_le_of_inj LTree.size cs₁ cs₂ f hf_inj hstep
    omega
termination_by t₂.size

/-- Embedding preserves presence of labels: if `a` occurs in `t₁` and `t₁ ≼ t₂`, then `a` occurs in `t₂`. -/
theorem hasLabel_mono {k : Nat} {a : Fin k} {t₁ t₂ : LTree k}
    (h : Embed t₁ t₂) (ha : t₁.hasLabel a) : t₂.hasLabel a := by
  match t₁, t₂, h with
  | t₁, .node l₂ cs₂, .descend (c := c) hc hsub =>
    have _ : c.size < (LTree.node l₂ cs₂).size := LTree.size_mem_lt l₂ hc
    rw [LTree.hasLabel_node_iff]
    exact Or.inr ⟨c, hc, hasLabel_mono hsub ha⟩
  | .node l cs₁, .node _ cs₂, .branch f _ hf_emb =>
    rw [LTree.hasLabel_node_iff] at ha ⊢
    rcases ha with rfl | ⟨c, hc, hca⟩
    · exact Or.inl rfl
    · obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hc
      have _ : cs₂[f ⟨idx, hlt⟩].size < (LTree.node l cs₂).size :=
        LTree.size_mem_lt l (List.getElem_mem (f ⟨idx, hlt⟩).isLt)
      exact Or.inr ⟨cs₂[f ⟨idx, hlt⟩], List.getElem_mem (f ⟨idx, hlt⟩).isLt,
        hasLabel_mono (hf_emb ⟨idx, hlt⟩) hca⟩
termination_by t₂.size

/-- A single-vertex tree `node a []` embeds into `t` iff label `a` occurs in `t`. -/
theorem leaf_embed_iff {k : Nat} (a : Fin k) (t : LTree k) :
    Embed (.node a []) t ↔ t.hasLabel a := by
  constructor
  · intro h
    exact hasLabel_mono h (by rw [LTree.hasLabel_node_iff]; exact Or.inl rfl)
  · intro ha
    match t with
    | .node l cs =>
      rw [LTree.hasLabel_node_iff] at ha
      rcases ha with rfl | ⟨c, hc, hca⟩
      · exact Embed.branch (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      · have _ : c.size < (LTree.node l cs).size := LTree.size_mem_lt l hc
        exact Embed.descend hc ((leaf_embed_iff a c).mpr hca)
termination_by t.size

/-- A 2-vertex chain `node b [node b []]` embeds into any tree of size ≥ 2 whose labels are all `b`. -/
theorem chain2_embed_of_all_label {k : Nat} (b : Fin k) (t : LTree k)
    (hall : ∀ a : Fin k, t.hasLabel a → a = b) (hsz : 2 ≤ t.size) :
    Embed (.node b [.node b []]) t := by
  cases t with
  | node l cs =>
    have hl : l = b := hall l (by rw [LTree.hasLabel_node_iff]; exact Or.inl rfl)
    rw [hl]
    cases cs with
    | nil =>
      simp [LTree.size, LTree.size.sizeList] at hsz
    | cons c rest =>
      have hc_lbl : c.hasLabel b := by
        cases c with
        | node lc ccs =>
          have hlc : lc = b := hall lc (by
            rw [LTree.hasLabel_node_iff]
            exact Or.inr ⟨.node lc ccs, List.mem_cons_self, by rw [LTree.hasLabel_node_iff]; exact Or.inl rfl⟩)
          rw [hlc, LTree.hasLabel_node_iff]
          exact Or.inl rfl
      refine Embed.branch (fun _ => ⟨0, Nat.zero_lt_succ _⟩) ?_ ?_
      · intro i j _
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        exact Fin.ext (by omega)
      · intro i
        have hi : i.val < 1 := i.isLt
        have hi0 : i.val = 0 := by omega
        change Embed ([LTree.node b []][i.val]'(i.isLt)) ((c :: rest)[0]'(Nat.zero_lt_succ _))
        simp only [hi0, List.getElem_cons_zero]
        exact (leaf_embed_iff b c).mpr hc_lbl

end Embed

/--
A finite sequence `ts` of `k`-labeled rooted trees is a valid Kruskal / Friedman `TREE(k)` sequence iff:
1. For every `0 ≤ i < ts.length`, `(ts[i]).size ≤ i + 1` (1-indexed: `|T_1| ≤ 1, |T_2| ≤ 2, ...`);
2. For every `0 ≤ i < j < ts.length`, `T_i` does NOT inf-preservingly embed into `T_j`.
-/
def IsValidTreeSeq (k : Nat) (ts : List (LTree k)) : Prop :=
  (∀ (i : Nat) (hi : i < ts.length), (ts[i]'hi).size ≤ i + 1) ∧
  (∀ (i j : Nat) (hi : i < ts.length) (hj : j < ts.length),
    i < j → ¬ Embed (ts[i]'hi) (ts[j]'hj))

/-- Prefix closure of valid Kruskal sequences. -/
theorem IsValidTreeSeq.take {k : Nat} {ts : List (LTree k)}
    (h : IsValidTreeSeq k ts) (m : Nat) : IsValidTreeSeq k (ts.take m) := by
  constructor
  · intro i hi
    have hlt_ts : i < ts.length := by
      rw [List.length_take] at hi
      omega
    have hget : (ts.take m)[i]'hi = ts[i]'hlt_ts := List.getElem_take
    rw [hget]
    exact h.1 i hlt_ts
  · intro i j hi hj hij
    have hlt_i : i < ts.length := by rw [List.length_take] at hi; omega
    have hlt_j : j < ts.length := by rw [List.length_take] at hj; omega
    rw [List.getElem_take, List.getElem_take]
    exact h.2 i j hlt_i hlt_j hij

/-- Existence of a valid `k`-labeled Kruskal sequence of exact length `N`. -/
def HasValidTreeSeq (k : Nat) (N : Nat) : Prop :=
  ∃ ts : List (LTree k), IsValidTreeSeq k ts ∧ ts.length = N

/-- Upper bound `N` on the length of every valid `k`-labeled Kruskal sequence. -/
def TreeSeqLenBound (k : Nat) (N : Nat) : Prop :=
  ∀ ts : List (LTree k), IsValidTreeSeq k ts → ts.length ≤ N

theorem HasValidTreeSeq.mono {k : Nat} {M N : Nat} (hM : M ≤ N)
    (h : HasValidTreeSeq k N) : HasValidTreeSeq k M := by
  rcases h with ⟨ts, hvalid, hlen⟩
  refine ⟨ts.take M, hvalid.take M, ?_⟩
  rw [List.length_take, hlen]
  omega

/-! ### Exact Small-Value & Non-Vacuity Proofs (ZERO custom axioms!) -/

/-- `TREE(1) = 1`: exact existence of length 1 and upper bound 1. -/
theorem tree1_exact : HasValidTreeSeq 1 1 ∧ TreeSeqLenBound 1 1 := by
  constructor
  · refine ⟨[.node ⟨0, by omega⟩ []], ?_, rfl⟩
    constructor
    · intro i hi
      have : i = 0 := by simp at hi; omega
      subst this
      simp [LTree.size, LTree.size.sizeList]
    · intro i j hi hj hij
      simp at hi hj
      omega
  · intro ts hvalid
    exact Classical.byContradiction fun hgt => by
      have hlen : 2 ≤ ts.length := by omega
      have h0_sz : (ts[0]'(by omega)).size ≤ 1 := hvalid.1 0 (by omega)
      have h0_form : ts[0]'(by omega) = .node ⟨0, by omega⟩ [] := by
        cases h0 : ts[0]'(by omega) with
        | node l cs =>
          have hl : l = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst hl
          cases cs with
          | nil => rfl
          | cons c rest =>
            rw [h0] at h0_sz
            have hc_pos := LTree.size_pos c
            simp [LTree.size, LTree.size.sizeList] at h0_sz
            omega
      have h1_has0 : (ts[1]'(by omega)).hasLabel ⟨0, by omega⟩ := by
        cases ts[1]'(by omega) with
        | node l cs =>
          rw [LTree.hasLabel_node_iff]
          exact Or.inl (Fin.ext (by omega))
      have hemb : Embed (ts[0]'(by omega)) (ts[1]'(by omega)) := by
        rw [h0_form]
        exact (Embed.leaf_embed_iff ⟨0, by omega⟩ _).mpr h1_has0
      exact hvalid.2 0 1 (by omega) (by omega) (by omega) hemb

/-- `TREE(2) = 3`: exact existence of length 3 and upper bound 3. -/
theorem tree2_exact : HasValidTreeSeq 2 3 ∧ TreeSeqLenBound 2 3 := by
  constructor
  · let c0 : Fin 2 := ⟨0, by omega⟩
    let c1 : Fin 2 := ⟨1, by omega⟩
    let t0 : LTree 2 := .node c0 []
    let t1 : LTree 2 := .node c1 [.node c1 []]
    let t2 : LTree 2 := .node c1 []
    refine ⟨[t0, t1, t2], ?_, rfl⟩
    constructor
    · intro i hi
      rcases i with _ | _ | _ | i
      · simp [t0, LTree.size, LTree.size.sizeList]
      · simp [t1, LTree.size, LTree.size.sizeList]
      · simp [t2, LTree.size, LTree.size.sizeList]
      · simp at hi; omega
    · intro i j hi hj hij hemb
      rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j
      · omega
      · have h := (Embed.leaf_embed_iff c0 t1).mp hemb
        simp [t1, LTree.hasLabel, LTree.hasLabel.hasLabelList, c0, c1] at h
      · have h := (Embed.leaf_embed_iff c0 t2).mp hemb
        simp [t2, LTree.hasLabel, LTree.hasLabel.hasLabelList, c0, c1] at h
      · simp at hj; omega
      · omega
      · omega
      · have hsz := Embed.size_le hemb
        simp [t1, t2, LTree.size, LTree.size.sizeList] at hsz
      · simp at hj; omega
      · omega
      · omega
      · omega
      · simp at hj; omega
      · simp at hi; omega
      · simp at hi; omega
      · simp at hi; omega
      · simp at hi; omega
  · intro ts hvalid
    exact Classical.byContradiction fun hgt => by
      have hlen : 4 ≤ ts.length := by omega
      have h0_sz : (ts[0]'(by omega)).size ≤ 1 := hvalid.1 0 (by omega)
      obtain ⟨a, ha0⟩ : ∃ a : Fin 2, ts[0]'(by omega) = .node a [] := by
        cases h0 : ts[0]'(by omega) with
        | node l cs =>
          cases cs with
          | nil => exact ⟨l, rfl⟩
          | cons c rest =>
            rw [h0] at h0_sz
            have hc_pos := LTree.size_pos c
            simp [LTree.size, LTree.size.sizeList] at h0_sz
            omega
      let b : Fin 2 := ⟨1 - a.val, by omega⟩
      have hall : ∀ (j : Nat) (hj : j < ts.length), 0 < j →
          ∀ x : Fin 2, (ts[j]'hj).hasLabel x → x = b := by
        intro j hj hpos x hx
        by_cases hxa : x = a
        · subst hxa
          have hemb : Embed (ts[0]'(by omega)) (ts[j]'hj) := by
            rw [ha0]
            exact (Embed.leaf_embed_iff x _).mpr hx
          exact False.elim (hvalid.2 0 j (by omega) hj hpos hemb)
        · exact Fin.ext (by
            have : a.val ≠ x.val := fun h => hxa (Fin.ext h.symm)
            show x.val = 1 - a.val
            omega)
      have hhas_b : ∀ (j : Nat) (hj : j < ts.length), 0 < j →
          (ts[j]'hj).hasLabel b := by
        intro j hj hpos
        cases h : ts[j]'hj with
        | node l cs =>
          have hlb : l = b := hall j hj hpos l (by rw [h, LTree.hasLabel_node_iff]; exact Or.inl rfl)
          rw [hlb, LTree.hasLabel_node_iff]
          exact Or.inl rfl
      have h1_sz : (ts[1]'(by omega)).size ≤ 2 := hvalid.1 1 (by omega)
      have h1_pos : 1 ≤ (ts[1]'(by omega)).size := LTree.size_ge_one _
      by_cases h1_eq1 : (ts[1]'(by omega)).size = 1
      · have h1_form : ts[1]'(by omega) = .node b [] := by
          cases h1 : ts[1]'(by omega) with
          | node l cs =>
            have hlb : l = b := hall 1 (by omega) (by omega) l (by rw [h1, LTree.hasLabel_node_iff]; exact Or.inl rfl)
            rw [hlb]
            cases cs with
            | nil => rfl
            | cons c rest =>
              rw [h1] at h1_eq1
              have hc_pos := LTree.size_pos c
              simp [LTree.size, LTree.size.sizeList] at h1_eq1
              omega
        have hemb : Embed (ts[1]'(by omega)) (ts[2]'(by omega)) := by
          rw [h1_form]
          exact (Embed.leaf_embed_iff b _).mpr (hhas_b 2 (by omega) (by omega))
        exact hvalid.2 1 2 (by omega) (by omega) (by omega) hemb
      · have h1_eq2 : (ts[1]'(by omega)).size = 2 := by omega
        have h1_form : ts[1]'(by omega) = .node b [.node b []] := by
          cases h1 : ts[1]'(by omega) with
          | node l cs =>
            have hlb : l = b := hall 1 (by omega) (by omega) l (by rw [h1, LTree.hasLabel_node_iff]; exact Or.inl rfl)
            rw [hlb]
            cases cs with
            | nil =>
              rw [h1] at h1_eq2
              simp [LTree.size, LTree.size.sizeList] at h1_eq2
            | cons c rest =>
              cases rest with
              | nil =>
                cases c with
                | node lc ccs =>
                  have hlc : lc = b := hall 1 (by omega) (by omega) lc (by
                    rw [h1, LTree.hasLabel_node_iff]
                    exact Or.inr ⟨.node lc ccs, List.mem_cons_self, by rw [LTree.hasLabel_node_iff]; exact Or.inl rfl⟩)
                  rw [hlc]
                  cases ccs with
                  | nil => rfl
                  | cons d ds =>
                    rw [h1] at h1_eq2
                    have hd := LTree.size_pos d
                    simp [LTree.size, LTree.size.sizeList] at h1_eq2
                    omega
              | cons c2 rest2 =>
                rw [h1] at h1_eq2
                have hc1 := LTree.size_pos c
                have hc2 := LTree.size_pos c2
                simp [LTree.size, LTree.size.sizeList] at h1_eq2
                omega
        have h2_sz1 : (ts[2]'(by omega)).size = 1 :=
          Classical.byContradiction fun hne => by
            have h2_ge2 : 2 ≤ (ts[2]'(by omega)).size := by
              have := LTree.size_ge_one (ts[2]'(by omega)); omega
            have hemb : Embed (ts[1]'(by omega)) (ts[2]'(by omega)) := by
              rw [h1_form]
              exact Embed.chain2_embed_of_all_label b _ (hall 2 (by omega) (by omega)) h2_ge2
            exact hvalid.2 1 2 (by omega) (by omega) (by omega) hemb
        have h2_form : ts[2]'(by omega) = .node b [] := by
          cases h2 : ts[2]'(by omega) with
          | node l cs =>
            have hlb : l = b := hall 2 (by omega) (by omega) l (by rw [h2, LTree.hasLabel_node_iff]; exact Or.inl rfl)
            rw [hlb]
            cases cs with
            | nil => rfl
            | cons c rest =>
              rw [h2] at h2_sz1
              have hc := LTree.size_pos c
              simp [LTree.size, LTree.size.sizeList] at h2_sz1
              omega
        have hemb : Embed (ts[2]'(by omega)) (ts[3]'(by omega)) := by
          rw [h2_form]
          exact (Embed.leaf_embed_iff b _).mpr (hhas_b 3 (by omega) (by omega))
        exact hvalid.2 2 3 (by omega) (by omega) (by omega) hemb

/-- Concrete witness that `TREE(3) ≥ 6` (and hence `TREE(3) > 3`):
    - `T₀ = 0` (size 1)
    - `T₁ = 1[1]` (size 2)
    - `T₂ = 1[2, 2]` (size 3)
    - `T₃ = 2[2[2[2]]]` (size 4)
    - `T₄ = 2[2[2]]` (size 3 ≤ 5)
    - `T₅ = 2[2]` (size 2 ≤ 6)
-/
theorem tree3_has_len_6 : HasValidTreeSeq 3 6 := by
  let c0 : Fin 3 := ⟨0, by omega⟩
  let c1 : Fin 3 := ⟨1, by omega⟩
  let c2 : Fin 3 := ⟨2, by omega⟩
  let t0 : LTree 3 := .node c0 []
  let t1 : LTree 3 := .node c1 [.node c1 []]
  let t2 : LTree 3 := .node c1 [.node c2 [], .node c2 []]
  let t3 : LTree 3 := .node c2 [.node c2 [.node c2 [.node c2 []]]]
  let t4 : LTree 3 := .node c2 [.node c2 [.node c2 []]]
  let t5 : LTree 3 := .node c2 [.node c2 []]
  have h12 : ¬ Embed t1 t2 := by
    intro h
    change Embed (.node c1 [.node c1 []]) (.node c1 [.node c2 [], .node c2 []]) at h
    cases h with
    | descend hc hsub =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · have hlbl := Embed.hasLabel_mono (a := c1) hsub (by simp [LTree.hasLabel, c1])
        simp [LTree.hasLabel, LTree.hasLabel.hasLabelList, c1, c2] at hlbl
      · have hlbl := Embed.hasLabel_mono (a := c1) hsub (by simp [LTree.hasLabel, c1])
        simp [LTree.hasLabel, LTree.hasLabel.hasLabelList, c1, c2] at hlbl
    | branch f _ hf_emb =>
      have h0 := hf_emb ⟨0, by simp⟩
      have hlbl := Embed.hasLabel_mono (a := c1) h0 (by simp [LTree.hasLabel, c1])
      have hmem := List.getElem_mem (f ⟨0, by simp⟩).isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      change LTree.hasLabel c1 ([LTree.node c2 [], LTree.node c2 []][(f ⟨0, by simp⟩).val]'((f ⟨0, by simp⟩).isLt)) at hlbl
      rcases hmem with heq | heq
      · rw [heq] at hlbl
        simp [LTree.hasLabel, LTree.hasLabel.hasLabelList, c1, c2] at hlbl
      · rw [heq] at hlbl
        simp [LTree.hasLabel, LTree.hasLabel.hasLabelList, c1, c2] at hlbl
  refine ⟨[t0, t1, t2, t3, t4, t5], ?_, rfl⟩
  constructor
  · intro i hi
    rcases i with _ | _ | _ | _ | _ | _ | i
    · simp [t0, LTree.size, LTree.size.sizeList]
    · simp [t1, LTree.size, LTree.size.sizeList]
    · simp [t2, LTree.size, LTree.size.sizeList]
    · simp [t3, LTree.size, LTree.size.sizeList]
    · simp [t4, LTree.size, LTree.size.sizeList]
    · simp [t5, LTree.size, LTree.size.sizeList]
    · simp at hi; omega
  · intro i j hi hj hij hemb
    rcases i with _ | _ | _ | _ | _ | _ | i
    · rcases j with _ | _ | _ | _ | _ | _ | j
      · omega
      · have h := Embed.hasLabel_mono (a := c0) hemb (by simp [t0, LTree.hasLabel, c0])
        simp [t1, LTree.hasLabel, LTree.hasLabel.hasLabelList, c0, c1] at h
      · have h := Embed.hasLabel_mono (a := c0) hemb (by simp [t0, LTree.hasLabel, c0])
        simp [t2, LTree.hasLabel, LTree.hasLabel.hasLabelList, c0, c1, c2] at h
      · have h := Embed.hasLabel_mono (a := c0) hemb (by simp [t0, LTree.hasLabel, c0])
        simp [t3, LTree.hasLabel, LTree.hasLabel.hasLabelList, c0, c2] at h
      · have h := Embed.hasLabel_mono (a := c0) hemb (by simp [t0, LTree.hasLabel, c0])
        simp [t4, LTree.hasLabel, LTree.hasLabel.hasLabelList, c0, c2] at h
      · have h := Embed.hasLabel_mono (a := c0) hemb (by simp [t0, LTree.hasLabel, c0])
        simp [t5, LTree.hasLabel, LTree.hasLabel.hasLabelList, c0, c2] at h
      · simp at hj; omega
    · rcases j with _ | _ | _ | _ | _ | _ | j
      · omega
      · omega
      · exact h12 hemb
      · have h := Embed.hasLabel_mono (a := c1) hemb (by simp [t1, LTree.hasLabel, c1])
        simp [t3, LTree.hasLabel, LTree.hasLabel.hasLabelList, c1, c2] at h
      · have h := Embed.hasLabel_mono (a := c1) hemb (by simp [t1, LTree.hasLabel, c1])
        simp [t4, LTree.hasLabel, LTree.hasLabel.hasLabelList, c1, c2] at h
      · have h := Embed.hasLabel_mono (a := c1) hemb (by simp [t1, LTree.hasLabel, c1])
        simp [t5, LTree.hasLabel, LTree.hasLabel.hasLabelList, c1, c2] at h
      · simp at hj; omega
    · rcases j with _ | _ | _ | _ | _ | _ | j
      · omega
      · omega
      · omega
      · have h := Embed.hasLabel_mono (a := c1) hemb (by simp [t2, LTree.hasLabel, c1])
        simp [t3, LTree.hasLabel, LTree.hasLabel.hasLabelList, c1, c2] at h
      · have h := Embed.hasLabel_mono (a := c1) hemb (by simp [t2, LTree.hasLabel, c1])
        simp [t4, LTree.hasLabel, LTree.hasLabel.hasLabelList, c1, c2] at h
      · have h := Embed.hasLabel_mono (a := c1) hemb (by simp [t2, LTree.hasLabel, c1])
        simp [t5, LTree.hasLabel, LTree.hasLabel.hasLabelList, c1, c2] at h
      · simp at hj; omega
    · rcases j with _ | _ | _ | _ | _ | _ | j
      · omega
      · omega
      · omega
      · omega
      · have hsz := Embed.size_le hemb
        simp [t3, t4, LTree.size, LTree.size.sizeList] at hsz
      · have hsz := Embed.size_le hemb
        simp [t3, t5, LTree.size, LTree.size.sizeList] at hsz
      · simp at hj; omega
    · rcases j with _ | _ | _ | _ | _ | _ | j
      · omega
      · omega
      · omega
      · omega
      · omega
      · have hsz := Embed.size_le hemb
        simp [t4, t5, LTree.size, LTree.size.sizeList] at hsz
      · simp at hj; omega
    · simp at hj; omega
    · simp at hi; omega

theorem tree3_has_len_4 : HasValidTreeSeq 3 4 :=
  tree3_has_len_6.mono (by omega)

/-! ### Finite Enumeration of Bounded-Size Trees (for König's Lemma) -/

/-- All lists of length at most `m` with elements drawn from `pool`. -/
def listsOfLenLE {α : Type} (pool : List α) : Nat → List (List α)
  | 0 => [[]]
  | m + 1 =>
    let prev := listsOfLenLE pool m
    [] :: (pool.flatMap fun x => prev.map fun xs => x :: xs)

theorem mem_listsOfLenLE {α : Type} (pool : List α) :
    ∀ (m : Nat) (xs : List α), xs.length ≤ m → (∀ x ∈ xs, x ∈ pool) →
      xs ∈ listsOfLenLE pool m := by
  intro m
  induction m with
  | zero =>
    intro xs hlen _
    cases xs with
    | nil => simp [listsOfLenLE]
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro xs hlen hmem
    cases xs with
    | nil => simp [listsOfLenLE]
    | cons x rest =>
      simp only [listsOfLenLE, List.mem_cons, List.mem_flatMap, List.mem_map]
      right
      refine ⟨x, hmem x List.mem_cons_self, rest, ?_, rfl⟩
      exact ih rest (by simp at hlen; omega) (fun y hy => hmem y (List.mem_cons_of_mem x hy))

/-- Explicit finite list containing all `k`-labeled trees of size at most `n`. -/
def treesOfSizeLE (k : Nat) : Nat → List (LTree k)
  | 0 => []
  | n + 1 =>
    let sub := treesOfSizeLE k n
    let forests := listsOfLenLE sub n
    (List.finRange k).flatMap fun l => forests.map fun cs => LTree.node l cs

theorem mem_treesOfSizeLE (k : Nat) :
    ∀ (n : Nat) (t : LTree k), t.size ≤ n → t ∈ treesOfSizeLE k n := by
  intro n
  induction n with
  | zero =>
    intro t hsz
    have := LTree.size_pos t
    omega
  | succ n ih =>
    intro t hsz
    cases t with
    | node l cs =>
      simp only [treesOfSizeLE, List.mem_flatMap, List.mem_map]
      refine ⟨l, List.mem_finRange l, cs, ?_, rfl⟩
      apply mem_listsOfLenLE
      · have h1 := LTree.length_le_sizeList cs
        rw [LTree.size_node] at hsz
        omega
      · intro c hc
        have hlt := LTree.size_mem_lt l hc
        exact ih c (by omega)

end ProtocolC.Tree3Def
