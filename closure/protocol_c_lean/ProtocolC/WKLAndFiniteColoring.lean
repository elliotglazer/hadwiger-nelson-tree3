/-
  Protocol C — Agent PC-WKL: Weak König's Lemma (WKL₀ / STD-08),
  De Bruijn–Erdős Countable Graph Compactness, Minimal Non-k-Colorable Prefix Extraction,
  Coloring Pullback / Pushforward, and Constructive Pigeonhole Clique Lower Bound.

  Pure Lean 4 (`Init` ONLY — ZERO Mathlib, ZERO external imports,
  ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).
-/

namespace ProtocolC.WKLAndFiniteColoring

/-! ## Part 0: Prefix Utilities & Well-Ordering on `Nat` -/

/-- The length-`n` prefix `[f 0, f 1, ..., f (n - 1)]` of an infinite sequence `f : Nat → α`. -/
def prefixOf {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => prefixOf f n ++ [f n]

theorem prefixOf_zero {α : Type} (f : Nat → α) : prefixOf f 0 = [] := rfl

theorem prefixOf_succ {α : Type} (f : Nat → α) (n : Nat) :
    prefixOf f (n + 1) = prefixOf f n ++ [f n] := rfl

theorem prefixOf_length {α : Type} (f : Nat → α) (n : Nat) :
    (prefixOf f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixOf, ih]

theorem prefixOf_getElem {α : Type} (f : Nat → α) (n i : Nat)
    (hi : i < (prefixOf f n).length) :
    (prefixOf f n)[i] = f i := by
  induction n with
  | zero => simp [prefixOf] at hi
  | succ n ih =>
    have hlen : (prefixOf f n).length = n := prefixOf_length f n
    have hi' : i < n + 1 := by simpa [prefixOf_length] using hi
    by_cases hlt : i < n
    · have hlt' : i < (prefixOf f n).length := by omega
      simp only [prefixOf]
      rw [List.getElem_append_left hlt']
      exact ih hlt'
    · have heq : i = n := by omega
      subst heq
      simp only [prefixOf]
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

/-- Prefix relation on finite lists: `u` is a prefix of `v` iff `∃ w, u ++ w = v`. -/
def IsPrefix {α : Type} (u v : List α) : Prop :=
  ∃ w : List α, u ++ w = v

theorem IsPrefix.refl {α : Type} (u : List α) : IsPrefix u u :=
  ⟨[], List.append_nil u⟩

theorem IsPrefix.nil {α : Type} (v : List α) : IsPrefix [] v :=
  ⟨v, rfl⟩

theorem IsPrefix.trans {α : Type} {u v w : List α}
    (h1 : IsPrefix u v) (h2 : IsPrefix v w) : IsPrefix u w := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, rfl⟩
  exact ⟨a ++ b, (List.append_assoc u a b).symm⟩

theorem IsPrefix.length_le {α : Type} {u v : List α} (h : IsPrefix u v) :
    u.length ≤ v.length := by
  rcases h with ⟨w, rfl⟩
  simp

theorem IsPrefix.getElem_eq {α : Type} {u v : List α} (h : IsPrefix u v)
    (i : Nat) (hi : i < u.length) :
    v[i]'(Nat.lt_of_lt_of_le hi h.length_le) = u[i] := by
  rcases h with ⟨w, rfl⟩
  exact List.getElem_append_left hi

theorem isPrefix_take {α : Type} (v : List α) (n : Nat) : IsPrefix (v.take n) v :=
  ⟨v.drop n, List.take_append_drop n v⟩

theorem isPrefix_iff_take {α : Type} {u v : List α} :
    IsPrefix u v ↔ u.length ≤ v.length ∧ v.take u.length = u := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨by simp, ?_⟩
    rw [List.take_left]
  · rintro ⟨_, htake⟩
    rw [← htake]
    exact isPrefix_take v u.length

theorem isPrefix_append_singleton {α : Type} {u v : List α} (h : IsPrefix u v)
    (hlt : u.length < v.length) :
    IsPrefix (u ++ [v[u.length]]) v := by
  rcases h with ⟨w, rfl⟩
  cases w with
  | nil => simp at hlt
  | cons a rest =>
    refine ⟨rest, ?_⟩
    have ha : (u ++ a :: rest)[u.length] = a := by
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
    rw [ha, List.append_assoc]
    rfl

theorem isPrefix_of_prefix_of_le {α : Type} {u v : List α}
    (h : IsPrefix u v) {m : Nat} (hm1 : u.length ≤ m) (hm2 : m ≤ v.length) :
    IsPrefix u (v.take m) ∧ (v.take m).length = m := by
  refine ⟨?_, by simp [List.length_take]; omega⟩
  rw [isPrefix_iff_take]
  refine ⟨by simp [List.length_take]; omega, ?_⟩
  rw [List.take_take, Nat.min_eq_left hm1]
  exact (isPrefix_iff_take.mp h).2

theorem prefixOf_isPrefix_of_le {α : Type} (f : Nat → α) {m n : Nat} (h : m ≤ n) :
    IsPrefix (prefixOf f m) (prefixOf f n) := by
  induction h with
  | refl => exact IsPrefix.refl _
  | @step k _ ih => exact ih.trans ⟨[f k], rfl⟩

/-- Classical well-ordering principle on `Nat`: every inhabited predicate on `Nat` has a least element. -/
theorem nat_exists_least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  have hstrong : ∀ n, P n → ∃ k, P k ∧ ∀ m < k, ¬ P m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hlt : ∃ m < n, P m
      · rcases hlt with ⟨m, hmn, hm⟩
        exact ih m hmn hm
      · refine ⟨n, hn, ?_⟩
        intro m hmn hm
        exact hlt ⟨m, hmn, hm⟩
  rcases h with ⟨n, hn⟩
  exact hstrong n hn

/-! ## Part 1: Finite-Branching Trees & Weak König's Lemma (`WKL`) -/

/-- A binary tree: a prefix-closed predicate on finite bitstrings `List Bool`. -/
structure BinTree where
  mem : List Bool → Prop
  prefix_closed : ∀ {u v : List Bool}, IsPrefix u v → mem v → mem u

/-- A finitely-branching tree on `List Nat` with branching bounded at depth `i` by `bound i`. -/
structure FinitelyBranchingTree (bound : Nat → Nat) where
  mem : List Nat → Prop
  prefix_closed : ∀ {u v : List Nat}, IsPrefix u v → mem v → mem u
  bounded : ∀ {s : List Nat}, mem s → ∀ (i : Nat) (hi : i < s.length), s[i] < bound i

/-- A node `u` is *extensible* in `T` iff it has arbitrarily long extensions in `T`. -/
def Extensible {α : Type} (T : List α → Prop) (u : List α) : Prop :=
  ∀ n : Nat, ∃ v : List α, IsPrefix u v ∧ v.length = u.length + n ∧ T v

theorem extensible_mem {α : Type} {T : List α → Prop} {u : List α}
    (hclosed : ∀ {a b}, IsPrefix a b → T b → T a)
    (hext : Extensible T u) : T u := by
  rcases hext 0 with ⟨v, hp, _, hv⟩
  exact hclosed hp hv

theorem extensible_nil_of_infinite {α : Type} {T : List α → Prop}
    (hinf : ∀ n : Nat, ∃ s : List α, s.length = n ∧ T s) :
    Extensible T [] := by
  intro n
  rcases hinf n with ⟨s, hlen, hs⟩
  exact ⟨s, IsPrefix.nil s, by simpa using hlen, hs⟩

/-- Binary extensibility step: any extensible node in a binary tree has an extensible child
    (preferring `false` first for the canonical leftmost branch). -/
theorem extensible_step_binary (T : BinTree) {u : List Bool}
    (hext : Extensible T.mem u) :
    Extensible T.mem (u ++ [false]) ∨ Extensible T.mem (u ++ [true]) := by
  by_cases h0 : Extensible T.mem (u ++ [false])
  · exact Or.inl h0
  · right
    by_cases h1 : Extensible T.mem (u ++ [true])
    · exact h1
    · exfalso
      have hex0 : ∃ n0, ∀ v, IsPrefix (u ++ [false]) v → v.length = u.length + 1 + n0 → ¬ T.mem v := by
        unfold Extensible at h0
        apply Classical.byContradiction
        intro hnot
        apply h0
        intro n
        apply Classical.byContradiction
        intro hnone
        apply hnot
        refine ⟨n, fun v hp hlen hv => hnone ⟨v, hp, by simpa [List.length_append] using hlen, hv⟩⟩
      have hex1 : ∃ n1, ∀ v, IsPrefix (u ++ [true]) v → v.length = u.length + 1 + n1 → ¬ T.mem v := by
        unfold Extensible at h1
        apply Classical.byContradiction
        intro hnot
        apply h1
        intro n
        apply Classical.byContradiction
        intro hnone
        apply hnot
        refine ⟨n, fun v hp hlen hv => hnone ⟨v, hp, by simpa [List.length_append] using hlen, hv⟩⟩
      rcases hex0 with ⟨n0, hn0⟩
      rcases hex1 with ⟨n1, hn1⟩
      let M := max n0 n1
      rcases hext (M + 1) with ⟨v, hpu, hvlen, hvmem⟩
      have hult : u.length < v.length := by omega
      have hp1 : IsPrefix (u ++ [v[u.length]]) v := isPrefix_append_singleton hpu hult
      cases hb : v[u.length] with
      | false =>
        rw [hb] at hp1
        have ⟨hpf, hlenf⟩ := isPrefix_of_prefix_of_le hp1
          (by simp [List.length_append]) (by omega : u.length + 1 + n0 ≤ v.length)
        exact hn0 (v.take (u.length + 1 + n0)) hpf hlenf (T.prefix_closed (isPrefix_take v _) hvmem)
      | true =>
        rw [hb] at hp1
        have ⟨hpt, hlent⟩ := isPrefix_of_prefix_of_le hp1
          (by simp [List.length_append]) (by omega : u.length + 1 + n1 ≤ v.length)
        exact hn1 (v.take (u.length + 1 + n1)) hpt hlent (T.prefix_closed (isPrefix_take v _) hvmem)

/-- Helper: uniform upper bound on a finite family of `Nat`-valued cutoffs `f : Nat → Nat`. -/
private def maxUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => max (maxUpTo f k) (f k)

private theorem le_maxUpTo (f : Nat → Nat) : ∀ k d, d < k → f d ≤ maxUpTo f k := by
  intro k
  induction k with
  | zero => intro d hd; omega
  | succ k ih =>
    intro d hd
    simp only [maxUpTo]
    by_cases hlt : d < k
    · exact Nat.le_trans (ih d hlt) (Nat.le_max_left _ _)
    · have heq : d = k := by omega
      subst heq
      exact Nat.le_max_right _ _

/-- Bounded-branching extensibility step: any extensible node `u` in `FinitelyBranchingTree B`
    has some extensible child `u ++ [d]` with `d < B u.length`. -/
theorem extensible_step_bounded {B : Nat → Nat} (T : FinitelyBranchingTree B) {u : List Nat}
    (hext : Extensible T.mem u) :
    ∃ d : Nat, d < B u.length ∧ Extensible T.mem (u ++ [d]) := by
  apply Classical.byContradiction
  intro hnone
  have hcut : ∀ d, d < B u.length →
      ∃ N, ∀ v, IsPrefix (u ++ [d]) v → v.length = u.length + 1 + N → ¬ T.mem v := by
    intro d hd
    have hnotext : ¬ Extensible T.mem (u ++ [d]) := fun he => hnone ⟨d, hd, he⟩
    unfold Extensible at hnotext
    apply Classical.byContradiction
    intro hnoN
    apply hnotext
    intro n
    apply Classical.byContradiction
    intro hnoV
    apply hnoN
    exact ⟨n, fun v hp hlen hv => hnoV ⟨v, hp, by simpa [List.length_append] using hlen, hv⟩⟩
  let N : Nat → Nat := fun d =>
    if hd : d < B u.length then Classical.choose (hcut d hd) else 0
  have hN_spec : ∀ d (hd : d < B u.length),
      ∀ v, IsPrefix (u ++ [d]) v → v.length = u.length + 1 + N d → ¬ T.mem v := by
    intro d hd
    have hspec := Classical.choose_spec (hcut d hd)
    simpa [N, hd] using hspec
  let M := maxUpTo N (B u.length)
  rcases hext (M + 1) with ⟨v, hpu, hvlen, hvmem⟩
  have hult : u.length < v.length := by omega
  let d := v[u.length]
  have hd_lt : d < B u.length := T.bounded hvmem u.length hult
  have hNd_le : N d ≤ M := le_maxUpTo N (B u.length) d hd_lt
  have hp1 : IsPrefix (u ++ [d]) v := isPrefix_append_singleton hpu hult
  have ⟨hpd, hlend⟩ := isPrefix_of_prefix_of_le hp1
    (by simp [List.length_append]) (by omega : u.length + 1 + N d ≤ v.length)
  exact hN_spec d hd_lt (v.take (u.length + 1 + N d)) hpd hlend
    (T.prefix_closed (isPrefix_take v _) hvmem)

/-- Canonical leftmost-extensible binary branch construction for `wkl_binary`. -/
private noncomputable def leftmostBinState (T : BinTree) (h0 : Extensible T.mem []) :
    (n : Nat) → { u : List Bool // u.length = n ∧ Extensible T.mem u }
  | 0 => ⟨[], rfl, h0⟩
  | n + 1 =>
    let prev := leftmostBinState T h0 n
    @dite _ (Extensible T.mem (prev.1 ++ [false])) (Classical.propDecidable _)
      (fun hf => ⟨prev.1 ++ [false], by simp [prev.2.1], hf⟩)
      (fun hf => ⟨prev.1 ++ [true], by simp [prev.2.1],
        (extensible_step_binary T prev.2.2).resolve_left hf⟩)

private noncomputable def leftmostBinPath (T : BinTree) (h0 : Extensible T.mem []) : Nat → Bool :=
  fun n =>
    @ite _ (Extensible T.mem ((leftmostBinState T h0 n).1 ++ [false])) (Classical.propDecidable _)
      false true

private theorem prefixOf_leftmostBinPath (T : BinTree) (h0 : Extensible T.mem []) (n : Nat) :
    prefixOf (leftmostBinPath T h0) n = (leftmostBinState T h0 n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixOf, leftmostBinPath, leftmostBinState]
    by_cases hf : Extensible T.mem ((leftmostBinState T h0 n).1 ++ [false])
    · simp [hf, ih]
    · simp [hf, ih]

/-- **Weak König's Lemma for Binary Trees (`WKL₀` / `STD-08`):**
    Every arbitrarily deep binary tree has an infinite path `f : Nat → Bool`
    (constructed canonically as the leftmost-extensible branch). -/
theorem wkl_binary (T : BinTree) (hinf : ∀ n : Nat, ∃ s : List Bool, s.length = n ∧ T.mem s) :
    ∃ f : Nat → Bool, ∀ n : Nat, T.mem (prefixOf f n) := by
  have h0 : Extensible T.mem [] := extensible_nil_of_infinite hinf
  refine ⟨leftmostBinPath T h0, ?_⟩
  intro n
  rw [prefixOf_leftmostBinPath T h0 n]
  exact extensible_mem T.prefix_closed (leftmostBinState T h0 n).2.2

/-- Leftmost-extensible optimality of the canonical `wkl_binary` path. -/
theorem wkl_binary_leftmost (T : BinTree) (hinf : ∀ n : Nat, ∃ s : List Bool, s.length = n ∧ T.mem s) :
    ∃ f : Nat → Bool,
      (∀ n : Nat, T.mem (prefixOf f n)) ∧
      (∀ n : Nat, f n = true → ¬ Extensible T.mem (prefixOf f n ++ [false])) := by
  have h0 : Extensible T.mem [] := extensible_nil_of_infinite hinf
  refine ⟨leftmostBinPath T h0, ?_, ?_⟩
  · intro n
    rw [prefixOf_leftmostBinPath T h0 n]
    exact extensible_mem T.prefix_closed (leftmostBinState T h0 n).2.2
  · intro n htrue
    rw [prefixOf_leftmostBinPath T h0 n]
    intro hf
    simp [leftmostBinPath, hf] at htrue

/-- Canonical leftmost-extensible bounded branch construction for `wkl_bounded`. -/
private noncomputable def leftmostBoundedNext {B : Nat → Nat} (T : FinitelyBranchingTree B)
    (u : List Nat) (hext : Extensible T.mem u) :
    { d : Nat // d < B u.length ∧ Extensible T.mem (u ++ [d]) ∧
        ∀ m < d, ¬ (m < B u.length ∧ Extensible T.mem (u ++ [m])) } :=
  let hex := nat_exists_least (extensible_step_bounded T hext)
  ⟨Classical.choose hex,
    (Classical.choose_spec hex).1.1,
    (Classical.choose_spec hex).1.2,
    (Classical.choose_spec hex).2⟩

private noncomputable def leftmostBoundedState {B : Nat → Nat} (T : FinitelyBranchingTree B)
    (h0 : Extensible T.mem []) :
    (n : Nat) → { u : List Nat // u.length = n ∧ Extensible T.mem u }
  | 0 => ⟨[], rfl, h0⟩
  | n + 1 =>
    let prev := leftmostBoundedState T h0 n
    let nxt := leftmostBoundedNext T prev.1 prev.2.2
    ⟨prev.1 ++ [nxt.1], by simp [prev.2.1], nxt.2.2.1⟩

private noncomputable def leftmostBoundedPath {B : Nat → Nat} (T : FinitelyBranchingTree B)
    (h0 : Extensible T.mem []) : Nat → Nat :=
  fun n => (leftmostBoundedNext T (leftmostBoundedState T h0 n).1 (leftmostBoundedState T h0 n).2.2).1

private theorem prefixOf_leftmostBoundedPath {B : Nat → Nat} (T : FinitelyBranchingTree B)
    (h0 : Extensible T.mem []) (n : Nat) :
    prefixOf (leftmostBoundedPath T h0) n = (leftmostBoundedState T h0 n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixOf, leftmostBoundedPath, leftmostBoundedState]
    rw [ih]

/-- **Generalized Bounded König's Lemma (`wkl_bounded`):**
    Every arbitrarily deep finitely-branching tree `T` with branching bound `B : Nat → Nat`
    has an infinite branch `f : Nat → Nat` satisfying `f n < B n` and `T.mem (prefixOf f n)`
    for all `n` (constructed canonically as the leftmost-extensible branch). -/
theorem wkl_bounded (B : Nat → Nat) (T : FinitelyBranchingTree B)
    (hinf : ∀ n : Nat, ∃ s : List Nat, s.length = n ∧ T.mem s) :
    ∃ f : Nat → Nat, (∀ n : Nat, f n < B n) ∧ (∀ n : Nat, T.mem (prefixOf f n)) := by
  have h0 : Extensible T.mem [] := extensible_nil_of_infinite hinf
  refine ⟨leftmostBoundedPath T h0, ?_, ?_⟩
  · intro n
    have hlt := (leftmostBoundedNext T (leftmostBoundedState T h0 n).1 (leftmostBoundedState T h0 n).2.2).2.1
    have hlen_eq : (leftmostBoundedState T h0 n).1.length = n := (leftmostBoundedState T h0 n).2.1
    exact Nat.lt_of_lt_of_eq hlt (congrArg B hlen_eq)
  · intro n
    rw [prefixOf_leftmostBoundedPath T h0 n]
    exact extensible_mem T.prefix_closed (leftmostBoundedState T h0 n).2.2

/-- **Uniform Cutoff / Refutation Tree Equivalence (`finite_tree_extensible_cutoff`):**
    A finitely-branching tree has no infinite path iff there exists a uniform depth `N`
    at which NO node of length `N` survives in `T` (exact foundation for the finite
    `Π⁰₁` refutation-tree cutoff of `I_sat`). -/
theorem finite_tree_extensible_cutoff (B : Nat → Nat) (T : FinitelyBranchingTree B) :
    (¬ ∃ f : Nat → Nat, ∀ n : Nat, T.mem (prefixOf f n)) ↔
    (∃ N : Nat, ∀ s : List Nat, s.length = N → ¬ T.mem s) := by
  constructor
  · intro hno
    apply Classical.byContradiction
    intro hnoN
    have hinf : ∀ n : Nat, ∃ s : List Nat, s.length = n ∧ T.mem s := by
      intro n
      apply Classical.byContradiction
      intro hnone
      apply hnoN
      exact ⟨n, fun s hlen hs => hnone ⟨s, hlen, hs⟩⟩
    rcases wkl_bounded B T hinf with ⟨f, _, hf⟩
    exact hno ⟨f, hf⟩
  · rintro ⟨N, hN⟩ ⟨f, hf⟩
    exact hN (prefixOf f N) (prefixOf_length f N) (hf N)

theorem finite_tree_cutoff_all_ge {B : Nat → Nat} (T : FinitelyBranchingTree B)
    {N : Nat} (hN : ∀ s : List Nat, s.length = N → ¬ T.mem s) :
    ∀ s : List Nat, N ≤ s.length → ¬ T.mem s := by
  intro s hlen hs
  have htake_len : (s.take N).length = N := by simp [List.length_take]; omega
  exact hN (s.take N) htake_len (T.prefix_closed (isPrefix_take s N) hs)

theorem finite_binary_tree_cutoff (T : BinTree) :
    (¬ ∃ f : Nat → Bool, ∀ n : Nat, T.mem (prefixOf f n)) ↔
    (∃ N : Nat, ∀ s : List Bool, s.length = N → ¬ T.mem s) := by
  constructor
  · intro hno
    apply Classical.byContradiction
    intro hnoN
    have hinf : ∀ n : Nat, ∃ s : List Bool, s.length = n ∧ T.mem s := by
      intro n
      apply Classical.byContradiction
      intro hnone
      apply hnoN
      exact ⟨n, fun s hlen hs => hnone ⟨s, hlen, hs⟩⟩
    rcases wkl_binary T hinf with ⟨f, hf⟩
    exact hno ⟨f, hf⟩
  · rintro ⟨N, hN⟩ ⟨f, hf⟩
    exact hN (prefixOf f N) (prefixOf_length f N) (hf N)

/-! ## Part 2: De Bruijn–Erdős Compactness for Countable Graphs (`k`-Colorability) -/

/-- A simple graph on vertex set `Nat`. -/
structure CountableGraph where
  adj : Nat → Nat → Prop
  symm : ∀ {u v : Nat}, adj u v → adj v u
  irrefl : ∀ u : Nat, ¬ adj u u

/-- A proper `k`-coloring of the initial `n`-vertex induced subgraph `G|_n`. -/
def ValidColoringOn (G : CountableGraph) (k n : Nat) (c : Fin n → Fin k) : Prop :=
  ∀ i j : Fin n, G.adj i.val j.val → c i ≠ c j

/-- A proper `k`-coloring of the entire countable graph `G`. -/
def ValidColoring (G : CountableGraph) (k : Nat) (c : Nat → Fin k) : Prop :=
  ∀ u v : Nat, G.adj u v → c u ≠ c v

/-- `G|_n` is `k`-colorable. -/
def IsColorableOn (G : CountableGraph) (k n : Nat) : Prop :=
  ∃ c : Fin n → Fin k, ValidColoringOn G k n c

/-- `G` is `k`-colorable. -/
def IsColorable (G : CountableGraph) (k : Nat) : Prop :=
  ∃ c : Nat → Fin k, ValidColoring G k c

/-- Prefix tree of all valid partial `k`-colorings of initial segments of `G`. -/
def coloringTree (G : CountableGraph) (k : Nat) : FinitelyBranchingTree (fun _ => k) where
  mem s :=
    (∀ (i : Nat) (hi : i < s.length), s[i] < k) ∧
    (∀ (i j : Nat) (hi : i < s.length) (hj : j < s.length), G.adj i j → s[i] ≠ s[j])
  prefix_closed := by
    intro u v hp ⟨hb, hadj⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      have hget := hp.getElem_eq i hi
      rw [← hget]
      exact hb i (Nat.lt_of_lt_of_le hi hp.length_le)
    · intro i j hi hj hG
      have hgi := hp.getElem_eq i hi
      have hgj := hp.getElem_eq j hj
      rw [← hgi, ← hgj]
      exact hadj i j (Nat.lt_of_lt_of_le hi hp.length_le) (Nat.lt_of_lt_of_le hj hp.length_le) hG
  bounded := by
    intro s hs i hi
    exact hs.1 i hi

/-- Exact correspondence between valid `k`-colorings on `Fin n` and length-`n` nodes of `coloringTree G k`. -/
theorem isColorableOn_iff_coloringTree (G : CountableGraph) (k n : Nat) :
    IsColorableOn G k n ↔ ∃ s : List Nat, s.length = n ∧ (coloringTree G k).mem s := by
  constructor
  · rintro ⟨c, hc⟩
    let s : List Nat := List.ofFn (fun i : Fin n => (c i).val)
    refine ⟨s, by simp [s], ?_, ?_⟩
    · intro i hi
      have hi' : i < n := by simpa [s] using hi
      have hget : s[i] = (c ⟨i, hi'⟩).val := by simp [s]
      rw [hget]
      exact (c ⟨i, hi'⟩).isLt
    · intro i j hi hj hG
      have hi' : i < n := by simpa [s] using hi
      have hj' : j < n := by simpa [s] using hj
      have hgi : s[i] = (c ⟨i, hi'⟩).val := by simp [s]
      have hgj : s[j] = (c ⟨j, hj'⟩).val := by simp [s]
      rw [hgi, hgj]
      intro heq
      exact hc ⟨i, hi'⟩ ⟨j, hj'⟩ hG (Fin.ext heq)
  · rintro ⟨s, hlen, hb, hadj⟩
    refine ⟨fun i => ⟨s[i.val]'(hlen.symm ▸ i.isLt), hb i.val (hlen.symm ▸ i.isLt)⟩, ?_⟩
    intro i j hG heq
    have hval : s[i.val]'(hlen.symm ▸ i.isLt) = s[j.val]'(hlen.symm ▸ j.isLt) :=
      congrArg Fin.val heq
    exact hadj i.val j.val (hlen.symm ▸ i.isLt) (hlen.symm ▸ j.isLt) hG hval

/-- Monotonicity of finite prefix `k`-colorability: if `G|_n` is `k`-colorable and `m ≤ n`,
    then `G|_m` is `k`-colorable. -/
theorem isColorableOn_mono {G : CountableGraph} {k m n : Nat} (hmn : m ≤ n) :
    IsColorableOn G k n → IsColorableOn G k m := by
  rintro ⟨c, hc⟩
  refine ⟨fun i => c ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩, ?_⟩
  intro i j hG
  exact hc ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmn⟩ hG

theorem not_isColorableOn_mono {G : CountableGraph} {k m n : Nat} (hmn : m ≤ n) :
    ¬ IsColorableOn G k m → ¬ IsColorableOn G k n :=
  fun hnm hn => hnm (isColorableOn_mono hmn hn)

theorem isColorable_implies_all_prefixes {G : CountableGraph} {k : Nat} :
    IsColorable G k → ∀ n : Nat, IsColorableOn G k n := by
  rintro ⟨c, hc⟩ n
  refine ⟨fun i => c i.val, ?_⟩
  intro i j hG
  exact hc i.val j.val hG

/-- **De Bruijn–Erdős Compactness Theorem for Countable Graphs (`k`-Colorability):**
    If every finite initial subgraph `G|_n` is `k`-colorable, then the entire countable
    graph `G` is `k`-colorable! Proved directly via `wkl_bounded` on `coloringTree G k`. -/
theorem de_bruijn_erdos_countable (G : CountableGraph) (k : Nat)
    (hfin : ∀ n : Nat, IsColorableOn G k n) :
    IsColorable G k := by
  have hinf : ∀ n : Nat, ∃ s : List Nat, s.length = n ∧ (coloringTree G k).mem s :=
    fun n => (isColorableOn_iff_coloringTree G k n).mp (hfin n)
  rcases wkl_bounded (fun _ => k) (coloringTree G k) hinf with ⟨f, hfb, hftree⟩
  refine ⟨fun u => ⟨f u, hfb u⟩, ?_⟩
  intro u v hG heq
  have hfv : f u = f v := congrArg Fin.val heq
  let N := max u v + 1
  have huN : u < (prefixOf f N).length := by rw [prefixOf_length]; omega
  have hvN : v < (prefixOf f N).length := by rw [prefixOf_length]; omega
  have hne := (hftree N).2 u v huN hvN hG
  rw [prefixOf_getElem f N u huN, prefixOf_getElem f N v hvN] at hne
  exact hne hfv

theorem de_bruijn_erdos_countable_iff (G : CountableGraph) (k : Nat) :
    IsColorable G k ↔ ∀ n : Nat, IsColorableOn G k n :=
  ⟨isColorable_implies_all_prefixes, de_bruijn_erdos_countable G k⟩

/-- **Finite Non-`k`-Colorable Subgraph Extraction (`B1-02`/`B1-03`):**
    If a countable graph `G` is NOT `k`-colorable, then some finite initial prefix `G|_n`
    is already NOT `k`-colorable! -/
theorem not_k_colorable_implies_finite_witness (G : CountableGraph) (k : Nat)
    (hnot : ¬ IsColorable G k) :
    ∃ n : Nat, ¬ IsColorableOn G k n := by
  apply Classical.byContradiction
  intro hno
  apply hnot
  apply de_bruijn_erdos_countable G k
  intro n
  apply Classical.byContradiction
  intro hnc
  exact hno ⟨n, hnc⟩

/-! ## Part 3: Minimal-Size Witness, Coloring Pullback/Pushforward & Clique Lower Bound -/

/-- **Minimal-Size Non-`k`-Colorable Prefix Theorem:**
    Every non-`k`-colorable countable graph `G` has a unique least prefix size `N` such that
    `G|_N` is not `k`-colorable, while every strictly smaller prefix `G|_m` (`m < N`) IS `k`-colorable. -/
theorem exists_minimal_non_k_colorable_prefix (G : CountableGraph) (k : Nat)
    (hnot : ¬ IsColorable G k) :
    ∃ N : Nat,
      ¬ IsColorableOn G k N ∧
      (∀ m < N, IsColorableOn G k m) ∧
      (0 < N → IsColorableOn G k (N - 1)) := by
  have hex : ∃ n, ¬ IsColorableOn G k n := not_k_colorable_implies_finite_witness G k hnot
  rcases nat_exists_least hex with ⟨N, hN, hmin⟩
  refine ⟨N, hN, ?_, ?_⟩
  · intro m hm
    exact Classical.byContradiction (hmin m hm)
  · intro hpos
    exact Classical.byContradiction (hmin (N - 1) (by omega))

/-- For `k ≥ 1`, any `0`- or `1`-vertex prefix is trivially `k`-colorable, so the minimal
    non-`k`-colorable prefix satisfies `2 ≤ N`, `¬ IsColorableOn G k N`, and `IsColorableOn G k (N - 1)`. -/
theorem exists_minimal_non_k_colorable_prefix_ge2 (G : CountableGraph) (k : Nat)
    (hk : 1 ≤ k) (hnot : ¬ IsColorable G k) :
    ∃ N : Nat,
      2 ≤ N ∧
      ¬ IsColorableOn G k N ∧
      IsColorableOn G k (N - 1) := by
  rcases exists_minimal_non_k_colorable_prefix G k hnot with ⟨N, hN, _, hprev⟩
  have h0 : IsColorableOn G k 0 := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have h1 : IsColorableOn G k 1 := by
    refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    intro i j hG
    have hi : i.val = 0 := by omega
    have hj : j.val = 0 := by omega
    rw [hi, hj] at hG
    exact False.elim (G.irrefl 0 hG)
  have hN_ge2 : 2 ≤ N := by
    cases N with
    | zero => exact False.elim (hN h0)
    | succ N' =>
      cases N' with
      | zero => exact False.elim (hN h1)
      | succ _ => omega
  exact ⟨N, hN_ge2, hN, hprev (by omega)⟩

/-- Monotonicity of `k`-colorability in the number of colors `k₁ ≤ k₂`. -/
theorem validColoring_mono_colors {G : CountableGraph} {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    IsColorable G k₁ → IsColorable G k₂ := by
  rintro ⟨c, hc⟩
  refine ⟨fun u => ⟨(c u).val, Nat.lt_of_lt_of_le (c u).isLt hk⟩, ?_⟩
  intro u v hG heq
  have hv := congrArg Fin.val heq
  exact hc u v hG (Fin.ext hv)

theorem isColorableOn_mono_colors {G : CountableGraph} {k₁ k₂ n : Nat} (hk : k₁ ≤ k₂) :
    IsColorableOn G k₁ n → IsColorableOn G k₂ n := by
  rintro ⟨c, hc⟩
  refine ⟨fun i => ⟨(c i).val, Nat.lt_of_lt_of_le (c i).isLt hk⟩, ?_⟩
  intro i j hG heq
  have hv := congrArg Fin.val heq
  exact hc i j hG (Fin.ext hv)

/-! ### General Simple Graphs, Coloring Pullback & Non-Colorability Pushforward -/

/-- A simple (symmetric, irreflexive) graph on an arbitrary vertex type `V`. -/
structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v : V}, adj u v → adj v u
  irrefl : ∀ u : V, ¬ adj u u

/-- Proper `k`-coloring of a `SimpleGraph V`. -/
def GraphColoring {V : Type} (G : SimpleGraph V) (k : Nat) (c : V → Fin k) : Prop :=
  ∀ u v : V, G.adj u v → c u ≠ c v

/-- Edge-preserving map (graph homomorphism) `φ : V₁ → V₂` from `G₁` to `G₂`. -/
def EdgePreserving {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ → V₂) : Prop :=
  ∀ u v : V₁, G₁.adj u v → G₂.adj (φ u) (φ v)

/-- **Coloring Pullback Theorem:**
    Along any edge-preserving map `φ : V₁ → V₂`, every proper `k`-coloring of `G₂`
    pulls back to a proper `k`-coloring of `G₁`. -/
theorem coloring_pullback {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {φ : V₁ → V₂} {k : Nat} {c : V₂ → Fin k}
    (hφ : EdgePreserving G₁ G₂ φ) (hc : GraphColoring G₂ k c) :
    GraphColoring G₁ k (fun v => c (φ v)) :=
  fun u v hadj => hc (φ u) (φ v) (hφ u v hadj)

/-- **Non-Colorability Pushforward Theorem:**
    If `φ : V₁ → V₂` preserves edges and `G₁` is not `k`-colorable, then `G₂` is not `k`-colorable. -/
theorem non_colorable_pushforward {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {φ : V₁ → V₂} {k : Nat}
    (hφ : EdgePreserving G₁ G₂ φ)
    (hnot : ¬ ∃ c : V₁ → Fin k, GraphColoring G₁ k c) :
    ¬ ∃ c : V₂ → Fin k, GraphColoring G₂ k c := by
  rintro ⟨c, hc⟩
  exact hnot ⟨fun v => c (φ v), coloring_pullback hφ hc⟩

/-- View a `CountableGraph` as a `SimpleGraph Nat`, and its length-`n` prefix as a `SimpleGraph (Fin n)`. -/
def CountableGraph.toSimpleGraph (G : CountableGraph) : SimpleGraph Nat where
  adj := G.adj
  symm := G.symm
  irrefl := G.irrefl

def CountableGraph.prefixGraph (G : CountableGraph) (n : Nat) : SimpleGraph (Fin n) where
  adj i j := G.adj i.val j.val
  symm h := G.symm h
  irrefl i := G.irrefl i.val

/-- **Prefix-Tree Coloring Pullback (`B1-02`/`B1-03`):**
    If a finite prefix `G|_n` embeds via an edge-preserving map `φ : Fin n → V₂` into a target
    graph `G₂` (e.g., an algebraic unit-distance graph into `(ℝ², unitDist)`), then any `k`-coloring
    of `G₂` pulls back to a valid `k`-coloring of `G|_n`; contrapositively, non-`k`-colorability of
    `G|_n` pushes forward to non-`k`-colorability of `G₂`. -/
theorem prefix_coloring_pullback {V₂ : Type} (G : CountableGraph) (n k : Nat)
    (G₂ : SimpleGraph V₂) (φ : Fin n → V₂)
    (hφ : EdgePreserving (G.prefixGraph n) G₂ φ)
    {c : V₂ → Fin k} (hc : GraphColoring G₂ k c) :
    ValidColoringOn G k n (fun i => c (φ i)) :=
  coloring_pullback hφ hc

theorem prefix_non_colorable_pushforward {V₂ : Type} (G : CountableGraph) (n k : Nat)
    (G₂ : SimpleGraph V₂) (φ : Fin n → V₂)
    (hφ : EdgePreserving (G.prefixGraph n) G₂ φ)
    (hnot : ¬ IsColorableOn G k n) :
    ¬ ∃ c : V₂ → Fin k, GraphColoring G₂ k c :=
  non_colorable_pushforward hφ hnot

/-- Combined compactness + pullback bridge: if a countable graph `G` embeds into `G₂` via
    `φ : Nat → V₂` and `G` is not `k`-colorable, then there exists a finite prefix `G|_n`
    whose image under `φ` witnesses non-`k`-colorability of `G₂`. -/
theorem countable_non_colorable_finite_pullback_witness {V₂ : Type}
    (G : CountableGraph) (k : Nat) (G₂ : SimpleGraph V₂) (φ : Nat → V₂)
    (hφ : EdgePreserving G.toSimpleGraph G₂ φ)
    (hnot : ¬ IsColorable G k) :
    ∃ n : Nat, ¬ IsColorableOn G k n ∧
      EdgePreserving (G.prefixGraph n) G₂ (fun i => φ i.val) ∧
      ¬ ∃ c : V₂ → Fin k, GraphColoring G₂ k c := by
  rcases not_k_colorable_implies_finite_witness G k hnot with ⟨n, hn⟩
  have hφn : EdgePreserving (G.prefixGraph n) G₂ (fun i => φ i.val) :=
    fun i j hadj => hφ i.val j.val hadj
  exact ⟨n, hn, hφn, prefix_non_colorable_pushforward G n k G₂ (fun i => φ i.val) hφn hn⟩

/-! ### Constructive Pigeonhole Principle & Clique Chromatic Lower Bound -/

private def findHitFin {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) :
    (r : Nat) → r ≤ m →
    Option { i : Fin m // f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f ⟨m, Nat.lt_succ_self m⟩ }
  | 0, _ => none
  | r + 1, hr =>
    let idx : Fin m := ⟨r, hr⟩
    if h : f ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ = f ⟨m, Nat.lt_succ_self m⟩ then
      some ⟨idx, h⟩
    else
      findHitFin f r (Nat.le_of_lt hr)

private theorem findHitFin_none {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) :
    ∀ r (hr : r ≤ m), findHitFin f r hr = none →
    ∀ i : Fin m, i.val < r →
      f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ f ⟨m, Nat.lt_succ_self m⟩ := by
  intro r
  induction r with
  | zero => intro _ _ i hi; omega
  | succ r ihr =>
    intro hr hnone i hi
    simp only [findHitFin] at hnone
    split at hnone
    · cases hnone
    · next hne =>
      by_cases hlt' : i.val < r
      · exact ihr (Nat.le_of_lt hr) hnone i hlt'
      · have heq : i.val = r := by omega
        intro heqf
        apply hne
        have : (⟨r, Nat.lt_succ_of_lt hr⟩ : Fin (m + 1)) = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ :=
          Fin.ext heq.symm
        rw [this]
        exact heqf

/-- **Constructive Finite Pigeonhole Principle (`pigeonhole_fin`):**
    Any map `f : Fin m → Fin n` with `n < m` has a collision `i ≠ j ∧ f i = f j`.
    Purely constructive (ZERO classical axioms!). -/
theorem pigeonhole_fin : ∀ {m n : Nat} (f : Fin m → Fin n), n < m →
    ∃ i j : Fin m, i ≠ j ∧ f i = f j := by
  intro m n
  induction n generalizing m with
  | zero =>
    intro f hlt
    exact Fin.elim0 (f ⟨0, hlt⟩)
  | succ n ih =>
    intro f hlt
    cases m with
    | zero => omega
    | succ m =>
      let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      cases hres : findHitFin f m (Nat.le_refl m) with
      | some hit =>
        refine ⟨⟨hit.1.val, Nat.lt_succ_of_lt hit.1.isLt⟩, top, ?_, hit.2⟩
        intro heq
        have hv : hit.1.val = m := congrArg Fin.val heq
        have hlt_i := hit.1.isLt
        omega
      | none =>
        have hne_all : ∀ i : Fin m, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ f top :=
          fun i => findHitFin_none f m (Nat.le_refl m) hres i i.isLt
        let t := (f top).val
        have ht : t < n + 1 := (f top).isLt
        let g : Fin m → Fin n := fun i =>
          let y := (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val
          if hy : y < t then
            ⟨y, by omega⟩
          else
            ⟨y - 1, by
              have hne : y ≠ t := fun heq => hne_all i (Fin.ext heq)
              have hylt := (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
              omega⟩
        have hg_inj_eq : ∀ i j : Fin m, g i = g j →
            f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
          intro i j heq
          have hv : (g i).val = (g j).val := congrArg Fin.val heq
          have hnei : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ t :=
            fun h => hne_all i (Fin.ext h)
          have hnej : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ t :=
            fun h => hne_all j (Fin.ext h)
          dsimp only [g] at hv
          split at hv <;> split at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)
        rcases ih g (by omega) with ⟨i, j, hij, hgeq⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, hg_inj_eq i j hgeq⟩
        intro heq
        have hv := congrArg Fin.val heq
        exact hij (Fin.ext hv)

/-- An `m`-clique in `G`: `m` vertices that are pairwise adjacent for distinct indices. -/
def IsClique {V : Type} (G : SimpleGraph V) (m : Nat) (v : Fin m → V) : Prop :=
  ∀ i j : Fin m, i ≠ j → G.adj (v i) (v j)

/-- **Constructive Clique Chromatic Lower Bound (`chromatic_lower_bound_of_clique`):**
    Any graph containing a `(k + 1)`-clique has NO proper `k`-coloring (constructive via `pigeonhole_fin`). -/
theorem chromatic_lower_bound_of_clique {V : Type} {G : SimpleGraph V} {k : Nat}
    {v : Fin (k + 1) → V} (hclique : IsClique G (k + 1) v) :
    ¬ ∃ c : V → Fin k, GraphColoring G k c := by
  rintro ⟨c, hc⟩
  rcases pigeonhole_fin (fun i : Fin (k + 1) => c (v i)) (Nat.lt_succ_self k) with ⟨i, j, hij, heq⟩
  exact hc (v i) (v j) (hclique i j hij) heq

/-- Clique lower bound specialized to a countable graph `G` (and to finite prefixes `G|_n`). -/
theorem countable_chromatic_lower_bound_of_clique {G : CountableGraph} {k : Nat}
    {v : Fin (k + 1) → Nat} (hclique : ∀ i j : Fin (k + 1), i ≠ j → G.adj (v i) (v j)) :
    ¬ IsColorable G k :=
  chromatic_lower_bound_of_clique (G := G.toSimpleGraph) hclique

theorem prefix_chromatic_lower_bound_of_clique {G : CountableGraph} {n k : Nat}
    {v : Fin (k + 1) → Fin n} (hclique : ∀ i j : Fin (k + 1), i ≠ j → G.adj (v i).val (v j).val) :
    ¬ IsColorableOn G k n :=
  chromatic_lower_bound_of_clique (G := G.prefixGraph n) hclique

end ProtocolC.WKLAndFiniteColoring
