/-
Copyright (c) 2026 Hadwiger-Nelson Protocol C Formalization Team (PC-5).
Pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, zero `native_decide`).

PROTOCOL C (EDITION 2) FAITHFUL PUBLISHED-THEOREM ASSUMPTION BOUNDARY
=====================================================================
This file declares ONLY peer-reviewed published theorems from the mathematical
literature, with ZERO project-specific axioms, ZERO opaque/uninterpreted types,
and ZERO unreviewed mailing-list (FOM) axioms.

Audit summary under Protocol C Clauses 2 & 3:
- PEER-REVIEWED PUBLISHED AXIOMS DECLARED HERE (2 total):
  1. `kruskal_tree_theorem_1960`:
     J. B. Kruskal, "Well-quasi-ordering, the tree theorem, and Vázsonyi's conjecture",
     Transactions of the American Mathematical Society, Vol. 95, No. 2 (May 1960), pp. 210–225.
     Specialized to the finite discrete label WQO `(Fin k, =)`.
  2. `friedman_2001_n4_lower_bound`:
     H. M. Friedman, "Long Finite Sequences",
     Journal of Combinatorial Theory, Series A, Vol. 95, No. 1 (July 2001), pp. 102–144.
     Asserts the existence of a 4-letter block-bad word of length strictly greater than `B^5(1)`
     (a strict weakening of Friedman's published `n(4) > B^{B(187196)}(1)` lower bound).

- NON-PEER-REVIEWED / PROJECT-SPECIFIC ITEMS EXPLICITLY EXCLUDED FROM AXIOMS:
  * Friedman FOM #271, #272, #273, #273 Reply (March 2006) are moderated mailing-list
    postings, NOT peer-reviewed journal publications. Under Protocol C Clause 3
    ("Unpublished, disputed or unknown results cannot be listed as published-theorem
    assumptions. Prove them in the project, or state a conditional target with the
    premise exposed"), NONE of FOM #271–#273 is declared as an axiom.
  * The König-compactness deduction from Kruskal (1960) to finiteness of `TREE(k)` is
    FORMALLY PROVED below (`kruskal_finite_bound`).
  * All Section 3 arithmetic/hierarchy/startup/padding inequalities are FORMALLY PROVED
    in `ProtocolC.FriedmanBridge`.
  * Project-specific combinatorial/extractor bridges (14-starter + 5-comb `n(4)` prefix,
    guarded-tree PR-padding, A2 natural-BI extractor) enter `ProtocolC.FriedmanBridge`
    strictly as explicit theorem hypotheses (never axioms).
-/

import ProtocolC.Tree3Def

namespace ProtocolC.PublishedAssumptions

open ProtocolC.Tree3Def

/-! ### Part 1: Concrete Definitions for Friedman's Ackermann Hierarchy and `n(k)` -/

/-- `iter f n x` applies `f` to `x` exactly `n` times. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => f (iter f n x)

/--
Friedman's Ackermann hierarchy `A_k(t)` (Friedman 2001, JCT-A 95:102–144;
Section 3.5 of manuscript):
- `A_ack 0 t = t + 1` (padding base for `k = 0`)
- `A_ack 1 t = 2 * t`
- `A_ack (k + 2) t = (A_ack (k + 1))^t (1)`
In particular:
- `A_ack 1 t = 2 * t`
- `A_ack 2 t = 2^t`
- `A_ack 3 t = tower t` (`e_0 = 1`, `e_{t+1} = 2^{e_t}`)
- `A_ack 4 4 = tower 65536`.
-/
def A_ack : Nat → Nat → Nat
  | 0, t => t + 1
  | 1, t => 2 * t
  | k + 2, t => iter (A_ack (k + 1)) t 1

/-- Diagonal Ackermann function `B(t) = A_t(t)`. -/
def B_diag (t : Nat) : Nat := A_ack t t

/-- Iterated diagonal `B^m(x)`. -/
def B_iter (m x : Nat) : Nat := iter B_diag m x

/-- Subsequence relation `IsSubseq xs ys` (`xs` embeds order-preservingly into `ys`). -/
inductive IsSubseq {α : Type} : List α → List α → Prop where
  | nil (ys : List α) : IsSubseq [] ys
  | cons_match {a : α} {xs ys : List α} : IsSubseq xs ys → IsSubseq (a :: xs) (a :: ys)
  | cons_skip {b : α} {xs ys : List α} : IsSubseq xs ys → IsSubseq xs (b :: ys)

/-- 1-indexed Friedman block `x_i, x_{i+1}, ..., x_{2i}` of length `i + 1`
    (starting at 0-indexed position `i - 1`). -/
def block {α : Type} (w : List α) (i : Nat) : List α :=
  (w.drop (i - 1)).take (i + 1)

/--
A `k`-letter word `w : List (Fin k)` is block-bad (Friedman 2001, *Long Finite Sequences*)
iff for no `1 ≤ i < j` with `2 * j ≤ w.length` is `x_i ... x_{2i}` a subsequence of `x_j ... x_{2j}`.
-/
def IsBlockBadWord (k : Nat) (w : List (Fin k)) : Prop :=
  ∀ i j : Nat, 1 ≤ i → i < j → 2 * j ≤ w.length →
    ¬ IsSubseq (block w i) (block w j)

/-! ### Part 2: The Two Faithful Peer-Reviewed Published-Theorem Axioms -/

/--
**Published Theorem 1 (Kruskal's Tree Theorem, 1960).**
- **Citation:** J. B. Kruskal, *"Well-quasi-ordering, the tree theorem, and Vázsonyi's conjecture"*,
  *Transactions of the American Mathematical Society*, Vol. 95, No. 2 (May 1960), pp. 210–225.
- **Edition / Convention:** Final peer-reviewed journal publication. Kruskal proves WQO of finite
  rooted trees over any WQO `(Q, ≤_Q)` under inf-preserving homeomorphic embedding. Here we
  instantiate `Q = Fin k` with the discrete order `=`, which is trivially a WQO (finite set).
-/
axiom kruskal_tree_theorem_1960 :
  ∀ (k : Nat) (seq : Nat → LTree k), ∃ i j : Nat, i < j ∧ Embed (seq i) (seq j)

/--
**Published Theorem 2 (Friedman's `n(4)` Lower Bound, 2001).**
- **Citation:** H. M. Friedman, *"Long Finite Sequences"*,
  *Journal of Combinatorial Theory, Series A*, Vol. 95, No. 1 (July 2001), pp. 102–144.
- **Edition / Convention:** Final peer-reviewed journal publication. Friedman defines `n(k)` as
  the maximum length of a `k`-letter word avoiding `x_i ... x_{2i} ⊑ x_j ... x_{2j}` for
  `1 ≤ i < j ≤ ⌊n/2⌋`, and proves `n(4) > B^{B(187196)}(1)` (incorporating Dougherty's bound).
  We state only the strictly weaker corollary `∃ w, IsBlockBadWord 4 w ∧ B_iter 5 1 < w.length`,
  which suffices for all Section 3 startup inequalities.
- **Clause 3 Audit Note:** Exact theorem numbering in JCT-A 95 (Section 6 / Theorem 6.8 vs
  Section 8 / Theorem 8.4 in lecture notes) is flagged for outside verification against the
  final JCT-A PDF in `PROTOCOL_C_ASSUMPTIONS.md`.
-/
axiom friedman_2001_n4_lower_bound :
  ∃ w : List (Fin 4), IsBlockBadWord 4 w ∧ B_iter 5 1 < w.length

/-! ### Part 3: Formal Proof of Finite `TREE(k)` Existence via König's Lemma
    (Proved purely from `kruskal_tree_theorem_1960` — zero extra axioms!) -/

/-- A prefix `p` of `k`-labeled trees has arbitrarily long valid Kruskal continuations. -/
private def HasArbLongExt (k : Nat) (p : List (LTree k)) : Prop :=
  ∀ M : Nat, ∃ ext : List (LTree k), M ≤ ext.length ∧ IsValidTreeSeq k (p ++ ext)

/-- Classical pigeonhole over a finite list: if every element has a bound, there is a uniform bound. -/
private theorem exists_uniform_bound {α : Type} (P : α → Nat → Prop) :
    ∀ (L : List α), (∀ x ∈ L, ∃ B, ∀ n, B ≤ n → ¬ P x n) →
      ∃ B, ∀ x ∈ L, ∀ n, B ≤ n → ¬ P x n := by
  intro L
  induction L with
  | nil =>
    intro _
    exact ⟨0, fun _ h => nomatch h⟩
  | cons a as ih =>
    intro hall
    obtain ⟨Ba, hBa⟩ := hall a List.mem_cons_self
    obtain ⟨Bas, hBas⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem a hx))
    refine ⟨max Ba Bas, fun x hx n hn => ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | htail
    · exact hBa n (Nat.le_trans (Nat.le_max_left Ba Bas) hn)
    · exact hBas x htail n (Nat.le_trans (Nat.le_max_right Ba Bas) hn)

/-- König branching step: any prefix with arbitrarily long valid extensions can be extended by one tree. -/
private theorem konig_step (k : Nat) (p : List (LTree k)) (hp : HasArbLongExt k p) :
    ∃ t : LTree k, HasArbLongExt k (p ++ [t]) := by
  let pool := treesOfSizeLE k (p.length + 1)
  exact Classical.byContradiction fun hno => by
    have hbound_each : ∀ t ∈ pool, ∃ B, ∀ M, B ≤ M →
        ¬ (∃ ext : List (LTree k), M ≤ ext.length ∧ IsValidTreeSeq k ((p ++ [t]) ++ ext)) := by
      intro t _
      have hnt : ¬ HasArbLongExt k (p ++ [t]) := fun h => hno ⟨t, h⟩
      -- If ¬ (∀ M, ∃ ext, M ≤ ext.length ∧ valid), then ∃ M₀ with no ext of length ≥ M₀
      have hex : ∃ M₀ : Nat, ¬ (∃ ext : List (LTree k), M₀ ≤ ext.length ∧ IsValidTreeSeq k ((p ++ [t]) ++ ext)) :=
        Classical.byContradiction fun h => hnt (fun M => Classical.byContradiction fun hn => h ⟨M, hn⟩)
      obtain ⟨M₀, hM₀⟩ := hex
      refine ⟨M₀, fun M hle ⟨ext, hext, hval⟩ => hM₀ ⟨ext, Nat.le_trans hle hext, hval⟩⟩
    obtain ⟨B, hB⟩ := exists_uniform_bound
      (P := fun t M => ∃ ext : List (LTree k), M ≤ ext.length ∧ IsValidTreeSeq k ((p ++ [t]) ++ ext))
      pool hbound_each
    obtain ⟨ext, hext_len, hval⟩ := hp (B + 1)
    cases ext with
    | nil =>
      simp at hext_len
    | cons t rest =>
      have hlen_gt : p.length < (p ++ (t :: rest)).length := by simp
      have ht_sz : t.size ≤ p.length + 1 := by
        have h1 := hval.1 p.length hlen_gt
        have hget : (p ++ (t :: rest))[p.length]'hlen_gt = t := by
          simp
        rw [hget] at h1
        exact h1
      have ht_mem : t ∈ pool := mem_treesOfSizeLE k (p.length + 1) t ht_sz
      have hrest_len : B ≤ rest.length := by simp at hext_len; omega
      have hval' : IsValidTreeSeq k ((p ++ [t]) ++ rest) := by
        simpa [List.append_assoc] using hval
      exact hB t ht_mem rest.length hrest_len ⟨rest, Nat.le_refl _, hval'⟩

/-- Recursive König branch construction producing a coherent chain of finite valid prefixes. -/
private noncomputable def konigChain (k : Nat) (h0 : HasArbLongExt k []) :
    (n : Nat) → { p : List (LTree k) // p.length = n ∧ HasArbLongExt k p }
  | 0 => ⟨[], rfl, h0⟩
  | n + 1 =>
    let prev := konigChain k h0 n
    let t := Classical.choose (konig_step k prev.val prev.property.2)
    let ht := Classical.choose_spec (konig_step k prev.val prev.property.2)
    ⟨prev.val ++ [t], by simp [prev.property.1], ht⟩

private theorem konigChain_valid (k : Nat) (h0 : HasArbLongExt k []) (n : Nat) :
    IsValidTreeSeq k (konigChain k h0 n).val := by
  obtain ⟨ext, _, hval⟩ := (konigChain k h0 n).property.2 0
  have htake := hval.take (konigChain k h0 n).val.length
  have heq : ((konigChain k h0 n).val ++ ext).take (konigChain k h0 n).val.length =
      (konigChain k h0 n).val := by
    simp
  rw [heq] at htake
  exact htake

private theorem konigChain_getElem_eq (k : Nat) (h0 : HasArbLongExt k []) :
    ∀ (m n : Nat), m ≤ n → ∀ (i : Nat) (hi_m : i < (konigChain k h0 m).val.length)
      (hi_n : i < (konigChain k h0 n).val.length),
      (konigChain k h0 m).val[i]'hi_m = (konigChain k h0 n).val[i]'hi_n := by
  intro m n hmn
  induction hmn with
  | refl =>
    intro i hi_m hi_n
    rfl
  | @step n' hmn' ih =>
    intro i hi_m hi_n
    have hi_n' : i < (konigChain k h0 n').val.length := by
      have hm_len := (konigChain k h0 m).property.1
      have hn'_len := (konigChain k h0 n').property.1
      have hle : m ≤ n' := hmn'
      omega
    have hprev := ih i hi_m hi_n'
    rw [hprev]
    -- Show (konigChain (n'+1)).val[i] = (konigChain n').val[i]
    dsimp only [konigChain]
    rw [List.getElem_append_left hi_n']

/--
**König Compactness Theorem for Kruskal Sequences (Formally Proved from Kruskal 1960).**
For every finite label count `k`, there exists a uniform finite bound `N` such that every
valid `k`-labeled Kruskal tree sequence has length at most `N`.
-/
theorem kruskal_finite_bound (k : Nat) : ∃ N : Nat, TreeSeqLenBound k N := by
  exact Classical.byContradiction fun hno => by
    have h0 : HasArbLongExt k [] := by
      intro M
      have hnot_bnd : ¬ TreeSeqLenBound k M := fun hb => hno ⟨M, hb⟩
      have hex : ∃ ts : List (LTree k), IsValidTreeSeq k ts ∧ ¬ (ts.length ≤ M) :=
        Classical.byContradiction fun h => hnot_bnd (fun ts hv =>
          Classical.byContradiction fun hgt => h ⟨ts, hv, hgt⟩)
      obtain ⟨ts, hval, hgt⟩ := hex
      exact ⟨ts, by omega, by simpa using hval⟩
    let seq : Nat → LTree k := fun i =>
      (konigChain k h0 (i + 1)).val[i]'(by rw [(konigChain k h0 (i + 1)).property.1]; omega)
    obtain ⟨i, j, hij, hemb⟩ := kruskal_tree_theorem_1960 k seq
    have hval := konigChain_valid k h0 (j + 1)
    have hlen_j : (konigChain k h0 (j + 1)).val.length = j + 1 := (konigChain k h0 (j + 1)).property.1
    have hi_j : i < (konigChain k h0 (j + 1)).val.length := by omega
    have hj_j : j < (konigChain k h0 (j + 1)).val.length := by omega
    have h_eq_i : seq i = (konigChain k h0 (j + 1)).val[i]'hi_j :=
      konigChain_getElem_eq k h0 (i + 1) (j + 1) (by omega) i
        (by rw [(konigChain k h0 (i + 1)).property.1]; omega) hi_j
    have h_eq_j : seq j = (konigChain k h0 (j + 1)).val[j]'hj_j := rfl
    rw [h_eq_i, h_eq_j] at hemb
    exact hval.2 i j hi_j hj_j hij hemb

/-! ### Part 4: Exact Definition of `TREE(k)` and `TREE3` -/

/-- Well-ordering of `Nat`: every inhabited predicate on `Nat` has a least element. -/
private theorem nat_exists_min (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ n, n < m → ¬ P n := by
  obtain ⟨N, hN⟩ := h
  suffices ∀ (k : Nat), (∃ n ≤ k, P n) → ∃ m, P m ∧ ∀ n, n < m → ¬ P n from
    this N ⟨N, Nat.le_refl N, hN⟩
  intro k
  induction k with
  | zero =>
    intro ⟨n, hn, hPn⟩
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨0, hPn, fun _ hlt => by omega⟩
  | succ k ih =>
    intro hex
    by_cases hprev : ∃ n ≤ k, P n
    · exact ih hprev
    · obtain ⟨n, hn, hPn⟩ := hex
      have hnk : n = k + 1 := by
        by_cases hle : n ≤ k
        · exact False.elim (hprev ⟨n, hle, hPn⟩)
        · omega
      subst hnk
      exact ⟨k + 1, hPn, fun m hm hPm => hprev ⟨m, by omega, hPm⟩⟩

/--
Exact Kruskal/Friedman function `TREE(k)`: the maximum length of a valid `k`-labeled
Kruskal tree sequence, defined as the least upper bound on `ts.length` across all
`ts` satisfying `IsValidTreeSeq k ts`.
-/
noncomputable def TREE (k : Nat) : Nat :=
  Classical.choose (nat_exists_min (TreeSeqLenBound k) (kruskal_finite_bound k))

/-- Every valid `k`-labeled Kruskal sequence has length at most `TREE k`. -/
theorem TREE_spec_bound (k : Nat) : TreeSeqLenBound k (TREE k) :=
  (Classical.choose_spec (nat_exists_min (TreeSeqLenBound k) (kruskal_finite_bound k))).1

/-- `TREE k` is achieved: there exists a valid `k`-labeled Kruskal sequence of exact length `TREE k`. -/
theorem TREE_spec_exists (k : Nat) : HasValidTreeSeq k (TREE k) := by
  have hmin := (Classical.choose_spec (nat_exists_min (TreeSeqLenBound k) (kruskal_finite_bound k))).2
  have hbnd := TREE_spec_bound k
  cases hT : TREE k with
  | zero =>
    refine ⟨[], ?_, rfl⟩
    constructor
    · intro i hi; simp at hi
    · intro i j hi; simp at hi
  | succ m =>
    have hlt : m < Classical.choose (nat_exists_min (TreeSeqLenBound k) (kruskal_finite_bound k)) := by
      change m < TREE k
      rw [hT]
      omega
    have hnot : ¬ TreeSeqLenBound k m := hmin m hlt
    have hex : ∃ ts : List (LTree k), IsValidTreeSeq k ts ∧ ¬ (ts.length ≤ m) :=
      Classical.byContradiction fun h => hnot (fun ts hv =>
        Classical.byContradiction fun hgt => h ⟨ts, hv, hgt⟩)
    obtain ⟨ts, hval, hgt⟩ := hex
    have hle : ts.length ≤ m + 1 := by
      have := hbnd ts hval
      omega
    exact ⟨ts, hval, by omega⟩

/-- Exact characterization: `u < TREE k` iff there exists a valid `k`-labeled Kruskal sequence of length `u + 1`. -/
theorem lt_TREE_iff (k u : Nat) : u < TREE k ↔ HasValidTreeSeq k (u + 1) := by
  constructor
  · intro hlt
    exact (TREE_spec_exists k).mono (by omega)
  · intro ⟨ts, hval, hlen⟩
    have hbnd := TREE_spec_bound k ts hval
    omega

/-- Sufficient condition for `u < TREE k` from a valid sequence of length `≥ u + 1`. -/
theorem lt_TREE_of_valid_seq {k u : Nat} {ts : List (LTree k)}
    (hval : IsValidTreeSeq k ts) (hlen : u < ts.length) : u < TREE k := by
  have hbnd := TREE_spec_bound k ts hval
  omega

/-- Uniqueness theorem: if `N` is both achieved and an upper bound, then `TREE k = N`. -/
theorem TREE_eq_of_exact {k N : Nat}
    (hex : HasValidTreeSeq k N) (hbnd : TreeSeqLenBound k N) : TREE k = N := by
  obtain ⟨ts, hval, hlen⟩ := hex
  have h1 : N ≤ TREE k := by
    have := TREE_spec_bound k ts hval
    omega
  obtain ⟨ts', hval', hlen'⟩ := TREE_spec_exists k
  have h2 : TREE k ≤ N := by
    have := hbnd ts' hval'
    omega
  omega

/-- Exact value: `TREE 1 = 1`. -/
theorem TREE_one_eq : TREE 1 = 1 :=
  TREE_eq_of_exact tree1_exact.1 tree1_exact.2

/-- Exact value: `TREE 2 = 3`. -/
theorem TREE_two_eq : TREE 2 = 3 :=
  TREE_eq_of_exact tree2_exact.1 tree2_exact.2

/-- Kruskal/Friedman constant `TREE(3)`. -/
noncomputable def TREE3 : Nat := TREE 3

/-- Non-vacuity lower bound: `6 ≤ TREE3` (and hence `3 < TREE3`). -/
theorem six_le_TREE3 : 6 ≤ TREE3 := by
  obtain ⟨ts, hval, hlen⟩ := tree3_has_len_6
  have hbnd := TREE_spec_bound 3 ts hval
  unfold TREE3
  omega

theorem three_lt_TREE3 : 3 < TREE3 := by
  have := six_le_TREE3
  omega

end ProtocolC.PublishedAssumptions
