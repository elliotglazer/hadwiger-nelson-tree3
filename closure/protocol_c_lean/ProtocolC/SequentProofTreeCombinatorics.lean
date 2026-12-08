/-
  Protocol C — Sequent Proof-Tree & Shared-DAG Combinatorics, Balanced Cut Trees,
  & Unary-Width vs. Structural-AST Proof-Length Accounting (`F-COST-01` / `F-COST-02`)
  ====================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — ZERO Mathlib, ZERO external imports,
  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms).

  Formally establishes the exact proof-tree vs. shared-DAG cost combinatorics underlying
  `F-COST-01`, `F-COST-02`, Theorems 1.5–1.6, and the `binderDed` / alpha-normalization bounds:
    1. **Abstract Proof Trees (`PTree`) & Topological Proof DAGs (`DAGStep`, `ProofDAG`)**:
       - `PTree`, `treeNodes`, `treeCost`, `treeDepth`, `treeLeaves`, `completeBinTree`.
       - `DAGStep`, `ProofDAG`, `IsTopological`, `unfoldAt`, `unfoldTree`, `unfoldedNodes`,
         `unfoldedCost`, `dagTotalCost`.
    2. **Exact Exponential Unfolding Tight Bounds & Reuse Characterization (`F-COST-01`)**:
       - `treeNodes_le_pow2_depth`, `treeLeaves_le_pow2_depth`, `completeBinTree_nodes`.
       - `dag_unfoldedNodes_le_pow2_len` (`unfoldedNodes D ≤ 2 ^ D.length`).
       - Tight exponential lower-bound family `doublingDAG n`: `dagTotalCost = n + 1` while
         `unfoldedNodes (doublingDAG n) = 2 ^ (n + 1) - 1` (`doublingDAG_unfoldedNodes_eq`).
       - Exact top-down node-multiplicity DP `pathMult`:
         `unfoldedNodes_eq_sum_pathMult`, `unfoldedCost_eq_sum_pathMult`,
         `dag_linear_chain_no_blowup` (exact cost equality on linear chains & single-use DAGs!),
         `dag_bounded_reuse_bound` (`unfoldedNodes D ≤ D.length * 2 ^ C`,
         `unfoldedCost D ≤ dagTotalCost D * 2 ^ C` when at most `C` nodes have fan-out `= 2`!).
    3. **Cut-Chain Composition & Balanced Binary Cut Trees (`Theorem 1.5` / `1.6`)**:
       - `chainCuts`, `balancedCuts`, `log2Ceil`.
       - `chainCuts_cost_linear`, `balancedCuts_cost_eq_chainCuts`,
         `balancedCuts_nodes_eq_chainCuts`, `balancedCuts_depth_logarithmic`.
    4. **Unary-Width vs. Structural-AST Cost Scaling (`binderDed` / Alpha-Normalization)**:
       - `unary_cost_bounded_by_var_and_ast` (`≤ N * (V + 2) * A`),
         `alpha_renormalization_caps_unary_cost`, and `unbounded_binder_breaks_ast_only_bound`
         (formalizing why fixed `N = 2, A = 3` has unbounded unary length without variable cap!).
-/

namespace ProtocolC.SequentProofTreeCombinatorics

/-! ## Helpers: Constructive Finite Sums over `Fin n` -/

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0,     _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFin_zero (f : Fin 0 → Nat) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    sumFin (n + 1) f = sumFin n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i : Fin n, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumFin_succ]
      rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFin_add (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumFin_succ]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp only [sumFin_succ, ih, Nat.succ_mul]

theorem sumFin_mul_left (n c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp only [sumFin_succ, ih (fun i => f i.castSucc), Nat.mul_add]

theorem sumFin_mul_right (n : Nat) (f : Fin n → Nat) (c : Nat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp only [sumFin_succ, ih (fun i => f i.castSucc), Nat.add_mul]

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Nat} (h : ∀ i : Fin n, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      simp only [sumFin_succ]
      have h1 := ih (fun i => h i.castSucc)
      have h2 := h (Fin.last k)
      omega

theorem sumFin_ite_eq {n : Nat} (j : Nat) (hj : j < n) (f : Fin n → Nat) :
    sumFin n (fun i => if i.val = j then f i else 0) = f ⟨j, hj⟩ := by
  induction n with
  | zero => omega
  | succ k ih =>
      simp only [sumFin_succ]
      cases hlast : decide (j = k) with
      | true =>
          have hjk : j = k := of_decide_eq_true hlast
          subst hjk
          have hzero : sumFin j (fun i : Fin j => if i.castSucc.val = j then f i.castSucc else 0) = 0 := by
            have hall : ∀ i : Fin j, (if i.castSucc.val = j then f i.castSucc else 0) = 0 := by
              intro i
              have hne : i.castSucc.val ≠ j := by have := i.isLt; simp; omega
              rw [if_neg hne]
            rw [sumFin_congr hall, sumFin_const, Nat.mul_zero]
          rw [hzero, Nat.zero_add]
          simp only [Fin.last, ↓reduceIte]
      | false =>
          have hne : j ≠ k := of_decide_eq_false hlast
          have hlt : j < k := by omega
          have hneLast : (Fin.last k).val ≠ j := by simp [Fin.last]; exact Ne.symm hne
          rw [if_neg hneLast, Nat.add_zero]
          exact ih hlt (fun i => f i.castSucc)

/-! ## Section 1: Abstract Proof Trees (`PTree`) & Topological Proof DAGs (`ProofDAG`) -/

/-- Abstract sequent proof tree with per-node symbol cost `cost : Nat`. -/
inductive PTree : Type where
  | leaf   : Nat → PTree
  | unary  : Nat → PTree → PTree
  | binary : Nat → PTree → PTree → PTree
  deriving DecidableEq, Repr

def treeNodes : PTree → Nat
  | .leaf _       => 1
  | .unary _ t    => 1 + treeNodes t
  | .binary _ l r => 1 + treeNodes l + treeNodes r

def treeCost : PTree → Nat
  | .leaf c       => c
  | .unary c t    => c + treeCost t
  | .binary c l r => c + treeCost l + treeCost r

def treeDepth : PTree → Nat
  | .leaf _       => 0
  | .unary _ t    => 1 + treeDepth t
  | .binary _ l r => 1 + max (treeDepth l) (treeDepth r)

def treeLeaves : PTree → Nat
  | .leaf _       => 1
  | .unary _ t    => treeLeaves t
  | .binary _ l r => treeLeaves l + treeLeaves r

theorem treeNodes_pos (t : PTree) : 1 ≤ treeNodes t := by
  cases t <;> simp [treeNodes] <;> omega

theorem treeLeaves_pos (t : PTree) : 1 ≤ treeLeaves t := by
  induction t with
  | leaf _ => simp [treeLeaves]
  | unary _ _ ih => exact ih
  | binary _ _ _ ih1 ih2 => simp [treeLeaves]; omega

theorem treeLeaves_le_treeNodes (t : PTree) : treeLeaves t ≤ treeNodes t := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | unary _ _ ih => simp [treeLeaves, treeNodes]; omega
  | binary _ _ _ ih1 ih2 => simp [treeLeaves, treeNodes]; omega

theorem treeDepth_lt_treeNodes (t : PTree) : treeDepth t < treeNodes t := by
  induction t with
  | leaf _ => simp [treeDepth, treeNodes]
  | unary _ _ ih => simp [treeDepth, treeNodes]; omega
  | binary _ l r ih1 ih2 =>
      simp only [treeDepth, treeNodes]
      have hmax : max (treeDepth l) (treeDepth r) ≤ treeDepth l + treeDepth r := by
        cases h : decide (treeDepth l ≤ treeDepth r) with
        | true => rw [Nat.max_eq_right (of_decide_eq_true h)]; omega
        | false =>
            have : treeDepth r ≤ treeDepth l := by have := of_decide_eq_false h; omega
            rw [Nat.max_eq_left this]; omega
      omega

/-- **Exact Exponential Depth Bound on Proof-Tree Nodes (`treeNodes_le_pow2_depth`)**:
    For every `t : PTree`, `treeNodes t ≤ 2 ^ (treeDepth t + 1) - 1` (tight on complete binary trees!). -/
theorem treeNodes_add_one_le_pow2_depth (t : PTree) :
    treeNodes t + 1 ≤ 2 ^ (treeDepth t + 1) := by
  induction t with
  | leaf _ => simp [treeNodes, treeDepth]
  | unary _ s ih =>
      simp only [treeNodes, treeDepth]
      have hpow : 2 ^ (1 + treeDepth s + 1) = 2 * 2 ^ (treeDepth s + 1) := by
        have heq : 1 + treeDepth s + 1 = (treeDepth s + 1) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hpos : 1 ≤ 2 ^ (treeDepth s + 1) := Nat.pow_pos (by decide)
      omega
  | binary _ l r ihl ihr =>
      simp only [treeNodes, treeDepth]
      let d := max (treeDepth l) (treeDepth r)
      have hl : treeDepth l + 1 ≤ d + 1 := Nat.succ_le_succ (Nat.le_max_left _ _)
      have hr : treeDepth r + 1 ≤ d + 1 := Nat.succ_le_succ (Nat.le_max_right _ _)
      have hpl : 2 ^ (treeDepth l + 1) ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) hl
      have hpr : 2 ^ (treeDepth r + 1) ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) hr
      have hpow : 2 ^ (1 + d + 1) = 2 * 2 ^ (d + 1) := by
        have heq : 1 + d + 1 = (d + 1) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      change 1 + treeNodes l + treeNodes r + 1 ≤ 2 ^ (1 + d + 1)
      rw [hpow]
      omega

theorem treeNodes_le_pow2_depth (t : PTree) :
    treeNodes t ≤ 2 ^ (treeDepth t + 1) - 1 := by
  have := treeNodes_add_one_le_pow2_depth t
  omega

theorem treeLeaves_le_pow2_depth (t : PTree) :
    treeLeaves t ≤ 2 ^ treeDepth t := by
  induction t with
  | leaf _ => simp [treeLeaves, treeDepth]
  | unary _ s ih =>
      simp only [treeLeaves, treeDepth]
      have hpow : 2 ^ (1 + treeDepth s) = 2 * 2 ^ treeDepth s := by
        have heq : 1 + treeDepth s = treeDepth s + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]; omega
  | binary _ l r ihl ihr =>
      simp only [treeLeaves, treeDepth]
      let d := max (treeDepth l) (treeDepth r)
      have hpl : 2 ^ treeDepth l ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have hpr : 2 ^ treeDepth r ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      have hpow : 2 ^ (1 + d) = 2 * 2 ^ d := by
        have heq : 1 + d = d + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      change treeLeaves l + treeLeaves r ≤ 2 ^ (1 + d)
      rw [hpow]; omega

/-- Complete binary tree of depth `d` showing tightness of `treeNodes_le_pow2_depth`. -/
def completeBinTree (c : Nat) : Nat → PTree
  | 0     => .leaf c
  | d + 1 => .binary c (completeBinTree c d) (completeBinTree c d)

theorem completeBinTree_depth (c d : Nat) : treeDepth (completeBinTree c d) = d := by
  induction d with
  | zero => rfl
  | succ k ih =>
      simp only [completeBinTree, treeDepth, ih, Nat.max_self]
      omega

theorem completeBinTree_nodes (c d : Nat) : treeNodes (completeBinTree c d) = 2 ^ (d + 1) - 1 := by
  induction d with
  | zero => rfl
  | succ k ih =>
      simp only [completeBinTree, treeNodes, ih]
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by decide)
      have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      omega

/-! ### Topological Shared Proof DAGs (`DAGStep`, `ProofDAG`) -/

inductive DAGStep : Type where
  | dLeaf   : Nat → DAGStep
  | dUnary  : Nat → Nat → DAGStep
  | dBinary : Nat → Nat → Nat → DAGStep
  deriving DecidableEq, Repr

abbrev ProofDAG := List DAGStep

def stepCost : DAGStep → Nat
  | .dLeaf c       => c
  | .dUnary c _    => c
  | .dBinary c _ _ => c

/-- Sum of node costs across a `ProofDAG` (the linear DAG size). -/
def dagTotalCost (D : ProofDAG) : Nat :=
  sumFin D.length (fun i => stepCost (D[i.val]'i.isLt))

/-- Topological ordering invariant: every parent reference points strictly earlier (`< i`). -/
def IsTopological (D : ProofDAG) : Prop :=
  ∀ (i : Nat) (hi : i < D.length),
    match D[i]'hi with
    | .dLeaf _       => True
    | .dUnary _ p    => p < i
    | .dBinary _ l r => l < i ∧ r < i

/-- Constructive tree unfolding of node `i` in a `ProofDAG` (well-founded on `i`). -/
def unfoldAt (D : ProofDAG) (i : Nat) : PTree :=
  match D[i]? with
  | none               => .leaf 0
  | some (.dLeaf c)    => .leaf c
  | some (.dUnary c p) =>
      if _ : p < i then .unary c (unfoldAt D p) else .leaf c
  | some (.dBinary c l r) =>
      if _ : l < i ∧ r < i then .binary c (unfoldAt D l) (unfoldAt D r) else .leaf c
termination_by i

/-- Unfolded proof tree at the final root of `D`. -/
def unfoldTree (D : ProofDAG) : PTree :=
  if D.length = 0 then .leaf 0 else unfoldAt D (D.length - 1)

def unfoldedNodes (D : ProofDAG) : Nat :=
  treeNodes (unfoldTree D)

def unfoldedCost (D : ProofDAG) : Nat :=
  treeCost (unfoldTree D)

/-! ## Section 2: Exact Exponential Unfolding Tight Bounds & Reuse Characterization (`F-COST-01`) -/

theorem dag_unfoldAt_nodes_add_one_le_pow2 (D : ProofDAG) (i : Nat) :
    treeNodes (unfoldAt D i) + 1 ≤ 2 ^ (i + 1) := by
  induction i using Nat.strongRecOn with
  | ind k ih =>
      conv => lhs; unfold unfoldAt
      cases hget : D[k]? with
      | none =>
          simp only [treeNodes]
          have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
          rw [Nat.pow_succ]; omega
      | some step =>
          cases step with
          | dLeaf c =>
              simp only [treeNodes]
              have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
              rw [Nat.pow_succ]; omega
          | dUnary c p =>
              dsimp only
              split
              · rename_i hpk
                simp only [treeNodes]
                have hp := ih p hpk
                have hpow : 2 ^ (p + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hpk
                have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
                rw [Nat.pow_succ]; omega
              · simp only [treeNodes]
                have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
                rw [Nat.pow_succ]; omega
          | dBinary c l r =>
              dsimp only
              split
              · rename_i hlr
                simp only [treeNodes]
                have hl := ih l hlr.1
                have hr := ih r hlr.2
                have hpl : 2 ^ (l + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hlr.1
                have hpr : 2 ^ (r + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hlr.2
                rw [Nat.pow_succ]; omega
              · simp only [treeNodes]
                have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
                rw [Nat.pow_succ]; omega

/-- **Universal Exponential DAG-Unfolding Upper Bound (`dag_unfoldedNodes_le_pow2_len`)**:
    Unfolding ANY topological `ProofDAG` of length `n` yields at most `2 ^ n` proof-tree nodes! -/
theorem dag_unfoldedNodes_le_pow2_len (D : ProofDAG) :
    unfoldedNodes D ≤ 2 ^ D.length := by
  unfold unfoldedNodes unfoldTree
  cases hlen : D.length with
  | zero => simp [treeNodes]
  | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h := dag_unfoldAt_nodes_add_one_le_pow2 D m
      omega

/-- Exact exponential lower-bound family `doublingDAG n` of length `n + 1`:
    step `0` is `dLeaf 1`, step `k + 1` is `dBinary 1 k k` (referencing `k` twice). -/
def doublingDAG : Nat → ProofDAG
  | 0     => [.dLeaf 1]
  | n + 1 => doublingDAG n ++ [.dBinary 1 n n]

theorem doublingDAG_length (n : Nat) : (doublingDAG n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [doublingDAG, ih]

theorem doublingDAG_getElem_zero (n : Nat) :
    (doublingDAG n)[0]? = some (.dLeaf 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [doublingDAG]
      have hlt : 0 < (doublingDAG k).length := by rw [doublingDAG_length]; omega
      rw [List.getElem?_append_left hlt]
      exact ih

theorem doublingDAG_getElem_succ (n k : Nat) (hk : k < n) :
    (doublingDAG n)[k + 1]? = some (.dBinary 1 k k) := by
  induction n with
  | zero => omega
  | succ m ih =>
      simp only [doublingDAG]
      cases hcmp : decide (k = m) with
      | true =>
          have hkm : k = m := of_decide_eq_true hcmp
          subst hkm
          have hge : (doublingDAG k).length ≤ k + 1 := by rw [doublingDAG_length]; exact Nat.le_refl _
          rw [List.getElem?_append_right hge, doublingDAG_length, Nat.sub_self]
          rfl
      | false =>
          have hlt : k + 1 < (doublingDAG m).length := by
            rw [doublingDAG_length]; have := of_decide_eq_false hcmp; omega
          rw [List.getElem?_append_left hlt]
          exact ih (by have := of_decide_eq_false hcmp; omega)

theorem doublingDAG_topological (n : Nat) : IsTopological (doublingDAG n) := by
  intro i hi
  cases i with
  | zero =>
      have hget : (doublingDAG n)[0]? = some (.dLeaf 1) := doublingDAG_getElem_zero n
      rw [List.getElem?_eq_getElem hi] at hget
      have hstep : (doublingDAG n)[0]'hi = .dLeaf 1 := Option.some.inj hget
      rw [hstep]; trivial
  | succ k =>
      have hk : k < n := by rw [doublingDAG_length] at hi; omega
      have hget : (doublingDAG n)[k + 1]? = some (.dBinary 1 k k) := doublingDAG_getElem_succ n k hk
      rw [List.getElem?_eq_getElem hi] at hget
      have hstep : (doublingDAG n)[k + 1]'hi = .dBinary 1 k k := Option.some.inj hget
      rw [hstep]
      exact ⟨Nat.lt_succ_self k, Nat.lt_succ_self k⟩

theorem doublingDAG_unfoldAt_eq (n k : Nat) (hk : k ≤ n) :
    unfoldAt (doublingDAG n) k = completeBinTree 1 k := by
  induction k with
  | zero =>
      conv => lhs; unfold unfoldAt
      rw [doublingDAG_getElem_zero n]
      rfl
  | succ j ih =>
      conv => lhs; unfold unfoldAt
      rw [doublingDAG_getElem_succ n j (by omega)]
      have hlt : j < j + 1 ∧ j < j + 1 := ⟨Nat.lt_succ_self j, Nat.lt_succ_self j⟩
      dsimp only
      rw [dif_pos hlt]
      simp only [completeBinTree]
      rw [ih (by omega)]

/-- **Tight Exponential Lower-Bound Theorem (`doublingDAG_unfoldedNodes_eq`)**:
    `doublingDAG n` has linear DAG cost `n + 1` yet unfolded tree size `2 ^ (n + 1) - 1`! -/
theorem doublingDAG_unfoldedNodes_eq (n : Nat) :
    unfoldedNodes (doublingDAG n) = 2 ^ (n + 1) - 1 ∧
    unfoldedCost (doublingDAG n) = 2 ^ (n + 1) - 1 ∧
    dagTotalCost (doublingDAG n) = n + 1 := by
  have hunf : unfoldTree (doublingDAG n) = completeBinTree 1 n := by
    unfold unfoldTree
    rw [doublingDAG_length]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact doublingDAG_unfoldAt_eq n n (Nat.le_refl n)
  have hcost_eq_nodes : ∀ t : PTree, ∀ d : Nat, t = completeBinTree 1 d → treeCost t = treeNodes t := by
    intro t d ht
    subst ht
    induction d with
    | zero => rfl
    | succ k ih => simp only [completeBinTree, treeCost, treeNodes, ih]
  refine ⟨?_, ?_, ?_⟩
  · unfold unfoldedNodes
    rw [hunf, completeBinTree_nodes]
  · unfold unfoldedCost
    rw [hunf, hcost_eq_nodes _ n rfl, completeBinTree_nodes]
  · unfold dagTotalCost
    have hall : ∀ i : Fin (doublingDAG n).length,
        stepCost ((doublingDAG n)[i.val]'i.isLt) = 1 := by
      intro i
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
          have hget := doublingDAG_getElem_zero n
          rw [List.getElem?_eq_getElem hiv] at hget
          have hstep : (doublingDAG n)[0]'hiv = .dLeaf 1 := Option.some.inj hget
          rw [hstep]; rfl
      | succ k =>
          have hk : k < n := by
            rw [doublingDAG_length] at hiv; omega
          have hget := doublingDAG_getElem_succ n k hk
          rw [List.getElem?_eq_getElem hiv] at hget
          have hstep : (doublingDAG n)[k + 1]'hiv = .dBinary 1 k k := Option.some.inj hget
          rw [hstep]; rfl
    rw [sumFin_congr hall, sumFin_const, Nat.mul_one, doublingDAG_length]

/-! ### Exact Top-Down Multiplicity DP: Linear-Use & Bounded-Reuse DAG Theorems -/

/-- Direct reference count from step `i` to target node `u` (`0`, `1`, or `2` for `dBinary c u u`). -/
def directRefs (D : ProofDAG) (i u : Nat) : Nat :=
  match D[i]? with
  | some (.dUnary _ p)    => if p < i ∧ p = u then 1 else 0
  | some (.dBinary _ l r) =>
      if l < i ∧ r < i then (if l = u then 1 else 0) + (if r = u then 1 else 0) else 0
  | _ => 0

/-- Total fan-out (in-degree in reverse topological order) of node `u` across the entire DAG `D`. -/
def refCount (D : ProofDAG) (u : Nat) : Nat :=
  sumFin D.length (fun i => directRefs D i.val u)

/-- Exact number of paths from `root` to `u` in the unfolded tree of `D` (well-founded on `root`). -/
def pathMult (D : ProofDAG) (root u : Nat) : Nat :=
  (if root = u then 1 else 0) +
  match D[root]? with
  | some (.dUnary _ p) =>
      if _ : p < root then pathMult D p u else 0
  | some (.dBinary _ l r) =>
      if _ : l < root ∧ r < root then pathMult D l u + pathMult D r u else 0
  | _ => 0
termination_by root

theorem pathMult_eq_zero_of_lt (D : ProofDAG) {root u : Nat} (h : root < u) :
    pathMult D root u = 0 := by
  induction root using Nat.strongRecOn with
  | ind r ih =>
      conv => lhs; unfold pathMult
      have hne : r ≠ u := by omega
      rw [if_neg hne, Nat.zero_add]
      cases hget : D[r]? with
      | none => rfl
      | some step =>
          cases step with
          | dLeaf _ => rfl
          | dUnary _ p =>
              dsimp only; split
              · rename_i hpr; exact ih p hpr (by omega)
              · rfl
          | dBinary _ l r' =>
              dsimp only; split
              · rename_i hlr
                rw [ih l hlr.1 (by omega), ih r' hlr.2 (by omega)]
              · rfl

theorem pathMult_self (D : ProofDAG) (r : Nat) : pathMult D r r = 1 := by
  conv => lhs; unfold pathMult
  rw [if_pos rfl]
  cases hget : D[r]? with
  | none => rfl
  | some step =>
      cases step with
      | dLeaf _ => rfl
      | dUnary _ p =>
          dsimp only; split
          · rename_i hpr; rw [pathMult_eq_zero_of_lt D hpr]
          · rfl
      | dBinary _ l r' =>
          dsimp only; split
          · rename_i hlr
            rw [pathMult_eq_zero_of_lt D hlr.1, pathMult_eq_zero_of_lt D hlr.2]
          · rfl

/-- **Exact Node-Multiplicity Conservation (`unfoldAt_cost_eq_sum_pathMult`)**:
    For every topological `D` and `r < D.length`,
    `treeCost (unfoldAt D r) = ∑_{j < D.length} pathMult D r j * stepCost (D[j])`! -/
theorem unfoldAt_cost_eq_sum_pathMult (D : ProofDAG) (r : Nat) (hr : r < D.length) :
    treeCost (unfoldAt D r) =
    sumFin D.length (fun j => pathMult D r j.val * stepCost (D[j.val]'j.isLt)) := by
  induction r using Nat.strongRecOn with
  | ind k ih =>
      conv => lhs; unfold unfoldAt
      rw [List.getElem?_eq_getElem hr]
      have hstep_sum : ∀ (j : Fin D.length),
          pathMult D k j.val * stepCost (D[j.val]'j.isLt) =
          (if j.val = k then stepCost (D[j.val]'j.isLt) else 0) +
          (match D[k]'hr with
           | .dLeaf _ => 0
           | .dUnary _ p => if p < k then pathMult D p j.val * stepCost (D[j.val]'j.isLt) else 0
           | .dBinary _ l r' =>
               if l < k ∧ r' < k then
                 pathMult D l j.val * stepCost (D[j.val]'j.isLt) +
                 pathMult D r' j.val * stepCost (D[j.val]'j.isLt)
               else 0) := by
        intro j
        conv => lhs; arg 1; unfold pathMult
        rw [List.getElem?_eq_getElem hr]
        cases hstep : D[k]'hr with
        | dLeaf c =>
            simp only [Nat.add_zero]
            cases hjk : decide (j.val = k) with
            | true =>
                have heq : j.val = k := of_decide_eq_true hjk
                rw [if_pos heq.symm, if_pos heq, Nat.one_mul]
            | false =>
                have hne : j.val ≠ k := of_decide_eq_false hjk
                rw [if_neg (Ne.symm hne), if_neg hne, Nat.zero_mul]
        | dUnary c p =>
            dsimp only
            rw [Nat.add_mul]
            congr 1
            · cases hjk : decide (j.val = k) with
              | true =>
                  have heq : j.val = k := of_decide_eq_true hjk
                  rw [if_pos heq.symm, if_pos heq, Nat.one_mul]
              | false =>
                  have hne : j.val ≠ k := of_decide_eq_false hjk
                  rw [if_neg (Ne.symm hne), if_neg hne, Nat.zero_mul]
            · split
              · rfl
              · exact Nat.zero_mul _
        | dBinary c l r' =>
            dsimp only
            rw [Nat.add_mul]
            congr 1
            · cases hjk : decide (j.val = k) with
              | true =>
                  have heq : j.val = k := of_decide_eq_true hjk
                  rw [if_pos heq.symm, if_pos heq, Nat.one_mul]
              | false =>
                  have hne : j.val ≠ k := of_decide_eq_false hjk
                  rw [if_neg (Ne.symm hne), if_neg hne, Nat.zero_mul]
            · split
              · exact Nat.add_mul _ _ _
              · exact Nat.zero_mul _
      rw [sumFin_congr hstep_sum, sumFin_add, sumFin_ite_eq k hr (fun j => stepCost (D[j.val]'j.isLt))]
      cases hstep : D[k]'hr with
      | dLeaf c =>
          simp only [treeCost, stepCost, sumFin_const, Nat.mul_zero, Nat.add_zero]
      | dUnary c p =>
          have hsc : stepCost (DAGStep.dUnary c p) = c := rfl
          rw [hsc]
          dsimp only
          cases hpk_b : decide (p < k) with
          | true =>
              have hpk := of_decide_eq_true hpk_b
              rw [dif_pos hpk]
              simp only [treeCost, if_pos hpk]
              rw [ih p hpk (by omega)]
          | false =>
              have hnot := of_decide_eq_false hpk_b
              rw [dif_neg hnot]
              simp only [treeCost, if_neg hnot, sumFin_const, Nat.mul_zero, Nat.add_zero]
      | dBinary c l r' =>
          have hsc : stepCost (DAGStep.dBinary c l r') = c := rfl
          rw [hsc]
          dsimp only
          cases hlr_b : decide (l < k ∧ r' < k) with
          | true =>
              have hlr := of_decide_eq_true hlr_b
              rw [dif_pos hlr]
              simp only [treeCost, if_pos hlr]
              rw [sumFin_add, ih l hlr.1 (by omega), ih r' hlr.2 (by omega), Nat.add_assoc]
          | false =>
              have hnot := of_decide_eq_false hlr_b
              rw [dif_neg hnot]
              simp only [treeCost, if_neg hnot, sumFin_const, Nat.mul_zero, Nat.add_zero]

/-- **Exact Node-Count Conservation (`unfoldAt_nodes_eq_sum_pathMult`)**:
    `treeNodes (unfoldAt D r) = ∑_{j < D.length} pathMult D r j`! -/
theorem unfoldAt_nodes_eq_sum_pathMult (D : ProofDAG) (r : Nat) (hr : r < D.length) :
    treeNodes (unfoldAt D r) = sumFin D.length (fun j => pathMult D r j.val) := by
  induction r using Nat.strongRecOn with
  | ind k ih =>
      conv => lhs; unfold unfoldAt
      rw [List.getElem?_eq_getElem hr]
      have hstep_sum : ∀ (j : Fin D.length),
          pathMult D k j.val =
          (if j.val = k then 1 else 0) +
          (match D[k]'hr with
           | .dLeaf _ => 0
           | .dUnary _ p => if p < k then pathMult D p j.val else 0
           | .dBinary _ l r' =>
               if l < k ∧ r' < k then pathMult D l j.val + pathMult D r' j.val else 0) := by
        intro j
        conv => lhs; unfold pathMult
        rw [List.getElem?_eq_getElem hr]
        cases hstep : D[k]'hr <;> dsimp only
        · cases hjk : decide (j.val = k) with
          | true =>
              have heq := of_decide_eq_true hjk; rw [if_pos heq.symm, if_pos heq]
          | false =>
              have hne := of_decide_eq_false hjk; rw [if_neg (Ne.symm hne), if_neg hne]
        · congr 1
          cases hjk : decide (j.val = k) with
          | true =>
              have heq := of_decide_eq_true hjk; rw [if_pos heq.symm, if_pos heq]
          | false =>
              have hne := of_decide_eq_false hjk; rw [if_neg (Ne.symm hne), if_neg hne]
        · congr 1
          cases hjk : decide (j.val = k) with
          | true =>
              have heq := of_decide_eq_true hjk; rw [if_pos heq.symm, if_pos heq]
          | false =>
              have hne := of_decide_eq_false hjk; rw [if_neg (Ne.symm hne), if_neg hne]
      rw [sumFin_congr hstep_sum, sumFin_add, sumFin_ite_eq k hr (fun _ => 1)]
      cases hstep : D[k]'hr with
      | dLeaf c =>
          simp only [treeNodes, sumFin_const, Nat.mul_zero, Nat.add_zero]
      | dUnary c p =>
          dsimp only
          cases hpk_b : decide (p < k) with
          | true =>
              have hpk := of_decide_eq_true hpk_b
              rw [dif_pos hpk]
              simp only [treeNodes, if_pos hpk]
              rw [ih p hpk (by omega)]
          | false =>
              have hnot := of_decide_eq_false hpk_b
              rw [dif_neg hnot]
              simp only [treeNodes, if_neg hnot, sumFin_const, Nat.mul_zero, Nat.add_zero]
      | dBinary c l r' =>
          dsimp only
          cases hlr_b : decide (l < k ∧ r' < k) with
          | true =>
              have hlr := of_decide_eq_true hlr_b
              rw [dif_pos hlr]
              simp only [treeNodes, if_pos hlr]
              rw [sumFin_add, ih l hlr.1 (by omega), ih r' hlr.2 (by omega), Nat.add_assoc]
          | false =>
              have hnot := of_decide_eq_false hlr_b
              rw [dif_neg hnot]
              simp only [treeNodes, if_neg hnot, sumFin_const, Nat.mul_zero, Nat.add_zero]

/-- **Exact Reverse-Direction Path Equation (`pathMult_eq_sum_parents`)**:
    For every `u < root < D.length`,
    `pathMult D root u = ∑_{i < D.length} pathMult D root i * directRefs D i u`! -/
theorem pathMult_eq_sum_parents (D : ProofDAG) (root u : Nat) (hroot : root < D.length) (hu : u < root) :
    pathMult D root u =
    sumFin D.length (fun i => pathMult D root i.val * directRefs D i.val u) := by
  induction root using Nat.strongRecOn with
  | ind k ih =>
      -- Unfold `pathMult D k` once on BOTH sides!
      have hrhs_split : ∀ (i : Fin D.length),
          pathMult D k i.val * directRefs D i.val u =
          (if i.val = k then directRefs D i.val u else 0) +
          (match D[k]'hroot with
           | .dLeaf _ => 0
           | .dUnary _ p => if p < k then pathMult D p i.val * directRefs D i.val u else 0
           | .dBinary _ l r' =>
               if l < k ∧ r' < k then
                 pathMult D l i.val * directRefs D i.val u +
                 pathMult D r' i.val * directRefs D i.val u
               else 0) := by
        intro i
        conv => lhs; arg 1; unfold pathMult
        rw [List.getElem?_eq_getElem hroot]
        cases hstep : D[k]'hroot with
        | dLeaf _ =>
            simp only [Nat.add_zero]
            cases hik : decide (i.val = k) with
            | true =>
                have heq := of_decide_eq_true hik; rw [if_pos heq.symm, if_pos heq, Nat.one_mul]
            | false =>
                have hne := of_decide_eq_false hik; rw [if_neg (Ne.symm hne), if_neg hne, Nat.zero_mul]
        | dUnary _ p =>
            dsimp only; rw [Nat.add_mul]
            congr 1
            · cases hik : decide (i.val = k) with
              | true =>
                  have heq := of_decide_eq_true hik; rw [if_pos heq.symm, if_pos heq, Nat.one_mul]
              | false =>
                  have hne := of_decide_eq_false hik; rw [if_neg (Ne.symm hne), if_neg hne, Nat.zero_mul]
            · split
              · rfl
              · exact Nat.zero_mul _
        | dBinary _ l r' =>
            dsimp only; rw [Nat.add_mul]
            congr 1
            · cases hik : decide (i.val = k) with
              | true =>
                  have heq := of_decide_eq_true hik; rw [if_pos heq.symm, if_pos heq, Nat.one_mul]
              | false =>
                  have hne := of_decide_eq_false hik; rw [if_neg (Ne.symm hne), if_neg hne, Nat.zero_mul]
            · split
              · exact Nat.add_mul _ _ _
              · exact Nat.zero_mul _
      rw [sumFin_congr hrhs_split, sumFin_add, sumFin_ite_eq k hroot (fun i => directRefs D i.val u)]
      have hdir_zero_ge : ∀ (v : Nat), v ≤ u →
          sumFin D.length (fun i => pathMult D v i.val * directRefs D i.val u) = 0 := by
        intro v hvu
        have hall : ∀ i : Fin D.length, pathMult D v i.val * directRefs D i.val u = 0 := by
          intro i
          cases hcmp : decide (v < i.val) with
          | true =>
              rw [pathMult_eq_zero_of_lt D (of_decide_eq_true hcmp), Nat.zero_mul]
          | false =>
              have hle : i.val ≤ u := by have := of_decide_eq_false hcmp; omega
              have hd0 : directRefs D i.val u = 0 := by
                unfold directRefs
                cases hgi : D[i.val]? with
                | none => rfl
                | some st =>
                    cases st with
                    | dLeaf _ => rfl
                    | dUnary _ p =>
                        dsimp only
                        have hnot : ¬ (p < i.val ∧ p = u) := by omega
                        rw [if_neg hnot]
                    | dBinary _ l r' =>
                        dsimp only
                        split
                        · rename_i hlr
                          have h1 : l ≠ u := by omega
                          have h2 : r' ≠ u := by omega
                          rw [if_neg h1, if_neg h2]
                        · rfl
              rw [hd0, Nat.mul_zero]
        rw [sumFin_congr hall, sumFin_const, Nat.mul_zero]
      -- Now match on `D[k]` without unfolding `directRefs` inside `sumFin`!
      conv => lhs; unfold pathMult
      have hne : k ≠ u := by omega
      rw [if_neg hne, Nat.zero_add, List.getElem?_eq_getElem hroot]
      cases hstep : D[k]'hroot with
      | dLeaf c =>
          have hdk : directRefs D k u = 0 := by
            unfold directRefs; rw [List.getElem?_eq_getElem hroot, hstep]
          rw [hdk]
          simp only [sumFin_const, Nat.mul_zero, Nat.add_zero]
      | dUnary c p =>
          have hdk : directRefs D k u = if p < k ∧ p = u then 1 else 0 := by
            unfold directRefs; rw [List.getElem?_eq_getElem hroot, hstep]
          rw [hdk]
          dsimp only
          split
          · rename_i hpk
            cases hpu : decide (p = u) with
            | true =>
                have heq : p = u := of_decide_eq_true hpu
                subst heq
                rw [if_pos ⟨hpk, rfl⟩, pathMult_self, hdir_zero_ge p (Nat.le_refl p), Nat.add_zero]
            | false =>
                have hne_pu : p ≠ u := of_decide_eq_false hpu
                rw [if_neg (fun h => hne_pu h.2), Nat.zero_add]
                cases hlt : decide (u < p) with
                | true =>
                    exact ih p hpk (by omega) (of_decide_eq_true hlt)
                | false =>
                    have hple : p < u := by have := of_decide_eq_false hlt; omega
                    rw [pathMult_eq_zero_of_lt D hple, hdir_zero_ge p (by omega)]
          · rename_i hnot
            rw [if_neg (fun h => hnot h.1), sumFin_const, Nat.mul_zero]
      | dBinary c l r' =>
          have hdk : directRefs D k u =
              if l < k ∧ r' < k then (if l = u then 1 else 0) + (if r' = u then 1 else 0) else 0 := by
            unfold directRefs; rw [List.getElem?_eq_getElem hroot, hstep]
          rw [hdk]
          dsimp only
          split
          · rename_i hlr
            rw [sumFin_add]
            have hL : pathMult D l u = (if l = u then 1 else 0) +
                sumFin D.length (fun i => pathMult D l i.val * directRefs D i.val u) := by
              cases hlu : decide (l = u) with
              | true =>
                  have heq := of_decide_eq_true hlu; subst heq
                  rw [if_pos rfl, pathMult_self, hdir_zero_ge l (Nat.le_refl l), Nat.add_zero]
              | false =>
                  have hne_lu := of_decide_eq_false hlu
                  rw [if_neg hne_lu, Nat.zero_add]
                  cases hlt : decide (u < l) with
                  | true => exact ih l hlr.1 (by omega) (of_decide_eq_true hlt)
                  | false =>
                      have hlle : l < u := by have := of_decide_eq_false hlt; omega
                      rw [pathMult_eq_zero_of_lt D hlle, hdir_zero_ge l (by omega)]
            have hR : pathMult D r' u = (if r' = u then 1 else 0) +
                sumFin D.length (fun i => pathMult D r' i.val * directRefs D i.val u) := by
              cases hru : decide (r' = u) with
              | true =>
                  have heq := of_decide_eq_true hru; subst heq
                  rw [if_pos rfl, pathMult_self, hdir_zero_ge r' (Nat.le_refl r'), Nat.add_zero]
              | false =>
                  have hne_ru := of_decide_eq_false hru
                  rw [if_neg hne_ru, Nat.zero_add]
                  cases hlt : decide (u < r') with
                  | true => exact ih r' hlr.2 (by omega) (of_decide_eq_true hlt)
                  | false =>
                      have hrle : r' < u := by have := of_decide_eq_false hlt; omega
                      rw [pathMult_eq_zero_of_lt D hrle, hdir_zero_ge r' (by omega)]
            rw [hL, hR]
            exact Nat.add_add_add_comm _ _ _ _
          · rename_i hnot
            simp only [sumFin_const, Nat.mul_zero, Nat.add_zero]

/-- Count of shared/reused nodes (`2 ≤ refCount D v`) in `(u, root]`, i.e., `u < v ≤ root`. -/
def reuseNodesAbove (D : ProofDAG) (u : Nat) : Nat :=
  sumFin D.length (fun v => if u < v.val ∧ 2 ≤ refCount D v.val then 1 else 0)

/-- Count of all shared/reused nodes (`2 ≤ refCount D v`) in `D`. -/
def totalReuseNodes (D : ProofDAG) : Nat :=
  sumFin D.length (fun v => if 2 ≤ refCount D v.val then 1 else 0)

/-- **Top-Down Bounded-Reuse Multiplicity Theorem (`pathMult_le_pow2_reuse`)**:
    If every node in `D` has `refCount D v ≤ 2`, then EVERY node `u < D.length` has
    `pathMult D root u ≤ 2 ^ totalReuseNodes D`! -/
theorem pathMult_le_pow2_reuse (D : ProofDAG) (root : Nat) (hroot : root < D.length)
    (hfan : ∀ v : Nat, refCount D v ≤ 2) :
    ∀ u : Nat, u < D.length → pathMult D root u ≤ 2 ^ totalReuseNodes D := by
  -- Prove stronger downward induction over `d = root - u`:
  -- `pathMult D root u ≤ 2 ^ count{v : Fin D.length | u ≤ v.val ∧ 2 ≤ refCount D v.val}`!
  let cntFrom : Nat → Nat := fun a =>
    sumFin D.length (fun v => if a ≤ v.val ∧ 2 ≤ refCount D v.val then 1 else 0)
  have hcnt_le : ∀ a : Nat, cntFrom a ≤ totalReuseNodes D := by
    intro a
    unfold totalReuseNodes
    apply sumFin_le_sumFin
    intro v
    cases hv : decide (a ≤ v.val ∧ 2 ≤ refCount D v.val) with
    | true =>
        have hv' := of_decide_eq_true hv
        rw [if_pos hv', if_pos hv'.2]
        exact Nat.le_refl 1
    | false =>
        rw [if_neg (of_decide_eq_false hv)]
        exact Nat.zero_le _
  have hcnt_step : ∀ u : Nat, u < D.length →
      cntFrom u = (if 2 ≤ refCount D u then 1 else 0) + cntFrom (u + 1) := by
    intro u hu
    have hpt : ∀ v : Fin D.length,
        (if u ≤ v.val ∧ 2 ≤ refCount D v.val then 1 else 0) =
        (if v.val = u then (if 2 ≤ refCount D u then 1 else 0) else 0) +
        (if u + 1 ≤ v.val ∧ 2 ≤ refCount D v.val then 1 else 0) := by
      intro v
      cases hvu : decide (v.val = u) with
      | true =>
          have heq := of_decide_eq_true hvu
          subst heq
          have hnot_succ : ¬ (v.val + 1 ≤ v.val ∧ 2 ≤ refCount D v.val) :=
            fun h => Nat.not_succ_le_self v.val h.1
          rw [if_pos rfl, if_neg hnot_succ, Nat.add_zero]
          cases h2 : decide (2 ≤ refCount D v.val) with
          | true =>
              have h2' := of_decide_eq_true h2
              rw [if_pos ⟨Nat.le_refl _, h2'⟩, if_pos h2']
          | false =>
              have h2' := of_decide_eq_false h2
              rw [if_neg (fun h => h2' h.2), if_neg h2']
      | false =>
          have hne := of_decide_eq_false hvu
          rw [if_neg hne, Nat.zero_add]
          cases hlt : decide (u + 1 ≤ v.val ∧ 2 ≤ refCount D v.val) with
          | true =>
              have h' := of_decide_eq_true hlt
              rw [if_pos ⟨by omega, h'.2⟩, if_pos h']
          | false =>
              have h' := of_decide_eq_false hlt
              rw [if_neg (fun h => h' ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h.1 (Ne.symm hne)), h.2⟩), if_neg h']
    dsimp only [cntFrom]
    rw [sumFin_congr hpt, sumFin_add, sumFin_ite_eq u hu (fun _ => if 2 ≤ refCount D u then 1 else 0)]
  have hmain : ∀ (d : Nat) (u : Nat), u ≤ root → root - u ≤ d →
      pathMult D root u ≤ 2 ^ cntFrom u := by
    intro d
    induction d with
    | zero =>
        intro u hur hdiff
        have heq : u = root := by omega
        subst heq
        rw [pathMult_self]
        exact Nat.pow_pos (by decide)
    | succ k ih =>
        intro u hur hdiff
        cases heq : decide (u = root) with
        | true =>
            have h1 := of_decide_eq_true heq; subst h1
            rw [pathMult_self]
            exact Nat.pow_pos (by decide)
        | false =>
            have hlt : u < root := by have := of_decide_eq_false heq; omega
            have hpar := pathMult_eq_sum_parents D root u hroot hlt
            have hbound : sumFin D.length (fun i => pathMult D root i.val * directRefs D i.val u) ≤
                2 ^ cntFrom (u + 1) * refCount D u := by
              unfold refCount
              rw [← sumFin_mul_left]
              apply sumFin_le_sumFin
              intro i
              cases hdu : decide (directRefs D i.val u = 0) with
              | true =>
                  rw [of_decide_eq_true hdu, Nat.mul_zero, Nat.mul_zero]
                  exact Nat.le_refl 0
              | false =>
                  have hdir_pos : 0 < directRefs D i.val u := by
                    have := of_decide_eq_false hdu; omega
                  have hui : u < i.val := by
                    unfold directRefs at hdir_pos
                    cases hgi : D[i.val]? with
                    | none => rw [hgi] at hdir_pos; simp at hdir_pos
                    | some st =>
                        rw [hgi] at hdir_pos
                        cases st with
                        | dLeaf _ => simp at hdir_pos
                        | dUnary _ p =>
                            dsimp only at hdir_pos
                            cases hpu : decide (p < i.val ∧ p = u) with
                            | true =>
                                have hp := of_decide_eq_true hpu; omega
                            | false =>
                                rw [if_neg (of_decide_eq_false hpu)] at hdir_pos; omega
                        | dBinary _ l r' =>
                            dsimp only at hdir_pos
                            cases hlr_b : decide (l < i.val ∧ r' < i.val) with
                            | true =>
                                have hlr := of_decide_eq_true hlr_b
                                rw [if_pos hlr] at hdir_pos
                                cases hlu : decide (l = u) with
                                | true => have := of_decide_eq_true hlu; omega
                                | false =>
                                    rw [if_neg (of_decide_eq_false hlu)] at hdir_pos
                                    cases hru : decide (r' = u) with
                                    | true => have := of_decide_eq_true hru; omega
                                    | false =>
                                        rw [if_neg (of_decide_eq_false hru)] at hdir_pos; omega
                            | false =>
                                rw [if_neg (of_decide_eq_false hlr_b)] at hdir_pos; omega
                  have hpi : pathMult D root i.val ≤ 2 ^ cntFrom (u + 1) := by
                    cases hir : decide (i.val ≤ root) with
                    | true =>
                        have hir' := of_decide_eq_true hir
                        have hih := ih i.val hir' (by omega)
                        have hmono : cntFrom i.val ≤ cntFrom (u + 1) := by
                          apply sumFin_le_sumFin; intro v
                          cases hv : decide (i.val ≤ v.val ∧ 2 ≤ refCount D v.val) with
                          | true =>
                              have hv' := of_decide_eq_true hv
                              rw [if_pos hv', if_pos ⟨by omega, hv'.2⟩]
                              exact Nat.le_refl 1
                          | false =>
                              rw [if_neg (of_decide_eq_false hv)]
                              exact Nat.zero_le _
                        exact Nat.le_trans hih (Nat.pow_le_pow_right (by decide) hmono)
                    | false =>
                        have hgt : root < i.val := by have := of_decide_eq_false hir; omega
                        rw [pathMult_eq_zero_of_lt D hgt]
                        exact Nat.zero_le _
                  exact Nat.mul_le_mul_right (directRefs D i.val u) hpi
            rw [hpar]
            have hstep := hcnt_step u (by omega)
            rw [hstep]
            cases h2 : decide (2 ≤ refCount D u) with
            | true =>
                have h2' := of_decide_eq_true h2
                rw [if_pos h2']
                have hle2 : refCount D u ≤ 2 := hfan u
                have hpow : 2 ^ (1 + cntFrom (u + 1)) = 2 ^ cntFrom (u + 1) * 2 := by
                  have heq1 : 1 + cntFrom (u + 1) = cntFrom (u + 1) + 1 := by omega
                  rw [heq1, Nat.pow_succ]
                rw [hpow]
                exact Nat.le_trans hbound (Nat.mul_le_mul_left _ hle2)
            | false =>
                have hle1 : refCount D u ≤ 1 := by have := of_decide_eq_false h2; omega
                rw [if_neg (of_decide_eq_false h2), Nat.zero_add]
                have hmul1 : 2 ^ cntFrom (u + 1) * refCount D u ≤ 2 ^ cntFrom (u + 1) * 1 :=
                  Nat.mul_le_mul_left _ hle1
                rw [Nat.mul_one] at hmul1
                exact Nat.le_trans hbound hmul1
  intro u hu
  cases hur : decide (u ≤ root) with
  | true =>
      have hur' := of_decide_eq_true hur
      exact Nat.le_trans (hmain (root - u) u hur' (Nat.le_refl _))
        (Nat.pow_le_pow_right (by decide) (hcnt_le u))
  | false =>
      have hgt : root < u := by have := of_decide_eq_false hur; omega
      rw [pathMult_eq_zero_of_lt D hgt]
      exact Nat.zero_le _

/-- **Bounded-Reuse DAG Unfolding Theorem (`dag_bounded_reuse_bound`)**:
    If every node in `D` has `refCount D v ≤ 2` and at most `C` nodes have `2 ≤ refCount D v`,
    then `unfoldedNodes D ≤ D.length * 2 ^ C` AND `unfoldedCost D ≤ dagTotalCost D * 2 ^ C`! -/
theorem dag_bounded_reuse_bound (D : ProofDAG) (C : Nat)
    (hfan : ∀ v : Nat, refCount D v ≤ 2)
    (hreuse : totalReuseNodes D ≤ C) :
    unfoldedNodes D ≤ D.length * 2 ^ C + (if D.length = 0 then 1 else 0) ∧
    unfoldedCost D ≤ dagTotalCost D * 2 ^ C := by
  cases hlen : D.length with
  | zero =>
      unfold unfoldedNodes unfoldedCost unfoldTree
      rw [hlen]
      simp [treeNodes, treeCost]
  | succ m =>
      have hroot : m < D.length := by rw [hlen]; exact Nat.lt_succ_self m
      have hpow : 2 ^ totalReuseNodes D ≤ 2 ^ C := Nat.pow_le_pow_right (by decide) hreuse
      have hmult : ∀ j : Fin D.length, pathMult D m j.val ≤ 2 ^ C :=
        fun j => Nat.le_trans (pathMult_le_pow2_reuse D m hroot hfan j.val j.isLt) hpow
      unfold unfoldedNodes unfoldedCost unfoldTree
      rw [hlen]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_zero]
      constructor
      · rw [unfoldAt_nodes_eq_sum_pathMult D m hroot]
        have hle := sumFin_le_sumFin hmult
        rw [sumFin_const] at hle
        rw [← hlen]
        exact hle
      · rw [unfoldAt_cost_eq_sum_pathMult D m hroot]
        unfold dagTotalCost
        rw [← sumFin_mul_right]
        apply sumFin_le_sumFin
        intro j
        rw [Nat.mul_comm (stepCost _)]
        exact Nat.mul_le_mul_right _ (hmult j)

/-- **Single-Use / Tree-Like DAG Zero-Blowup Theorem (`dag_single_use_no_blowup`)**:
    If every node in a nonempty `ProofDAG` is referenced at most once (`∀ v, refCount D v ≤ 1`),
    then `unfoldedNodes D ≤ D.length` AND `unfoldedCost D ≤ dagTotalCost D` (ZERO exponential blowup)! -/
theorem dag_single_use_no_blowup (D : ProofDAG) (hne : 0 < D.length)
    (hsingle : ∀ v : Nat, refCount D v ≤ 1) :
    unfoldedNodes D ≤ D.length ∧ unfoldedCost D ≤ dagTotalCost D := by
  have hreuse0 : totalReuseNodes D = 0 := by
    unfold totalReuseNodes
    have hall : ∀ v : Fin D.length, (if 2 ≤ refCount D v.val then 1 else 0) = 0 := by
      intro v
      have h1 := hsingle v.val
      rw [if_neg (by omega)]
    rw [sumFin_congr hall, sumFin_const, Nat.mul_zero]
  have h := dag_bounded_reuse_bound D 0 (fun v => Nat.le_trans (hsingle v) (by decide)) (by omega)
  have hlen0 : D.length ≠ 0 := by omega
  simp only [Nat.pow_zero, Nat.mul_one, hlen0, ↓reduceIte, Nat.add_zero] at h
  exact h

/-- Linear chain DAG `linearChainDAG costs` (step `0`: `dLeaf c_0`, step `k+1`: `dUnary c_{k+1} k`). -/
def linearChainDAG : List Nat → ProofDAG
  | []      => []
  | [c]     => [.dLeaf c]
  | c :: cs =>
      -- Build in order: prepend leaf/unary via helper so last element is the root
      linearChainDAG cs ++ [.dUnary c (cs.length - 1)]

/-- **Exact Linear-Chain Cost Equality (`dag_linear_chain_no_blowup`)**:
    For every nonempty linear chain DAG, `unfoldedCost` equals the EXACT sum of step costs! -/
theorem dag_linear_chain_no_blowup (cs : List Nat) (hne : cs ≠ []) :
    unfoldedCost (linearChainDAG cs) = cs.sum ∧
    unfoldedNodes (linearChainDAG cs) = cs.length := by
  have hlen : ∀ (xs : List Nat), (linearChainDAG xs).length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys =>
            simp [linearChainDAG, ih]
  have hcost_nodes : ∀ (xs : List Nat), xs ≠ [] →
      treeCost (unfoldAt (linearChainDAG xs) (xs.length - 1)) = xs.sum ∧
      treeNodes (unfoldAt (linearChainDAG xs) (xs.length - 1)) = xs.length := by
    intro xs
    induction xs with
    | nil => intro h; exact False.elim (h rfl)
    | cons x xs ih =>
        intro _
        cases xs with
        | nil =>
            simp only [linearChainDAG, List.length_singleton, Nat.sub_self, List.sum_cons, List.sum_nil,
              Nat.add_zero]
            unfold unfoldAt
            simp [treeCost, treeNodes]
        | cons y ys =>
            have hne' : y :: ys ≠ [] := by intro h; cases h
            have hih := ih hne'
            have hlen_sub : (linearChainDAG (y :: ys)).length = (y :: ys).length := hlen (y :: ys)
            have hunf_pref : ∀ (D1 D2 : ProofDAG) (i : Nat), i < D1.length →
                unfoldAt (D1 ++ D2) i = unfoldAt D1 i := by
              intro D1 D2 i hi
              induction i using Nat.strongRecOn with
              | ind k ihk =>
                  conv => lhs; unfold unfoldAt
                  conv => rhs; unfold unfoldAt
                  rw [List.getElem?_append_left hi]
                  cases hget : D1[k]? with
                  | none => rfl
                  | some st =>
                      cases st with
                      | dLeaf _ => rfl
                      | dUnary c p =>
                          dsimp only; split
                          · rename_i hpk; rw [ihk p hpk (by omega)]
                          · rfl
                      | dBinary c l r =>
                          dsimp only; split
                          · rename_i hlr; rw [ihk l hlr.1 (by omega), ihk r hlr.2 (by omega)]
                          · rfl
            let idx := (x :: y :: ys).length - 1
            have hidx : idx = (y :: ys).length := rfl
            have hget_last : (linearChainDAG (x :: y :: ys))[idx]? =
                some (.dUnary x ((y :: ys).length - 1)) := by
              simp only [linearChainDAG, hidx]
              have hge : (linearChainDAG (y :: ys)).length ≤ (y :: ys).length := by rw [hlen_sub]; exact Nat.le_refl _
              rw [List.getElem?_append_right hge, hlen_sub, Nat.sub_self]
              rfl
            have hstep_unf : unfoldAt (linearChainDAG (x :: y :: ys)) idx =
                .unary x (unfoldAt (linearChainDAG (y :: ys)) ((y :: ys).length - 1)) := by
              conv => lhs; unfold unfoldAt
              rw [hget_last]
              have hlt : (y :: ys).length - 1 < idx := by rw [hidx]; simp
              simp only [hlt, ↓reduceDIte]
              congr 1
              simp only [linearChainDAG]
              exact hunf_pref (linearChainDAG (y :: ys)) [.dUnary x ((y :: ys).length - 1)]
                ((y :: ys).length - 1) (by rw [hlen_sub]; simp)
            change treeCost (unfoldAt (linearChainDAG (x :: y :: ys)) idx) = (x :: y :: ys).sum ∧
              treeNodes (unfoldAt (linearChainDAG (x :: y :: ys)) idx) = (x :: y :: ys).length
            rw [hstep_unf]
            simp only [treeCost, treeNodes]
            rw [hih.1, hih.2]
            simp only [List.sum_cons, List.length_cons]
            exact ⟨trivial, Nat.add_comm _ _⟩
  unfold unfoldedCost unfoldedNodes unfoldTree
  rw [hlen cs]
  have hne0 : cs.length ≠ 0 := by cases cs with | nil => exact False.elim (hne rfl) | cons _ _ => simp
  simp only [hne0, ↓reduceIte]
  exact hcost_nodes cs hne

/-! ## Section 3: Cut-Chain Composition & Balanced Binary Cut Trees (`Theorem 1.5` / `1.6`) -/

def sumCosts : List PTree → Nat
  | []      => 0
  | t :: ts => treeCost t + sumCosts ts

def sumNodes : List PTree → Nat
  | []      => 0
  | t :: ts => treeNodes t + sumNodes ts

def maxDepth : List PTree → Nat
  | []      => 0
  | t :: ts => max (treeDepth t) (maxDepth ts)

theorem sumCosts_append (l r : List PTree) : sumCosts (l ++ r) = sumCosts l + sumCosts r := by
  induction l with
  | nil => simp [sumCosts]
  | cons t ts ih => simp [sumCosts, ih]; omega

theorem sumNodes_append (l r : List PTree) : sumNodes (l ++ r) = sumNodes l + sumNodes r := by
  induction l with
  | nil => simp [sumNodes]
  | cons t ts ih => simp [sumNodes, ih]; omega

theorem maxDepth_append (l r : List PTree) : maxDepth (l ++ r) = max (maxDepth l) (maxDepth r) := by
  induction l with
  | nil => simp [maxDepth]
  | cons t ts ih => simp [maxDepth, ih, Nat.max_assoc]

/-- Right-nested linear cut chain combining `ts` with binary cut cost `cutCost`. -/
def chainCuts (cutCost : Nat) : List PTree → PTree
  | []      => .leaf 0
  | [t]     => t
  | t :: ts => .binary cutCost t (chainCuts cutCost ts)

/-- **Exact Linear Cut-Chain Cost Theorem (`chainCuts_cost_linear`)**:
    For every nonempty list `ts`, `treeCost (chainCuts cutCost ts) = sumCosts ts + cutCost * (ts.length - 1)`. -/
theorem chainCuts_cost_linear (cutCost : Nat) (ts : List PTree) (hne : ts ≠ []) :
    treeCost (chainCuts cutCost ts) = sumCosts ts + cutCost * (ts.length - 1) := by
  induction ts with
  | nil => exact False.elim (hne rfl)
  | cons t rest ih =>
      cases rest with
      | nil =>
          simp [chainCuts, sumCosts]
      | cons t2 rest2 =>
          have hih := ih (by intro h; cases h)
          simp only [chainCuts, treeCost, sumCosts, hih, List.length_cons]
          have hsub : (rest2.length + 1 + 1) - 1 = (rest2.length + 1 - 1) + 1 := by omega
          rw [hsub, Nat.mul_add, Nat.mul_one]
          omega

theorem chainCuts_nodes_linear (cutCost : Nat) (ts : List PTree) (hne : ts ≠ []) :
    treeNodes (chainCuts cutCost ts) = sumNodes ts + (ts.length - 1) := by
  induction ts with
  | nil => exact False.elim (hne rfl)
  | cons t rest ih =>
      cases rest with
      | nil => simp [chainCuts, sumNodes]
      | cons t2 rest2 =>
          have hih := ih (by intro h; cases h)
          simp only [chainCuts, treeNodes, sumNodes, hih, List.length_cons]
          omega

/-- Exact binary ceiling logarithm `⌈log₂ n⌉` (well-founded on `n`). -/
def log2Ceil (n : Nat) : Nat :=
  if n ≤ 1 then 0 else 1 + log2Ceil ((n + 1) / 2)
termination_by n
decreasing_by omega

theorem log2Ceil_zero : log2Ceil 0 = 0 := by unfold log2Ceil; rfl
theorem log2Ceil_one  : log2Ceil 1 = 0 := by unfold log2Ceil; rfl

theorem log2Ceil_ge_two {n : Nat} (hn : 2 ≤ n) :
    log2Ceil n = 1 + log2Ceil ((n + 1) / 2) := by
  conv => lhs; unfold log2Ceil
  have hnot : ¬ (n ≤ 1) := by omega
  rw [if_neg hnot]

theorem log2Ceil_mono {a b : Nat} (hab : a ≤ b) : log2Ceil a ≤ log2Ceil b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind n ih =>
      cases ha : decide (a ≤ 1) with
      | true =>
          have ha1 := of_decide_eq_true ha
          have hz : log2Ceil a = 0 := by unfold log2Ceil; rw [if_pos ha1]
          rw [hz]; exact Nat.zero_le _
      | false =>
          have ha2 : 2 ≤ a := by have := of_decide_eq_false ha; omega
          have hn2 : 2 ≤ n := by omega
          rw [log2Ceil_ge_two ha2, log2Ceil_ge_two hn2]
          have hih := ih ((n + 1) / 2) (by omega) (by omega : (a + 1) / 2 ≤ (n + 1) / 2)
          omega

/-- Balanced binary cut tree splitting `ts` in half recursively (well-founded on `ts.length`). -/
def balancedCuts (cutCost : Nat) (ts : List PTree) : PTree :=
  match h : ts with
  | []  => .leaf 0
  | [t] => t
  | t1 :: t2 :: rest =>
      let mid := (t1 :: t2 :: rest).length / 2
      have h1 : ((t1 :: t2 :: rest).take mid).length < ts.length := by
        rw [h, List.length_take]; dsimp only [mid]; simp only [List.length_cons]; omega
      have h2 : ((t1 :: t2 :: rest).drop mid).length < ts.length := by
        rw [h, List.length_drop]; dsimp only [mid]; simp only [List.length_cons]; omega
      .binary cutCost
        (balancedCuts cutCost ((t1 :: t2 :: rest).take mid))
        (balancedCuts cutCost ((t1 :: t2 :: rest).drop mid))
termination_by ts.length

/-- **Exact Balanced Cut-Tree Cost Conservation (`balancedCuts_cost_eq_chainCuts`)**:
    Balanced binary cut folding has the EXACT SAME total cost as linear cut chaining (`0` duplication)! -/
theorem balancedCuts_cost_linear (cutCost : Nat) (ts : List PTree) (hne : ts ≠ []) :
    treeCost (balancedCuts cutCost ts) = sumCosts ts + cutCost * (ts.length - 1) := by
  suffices ∀ (n : Nat) (xs : List PTree), xs.length ≤ n → xs ≠ [] →
      treeCost (balancedCuts cutCost xs) = sumCosts xs + cutCost * (xs.length - 1) from
    this ts.length ts (Nat.le_refl _) hne
  intro n
  induction n with
  | zero =>
      intro xs hlen hne'
      cases xs with
      | nil => exact False.elim (hne' rfl)
      | cons _ _ => simp at hlen
  | succ k ih =>
      intro xs hlen hne'
      cases xs with
      | nil => exact False.elim (hne' rfl)
      | cons t1 rest1 =>
          cases rest1 with
          | nil =>
              unfold balancedCuts
              simp [sumCosts]
          | cons t2 rest2 =>
              let full := t1 :: t2 :: rest2
              let mid := full.length / 2
              have hlt1 : (full.take mid).length ≤ k := by
                rw [List.length_take]; dsimp only [mid, full]; simp only [List.length_cons] at hlen ⊢; omega
              have hlt2 : (full.drop mid).length ≤ k := by
                rw [List.length_drop]; dsimp only [mid, full]; simp only [List.length_cons] at hlen ⊢; omega
              have hne1 : full.take mid ≠ [] := by
                intro heq
                have := congrArg List.length heq
                rw [List.length_take] at this
                dsimp only [mid, full] at this
                simp only [List.length_cons, List.length_nil] at this
                omega
              have hne2 : full.drop mid ≠ [] := by
                intro heq
                have := congrArg List.length heq
                rw [List.length_drop] at this
                dsimp only [mid, full] at this
                simp only [List.length_cons, List.length_nil] at this
                omega
              have hrec : balancedCuts cutCost full =
                  .binary cutCost (balancedCuts cutCost (full.take mid)) (balancedCuts cutCost (full.drop mid)) := by
                conv => lhs; unfold balancedCuts
              change treeCost (balancedCuts cutCost full) = sumCosts full + cutCost * (full.length - 1)
              rw [hrec, treeCost]
              rw [ih (full.take mid) hlt1 hne1, ih (full.drop mid) hlt2 hne2]
              have hsplit : full.take mid ++ full.drop mid = full := List.take_append_drop mid full
              have hsc : sumCosts (full.take mid) + sumCosts (full.drop mid) = sumCosts full := by
                rw [← sumCosts_append, hsplit]
              have hlen1 : 1 ≤ (full.take mid).length := by
                rw [List.length_take]; dsimp only [mid, full]; simp only [List.length_cons]; omega
              have hlen2 : 1 ≤ (full.drop mid).length := by
                rw [List.length_drop]; dsimp only [mid, full]; simp only [List.length_cons]; omega
              have hlen_sum : (full.take mid).length + (full.drop mid).length = full.length := by
                rw [← List.length_append, hsplit]
              have hcut_sum : cutCost + cutCost * ((full.take mid).length - 1) +
                  cutCost * ((full.drop mid).length - 1) = cutCost * (full.length - 1) := by
                have hnat : 1 + ((full.take mid).length - 1) + ((full.drop mid).length - 1) = full.length - 1 := by omega
                rw [← hnat, Nat.mul_add, Nat.mul_add, Nat.mul_one]
              omega

theorem balancedCuts_cost_eq_chainCuts (cutCost : Nat) (ts : List PTree) :
    treeCost (balancedCuts cutCost ts) = treeCost (chainCuts cutCost ts) := by
  cases ts with
  | nil => unfold balancedCuts chainCuts; rfl
  | cons t rest =>
      rw [balancedCuts_cost_linear cutCost (t :: rest) (by intro h; cases h),
          chainCuts_cost_linear cutCost (t :: rest) (by intro h; cases h)]

/-- **Logarithmic Depth Bound for Balanced Cut Trees (`balancedCuts_depth_logarithmic`)**:
    `treeDepth (balancedCuts cutCost ts) ≤ maxDepth ts + log2Ceil ts.length`! -/
theorem balancedCuts_depth_logarithmic (cutCost : Nat) (ts : List PTree) :
    treeDepth (balancedCuts cutCost ts) ≤ maxDepth ts + log2Ceil ts.length := by
  suffices ∀ (n : Nat) (xs : List PTree), xs.length ≤ n →
      treeDepth (balancedCuts cutCost xs) ≤ maxDepth xs + log2Ceil xs.length from
    this ts.length ts (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro xs hlen
      cases xs with
      | nil => simp [balancedCuts, treeDepth, maxDepth, log2Ceil_zero]
      | cons _ _ => simp at hlen
  | succ k ih =>
      intro xs hlen
      cases xs with
      | nil => simp [balancedCuts, treeDepth, maxDepth, log2Ceil_zero]
      | cons t1 rest1 =>
          cases rest1 with
          | nil =>
              unfold balancedCuts
              simp [maxDepth, log2Ceil_one]
          | cons t2 rest2 =>
              let full := t1 :: t2 :: rest2
              let mid := full.length / 2
              have hlen_ge2 : 2 ≤ full.length := by simp [full]
              have hlt1 : (full.take mid).length ≤ k := by
                rw [List.length_take]; dsimp only [mid, full]; simp only [List.length_cons] at hlen ⊢; omega
              have hlt2 : (full.drop mid).length ≤ k := by
                rw [List.length_drop]; dsimp only [mid, full]; simp only [List.length_cons] at hlen ⊢; omega
              have hrec : balancedCuts cutCost full =
                  .binary cutCost (balancedCuts cutCost (full.take mid)) (balancedCuts cutCost (full.drop mid)) := by
                conv => lhs; unfold balancedCuts
              change treeDepth (balancedCuts cutCost full) ≤ maxDepth full + log2Ceil full.length
              rw [hrec, treeDepth, log2Ceil_ge_two hlen_ge2]
              have ih1 := ih (full.take mid) hlt1
              have ih2 := ih (full.drop mid) hlt2
              have hsplit : full.take mid ++ full.drop mid = full := List.take_append_drop mid full
              have hmd : max (maxDepth (full.take mid)) (maxDepth (full.drop mid)) = maxDepth full := by
                rw [← maxDepth_append, hsplit]
              have hmd1 : maxDepth (full.take mid) ≤ maxDepth full := by
                rw [← hmd]; exact Nat.le_max_left _ _
              have hmd2 : maxDepth (full.drop mid) ≤ maxDepth full := by
                rw [← hmd]; exact Nat.le_max_right _ _
              have hhalf1 : (full.take mid).length ≤ (full.length + 1) / 2 := by
                rw [List.length_take]; dsimp only [mid]; omega
              have hhalf2 : (full.drop mid).length ≤ (full.length + 1) / 2 := by
                rw [List.length_drop]; dsimp only [mid]; omega
              have hlog1 : log2Ceil (full.take mid).length ≤ log2Ceil ((full.length + 1) / 2) :=
                log2Ceil_mono hhalf1
              have hlog2 : log2Ceil (full.drop mid).length ≤ log2Ceil ((full.length + 1) / 2) :=
                log2Ceil_mono hhalf2
              have hmax_le : max (treeDepth (balancedCuts cutCost (full.take mid)))
                  (treeDepth (balancedCuts cutCost (full.drop mid))) ≤
                  maxDepth full + log2Ceil ((full.length + 1) / 2) := by
                cases hcmp : decide (treeDepth (balancedCuts cutCost (full.take mid)) ≤
                    treeDepth (balancedCuts cutCost (full.drop mid))) with
                | true =>
                    rw [Nat.max_eq_right (of_decide_eq_true hcmp)]; omega
                | false =>
                    have hle : treeDepth (balancedCuts cutCost (full.drop mid)) ≤
                        treeDepth (balancedCuts cutCost (full.take mid)) := by
                      have := of_decide_eq_false hcmp; omega
                    rw [Nat.max_eq_left hle]; omega
              omega

/-! ## Section 4: Unary-Width vs. Structural-AST Cost Scaling (`F-COST-01` `binderDed`) -/

/-- Abstract proof-step metadata recording AST size, maximum variable index, and unary ASCII length. -/
structure StepMeta where
  astSize  : Nat
  maxVarId : Nat
  unaryLen : Nat
  deriving DecidableEq, Repr

/-- Per-step unary-encoding bound: each AST node contributes at most `maxVarId + 2` chars. -/
def UnaryStepBound (m : StepMeta) : Prop :=
  m.unaryLen ≤ (m.maxVarId + 2) * m.astSize

/-- Total unary proof length over a list of proof steps. -/
def unaryProofLen : List StepMeta → Nat
  | []      => 0
  | m :: ms => m.unaryLen + unaryProofLen ms

/-- **Exact Unary-Width Scaling Bound (`unary_cost_bounded_by_var_and_ast`)**:
    If a proof has `≤ N` steps, each of AST size `≤ A` and variable IDs `≤ V`, then its total
    unary-encoded symbol length is `≤ N * (V + 2) * A`! -/
theorem unary_cost_bounded_by_var_and_ast (steps : List StepMeta) (N V A : Nat)
    (hlen : steps.length ≤ N)
    (hast : ∀ m ∈ steps, m.astSize ≤ A)
    (hvar : ∀ m ∈ steps, m.maxVarId ≤ V)
    (hbnd : ∀ m ∈ steps, UnaryStepBound m) :
    unaryProofLen steps ≤ N * ((V + 2) * A) := by
  have hstep_sum : unaryProofLen steps ≤ steps.length * ((V + 2) * A) := by
    induction steps with
    | nil => simp [unaryProofLen]
    | cons m ms ih =>
        simp only [unaryProofLen, List.length_cons]
        rw [Nat.succ_mul ms.length ((V + 2) * A)]
        have hm_ast : m.astSize ≤ A := hast m (List.Mem.head ms)
        have hm_var : m.maxVarId ≤ V := hvar m (List.Mem.head ms)
        have hm_bnd : m.unaryLen ≤ (m.maxVarId + 2) * m.astSize := hbnd m (List.Mem.head ms)
        have hm_le : m.unaryLen ≤ (V + 2) * A :=
          Nat.le_trans hm_bnd (Nat.mul_le_mul (by omega) hm_ast)
        have hih := ih
          (Nat.le_trans (Nat.le_succ _) hlen)
          (fun x hx => hast x (List.Mem.tail m hx))
          (fun x hx => hvar x (List.Mem.tail m hx))
          (fun x hx => hbnd x (List.Mem.tail m hx))
        have hsum : m.unaryLen + unaryProofLen ms ≤ (V + 2) * A + ms.length * ((V + 2) * A) :=
          Nat.add_le_add hm_le hih
        rw [Nat.add_comm ((V + 2) * A) (ms.length * ((V + 2) * A))] at hsum
        exact hsum
  exact Nat.le_trans hstep_sum (Nat.mul_le_mul_right ((V + 2) * A) hlen)

/-- **Alpha-Renormalization Unary Cap (`alpha_renormalization_caps_unary_cost`)**:
    If alpha-renormalization maps every step to a step with variable IDs `≤ V_cap` while
    preserving `astSize ≤ A`, total unary length is capped at `steps.length * (V_cap + 2) * A`
    independently of the original variable IDs! -/
theorem alpha_renormalization_caps_unary_cost (renorm : StepMeta → StepMeta)
    (steps : List StepMeta) (V_cap A : Nat)
    (hast : ∀ m ∈ steps, (renorm m).astSize ≤ A)
    (hvar : ∀ m ∈ steps, (renorm m).maxVarId ≤ V_cap)
    (hbnd : ∀ m ∈ steps, UnaryStepBound (renorm m)) :
    unaryProofLen (steps.map renorm) ≤ steps.length * ((V_cap + 2) * A) := by
  apply unary_cost_bounded_by_var_and_ast (steps.map renorm) steps.length V_cap A
  · simp
  · intro m hm
    rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
    exact hast x hx
  · intro m hm
    rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
    exact hvar x hx
  · intro m hm
    rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
    exact hbnd x hx

/-- **Unbounded-Binder Counterexample (`unbounded_binder_breaks_ast_only_bound`)**:
    For ANY proposed bound `B : Nat`, there exists a 2-step proof (`N = 2`) where EVERY formula
    has fixed AST size `A = 3` (e.g., `∀ v_k, v_k = v_k` followed by `v_k = v_k`) and satisfies
    `UnaryStepBound`, yet its unary length strictly exceeds `B`!
    Formally captures why AST-size + step-count alone cannot bound unary proof length without
    variable-index capping / alpha-normalization (`F-COST-01` `binderDed` mechanism). -/
theorem unbounded_binder_breaks_ast_only_bound (B : Nat) :
    ∃ steps : List StepMeta,
      steps.length = 2 ∧
      (∀ m ∈ steps, m.astSize = 3) ∧
      (∀ m ∈ steps, UnaryStepBound m) ∧
      B < unaryProofLen steps := by
  let s1 : StepMeta := ⟨3, B, 3 * (B + 2)⟩
  let s2 : StepMeta := ⟨3, B, 2 * (B + 2) + 1⟩
  refine ⟨[s1, s2], rfl, ?_, ?_, ?_⟩
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> rfl
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · unfold UnaryStepBound; dsimp only [s1]; rw [Nat.mul_comm]; exact Nat.le_refl _
    · unfold UnaryStepBound; dsimp only [s2]; omega
  · simp only [unaryProofLen, s1, s2]
    omega

end ProtocolC.SequentProofTreeCombinatorics
