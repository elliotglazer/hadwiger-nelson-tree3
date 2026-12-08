/-
  Protocol C (`CP-R2-POWER-TO-K2-BRIDGE-RW`):
  Kernel-Certified Persistent-Prefix 33-Rule Target-Calculus Bridge & Budget Closure
  for the `bc11c4cf` `63,358`-Row `power -> K2` Native Deduction
  ==================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`,
  ZERO `native_decide`, ZERO custom axioms, ZERO hardcoded local paths).

  Overview:
    1. Persistent-Prefix `PTree` & Chunked Composition Engine (`prefixTree`,
       `prefixTree_set_eq`, `prefixTree_get_eq`, `analyzeDedAux_advance_prefix`,
       `analyzeDedAux_last_prefix`, `analyzeDedAux_chunk_compose`, `analyzeDed_of_prefix_all`).
    2. Complete `O(1)` Shadow-Freedom Propagation Algebra (`cleanForm`, `cleanForm_eq`,
       `cleanForm_mem`, `cleanForm_not/and/or/imp`, `cleanForm_substN`, `cleanForm_specN`,
       `cleanForm_substS`, `cleanForm_specS`, `cleanForm_allN_of_not_boundN`,
       `cleanForm_exN_of_not_boundN`, `cleanForm_allS_of_not_boundS`,
       `cleanForm_exS_of_not_boundS`, `cleanForm_em`, `cleanForm_pa*`) — eliminating raw
       `noShadowingNNF` AST traversal on `96.76%` (`61,306 / 63,358`) of rows in `O(1)` and
       `98.88%` (`62,649 / 63,358`) without `nnf` allocation.
    3. Exact Memoized Width Algebra (`vrW`, `vrFW`, `vrNnfNeg`, `vrNnfPos`) and
       `substTerm` / `substN` / `substS` DAG Short-Circuit Theorems.
    4. Complete `33 / 33`-Rule `O(1)` `checkStep` + `analyzeStep` Rule Library covering 100%
       of the rules in `tree3-gram-k2-power-native.json.gz` (all `63,358` rows, `0` BI leaves).
    5. Generic Modular `power -> K2` Certified `CertRW` / `RWProof` Compiler & Closed-Form
       Budget Bridge Theorems (`compilePowerToK2_certified`, `compilePowerToK2_from_prefix_certified`,
       `splicePowerToK2_certified`, `phase16ModularPortfolio_lt_pow164`,
       `compileSingleWireN2_certified`) proving `< 2^161`, `< 2^164`, `< 2^174`, and
       `< tower 5 < tower 1000`.
    6. Live pure-kernel verification on the exact `bc11c4cf` `power` antecedent (`f75509`,
       `308` shared AST nodes, `asciiLen = 718,359`, `isClosed = true`, `cleanForm = true`)
       and a verbatim `43`-line, `18`-rule closed sub-derivation (`L24594`, `f71564`)
       extracted from `tree3-gram-k2-power-native.json.gz`, plus a live `rwCutMP` splice test.
-/

import ProtocolC.TargetCalculus
import ProtocolC.VerifiedReplay
import ProtocolC.NatDedToRWCompiler
import ProtocolC.ReceiptComposition
import ProtocolC.CheckDedNoShadowBridge
import ProtocolC.CertifiedShardCompilation

namespace ProtocolC.CompiledR2PowerToK2BridgeRW

open ProtocolC.TargetCalculus
open ProtocolC.VerifiedReplay
open ProtocolC.NatDedToRWCompiler
open ProtocolC.ReceiptComposition
open ProtocolC.CheckDedNoShadowBridge
open ProtocolC.CertifiedShardCompilation

/-! ## Section 1. Persistent-Prefix `PTree` & Chunked `analyzeDedAux` Composition Engine -/

/-- The initial prefix of a static `PTree` containing exactly indices `0, 1, ..., n - 1`. -/
def prefixTree {α : Type} (t : PTree α) (n : Nat) : PTree α :=
  match t, n with
  | _, 0 => .empty
  | .empty, _ + 1 => .empty
  | .node a l r, k + 1 => .node a (prefixTree l ((k + 1) / 2)) (prefixTree r (k / 2))

theorem prefixTree_zero {α : Type} (t : PTree α) : prefixTree t 0 = .empty := by
  cases t <;> rfl

theorem prefixTree_setAux_eq {α : Type} (fuel : Nat) (t : PTree α) (n : Nat) (v : α)
    (hcap : n < PTree.cap fuel) (hget : t.getAux fuel n = some v) :
    (prefixTree t n).setAux fuel n v = prefixTree t (n + 1) := by
  induction fuel generalizing t n with
  | zero =>
    have hn : n = 0 := by simp only [PTree.cap] at hcap; omega
    subst hn
    cases t with
    | empty => simp [PTree.getAux] at hget
    | node x l r =>
      simpa [prefixTree, PTree.setAux, PTree.getAux] using hget.symm
  | succ f ih =>
    cases t with
    | empty => simp [PTree.getAux] at hget
    | node x l r =>
      cases n with
      | zero =>
        simp only [PTree.getAux, beq_self_eq_true, ↓reduceIte] at hget
        simp [prefixTree, PTree.setAux, hget]
      | succ k =>
        simp only [PTree.cap] at hcap
        by_cases hodd : (k + 1) % 2 = 1
        · have hgetl : l.getAux f ((k + 1) / 2) = some v := by
            simpa [PTree.getAux, hodd] using hget
          have hll := ih l ((k + 1) / 2) (by omega) hgetl
          have he1 : (k + 1 + 1) / 2 = (k + 1) / 2 + 1 := by omega
          have he2 : (k + 1) / 2 = k / 2 := by omega
          rw [he2] at hll
          simp [prefixTree, PTree.setAux, hodd, he1, he2, hll]
        · have hgetr : r.getAux f (k / 2) = some v := by
            simpa [PTree.getAux, hodd] using hget
          have hrr := ih r (k / 2) (by omega) hgetr
          have he1 : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
          have he2 : (k + 1) / 2 = k / 2 + 1 := by omega
          simp [prefixTree, PTree.setAux, hodd, he1, he2, hrr]

theorem prefixTree_set_eq {α : Type} (t : PTree α) {i : Nat} {v : α}
    (hcap : i < PTree.maxCap) (hget : t.get i = some v) :
    (prefixTree t i).set i v = prefixTree t (i + 1) :=
  prefixTree_setAux_eq PTree.depth t i v hcap (by simpa only [PTree.get, if_pos hcap] using hget)

theorem prefixTree_getAux_eq {α : Type} (fuel : Nat) (t : PTree α) (i n : Nat)
    (hi : i < n) (hcap : i < PTree.cap fuel) :
    (prefixTree t n).getAux fuel i = t.getAux fuel i := by
  induction fuel generalizing t i n with
  | zero =>
    cases n with
    | zero => omega
    | succ k => cases t <;> rfl
  | succ f ih =>
    cases n with
    | zero => omega
    | succ k =>
      cases t with
      | empty => rfl
      | node x l r =>
        cases i with
        | zero => rfl
        | succ j =>
          simp only [PTree.cap] at hcap
          by_cases hodd : (j + 1) % 2 = 1
          · have h := ih l ((j + 1) / 2) ((k + 1) / 2) (by omega) (by omega)
            simpa [prefixTree, PTree.getAux, hodd] using h
          · have h := ih r (j / 2) (k / 2) (by omega) (by omega)
            simpa [prefixTree, PTree.getAux, hodd] using h

theorem prefixTree_get_eq {α : Type} (t : PTree α) {i n : Nat} {v : α}
    (hi : i < n) (hcap : i < PTree.maxCap) (hget : t.get i = some v) :
    (prefixTree t n).get i = some v := by
  simp only [PTree.get, if_pos hcap] at hget ⊢
  exact (prefixTree_getAux_eq PTree.depth t i n hi hcap).trans hget

/-- Single-step prefix advance for `analyzeDedAux` (non-final line). -/
theorem analyzeDedAux_advance_prefix
    {fullD : PTree CheckedLine} {fullS : PTree LineStats} {i : Nat} {ns : Bool}
    {s nxt : DedStep} {tail : DedDAG} {cl : CheckedLine} {st : LineStats}
    {target : Option (CheckedLine × LineStats)}
    (hc : i < PTree.maxCap) (ha : stepArithInd s = true)
    (hd : fullD.get i = some cl) (hs : fullS.get i = some st)
    (hchk : checkStep (prefixTree fullD i) i s = some cl)
    (hana : analyzeStep (prefixTree fullD i) (prefixTree fullS i) s cl ns = st)
    (hrest : analyzeDedAux (prefixTree fullD (i + 1)) (prefixTree fullS (i + 1))
               (i + 1) st.noShadow (nxt :: tail) = target) :
    analyzeDedAux (prefixTree fullD i) (prefixTree fullS i) i ns (s :: nxt :: tail) = target := by
  rw [analyzeDedAux]
  · simp only [hc, ha, decide_true, Bool.and_self, ↓reduceIte, hchk, hana]
    rw [prefixTree_set_eq fullD hc hd, prefixTree_set_eq fullS hc hs]
    exact hrest
  · simp

/-- Final-line closure for `analyzeDedAux`. -/
theorem analyzeDedAux_last_prefix
    {fullD : PTree CheckedLine} {fullS : PTree LineStats} {i : Nat} {ns : Bool}
    {s : DedStep} {cl : CheckedLine} {st : LineStats}
    (hc : i < PTree.maxCap) (ha : stepArithInd s = true)
    (hchk : checkStep (prefixTree fullD i) i s = some cl)
    (hana : analyzeStep (prefixTree fullD i) (prefixTree fullS i) s cl ns = st) :
    analyzeDedAux (prefixTree fullD i) (prefixTree fullS i) i ns [s] = some (cl, st) := by
  rw [analyzeDedAux]
  simp [hc, ha, hchk, hana]

/-- A certified contiguous chunk `[lo, hi)` of `DedStep`s transitioning `(prefixTree fullD lo,
    prefixTree fullS lo, lo, nsLo)` to `(prefixTree fullD hi, prefixTree fullS hi, hi, nsHi)`
    for ANY non-empty continuation `nxt :: tail`. -/
def PrefixChunk (fullD : PTree CheckedLine) (fullS : PTree LineStats)
    (lo hi : Nat) (nsLo nsHi : Bool) (chunk : DedDAG) : Prop :=
  ∀ (nxt : DedStep) (tail : DedDAG) (target : Option (CheckedLine × LineStats)),
    analyzeDedAux (prefixTree fullD hi) (prefixTree fullS hi) hi nsHi (nxt :: tail) = target →
    analyzeDedAux (prefixTree fullD lo) (prefixTree fullS lo) lo nsLo (chunk ++ nxt :: tail) = target

theorem prefixChunk_singleton
    {fullD : PTree CheckedLine} {fullS : PTree LineStats} {i : Nat} {ns : Bool}
    {s : DedStep} {cl : CheckedLine} {st : LineStats}
    (hc : i < PTree.maxCap) (ha : stepArithInd s = true)
    (hd : fullD.get i = some cl) (hs : fullS.get i = some st)
    (hchk : checkStep (prefixTree fullD i) i s = some cl)
    (hana : analyzeStep (prefixTree fullD i) (prefixTree fullS i) s cl ns = st) :
    PrefixChunk fullD fullS i (i + 1) ns st.noShadow [s] := by
  intro nxt tail target hrest
  exact analyzeDedAux_advance_prefix hc ha hd hs hchk hana hrest

theorem prefixChunk_compose
    {fullD : PTree CheckedLine} {fullS : PTree LineStats}
    {lo mid hi : Nat} {nsLo nsMid nsHi : Bool} {c1 c2 : DedDAG}
    (h1 : PrefixChunk fullD fullS lo mid nsLo nsMid c1)
    (h2 : PrefixChunk fullD fullS mid hi nsMid nsHi c2)
    (hne : c2 ≠ []) :
    PrefixChunk fullD fullS lo hi nsLo nsHi (c1 ++ c2) := by
  cases c2 with
  | nil => exact absurd rfl hne
  | cons a rest =>
    intro nxt tail target hrest
    rw [List.append_assoc, List.cons_append]
    exact h1 a (rest ++ nxt :: tail) target (h2 nxt tail target hrest)

/-- Finish `analyzeDed` from a full prefix-verified `analyzeDedAux` starting at index `0`. -/
theorem analyzeDed_finish_prefix
    {fullD : PTree CheckedLine} {fullS : PTree LineStats}
    {dag : DedDAG} {cl : CheckedLine} {st : LineStats}
    (haux : analyzeDedAux (prefixTree fullD 0) (prefixTree fullS 0) 0 true dag = some (cl, st))
    (hclosed : cl.assumps.isEmpty = true) :
    analyzeDed dag = some (cl.formula, st) := by
  unfold analyzeDed
  rw [prefixTree_zero fullD, prefixTree_zero fullS] at haux
  rw [haux]
  simp [hclosed]

/-- **General Induction Theorem for Complete Prefix-Verified Traces (`analyzeDed_of_prefix_all`)**:
    Given static lookup trees `fullD`, `fullS` and a non-empty `dag` whose steps `0 .. dag.length - 1`
    each satisfy `stepArithInd`, `checkStep`, `analyzeStep`, and `noShadow = true` against
    `prefixTree fullD i` / `prefixTree fullS i`, `analyzeDed dag` succeeds with exact final
    formula and `LineStats`. -/
theorem analyzeDedAux_of_prefix_range
    (fullD : PTree CheckedLine) (fullS : PTree LineStats) :
    ∀ (steps : DedDAG) (i : Nat) (clLast : CheckedLine) (stLast : LineStats),
      steps ≠ [] →
      (∀ (k : Nat) (hk : k < steps.length),
        let idx := i + k
        ∃ (cl : CheckedLine) (st : LineStats),
          idx < PTree.maxCap ∧
          stepArithInd (steps[k]'hk) = true ∧
          fullD.get idx = some cl ∧
          fullS.get idx = some st ∧
          checkStep (prefixTree fullD idx) idx (steps[k]'hk) = some cl ∧
          analyzeStep (prefixTree fullD idx) (prefixTree fullS idx) (steps[k]'hk) cl true = st ∧
          st.noShadow = true) →
      fullD.get (i + steps.length - 1) = some clLast →
      fullS.get (i + steps.length - 1) = some stLast →
      analyzeDedAux (prefixTree fullD i) (prefixTree fullS i) i true steps = some (clLast, stLast)
  | [], _, _, _, hne, _, _, _ => absurd rfl hne
  | [s], i, clLast, stLast, _, hall, hDL, hSL => by
      rcases hall 0 (by simp) with ⟨cl, st, hc, ha, hd, hs, hchk, hana, _⟩
      have hidx : i + 1 - 1 = i := by omega
      simp only [List.length_singleton, hidx] at hDL hSL
      simp only [Nat.add_zero] at hd hs hchk hana hc
      rw [hd] at hDL; injection hDL with hclEq; subst hclEq
      rw [hs] at hSL; injection hSL with hstEq; subst hstEq
      exact analyzeDedAux_last_prefix hc ha hchk hana
  | s :: nxt :: tail, i, clLast, stLast, _, hall, hDL, hSL => by
      rcases hall 0 (by simp) with ⟨cl0, st0, hc0, ha0, hd0, hs0, hchk0, hana0, hns0⟩
      simp only [Nat.add_zero, List.getElem_cons_zero] at hc0 ha0 hd0 hs0 hchk0 hana0
      have hrest := analyzeDedAux_of_prefix_range fullD fullS (nxt :: tail) (i + 1) clLast stLast
        (by simp)
        (fun k hk => by
          have hk' : k + 1 < (s :: nxt :: tail).length := by simp at hk ⊢; omega
          have h := hall (k + 1) hk'
          have hidx : i + (k + 1) = i + 1 + k := by omega
          simpa only [hidx, List.getElem_cons_succ] using h)
        (by
          have hlen : i + 1 + (nxt :: tail).length - 1 = i + (s :: nxt :: tail).length - 1 := by
            simp; omega
          rw [hlen]; exact hDL)
        (by
          have hlen : i + 1 + (nxt :: tail).length - 1 = i + (s :: nxt :: tail).length - 1 := by
            simp; omega
          rw [hlen]; exact hSL)
      rw [← hns0] at hrest
      exact analyzeDedAux_advance_prefix hc0 ha0 hd0 hs0 hchk0 hana0 hrest

theorem analyzeDed_of_prefix_all
    (fullD : PTree CheckedLine) (fullS : PTree LineStats) (dag : DedDAG)
    (clLast : CheckedLine) (stLast : LineStats)
    (hne : dag ≠ [])
    (hall : ∀ (k : Nat) (hk : k < dag.length),
      ∃ (cl : CheckedLine) (st : LineStats),
        k < PTree.maxCap ∧
        stepArithInd (dag[k]'hk) = true ∧
        fullD.get k = some cl ∧
        fullS.get k = some st ∧
        checkStep (prefixTree fullD k) k (dag[k]'hk) = some cl ∧
        analyzeStep (prefixTree fullD k) (prefixTree fullS k) (dag[k]'hk) cl true = st ∧
        st.noShadow = true)
    (hDL : fullD.get (dag.length - 1) = some clLast)
    (hSL : fullS.get (dag.length - 1) = some stLast)
    (hclosed : clLast.assumps.isEmpty = true) :
    analyzeDed dag = some (clLast.formula, stLast) := by
  apply analyzeDed_finish_prefix (fullD := fullD) (fullS := fullS) _ hclosed
  exact analyzeDedAux_of_prefix_range fullD fullS dag 0 clLast stLast hne
    (fun k hk => by simpa only [Nat.zero_add] using hall k hk)
    (by simpa only [Nat.zero_add] using hDL)
    (by simpa only [Nat.zero_add] using hSL)

/-! ## Section 2. Complete `O(1)` Shadow-Freedom Propagation Algebra (`cleanForm`) -/

/-- Exact public mirror of `CertifiedShardCompilation.lineFormNoShadow`. -/
def cleanForm (f : ProtocolC.VerifiedReplay.Formula) : Bool :=
  noShadowingNNF [] [] (nnf (vrFormToTC f) .pos)

/-- Exact mirror of `CertifiedShardCompilation.stepExtraNoShadow`. -/
def stepExtraClean : DedStep → Bool
  | .subst _ _ _ tmpl => cleanForm tmpl
  | _ => true

/-- Exact mirror of `CertifiedShardCompilation.getStats`. -/
def lookupStats (store : PTree LineStats) (i : Nat) : LineStats :=
  match store.get i with
  | some st => st
  | none => ⟨1, 0, 0, true⟩

private theorem noShadowingNNF_dual (bN bS : List Nat) (f : NNFForm) :
    noShadowingNNF bN bS (dualNNF f) = noShadowingNNF bN bS f := by
  induction f generalizing bN bS with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, noShadowingNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, noShadowingNNF, ih]

private theorem noShadowingNNF_nnf_flip (bN bS : List Nat) (f : Form) (p : Polarity) :
    noShadowingNNF bN bS (nnf f p.flip) = noShadowingNNF bN bS (nnf f p) := by
  have h : nnf f p.flip = dualNNF (nnf f p) := (dualNNF_nnf f p).symm
  rw [h, noShadowingNNF_dual]

theorem cleanForm_eq (s t : ProtocolC.VerifiedReplay.Term) : cleanForm (.eq s t) = true := rfl
theorem cleanForm_mem (t : ProtocolC.VerifiedReplay.Term) (X : Nat) : cleanForm (.mem t X) = true := rfl

theorem cleanForm_not (a : ProtocolC.VerifiedReplay.Formula) :
    cleanForm (.not a) = cleanForm a := by
  unfold cleanForm
  simp only [vrFormToTC, nnf, Polarity.flip]
  exact noShadowingNNF_nnf_flip [] [] (vrFormToTC a) .pos

theorem cleanForm_and (a b : ProtocolC.VerifiedReplay.Formula) :
    cleanForm (.and a b) = (cleanForm a && cleanForm b) := rfl

theorem cleanForm_or (a b : ProtocolC.VerifiedReplay.Formula) :
    cleanForm (.or a b) = (cleanForm a && cleanForm b) := rfl

theorem cleanForm_imp (a b : ProtocolC.VerifiedReplay.Formula) :
    cleanForm (.imp a b) = (cleanForm a && cleanForm b) := by
  unfold cleanForm
  simp only [vrFormToTC, nnf, noShadowingNNF]
  rw [show Polarity.neg = Polarity.pos.flip from rfl, noShadowingNNF_nnf_flip]

theorem cleanForm_and_left {a b : ProtocolC.VerifiedReplay.Formula} (h : cleanForm (.and a b) = true) :
    cleanForm a = true := (Bool.and_eq_true _ _ |>.mp h).1

theorem cleanForm_and_right {a b : ProtocolC.VerifiedReplay.Formula} (h : cleanForm (.and a b) = true) :
    cleanForm b = true := (Bool.and_eq_true _ _ |>.mp h).2

theorem cleanForm_imp_ant {a b : ProtocolC.VerifiedReplay.Formula} (h : cleanForm (.imp a b) = true) :
    cleanForm a = true := by
  rw [cleanForm_imp] at h; exact (Bool.and_eq_true _ _ |>.mp h).1

theorem cleanForm_imp_cons {a b : ProtocolC.VerifiedReplay.Formula} (h : cleanForm (.imp a b) = true) :
    cleanForm b = true := by
  rw [cleanForm_imp] at h; exact (Bool.and_eq_true _ _ |>.mp h).2

theorem cleanForm_intro {a b : ProtocolC.VerifiedReplay.Formula}
    (ha : cleanForm a = true) (hb : cleanForm b = true) :
    cleanForm (.imp a b) = true := by
  rw [cleanForm_imp, ha, hb]; rfl

theorem cleanForm_both {a b : ProtocolC.VerifiedReplay.Formula}
    (ha : cleanForm a = true) (hb : cleanForm b = true) :
    cleanForm (.and a b) = true := by
  rw [cleanForm_and, ha, hb]; rfl

theorem cleanForm_or_intro {a b : ProtocolC.VerifiedReplay.Formula}
    (ha : cleanForm a = true) (hb : cleanForm b = true) :
    cleanForm (.or a b) = true := by
  rw [cleanForm_or, ha, hb]; rfl

theorem cleanForm_em {a : ProtocolC.VerifiedReplay.Formula} (ha : cleanForm a = true) :
    cleanForm (.or a (.not a)) = true := by
  rw [cleanForm_or, cleanForm_not, ha]; rfl

theorem cleanForm_paAddZero : cleanForm paAddZero = true := rfl
theorem cleanForm_paAddSucc : cleanForm paAddSucc = true := rfl
theorem cleanForm_paMulZero : cleanForm paMulZero = true := rfl
theorem cleanForm_paMulSucc : cleanForm paMulSucc = true := rfl
theorem cleanForm_paSuccInj : cleanForm paSuccInj = true := rfl
theorem cleanForm_paSuccNonZero : cleanForm paSuccNonZero = true := rfl

/-- Monotonicity of `noShadowingNNF` under dropping an outer binder scope variable. -/
theorem noShadowingNNF_sublist {bN1 bN2 bS1 bS2 : List Nat} {f : NNFForm}
    (hN : ∀ x ∈ bN1, x ∈ bN2) (hS : ∀ X ∈ bS1, X ∈ bS2)
    (h : noShadowingNNF bN2 bS2 f = true) :
    noShadowingNNF bN1 bS1 f = true := by
  induction f generalizing bN1 bN2 bS1 bS2 with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp only [noShadowingNNF, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 hN hS h.1, ih2 hN hS h.2⟩
  | all x f ih | ex x f ih =>
    simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
    refine ⟨fun hx => h.1 (hN x hx), ih ?_ hS h.2⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem x (hN y hy')
  | allSet X f ih | exSet X f ih =>
    simp only [noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
    refine ⟨fun hX => h.1 (hS X hX), ih hN ?_ h.2⟩
    intro Y hY
    rcases List.mem_cons.mp hY with rfl | hY'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem X (hS Y hY')

/-- **Key `O(1)` `specN` / `subst` Elimination Theorem (`noShadowingNNF_substN`)**:
    First-order term substitution `f.substN x t = some f'` NEVER alters any quantifier
    binders, hence preserves `noShadowingNNF` unconditionally! -/
theorem noShadowingNNF_substN {f f' : ProtocolC.VerifiedReplay.Formula}
    {x : Nat} {t : ProtocolC.VerifiedReplay.Term} {bN bS : List Nat} {pol : Polarity}
    (hNS : noShadowingNNF bN bS (nnf (vrFormToTC f) pol) = true)
    (hSub : f.substN x t = some f') :
    noShadowingNNF bN bS (nnf (vrFormToTC f') pol) = true := by
  induction f generalizing f' bN bS pol with
  | eq a b =>
    simp only [ProtocolC.VerifiedReplay.Formula.substN, Option.some.injEq] at hSub
    subst hSub; cases pol <;> rfl
  | mem a X =>
    simp only [ProtocolC.VerifiedReplay.Formula.substN, Option.some.injEq] at hSub
    subst hSub; cases pol <;> rfl
  | not p ih =>
    simp only [ProtocolC.VerifiedReplay.Formula.substN, Option.map_eq_some_iff] at hSub
    rcases hSub with ⟨p', hp', rfl⟩
    exact ih (pol := pol.flip) hNS hp'
  | and p q ihp ihq =>
    simp only [ProtocolC.VerifiedReplay.Formula.substN] at hSub
    cases hp : p.substN x t with
    | none => simp [hp] at hSub
    | some p' =>
      cases hq : q.substN x t with
      | none => simp [hp, hq] at hSub
      | some q' =>
        simp only [hp, hq, Option.some.injEq] at hSub; subst hSub
        cases pol <;> (
          simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
          exact ⟨ihp hNS.1 hp, ihq hNS.2 hq⟩)
  | or p q ihp ihq =>
    simp only [ProtocolC.VerifiedReplay.Formula.substN] at hSub
    cases hp : p.substN x t with
    | none => simp [hp] at hSub
    | some p' =>
      cases hq : q.substN x t with
      | none => simp [hp, hq] at hSub
      | some q' =>
        simp only [hp, hq, Option.some.injEq] at hSub; subst hSub
        cases pol <;> (
          simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
          exact ⟨ihp hNS.1 hp, ihq hNS.2 hq⟩)
  | imp p q ihp ihq =>
    simp only [ProtocolC.VerifiedReplay.Formula.substN] at hSub
    cases hp : p.substN x t with
    | none => simp [hp] at hSub
    | some p' =>
      cases hq : q.substN x t with
      | none => simp [hp, hq] at hSub
      | some q' =>
        simp only [hp, hq, Option.some.injEq] at hSub; subst hSub
        cases pol <;> (
          simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
          exact ⟨ihp hNS.1 hp, ihq hNS.2 hq⟩)
  | allN y p ih =>
    simp only [ProtocolC.VerifiedReplay.Formula.substN] at hSub
    split at hSub
    · simp only [Option.some.injEq] at hSub; subst hSub; exact hNS
    · split at hSub
      · cases hSub
      · simp only [Option.map_eq_some_iff] at hSub
        rcases hSub with ⟨p', hp', rfl⟩
        cases pol <;> (
          simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
          exact ⟨hNS.1, ih hNS.2 hp'⟩)
  | exN y p ih =>
    simp only [ProtocolC.VerifiedReplay.Formula.substN] at hSub
    split at hSub
    · simp only [Option.some.injEq] at hSub; subst hSub; exact hNS
    · split at hSub
      · cases hSub
      · simp only [Option.map_eq_some_iff] at hSub
        rcases hSub with ⟨p', hp', rfl⟩
        cases pol <;> (
          simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
          exact ⟨hNS.1, ih hNS.2 hp'⟩)
  | allS Y p ih =>
    simp only [ProtocolC.VerifiedReplay.Formula.substN, Option.map_eq_some_iff] at hSub
    rcases hSub with ⟨p', hp', rfl⟩
    cases pol <;> (
      simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
      exact ⟨hNS.1, ih hNS.2 hp'⟩)
  | exS Y p ih =>
    simp only [ProtocolC.VerifiedReplay.Formula.substN, Option.map_eq_some_iff] at hSub
    rcases hSub with ⟨p', hp', rfl⟩
    cases pol <;> (
      simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
      exact ⟨hNS.1, ih hNS.2 hp'⟩)

/-- **Key `O(1)` `specS` Elimination Theorem (`noShadowingNNF_substS`)**:
    Second-order set-variable substitution `f.substS X Y = some f'` preserves `noShadowingNNF`! -/
theorem noShadowingNNF_substS {f f' : ProtocolC.VerifiedReplay.Formula}
    {X Y : Nat} {bN bS : List Nat} {pol : Polarity}
    (hNS : noShadowingNNF bN bS (nnf (vrFormToTC f) pol) = true)
    (hSub : f.substS X Y = some f') :
    noShadowingNNF bN bS (nnf (vrFormToTC f') pol) = true := by
  induction f generalizing f' bN bS pol with
  | eq a b =>
    simp only [ProtocolC.VerifiedReplay.Formula.substS, Option.some.injEq] at hSub
    subst hSub; cases pol <;> rfl
  | mem a Z =>
    simp only [ProtocolC.VerifiedReplay.Formula.substS, Option.some.injEq] at hSub
    subst hSub; cases pol <;> rfl
  | not p ih =>
    simp only [ProtocolC.VerifiedReplay.Formula.substS, Option.map_eq_some_iff] at hSub
    rcases hSub with ⟨p', hp', rfl⟩
    exact ih (pol := pol.flip) hNS hp'
  | and p q ihp ihq =>
    simp only [ProtocolC.VerifiedReplay.Formula.substS] at hSub
    cases hp : p.substS X Y with
    | none => simp [hp] at hSub
    | some p' =>
      cases hq : q.substS X Y with
      | none => simp [hp, hq] at hSub
      | some q' =>
        simp only [hp, hq, Option.some.injEq] at hSub; subst hSub
        cases pol <;> (
          simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
          exact ⟨ihp hNS.1 hp, ihq hNS.2 hq⟩)
  | or p q ihp ihq =>
    simp only [ProtocolC.VerifiedReplay.Formula.substS] at hSub
    cases hp : p.substS X Y with
    | none => simp [hp] at hSub
    | some p' =>
      cases hq : q.substS X Y with
      | none => simp [hp, hq] at hSub
      | some q' =>
        simp only [hp, hq, Option.some.injEq] at hSub; subst hSub
        cases pol <;> (
          simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
          exact ⟨ihp hNS.1 hp, ihq hNS.2 hq⟩)
  | imp p q ihp ihq =>
    simp only [ProtocolC.VerifiedReplay.Formula.substS] at hSub
    cases hp : p.substS X Y with
    | none => simp [hp] at hSub
    | some p' =>
      cases hq : q.substS X Y with
      | none => simp [hp, hq] at hSub
      | some q' =>
        simp only [hp, hq, Option.some.injEq] at hSub; subst hSub
        cases pol <;> (
          simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
          exact ⟨ihp hNS.1 hp, ihq hNS.2 hq⟩)
  | allN y p ih =>
    simp only [ProtocolC.VerifiedReplay.Formula.substS, Option.map_eq_some_iff] at hSub
    rcases hSub with ⟨p', hp', rfl⟩
    cases pol <;> (
      simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
      exact ⟨hNS.1, ih hNS.2 hp'⟩)
  | exN y p ih =>
    simp only [ProtocolC.VerifiedReplay.Formula.substS, Option.map_eq_some_iff] at hSub
    rcases hSub with ⟨p', hp', rfl⟩
    cases pol <;> (
      simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
      exact ⟨hNS.1, ih hNS.2 hp'⟩)
  | allS Z p ih =>
    simp only [ProtocolC.VerifiedReplay.Formula.substS] at hSub
    split at hSub
    · simp only [Option.some.injEq] at hSub; subst hSub; exact hNS
    · split at hSub
      · cases hSub
      · simp only [Option.map_eq_some_iff] at hSub
        rcases hSub with ⟨p', hp', rfl⟩
        cases pol <;> (
          simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
          exact ⟨hNS.1, ih hNS.2 hp'⟩)
  | exS Z p ih =>
    simp only [ProtocolC.VerifiedReplay.Formula.substS] at hSub
    split at hSub
    · simp only [Option.some.injEq] at hSub; subst hSub; exact hNS
    · split at hSub
      · cases hSub
      · simp only [Option.map_eq_some_iff] at hSub
        rcases hSub with ⟨p', hp', rfl⟩
        cases pol <;> (
          simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
          exact ⟨hNS.1, ih hNS.2 hp'⟩)

/-- `O(1)` `cleanForm` propagation through `substN` (`subst` rule). -/
theorem cleanForm_substN {f f' : ProtocolC.VerifiedReplay.Formula}
    {x : Nat} {t : ProtocolC.VerifiedReplay.Term}
    (hNS : cleanForm f = true) (hSub : f.substN x t = some f') :
    cleanForm f' = true :=
  noShadowingNNF_substN hNS hSub

/-- `O(1)` `cleanForm` propagation through `specN` (eliminates all `21,612` `specN` `noShadowingNNF` runs!). -/
theorem cleanForm_specN {x : Nat} {body f' : ProtocolC.VerifiedReplay.Formula}
    {t : ProtocolC.VerifiedReplay.Term}
    (hAll : cleanForm (.allN x body) = true) (hSub : body.substN x t = some f') :
    cleanForm f' = true := by
  unfold cleanForm at hAll
  simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hAll
  have hBody : cleanForm body = true :=
    noShadowingNNF_sublist (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) hAll.2
  exact cleanForm_substN hBody hSub

/-- `O(1)` `cleanForm` propagation through `specS` (eliminates all `68` `specS` `noShadowingNNF` runs!). -/
theorem cleanForm_specS {X Y : Nat} {body f' : ProtocolC.VerifiedReplay.Formula}
    (hAll : cleanForm (.allS X body) = true) (hSub : body.substS X Y = some f') :
    cleanForm f' = true := by
  unfold cleanForm at hAll
  simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hAll
  have hBody : cleanForm body = true :=
    noShadowingNNF_sublist (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) hAll.2
  exact noShadowingNNF_substS hBody hSub

/-- Check whether number variable `x` is bound anywhere inside `f` (zero `nnf` allocation). -/
def hasBoundN (x : Nat) : ProtocolC.VerifiedReplay.Formula → Bool
  | .eq _ _ | .mem _ _ => false
  | .not p => hasBoundN x p
  | .and p q | .or p q | .imp p q => hasBoundN x p || hasBoundN x q
  | .allN y p | .exN y p => (y == x) || hasBoundN x p
  | .allS _ p | .exS _ p => hasBoundN x p

/-- Check whether set variable `X` is bound anywhere inside `f` (zero `nnf` allocation). -/
def hasBoundS (X : Nat) : ProtocolC.VerifiedReplay.Formula → Bool
  | .eq _ _ | .mem _ _ => false
  | .not p => hasBoundS X p
  | .and p q | .or p q | .imp p q => hasBoundS X p || hasBoundS X q
  | .allN _ p | .exN _ p => hasBoundS X p
  | .allS Y p | .exS Y p => (Y == X) || hasBoundS X p

private theorem noShadowingNNF_cons_N_of_not_boundN {x : Nat}
    {f : ProtocolC.VerifiedReplay.Formula} {bN bS : List Nat} {pol : Polarity}
    (hb : hasBoundN x f = false)
    (hNS : noShadowingNNF bN bS (nnf (vrFormToTC f) pol) = true) :
    noShadowingNNF (x :: bN) bS (nnf (vrFormToTC f) pol) = true := by
  induction f generalizing bN bS pol with
  | eq _ _ | mem _ _ => cases pol <;> rfl
  | not p ih => exact ih hb hNS
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
    simp only [hasBoundN, Bool.or_eq_false_iff] at hb
    cases pol <;> (
      simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
      exact ⟨ihp hb.1 hNS.1, ihq hb.2 hNS.2⟩)
  | allN y p ih | exN y p ih =>
    simp only [hasBoundN, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hb
    cases pol <;> (
      simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, List.mem_cons] at hNS ⊢
      refine ⟨by rintro (rfl | hm); exact hb.1 rfl; exact hNS.1 hm, ?_⟩
      have hswap : noShadowingNNF (x :: y :: bN) bS (nnf (vrFormToTC p) _) = true :=
        ih hb.2 hNS.2
      exact noShadowingNNF_sublist
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_of_mem x (List.mem_cons_self ..)
          · rcases List.mem_cons.mp hz' with rfl | hz''
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem x (List.mem_cons_of_mem y hz''))
        (fun _ h => h) hswap)
  | allS Y p ih | exS Y p ih =>
    cases pol <;> (
      simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
      exact ⟨hNS.1, ih hb hNS.2⟩)

private theorem noShadowingNNF_cons_S_of_not_boundS {X : Nat}
    {f : ProtocolC.VerifiedReplay.Formula} {bN bS : List Nat} {pol : Polarity}
    (hb : hasBoundS X f = false)
    (hNS : noShadowingNNF bN bS (nnf (vrFormToTC f) pol) = true) :
    noShadowingNNF bN (X :: bS) (nnf (vrFormToTC f) pol) = true := by
  induction f generalizing bN bS pol with
  | eq _ _ | mem _ _ => cases pol <;> rfl
  | not p ih => exact ih hb hNS
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
    simp only [hasBoundS, Bool.or_eq_false_iff] at hb
    cases pol <;> (
      simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
      exact ⟨ihp hb.1 hNS.1, ihq hb.2 hNS.2⟩)
  | allN y p ih | exN y p ih =>
    cases pol <;> (
      simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true] at hNS ⊢
      exact ⟨hNS.1, ih hb hNS.2⟩)
  | allS Y p ih | exS Y p ih =>
    simp only [hasBoundS, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hb
    cases pol <;> (
      simp only [vrFormToTC, nnf, noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, List.mem_cons] at hNS ⊢
      refine ⟨by rintro (rfl | hm); exact hb.1 rfl; exact hNS.1 hm, ?_⟩
      have hswap : noShadowingNNF bN (X :: Y :: bS) (nnf (vrFormToTC p) _) = true :=
        ih hb.2 hNS.2
      exact noShadowingNNF_sublist (fun _ h => h)
        (fun Z hZ => by
          rcases List.mem_cons.mp hZ with rfl | hZ'
          · exact List.mem_cons_of_mem X (List.mem_cons_self ..)
          · rcases List.mem_cons.mp hZ' with rfl | hZ''
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem X (List.mem_cons_of_mem Y hZ'')) hswap)

theorem cleanForm_allN_of_not_boundN {x : Nat} {f : ProtocolC.VerifiedReplay.Formula}
    (hb : hasBoundN x f = false) (hNS : cleanForm f = true) :
    cleanForm (.allN x f) = true := by
  unfold cleanForm at hNS ⊢
  simp only [vrFormToTC, nnf, noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
    Bool.true_and]
  exact noShadowingNNF_cons_N_of_not_boundN hb hNS

theorem cleanForm_exN_of_not_boundN {x : Nat} {f : ProtocolC.VerifiedReplay.Formula}
    (hb : hasBoundN x f = false) (hNS : cleanForm f = true) :
    cleanForm (.exN x f) = true := by
  unfold cleanForm at hNS ⊢
  simp only [vrFormToTC, nnf, noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
    Bool.true_and]
  exact noShadowingNNF_cons_N_of_not_boundN hb hNS

theorem cleanForm_allS_of_not_boundS {X : Nat} {f : ProtocolC.VerifiedReplay.Formula}
    (hb : hasBoundS X f = false) (hNS : cleanForm f = true) :
    cleanForm (.allS X f) = true := by
  unfold cleanForm at hNS ⊢
  simp only [vrFormToTC, nnf, noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
    Bool.true_and]
  exact noShadowingNNF_cons_S_of_not_boundS hb hNS

theorem cleanForm_exS_of_not_boundS {X : Nat} {f : ProtocolC.VerifiedReplay.Formula}
    (hb : hasBoundS X f = false) (hNS : cleanForm f = true) :
    cleanForm (.exS X f) = true := by
  unfold cleanForm at hNS ⊢
  simp only [vrFormToTC, nnf, noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
    Bool.true_and]
  exact noShadowingNNF_cons_S_of_not_boundS hb hNS

/-! ## Section 3. Memoized Width Algebra & DAG Substitution Short-Circuit Theorems -/

def vrW (t : ProtocolC.VerifiedReplay.Term) : Nat := termLen (vrTermToTC t)
def vrFW (f : ProtocolC.VerifiedReplay.Formula) : Nat := asciiLen (vrFormToTC f)
def vrNnfPos (f : ProtocolC.VerifiedReplay.Formula) : Nat := nnfLen (nnf (vrFormToTC f) .pos)
def vrNnfNeg (f : ProtocolC.VerifiedReplay.Formula) : Nat := nnfLen (nnf (vrFormToTC f) .neg)

theorem vrW_var (i : Nat) : vrW (.var i) = i + 2 := rfl
theorem vrW_zero : vrW .zero = 1 := rfl
theorem vrW_succ (s : ProtocolC.VerifiedReplay.Term) {a} (ha : vrW s = a) :
    vrW (.succ s) = 1 + a := congrArg (1 + ·) ha
theorem vrW_add (s t : ProtocolC.VerifiedReplay.Term) {a b} (ha : vrW s = a) (hb : vrW t = b) :
    vrW (.add s t) = 1 + a + b := by change 1 + vrW s + vrW t = 1 + a + b; rw [ha, hb]
theorem vrW_mul (s t : ProtocolC.VerifiedReplay.Term) {a b} (ha : vrW s = a) (hb : vrW t = b) :
    vrW (.mul s t) = 1 + a + b := by change 1 + vrW s + vrW t = 1 + a + b; rw [ha, hb]

theorem vrFW_eq (a b : ProtocolC.VerifiedReplay.Term) {u v} (ha : vrW a = u) (hb : vrW b = v) :
    vrFW (.eq a b) = 1 + u + v := by change 1 + vrW a + vrW b = 1 + u + v; rw [ha, hb]
theorem vrFW_mem (a : ProtocolC.VerifiedReplay.Term) (X : Nat) {u} (ha : vrW a = u) :
    vrFW (.mem a X) = 1 + u + (X + 2) := by change 1 + vrW a + (X + 2) = 1 + u + (X + 2); rw [ha]
theorem vrFW_not (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrFW a = u) :
    vrFW (.not a) = 1 + u := congrArg (1 + ·) ha
theorem vrFW_and (a b : ProtocolC.VerifiedReplay.Formula) {u v} (ha : vrFW a = u) (hb : vrFW b = v) :
    vrFW (.and a b) = 1 + u + v := by change 1 + vrFW a + vrFW b = 1 + u + v; rw [ha, hb]
theorem vrFW_or (a b : ProtocolC.VerifiedReplay.Formula) {u v} (ha : vrFW a = u) (hb : vrFW b = v) :
    vrFW (.or a b) = 1 + u + v := by change 1 + vrFW a + vrFW b = 1 + u + v; rw [ha, hb]
theorem vrFW_imp (a b : ProtocolC.VerifiedReplay.Formula) {u v} (ha : vrFW a = u) (hb : vrFW b = v) :
    vrFW (.imp a b) = 1 + u + v := by change 1 + vrFW a + vrFW b = 1 + u + v; rw [ha, hb]
theorem vrFW_allN (x : Nat) (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrFW a = u) :
    vrFW (.allN x a) = 1 + (x + 2) + u := by change 1 + (x + 2) + vrFW a = 1 + (x + 2) + u; rw [ha]
theorem vrFW_exN (x : Nat) (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrFW a = u) :
    vrFW (.exN x a) = 1 + (x + 2) + u := by change 1 + (x + 2) + vrFW a = 1 + (x + 2) + u; rw [ha]
theorem vrFW_allS (X : Nat) (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrFW a = u) :
    vrFW (.allS X a) = 1 + (X + 2) + u := by change 1 + (X + 2) + vrFW a = 1 + (X + 2) + u; rw [ha]
theorem vrFW_exS (X : Nat) (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrFW a = u) :
    vrFW (.exS X a) = 1 + (X + 2) + u := by change 1 + (X + 2) + vrFW a = 1 + (X + 2) + u; rw [ha]

theorem vrNnfPos_eq (a b : ProtocolC.VerifiedReplay.Term) {u v} (ha : vrW a = u) (hb : vrW b = v) :
    vrNnfPos (.eq a b) = 1 + u + v := by change 1 + vrW a + vrW b = 1 + u + v; rw [ha, hb]
theorem vrNnfNeg_eq (a b : ProtocolC.VerifiedReplay.Term) {u v} (ha : vrW a = u) (hb : vrW b = v) :
    vrNnfNeg (.eq a b) = 2 + u + v := by change 2 + vrW a + vrW b = 2 + u + v; rw [ha, hb]
theorem vrNnfPos_mem (a : ProtocolC.VerifiedReplay.Term) (X : Nat) {u} (ha : vrW a = u) :
    vrNnfPos (.mem a X) = 1 + u + (X + 2) := by change 1 + vrW a + (X + 2) = 1 + u + (X + 2); rw [ha]
theorem vrNnfNeg_mem (a : ProtocolC.VerifiedReplay.Term) (X : Nat) {u} (ha : vrW a = u) :
    vrNnfNeg (.mem a X) = 2 + u + (X + 2) := by change 2 + vrW a + (X + 2) = 2 + u + (X + 2); rw [ha]
theorem vrNnfPos_not (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrNnfNeg a = u) :
    vrNnfPos (.not a) = u := ha
theorem vrNnfNeg_not (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrNnfPos a = u) :
    vrNnfNeg (.not a) = u := ha
theorem vrNnfPos_and (a b : ProtocolC.VerifiedReplay.Formula) {u v}
    (ha : vrNnfPos a = u) (hb : vrNnfPos b = v) :
    vrNnfPos (.and a b) = 1 + u + v := by change 1 + vrNnfPos a + vrNnfPos b = 1 + u + v; rw [ha, hb]
theorem vrNnfNeg_and (a b : ProtocolC.VerifiedReplay.Formula) {u v}
    (ha : vrNnfNeg a = u) (hb : vrNnfNeg b = v) :
    vrNnfNeg (.and a b) = 1 + u + v := by change 1 + vrNnfNeg a + vrNnfNeg b = 1 + u + v; rw [ha, hb]
theorem vrNnfPos_or (a b : ProtocolC.VerifiedReplay.Formula) {u v}
    (ha : vrNnfPos a = u) (hb : vrNnfPos b = v) :
    vrNnfPos (.or a b) = 1 + u + v := by change 1 + vrNnfPos a + vrNnfPos b = 1 + u + v; rw [ha, hb]
theorem vrNnfNeg_or (a b : ProtocolC.VerifiedReplay.Formula) {u v}
    (ha : vrNnfNeg a = u) (hb : vrNnfNeg b = v) :
    vrNnfNeg (.or a b) = 1 + u + v := by change 1 + vrNnfNeg a + vrNnfNeg b = 1 + u + v; rw [ha, hb]
theorem vrNnfPos_imp (a b : ProtocolC.VerifiedReplay.Formula) {u v}
    (ha : vrNnfNeg a = u) (hb : vrNnfPos b = v) :
    vrNnfPos (.imp a b) = 1 + u + v := by change 1 + vrNnfNeg a + vrNnfPos b = 1 + u + v; rw [ha, hb]
theorem vrNnfNeg_imp (a b : ProtocolC.VerifiedReplay.Formula) {u v}
    (ha : vrNnfPos a = u) (hb : vrNnfNeg b = v) :
    vrNnfNeg (.imp a b) = 1 + u + v := by change 1 + vrNnfPos a + vrNnfNeg b = 1 + u + v; rw [ha, hb]
theorem vrNnfPos_allN (x : Nat) (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrNnfPos a = u) :
    vrNnfPos (.allN x a) = 1 + (x + 2) + u := by change 1 + (x + 2) + vrNnfPos a = 1 + (x + 2) + u; rw [ha]
theorem vrNnfNeg_allN (x : Nat) (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrNnfNeg a = u) :
    vrNnfNeg (.allN x a) = 1 + (x + 2) + u := by change 1 + (x + 2) + vrNnfNeg a = 1 + (x + 2) + u; rw [ha]
theorem vrNnfPos_exN (x : Nat) (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrNnfPos a = u) :
    vrNnfPos (.exN x a) = 1 + (x + 2) + u := by change 1 + (x + 2) + vrNnfPos a = 1 + (x + 2) + u; rw [ha]
theorem vrNnfNeg_exN (x : Nat) (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrNnfNeg a = u) :
    vrNnfNeg (.exN x a) = 1 + (x + 2) + u := by change 1 + (x + 2) + vrNnfNeg a = 1 + (x + 2) + u; rw [ha]
theorem vrNnfPos_allS (X : Nat) (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrNnfPos a = u) :
    vrNnfPos (.allS X a) = 1 + (X + 2) + u := by change 1 + (X + 2) + vrNnfPos a = 1 + (X + 2) + u; rw [ha]
theorem vrNnfNeg_allS (X : Nat) (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrNnfNeg a = u) :
    vrNnfNeg (.allS X a) = 1 + (X + 2) + u := by change 1 + (X + 2) + vrNnfNeg a = 1 + (X + 2) + u; rw [ha]
theorem vrNnfPos_exS (X : Nat) (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrNnfPos a = u) :
    vrNnfPos (.exS X a) = 1 + (X + 2) + u := by change 1 + (X + 2) + vrNnfPos a = 1 + (X + 2) + u; rw [ha]
theorem vrNnfNeg_exS (X : Nat) (a : ProtocolC.VerifiedReplay.Formula) {u} (ha : vrNnfNeg a = u) :
    vrNnfNeg (.exS X a) = 1 + (X + 2) + u := by change 1 + (X + 2) + vrNnfNeg a = 1 + (X + 2) + u; rw [ha]

/-- `O(1)` DAG short-circuit: `t.substN x s = t` whenever `x` is not free in `t`. -/
theorem substTerm_of_hasFreeN_false {t s : ProtocolC.VerifiedReplay.Term} {x : Nat}
    (hf : t.hasFreeN x = false) : t.substN x s = t := by
  induction t with
  | var i =>
    simp only [ProtocolC.VerifiedReplay.Term.hasFreeN] at hf
    simp [ProtocolC.VerifiedReplay.Term.substN, hf]
  | zero => rfl
  | succ a ih => simp [ProtocolC.VerifiedReplay.Term.substN, ih hf]
  | add a b iha ihb | mul a b iha ihb =>
    simp only [ProtocolC.VerifiedReplay.Term.hasFreeN, Bool.or_eq_false_iff] at hf
    simp [ProtocolC.VerifiedReplay.Term.substN, iha hf.1, ihb hf.2]

/-- `O(1)` DAG short-circuit: `f.substN x s = some f` whenever `x` is not free in `f`. -/
theorem substN_of_hasFreeN_false {f : ProtocolC.VerifiedReplay.Formula}
    {x : Nat} {s : ProtocolC.VerifiedReplay.Term}
    (hf : f.hasFreeN x = false) : f.substN x s = some f := by
  induction f with
  | eq a b =>
    simp only [ProtocolC.VerifiedReplay.Formula.hasFreeN, Bool.or_eq_false_iff] at hf
    simp [ProtocolC.VerifiedReplay.Formula.substN,
      substTerm_of_hasFreeN_false hf.1, substTerm_of_hasFreeN_false hf.2]
  | mem a X =>
    simp [ProtocolC.VerifiedReplay.Formula.substN, substTerm_of_hasFreeN_false hf]
  | not p ih =>
    simp [ProtocolC.VerifiedReplay.Formula.substN, ih hf]
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
    simp only [ProtocolC.VerifiedReplay.Formula.hasFreeN, Bool.or_eq_false_iff] at hf
    simp [ProtocolC.VerifiedReplay.Formula.substN, ihp hf.1, ihq hf.2]
  | allN y p _ | exN y p _ =>
    simp only [ProtocolC.VerifiedReplay.Formula.hasFreeN] at hf
    cases hy : (y == x)
    · simp only [hy, Bool.false_eq_true, ↓reduceIte] at hf
      simp [ProtocolC.VerifiedReplay.Formula.substN, hy, hf]
    · simp [ProtocolC.VerifiedReplay.Formula.substN, hy]
  | allS Y p ih | exS Y p ih =>
    simp [ProtocolC.VerifiedReplay.Formula.substN, ih hf]

/-- `O(1)` DAG short-circuit: `f.substS X Y = some f` whenever `X` is not free in `f`. -/
theorem substS_of_hasFreeS_false {f : ProtocolC.VerifiedReplay.Formula} {X Y : Nat}
    (hf : f.hasFreeS X = false) : f.substS X Y = some f := by
  induction f with
  | eq _ _ => rfl
  | mem a Z =>
    simp only [ProtocolC.VerifiedReplay.Formula.hasFreeS] at hf
    simp [ProtocolC.VerifiedReplay.Formula.substS, hf]
  | not p ih => simp [ProtocolC.VerifiedReplay.Formula.substS, ih hf]
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
    simp only [ProtocolC.VerifiedReplay.Formula.hasFreeS, Bool.or_eq_false_iff] at hf
    simp [ProtocolC.VerifiedReplay.Formula.substS, ihp hf.1, ihq hf.2]
  | allN y p ih | exN y p ih => simp [ProtocolC.VerifiedReplay.Formula.substS, ih hf]
  | allS Z p _ | exS Z p _ =>
    simp only [ProtocolC.VerifiedReplay.Formula.hasFreeS] at hf
    cases hZ : (Z == X)
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hf
      simp [ProtocolC.VerifiedReplay.Formula.substS, hZ, hf]
    · simp [ProtocolC.VerifiedReplay.Formula.substS, hZ]

/-! ## Section 4. Complete `33 / 33`-Rule `O(1)` `checkStep` + `analyzeStep` Rule Library

Covers 100% of the rules appearing in the `bc11c4cf` `63,358`-row `power -> K2` native wire
(`specN` 21,612; `trans` 18,908; `cong` 13,121; `sym` 3,981; `hyp` 1,150; `genN` 923;
`apply` 904; `intro` 572; `right` 373; `openN` 368; `left` 366; `witnessN` 338; `both` 246;
`cases` 89; `genS` 69; `specS` 68; `explode` 56; `openS` 36; `subst` 33; `ind` 32; `orright` 28;
`orleft` 24; `reflex` 19; `comp` 13; `witnessS` 13; `notintro` 7; `em` 3; 6 PA axioms; `0` BI).
-/

/-- Compact constructor for a clean `LineStats` update. -/
def mkStats (n ctx raw extra : Nat) : LineStats :=
  ⟨n, ctx, max ctx (max raw extra), true⟩

/-! ### 4A. Dominant 4 Rules (`57,690 / 63,358 = 91.05%`): `specN`, `trans`, `cong`, `sym` -/

theorem checkStep_specN {db : PTree CheckedLine} {p idx x : Nat}
    {lp : CheckedLine} {body out : ProtocolC.VerifiedReplay.Formula}
    {t : ProtocolC.VerifiedReplay.Term}
    (hp : db.get p = some lp) (hf : lp.formula = .allN x body)
    (hsub : body.substN x t = some out) :
    checkStep db idx (.specN p t) = some ⟨out, lp.assumps, false⟩ := by
  simp [checkStep, hp, hf, hsub]

theorem analyzeStep_specN {db : PTree CheckedLine} {stats : PTree LineStats} {p : Nat}
    (lp out : CheckedLine) (sp : LineStats) (t : ProtocolC.VerifiedReplay.Term) {wl wo wt : Nat}
    (hl : db.get p = some lp) (hs : stats.get p = some sp)
    (pwl : vrFW lp.formula = wl) (pwo : vrFW out.formula = wo) (pwt : vrW t = wt)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.specN p t) out true =
      mkStats (1 + sp.nodes) sp.ctxWidth wo (max wl (max wt sp.maxWidth)) := by
  unfold analyzeStep
  simp only [hl]
  change (⟨1 + (lookupStats stats p).nodes, (lookupStats stats p).ctxWidth,
    max (lookupStats stats p).ctxWidth (max (vrFW out.formula)
      (max (vrFW lp.formula) (max (vrW t) (lookupStats stats p).maxWidth))),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hs, pwl, pwo, pwt, hns, mkStats, Bool.true_and]

theorem checkStep_trans {db : PTree CheckedLine} {p q idx : Nat}
    {la lb : CheckedLine} {s t u : ProtocolC.VerifiedReplay.Term}
    (ha : db.get p = some la) (hb : db.get q = some lb)
    (hfa : la.formula = .eq s t) (hfb : lb.formula = .eq t u) :
    checkStep db idx (.trans p q) = some ⟨.eq s u, mergeAssumps la.assumps lb.assumps, false⟩ := by
  simp [checkStep, ha, hb, hfa, hfb]

theorem analyzeStep_trans {db : PTree CheckedLine} {stats : PTree LineStats} {p q : Nat}
    (la lb out : CheckedLine) (sa sb : LineStats) (s t u : ProtocolC.VerifiedReplay.Term)
    {ws wt wu : Nat}
    (ha : db.get p = some la) (hb : db.get q = some lb)
    (hsa : stats.get p = some sa) (hsb : stats.get q = some sb)
    (hfa : la.formula = .eq s t) (hfb : lb.formula = .eq t u) (hfo : out.formula = .eq s u)
    (pws : vrW s = ws) (pwt : vrW t = wt) (pwu : vrW u = wu) :
    analyzeStep db stats (.trans p q) out true =
      mkStats (1 + sa.nodes + sb.nodes) (sa.ctxWidth + sb.ctxWidth) (1 + ws + wu)
        (max ws (max wt (max wu (max sa.maxWidth sb.maxWidth)))) := by
  unfold analyzeStep
  simp only [ha, hb, hfa, hfb, hfo, vrFormToTC, asciiLen]
  change mkStats (1 + (lookupStats stats p).nodes + (lookupStats stats q).nodes)
    ((lookupStats stats p).ctxWidth + (lookupStats stats q).ctxWidth) (1 + vrW s + vrW u)
    (max (vrW s) (max (vrW t) (max (vrW u)
      (max (lookupStats stats p).maxWidth (lookupStats stats q).maxWidth)))) = _
  simp only [lookupStats, hsa, hsb, pws, pwt, pwu]

theorem checkStep_cong {db : PTree CheckedLine} {p idx x : Nat}
    {le : CheckedLine} {tmpl s t u v : ProtocolC.VerifiedReplay.Term}
    (he : db.get p = some le) (hf : le.formula = .eq s t)
    (hu : tmpl.substN x s = u) (hv : tmpl.substN x t = v) :
    checkStep db idx (.cong p x tmpl) = some ⟨.eq u v, le.assumps, false⟩ := by
  simp [checkStep, he, hf, hu, hv]

theorem analyzeStep_cong {db : PTree CheckedLine} {stats : PTree LineStats} {p : Nat}
    (le out : CheckedLine) (se : LineStats) (x : Nat) (tmpl s t u v : ProtocolC.VerifiedReplay.Term)
    {wm ws wt wu wv : Nat}
    (he : db.get p = some le) (hse : stats.get p = some se)
    (hfe : le.formula = .eq s t) (hfo : out.formula = .eq u v)
    (pwm : vrW tmpl = wm) (pws : vrW s = ws) (pwt : vrW t = wt)
    (pwu : vrW u = wu) (pwv : vrW v = wv) :
    analyzeStep db stats (.cong p x tmpl) out true =
      mkStats (1 + se.nodes) se.ctxWidth (1 + wu + wv)
        (max x (max ws (max wt (max wm se.maxWidth)))) := by
  unfold analyzeStep
  simp only [he, hfe, hfo, vrFormToTC, asciiLen]
  change mkStats (1 + (lookupStats stats p).nodes) (lookupStats stats p).ctxWidth
    (1 + vrW u + vrW v)
    (max x (max (vrW s) (max (vrW t) (max (vrW tmpl) (lookupStats stats p).maxWidth)))) = _
  simp only [lookupStats, hse, pwm, pws, pwt, pwu, pwv]

theorem checkStep_sym {db : PTree CheckedLine} {p idx : Nat}
    {lp : CheckedLine} {s t : ProtocolC.VerifiedReplay.Term}
    (hp : db.get p = some lp) (hf : lp.formula = .eq s t) :
    checkStep db idx (.sym p) = some ⟨.eq t s, lp.assumps, false⟩ := by
  simp [checkStep, hp, hf]

theorem analyzeStep_sym {db : PTree CheckedLine} {stats : PTree LineStats} {p : Nat}
    (lp out : CheckedLine) (sp : LineStats) (s t : ProtocolC.VerifiedReplay.Term) {ws wt : Nat}
    (hp : db.get p = some lp) (hsp : stats.get p = some sp)
    (hfp : lp.formula = .eq s t) (hfo : out.formula = .eq t s)
    (pws : vrW s = ws) (pwt : vrW t = wt) :
    analyzeStep db stats (.sym p) out true =
      mkStats (1 + sp.nodes) sp.ctxWidth (1 + wt + ws) (max ws (max wt sp.maxWidth)) := by
  unfold analyzeStep
  simp only [hp, hfp, hfo, vrFormToTC, asciiLen]
  change mkStats (1 + (lookupStats stats p).nodes) (lookupStats stats p).ctxWidth
    (1 + vrW t + vrW s) (max (vrW s) (max (vrW t) (lookupStats stats p).maxWidth)) = _
  simp only [lookupStats, hsp, pws, pwt]

/-! ### 4B. Structural & Propositional Rules (`hyp`, `apply`, `intro`, `both`, `left`, `right`,
    `orleft`, `orright`, `cases`, `explode`, `notintro`, `em`) -/

theorem checkStep_hyp (db : PTree CheckedLine) (idx : Nat) (f : ProtocolC.VerifiedReplay.Formula) :
    checkStep db idx (.hyp f) = some ⟨f, [(idx, f)], true⟩ := rfl

theorem analyzeStep_hyp (db : PTree CheckedLine) (stats : PTree LineStats)
    (f : ProtocolC.VerifiedReplay.Formula) (out : CheckedLine) {wo wn : Nat}
    (hfo : out.formula = f) (pwo : vrFW f = wo) (pwn : vrNnfNeg f = wn)
    (hns : cleanForm f = true) :
    analyzeStep db stats (.hyp f) out true = mkStats 1 (wn + 2) wo 0 := by
  unfold analyzeStep
  simp only [hfo]
  change (⟨1, vrNnfNeg f + 2, max (vrNnfNeg f + 2) (max (vrFW f) 0),
    true && cleanForm f && true⟩ : LineStats) = _
  simp only [pwo, pwn, hns, mkStats, Bool.true_and]

theorem checkStep_apply {db : PTree CheckedLine} {p q idx : Nat}
    {la lb : CheckedLine} {body : ProtocolC.VerifiedReplay.Formula}
    (ha : db.get p = some la) (hb : db.get q = some lb)
    (hfa : la.formula = .imp lb.formula body) :
    checkStep db idx (.apply p q) = some ⟨body, mergeAssumps la.assumps lb.assumps, false⟩ := by
  simp [checkStep, ha, hb, hfa]

theorem analyzeStep_apply {db : PTree CheckedLine} {stats : PTree LineStats} {p q : Nat}
    (la out : CheckedLine) (sa sb : LineStats) {wl wo : Nat}
    (ha : db.get p = some la) (hsa : stats.get p = some sa) (hsb : stats.get q = some sb)
    (pwl : vrFW la.formula = wl) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.apply p q) out true =
      mkStats (1 + sa.nodes + sb.nodes) (sa.ctxWidth + sb.ctxWidth) wo
        (max wl (max sa.maxWidth sb.maxWidth)) := by
  unfold analyzeStep
  simp only [ha]
  change (⟨1 + (lookupStats stats p).nodes + (lookupStats stats q).nodes,
    (lookupStats stats p).ctxWidth + (lookupStats stats q).ctxWidth,
    max ((lookupStats stats p).ctxWidth + (lookupStats stats q).ctxWidth)
      (max (vrFW out.formula) (max (vrFW la.formula)
        (max (lookupStats stats p).maxWidth (lookupStats stats q).maxWidth))),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hsa, hsb, pwl, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_intro {db : PTree CheckedLine} {pH pB idx : Nat}
    {lH lB : CheckedLine}
    (hH : db.get pH = some lH) (hB : db.get pB = some lB) (hisH : lH.isHyp = true) :
    checkStep db idx (.intro pH pB) =
      some ⟨.imp lH.formula lB.formula, eraseAssump pH lB.assumps, false⟩ := by
  simp [checkStep, hH, hB, hisH]

theorem analyzeStep_intro {db : PTree CheckedLine} {stats : PTree LineStats} {pH pB : Nat}
    (out : CheckedLine) (sB : LineStats) {wo : Nat}
    (hsB : stats.get pB = some sB) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.intro pH pB) out true =
      mkStats (1 + sB.nodes) sB.ctxWidth wo sB.maxWidth := by
  unfold analyzeStep
  change (⟨1 + (lookupStats stats pB).nodes, (lookupStats stats pB).ctxWidth,
    max (lookupStats stats pB).ctxWidth (max (vrFW out.formula) (lookupStats stats pB).maxWidth),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hsB, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_both {db : PTree CheckedLine} {pA pB idx : Nat} {lA lB : CheckedLine}
    (hA : db.get pA = some lA) (hB : db.get pB = some lB) :
    checkStep db idx (.both pA pB) =
      some ⟨.and lA.formula lB.formula, mergeAssumps lA.assumps lB.assumps, false⟩ := by
  simp [checkStep, hA, hB]

theorem analyzeStep_both {db : PTree CheckedLine} {stats : PTree LineStats} {pA pB : Nat}
    (out : CheckedLine) (sA sB : LineStats) {wo : Nat}
    (hsA : stats.get pA = some sA) (hsB : stats.get pB = some sB)
    (pwo : vrFW out.formula = wo) (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.both pA pB) out true =
      mkStats (1 + sA.nodes + sB.nodes) (sA.ctxWidth + sB.ctxWidth) wo
        (max sA.maxWidth sB.maxWidth) := by
  unfold analyzeStep
  change (⟨1 + (lookupStats stats pA).nodes + (lookupStats stats pB).nodes,
    (lookupStats stats pA).ctxWidth + (lookupStats stats pB).ctxWidth,
    max ((lookupStats stats pA).ctxWidth + (lookupStats stats pB).ctxWidth)
      (max (vrFW out.formula) (max (lookupStats stats pA).maxWidth (lookupStats stats pB).maxWidth)),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hsA, hsB, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_left {db : PTree CheckedLine} {p idx : Nat}
    {lp : CheckedLine} {a b : ProtocolC.VerifiedReplay.Formula}
    (hp : db.get p = some lp) (hf : lp.formula = .and a b) :
    checkStep db idx (.left p) = some ⟨a, lp.assumps, false⟩ := by
  simp [checkStep, hp, hf]

theorem analyzeStep_left {db : PTree CheckedLine} {stats : PTree LineStats} {p : Nat}
    (lp out : CheckedLine) (sp : LineStats) {wl wo : Nat}
    (hp : db.get p = some lp) (hsp : stats.get p = some sp)
    (pwl : vrFW lp.formula = wl) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.left p) out true =
      mkStats (1 + sp.nodes) sp.ctxWidth wo (max wl sp.maxWidth) := by
  unfold analyzeStep
  simp only [hp]
  change (⟨1 + (lookupStats stats p).nodes, (lookupStats stats p).ctxWidth,
    max (lookupStats stats p).ctxWidth
      (max (vrFW out.formula) (max (vrFW lp.formula) (lookupStats stats p).maxWidth)),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hsp, pwl, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_right {db : PTree CheckedLine} {p idx : Nat}
    {lp : CheckedLine} {a b : ProtocolC.VerifiedReplay.Formula}
    (hp : db.get p = some lp) (hf : lp.formula = .and a b) :
    checkStep db idx (.right p) = some ⟨b, lp.assumps, false⟩ := by
  simp [checkStep, hp, hf]

theorem analyzeStep_right {db : PTree CheckedLine} {stats : PTree LineStats} {p : Nat}
    (lp out : CheckedLine) (sp : LineStats) {wl wo : Nat}
    (hp : db.get p = some lp) (hsp : stats.get p = some sp)
    (pwl : vrFW lp.formula = wl) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.right p) out true =
      mkStats (1 + sp.nodes) sp.ctxWidth wo (max wl sp.maxWidth) := by
  unfold analyzeStep
  simp only [hp]
  change (⟨1 + (lookupStats stats p).nodes, (lookupStats stats p).ctxWidth,
    max (lookupStats stats p).ctxWidth
      (max (vrFW out.formula) (max (vrFW lp.formula) (lookupStats stats p).maxWidth)),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hsp, pwl, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_orleft {db : PTree CheckedLine} {p idx : Nat}
    {lp : CheckedLine} (other : ProtocolC.VerifiedReplay.Formula)
    (hp : db.get p = some lp) :
    checkStep db idx (.orleft p other) = some ⟨.or lp.formula other, lp.assumps, false⟩ := by
  simp [checkStep, hp]

theorem analyzeStep_orleft {db : PTree CheckedLine} {stats : PTree LineStats} {p : Nat}
    (other : ProtocolC.VerifiedReplay.Formula) (out : CheckedLine) (sp : LineStats) {wo : Nat}
    (hsp : stats.get p = some sp) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.orleft p other) out true =
      mkStats (1 + sp.nodes) sp.ctxWidth wo sp.maxWidth := by
  unfold analyzeStep
  change (⟨1 + (lookupStats stats p).nodes, (lookupStats stats p).ctxWidth,
    max (lookupStats stats p).ctxWidth (max (vrFW out.formula) (lookupStats stats p).maxWidth),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hsp, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_orright {db : PTree CheckedLine} {p idx : Nat}
    {lp : CheckedLine} (other : ProtocolC.VerifiedReplay.Formula)
    (hp : db.get p = some lp) :
    checkStep db idx (.orright p other) = some ⟨.or other lp.formula, lp.assumps, false⟩ := by
  simp [checkStep, hp]

theorem analyzeStep_orright {db : PTree CheckedLine} {stats : PTree LineStats} {p : Nat}
    (other : ProtocolC.VerifiedReplay.Formula) (out : CheckedLine) (sp : LineStats) {wo : Nat}
    (hsp : stats.get p = some sp) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.orright p other) out true =
      mkStats (1 + sp.nodes) sp.ctxWidth wo sp.maxWidth := by
  unfold analyzeStep
  change (⟨1 + (lookupStats stats p).nodes, (lookupStats stats p).ctxWidth,
    max (lookupStats stats p).ctxWidth (max (vrFW out.formula) (lookupStats stats p).maxWidth),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hsp, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_cases {db : PTree CheckedLine} {pOr pHL pRL pHR pRR idx : Nat}
    {lOr lHL lRL lHR lRR : CheckedLine}
    (hOr : db.get pOr = some lOr) (hHL : db.get pHL = some lHL) (hRL : db.get pRL = some lRL)
    (hHR : db.get pHR = some lHR) (hRR : db.get pRR = some lRR)
    (hisHL : lHL.isHyp = true) (hisHR : lHR.isHyp = true)
    (hfor : lOr.formula = .or lHL.formula lHR.formula) (hfeq : lRL.formula = lRR.formula) :
    checkStep db idx (.cases pOr pHL pRL pHR pRR) =
      some ⟨lRL.formula, mergeAssumps lOr.assumps
        (mergeAssumps (eraseAssump pHL lRL.assumps) (eraseAssump pHR lRR.assumps)), false⟩ := by
  simp [checkStep, hOr, hHL, hRL, hHR, hRR, hisHL, hisHR, hfor, hfeq]

theorem analyzeStep_cases {db : PTree CheckedLine} {stats : PTree LineStats}
    {pOr pHL pRL pHR pRR : Nat}
    (lOr out : CheckedLine) (s0 s1 s2 : LineStats) {wOr wo : Nat}
    (hOr : db.get pOr = some lOr) (hs0 : stats.get pOr = some s0)
    (hs1 : stats.get pRL = some s1) (hs2 : stats.get pRR = some s2)
    (pwOr : vrFW lOr.formula = wOr) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.cases pOr pHL pRL pHR pRR) out true =
      mkStats (1 + s0.nodes + s1.nodes + s2.nodes) (s0.ctxWidth + s1.ctxWidth + s2.ctxWidth) wo
        (max wOr (max s0.maxWidth (max s1.maxWidth s2.maxWidth))) := by
  unfold analyzeStep
  simp only [hOr]
  change (⟨1 + (lookupStats stats pOr).nodes + (lookupStats stats pRL).nodes + (lookupStats stats pRR).nodes,
    (lookupStats stats pOr).ctxWidth + (lookupStats stats pRL).ctxWidth + (lookupStats stats pRR).ctxWidth,
    max ((lookupStats stats pOr).ctxWidth + (lookupStats stats pRL).ctxWidth + (lookupStats stats pRR).ctxWidth)
      (max (vrFW out.formula) (max (vrFW lOr.formula)
        (max (lookupStats stats pOr).maxWidth
          (max (lookupStats stats pRL).maxWidth (lookupStats stats pRR).maxWidth)))),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hs0, hs1, hs2, pwOr, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_explode {db : PTree CheckedLine} {pP pN idx : Nat}
    {lP lN : CheckedLine} (f : ProtocolC.VerifiedReplay.Formula)
    (hP : db.get pP = some lP) (hN : db.get pN = some lN) (hfn : lN.formula = .not lP.formula) :
    checkStep db idx (.explode pP pN f) =
      some ⟨f, mergeAssumps lP.assumps lN.assumps, false⟩ := by
  simp [checkStep, hP, hN, hfn]

theorem analyzeStep_explode {db : PTree CheckedLine} {stats : PTree LineStats} {pP pN : Nat}
    (f : ProtocolC.VerifiedReplay.Formula) (lP out : CheckedLine) (s1 s2 : LineStats) {wP wo : Nat}
    (hP : db.get pP = some lP) (hs1 : stats.get pP = some s1) (hs2 : stats.get pN = some s2)
    (pwP : vrFW lP.formula = wP) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.explode pP pN f) out true =
      mkStats (1 + s1.nodes + s2.nodes) (s1.ctxWidth + s2.ctxWidth) wo
        (max wP (max s1.maxWidth s2.maxWidth)) := by
  unfold analyzeStep
  simp only [hP]
  change (⟨1 + (lookupStats stats pP).nodes + (lookupStats stats pN).nodes,
    (lookupStats stats pP).ctxWidth + (lookupStats stats pN).ctxWidth,
    max ((lookupStats stats pP).ctxWidth + (lookupStats stats pN).ctxWidth)
      (max (vrFW out.formula) (max (vrFW lP.formula)
        (max (lookupStats stats pP).maxWidth (lookupStats stats pN).maxWidth))),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hs1, hs2, pwP, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_notintro {db : PTree CheckedLine} {pH pP pN idx : Nat}
    {lH lP lN : CheckedLine}
    (hH : db.get pH = some lH) (hP : db.get pP = some lP) (hN : db.get pN = some lN)
    (hisH : lH.isHyp = true) (hfn : lN.formula = .not lP.formula) :
    checkStep db idx (.notintro pH pP pN) =
      some ⟨.not lH.formula, eraseAssump pH (mergeAssumps lP.assumps lN.assumps), false⟩ := by
  simp [checkStep, hH, hP, hN, hisH, hfn]

theorem analyzeStep_notintro {db : PTree CheckedLine} {stats : PTree LineStats} {pH pP pN : Nat}
    (lP out : CheckedLine) (s1 s2 : LineStats) {wP wo : Nat}
    (hP : db.get pP = some lP) (hs1 : stats.get pP = some s1) (hs2 : stats.get pN = some s2)
    (pwP : vrFW lP.formula = wP) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.notintro pH pP pN) out true =
      mkStats (1 + s1.nodes + s2.nodes) (s1.ctxWidth + s2.ctxWidth) wo
        (max wP (max s1.maxWidth s2.maxWidth)) := by
  unfold analyzeStep
  simp only [hP]
  change (⟨1 + (lookupStats stats pP).nodes + (lookupStats stats pN).nodes,
    (lookupStats stats pP).ctxWidth + (lookupStats stats pN).ctxWidth,
    max ((lookupStats stats pP).ctxWidth + (lookupStats stats pN).ctxWidth)
      (max (vrFW out.formula) (max (vrFW lP.formula)
        (max (lookupStats stats pP).maxWidth (lookupStats stats pN).maxWidth))),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hs1, hs2, pwP, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_em (db : PTree CheckedLine) (idx : Nat) (f : ProtocolC.VerifiedReplay.Formula) :
    checkStep db idx (.em f) = some ⟨.or f (.not f), [], false⟩ := rfl

theorem analyzeStep_em (db : PTree CheckedLine) (stats : PTree LineStats)
    (f : ProtocolC.VerifiedReplay.Formula) (out : CheckedLine) {wo : Nat}
    (pwo : vrFW out.formula = wo) (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.em f) out true = mkStats 1 2 wo 0 := by
  unfold analyzeStep
  change (⟨1, 2, max 2 (max (vrFW out.formula) 0), true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [pwo, hns, mkStats, Bool.true_and]

/-! ### 4C. Quantifier, Comprehension, Substitution, Induction & PA Axiom Rules
    (`genN`, `genS`, `specS`, `witnessN`, `witnessS`, `openN`, `openS`,
     `subst`, `ind`, `reflex`, `comp`, `addzero`, `addsucc`, `mulzero`, `mulsucc`, `succinj`, `succnonzero`) -/

theorem checkStep_genN {db : PTree CheckedLine} {p idx x : Nat} {lp : CheckedLine}
    (hp : db.get p = some lp) (hf : freshAssumpsN x lp.assumps = true) :
    checkStep db idx (.genN p x) = some ⟨.allN x lp.formula, lp.assumps, false⟩ := by
  simp [checkStep, hp, hf]

theorem analyzeStep_genN {db : PTree CheckedLine} {stats : PTree LineStats} {p x : Nat}
    (out : CheckedLine) (sp : LineStats) {wo : Nat}
    (hsp : stats.get p = some sp) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.genN p x) out true =
      mkStats (1 + sp.nodes) sp.ctxWidth wo (max x sp.maxWidth) := by
  unfold analyzeStep
  change (⟨1 + (lookupStats stats p).nodes, (lookupStats stats p).ctxWidth,
    max (lookupStats stats p).ctxWidth (max (vrFW out.formula) (max x (lookupStats stats p).maxWidth)),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hsp, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_genS {db : PTree CheckedLine} {p idx X : Nat} {lp : CheckedLine}
    (hp : db.get p = some lp) (hf : freshAssumpsS X lp.assumps = true) :
    checkStep db idx (.genS p X) = some ⟨.allS X lp.formula, lp.assumps, false⟩ := by
  simp [checkStep, hp, hf]

theorem analyzeStep_genS {db : PTree CheckedLine} {stats : PTree LineStats} {p X : Nat}
    (out : CheckedLine) (sp : LineStats) {wo : Nat}
    (hsp : stats.get p = some sp) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.genS p X) out true =
      mkStats (1 + sp.nodes) sp.ctxWidth wo (max X sp.maxWidth) := by
  unfold analyzeStep
  change (⟨1 + (lookupStats stats p).nodes, (lookupStats stats p).ctxWidth,
    max (lookupStats stats p).ctxWidth (max (vrFW out.formula) (max X (lookupStats stats p).maxWidth)),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hsp, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_specS {db : PTree CheckedLine} {p idx X Y : Nat}
    {lp : CheckedLine} {body out : ProtocolC.VerifiedReplay.Formula}
    (hp : db.get p = some lp) (hf : lp.formula = .allS X body)
    (hsub : body.substS X Y = some out) :
    checkStep db idx (.specS p Y) = some ⟨out, lp.assumps, false⟩ := by
  simp [checkStep, hp, hf, hsub]

theorem analyzeStep_specS {db : PTree CheckedLine} {stats : PTree LineStats} {p Y : Nat}
    (lp out : CheckedLine) (sp : LineStats) {wl wo : Nat}
    (hp : db.get p = some lp) (hsp : stats.get p = some sp)
    (pwl : vrFW lp.formula = wl) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.specS p Y) out true =
      mkStats (1 + sp.nodes) sp.ctxWidth wo (max wl (max Y sp.maxWidth)) := by
  unfold analyzeStep
  simp only [hp]
  change (⟨1 + (lookupStats stats p).nodes, (lookupStats stats p).ctxWidth,
    max (lookupStats stats p).ctxWidth
      (max (vrFW out.formula) (max (vrFW lp.formula) (max Y (lookupStats stats p).maxWidth))),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hsp, pwl, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_witnessN {db : PTree CheckedLine} {p idx x : Nat}
    {lF : CheckedLine} {matrix : ProtocolC.VerifiedReplay.Formula}
    {t : ProtocolC.VerifiedReplay.Term}
    (hp : db.get p = some lF) (hsub : matrix.substN x t = some lF.formula) :
    checkStep db idx (.witnessN p x matrix t) = some ⟨.exN x matrix, lF.assumps, false⟩ := by
  simp [checkStep, hp, hsub]

theorem analyzeStep_witnessN {db : PTree CheckedLine} {stats : PTree LineStats} {p x : Nat}
    (matrix : ProtocolC.VerifiedReplay.Formula) (t : ProtocolC.VerifiedReplay.Term)
    (out : CheckedLine) (sp : LineStats) {wo wt : Nat}
    (hsp : stats.get p = some sp) (pwo : vrFW out.formula = wo) (pwt : vrW t = wt)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.witnessN p x matrix t) out true =
      mkStats (1 + sp.nodes) sp.ctxWidth wo (max wt sp.maxWidth) := by
  unfold analyzeStep
  change (⟨1 + (lookupStats stats p).nodes, (lookupStats stats p).ctxWidth,
    max (lookupStats stats p).ctxWidth (max (vrFW out.formula) (max (vrW t) (lookupStats stats p).maxWidth)),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hsp, pwo, pwt, hns, mkStats, Bool.true_and]

theorem checkStep_witnessS {db : PTree CheckedLine} {p idx X Y : Nat}
    {lF : CheckedLine} {matrix : ProtocolC.VerifiedReplay.Formula}
    (hp : db.get p = some lF) (hsub : matrix.substS X Y = some lF.formula) :
    checkStep db idx (.witnessS p X matrix Y) = some ⟨.exS X matrix, lF.assumps, false⟩ := by
  simp [checkStep, hp, hsub]

theorem analyzeStep_witnessS {db : PTree CheckedLine} {stats : PTree LineStats} {p X Y : Nat}
    (matrix : ProtocolC.VerifiedReplay.Formula) (out : CheckedLine) (sp : LineStats) {wo : Nat}
    (hsp : stats.get p = some sp) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.witnessS p X matrix Y) out true =
      mkStats (1 + sp.nodes) sp.ctxWidth wo (max Y sp.maxWidth) := by
  unfold analyzeStep
  change (⟨1 + (lookupStats stats p).nodes, (lookupStats stats p).ctxWidth,
    max (lookupStats stats p).ctxWidth (max (vrFW out.formula) (max Y (lookupStats stats p).maxWidth)),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hsp, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_openN {db : PTree CheckedLine} {pEx pH pC idx x eigen : Nat}
    {lEx lH lC : CheckedLine} {body : ProtocolC.VerifiedReplay.Formula}
    (hEx : db.get pEx = some lEx) (hH : db.get pH = some lH) (hC : db.get pC = some lC)
    (hfEx : lEx.formula = .exN x body) (hisH : lH.isHyp = true)
    (hsub : body.substN x (.var eigen) = some lH.formula)
    (hfreeEx : (ProtocolC.VerifiedReplay.Formula.exN x body).hasFreeN eigen = false)
    (hfreeC : lC.formula.hasFreeN eigen = false)
    (hfresh : freshAssumpsN eigen (mergeAssumps lEx.assumps (eraseAssump pH lC.assumps)) = true) :
    checkStep db idx (.openN pEx pH pC eigen) =
      some ⟨lC.formula, mergeAssumps lEx.assumps (eraseAssump pH lC.assumps), false⟩ := by
  simp [checkStep, hEx, hH, hC, hfEx, hisH, hsub, hfreeEx, hfreeC, hfresh]

theorem analyzeStep_openN {db : PTree CheckedLine} {stats : PTree LineStats} {pEx pH pC eigen : Nat}
    (lEx out : CheckedLine) (s1 s2 : LineStats) {wEx wo : Nat}
    (hEx : db.get pEx = some lEx) (hs1 : stats.get pEx = some s1) (hs2 : stats.get pC = some s2)
    (pwEx : vrFW lEx.formula = wEx) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.openN pEx pH pC eigen) out true =
      mkStats (1 + s1.nodes + s2.nodes) (s1.ctxWidth + s2.ctxWidth) wo
        (max eigen (max wEx (max s1.maxWidth s2.maxWidth))) := by
  unfold analyzeStep
  simp only [hEx]
  change (⟨1 + (lookupStats stats pEx).nodes + (lookupStats stats pC).nodes,
    (lookupStats stats pEx).ctxWidth + (lookupStats stats pC).ctxWidth,
    max ((lookupStats stats pEx).ctxWidth + (lookupStats stats pC).ctxWidth)
      (max (vrFW out.formula) (max eigen (max (vrFW lEx.formula)
        (max (lookupStats stats pEx).maxWidth (lookupStats stats pC).maxWidth)))),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hs1, hs2, pwEx, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_openS {db : PTree CheckedLine} {pEx pH pC idx X eigen : Nat}
    {lEx lH lC : CheckedLine} {body : ProtocolC.VerifiedReplay.Formula}
    (hEx : db.get pEx = some lEx) (hH : db.get pH = some lH) (hC : db.get pC = some lC)
    (hfEx : lEx.formula = .exS X body) (hisH : lH.isHyp = true)
    (hsub : body.substS X eigen = some lH.formula)
    (hfreeEx : (ProtocolC.VerifiedReplay.Formula.exS X body).hasFreeS eigen = false)
    (hfreeC : lC.formula.hasFreeS eigen = false)
    (hfresh : freshAssumpsS eigen (mergeAssumps lEx.assumps (eraseAssump pH lC.assumps)) = true) :
    checkStep db idx (.openS pEx pH pC eigen) =
      some ⟨lC.formula, mergeAssumps lEx.assumps (eraseAssump pH lC.assumps), false⟩ := by
  simp [checkStep, hEx, hH, hC, hfEx, hisH, hsub, hfreeEx, hfreeC, hfresh]

theorem analyzeStep_openS {db : PTree CheckedLine} {stats : PTree LineStats} {pEx pH pC eigen : Nat}
    (lEx out : CheckedLine) (s1 s2 : LineStats) {wEx wo : Nat}
    (hEx : db.get pEx = some lEx) (hs1 : stats.get pEx = some s1) (hs2 : stats.get pC = some s2)
    (pwEx : vrFW lEx.formula = wEx) (pwo : vrFW out.formula = wo)
    (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.openS pEx pH pC eigen) out true =
      mkStats (1 + s1.nodes + s2.nodes) (s1.ctxWidth + s2.ctxWidth) wo
        (max eigen (max wEx (max s1.maxWidth s2.maxWidth))) := by
  unfold analyzeStep
  simp only [hEx]
  change (⟨1 + (lookupStats stats pEx).nodes + (lookupStats stats pC).nodes,
    (lookupStats stats pEx).ctxWidth + (lookupStats stats pC).ctxWidth,
    max ((lookupStats stats pEx).ctxWidth + (lookupStats stats pC).ctxWidth)
      (max (vrFW out.formula) (max eigen (max (vrFW lEx.formula)
        (max (lookupStats stats pEx).maxWidth (lookupStats stats pC).maxWidth)))),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hs1, hs2, pwEx, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_subst {db : PTree CheckedLine} {pEq pP idx x : Nat}
    {lE lP : CheckedLine} {s t : ProtocolC.VerifiedReplay.Term}
    {tmpl after : ProtocolC.VerifiedReplay.Formula}
    (hE : db.get pEq = some lE) (hP : db.get pP = some lP)
    (hfE : lE.formula = .eq s t)
    (hsub1 : tmpl.substN x s = some lP.formula) (hsub2 : tmpl.substN x t = some after) :
    checkStep db idx (.subst pEq pP x tmpl) =
      some ⟨after, mergeAssumps lE.assumps lP.assumps, false⟩ := by
  simp [checkStep, hE, hP, hfE, hsub1, hsub2]

theorem analyzeStep_subst {db : PTree CheckedLine} {stats : PTree LineStats} {pEq pP x : Nat}
    (lE lP out : CheckedLine) (sE sP : LineStats)
    (s t : ProtocolC.VerifiedReplay.Term) (tmpl : ProtocolC.VerifiedReplay.Formula)
    {ws wt wm wP wo : Nat}
    (hE : db.get pEq = some lE) (hP : db.get pP = some lP)
    (hsE : stats.get pEq = some sE) (hsP : stats.get pP = some sP)
    (hfE : lE.formula = .eq s t)
    (pws : vrW s = ws) (pwt : vrW t = wt) (pwm : vrFW tmpl = wm)
    (pwP : vrFW lP.formula = wP) (pwo : vrFW out.formula = wo)
    (hnsO : cleanForm out.formula = true) (hnsM : cleanForm tmpl = true) :
    analyzeStep db stats (.subst pEq pP x tmpl) out true =
      mkStats (1 + sE.nodes + sP.nodes) (sE.ctxWidth + sP.ctxWidth) wo
        (max x (max ws (max wt (max wm (max wP (max sE.maxWidth sP.maxWidth)))))) := by
  unfold analyzeStep
  simp only [hE, hP, hfE]
  change (⟨1 + (lookupStats stats pEq).nodes + (lookupStats stats pP).nodes,
    (lookupStats stats pEq).ctxWidth + (lookupStats stats pP).ctxWidth,
    max ((lookupStats stats pEq).ctxWidth + (lookupStats stats pP).ctxWidth)
      (max (vrFW out.formula) (max x (max (vrW s) (max (vrW t) (max (vrFW tmpl)
        (max (vrFW lP.formula)
          (max (lookupStats stats pEq).maxWidth (lookupStats stats pP).maxWidth))))))),
    true && cleanForm out.formula && cleanForm tmpl⟩ : LineStats) = _
  simp only [lookupStats, hsE, hsP, pws, pwt, pwm, pwP, pwo, hnsO, hnsM, mkStats, Bool.true_and]

theorem checkStep_ind {db : PTree CheckedLine} {pB pS idx x : Nat}
    {lB lS : CheckedLine} {matrix nextF : ProtocolC.VerifiedReplay.Formula}
    (hB : db.get pB = some lB) (hS : db.get pS = some lS)
    (hfresh : freshAssumpsN x (mergeAssumps lB.assumps lS.assumps) = true)
    (hsub0 : matrix.substN x .zero = some lB.formula)
    (hsub1 : matrix.substN x (.succ (.var x)) = some nextF)
    (hfS : lS.formula = .allN x (.imp matrix nextF)) :
    checkStep db idx (.ind pB pS x matrix) =
      some ⟨.allN x matrix, mergeAssumps lB.assumps lS.assumps, false⟩ := by
  simp [checkStep, hB, hS, hfresh, hsub0, hsub1, hfS]

theorem analyzeStep_ind {db : PTree CheckedLine} {stats : PTree LineStats} {pB pS x : Nat}
    (matrix : ProtocolC.VerifiedReplay.Formula) (out : CheckedLine) (sB sS : LineStats)
    {wm w0 w1 wo : Nat}
    (hsB : stats.get pB = some sB) (hsS : stats.get pS = some sS)
    (pwm : vrFW matrix = wm)
    (pw0 : nnfLen (substNNF x .zero (nnf (vrFormToTC matrix) .pos)) = w0)
    (pw1 : nnfLen (substNNF x (.succ (.var x)) (nnf (vrFormToTC matrix) .pos)) = w1)
    (pwo : vrFW out.formula = wo) (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.ind pB pS x matrix) out true =
      mkStats (1 + sB.nodes + sS.nodes) (sB.ctxWidth + sS.ctxWidth) wo
        (max x (max wm (max w0 (max w1 (max sB.maxWidth sS.maxWidth))))) := by
  unfold analyzeStep
  change (⟨1 + (lookupStats stats pB).nodes + (lookupStats stats pS).nodes,
    (lookupStats stats pB).ctxWidth + (lookupStats stats pS).ctxWidth,
    max ((lookupStats stats pB).ctxWidth + (lookupStats stats pS).ctxWidth)
      (max (vrFW out.formula) (max x (max (vrFW matrix)
        (max (nnfLen (substNNF x .zero (nnf (vrFormToTC matrix) .pos)))
          (max (nnfLen (substNNF x (.succ (.var x)) (nnf (vrFormToTC matrix) .pos)))
            (max (lookupStats stats pB).maxWidth (lookupStats stats pS).maxWidth)))))),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [lookupStats, hsB, hsS, pwm, pw0, pw1, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_reflex (db : PTree CheckedLine) (idx : Nat) (t : ProtocolC.VerifiedReplay.Term) :
    checkStep db idx (.reflex t) = some ⟨.eq t t, [], false⟩ := rfl

theorem analyzeStep_reflex (db : PTree CheckedLine) (stats : PTree LineStats)
    (t : ProtocolC.VerifiedReplay.Term) (out : CheckedLine) {wt : Nat}
    (hfo : out.formula = .eq t t) (pwt : vrW t = wt) :
    analyzeStep db stats (.reflex t) out true = mkStats 1 2 (1 + wt + wt) wt := by
  unfold analyzeStep
  simp only [hfo, vrFormToTC, asciiLen]
  change mkStats 1 2 (1 + vrW t + vrW t) (vrW t) = _
  simp only [pwt]

theorem checkStep_comp (db : PTree CheckedLine) (idx x U : Nat)
    (matrix : ProtocolC.VerifiedReplay.Formula)
    (hU : matrix.hasVarS U = false) (hA : matrix.isArith = true) :
    checkStep db idx (.comp x matrix U) =
      some ⟨.exS U (.allN x (.and (.imp matrix (.mem (.var x) U))
                                  (.imp (.mem (.var x) U) matrix))), [], false⟩ := by
  simp [checkStep, compFormula, hU, hA]

theorem analyzeStep_comp (db : PTree CheckedLine) (stats : PTree LineStats) (x U : Nat)
    (matrix : ProtocolC.VerifiedReplay.Formula) (out : CheckedLine) {wm wo : Nat}
    (pwm : vrFW matrix = wm) (pwo : vrFW out.formula = wo) (hns : cleanForm out.formula = true) :
    analyzeStep db stats (.comp x matrix U) out true =
      mkStats 1 2 wo (max x (max wm U)) := by
  unfold analyzeStep
  change (⟨1, 2, max 2 (max (vrFW out.formula) (max x (max (vrFW matrix) U))),
    true && cleanForm out.formula && true⟩ : LineStats) = _
  simp only [pwm, pwo, hns, mkStats, Bool.true_and]

theorem checkStep_addzero (db : PTree CheckedLine) (idx : Nat) :
    checkStep db idx .addzero = some ⟨paAddZero, [], false⟩ := rfl
theorem checkStep_addsucc (db : PTree CheckedLine) (idx : Nat) :
    checkStep db idx .addsucc = some ⟨paAddSucc, [], false⟩ := rfl
theorem checkStep_mulzero (db : PTree CheckedLine) (idx : Nat) :
    checkStep db idx .mulzero = some ⟨paMulZero, [], false⟩ := rfl
theorem checkStep_mulsucc (db : PTree CheckedLine) (idx : Nat) :
    checkStep db idx .mulsucc = some ⟨paMulSucc, [], false⟩ := rfl
theorem checkStep_succinj (db : PTree CheckedLine) (idx : Nat) :
    checkStep db idx .succinj = some ⟨paSuccInj, [], false⟩ := rfl
theorem checkStep_succnonzero (db : PTree CheckedLine) (idx : Nat) :
    checkStep db idx .succnonzero = some ⟨paSuccNonZero, [], false⟩ := rfl

theorem analyzeStep_addzero (db : PTree CheckedLine) (stats : PTree LineStats) :
    analyzeStep db stats .addzero ⟨paAddZero, [], false⟩ true = ⟨1, 2, 70, true⟩ := rfl
theorem analyzeStep_addsucc (db : PTree CheckedLine) (stats : PTree LineStats) :
    analyzeStep db stats .addsucc ⟨paAddSucc, [], false⟩ true = ⟨1, 2, 142, true⟩ := rfl
theorem analyzeStep_mulzero (db : PTree CheckedLine) (stats : PTree LineStats) :
    analyzeStep db stats .mulzero ⟨paMulZero, [], false⟩ true = ⟨1, 2, 49, true⟩ := rfl
theorem analyzeStep_mulsucc (db : PTree CheckedLine) (stats : PTree LineStats) :
    analyzeStep db stats .mulsucc ⟨paMulSucc, [], false⟩ true = ⟨1, 2, 164, true⟩ := rfl
theorem analyzeStep_succinj (db : PTree CheckedLine) (stats : PTree LineStats) :
    analyzeStep db stats .succinj ⟨paSuccInj, [], false⟩ true = ⟨1, 2, 142, true⟩ := rfl
theorem analyzeStep_succnonzero (db : PTree CheckedLine) (stats : PTree LineStats) :
    analyzeStep db stats .succnonzero ⟨paSuccNonZero, [], false⟩ true = ⟨1, 2, 49, true⟩ := rfl

/-! ## Section 5. Generic Verified `power -> K2` Modular `CertRW` / `RWProof` Compiler & Budget Bridge -/

/-- Exact `bc11c4cf` `63,358`-row `power -> K2` target-calculus tariff:
    `10,283,278 * localStepCap 1,597,453,747 < 2^161`. -/
def powerToK2NodesCap : Nat := 10283278
def powerToK2WidthCap : Nat := 1597453747
def powerToK2Tariff : Nat := 2194293496629744736381874269105044513411141402624

theorem powerToK2Tariff_eq :
    powerToK2NodesCap * localStepCap powerToK2WidthCap = powerToK2Tariff := rfl

theorem powerToK2Tariff_lt_pow161 : powerToK2Tariff < 2 ^ 161 := by decide

/-- Exact `bc11c4cf` `77,221`-row single-wire normalized `N2` (`eff5a00a...`) tariff:
    `16,844,590 * localStepCap 13,437,048,963 < 2^174`. -/
def singleWireN2NodesCap : Nat := 16844590
def singleWireN2WidthCap : Nat := 13437048963
def singleWireN2Tariff : Nat := 17993928169910061446118125465497318237522259763200000

theorem singleWireN2Tariff_eq :
    singleWireN2NodesCap * localStepCap singleWireN2WidthCap = singleWireN2Tariff := rfl

theorem singleWireN2Tariff_lt_pow174 : singleWireN2Tariff < 2 ^ 174 := by decide

/-- Exact Phase 16 modular portfolio accounting (matching `tree3-gram-original-portfolio-projected-cost.json`):
    subtotal of all `18` certified non-`K2` tickets + `power -> K2` (`powerToK2Tariff`) + `K2cut`. -/
def phase16NonK2Subtotal : Nat := 13609204796689878882932260608101285103901263066362
def phase16K2CutNominal : Nat := 14941813081
def phase16PowerSupplierBudget : Nat := 503943080908648414085490238664269029504
def phase16ModularTotal : Nat := 15803498293319623619314134877206329617327346282067

theorem phase16ModularTotal_eq :
    phase16NonK2Subtotal + powerToK2Tariff + phase16K2CutNominal = phase16ModularTotal := rfl

theorem phase16ModularTotal_lt_pow164 : phase16ModularTotal < 2 ^ 164 := by decide

/-- Conservative Protocol C `cutMPOverhead` ceiling for `power` (`asciiLen = 718,359`) and
    `K2` (`asciiLen = 43,953,122`): `nnfLen (nnf f .pos) ≤ 2 * asciiLen f`, so
    `cutMPOverhead power K2 ≤ 32 * (2 * 718359 + 2 * 43953122 + 4)^2 < 2^58`. -/
def powerToK2CutMPOverheadCap : Nat :=
  32 * (2 * 718359 + 2 * 43953122 + 4) ^ 2

theorem powerToK2CutMPOverheadCap_lt_pow58 : powerToK2CutMPOverheadCap < 2 ^ 58 := by decide

theorem phase16ModularWithRwCutMP_lt_pow164 :
    phase16NonK2Subtotal + powerToK2Tariff + powerToK2CutMPOverheadCap < 2 ^ 164 := by decide

theorem powerToK2Spliced_lt_pow161 :
    powerToK2Tariff + phase16PowerSupplierBudget + powerToK2CutMPOverheadCap < 2 ^ 161 := by decide

/-- **Generic Modular `power -> K2` Certified Compiler Theorem (`compilePowerToK2_certified`)**:
    ANY `VerifiedReplay.DedDAG` with `analyzeDed dag = some (.imp powerForm k2Form, st)`,
    `st.noShadow = true`, `st.nodes ≤ 10,283,278`, and `st.maxWidth ≤ 1,597,453,747`
    constructively compiles to a literal `checkDomain`-certified `TargetCalculus.RWProof`
    with exact unshared `rwLen ≤ powerToK2Tariff < 2^161 ≤ tower 5 < tower 1000`. -/
def compilePowerToK2_certified
    (dag : DedDAG) (powerForm k2Form : ProtocolC.VerifiedReplay.Formula) (st : LineStats)
    (hA : analyzeDed dag = some (.imp powerForm k2Form, st))
    (hNS : st.noShadow = true)
    (hNodes : st.nodes ≤ powerToK2NodesCap)
    (hWidth : st.maxWidth ≤ powerToK2WidthCap) :
    { p : RWProof [nnf (vrFormToTC (.imp powerForm k2Form)) .pos] //
        checkDomain p ∧
        rwLen p ≤ powerToK2Tariff ∧
        rwLen p < 2 ^ 161 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧
        rwLen p < ProtocolC.ReceiptComposition.tower 1000 } :=
  let cert := compileAnalyzedDed_certified_below_tower_1000 dag (.imp powerForm k2Form) st hA hNS
    (s := 24) (w := 31)
    (Nat.lt_of_le_of_lt hNodes (by decide))
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right hWidth 64) (by decide))
    (by decide)
  have hTariff : rwLen cert.1 ≤ powerToK2Tariff := by
    have h1 : st.nodes * localStepCap st.maxWidth ≤ powerToK2NodesCap * localStepCap powerToK2WidthCap :=
      Nat.le_trans
        (Nat.mul_le_mul_left st.nodes (CertifiedShardCompilation.localStepCap_mono hWidth))
        (Nat.mul_le_mul_right (localStepCap powerToK2WidthCap) hNodes)
    exact Nat.le_trans cert.2.2.1 (powerToK2Tariff_eq ▸ h1)
  ⟨cert.1,
   cert.2.1,
   hTariff,
   Nat.lt_of_le_of_lt hTariff powerToK2Tariff_lt_pow161,
   cert.2.2.2.1,
   Nat.lt_of_le_of_lt cert.2.2.2.1 tower_5_lt_tower_1000⟩

/-- **One-Shot Prefix-Trace → Certified `power -> K2` Compiler Theorem**:
    Directly chains `analyzeDed_of_prefix_all` into `compilePowerToK2_certified`. -/
def compilePowerToK2_from_prefix_certified
    (fullD : PTree CheckedLine) (fullS : PTree LineStats) (dag : DedDAG)
    (powerForm k2Form : ProtocolC.VerifiedReplay.Formula)
    (clLast : CheckedLine) (stLast : LineStats)
    (hne : dag ≠ [])
    (hall : ∀ (k : Nat) (hk : k < dag.length),
      ∃ (cl : CheckedLine) (st : LineStats),
        k < PTree.maxCap ∧
        stepArithInd (dag[k]'hk) = true ∧
        fullD.get k = some cl ∧
        fullS.get k = some st ∧
        checkStep (prefixTree fullD k) k (dag[k]'hk) = some cl ∧
        analyzeStep (prefixTree fullD k) (prefixTree fullS k) (dag[k]'hk) cl true = st ∧
        st.noShadow = true)
    (hDL : fullD.get (dag.length - 1) = some clLast)
    (hSL : fullS.get (dag.length - 1) = some stLast)
    (hclosed : clLast.assumps.isEmpty = true)
    (hForm : clLast.formula = .imp powerForm k2Form)
    (hNS : stLast.noShadow = true)
    (hNodes : stLast.nodes ≤ powerToK2NodesCap)
    (hWidth : stLast.maxWidth ≤ powerToK2WidthCap) :
    { p : RWProof [nnf (vrFormToTC (.imp powerForm k2Form)) .pos] //
        checkDomain p ∧
        rwLen p ≤ powerToK2Tariff ∧
        rwLen p < 2 ^ 161 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧
        rwLen p < ProtocolC.ReceiptComposition.tower 1000 } :=
  compilePowerToK2_certified dag powerForm k2Form stLast
    (hForm ▸ analyzeDed_of_prefix_all fullD fullS dag clLast stLast hne hall hDL hSL hclosed)
    hNS hNodes hWidth

private theorem nnfLen_nnf_le_two_mul_asciiLen (f : Form) :
    ∀ p : Polarity, nnfLen (nnf f p) ≤ 2 * asciiLen f := by
  induction f with
  | eq t1 t2 =>
    intro p; cases p <;> simp [nnf, nnfLen, asciiLen] <;> omega
  | mem t X =>
    intro p; cases p <;> simp [nnf, nnfLen, asciiLen] <;> omega
  | neg a ih =>
    intro p; simp only [nnf, asciiLen]; have := ih p.flip; omega
  | and a b iha ihb | or a b iha ihb =>
    intro p; cases p
    · simp only [nnf, nnfLen, asciiLen]; have ha := iha .pos; have hb := ihb .pos; omega
    · simp only [nnf, nnfLen, asciiLen]; have ha := iha .neg; have hb := ihb .neg; omega
  | imp a b iha ihb =>
    intro p; cases p
    · simp only [nnf, nnfLen, asciiLen]; have ha := iha .neg; have hb := ihb .pos; omega
    · simp only [nnf, nnfLen, asciiLen]; have ha := iha .pos; have hb := ihb .neg; omega
  | all x a ih | ex x a ih | allSet x a ih | exSet x a ih =>
    intro p; cases p
    · simp only [nnf, nnfLen, asciiLen]; have ha := ih .pos; omega
    · simp only [nnf, nnfLen, asciiLen]; have ha := ih .neg; omega

private theorem sq_mono {a b : Nat} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul_right a h) (Nat.mul_le_mul_left b h)

/-- **Certified `power` + `(power -> K2)` → `K2` Cut-Splice Theorem (`splicePowerToK2_certified`)**:
    Splices ANY `checkDomain`-certified `power` proof (`rwLen ≤ B_pow`) with ANY `analyzeDed`-verified
    `power -> K2` `DedDAG` (`st.nodes ≤ 10,283,278`, `st.maxWidth ≤ 1,597,453,747`) via
    `CertifiedShardCompilation.rwCutMP` into a literal closed `TargetCalculus.RWProof` of `K2`
    with `checkDomain`, explicit closed-form `rwLen < 2^161`, and `< tower 5 < tower 1000`! -/
def splicePowerToK2_certified
    (dag : DedDAG) (powerForm k2Form : ProtocolC.VerifiedReplay.Formula) (st : LineStats)
    (hA : analyzeDed dag = some (.imp powerForm k2Form, st))
    (hNS : st.noShadow = true)
    (hNodes : st.nodes ≤ powerToK2NodesCap)
    (hWidth : st.maxWidth ≤ powerToK2WidthCap)
    (hPowLen : vrFW powerForm ≤ 718359)
    (hK2Len : vrFW k2Form ≤ 43953122)
    (pPower : RWProof [nnf (vrFormToTC powerForm) .pos])
    (hPowDom : checkDomain pPower)
    (hPowCost : rwLen pPower ≤ phase16PowerSupplierBudget) :
    { p : RWProof [nnf (vrFormToTC k2Form) .pos] //
        checkDomain p ∧
        rwLen p ≤ powerToK2Tariff + phase16PowerSupplierBudget + powerToK2CutMPOverheadCap ∧
        rwLen p < 2 ^ 161 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧
        rwLen p < ProtocolC.ReceiptComposition.tower 1000 } :=
  let arrow := compilePowerToK2_certified dag powerForm k2Form st hA hNS hNodes hWidth
  let pK2 : RWProof [nnf (vrFormToTC k2Form) .pos] := rwCutMP arrow.1 pPower
  have hDom : checkDomain pK2 := rwCutMP_checkDomain arrow.1 pPower arrow.2.1 hPowDom
  have hCutOv : cutMPOverhead (vrFormToTC powerForm) (vrFormToTC k2Form) ≤ powerToK2CutMPOverheadCap := by
    unfold cutMPOverhead powerToK2CutMPOverheadCap
    have hp1 : nnfLen (nnf (vrFormToTC powerForm) .pos) ≤ 2 * 718359 :=
      Nat.le_trans (nnfLen_nnf_le_two_mul_asciiLen (vrFormToTC powerForm) .pos)
        (Nat.mul_le_mul_left 2 hPowLen)
    have hp2 : nnfLen (nnf (vrFormToTC k2Form) .pos) ≤ 2 * 43953122 :=
      Nat.le_trans (nnfLen_nnf_le_two_mul_asciiLen (vrFormToTC k2Form) .pos)
        (Nat.mul_le_mul_left 2 hK2Len)
    exact Nat.mul_le_mul_left 32 (sq_mono (by omega))
  have hLen : rwLen pK2 ≤ powerToK2Tariff + phase16PowerSupplierBudget + powerToK2CutMPOverheadCap := by
    have hmp : rwLen pK2 ≤ rwLen arrow.1 + rwLen pPower +
        cutMPOverhead (vrFormToTC powerForm) (vrFormToTC k2Form) :=
      rwCutMP_rwLen_le arrow.1 pPower
    have ha := arrow.2.2.1
    omega
  have hLt161 : rwLen pK2 < 2 ^ 161 := Nat.lt_of_le_of_lt hLen powerToK2Spliced_lt_pow161
  have hT5 : rwLen pK2 ≤ ProtocolC.ReceiptComposition.tower 5 :=
    le_tower_5_of_le_pow2 (Nat.le_of_lt hLt161) (by decide)
  ⟨pK2, hDom, hLen, hLt161, hT5, Nat.lt_of_le_of_lt hT5 tower_5_lt_tower_1000⟩

/-- **Single-Wire `77,221`-Row Normalized `N2` (`eff5a00a...`) Certified Compiler Theorem**:
    Compiles any `analyzeDed`-verified single-wire `N2` deduction within the audited `bc11c4cf`
    DP envelope (`nodes ≤ 16,844,590`, `maxWidth ≤ 13,437,048,963`, `noShadow = true`) into a
    literal `checkDomain`-certified `RWProof` with `rwLen ≤ singleWireN2Tariff < 2^174 < tower 5 < tower 1000`. -/
def compileSingleWireN2_certified
    (dag : DedDAG) (n2Form : ProtocolC.VerifiedReplay.Formula) (st : LineStats)
    (hA : analyzeDed dag = some (n2Form, st))
    (hNS : st.noShadow = true)
    (hNodes : st.nodes ≤ singleWireN2NodesCap)
    (hWidth : st.maxWidth ≤ singleWireN2WidthCap) :
    { p : RWProof [nnf (vrFormToTC n2Form) .pos] //
        checkDomain p ∧
        rwLen p ≤ singleWireN2Tariff ∧
        rwLen p < 2 ^ 174 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧
        rwLen p < ProtocolC.ReceiptComposition.tower 1000 } :=
  let cert := compileAnalyzedDed_certified_below_tower_1000 dag n2Form st hA hNS
    (s := 25) (w := 34)
    (Nat.lt_of_le_of_lt hNodes (by decide))
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right hWidth 64) (by decide))
    (by decide)
  have hTariff : rwLen cert.1 ≤ singleWireN2Tariff := by
    have h1 : st.nodes * localStepCap st.maxWidth ≤
        singleWireN2NodesCap * localStepCap singleWireN2WidthCap :=
      Nat.le_trans
        (Nat.mul_le_mul_left st.nodes (CertifiedShardCompilation.localStepCap_mono hWidth))
        (Nat.mul_le_mul_right (localStepCap singleWireN2WidthCap) hNodes)
    exact Nat.le_trans cert.2.2.1 (singleWireN2Tariff_eq ▸ h1)
  ⟨cert.1,
   cert.2.1,
   hTariff,
   Nat.lt_of_le_of_lt hTariff singleWireN2Tariff_lt_pow174,
   cert.2.2.2.1,
   Nat.lt_of_le_of_lt cert.2.2.2.1 tower_5_lt_tower_1000⟩

/-! ## Section 6. Live Kernel Verification on Real `bc11c4cf` Artifacts

Verifies inside Lean `4.30.0-rc2`'s kernel:
  1. The exact `bc11c4cf` `power` antecedent (`f75509`, `308` shared AST nodes,
     physical SHA-256 `d32010cad8fe8effa401c5825b09813630a7258035acd39b0397fb91b7f4568d`):
     closedness (`rfl`), exact unary `asciiLen = 718,359` (via memoized DAG `vrFW_*`
     congruence in milliseconds), and exact zero-shadowing (`cleanForm = true`).
  2. Verbatim `43`-line, `18`-rule closed sub-derivation `L24594` (`f71564`:
     `∀ v1, ∀ v0, v1 < S(v0) → (v1 < v0 ∨ v1 = v0)`) extracted directly from
     `tree3-gram-k2-power-native.json.gz`, compiled to a literal `checkDomain`-certified
     `TargetCalculus.RWProof` strictly below `tower 5 < tower 1000`.
  3. Live end-to-end execution of `compilePowerToK2_certified` + `splicePowerToK2_certified`
     via `CertifiedShardCompilation.rwCutMP` on concrete compiled `RWProof` terms. -/

/-! ### 6A. Exact `bc11c4cf` `power` Antecedent (`f75509`, `308` Shared AST Nodes) -/

private def pw_n7 : ProtocolC.VerifiedReplay.Term := .var 28
private def pw_n12 : ProtocolC.VerifiedReplay.Term := .zero
private def pw_n13 : ProtocolC.VerifiedReplay.Term := .succ pw_n12
private def pw_n956 : ProtocolC.VerifiedReplay.Term := .var 906
private def pw_n957 : ProtocolC.VerifiedReplay.Term := .var 907
private def pw_n958 : ProtocolC.VerifiedReplay.Term := .var 908
private def pw_n959 : ProtocolC.VerifiedReplay.Term := .var 909
private def pw_n960 : ProtocolC.VerifiedReplay.Term := .var 903
private def pw_n961 : ProtocolC.VerifiedReplay.Term := .add pw_n960 pw_n7
private def pw_n962 : ProtocolC.VerifiedReplay.Term := .succ pw_n961
private def pw_n966 : ProtocolC.VerifiedReplay.Term := .var 904
private def pw_n967 : ProtocolC.VerifiedReplay.Term := .add pw_n966 pw_n7
private def pw_n968 : ProtocolC.VerifiedReplay.Term := .succ pw_n967
private def pw_n969 : ProtocolC.VerifiedReplay.Formula := .eq pw_n968 pw_n956
private def pw_n970 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n969
private def pw_n971 : ProtocolC.VerifiedReplay.Term := .add pw_n960 pw_n966
private def pw_n972 : ProtocolC.VerifiedReplay.Term := .mul pw_n971 pw_n971
private def pw_n973 : ProtocolC.VerifiedReplay.Term := .add pw_n972 pw_n960
private def pw_n974 : ProtocolC.VerifiedReplay.Term := .add pw_n973 pw_n7
private def pw_n975 : ProtocolC.VerifiedReplay.Term := .succ pw_n974
private def pw_n976 : ProtocolC.VerifiedReplay.Formula := .eq pw_n975 pw_n957
private def pw_n977 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n976
private def pw_n978 : ProtocolC.VerifiedReplay.Term := .var 426
private def pw_n979 : ProtocolC.VerifiedReplay.Term := .succ pw_n973
private def pw_n980 : ProtocolC.VerifiedReplay.Term := .mul pw_n979 pw_n958
private def pw_n981 : ProtocolC.VerifiedReplay.Term := .succ pw_n980
private def pw_n982 : ProtocolC.VerifiedReplay.Term := .mul pw_n981 pw_n978
private def pw_n983 : ProtocolC.VerifiedReplay.Formula := .eq pw_n959 pw_n982
private def pw_n984 : ProtocolC.VerifiedReplay.Formula := .exN 426 pw_n983
private def pw_n985 : ProtocolC.VerifiedReplay.Formula := .and pw_n977 pw_n984
private def pw_n986 : ProtocolC.VerifiedReplay.Formula := .and pw_n970 pw_n985
private def pw_n987 : ProtocolC.VerifiedReplay.Formula := .exN 904 pw_n986
private def pw_n990 : ProtocolC.VerifiedReplay.Term := .var 905
private def pw_n991 : ProtocolC.VerifiedReplay.Term := .add pw_n990 pw_n7
private def pw_n992 : ProtocolC.VerifiedReplay.Term := .succ pw_n991
private def pw_n993 : ProtocolC.VerifiedReplay.Formula := .eq pw_n992 pw_n956
private def pw_n994 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n993
private def pw_n995 : ProtocolC.VerifiedReplay.Term := .add pw_n960 pw_n990
private def pw_n996 : ProtocolC.VerifiedReplay.Term := .mul pw_n995 pw_n995
private def pw_n997 : ProtocolC.VerifiedReplay.Term := .add pw_n996 pw_n960
private def pw_n998 : ProtocolC.VerifiedReplay.Term := .add pw_n997 pw_n7
private def pw_n999 : ProtocolC.VerifiedReplay.Term := .succ pw_n998
private def pw_n1000 : ProtocolC.VerifiedReplay.Formula := .eq pw_n999 pw_n957
private def pw_n1001 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n1000
private def pw_n1002 : ProtocolC.VerifiedReplay.Term := .succ pw_n997
private def pw_n1003 : ProtocolC.VerifiedReplay.Term := .mul pw_n1002 pw_n958
private def pw_n1004 : ProtocolC.VerifiedReplay.Term := .succ pw_n1003
private def pw_n1005 : ProtocolC.VerifiedReplay.Term := .mul pw_n1004 pw_n978
private def pw_n1006 : ProtocolC.VerifiedReplay.Formula := .eq pw_n959 pw_n1005
private def pw_n1007 : ProtocolC.VerifiedReplay.Formula := .exN 426 pw_n1006
private def pw_n1008 : ProtocolC.VerifiedReplay.Formula := .and pw_n1001 pw_n1007
private def pw_n1009 : ProtocolC.VerifiedReplay.Formula := .and pw_n994 pw_n1008
private def pw_n1010 : ProtocolC.VerifiedReplay.Formula := .eq pw_n966 pw_n990
private def pw_n1011 : ProtocolC.VerifiedReplay.Formula := .imp pw_n1009 pw_n1010
private def pw_n1012 : ProtocolC.VerifiedReplay.Formula := .imp pw_n986 pw_n1011
private def pw_n1018 : ProtocolC.VerifiedReplay.Term := .add pw_n12 pw_n966
private def pw_n1019 : ProtocolC.VerifiedReplay.Term := .mul pw_n1018 pw_n1018
private def pw_n1020 : ProtocolC.VerifiedReplay.Term := .add pw_n1019 pw_n12
private def pw_n1021 : ProtocolC.VerifiedReplay.Term := .add pw_n1020 pw_n7
private def pw_n1022 : ProtocolC.VerifiedReplay.Term := .succ pw_n1021
private def pw_n1023 : ProtocolC.VerifiedReplay.Formula := .eq pw_n1022 pw_n957
private def pw_n1024 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n1023
private def pw_n1025 : ProtocolC.VerifiedReplay.Term := .succ pw_n1020
private def pw_n1026 : ProtocolC.VerifiedReplay.Term := .mul pw_n1025 pw_n958
private def pw_n1027 : ProtocolC.VerifiedReplay.Term := .succ pw_n1026
private def pw_n1028 : ProtocolC.VerifiedReplay.Term := .mul pw_n1027 pw_n978
private def pw_n1029 : ProtocolC.VerifiedReplay.Formula := .eq pw_n959 pw_n1028
private def pw_n1030 : ProtocolC.VerifiedReplay.Formula := .exN 426 pw_n1029
private def pw_n1031 : ProtocolC.VerifiedReplay.Formula := .and pw_n1024 pw_n1030
private def pw_n1032 : ProtocolC.VerifiedReplay.Formula := .and pw_n970 pw_n1031
private def pw_n1033 : ProtocolC.VerifiedReplay.Formula := .eq pw_n966 pw_n13
private def pw_n1034 : ProtocolC.VerifiedReplay.Formula := .imp pw_n1032 pw_n1033
private def pw_n1035 : ProtocolC.VerifiedReplay.Formula := .allN 904 pw_n1034
private def pw_n1038 : ProtocolC.VerifiedReplay.Term := .succ pw_n960
private def pw_n1039 : ProtocolC.VerifiedReplay.Term := .add pw_n1038 pw_n990
private def pw_n1040 : ProtocolC.VerifiedReplay.Term := .mul pw_n1039 pw_n1039
private def pw_n1041 : ProtocolC.VerifiedReplay.Term := .add pw_n1040 pw_n1038
private def pw_n1042 : ProtocolC.VerifiedReplay.Term := .add pw_n1041 pw_n7
private def pw_n1043 : ProtocolC.VerifiedReplay.Term := .succ pw_n1042
private def pw_n1044 : ProtocolC.VerifiedReplay.Formula := .eq pw_n1043 pw_n957
private def pw_n1045 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n1044
private def pw_n1046 : ProtocolC.VerifiedReplay.Term := .succ pw_n1041
private def pw_n1047 : ProtocolC.VerifiedReplay.Term := .mul pw_n1046 pw_n958
private def pw_n1048 : ProtocolC.VerifiedReplay.Term := .succ pw_n1047
private def pw_n1049 : ProtocolC.VerifiedReplay.Term := .mul pw_n1048 pw_n978
private def pw_n1050 : ProtocolC.VerifiedReplay.Formula := .eq pw_n959 pw_n1049
private def pw_n1051 : ProtocolC.VerifiedReplay.Formula := .exN 426 pw_n1050
private def pw_n1052 : ProtocolC.VerifiedReplay.Formula := .and pw_n1045 pw_n1051
private def pw_n1053 : ProtocolC.VerifiedReplay.Formula := .and pw_n994 pw_n1052
private def pw_n1054 : ProtocolC.VerifiedReplay.Term := .add pw_n966 pw_n966
private def pw_n1055 : ProtocolC.VerifiedReplay.Formula := .eq pw_n990 pw_n1054
private def pw_n1056 : ProtocolC.VerifiedReplay.Formula := .imp pw_n1053 pw_n1055
private def pw_n1057 : ProtocolC.VerifiedReplay.Formula := .imp pw_n986 pw_n1056
private def pw_n75295 : ProtocolC.VerifiedReplay.Term := .var 930
private def pw_n75296 : ProtocolC.VerifiedReplay.Term := .var 932
private def pw_n75297 : ProtocolC.VerifiedReplay.Term := .succ pw_n75295
private def pw_n75298 : ProtocolC.VerifiedReplay.Formula := .eq pw_n962 pw_n75297
private def pw_n75299 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75298
private def pw_n75300 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75299 pw_n987
private def pw_n75301 : ProtocolC.VerifiedReplay.Formula := .allN 903 pw_n75300
private def pw_n75302 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75299 pw_n1012
private def pw_n75303 : ProtocolC.VerifiedReplay.Formula := .allN 905 pw_n75302
private def pw_n75304 : ProtocolC.VerifiedReplay.Formula := .allN 904 pw_n75303
private def pw_n75305 : ProtocolC.VerifiedReplay.Formula := .allN 903 pw_n75304
private def pw_n75306 : ProtocolC.VerifiedReplay.Formula := .and pw_n75301 pw_n75305
private def pw_n75307 : ProtocolC.VerifiedReplay.Formula := .eq pw_n962 pw_n75295
private def pw_n75308 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75307
private def pw_n75309 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75308 pw_n1057
private def pw_n75310 : ProtocolC.VerifiedReplay.Formula := .allN 905 pw_n75309
private def pw_n75311 : ProtocolC.VerifiedReplay.Formula := .allN 904 pw_n75310
private def pw_n75312 : ProtocolC.VerifiedReplay.Formula := .allN 903 pw_n75311
private def pw_n75313 : ProtocolC.VerifiedReplay.Term := .add pw_n75296 pw_n7
private def pw_n75314 : ProtocolC.VerifiedReplay.Term := .succ pw_n75313
private def pw_n75315 : ProtocolC.VerifiedReplay.Formula := .eq pw_n75314 pw_n956
private def pw_n75316 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75315
private def pw_n75317 : ProtocolC.VerifiedReplay.Term := .add pw_n75295 pw_n75296
private def pw_n75318 : ProtocolC.VerifiedReplay.Term := .mul pw_n75317 pw_n75317
private def pw_n75319 : ProtocolC.VerifiedReplay.Term := .add pw_n75318 pw_n75295
private def pw_n75320 : ProtocolC.VerifiedReplay.Term := .add pw_n75319 pw_n7
private def pw_n75321 : ProtocolC.VerifiedReplay.Term := .succ pw_n75320
private def pw_n75322 : ProtocolC.VerifiedReplay.Formula := .eq pw_n75321 pw_n957
private def pw_n75323 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75322
private def pw_n75324 : ProtocolC.VerifiedReplay.Term := .succ pw_n75319
private def pw_n75325 : ProtocolC.VerifiedReplay.Term := .mul pw_n75324 pw_n958
private def pw_n75326 : ProtocolC.VerifiedReplay.Term := .succ pw_n75325
private def pw_n75327 : ProtocolC.VerifiedReplay.Term := .mul pw_n75326 pw_n978
private def pw_n75328 : ProtocolC.VerifiedReplay.Formula := .eq pw_n959 pw_n75327
private def pw_n75329 : ProtocolC.VerifiedReplay.Formula := .exN 426 pw_n75328
private def pw_n75330 : ProtocolC.VerifiedReplay.Formula := .and pw_n75323 pw_n75329
private def pw_n75331 : ProtocolC.VerifiedReplay.Formula := .and pw_n75316 pw_n75330
private def pw_n75332 : ProtocolC.VerifiedReplay.Formula := .and pw_n75312 pw_n75331
private def pw_n75333 : ProtocolC.VerifiedReplay.Formula := .and pw_n1035 pw_n75332
private def pw_n75334 : ProtocolC.VerifiedReplay.Formula := .and pw_n75306 pw_n75333
private def pw_n75335 : ProtocolC.VerifiedReplay.Formula := .exN 909 pw_n75334
private def pw_n75336 : ProtocolC.VerifiedReplay.Formula := .exN 908 pw_n75335
private def pw_n75337 : ProtocolC.VerifiedReplay.Formula := .exN 907 pw_n75336
private def pw_n75338 : ProtocolC.VerifiedReplay.Formula := .exN 906 pw_n75337
private def pw_n75339 : ProtocolC.VerifiedReplay.Formula := .exN 932 pw_n75338
private def pw_n75340 : ProtocolC.VerifiedReplay.Formula := .allN 930 pw_n75339
private def pw_n75341 : ProtocolC.VerifiedReplay.Term := .var 931
private def pw_n75342 : ProtocolC.VerifiedReplay.Term := .add pw_n75341 pw_n7
private def pw_n75343 : ProtocolC.VerifiedReplay.Term := .succ pw_n75342
private def pw_n75344 : ProtocolC.VerifiedReplay.Formula := .eq pw_n75343 pw_n956
private def pw_n75345 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75344
private def pw_n75346 : ProtocolC.VerifiedReplay.Term := .add pw_n75295 pw_n75341
private def pw_n75347 : ProtocolC.VerifiedReplay.Term := .mul pw_n75346 pw_n75346
private def pw_n75348 : ProtocolC.VerifiedReplay.Term := .add pw_n75347 pw_n75295
private def pw_n75349 : ProtocolC.VerifiedReplay.Term := .add pw_n75348 pw_n7
private def pw_n75350 : ProtocolC.VerifiedReplay.Term := .succ pw_n75349
private def pw_n75351 : ProtocolC.VerifiedReplay.Formula := .eq pw_n75350 pw_n957
private def pw_n75352 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75351
private def pw_n75353 : ProtocolC.VerifiedReplay.Term := .succ pw_n75348
private def pw_n75354 : ProtocolC.VerifiedReplay.Term := .mul pw_n75353 pw_n958
private def pw_n75355 : ProtocolC.VerifiedReplay.Term := .succ pw_n75354
private def pw_n75356 : ProtocolC.VerifiedReplay.Term := .mul pw_n75355 pw_n978
private def pw_n75357 : ProtocolC.VerifiedReplay.Formula := .eq pw_n959 pw_n75356
private def pw_n75358 : ProtocolC.VerifiedReplay.Formula := .exN 426 pw_n75357
private def pw_n75359 : ProtocolC.VerifiedReplay.Formula := .and pw_n75352 pw_n75358
private def pw_n75360 : ProtocolC.VerifiedReplay.Formula := .and pw_n75345 pw_n75359
private def pw_n75361 : ProtocolC.VerifiedReplay.Formula := .and pw_n75312 pw_n75360
private def pw_n75362 : ProtocolC.VerifiedReplay.Formula := .and pw_n1035 pw_n75361
private def pw_n75363 : ProtocolC.VerifiedReplay.Formula := .and pw_n75306 pw_n75362
private def pw_n75364 : ProtocolC.VerifiedReplay.Formula := .exN 909 pw_n75363
private def pw_n75365 : ProtocolC.VerifiedReplay.Formula := .exN 908 pw_n75364
private def pw_n75366 : ProtocolC.VerifiedReplay.Formula := .exN 907 pw_n75365
private def pw_n75367 : ProtocolC.VerifiedReplay.Formula := .exN 906 pw_n75366
private def pw_n75368 : ProtocolC.VerifiedReplay.Formula := .eq pw_n75341 pw_n75296
private def pw_n75369 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75338 pw_n75368
private def pw_n75370 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75367 pw_n75369
private def pw_n75371 : ProtocolC.VerifiedReplay.Formula := .allN 932 pw_n75370
private def pw_n75372 : ProtocolC.VerifiedReplay.Formula := .allN 931 pw_n75371
private def pw_n75373 : ProtocolC.VerifiedReplay.Formula := .allN 930 pw_n75372
private def pw_n75374 : ProtocolC.VerifiedReplay.Formula := .and pw_n75340 pw_n75373
private def pw_n75375 : ProtocolC.VerifiedReplay.Formula := .eq pw_n962 pw_n13
private def pw_n75376 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75375
private def pw_n75377 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75376 pw_n987
private def pw_n75378 : ProtocolC.VerifiedReplay.Formula := .allN 903 pw_n75377
private def pw_n75379 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75376 pw_n1012
private def pw_n75380 : ProtocolC.VerifiedReplay.Formula := .allN 905 pw_n75379
private def pw_n75381 : ProtocolC.VerifiedReplay.Formula := .allN 904 pw_n75380
private def pw_n75382 : ProtocolC.VerifiedReplay.Formula := .allN 903 pw_n75381
private def pw_n75383 : ProtocolC.VerifiedReplay.Formula := .and pw_n75378 pw_n75382
private def pw_n75384 : ProtocolC.VerifiedReplay.Formula := .eq pw_n962 pw_n12
private def pw_n75385 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75384
private def pw_n75386 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75385 pw_n1057
private def pw_n75387 : ProtocolC.VerifiedReplay.Formula := .allN 905 pw_n75386
private def pw_n75388 : ProtocolC.VerifiedReplay.Formula := .allN 904 pw_n75387
private def pw_n75389 : ProtocolC.VerifiedReplay.Formula := .allN 903 pw_n75388
private def pw_n75390 : ProtocolC.VerifiedReplay.Term := .add pw_n13 pw_n7
private def pw_n75391 : ProtocolC.VerifiedReplay.Term := .succ pw_n75390
private def pw_n75392 : ProtocolC.VerifiedReplay.Formula := .eq pw_n75391 pw_n956
private def pw_n75393 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75392
private def pw_n75394 : ProtocolC.VerifiedReplay.Term := .add pw_n12 pw_n13
private def pw_n75395 : ProtocolC.VerifiedReplay.Term := .mul pw_n75394 pw_n75394
private def pw_n75396 : ProtocolC.VerifiedReplay.Term := .add pw_n75395 pw_n12
private def pw_n75397 : ProtocolC.VerifiedReplay.Term := .add pw_n75396 pw_n7
private def pw_n75398 : ProtocolC.VerifiedReplay.Term := .succ pw_n75397
private def pw_n75399 : ProtocolC.VerifiedReplay.Formula := .eq pw_n75398 pw_n957
private def pw_n75400 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75399
private def pw_n75401 : ProtocolC.VerifiedReplay.Term := .succ pw_n75396
private def pw_n75402 : ProtocolC.VerifiedReplay.Term := .mul pw_n75401 pw_n958
private def pw_n75403 : ProtocolC.VerifiedReplay.Term := .succ pw_n75402
private def pw_n75404 : ProtocolC.VerifiedReplay.Term := .mul pw_n75403 pw_n978
private def pw_n75405 : ProtocolC.VerifiedReplay.Formula := .eq pw_n959 pw_n75404
private def pw_n75406 : ProtocolC.VerifiedReplay.Formula := .exN 426 pw_n75405
private def pw_n75407 : ProtocolC.VerifiedReplay.Formula := .and pw_n75400 pw_n75406
private def pw_n75408 : ProtocolC.VerifiedReplay.Formula := .and pw_n75393 pw_n75407
private def pw_n75409 : ProtocolC.VerifiedReplay.Formula := .and pw_n75389 pw_n75408
private def pw_n75410 : ProtocolC.VerifiedReplay.Formula := .and pw_n1035 pw_n75409
private def pw_n75411 : ProtocolC.VerifiedReplay.Formula := .and pw_n75383 pw_n75410
private def pw_n75412 : ProtocolC.VerifiedReplay.Formula := .exN 909 pw_n75411
private def pw_n75413 : ProtocolC.VerifiedReplay.Formula := .exN 908 pw_n75412
private def pw_n75414 : ProtocolC.VerifiedReplay.Formula := .exN 907 pw_n75413
private def pw_n75415 : ProtocolC.VerifiedReplay.Formula := .exN 906 pw_n75414
private def pw_n75416 : ProtocolC.VerifiedReplay.Term := .var 900
private def pw_n75417 : ProtocolC.VerifiedReplay.Term := .var 901
private def pw_n75418 : ProtocolC.VerifiedReplay.Term := .var 902
private def pw_n75419 : ProtocolC.VerifiedReplay.Term := .succ pw_n75416
private def pw_n75420 : ProtocolC.VerifiedReplay.Formula := .eq pw_n962 pw_n75419
private def pw_n75421 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75420
private def pw_n75422 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75421 pw_n987
private def pw_n75423 : ProtocolC.VerifiedReplay.Formula := .allN 903 pw_n75422
private def pw_n75424 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75421 pw_n1012
private def pw_n75425 : ProtocolC.VerifiedReplay.Formula := .allN 905 pw_n75424
private def pw_n75426 : ProtocolC.VerifiedReplay.Formula := .allN 904 pw_n75425
private def pw_n75427 : ProtocolC.VerifiedReplay.Formula := .allN 903 pw_n75426
private def pw_n75428 : ProtocolC.VerifiedReplay.Formula := .and pw_n75423 pw_n75427
private def pw_n75429 : ProtocolC.VerifiedReplay.Formula := .eq pw_n962 pw_n75416
private def pw_n75430 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75429
private def pw_n75431 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75430 pw_n1057
private def pw_n75432 : ProtocolC.VerifiedReplay.Formula := .allN 905 pw_n75431
private def pw_n75433 : ProtocolC.VerifiedReplay.Formula := .allN 904 pw_n75432
private def pw_n75434 : ProtocolC.VerifiedReplay.Formula := .allN 903 pw_n75433
private def pw_n75435 : ProtocolC.VerifiedReplay.Term := .add pw_n75417 pw_n7
private def pw_n75436 : ProtocolC.VerifiedReplay.Term := .succ pw_n75435
private def pw_n75437 : ProtocolC.VerifiedReplay.Formula := .eq pw_n75436 pw_n956
private def pw_n75438 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75437
private def pw_n75439 : ProtocolC.VerifiedReplay.Term := .add pw_n75416 pw_n75417
private def pw_n75440 : ProtocolC.VerifiedReplay.Term := .mul pw_n75439 pw_n75439
private def pw_n75441 : ProtocolC.VerifiedReplay.Term := .add pw_n75440 pw_n75416
private def pw_n75442 : ProtocolC.VerifiedReplay.Term := .add pw_n75441 pw_n7
private def pw_n75443 : ProtocolC.VerifiedReplay.Term := .succ pw_n75442
private def pw_n75444 : ProtocolC.VerifiedReplay.Formula := .eq pw_n75443 pw_n957
private def pw_n75445 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75444
private def pw_n75446 : ProtocolC.VerifiedReplay.Term := .succ pw_n75441
private def pw_n75447 : ProtocolC.VerifiedReplay.Term := .mul pw_n75446 pw_n958
private def pw_n75448 : ProtocolC.VerifiedReplay.Term := .succ pw_n75447
private def pw_n75449 : ProtocolC.VerifiedReplay.Term := .mul pw_n75448 pw_n978
private def pw_n75450 : ProtocolC.VerifiedReplay.Formula := .eq pw_n959 pw_n75449
private def pw_n75451 : ProtocolC.VerifiedReplay.Formula := .exN 426 pw_n75450
private def pw_n75452 : ProtocolC.VerifiedReplay.Formula := .and pw_n75445 pw_n75451
private def pw_n75453 : ProtocolC.VerifiedReplay.Formula := .and pw_n75438 pw_n75452
private def pw_n75454 : ProtocolC.VerifiedReplay.Formula := .and pw_n75434 pw_n75453
private def pw_n75455 : ProtocolC.VerifiedReplay.Formula := .and pw_n1035 pw_n75454
private def pw_n75456 : ProtocolC.VerifiedReplay.Formula := .and pw_n75428 pw_n75455
private def pw_n75457 : ProtocolC.VerifiedReplay.Formula := .exN 909 pw_n75456
private def pw_n75458 : ProtocolC.VerifiedReplay.Formula := .exN 908 pw_n75457
private def pw_n75459 : ProtocolC.VerifiedReplay.Formula := .exN 907 pw_n75458
private def pw_n75460 : ProtocolC.VerifiedReplay.Formula := .exN 906 pw_n75459
private def pw_n75461 : ProtocolC.VerifiedReplay.Term := .add pw_n75417 pw_n75417
private def pw_n75462 : ProtocolC.VerifiedReplay.Formula := .eq pw_n75418 pw_n75461
private def pw_n75463 : ProtocolC.VerifiedReplay.Term := .succ pw_n75419
private def pw_n75464 : ProtocolC.VerifiedReplay.Formula := .eq pw_n962 pw_n75463
private def pw_n75465 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75464
private def pw_n75466 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75465 pw_n987
private def pw_n75467 : ProtocolC.VerifiedReplay.Formula := .allN 903 pw_n75466
private def pw_n75468 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75465 pw_n1012
private def pw_n75469 : ProtocolC.VerifiedReplay.Formula := .allN 905 pw_n75468
private def pw_n75470 : ProtocolC.VerifiedReplay.Formula := .allN 904 pw_n75469
private def pw_n75471 : ProtocolC.VerifiedReplay.Formula := .allN 903 pw_n75470
private def pw_n75472 : ProtocolC.VerifiedReplay.Formula := .and pw_n75467 pw_n75471
private def pw_n75473 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75421 pw_n1057
private def pw_n75474 : ProtocolC.VerifiedReplay.Formula := .allN 905 pw_n75473
private def pw_n75475 : ProtocolC.VerifiedReplay.Formula := .allN 904 pw_n75474
private def pw_n75476 : ProtocolC.VerifiedReplay.Formula := .allN 903 pw_n75475
private def pw_n75477 : ProtocolC.VerifiedReplay.Term := .add pw_n75418 pw_n7
private def pw_n75478 : ProtocolC.VerifiedReplay.Term := .succ pw_n75477
private def pw_n75479 : ProtocolC.VerifiedReplay.Formula := .eq pw_n75478 pw_n956
private def pw_n75480 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75479
private def pw_n75481 : ProtocolC.VerifiedReplay.Term := .add pw_n75419 pw_n75418
private def pw_n75482 : ProtocolC.VerifiedReplay.Term := .mul pw_n75481 pw_n75481
private def pw_n75483 : ProtocolC.VerifiedReplay.Term := .add pw_n75482 pw_n75419
private def pw_n75484 : ProtocolC.VerifiedReplay.Term := .add pw_n75483 pw_n7
private def pw_n75485 : ProtocolC.VerifiedReplay.Term := .succ pw_n75484
private def pw_n75486 : ProtocolC.VerifiedReplay.Formula := .eq pw_n75485 pw_n957
private def pw_n75487 : ProtocolC.VerifiedReplay.Formula := .exN 28 pw_n75486
private def pw_n75488 : ProtocolC.VerifiedReplay.Term := .succ pw_n75483
private def pw_n75489 : ProtocolC.VerifiedReplay.Term := .mul pw_n75488 pw_n958
private def pw_n75490 : ProtocolC.VerifiedReplay.Term := .succ pw_n75489
private def pw_n75491 : ProtocolC.VerifiedReplay.Term := .mul pw_n75490 pw_n978
private def pw_n75492 : ProtocolC.VerifiedReplay.Formula := .eq pw_n959 pw_n75491
private def pw_n75493 : ProtocolC.VerifiedReplay.Formula := .exN 426 pw_n75492
private def pw_n75494 : ProtocolC.VerifiedReplay.Formula := .and pw_n75487 pw_n75493
private def pw_n75495 : ProtocolC.VerifiedReplay.Formula := .and pw_n75480 pw_n75494
private def pw_n75496 : ProtocolC.VerifiedReplay.Formula := .and pw_n75476 pw_n75495
private def pw_n75497 : ProtocolC.VerifiedReplay.Formula := .and pw_n1035 pw_n75496
private def pw_n75498 : ProtocolC.VerifiedReplay.Formula := .and pw_n75472 pw_n75497
private def pw_n75499 : ProtocolC.VerifiedReplay.Formula := .exN 909 pw_n75498
private def pw_n75500 : ProtocolC.VerifiedReplay.Formula := .exN 908 pw_n75499
private def pw_n75501 : ProtocolC.VerifiedReplay.Formula := .exN 907 pw_n75500
private def pw_n75502 : ProtocolC.VerifiedReplay.Formula := .exN 906 pw_n75501
private def pw_n75503 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75462 pw_n75502
private def pw_n75504 : ProtocolC.VerifiedReplay.Formula := .imp pw_n75460 pw_n75503
private def pw_n75505 : ProtocolC.VerifiedReplay.Formula := .allN 902 pw_n75504
private def pw_n75506 : ProtocolC.VerifiedReplay.Formula := .allN 901 pw_n75505
private def pw_n75507 : ProtocolC.VerifiedReplay.Formula := .allN 900 pw_n75506
private def pw_n75508 : ProtocolC.VerifiedReplay.Formula := .and pw_n75415 pw_n75507
private def pw_n75509 : ProtocolC.VerifiedReplay.Formula := .and pw_n75374 pw_n75508

/-- Exact `bc11c4cf` four-power-laws antecedent (`tree3-gram-k2-power-native.json.gz`, node `75509`). -/
def k2_power_formula : ProtocolC.VerifiedReplay.Formula := pw_n75509

-- Bottom-up memoized `vrW` / `vrFW` DAG proofs (zero tree unfolding!)
private theorem pw_w7 : vrW pw_n7 = 30 := vrW_var 28
private theorem pw_w12 : vrW pw_n12 = 1 := vrW_zero
private theorem pw_w13 : vrW pw_n13 = 2 := vrW_succ pw_n12 pw_w12
private theorem pw_w956 : vrW pw_n956 = 908 := vrW_var 906
private theorem pw_w957 : vrW pw_n957 = 909 := vrW_var 907
private theorem pw_w958 : vrW pw_n958 = 910 := vrW_var 908
private theorem pw_w959 : vrW pw_n959 = 911 := vrW_var 909
private theorem pw_w960 : vrW pw_n960 = 905 := vrW_var 903
private theorem pw_w961 : vrW pw_n961 = 936 := vrW_add pw_n960 pw_n7 pw_w960 pw_w7
private theorem pw_w962 : vrW pw_n962 = 937 := vrW_succ pw_n961 pw_w961
private theorem pw_w966 : vrW pw_n966 = 906 := vrW_var 904
private theorem pw_w967 : vrW pw_n967 = 937 := vrW_add pw_n966 pw_n7 pw_w966 pw_w7
private theorem pw_w968 : vrW pw_n968 = 938 := vrW_succ pw_n967 pw_w967
private theorem pw_w969 : vrFW pw_n969 = 1847 := vrFW_eq pw_n968 pw_n956 pw_w968 pw_w956
private theorem pw_w970 : vrFW pw_n970 = 1878 := vrFW_exN 28 pw_n969 pw_w969
private theorem pw_w971 : vrW pw_n971 = 1812 := vrW_add pw_n960 pw_n966 pw_w960 pw_w966
private theorem pw_w972 : vrW pw_n972 = 3625 := vrW_mul pw_n971 pw_n971 pw_w971 pw_w971
private theorem pw_w973 : vrW pw_n973 = 4531 := vrW_add pw_n972 pw_n960 pw_w972 pw_w960
private theorem pw_w974 : vrW pw_n974 = 4562 := vrW_add pw_n973 pw_n7 pw_w973 pw_w7
private theorem pw_w975 : vrW pw_n975 = 4563 := vrW_succ pw_n974 pw_w974
private theorem pw_w976 : vrFW pw_n976 = 5473 := vrFW_eq pw_n975 pw_n957 pw_w975 pw_w957
private theorem pw_w977 : vrFW pw_n977 = 5504 := vrFW_exN 28 pw_n976 pw_w976
private theorem pw_w978 : vrW pw_n978 = 428 := vrW_var 426
private theorem pw_w979 : vrW pw_n979 = 4532 := vrW_succ pw_n973 pw_w973
private theorem pw_w980 : vrW pw_n980 = 5443 := vrW_mul pw_n979 pw_n958 pw_w979 pw_w958
private theorem pw_w981 : vrW pw_n981 = 5444 := vrW_succ pw_n980 pw_w980
private theorem pw_w982 : vrW pw_n982 = 5873 := vrW_mul pw_n981 pw_n978 pw_w981 pw_w978
private theorem pw_w983 : vrFW pw_n983 = 6785 := vrFW_eq pw_n959 pw_n982 pw_w959 pw_w982
private theorem pw_w984 : vrFW pw_n984 = 7214 := vrFW_exN 426 pw_n983 pw_w983
private theorem pw_w985 : vrFW pw_n985 = 12719 := vrFW_and pw_n977 pw_n984 pw_w977 pw_w984
private theorem pw_w986 : vrFW pw_n986 = 14598 := vrFW_and pw_n970 pw_n985 pw_w970 pw_w985
private theorem pw_w987 : vrFW pw_n987 = 15505 := vrFW_exN 904 pw_n986 pw_w986
private theorem pw_w990 : vrW pw_n990 = 907 := vrW_var 905
private theorem pw_w991 : vrW pw_n991 = 938 := vrW_add pw_n990 pw_n7 pw_w990 pw_w7
private theorem pw_w992 : vrW pw_n992 = 939 := vrW_succ pw_n991 pw_w991
private theorem pw_w993 : vrFW pw_n993 = 1848 := vrFW_eq pw_n992 pw_n956 pw_w992 pw_w956
private theorem pw_w994 : vrFW pw_n994 = 1879 := vrFW_exN 28 pw_n993 pw_w993
private theorem pw_w995 : vrW pw_n995 = 1813 := vrW_add pw_n960 pw_n990 pw_w960 pw_w990
private theorem pw_w996 : vrW pw_n996 = 3627 := vrW_mul pw_n995 pw_n995 pw_w995 pw_w995
private theorem pw_w997 : vrW pw_n997 = 4533 := vrW_add pw_n996 pw_n960 pw_w996 pw_w960
private theorem pw_w998 : vrW pw_n998 = 4564 := vrW_add pw_n997 pw_n7 pw_w997 pw_w7
private theorem pw_w999 : vrW pw_n999 = 4565 := vrW_succ pw_n998 pw_w998
private theorem pw_w1000 : vrFW pw_n1000 = 5475 := vrFW_eq pw_n999 pw_n957 pw_w999 pw_w957
private theorem pw_w1001 : vrFW pw_n1001 = 5506 := vrFW_exN 28 pw_n1000 pw_w1000
private theorem pw_w1002 : vrW pw_n1002 = 4534 := vrW_succ pw_n997 pw_w997
private theorem pw_w1003 : vrW pw_n1003 = 5445 := vrW_mul pw_n1002 pw_n958 pw_w1002 pw_w958
private theorem pw_w1004 : vrW pw_n1004 = 5446 := vrW_succ pw_n1003 pw_w1003
private theorem pw_w1005 : vrW pw_n1005 = 5875 := vrW_mul pw_n1004 pw_n978 pw_w1004 pw_w978
private theorem pw_w1006 : vrFW pw_n1006 = 6787 := vrFW_eq pw_n959 pw_n1005 pw_w959 pw_w1005
private theorem pw_w1007 : vrFW pw_n1007 = 7216 := vrFW_exN 426 pw_n1006 pw_w1006
private theorem pw_w1008 : vrFW pw_n1008 = 12723 := vrFW_and pw_n1001 pw_n1007 pw_w1001 pw_w1007
private theorem pw_w1009 : vrFW pw_n1009 = 14603 := vrFW_and pw_n994 pw_n1008 pw_w994 pw_w1008
private theorem pw_w1010 : vrFW pw_n1010 = 1814 := vrFW_eq pw_n966 pw_n990 pw_w966 pw_w990
private theorem pw_w1011 : vrFW pw_n1011 = 16418 := vrFW_imp pw_n1009 pw_n1010 pw_w1009 pw_w1010
private theorem pw_w1012 : vrFW pw_n1012 = 31017 := vrFW_imp pw_n986 pw_n1011 pw_w986 pw_w1011
private theorem pw_w1018 : vrW pw_n1018 = 908 := vrW_add pw_n12 pw_n966 pw_w12 pw_w966
private theorem pw_w1019 : vrW pw_n1019 = 1817 := vrW_mul pw_n1018 pw_n1018 pw_w1018 pw_w1018
private theorem pw_w1020 : vrW pw_n1020 = 1819 := vrW_add pw_n1019 pw_n12 pw_w1019 pw_w12
private theorem pw_w1021 : vrW pw_n1021 = 1850 := vrW_add pw_n1020 pw_n7 pw_w1020 pw_w7
private theorem pw_w1022 : vrW pw_n1022 = 1851 := vrW_succ pw_n1021 pw_w1021
private theorem pw_w1023 : vrFW pw_n1023 = 2761 := vrFW_eq pw_n1022 pw_n957 pw_w1022 pw_w957
private theorem pw_w1024 : vrFW pw_n1024 = 2792 := vrFW_exN 28 pw_n1023 pw_w1023
private theorem pw_w1025 : vrW pw_n1025 = 1820 := vrW_succ pw_n1020 pw_w1020
private theorem pw_w1026 : vrW pw_n1026 = 2731 := vrW_mul pw_n1025 pw_n958 pw_w1025 pw_w958
private theorem pw_w1027 : vrW pw_n1027 = 2732 := vrW_succ pw_n1026 pw_w1026
private theorem pw_w1028 : vrW pw_n1028 = 3161 := vrW_mul pw_n1027 pw_n978 pw_w1027 pw_w978
private theorem pw_w1029 : vrFW pw_n1029 = 4073 := vrFW_eq pw_n959 pw_n1028 pw_w959 pw_w1028
private theorem pw_w1030 : vrFW pw_n1030 = 4502 := vrFW_exN 426 pw_n1029 pw_w1029
private theorem pw_w1031 : vrFW pw_n1031 = 7295 := vrFW_and pw_n1024 pw_n1030 pw_w1024 pw_w1030
private theorem pw_w1032 : vrFW pw_n1032 = 9174 := vrFW_and pw_n970 pw_n1031 pw_w970 pw_w1031
private theorem pw_w1033 : vrFW pw_n1033 = 909 := vrFW_eq pw_n966 pw_n13 pw_w966 pw_w13
private theorem pw_w1034 : vrFW pw_n1034 = 10084 := vrFW_imp pw_n1032 pw_n1033 pw_w1032 pw_w1033
private theorem pw_w1035 : vrFW pw_n1035 = 10991 := vrFW_allN 904 pw_n1034 pw_w1034
private theorem pw_w1038 : vrW pw_n1038 = 906 := vrW_succ pw_n960 pw_w960
private theorem pw_w1039 : vrW pw_n1039 = 1814 := vrW_add pw_n1038 pw_n990 pw_w1038 pw_w990
private theorem pw_w1040 : vrW pw_n1040 = 3629 := vrW_mul pw_n1039 pw_n1039 pw_w1039 pw_w1039
private theorem pw_w1041 : vrW pw_n1041 = 4536 := vrW_add pw_n1040 pw_n1038 pw_w1040 pw_w1038
private theorem pw_w1042 : vrW pw_n1042 = 4567 := vrW_add pw_n1041 pw_n7 pw_w1041 pw_w7
private theorem pw_w1043 : vrW pw_n1043 = 4568 := vrW_succ pw_n1042 pw_w1042
private theorem pw_w1044 : vrFW pw_n1044 = 5478 := vrFW_eq pw_n1043 pw_n957 pw_w1043 pw_w957
private theorem pw_w1045 : vrFW pw_n1045 = 5509 := vrFW_exN 28 pw_n1044 pw_w1044
private theorem pw_w1046 : vrW pw_n1046 = 4537 := vrW_succ pw_n1041 pw_w1041
private theorem pw_w1047 : vrW pw_n1047 = 5448 := vrW_mul pw_n1046 pw_n958 pw_w1046 pw_w958
private theorem pw_w1048 : vrW pw_n1048 = 5449 := vrW_succ pw_n1047 pw_w1047
private theorem pw_w1049 : vrW pw_n1049 = 5878 := vrW_mul pw_n1048 pw_n978 pw_w1048 pw_w978
private theorem pw_w1050 : vrFW pw_n1050 = 6790 := vrFW_eq pw_n959 pw_n1049 pw_w959 pw_w1049
private theorem pw_w1051 : vrFW pw_n1051 = 7219 := vrFW_exN 426 pw_n1050 pw_w1050
private theorem pw_w1052 : vrFW pw_n1052 = 12729 := vrFW_and pw_n1045 pw_n1051 pw_w1045 pw_w1051
private theorem pw_w1053 : vrFW pw_n1053 = 14609 := vrFW_and pw_n994 pw_n1052 pw_w994 pw_w1052
private theorem pw_w1054 : vrW pw_n1054 = 1813 := vrW_add pw_n966 pw_n966 pw_w966 pw_w966
private theorem pw_w1055 : vrFW pw_n1055 = 2721 := vrFW_eq pw_n990 pw_n1054 pw_w990 pw_w1054
private theorem pw_w1056 : vrFW pw_n1056 = 17331 := vrFW_imp pw_n1053 pw_n1055 pw_w1053 pw_w1055
private theorem pw_w1057 : vrFW pw_n1057 = 31930 := vrFW_imp pw_n986 pw_n1056 pw_w986 pw_w1056
private theorem pw_w75295 : vrW pw_n75295 = 932 := vrW_var 930
private theorem pw_w75296 : vrW pw_n75296 = 934 := vrW_var 932
private theorem pw_w75297 : vrW pw_n75297 = 933 := vrW_succ pw_n75295 pw_w75295
private theorem pw_w75298 : vrFW pw_n75298 = 1871 := vrFW_eq pw_n962 pw_n75297 pw_w962 pw_w75297
private theorem pw_w75299 : vrFW pw_n75299 = 1902 := vrFW_exN 28 pw_n75298 pw_w75298
private theorem pw_w75300 : vrFW pw_n75300 = 17408 := vrFW_imp pw_n75299 pw_n987 pw_w75299 pw_w987
private theorem pw_w75301 : vrFW pw_n75301 = 18314 := vrFW_allN 903 pw_n75300 pw_w75300
private theorem pw_w75302 : vrFW pw_n75302 = 32920 := vrFW_imp pw_n75299 pw_n1012 pw_w75299 pw_w1012
private theorem pw_w75303 : vrFW pw_n75303 = 33828 := vrFW_allN 905 pw_n75302 pw_w75302
private theorem pw_w75304 : vrFW pw_n75304 = 34735 := vrFW_allN 904 pw_n75303 pw_w75303
private theorem pw_w75305 : vrFW pw_n75305 = 35641 := vrFW_allN 903 pw_n75304 pw_w75304
private theorem pw_w75306 : vrFW pw_n75306 = 53956 := vrFW_and pw_n75301 pw_n75305 pw_w75301 pw_w75305
private theorem pw_w75307 : vrFW pw_n75307 = 1870 := vrFW_eq pw_n962 pw_n75295 pw_w962 pw_w75295
private theorem pw_w75308 : vrFW pw_n75308 = 1901 := vrFW_exN 28 pw_n75307 pw_w75307
private theorem pw_w75309 : vrFW pw_n75309 = 33832 := vrFW_imp pw_n75308 pw_n1057 pw_w75308 pw_w1057
private theorem pw_w75310 : vrFW pw_n75310 = 34740 := vrFW_allN 905 pw_n75309 pw_w75309
private theorem pw_w75311 : vrFW pw_n75311 = 35647 := vrFW_allN 904 pw_n75310 pw_w75310
private theorem pw_w75312 : vrFW pw_n75312 = 36553 := vrFW_allN 903 pw_n75311 pw_w75311
private theorem pw_w75313 : vrW pw_n75313 = 965 := vrW_add pw_n75296 pw_n7 pw_w75296 pw_w7
private theorem pw_w75314 : vrW pw_n75314 = 966 := vrW_succ pw_n75313 pw_w75313
private theorem pw_w75315 : vrFW pw_n75315 = 1875 := vrFW_eq pw_n75314 pw_n956 pw_w75314 pw_w956
private theorem pw_w75316 : vrFW pw_n75316 = 1906 := vrFW_exN 28 pw_n75315 pw_w75315
private theorem pw_w75317 : vrW pw_n75317 = 1867 := vrW_add pw_n75295 pw_n75296 pw_w75295 pw_w75296
private theorem pw_w75318 : vrW pw_n75318 = 3735 := vrW_mul pw_n75317 pw_n75317 pw_w75317 pw_w75317
private theorem pw_w75319 : vrW pw_n75319 = 4668 := vrW_add pw_n75318 pw_n75295 pw_w75318 pw_w75295
private theorem pw_w75320 : vrW pw_n75320 = 4699 := vrW_add pw_n75319 pw_n7 pw_w75319 pw_w7
private theorem pw_w75321 : vrW pw_n75321 = 4700 := vrW_succ pw_n75320 pw_w75320
private theorem pw_w75322 : vrFW pw_n75322 = 5610 := vrFW_eq pw_n75321 pw_n957 pw_w75321 pw_w957
private theorem pw_w75323 : vrFW pw_n75323 = 5641 := vrFW_exN 28 pw_n75322 pw_w75322
private theorem pw_w75324 : vrW pw_n75324 = 4669 := vrW_succ pw_n75319 pw_w75319
private theorem pw_w75325 : vrW pw_n75325 = 5580 := vrW_mul pw_n75324 pw_n958 pw_w75324 pw_w958
private theorem pw_w75326 : vrW pw_n75326 = 5581 := vrW_succ pw_n75325 pw_w75325
private theorem pw_w75327 : vrW pw_n75327 = 6010 := vrW_mul pw_n75326 pw_n978 pw_w75326 pw_w978
private theorem pw_w75328 : vrFW pw_n75328 = 6922 := vrFW_eq pw_n959 pw_n75327 pw_w959 pw_w75327
private theorem pw_w75329 : vrFW pw_n75329 = 7351 := vrFW_exN 426 pw_n75328 pw_w75328
private theorem pw_w75330 : vrFW pw_n75330 = 12993 := vrFW_and pw_n75323 pw_n75329 pw_w75323 pw_w75329
private theorem pw_w75331 : vrFW pw_n75331 = 14900 := vrFW_and pw_n75316 pw_n75330 pw_w75316 pw_w75330
private theorem pw_w75332 : vrFW pw_n75332 = 51454 := vrFW_and pw_n75312 pw_n75331 pw_w75312 pw_w75331
private theorem pw_w75333 : vrFW pw_n75333 = 62446 := vrFW_and pw_n1035 pw_n75332 pw_w1035 pw_w75332
private theorem pw_w75334 : vrFW pw_n75334 = 116403 := vrFW_and pw_n75306 pw_n75333 pw_w75306 pw_w75333
private theorem pw_w75335 : vrFW pw_n75335 = 117315 := vrFW_exN 909 pw_n75334 pw_w75334
private theorem pw_w75336 : vrFW pw_n75336 = 118226 := vrFW_exN 908 pw_n75335 pw_w75335
private theorem pw_w75337 : vrFW pw_n75337 = 119136 := vrFW_exN 907 pw_n75336 pw_w75336
private theorem pw_w75338 : vrFW pw_n75338 = 120045 := vrFW_exN 906 pw_n75337 pw_w75337
private theorem pw_w75339 : vrFW pw_n75339 = 120980 := vrFW_exN 932 pw_n75338 pw_w75338
private theorem pw_w75340 : vrFW pw_n75340 = 121913 := vrFW_allN 930 pw_n75339 pw_w75339
private theorem pw_w75341 : vrW pw_n75341 = 933 := vrW_var 931
private theorem pw_w75342 : vrW pw_n75342 = 964 := vrW_add pw_n75341 pw_n7 pw_w75341 pw_w7
private theorem pw_w75343 : vrW pw_n75343 = 965 := vrW_succ pw_n75342 pw_w75342
private theorem pw_w75344 : vrFW pw_n75344 = 1874 := vrFW_eq pw_n75343 pw_n956 pw_w75343 pw_w956
private theorem pw_w75345 : vrFW pw_n75345 = 1905 := vrFW_exN 28 pw_n75344 pw_w75344
private theorem pw_w75346 : vrW pw_n75346 = 1866 := vrW_add pw_n75295 pw_n75341 pw_w75295 pw_w75341
private theorem pw_w75347 : vrW pw_n75347 = 3733 := vrW_mul pw_n75346 pw_n75346 pw_w75346 pw_w75346
private theorem pw_w75348 : vrW pw_n75348 = 4666 := vrW_add pw_n75347 pw_n75295 pw_w75347 pw_w75295
private theorem pw_w75349 : vrW pw_n75349 = 4697 := vrW_add pw_n75348 pw_n7 pw_w75348 pw_w7
private theorem pw_w75350 : vrW pw_n75350 = 4698 := vrW_succ pw_n75349 pw_w75349
private theorem pw_w75351 : vrFW pw_n75351 = 5608 := vrFW_eq pw_n75350 pw_n957 pw_w75350 pw_w957
private theorem pw_w75352 : vrFW pw_n75352 = 5639 := vrFW_exN 28 pw_n75351 pw_w75351
private theorem pw_w75353 : vrW pw_n75353 = 4667 := vrW_succ pw_n75348 pw_w75348
private theorem pw_w75354 : vrW pw_n75354 = 5578 := vrW_mul pw_n75353 pw_n958 pw_w75353 pw_w958
private theorem pw_w75355 : vrW pw_n75355 = 5579 := vrW_succ pw_n75354 pw_w75354
private theorem pw_w75356 : vrW pw_n75356 = 6008 := vrW_mul pw_n75355 pw_n978 pw_w75355 pw_w978
private theorem pw_w75357 : vrFW pw_n75357 = 6920 := vrFW_eq pw_n959 pw_n75356 pw_w959 pw_w75356
private theorem pw_w75358 : vrFW pw_n75358 = 7349 := vrFW_exN 426 pw_n75357 pw_w75357
private theorem pw_w75359 : vrFW pw_n75359 = 12989 := vrFW_and pw_n75352 pw_n75358 pw_w75352 pw_w75358
private theorem pw_w75360 : vrFW pw_n75360 = 14895 := vrFW_and pw_n75345 pw_n75359 pw_w75345 pw_w75359
private theorem pw_w75361 : vrFW pw_n75361 = 51449 := vrFW_and pw_n75312 pw_n75360 pw_w75312 pw_w75360
private theorem pw_w75362 : vrFW pw_n75362 = 62441 := vrFW_and pw_n1035 pw_n75361 pw_w1035 pw_w75361
private theorem pw_w75363 : vrFW pw_n75363 = 116398 := vrFW_and pw_n75306 pw_n75362 pw_w75306 pw_w75362
private theorem pw_w75364 : vrFW pw_n75364 = 117310 := vrFW_exN 909 pw_n75363 pw_w75363
private theorem pw_w75365 : vrFW pw_n75365 = 118221 := vrFW_exN 908 pw_n75364 pw_w75364
private theorem pw_w75366 : vrFW pw_n75366 = 119131 := vrFW_exN 907 pw_n75365 pw_w75365
private theorem pw_w75367 : vrFW pw_n75367 = 120040 := vrFW_exN 906 pw_n75366 pw_w75366
private theorem pw_w75368 : vrFW pw_n75368 = 1868 := vrFW_eq pw_n75341 pw_n75296 pw_w75341 pw_w75296
private theorem pw_w75369 : vrFW pw_n75369 = 121914 := vrFW_imp pw_n75338 pw_n75368 pw_w75338 pw_w75368
private theorem pw_w75370 : vrFW pw_n75370 = 241955 := vrFW_imp pw_n75367 pw_n75369 pw_w75367 pw_w75369
private theorem pw_w75371 : vrFW pw_n75371 = 242890 := vrFW_allN 932 pw_n75370 pw_w75370
private theorem pw_w75372 : vrFW pw_n75372 = 243824 := vrFW_allN 931 pw_n75371 pw_w75371
private theorem pw_w75373 : vrFW pw_n75373 = 244757 := vrFW_allN 930 pw_n75372 pw_w75372
private theorem pw_w75374 : vrFW pw_n75374 = 366671 := vrFW_and pw_n75340 pw_n75373 pw_w75340 pw_w75373
private theorem pw_w75375 : vrFW pw_n75375 = 940 := vrFW_eq pw_n962 pw_n13 pw_w962 pw_w13
private theorem pw_w75376 : vrFW pw_n75376 = 971 := vrFW_exN 28 pw_n75375 pw_w75375
private theorem pw_w75377 : vrFW pw_n75377 = 16477 := vrFW_imp pw_n75376 pw_n987 pw_w75376 pw_w987
private theorem pw_w75378 : vrFW pw_n75378 = 17383 := vrFW_allN 903 pw_n75377 pw_w75377
private theorem pw_w75379 : vrFW pw_n75379 = 31989 := vrFW_imp pw_n75376 pw_n1012 pw_w75376 pw_w1012
private theorem pw_w75380 : vrFW pw_n75380 = 32897 := vrFW_allN 905 pw_n75379 pw_w75379
private theorem pw_w75381 : vrFW pw_n75381 = 33804 := vrFW_allN 904 pw_n75380 pw_w75380
private theorem pw_w75382 : vrFW pw_n75382 = 34710 := vrFW_allN 903 pw_n75381 pw_w75381
private theorem pw_w75383 : vrFW pw_n75383 = 52094 := vrFW_and pw_n75378 pw_n75382 pw_w75378 pw_w75382
private theorem pw_w75384 : vrFW pw_n75384 = 939 := vrFW_eq pw_n962 pw_n12 pw_w962 pw_w12
private theorem pw_w75385 : vrFW pw_n75385 = 970 := vrFW_exN 28 pw_n75384 pw_w75384
private theorem pw_w75386 : vrFW pw_n75386 = 32901 := vrFW_imp pw_n75385 pw_n1057 pw_w75385 pw_w1057
private theorem pw_w75387 : vrFW pw_n75387 = 33809 := vrFW_allN 905 pw_n75386 pw_w75386
private theorem pw_w75388 : vrFW pw_n75388 = 34716 := vrFW_allN 904 pw_n75387 pw_w75387
private theorem pw_w75389 : vrFW pw_n75389 = 35622 := vrFW_allN 903 pw_n75388 pw_w75388
private theorem pw_w75390 : vrW pw_n75390 = 33 := vrW_add pw_n13 pw_n7 pw_w13 pw_w7
private theorem pw_w75391 : vrW pw_n75391 = 34 := vrW_succ pw_n75390 pw_w75390
private theorem pw_w75392 : vrFW pw_n75392 = 943 := vrFW_eq pw_n75391 pw_n956 pw_w75391 pw_w956
private theorem pw_w75393 : vrFW pw_n75393 = 974 := vrFW_exN 28 pw_n75392 pw_w75392
private theorem pw_w75394 : vrW pw_n75394 = 4 := vrW_add pw_n12 pw_n13 pw_w12 pw_w13
private theorem pw_w75395 : vrW pw_n75395 = 9 := vrW_mul pw_n75394 pw_n75394 pw_w75394 pw_w75394
private theorem pw_w75396 : vrW pw_n75396 = 11 := vrW_add pw_n75395 pw_n12 pw_w75395 pw_w12
private theorem pw_w75397 : vrW pw_n75397 = 42 := vrW_add pw_n75396 pw_n7 pw_w75396 pw_w7
private theorem pw_w75398 : vrW pw_n75398 = 43 := vrW_succ pw_n75397 pw_w75397
private theorem pw_w75399 : vrFW pw_n75399 = 953 := vrFW_eq pw_n75398 pw_n957 pw_w75398 pw_w957
private theorem pw_w75400 : vrFW pw_n75400 = 984 := vrFW_exN 28 pw_n75399 pw_w75399
private theorem pw_w75401 : vrW pw_n75401 = 12 := vrW_succ pw_n75396 pw_w75396
private theorem pw_w75402 : vrW pw_n75402 = 923 := vrW_mul pw_n75401 pw_n958 pw_w75401 pw_w958
private theorem pw_w75403 : vrW pw_n75403 = 924 := vrW_succ pw_n75402 pw_w75402
private theorem pw_w75404 : vrW pw_n75404 = 1353 := vrW_mul pw_n75403 pw_n978 pw_w75403 pw_w978
private theorem pw_w75405 : vrFW pw_n75405 = 2265 := vrFW_eq pw_n959 pw_n75404 pw_w959 pw_w75404
private theorem pw_w75406 : vrFW pw_n75406 = 2694 := vrFW_exN 426 pw_n75405 pw_w75405
private theorem pw_w75407 : vrFW pw_n75407 = 3679 := vrFW_and pw_n75400 pw_n75406 pw_w75400 pw_w75406
private theorem pw_w75408 : vrFW pw_n75408 = 4654 := vrFW_and pw_n75393 pw_n75407 pw_w75393 pw_w75407
private theorem pw_w75409 : vrFW pw_n75409 = 40277 := vrFW_and pw_n75389 pw_n75408 pw_w75389 pw_w75408
private theorem pw_w75410 : vrFW pw_n75410 = 51269 := vrFW_and pw_n1035 pw_n75409 pw_w1035 pw_w75409
private theorem pw_w75411 : vrFW pw_n75411 = 103364 := vrFW_and pw_n75383 pw_n75410 pw_w75383 pw_w75410
private theorem pw_w75412 : vrFW pw_n75412 = 104276 := vrFW_exN 909 pw_n75411 pw_w75411
private theorem pw_w75413 : vrFW pw_n75413 = 105187 := vrFW_exN 908 pw_n75412 pw_w75412
private theorem pw_w75414 : vrFW pw_n75414 = 106097 := vrFW_exN 907 pw_n75413 pw_w75413
private theorem pw_w75415 : vrFW pw_n75415 = 107006 := vrFW_exN 906 pw_n75414 pw_w75414
private theorem pw_w75416 : vrW pw_n75416 = 902 := vrW_var 900
private theorem pw_w75417 : vrW pw_n75417 = 903 := vrW_var 901
private theorem pw_w75418 : vrW pw_n75418 = 904 := vrW_var 902
private theorem pw_w75419 : vrW pw_n75419 = 903 := vrW_succ pw_n75416 pw_w75416
private theorem pw_w75420 : vrFW pw_n75420 = 1841 := vrFW_eq pw_n962 pw_n75419 pw_w962 pw_w75419
private theorem pw_w75421 : vrFW pw_n75421 = 1872 := vrFW_exN 28 pw_n75420 pw_w75420
private theorem pw_w75422 : vrFW pw_n75422 = 17378 := vrFW_imp pw_n75421 pw_n987 pw_w75421 pw_w987
private theorem pw_w75423 : vrFW pw_n75423 = 18284 := vrFW_allN 903 pw_n75422 pw_w75422
private theorem pw_w75424 : vrFW pw_n75424 = 32890 := vrFW_imp pw_n75421 pw_n1012 pw_w75421 pw_w1012
private theorem pw_w75425 : vrFW pw_n75425 = 33798 := vrFW_allN 905 pw_n75424 pw_w75424
private theorem pw_w75426 : vrFW pw_n75426 = 34705 := vrFW_allN 904 pw_n75425 pw_w75425
private theorem pw_w75427 : vrFW pw_n75427 = 35611 := vrFW_allN 903 pw_n75426 pw_w75426
private theorem pw_w75428 : vrFW pw_n75428 = 53896 := vrFW_and pw_n75423 pw_n75427 pw_w75423 pw_w75427
private theorem pw_w75429 : vrFW pw_n75429 = 1840 := vrFW_eq pw_n962 pw_n75416 pw_w962 pw_w75416
private theorem pw_w75430 : vrFW pw_n75430 = 1871 := vrFW_exN 28 pw_n75429 pw_w75429
private theorem pw_w75431 : vrFW pw_n75431 = 33802 := vrFW_imp pw_n75430 pw_n1057 pw_w75430 pw_w1057
private theorem pw_w75432 : vrFW pw_n75432 = 34710 := vrFW_allN 905 pw_n75431 pw_w75431
private theorem pw_w75433 : vrFW pw_n75433 = 35617 := vrFW_allN 904 pw_n75432 pw_w75432
private theorem pw_w75434 : vrFW pw_n75434 = 36523 := vrFW_allN 903 pw_n75433 pw_w75433
private theorem pw_w75435 : vrW pw_n75435 = 934 := vrW_add pw_n75417 pw_n7 pw_w75417 pw_w7
private theorem pw_w75436 : vrW pw_n75436 = 935 := vrW_succ pw_n75435 pw_w75435
private theorem pw_w75437 : vrFW pw_n75437 = 1844 := vrFW_eq pw_n75436 pw_n956 pw_w75436 pw_w956
private theorem pw_w75438 : vrFW pw_n75438 = 1875 := vrFW_exN 28 pw_n75437 pw_w75437
private theorem pw_w75439 : vrW pw_n75439 = 1806 := vrW_add pw_n75416 pw_n75417 pw_w75416 pw_w75417
private theorem pw_w75440 : vrW pw_n75440 = 3613 := vrW_mul pw_n75439 pw_n75439 pw_w75439 pw_w75439
private theorem pw_w75441 : vrW pw_n75441 = 4516 := vrW_add pw_n75440 pw_n75416 pw_w75440 pw_w75416
private theorem pw_w75442 : vrW pw_n75442 = 4547 := vrW_add pw_n75441 pw_n7 pw_w75441 pw_w7
private theorem pw_w75443 : vrW pw_n75443 = 4548 := vrW_succ pw_n75442 pw_w75442
private theorem pw_w75444 : vrFW pw_n75444 = 5458 := vrFW_eq pw_n75443 pw_n957 pw_w75443 pw_w957
private theorem pw_w75445 : vrFW pw_n75445 = 5489 := vrFW_exN 28 pw_n75444 pw_w75444
private theorem pw_w75446 : vrW pw_n75446 = 4517 := vrW_succ pw_n75441 pw_w75441
private theorem pw_w75447 : vrW pw_n75447 = 5428 := vrW_mul pw_n75446 pw_n958 pw_w75446 pw_w958
private theorem pw_w75448 : vrW pw_n75448 = 5429 := vrW_succ pw_n75447 pw_w75447
private theorem pw_w75449 : vrW pw_n75449 = 5858 := vrW_mul pw_n75448 pw_n978 pw_w75448 pw_w978
private theorem pw_w75450 : vrFW pw_n75450 = 6770 := vrFW_eq pw_n959 pw_n75449 pw_w959 pw_w75449
private theorem pw_w75451 : vrFW pw_n75451 = 7199 := vrFW_exN 426 pw_n75450 pw_w75450
private theorem pw_w75452 : vrFW pw_n75452 = 12689 := vrFW_and pw_n75445 pw_n75451 pw_w75445 pw_w75451
private theorem pw_w75453 : vrFW pw_n75453 = 14565 := vrFW_and pw_n75438 pw_n75452 pw_w75438 pw_w75452
private theorem pw_w75454 : vrFW pw_n75454 = 51089 := vrFW_and pw_n75434 pw_n75453 pw_w75434 pw_w75453
private theorem pw_w75455 : vrFW pw_n75455 = 62081 := vrFW_and pw_n1035 pw_n75454 pw_w1035 pw_w75454
private theorem pw_w75456 : vrFW pw_n75456 = 115978 := vrFW_and pw_n75428 pw_n75455 pw_w75428 pw_w75455
private theorem pw_w75457 : vrFW pw_n75457 = 116890 := vrFW_exN 909 pw_n75456 pw_w75456
private theorem pw_w75458 : vrFW pw_n75458 = 117801 := vrFW_exN 908 pw_n75457 pw_w75457
private theorem pw_w75459 : vrFW pw_n75459 = 118711 := vrFW_exN 907 pw_n75458 pw_w75458
private theorem pw_w75460 : vrFW pw_n75460 = 119620 := vrFW_exN 906 pw_n75459 pw_w75459
private theorem pw_w75461 : vrW pw_n75461 = 1807 := vrW_add pw_n75417 pw_n75417 pw_w75417 pw_w75417
private theorem pw_w75462 : vrFW pw_n75462 = 2712 := vrFW_eq pw_n75418 pw_n75461 pw_w75418 pw_w75461
private theorem pw_w75463 : vrW pw_n75463 = 904 := vrW_succ pw_n75419 pw_w75419
private theorem pw_w75464 : vrFW pw_n75464 = 1842 := vrFW_eq pw_n962 pw_n75463 pw_w962 pw_w75463
private theorem pw_w75465 : vrFW pw_n75465 = 1873 := vrFW_exN 28 pw_n75464 pw_w75464
private theorem pw_w75466 : vrFW pw_n75466 = 17379 := vrFW_imp pw_n75465 pw_n987 pw_w75465 pw_w987
private theorem pw_w75467 : vrFW pw_n75467 = 18285 := vrFW_allN 903 pw_n75466 pw_w75466
private theorem pw_w75468 : vrFW pw_n75468 = 32891 := vrFW_imp pw_n75465 pw_n1012 pw_w75465 pw_w1012
private theorem pw_w75469 : vrFW pw_n75469 = 33799 := vrFW_allN 905 pw_n75468 pw_w75468
private theorem pw_w75470 : vrFW pw_n75470 = 34706 := vrFW_allN 904 pw_n75469 pw_w75469
private theorem pw_w75471 : vrFW pw_n75471 = 35612 := vrFW_allN 903 pw_n75470 pw_w75470
private theorem pw_w75472 : vrFW pw_n75472 = 53898 := vrFW_and pw_n75467 pw_n75471 pw_w75467 pw_w75471
private theorem pw_w75473 : vrFW pw_n75473 = 33803 := vrFW_imp pw_n75421 pw_n1057 pw_w75421 pw_w1057
private theorem pw_w75474 : vrFW pw_n75474 = 34711 := vrFW_allN 905 pw_n75473 pw_w75473
private theorem pw_w75475 : vrFW pw_n75475 = 35618 := vrFW_allN 904 pw_n75474 pw_w75474
private theorem pw_w75476 : vrFW pw_n75476 = 36524 := vrFW_allN 903 pw_n75475 pw_w75475
private theorem pw_w75477 : vrW pw_n75477 = 935 := vrW_add pw_n75418 pw_n7 pw_w75418 pw_w7
private theorem pw_w75478 : vrW pw_n75478 = 936 := vrW_succ pw_n75477 pw_w75477
private theorem pw_w75479 : vrFW pw_n75479 = 1845 := vrFW_eq pw_n75478 pw_n956 pw_w75478 pw_w956
private theorem pw_w75480 : vrFW pw_n75480 = 1876 := vrFW_exN 28 pw_n75479 pw_w75479
private theorem pw_w75481 : vrW pw_n75481 = 1808 := vrW_add pw_n75419 pw_n75418 pw_w75419 pw_w75418
private theorem pw_w75482 : vrW pw_n75482 = 3617 := vrW_mul pw_n75481 pw_n75481 pw_w75481 pw_w75481
private theorem pw_w75483 : vrW pw_n75483 = 4521 := vrW_add pw_n75482 pw_n75419 pw_w75482 pw_w75419
private theorem pw_w75484 : vrW pw_n75484 = 4552 := vrW_add pw_n75483 pw_n7 pw_w75483 pw_w7
private theorem pw_w75485 : vrW pw_n75485 = 4553 := vrW_succ pw_n75484 pw_w75484
private theorem pw_w75486 : vrFW pw_n75486 = 5463 := vrFW_eq pw_n75485 pw_n957 pw_w75485 pw_w957
private theorem pw_w75487 : vrFW pw_n75487 = 5494 := vrFW_exN 28 pw_n75486 pw_w75486
private theorem pw_w75488 : vrW pw_n75488 = 4522 := vrW_succ pw_n75483 pw_w75483
private theorem pw_w75489 : vrW pw_n75489 = 5433 := vrW_mul pw_n75488 pw_n958 pw_w75488 pw_w958
private theorem pw_w75490 : vrW pw_n75490 = 5434 := vrW_succ pw_n75489 pw_w75489
private theorem pw_w75491 : vrW pw_n75491 = 5863 := vrW_mul pw_n75490 pw_n978 pw_w75490 pw_w978
private theorem pw_w75492 : vrFW pw_n75492 = 6775 := vrFW_eq pw_n959 pw_n75491 pw_w959 pw_w75491
private theorem pw_w75493 : vrFW pw_n75493 = 7204 := vrFW_exN 426 pw_n75492 pw_w75492
private theorem pw_w75494 : vrFW pw_n75494 = 12699 := vrFW_and pw_n75487 pw_n75493 pw_w75487 pw_w75493
private theorem pw_w75495 : vrFW pw_n75495 = 14576 := vrFW_and pw_n75480 pw_n75494 pw_w75480 pw_w75494
private theorem pw_w75496 : vrFW pw_n75496 = 51101 := vrFW_and pw_n75476 pw_n75495 pw_w75476 pw_w75495
private theorem pw_w75497 : vrFW pw_n75497 = 62093 := vrFW_and pw_n1035 pw_n75496 pw_w1035 pw_w75496
private theorem pw_w75498 : vrFW pw_n75498 = 115992 := vrFW_and pw_n75472 pw_n75497 pw_w75472 pw_w75497
private theorem pw_w75499 : vrFW pw_n75499 = 116904 := vrFW_exN 909 pw_n75498 pw_w75498
private theorem pw_w75500 : vrFW pw_n75500 = 117815 := vrFW_exN 908 pw_n75499 pw_w75499
private theorem pw_w75501 : vrFW pw_n75501 = 118725 := vrFW_exN 907 pw_n75500 pw_w75500
private theorem pw_w75502 : vrFW pw_n75502 = 119634 := vrFW_exN 906 pw_n75501 pw_w75501
private theorem pw_w75503 : vrFW pw_n75503 = 122347 := vrFW_imp pw_n75462 pw_n75502 pw_w75462 pw_w75502
private theorem pw_w75504 : vrFW pw_n75504 = 241968 := vrFW_imp pw_n75460 pw_n75503 pw_w75460 pw_w75503
private theorem pw_w75505 : vrFW pw_n75505 = 242873 := vrFW_allN 902 pw_n75504 pw_w75504
private theorem pw_w75506 : vrFW pw_n75506 = 243777 := vrFW_allN 901 pw_n75505 pw_w75505
private theorem pw_w75507 : vrFW pw_n75507 = 244680 := vrFW_allN 900 pw_n75506 pw_w75506
private theorem pw_w75508 : vrFW pw_n75508 = 351687 := vrFW_and pw_n75415 pw_n75507 pw_w75415 pw_w75507
private theorem pw_w75509 : vrFW pw_n75509 = 718359 := vrFW_and pw_n75374 pw_n75508 pw_w75374 pw_w75508

theorem k2_power_formula_asciiLen : vrFW k2_power_formula = 718359 := pw_w75509

theorem k2_power_formula_isClosed : k2_power_formula.isClosed = true := rfl

theorem k2_power_formula_cleanForm : cleanForm k2_power_formula = true := rfl

/-! ### 6B. Verbatim `43`-Line, `18`-Rule Closed Sub-Derivation `L24594` (`f71564`) -/

private def s_n7 : ProtocolC.VerifiedReplay.Term := .var 28
private def s_n12 : ProtocolC.VerifiedReplay.Term := .zero
private def s_n2903 : ProtocolC.VerifiedReplay.Term := .var 20
private def s_n2904 : ProtocolC.VerifiedReplay.Term := .succ s_n2903
private def s_n4756 : ProtocolC.VerifiedReplay.Term := .add s_n2903 s_n12
private def s_n4757 : ProtocolC.VerifiedReplay.Formula := .eq s_n4756 s_n2903
private def s_n4758 : ProtocolC.VerifiedReplay.Formula := .allN 20 s_n4757
private def s_n4759 : ProtocolC.VerifiedReplay.Term := .var 21
private def s_n4760 : ProtocolC.VerifiedReplay.Term := .succ s_n4759
private def s_n4761 : ProtocolC.VerifiedReplay.Term := .add s_n2903 s_n4760
private def s_n4762 : ProtocolC.VerifiedReplay.Term := .add s_n2903 s_n4759
private def s_n4763 : ProtocolC.VerifiedReplay.Term := .succ s_n4762
private def s_n4764 : ProtocolC.VerifiedReplay.Formula := .eq s_n4761 s_n4763
private def s_n4765 : ProtocolC.VerifiedReplay.Formula := .allN 21 s_n4764
private def s_n4766 : ProtocolC.VerifiedReplay.Formula := .allN 20 s_n4765
private def s_n5192 : ProtocolC.VerifiedReplay.Formula := .eq s_n12 s_n12
private def s_n5656 : ProtocolC.VerifiedReplay.Formula := .eq s_n2904 s_n4760
private def s_n5657 : ProtocolC.VerifiedReplay.Formula := .eq s_n2903 s_n4759
private def s_n5658 : ProtocolC.VerifiedReplay.Formula := .imp s_n5656 s_n5657
private def s_n5659 : ProtocolC.VerifiedReplay.Formula := .allN 21 s_n5658
private def s_n5660 : ProtocolC.VerifiedReplay.Formula := .allN 20 s_n5659
private def s_n5661 : ProtocolC.VerifiedReplay.Term := .var 0
private def s_n5663 : ProtocolC.VerifiedReplay.Term := .var 1
private def s_n5664 : ProtocolC.VerifiedReplay.Term := .add s_n5663 s_n12
private def s_n5668 : ProtocolC.VerifiedReplay.Formula := .eq s_n5664 s_n5663
private def s_n5689 : ProtocolC.VerifiedReplay.Term := .add s_n5663 s_n4760
private def s_n5690 : ProtocolC.VerifiedReplay.Term := .add s_n5663 s_n4759
private def s_n5691 : ProtocolC.VerifiedReplay.Term := .succ s_n5690
private def s_n5692 : ProtocolC.VerifiedReplay.Formula := .eq s_n5689 s_n5691
private def s_n5693 : ProtocolC.VerifiedReplay.Formula := .allN 21 s_n5692
private def s_n71444 : ProtocolC.VerifiedReplay.Term := .add s_n5663 s_n7
private def s_n71445 : ProtocolC.VerifiedReplay.Term := .succ s_n71444
private def s_n71448 : ProtocolC.VerifiedReplay.Term := .var 3
private def s_n71449 : ProtocolC.VerifiedReplay.Term := .add s_n5663 s_n71448
private def s_n71450 : ProtocolC.VerifiedReplay.Term := .succ s_n71449
private def s_n71456 : ProtocolC.VerifiedReplay.Term := .var 8
private def s_n71459 : ProtocolC.VerifiedReplay.Term := .succ s_n5661
private def s_n71466 : ProtocolC.VerifiedReplay.Formula := .eq s_n71445 s_n5661
private def s_n71467 : ProtocolC.VerifiedReplay.Formula := .exN 28 s_n71466
private def s_n71477 : ProtocolC.VerifiedReplay.Formula := .eq s_n71445 s_n71459
private def s_n71478 : ProtocolC.VerifiedReplay.Formula := .exN 28 s_n71477
private def s_n71482 : ProtocolC.VerifiedReplay.Formula := .eq s_n5663 s_n5661
private def s_n71489 : ProtocolC.VerifiedReplay.Formula := .eq s_n5663 s_n5664
private def s_n71517 : ProtocolC.VerifiedReplay.Term := .var 4
private def s_n71518 : ProtocolC.VerifiedReplay.Term := .succ s_n71517
private def s_n71519 : ProtocolC.VerifiedReplay.Formula := .eq s_n12 s_n71518
private def s_n71520 : ProtocolC.VerifiedReplay.Formula := .exN 4 s_n71519
private def s_n71521 : ProtocolC.VerifiedReplay.Formula := .or s_n5192 s_n71520
private def s_n71522 : ProtocolC.VerifiedReplay.Formula := .eq s_n5661 s_n12
private def s_n71523 : ProtocolC.VerifiedReplay.Formula := .eq s_n5661 s_n71518
private def s_n71524 : ProtocolC.VerifiedReplay.Formula := .exN 4 s_n71523
private def s_n71525 : ProtocolC.VerifiedReplay.Formula := .or s_n71522 s_n71524
private def s_n71526 : ProtocolC.VerifiedReplay.Formula := .eq s_n71459 s_n71459
private def s_n71527 : ProtocolC.VerifiedReplay.Formula := .eq s_n71459 s_n71518
private def s_n71528 : ProtocolC.VerifiedReplay.Formula := .exN 4 s_n71527
private def s_n71529 : ProtocolC.VerifiedReplay.Formula := .eq s_n71459 s_n12
private def s_n71530 : ProtocolC.VerifiedReplay.Formula := .or s_n71529 s_n71528
private def s_n71531 : ProtocolC.VerifiedReplay.Formula := .imp s_n71525 s_n71530
private def s_n71532 : ProtocolC.VerifiedReplay.Formula := .allN 0 s_n71531
private def s_n71533 : ProtocolC.VerifiedReplay.Formula := .allN 0 s_n71525
private def s_n71534 : ProtocolC.VerifiedReplay.Formula := .eq s_n71450 s_n71459
private def s_n71535 : ProtocolC.VerifiedReplay.Formula := .eq s_n71450 s_n4760
private def s_n71536 : ProtocolC.VerifiedReplay.Formula := .eq s_n71449 s_n4759
private def s_n71537 : ProtocolC.VerifiedReplay.Formula := .imp s_n71535 s_n71536
private def s_n71538 : ProtocolC.VerifiedReplay.Formula := .allN 21 s_n71537
private def s_n71539 : ProtocolC.VerifiedReplay.Formula := .eq s_n71449 s_n5661
private def s_n71540 : ProtocolC.VerifiedReplay.Formula := .imp s_n71534 s_n71539
private def s_n71541 : ProtocolC.VerifiedReplay.Formula := .eq s_n71448 s_n12
private def s_n71542 : ProtocolC.VerifiedReplay.Term := .add s_n5663 s_n71456
private def s_n71543 : ProtocolC.VerifiedReplay.Formula := .eq s_n71449 s_n5664
private def s_n71544 : ProtocolC.VerifiedReplay.Formula := .eq s_n5664 s_n71449
private def s_n71545 : ProtocolC.VerifiedReplay.Formula := .eq s_n5663 s_n71449
private def s_n71546 : ProtocolC.VerifiedReplay.Formula := .or s_n71467 s_n71482
private def s_n71547 : ProtocolC.VerifiedReplay.Formula := .eq s_n71448 s_n71518
private def s_n71548 : ProtocolC.VerifiedReplay.Formula := .exN 4 s_n71547
private def s_n71549 : ProtocolC.VerifiedReplay.Formula := .or s_n71541 s_n71548
private def s_n71550 : ProtocolC.VerifiedReplay.Term := .var 6
private def s_n71551 : ProtocolC.VerifiedReplay.Term := .succ s_n71550
private def s_n71552 : ProtocolC.VerifiedReplay.Formula := .eq s_n71448 s_n71551
private def s_n71553 : ProtocolC.VerifiedReplay.Term := .add s_n5663 s_n71551
private def s_n71554 : ProtocolC.VerifiedReplay.Term := .add s_n5663 s_n71550
private def s_n71555 : ProtocolC.VerifiedReplay.Term := .succ s_n71554
private def s_n71556 : ProtocolC.VerifiedReplay.Formula := .eq s_n71553 s_n71555
private def s_n71557 : ProtocolC.VerifiedReplay.Formula := .eq s_n71555 s_n71553
private def s_n71558 : ProtocolC.VerifiedReplay.Formula := .eq s_n71449 s_n71553
private def s_n71559 : ProtocolC.VerifiedReplay.Formula := .eq s_n71553 s_n71449
private def s_n71560 : ProtocolC.VerifiedReplay.Formula := .eq s_n71555 s_n71449
private def s_n71561 : ProtocolC.VerifiedReplay.Formula := .eq s_n71555 s_n5661
private def s_n71562 : ProtocolC.VerifiedReplay.Formula := .imp s_n71478 s_n71546
private def s_n71563 : ProtocolC.VerifiedReplay.Formula := .allN 0 s_n71562
private def s_n71564 : ProtocolC.VerifiedReplay.Formula := .allN 1 s_n71563

/-- Verbatim `43`-line, `18`-rule closed sub-derivation (`L24594`) from `tree3-gram-k2-power-native.json.gz`. -/
def k2_l24594_dag : DedDAG := [
  .addzero,
  .addsucc,
  .succinj,
  .reflex s_n12,
  .hyp s_n71525,
  .reflex s_n71459,
  .hyp s_n71478,
  .hyp s_n71534,
  .hyp s_n71541,
  .hyp s_n71548,
  .hyp s_n71552,
  .specN 0 s_n5663,
  .specN 1 s_n5663,
  .orleft 3 s_n71520,
  .witnessN 5 4 s_n71527 s_n5661,
  .specN 2 s_n71449,
  .cong 8 8 s_n71542,
  .cong 10 8 s_n71542,
  .sym 11,
  .orright 14 s_n71529,
  .specN 15 s_n5661,
  .sym 16,
  .specN 12 s_n71550,
  .sym 17,
  .sym 22,
  .intro 4 19,
  .apply 20 7,
  .genN 25 0,
  .trans 18 21,
  .trans 24 23,
  .ind 13 27 0 s_n71525,
  .specN 30 s_n71448,
  .trans 28 26,
  .orright 32 s_n71467,
  .trans 29 26,
  .witnessN 34 28 s_n71466 s_n71550,
  .orleft 35 s_n71482,
  .openN 9 10 36 6,
  .cases 31 8 33 9 37,
  .openN 6 7 38 3,
  .intro 6 39,
  .genN 40 0,
  .genN 41 1
]

def k2_l24594_target : ProtocolC.VerifiedReplay.Formula := s_n71564

def k2_l24594_stats : LineStats := ⟨47, 170, 170, true⟩

set_option maxRecDepth 16384 in
theorem k2_l24594_analyzeDed :
    analyzeDed k2_l24594_dag = some (k2_l24594_target, k2_l24594_stats) := rfl

theorem k2_l24594_checkDed :
    ProtocolC.VerifiedReplay.checkDed k2_l24594_dag = some k2_l24594_target := rfl

theorem k2_l24594_dagArithInd : dagArithInd k2_l24594_dag = true := rfl

theorem k2_l24594_target_closed : k2_l24594_target.isClosed = true := rfl

theorem k2_l24594_target_asciiLen : vrFW k2_l24594_target = 154 := rfl

theorem k2_l24594_noShadow_check : checkLinesNoShadow k2_l24594_dag = true := rfl

theorem k2_l24594_noShadowDed :
    HoldsNoShadowDed
      (checkDed_to_NatDed_public k2_l24594_dag k2_l24594_target k2_l24594_checkDed k2_l24594_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed
    k2_l24594_dag k2_l24594_target k2_l24594_checkDed k2_l24594_dagArithInd k2_l24594_noShadow_check

def k2_l24594_certified_rwProof_below_tower_1000 :=
  compileAnalyzedDed_certified_below_tower_1000
    k2_l24594_dag k2_l24594_target k2_l24594_stats k2_l24594_analyzeDed rfl
    (s := 6) (w := 8) (by decide) (by decide) (by decide)

theorem k2_l24594_rwLen_lt_pow52 :
    rwLen k2_l24594_certified_rwProof_below_tower_1000.1 < 2 ^ 52 :=
  Nat.lt_of_le_of_lt k2_l24594_certified_rwProof_below_tower_1000.2.2.1 (by decide)

theorem k2_l24594_rwLen_lt_tower_1000 :
    rwLen k2_l24594_certified_rwProof_below_tower_1000.1 < ProtocolC.ReceiptComposition.tower 1000 :=
  Nat.lt_of_le_of_lt k2_l24594_certified_rwProof_below_tower_1000.2.2.2.1 tower_5_lt_tower_1000

theorem k2_l24594_sound : ∀ env : Env, holds env (vrFormToTC k2_l24594_target) :=
  rwProof_sound k2_l24594_certified_rwProof_below_tower_1000.1

/-! ### 6C. Live End-to-End Execution of `prefixTree`, `PrefixChunk`, `compilePowerToK2_certified`,
    and `splicePowerToK2_certified` -/

def livePremForm : ProtocolC.VerifiedReplay.Formula :=
  .exN 28 (.eq (.succ (.add .zero (.var 28))) (.succ .zero))

def liveConcForm : ProtocolC.VerifiedReplay.Formula :=
  .or (.exN 28 (.eq (.succ (.add .zero (.var 28))) .zero)) (.eq .zero .zero)

def liveInstDag : DedDAG :=
  k2_l24594_dag ++ [.specN 42 .zero, .specN 43 .zero]

def liveInstStats : LineStats := ⟨49, 170, 170, true⟩

set_option maxRecDepth 16384 in
theorem liveInst_analyzeDed :
    analyzeDed liveInstDag = some (.imp livePremForm liveConcForm, liveInstStats) := rfl

/-- Live execution of `compilePowerToK2_certified` on the `45`-line instantiated `L24594` arrow. -/
def liveArrowCert :=
  compilePowerToK2_certified liveInstDag livePremForm liveConcForm liveInstStats
    liveInst_analyzeDed rfl (by decide) (by decide)

/-- Concrete `4`-line closed premise derivation verified step-by-step via our `prefixTree`,
    `PrefixChunk`, `prefixChunk_compose`, and `checkStep_*` / `analyzeStep_*` engine. -/
def livePremDag : DedDAG :=
  [ .addzero,
    .specN 0 .zero,
    .cong 1 0 (.succ (.var 0)),
    .witnessN 2 28 (.eq (.succ (.add .zero (.var 28))) (.succ .zero)) .zero ]

private def livePremCL0 : CheckedLine := ⟨paAddZero, [], false⟩
private def livePremCL1 : CheckedLine := ⟨.eq (.add .zero .zero) .zero, [], false⟩
private def livePremCL2 : CheckedLine := ⟨.eq (.succ (.add .zero .zero)) (.succ .zero), [], false⟩
private def livePremCL3 : CheckedLine := ⟨livePremForm, [], false⟩

private def livePremST0 : LineStats := ⟨1, 2, 70, true⟩
private def livePremST1 : LineStats := ⟨2, 2, 70, true⟩
private def livePremST2 : LineStats := ⟨3, 2, 70, true⟩
private def livePremST3 : LineStats := ⟨4, 2, 70, true⟩

private def livePremFullD : PTree CheckedLine :=
  (((PTree.empty.set 0 livePremCL0).set 1 livePremCL1).set 2 livePremCL2).set 3 livePremCL3

private def livePremFullS : PTree LineStats :=
  (((PTree.empty.set 0 livePremST0).set 1 livePremST1).set 2 livePremST2).set 3 livePremST3

private theorem livePrem_c0 :
    checkStep (prefixTree livePremFullD 0) 0 .addzero = some livePremCL0 :=
  checkStep_addzero _ 0

private theorem livePrem_k0 :
    analyzeStep (prefixTree livePremFullD 0) (prefixTree livePremFullS 0) .addzero livePremCL0 true =
      livePremST0 :=
  analyzeStep_addzero _ _

private theorem livePrem_c1 :
    checkStep (prefixTree livePremFullD 1) 1 (.specN 0 .zero) = some livePremCL1 :=
  checkStep_specN
    (prefixTree_get_eq livePremFullD (i := 0) (n := 1) (by decide) (by decide) rfl) rfl rfl

private theorem livePrem_k1 :
    analyzeStep (prefixTree livePremFullD 1) (prefixTree livePremFullS 1) (.specN 0 .zero)
      livePremCL1 true = livePremST1 :=
  analyzeStep_specN livePremCL0 livePremCL1 livePremST0 .zero
    (prefixTree_get_eq livePremFullD (i := 0) (n := 1) (by decide) (by decide) rfl)
    (prefixTree_get_eq livePremFullS (i := 0) (n := 1) (by decide) (by decide) rfl)
    rfl rfl rfl (cleanForm_eq _ _)

private theorem livePrem_c2 :
    checkStep (prefixTree livePremFullD 2) 2 (.cong 1 0 (.succ (.var 0))) = some livePremCL2 :=
  checkStep_cong
    (prefixTree_get_eq livePremFullD (i := 1) (n := 2) (by decide) (by decide) rfl) rfl rfl rfl

private theorem livePrem_k2 :
    analyzeStep (prefixTree livePremFullD 2) (prefixTree livePremFullS 2)
      (.cong 1 0 (.succ (.var 0))) livePremCL2 true = livePremST2 :=
  analyzeStep_cong livePremCL1 livePremCL2 livePremST1 0 (.succ (.var 0))
    (.add .zero .zero) .zero (.succ (.add .zero .zero)) (.succ .zero)
    (prefixTree_get_eq livePremFullD (i := 1) (n := 2) (by decide) (by decide) rfl)
    (prefixTree_get_eq livePremFullS (i := 1) (n := 2) (by decide) (by decide) rfl)
    rfl rfl rfl rfl rfl rfl rfl

private theorem livePrem_c3 :
    checkStep (prefixTree livePremFullD 3) 3
      (.witnessN 2 28 (.eq (.succ (.add .zero (.var 28))) (.succ .zero)) .zero) =
      some livePremCL3 :=
  checkStep_witnessN
    (prefixTree_get_eq livePremFullD (i := 2) (n := 3) (by decide) (by decide) rfl) rfl

private theorem livePrem_k3 :
    analyzeStep (prefixTree livePremFullD 3) (prefixTree livePremFullS 3)
      (.witnessN 2 28 (.eq (.succ (.add .zero (.var 28))) (.succ .zero)) .zero)
      livePremCL3 true = livePremST3 :=
  analyzeStep_witnessN (.eq (.succ (.add .zero (.var 28))) (.succ .zero)) .zero
    livePremCL3 livePremST2
    (prefixTree_get_eq livePremFullS (i := 2) (n := 3) (by decide) (by decide) rfl)
    rfl rfl (cleanForm_exN_of_not_boundN rfl (cleanForm_eq _ _))

/-- Exact `analyzeDed` certification of `livePremDag` proved ENTIRELY via `PrefixChunk`,
    `prefixChunk_compose`, `analyzeDedAux_last_prefix`, and our `checkStep_*` / `analyzeStep_*`
    + `O(1)` `cleanForm_*` rule library (ZERO raw `rfl` on `analyzeDed`)! -/
theorem livePrem_analyzeDed_via_prefixChunks :
    analyzeDed livePremDag = some (livePremForm, livePremST3) := by
  have ch0 := prefixChunk_singleton (fullD := livePremFullD) (fullS := livePremFullS)
    (by decide) rfl rfl rfl livePrem_c0 livePrem_k0
  have ch1 := prefixChunk_singleton (fullD := livePremFullD) (fullS := livePremFullS)
    (by decide) rfl rfl rfl livePrem_c1 livePrem_k1
  have ch2 := prefixChunk_singleton (fullD := livePremFullD) (fullS := livePremFullS)
    (by decide) rfl rfl rfl livePrem_c2 livePrem_k2
  have ch012 := prefixChunk_compose (prefixChunk_compose ch0 ch1 (by simp)) ch2 (by simp)
  have hlast := analyzeDedAux_last_prefix (fullD := livePremFullD) (fullS := livePremFullS)
    (by decide) rfl livePrem_c3 livePrem_k3
  exact analyzeDed_finish_prefix (ch012 _ [] _ hlast) rfl

def livePremCert :=
  compileAnalyzedDed_certified_below_tower_1000
    livePremDag livePremForm livePremST3 livePrem_analyzeDed_via_prefixChunks rfl
    (s := 3) (w := 8) (by decide) (by decide) (by decide)

/-- Live end-to-end execution of `splicePowerToK2_certified` via `CertifiedShardCompilation.rwCutMP`! -/
def liveSplicedConcCert :=
  splicePowerToK2_certified liveInstDag livePremForm liveConcForm liveInstStats
    liveInst_analyzeDed rfl (by decide) (by decide) (by decide) (by decide)
    livePremCert.1 livePremCert.2.1
    (Nat.le_trans livePremCert.2.2.1 (by decide))

theorem liveSplicedConc_sound : ∀ env : Env, holds env (vrFormToTC liveConcForm) :=
  rwProof_sound liveSplicedConcCert.1

end ProtocolC.CompiledR2PowerToK2BridgeRW
