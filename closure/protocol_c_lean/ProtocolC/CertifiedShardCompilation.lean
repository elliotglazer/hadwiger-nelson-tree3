/-
  Protocol C (`PC-TAIT-SHARDS`): Certified Live Shard & CutDAG Compilation
  ========================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.*` ONLY — ZERO Mathlib,
  ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO hardcoded paths).

  Closes `F-COST-01` and `F-COST-02` simultaneously end-to-end by:
    1. Coupling `NatDedToRWCompiler.compileNatDedToRW_rwLen_le` directly into
       `ReceiptComposition.oneSidedBound` and `ReceiptComposition.certified_rwProof_below_tower_1000`,
       packaging every qualifying checked `DedDAG` into a literal subtype witness
       `{ p : TargetCalculus.RWProof [nnf (vrFormToTC f) .pos] // checkDomain p ∧ rwLen p ≤ tower 1000 }`.
    2. Providing an `O(N log N)` kernel-reducible dynamic-programming analyzer (`analyzeDed`)
       proved sound against exact unshared `dedNodes`, unary-accurate `dedMaxWidth`, and
       `noShadowDed` — computing exact unshared bounds on large multi-hundred-line DAGs by `rfl`
       without exponentially unfolding proof trees inside Lean's kernel.
    3. Constructively compiling multi-node acyclic `VerifiedReplay.CutDAG` chains directly into
       a single closed `TargetCalculus.RWProof [nnf (vrFormToTC target) .pos]` (`compileCutChainToRW`
       and `compileCutDAG_certified_below_tower_1000`) preserving `checkDomain` and proving an
       explicit linear-sum unshared `TargetCalculus.rwLen` upper bound `≤ tower 1000`.
    4. Live kernel-verified compilation of real embedded repository shards (`arith_comm_assoc_cert`,
       `m1d_pow2_total_unique_cert`, `p10_1_cert`, `p9_1_row_major_and_side_match_cert`,
       `p3_1c_finite_grid_pigeonhole_cert`, and `multi_cut_pa_bridge_cert`) into genuine typed
       `TargetCalculus.RWProof` witnesses with explicit proved numerical `rwLen` ceilings
       `< tower 5 < tower 1000`.
-/

import ProtocolC.TargetCalculus
import ProtocolC.VerifiedReplay
import ProtocolC.ReceiptComposition
import ProtocolC.LiveShardChecks
import ProtocolC.RealShardReplay
import ProtocolC.NatDedToRWCompiler

namespace ProtocolC.CertifiedShardCompilation

open ProtocolC.TargetCalculus
open ProtocolC.NatDedToRWCompiler

/-! ## Section 1. Algebraic Coupling (`localStepCap` ↔ `oneSidedBound` ↔ `tower 1000`) -/

private theorem mul_le_mul_of_le {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)

private theorem pow4_mono {a b : Nat} (h : a ≤ b) : a ^ 4 ≤ b ^ 4 := by
  have h2 : a * a ≤ b * b := mul_le_mul_of_le h h
  have h4 : (a * a) * (a * a) ≤ (b * b) * (b * b) := mul_le_mul_of_le h2 h2
  have ha : a ^ 4 = (a * a) * (a * a) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have hb : b ^ 4 = (b * b) * (b * b) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  rw [ha, hb]; exact h4

theorem localStepCap_mono {a b : Nat} (h : a ≤ b) : localStepCap a ≤ localStepCap b :=
  Nat.mul_le_mul_left 32768 (pow4_mono (by omega))

theorem dedNodes_pos {Γ : List Form} {f : Form} (d : NatDed Γ f) : 1 ≤ dedNodes d := by
  cases d <;> simp [dedNodes] <;> omega

/-- Every local compilation step ceiling `localStepCap W = 32768 * (W + 32)^4` is strictly
    dominated by `ReceiptComposition.oneSidedLeafCap C W ≥ 2^20 * (W + 64)^4`. -/
theorem localStepCap_le_oneSidedLeafCap (C W : Nat) :
    localStepCap W ≤ ProtocolC.ReceiptComposition.oneSidedLeafCap C W := by
  unfold localStepCap ProtocolC.ReceiptComposition.oneSidedLeafCap
  have h1 : 32768 * (W + 32) ^ 4 ≤ 2 ^ 20 * (W + 64) ^ 4 :=
    mul_le_mul_of_le (by decide : 32768 ≤ 2 ^ 20) (pow4_mono (by omega : W + 32 ≤ W + 64))
  exact Nat.le_trans h1 (Nat.le_max_left _ _)

/-- Exact algebraic bridge: `S * localStepCap W ≤ ReceiptComposition.oneSidedBound S C W`
    for all `S, C, W : Nat`. -/
theorem mul_localStepCap_le_oneSidedBound (S C W : Nat) :
    S * localStepCap W ≤ ProtocolC.ReceiptComposition.oneSidedBound S C W := by
  have hL : localStepCap W ≤ ProtocolC.ReceiptComposition.oneSidedLeafCap C W :=
    localStepCap_le_oneSidedLeafCap C W
  have hSL : S * localStepCap W ≤ S * ProtocolC.ReceiptComposition.oneSidedLeafCap C W :=
    Nat.mul_le_mul_left S hL
  unfold ProtocolC.ReceiptComposition.oneSidedBound
  dsimp only
  generalize hLdef : ProtocolC.ReceiptComposition.oneSidedLeafCap C W = L at hSL ⊢
  have hL512 : 512 ≤ L := hLdef ▸ ProtocolC.ReceiptComposition.oneSidedLeafCap_ge_512 C W
  have hN16 : S * L ≤ 16 * (S * L) := by omega
  have hf2 : 1 ≤ 2 * (S * L) * L + L := by omega
  have hf3 : 1 ≤ 1 + (L + 2 * (S * L) + 2) / 2 := by omega
  have hp1 : 16 * (S * L) ≤ 16 * (S * L) * (2 * (S * L) * L + L) := by
    calc 16 * (S * L) = 16 * (S * L) * 1 := (Nat.mul_one _).symm
      _ ≤ 16 * (S * L) * (2 * (S * L) * L + L) := Nat.mul_le_mul_left _ hf2
  have hp2 : 16 * (S * L) * (2 * (S * L) * L + L) ≤
      16 * (S * L) * (2 * (S * L) * L + L) * (1 + (L + 2 * (S * L) + 2) / 2) := by
    calc 16 * (S * L) * (2 * (S * L) * L + L)
        = 16 * (S * L) * (2 * (S * L) * L + L) * 1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hf3
  exact Nat.le_trans hSL (Nat.le_trans hN16 (Nat.le_trans hp1 hp2))

/-- Direct coupling theorem (`F-COST-01` + `F-COST-02` zero-gap bridge):
    every compiled `TargetCalculus.RWProof` has exact unshared `TargetCalculus.rwLen`
    bounded by `ReceiptComposition.oneSidedBound (dedNodes d) C (dedMaxWidth d)`. -/
theorem compileNatDedToRW_rwLen_le_oneSidedBound {Γ : List Form} {f : Form}
    (d : NatDed Γ f) (hArith : isArithInd d) (C : Nat) :
    rwLen (compileNatDedToRW d hArith) ≤
      ProtocolC.ReceiptComposition.oneSidedBound (dedNodes d) C (dedMaxWidth d) :=
  Nat.le_trans (compileNatDedToRW_rwLen_le d hArith)
    (mul_localStepCap_le_oneSidedBound (dedNodes d) C (dedMaxWidth d))

/-- Tower helper: any `n ≤ 2 ^ e` with `e ≤ 65536` satisfies `n ≤ tower 5 < tower 1000`. -/
theorem le_tower_5_of_le_pow2 {n e : Nat} (hn : n ≤ 2 ^ e) (he : e ≤ 65536) :
    n ≤ ProtocolC.ReceiptComposition.tower 5 := by
  have h4 : e ≤ ProtocolC.ReceiptComposition.tower 4 := by
    rw [ProtocolC.ReceiptComposition.tower_four]; exact he
  have hpow : 2 ^ e ≤ ProtocolC.ReceiptComposition.tower 5 := by
    rw [show (5 : Nat) = 4 + 1 from rfl, ProtocolC.ReceiptComposition.tower_succ]
    exact Nat.pow_le_pow_right (by decide) h4
  exact Nat.le_trans hn hpow

theorem tower_5_lt_tower_1000 :
    ProtocolC.ReceiptComposition.tower 5 < ProtocolC.ReceiptComposition.tower 1000 :=
  ProtocolC.ReceiptComposition.tower_strictMono (by decide : 5 < 1000)

/-- **Coupled `checkDed` → `{ p : RWProof // checkDomain p ∧ rwLen p ≤ tower 1000 }` Packaging Theorem**:
    Directly constructs the typed `TargetCalculus.RWProof` witness with BOTH `checkDomain` and
    exact unshared `rwLen p ≤ tower 1000`. -/
def compileVerifiedDed_certified_below_tower_1000
    (dag : ProtocolC.VerifiedReplay.DedDAG) (f : ProtocolC.VerifiedReplay.Formula)
    (hCheck : ProtocolC.VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true)
    (hNoShadow : noShadowDed (checkDed_to_NatDed dag f hCheck hArith).1)
    (hBound : dedNodes (checkDed_to_NatDed dag f hCheck hArith).1 *
        localStepCap (dedMaxWidth (checkDed_to_NatDed dag f hCheck hArith).1) ≤
        ProtocolC.ReceiptComposition.tower 1000) :
    { p : RWProof [nnf (vrFormToTC f) .pos] //
        checkDomain p ∧ rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=
  let res := checkDed_to_NatDed dag f hCheck hArith
  ⟨compileNatDedToRW_closed res.1 res.2.down,
   compileNatDedToRW_preserves_domain res.1 res.2.down hNoShadow,
   Nat.le_trans (compileNatDedToRW_rwLen_le res.1 res.2.down) hBound⟩

/-- **Receipt-Coupled `checkDed` → `{ p : RWProof // checkDomain p ∧ rwLen p ≤ tower 1000 }`**:
    Plugs `compileNatDedToRW_rwLen_le_oneSidedBound` **directly** into
    `ReceiptComposition.certified_rwProof_below_tower_1000` (closing `F-COST-01` & `F-COST-02`
    simultaneously with zero decoupled parameter loophole!). -/
def compileVerifiedDed_coupled_receipt_below_tower_1000
    (dag : ProtocolC.VerifiedReplay.DedDAG) (f : ProtocolC.VerifiedReplay.Formula)
    (hCheck : ProtocolC.VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true)
    (hNoShadow : noShadowDed (checkDed_to_NatDed dag f hCheck hArith).1)
    {s w : Nat}
    (hS : dedNodes (checkDed_to_NatDed dag f hCheck hArith).1 < 2 ^ s)
    (hW : dedMaxWidth (checkDed_to_NatDed dag f hCheck hArith).1 + 64 < 2 ^ w)
    (hExp : 8 + 3 * s + 4 * max (20 + 4 * w) (9 + 4 + w) ≤ 65536) :
    { p : RWProof [nnf (vrFormToTC f) .pos] //
        checkDomain p ∧ rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=
  let res := checkDed_to_NatDed dag f hCheck hArith
  let p := compileNatDedToRW_closed res.1 res.2.down
  ⟨p,
   compileNatDedToRW_preserves_domain res.1 res.2.down hNoShadow,
   ProtocolC.ReceiptComposition.certified_rwProof_below_tower_1000 rwLen p
     (compileNatDedToRW_rwLen_le_oneSidedBound res.1 res.2.down 0)
     (dedNodes_pos res.1) hS (by decide : 0 + 14 < 2 ^ 4) hW hExp⟩

/-! ## Section 2. `O(N log N)` Pure-Kernel DP Analyzer (`analyzeDed`) & Constructive Certified Compiler

Computes exact unshared `dedNodes`, conservative unary-accurate `dedMaxWidth`, arithmetic-induction
admissibility, and binder-shadowing freedom in `O(N log N)` kernel steps via `PTree` — so real
multi-hundred-line repository shards certify by `rfl` in seconds without exponentially unfolding
`NatDed` or `RWProof` trees inside Lean's kernel.
-/

private theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp only [List.cons_append, listSum, ih]; omega

private theorem seqWidth_append_le (Δ1 Δ2 : List NNFForm) :
    seqWidth (Δ1 ++ Δ2) ≤ seqWidth Δ1 + seqWidth Δ2 := by
  simp only [seqWidth, groupWidth_eq, List.map_append, List.length_append, listSum_append]; omega

private theorem seqWidth_filter_le (Γ : List Form) (p : Form → Bool) :
    seqWidth (negCtx (Γ.filter p)) ≤ seqWidth (negCtx Γ) := by
  induction Γ with
  | nil => simp [negCtx, seqWidth, groupWidth_eq]
  | cons g gs ih =>
      have hlen : (gs.filter p).length ≤ gs.length := List.length_filter_le p gs
      simp only [List.filter]
      split
      · simp only [negCtx, List.map_cons, seqWidth, groupWidth_eq, List.length_cons, List.length_map, listSum] at ih ⊢; omega
      · simp only [negCtx, List.map_cons, seqWidth, groupWidth_eq, List.length_cons, List.length_map, listSum] at ih ⊢; omega

private theorem noShadowingNNF_dual_local (bN bS : List Nat) (f : NNFForm) :
    noShadowingNNF bN bS (dualNNF f) = noShadowingNNF bN bS f := by
  induction f generalizing bN bS with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, noShadowingNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, noShadowingNNF, ih]

private theorem noShadowingNNF_neg_eq_pos (f : Form) :
    noShadowingNNF [] [] (nnf f .neg) = noShadowingNNF [] [] (nnf f .pos) := by
  have h1 : nnf f .neg = dualNNF (nnf f .pos) := (dualNNF_nnf f .pos).symm
  rw [h1, noShadowingNNF_dual_local]

private theorem noShadowSeq_append_local {Δ1 Δ2 : List NNFForm}
    (h1 : noShadowSeq Δ1) (h2 : noShadowSeq Δ2) : noShadowSeq (Δ1 ++ Δ2) := by
  intro f hf
  rcases List.mem_append.mp hf with hf1 | hf2
  · exact h1 f hf1
  · exact h2 f hf2

/-- Dynamic-programming summary per verified line in a `VerifiedReplay.DedDAG`. -/
structure LineStats where
  nodes    : Nat
  ctxWidth : Nat
  maxWidth : Nat
  noShadow : Bool
  deriving DecidableEq, Repr

private def zeroStats : LineStats := ⟨1, 0, 0, true⟩

private def getStats (stats : ProtocolC.VerifiedReplay.PTree LineStats) (i : Nat) : LineStats :=
  match stats.get i with
  | some st => st
  | none    => zeroStats

private def lineFormNoShadow (f : ProtocolC.VerifiedReplay.Formula) : Bool :=
  noShadowingNNF [] [] (nnf (vrFormToTC f) .pos)

private def stepExtraNoShadow : ProtocolC.VerifiedReplay.DedStep → Bool
  | .subst _ _ _ tmpl => lineFormNoShadow tmpl
  | _ => true

/-- Single-step `O(log N)` DP update computing exact unshared `nodes`, conservative
    `ctxWidth` and `maxWidth`, and running `noShadow` across `VerifiedReplay.DedStep`. -/
def analyzeStep
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (s : ProtocolC.VerifiedReplay.DedStep)
    (cl : ProtocolC.VerifiedReplay.CheckedLine)
    (allNS : Bool) : LineStats :=
  let fLen := asciiLen (vrFormToTC cl.formula)
  let ns' := allNS && lineFormNoShadow cl.formula && stepExtraNoShadow s
  let mk (nodes ctxW extraW : Nat) : LineStats :=
    ⟨nodes, ctxW, max ctxW (max fLen extraW), ns'⟩
  match s with
  | .hyp f =>
      mk 1 (nnfLen (nnf (vrFormToTC f) .neg) + 2) 0
  | .reflex t =>
      mk 1 2 (termLen (vrTermToTC t))
  | .barNatPi11 _ _ _ _ _ => mk 1 2 0
  | .comp x m U => mk 1 2 (max x (max (asciiLen (vrFormToTC m)) U))
  | .addzero | .addsucc | .mulzero | .mulsucc | .succinj | .succnonzero | .em _ =>
      mk 1 2 0
  | .specN p t =>
      let sp := getStats stats p
      let pLen := match store.get p with | some lp => asciiLen (vrFormToTC lp.formula) | none => 0
      mk (1 + sp.nodes) sp.ctxWidth (max pLen (max (termLen (vrTermToTC t)) sp.maxWidth))
  | .specS p Y =>
      let sp := getStats stats p
      let pLen := match store.get p with | some lp => asciiLen (vrFormToTC lp.formula) | none => 0
      mk (1 + sp.nodes) sp.ctxWidth (max pLen (max Y sp.maxWidth))
  | .genN p x =>
      let sp := getStats stats p
      mk (1 + sp.nodes) sp.ctxWidth (max x sp.maxWidth)
  | .genS p X =>
      let sp := getStats stats p
      mk (1 + sp.nodes) sp.ctxWidth (max X sp.maxWidth)
  | .intro _ pB =>
      let sB := getStats stats pB
      mk (1 + sB.nodes) sB.ctxWidth sB.maxWidth
  | .both pA pB =>
      let sA := getStats stats pA; let sB := getStats stats pB
      mk (1 + sA.nodes + sB.nodes) (sA.ctxWidth + sB.ctxWidth) (max sA.maxWidth sB.maxWidth)
  | .left p | .right p =>
      let sp := getStats stats p
      let pLen := match store.get p with | some lp => asciiLen (vrFormToTC lp.formula) | none => 0
      mk (1 + sp.nodes) sp.ctxWidth (max pLen sp.maxWidth)
  | .apply pI pP =>
      let sI := getStats stats pI; let sP := getStats stats pP
      let iLen := match store.get pI with | some lI => asciiLen (vrFormToTC lI.formula) | none => 0
      mk (1 + sI.nodes + sP.nodes) (sI.ctxWidth + sP.ctxWidth) (max iLen (max sI.maxWidth sP.maxWidth))
  | .orleft p _ | .orright p _ =>
      let sp := getStats stats p
      mk (1 + sp.nodes) sp.ctxWidth sp.maxWidth
  | .cases pOr _ pRL _ pRR =>
      let s0 := getStats stats pOr; let s1 := getStats stats pRL; let s2 := getStats stats pRR
      let oLen := match store.get pOr with | some l0 => asciiLen (vrFormToTC l0.formula) | none => 0
      mk (1 + s0.nodes + s1.nodes + s2.nodes) (s0.ctxWidth + s1.ctxWidth + s2.ctxWidth)
         (max oLen (max s0.maxWidth (max s1.maxWidth s2.maxWidth)))
  | .notintro _ pP pN | .explode pP pN _ =>
      let s1 := getStats stats pP; let s2 := getStats stats pN
      let pLen := match store.get pP with | some lP => asciiLen (vrFormToTC lP.formula) | none => 0
      mk (1 + s1.nodes + s2.nodes) (s1.ctxWidth + s2.ctxWidth) (max pLen (max s1.maxWidth s2.maxWidth))
  | .sym p =>
      let sp := getStats stats p
      mk (1 + sp.nodes) sp.ctxWidth
        (match store.get p with
         | some lp => match lp.formula with
             | .eq a b => max (termLen (vrTermToTC a)) (max (termLen (vrTermToTC b)) sp.maxWidth)
             | _ => sp.maxWidth
         | none => sp.maxWidth)
  | .trans pA pB =>
      let sA := getStats stats pA; let sB := getStats stats pB
      mk (1 + sA.nodes + sB.nodes) (sA.ctxWidth + sB.ctxWidth)
        (match store.get pA, store.get pB with
         | some lA, some lB => match lA.formula, lB.formula with
             | .eq r s, .eq _ t =>
                 max (termLen (vrTermToTC r)) (max (termLen (vrTermToTC s))
                   (max (termLen (vrTermToTC t)) (max sA.maxWidth sB.maxWidth)))
             | _, _ => max sA.maxWidth sB.maxWidth
         | _, _ => max sA.maxWidth sB.maxWidth)
  | .cong pEq x tmpl =>
      let sE := getStats stats pEq
      mk (1 + sE.nodes) sE.ctxWidth
        (match store.get pEq with
         | some lE => match lE.formula with
             | .eq s t =>
                 max x (max (termLen (vrTermToTC s)) (max (termLen (vrTermToTC t))
                   (max (termLen (vrTermToTC tmpl)) sE.maxWidth)))
             | _ => sE.maxWidth
         | none => sE.maxWidth)
  | .subst pEq pP x tmpl =>
      let sE := getStats stats pEq; let sP := getStats stats pP
      mk (1 + sE.nodes + sP.nodes) (sE.ctxWidth + sP.ctxWidth)
        (match store.get pEq, store.get pP with
         | some lE, some lP => match lE.formula with
             | .eq s t =>
                 max x (max (termLen (vrTermToTC s)) (max (termLen (vrTermToTC t))
                   (max (asciiLen (vrFormToTC tmpl))
                     (max (asciiLen (vrFormToTC lP.formula)) (max sE.maxWidth sP.maxWidth)))))
             | _ => max sE.maxWidth sP.maxWidth
         | _, _ => max sE.maxWidth sP.maxWidth)
  | .ind pB pS x matrix =>
      let sB := getStats stats pB; let sS := getStats stats pS
      let m := vrFormToTC matrix
      let extra := max x (max (asciiLen m)
        (max (nnfLen (substNNF x .zero (nnf m .pos)))
          (max (nnfLen (substNNF x (.succ (.var x)) (nnf m .pos)))
            (max sB.maxWidth sS.maxWidth))))
      mk (1 + sB.nodes + sS.nodes) (sB.ctxWidth + sS.ctxWidth) extra
  | .witnessN p _ _ t =>
      let sp := getStats stats p
      mk (1 + sp.nodes) sp.ctxWidth (max (termLen (vrTermToTC t)) sp.maxWidth)
  | .witnessS p _ _ Y =>
      let sp := getStats stats p
      mk (1 + sp.nodes) sp.ctxWidth (max Y sp.maxWidth)
  | .openN pEx _ pC eigen | .openS pEx _ pC eigen =>
      let s1 := getStats stats pEx; let s2 := getStats stats pC
      let eLen := match store.get pEx with | some lEx => asciiLen (vrFormToTC lEx.formula) | none => 0
      mk (1 + s1.nodes + s2.nodes) (s1.ctxWidth + s2.ctxWidth) (max eigen (max eLen (max s1.maxWidth s2.maxWidth)))

/-- Combined `O(N log N)` kernel-reducible checker + arithmetic-induction check + exact DP analyzer. -/
def analyzeDedAux
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (idx : Nat) (allNS : Bool) :
    List ProtocolC.VerifiedReplay.DedStep → Option (ProtocolC.VerifiedReplay.CheckedLine × LineStats)
  | [] => none
  | [s] =>
      if idx < ProtocolC.VerifiedReplay.PTree.maxCap && stepArithInd s then
        match ProtocolC.VerifiedReplay.checkStep store idx s with
        | none => none
        | some cl => some (cl, analyzeStep store stats s cl allNS)
      else none
  | s :: rest =>
      if idx < ProtocolC.VerifiedReplay.PTree.maxCap && stepArithInd s then
        match ProtocolC.VerifiedReplay.checkStep store idx s with
        | none => none
        | some cl =>
            let st := analyzeStep store stats s cl allNS
            analyzeDedAux (store.set idx cl) (stats.set idx st) (idx + 1) st.noShadow rest
      else none

/-- Top-level `O(N log N)` pure-kernel DAG analyzer: returns `some (f, st)` iff `dag` is a valid
    closed arithmetic-induction deduction of `f`, together with exact unshared `st.nodes`,
    unary-accurate width bound `st.maxWidth`, and binder-shadowing flag `st.noShadow`. -/
def analyzeDed (dag : ProtocolC.VerifiedReplay.DedDAG) :
    Option (ProtocolC.VerifiedReplay.Formula × LineStats) :=
  match analyzeDedAux .empty .empty 0 true dag with
  | some (cl, st) => if cl.assumps.isEmpty then some (cl.formula, st) else none
  | none => none

/-! ### Soundness of `analyzeDed` → Constructive `AnalyzedNatDed` -/

private def natDedCast {Γ : List Form} {f1 f2 : Form} (h : f1 = f2) (d : NatDed Γ f1) : NatDed Γ f2 :=
  h ▸ d

private theorem isArithInd_natDedCast {Γ : List Form} {f1 f2 : Form} (h : f1 = f2)
    (d : NatDed Γ f1) (hA : isArithInd d) : isArithInd (natDedCast h d) := by
  subst h; exact hA

private theorem noShadowDed_natDedCast {Γ : List Form} {f1 f2 : Form} (h : f1 = f2)
    (d : NatDed Γ f1) (hNS : noShadowDed d) : noShadowDed (natDedCast h d) := by
  subst h; exact hNS

private theorem dedNodes_natDedCast {Γ : List Form} {f1 f2 : Form} (h : f1 = f2)
    (d : NatDed Γ f1) : dedNodes (natDedCast h d) = dedNodes d := by
  subst h; rfl

private theorem dedMaxWidth_natDedCast {Γ : List Form} {f1 f2 : Form} (h : f1 = f2)
    (d : NatDed Γ f1) : dedMaxWidth (natDedCast h d) = dedMaxWidth d := by
  subst h; rfl

private def natDedCastCtx {Γ1 Γ2 : List Form} {f : Form} (h : Γ1 = Γ2) (d : NatDed Γ1 f) : NatDed Γ2 f :=
  h ▸ d

private theorem isArithInd_natDedCastCtx {Γ1 Γ2 : List Form} {f : Form} (h : Γ1 = Γ2)
    (d : NatDed Γ1 f) (hA : isArithInd d) : isArithInd (natDedCastCtx h d) := by
  subst h; exact hA

private theorem noShadowDed_natDedCastCtx {Γ1 Γ2 : List Form} {f : Form} (h : Γ1 = Γ2)
    (d : NatDed Γ1 f) (hNS : noShadowDed d) : noShadowDed (natDedCastCtx h d) := by
  subst h; exact hNS

private theorem dedNodes_natDedCastCtx {Γ1 Γ2 : List Form} {f : Form} (h : Γ1 = Γ2)
    (d : NatDed Γ1 f) : dedNodes (natDedCastCtx h d) = dedNodes d := by
  subst h; rfl

private theorem dedMaxWidth_natDedCastCtx {Γ1 Γ2 : List Form} {f : Form} (h : Γ1 = Γ2)
    (d : NatDed Γ1 f) : dedMaxWidth (natDedCastCtx h d) = dedMaxWidth d := by
  subst h; rfl

private theorem vrTermToTC_hasFreeN_false (t : ProtocolC.VerifiedReplay.Term) (x : Nat) :
    t.hasFreeN x = false ↔ x ∉ termVars (vrTermToTC t) := by
  have h := vrTermToTC_hasFreeN t x
  cases hv : t.hasFreeN x <;> simp_all

private theorem vrFormToTC_hasFreeN_false (f : ProtocolC.VerifiedReplay.Formula) (x : Nat) :
    f.hasFreeN x = false ↔ x ∉ freeVars (vrFormToTC f) := by
  have h := vrFormToTC_hasFreeN f x
  cases hv : f.hasFreeN x <;> simp_all

private theorem vrFormToTC_hasFreeS_false (f : ProtocolC.VerifiedReplay.Formula) (X : Nat) :
    f.hasFreeS X = false ↔ X ∉ freeSetVars (vrFormToTC f) := by
  have h := vrFormToTC_hasFreeS f X
  cases hv : f.hasFreeS X <;> simp_all

private theorem hCover_merge_left
    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}
    {xs ys : List (Nat × ProtocolC.VerifiedReplay.Formula)} {g : Form}
    (hWxs : ∀ p ∈ xs, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (hWys : ∀ p ∈ ys, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (h : ∃ p ∈ xs, vrFormToTC p.2 = g) :
    ∃ q ∈ ProtocolC.VerifiedReplay.mergeAssumps xs ys, vrFormToTC q.2 = g := by
  rcases h with ⟨p, hp, rfl⟩
  rcases ProtocolC.VerifiedReplay.exists_in_mergeAssumps_left (ys := ys) hp with ⟨q, hq, hqi⟩
  have hWq : ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 := by
    rcases ProtocolC.VerifiedReplay.mem_mergeAssumps_iff hq with hql | hqr
    · exact hWxs q hql
    · exact hWys q hqr
  rcases hWxs p hp with ⟨hl1, hg1, hf1⟩
  rcases hWq with ⟨hl2, hg2, hf2⟩
  rw [hqi, hg1] at hg2; injection hg2 with hEq; subst hEq
  exact ⟨q, hq, by rw [← hf2, hf1]⟩

private theorem hCover_merge_right
    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}
    {xs ys : List (Nat × ProtocolC.VerifiedReplay.Formula)} {g : Form}
    (hWxs : ∀ p ∈ xs, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (hWys : ∀ p ∈ ys, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (h : ∃ p ∈ ys, vrFormToTC p.2 = g) :
    ∃ q ∈ ProtocolC.VerifiedReplay.mergeAssumps xs ys, vrFormToTC q.2 = g := by
  rcases h with ⟨p, hp, rfl⟩
  rcases ProtocolC.VerifiedReplay.exists_in_mergeAssumps_right (xs := xs) hp with ⟨q, hq, hqi⟩
  have hWq : ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 := by
    rcases ProtocolC.VerifiedReplay.mem_mergeAssumps_iff hq with hql | hqr
    · exact hWxs q hql
    · exact hWys q hqr
  rcases hWys p hp with ⟨hl1, hg1, hf1⟩
  rcases hWq with ⟨hl2, hg2, hf2⟩
  rw [hqi, hg1] at hg2; injection hg2 with hEq; subst hEq
  exact ⟨q, hq, by rw [← hf2, hf1]⟩

private theorem hCover_erase
    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}
    {pH : Nat} {lH : ProtocolC.VerifiedReplay.CheckedLine}
    {xs : List (Nat × ProtocolC.VerifiedReplay.Formula)} {g : Form}
    (hgetH : store.get pH = some lH)
    (hWxs : ∀ p ∈ xs, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (h : ∃ p ∈ xs, vrFormToTC p.2 = g) (hne : g ≠ vrFormToTC lH.formula) :
    ∃ p ∈ ProtocolC.VerifiedReplay.eraseAssump pH xs, vrFormToTC p.2 = g := by
  rcases h with ⟨p, hp, hpg⟩
  have hpne : p.1 ≠ pH := by
    intro heq
    rcases hWxs p hp with ⟨hl, hgp, hfp⟩
    rw [heq, hgetH] at hgp; injection hgp with hEq; subst hEq
    exact hne (hpg.symm.trans (congrArg vrFormToTC hfp.symm))
  exact ⟨p, ProtocolC.VerifiedReplay.mem_eraseAssump_of_mem hp hpne, hpg⟩

private theorem hCover_freshN {x : Nat} {Γ : List Form}
    {xs : List (Nat × ProtocolC.VerifiedReplay.Formula)}
    (hf : ProtocolC.VerifiedReplay.freshAssumpsN x xs = true)
    (hC : ∀ g ∈ Γ, ∃ p ∈ xs, vrFormToTC p.2 = g) :
    ∀ g ∈ Γ, x ∉ freeVars g := by
  intro g hg
  rcases hC g hg with ⟨p, hp, rfl⟩
  exact (vrFormToTC_hasFreeN_false p.2 x).mp (ProtocolC.VerifiedReplay.freshAssumpsN_spec hf p hp)

private theorem hCover_freshS {X : Nat} {Γ : List Form}
    {xs : List (Nat × ProtocolC.VerifiedReplay.Formula)}
    (hf : ProtocolC.VerifiedReplay.freshAssumpsS X xs = true)
    (hC : ∀ g ∈ Γ, ∃ p ∈ xs, vrFormToTC p.2 = g) :
    ∀ g ∈ Γ, X ∉ freeSetVars g := by
  intro g hg
  rcases hC g hg with ⟨p, hp, rfl⟩
  exact (vrFormToTC_hasFreeS_false p.2 X).mp (ProtocolC.VerifiedReplay.freshAssumpsS_spec hf p hp)

private theorem storeWit
    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine} {idx p : Nat}
    {lp : ProtocolC.VerifiedReplay.CheckedLine} (hInv : ProtocolC.VerifiedReplay.StoreInv store idx)
    (hget : store.get p = some lp) :
    ∀ q ∈ lp.assumps, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 :=
  fun q hq => ((hInv.2.2 p lp hget).2 q hq).2

private theorem storeWit_erase
    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine} {idx p pH : Nat}
    {lp : ProtocolC.VerifiedReplay.CheckedLine} (hInv : ProtocolC.VerifiedReplay.StoreInv store idx)
    (hget : store.get p = some lp) :
    ∀ q ∈ ProtocolC.VerifiedReplay.eraseAssump pH lp.assumps,
      ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 :=
  fun q hq => storeWit hInv hget q (ProtocolC.VerifiedReplay.mem_of_mem_eraseAssump hq).1

private theorem storeWit_merge
    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}
    {xs ys : List (Nat × ProtocolC.VerifiedReplay.Formula)}
    (hWxs : ∀ q ∈ xs, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2)
    (hWys : ∀ q ∈ ys, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2) :
    ∀ q ∈ ProtocolC.VerifiedReplay.mergeAssumps xs ys,
      ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 := by
  intro q hq
  rcases ProtocolC.VerifiedReplay.mem_mergeAssumps_iff hq with h1 | h2
  · exact hWxs q h1
  · exact hWys q h2

private structure AnalyzedLine (cl : ProtocolC.VerifiedReplay.CheckedLine) (st : LineStats) where
  Γ        : List Form
  hCover   : ∀ g ∈ Γ, ∃ p ∈ cl.assumps, vrFormToTC p.2 = g
  deriv    : NatDed Γ (vrFormToTC cl.formula)
  hArith   : isArithInd deriv
  hNodes   : dedNodes deriv = st.nodes
  hCtxW    : seqWidth (negCtx Γ) ≤ st.ctxWidth
  hMaxW    : dedMaxWidth deriv ≤ st.maxWidth
  hNoShad  : st.noShadow = true → noShadowDed deriv

private structure AnalyzedStore
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (nextIdx : Nat) (allNS : Bool) where
  hInv    : ProtocolC.VerifiedReplay.StoreInv store nextIdx
  hGetSt  : ∀ i cl, store.get i = some cl → ∃ st, stats.get i = some st
  hAllNS  : allNS = true → ∀ i cl, store.get i = some cl →
              lineFormNoShadow cl.formula = true ∧
              ∀ st, stats.get i = some st → st.noShadow = true
  hLine   : ∀ i cl st, store.get i = some cl → stats.get i = some st → AnalyzedLine cl st

private theorem noShadowSeq_of_cover_store
    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}
    {stats : ProtocolC.VerifiedReplay.PTree LineStats} {idx : Nat} {allNS : Bool}
    (inv : AnalyzedStore store stats idx allNS) (hAll : allNS = true)
    {assumps : List (Nat × ProtocolC.VerifiedReplay.Formula)}
    {f : ProtocolC.VerifiedReplay.Formula} {Γ : List Form}
    (hCov : ∀ g ∈ Γ, ∃ p ∈ assumps, vrFormToTC p.2 = g)
    (hAssWit : ∀ p ∈ assumps, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (hFormNS : lineFormNoShadow f = true) :
    noShadowSeq (negCtx Γ ++ [nnf (vrFormToTC f) .pos]) := by
  refine noShadowSeq_append_local ?_ ?_
  · intro q hq
    rcases List.mem_map.mp hq with ⟨g, hg, rfl⟩
    rcases hCov g hg with ⟨p, hp, rfl⟩
    rcases hAssWit p hp with ⟨hl, hget, hfeq⟩
    have hns := (inv.hAllNS hAll p.1 hl hget).1
    rw [hfeq] at hns
    rw [noShadowingNNF_neg_eq_pos]
    exact hns
  · intro q hq
    simp only [List.mem_singleton] at hq; subst hq; exact hFormNS

private theorem getStats_eq {stats : ProtocolC.VerifiedReplay.PTree LineStats} {i : Nat} {st : LineStats}
    (h : stats.get i = some st) : getStats stats i = st := by
  simp [getStats, h]

private def lookupLine
    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}
    {stats : ProtocolC.VerifiedReplay.PTree LineStats} {idx : Nat} {allNS : Bool}
    (inv : AnalyzedStore store stats idx allNS) (p : Nat)
    {lp : ProtocolC.VerifiedReplay.CheckedLine} (hget : store.get p = some lp) :
    Σ st : LineStats, PLift (stats.get p = some st) × AnalyzedLine lp st :=
  match hst : stats.get p with
  | some st => ⟨st, ⟨rfl⟩, inv.hLine p lp st hget hst⟩
  | none => absurd hst (by rcases inv.hGetSt p lp hget with ⟨st, hst'⟩; rw [hst']; simp)

private theorem noShadow_from_step {a b c : Bool} (h : (a && b && c) = true) :
    a = true ∧ b = true ∧ c = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

set_option maxHeartbeats 800000 in
/-- Core single-step constructive analyzer: compiles a verified `checkStep` into an `AnalyzedLine`
    whose exact unshared `dedNodes`, `seqWidth (negCtx Γ)`, `dedMaxWidth`, and `noShadowDed`
    are certified by `analyzeStep`. -/
private def checkStep_to_AnalyzedLine
    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}
    {stats : ProtocolC.VerifiedReplay.PTree LineStats} {idx : Nat} {allNS : Bool}
    (inv : AnalyzedStore store stats idx allNS)
    (step : ProtocolC.VerifiedReplay.DedStep)
    (hArithStep : stepArithInd step = true)
    {cl : ProtocolC.VerifiedReplay.CheckedLine}
    (hStep : ProtocolC.VerifiedReplay.checkStep store idx step = some cl) :
    AnalyzedLine cl (analyzeStep store stats step cl allNS) :=
  match step, hArithStep, hStep with
  | .hyp f, _, hStep =>
      have hcl : cl = { formula := f, assumps := [(idx, f)], isHyp := true } := by
        simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [vrFormToTC f]
        hCover := fun g hg => by
          simp only [List.mem_singleton] at hg; subst hg
          exact ⟨(idx, f), List.mem_cons_self .., rfl⟩
        deriv := NatDed.hyp (vrFormToTC f)
        hArith := trivial
        hNodes := rfl
        hCtxW := by simp [analyzeStep, negCtx, seqWidth, groupWidth_eq, listSum]; omega
        hMaxW := by
          simp only [analyzeStep, dedMaxWidth, negCtx, seqWidth, groupWidth_eq, List.map, List.length, listSum]
          omega
        hNoShad := fun hns => by
          simp only [analyzeStep, stepExtraNoShadow, Bool.and_true, Bool.and_eq_true] at hns
          refine ⟨noShadowSeq_append_local ?_ ?_, trivial⟩
          · intro q hq; simp only [negCtx, List.map, List.mem_singleton] at hq; subst hq
            rw [noShadowingNNF_neg_eq_pos]; exact hns.2
          · intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hns.2
      }
  | .reflex t, _, hStep =>
      have hcl : cl = { formula := .eq t t, assumps := [], isHyp := false } := by
        simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := []
        hCover := (fun _ hg => nomatch hg)
        deriv := NatDed.reflex (vrTermToTC t)
        hArith := trivial
        hNodes := rfl
        hCtxW := by simp [analyzeStep, negCtx, seqWidth, groupWidth_eq, listSum]
        hMaxW := by simp only [analyzeStep, dedMaxWidth, negCtx, seqWidth, groupWidth_eq, List.map, List.length, listSum]; omega
        hNoShad := fun _ => by
          refine ⟨fun q hq => ?_, trivial⟩
          simp only [negCtx, List.map, List.nil_append, List.mem_singleton] at hq; subst hq; rfl
      }
  | .barNatPi11 x matrix y slack U, _, hStep =>
      match hmat : matrix, hStep with
      | .allS Y body, hStep =>
          match hsub : (ProtocolC.VerifiedReplay.Formula.allS Y body).substN x (.var y), hStep with
          | some matY, hStep =>
              have hcl : ∃ f, ProtocolC.VerifiedReplay.naturalBarFormula x (.allS Y body) y slack U = some f ∧
                  cl = { formula := f, assumps := [], isHyp := false } := by
                simp only [ProtocolC.VerifiedReplay.checkStep, Option.map_eq_some_iff] at hStep
                rcases hStep with ⟨f, hf, hEq⟩; exact ⟨f, hf, hEq.symm⟩
              have hConds : x ≠ y ∧ x ≠ slack ∧ y ≠ slack ∧
                  isArithmetic (vrFormToTC body) = true ∧
                  y ∉ allVars (.allSet Y (vrFormToTC body)) ∧
                  slack ∉ freeVars (.allSet Y (vrFormToTC body)) ∧
                  U ∉ allSetVars (.allSet Y (vrFormToTC body)) ∧
                  vrFormToTC cl.formula = naturalBarInstance x (.allSet Y (vrFormToTC body)) y slack U ∧
                  cl.assumps = [] := by
                rcases hcl with ⟨f, hbar, hEq⟩; subst hEq
                unfold ProtocolC.VerifiedReplay.naturalBarFormula at hbar
                split at hbar; · cases hbar
                · rename_i hdist
                  dsimp only at hbar
                  split at hbar; · cases hbar
                  · rename_i hside
                    rw [hsub] at hbar; simp only [Option.some.injEq] at hbar; subst hbar
                    have hxy : x ≠ y := fun e => hdist (by simp [e])
                    have hxs : x ≠ slack := fun e => hdist (by simp [e])
                    have hys : y ≠ slack := fun e => hdist (by simp [e])
                    have har : body.isArith = true := by
                      cases ha : body.isArith; exact False.elim (hside (by simp [ha])); rfl
                    have hyV : (ProtocolC.VerifiedReplay.Formula.allS Y body).hasVarN y = false := by
                      cases hv : (ProtocolC.VerifiedReplay.Formula.allS Y body).hasVarN y
                      rfl; exact False.elim (hside (by simp [hv]))
                    have hsF : (ProtocolC.VerifiedReplay.Formula.allS Y body).hasFreeN slack = false := by
                      cases hv : (ProtocolC.VerifiedReplay.Formula.allS Y body).hasFreeN slack
                      rfl; exact False.elim (hside (by simp [hv]))
                    have hUV : (ProtocolC.VerifiedReplay.Formula.allS Y body).hasVarS U = false := by
                      cases hv : (ProtocolC.VerifiedReplay.Formula.allS Y body).hasVarS U
                      rfl; exact False.elim (hside (by simp [hv]))
                    have hSubEq := (vrFormToTC_substN hsub).2
                    refine ⟨hxy, hxs, hys, by rw [vrFormToTC_isArith]; exact har, ?_, ?_, ?_, ?_, rfl⟩
                    · intro hm; have := (vrFormToTC_hasVarN (.allS Y body) y).mpr hm; rw [hyV] at this; cases this
                    · intro hm; have := (vrFormToTC_hasFreeN (.allS Y body) slack).mpr hm; rw [hsF] at this; cases this
                    · intro hm; have := (vrFormToTC_hasVarS (.allS Y body) U).mpr hm; rw [hUV] at this; cases this
                    · simp only [vrFormToTC, vrTermToTC, naturalBarInstance, substForm, substTerm, beq_self_eq_true, ↓reduceIte]
                      rw [hSubEq]; rfl
              let d0 := NatDed.barNatPi11 x Y (vrFormToTC body) y slack U
                hConds.1 hConds.2.1 hConds.2.2.1 hConds.2.2.2.1
                hConds.2.2.2.2.1 hConds.2.2.2.2.2.1 hConds.2.2.2.2.2.2.1
              let d := natDedCast hConds.2.2.2.2.2.2.2.1.symm d0
              {
                Γ := []
                hCover := (fun _ hg => nomatch hg)
                deriv := d
                hArith := isArithInd_natDedCast _ _ trivial
                hNodes := by dsimp only [d, d0]; simp [dedNodes_natDedCast, dedNodes, analyzeStep]
                hCtxW := by simp [analyzeStep, negCtx, seqWidth, groupWidth_eq, listSum]
                hMaxW := by
                  dsimp only [d, d0]
                  simp only [dedMaxWidth_natDedCast, dedMaxWidth, analyzeStep, negCtx, seqWidth, groupWidth_eq,
                             List.map, List.length, listSum, ← hConds.2.2.2.2.2.2.2.1]
                  omega
                hNoShad := fun hns => by
                  simp only [analyzeStep, stepExtraNoShadow, Bool.and_true, Bool.and_eq_true] at hns
                  refine noShadowDed_natDedCast _ d0 ⟨fun q hq => ?_, trivial⟩
                  simp only [negCtx, List.map, List.nil_append, List.mem_singleton] at hq
                  subst hq; rw [← hConds.2.2.2.2.2.2.2.1]; exact hns.2
              }
          | none, hStep =>
              absurd hStep (by
                simp only [ProtocolC.VerifiedReplay.checkStep, ProtocolC.VerifiedReplay.naturalBarFormula]
                split; · simp
                · split; · simp
                  · rw [hsub]; simp)
      | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
      | .imp _ _, hStep | .allN _ _, hStep | .exN _ _, hStep | .exS _ _, hStep =>
          absurd hStep (by simp only [ProtocolC.VerifiedReplay.checkStep, ProtocolC.VerifiedReplay.naturalBarFormula]; split <;> simp)
  | .comp x matrix U, _, hStep =>
      have hConds : isArithmetic (vrFormToTC matrix) = true ∧
          U ∉ allSetVars (vrFormToTC matrix) ∧
          vrFormToTC cl.formula = compForm x (vrFormToTC matrix) U ∧
          cl.assumps = [] := by
        simp only [ProtocolC.VerifiedReplay.checkStep, ProtocolC.VerifiedReplay.compFormula] at hStep
        split at hStep; · cases hStep
        · rename_i hside
          simp only [Option.map_some, Option.some.injEq] at hStep; subst hStep
          have har : matrix.isArith = true := by
            cases ha : matrix.isArith; exact False.elim (hside (by simp [ha])); rfl
          have hUV : matrix.hasVarS U = false := by
            cases hv : matrix.hasVarS U; rfl; exact False.elim (hside (by simp [hv]))
          refine ⟨by rw [vrFormToTC_isArith]; exact har, ?_, rfl, rfl⟩
          intro hm; have := (vrFormToTC_hasVarS matrix U).mpr hm; rw [hUV] at this; cases this
      let d0 := NatDed.comp x (vrFormToTC matrix) U hConds.1 hConds.2.1
      {
        Γ := []
        hCover := (fun _ hg => nomatch hg)
        deriv := natDedCast hConds.2.2.1.symm d0
        hArith := isArithInd_natDedCast _ _ trivial
        hNodes := by dsimp only [d0]; simp [dedNodes_natDedCast, dedNodes, analyzeStep]
        hCtxW := by simp [analyzeStep, negCtx, seqWidth, groupWidth_eq, listSum]
        hMaxW := by
          dsimp only [d0]
          simp only [dedMaxWidth_natDedCast, dedMaxWidth, analyzeStep, negCtx, seqWidth, groupWidth_eq,
                     List.map, List.length, listSum, ← hConds.2.2.1]
          omega
        hNoShad := fun hns => by
          simp only [analyzeStep, stepExtraNoShadow, Bool.and_true, Bool.and_eq_true] at hns
          refine noShadowDed_natDedCast _ d0 ⟨fun q hq => ?_, trivial⟩
          simp only [negCtx, List.map, List.nil_append, List.mem_singleton] at hq
          subst hq; rw [← hConds.2.2.1]; exact hns.2
      }
  | .addzero, _, hStep =>
      have hcl : cl = { formula := ProtocolC.VerifiedReplay.paAddZero, assumps := [], isHyp := false } := by
        simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.addzero, hArith := trivial,
        hNodes := rfl, hCtxW := by simp [analyzeStep, negCtx, seqWidth, groupWidth_eq, listSum],
        hMaxW := by simp only [analyzeStep, dedMaxWidth, negCtx, seqWidth, groupWidth_eq, List.map, List.length, listSum]; omega,
        hNoShad := fun _ => ⟨fun q hq => by simp [negCtx] at hq; subst hq; rfl, trivial⟩
      }
  | .addsucc, _, hStep =>
      have hcl : cl = { formula := ProtocolC.VerifiedReplay.paAddSucc, assumps := [], isHyp := false } := by
        simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.addsucc, hArith := trivial,
        hNodes := rfl, hCtxW := by simp [analyzeStep, negCtx, seqWidth, groupWidth_eq, listSum],
        hMaxW := by simp only [analyzeStep, dedMaxWidth, negCtx, seqWidth, groupWidth_eq, List.map, List.length, listSum]; omega,
        hNoShad := fun _ => ⟨fun q hq => by simp [negCtx] at hq; subst hq; rfl, trivial⟩
      }
  | .mulzero, _, hStep =>
      have hcl : cl = { formula := ProtocolC.VerifiedReplay.paMulZero, assumps := [], isHyp := false } := by
        simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.mulzero, hArith := trivial,
        hNodes := rfl, hCtxW := by simp [analyzeStep, negCtx, seqWidth, groupWidth_eq, listSum],
        hMaxW := by simp only [analyzeStep, dedMaxWidth, negCtx, seqWidth, groupWidth_eq, List.map, List.length, listSum]; omega,
        hNoShad := fun _ => ⟨fun q hq => by simp [negCtx] at hq; subst hq; rfl, trivial⟩
      }
  | .mulsucc, _, hStep =>
      have hcl : cl = { formula := ProtocolC.VerifiedReplay.paMulSucc, assumps := [], isHyp := false } := by
        simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.mulsucc, hArith := trivial,
        hNodes := rfl, hCtxW := by simp [analyzeStep, negCtx, seqWidth, groupWidth_eq, listSum],
        hMaxW := by simp only [analyzeStep, dedMaxWidth, negCtx, seqWidth, groupWidth_eq, List.map, List.length, listSum]; omega,
        hNoShad := fun _ => ⟨fun q hq => by simp [negCtx] at hq; subst hq; rfl, trivial⟩
      }
  | .succinj, _, hStep =>
      have hcl : cl = { formula := ProtocolC.VerifiedReplay.paSuccInj, assumps := [], isHyp := false } := by
        simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.succinj, hArith := trivial,
        hNodes := rfl, hCtxW := by simp [analyzeStep, negCtx, seqWidth, groupWidth_eq, listSum],
        hMaxW := by simp only [analyzeStep, dedMaxWidth, negCtx, seqWidth, groupWidth_eq, List.map, List.length, listSum]; omega,
        hNoShad := fun _ => ⟨fun q hq => by simp [negCtx] at hq; subst hq; rfl, trivial⟩
      }
  | .succnonzero, _, hStep =>
      have hcl : cl = { formula := ProtocolC.VerifiedReplay.paSuccNonZero, assumps := [], isHyp := false } := by
        simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.succnonzero, hArith := trivial,
        hNodes := rfl, hCtxW := by simp [analyzeStep, negCtx, seqWidth, groupWidth_eq, listSum],
        hMaxW := by simp only [analyzeStep, dedMaxWidth, negCtx, seqWidth, groupWidth_eq, List.map, List.length, listSum]; omega,
        hNoShad := fun _ => ⟨fun q hq => by simp [negCtx] at hq; subst hq; rfl, trivial⟩
      }
  | .specN p t, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let ⟨sp, ⟨hsp⟩, L⟩ := lookupLine inv p hget
          match hf : lp.formula, hStep with
          | .allN x body, hStep =>
              match hsub : body.substN x t, hStep with
              | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget, hf, hsub])
              | some f', hStep =>
                  have hcl : cl = { formula := f', assumps := lp.assumps, isHyp := false } := by
                    simp only [ProtocolC.VerifiedReplay.checkStep, hget, hf, hsub, Option.map_some, Option.some.injEq] at hStep
                    exact hStep.symm
                  have hS := vrFormToTC_substN hsub
                  let d1 := natDedCast (show vrFormToTC lp.formula = .all x (vrFormToTC body) from by rw [hf]; rfl) L.deriv
                  let d2 := NatDed.specNum (vrTermToTC t) hS.1 d1
                  hcl ▸ {
                    Γ := L.Γ
                    hCover := L.hCover
                    deriv := natDedCast hS.2.symm d2
                    hArith := isArithInd_natDedCast _ _ (isArithInd_natDedCast _ _ L.hArith)
                    hNodes := by
                      dsimp only [d2, d1]
                      rw [dedNodes_natDedCast]; simp only [analyzeStep, getStats_eq hsp, dedNodes]
                      rw [dedNodes_natDedCast, L.hNodes]
                    hCtxW := by simp only [analyzeStep, getStats_eq hsp]; exact L.hCtxW
                    hMaxW := by
                      have h1 := L.hCtxW; have h2 := L.hMaxW
                      dsimp only [d2, d1]
                      rw [dedMaxWidth_natDedCast]
                      simp only [analyzeStep, hget, getStats_eq hsp, dedMaxWidth, ← hS.2, hf, vrFormToTC]
                      rw [dedMaxWidth_natDedCast]; omega
                    hNoShad := fun hns => by
                      simp only [analyzeStep] at hns
                      rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
                      have hLns := L.hNoShad ((inv.hAllNS hAll p lp hget).2 sp hsp)
                      have hSeq := noShadowSeq_of_cover_store inv hAll L.hCover (storeWit inv.hInv hget) hFns
                      refine noShadowDed_natDedCast _ d2 ⟨?_, noShadowDed_natDedCast _ L.deriv hLns⟩
                      rw [← hS.2]; exact hSeq
                  }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
          | .imp _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget, hf])
  | .specS p Y, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let ⟨sp, ⟨hsp⟩, L⟩ := lookupLine inv p hget
          match hf : lp.formula, hStep with
          | .allS X body, hStep =>
              match hsub : body.substS X Y, hStep with
              | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget, hf, hsub])
              | some f', hStep =>
                  have hcl : cl = { formula := f', assumps := lp.assumps, isHyp := false } := by
                    simp only [ProtocolC.VerifiedReplay.checkStep, hget, hf, hsub, Option.map_some, Option.some.injEq] at hStep
                    exact hStep.symm
                  have hS := vrFormToTC_substS hsub
                  let d1 := natDedCast (show vrFormToTC lp.formula = .allSet X (vrFormToTC body) from by rw [hf]; rfl) L.deriv
                  let d2 := NatDed.specSet Y hS.1 d1
                  hcl ▸ {
                    Γ := L.Γ
                    hCover := L.hCover
                    deriv := natDedCast hS.2.symm d2
                    hArith := isArithInd_natDedCast _ _ (isArithInd_natDedCast _ _ L.hArith)
                    hNodes := by
                      dsimp only [d2, d1]
                      rw [dedNodes_natDedCast]; simp only [analyzeStep, getStats_eq hsp, dedNodes]
                      rw [dedNodes_natDedCast, L.hNodes]
                    hCtxW := by simp only [analyzeStep, getStats_eq hsp]; exact L.hCtxW
                    hMaxW := by
                      have h1 := L.hCtxW; have h2 := L.hMaxW
                      dsimp only [d2, d1]
                      rw [dedMaxWidth_natDedCast]
                      simp only [analyzeStep, hget, getStats_eq hsp, dedMaxWidth, ← hS.2, hf, vrFormToTC]
                      rw [dedMaxWidth_natDedCast]; omega
                    hNoShad := fun hns => by
                      simp only [analyzeStep] at hns
                      rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
                      have hLns := L.hNoShad ((inv.hAllNS hAll p lp hget).2 sp hsp)
                      have hSeq := noShadowSeq_of_cover_store inv hAll L.hCover (storeWit inv.hInv hget) hFns
                      refine noShadowDed_natDedCast _ d2 ⟨?_, noShadowDed_natDedCast _ L.deriv hLns⟩
                      rw [← hS.2]; exact hSeq
                  }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
          | .imp _ _, hStep | .allN _ _, hStep | .exN _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget, hf])
  | .genN p x, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let ⟨sp, ⟨hsp⟩, L⟩ := lookupLine inv p hget
          have hCond : ProtocolC.VerifiedReplay.freshAssumpsN x lp.assumps = true ∧
              cl = { formula := .allN x lp.formula, assumps := lp.assumps, isHyp := false } := by
            simp only [ProtocolC.VerifiedReplay.checkStep, hget] at hStep
            split at hStep
            · rename_i hfr; simp only [Option.some.injEq] at hStep; exact ⟨hfr, hStep.symm⟩
            · cases hStep
          hCond.2 ▸ {
            Γ := L.Γ
            hCover := L.hCover
            deriv := NatDed.genNum x (hCover_freshN hCond.1 L.hCover) L.deriv
            hArith := L.hArith
            hNodes := by simp [analyzeStep, getStats_eq hsp, dedNodes, L.hNodes]
            hCtxW := by simp only [analyzeStep, getStats_eq hsp]; exact L.hCtxW
            hMaxW := by
              have h1 := L.hCtxW; have h2 := L.hMaxW
              simp only [analyzeStep, getStats_eq hsp, dedMaxWidth]; omega
            hNoShad := fun hns => by
              simp only [analyzeStep] at hns
              rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
              exact ⟨noShadowSeq_of_cover_store inv hAll L.hCover (storeWit inv.hInv hget) hFns,
                L.hNoShad ((inv.hAllNS hAll p lp hget).2 sp hsp)⟩
          }
  | .genS p X, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let ⟨sp, ⟨hsp⟩, L⟩ := lookupLine inv p hget
          have hCond : ProtocolC.VerifiedReplay.freshAssumpsS X lp.assumps = true ∧
              cl = { formula := .allS X lp.formula, assumps := lp.assumps, isHyp := false } := by
            simp only [ProtocolC.VerifiedReplay.checkStep, hget] at hStep
            split at hStep
            · rename_i hfr; simp only [Option.some.injEq] at hStep; exact ⟨hfr, hStep.symm⟩
            · cases hStep
          hCond.2 ▸ {
            Γ := L.Γ
            hCover := L.hCover
            deriv := NatDed.genSet X (hCover_freshS hCond.1 L.hCover) L.deriv
            hArith := L.hArith
            hNodes := by simp [analyzeStep, getStats_eq hsp, dedNodes, L.hNodes]
            hCtxW := by simp only [analyzeStep, getStats_eq hsp]; exact L.hCtxW
            hMaxW := by
              have h1 := L.hCtxW; have h2 := L.hMaxW
              simp only [analyzeStep, getStats_eq hsp, dedMaxWidth]; omega
            hNoShad := fun hns => by
              simp only [analyzeStep] at hns
              rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
              exact ⟨noShadowSeq_of_cover_store inv hAll L.hCover (storeWit inv.hInv hget) hFns,
                L.hNoShad ((inv.hAllNS hAll p lp hget).2 sp hsp)⟩
          }
  | .intro pHyp pBody, _, hStep =>
      match hgetH : store.get pHyp, hgetB : store.get pBody, hStep with
      | some lH, some lB, hStep =>
          let ⟨sB, ⟨hsB⟩, LB⟩ := lookupLine inv pBody hgetB
          have hcl : cl = { formula := .imp lH.formula lB.formula
                          , assumps := ProtocolC.VerifiedReplay.eraseAssump pHyp lB.assumps
                          , isHyp := false } := by
            simp only [ProtocolC.VerifiedReplay.checkStep, hgetH, hgetB] at hStep
            split at hStep
            · simp only [Option.some.injEq] at hStep; exact hStep.symm
            · cases hStep
          have hCov : ∀ g ∈ LB.Γ.filter (· != vrFormToTC lH.formula),
              ∃ p ∈ ProtocolC.VerifiedReplay.eraseAssump pHyp lB.assumps, vrFormToTC p.2 = g := by
            intro g hg
            rcases List.mem_filter.mp hg with ⟨hgm, hne⟩
            exact hCover_erase hgetH (storeWit inv.hInv hgetB) (LB.hCover g hgm) (bne_iff_ne.mp hne)
          hcl ▸ {
            Γ := LB.Γ.filter (· != vrFormToTC lH.formula)
            hCover := hCov
            deriv := NatDed.intro (vrFormToTC lH.formula) LB.deriv
            hArith := LB.hArith
            hNodes := by simp [analyzeStep, getStats_eq hsB, dedNodes, LB.hNodes]
            hCtxW := by
              simp only [analyzeStep, getStats_eq hsB]
              exact Nat.le_trans (seqWidth_filter_le LB.Γ (· != vrFormToTC lH.formula)) LB.hCtxW
            hMaxW := by
              have h1 := Nat.le_trans (seqWidth_filter_le LB.Γ (· != vrFormToTC lH.formula)) LB.hCtxW
              have h2 := LB.hMaxW
              simp only [analyzeStep, getStats_eq hsB, dedMaxWidth]; omega
            hNoShad := fun hns => by
              simp only [analyzeStep] at hns
              rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
              exact ⟨noShadowSeq_of_cover_store inv hAll hCov (storeWit_erase inv.hInv hgetB) hFns,
                LB.hNoShad ((inv.hAllNS hAll pBody lB hgetB).2 sB hsB)⟩
          }
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetH, hgetB])
  | .both pA pB, _, hStep =>
      match hgetA : store.get pA, hgetB : store.get pB, hStep with
      | some lA, some lB, hStep =>
          let ⟨sA, ⟨hsA⟩, LA⟩ := lookupLine inv pA hgetA
          let ⟨sB, ⟨hsB⟩, LB⟩ := lookupLine inv pB hgetB
          have hcl : cl = { formula := .and lA.formula lB.formula
                          , assumps := ProtocolC.VerifiedReplay.mergeAssumps lA.assumps lB.assumps
                          , isHyp := false } := by
            simp only [ProtocolC.VerifiedReplay.checkStep, hgetA, hgetB, Option.some.injEq] at hStep; exact hStep.symm
          have hCov : ∀ g ∈ LA.Γ ++ LB.Γ,
              ∃ p ∈ ProtocolC.VerifiedReplay.mergeAssumps lA.assumps lB.assumps, vrFormToTC p.2 = g := by
            intro g hg
            rcases List.mem_append.mp hg with h1 | h2
            · exact hCover_merge_left (storeWit inv.hInv hgetA) (storeWit inv.hInv hgetB) (LA.hCover g h1)
            · exact hCover_merge_right (storeWit inv.hInv hgetA) (storeWit inv.hInv hgetB) (LB.hCover g h2)
          have hCw : seqWidth (negCtx (LA.Γ ++ LB.Γ)) ≤ sA.ctxWidth + sB.ctxWidth := by
            have h0 := seqWidth_append_le (negCtx LA.Γ) (negCtx LB.Γ)
            have h1 := LA.hCtxW; have h2 := LB.hCtxW
            rw [show negCtx (LA.Γ ++ LB.Γ) = negCtx LA.Γ ++ negCtx LB.Γ from List.map_append ..]; omega
          hcl ▸ {
            Γ := LA.Γ ++ LB.Γ
            hCover := hCov
            deriv := NatDed.both LA.deriv LB.deriv
            hArith := ⟨LA.hArith, LB.hArith⟩
            hNodes := by simp [analyzeStep, getStats_eq hsA, getStats_eq hsB, dedNodes, LA.hNodes, LB.hNodes]
            hCtxW := by simp only [analyzeStep, getStats_eq hsA, getStats_eq hsB]; exact hCw
            hMaxW := by
              have h1 := LA.hMaxW; have h2 := LB.hMaxW
              simp only [analyzeStep, getStats_eq hsA, getStats_eq hsB, dedMaxWidth]; omega
            hNoShad := fun hns => by
              simp only [analyzeStep] at hns
              rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
              exact ⟨noShadowSeq_of_cover_store inv hAll
                  hCov (storeWit_merge (storeWit inv.hInv hgetA) (storeWit inv.hInv hgetB)) hFns,
                LA.hNoShad ((inv.hAllNS hAll pA lA hgetA).2 sA hsA),
                LB.hNoShad ((inv.hAllNS hAll pB lB hgetB).2 sB hsB)⟩
          }
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetA, hgetB])
  | .left p, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let ⟨sp, ⟨hsp⟩, L⟩ := lookupLine inv p hget
          match hf : lp.formula, hStep with
          | .and a b, hStep =>
              have hcl : cl = { formula := a, assumps := lp.assumps, isHyp := false } := by
                simp only [ProtocolC.VerifiedReplay.checkStep, hget, hf, Option.some.injEq] at hStep; exact hStep.symm
              let d1 := natDedCast (show vrFormToTC lp.formula = .and (vrFormToTC a) (vrFormToTC b) from by rw [hf]; rfl) L.deriv
              hcl ▸ {
                Γ := L.Γ
                hCover := L.hCover
                deriv := NatDed.left d1
                hArith := isArithInd_natDedCast _ _ L.hArith
                hNodes := by dsimp only [d1]; simp only [analyzeStep, getStats_eq hsp, dedNodes]; rw [dedNodes_natDedCast, L.hNodes]
                hCtxW := by simp only [analyzeStep, getStats_eq hsp]; exact L.hCtxW
                hMaxW := by
                  have h1 := L.hCtxW; have h2 := L.hMaxW
                  dsimp only [d1]
                  simp only [analyzeStep, hget, getStats_eq hsp, dedMaxWidth, hf, vrFormToTC]
                  rw [dedMaxWidth_natDedCast]; omega
                hNoShad := fun hns => by
                  simp only [analyzeStep] at hns
                  rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
                  exact ⟨noShadowSeq_of_cover_store inv hAll L.hCover (storeWit inv.hInv hget) hFns,
                    noShadowDed_natDedCast _ L.deriv (L.hNoShad ((inv.hAllNS hAll p lp hget).2 sp hsp))⟩
              }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .or _ _, hStep | .imp _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget, hf])
  | .right p, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let ⟨sp, ⟨hsp⟩, L⟩ := lookupLine inv p hget
          match hf : lp.formula, hStep with
          | .and a b, hStep =>
              have hcl : cl = { formula := b, assumps := lp.assumps, isHyp := false } := by
                simp only [ProtocolC.VerifiedReplay.checkStep, hget, hf, Option.some.injEq] at hStep; exact hStep.symm
              let d1 := natDedCast (show vrFormToTC lp.formula = .and (vrFormToTC a) (vrFormToTC b) from by rw [hf]; rfl) L.deriv
              hcl ▸ {
                Γ := L.Γ
                hCover := L.hCover
                deriv := NatDed.right d1
                hArith := isArithInd_natDedCast _ _ L.hArith
                hNodes := by dsimp only [d1]; simp only [analyzeStep, getStats_eq hsp, dedNodes]; rw [dedNodes_natDedCast, L.hNodes]
                hCtxW := by simp only [analyzeStep, getStats_eq hsp]; exact L.hCtxW
                hMaxW := by
                  have h1 := L.hCtxW; have h2 := L.hMaxW
                  dsimp only [d1]
                  simp only [analyzeStep, hget, getStats_eq hsp, dedMaxWidth, hf, vrFormToTC]
                  rw [dedMaxWidth_natDedCast]; omega
                hNoShad := fun hns => by
                  simp only [analyzeStep] at hns
                  rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
                  exact ⟨noShadowSeq_of_cover_store inv hAll L.hCover (storeWit inv.hInv hget) hFns,
                    noShadowDed_natDedCast _ L.deriv (L.hNoShad ((inv.hAllNS hAll p lp hget).2 sp hsp))⟩
              }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .or _ _, hStep | .imp _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget, hf])
  | .apply pImp pPrem, _, hStep =>
      match hgetI : store.get pImp, hgetP : store.get pPrem, hStep with
      | some lI, some lP, hStep =>
          let ⟨sI, ⟨hsI⟩, LI⟩ := lookupLine inv pImp hgetI
          let ⟨sP, ⟨hsP⟩, LP⟩ := lookupLine inv pPrem hgetP
          match hf : lI.formula, hStep with
          | .imp ant cons, hStep =>
              have hCond : ant = lP.formula ∧
                  cl = { formula := cons
                       , assumps := ProtocolC.VerifiedReplay.mergeAssumps lI.assumps lP.assumps
                       , isHyp := false } := by
                simp only [ProtocolC.VerifiedReplay.checkStep, hgetI, hgetP, hf] at hStep
                split at hStep
                · rename_i heq; simp only [Option.some.injEq] at hStep
                  exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
                · cases hStep
              have hCov : ∀ g ∈ LI.Γ ++ LP.Γ,
                  ∃ p ∈ ProtocolC.VerifiedReplay.mergeAssumps lI.assumps lP.assumps, vrFormToTC p.2 = g := by
                intro g hg
                rcases List.mem_append.mp hg with h1 | h2
                · exact hCover_merge_left (storeWit inv.hInv hgetI) (storeWit inv.hInv hgetP) (LI.hCover g h1)
                · exact hCover_merge_right (storeWit inv.hInv hgetI) (storeWit inv.hInv hgetP) (LP.hCover g h2)
              have hCw : seqWidth (negCtx (LI.Γ ++ LP.Γ)) ≤ sI.ctxWidth + sP.ctxWidth := by
                have h0 := seqWidth_append_le (negCtx LI.Γ) (negCtx LP.Γ)
                have h1 := LI.hCtxW; have h2 := LP.hCtxW
                rw [show negCtx (LI.Γ ++ LP.Γ) = negCtx LI.Γ ++ negCtx LP.Γ from List.map_append ..]; omega
              let dI := natDedCast (show vrFormToTC lI.formula = .imp (vrFormToTC ant) (vrFormToTC cons) from by rw [hf]; rfl) LI.deriv
              let dP := natDedCast (congrArg vrFormToTC hCond.1.symm) LP.deriv
              hCond.2 ▸ {
                Γ := LI.Γ ++ LP.Γ
                hCover := hCov
                deriv := NatDed.apply dI dP
                hArith := ⟨isArithInd_natDedCast _ _ LI.hArith, isArithInd_natDedCast _ _ LP.hArith⟩
                hNodes := by
                  dsimp only [dI, dP]
                  simp only [analyzeStep, getStats_eq hsI, getStats_eq hsP, dedNodes]
                  rw [dedNodes_natDedCast, dedNodes_natDedCast, LI.hNodes, LP.hNodes]
                hCtxW := by simp only [analyzeStep, getStats_eq hsI, getStats_eq hsP]; exact hCw
                hMaxW := by
                  have h1 := LI.hMaxW; have h2 := LP.hMaxW
                  dsimp only [dI, dP]
                  simp only [analyzeStep, hgetI, getStats_eq hsI, getStats_eq hsP, dedMaxWidth, hf, vrFormToTC]
                  rw [dedMaxWidth_natDedCast, dedMaxWidth_natDedCast]; omega
                hNoShad := fun hns => by
                  simp only [analyzeStep] at hns
                  rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
                  exact ⟨noShadowSeq_of_cover_store inv hAll
                      hCov (storeWit_merge (storeWit inv.hInv hgetI) (storeWit inv.hInv hgetP)) hFns,
                    noShadowDed_natDedCast _ LI.deriv (LI.hNoShad ((inv.hAllNS hAll pImp lI hgetI).2 sI hsI)),
                    noShadowDed_natDedCast _ LP.deriv (LP.hNoShad ((inv.hAllNS hAll pPrem lP hgetP).2 sP hsP))⟩
              }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetI, hgetP, hf])
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetI, hgetP])
  | .em f, _, hStep =>
      have hcl : cl = { formula := .or f (.not f), assumps := [], isHyp := false } := by
        simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := []
        hCover := (fun _ hg => nomatch hg)
        deriv := NatDed.em (vrFormToTC f)
        hArith := trivial
        hNodes := rfl
        hCtxW := by simp [analyzeStep, negCtx, seqWidth, groupWidth_eq, listSum]
        hMaxW := by simp only [analyzeStep, dedMaxWidth, negCtx, seqWidth, groupWidth_eq, List.map, List.length, listSum]; omega
        hNoShad := fun hns => by
          simp only [analyzeStep, stepExtraNoShadow, Bool.and_true, Bool.and_eq_true] at hns
          refine ⟨fun q hq => ?_, trivial⟩
          simp only [negCtx, List.map, List.nil_append, List.mem_singleton] at hq
          subst hq; exact hns.2
      }
  | .orleft p other, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let ⟨sp, ⟨hsp⟩, L⟩ := lookupLine inv p hget
          have hcl : cl = { formula := .or lp.formula other, assumps := lp.assumps, isHyp := false } := by
            simp only [ProtocolC.VerifiedReplay.checkStep, hget, Option.some.injEq] at hStep; exact hStep.symm
          hcl ▸ {
            Γ := L.Γ
            hCover := L.hCover
            deriv := NatDed.orleft (vrFormToTC other) L.deriv
            hArith := L.hArith
            hNodes := by simp [analyzeStep, getStats_eq hsp, dedNodes, L.hNodes]
            hCtxW := by simp only [analyzeStep, getStats_eq hsp]; exact L.hCtxW
            hMaxW := by
              have h1 := L.hCtxW; have h2 := L.hMaxW
              simp only [analyzeStep, getStats_eq hsp, dedMaxWidth]; omega
            hNoShad := fun hns => by
              simp only [analyzeStep] at hns
              rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
              exact ⟨noShadowSeq_of_cover_store inv hAll L.hCover (storeWit inv.hInv hget) hFns,
                L.hNoShad ((inv.hAllNS hAll p lp hget).2 sp hsp)⟩
          }
  | .orright p other, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let ⟨sp, ⟨hsp⟩, L⟩ := lookupLine inv p hget
          have hcl : cl = { formula := .or other lp.formula, assumps := lp.assumps, isHyp := false } := by
            simp only [ProtocolC.VerifiedReplay.checkStep, hget, Option.some.injEq] at hStep; exact hStep.symm
          hcl ▸ {
            Γ := L.Γ
            hCover := L.hCover
            deriv := NatDed.orright (vrFormToTC other) L.deriv
            hArith := L.hArith
            hNodes := by simp [analyzeStep, getStats_eq hsp, dedNodes, L.hNodes]
            hCtxW := by simp only [analyzeStep, getStats_eq hsp]; exact L.hCtxW
            hMaxW := by
              have h1 := L.hCtxW; have h2 := L.hMaxW
              simp only [analyzeStep, getStats_eq hsp, dedMaxWidth]; omega
            hNoShad := fun hns => by
              simp only [analyzeStep] at hns
              rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
              exact ⟨noShadowSeq_of_cover_store inv hAll L.hCover (storeWit inv.hInv hget) hFns,
                L.hNoShad ((inv.hAllNS hAll p lp hget).2 sp hsp)⟩
          }
  | .cases pOr pHL pRL pHR pRR, _, hStep =>
      match hgetOr : store.get pOr, hgetHL : store.get pHL, hgetRL : store.get pRL,
            hgetHR : store.get pHR, hgetRR : store.get pRR, hStep with
      | some lOr, some lHL, some lRL, some lHR, some lRR, hStep =>
          let ⟨s0, ⟨hs0⟩, LOr⟩ := lookupLine inv pOr hgetOr
          let ⟨s1, ⟨hs1⟩, LRL⟩ := lookupLine inv pRL hgetRL
          let ⟨s2, ⟨hs2⟩, LRR⟩ := lookupLine inv pRR hgetRR
          have hCond : lOr.formula = .or lHL.formula lHR.formula ∧
              lRL.formula = lRR.formula ∧
              cl = { formula := lRL.formula
                   , assumps := ProtocolC.VerifiedReplay.mergeAssumps lOr.assumps
                       (ProtocolC.VerifiedReplay.mergeAssumps (ProtocolC.VerifiedReplay.eraseAssump pHL lRL.assumps)
                                                              (ProtocolC.VerifiedReplay.eraseAssump pHR lRR.assumps))
                   , isHyp := false } := by
            simp only [ProtocolC.VerifiedReplay.checkStep, hgetOr, hgetHL, hgetRL, hgetHR, hgetRR] at hStep
            split at hStep
            · rename_i hc
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              simp only [Option.some.injEq] at hStep
              exact ⟨hc.1.2, hc.2, hStep.symm⟩
            · cases hStep
          have hCov : ∀ g ∈ LOr.Γ ++ LRL.Γ.filter (· != vrFormToTC lHL.formula) ++
              LRR.Γ.filter (· != vrFormToTC lHR.formula),
              ∃ p ∈ ProtocolC.VerifiedReplay.mergeAssumps lOr.assumps
                (ProtocolC.VerifiedReplay.mergeAssumps (ProtocolC.VerifiedReplay.eraseAssump pHL lRL.assumps)
                                                       (ProtocolC.VerifiedReplay.eraseAssump pHR lRR.assumps)),
                vrFormToTC p.2 = g := by
            intro g hg
            have hWOr := storeWit inv.hInv hgetOr
            have hWRL := storeWit_erase inv.hInv hgetRL (pH := pHL)
            have hWRR := storeWit_erase inv.hInv hgetRR (pH := pHR)
            have hW2 := storeWit_merge hWRL hWRR
            rcases List.mem_append.mp hg with h01 | h2
            · rcases List.mem_append.mp h01 with h0 | h1
              · exact hCover_merge_left hWOr hW2 (LOr.hCover g h0)
              · rcases List.mem_filter.mp h1 with ⟨hgm, hne⟩
                exact hCover_merge_right hWOr hW2
                  (hCover_merge_left hWRL hWRR
                    (hCover_erase hgetHL (storeWit inv.hInv hgetRL) (LRL.hCover g hgm) (bne_iff_ne.mp hne)))
            · rcases List.mem_filter.mp h2 with ⟨hgm, hne⟩
              exact hCover_merge_right hWOr hW2
                (hCover_merge_right hWRL hWRR
                  (hCover_erase hgetHR (storeWit inv.hInv hgetRR) (LRR.hCover g hgm) (bne_iff_ne.mp hne)))
          have hCw : seqWidth (negCtx (LOr.Γ ++ LRL.Γ.filter (· != vrFormToTC lHL.formula) ++
              LRR.Γ.filter (· != vrFormToTC lHR.formula))) ≤ s0.ctxWidth + s1.ctxWidth + s2.ctxWidth := by
            have ha := seqWidth_append_le (negCtx (LOr.Γ ++ LRL.Γ.filter (· != vrFormToTC lHL.formula)))
              (negCtx (LRR.Γ.filter (· != vrFormToTC lHR.formula)))
            have hb := seqWidth_append_le (negCtx LOr.Γ) (negCtx (LRL.Γ.filter (· != vrFormToTC lHL.formula)))
            have hf1 := seqWidth_filter_le LRL.Γ (· != vrFormToTC lHL.formula)
            have hf2 := seqWidth_filter_le LRR.Γ (· != vrFormToTC lHR.formula)
            have h0 := LOr.hCtxW; have h1 := LRL.hCtxW; have h2 := LRR.hCtxW
            have he1 : negCtx (LOr.Γ ++ LRL.Γ.filter (· != vrFormToTC lHL.formula) ++
                LRR.Γ.filter (· != vrFormToTC lHR.formula)) =
                negCtx (LOr.Γ ++ LRL.Γ.filter (· != vrFormToTC lHL.formula)) ++
                negCtx (LRR.Γ.filter (· != vrFormToTC lHR.formula)) := List.map_append ..
            have he2 : negCtx (LOr.Γ ++ LRL.Γ.filter (· != vrFormToTC lHL.formula)) =
                negCtx LOr.Γ ++ negCtx (LRL.Γ.filter (· != vrFormToTC lHL.formula)) := List.map_append ..
            rw [he1, he2]; rw [he2] at ha; omega
          let d0 := natDedCast (show vrFormToTC lOr.formula = .or (vrFormToTC lHL.formula) (vrFormToTC lHR.formula) from by rw [hCond.1]; rfl) LOr.deriv
          let d2 := natDedCast (congrArg vrFormToTC hCond.2.1.symm) LRR.deriv
          hCond.2.2 ▸ {
            Γ := LOr.Γ ++ LRL.Γ.filter (· != vrFormToTC lHL.formula) ++ LRR.Γ.filter (· != vrFormToTC lHR.formula)
            hCover := hCov
            deriv := NatDed.cases d0 LRL.deriv d2
            hArith := ⟨isArithInd_natDedCast _ _ LOr.hArith, LRL.hArith, isArithInd_natDedCast _ _ LRR.hArith⟩
            hNodes := by
              dsimp only [d0, d2]
              simp only [analyzeStep, getStats_eq hs0, getStats_eq hs1, getStats_eq hs2, dedNodes]
              rw [dedNodes_natDedCast, dedNodes_natDedCast, LOr.hNodes, LRL.hNodes, LRR.hNodes]
            hCtxW := by simp only [analyzeStep, getStats_eq hs0, getStats_eq hs1, getStats_eq hs2]; exact hCw
            hMaxW := by
              have h0 := LOr.hMaxW; have h1 := LRL.hMaxW; have h2 := LRR.hMaxW
              dsimp only [d0, d2]
              simp only [analyzeStep, hgetOr, getStats_eq hs0, getStats_eq hs1, getStats_eq hs2,
                         dedMaxWidth, hCond.1, vrFormToTC]
              rw [dedMaxWidth_natDedCast, dedMaxWidth_natDedCast]; omega
            hNoShad := fun hns => by
              simp only [analyzeStep] at hns
              rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
              have hW := storeWit_merge (storeWit inv.hInv hgetOr)
                (storeWit_merge (storeWit_erase inv.hInv hgetRL (pH := pHL))
                                (storeWit_erase inv.hInv hgetRR (pH := pHR)))
              exact ⟨noShadowSeq_of_cover_store inv hAll hCov hW hFns,
                noShadowDed_natDedCast _ LOr.deriv (LOr.hNoShad ((inv.hAllNS hAll pOr lOr hgetOr).2 s0 hs0)),
                LRL.hNoShad ((inv.hAllNS hAll pRL lRL hgetRL).2 s1 hs1),
                noShadowDed_natDedCast _ LRR.deriv (LRR.hNoShad ((inv.hAllNS hAll pRR lRR hgetRR).2 s2 hs2))⟩
          }
      | none, _, _, _, _, hStep | _, none, _, _, _, hStep | _, _, none, _, _, hStep
      | _, _, _, none, _, hStep | _, _, _, _, none, hStep =>
          absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetOr, hgetHL, hgetRL, hgetHR, hgetRR])
  | .notintro pH pPos pNeg, _, hStep =>
      match hgetH : store.get pH, hgetP : store.get pPos, hgetN : store.get pNeg, hStep with
      | some lH, some lP, some lN, hStep =>
          let ⟨sP, ⟨hsP⟩, LP⟩ := lookupLine inv pPos hgetP
          let ⟨sN, ⟨hsN⟩, LN⟩ := lookupLine inv pNeg hgetN
          have hCond : lN.formula = .not lP.formula ∧
              cl = { formula := .not lH.formula
                   , assumps := ProtocolC.VerifiedReplay.eraseAssump pH
                       (ProtocolC.VerifiedReplay.mergeAssumps lP.assumps lN.assumps)
                   , isHyp := false } := by
            simp only [ProtocolC.VerifiedReplay.checkStep, hgetH, hgetP, hgetN] at hStep
            split at hStep
            · rename_i hc
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              simp only [Option.some.injEq] at hStep
              exact ⟨hc.2, hStep.symm⟩
            · cases hStep
          have hCov : ∀ g ∈ (LP.Γ ++ LN.Γ).filter (· != vrFormToTC lH.formula),
              ∃ p ∈ ProtocolC.VerifiedReplay.eraseAssump pH
                (ProtocolC.VerifiedReplay.mergeAssumps lP.assumps lN.assumps), vrFormToTC p.2 = g := by
            intro g hg
            rcases List.mem_filter.mp hg with ⟨hgm, hne⟩
            have hWP := storeWit inv.hInv hgetP; have hWN := storeWit inv.hInv hgetN
            have hM : ∃ p ∈ ProtocolC.VerifiedReplay.mergeAssumps lP.assumps lN.assumps, vrFormToTC p.2 = g := by
              rcases List.mem_append.mp hgm with h1 | h2
              · exact hCover_merge_left hWP hWN (LP.hCover g h1)
              · exact hCover_merge_right hWP hWN (LN.hCover g h2)
            exact hCover_erase hgetH (storeWit_merge hWP hWN) hM (bne_iff_ne.mp hne)
          have hCw : seqWidth (negCtx ((LP.Γ ++ LN.Γ).filter (· != vrFormToTC lH.formula))) ≤
              sP.ctxWidth + sN.ctxWidth := by
            have hf := seqWidth_filter_le (LP.Γ ++ LN.Γ) (· != vrFormToTC lH.formula)
            have ha := seqWidth_append_le (negCtx LP.Γ) (negCtx LN.Γ)
            have h1 := LP.hCtxW; have h2 := LN.hCtxW
            rw [show negCtx (LP.Γ ++ LN.Γ) = negCtx LP.Γ ++ negCtx LN.Γ from List.map_append ..] at hf; omega
          let dN := natDedCast (show vrFormToTC lN.formula = .neg (vrFormToTC lP.formula) from by rw [hCond.1]; rfl) LN.deriv
          hCond.2 ▸ {
            Γ := (LP.Γ ++ LN.Γ).filter (· != vrFormToTC lH.formula)
            hCover := hCov
            deriv := NatDed.notintro (vrFormToTC lH.formula) LP.deriv dN
            hArith := ⟨LP.hArith, isArithInd_natDedCast _ _ LN.hArith⟩
            hNodes := by dsimp only [dN]; simp only [analyzeStep, getStats_eq hsP, getStats_eq hsN, dedNodes]; rw [dedNodes_natDedCast, LP.hNodes, LN.hNodes]
            hCtxW := by simp only [analyzeStep, getStats_eq hsP, getStats_eq hsN]; exact hCw
            hMaxW := by
              have h1 := LP.hMaxW; have h2 := LN.hMaxW
              dsimp only [dN]
              simp only [analyzeStep, hgetP, getStats_eq hsP, getStats_eq hsN, dedMaxWidth]
              rw [dedMaxWidth_natDedCast]; omega
            hNoShad := fun hns => by
              simp only [analyzeStep] at hns
              rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
              have hW : ∀ q ∈ ProtocolC.VerifiedReplay.eraseAssump pH
                  (ProtocolC.VerifiedReplay.mergeAssumps lP.assumps lN.assumps),
                  ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 :=
                fun q hq => storeWit_merge (storeWit inv.hInv hgetP) (storeWit inv.hInv hgetN)
                  q (ProtocolC.VerifiedReplay.mem_of_mem_eraseAssump hq).1
              exact ⟨noShadowSeq_of_cover_store inv hAll hCov hW hFns,
                LP.hNoShad ((inv.hAllNS hAll pPos lP hgetP).2 sP hsP),
                noShadowDed_natDedCast _ LN.deriv (LN.hNoShad ((inv.hAllNS hAll pNeg lN hgetN).2 sN hsN))⟩
          }
      | none, _, _, hStep | _, none, _, hStep | _, _, none, hStep =>
          absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetH, hgetP, hgetN])
  | .explode pPos pNeg f, _, hStep =>
      match hgetP : store.get pPos, hgetN : store.get pNeg, hStep with
      | some lP, some lN, hStep =>
          let ⟨sP, ⟨hsP⟩, LP⟩ := lookupLine inv pPos hgetP
          let ⟨sN, ⟨hsN⟩, LN⟩ := lookupLine inv pNeg hgetN
          have hCond : lN.formula = .not lP.formula ∧
              cl = { formula := f
                   , assumps := ProtocolC.VerifiedReplay.mergeAssumps lP.assumps lN.assumps
                   , isHyp := false } := by
            simp only [ProtocolC.VerifiedReplay.checkStep, hgetP, hgetN] at hStep
            split at hStep
            · rename_i hc; simp only [Option.some.injEq] at hStep
              exact ⟨beq_iff_eq.mp hc, hStep.symm⟩
            · cases hStep
          have hCov : ∀ g ∈ LP.Γ ++ LN.Γ,
              ∃ p ∈ ProtocolC.VerifiedReplay.mergeAssumps lP.assumps lN.assumps, vrFormToTC p.2 = g := by
            intro g hg
            rcases List.mem_append.mp hg with h1 | h2
            · exact hCover_merge_left (storeWit inv.hInv hgetP) (storeWit inv.hInv hgetN) (LP.hCover g h1)
            · exact hCover_merge_right (storeWit inv.hInv hgetP) (storeWit inv.hInv hgetN) (LN.hCover g h2)
          have hCw : seqWidth (negCtx (LP.Γ ++ LN.Γ)) ≤ sP.ctxWidth + sN.ctxWidth := by
            have ha := seqWidth_append_le (negCtx LP.Γ) (negCtx LN.Γ)
            have h1 := LP.hCtxW; have h2 := LN.hCtxW
            rw [show negCtx (LP.Γ ++ LN.Γ) = negCtx LP.Γ ++ negCtx LN.Γ from List.map_append ..]; omega
          let dN := natDedCast (show vrFormToTC lN.formula = .neg (vrFormToTC lP.formula) from by rw [hCond.1]; rfl) LN.deriv
          hCond.2 ▸ {
            Γ := LP.Γ ++ LN.Γ
            hCover := hCov
            deriv := NatDed.explode (vrFormToTC f) LP.deriv dN
            hArith := ⟨LP.hArith, isArithInd_natDedCast _ _ LN.hArith⟩
            hNodes := by dsimp only [dN]; simp only [analyzeStep, getStats_eq hsP, getStats_eq hsN, dedNodes]; rw [dedNodes_natDedCast, LP.hNodes, LN.hNodes]
            hCtxW := by simp only [analyzeStep, getStats_eq hsP, getStats_eq hsN]; exact hCw
            hMaxW := by
              have h1 := LP.hMaxW; have h2 := LN.hMaxW
              dsimp only [dN]
              simp only [analyzeStep, hgetP, getStats_eq hsP, getStats_eq hsN, dedMaxWidth]
              rw [dedMaxWidth_natDedCast]; omega
            hNoShad := fun hns => by
              simp only [analyzeStep] at hns
              rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
              exact ⟨noShadowSeq_of_cover_store inv hAll
                  hCov (storeWit_merge (storeWit inv.hInv hgetP) (storeWit inv.hInv hgetN)) hFns,
                LP.hNoShad ((inv.hAllNS hAll pPos lP hgetP).2 sP hsP),
                noShadowDed_natDedCast _ LN.deriv (LN.hNoShad ((inv.hAllNS hAll pNeg lN hgetN).2 sN hsN))⟩
          }
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetP, hgetN])
  | .sym p, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let ⟨sp, ⟨hsp⟩, L⟩ := lookupLine inv p hget
          match hf : lp.formula, hStep with
          | .eq a b, hStep =>
              have hcl : cl = { formula := .eq b a, assumps := lp.assumps, isHyp := false } := by
                simp only [ProtocolC.VerifiedReplay.checkStep, hget, hf, Option.some.injEq] at hStep; exact hStep.symm
              let d1 := natDedCast (show vrFormToTC lp.formula = .eq (vrTermToTC a) (vrTermToTC b) from by rw [hf]; rfl) L.deriv
              hcl ▸ {
                Γ := L.Γ
                hCover := L.hCover
                deriv := NatDed.sym d1
                hArith := isArithInd_natDedCast _ _ L.hArith
                hNodes := by dsimp only [d1]; simp only [analyzeStep, getStats_eq hsp, dedNodes]; rw [dedNodes_natDedCast, L.hNodes]
                hCtxW := by simp only [analyzeStep, getStats_eq hsp]; exact L.hCtxW
                hMaxW := by
                  have h1 := L.hCtxW; have h2 := L.hMaxW
                  dsimp only [d1]
                  simp only [analyzeStep, hget, hf, getStats_eq hsp, dedMaxWidth, vrFormToTC]
                  rw [dedMaxWidth_natDedCast]; omega
                hNoShad := fun hns => by
                  simp only [analyzeStep] at hns
                  rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
                  exact ⟨noShadowSeq_of_cover_store inv hAll L.hCover (storeWit inv.hInv hget) hFns,
                    noShadowDed_natDedCast _ L.deriv (L.hNoShad ((inv.hAllNS hAll p lp hget).2 sp hsp))⟩
              }
          | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep | .imp _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget, hf])
  | .trans pA pB, _, hStep =>
      match hgetA : store.get pA, hgetB : store.get pB, hStep with
      | some lA, some lB, hStep =>
          let ⟨sA, ⟨hsA⟩, LA⟩ := lookupLine inv pA hgetA
          let ⟨sB, ⟨hsB⟩, LB⟩ := lookupLine inv pB hgetB
          match hfA : lA.formula, hfB : lB.formula, hStep with
          | .eq a b1, .eq b2 c, hStep =>
              have hCond : b1 = b2 ∧
                  cl = { formula := .eq a c
                       , assumps := ProtocolC.VerifiedReplay.mergeAssumps lA.assumps lB.assumps
                       , isHyp := false } := by
                simp only [ProtocolC.VerifiedReplay.checkStep, hgetA, hgetB, hfA, hfB] at hStep
                split at hStep
                · rename_i heq; simp only [Option.some.injEq] at hStep
                  exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
                · cases hStep
              have hB : vrFormToTC lB.formula = Form.eq (vrTermToTC b1) (vrTermToTC c) := by
                rw [hfB, ← hCond.1]; rfl
              have hCov : ∀ g ∈ LA.Γ ++ LB.Γ,
                  ∃ p ∈ ProtocolC.VerifiedReplay.mergeAssumps lA.assumps lB.assumps, vrFormToTC p.2 = g := by
                intro g hg
                rcases List.mem_append.mp hg with h1 | h2
                · exact hCover_merge_left (storeWit inv.hInv hgetA) (storeWit inv.hInv hgetB) (LA.hCover g h1)
                · exact hCover_merge_right (storeWit inv.hInv hgetA) (storeWit inv.hInv hgetB) (LB.hCover g h2)
              have hCw : seqWidth (negCtx (LA.Γ ++ LB.Γ)) ≤ sA.ctxWidth + sB.ctxWidth := by
                have ha := seqWidth_append_le (negCtx LA.Γ) (negCtx LB.Γ)
                have h1 := LA.hCtxW; have h2 := LB.hCtxW
                rw [show negCtx (LA.Γ ++ LB.Γ) = negCtx LA.Γ ++ negCtx LB.Γ from List.map_append ..]; omega
              let dA := natDedCast (show vrFormToTC lA.formula = .eq (vrTermToTC a) (vrTermToTC b1) from by rw [hfA]; rfl) LA.deriv
              let dB := natDedCast hB LB.deriv
              hCond.2 ▸ {
                Γ := LA.Γ ++ LB.Γ
                hCover := hCov
                deriv := NatDed.trans dA dB
                hArith := ⟨isArithInd_natDedCast _ _ LA.hArith, isArithInd_natDedCast _ _ LB.hArith⟩
                hNodes := by dsimp only [dA, dB]; simp only [analyzeStep, getStats_eq hsA, getStats_eq hsB, dedNodes]; rw [dedNodes_natDedCast, dedNodes_natDedCast, LA.hNodes, LB.hNodes]
                hCtxW := by simp only [analyzeStep, getStats_eq hsA, getStats_eq hsB]; exact hCw
                hMaxW := by
                  have h1 := LA.hMaxW; have h2 := LB.hMaxW
                  dsimp only [dA, dB]
                  simp only [analyzeStep, hgetA, hgetB, hfA, hfB, getStats_eq hsA, getStats_eq hsB, dedMaxWidth, vrFormToTC]
                  rw [dedMaxWidth_natDedCast, dedMaxWidth_natDedCast]; omega
                hNoShad := fun hns => by
                  simp only [analyzeStep] at hns
                  rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
                  exact ⟨noShadowSeq_of_cover_store inv hAll
                      hCov (storeWit_merge (storeWit inv.hInv hgetA) (storeWit inv.hInv hgetB)) hFns,
                    noShadowDed_natDedCast _ LA.deriv (LA.hNoShad ((inv.hAllNS hAll pA lA hgetA).2 sA hsA)),
                    noShadowDed_natDedCast _ LB.deriv (LB.hNoShad ((inv.hAllNS hAll pB lB hgetB).2 sB hsB))⟩
              }
          | .eq _ _, .mem _ _, hStep | .eq _ _, .not _, hStep | .eq _ _, .and _ _, hStep
          | .eq _ _, .or _ _, hStep | .eq _ _, .imp _ _, hStep | .eq _ _, .allN _ _, hStep
          | .eq _ _, .exN _ _, hStep | .eq _ _, .allS _ _, hStep | .eq _ _, .exS _ _, hStep
          | .mem _ _, _, hStep | .not _, _, hStep | .and _ _, _, hStep | .or _ _, _, hStep
          | .imp _ _, _, hStep | .allN _ _, _, hStep | .exN _ _, _, hStep
          | .allS _ _, _, hStep | .exS _ _, _, hStep =>
              absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetA, hgetB, hfA, hfB])
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetA, hgetB])
  | .cong pEq x tmpl, _, hStep =>
      match hget : store.get pEq, hStep with
      | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget])
      | some lE, hStep =>
          let ⟨sE, ⟨hsE⟩, LE⟩ := lookupLine inv pEq hget
          match hf : lE.formula, hStep with
          | .eq a b, hStep =>
              have hcl : cl = { formula := .eq (tmpl.substN x a) (tmpl.substN x b)
                              , assumps := lE.assumps
                              , isHyp := false } := by
                simp only [ProtocolC.VerifiedReplay.checkStep, hget, hf, Option.some.injEq] at hStep; exact hStep.symm
              have hEq : Form.eq (substTerm x (vrTermToTC a) (vrTermToTC tmpl))
                  (substTerm x (vrTermToTC b) (vrTermToTC tmpl)) =
                  vrFormToTC (.eq (tmpl.substN x a) (tmpl.substN x b)) := by
                simp [vrFormToTC, vrTermToTC_substN]
              let d1 := natDedCast (show vrFormToTC lE.formula = .eq (vrTermToTC a) (vrTermToTC b) from by rw [hf]; rfl) LE.deriv
              let d2 := NatDed.cong x (vrTermToTC tmpl) d1
              hcl ▸ {
                Γ := LE.Γ
                hCover := LE.hCover
                deriv := natDedCast hEq d2
                hArith := isArithInd_natDedCast _ _ (isArithInd_natDedCast _ _ LE.hArith)
                hNodes := by dsimp only [d2, d1]; rw [dedNodes_natDedCast]; simp only [analyzeStep, getStats_eq hsE, dedNodes]; rw [dedNodes_natDedCast, LE.hNodes]
                hCtxW := by simp only [analyzeStep, getStats_eq hsE]; exact LE.hCtxW
                hMaxW := by
                  have h1 := LE.hCtxW; have h2 := LE.hMaxW
                  dsimp only [d2, d1]; rw [dedMaxWidth_natDedCast]
                  simp only [analyzeStep, hget, hf, getStats_eq hsE, dedMaxWidth, hEq, vrFormToTC]
                  rw [dedMaxWidth_natDedCast]; omega
                hNoShad := fun hns => by
                  simp only [analyzeStep] at hns
                  rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
                  have hSeq := noShadowSeq_of_cover_store inv hAll LE.hCover (storeWit inv.hInv hget) hFns
                  refine noShadowDed_natDedCast _ d2 ⟨?_, noShadowDed_natDedCast _ LE.deriv (LE.hNoShad ((inv.hAllNS hAll pEq lE hget).2 sE hsE))⟩
                  rw [hEq]; exact hSeq
              }
          | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep | .imp _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget, hf])
  | .subst pEq pPrem x tmpl, _, hStep =>
      match hgetE : store.get pEq, hgetP : store.get pPrem, hStep with
      | some lE, some lP, hStep =>
          let ⟨sE, ⟨hsE⟩, LE⟩ := lookupLine inv pEq hgetE
          let ⟨sP, ⟨hsP⟩, LP⟩ := lookupLine inv pPrem hgetP
          match hf : lE.formula, hStep with
          | .eq a b, hStep =>
              match hsub1 : tmpl.substN x a, hsub2 : tmpl.substN x b, hStep with
              | some before, some after, hStep =>
                  have hCond : lP.formula = before ∧
                      cl = { formula := after
                           , assumps := ProtocolC.VerifiedReplay.mergeAssumps lE.assumps lP.assumps
                           , isHyp := false } := by
                    simp only [ProtocolC.VerifiedReplay.checkStep, hgetE, hgetP, hf, hsub1, hsub2] at hStep
                    split at hStep
                    · rename_i heq; simp only [Option.some.injEq] at hStep
                      exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
                    · cases hStep
                  have hS1 := vrFormToTC_substN hsub1
                  have hS2 := vrFormToTC_substN hsub2
                  have hP1 : vrFormToTC lP.formula = substForm x (vrTermToTC a) (vrFormToTC tmpl) := by
                    rw [hCond.1, hS1.2]
                  have hCov : ∀ g ∈ LE.Γ ++ LP.Γ,
                      ∃ p ∈ ProtocolC.VerifiedReplay.mergeAssumps lE.assumps lP.assumps, vrFormToTC p.2 = g := by
                    intro g hg
                    rcases List.mem_append.mp hg with h1 | h2
                    · exact hCover_merge_left (storeWit inv.hInv hgetE) (storeWit inv.hInv hgetP) (LE.hCover g h1)
                    · exact hCover_merge_right (storeWit inv.hInv hgetE) (storeWit inv.hInv hgetP) (LP.hCover g h2)
                  have hCw : seqWidth (negCtx (LE.Γ ++ LP.Γ)) ≤ sE.ctxWidth + sP.ctxWidth := by
                    have ha := seqWidth_append_le (negCtx LE.Γ) (negCtx LP.Γ)
                    have h1 := LE.hCtxW; have h2 := LP.hCtxW
                    rw [show negCtx (LE.Γ ++ LP.Γ) = negCtx LE.Γ ++ negCtx LP.Γ from List.map_append ..]; omega
                  let dE := natDedCast (show vrFormToTC lE.formula = .eq (vrTermToTC a) (vrTermToTC b) from by rw [hf]; rfl) LE.deriv
                  let dP := natDedCast hP1 LP.deriv
                  let d2 := NatDed.subst x (vrFormToTC tmpl) hS1.1 hS2.1 dE dP
                  hCond.2 ▸ {
                    Γ := LE.Γ ++ LP.Γ
                    hCover := hCov
                    deriv := natDedCast hS2.2.symm d2
                    hArith := isArithInd_natDedCast _ _
                      ⟨isArithInd_natDedCast _ _ LE.hArith, isArithInd_natDedCast _ _ LP.hArith⟩
                    hNodes := by dsimp only [d2, dE, dP]; rw [dedNodes_natDedCast]; simp only [analyzeStep, getStats_eq hsE, getStats_eq hsP, dedNodes]; rw [dedNodes_natDedCast, dedNodes_natDedCast, LE.hNodes, LP.hNodes]
                    hCtxW := by simp only [analyzeStep, getStats_eq hsE, getStats_eq hsP]; exact hCw
                    hMaxW := by
                      have h1 := LE.hMaxW; have h2 := LP.hMaxW
                      dsimp only [d2, dE, dP]; rw [dedMaxWidth_natDedCast]
                      simp only [analyzeStep, hgetE, hgetP, hf, getStats_eq hsE, getStats_eq hsP,
                                 dedMaxWidth, ← hS2.2, ← hP1]
                      rw [dedMaxWidth_natDedCast, dedMaxWidth_natDedCast]; omega
                    hNoShad := fun hns => by
                      simp only [analyzeStep] at hns
                      rcases noShadow_from_step hns with ⟨hAll, hFns, hTmplNS⟩
                      have hSeq := noShadowSeq_of_cover_store inv hAll
                        hCov (storeWit_merge (storeWit inv.hInv hgetE) (storeWit inv.hInv hgetP)) hFns
                      refine noShadowDed_natDedCast _ d2 ⟨by rw [← hS2.2]; exact hSeq, hTmplNS,
                        noShadowDed_natDedCast _ LE.deriv (LE.hNoShad ((inv.hAllNS hAll pEq lE hgetE).2 sE hsE)),
                        noShadowDed_natDedCast _ LP.deriv (LP.hNoShad ((inv.hAllNS hAll pPrem lP hgetP).2 sP hsP))⟩
                  }
              | none, _, hStep | _, none, hStep =>
                  absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetE, hgetP, hf, hsub1, hsub2])
          | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep | .imp _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetE, hgetP, hf])
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetE, hgetP])
  | .ind pBase pStep x matrix, hArithStep, hStep =>
      match hgetB : store.get pBase, hgetS : store.get pStep, hStep with
      | some lB, some lS, hStep =>
          let ⟨sB, ⟨hsB⟩, LB⟩ := lookupLine inv pBase hgetB
          let ⟨sS, ⟨hsS⟩, LS⟩ := lookupLine inv pStep hgetS
          match hsub0 : matrix.substN x .zero, hsubs : matrix.substN x (.succ (.var x)), hStep with
          | some baseF, some nextF, hStep =>
              have hCond : ProtocolC.VerifiedReplay.freshAssumpsN x
                  (ProtocolC.VerifiedReplay.mergeAssumps lB.assumps lS.assumps) = true ∧
                  lB.formula = baseF ∧
                  lS.formula = .allN x (.imp matrix nextF) ∧
                  cl = { formula := .allN x matrix
                       , assumps := ProtocolC.VerifiedReplay.mergeAssumps lB.assumps lS.assumps
                       , isHyp := false } := by
                simp only [ProtocolC.VerifiedReplay.checkStep, hgetB, hgetS] at hStep
                split at hStep
                · rename_i hfr
                  rw [hsub0, hsubs] at hStep; dsimp only at hStep
                  split at hStep
                  · rename_i hc
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc
                    simp only [Option.some.injEq] at hStep
                    exact ⟨hfr, hc.1, hc.2, hStep.symm⟩
                  · cases hStep
                · cases hStep
              have hS0 := vrFormToTC_substN hsub0
              have hSs := vrFormToTC_substN hsubs
              have hCov : ∀ g ∈ LB.Γ ++ LS.Γ,
                  ∃ p ∈ ProtocolC.VerifiedReplay.mergeAssumps lB.assumps lS.assumps, vrFormToTC p.2 = g := by
                intro g hg
                rcases List.mem_append.mp hg with h1 | h2
                · exact hCover_merge_left (storeWit inv.hInv hgetB) (storeWit inv.hInv hgetS) (LB.hCover g h1)
                · exact hCover_merge_right (storeWit inv.hInv hgetB) (storeWit inv.hInv hgetS) (LS.hCover g h2)
              have hCw : seqWidth (negCtx (LB.Γ ++ LS.Γ)) ≤ sB.ctxWidth + sS.ctxWidth := by
                have ha := seqWidth_append_le (negCtx LB.Γ) (negCtx LS.Γ)
                have h1 := LB.hCtxW; have h2 := LS.hCtxW
                rw [show negCtx (LB.Γ ++ LS.Γ) = negCtx LB.Γ ++ negCtx LS.Γ from List.map_append ..]; omega
              have hB0 : vrFormToTC lB.formula = substForm x .zero (vrFormToTC matrix) := by
                rw [hCond.2.1, hS0.2]; rfl
              have hSt0 : vrFormToTC lS.formula =
                  .all x (.imp (vrFormToTC matrix) (substForm x (.succ (.var x)) (vrFormToTC matrix))) := by
                rw [hCond.2.2.1]; simp [vrFormToTC, hSs.2]; rfl
              let dB := natDedCast hB0 LB.deriv
              let dS := natDedCast hSt0 LS.deriv
              hCond.2.2.2 ▸ {
                Γ := LB.Γ ++ LS.Γ
                hCover := hCov
                deriv := NatDed.ind x (vrFormToTC matrix) hS0.1 hSs.1 (hCover_freshN hCond.1 hCov) dB dS
                hArith := ⟨by rw [vrFormToTC_isArith]; exact hArithStep,
                           isArithInd_natDedCast _ _ LB.hArith,
                           isArithInd_natDedCast _ _ LS.hArith⟩
                hNodes := by dsimp only [dB, dS]; simp only [analyzeStep, getStats_eq hsB, getStats_eq hsS, dedNodes]; rw [dedNodes_natDedCast, dedNodes_natDedCast, LB.hNodes, LS.hNodes]
                hCtxW := by simp only [analyzeStep, getStats_eq hsB, getStats_eq hsS]; exact hCw
                hMaxW := by
                  have h1 := LB.hMaxW; have h2 := LS.hMaxW
                  dsimp only [dB, dS]
                  simp only [analyzeStep, getStats_eq hsB, getStats_eq hsS, dedMaxWidth]
                  rw [dedMaxWidth_natDedCast, dedMaxWidth_natDedCast]; omega
                hNoShad := fun hns => by
                  simp only [analyzeStep] at hns
                  rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
                  exact ⟨noShadowSeq_of_cover_store inv hAll
                      hCov (storeWit_merge (storeWit inv.hInv hgetB) (storeWit inv.hInv hgetS)) hFns,
                    noShadowDed_natDedCast _ LB.deriv (LB.hNoShad ((inv.hAllNS hAll pBase lB hgetB).2 sB hsB)),
                    noShadowDed_natDedCast _ LS.deriv (LS.hNoShad ((inv.hAllNS hAll pStep lS hgetS).2 sS hsS))⟩
              }
          | none, _, hStep | _, none, hStep =>
              absurd hStep (by simp only [ProtocolC.VerifiedReplay.checkStep, hgetB, hgetS]; split <;> simp [hsub0, hsubs])
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetB, hgetS])
  | .witnessN pFact x matrix t, _, hStep =>
      match hget : store.get pFact, hStep with
      | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget])
      | some lF, hStep =>
          let ⟨sF, ⟨hsF⟩, LF⟩ := lookupLine inv pFact hget
          match hsub : matrix.substN x t, hStep with
          | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget, hsub])
          | some inst, hStep =>
              have hCond : lF.formula = inst ∧
                  cl = { formula := .exN x matrix, assumps := lF.assumps, isHyp := false } := by
                simp only [ProtocolC.VerifiedReplay.checkStep, hget, hsub] at hStep
                split at hStep
                · rename_i heq; simp only [Option.some.injEq] at hStep
                  exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
                · cases hStep
              have hS := vrFormToTC_substN hsub
              have hF0 : vrFormToTC lF.formula = substForm x (vrTermToTC t) (vrFormToTC matrix) := by
                rw [hCond.1, hS.2]
              let d1 := natDedCast hF0 LF.deriv
              hCond.2 ▸ {
                Γ := LF.Γ
                hCover := LF.hCover
                deriv := NatDed.witnessNum x (vrFormToTC matrix) (vrTermToTC t) hS.1 d1
                hArith := isArithInd_natDedCast _ _ LF.hArith
                hNodes := by dsimp only [d1]; simp only [analyzeStep, getStats_eq hsF, dedNodes]; rw [dedNodes_natDedCast, LF.hNodes]
                hCtxW := by simp only [analyzeStep, getStats_eq hsF]; exact LF.hCtxW
                hMaxW := by
                  have h1 := LF.hCtxW; have h2 := LF.hMaxW
                  dsimp only [d1]
                  simp only [analyzeStep, getStats_eq hsF, dedMaxWidth]
                  rw [dedMaxWidth_natDedCast]; omega
                hNoShad := fun hns => by
                  simp only [analyzeStep] at hns
                  rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
                  exact ⟨noShadowSeq_of_cover_store inv hAll LF.hCover (storeWit inv.hInv hget) hFns,
                    noShadowDed_natDedCast _ LF.deriv (LF.hNoShad ((inv.hAllNS hAll pFact lF hget).2 sF hsF))⟩
              }
  | .witnessS pFact X matrix Y, _, hStep =>
      match hget : store.get pFact, hStep with
      | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget])
      | some lF, hStep =>
          let ⟨sF, ⟨hsF⟩, LF⟩ := lookupLine inv pFact hget
          match hsub : matrix.substS X Y, hStep with
          | none, hStep => absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hget, hsub])
          | some inst, hStep =>
              have hCond : lF.formula = inst ∧
                  cl = { formula := .exS X matrix, assumps := lF.assumps, isHyp := false } := by
                simp only [ProtocolC.VerifiedReplay.checkStep, hget, hsub] at hStep
                split at hStep
                · rename_i heq; simp only [Option.some.injEq] at hStep
                  exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
                · cases hStep
              have hS := vrFormToTC_substS hsub
              have hF0 : vrFormToTC lF.formula = substSetForm X Y (vrFormToTC matrix) := by
                rw [hCond.1, hS.2]
              let d1 := natDedCast hF0 LF.deriv
              hCond.2 ▸ {
                Γ := LF.Γ
                hCover := LF.hCover
                deriv := NatDed.witnessSet X (vrFormToTC matrix) Y hS.1 d1
                hArith := isArithInd_natDedCast _ _ LF.hArith
                hNodes := by dsimp only [d1]; simp only [analyzeStep, getStats_eq hsF, dedNodes]; rw [dedNodes_natDedCast, LF.hNodes]
                hCtxW := by simp only [analyzeStep, getStats_eq hsF]; exact LF.hCtxW
                hMaxW := by
                  have h1 := LF.hCtxW; have h2 := LF.hMaxW
                  dsimp only [d1]
                  simp only [analyzeStep, getStats_eq hsF, dedMaxWidth]
                  rw [dedMaxWidth_natDedCast]; omega
                hNoShad := fun hns => by
                  simp only [analyzeStep] at hns
                  rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
                  exact ⟨noShadowSeq_of_cover_store inv hAll LF.hCover (storeWit inv.hInv hget) hFns,
                    noShadowDed_natDedCast _ LF.deriv (LF.hNoShad ((inv.hAllNS hAll pFact lF hget).2 sF hsF))⟩
              }
  | .openN pEx pH pC eigen, _, hStep =>
      match hgetEx : store.get pEx, hgetH : store.get pH, hgetC : store.get pC, hStep with
      | some lEx, some lH, some lC, hStep =>
          let ⟨sEx, ⟨hsEx⟩, LEx⟩ := lookupLine inv pEx hgetEx
          let ⟨sC, ⟨hsC⟩, LC⟩ := lookupLine inv pC hgetC
          match hf : lEx.formula, hStep with
          | .exN x body, hStep =>
              match hsub : body.substN x (.var eigen), hStep with
              | none, hStep =>
                  absurd hStep (by simp only [ProtocolC.VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf]; split <;> simp [hsub])
              | some assumed, hStep =>
                  have hCond : lH.formula = assumed ∧
                      lEx.formula.hasFreeN eigen = false ∧
                      lC.formula.hasFreeN eigen = false ∧
                      ProtocolC.VerifiedReplay.freshAssumpsN eigen
                        (ProtocolC.VerifiedReplay.mergeAssumps lEx.assumps
                          (ProtocolC.VerifiedReplay.eraseAssump pH lC.assumps)) = true ∧
                      cl = { formula := lC.formula
                           , assumps := ProtocolC.VerifiedReplay.mergeAssumps lEx.assumps
                               (ProtocolC.VerifiedReplay.eraseAssump pH lC.assumps)
                           , isHyp := false } := by
                    simp only [ProtocolC.VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf] at hStep
                    split at hStep
                    · rw [hsub] at hStep; dsimp only at hStep
                      split at hStep
                      · rename_i hc
                        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
                        simp only [Option.some.injEq] at hStep
                        exact ⟨hc.1.1.1, by rw [hf]; exact hc.1.1.2, hc.1.2, hc.2, hStep.symm⟩
                      · cases hStep
                    · cases hStep
                  have hS := vrFormToTC_substN hsub
                  have hCov : ∀ g ∈ LEx.Γ ++ LC.Γ.filter (· != substForm x (.var eigen) (vrFormToTC body)),
                      ∃ p ∈ ProtocolC.VerifiedReplay.mergeAssumps lEx.assumps
                        (ProtocolC.VerifiedReplay.eraseAssump pH lC.assumps), vrFormToTC p.2 = g := by
                    intro g hg
                    have hWEx := storeWit inv.hInv hgetEx
                    have hWC := storeWit_erase inv.hInv hgetC (pH := pH)
                    rcases List.mem_append.mp hg with h1 | h2
                    · exact hCover_merge_left hWEx hWC (LEx.hCover g h1)
                    · rcases List.mem_filter.mp h2 with ⟨hgm, hne⟩
                      have hne' : g ≠ vrFormToTC lH.formula := by
                        rw [hCond.1, hS.2]; exact bne_iff_ne.mp hne
                      exact hCover_merge_right hWEx hWC
                        (hCover_erase hgetH (storeWit inv.hInv hgetC) (LC.hCover g hgm) hne')
                  have hCw : seqWidth (negCtx (LEx.Γ ++ LC.Γ.filter (· != substForm x (.var eigen) (vrFormToTC body)))) ≤
                      sEx.ctxWidth + sC.ctxWidth := by
                    have ha := seqWidth_append_le (negCtx LEx.Γ) (negCtx (LC.Γ.filter (· != substForm x (.var eigen) (vrFormToTC body))))
                    have hfl := seqWidth_filter_le LC.Γ (· != substForm x (.var eigen) (vrFormToTC body))
                    have h1 := LEx.hCtxW; have h2 := LC.hCtxW
                    rw [show negCtx (LEx.Γ ++ LC.Γ.filter (· != substForm x (.var eigen) (vrFormToTC body))) =
                        negCtx LEx.Γ ++ negCtx (LC.Γ.filter (· != substForm x (.var eigen) (vrFormToTC body))) from List.map_append ..]; omega
                  have hExF : eigen ∉ freeVars (.ex x (vrFormToTC body)) := by
                    have h := (vrFormToTC_hasFreeN_false lEx.formula eigen).mp hCond.2.1
                    rw [hf] at h; exact h
                  let dEx := natDedCast (show vrFormToTC lEx.formula = .ex x (vrFormToTC body) from by rw [hf]; rfl) LEx.deriv
                  hCond.2.2.2.2 ▸ {
                    Γ := LEx.Γ ++ LC.Γ.filter (· != substForm x (.var eigen) (vrFormToTC body))
                    hCover := hCov
                    deriv := NatDed.openNum eigen hS.1 hExF
                      ((vrFormToTC_hasFreeN_false lC.formula eigen).mp hCond.2.2.1)
                      (hCover_freshN hCond.2.2.2.1 hCov) dEx LC.deriv
                    hArith := ⟨isArithInd_natDedCast _ _ LEx.hArith, LC.hArith⟩
                    hNodes := by dsimp only [dEx]; simp only [analyzeStep, getStats_eq hsEx, getStats_eq hsC, dedNodes]; rw [dedNodes_natDedCast, LEx.hNodes, LC.hNodes]
                    hCtxW := by simp only [analyzeStep, getStats_eq hsEx, getStats_eq hsC]; exact hCw
                    hMaxW := by
                      have h1 := LEx.hMaxW; have h2 := LC.hMaxW
                      dsimp only [dEx]
                      simp only [analyzeStep, hgetEx, getStats_eq hsEx, getStats_eq hsC, dedMaxWidth, hf, vrFormToTC]
                      rw [dedMaxWidth_natDedCast]; omega
                    hNoShad := fun hns => by
                      simp only [analyzeStep] at hns
                      rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
                      exact ⟨noShadowSeq_of_cover_store inv hAll
                          hCov (storeWit_merge (storeWit inv.hInv hgetEx) (storeWit_erase inv.hInv hgetC (pH := pH))) hFns,
                        noShadowDed_natDedCast _ LEx.deriv (LEx.hNoShad ((inv.hAllNS hAll pEx lEx hgetEx).2 sEx hsEx)),
                        LC.hNoShad ((inv.hAllNS hAll pC lC hgetC).2 sC hsC)⟩
                  }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
          | .imp _ _, hStep | .allN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf])
      | none, _, _, hStep | _, none, _, hStep | _, _, none, hStep =>
          absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetEx, hgetH, hgetC])
  | .openS pEx pH pC eigen, _, hStep =>
      match hgetEx : store.get pEx, hgetH : store.get pH, hgetC : store.get pC, hStep with
      | some lEx, some lH, some lC, hStep =>
          let ⟨sEx, ⟨hsEx⟩, LEx⟩ := lookupLine inv pEx hgetEx
          let ⟨sC, ⟨hsC⟩, LC⟩ := lookupLine inv pC hgetC
          match hf : lEx.formula, hStep with
          | .exS X body, hStep =>
              match hsub : body.substS X eigen, hStep with
              | none, hStep =>
                  absurd hStep (by simp only [ProtocolC.VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf]; split <;> simp [hsub])
              | some assumed, hStep =>
                  have hCond : lH.formula = assumed ∧
                      lEx.formula.hasFreeS eigen = false ∧
                      lC.formula.hasFreeS eigen = false ∧
                      ProtocolC.VerifiedReplay.freshAssumpsS eigen
                        (ProtocolC.VerifiedReplay.mergeAssumps lEx.assumps
                          (ProtocolC.VerifiedReplay.eraseAssump pH lC.assumps)) = true ∧
                      cl = { formula := lC.formula
                           , assumps := ProtocolC.VerifiedReplay.mergeAssumps lEx.assumps
                               (ProtocolC.VerifiedReplay.eraseAssump pH lC.assumps)
                           , isHyp := false } := by
                    simp only [ProtocolC.VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf] at hStep
                    split at hStep
                    · rw [hsub] at hStep; dsimp only at hStep
                      split at hStep
                      · rename_i hc
                        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
                        simp only [Option.some.injEq] at hStep
                        exact ⟨hc.1.1.1, by rw [hf]; exact hc.1.1.2, hc.1.2, hc.2, hStep.symm⟩
                      · cases hStep
                    · cases hStep
                  have hS := vrFormToTC_substS hsub
                  have hCov : ∀ g ∈ LEx.Γ ++ LC.Γ.filter (· != substSetForm X eigen (vrFormToTC body)),
                      ∃ p ∈ ProtocolC.VerifiedReplay.mergeAssumps lEx.assumps
                        (ProtocolC.VerifiedReplay.eraseAssump pH lC.assumps), vrFormToTC p.2 = g := by
                    intro g hg
                    have hWEx := storeWit inv.hInv hgetEx
                    have hWC := storeWit_erase inv.hInv hgetC (pH := pH)
                    rcases List.mem_append.mp hg with h1 | h2
                    · exact hCover_merge_left hWEx hWC (LEx.hCover g h1)
                    · rcases List.mem_filter.mp h2 with ⟨hgm, hne⟩
                      have hne' : g ≠ vrFormToTC lH.formula := by
                        rw [hCond.1, hS.2]; exact bne_iff_ne.mp hne
                      exact hCover_merge_right hWEx hWC
                        (hCover_erase hgetH (storeWit inv.hInv hgetC) (LC.hCover g hgm) hne')
                  have hCw : seqWidth (negCtx (LEx.Γ ++ LC.Γ.filter (· != substSetForm X eigen (vrFormToTC body)))) ≤
                      sEx.ctxWidth + sC.ctxWidth := by
                    have ha := seqWidth_append_le (negCtx LEx.Γ) (negCtx (LC.Γ.filter (· != substSetForm X eigen (vrFormToTC body))))
                    have hfl := seqWidth_filter_le LC.Γ (· != substSetForm X eigen (vrFormToTC body))
                    have h1 := LEx.hCtxW; have h2 := LC.hCtxW
                    rw [show negCtx (LEx.Γ ++ LC.Γ.filter (· != substSetForm X eigen (vrFormToTC body))) =
                        negCtx LEx.Γ ++ negCtx (LC.Γ.filter (· != substSetForm X eigen (vrFormToTC body))) from List.map_append ..]; omega
                  have hExF : eigen ∉ freeSetVars (.exSet X (vrFormToTC body)) := by
                    have h := (vrFormToTC_hasFreeS_false lEx.formula eigen).mp hCond.2.1
                    rw [hf] at h; exact h
                  let dEx := natDedCast (show vrFormToTC lEx.formula = .exSet X (vrFormToTC body) from by rw [hf]; rfl) LEx.deriv
                  hCond.2.2.2.2 ▸ {
                    Γ := LEx.Γ ++ LC.Γ.filter (· != substSetForm X eigen (vrFormToTC body))
                    hCover := hCov
                    deriv := NatDed.openSet eigen hS.1 hExF
                      ((vrFormToTC_hasFreeS_false lC.formula eigen).mp hCond.2.2.1)
                      (hCover_freshS hCond.2.2.2.1 hCov) dEx LC.deriv
                    hArith := ⟨isArithInd_natDedCast _ _ LEx.hArith, LC.hArith⟩
                    hNodes := by dsimp only [dEx]; simp only [analyzeStep, getStats_eq hsEx, getStats_eq hsC, dedNodes]; rw [dedNodes_natDedCast, LEx.hNodes, LC.hNodes]
                    hCtxW := by simp only [analyzeStep, getStats_eq hsEx, getStats_eq hsC]; exact hCw
                    hMaxW := by
                      have h1 := LEx.hMaxW; have h2 := LC.hMaxW
                      dsimp only [dEx]
                      simp only [analyzeStep, hgetEx, getStats_eq hsEx, getStats_eq hsC, dedMaxWidth, hf, vrFormToTC]
                      rw [dedMaxWidth_natDedCast]; omega
                    hNoShad := fun hns => by
                      simp only [analyzeStep] at hns
                      rcases noShadow_from_step hns with ⟨hAll, hFns, _⟩
                      exact ⟨noShadowSeq_of_cover_store inv hAll
                          hCov (storeWit_merge (storeWit inv.hInv hgetEx) (storeWit_erase inv.hInv hgetC (pH := pH))) hFns,
                        noShadowDed_natDedCast _ LEx.deriv (LEx.hNoShad ((inv.hAllNS hAll pEx lEx hgetEx).2 sEx hsEx)),
                        LC.hNoShad ((inv.hAllNS hAll pC lC hgetC).2 sC hsC)⟩
                  }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
          | .imp _ _, hStep | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep =>
              absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf])
      | none, _, _, hStep | _, none, _, hStep | _, _, none, hStep =>
          absurd hStep (by simp [ProtocolC.VerifiedReplay.checkStep, hgetEx, hgetH, hgetC])

private theorem analyzeStep_noShadow_eq
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (s : ProtocolC.VerifiedReplay.DedStep)
    (cl : ProtocolC.VerifiedReplay.CheckedLine) (allNS : Bool) :
    (analyzeStep store stats s cl allNS).noShadow =
      (allNS && lineFormNoShadow cl.formula && stepExtraNoShadow s) := by
  cases s <;> rfl

private def analyzedStore_insert
    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}
    {stats : ProtocolC.VerifiedReplay.PTree LineStats} {idx : Nat} {allNS : Bool}
    {step : ProtocolC.VerifiedReplay.DedStep} {cl : ProtocolC.VerifiedReplay.CheckedLine}
    (inv : AnalyzedStore store stats idx allNS) (hIdx : idx < ProtocolC.VerifiedReplay.PTree.maxCap)
    (hStep : ProtocolC.VerifiedReplay.checkStep store idx step = some cl)
    (Lcl : AnalyzedLine cl (analyzeStep store stats step cl allNS)) :
    let st := analyzeStep store stats step cl allNS
    AnalyzedStore (store.set idx cl) (stats.set idx st) (idx + 1) st.noShadow where
  hInv := ProtocolC.VerifiedReplay.StoreInv_insert inv.hInv hIdx hStep
  hGetSt := fun i l hget =>
    if hi : i = idx then
      ⟨analyzeStep store stats step cl allNS, by
        rw [hi, ProtocolC.VerifiedReplay.PTree.get_set_eq stats hIdx]⟩
    else by
      rw [ProtocolC.VerifiedReplay.PTree.get_set_ne store hIdx (Ne.symm hi) cl] at hget
      rcases inv.hGetSt i l hget with ⟨st', hst'⟩
      exact ⟨st', by rw [ProtocolC.VerifiedReplay.PTree.get_set_ne stats hIdx (Ne.symm hi)]; exact hst'⟩
  hAllNS := fun hns i l hget => by
    rw [analyzeStep_noShadow_eq] at hns
    rcases noShadow_from_step hns with ⟨hAll, hFns, hEx⟩
    by_cases hi : i = idx
    · subst hi
      rw [ProtocolC.VerifiedReplay.PTree.get_set_eq store hIdx cl] at hget
      injection hget with hEq; subst hEq
      refine ⟨hFns, fun st' hst' => ?_⟩
      rw [ProtocolC.VerifiedReplay.PTree.get_set_eq stats hIdx] at hst'
      injection hst' with hEq'; subst hEq'
      rw [analyzeStep_noShadow_eq]; simp [hAll, hFns, hEx]
    · rw [ProtocolC.VerifiedReplay.PTree.get_set_ne store hIdx (Ne.symm hi) cl] at hget
      rcases inv.hAllNS hAll i l hget with ⟨h1, h2⟩
      refine ⟨h1, fun st' hst' => ?_⟩
      rw [ProtocolC.VerifiedReplay.PTree.get_set_ne stats hIdx (Ne.symm hi)] at hst'
      exact h2 st' hst'
  hLine := fun i l st' hget hst' =>
    if hi : i = idx then
      have hEqL : l = cl := by
        rw [hi, ProtocolC.VerifiedReplay.PTree.get_set_eq store hIdx cl] at hget
        exact Option.some.inj hget.symm
      have hEqS : st' = analyzeStep store stats step cl allNS := by
        rw [hi, ProtocolC.VerifiedReplay.PTree.get_set_eq stats hIdx] at hst'
        exact Option.some.inj hst'.symm
      hEqL ▸ hEqS ▸ Lcl
    else
      have hget' : store.get i = some l := by
        rwa [ProtocolC.VerifiedReplay.PTree.get_set_ne store hIdx (Ne.symm hi) cl] at hget
      have hst'' : stats.get i = some st' := by
        rwa [ProtocolC.VerifiedReplay.PTree.get_set_ne stats hIdx (Ne.symm hi)] at hst'
      inv.hLine i l st' hget' hst''

private def analyzedStore_empty :
    AnalyzedStore (.empty : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
                  (.empty : ProtocolC.VerifiedReplay.PTree LineStats) 0 true where
  hInv := ProtocolC.VerifiedReplay.StoreInv_empty
  hGetSt := fun i _ hget => absurd hget (by rw [ProtocolC.VerifiedReplay.PTree.get_empty]; simp)
  hAllNS := fun _ i _ hget => absurd hget (by rw [ProtocolC.VerifiedReplay.PTree.get_empty]; simp)
  hLine := fun i _ _ hget _ => absurd hget (by rw [ProtocolC.VerifiedReplay.PTree.get_empty]; simp)

private def analyzeDedAux_to_AnalyzedLine
    (steps : List ProtocolC.VerifiedReplay.DedStep)
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (idx : Nat) (allNS : Bool)
    (inv : AnalyzedStore store stats idx allNS)
    {cl : ProtocolC.VerifiedReplay.CheckedLine} {st : LineStats}
    (hRun : analyzeDedAux store stats idx allNS steps = some (cl, st)) :
    AnalyzedLine cl st :=
  match steps, hRun with
  | [], hRun => absurd hRun (by simp [analyzeDedAux])
  | [s], hRun =>
      if hCond : idx < ProtocolC.VerifiedReplay.PTree.maxCap ∧ stepArithInd s = true then
        match hStep : ProtocolC.VerifiedReplay.checkStep store idx s, hRun with
        | none, hRun =>
            absurd hRun (by simp [analyzeDedAux, hCond.1, hCond.2, hStep])
        | some cl0, hRun =>
            have hEq : cl = cl0 ∧ st = analyzeStep store stats s cl0 allNS := by
              simp only [analyzeDedAux, hCond.1, hCond.2, Bool.and_self, decide_true, ↓reduceIte,
                         hStep, Option.some.injEq, Prod.mk.injEq] at hRun
              exact ⟨hRun.1.symm, hRun.2.symm⟩
            hEq.1 ▸ hEq.2 ▸ checkStep_to_AnalyzedLine inv s hCond.2 hStep
      else
        absurd hRun (by
          have hf : (decide (idx < ProtocolC.VerifiedReplay.PTree.maxCap) && stepArithInd s) = false := by
            cases h1 : decide (idx < ProtocolC.VerifiedReplay.PTree.maxCap) <;>
            cases h2 : stepArithInd s <;> simp_all <;> omega
          simp [analyzeDedAux, hf])
  | s :: s2 :: rest, hRun =>
      if hCond : idx < ProtocolC.VerifiedReplay.PTree.maxCap ∧ stepArithInd s = true then
        match hStep : ProtocolC.VerifiedReplay.checkStep store idx s, hRun with
        | none, hRun =>
            absurd hRun (by simp [analyzeDedAux, hCond.1, hCond.2, hStep])
        | some cl0, hRun =>
            let L0 := checkStep_to_AnalyzedLine inv s hCond.2 hStep
            let st0 := analyzeStep store stats s cl0 allNS
            have hRun' : analyzeDedAux (store.set idx cl0) (stats.set idx st0) (idx + 1) st0.noShadow (s2 :: rest) =
                some (cl, st) := by
              simpa [analyzeDedAux, hCond.1, hCond.2, hStep, st0] using hRun
            analyzeDedAux_to_AnalyzedLine (s2 :: rest) (store.set idx cl0) (stats.set idx st0)
              (idx + 1) st0.noShadow (analyzedStore_insert inv hCond.1 hStep L0) hRun'
      else
        absurd hRun (by
          have hf : (decide (idx < ProtocolC.VerifiedReplay.PTree.maxCap) && stepArithInd s) = false := by
            cases h1 : decide (idx < ProtocolC.VerifiedReplay.PTree.maxCap) <;>
            cases h2 : stepArithInd s <;> simp_all <;> omega
          simp [analyzeDedAux, hf])

/-- Constructive compilation from an `O(N log N)` kernel-verified `analyzeDed dag = some (f, st)`
    into a genuine closed `TargetCalculus.NatDed [] (vrFormToTC f)` with certified exact unshared
    `dedNodes`, `dedMaxWidth`, `isArithInd`, and `noShadowDed`. -/
def analyzeDed_to_NatDed
    (dag : ProtocolC.VerifiedReplay.DedDAG) (f : ProtocolC.VerifiedReplay.Formula) (st : LineStats)
    (hA : analyzeDed dag = some (f, st)) :
    Σ d : NatDed [] (vrFormToTC f),
      PLift (isArithInd d ∧ dedNodes d = st.nodes ∧ dedMaxWidth d ≤ st.maxWidth ∧
             (st.noShadow = true → noShadowDed d)) :=
  match hAux : analyzeDedAux .empty .empty 0 true dag, hA with
  | none, hA => absurd hA (by simp [analyzeDed, hAux])
  | some (cl, st0), hA =>
      have hCond : cl.assumps = [] ∧ cl.formula = f ∧ st0 = st := by
        simp only [analyzeDed, hAux] at hA
        split at hA
        · rename_i hemp
          simp only [Option.some.injEq, Prod.mk.injEq] at hA
          cases ha : cl.assumps with
          | nil => exact ⟨rfl, hA.1, hA.2⟩
          | cons _ _ => rw [ha] at hemp; cases hemp
        · cases hA
      let L := analyzeDedAux_to_AnalyzedLine dag .empty .empty 0 true analyzedStore_empty hAux
      have hΓnil : L.Γ = [] := by
        cases hG : L.Γ with
        | nil => rfl
        | cons g gs =>
            have ⟨p, hp, _⟩ := L.hCover g (by rw [hG]; exact List.mem_cons_self ..)
            rw [hCond.1] at hp; cases hp
      let d0 : NatDed [] (vrFormToTC f) :=
        natDedCast (congrArg vrFormToTC hCond.2.1) (natDedCastCtx hΓnil L.deriv)
      ⟨d0, ⟨⟨isArithInd_natDedCast _ _ (isArithInd_natDedCastCtx _ _ L.hArith),
             by simp [d0, dedNodes_natDedCast, dedNodes_natDedCastCtx, L.hNodes, hCond.2.2],
             by simp [d0, dedMaxWidth_natDedCast, dedMaxWidth_natDedCastCtx, ← hCond.2.2]; exact L.hMaxW,
             fun hns => noShadowDed_natDedCast _ _ (noShadowDed_natDedCastCtx _ _
               (L.hNoShad (hCond.2.2.symm ▸ hns)))⟩⟩⟩

/-- **Fast `O(N log N)` Certified Shard Compilation (with `checkDomain` + exact concrete `N` bound)**:
    Compiles ANY `analyzeDed dag = some (f, st)` with `st.noShadow = true` directly into a literal
    typed `TargetCalculus.RWProof [nnf (vrFormToTC f) .pos]` with `checkDomain p`,
    exact unshared `rwLen p ≤ st.nodes * localStepCap st.maxWidth`, and `rwLen p ≤ bound`. -/
def compileAnalyzedDed_certified
    (dag : ProtocolC.VerifiedReplay.DedDAG) (f : ProtocolC.VerifiedReplay.Formula) (st : LineStats)
    (hA : analyzeDed dag = some (f, st))
    (hNS : st.noShadow = true) :
    { p : RWProof [nnf (vrFormToTC f) .pos] //
        checkDomain p ∧ rwLen p ≤ st.nodes * localStepCap st.maxWidth } :=
  let ⟨d, ⟨hAr, hNd, hMw, hNsd⟩⟩ := analyzeDed_to_NatDed dag f st hA
  let p := compileNatDedToRW_closed d hAr
  ⟨p,
   compileNatDedToRW_preserves_domain d hAr (hNsd hNS),
   Nat.le_trans (compileNatDedToRW_rwLen_le d hAr)
     (by rw [hNd]; exact Nat.mul_le_mul_left st.nodes (localStepCap_mono hMw))⟩

/-- **Fast `O(N log N)` Certified Shard Compilation into `≤ tower 1000` (via `ReceiptComposition.certified_rwProof_below_tower_1000`)**:
    Certifies `checkDomain p`, exact numerical bound `rwLen p ≤ st.nodes * localStepCap st.maxWidth`,
    `rwLen p < tower 5`, AND `rwLen p ≤ tower 1000` (coupled through `oneSidedBound`)! -/
def compileAnalyzedDed_certified_below_tower_1000
    (dag : ProtocolC.VerifiedReplay.DedDAG) (f : ProtocolC.VerifiedReplay.Formula) (st : LineStats)
    (hA : analyzeDed dag = some (f, st))
    (hNS : st.noShadow = true)
    {s w : Nat}
    (hS : st.nodes < 2 ^ s) (hW : st.maxWidth + 64 < 2 ^ w)
    (hExp : 8 + 3 * s + 4 * max (20 + 4 * w) (9 + 4 + w) ≤ 65536) :
    { p : RWProof [nnf (vrFormToTC f) .pos] //
        checkDomain p ∧
        rwLen p ≤ st.nodes * localStepCap st.maxWidth ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=
  let ⟨d, ⟨hAr, hNd, hMw, hNsd⟩⟩ := analyzeDed_to_NatDed dag f st hA
  let p := compileNatDedToRW_closed d hAr
  have hCap : rwLen p ≤ st.nodes * localStepCap st.maxWidth :=
    Nat.le_trans (compileNatDedToRW_rwLen_le d hAr)
      (by rw [hNd]; exact Nat.mul_le_mul_left st.nodes (localStepCap_mono hMw))
  have h1 : 1 ≤ st.nodes := hNd ▸ dedNodes_pos d
  have hOS : rwLen p ≤ ProtocolC.ReceiptComposition.oneSidedBound st.nodes 0 st.maxWidth :=
    Nat.le_trans hCap (mul_localStepCap_le_oneSidedBound st.nodes 0 st.maxWidth)
  have hLt := ProtocolC.ReceiptComposition.oneSidedBound_lt_pow2 h1 hS (by decide : 0 + 14 < 2 ^ 4) hW
  have hT5 : rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 :=
    le_tower_5_of_le_pow2 (Nat.le_trans hOS (Nat.le_of_lt hLt)) hExp
  have hT1000 : rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 :=
    ProtocolC.ReceiptComposition.certified_rwProof_below_tower_1000 rwLen p hOS
      h1 hS (by decide : 0 + 14 < 2 ^ 4) hW hExp
  ⟨p, compileNatDedToRW_preserves_domain d hAr (hNsd hNS), hCap, hT5, hT1000⟩

/-- **Unconditional (no-shadowing-optional) Certified Shard Compilation**:
    Even for shards whose AST contains harmless binder shadowing (e.g., `P3-1c` double `v52`),
    constructively emits a genuine typed `TargetCalculus.RWProof [nnf (vrFormToTC f) .pos]`
    with standard-model soundness and exact unshared `rwLen p ≤ st.nodes * localStepCap st.maxWidth ≤ tower 1000`. -/
def compileAnalyzedDed_rwProof_below_tower_1000
    (dag : ProtocolC.VerifiedReplay.DedDAG) (f : ProtocolC.VerifiedReplay.Formula) (st : LineStats)
    (hA : analyzeDed dag = some (f, st))
    {s w : Nat}
    (hS : st.nodes < 2 ^ s) (hW : st.maxWidth + 64 < 2 ^ w)
    (hExp : 8 + 3 * s + 4 * max (20 + 4 * w) (9 + 4 + w) ≤ 65536) :
    { p : RWProof [nnf (vrFormToTC f) .pos] //
        (∀ env, holds env (vrFormToTC f)) ∧
        rwLen p ≤ st.nodes * localStepCap st.maxWidth ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=
  let ⟨d, ⟨hAr, hNd, hMw, _⟩⟩ := analyzeDed_to_NatDed dag f st hA
  let p := compileNatDedToRW_closed d hAr
  have hCap : rwLen p ≤ st.nodes * localStepCap st.maxWidth :=
    Nat.le_trans (compileNatDedToRW_rwLen_le d hAr)
      (by rw [hNd]; exact Nat.mul_le_mul_left st.nodes (localStepCap_mono hMw))
  have h1 : 1 ≤ st.nodes := hNd ▸ dedNodes_pos d
  have hOS : rwLen p ≤ ProtocolC.ReceiptComposition.oneSidedBound st.nodes 0 st.maxWidth :=
    Nat.le_trans hCap (mul_localStepCap_le_oneSidedBound st.nodes 0 st.maxWidth)
  have hLt := ProtocolC.ReceiptComposition.oneSidedBound_lt_pow2 h1 hS (by decide : 0 + 14 < 2 ^ 4) hW
  have hT5 : rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 :=
    le_tower_5_of_le_pow2 (Nat.le_trans hOS (Nat.le_of_lt hLt)) hExp
  have hT1000 : rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 :=
    ProtocolC.ReceiptComposition.certified_rwProof_below_tower_1000 rwLen p hOS
      h1 hS (by decide : 0 + 14 < 2 ^ 4) hW hExp
  ⟨p, rwProof_sound p, hCap, hT5, hT1000⟩

/-! ## Section 3. Certified `CutDAG` Composition into a Single Literal `TargetCalculus.RWProof` -/

/-- Exact unary-aware cut-splice overhead for eliminating a single Modus Ponens cut `a → b` + `a`. -/
def cutMPOverhead (a b : Form) : Nat :=
  32 * (nnfLen (nnf a .pos) + nnfLen (nnf b .pos) + 4) ^ 2

private theorem nnfLen_dual_le_local (f : NNFForm) : nnfLen (dualNNF f) ≤ 2 * nnfLen f := by
  induction f with
  | eq t1 t2 | neq t1 t2 | mem t1 _ | nmem t1 _ =>
      have := termLen_pos t1; simp [dualNNF, nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, nnfLen]; omega

/-- Constructive closed Modus Ponens / Cut combinator directly on typed `TargetCalculus.RWProof`s:
    splices `pImp : RWProof [nnf (.imp a b) .pos]` and `pPrem : RWProof [nnf a .pos]`
    into a single closed `RWProof [nnf b .pos]`. -/
def rwCutMP {a b : Form}
    (pImp : RWProof [nnf (.imp a b) .pos]) (pPrem : RWProof [nnf a .pos]) :
    RWProof [nnf b .pos] :=
  let A := nnf a .pos
  let B := nnf b .pos
  let pPrem' : RWProof [A, B] :=
    rwWeaken (fun g hg => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢; exact Or.inl hg) pPrem
  let pIdB : RWProof [dualNNF B, B] := rwIdentity B
  let pAnd : RWProof [.and A (dualNNF B), B] := RWProof.and [B] A (dualNNF B) pPrem' pIdB
  let pNeg : RWProof [dualNNF (.or (nnf a .neg) B), B] :=
    rwWeaken (fun g hg => by
      have hEq : dualNNF (.or (nnf a .neg) B) = .and A (dualNNF B) := by
        simp only [dualNNF, A, show nnf a .neg = dualNNF (nnf a .pos) from (dualNNF_nnf a .pos).symm,
                   dualNNF_involutive]
      rw [hEq]; exact hg) pAnd
  let pImp' : RWProof [.or (nnf a .neg) B, B] :=
    rwWeaken (fun g hg => by simp only [nnf, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢; exact Or.inl hg) pImp
  RWProof.cut [B] (.or (nnf a .neg) B) pImp' pNeg

private theorem checkDomain_root_noShadow {Γ : List NNFForm} (p : RWProof Γ) (h : checkDomain p) :
    noShadowSeq Γ := by
  cases p <;> first | exact h | exact h.1

theorem rwCutMP_checkDomain {a b : Form}
    (pImp : RWProof [nnf (.imp a b) .pos]) (pPrem : RWProof [nnf a .pos])
    (hImp : checkDomain pImp) (hPrem : checkDomain pPrem) :
    checkDomain (rwCutMP pImp pPrem) := by
  have hImpSeq : noShadowSeq [nnf (.imp a b) .pos] := checkDomain_root_noShadow pImp hImp
  have hImpF : noShadowingNNF [] [] (.or (nnf a .neg) (nnf b .pos)) = true :=
    hImpSeq _ (List.mem_singleton.mpr rfl)
  simp only [noShadowingNNF, Bool.and_eq_true] at hImpF
  have hA : noShadowingNNF [] [] (nnf a .pos) = true := by
    rw [← noShadowingNNF_neg_eq_pos]; exact hImpF.1
  have hB : noShadowingNNF [] [] (nnf b .pos) = true := hImpF.2
  have hdB : noShadowingNNF [] [] (dualNNF (nnf b .pos)) = true := by
    rw [noShadowingNNF_dual_local]; exact hB
  have hOr : noShadowingNNF [] [] (.or (nnf a .neg) (nnf b .pos)) = true := by
    simp [noShadowingNNF, hImpF.1, hB]
  have hdOr : noShadowingNNF [] [] (dualNNF (.or (nnf a .neg) (nnf b .pos))) = true := by
    rw [noShadowingNNF_dual_local]; exact hOr
  have hAnd : noShadowingNNF [] [] (.and (nnf a .pos) (dualNNF (nnf b .pos))) = true := by
    simp [noShadowingNNF, hA, hdB]
  have hSeqB : noShadowSeq [nnf b .pos] := fun q hq => by
    simp only [List.mem_singleton] at hq; subst hq; exact hB
  have hCons : ∀ {x Δ}, noShadowingNNF [] [] x = true → noShadowSeq Δ → noShadowSeq (x :: Δ) :=
    fun hx hΔ q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hm; exact hx; exact hΔ q hm
  unfold rwCutMP rwWeaken
  exact ⟨hSeqB, ⟨hCons hOr hSeqB, hImp⟩, hCons hdOr hSeqB, hCons hAnd hSeqB,
    ⟨hCons hA hSeqB, hPrem⟩, rwIdentity_checkDomain (nnf b .pos) hB⟩

theorem rwCutMP_rwLen_le {a b : Form}
    (pImp : RWProof [nnf (.imp a b) .pos]) (pPrem : RWProof [nnf a .pos]) :
    rwLen (rwCutMP pImp pPrem) ≤ rwLen pImp + rwLen pPrem + cutMPOverhead a b := by
  have hid := rwIdentity_rwLen_le (nnf b .pos)
  have hdA : nnfLen (nnf a .neg) ≤ 2 * nnfLen (nnf a .pos) := by
    rw [show nnf a .neg = dualNNF (nnf a .pos) from (dualNNF_nnf a .pos).symm]
    exact nnfLen_dual_le_local _
  have hdB := nnfLen_dual_le_local (nnf b .pos)
  have hSq1 : (nnfLen (nnf b .pos) + 2) ^ 2 ≤ (nnfLen (nnf a .pos) + nnfLen (nnf b .pos) + 4) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_of_le (by omega) (by omega)
  have hLin : 4 * (nnfLen (nnf a .pos) + nnfLen (nnf b .pos) + 4) ≤
      (nnfLen (nnf a .pos) + nnfLen (nnf b .pos) + 4) ^ 2 := by
    rw [Nat.pow_two]; exact mul_le_mul_of_le (by omega) (Nat.le_refl _)
  unfold rwCutMP cutMPOverhead; dsimp only
  simp only [rwLen, rwWeaken_rwLen, seqWidth, groupWidth_eq, List.map, List.length, listSum, nnfLen, dualNNF]
  have hs1 : "Cut".length = 3 := rfl
  have hs2 : "And".length = 3 := rfl
  omega

/-- Right-nested implication chain in `TargetCalculus.Form` matching `VerifiedReplay.impChain`. -/
def impChainForm : List Form → Form → Form
  | [], target => target
  | a :: as, target => .imp a (impChainForm as target)

theorem vrFormToTC_impChain (ps : List ProtocolC.VerifiedReplay.Formula)
    (target : ProtocolC.VerifiedReplay.Formula) :
    vrFormToTC (ProtocolC.VerifiedReplay.impChain ps target) =
      impChainForm (ps.map vrFormToTC) (vrFormToTC target) := by
  induction ps with
  | nil => rfl
  | cons a as ih => simp [ProtocolC.VerifiedReplay.impChain, vrFormToTC, impChainForm, ih]

/-- Additive cut-chain overhead for splicing a list of closed premises against `impChainForm`. -/
def cutChainOverhead : List Form → Form → Nat
  | [], _ => 0
  | a :: as, target => cutMPOverhead a (impChainForm as target) + cutChainOverhead as target

/-- **Certified Multi-Premise Cut-Chain Compiler (`compileCutChainToRW`)**:
    Folds `rwCutMP` over any finite list of closed typed premise proofs and a consumer proof
    of `impChainForm (prems.map Sigma.fst) target`, emitting a single closed
    `TargetCalculus.RWProof [nnf target .pos]`. -/
def compileCutChainToRW :
    (prems : List (Σ a : Form, RWProof [nnf a .pos])) →
    {target : Form} →
    RWProof [nnf (impChainForm (prems.map Sigma.fst) target) .pos] →
    RWProof [nnf target .pos]
  | [], _, pCons => pCons
  | ⟨_, pA⟩ :: rest, _, pCons =>
      compileCutChainToRW rest (rwCutMP pCons pA)

theorem compileCutChainToRW_checkDomain :
    (prems : List (Σ a : Form, RWProof [nnf a .pos])) →
    {target : Form} →
    (pCons : RWProof [nnf (impChainForm (prems.map Sigma.fst) target) .pos]) →
    (∀ pr ∈ prems, checkDomain pr.2) →
    checkDomain pCons →
    checkDomain (compileCutChainToRW prems pCons)
  | [], _, _, _, hC => hC
  | ⟨_, pA⟩ :: rest, _, pCons, hPs, hC =>
      compileCutChainToRW_checkDomain rest (rwCutMP pCons pA)
        (fun pr hpr => hPs pr (List.mem_cons_of_mem _ hpr))
        (rwCutMP_checkDomain pCons pA hC (hPs _ (List.mem_cons_self ..)))

theorem compileCutChainToRW_rwLen_le :
    (prems : List (Σ a : Form, RWProof [nnf a .pos])) →
    {target : Form} →
    (pCons : RWProof [nnf (impChainForm (prems.map Sigma.fst) target) .pos]) →
    rwLen (compileCutChainToRW prems pCons) ≤
      rwLen pCons + (prems.map (fun pr => rwLen pr.2)).sum +
        cutChainOverhead (prems.map Sigma.fst) target
  | [], _, _ => by simp only [compileCutChainToRW, List.map_nil, List.sum_nil, cutChainOverhead, Nat.add_zero]; exact Nat.le_refl _
  | ⟨a, pA⟩ :: rest, target, pCons => by
      simp only [compileCutChainToRW, List.map_cons, List.sum_cons, cutChainOverhead]
      have h1 := compileCutChainToRW_rwLen_le rest (rwCutMP pCons pA)
      have h2 := rwCutMP_rwLen_le pCons pA
      have h3 := Nat.add_le_add_right
        (Nat.add_le_add_right h2 (rest.map (fun pr => rwLen pr.2)).sum)
        (cutChainOverhead (rest.map Sigma.fst) target)
      have h4 := Nat.le_trans h1 h3
      have h5 : rwLen pCons + rwLen pA + cutMPOverhead a (impChainForm (rest.map Sigma.fst) target) +
          (rest.map (fun pr => rwLen pr.2)).sum + cutChainOverhead (rest.map Sigma.fst) target =
          rwLen pCons + (rwLen pA + (rest.map (fun pr => rwLen pr.2)).sum) +
          (cutMPOverhead a (impChainForm (rest.map Sigma.fst) target) +
           cutChainOverhead (rest.map Sigma.fst) target) := by omega
      exact h5 ▸ h4

/-- Exact `O(N)` verified analyzer for an acyclic `VerifiedReplay.CutDAG`:
    computes the exact cumulative unshared `TargetCalculus.rwLen` upper bound across all nodes
    (charging every cut node's unshared `nodes * localStepCap maxWidth` plus `cutChainOverhead`,
    enforcing strict acyclicity, exact syntactic cut-formula equality, arithmetic induction,
    and `noShadow = true` at every node). -/
private def lookupCutPrems
    (store : ProtocolC.VerifiedReplay.PTree (ProtocolC.VerifiedReplay.Formula × Nat)) (idx : Nat) :
    List Nat → Option (List (ProtocolC.VerifiedReplay.Formula × Nat))
  | [] => some []
  | j :: js =>
      if j < idx then
        match store.get j, lookupCutPrems store idx js with
        | some entry, some rest => some (entry :: rest)
        | _, _ => none
      else none

def analyzeCutDAGAux
    (store : ProtocolC.VerifiedReplay.PTree (ProtocolC.VerifiedReplay.Formula × Nat))
    (idx : Nat) :
    ProtocolC.VerifiedReplay.CutDAG → Option (ProtocolC.VerifiedReplay.Formula × Nat)
  | [] => none
  | [node] =>
      if idx < ProtocolC.VerifiedReplay.PTree.maxCap then
        match lookupCutPrems store idx node.premises, analyzeDed node.dag with
        | some prems, some (f, st) =>
            if st.noShadow &&
               (f == ProtocolC.VerifiedReplay.impChain (prems.map Prod.fst) node.target) then
              let nodeCap := st.nodes * localStepCap st.maxWidth +
                (prems.map Prod.snd).sum +
                cutChainOverhead (prems.map (fun pr => vrFormToTC pr.1)) (vrFormToTC node.target)
              some (node.target, nodeCap)
            else none
        | _, _ => none
      else none
  | node :: rest =>
      if idx < ProtocolC.VerifiedReplay.PTree.maxCap then
        match lookupCutPrems store idx node.premises, analyzeDed node.dag with
        | some prems, some (f, st) =>
            if st.noShadow &&
               (f == ProtocolC.VerifiedReplay.impChain (prems.map Prod.fst) node.target) then
              let nodeCap := st.nodes * localStepCap st.maxWidth +
                (prems.map Prod.snd).sum +
                cutChainOverhead (prems.map (fun pr => vrFormToTC pr.1)) (vrFormToTC node.target)
              analyzeCutDAGAux (store.set idx (node.target, nodeCap)) (idx + 1) rest
            else none
        | _, _ => none
      else none

def analyzeCutDAG (dag : ProtocolC.VerifiedReplay.CutDAG) :
    Option (ProtocolC.VerifiedReplay.Formula × Nat) :=
  analyzeCutDAGAux .empty 0 dag

private abbrev CutRWEntry (f : ProtocolC.VerifiedReplay.Formula) (cap : Nat) :=
  { p : RWProof [nnf (vrFormToTC f) .pos] // checkDomain p ∧ rwLen p ≤ cap }

private def lookupCutPrems_compile
    {store : ProtocolC.VerifiedReplay.PTree (ProtocolC.VerifiedReplay.Formula × Nat)} {idx : Nat}
    (hStore : ∀ i f c, store.get i = some (f, c) → CutRWEntry f c)
    (js : List Nat) {prems : List (ProtocolC.VerifiedReplay.Formula × Nat)}
    (hL : lookupCutPrems store idx js = some prems) :
    { ps : List (Σ a : Form, RWProof [nnf a .pos]) //
        ps.map Sigma.fst = prems.map (fun pr => vrFormToTC pr.1) ∧
        (∀ pr ∈ ps, checkDomain pr.2) ∧
        (ps.map (fun pr => rwLen pr.2)).sum ≤ (prems.map Prod.snd).sum } :=
  match js, hL with
  | [], hL =>
      have hp : prems = [] := by simp only [lookupCutPrems, Option.some.injEq] at hL; exact hL.symm
      hp ▸ ⟨[], rfl, (fun _ h => nomatch h), Nat.le_refl 0⟩
  | j :: rest, hL =>
      if hj : j < idx then
        match hg : store.get j, hrest : lookupCutPrems store idx rest, hL with
        | some (fj, cj), some ps', hL =>
            have hp : prems = (fj, cj) :: ps' := by
              simp only [lookupCutPrems, hj, ↓reduceIte, hg, hrest, Option.some.injEq] at hL
              exact hL.symm
            let ⟨pJ, hDomJ, hLenJ⟩ := hStore j fj cj hg
            let ⟨psR, hMapR, hDomR, hLenR⟩ := lookupCutPrems_compile hStore rest hrest
            hp ▸ ⟨⟨vrFormToTC fj, pJ⟩ :: psR,
              by simp [hMapR],
              fun pr hpr => by
                simp only [List.mem_cons] at hpr
                rcases hpr with rfl | hm; exact hDomJ; exact hDomR pr hm,
              by simp only [List.map_cons, List.sum_cons]; omega⟩
        | none, _, hL | _, none, hL =>
            absurd hL (by simp [lookupCutPrems, hj, hg, hrest])
      else
        absurd hL (by simp [lookupCutPrems, hj])

private def rwProofCast {f1 f2 : Form} (h : f1 = f2) (p : RWProof [nnf f1 .pos]) :
    RWProof [nnf f2 .pos] := h ▸ p

private theorem rwProofCast_checkDomain {f1 f2 : Form} (h : f1 = f2) (p : RWProof [nnf f1 .pos])
    (hD : checkDomain p) : checkDomain (rwProofCast h p) := by subst h; exact hD

private theorem rwProofCast_rwLen {f1 f2 : Form} (h : f1 = f2) (p : RWProof [nnf f1 .pos]) :
    rwLen (rwProofCast h p) = rwLen p := by subst h; rfl

private def compileCutNode
    {store : ProtocolC.VerifiedReplay.PTree (ProtocolC.VerifiedReplay.Formula × Nat)} {idx : Nat}
    (hStore : ∀ i f c, store.get i = some (f, c) → CutRWEntry f c)
    (node : ProtocolC.VerifiedReplay.CutNode)
    {prems : List (ProtocolC.VerifiedReplay.Formula × Nat)} {f : ProtocolC.VerifiedReplay.Formula}
    {st : LineStats}
    (hPrems : lookupCutPrems store idx node.premises = some prems)
    (hDed : analyzeDed node.dag = some (f, st))
    (hNS : st.noShadow = true)
    (hEq : f = ProtocolC.VerifiedReplay.impChain (prems.map Prod.fst) node.target) :
    CutRWEntry node.target
      (st.nodes * localStepCap st.maxWidth + (prems.map Prod.snd).sum +
        cutChainOverhead (prems.map (fun pr => vrFormToTC pr.1)) (vrFormToTC node.target)) :=
  let ⟨ps, hMap, hDomPs, hLenPs⟩ := lookupCutPrems_compile hStore node.premises hPrems
  let ⟨pNode, hDomNode, hLenNode⟩ := compileAnalyzedDed_certified node.dag f st hDed hNS
  have hFormEq : vrFormToTC f = impChainForm (ps.map Sigma.fst) (vrFormToTC node.target) := by
    rw [hEq, vrFormToTC_impChain, hMap, List.map_map]; rfl
  let pCons := rwProofCast hFormEq pNode
  let pOut := compileCutChainToRW ps pCons
  ⟨pOut,
   compileCutChainToRW_checkDomain ps pCons hDomPs (rwProofCast_checkDomain hFormEq pNode hDomNode),
   by
     dsimp only [pOut]
     have h1 := compileCutChainToRW_rwLen_le ps pCons
     rw [rwProofCast_rwLen, hMap] at h1
     omega⟩

private def analyzeCutDAGAux_compile
    (dag : ProtocolC.VerifiedReplay.CutDAG)
    (store : ProtocolC.VerifiedReplay.PTree (ProtocolC.VerifiedReplay.Formula × Nat)) (idx : Nat)
    (hStore : ∀ i f c, store.get i = some (f, c) → CutRWEntry f c)
    {target : ProtocolC.VerifiedReplay.Formula} {cap : Nat}
    (hRun : analyzeCutDAGAux store idx dag = some (target, cap)) :
    CutRWEntry target cap :=
  match dag, hRun with
  | [], hRun => absurd hRun (by simp [analyzeCutDAGAux])
  | [node], hRun =>
      if hIdx : idx < ProtocolC.VerifiedReplay.PTree.maxCap then
        match hP : lookupCutPrems store idx node.premises, hD : analyzeDed node.dag, hRun with
        | some prems, some (f, st), hRun =>
            have hCond : st.noShadow = true ∧
                f = ProtocolC.VerifiedReplay.impChain (prems.map Prod.fst) node.target ∧
                target = node.target ∧
                cap = st.nodes * localStepCap st.maxWidth + (prems.map Prod.snd).sum +
                  cutChainOverhead (prems.map (fun pr => vrFormToTC pr.1)) (vrFormToTC node.target) := by
              simp only [analyzeCutDAGAux, hIdx, ↓reduceIte, hP, hD] at hRun
              split at hRun
              · rename_i hc
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                simp only [Option.some.injEq, Prod.mk.injEq] at hRun
                exact ⟨hc.1, hc.2, hRun.1.symm, hRun.2.symm⟩
              · cases hRun
            hCond.2.2.1 ▸ hCond.2.2.2 ▸ compileCutNode hStore node hP hD hCond.1 hCond.2.1
        | none, _, hRun | _, none, hRun =>
            absurd hRun (by simp [analyzeCutDAGAux, hIdx, hP, hD])
      else
        absurd hRun (by simp [analyzeCutDAGAux, hIdx])
  | node :: n2 :: rest, hRun =>
      if hIdx : idx < ProtocolC.VerifiedReplay.PTree.maxCap then
        match hP : lookupCutPrems store idx node.premises, hD : analyzeDed node.dag, hRun with
        | some prems, some (f, st), hRun =>
            if hc : st.noShadow = true ∧
                f = ProtocolC.VerifiedReplay.impChain (prems.map Prod.fst) node.target then
              let nodeCap := st.nodes * localStepCap st.maxWidth + (prems.map Prod.snd).sum +
                cutChainOverhead (prems.map (fun pr => vrFormToTC pr.1)) (vrFormToTC node.target)
              let eNode := compileCutNode hStore node hP hD hc.1 hc.2
              have hRun' : analyzeCutDAGAux (store.set idx (node.target, nodeCap)) (idx + 1) (n2 :: rest) =
                  some (target, cap) := by
                have hcb : (st.noShadow && (f == ProtocolC.VerifiedReplay.impChain (prems.map Prod.fst) node.target)) = true := by
                  simp [hc.1, hc.2]
                simpa [analyzeCutDAGAux, hIdx, hP, hD, hcb, nodeCap] using hRun
              let hStore' : ∀ i f' c', (store.set idx (node.target, nodeCap)).get i = some (f', c') → CutRWEntry f' c' :=
                fun i f' c' hget =>
                  if hi : i = idx then
                    have hEq : f' = node.target ∧ c' = nodeCap := by
                      rw [hi, ProtocolC.VerifiedReplay.PTree.get_set_eq store hIdx] at hget
                      injection hget with h1; injection h1 with h2 h3
                      exact ⟨h2.symm, h3.symm⟩
                    hEq.1 ▸ hEq.2 ▸ eNode
                  else
                    hStore i f' c' (by rwa [ProtocolC.VerifiedReplay.PTree.get_set_ne store hIdx (Ne.symm hi)] at hget)
              analyzeCutDAGAux_compile (n2 :: rest) (store.set idx (node.target, nodeCap)) (idx + 1) hStore' hRun'
            else
              absurd hRun (by
                have hcb : (st.noShadow && (f == ProtocolC.VerifiedReplay.impChain (prems.map Prod.fst) node.target)) = false := by
                  cases h1 : st.noShadow <;> cases h2 : (f == ProtocolC.VerifiedReplay.impChain (prems.map Prod.fst) node.target)
                  · rfl
                  · rfl
                  · rfl
                  · exfalso; exact hc ⟨h1, beq_iff_eq.mp h2⟩
                simp [analyzeCutDAGAux, hIdx, hP, hD, hcb])
        | none, _, hRun | _, none, hRun =>
            absurd hRun (by simp [analyzeCutDAGAux, hIdx, hP, hD])
      else
        absurd hRun (by simp [analyzeCutDAGAux, hIdx])

/-- **Certified Multi-Node `CutDAG` → Single Closed `TargetCalculus.RWProof` Compiler**:
    Compiles an entire acyclic `VerifiedReplay.CutDAG` directly into a single literal
    `TargetCalculus.RWProof [nnf (vrFormToTC target) .pos]` with `checkDomain p`,
    exact unshared `rwLen p ≤ totalCap`, and `rwLen p ≤ tower 1000`. -/
def compileCutDAG_certified_below_tower_1000
    (dag : ProtocolC.VerifiedReplay.CutDAG) (target : ProtocolC.VerifiedReplay.Formula)
    (totalCap : Nat)
    (hA : analyzeCutDAG dag = some (target, totalCap))
    (hBound : totalCap ≤ ProtocolC.ReceiptComposition.tower 1000) :
    { p : RWProof [nnf (vrFormToTC target) .pos] //
        checkDomain p ∧ rwLen p ≤ totalCap ∧ rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=
  let ⟨p, hDom, hLen⟩ := analyzeCutDAGAux_compile dag .empty 0
    (fun i _ _ hget => absurd hget (by rw [ProtocolC.VerifiedReplay.PTree.get_empty]; simp)) hA
  ⟨p, hDom, hLen, Nat.le_trans hLen hBound⟩

/-! ## Section 4. Live Kernel Compilation of Real Embedded Repository Shards & Multi-Cut `CutDAG`

Every theorem below compiles an actual embedded closed proof artifact from
`ProtocolC.LiveShardChecks` or `ProtocolC.RealShardReplay` live inside Lean 4's kernel
(`by rfl` / `by decide`, ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms) into a
literal typed `TargetCalculus.RWProof [nnf (vrFormToTC target) .pos]` with exact concrete
unshared `rwLen` upper bounds `< tower 5 < tower 1000`.
-/

set_option maxRecDepth 32768

/-! ### Live Compiled Shard 1: `arith_comm_assoc_cert` (`72` native lines, `add_comm ∧ add_assoc`) -/

theorem arith_comm_assoc_analyzed :
    analyzeDed ProtocolC.LiveShardChecks.arith_comm_assoc_cert =
      some (ProtocolC.LiveShardChecks.arith_comm_assoc_target, ⟨83, 272, 272, true⟩) := by
  rfl

def arith_comm_assoc_certified_rw :
    { p : RWProof [nnf (vrFormToTC ProtocolC.LiveShardChecks.arith_comm_assoc_target) .pos] //
        checkDomain p ∧
        rwLen p ≤ 23228563968753664 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=
  compileAnalyzedDed_certified_below_tower_1000
    ProtocolC.LiveShardChecks.arith_comm_assoc_cert
    ProtocolC.LiveShardChecks.arith_comm_assoc_target
    ⟨83, 272, 272, true⟩
    arith_comm_assoc_analyzed rfl
    (s := 7) (w := 9) (by decide) (by decide) (by decide)

/-! ### Live Compiled Shard 2: `M1d` (`81` native lines, R2/B6 core `m1d_pow2_total_unique_cert`) -/

theorem m1d_analyzed :
    analyzeDed ProtocolC.RealShardReplay.m1d_pow2_total_unique_cert =
      some (ProtocolC.RealShardReplay.m1d_pow2_total_unique_target, ⟨83, 11356, 11356, true⟩) := by
  rfl

def m1d_certified_rw :
    { p : RWProof [nnf (vrFormToTC ProtocolC.RealShardReplay.m1d_pow2_total_unique_target) .pos] //
        checkDomain p ∧
        rwLen p ≤ 45742285607964071952384 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=
  compileAnalyzedDed_certified_below_tower_1000
    ProtocolC.RealShardReplay.m1d_pow2_total_unique_cert
    ProtocolC.RealShardReplay.m1d_pow2_total_unique_target
    ⟨83, 11356, 11356, true⟩
    m1d_analyzed rfl
    (s := 7) (w := 14) (by decide) (by decide) (by decide)

/-! ### Live Compiled Shard 3: `P10-1` (`310` native lines, E11 core `p10_1_cert`) -/

theorem p10_1_analyzed :
    analyzeDed ProtocolC.LiveShardChecks.p10_1_cert =
      some (ProtocolC.LiveShardChecks.p10_1_target, ⟨1114, 9852, 78766, true⟩) := by
  rfl

def p10_1_certified_rw :
    { p : RWProof [nnf (vrFormToTC ProtocolC.LiveShardChecks.p10_1_target) .pos] //
        checkDomain p ∧
        rwLen p ≤ 1407329866431067416016453632 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=
  compileAnalyzedDed_certified_below_tower_1000
    ProtocolC.LiveShardChecks.p10_1_cert
    ProtocolC.LiveShardChecks.p10_1_target
    ⟨1114, 9852, 78766, true⟩
    p10_1_analyzed rfl
    (s := 11) (w := 17) (by decide) (by decide) (by decide)

/-! ### Live Compiled Shard 4: `P9-1` (`620` native lines, E11 core `p9_1_row_major_and_side_match_cert`) -/

theorem p9_1_analyzed :
    analyzeDed ProtocolC.RealShardReplay.p9_1_row_major_and_side_match_cert =
      some (ProtocolC.RealShardReplay.p9_1_row_major_and_side_match_target, ⟨2130, 32506, 37753, true⟩) := by
  rfl

def p9_1_certified_rw :
    { p : RWProof [nnf (vrFormToTC ProtocolC.RealShardReplay.p9_1_row_major_and_side_match_target) .pos] //
        checkDomain p ∧
        rwLen p ≤ 142268006014811794022400000 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=
  compileAnalyzedDed_certified_below_tower_1000
    ProtocolC.RealShardReplay.p9_1_row_major_and_side_match_cert
    ProtocolC.RealShardReplay.p9_1_row_major_and_side_match_target
    ⟨2130, 32506, 37753, true⟩
    p9_1_analyzed rfl
    (s := 12) (w := 16) (by decide) (by decide) (by decide)

/-! ### Live Compiled Shard 5: `P3-1c` (`169` native lines, E11 core — honest double-`v52` shadowing record)
    `P3-1c` contains nested quantification over `v52`, so `analyzeDed` honestly reports
    `noShadow = false`. It still compiles constructively into a genuine typed, sound
    `TargetCalculus.RWProof` with certified unshared `rwLen ≤ 656006162122964830060544 < tower 5 < tower 1000`,
    while its `checkDomain` predicate requires alpha-renaming the inner `v52` binder. -/

theorem p3_1c_analyzed :
    analyzeDed ProtocolC.RealShardReplay.p3_1c_finite_grid_pigeonhole_cert =
      some (ProtocolC.RealShardReplay.p3_1c_finite_grid_pigeonhole_target, ⟨178, 18281, 18281, false⟩) := by
  rfl

def p3_1c_rwProof_below_tower_1000 :
    { p : RWProof [nnf (vrFormToTC ProtocolC.RealShardReplay.p3_1c_finite_grid_pigeonhole_target) .pos] //
        (∀ env, holds env (vrFormToTC ProtocolC.RealShardReplay.p3_1c_finite_grid_pigeonhole_target)) ∧
        rwLen p ≤ 656006162122964830060544 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=
  compileAnalyzedDed_rwProof_below_tower_1000
    ProtocolC.RealShardReplay.p3_1c_finite_grid_pigeonhole_cert
    ProtocolC.RealShardReplay.p3_1c_finite_grid_pigeonhole_target
    ⟨178, 18281, 18281, false⟩
    p3_1c_analyzed
    (s := 8) (w := 15) (by decide) (by decide) (by decide)

/-! ### Live Compiled Multi-Cut `CutDAG`: `multi_cut_pa_bridge_cert` (`arith_comm_assoc` + `P10-1` → E11 span) -/

theorem multi_cut_pa_bridge_analyzed :
    analyzeCutDAG ProtocolC.LiveShardChecks.multi_cut_pa_bridge_cert =
      some (ProtocolC.LiveShardChecks.p10_1_downstream_target, 1793359391641304254090325152) := by
  rfl

def multi_cut_pa_bridge_certified_rw :
    { p : RWProof [nnf (vrFormToTC ProtocolC.LiveShardChecks.p10_1_downstream_target) .pos] //
        checkDomain p ∧
        rwLen p ≤ 1793359391641304254090325152 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧
        rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=
  let hT5 : 1793359391641304254090325152 ≤ ProtocolC.ReceiptComposition.tower 5 :=
    le_tower_5_of_le_pow2 (e := 91) (by decide) (by decide)
  let hT1000 : 1793359391641304254090325152 ≤ ProtocolC.ReceiptComposition.tower 1000 :=
    Nat.le_trans hT5 (Nat.le_of_lt tower_5_lt_tower_1000)
  let ⟨p, hDom, hLen, h1000⟩ := compileCutDAG_certified_below_tower_1000
    ProtocolC.LiveShardChecks.multi_cut_pa_bridge_cert
    ProtocolC.LiveShardChecks.p10_1_downstream_target
    1793359391641304254090325152
    multi_cut_pa_bridge_analyzed hT1000
  ⟨p, hDom, hLen, Nat.le_trans hLen hT5, h1000⟩

/-- Honest negative domain-gate check: `e11_r2_cross_cut_dag` (which consumes `P3-1c` with its
    double-`v52` binder shadowing) is strictly rejected by `analyzeCutDAG` (`= none` by `rfl`). -/
theorem e11_r2_cross_cut_rejected_for_p3_1c_shadowing :
    analyzeCutDAG ProtocolC.RealShardReplay.e11_r2_cross_cut_dag = none := by
  rfl

end ProtocolC.CertifiedShardCompilation
