/-
  Protocol C (`CP-E11-P18-20-LEAN-COMPILE`): Shared Fused `QTree` Kernel Evaluator,
  Soundness Bridges, Symbolic `conj2` Combinator & Interned AST Pool (`E11Phase18To20KernelFast`).
  Pure Lean 4 (`Init` + `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`).
-/

import ProtocolC.TargetCalculus
import ProtocolC.VerifiedReplay
import ProtocolC.NatDedToRWCompiler
import ProtocolC.ReceiptComposition
import ProtocolC.CheckDedNoShadowBridge
import ProtocolC.CertifiedShardCompilation

namespace ProtocolC.E11Phase18To20KernelFast

open ProtocolC.TargetCalculus
open ProtocolC.VerifiedReplay
open ProtocolC.NatDedToRWCompiler
open ProtocolC.ReceiptComposition
open ProtocolC.CheckDedNoShadowBridge
open ProtocolC.CertifiedShardCompilation

set_option maxRecDepth 32768

/-! ### 1. Zero-Allocation Length & Closedness Helpers -/

def vrTermLen : ProtocolC.VerifiedReplay.Term → Nat
  | .zero => 1
  | .var i => i + 2
  | .succ t => 1 + vrTermLen t
  | .add a b => 1 + vrTermLen a + vrTermLen b
  | .mul a b => 1 + vrTermLen a + vrTermLen b

theorem vrTermLen_eq (t : ProtocolC.VerifiedReplay.Term) :
    vrTermLen t = termLen (vrTermToTC t) := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | succ _ ih => simp [vrTermLen, vrTermToTC, termLen, ih]
  | add _ _ iha ihb | mul _ _ iha ihb => simp [vrTermLen, vrTermToTC, termLen, iha, ihb]

def vrAsciiLen : ProtocolC.VerifiedReplay.Formula → Nat
  | .eq a b => 1 + vrTermLen a + vrTermLen b
  | .mem a X => 1 + vrTermLen a + (X + 2)
  | .not p => 1 + vrAsciiLen p
  | .and p q => 1 + vrAsciiLen p + vrAsciiLen q
  | .or p q => 1 + vrAsciiLen p + vrAsciiLen q
  | .imp p q => 1 + vrAsciiLen p + vrAsciiLen q
  | .allN x p => 1 + (x + 2) + vrAsciiLen p
  | .exN x p => 1 + (x + 2) + vrAsciiLen p
  | .allS X p => 1 + (X + 2) + vrAsciiLen p
  | .exS X p => 1 + (X + 2) + vrAsciiLen p

theorem vrAsciiLen_eq (f : ProtocolC.VerifiedReplay.Formula) :
    vrAsciiLen f = asciiLen (vrFormToTC f) := by
  induction f with
  | eq _ _ | mem _ _ => simp [vrAsciiLen, vrFormToTC, asciiLen, vrTermLen_eq]
  | not _ ih => simp [vrAsciiLen, vrFormToTC, asciiLen, ih]
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
      simp [vrAsciiLen, vrFormToTC, asciiLen, iha, ihb]
  | allN _ _ ih | exN _ _ ih | allS _ _ ih | exS _ _ ih =>
      simp [vrAsciiLen, vrFormToTC, asciiLen, ih]

def vrNnfLen : ProtocolC.VerifiedReplay.Formula → Polarity → Nat
  | .eq a b, .pos => 1 + vrTermLen a + vrTermLen b
  | .eq a b, .neg => 2 + vrTermLen a + vrTermLen b
  | .mem a X, .pos => 1 + vrTermLen a + (X + 2)
  | .mem a X, .neg => 2 + vrTermLen a + (X + 2)
  | .not f, p => vrNnfLen f p.flip
  | .and a b, p => 1 + vrNnfLen a p + vrNnfLen b p
  | .or a b, p => 1 + vrNnfLen a p + vrNnfLen b p
  | .imp a b, p => 1 + vrNnfLen a p.flip + vrNnfLen b p
  | .allN x a, p => 1 + (x + 2) + vrNnfLen a p
  | .exN x a, p => 1 + (x + 2) + vrNnfLen a p
  | .allS X a, p => 1 + (X + 2) + vrNnfLen a p
  | .exS X a, p => 1 + (X + 2) + vrNnfLen a p

theorem vrNnfLen_eq (f : ProtocolC.VerifiedReplay.Formula) (p : Polarity) :
    vrNnfLen f p = nnfLen (nnf (vrFormToTC f) p) := by
  induction f generalizing p with
  | eq _ _ | mem _ _ => cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, vrTermLen_eq]
  | not _ ih => exact ih p.flip
  | and _ _ iha ihb | or _ _ iha ihb =>
      cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, iha, ihb]
  | imp _ _ iha ihb =>
      cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, Polarity.flip, iha, ihb]
  | allN _ _ ih | exN _ _ ih | allS _ _ ih | exS _ _ ih =>
      cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, ih]

def vrTermLenSubst (x valLen : Nat) : ProtocolC.VerifiedReplay.Term → Nat
  | .zero => 1
  | .var y => if y == x then valLen else y + 2
  | .succ t => 1 + vrTermLenSubst x valLen t
  | .add a b => 1 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b
  | .mul a b => 1 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b

theorem vrTermLenSubst_eq (x : Nat) (val : ProtocolC.TargetCalculus.Term)
    (t : ProtocolC.VerifiedReplay.Term) :
    vrTermLenSubst x (termLen val) t = termLen (substTerm x val (vrTermToTC t)) := by
  induction t with
  | zero => rfl
  | var y =>
      simp only [vrTermLenSubst, vrTermToTC, substTerm]
      by_cases h : y = x
      · subst h; simp
      · simp [h, termLen]
  | succ _ ih => simp [vrTermLenSubst, vrTermToTC, substTerm, termLen, ih]
  | add _ _ iha ihb | mul _ _ iha ihb =>
      simp [vrTermLenSubst, vrTermToTC, substTerm, termLen, iha, ihb]

def vrNnfLenSubst (x valLen : Nat) : ProtocolC.VerifiedReplay.Formula → Polarity → Nat
  | .eq a b, .pos => 1 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b
  | .eq a b, .neg => 2 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b
  | .mem a X, .pos => 1 + vrTermLenSubst x valLen a + (X + 2)
  | .mem a X, .neg => 2 + vrTermLenSubst x valLen a + (X + 2)
  | .not f, p => vrNnfLenSubst x valLen f p.flip
  | .and a b, p => 1 + vrNnfLenSubst x valLen a p + vrNnfLenSubst x valLen b p
  | .or a b, p => 1 + vrNnfLenSubst x valLen a p + vrNnfLenSubst x valLen b p
  | .imp a b, p => 1 + vrNnfLenSubst x valLen a p.flip + vrNnfLenSubst x valLen b p
  | .allN y a, p => 1 + (y + 2) + (if y == x then vrNnfLen a p else vrNnfLenSubst x valLen a p)
  | .exN y a, p => 1 + (y + 2) + (if y == x then vrNnfLen a p else vrNnfLenSubst x valLen a p)
  | .allS X a, p => 1 + (X + 2) + vrNnfLenSubst x valLen a p
  | .exS X a, p => 1 + (X + 2) + vrNnfLenSubst x valLen a p

theorem vrNnfLenSubst_eq (x : Nat) (val : ProtocolC.TargetCalculus.Term)
    (f : ProtocolC.VerifiedReplay.Formula) (p : Polarity) :
    vrNnfLenSubst x (termLen val) f p = nnfLen (substNNF x val (nnf (vrFormToTC f) p)) := by
  induction f generalizing p with
  | eq _ _ | mem _ _ =>
      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, vrTermLenSubst_eq]
  | not _ ih => exact ih p.flip
  | and _ _ iha ihb | or _ _ iha ihb =>
      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, iha, ihb]
  | imp _ _ iha ihb =>
      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, Polarity.flip, iha, ihb]
  | allN y _ ih | exN y _ ih =>
      cases p <;> (
        simp only [vrNnfLenSubst, vrFormToTC, nnf, substNNF]
        by_cases h : y = x
        · subst h; simp [vrNnfLen_eq, nnfLen]
        · simp [h, ih, nnfLen])
  | allS _ _ ih | exS _ _ ih =>
      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, ih]

theorem vrIsClosed_and {a b : ProtocolC.VerifiedReplay.Formula}
    (ha : a.isClosed = true) (hb : b.isClosed = true) :
    (ProtocolC.VerifiedReplay.Formula.and a b).isClosed = true := by
  unfold ProtocolC.VerifiedReplay.Formula.isClosed at ha hb ⊢
  simp [ProtocolC.VerifiedReplay.Formula.isClosedUnder, ha, hb]

theorem vrFormNoShadow_and {a b : ProtocolC.VerifiedReplay.Formula}
    (ha : vrFormNoShadow a = true) (hb : vrFormNoShadow b = true) :
    vrFormNoShadow (.and a b) = true := by
  unfold vrFormNoShadow at ha hb ⊢
  simp [vrFormNoShadowDirect, ha, hb]

theorem vrFormToTC_impChain_eq (ps : List ProtocolC.VerifiedReplay.Formula)
    (target : ProtocolC.VerifiedReplay.Formula) :
    impChainForm (ps.map vrFormToTC) (vrFormToTC target) =
      vrFormToTC (ProtocolC.VerifiedReplay.impChain ps target) := by
  induction ps with
  | nil => rfl
  | cons b bs ih => simp [ProtocolC.VerifiedReplay.impChain, impChainForm, vrFormToTC, ih]

theorem vrNnfLen_impChain (ps : List ProtocolC.VerifiedReplay.Formula)
    (target : ProtocolC.VerifiedReplay.Formula) :
    vrNnfLen (ProtocolC.VerifiedReplay.impChain ps target) .pos =
      (ps.map (fun f => 1 + vrNnfLen f .neg)).sum + vrNnfLen target .pos := by
  induction ps with
  | nil => simp [ProtocolC.VerifiedReplay.impChain]
  | cons a rest ih =>
      simp only [ProtocolC.VerifiedReplay.impChain, vrNnfLen, Polarity.flip,
                 List.map_cons, List.sum_cons, ih]; omega

def cutChainOverheadFromLens : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (pPos, _) :: rest, tgtPos =>
      32 * (pPos + ((rest.map (fun x => 1 + x.2)).sum + tgtPos) + 4) ^ 2 +
        cutChainOverheadFromLens rest tgtPos

theorem cutChainOverhead_eq_fromLens (ps : List ProtocolC.VerifiedReplay.Formula)
    (target : ProtocolC.VerifiedReplay.Formula) :
    cutChainOverhead (ps.map vrFormToTC) (vrFormToTC target) =
      cutChainOverheadFromLens (ps.map (fun f => (vrNnfLen f .pos, vrNnfLen f .neg))) (vrNnfLen target .pos) := by
  induction ps with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, cutChainOverhead, cutChainOverheadFromLens, ih]
      rw [vrFormToTC_impChain_eq]
      simp only [cutMPOverhead, ← vrNnfLen_eq, vrNnfLen_impChain, List.map_map]
      rfl

/-! ### 2. Fused `substN` + `vrAsciiLen` and Cached `isNumClosed` -/

def termSubstNLen (x : Nat) (t : ProtocolC.VerifiedReplay.Term) (tl : Nat) :
    ProtocolC.VerifiedReplay.Term → ProtocolC.VerifiedReplay.Term × Nat
  | .zero => (.zero, 1)
  | .var y => if y == x then (t, tl) else (.var y, y + 2)
  | .succ a => let p := termSubstNLen x t tl a; (.succ p.1, 1 + p.2)
  | .add a b => let pa := termSubstNLen x t tl a; let pb := termSubstNLen x t tl b; (.add pa.1 pb.1, 1 + pa.2 + pb.2)
  | .mul a b => let pa := termSubstNLen x t tl a; let pb := termSubstNLen x t tl b; (.mul pa.1 pb.1, 1 + pa.2 + pb.2)

theorem termSubstNLen_eq (x : Nat) (t : ProtocolC.VerifiedReplay.Term) (u : ProtocolC.VerifiedReplay.Term) :
    termSubstNLen x t (vrTermLen t) u = (u.substN x t, vrTermLen (u.substN x t)) := by
  induction u with
  | zero => rfl
  | var y =>
      simp only [termSubstNLen, ProtocolC.VerifiedReplay.Term.substN]
      split <;> rfl
  | succ a ih => simp [termSubstNLen, ProtocolC.VerifiedReplay.Term.substN, vrTermLen, ih]
  | add a b iha ihb | mul a b iha ihb =>
      simp [termSubstNLen, ProtocolC.VerifiedReplay.Term.substN, vrTermLen, iha, ihb]

def formSubstNLen (x : Nat) (t : ProtocolC.VerifiedReplay.Term) (tl : Nat) :
    ProtocolC.VerifiedReplay.Formula → Option (ProtocolC.VerifiedReplay.Formula × Nat)
  | .eq a b =>
      let pa := termSubstNLen x t tl a
      let pb := termSubstNLen x t tl b
      some (.eq pa.1 pb.1, 1 + pa.2 + pb.2)
  | .mem a X =>
      let pa := termSubstNLen x t tl a
      some (.mem pa.1 X, 1 + pa.2 + (X + 2))
  | .not p =>
      match formSubstNLen x t tl p with
      | some (p', lp) => some (.not p', 1 + lp)
      | none => none
  | .and p q =>
      match formSubstNLen x t tl p, formSubstNLen x t tl q with
      | some (p', lp), some (q', lq) => some (.and p' q', 1 + lp + lq)
      | _, _ => none
  | .or p q =>
      match formSubstNLen x t tl p, formSubstNLen x t tl q with
      | some (p', lp), some (q', lq) => some (.or p' q', 1 + lp + lq)
      | _, _ => none
  | .imp p q =>
      match formSubstNLen x t tl p, formSubstNLen x t tl q with
      | some (p', lp), some (q', lq) => some (.imp p' q', 1 + lp + lq)
      | _, _ => none
  | .allN y p =>
      if y == x || !p.hasFreeN x then some (.allN y p, 1 + (y + 2) + vrAsciiLen p)
      else if t.hasFreeN y then none
      else match formSubstNLen x t tl p with
           | some (p', lp) => some (.allN y p', 1 + (y + 2) + lp)
           | none => none
  | .exN y p =>
      if y == x || !p.hasFreeN x then some (.exN y p, 1 + (y + 2) + vrAsciiLen p)
      else if t.hasFreeN y then none
      else match formSubstNLen x t tl p with
           | some (p', lp) => some (.exN y p', 1 + (y + 2) + lp)
           | none => none
  | .allS X p =>
      match formSubstNLen x t tl p with
      | some (p', lp) => some (.allS X p', 1 + (X + 2) + lp)
      | none => none
  | .exS X p =>
      match formSubstNLen x t tl p with
      | some (p', lp) => some (.exS X p', 1 + (X + 2) + lp)
      | none => none

theorem formSubstNLen_eq (x : Nat) (t : ProtocolC.VerifiedReplay.Term)
    (f : ProtocolC.VerifiedReplay.Formula) :
    formSubstNLen x t (vrTermLen t) f = (f.substN x t).map (fun r => (r, vrAsciiLen r)) := by
  induction f with
  | eq a b => simp [formSubstNLen, ProtocolC.VerifiedReplay.Formula.substN, termSubstNLen_eq, vrAsciiLen]
  | mem a X => simp [formSubstNLen, ProtocolC.VerifiedReplay.Formula.substN, termSubstNLen_eq, vrAsciiLen]
  | not p ih =>
      simp only [formSubstNLen, ProtocolC.VerifiedReplay.Formula.substN, ih]
      cases p.substN x t <;> rfl
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
      simp only [formSubstNLen, ProtocolC.VerifiedReplay.Formula.substN, ihp, ihq]
      cases p.substN x t <;> cases q.substN x t <;> rfl
  | allN y p ih | exN y p ih =>
      simp only [formSubstNLen, ProtocolC.VerifiedReplay.Formula.substN]
      split
      · rfl
      · split
        · rfl
        · rw [ih]; cases p.substN x t <;> rfl
  | allS X p ih | exS X p ih =>
      simp only [formSubstNLen, ProtocolC.VerifiedReplay.Formula.substN, ih]
      cases p.substN x t <;> rfl

def isNumClosedTerm (bnd : List Nat) : ProtocolC.VerifiedReplay.Term → Bool
  | .zero => true
  | .var i => listMemNat i bnd
  | .succ a => isNumClosedTerm bnd a
  | .add a b => isNumClosedTerm bnd a && isNumClosedTerm bnd b
  | .mul a b => isNumClosedTerm bnd a && isNumClosedTerm bnd b

theorem isNumClosedTerm_hasFreeN_false {bnd : List Nat} {t : ProtocolC.VerifiedReplay.Term}
    (hc : isNumClosedTerm bnd t = true) {x : Nat} (hx : listMemNat x bnd = false) :
    t.hasFreeN x = false := by
  induction t with
  | zero => rfl
  | var i =>
      simp only [isNumClosedTerm] at hc
      simp only [ProtocolC.VerifiedReplay.Term.hasFreeN]
      cases heq : (i == x)
      · rfl
      · have hix : i = x := beq_iff_eq.mp heq
        subst hix; rw [hc] at hx; cases hx
  | succ a ih => exact ih hc
  | add a b iha ihb | mul a b iha ihb =>
      simp only [isNumClosedTerm, Bool.and_eq_true] at hc
      simp [ProtocolC.VerifiedReplay.Term.hasFreeN, iha hc.1, ihb hc.2]

def isNumClosedForm (bnd : List Nat) : ProtocolC.VerifiedReplay.Formula → Bool
  | .eq a b => isNumClosedTerm bnd a && isNumClosedTerm bnd b
  | .mem a _ => isNumClosedTerm bnd a
  | .not p => isNumClosedForm bnd p
  | .and p q | .or p q | .imp p q => isNumClosedForm bnd p && isNumClosedForm bnd q
  | .allN y p | .exN y p => isNumClosedForm (y :: bnd) p
  | .allS _ p | .exS _ p => isNumClosedForm bnd p

theorem isNumClosedForm_hasFreeN_false {bnd : List Nat} {f : ProtocolC.VerifiedReplay.Formula}
    (hc : isNumClosedForm bnd f = true) {x : Nat} (hx : listMemNat x bnd = false) :
    f.hasFreeN x = false := by
  induction f generalizing bnd with
  | eq a b =>
      simp only [isNumClosedForm, Bool.and_eq_true] at hc
      simp [ProtocolC.VerifiedReplay.Formula.hasFreeN,
            isNumClosedTerm_hasFreeN_false hc.1 hx, isNumClosedTerm_hasFreeN_false hc.2 hx]
  | mem a _ =>
      exact isNumClosedTerm_hasFreeN_false hc hx
  | not p ih => exact ih hc hx
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
      simp only [isNumClosedForm, Bool.and_eq_true] at hc
      simp [ProtocolC.VerifiedReplay.Formula.hasFreeN, ihp hc.1 hx, ihq hc.2 hx]
  | allN y p ih | exN y p ih =>
      simp only [ProtocolC.VerifiedReplay.Formula.hasFreeN]
      cases hyx : (y == x)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hc (by simp [listMemNat, hyx, hx])
      · simp
  | allS _ p ih | exS _ p ih => exact ih hc hx

/-! ### 3. Radix-4 Strict `QTree` Store & Fused Single-Pass Evaluator -/

structure FAssump where
  idx : Nat
  form : ProtocolC.VerifiedReplay.Formula
  numClosed : Bool

def FAssump.toPair (a : FAssump) : Nat × ProtocolC.VerifiedReplay.Formula :=
  (a.idx, a.form)

def FAssump.OK (a : FAssump) : Prop :=
  a.numClosed = true → ∀ x, a.form.hasFreeN x = false

def FAssumpsOK (xs : List FAssump) : Prop :=
  ∀ a ∈ xs, a.OK

def hasAIdx (idx : Nat) : List FAssump → Bool
  | [] => false
  | a :: xs => (a.idx == idx) || hasAIdx idx xs

theorem hasAIdx_eq (idx : Nat) (xs : List FAssump) :
    hasAIdx idx xs = hasAssumpIdx idx (xs.map FAssump.toPair) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [hasAIdx, hasAssumpIdx, FAssump.toPair, ih]

def mergeFA : List FAssump → List FAssump → List FAssump
  | [], ys => ys
  | x :: xs, ys => let r := mergeFA xs ys; if hasAIdx x.idx r then r else x :: r

theorem mergeFA_map (xs ys : List FAssump) :
    (mergeFA xs ys).map FAssump.toPair = mergeAssumps (xs.map FAssump.toPair) (ys.map FAssump.toPair) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [mergeFA, mergeAssumps, insertAssump, List.map_cons, FAssump.toPair, hasAIdx_eq, ih]
      split
      · exact ih
      · simp [FAssump.toPair, ih]

theorem mergeFA_ok {xs ys : List FAssump} (hx : FAssumpsOK xs) (hy : FAssumpsOK ys) :
    FAssumpsOK (mergeFA xs ys) := by
  induction xs with
  | nil => exact hy
  | cons x rest ih =>
      have hrest : FAssumpsOK (mergeFA rest ys) := ih (fun a ha => hx a (List.mem_cons_of_mem x ha))
      simp only [mergeFA]
      split
      · exact hrest
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact hx a (List.mem_cons_self ..)
        · exact hrest a hmem

def eraseFA (idx : Nat) : List FAssump → List FAssump
  | [] => []
  | a :: xs => if a.idx == idx then eraseFA idx xs else a :: eraseFA idx xs

theorem eraseFA_map (idx : Nat) (xs : List FAssump) :
    (eraseFA idx xs).map FAssump.toPair = eraseAssump idx (xs.map FAssump.toPair) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [eraseFA, eraseAssump, List.map_cons, FAssump.toPair]
      split <;> simp [FAssump.toPair, ih]

theorem eraseFA_ok (idx : Nat) {xs : List FAssump} (hx : FAssumpsOK xs) :
    FAssumpsOK (eraseFA idx xs) := by
  induction xs with
  | nil => exact hx
  | cons a rest ih =>
      have hrest := ih (fun b hb => hx b (List.mem_cons_of_mem a hb))
      simp only [eraseFA]
      split
      · exact hrest
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hmem
        · exact hx b (List.mem_cons_self ..)
        · exact hrest b hmem

def freshFAN (x : Nat) : List FAssump → Bool
  | [] => true
  | a :: xs => (a.numClosed || !a.form.hasFreeN x) && freshFAN x xs

theorem freshFAN_eq (x : Nat) {xs : List FAssump} (hok : FAssumpsOK xs) :
    freshFAN x xs = freshAssumpsN x (xs.map FAssump.toPair) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      have ha := hok a (List.mem_cons_self ..)
      have hrest := ih (fun b hb => hok b (List.mem_cons_of_mem a hb))
      simp only [freshFAN, freshAssumpsN, List.map_cons, FAssump.toPair, hrest]
      cases hnc : a.numClosed
      · simp
      · simp [ha hnc x]

def freshFAS (X : Nat) : List FAssump → Bool
  | [] => true
  | a :: xs => !a.form.hasFreeS X && freshFAS X xs

theorem freshFAS_eq (X : Nat) (xs : List FAssump) :
    freshFAS X xs = freshAssumpsS X (xs.map FAssump.toPair) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [freshFAS, freshAssumpsS, FAssump.toPair, ih]

structure FEntry where
  formula : ProtocolC.VerifiedReplay.Formula
  assumps : List FAssump
  isHyp : Bool
  st : LineStats
  fl : Nat

def FEntry.toCL (e : FEntry) : ProtocolC.VerifiedReplay.CheckedLine :=
  { formula := e.formula, assumps := e.assumps.map FAssump.toPair, isHyp := e.isHyp }

inductive QTree (α : Type) where
  | empty : QTree α
  | node : Option α → QTree α → QTree α → QTree α → QTree α → QTree α

def QTree.cap : Nat → Nat
  | 0 => 1
  | fuel + 1 => 4 * QTree.cap fuel + 1

def QTree.getAux {α : Type} : Nat → QTree α → Nat → Option α
  | _, .empty, _ => none
  | 0, .node v _ _ _ _, _ => v
  | fuel + 1, .node v c0 c1 c2 c3, i =>
      match i with
      | 0 => v
      | j + 1 =>
          match j % 4 with
          | 0 => QTree.getAux fuel c0 (j / 4)
          | 1 => QTree.getAux fuel c1 (j / 4)
          | 2 => QTree.getAux fuel c2 (j / 4)
          | _ => QTree.getAux fuel c3 (j / 4)

def QTree.setAux {α : Type} : Nat → QTree α → Nat → α → QTree α
  | 0, .empty, _, x => .node (some x) .empty .empty .empty .empty
  | 0, .node _ c0 c1 c2 c3, _, x => .node (some x) c0 c1 c2 c3
  | fuel + 1, .empty, i, x =>
      match i with
      | 0 => .node (some x) .empty .empty .empty .empty
      | j + 1 =>
          let q := j / 4
          match j % 4 with
          | 0 => match QTree.setAux fuel .empty q x with
                 | .empty => .node none .empty .empty .empty .empty
                 | .node v a b c d => .node none (.node v a b c d) .empty .empty .empty
          | 1 => match QTree.setAux fuel .empty q x with
                 | .empty => .node none .empty .empty .empty .empty
                 | .node v a b c d => .node none .empty (.node v a b c d) .empty .empty
          | 2 => match QTree.setAux fuel .empty q x with
                 | .empty => .node none .empty .empty .empty .empty
                 | .node v a b c d => .node none .empty .empty (.node v a b c d) .empty
          | _ => match QTree.setAux fuel .empty q x with
                 | .empty => .node none .empty .empty .empty .empty
                 | .node v a b c d => .node none .empty .empty .empty (.node v a b c d)
  | fuel + 1, .node v c0 c1 c2 c3, i, x =>
      match i with
      | 0 => .node (some x) c0 c1 c2 c3
      | j + 1 =>
          let q := j / 4
          match j % 4 with
          | 0 => match QTree.setAux fuel c0 q x with
                 | .empty => .node v .empty c1 c2 c3
                 | .node u a b c d => .node v (.node u a b c d) c1 c2 c3
          | 1 => match QTree.setAux fuel c1 q x with
                 | .empty => .node v c0 .empty c2 c3
                 | .node u a b c d => .node v c0 (.node u a b c d) c2 c3
          | 2 => match QTree.setAux fuel c2 q x with
                 | .empty => .node v c0 c1 .empty c3
                 | .node u a b c d => .node v c0 c1 (.node u a b c d) c3
          | _ => match QTree.setAux fuel c3 q x with
                 | .empty => .node v c0 c1 c2 .empty
                 | .node u a b c d => .node v c0 c1 c2 (.node u a b c d)

theorem QTree.getAux_empty {α : Type} (fuel i : Nat) :
    QTree.getAux fuel (.empty : QTree α) i = none := by
  cases fuel <;> rfl

theorem QTree.setAux_ne_empty {α : Type} (fuel : Nat) (t : QTree α) (i : Nat) (x : α) :
    QTree.setAux fuel t i x ≠ .empty := by
  cases fuel with
  | zero => cases t <;> simp [QTree.setAux]
  | succ fuel =>
      cases t <;> cases i with
      | zero => simp [QTree.setAux]
      | succ j =>
          have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
          rcases hm with hm | hm | hm | hm <;> (simp only [QTree.setAux, hm]; split <;> simp)

theorem QTree.getAux_setAux_eq {α : Type} : ∀ (fuel : Nat) (t : QTree α) (i : Nat) (x : α),
    i < QTree.cap fuel → QTree.getAux fuel (QTree.setAux fuel t i x) i = some x
  | 0, .empty, _, _, _ => rfl
  | 0, .node _ _ _ _ _, _, _, _ => rfl
  | fuel + 1, .empty, 0, _, _ => rfl
  | fuel + 1, .node _ _ _ _ _, 0, _, _ => rfl
  | fuel + 1, .empty, j + 1, x, hi => by
      have hq : j / 4 < QTree.cap fuel := by simp only [QTree.cap] at hi; omega
      have hih := QTree.getAux_setAux_eq fuel .empty (j / 4) x hq
      have hmod : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm <;> (
        simp only [QTree.setAux, hm]
        cases hset : QTree.setAux fuel .empty (j / 4) x with
        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)
        | node u a b c d => rw [hset] at hih; simp only [QTree.getAux, hm]; exact hih)
  | fuel + 1, .node v c0 c1 c2 c3, j + 1, x, hi => by
      have hq : j / 4 < QTree.cap fuel := by simp only [QTree.cap] at hi; omega
      have hmod : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm
      · have hih := QTree.getAux_setAux_eq fuel c0 (j / 4) x hq
        simp only [QTree.setAux, hm]
        cases hset : QTree.setAux fuel c0 (j / 4) x with
        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)
        | node u a b c d => rw [hset] at hih; simp only [QTree.getAux, hm]; exact hih
      · have hih := QTree.getAux_setAux_eq fuel c1 (j / 4) x hq
        simp only [QTree.setAux, hm]
        cases hset : QTree.setAux fuel c1 (j / 4) x with
        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)
        | node u a b c d => rw [hset] at hih; simp only [QTree.getAux, hm]; exact hih
      · have hih := QTree.getAux_setAux_eq fuel c2 (j / 4) x hq
        simp only [QTree.setAux, hm]
        cases hset : QTree.setAux fuel c2 (j / 4) x with
        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)
        | node u a b c d => rw [hset] at hih; simp only [QTree.getAux, hm]; exact hih
      · have hih := QTree.getAux_setAux_eq fuel c3 (j / 4) x hq
        simp only [QTree.setAux, hm]
        cases hset : QTree.setAux fuel c3 (j / 4) x with
        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)
        | node u a b c d => rw [hset] at hih; simp only [QTree.getAux, hm]; exact hih

theorem QTree.getAux_setAux_ne {α : Type} : ∀ (fuel : Nat) (t : QTree α) (i j : Nat) (x : α),
    i < QTree.cap fuel → j < QTree.cap fuel → i ≠ j →
    QTree.getAux fuel (QTree.setAux fuel t i x) j = QTree.getAux fuel t j
  | 0, _, i, j, _, hi, hj, hne => by simp only [QTree.cap] at hi hj; omega
  | fuel + 1, .empty, 0, 0, _, _, _, hne => absurd rfl hne
  | fuel + 1, .empty, 0, b + 1, _, _, _, _ => by
      have hm : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hm with hm | hm | hm | hm <;> simp [QTree.setAux, QTree.getAux, hm, QTree.getAux_empty]
  | fuel + 1, .node _ _ _ _ _, 0, 0, _, _, _, hne => absurd rfl hne
  | fuel + 1, .node _ _ _ _ _, 0, _ + 1, _, _, _, _ => by simp [QTree.setAux, QTree.getAux]
  | fuel + 1, .empty, a + 1, 0, x, _, _, _ => by
      have hm : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
      rcases hm with hm | hm | hm | hm <;> (
        simp only [QTree.setAux, hm]
        cases QTree.setAux fuel .empty (a / 4) x <;> rfl)
  | fuel + 1, .node _ c0 c1 c2 c3, a + 1, 0, x, _, _, _ => by
      have hm : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
      rcases hm with hm | hm | hm | hm
      · simp only [QTree.setAux, hm]; cases QTree.setAux fuel c0 (a / 4) x <;> rfl
      · simp only [QTree.setAux, hm]; cases QTree.setAux fuel c1 (a / 4) x <;> rfl
      · simp only [QTree.setAux, hm]; cases QTree.setAux fuel c2 (a / 4) x <;> rfl
      · simp only [QTree.setAux, hm]; cases QTree.setAux fuel c3 (a / 4) x <;> rfl
  | fuel + 1, .empty, a + 1, b + 1, x, hi, hj, hne => by
      have hqa : a / 4 < QTree.cap fuel := by simp only [QTree.cap] at hi; omega
      have hqb : b / 4 < QTree.cap fuel := by simp only [QTree.cap] at hj; omega
      have hma : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
      have hmb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hma with hma | hma | hma | hma <;> (
        simp only [QTree.setAux, hma]
        cases hset : QTree.setAux fuel .empty (a / 4) x with
        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)
        | node u r0 r1 r2 r3 =>
            simp only [QTree.getAux]
            rcases hmb with hmb | hmb | hmb | hmb <;> (
              simp only [hmb]
              try exact QTree.getAux_empty _ _
              try (rw [← hset, QTree.getAux_setAux_ne fuel .empty (a / 4) (b / 4) x hqa hqb (by omega), QTree.getAux_empty])))
  | fuel + 1, .node v c0 c1 c2 c3, a + 1, b + 1, x, hi, hj, hne => by
      have hqa : a / 4 < QTree.cap fuel := by simp only [QTree.cap] at hi; omega
      have hqb : b / 4 < QTree.cap fuel := by simp only [QTree.cap] at hj; omega
      have hma : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
      have hmb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases hma with hma | hma | hma | hma
      · simp only [QTree.setAux, hma]
        cases hset : QTree.setAux fuel c0 (a / 4) x with
        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)
        | node u r0 r1 r2 r3 =>
            rcases hmb with hmb | hmb | hmb | hmb
            · simp only [QTree.getAux, hmb]
              rw [← hset, QTree.getAux_setAux_ne fuel c0 (a / 4) (b / 4) x hqa hqb (by omega)]
            · simp only [QTree.getAux, hmb]
            · simp only [QTree.getAux, hmb]
            · simp only [QTree.getAux, hmb]
      · simp only [QTree.setAux, hma]
        cases hset : QTree.setAux fuel c1 (a / 4) x with
        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)
        | node u r0 r1 r2 r3 =>
            rcases hmb with hmb | hmb | hmb | hmb
            · simp only [QTree.getAux, hmb]
            · simp only [QTree.getAux, hmb]
              rw [← hset, QTree.getAux_setAux_ne fuel c1 (a / 4) (b / 4) x hqa hqb (by omega)]
            · simp only [QTree.getAux, hmb]
            · simp only [QTree.getAux, hmb]
      · simp only [QTree.setAux, hma]
        cases hset : QTree.setAux fuel c2 (a / 4) x with
        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)
        | node u r0 r1 r2 r3 =>
            rcases hmb with hmb | hmb | hmb | hmb
            · simp only [QTree.getAux, hmb]
            · simp only [QTree.getAux, hmb]
            · simp only [QTree.getAux, hmb]
              rw [← hset, QTree.getAux_setAux_ne fuel c2 (a / 4) (b / 4) x hqa hqb (by omega)]
            · simp only [QTree.getAux, hmb]
      · simp only [QTree.setAux, hma]
        cases hset : QTree.setAux fuel c3 (a / 4) x with
        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)
        | node u r0 r1 r2 r3 =>
            rcases hmb with hmb | hmb | hmb | hmb
            · simp only [QTree.getAux, hmb]
            · simp only [QTree.getAux, hmb]
            · simp only [QTree.getAux, hmb]
            · simp only [QTree.getAux, hmb]
              rw [← hset, QTree.getAux_setAux_ne fuel c3 (a / 4) (b / 4) x hqa hqb (by omega)]

def fget (qt : QTree FEntry) (i : Nat) : Option FEntry :=
  if i < 1365 then QTree.getAux 5 qt i else none

def fset (qt : QTree FEntry) (i : Nat) (e : FEntry) : QTree FEntry :=
  QTree.setAux 5 qt i e

def QRel
    (qt : QTree FEntry)
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats) : Prop :=
  ∀ i e, fget qt i = some e →
    store.get i = some e.toCL ∧
    stats.get i = some e.st ∧
    e.fl = vrAsciiLen e.formula ∧
    FAssumpsOK e.assumps

theorem QRel_empty : QRel .empty .empty .empty := by
  intro i e h
  unfold fget at h
  split at h
  · rw [QTree.getAux_empty] at h; cases h
  · cases h

theorem QRel_set {qt : QTree FEntry}
    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}
    {stats : ProtocolC.VerifiedReplay.PTree LineStats}
    (hR : QRel qt store stats) {idx : Nat} (hIdx : idx < 1365) {e : FEntry}
    (hFl : e.fl = vrAsciiLen e.formula) (hOk : FAssumpsOK e.assumps) :
    QRel (fset qt idx e) (store.set idx e.toCL) (stats.set idx e.st) := by
  have hCapQ : idx < QTree.cap 5 := by change idx < 1365; exact hIdx
  have hCapP : idx < ProtocolC.VerifiedReplay.PTree.maxCap := by
    have : (1365 : Nat) ≤ ProtocolC.VerifiedReplay.PTree.maxCap := by decide
    omega
  intro i e' hget
  unfold fget at hget
  split at hget
  · rename_i hi
    have hiQ : i < QTree.cap 5 := by change i < 1365; exact hi
    by_cases heq : i = idx
    · subst heq
      rw [fset, QTree.getAux_setAux_eq 5 qt i e hCapQ] at hget
      injection hget with hEq; subst hEq
      exact ⟨ProtocolC.VerifiedReplay.PTree.get_set_eq store hCapP e.toCL,
             ProtocolC.VerifiedReplay.PTree.get_set_eq stats hCapP e.st, hFl, hOk⟩
    · rw [fset, QTree.getAux_setAux_ne 5 qt idx i e hCapQ hiQ (Ne.symm heq)] at hget
      have hf : fget qt i = some e' := by simp [fget, hi, hget]
      have ⟨hs, hst, hfl, hok⟩ := hR i e' hf
      exact ⟨by rw [ProtocolC.VerifiedReplay.PTree.get_set_ne store hCapP (Ne.symm heq)]; exact hs,
             by rw [ProtocolC.VerifiedReplay.PTree.get_set_ne stats hCapP (Ne.symm heq)]; exact hst,
             hfl, hok⟩
  · cases hget

def forceNatK {β : Type} (n : Nat) (k : Nat → β) : β :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceNatK_eq {β : Type} (n : Nat) (k : Nat → β) : forceNatK n k = k n := by
  cases n <;> rfl

def forceQK {α β : Type} (t : QTree α) (k : QTree α → β) : β :=
  match t with
  | .empty => k .empty
  | .node v a b c d => k (.node v a b c d)

theorem forceQK_eq {α β : Type} (t : QTree α) (k : QTree α → β) : forceQK t k = k t := by
  cases t <;> rfl

/-! ### 4. Fused Single-Pass Step & Soundness Against `CertifiedShardCompilation.analyzeDed` -/

def getStatsFast (stats : ProtocolC.VerifiedReplay.PTree LineStats) (i : Nat) : LineStats :=
  match stats.get i with
  | some st => st
  | none => ⟨1, 0, 0, true⟩

def stepExtraNS : ProtocolC.VerifiedReplay.DedStep → Bool
  | .subst _ _ _ tmpl => vrFormNoShadow tmpl
  | _ => true

def analyzeStepRef
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (s : ProtocolC.VerifiedReplay.DedStep)
    (cl : ProtocolC.VerifiedReplay.CheckedLine) (allNS : Bool) : LineStats :=
  let fLen := vrAsciiLen cl.formula
  let ns' := allNS && vrFormNoShadow cl.formula && stepExtraNS s
  let mk (nodes ctxW extraW : Nat) : LineStats := ⟨nodes, ctxW, max ctxW (max fLen extraW), ns'⟩
  match s with
  | .hyp f => mk 1 (vrNnfLen f .neg + 2) 0
  | .reflex t => mk 1 2 (vrTermLen t)
  | .barNatPi11 _ _ _ _ _ => mk 1 2 0
  | .comp x m U => mk 1 2 (max x (max (vrAsciiLen m) U))
  | .addzero | .addsucc | .mulzero | .mulsucc | .succinj | .succnonzero | .em _ => mk 1 2 0
  | .specN p t =>
      let sp := getStatsFast stats p
      let pLen := match store.get p with | some lp => vrAsciiLen lp.formula | none => 0
      mk (1 + sp.nodes) sp.ctxWidth (max pLen (max (vrTermLen t) sp.maxWidth))
  | .specS p Y =>
      let sp := getStatsFast stats p
      let pLen := match store.get p with | some lp => vrAsciiLen lp.formula | none => 0
      mk (1 + sp.nodes) sp.ctxWidth (max pLen (max Y sp.maxWidth))
  | .genN p x => let sp := getStatsFast stats p; mk (1 + sp.nodes) sp.ctxWidth (max x sp.maxWidth)
  | .genS p X => let sp := getStatsFast stats p; mk (1 + sp.nodes) sp.ctxWidth (max X sp.maxWidth)
  | .intro _ pB => let sB := getStatsFast stats pB; mk (1 + sB.nodes) sB.ctxWidth sB.maxWidth
  | .both pA pB =>
      let sA := getStatsFast stats pA; let sB := getStatsFast stats pB
      mk (1 + sA.nodes + sB.nodes) (sA.ctxWidth + sB.ctxWidth) (max sA.maxWidth sB.maxWidth)
  | .left p | .right p =>
      let sp := getStatsFast stats p
      let pLen := match store.get p with | some lp => vrAsciiLen lp.formula | none => 0
      mk (1 + sp.nodes) sp.ctxWidth (max pLen sp.maxWidth)
  | .apply pI pP =>
      let sI := getStatsFast stats pI; let sP := getStatsFast stats pP
      let iLen := match store.get pI with | some lI => vrAsciiLen lI.formula | none => 0
      mk (1 + sI.nodes + sP.nodes) (sI.ctxWidth + sP.ctxWidth) (max iLen (max sI.maxWidth sP.maxWidth))
  | .orleft p _ | .orright p _ => let sp := getStatsFast stats p; mk (1 + sp.nodes) sp.ctxWidth sp.maxWidth
  | .cases pOr _ pRL _ pRR =>
      let s0 := getStatsFast stats pOr; let s1 := getStatsFast stats pRL; let s2 := getStatsFast stats pRR
      let oLen := match store.get pOr with | some l0 => vrAsciiLen l0.formula | none => 0
      mk (1 + s0.nodes + s1.nodes + s2.nodes) (s0.ctxWidth + s1.ctxWidth + s2.ctxWidth)
         (max oLen (max s0.maxWidth (max s1.maxWidth s2.maxWidth)))
  | .notintro _ pP pN | .explode pP pN _ =>
      let s1 := getStatsFast stats pP; let s2 := getStatsFast stats pN
      let pLen := match store.get pP with | some lP => vrAsciiLen lP.formula | none => 0
      mk (1 + s1.nodes + s2.nodes) (s1.ctxWidth + s2.ctxWidth) (max pLen (max s1.maxWidth s2.maxWidth))
  | .sym p =>
      let sp := getStatsFast stats p
      mk (1 + sp.nodes) sp.ctxWidth
        (match store.get p with
         | some lp => match lp.formula with | .eq a b => max (vrTermLen a) (max (vrTermLen b) sp.maxWidth) | _ => sp.maxWidth
         | none => sp.maxWidth)
  | .trans pA pB =>
      let sA := getStatsFast stats pA; let sB := getStatsFast stats pB
      mk (1 + sA.nodes + sB.nodes) (sA.ctxWidth + sB.ctxWidth)
        (match store.get pA, store.get pB with
         | some lA, some lB => match lA.formula, lB.formula with
             | .eq r s, .eq _ t => max (vrTermLen r) (max (vrTermLen s) (max (vrTermLen t) (max sA.maxWidth sB.maxWidth)))
             | _, _ => max sA.maxWidth sB.maxWidth
         | _, _ => max sA.maxWidth sB.maxWidth)
  | .cong pEq x tmpl =>
      let sE := getStatsFast stats pEq
      mk (1 + sE.nodes) sE.ctxWidth
        (match store.get pEq with
         | some lE => match lE.formula with
             | .eq s t => max x (max (vrTermLen s) (max (vrTermLen t) (max (vrTermLen tmpl) sE.maxWidth)))
             | _ => sE.maxWidth
         | none => sE.maxWidth)
  | .subst pEq pP x tmpl =>
      let sE := getStatsFast stats pEq; let sP := getStatsFast stats pP
      mk (1 + sE.nodes + sP.nodes) (sE.ctxWidth + sP.ctxWidth)
        (match store.get pEq, store.get pP with
         | some lE, some lP => match lE.formula with
             | .eq s t => max x (max (vrTermLen s) (max (vrTermLen t)
                 (max (vrAsciiLen tmpl) (max (vrAsciiLen lP.formula) (max sE.maxWidth sP.maxWidth)))))
             | _ => max sE.maxWidth sP.maxWidth
         | _, _ => max sE.maxWidth sP.maxWidth)
  | .ind pB pS x matrix =>
      let sB := getStatsFast stats pB; let sS := getStatsFast stats pS
      let extra := max x (max (vrAsciiLen matrix)
        (max (vrNnfLenSubst x 1 matrix .pos)
          (max (vrNnfLenSubst x (x + 3) matrix .pos) (max sB.maxWidth sS.maxWidth))))
      mk (1 + sB.nodes + sS.nodes) (sB.ctxWidth + sS.ctxWidth) extra
  | .witnessN p _ _ t => let sp := getStatsFast stats p; mk (1 + sp.nodes) sp.ctxWidth (max (vrTermLen t) sp.maxWidth)
  | .witnessS p _ _ Y => let sp := getStatsFast stats p; mk (1 + sp.nodes) sp.ctxWidth (max Y sp.maxWidth)
  | .openN pEx _ pC eigen | .openS pEx _ pC eigen =>
      let s1 := getStatsFast stats pEx; let s2 := getStatsFast stats pC
      let exLen := match store.get pEx with | some lEx => vrAsciiLen lEx.formula | none => 0
      mk (1 + s1.nodes + s2.nodes) (s1.ctxWidth + s2.ctxWidth) (max eigen (max exLen (max s1.maxWidth s2.maxWidth)))

theorem analyzeStepRef_eq
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (s : ProtocolC.VerifiedReplay.DedStep)
    (cl : ProtocolC.VerifiedReplay.CheckedLine) (allNS : Bool) :
    analyzeStepRef store stats s cl allNS = analyzeStep store stats s cl allNS := by
  cases s with
  | hyp f => simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrNnfLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl
  | reflex t | witnessN _ _ _ t => simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrTermLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl
  | comp _ _ _ | barNatPi11 _ _ _ _ _ | addzero | addsucc | mulzero | mulsucc | succinj | succnonzero | em _
  | genN _ _ | genS _ _ | intro _ _ | both _ _ | orleft _ _ | orright _ _ | witnessS _ _ _ _ =>
      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl
  | specN p t =>
      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrTermLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]
      cases store.get p <;> rfl
  | specS p _ | left p | right p | apply p _ | cases p _ _ _ _ | notintro _ p _ | explode p _ _
  | openN p _ _ _ | openS p _ _ _ =>
      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]
      cases store.get p <;> rfl
  | sym p =>
      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]
      cases store.get p with
      | none => rfl
      | some lp => dsimp only; cases lp.formula with | eq _ _ => dsimp only; simp only [vrTermLen_eq]; rfl | _ => rfl
  | trans pA pB =>
      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]
      cases store.get pA with
      | none => rfl
      | some lA => cases store.get pB with
          | none => rfl
          | some lB => dsimp only; cases lA.formula with
              | eq _ _ => cases lB.formula with | eq _ _ => dsimp only; simp only [vrTermLen_eq]; rfl | _ => rfl
              | _ => rfl
  | cong pEq _ _ =>
      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrTermLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]
      cases store.get pEq with
      | none => rfl
      | some lE => dsimp only; cases lE.formula with | eq _ _ => rfl | _ => rfl
  | subst pEq pP _ tmpl =>
      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos, vrFormNoShadow_eq_noShadowingNNF tmpl .pos]
      cases store.get pEq with
      | none => rfl
      | some lE => cases store.get pP with
          | none => rfl
          | some lP => dsimp only; cases lE.formula with | eq _ _ => dsimp only; simp only [vrTermLen_eq]; rfl | _ => rfl
  | ind _ _ x matrix =>
      have h0 : vrNnfLenSubst x 1 matrix .pos = nnfLen (substNNF x .zero (nnf (vrFormToTC matrix) .pos)) :=
        vrNnfLenSubst_eq x .zero matrix .pos
      have hs : vrNnfLenSubst x (x + 3) matrix .pos =
          nnfLen (substNNF x (.succ (.var x)) (nnf (vrFormToTC matrix) .pos)) := by
        have htl : termLen (ProtocolC.TargetCalculus.Term.succ (.var x)) = x + 3 := by simp [termLen]; omega
        rw [← htl]; exact vrNnfLenSubst_eq x (.succ (.var x)) matrix .pos
      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos, h0, hs]; rfl



def fusedStep (qt : QTree FEntry) (idx : Nat) (allNS : Bool) (s : ProtocolC.VerifiedReplay.DedStep) :
    Option FEntry :=
  let mk (f : ProtocolC.VerifiedReplay.Formula) (as : List FAssump) (ih : Bool)
      (fl nodes ctxW extraW : Nat) (extraNS : Bool) : Option FEntry :=
    let ns' := allNS && vrFormNoShadow f && extraNS
    some ⟨f, as, ih, ⟨nodes, ctxW, max ctxW (max fl extraW), ns'⟩, fl⟩
  match s with
  | .hyp f =>
      let fl := vrAsciiLen f
      let nc := isNumClosedForm [] f
      mk f [⟨idx, f, nc⟩] true fl 1 (vrNnfLen f .neg + 2) 0 true
  | .reflex t =>
      let tl := vrTermLen t
      mk (.eq t t) [] false (1 + tl + tl) 1 2 tl true
  | .addzero => mk paAddZero [] false (vrAsciiLen paAddZero) 1 2 0 true
  | .addsucc => mk paAddSucc [] false (vrAsciiLen paAddSucc) 1 2 0 true
  | .mulzero => mk paMulZero [] false (vrAsciiLen paMulZero) 1 2 0 true
  | .mulsucc => mk paMulSucc [] false (vrAsciiLen paMulSucc) 1 2 0 true
  | .succinj => mk paSuccInj [] false (vrAsciiLen paSuccInj) 1 2 0 true
  | .succnonzero => mk paSuccNonZero [] false (vrAsciiLen paSuccNonZero) 1 2 0 true
  | .em f =>
      let fl := vrAsciiLen f
      mk (.or f (.not f)) [] false (2 + fl + fl) 1 2 0 true
  | .specN p t =>
      match fget qt p with
      | some e => match e.formula with
          | .allN x body =>
              let tl := vrTermLen t
              match formSubstNLen x t tl body with
              | some (f, fl) => mk f e.assumps false fl (1 + e.st.nodes) e.st.ctxWidth (max e.fl (max tl e.st.maxWidth)) true
              | none => none
          | _ => none
      | none => none
  | .specS p Y =>
      match fget qt p with
      | some e => match e.formula with
          | .allS X body => match body.substS X Y with
              | some f => mk f e.assumps false (vrAsciiLen f) (1 + e.st.nodes) e.st.ctxWidth (max e.fl (max Y e.st.maxWidth)) true
              | none => none
          | _ => none
      | none => none
  | .genN p x =>
      match fget qt p with
      | some e =>
          if freshFAN x e.assumps then
            mk (.allN x e.formula) e.assumps false (1 + (x + 2) + e.fl) (1 + e.st.nodes) e.st.ctxWidth (max x e.st.maxWidth) true
          else none
      | none => none
  | .genS p X =>
      match fget qt p with
      | some e =>
          if freshFAS X e.assumps then
            mk (.allS X e.formula) e.assumps false (1 + (X + 2) + e.fl) (1 + e.st.nodes) e.st.ctxWidth (max X e.st.maxWidth) true
          else none
      | none => none
  | .intro pH pB =>
      match fget qt pH, fget qt pB with
      | some eH, some eB =>
          if eH.isHyp then
            mk (.imp eH.formula eB.formula) (eraseFA pH eB.assumps) false (1 + eH.fl + eB.fl) (1 + eB.st.nodes) eB.st.ctxWidth eB.st.maxWidth true
          else none
      | _, _ => none
  | .both pA pB =>
      match fget qt pA, fget qt pB with
      | some eA, some eB =>
          mk (.and eA.formula eB.formula) (mergeFA eA.assumps eB.assumps) false (1 + eA.fl + eB.fl) (1 + eA.st.nodes + eB.st.nodes) (eA.st.ctxWidth + eB.st.ctxWidth) (max eA.st.maxWidth eB.st.maxWidth) true
      | _, _ => none
  | .left p =>
      match fget qt p with
      | some e => match e.formula with
          | .and a _ => mk a e.assumps false (vrAsciiLen a) (1 + e.st.nodes) e.st.ctxWidth (max e.fl e.st.maxWidth) true
          | _ => none
      | none => none
  | .right p =>
      match fget qt p with
      | some e => match e.formula with
          | .and _ b => mk b e.assumps false (vrAsciiLen b) (1 + e.st.nodes) e.st.ctxWidth (max e.fl e.st.maxWidth) true
          | _ => none
      | none => none
  | .apply pI pP =>
      match fget qt pI, fget qt pP with
      | some eI, some eP => match eI.formula with
          | .imp ant cons =>
              if ant == eP.formula then
                mk cons (mergeFA eI.assumps eP.assumps) false (eI.fl - eP.fl - 1) (1 + eI.st.nodes + eP.st.nodes) (eI.st.ctxWidth + eP.st.ctxWidth) (max eI.fl (max eI.st.maxWidth eP.st.maxWidth)) true
              else none
          | _ => none
      | _, _ => none
  | .orleft p other =>
      match fget qt p with
      | some e => mk (.or e.formula other) e.assumps false (1 + e.fl + vrAsciiLen other) (1 + e.st.nodes) e.st.ctxWidth e.st.maxWidth true
      | none => none
  | .orright p other =>
      match fget qt p with
      | some e => mk (.or other e.formula) e.assumps false (1 + vrAsciiLen other + e.fl) (1 + e.st.nodes) e.st.ctxWidth e.st.maxWidth true
      | none => none
  | .cases pOr pHL pRL pHR pRR =>
      match fget qt pOr, fget qt pHL, fget qt pRL, fget qt pHR, fget qt pRR with
      | some e0, some eHL, some eRL, some eHR, some eRR =>
          if eHL.isHyp && eHR.isHyp && (e0.formula == .or eHL.formula eHR.formula) && (eRL.formula == eRR.formula) then
            let aL := eraseFA pHL eRL.assumps
            let aR := eraseFA pHR eRR.assumps
            mk eRL.formula (mergeFA e0.assumps (mergeFA aL aR)) false eRL.fl (1 + e0.st.nodes + eRL.st.nodes + eRR.st.nodes) (e0.st.ctxWidth + eRL.st.ctxWidth + eRR.st.ctxWidth) (max e0.fl (max e0.st.maxWidth (max eRL.st.maxWidth eRR.st.maxWidth))) true
          else none
      | _, _, _, _, _ => none
  | .notintro pH pP pN =>
      match fget qt pH, fget qt pP, fget qt pN with
      | some eH, some eP, some eN =>
          if eH.isHyp && (eN.formula == .not eP.formula) then
            mk (.not eH.formula) (eraseFA pH (mergeFA eP.assumps eN.assumps)) false (1 + eH.fl) (1 + eP.st.nodes + eN.st.nodes) (eP.st.ctxWidth + eN.st.ctxWidth) (max eP.fl (max eP.st.maxWidth eN.st.maxWidth)) true
          else none
      | _, _, _ => none
  | .explode pP pN f =>
      match fget qt pP, fget qt pN with
      | some eP, some eN =>
          if eN.formula == .not eP.formula then
            mk f (mergeFA eP.assumps eN.assumps) false (vrAsciiLen f) (1 + eP.st.nodes + eN.st.nodes) (eP.st.ctxWidth + eN.st.ctxWidth) (max eP.fl (max eP.st.maxWidth eN.st.maxWidth)) true
          else none
      | _, _ => none
  | .sym p =>
      match fget qt p with
      | some e => match e.formula with
          | .eq a b => mk (.eq b a) e.assumps false e.fl (1 + e.st.nodes) e.st.ctxWidth (max (vrTermLen a) (max (vrTermLen b) e.st.maxWidth)) true
          | _ => none
      | none => none
  | .trans pA pB =>
      match fget qt pA, fget qt pB with
      | some eA, some eB => match eA.formula, eB.formula with
          | .eq r s, .eq s' t =>
              if s == s' then
                let lr := vrTermLen r; let ls := vrTermLen s; let lt := vrTermLen t
                mk (.eq r t) (mergeFA eA.assumps eB.assumps) false (1 + lr + lt) (1 + eA.st.nodes + eB.st.nodes) (eA.st.ctxWidth + eB.st.ctxWidth) (max lr (max ls (max lt (max eA.st.maxWidth eB.st.maxWidth)))) true
              else none
          | _, _ => none
      | _, _ => none
  | .cong pEq x tmpl =>
      match fget qt pEq with
      | some e => match e.formula with
          | .eq s t =>
              let ls := vrTermLen s; let lt := vrTermLen t
              let pa := termSubstNLen x s ls tmpl
              let pb := termSubstNLen x t lt tmpl
              mk (.eq pa.1 pb.1) e.assumps false (1 + pa.2 + pb.2) (1 + e.st.nodes) e.st.ctxWidth (max x (max ls (max lt (max (vrTermLen tmpl) e.st.maxWidth)))) true
          | _ => none
      | none => none
  | .subst pEq pP x tmpl =>
      match fget qt pEq, fget qt pP with
      | some eE, some eP => match eE.formula with
          | .eq s t =>
              let ls := vrTermLen s; let lt := vrTermLen t
              match tmpl.substN x s, formSubstNLen x t lt tmpl with
              | some fs, some (ft, lft) =>
                  if fs == eP.formula then
                    mk ft (mergeFA eE.assumps eP.assumps) false lft (1 + eE.st.nodes + eP.st.nodes) (eE.st.ctxWidth + eP.st.ctxWidth)
                       (max x (max ls (max lt (max (vrAsciiLen tmpl) (max eP.fl (max eE.st.maxWidth eP.st.maxWidth))))))
                       (vrFormNoShadow tmpl)
                  else none
              | _, _ => none
          | _ => none
      | _, _ => none
  | .ind pB pS x matrix =>
      if !matrix.isArith then none else
      match fget qt pB, fget qt pS with
      | some eB, some eS =>
          let aM := mergeFA eB.assumps eS.assumps
          if freshFAN x aM then
            match matrix.substN x .zero, matrix.substN x (.succ (.var x)) with
            | some m0, some ms =>
                if (eB.formula == m0) && (eS.formula == .allN x (.imp matrix ms)) then
                  let ml := vrAsciiLen matrix
                  let extra := max x (max ml (max (vrNnfLenSubst x 1 matrix .pos) (max (vrNnfLenSubst x (x + 3) matrix .pos) (max eB.st.maxWidth eS.st.maxWidth))))
                  mk (.allN x matrix) aM false (1 + (x + 2) + ml) (1 + eB.st.nodes + eS.st.nodes) (eB.st.ctxWidth + eS.st.ctxWidth) extra true
                else none
            | _, _ => none
          else none
      | _, _ => none
  | .witnessN p x mat t =>
      match fget qt p with
      | some e => match mat.substN x t with
          | some inst =>
              if e.formula == inst then
                mk (.exN x mat) e.assumps false (1 + (x + 2) + vrAsciiLen mat) (1 + e.st.nodes) e.st.ctxWidth (max (vrTermLen t) e.st.maxWidth) true
              else none
          | none => none
      | none => none
  | .witnessS p X mat Y =>
      match fget qt p with
      | some e => match mat.substS X Y with
          | some inst =>
              if e.formula == inst then
                mk (.exS X mat) e.assumps false (1 + (X + 2) + vrAsciiLen mat) (1 + e.st.nodes) e.st.ctxWidth (max Y e.st.maxWidth) true
              else none
          | none => none
      | none => none
  | .openN pEx pH pC eigen =>
      match fget qt pEx, fget qt pH, fget qt pC with
      | some eEx, some eH, some eC => match eEx.formula with
          | .exN x body =>
              if eH.isHyp then
                match body.substN x (.var eigen) with
                | some inst =>
                    let aM := mergeFA eEx.assumps (eraseFA pH eC.assumps)
                    if (eH.formula == inst) && !(ProtocolC.VerifiedReplay.Formula.exN x body).hasFreeN eigen &&
                       !eC.formula.hasFreeN eigen && freshFAN eigen aM then
                      mk eC.formula aM false eC.fl (1 + eEx.st.nodes + eC.st.nodes) (eEx.st.ctxWidth + eC.st.ctxWidth) (max eigen (max eEx.fl (max eEx.st.maxWidth eC.st.maxWidth))) true
                    else none
                | none => none
              else none
          | _ => none
      | _, _, _ => none
  | .openS pEx pH pC eigen =>
      match fget qt pEx, fget qt pH, fget qt pC with
      | some eEx, some eH, some eC => match eEx.formula with
          | .exS X body =>
              if eH.isHyp then
                match body.substS X eigen with
                | some inst =>
                    let aM := mergeFA eEx.assumps (eraseFA pH eC.assumps)
                    if (eH.formula == inst) && !(ProtocolC.VerifiedReplay.Formula.exS X body).hasFreeS eigen &&
                       !eC.formula.hasFreeS eigen && freshFAS eigen aM then
                      mk eC.formula aM false eC.fl (1 + eEx.st.nodes + eC.st.nodes) (eEx.st.ctxWidth + eC.st.ctxWidth) (max eigen (max eEx.fl (max eEx.st.maxWidth eC.st.maxWidth))) true
                    else none
                | none => none
              else none
          | _ => none
      | _, _, _ => none
  | _ => none

theorem fusedStep_sound
    {qt : QTree FEntry}
    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}
    {stats : ProtocolC.VerifiedReplay.PTree LineStats}
    (hR : QRel qt store stats) {idx : Nat} {allNS : Bool}
    {s : ProtocolC.VerifiedReplay.DedStep} {e : FEntry}
    (h : fusedStep qt idx allNS s = some e) :
    stepArithInd s = true ∧
    ProtocolC.VerifiedReplay.checkStep store idx s = some e.toCL ∧
    analyzeStep store stats s e.toCL allNS = e.st ∧
    e.fl = vrAsciiLen e.formula ∧
    FAssumpsOK e.assumps := by
  rw [← analyzeStepRef_eq]
  cases s with
  | hyp f =>
      simp only [fusedStep, Option.some.injEq] at h; subst h
      refine ⟨rfl, rfl, ?_, rfl, ?_⟩
      · simp [analyzeStepRef, stepExtraNS, FEntry.toCL]
      · intro a ha; simp only [List.mem_singleton] at ha; subst ha
        intro hc x; exact isNumClosedForm_hasFreeN_false hc rfl
  | reflex t =>
      simp only [fusedStep, Option.some.injEq] at h; subst h
      exact ⟨rfl, rfl, by simp [analyzeStepRef, stepExtraNS, FEntry.toCL, vrAsciiLen], by simp [vrAsciiLen], fun _ h => by cases h⟩
  | addzero | addsucc | mulzero | mulsucc | succinj | succnonzero =>
      simp only [fusedStep, Option.some.injEq] at h; subst h
      exact ⟨rfl, rfl, by simp [analyzeStepRef, stepExtraNS, FEntry.toCL], rfl, fun _ h => by cases h⟩
  | em f =>
      simp only [fusedStep, Option.some.injEq] at h; subst h
      refine ⟨rfl, rfl, ?_, by simp [vrAsciiLen]; omega, fun _ h => by cases h⟩
      have hlen : 2 + vrAsciiLen f + vrAsciiLen f = vrAsciiLen (.or f (.not f)) := by simp [vrAsciiLen]; omega
      simp [analyzeStepRef, stepExtraNS, FEntry.toCL, hlen]
  | specN p t =>
      simp only [fusedStep] at h
      cases hg : fget qt p with
      | none => rw [hg] at h; cases h
      | some e0 =>
          rw [hg] at h; dsimp only at h
          have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg
          cases hf : e0.formula with
          | allN x body =>
              rw [hf] at h; dsimp only at h
              rw [formSubstNLen_eq] at h
              cases hsub : body.substN x t with
              | none => rw [hsub] at h; cases h
              | some f' =>
                  rw [hsub] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                  refine ⟨rfl, ?_, ?_, rfl, hok⟩
                  · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hf, hsub]
                  · simp [analyzeStepRef, getStatsFast, stepExtraNS, hs, hst, FEntry.toCL, hfl]
          | _ => rw [hf] at h; cases h
  | specS p Y =>
      simp only [fusedStep] at h
      cases hg : fget qt p with
      | none => rw [hg] at h; cases h
      | some e0 =>
          rw [hg] at h; dsimp only at h
          have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg
          cases hf : e0.formula with
          | allS X body =>
              rw [hf] at h; dsimp only at h
              cases hsub : body.substS X Y with
              | none => rw [hsub] at h; cases h
              | some f' =>
                  rw [hsub] at h; simp only [Option.some.injEq] at h; subst h
                  refine ⟨rfl, ?_, ?_, rfl, hok⟩
                  · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hf, hsub]
                  · simp [analyzeStepRef, getStatsFast, stepExtraNS, hs, hst, FEntry.toCL, hfl]
          | _ => rw [hf] at h; cases h
  | genN p x =>
      simp only [fusedStep] at h
      cases hg : fget qt p with
      | none => rw [hg] at h; cases h
      | some e0 =>
          rw [hg] at h; dsimp only at h
          have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg
          split at h
          · rename_i hfr
            simp only [Option.some.injEq] at h; subst h
            rw [freshFAN_eq x hok] at hfr
            refine ⟨rfl, ?_, ?_, by simp [vrAsciiLen, hfl], hok⟩
            · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hfr]
            · simp [analyzeStepRef, getStatsFast, stepExtraNS, hst, FEntry.toCL, vrAsciiLen, hfl]
          · cases h
  | genS p X =>
      simp only [fusedStep] at h
      cases hg : fget qt p with
      | none => rw [hg] at h; cases h
      | some e0 =>
          rw [hg] at h; dsimp only at h
          have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg
          split at h
          · rename_i hfr
            simp only [Option.some.injEq] at h; subst h
            rw [freshFAS_eq X e0.assumps] at hfr
            refine ⟨rfl, ?_, ?_, by simp [vrAsciiLen, hfl], hok⟩
            · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hfr]
            · simp [analyzeStepRef, getStatsFast, stepExtraNS, hst, FEntry.toCL, vrAsciiLen, hfl]
          · cases h
  | intro pH pB =>
      simp only [fusedStep] at h
      cases hgH : fget qt pH <;> rw [hgH] at h; · cases h
      cases hgB : fget qt pB <;> rw [hgB] at h; · cases h
      rename_i eH eB; dsimp only at h
      have ⟨hsH, _, hflH, _⟩ := hR pH eH hgH
      have ⟨hsB, hstB, hflB, hokB⟩ := hR pB eB hgB
      split at h
      · rename_i hh
        simp only [Option.some.injEq] at h; subst h
        refine ⟨rfl, ?_, ?_, by simp [vrAsciiLen, hflH, hflB], eraseFA_ok pH hokB⟩
        · simp [ProtocolC.VerifiedReplay.checkStep, hsH, hsB, FEntry.toCL, hh, eraseFA_map]
        · simp [analyzeStepRef, getStatsFast, stepExtraNS, hstB, FEntry.toCL, vrAsciiLen, hflH, hflB]
      · cases h
  | both pA pB =>
      simp only [fusedStep] at h
      cases hgA : fget qt pA <;> rw [hgA] at h; · cases h
      cases hgB : fget qt pB <;> rw [hgB] at h; · cases h
      rename_i eA eB; simp only [Option.some.injEq] at h; subst h
      have ⟨hsA, hstA, hflA, hokA⟩ := hR pA eA hgA
      have ⟨hsB, hstB, hflB, hokB⟩ := hR pB eB hgB
      refine ⟨rfl, ?_, ?_, by simp [vrAsciiLen, hflA, hflB], mergeFA_ok hokA hokB⟩
      · simp [ProtocolC.VerifiedReplay.checkStep, hsA, hsB, FEntry.toCL, mergeFA_map]
      · simp [analyzeStepRef, getStatsFast, stepExtraNS, hstA, hstB, FEntry.toCL, vrAsciiLen, hflA, hflB]
  | left p =>
      simp only [fusedStep] at h
      cases hg : fget qt p <;> rw [hg] at h; · cases h
      rename_i e0; dsimp only at h
      have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg
      cases hf : e0.formula with
      | and a b =>
          rw [hf] at h; simp only [Option.some.injEq] at h; subst h
          refine ⟨rfl, ?_, ?_, rfl, hok⟩
          · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hf]
          · simp [analyzeStepRef, getStatsFast, stepExtraNS, hs, hst, FEntry.toCL, hfl]
      | _ => rw [hf] at h; cases h
  | right p =>
      simp only [fusedStep] at h
      cases hg : fget qt p <;> rw [hg] at h; · cases h
      rename_i e0; dsimp only at h
      have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg
      cases hf : e0.formula with
      | and a b =>
          rw [hf] at h; simp only [Option.some.injEq] at h; subst h
          refine ⟨rfl, ?_, ?_, rfl, hok⟩
          · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hf]
          · simp [analyzeStepRef, getStatsFast, stepExtraNS, hs, hst, FEntry.toCL, hfl]
      | _ => rw [hf] at h; cases h
  | apply pI pP =>
      simp only [fusedStep] at h
      cases hgI : fget qt pI <;> rw [hgI] at h; · cases h
      cases hgP : fget qt pP <;> rw [hgP] at h; · cases h
      rename_i eI eP; dsimp only at h
      have ⟨hsI, hstI, hflI, hokI⟩ := hR pI eI hgI
      have ⟨hsP, hstP, hflP, hokP⟩ := hR pP eP hgP
      cases hf : eI.formula with
      | imp ant cons =>
          rw [hf] at h; dsimp only at h
          split at h
          · rename_i heq
            have hAnt : ant = eP.formula := beq_iff_eq.mp heq
            simp only [Option.some.injEq] at h; subst h
            have hflC : eI.fl - eP.fl - 1 = vrAsciiLen cons := by
              rw [hflI, hflP, hf, ← hAnt]; simp [vrAsciiLen]; omega
            refine ⟨rfl, ?_, ?_, hflC, mergeFA_ok hokI hokP⟩
            · simp [ProtocolC.VerifiedReplay.checkStep, hsI, hsP, FEntry.toCL, hf, heq, mergeFA_map]
            · rw [hflC]; simp [analyzeStepRef, getStatsFast, stepExtraNS, hsI, hstI, hstP, FEntry.toCL, hflI]
          · cases h
      | _ => rw [hf] at h; cases h
  | orleft p other =>
      simp only [fusedStep] at h
      cases hg : fget qt p <;> rw [hg] at h; · cases h
      rename_i e0; simp only [Option.some.injEq] at h; subst h
      have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg
      refine ⟨rfl, ?_, ?_, by simp [vrAsciiLen, hfl], hok⟩
      · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL]
      · simp [analyzeStepRef, getStatsFast, stepExtraNS, hst, FEntry.toCL, vrAsciiLen, hfl]
  | orright p other =>
      simp only [fusedStep] at h
      cases hg : fget qt p <;> rw [hg] at h; · cases h
      rename_i e0; simp only [Option.some.injEq] at h; subst h
      have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg
      refine ⟨rfl, ?_, ?_, by simp [vrAsciiLen, hfl], hok⟩
      · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL]
      · simp [analyzeStepRef, getStatsFast, stepExtraNS, hst, FEntry.toCL, vrAsciiLen, hfl]
  | cases pOr pHL pRL pHR pRR =>
      simp only [fusedStep] at h
      cases hg0 : fget qt pOr <;> rw [hg0] at h; · cases h
      cases hgHL : fget qt pHL <;> rw [hgHL] at h; · cases h
      cases hgRL : fget qt pRL <;> rw [hgRL] at h; · cases h
      cases hgHR : fget qt pHR <;> rw [hgHR] at h; · cases h
      cases hgRR : fget qt pRR <;> rw [hgRR] at h; · cases h
      rename_i e0 eHL eRL eHR eRR; dsimp only at h
      have ⟨hs0, hst0, hfl0, hok0⟩ := hR pOr e0 hg0
      have ⟨hsHL, _, _, _⟩ := hR pHL eHL hgHL
      have ⟨hsRL, hstRL, hflRL, hokRL⟩ := hR pRL eRL hgRL
      have ⟨hsHR, _, _, _⟩ := hR pHR eHR hgHR
      have ⟨hsRR, hstRR, _, hokRR⟩ := hR pRR eRR hgRR
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        refine ⟨rfl, ?_, ?_, hflRL, mergeFA_ok hok0 (mergeFA_ok (eraseFA_ok pHL hokRL) (eraseFA_ok pHR hokRR))⟩
        · simp [ProtocolC.VerifiedReplay.checkStep, hs0, hsHL, hsRL, hsHR, hsRR, FEntry.toCL, hc, mergeFA_map, eraseFA_map]
        · simp [analyzeStepRef, getStatsFast, stepExtraNS, hs0, hst0, hstRL, hstRR, FEntry.toCL, hfl0, hflRL]
      · cases h
  | notintro pH pP pN =>
      simp only [fusedStep] at h
      cases hgH : fget qt pH <;> rw [hgH] at h; · cases h
      cases hgP : fget qt pP <;> rw [hgP] at h; · cases h
      cases hgN : fget qt pN <;> rw [hgN] at h; · cases h
      rename_i eH eP eN; dsimp only at h
      have ⟨hsH, _, hflH, _⟩ := hR pH eH hgH
      have ⟨hsP, hstP, hflP, hokP⟩ := hR pP eP hgP
      have ⟨hsN, hstN, _, hokN⟩ := hR pN eN hgN
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        refine ⟨rfl, ?_, ?_, by simp [vrAsciiLen, hflH], eraseFA_ok pH (mergeFA_ok hokP hokN)⟩
        · simp [ProtocolC.VerifiedReplay.checkStep, hsH, hsP, hsN, FEntry.toCL, hc, mergeFA_map, eraseFA_map]
        · simp [analyzeStepRef, getStatsFast, stepExtraNS, hsP, hstP, hstN, FEntry.toCL, vrAsciiLen, hflH, hflP]
      · cases h
  | explode pP pN f =>
      simp only [fusedStep] at h
      cases hgP : fget qt pP <;> rw [hgP] at h; · cases h
      cases hgN : fget qt pN <;> rw [hgN] at h; · cases h
      rename_i eP eN; dsimp only at h
      have ⟨hsP, hstP, hflP, hokP⟩ := hR pP eP hgP
      have ⟨hsN, hstN, _, hokN⟩ := hR pN eN hgN
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        refine ⟨rfl, ?_, ?_, rfl, mergeFA_ok hokP hokN⟩
        · simp [ProtocolC.VerifiedReplay.checkStep, hsP, hsN, FEntry.toCL, hc, mergeFA_map]
        · simp [analyzeStepRef, getStatsFast, stepExtraNS, hsP, hstP, hstN, FEntry.toCL, hflP]
      · cases h
  | sym p =>
      simp only [fusedStep] at h
      cases hg : fget qt p <;> rw [hg] at h; · cases h
      rename_i e0; dsimp only at h
      have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg
      cases hf : e0.formula with
      | eq a b =>
          rw [hf] at h; simp only [Option.some.injEq] at h; subst h
          have hfl' : e0.fl = vrAsciiLen (.eq b a) := by rw [hfl, hf]; simp [vrAsciiLen]; omega
          refine ⟨rfl, ?_, ?_, hfl', hok⟩
          · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hf]
          · simp [analyzeStepRef, getStatsFast, stepExtraNS, hs, hst, FEntry.toCL, hf, hfl',
                  vrFormNoShadow_eq_noShadowingNNF (.eq b a) .pos]
      | _ => rw [hf] at h; cases h
  | trans pA pB =>
      simp only [fusedStep] at h
      cases hgA : fget qt pA <;> rw [hgA] at h; · cases h
      cases hgB : fget qt pB <;> rw [hgB] at h; · cases h
      rename_i eA eB; dsimp only at h
      have ⟨hsA, hstA, _, hokA⟩ := hR pA eA hgA
      have ⟨hsB, hstB, _, hokB⟩ := hR pB eB hgB
      cases hfA : eA.formula with
      | eq r s =>
          cases hfB : eB.formula with
          | eq s' t =>
              rw [hfA, hfB] at h; dsimp only at h
              split at h
              · rename_i heq
                simp only [Option.some.injEq] at h; subst h
                refine ⟨rfl, ?_, ?_, rfl, mergeFA_ok hokA hokB⟩
                · simp [ProtocolC.VerifiedReplay.checkStep, hsA, hsB, FEntry.toCL, hfA, hfB, heq, mergeFA_map]
                · simp [analyzeStepRef, getStatsFast, stepExtraNS, hsA, hsB, hstA, hstB, FEntry.toCL, hfA, hfB,
                        vrAsciiLen, vrFormNoShadow_eq_noShadowingNNF (.eq r t) .pos]
              · cases h
          | _ => rw [hfA, hfB] at h; cases h
      | _ => rw [hfA] at h; cases h
  | cong pEq x tmpl =>
      simp only [fusedStep] at h
      cases hg : fget qt pEq <;> rw [hg] at h; · cases h
      rename_i e0; dsimp only at h
      have ⟨hs, hst, _, hok⟩ := hR pEq e0 hg
      cases hf : e0.formula with
      | eq s t =>
          rw [hf] at h; dsimp only at h
          rw [termSubstNLen_eq, termSubstNLen_eq] at h
          simp only [Option.some.injEq] at h; subst h
          refine ⟨rfl, ?_, ?_, rfl, hok⟩
          · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hf]
          · simp [analyzeStepRef, getStatsFast, stepExtraNS, hs, hst, FEntry.toCL, hf, vrAsciiLen]
      | _ => rw [hf] at h; cases h
  | subst pEq pP x tmpl =>
      simp only [fusedStep] at h
      cases hgE : fget qt pEq <;> rw [hgE] at h; · cases h
      cases hgP : fget qt pP <;> rw [hgP] at h; · cases h
      rename_i eE eP; dsimp only at h
      have ⟨hsE, hstE, _, hokE⟩ := hR pEq eE hgE
      have ⟨hsP, hstP, hflP, hokP⟩ := hR pP eP hgP
      cases hf : eE.formula with
      | eq s t =>
          rw [hf] at h; dsimp only at h
          rw [formSubstNLen_eq] at h
          cases hs1 : tmpl.substN x s with
          | none => rw [hs1] at h; cases h
          | some fs =>
              cases hs2 : tmpl.substN x t with
              | none => rw [hs1, hs2] at h; cases h
              | some ft =>
                  rw [hs1, hs2] at h; simp only [Option.map_some] at h
                  split at h
                  · rename_i heq
                    have hEq : fs = eP.formula := beq_iff_eq.mp heq
                    simp only [Option.some.injEq] at h; subst h
                    refine ⟨rfl, ?_, ?_, rfl, mergeFA_ok hokE hokP⟩
                    · simp [ProtocolC.VerifiedReplay.checkStep, hsE, hsP, FEntry.toCL, hf, hs1, hs2, hEq, mergeFA_map]
                    · simp [analyzeStepRef, getStatsFast, stepExtraNS, hsE, hsP, hstE, hstP, FEntry.toCL, hf, hflP]
                  · cases h
      | _ => rw [hf] at h; cases h
  | ind pB pS x matrix =>
      simp only [fusedStep] at h
      split at h; · cases h
      rename_i har
      have har' : matrix.isArith = true := by cases hma : matrix.isArith <;> simp [hma] at har ⊢
      cases hgB : fget qt pB <;> rw [hgB] at h; · cases h
      cases hgS : fget qt pS <;> rw [hgS] at h; · cases h
      rename_i eB eS; dsimp only at h
      have ⟨hsB, hstB, _, hokB⟩ := hR pB eB hgB
      have ⟨hsS, hstS, _, hokS⟩ := hR pS eS hgS
      split at h; rotate_left; · cases h
      rename_i hfr
      rw [freshFAN_eq x (mergeFA_ok hokB hokS), mergeFA_map] at hfr
      cases hm0 : matrix.substN x .zero with
      | none => rw [hm0] at h; cases h
      | some m0 =>
          cases hms : matrix.substN x (.succ (.var x)) with
          | none => rw [hm0, hms] at h; cases h
          | some ms =>
              rw [hm0, hms] at h; dsimp only at h
              split at h
              · rename_i hc
                simp only [Option.some.injEq] at h; subst h
                refine ⟨by simp [stepArithInd, har'], ?_, ?_, rfl, mergeFA_ok hokB hokS⟩
                · simp [ProtocolC.VerifiedReplay.checkStep, hsB, hsS, FEntry.toCL, hfr, hm0, hms, hc, mergeFA_map]
                · simp [analyzeStepRef, getStatsFast, stepExtraNS, hstB, hstS, FEntry.toCL, vrAsciiLen]
              · cases h
  | witnessN p x mat t =>
      simp only [fusedStep] at h
      cases hg : fget qt p <;> rw [hg] at h; · cases h
      rename_i e0; dsimp only at h
      have ⟨hs, hst, _, hok⟩ := hR p e0 hg
      cases hsub : mat.substN x t with
      | none => rw [hsub] at h; cases h
      | some inst =>
          rw [hsub] at h; dsimp only at h
          split at h
          · rename_i heq
            simp only [Option.some.injEq] at h; subst h
            refine ⟨rfl, ?_, ?_, rfl, hok⟩
            · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hsub, heq]
            · simp [analyzeStepRef, getStatsFast, stepExtraNS, hst, FEntry.toCL, vrAsciiLen]
          · cases h
  | witnessS p X mat Y =>
      simp only [fusedStep] at h
      cases hg : fget qt p <;> rw [hg] at h; · cases h
      rename_i e0; dsimp only at h
      have ⟨hs, hst, _, hok⟩ := hR p e0 hg
      cases hsub : mat.substS X Y with
      | none => rw [hsub] at h; cases h
      | some inst =>
          rw [hsub] at h; dsimp only at h
          split at h
          · rename_i heq
            simp only [Option.some.injEq] at h; subst h
            refine ⟨rfl, ?_, ?_, rfl, hok⟩
            · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hsub, heq]
            · simp [analyzeStepRef, getStatsFast, stepExtraNS, hst, FEntry.toCL, vrAsciiLen]
          · cases h
  | openN pEx pH pC eigen =>
      simp only [fusedStep] at h
      cases hgEx : fget qt pEx <;> rw [hgEx] at h; · cases h
      cases hgH : fget qt pH <;> rw [hgH] at h; · cases h
      cases hgC : fget qt pC <;> rw [hgC] at h; · cases h
      rename_i eEx eH eC; dsimp only at h
      have ⟨hsEx, hstEx, hflEx, hokEx⟩ := hR pEx eEx hgEx
      have ⟨hsH, _, _, _⟩ := hR pH eH hgH
      have ⟨hsC, hstC, hflC, hokC⟩ := hR pC eC hgC
      cases hf : eEx.formula with
      | exN x body =>
          rw [hf] at h; dsimp only at h
          split at h; rotate_left; · cases h
          rename_i hh
          cases hsub : body.substN x (.var eigen) with
          | none => rw [hsub] at h; cases h
          | some inst =>
              rw [hsub] at h; dsimp only at h
              split at h
              · rename_i hc
                simp only [Option.some.injEq] at h; subst h
                have hfr := freshFAN_eq eigen (mergeFA_ok hokEx (eraseFA_ok pH hokC))
                rw [hfr, mergeFA_map, eraseFA_map] at hc
                refine ⟨rfl, ?_, ?_, hflC, mergeFA_ok hokEx (eraseFA_ok pH hokC)⟩
                · simp [ProtocolC.VerifiedReplay.checkStep, hsEx, hsH, hsC, FEntry.toCL, hf, hh, hsub, hc, mergeFA_map, eraseFA_map]
                · simp [analyzeStepRef, getStatsFast, stepExtraNS, hsEx, hstEx, hstC, FEntry.toCL, hflEx, hflC]
              · cases h
      | _ => rw [hf] at h; cases h
  | openS pEx pH pC eigen =>
      simp only [fusedStep] at h
      cases hgEx : fget qt pEx <;> rw [hgEx] at h; · cases h
      cases hgH : fget qt pH <;> rw [hgH] at h; · cases h
      cases hgC : fget qt pC <;> rw [hgC] at h; · cases h
      rename_i eEx eH eC; dsimp only at h
      have ⟨hsEx, hstEx, hflEx, hokEx⟩ := hR pEx eEx hgEx
      have ⟨hsH, _, _, _⟩ := hR pH eH hgH
      have ⟨hsC, hstC, hflC, hokC⟩ := hR pC eC hgC
      cases hf : eEx.formula with
      | exS X body =>
          rw [hf] at h; dsimp only at h
          split at h; rotate_left; · cases h
          rename_i hh
          cases hsub : body.substS X eigen with
          | none => rw [hsub] at h; cases h
          | some inst =>
              rw [hsub] at h; dsimp only at h
              split at h
              · rename_i hc
                simp only [Option.some.injEq] at h; subst h
                rw [freshFAS_eq eigen (mergeFA eEx.assumps (eraseFA pH eC.assumps)), mergeFA_map, eraseFA_map] at hc
                refine ⟨rfl, ?_, ?_, hflC, mergeFA_ok hokEx (eraseFA_ok pH hokC)⟩
                · simp [ProtocolC.VerifiedReplay.checkStep, hsEx, hsH, hsC, FEntry.toCL, hf, hh, hsub, hc, mergeFA_map, eraseFA_map]
                · simp [analyzeStepRef, getStatsFast, stepExtraNS, hsEx, hstEx, hstC, FEntry.toCL, hflEx, hflC]
              · cases h
      | _ => rw [hf] at h; cases h
  | barNatPi11 _ _ _ _ _ | comp _ _ _ => simp [fusedStep] at h

def analyzeFusedAux (qt : QTree FEntry) (idx : Nat) (allNS : Bool) :
    List ProtocolC.VerifiedReplay.DedStep → Option (ProtocolC.VerifiedReplay.Formula × List FAssump × LineStats)
  | [] => none
  | [s] =>
      if idx < 1365 then
        match fusedStep qt idx allNS s with
        | some e => some (e.formula, e.assumps, e.st)
        | none => none
      else none
  | s :: rest =>
      if idx < 1365 then
        match fusedStep qt idx allNS s with
        | none => none
        | some ⟨f, as, ih, ⟨n, cw, mw, ns⟩, fl⟩ =>
            forceNatK fl (fun fl' =>
              forceNatK n (fun n' =>
                forceNatK cw (fun cw' =>
                  forceNatK mw (fun mw' =>
                    forceNatK (idx + 1) (fun idx' =>
                      forceQK (fset qt idx ⟨f, as, ih, ⟨n', cw', mw', ns⟩, fl'⟩) (fun qt' =>
                        analyzeFusedAux qt' idx' ns rest))))))
      else none

theorem analyzeFusedAux_sound
    (dag : List ProtocolC.VerifiedReplay.DedStep)
    (qt : QTree FEntry)
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (hR : QRel qt store stats) (idx : Nat) (allNS : Bool)
    {f : ProtocolC.VerifiedReplay.Formula} {as : List FAssump} {st : LineStats}
    (h : analyzeFusedAux qt idx allNS dag = some (f, as, st)) :
    ∃ cl, cl.formula = f ∧ cl.assumps = as.map FAssump.toPair ∧
      analyzeDedAux store stats idx allNS dag = some (cl, st) := by
  induction dag generalizing qt store stats idx allNS with
  | nil => simp [analyzeFusedAux] at h
  | cons s rest ih =>
      cases rest with
      | nil =>
          simp only [analyzeFusedAux] at h
          split at h
          · rename_i hlt
            cases hf : fusedStep qt idx allNS s with
            | none => rw [hf] at h; cases h
            | some e =>
                rw [hf] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                have ⟨har, hcs, has, _, _⟩ := fusedStep_sound hR hf
                have hCapP : idx < ProtocolC.VerifiedReplay.PTree.maxCap := by
                  have : (1365 : Nat) ≤ ProtocolC.VerifiedReplay.PTree.maxCap := by decide
                  omega
                refine ⟨e.toCL, rfl, rfl, ?_⟩
                simp [analyzeDedAux, hCapP, har, hcs, has]
          · cases h
      | cons s2 rest' =>
          simp only [analyzeFusedAux] at h
          split at h
          · rename_i hlt
            cases hf : fusedStep qt idx allNS s with
            | none => rw [hf] at h; cases h
            | some e =>
                rcases e with ⟨ef, eas, eih, ⟨en, ecw, emw, ens⟩, efl⟩
                rw [hf] at h
                simp only [forceNatK_eq, forceQK_eq] at h
                have ⟨har, hcs, has, hfl, hok⟩ := fusedStep_sound hR hf
                have hCapP : idx < ProtocolC.VerifiedReplay.PTree.maxCap := by
                  have : (1365 : Nat) ≤ ProtocolC.VerifiedReplay.PTree.maxCap := by decide
                  omega
                have hR' := QRel_set hR hlt hfl hok
                have ⟨cl, hclF, hclA, hdag⟩ := ih _ _ _ hR' (idx + 1) ens h
                refine ⟨cl, hclF, hclA, ?_⟩
                simp only [analyzeDedAux, hCapP, har, hcs, has]
                exact hdag
          · cases h

def analyzeFused (dag : ProtocolC.VerifiedReplay.DedDAG) :
    Option (ProtocolC.VerifiedReplay.Formula × LineStats) :=
  match analyzeFusedAux .empty 0 true dag with
  | some (f, as, st) => if as.isEmpty then some (f, st) else none
  | none => none

theorem analyzeFused_sound
    {dag : ProtocolC.VerifiedReplay.DedDAG} {f : ProtocolC.VerifiedReplay.Formula} {st : LineStats}
    (h : analyzeFused dag = some (f, st)) :
    analyzeDed dag = some (f, st) := by
  unfold analyzeFused at h
  cases haux : analyzeFusedAux .empty 0 true dag with
  | none => rw [haux] at h; cases h
  | some r =>
      rcases r with ⟨f0, as0, st0⟩
      rw [haux] at h; dsimp only at h
      split at h
      · rename_i hemp
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ⟨cl, hclF, hclA, hdag⟩ := analyzeFusedAux_sound dag .empty .empty .empty QRel_empty 0 true haux
        have hclEmp : cl.assumps.isEmpty = true := by
          rw [hclA]; cases as0 with | nil => rfl | cons _ _ => simp at hemp
        simp [analyzeDed, hdag, hclEmp, hclF]
      · cases h

/-! ### 5. Single-Pass `analyzeDed` → `checkDed`, `dagArithInd`, AND `checkLinesNoShadow` Bridges -/

theorem BTree.noShadow_imp_base {ns ss : List Nat} {b : BTree}
    (h : b.noShadow ns ss = true) : b.noShadow [] [] = true := by
  induction b generalizing ns ss with
  | atom => rfl
  | bin a b iha ihb =>
      simp only [BTree.noShadow, Bool.and_eq_true] at h ⊢
      exact ⟨iha h.1, ihb h.2⟩
  | bindN x p ih =>
      simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      refine ⟨rfl, ?_⟩
      -- p.noShadow (x :: ns) ss = true → p.noShadow [x] [] = true
      have mono : ∀ (ns1 ns2 ss1 ss2 : List Nat) (t : BTree),
          (∀ z, listMemNat z ns2 = true → listMemNat z ns1 = true) →
          (∀ Z, listMemNat Z ss2 = true → listMemNat Z ss1 = true) →
          t.noShadow ns1 ss1 = true → t.noShadow ns2 ss2 = true := by
        intro ns1 ns2 ss1 ss2 t
        induction t generalizing ns1 ns2 ss1 ss2 with
        | atom => intros; rfl
        | bin a b iha ihb =>
            intro h1 h2 hm; simp only [BTree.noShadow, Bool.and_eq_true] at hm ⊢
            exact ⟨iha _ _ _ _ h1 h2 hm.1, ihb _ _ _ _ h1 h2 hm.2⟩
        | bindN y q ihq =>
            intro h1 h2 hm; simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at hm ⊢
            refine ⟨?_, ihq _ _ _ _ (fun z hz => by
              simp only [listMemNat, Bool.or_eq_true] at hz ⊢
              rcases hz with hzy | htl
              · exact Or.inl hzy
              · exact Or.inr (h1 z htl)) h2 hm.2⟩
            cases hy : listMemNat y ns2
            · rfl
            · have := h1 y hy; rw [hm.1] at this; cases this
        | bindS Y q ihq =>
            intro h1 h2 hm; simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at hm ⊢
            refine ⟨?_, ihq _ _ _ _ h1 (fun Z hZ => by
              simp only [listMemNat, Bool.or_eq_true] at hZ ⊢
              rcases hZ with hZY | htl
              · exact Or.inl hZY
              · exact Or.inr (h2 Z htl)) hm.2⟩
            cases hY : listMemNat Y ss2
            · rfl
            · have := h2 Y hY; rw [hm.1] at this; cases this
      exact mono (x :: ns) [x] ss [] p
        (fun z hz => by simp only [listMemNat, Bool.or_eq_true, Bool.or_false] at hz ⊢; exact Or.inl hz)
        (fun _ hZ => by simp [listMemNat] at hZ) h.2
  | bindS X p ih =>
      simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      refine ⟨rfl, ?_⟩
      have mono : ∀ (ns1 ns2 ss1 ss2 : List Nat) (t : BTree),
          (∀ z, listMemNat z ns2 = true → listMemNat z ns1 = true) →
          (∀ Z, listMemNat Z ss2 = true → listMemNat Z ss1 = true) →
          t.noShadow ns1 ss1 = true → t.noShadow ns2 ss2 = true := by
        intro ns1 ns2 ss1 ss2 t
        induction t generalizing ns1 ns2 ss1 ss2 with
        | atom => intros; rfl
        | bin a b iha ihb =>
            intro h1 h2 hm; simp only [BTree.noShadow, Bool.and_eq_true] at hm ⊢
            exact ⟨iha _ _ _ _ h1 h2 hm.1, ihb _ _ _ _ h1 h2 hm.2⟩
        | bindN y q ihq =>
            intro h1 h2 hm; simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at hm ⊢
            refine ⟨?_, ihq _ _ _ _ (fun z hz => by
              simp only [listMemNat, Bool.or_eq_true] at hz ⊢
              rcases hz with hzy | htl
              · exact Or.inl hzy
              · exact Or.inr (h1 z htl)) h2 hm.2⟩
            cases hy : listMemNat y ns2
            · rfl
            · have := h1 y hy; rw [hm.1] at this; cases this
        | bindS Y q ihq =>
            intro h1 h2 hm; simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at hm ⊢
            refine ⟨?_, ihq _ _ _ _ h1 (fun Z hZ => by
              simp only [listMemNat, Bool.or_eq_true] at hZ ⊢
              rcases hZ with hZY | htl
              · exact Or.inl hZY
              · exact Or.inr (h2 Z htl)) hm.2⟩
            cases hY : listMemNat Y ss2
            · rfl
            · have := h2 Y hY; rw [hm.1] at this; cases this
      exact mono ns [] (X :: ss) [X] p
        (fun _ hz => by simp [listMemNat] at hz)
        (fun Z hZ => by simp only [listMemNat, Bool.or_eq_true, Bool.or_false] at hZ ⊢; exact Or.inl hZ) h.2

theorem BTree.noShadow_imp_hasBindN_false {x : Nat} {ns ss : List Nat} {b : BTree}
    (hx : listMemNat x ns = true) (h : b.noShadow ns ss = true) : b.hasBindN x = false := by
  induction b generalizing ns ss with
  | atom => rfl
  | bin a b iha ihb =>
      simp only [BTree.noShadow, Bool.and_eq_true] at h
      simp [BTree.hasBindN, iha hx h.1, ihb hx h.2]
  | bindN y p ih =>
      simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hne : (y == x) = false := by
        cases hc : (y == x)
        · rfl
        · have heq : y = x := beq_iff_eq.mp hc
          subst heq; rw [hx] at h; cases h.1
      simp only [BTree.hasBindN, hne, Bool.false_or]
      exact ih (by simp [listMemNat, hx]) h.2
  | bindS X p ih =>
      simp only [BTree.noShadow, Bool.and_eq_true] at h
      exact ih hx h.2

theorem BTree.noShadow_imp_hasBindS_false {X : Nat} {ns ss : List Nat} {b : BTree}
    (hX : listMemNat X ss = true) (h : b.noShadow ns ss = true) : b.hasBindS X = false := by
  induction b generalizing ns ss with
  | atom => rfl
  | bin a b iha ihb =>
      simp only [BTree.noShadow, Bool.and_eq_true] at h
      simp [BTree.hasBindS, iha hX h.1, ihb hX h.2]
  | bindN y p ih =>
      simp only [BTree.noShadow, Bool.and_eq_true] at h
      exact ih hX h.2
  | bindS Y p ih =>
      simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hne : (Y == X) = false := by
        cases hc : (Y == X)
        · rfl
        · have heq : Y = X := beq_iff_eq.mp hc
          subst heq; rw [hX] at h; cases h.1
      simp only [BTree.hasBindS, hne, Bool.false_or]
      exact ih (by simp [listMemNat, hX]) h.2

theorem btreeStep_of_analyzeStep
    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}
    {bstore : ProtocolC.VerifiedReplay.PTree BTree}
    (hB : ∀ i l, store.get i = some l → bstore.get i = some (BTree.ofFormula l.formula))
    {idx : Nat} {s : ProtocolC.VerifiedReplay.DedStep} {cl : ProtocolC.VerifiedReplay.CheckedLine}
    (har : stepArithInd s = true)
    (hStep : ProtocolC.VerifiedReplay.checkStep store idx s = some cl)
    (hNS : vrFormNoShadow cl.formula = true)
    (hEx : stepExtraNS s = true) :
    btreeStep bstore s = some (BTree.ofFormula cl.formula) := by
  have hBNS : (BTree.ofFormula cl.formula).noShadow [] [] = true := by
    rw [BTree.noShadow_ofFormula]; exact hNS
  cases s with
  | hyp f =>
      simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; subst hStep
      simp [btreeStep, hBNS]
  | reflex _ =>
      simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; subst hStep; rfl
  | addzero | addsucc | mulzero | mulsucc | succinj | succnonzero =>
      simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; subst hStep; rfl
  | barNatPi11 x mat y slack U =>
      simp only [ProtocolC.VerifiedReplay.checkStep, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨f, hbar, rfl⟩
      unfold naturalBarFormula at hbar
      split at hbar; · cases hbar
      cases hmat : mat with
      | allS Y body =>
          rw [hmat] at hbar; dsimp only at hbar
          split at hbar; · cases hbar
          cases hsub : (ProtocolC.VerifiedReplay.Formula.allS Y body).substN x (.var y) with
          | none => rw [hsub] at hbar; cases hbar
          | some matY =>
              rw [hsub] at hbar; simp only [Option.some.injEq] at hbar; subst hbar
              have hMy := BTree.ofFormula_substN hsub
              rw [← hmat] at hMy hBNS
              have hBNS' : (BTree.bin (BTree.bindS U (BTree.bin (BTree.bindN x (BTree.bin (BTree.bindN y (BTree.bin (BTree.bindN slack BTree.atom) BTree.atom)) BTree.atom)) (BTree.bindN x BTree.atom)))
                (BTree.bin (BTree.bindN x (BTree.bin (BTree.bindN y (BTree.bin (BTree.bindN slack BTree.atom) (BTree.ofFormula mat))) (BTree.ofFormula mat))) (BTree.bindN x (BTree.ofFormula mat)))).noShadow [] [] = true := by
                simpa [BTree.ofFormula, hMy] using hBNS
              have hm : (BTree.ofFormula mat).noShadow [] [] = true := by
                simp only [BTree.noShadow, Bool.and_eq_true] at hBNS'
                exact BTree.noShadow_imp_base hBNS'.2.2.2
              rw [← hmat]; simp [btreeStep, hm, hBNS', BTree.ofFormula, hMy]
      | _ => rw [hmat] at hbar; cases hbar
  | comp x mat U =>
      simp only [ProtocolC.VerifiedReplay.checkStep, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨f, hcf, rfl⟩
      unfold compFormula at hcf
      split at hcf; · cases hcf
      simp only [Option.some.injEq] at hcf; subst hcf
      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS
      have hm : (BTree.ofFormula mat).noShadow [] [] = true := BTree.noShadow_imp_base hBNS.2.2.1.1
      simp only [btreeStep, hm, Bool.true_and]
      have hres : (BTree.bindS U (BTree.bindN x (BTree.bin (BTree.bin (BTree.ofFormula mat) BTree.atom)
          (BTree.bin BTree.atom (BTree.ofFormula mat))))).noShadow [] [] = true := by
        simpa [BTree.noShadow] using hBNS
      simp [hres, BTree.ofFormula]
  | specN p t =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep
      rename_i lp; dsimp only at hStep
      cases hf : lp.formula with
      | allN x body =>
          rw [hf] at hStep; simp only [Option.map_eq_some_iff] at hStep
          rcases hStep with ⟨f', hsub, rfl⟩
          have hb := hB p lp hg
          rw [hf] at hb
          simp [btreeStep, hb, BTree.ofFormula, BTree.ofFormula_substN hsub]
      | _ => rw [hf] at hStep; cases hStep
  | specS p Y =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep
      rename_i lp; dsimp only at hStep
      cases hf : lp.formula with
      | allS X body =>
          rw [hf] at hStep; simp only [Option.map_eq_some_iff] at hStep
          rcases hStep with ⟨f', hsub, rfl⟩
          have hb := hB p lp hg
          rw [hf] at hb
          simp [btreeStep, hb, BTree.ofFormula, BTree.ofFormula_substS hsub]
      | _ => rw [hf] at hStep; cases hStep
  | genN p x =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep
      rename_i lp; dsimp only at hStep
      split at hStep; rotate_left; · cases hStep
      simp only [Option.some.injEq] at hStep; subst hStep
      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS
      have hnb := BTree.noShadow_imp_hasBindN_false (x := x) (by simp [listMemNat]) hBNS.2
      simp [btreeStep, hB p lp hg, hnb, BTree.ofFormula]
  | genS p X =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep
      rename_i lp; dsimp only at hStep
      split at hStep; rotate_left; · cases hStep
      simp only [Option.some.injEq] at hStep; subst hStep
      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS
      have hnb := BTree.noShadow_imp_hasBindS_false (X := X) (by simp [listMemNat]) hBNS.2
      simp [btreeStep, hB p lp hg, hnb, BTree.ofFormula]
  | intro pH pB =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases h1 : store.get pH <;> rw [h1] at hStep; · cases hStep
      cases h2 : store.get pB <;> rw [h2] at hStep; · cases hStep
      rename_i lH lB; dsimp only at hStep
      split at hStep; rotate_left; · cases hStep
      simp only [Option.some.injEq] at hStep; subst hStep
      simp [btreeStep, hB pH lH h1, hB pB lB h2, BTree.ofFormula]
  | both pA pB =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases h1 : store.get pA <;> rw [h1] at hStep; · cases hStep
      cases h2 : store.get pB <;> rw [h2] at hStep; · cases hStep
      rename_i lA lB; simp only [Option.some.injEq] at hStep; subst hStep
      simp [btreeStep, hB pA lA h1, hB pB lB h2, BTree.ofFormula]
  | left p =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep
      rename_i lp; dsimp only at hStep
      cases hf : lp.formula with
      | and a b =>
          rw [hf] at hStep; simp only [Option.some.injEq] at hStep; subst hStep
          have hb := hB p lp hg; rw [hf] at hb
          simp [btreeStep, hb, BTree.ofFormula]
      | _ => rw [hf] at hStep; cases hStep
  | right p =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep
      rename_i lp; dsimp only at hStep
      cases hf : lp.formula with
      | and a b =>
          rw [hf] at hStep; simp only [Option.some.injEq] at hStep; subst hStep
          have hb := hB p lp hg; rw [hf] at hb
          simp [btreeStep, hb, BTree.ofFormula]
      | _ => rw [hf] at hStep; cases hStep
  | apply pI pP =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases h1 : store.get pI <;> rw [h1] at hStep; · cases hStep
      cases h2 : store.get pP <;> rw [h2] at hStep; · cases hStep
      rename_i lI lP; dsimp only at hStep
      cases hf : lI.formula with
      | imp ant cons =>
          rw [hf] at hStep; dsimp only at hStep
          split at hStep; rotate_left; · cases hStep
          simp only [Option.some.injEq] at hStep; subst hStep
          have hb := hB pI lI h1; rw [hf] at hb
          simp [btreeStep, hb, BTree.ofFormula]
      | _ => rw [hf] at hStep; cases hStep
  | em f =>
      simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; subst hStep
      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS
      simp [btreeStep, hBNS.1, BTree.ofFormula]
  | orleft p other =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep
      rename_i lp; simp only [Option.some.injEq] at hStep; subst hStep
      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS
      simp [btreeStep, hB p lp hg, hBNS.2, BTree.ofFormula]
  | orright p other =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep
      rename_i lp; simp only [Option.some.injEq] at hStep; subst hStep
      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS
      simp [btreeStep, hB p lp hg, hBNS.1, BTree.ofFormula]
  | cases pOr pHL pRL pHR pRR =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases h0 : store.get pOr <;> rw [h0] at hStep; · cases hStep
      cases h1 : store.get pHL <;> rw [h1] at hStep; · cases hStep
      cases h2 : store.get pRL <;> rw [h2] at hStep; · cases hStep
      cases h3 : store.get pHR <;> rw [h3] at hStep; · cases hStep
      cases h4 : store.get pRR <;> rw [h4] at hStep; · cases hStep
      rename_i l0 lHL lRL lHR lRR; dsimp only at hStep
      split at hStep; rotate_left; · cases hStep
      simp only [Option.some.injEq] at hStep; subst hStep
      simp [btreeStep, hB pRL lRL h2]
  | notintro pH pP pN =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases h1 : store.get pH <;> rw [h1] at hStep; · cases hStep
      cases h2 : store.get pP <;> rw [h2] at hStep; · cases hStep
      cases h3 : store.get pN <;> rw [h3] at hStep; · cases hStep
      rename_i lH lP lN; dsimp only at hStep
      split at hStep; rotate_left; · cases hStep
      simp only [Option.some.injEq] at hStep; subst hStep
      simp [btreeStep, hB pH lH h1, BTree.ofFormula]
  | explode pP pN f =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases h1 : store.get pP <;> rw [h1] at hStep; · cases hStep
      cases h2 : store.get pN <;> rw [h2] at hStep; · cases hStep
      rename_i lP lN; dsimp only at hStep
      split at hStep; rotate_left; · cases hStep
      simp only [Option.some.injEq] at hStep; subst hStep
      simp [btreeStep, hBNS]
  | sym p =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep
      rename_i lp; dsimp only at hStep
      cases hf : lp.formula with
      | eq a b => rw [hf] at hStep; simp only [Option.some.injEq] at hStep; subst hStep; rfl
      | _ => rw [hf] at hStep; cases hStep
  | trans pA pB =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases h1 : store.get pA <;> rw [h1] at hStep; · cases hStep
      cases h2 : store.get pB <;> rw [h2] at hStep; · cases hStep
      rename_i lA lB; dsimp only at hStep
      cases hfA : lA.formula with
      | eq r s =>
          cases hfB : lB.formula with
          | eq s' t =>
              rw [hfA, hfB] at hStep; dsimp only at hStep
              split at hStep; rotate_left; · cases hStep
              simp only [Option.some.injEq] at hStep; subst hStep; rfl
          | _ => rw [hfA, hfB] at hStep; cases hStep
      | _ => rw [hfA] at hStep; cases hStep
  | cong pEq x tmpl =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases hg : store.get pEq <;> rw [hg] at hStep; · cases hStep
      rename_i lE; dsimp only at hStep
      cases hf : lE.formula with
      | eq s t => rw [hf] at hStep; simp only [Option.some.injEq] at hStep; subst hStep; rfl
      | _ => rw [hf] at hStep; cases hStep
  | subst pEq pP x tmpl =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases h1 : store.get pEq <;> rw [h1] at hStep; · cases hStep
      cases h2 : store.get pP <;> rw [h2] at hStep; · cases hStep
      rename_i lE lP; dsimp only at hStep
      cases hf : lE.formula with
      | eq s t =>
          rw [hf] at hStep; dsimp only at hStep
          cases hs1 : tmpl.substN x s <;> rw [hs1] at hStep; · cases hStep
          cases hs2 : tmpl.substN x t <;> rw [hs2] at hStep; · cases hStep
          rename_i fs ft; dsimp only at hStep
          split at hStep; rotate_left; · cases hStep
          simp only [Option.some.injEq] at hStep; subst hStep
          have hTNS : (BTree.ofFormula tmpl).noShadow [] [] = true := by
            rw [BTree.noShadow_ofFormula]; exact hEx
          simp [btreeStep, hTNS, BTree.ofFormula_substN hs2]
      | _ => rw [hf] at hStep; cases hStep
  | ind pB pS x mat =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases h1 : store.get pB <;> rw [h1] at hStep; · cases hStep
      cases h2 : store.get pS <;> rw [h2] at hStep; · cases hStep
      rename_i lB lS; dsimp only at hStep
      split at hStep; rotate_left; · cases hStep
      cases hm0 : mat.substN x .zero <;> rw [hm0] at hStep; · cases hStep
      cases hms : mat.substN x (.succ (.var x)) <;> rw [hms] at hStep; · cases hStep
      rename_i m0 ms; dsimp only at hStep
      split at hStep; rotate_left; · cases hStep
      simp only [Option.some.injEq] at hStep; subst hStep
      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS
      have hnb := BTree.noShadow_imp_hasBindN_false (x := x) (by simp [listMemNat]) hBNS.2
      have hbm := BTree.noShadow_imp_base hBNS.2
      simp [btreeStep, hnb, hbm, BTree.ofFormula]
  | witnessN p x mat t =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep
      rename_i lp; dsimp only at hStep
      cases hs : mat.substN x t <;> rw [hs] at hStep; · cases hStep
      rename_i inst; dsimp only at hStep
      split at hStep; rotate_left; · cases hStep
      simp only [Option.some.injEq] at hStep; subst hStep
      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS
      have hnb := BTree.noShadow_imp_hasBindN_false (x := x) (by simp [listMemNat]) hBNS.2
      have hbm := BTree.noShadow_imp_base hBNS.2
      simp [btreeStep, hnb, hbm, BTree.ofFormula]
  | witnessS p X mat Y =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep
      rename_i lp; dsimp only at hStep
      cases hs : mat.substS X Y <;> rw [hs] at hStep; · cases hStep
      rename_i inst; dsimp only at hStep
      split at hStep; rotate_left; · cases hStep
      simp only [Option.some.injEq] at hStep; subst hStep
      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS
      have hnb := BTree.noShadow_imp_hasBindS_false (X := X) (by simp [listMemNat]) hBNS.2
      have hbm := BTree.noShadow_imp_base hBNS.2
      simp [btreeStep, hnb, hbm, BTree.ofFormula]
  | openN pEx pH pC eigen =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases h1 : store.get pEx <;> rw [h1] at hStep; · cases hStep
      cases h2 : store.get pH <;> rw [h2] at hStep; · cases hStep
      cases h3 : store.get pC <;> rw [h3] at hStep; · cases hStep
      rename_i lEx lH lC; dsimp only at hStep
      cases hf : lEx.formula with
      | exN x body =>
          rw [hf] at hStep; dsimp only at hStep
          split at hStep; rotate_left; · cases hStep
          cases hs : body.substN x (.var eigen) <;> rw [hs] at hStep; · cases hStep
          rename_i inst; dsimp only at hStep
          split at hStep; rotate_left; · cases hStep
          simp only [Option.some.injEq] at hStep; subst hStep
          simp [btreeStep, hB pC lC h3]
      | _ => rw [hf] at hStep; cases hStep
  | openS pEx pH pC eigen =>
      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep
      cases h1 : store.get pEx <;> rw [h1] at hStep; · cases hStep
      cases h2 : store.get pH <;> rw [h2] at hStep; · cases hStep
      cases h3 : store.get pC <;> rw [h3] at hStep; · cases hStep
      rename_i lEx lH lC; dsimp only at hStep
      cases hf : lEx.formula with
      | exS X body =>
          rw [hf] at hStep; dsimp only at hStep
          split at hStep; rotate_left; · cases hStep
          cases hs : body.substS X eigen <;> rw [hs] at hStep; · cases hStep
          rename_i inst; dsimp only at hStep
          split at hStep; rotate_left; · cases hStep
          simp only [Option.some.injEq] at hStep; subst hStep
          simp [btreeStep, hB pC lC h3]
      | _ => rw [hf] at hStep; cases hStep

theorem analyzeStep_noShadow_eq
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (s : ProtocolC.VerifiedReplay.DedStep) (cl : ProtocolC.VerifiedReplay.CheckedLine) (allNS : Bool) :
    (analyzeStep store stats s cl allNS).noShadow =
      (allNS && vrFormNoShadow cl.formula && stepExtraNS s) := by
  rw [← analyzeStepRef_eq]; cases s <;> simp [analyzeStepRef, stepExtraNS]

theorem analyzeDedAux_noShadow_false_stays
    (dag : List ProtocolC.VerifiedReplay.DedStep)
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats) (idx : Nat)
    {cl : ProtocolC.VerifiedReplay.CheckedLine} {st : LineStats}
    (h : analyzeDedAux store stats idx false dag = some (cl, st)) :
    st.noShadow = false := by
  induction dag generalizing store stats idx with
  | nil => simp [analyzeDedAux] at h
  | cons s rest ih =>
      cases rest with
      | nil =>
          simp only [analyzeDedAux] at h
          split at h; rotate_left; · cases h
          cases hs : ProtocolC.VerifiedReplay.checkStep store idx s <;> rw [hs] at h; · cases h
          rename_i cl0; simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [analyzeStep_noShadow_eq]
      | cons s2 rest' =>
          simp only [analyzeDedAux] at h
          split at h; rotate_left; · cases h
          cases hs : ProtocolC.VerifiedReplay.checkStep store idx s <;> rw [hs] at h; · cases h
          rename_i cl0; dsimp only at h
          have hns : (analyzeStep store stats s cl0 false).noShadow = false := by simp [analyzeStep_noShadow_eq]
          rw [hns] at h
          exact ih _ _ _ h

theorem analyzeDedAux_implies_checkLinesNoShadowAux
    (dag : List ProtocolC.VerifiedReplay.DedStep)
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (bstore : ProtocolC.VerifiedReplay.PTree BTree)
    (hB : ∀ i l, store.get i = some l → bstore.get i = some (BTree.ofFormula l.formula))
    (idx : Nat) {cl : ProtocolC.VerifiedReplay.CheckedLine} {st : LineStats}
    (h : analyzeDedAux store stats idx true dag = some (cl, st))
    (hns : st.noShadow = true) :
    checkLinesNoShadowAux bstore idx dag = true := by
  induction dag generalizing store stats bstore idx with
  | nil => simp [analyzeDedAux] at h
  | cons s rest ih =>
      cases rest with
      | nil =>
          simp only [analyzeDedAux] at h
          split at h; rotate_left; · cases h
          rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          cases hs : ProtocolC.VerifiedReplay.checkStep store idx s <;> rw [hs] at h; · cases h
          rename_i cl0; simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [analyzeStep_noShadow_eq] at hns
          simp only [Bool.true_and, Bool.and_eq_true] at hns
          have hbt := btreeStep_of_analyzeStep hB hcond.2 hs hns.1 hns.2
          simp [checkLinesNoShadowAux, hcond.1, hbt]
      | cons s2 rest' =>
          simp only [analyzeDedAux] at h
          split at h; rotate_left; · cases h
          rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          cases hs : ProtocolC.VerifiedReplay.checkStep store idx s <;> rw [hs] at h; · cases h
          rename_i cl0; dsimp only at h
          cases hns0 : (analyzeStep store stats s cl0 true).noShadow with
          | false =>
              rw [hns0] at h
              have := analyzeDedAux_noShadow_false_stays (s2 :: rest') _ _ _ h
              rw [hns] at this; cases this
          | true =>
              rw [hns0] at h
              rw [analyzeStep_noShadow_eq] at hns0
              simp only [Bool.true_and, Bool.and_eq_true] at hns0
              have hbt := btreeStep_of_analyzeStep hB hcond.2 hs hns0.1 hns0.2
              simp only [checkLinesNoShadowAux, hcond.1, ↓reduceIte, hbt]
              apply ih (store.set idx cl0) _ (bstore.set idx (BTree.ofFormula cl0.formula)) _ (idx + 1) h
              intro i l hi
              by_cases heq : i = idx
              · subst heq
                rw [ProtocolC.VerifiedReplay.PTree.get_set_eq store hcond.1] at hi
                injection hi with hEq; subst hEq
                exact ProtocolC.VerifiedReplay.PTree.get_set_eq bstore hcond.1 (BTree.ofFormula cl0.formula)
              · rw [ProtocolC.VerifiedReplay.PTree.get_set_ne store hcond.1 (Ne.symm heq)] at hi
                rw [ProtocolC.VerifiedReplay.PTree.get_set_ne bstore hcond.1 (Ne.symm heq)]
                exact hB i l hi

theorem analyzeDed_implies_checkLinesNoShadow
    {dag : ProtocolC.VerifiedReplay.DedDAG} {f : ProtocolC.VerifiedReplay.Formula} {st : LineStats}
    (h : analyzeDed dag = some (f, st)) (hns : st.noShadow = true) :
    checkLinesNoShadow dag = true := by
  unfold analyzeDed at h
  cases haux : analyzeDedAux .empty .empty 0 true dag with
  | none => rw [haux] at h; cases h
  | some p =>
      rcases p with ⟨cl, st0⟩
      rw [haux] at h; dsimp only at h
      split at h; rotate_left; · cases h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact analyzeDedAux_implies_checkLinesNoShadowAux dag .empty .empty .empty
        (fun i l hi => by simp [ProtocolC.VerifiedReplay.PTree.get_empty] at hi) 0 haux hns

/-! ### 6. Zero-Reduction Symbolic Binary Conjunction Join (`conj2Dag`) -/

def conj2Dag (a b : ProtocolC.VerifiedReplay.Formula) : ProtocolC.VerifiedReplay.DedDAG :=
  [.hyp a, .hyp b, .both 0 1, .intro 1 2, .intro 0 3]

def conj2Stats (la lb na nb : Nat) : LineStats :=
  let cw0 := na + 2
  let mw0 := max cw0 la
  let cw1 := nb + 2
  let mw1 := max cw1 lb
  let cw2 := cw0 + cw1
  let mw2 := max cw2 (max (1 + la + lb) (max mw0 mw1))
  let mw3 := max cw2 (max (1 + lb + (1 + la + lb)) mw2)
  let mw4 := max cw2 (max (1 + la + (1 + lb + (1 + la + lb))) mw3)
  ⟨5, cw2, mw4, true⟩

theorem analyzeDed_conj2
    (a b : ProtocolC.VerifiedReplay.Formula) {la lb na nb : Nat}
    (hla : vrAsciiLen a = la) (hlb : vrAsciiLen b = lb)
    (hna : vrNnfLen a .neg = na) (hnb : vrNnfLen b .neg = nb)
    (hnsa : vrFormNoShadow a = true) (hnsb : vrFormNoShadow b = true) :
    analyzeDed (conj2Dag a b) =
      some (ProtocolC.VerifiedReplay.impChain [a, b] (.and a b), conj2Stats la lb na nb) := by
  apply analyzeFused_sound
  simp only [vrFormNoShadow] at hnsa hnsb
  simp only [analyzeFused, analyzeFusedAux, conj2Dag, fusedStep, fget, fset,
             QTree.setAux, QTree.getAux, forceNatK_eq, forceQK_eq,
             hla, hlb, hna, hnb,
             vrFormNoShadow, vrFormNoShadowDirect,
             ProtocolC.VerifiedReplay.impChain, conj2Stats]
  simp [vrFormNoShadowDirect, mergeFA, eraseFA, hasAIdx, hnsa, hnsb]


theorem analyzeDedAux_implies_checkDedAux_and_arith
    (dag : List ProtocolC.VerifiedReplay.DedStep)
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (idx : Nat) (allNS : Bool)
    {cl : ProtocolC.VerifiedReplay.CheckedLine} {st : LineStats}
    (h : analyzeDedAux store stats idx allNS dag = some (cl, st)) :
    ProtocolC.VerifiedReplay.checkDedAux store idx dag = some cl ∧ dag.all stepArithInd = true := by
  induction dag generalizing store stats idx allNS with
  | nil => simp [analyzeDedAux] at h
  | cons s rest ih =>
      cases rest with
      | nil =>
          simp only [analyzeDedAux] at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            cases hs : ProtocolC.VerifiedReplay.checkStep store idx s with
            | none => rw [hs] at h; cases h
            | some cl0 =>
                rw [hs] at h; injection h with hpair
                have hcl : cl0 = cl := congrArg Prod.fst hpair
                subst hcl
                simp [ProtocolC.VerifiedReplay.checkDedAux, hcond.1, hcond.2, hs]
          · cases h
      | cons s2 rest' =>
          simp only [analyzeDedAux] at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            cases hs : ProtocolC.VerifiedReplay.checkStep store idx s with
            | none => rw [hs] at h; cases h
            | some cl0 =>
                rw [hs] at h
                have ⟨hcd, har⟩ := ih (store.set idx cl0) _ (idx + 1) _ h
                exact ⟨by simp [ProtocolC.VerifiedReplay.checkDedAux, hcond.1, hs, hcd],
                       by simp [hcond.2, har]⟩
          · cases h

theorem analyzeDed_implies_checkDed
    {dag : ProtocolC.VerifiedReplay.DedDAG} {f : ProtocolC.VerifiedReplay.Formula} {st : LineStats}
    (h : analyzeDed dag = some (f, st)) :
    ProtocolC.VerifiedReplay.checkDed dag = some f := by
  unfold analyzeDed at h
  cases haux : analyzeDedAux .empty .empty 0 true dag with
  | none => rw [haux] at h; cases h
  | some p =>
      rcases p with ⟨cl, st0⟩
      rw [haux] at h; dsimp only at h
      have hcd := (analyzeDedAux_implies_checkDedAux_and_arith dag .empty .empty 0 true haux).1
      simp only [ProtocolC.VerifiedReplay.checkDed, hcd]
      cases hemp : cl.assumps.isEmpty with
      | false => simp [hemp] at h
      | true =>
          simp only [hemp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
          exact h.1

theorem analyzeDed_implies_dagArithInd
    {dag : ProtocolC.VerifiedReplay.DedDAG} {f : ProtocolC.VerifiedReplay.Formula} {st : LineStats}
    (h : analyzeDed dag = some (f, st)) :
    dagArithInd dag = true := by
  unfold analyzeDed at h
  cases haux : analyzeDedAux .empty .empty 0 true dag with
  | none => rw [haux] at h; cases h
  | some p =>
      exact (analyzeDedAux_implies_checkDedAux_and_arith dag .empty .empty 0 true haux).2

theorem analyzeDedAux_implies_vrFormNoShadow
    (dag : List ProtocolC.VerifiedReplay.DedStep)
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (idx : Nat) (allNS : Bool)
    {cl : ProtocolC.VerifiedReplay.CheckedLine} {st : LineStats}
    (h : analyzeDedAux store stats idx allNS dag = some (cl, st))
    (hns : st.noShadow = true) :
    vrFormNoShadow cl.formula = true := by
  induction dag generalizing store stats idx allNS with
  | nil => simp [analyzeDedAux] at h
  | cons s rest ih =>
      cases rest with
      | nil =>
          simp only [analyzeDedAux] at h
          split at h; rotate_left; · cases h
          cases hs : ProtocolC.VerifiedReplay.checkStep store idx s <;> rw [hs] at h; · cases h
          rename_i cl0; simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [analyzeStep_noShadow_eq] at hns
          simp only [Bool.and_eq_true] at hns
          exact hns.1.2
      | cons s2 rest' =>
          simp only [analyzeDedAux] at h
          split at h; rotate_left; · cases h
          cases hs : ProtocolC.VerifiedReplay.checkStep store idx s <;> rw [hs] at h; · cases h
          exact ih _ _ _ _ h

theorem analyzeDed_implies_vrFormNoShadow
    {dag : ProtocolC.VerifiedReplay.DedDAG} {f : ProtocolC.VerifiedReplay.Formula} {st : LineStats}
    (h : analyzeDed dag = some (f, st)) (hns : st.noShadow = true) :
    vrFormNoShadow f = true := by
  unfold analyzeDed at h
  cases haux : analyzeDedAux .empty .empty 0 true dag with
  | none => rw [haux] at h; cases h
  | some p =>
      rcases p with ⟨cl, st0⟩
      rw [haux] at h; dsimp only at h
      split at h; rotate_left; · cases h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact analyzeDedAux_implies_vrFormNoShadow dag .empty .empty 0 true haux hns

theorem vrFormNoShadow_of_impChain {ps : List ProtocolC.VerifiedReplay.Formula}
    {t : ProtocolC.VerifiedReplay.Formula}
    (h : vrFormNoShadow (ProtocolC.VerifiedReplay.impChain ps t) = true) :
    vrFormNoShadow t = true := by
  induction ps with
  | nil => exact h
  | cons a rest ih =>
      unfold vrFormNoShadow at h
      simp only [ProtocolC.VerifiedReplay.impChain, vrFormNoShadowDirect, Bool.and_eq_true] at h
      exact ih h.2

/-! ### 7. Shared Interned AST Pool (`Term` and `Formula`) -/

def e1820_t0 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))
def e1820_t1 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0))))))))))))))))))))))))
def e1820_t2 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t1))))))))))))))))))))))))
def e1820_t3 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t2))))))))))))))))))))))))
def e1820_t4 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t3))))))))))))))))))))))))
def e1820_t5 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t4))))))))))))))))))))))))
def e1820_t6 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t5))))))))))))))))))))))))
def e1820_t7 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t6)))))))
def e1820_t8 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0)))))))))
def e1820_t9 : ProtocolC.VerifiedReplay.Term := (.add e1820_t8 (.mul (.mul (.var 80513) (.var 80513)) (.succ (.var 80511))))
def e1820_t10 : ProtocolC.VerifiedReplay.Term := (.mul (.var 80513) (.var 80513))
def e1820_t11 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t10 (.succ (.var 80512)))
def e1820_t12 : ProtocolC.VerifiedReplay.Term := (.add e1820_t8 e1820_t11)
def e1820_t13 : ProtocolC.VerifiedReplay.Term := (.add e1820_t12 (.var 80515))
def e1820_t14 : ProtocolC.VerifiedReplay.Term := (.add e1820_t9 (.var 80514))
def e1820_t15 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t0)))) (.add (.mul (.add (.var 0) .zero) (.add (.var 0) .zero)) (.var 0)))
def e1820_t16 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.var 0))
def e1820_t17 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t5)))))))))))))
def e1820_t18 : ProtocolC.VerifiedReplay.Term := (.add .zero (.var 1))
def e1820_t19 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 0) (.add (.mul e1820_t18 e1820_t18) .zero)) (.add (.var 0) (.add (.mul e1820_t18 e1820_t18) .zero))) (.var 0))
def e1820_t20 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t7))))))))))))))))))))))))
def e1820_t21 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t20))))))))))))))))))))))))
def e1820_t22 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t21))))))))))))))))))))))))
def e1820_t23 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t22))))))))))))))))))))))))
def e1820_t24 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t23))))))))))))))))))))))))
def e1820_t25 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t24))))))))))))))))))))))))
def e1820_t26 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t25))))))))))))))))))))))))
def e1820_t27 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t26))))))))))))))))))))))))
def e1820_t28 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t27))))))))))))))))))))))))
def e1820_t29 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t28))))))))))))))))))))))))
def e1820_t30 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t29))))))))))))))))))))))))
def e1820_t31 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t30))))))))))))))))))))))))
def e1820_t32 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t31))))))))))))))))))))))))
def e1820_t33 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t32)))))))))))))))))
def e1820_t34 : ProtocolC.VerifiedReplay.Term := (.add (.var 1) (.var 2))
def e1820_t35 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t34 e1820_t34)
def e1820_t36 : ProtocolC.VerifiedReplay.Term := (.add e1820_t35 (.var 1))
def e1820_t37 : ProtocolC.VerifiedReplay.Term := (.add (.var 0) e1820_t36)
def e1820_t38 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t37 e1820_t37)
def e1820_t39 : ProtocolC.VerifiedReplay.Term := (.add e1820_t38 (.var 0))
def e1820_t40 : ProtocolC.VerifiedReplay.Term := (.add (.var 4) (.var 5))
def e1820_t41 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t40 e1820_t40)
def e1820_t42 : ProtocolC.VerifiedReplay.Term := (.add e1820_t41 (.var 4))
def e1820_t43 : ProtocolC.VerifiedReplay.Term := (.add (.var 3) e1820_t42)
def e1820_t44 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t43 e1820_t43)
def e1820_t45 : ProtocolC.VerifiedReplay.Term := (.add e1820_t44 (.var 3))
def e1820_t46 : ProtocolC.VerifiedReplay.Term := (.add e1820_t39 e1820_t45)
def e1820_t47 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t46 e1820_t46)
def e1820_t48 : ProtocolC.VerifiedReplay.Term := (.add e1820_t47 e1820_t39)
def e1820_t49 : ProtocolC.VerifiedReplay.Term := (.add e1820_t33 e1820_t48)
def e1820_t50 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t49 e1820_t49)
def e1820_t51 : ProtocolC.VerifiedReplay.Term := (.add e1820_t50 e1820_t33)
def e1820_t52 : ProtocolC.VerifiedReplay.Term := (.add (.var 4) (.var 6))
def e1820_t53 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t52 e1820_t52)
def e1820_t54 : ProtocolC.VerifiedReplay.Term := (.add e1820_t53 (.var 4))
def e1820_t55 : ProtocolC.VerifiedReplay.Term := (.add (.var 3) e1820_t54)
def e1820_t56 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t55 e1820_t55)
def e1820_t57 : ProtocolC.VerifiedReplay.Term := (.add e1820_t56 (.var 3))
def e1820_t58 : ProtocolC.VerifiedReplay.Term := (.add e1820_t39 e1820_t57)
def e1820_t59 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t58 e1820_t58)
def e1820_t60 : ProtocolC.VerifiedReplay.Term := (.add e1820_t59 e1820_t39)
def e1820_t61 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t29))) e1820_t60)
def e1820_t62 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t61 e1820_t61)
def e1820_t63 : ProtocolC.VerifiedReplay.Term := (.add e1820_t62 (.succ (.succ (.succ e1820_t29))))
def e1820_t64 : ProtocolC.VerifiedReplay.Term := (.add (.var 6) (.var 7))
def e1820_t65 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t64 e1820_t64)
def e1820_t66 : ProtocolC.VerifiedReplay.Term := (.add e1820_t65 (.var 6))
def e1820_t67 : ProtocolC.VerifiedReplay.Term := (.add (.var 5) e1820_t66)
def e1820_t68 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t67 e1820_t67)
def e1820_t69 : ProtocolC.VerifiedReplay.Term := (.add e1820_t68 (.var 5))
def e1820_t70 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 e1820_t69)
def e1820_t71 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t70 e1820_t70)
def e1820_t72 : ProtocolC.VerifiedReplay.Term := (.add e1820_t71 e1820_t17)
def e1820_t73 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t32))))))))))))))))
def e1820_t74 : ProtocolC.VerifiedReplay.Term := (.add (.var 4) (.var 7))
def e1820_t75 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t74 e1820_t74)
def e1820_t76 : ProtocolC.VerifiedReplay.Term := (.add e1820_t75 (.var 4))
def e1820_t77 : ProtocolC.VerifiedReplay.Term := (.add (.var 3) e1820_t76)
def e1820_t78 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t77 e1820_t77)
def e1820_t79 : ProtocolC.VerifiedReplay.Term := (.add e1820_t78 (.var 3))
def e1820_t80 : ProtocolC.VerifiedReplay.Term := (.add e1820_t39 e1820_t79)
def e1820_t81 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t80 e1820_t80)
def e1820_t82 : ProtocolC.VerifiedReplay.Term := (.add e1820_t81 e1820_t39)
def e1820_t83 : ProtocolC.VerifiedReplay.Term := (.add e1820_t73 e1820_t82)
def e1820_t84 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t30)))) e1820_t48)
def e1820_t85 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t84 e1820_t84)
def e1820_t86 : ProtocolC.VerifiedReplay.Term := (.add e1820_t85 (.succ (.succ (.succ (.succ e1820_t30)))))
def e1820_t87 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t32))))) e1820_t60)
def e1820_t88 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t87 e1820_t87)
def e1820_t89 : ProtocolC.VerifiedReplay.Term := (.add e1820_t88 (.succ (.succ (.succ (.succ (.succ e1820_t32))))))
def e1820_t90 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0)))))) e1820_t69)
def e1820_t91 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t90 e1820_t90)
def e1820_t92 : ProtocolC.VerifiedReplay.Term := (.add e1820_t91 (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0)))))))
def e1820_t93 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t29))) e1820_t82)
def e1820_t94 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t33))))))))))))))))))))))))
def e1820_t95 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t94)))))))))))))))))))))
def e1820_t96 : ProtocolC.VerifiedReplay.Term := (.add (.var 3) (.var 4))
def e1820_t97 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t96 e1820_t96)
def e1820_t98 : ProtocolC.VerifiedReplay.Term := (.add e1820_t97 (.var 3))
def e1820_t99 : ProtocolC.VerifiedReplay.Term := (.add (.var 2) e1820_t98)
def e1820_t100 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t99 e1820_t99)
def e1820_t101 : ProtocolC.VerifiedReplay.Term := (.add e1820_t100 (.var 2))
def e1820_t102 : ProtocolC.VerifiedReplay.Term := (.add e1820_t16 e1820_t101)
def e1820_t103 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t102 e1820_t102)
def e1820_t104 : ProtocolC.VerifiedReplay.Term := (.add (.var 4) (.succ .zero))
def e1820_t105 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t104 e1820_t104)
def e1820_t106 : ProtocolC.VerifiedReplay.Term := (.add e1820_t105 (.var 4))
def e1820_t107 : ProtocolC.VerifiedReplay.Term := (.add (.var 3) e1820_t106)
def e1820_t108 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t107 e1820_t107)
def e1820_t109 : ProtocolC.VerifiedReplay.Term := (.add e1820_t108 (.var 3))
def e1820_t110 : ProtocolC.VerifiedReplay.Term := (.add e1820_t39 e1820_t109)
def e1820_t111 : ProtocolC.VerifiedReplay.Term := (.add e1820_t73 e1820_t48)
def e1820_t112 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t111 e1820_t111)
def e1820_t113 : ProtocolC.VerifiedReplay.Term := (.add e1820_t73 e1820_t60)
def e1820_t114 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t113 e1820_t113)
def e1820_t115 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 24910) (.var 24911)) (.add (.var 24910) (.var 24911))) (.var 24910))
def e1820_t116 : ProtocolC.VerifiedReplay.Term := (.add (.var 24913) (.var 24914))
def e1820_t117 : ProtocolC.VerifiedReplay.Term := (.add e1820_t115 (.add (.mul (.add (.var 24912) (.add (.mul e1820_t116 e1820_t116) (.var 24913))) (.add (.var 24912) (.add (.mul e1820_t116 e1820_t116) (.var 24913)))) (.var 24912)))
def e1820_t118 : ProtocolC.VerifiedReplay.Term := (.add (.var 24911) (.var 24912))
def e1820_t119 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 24910) (.add (.mul e1820_t118 e1820_t118) (.var 24911))) (.add (.var 24910) (.add (.mul e1820_t118 e1820_t118) (.var 24911)))) (.var 24910))
def e1820_t120 : ProtocolC.VerifiedReplay.Term := (.add (.var 24914) (.var 24915))
def e1820_t121 : ProtocolC.VerifiedReplay.Term := (.add e1820_t119 (.add (.mul (.add (.var 24913) (.add (.mul e1820_t120 e1820_t120) (.var 24914))) (.add (.var 24913) (.add (.mul e1820_t120 e1820_t120) (.var 24914)))) (.var 24913)))
def e1820_t122 : ProtocolC.VerifiedReplay.Term := (.add (.var 24914) (.var 24916))
def e1820_t123 : ProtocolC.VerifiedReplay.Term := (.add e1820_t119 (.add (.mul (.add (.var 24913) (.add (.mul e1820_t122 e1820_t122) (.var 24914))) (.add (.var 24913) (.add (.mul e1820_t122 e1820_t122) (.var 24914)))) (.var 24913)))
def e1820_t124 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t30)))) (.add (.mul e1820_t123 e1820_t123) e1820_t119))
def e1820_t125 : ProtocolC.VerifiedReplay.Term := (.add (.var 24914) (.var 24917))
def e1820_t126 : ProtocolC.VerifiedReplay.Term := (.add e1820_t119 (.add (.mul (.add (.var 24913) (.add (.mul e1820_t125 e1820_t125) (.var 24914))) (.add (.var 24913) (.add (.mul e1820_t125 e1820_t125) (.var 24914)))) (.var 24913)))
def e1820_t127 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t32))))) (.add (.mul e1820_t126 e1820_t126) e1820_t119))
def e1820_t128 : ProtocolC.VerifiedReplay.Term := (.add (.var 24916) (.add (.mul (.add (.var 24917) .zero) (.add (.var 24917) .zero)) (.var 24917)))
def e1820_t129 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0)))))) (.add (.mul e1820_t128 e1820_t128) (.var 24916)))
def e1820_t130 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t0)))) (.add (.mul (.add (.var 24915) .zero) (.add (.var 24915) .zero)) (.var 24915)))
def e1820_t131 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add .zero .zero) (.add .zero .zero)) .zero)
def e1820_t132 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul (.add (.var 24915) e1820_t131) (.add (.var 24915) e1820_t131)) (.var 24915)))
def e1820_t133 : ProtocolC.VerifiedReplay.Term := (.add (.var 24914) .zero)
def e1820_t134 : ProtocolC.VerifiedReplay.Term := (.add e1820_t119 (.add (.mul (.add (.var 24913) (.add (.mul e1820_t133 e1820_t133) (.var 24914))) (.add (.var 24913) (.add (.mul e1820_t133 e1820_t133) (.var 24914)))) (.var 24913)))
def e1820_t135 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t29))) (.add (.mul e1820_t134 e1820_t134) e1820_t119))
def e1820_t136 : ProtocolC.VerifiedReplay.Term := (.add (.var 24914) (.succ .zero))
def e1820_t137 : ProtocolC.VerifiedReplay.Term := (.add e1820_t119 (.add (.mul (.add (.var 24913) (.add (.mul e1820_t136 e1820_t136) (.var 24914))) (.add (.var 24913) (.add (.mul e1820_t136 e1820_t136) (.var 24914)))) (.var 24913)))
def e1820_t138 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t3)))))))))
def e1820_t139 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add .zero (.var 0)) (.add .zero (.var 0))) .zero)
def e1820_t140 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t1))))))))))))
def e1820_t141 : ProtocolC.VerifiedReplay.Term := (.add (.var 0) (.add (.mul (.add (.var 1) (.var 0)) (.add (.var 1) (.var 0))) (.var 1)))
def e1820_t142 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.succ (.var 0)) (.var 2)) (.add (.succ (.var 0)) (.var 2))) (.succ (.var 0)))
def e1820_t143 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
def e1820_t144 : ProtocolC.VerifiedReplay.Term := (.add e1820_t143 (.add (.mul (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0))) (.var 0)))
def e1820_t145 : ProtocolC.VerifiedReplay.Term := (.add (.var 2) (.var 2))
def e1820_t146 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t2)) (.add (.mul (.add e1820_t16 (.add (.mul e1820_t145 e1820_t145) (.var 2))) (.add e1820_t16 (.add (.mul e1820_t145 e1820_t145) (.var 2)))) e1820_t16))
def e1820_t147 : ProtocolC.VerifiedReplay.Term := (.add (.var 2) (.var 3))
def e1820_t148 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t147 e1820_t147)
def e1820_t149 : ProtocolC.VerifiedReplay.Term := (.add e1820_t148 (.var 2))
def e1820_t150 : ProtocolC.VerifiedReplay.Term := (.add e1820_t16 e1820_t149)
def e1820_t151 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t150 e1820_t150)
def e1820_t152 : ProtocolC.VerifiedReplay.Term := (.add e1820_t151 e1820_t16)
def e1820_t153 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t140))))))))))
def e1820_t154 : ProtocolC.VerifiedReplay.Term := (.add (.var 2) (.var 4))
def e1820_t155 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t154 e1820_t154)
def e1820_t156 : ProtocolC.VerifiedReplay.Term := (.add e1820_t155 (.var 2))
def e1820_t157 : ProtocolC.VerifiedReplay.Term := (.add e1820_t16 e1820_t156)
def e1820_t158 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.var 1)) (.var 3))
def e1820_t159 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t158 e1820_t158)
def e1820_t160 : ProtocolC.VerifiedReplay.Term := (.add e1820_t159 (.succ (.var 1)))
def e1820_t161 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 0) e1820_t160) (.add (.var 0) e1820_t160)) (.var 0))
def e1820_t162 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t0) (.add (.mul (.add (.var 0) (.succ (.var 0))) (.add (.var 0) (.succ (.var 0)))) (.var 0)))
def e1820_t163 : ProtocolC.VerifiedReplay.Term := (.add (.var 1) (.var 3))
def e1820_t164 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t163 e1820_t163)
def e1820_t165 : ProtocolC.VerifiedReplay.Term := (.add e1820_t164 (.var 1))
def e1820_t166 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0)))))) (.add (.mul (.add (.var 0) e1820_t165) (.add (.var 0) e1820_t165)) (.var 0)))
def e1820_t167 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t7))))))))))
def e1820_t168 : ProtocolC.VerifiedReplay.Term := (.add (.var 0) (.add (.mul (.add (.var 1) .zero) (.add (.var 1) .zero)) (.var 1)))
def e1820_t169 : ProtocolC.VerifiedReplay.Term := (.add e1820_t140 (.add (.mul (.add .zero e1820_t131) (.add .zero e1820_t131)) .zero))
def e1820_t170 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.succ .zero) .zero) (.add (.succ .zero) .zero)) (.succ .zero))
def e1820_t171 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add .zero (.succ .zero)) (.add .zero (.succ .zero))) .zero)
def e1820_t172 : ProtocolC.VerifiedReplay.Term := (.add e1820_t140 (.add (.mul (.add (.succ .zero) e1820_t171) (.add (.succ .zero) e1820_t171)) (.succ .zero)))
def e1820_t173 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t0))) (.add (.mul (.add (.succ (.succ .zero)) (.succ .zero)) (.add (.succ (.succ .zero)) (.succ .zero))) (.succ (.succ .zero))))
def e1820_t174 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.succ .zero) (.succ (.succ .zero))) (.add (.succ .zero) (.succ (.succ .zero)))) (.succ .zero))
def e1820_t175 : ProtocolC.VerifiedReplay.Term := (.add e1820_t140 (.add (.mul (.add (.succ (.succ .zero)) e1820_t174) (.add (.succ (.succ .zero)) e1820_t174)) (.succ (.succ .zero))))
def e1820_t176 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ .zero))) (.succ (.succ .zero)))
def e1820_t177 : ProtocolC.VerifiedReplay.Term := (.add (.mul e1820_t176 e1820_t176) (.succ (.succ (.succ .zero))))
def e1820_t178 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ .zero)) (.succ (.succ (.succ .zero))))
def e1820_t179 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ .zero))) (.add (.mul e1820_t178 e1820_t178) (.succ (.succ .zero))))
def e1820_t180 : ProtocolC.VerifiedReplay.Term := (.add e1820_t140 (.add (.mul e1820_t179 e1820_t179) (.succ (.succ (.succ .zero)))))
def e1820_t181 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero))))
def e1820_t182 : ProtocolC.VerifiedReplay.Term := (.add (.mul e1820_t181 e1820_t181) (.succ (.succ (.succ (.succ .zero)))))
def e1820_t183 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ (.succ .zero)))))
def e1820_t184 : ProtocolC.VerifiedReplay.Term := (.add (.mul e1820_t183 e1820_t183) (.succ (.succ (.succ (.succ .zero)))))
def e1820_t185 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ .zero)))) (.add (.mul (.add .zero (.succ (.succ (.succ (.succ .zero))))) (.add .zero (.succ (.succ (.succ (.succ .zero)))))) .zero))
def e1820_t186 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t140))) (.add (.mul e1820_t185 e1820_t185) (.succ (.succ (.succ (.succ .zero))))))
def e1820_t187 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.succ (.succ (.succ (.succ .zero)))) .zero) (.add (.succ (.succ (.succ (.succ .zero)))) .zero)) (.succ (.succ (.succ (.succ .zero)))))
def e1820_t188 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t2)) (.add (.mul (.add e1820_t187 e1820_t184) (.add e1820_t187 e1820_t184)) e1820_t187))
def e1820_t189 : ProtocolC.VerifiedReplay.Term := (.add e1820_t153 (.add (.mul (.add e1820_t187 e1820_t182) (.add e1820_t187 e1820_t182)) e1820_t187))
def e1820_t190 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ .zero)))) (.add (.mul (.add (.succ .zero) (.succ (.succ (.succ .zero)))) (.add (.succ .zero) (.succ (.succ (.succ .zero))))) (.succ .zero)))
def e1820_t191 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t140))) (.add (.mul e1820_t190 e1820_t190) (.succ (.succ (.succ (.succ .zero))))))
def e1820_t192 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ .zero)))) (.succ .zero))
def e1820_t193 : ProtocolC.VerifiedReplay.Term := (.add (.mul e1820_t192 e1820_t192) (.succ (.succ (.succ (.succ .zero)))))
def e1820_t194 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ .zero))) (.succ (.succ (.succ .zero))))
def e1820_t195 : ProtocolC.VerifiedReplay.Term := (.add e1820_t193 (.add (.mul e1820_t194 e1820_t194) (.succ (.succ (.succ .zero)))))
def e1820_t196 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t2)) (.add (.mul e1820_t195 e1820_t195) e1820_t193))
def e1820_t197 : ProtocolC.VerifiedReplay.Term := (.add e1820_t153 (.add (.mul (.add e1820_t193 e1820_t177) (.add e1820_t193 e1820_t177)) e1820_t193))
def e1820_t198 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ .zero)))) (.add (.mul (.add (.succ (.succ .zero)) (.succ (.succ .zero))) (.add (.succ (.succ .zero)) (.succ (.succ .zero)))) (.succ (.succ .zero))))
def e1820_t199 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t140))) (.add (.mul e1820_t198 e1820_t198) (.succ (.succ (.succ (.succ .zero))))))
def e1820_t200 : ProtocolC.VerifiedReplay.Term := (.add e1820_t167 (.add (.mul (.add .zero e1820_t170) (.add .zero e1820_t170)) .zero))
def e1820_t201 : ProtocolC.VerifiedReplay.Term := (.add e1820_t167 (.add (.mul (.add (.succ .zero) e1820_t131) (.add (.succ .zero) e1820_t131)) (.succ .zero)))
def e1820_t202 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.succ (.succ .zero)) .zero) (.add (.succ (.succ .zero)) .zero)) (.succ (.succ .zero)))
def e1820_t203 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0)))))) (.add (.mul (.add (.succ (.succ (.succ (.succ .zero)))) e1820_t202) (.add (.succ (.succ (.succ (.succ .zero)))) e1820_t202)) (.succ (.succ (.succ (.succ .zero))))))
def e1820_t204 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t140)))))))
def e1820_t205 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t153) (.add (.mul e1820_t157 e1820_t157) e1820_t16))
def e1820_t206 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t2)))))))))))))
def e1820_t207 : ProtocolC.VerifiedReplay.Term := (.add (.var 4) (.var 3))
def e1820_t208 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t207 e1820_t207)
def e1820_t209 : ProtocolC.VerifiedReplay.Term := (.add e1820_t208 (.var 4))
def e1820_t210 : ProtocolC.VerifiedReplay.Term := (.add (.var 3) e1820_t209)
def e1820_t211 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t210 e1820_t210)
def e1820_t212 : ProtocolC.VerifiedReplay.Term := (.add e1820_t211 (.var 3))
def e1820_t213 : ProtocolC.VerifiedReplay.Term := (.add e1820_t206 (.add (.mul (.add e1820_t39 e1820_t212) (.add e1820_t39 e1820_t212)) e1820_t39))
def e1820_t214 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t167)))))))
def e1820_t215 : ProtocolC.VerifiedReplay.Term := (.add (.var 4) .zero)
def e1820_t216 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t215 e1820_t215)
def e1820_t217 : ProtocolC.VerifiedReplay.Term := (.add e1820_t216 (.var 4))
def e1820_t218 : ProtocolC.VerifiedReplay.Term := (.add (.var 3) e1820_t217)
def e1820_t219 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t218 e1820_t218)
def e1820_t220 : ProtocolC.VerifiedReplay.Term := (.add e1820_t219 (.var 3))
def e1820_t221 : ProtocolC.VerifiedReplay.Term := (.add e1820_t214 (.add (.mul (.add e1820_t39 e1820_t220) (.add e1820_t39 e1820_t220)) e1820_t39))
def e1820_t222 : ProtocolC.VerifiedReplay.Term := (.add e1820_t214 e1820_t48)
def e1820_t223 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t222 e1820_t222)
def e1820_t224 : ProtocolC.VerifiedReplay.Term := (.add (.var 5) (.var 6))
def e1820_t225 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t224 e1820_t224)
def e1820_t226 : ProtocolC.VerifiedReplay.Term := (.add e1820_t225 (.var 5))
def e1820_t227 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t0) e1820_t226)
def e1820_t228 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t227 e1820_t227)
def e1820_t229 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t167)))))) e1820_t60)
def e1820_t230 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t30))) e1820_t48)
def e1820_t231 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t230 e1820_t230)
def e1820_t232 : ProtocolC.VerifiedReplay.Term := (.add e1820_t231 (.succ (.succ (.succ e1820_t30))))
def e1820_t233 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t94))))))))))))))))))
def e1820_t234 : ProtocolC.VerifiedReplay.Term := (.add e1820_t233 e1820_t60)
def e1820_t235 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t234 e1820_t234)
def e1820_t236 : ProtocolC.VerifiedReplay.Term := (.add e1820_t235 e1820_t233)
def e1820_t237 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t30))))) e1820_t82)
def e1820_t238 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t30))))) e1820_t48)
def e1820_t239 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t238 e1820_t238)
def e1820_t240 : ProtocolC.VerifiedReplay.Term := (.add e1820_t239 (.succ (.succ (.succ (.succ (.succ e1820_t30))))))
def e1820_t241 : ProtocolC.VerifiedReplay.Term := (.add e1820_t204 e1820_t69)
def e1820_t242 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t241 e1820_t241)
def e1820_t243 : ProtocolC.VerifiedReplay.Term := (.add e1820_t242 e1820_t204)
def e1820_t244 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t30)))) e1820_t82)
def e1820_t245 : ProtocolC.VerifiedReplay.Term := (.add e1820_t206 e1820_t48)
def e1820_t246 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t245 e1820_t245)
def e1820_t247 : ProtocolC.VerifiedReplay.Term := (.add e1820_t246 e1820_t206)
def e1820_t248 : ProtocolC.VerifiedReplay.Term := (.add e1820_t206 e1820_t60)
def e1820_t249 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t248 e1820_t248)
def e1820_t250 : ProtocolC.VerifiedReplay.Term := (.add e1820_t249 e1820_t206)
def e1820_t251 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t32))))) e1820_t82)
def e1820_t252 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 24920) (.var 24921)) (.add (.var 24920) (.var 24921))) (.var 24920))
def e1820_t253 : ProtocolC.VerifiedReplay.Term := (.add (.var 24923) (.var 24924))
def e1820_t254 : ProtocolC.VerifiedReplay.Term := (.add e1820_t252 (.add (.mul (.add (.var 24922) (.add (.mul e1820_t253 e1820_t253) (.var 24923))) (.add (.var 24922) (.add (.mul e1820_t253 e1820_t253) (.var 24923)))) (.var 24922)))
def e1820_t255 : ProtocolC.VerifiedReplay.Term := (.add (.var 24921) (.var 24922))
def e1820_t256 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 24920) (.add (.mul e1820_t255 e1820_t255) (.var 24921))) (.add (.var 24920) (.add (.mul e1820_t255 e1820_t255) (.var 24921)))) (.var 24920))
def e1820_t257 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) (.var 24925))
def e1820_t258 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) (.add (.mul e1820_t257 e1820_t257) (.var 24924))) (.add (.var 24923) (.add (.mul e1820_t257 e1820_t257) (.var 24924)))) (.var 24923)))
def e1820_t259 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) (.var 24926))
def e1820_t260 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) (.add (.mul e1820_t259 e1820_t259) (.var 24924))) (.add (.var 24923) (.add (.mul e1820_t259 e1820_t259) (.var 24924)))) (.var 24923)))
def e1820_t261 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t30))) (.add (.mul e1820_t260 e1820_t260) e1820_t256))
def e1820_t262 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) (.var 24927))
def e1820_t263 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) (.add (.mul e1820_t262 e1820_t262) (.var 24924))) (.add (.var 24923) (.add (.mul e1820_t262 e1820_t262) (.var 24924)))) (.var 24923)))
def e1820_t264 : ProtocolC.VerifiedReplay.Term := (.add (.var 24926) (.add (.mul (.add (.var 24927) (.var 24928)) (.add (.var 24927) (.var 24928))) (.var 24927)))
def e1820_t265 : ProtocolC.VerifiedReplay.Term := (.add (.var 24923) (.add (.mul (.add (.var 24923) (.var 24929)) (.add (.var 24923) (.var 24929))) (.var 24923)))
def e1820_t266 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.var 24928)) (.add (.mul (.add (.var 24929) (.succ (.var 24930))) (.add (.var 24929) (.succ (.var 24930)))) (.var 24929)))
def e1820_t267 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t140))) (.add (.mul e1820_t266 e1820_t266) (.succ (.var 24928))))
def e1820_t268 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t1)) (.add (.mul (.add (.var 24930) (.var 24931)) (.add (.var 24930) (.var 24931))) (.var 24930)))
def e1820_t269 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) (.var 24928))
def e1820_t270 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) (.add (.mul e1820_t269 e1820_t269) (.var 24924))) (.add (.var 24923) (.add (.mul e1820_t269 e1820_t269) (.var 24924)))) (.var 24923)))
def e1820_t271 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t30))))) (.add (.mul e1820_t270 e1820_t270) e1820_t256))
def e1820_t272 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) .zero)
def e1820_t273 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t272 e1820_t272)
def e1820_t274 : ProtocolC.VerifiedReplay.Term := (.add e1820_t273 (.var 24924))
def e1820_t275 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) e1820_t274) (.add (.var 24923) e1820_t274)) (.var 24923)))
def e1820_t276 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) (.succ .zero))
def e1820_t277 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) (.add (.mul e1820_t276 e1820_t276) (.var 24924))) (.add (.var 24923) (.add (.mul e1820_t276 e1820_t276) (.var 24924)))) (.var 24923)))
def e1820_t278 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t167)))))) (.add (.mul e1820_t277 e1820_t277) e1820_t256))
def e1820_t279 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 24928) (.var 24928)) (.add (.var 24928) (.var 24928))) (.var 24928))
def e1820_t280 : ProtocolC.VerifiedReplay.Term := (.add (.var 24928) (.add (.mul (.add .zero (.var 24928)) (.add .zero (.var 24928))) .zero))
def e1820_t281 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 24928) .zero) (.add (.var 24928) .zero)) (.var 24928))
def e1820_t282 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t2)) (.add (.mul (.add e1820_t281 e1820_t279) (.add e1820_t281 e1820_t279)) e1820_t281))
def e1820_t283 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 24928) (.succ (.var 24928))) (.add (.var 24928) (.succ (.var 24928)))) (.var 24928))
def e1820_t284 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t153) (.add (.mul (.add e1820_t281 e1820_t283) (.add e1820_t281 e1820_t283)) e1820_t281))
def e1820_t285 : ProtocolC.VerifiedReplay.Term := (.add (.var 24928) (.add (.mul (.add (.succ .zero) (.succ (.var 24928))) (.add (.succ .zero) (.succ (.var 24928)))) (.succ .zero)))
def e1820_t286 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) (.succ (.var 24928)))
def e1820_t287 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) (.add (.mul e1820_t286 e1820_t286) (.var 24924))) (.add (.var 24923) (.add (.mul e1820_t286 e1820_t286) (.var 24924)))) (.var 24923)))
def e1820_t288 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t30)))) (.add (.mul e1820_t287 e1820_t287) e1820_t256))
def e1820_t289 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) (.var 24923))
def e1820_t290 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t289 e1820_t289)
def e1820_t291 : ProtocolC.VerifiedReplay.Term := (.add e1820_t290 (.var 24924))
def e1820_t292 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) e1820_t291) (.add (.var 24923) e1820_t291)) (.var 24923)))
def e1820_t293 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) (.var 24929))
def e1820_t294 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) (.add (.mul e1820_t293 e1820_t293) (.var 24924))) (.add (.var 24923) (.add (.mul e1820_t293 e1820_t293) (.var 24924)))) (.var 24923)))
def e1820_t295 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t32))))) (.add (.mul e1820_t294 e1820_t294) e1820_t256))
def e1820_t296 : ProtocolC.VerifiedReplay.Term := (.add (.var 24930) (.add (.mul (.add (.var 24931) .zero) (.add (.var 24931) .zero)) (.var 24931)))
def e1820_t297 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t1)) (.add (.mul (.add (.succ (.var 24930)) .zero) (.add (.succ (.var 24930)) .zero)) (.succ (.var 24930))))
def e1820_t298 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.var 24928)) (.add (.mul (.add (.var 24929) .zero) (.add (.var 24929) .zero)) (.var 24929)))
def e1820_t299 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0)))))) (.add (.mul e1820_t298 e1820_t298) (.succ (.var 24928))))
def e1820_t300 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t0)))) (.add (.mul (.add (.var 24925) .zero) (.add (.var 24925) .zero)) (.var 24925)))
def e1820_t301 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul (.add (.var 24925) e1820_t131) (.add (.var 24925) e1820_t131)) (.var 24925)))
def e1820_t302 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t29))) (.add (.mul e1820_t275 e1820_t275) e1820_t256))
def e1820_t303 : ProtocolC.VerifiedReplay.Term := (.add (.var 2) (.var 0))
def e1820_t304 : ProtocolC.VerifiedReplay.Term := (.add e1820_t2 (.add (.mul (.add e1820_t16 (.add (.mul e1820_t303 e1820_t303) (.var 2))) (.add e1820_t16 (.add (.mul e1820_t303 e1820_t303) (.var 2)))) e1820_t16))
def e1820_t305 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t157 e1820_t157)
def e1820_t306 : ProtocolC.VerifiedReplay.Term := (.add e1820_t305 e1820_t16)
def e1820_t307 : ProtocolC.VerifiedReplay.Term := (.add e1820_t2 e1820_t306)
def e1820_t308 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t307 e1820_t307)
def e1820_t309 : ProtocolC.VerifiedReplay.Term := (.add e1820_t204 e1820_t45)
def e1820_t310 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t309 e1820_t309)
def e1820_t311 : ProtocolC.VerifiedReplay.Term := (.add (.var 2) (.var 5))
def e1820_t312 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t311 e1820_t311)
def e1820_t313 : ProtocolC.VerifiedReplay.Term := (.add e1820_t312 (.var 2))
def e1820_t314 : ProtocolC.VerifiedReplay.Term := (.add e1820_t16 e1820_t313)
def e1820_t315 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t314 e1820_t314)
def e1820_t316 : ProtocolC.VerifiedReplay.Term := (.add e1820_t143 (.add (.mul (.add (.var 80607) (.var 80607)) (.add (.var 80607) (.var 80607))) (.var 80607)))
def e1820_t317 : ProtocolC.VerifiedReplay.Term := (.add (.var 80607) (.add (.mul (.add .zero (.var 80607)) (.add .zero (.var 80607))) .zero))
def e1820_t318 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add .zero (.var 80690)) (.add .zero (.var 80690))) .zero)
def e1820_t319 : ProtocolC.VerifiedReplay.Term := (.add e1820_t204 (.add (.mul (.add (.var 80607) e1820_t318) (.add (.var 80607) e1820_t318)) (.var 80607)))
def e1820_t320 : ProtocolC.VerifiedReplay.Term := (.add (.var 80607) (.add (.mul (.add (.var 80608) (.add (.var 80607) (.var 80608))) (.add (.var 80608) (.add (.var 80607) (.var 80608)))) (.var 80608)))
def e1820_t321 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 80607) (.var 80608)) (.add (.var 80607) (.var 80608))) (.var 80607))
def e1820_t322 : ProtocolC.VerifiedReplay.Term := (.add (.var 80607) (.var 80608))
def e1820_t323 : ProtocolC.VerifiedReplay.Term := (.add e1820_t321 (.add (.mul (.add e1820_t322 e1820_t322) (.add e1820_t322 e1820_t322)) e1820_t322))
def e1820_t324 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t2)) (.add (.mul e1820_t323 e1820_t323) e1820_t321))
def e1820_t325 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add e1820_t322 (.succ e1820_t322)) (.add e1820_t322 (.succ e1820_t322))) e1820_t322)
def e1820_t326 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t153) (.add (.mul (.add e1820_t321 e1820_t325) (.add e1820_t321 e1820_t325)) e1820_t321))
def e1820_t327 : ProtocolC.VerifiedReplay.Term := (.add (.var 80607) (.add (.mul (.add (.succ (.var 80608)) (.succ e1820_t322)) (.add (.succ (.var 80608)) (.succ e1820_t322))) (.succ (.var 80608))))
def e1820_t328 : ProtocolC.VerifiedReplay.Term := (.add (.var 80607) (.add (.mul (.add (.succ (.var 80608)) (.var 80690)) (.add (.succ (.var 80608)) (.var 80690))) (.succ (.var 80608))))
def e1820_t329 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t0)))) (.add (.mul (.add (.var 80609) .zero) (.add (.var 80609) .zero)) (.var 80609)))
def e1820_t330 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul (.add (.var 80609) e1820_t131) (.add (.var 80609) e1820_t131)) (.var 80609)))
def e1820_t331 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul (.add (.var 80609) e1820_t318) (.add (.var 80609) e1820_t318)) (.var 80609)))
def e1820_t332 : ProtocolC.VerifiedReplay.Term := (.add (.var 80609) (.add (.mul (.add (.var 80610) (.mul (.var 80609) (.var 80610))) (.add (.var 80610) (.mul (.var 80609) (.var 80610)))) (.var 80610)))
def e1820_t333 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 80609) (.var 80610)) (.add (.var 80609) (.var 80610))) (.var 80609))
def e1820_t334 : ProtocolC.VerifiedReplay.Term := (.mul (.var 80609) (.var 80610))
def e1820_t335 : ProtocolC.VerifiedReplay.Term := (.add e1820_t333 (.add (.mul (.add e1820_t334 e1820_t334) (.add e1820_t334 e1820_t334)) e1820_t334))
def e1820_t336 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t2)) (.add (.mul e1820_t335 e1820_t335) e1820_t333))
def e1820_t337 : ProtocolC.VerifiedReplay.Term := (.add e1820_t334 (.var 80609))
def e1820_t338 : ProtocolC.VerifiedReplay.Term := (.add e1820_t2 (.add (.mul (.add e1820_t333 (.add (.mul e1820_t337 e1820_t337) e1820_t334)) (.add e1820_t333 (.add (.mul e1820_t337 e1820_t337) e1820_t334))) e1820_t333))
def e1820_t339 : ProtocolC.VerifiedReplay.Term := (.add (.var 80609) e1820_t337)
def e1820_t340 : ProtocolC.VerifiedReplay.Term := (.add e1820_t204 (.add (.mul (.add e1820_t334 (.add (.mul e1820_t339 e1820_t339) (.var 80609))) (.add e1820_t334 (.add (.mul e1820_t339 e1820_t339) (.var 80609)))) e1820_t334))
def e1820_t341 : ProtocolC.VerifiedReplay.Term := (.add e1820_t333 (.add (.mul (.add e1820_t334 e1820_t337) (.add e1820_t334 e1820_t337)) e1820_t334))
def e1820_t342 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t140)) (.add (.mul e1820_t341 e1820_t341) e1820_t333))
def e1820_t343 : ProtocolC.VerifiedReplay.Term := (.add (.var 80609) (.add (.mul (.add (.succ (.var 80610)) e1820_t337) (.add (.succ (.var 80610)) e1820_t337)) (.succ (.var 80610))))
def e1820_t344 : ProtocolC.VerifiedReplay.Term := (.add (.var 80609) (.add (.mul (.add (.succ (.var 80610)) (.var 80690)) (.add (.succ (.var 80610)) (.var 80690))) (.succ (.var 80610))))
def e1820_t345 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t0))) (.add (.mul (.add (.succ (.var 80603)) (.var 80603)) (.add (.succ (.var 80603)) (.var 80603))) (.succ (.var 80603))))
def e1820_t346 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.var 80603)) (.add (.mul (.add (.var 80603) (.succ (.var 80603))) (.add (.var 80603) (.succ (.var 80603)))) (.var 80603)))
def e1820_t347 : ProtocolC.VerifiedReplay.Term := (.add e1820_t140 (.add (.mul e1820_t346 e1820_t346) (.succ (.var 80603))))
def e1820_t348 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t0))) (.add (.mul (.add (.succ (.succ (.var 80603))) (.succ (.var 80603))) (.add (.succ (.succ (.var 80603))) (.succ (.var 80603)))) (.succ (.succ (.var 80603)))))
def e1820_t349 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t1)) (.add (.mul (.add (.succ (.var 80604)) .zero) (.add (.succ (.var 80604)) .zero)) (.succ (.var 80604))))
def e1820_t350 : ProtocolC.VerifiedReplay.Term := (.add e1820_t167 (.add (.mul (.add (.succ (.var 80604)) e1820_t131) (.add (.succ (.var 80604)) e1820_t131)) (.succ (.var 80604))))
def e1820_t351 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t1)) (.add (.mul (.add (.succ (.succ (.var 80604))) .zero) (.add (.succ (.succ (.var 80604))) .zero)) (.succ (.succ (.var 80604)))))
def e1820_t352 : ProtocolC.VerifiedReplay.Term := (.add e1820_t143 (.add (.mul (.add (.var 80606) (.var 80606)) (.add (.var 80606) (.var 80606))) (.var 80606)))
def e1820_t353 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add .zero (.var 80606)) (.add .zero (.var 80606))) .zero)
def e1820_t354 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t140))) (.add (.mul (.add (.var 80606) e1820_t353) (.add (.var 80606) e1820_t353)) (.var 80606)))
def e1820_t355 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t140))) (.add (.mul (.add (.var 80690) e1820_t353) (.add (.var 80690) e1820_t353)) (.var 80690)))
def e1820_t356 : ProtocolC.VerifiedReplay.Term := (.add (.add (.var 80606) (.var 80605)) (.add (.mul (.add (.var 80605) (.var 80606)) (.add (.var 80605) (.var 80606))) (.var 80605)))
def e1820_t357 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t140))) (.add (.mul e1820_t356 e1820_t356) (.add (.var 80606) (.var 80605))))
def e1820_t358 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 80605) (.succ (.var 80606))) (.add (.var 80605) (.succ (.var 80606)))) (.var 80605))
def e1820_t359 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t140))) (.add (.mul (.add (.var 80690) e1820_t358) (.add (.var 80690) e1820_t358)) (.var 80690)))
def e1820_t360 : ProtocolC.VerifiedReplay.Term := (.add (.var 80606) (.succ (.var 80605)))
def e1820_t361 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add e1820_t360 (.var 80605)) (.add e1820_t360 (.var 80605))) e1820_t360)
def e1820_t362 : ProtocolC.VerifiedReplay.Term := (.add e1820_t361 (.add (.mul (.add (.succ (.var 80606)) (.succ (.var 80606))) (.add (.succ (.var 80606)) (.succ (.var 80606)))) (.succ (.var 80606))))
def e1820_t363 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t2)) (.add (.mul e1820_t362 e1820_t362) e1820_t361))
def e1820_t364 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.succ (.var 80606)) (.var 80606)) (.add (.succ (.var 80606)) (.var 80606))) (.succ (.var 80606)))
def e1820_t365 : ProtocolC.VerifiedReplay.Term := (.add e1820_t153 (.add (.mul (.add e1820_t361 e1820_t364) (.add e1820_t361 e1820_t364)) e1820_t361))
def e1820_t366 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t140))) (.add (.mul (.add e1820_t360 e1820_t358) (.add e1820_t360 e1820_t358)) e1820_t360))
def e1820_t367 : ProtocolC.VerifiedReplay.Term := (.add e1820_t360 (.add (.mul (.add (.succ (.var 80605)) (.var 80606)) (.add (.succ (.var 80605)) (.var 80606))) (.succ (.var 80605))))
def e1820_t368 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t140))) (.add (.mul e1820_t367 e1820_t367) e1820_t360))
def e1820_t369 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t2))))))))))
def e1820_t370 : ProtocolC.VerifiedReplay.Term := (.add (.var 4) (.var 0))
def e1820_t371 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t370 e1820_t370)
def e1820_t372 : ProtocolC.VerifiedReplay.Term := (.add e1820_t371 (.var 4))
def e1820_t373 : ProtocolC.VerifiedReplay.Term := (.add (.var 3) e1820_t372)
def e1820_t374 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t373 e1820_t373)
def e1820_t375 : ProtocolC.VerifiedReplay.Term := (.add e1820_t374 (.var 3))
def e1820_t376 : ProtocolC.VerifiedReplay.Term := (.add e1820_t369 (.add (.mul (.add e1820_t39 e1820_t375) (.add e1820_t39 e1820_t375)) e1820_t39))
def e1820_t377 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t167)))))) e1820_t48)
def e1820_t378 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t377 e1820_t377)
def e1820_t379 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t167))))) e1820_t60)
def e1820_t380 : ProtocolC.VerifiedReplay.Term := (.add e1820_t369 e1820_t48)
def e1820_t381 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t380 e1820_t380)
def e1820_t382 : ProtocolC.VerifiedReplay.Term := (.add e1820_t381 e1820_t369)
def e1820_t383 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t29)))))))))
def e1820_t384 : ProtocolC.VerifiedReplay.Term := (.add e1820_t383 e1820_t82)
def e1820_t385 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t167))))) e1820_t48)
def e1820_t386 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t385 e1820_t385)
def e1820_t387 : ProtocolC.VerifiedReplay.Term := (.add e1820_t386 (.succ (.succ (.succ (.succ (.succ e1820_t167))))))
def e1820_t388 : ProtocolC.VerifiedReplay.Term := (.add e1820_t383 e1820_t60)
def e1820_t389 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t388 e1820_t388)
def e1820_t390 : ProtocolC.VerifiedReplay.Term := (.add e1820_t389 e1820_t383)
def e1820_t391 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t3))) e1820_t69)
def e1820_t392 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t391 e1820_t391)
def e1820_t393 : ProtocolC.VerifiedReplay.Term := (.add e1820_t392 (.succ (.succ (.succ e1820_t3))))
def e1820_t394 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t30))) e1820_t82)
def e1820_t395 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ .zero)) (.add (.mul (.add (.succ (.var 24920)) (.var 24926)) (.add (.succ (.var 24920)) (.var 24926))) (.succ (.var 24920))))
def e1820_t396 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t3))) (.add (.mul e1820_t395 e1820_t395) (.succ (.succ .zero))))
def e1820_t397 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) (.succ (.succ .zero)))
def e1820_t398 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) (.add (.mul e1820_t397 e1820_t397) (.var 24924))) (.add (.var 24923) (.add (.mul e1820_t397 e1820_t397) (.var 24924)))) (.var 24923)))
def e1820_t399 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t167))))) (.add (.mul e1820_t398 e1820_t398) e1820_t256))
def e1820_t400 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.succ .zero) (.var 80690)) (.add (.succ .zero) (.var 80690))) (.succ .zero))
def e1820_t401 : ProtocolC.VerifiedReplay.Term := (.add e1820_t204 (.add (.mul (.add (.var 24920) e1820_t400) (.add (.var 24920) e1820_t400)) (.var 24920)))
def e1820_t402 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) (.var 24920))
def e1820_t403 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t402 e1820_t402)
def e1820_t404 : ProtocolC.VerifiedReplay.Term := (.add e1820_t403 (.var 24924))
def e1820_t405 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) e1820_t404) (.add (.var 24923) e1820_t404)) (.var 24923)))
def e1820_t406 : ProtocolC.VerifiedReplay.Term := (.add (.succ .zero) (.succ (.var 24920)))
def e1820_t407 : ProtocolC.VerifiedReplay.Term := (.add (.var 24920) (.add (.mul e1820_t406 e1820_t406) (.succ .zero)))
def e1820_t408 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) (.succ (.var 24920)))
def e1820_t409 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) (.add (.mul e1820_t408 e1820_t408) (.var 24924))) (.add (.var 24923) (.add (.mul e1820_t408 e1820_t408) (.var 24924)))) (.var 24923)))
def e1820_t410 : ProtocolC.VerifiedReplay.Term := (.mul (.var 24926) (.var 24927))
def e1820_t411 : ProtocolC.VerifiedReplay.Term := (.add (.var 24927) e1820_t410)
def e1820_t412 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul (.add (.var 24926) (.add (.mul e1820_t411 e1820_t411) (.var 24927))) (.add (.var 24926) (.add (.mul e1820_t411 e1820_t411) (.var 24927)))) (.var 24926)))
def e1820_t413 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) e1820_t410)
def e1820_t414 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) (.add (.mul e1820_t413 e1820_t413) (.var 24924))) (.add (.var 24923) (.add (.mul e1820_t413 e1820_t413) (.var 24924)))) (.var 24923)))
def e1820_t415 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t30))))) (.add (.mul e1820_t414 e1820_t414) e1820_t256))
def e1820_t416 : ProtocolC.VerifiedReplay.Term := (.add e1820_t204 (.add (.mul (.add e1820_t410 e1820_t400) (.add e1820_t410 e1820_t400)) e1820_t410))
def e1820_t417 : ProtocolC.VerifiedReplay.Term := (.add (.succ .zero) (.succ e1820_t410))
def e1820_t418 : ProtocolC.VerifiedReplay.Term := (.add e1820_t410 (.add (.mul e1820_t417 e1820_t417) (.succ .zero)))
def e1820_t419 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) (.succ e1820_t410))
def e1820_t420 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) (.add (.mul e1820_t419 e1820_t419) (.var 24924))) (.add (.var 24923) (.add (.mul e1820_t419 e1820_t419) (.var 24924)))) (.var 24923)))
def e1820_t421 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t30)))) (.add (.mul e1820_t420 e1820_t420) e1820_t256))
def e1820_t422 : ProtocolC.VerifiedReplay.Term := (.mul (.var 24923) (.var 24923))
def e1820_t423 : ProtocolC.VerifiedReplay.Term := (.add (.var 24923) e1820_t422)
def e1820_t424 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul (.add (.var 24923) (.add (.mul e1820_t423 e1820_t423) (.var 24923))) (.add (.var 24923) (.add (.mul e1820_t423 e1820_t423) (.var 24923)))) (.var 24923)))
def e1820_t425 : ProtocolC.VerifiedReplay.Term := (.add (.var 24924) e1820_t422)
def e1820_t426 : ProtocolC.VerifiedReplay.Term := (.add e1820_t256 (.add (.mul (.add (.var 24923) (.add (.mul e1820_t425 e1820_t425) (.var 24924))) (.add (.var 24923) (.add (.mul e1820_t425 e1820_t425) (.var 24924)))) (.var 24923)))
def e1820_t427 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t32))))) (.add (.mul e1820_t426 e1820_t426) e1820_t256))
def e1820_t428 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add e1820_t422 (.succ (.var 313))) (.add e1820_t422 (.succ (.var 313)))) e1820_t422)
def e1820_t429 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t140))) (.add (.mul (.add (.var 80690) e1820_t428) (.add (.var 80690) e1820_t428)) (.var 80690)))
def e1820_t430 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t140))) (.add (.mul (.add (.succ e1820_t410) e1820_t428) (.add (.succ e1820_t410) e1820_t428)) (.succ e1820_t410)))
def e1820_t431 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t1)) (.add (.mul (.add (.succ (.var 313)) .zero) (.add (.succ (.var 313)) .zero)) (.succ (.var 313))))
def e1820_t432 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t410) (.add (.mul (.add e1820_t422 .zero) (.add e1820_t422 .zero)) e1820_t422))
def e1820_t433 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0)))))) (.add (.mul e1820_t432 e1820_t432) (.succ e1820_t410)))
def e1820_t434 : ProtocolC.VerifiedReplay.Term := (.add (.add (.var 80620) (.succ (.succ (.succ .zero)))) (.var 80621))
def e1820_t435 : ProtocolC.VerifiedReplay.Term := (.add (.add (.var 80624) (.succ .zero)) (.mul (.succ (.succ .zero)) e1820_t434))
def e1820_t436 : ProtocolC.VerifiedReplay.Term := (.add (.add e1820_t435 (.var 80622)) (.mul (.succ (.succ (.succ .zero))) e1820_t434))
def e1820_t437 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
def e1820_t438 : ProtocolC.VerifiedReplay.Term := (.add (.var 80626) (.add (.mul (.succ (.succ (.succ .zero))) (.var 80625)) (.succ e1820_t0)))
def e1820_t439 : ProtocolC.VerifiedReplay.Term := (.add (.add (.var 80620) (.succ (.succ (.succ .zero)))) e1820_t438)
def e1820_t440 : ProtocolC.VerifiedReplay.Term := (.add (.var 80620) (.add (.mul (.succ (.succ (.succ .zero))) (.var 80625)) (.var 80622)))
def e1820_t441 : ProtocolC.VerifiedReplay.Term := (.add e1820_t435 (.var 80631))
def e1820_t442 : ProtocolC.VerifiedReplay.Term := (.add e1820_t435 (.var 80622))
def e1820_t443 : ProtocolC.VerifiedReplay.Term := (.add e1820_t442 (.var 80632))
def e1820_t444 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
def e1820_t445 : ProtocolC.VerifiedReplay.Term := (.mul (.mul (.mul (.succ .zero) (.var 55)) (.var 56)) (.var 57))
def e1820_t446 : ProtocolC.VerifiedReplay.Term := (.mul (.mul (.mul (.mul e1820_t445 (.var 58)) (.var 59)) (.var 60)) (.var 61))
def e1820_t447 : ProtocolC.VerifiedReplay.Term := (.add e1820_t29 e1820_t60)
def e1820_t448 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t447 e1820_t447)
def e1820_t449 : ProtocolC.VerifiedReplay.Term := (.add e1820_t448 e1820_t29)
def e1820_t450 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t33)))))) e1820_t82)
def e1820_t451 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t33)))))) e1820_t48)
def e1820_t452 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t451 e1820_t451)
def e1820_t453 : ProtocolC.VerifiedReplay.Term := (.add e1820_t452 (.succ (.succ (.succ (.succ (.succ (.succ e1820_t33)))))))
def e1820_t454 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t29) e1820_t60)
def e1820_t455 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t454 e1820_t454)
def e1820_t456 : ProtocolC.VerifiedReplay.Term := (.add e1820_t455 (.succ e1820_t29))
def e1820_t457 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t33))))) e1820_t82)
def e1820_t458 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t33))))) e1820_t48)
def e1820_t459 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t458 e1820_t458)
def e1820_t460 : ProtocolC.VerifiedReplay.Term := (.add e1820_t459 (.succ (.succ (.succ (.succ (.succ e1820_t33))))))
def e1820_t461 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t29)) e1820_t60)
def e1820_t462 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t461 e1820_t461)
def e1820_t463 : ProtocolC.VerifiedReplay.Term := (.add e1820_t462 (.succ (.succ e1820_t29)))
def e1820_t464 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t33)))) e1820_t82)
def e1820_t465 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t33)))) e1820_t48)
def e1820_t466 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t465 e1820_t465)
def e1820_t467 : ProtocolC.VerifiedReplay.Term := (.add e1820_t466 (.succ (.succ (.succ (.succ e1820_t33)))))
def e1820_t468 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t30)))))))))))))))
def e1820_t469 : ProtocolC.VerifiedReplay.Term := (.add e1820_t468 e1820_t60)
def e1820_t470 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t469 e1820_t469)
def e1820_t471 : ProtocolC.VerifiedReplay.Term := (.add e1820_t470 e1820_t468)
def e1820_t472 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t33))) e1820_t82)
def e1820_t473 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t33))) e1820_t48)
def e1820_t474 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t473 e1820_t473)
def e1820_t475 : ProtocolC.VerifiedReplay.Term := (.add e1820_t474 (.succ (.succ (.succ e1820_t33))))
def e1820_t476 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t468)) e1820_t60)
def e1820_t477 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t476 e1820_t476)
def e1820_t478 : ProtocolC.VerifiedReplay.Term := (.add e1820_t477 (.succ (.succ e1820_t468)))
def e1820_t479 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t33)) e1820_t82)
def e1820_t480 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t33)) e1820_t48)
def e1820_t481 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t480 e1820_t480)
def e1820_t482 : ProtocolC.VerifiedReplay.Term := (.add e1820_t481 (.succ (.succ e1820_t33)))
def e1820_t483 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t383) e1820_t60)
def e1820_t484 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t483 e1820_t483)
def e1820_t485 : ProtocolC.VerifiedReplay.Term := (.add e1820_t484 (.succ e1820_t383))
def e1820_t486 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t32)))))))))))))))
def e1820_t487 : ProtocolC.VerifiedReplay.Term := (.add e1820_t486 e1820_t82)
def e1820_t488 : ProtocolC.VerifiedReplay.Term := (.add e1820_t486 e1820_t48)
def e1820_t489 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t488 e1820_t488)
def e1820_t490 : ProtocolC.VerifiedReplay.Term := (.add e1820_t489 e1820_t486)
def e1820_t491 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t94)))))) e1820_t60)
def e1820_t492 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t491 e1820_t491)
def e1820_t493 : ProtocolC.VerifiedReplay.Term := (.add e1820_t492 (.succ (.succ (.succ (.succ (.succ (.succ e1820_t94)))))))
def e1820_t494 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t33) e1820_t82)
def e1820_t495 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t33) e1820_t48)
def e1820_t496 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t495 e1820_t495)
def e1820_t497 : ProtocolC.VerifiedReplay.Term := (.add e1820_t496 (.succ e1820_t33))
def e1820_t498 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t94)))) e1820_t60)
def e1820_t499 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t498 e1820_t498)
def e1820_t500 : ProtocolC.VerifiedReplay.Term := (.add e1820_t499 (.succ (.succ (.succ (.succ e1820_t94)))))
def e1820_t501 : ProtocolC.VerifiedReplay.Term := (.add e1820_t33 e1820_t82)
def e1820_t502 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 50) (.var 51)) (.add (.var 50) (.var 51))) (.var 50))
def e1820_t503 : ProtocolC.VerifiedReplay.Term := (.add (.var 53) (.var 54))
def e1820_t504 : ProtocolC.VerifiedReplay.Term := (.add e1820_t502 (.add (.mul (.add (.var 52) (.add (.mul e1820_t503 e1820_t503) (.var 53))) (.add (.var 52) (.add (.mul e1820_t503 e1820_t503) (.var 53)))) (.var 52)))
def e1820_t505 : ProtocolC.VerifiedReplay.Term := (.add (.var 51) (.var 52))
def e1820_t506 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 50) (.add (.mul e1820_t505 e1820_t505) (.var 51))) (.add (.var 50) (.add (.mul e1820_t505 e1820_t505) (.var 51)))) (.var 50))
def e1820_t507 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) (.var 55))
def e1820_t508 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t507 e1820_t507) (.var 54))) (.add (.var 53) (.add (.mul e1820_t507 e1820_t507) (.var 54)))) (.var 53)))
def e1820_t509 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) (.var 56))
def e1820_t510 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t509 e1820_t509) (.var 54))) (.add (.var 53) (.add (.mul e1820_t509 e1820_t509) (.var 54)))) (.var 53)))
def e1820_t511 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t29) (.add (.mul e1820_t510 e1820_t510) e1820_t506))
def e1820_t512 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) (.var 57))
def e1820_t513 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t512 e1820_t512) (.var 54))) (.add (.var 53) (.add (.mul e1820_t512 e1820_t512) (.var 54)))) (.var 53)))
def e1820_t514 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t29)) (.add (.mul e1820_t513 e1820_t513) e1820_t506))
def e1820_t515 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) (.var 58))
def e1820_t516 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t515 e1820_t515) (.var 54))) (.add (.var 53) (.add (.mul e1820_t515 e1820_t515) (.var 54)))) (.var 53)))
def e1820_t517 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) (.var 59))
def e1820_t518 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t517 e1820_t517) (.var 54))) (.add (.var 53) (.add (.mul e1820_t517 e1820_t517) (.var 54)))) (.var 53)))
def e1820_t519 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t468)) (.add (.mul e1820_t518 e1820_t518) e1820_t506))
def e1820_t520 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) (.var 60))
def e1820_t521 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t520 e1820_t520) (.var 54))) (.add (.var 53) (.add (.mul e1820_t520 e1820_t520) (.var 54)))) (.var 53)))
def e1820_t522 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t383) (.add (.mul e1820_t521 e1820_t521) e1820_t506))
def e1820_t523 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) (.var 61))
def e1820_t524 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t523 e1820_t523) (.var 54))) (.add (.var 53) (.add (.mul e1820_t523 e1820_t523) (.var 54)))) (.var 53)))
def e1820_t525 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t94)))))) (.add (.mul e1820_t524 e1820_t524) e1820_t506))
def e1820_t526 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) (.var 62))
def e1820_t527 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t526 e1820_t526) (.var 54))) (.add (.var 53) (.add (.mul e1820_t526 e1820_t526) (.var 54)))) (.var 53)))
def e1820_t528 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t94)))) (.add (.mul e1820_t527 e1820_t527) e1820_t506))
def e1820_t529 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) (.var 63))
def e1820_t530 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t529 e1820_t529) (.var 54))) (.add (.var 53) (.add (.mul e1820_t529 e1820_t529) (.var 54)))) (.var 53)))
def e1820_t531 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t29))) (.add (.mul e1820_t530 e1820_t530) e1820_t506))
def e1820_t532 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) .zero)
def e1820_t533 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t532 e1820_t532)
def e1820_t534 : ProtocolC.VerifiedReplay.Term := (.add e1820_t533 (.var 54))
def e1820_t535 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) e1820_t534) (.add (.var 53) e1820_t534)) (.var 53)))
def e1820_t536 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) (.succ .zero))
def e1820_t537 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t536 e1820_t536) (.var 54))) (.add (.var 53) (.add (.mul e1820_t536 e1820_t536) (.var 54)))) (.var 53)))
def e1820_t538 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t167)))))) (.add (.mul e1820_t537 e1820_t537) e1820_t506))
def e1820_t539 : ProtocolC.VerifiedReplay.Term := (.mul (.succ .zero) (.var 55))
def e1820_t540 : ProtocolC.VerifiedReplay.Term := (.add (.var 55) e1820_t539)
def e1820_t541 : ProtocolC.VerifiedReplay.Term := (.add (.succ .zero) (.add (.mul e1820_t540 e1820_t540) (.var 55)))
def e1820_t542 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul e1820_t541 e1820_t541) (.succ .zero)))
def e1820_t543 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) e1820_t539)
def e1820_t544 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t543 e1820_t543) (.var 54))) (.add (.var 53) (.add (.mul e1820_t543 e1820_t543) (.var 54)))) (.var 53)))
def e1820_t545 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t33)))))) (.add (.mul e1820_t544 e1820_t544) e1820_t506))
def e1820_t546 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t539 (.var 56))
def e1820_t547 : ProtocolC.VerifiedReplay.Term := (.add (.var 56) e1820_t546)
def e1820_t548 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul (.add e1820_t539 (.add (.mul e1820_t547 e1820_t547) (.var 56))) (.add e1820_t539 (.add (.mul e1820_t547 e1820_t547) (.var 56)))) e1820_t539))
def e1820_t549 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) e1820_t546)
def e1820_t550 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t549 e1820_t549) (.var 54))) (.add (.var 53) (.add (.mul e1820_t549 e1820_t549) (.var 54)))) (.var 53)))
def e1820_t551 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ e1820_t33))))) (.add (.mul e1820_t550 e1820_t550) e1820_t506))
def e1820_t552 : ProtocolC.VerifiedReplay.Term := (.add (.var 57) e1820_t445)
def e1820_t553 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul (.add e1820_t546 (.add (.mul e1820_t552 e1820_t552) (.var 57))) (.add e1820_t546 (.add (.mul e1820_t552 e1820_t552) (.var 57)))) e1820_t546))
def e1820_t554 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) e1820_t445)
def e1820_t555 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t554 e1820_t554) (.var 54))) (.add (.var 53) (.add (.mul e1820_t554 e1820_t554) (.var 54)))) (.var 53)))
def e1820_t556 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t33)))) (.add (.mul e1820_t555 e1820_t555) e1820_t506))
def e1820_t557 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t445 (.var 58))
def e1820_t558 : ProtocolC.VerifiedReplay.Term := (.add (.var 58) e1820_t557)
def e1820_t559 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul (.add e1820_t445 (.add (.mul e1820_t558 e1820_t558) (.var 58))) (.add e1820_t445 (.add (.mul e1820_t558 e1820_t558) (.var 58)))) e1820_t445))
def e1820_t560 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) e1820_t557)
def e1820_t561 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t560 e1820_t560) (.var 54))) (.add (.var 53) (.add (.mul e1820_t560 e1820_t560) (.var 54)))) (.var 53)))
def e1820_t562 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t33))) (.add (.mul e1820_t561 e1820_t561) e1820_t506))
def e1820_t563 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t557 (.var 59))
def e1820_t564 : ProtocolC.VerifiedReplay.Term := (.add (.var 59) e1820_t563)
def e1820_t565 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul (.add e1820_t557 (.add (.mul e1820_t564 e1820_t564) (.var 59))) (.add e1820_t557 (.add (.mul e1820_t564 e1820_t564) (.var 59)))) e1820_t557))
def e1820_t566 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) e1820_t563)
def e1820_t567 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t566 e1820_t566) (.var 54))) (.add (.var 53) (.add (.mul e1820_t566 e1820_t566) (.var 54)))) (.var 53)))
def e1820_t568 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t33)) (.add (.mul e1820_t567 e1820_t567) e1820_t506))
def e1820_t569 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t563 (.var 60))
def e1820_t570 : ProtocolC.VerifiedReplay.Term := (.add (.var 60) e1820_t569)
def e1820_t571 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul (.add e1820_t563 (.add (.mul e1820_t570 e1820_t570) (.var 60))) (.add e1820_t563 (.add (.mul e1820_t570 e1820_t570) (.var 60)))) e1820_t563))
def e1820_t572 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) e1820_t569)
def e1820_t573 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t572 e1820_t572) (.var 54))) (.add (.var 53) (.add (.mul e1820_t572 e1820_t572) (.var 54)))) (.var 53)))
def e1820_t574 : ProtocolC.VerifiedReplay.Term := (.add (.var 61) e1820_t446)
def e1820_t575 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul (.add e1820_t569 (.add (.mul e1820_t574 e1820_t574) (.var 61))) (.add e1820_t569 (.add (.mul e1820_t574 e1820_t574) (.var 61)))) e1820_t569))
def e1820_t576 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) e1820_t446)
def e1820_t577 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t576 e1820_t576) (.var 54))) (.add (.var 53) (.add (.mul e1820_t576 e1820_t576) (.var 54)))) (.var 53)))
def e1820_t578 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t33) (.add (.mul e1820_t577 e1820_t577) e1820_t506))
def e1820_t579 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t446 (.var 62))
def e1820_t580 : ProtocolC.VerifiedReplay.Term := (.add (.var 62) e1820_t579)
def e1820_t581 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul (.add e1820_t446 (.add (.mul e1820_t580 e1820_t580) (.var 62))) (.add e1820_t446 (.add (.mul e1820_t580 e1820_t580) (.var 62)))) e1820_t446))
def e1820_t582 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) e1820_t579)
def e1820_t583 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t582 e1820_t582) (.var 54))) (.add (.var 53) (.add (.mul e1820_t582 e1820_t582) (.var 54)))) (.var 53)))
def e1820_t584 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t579 (.var 63))
def e1820_t585 : ProtocolC.VerifiedReplay.Term := (.add (.var 63) e1820_t584)
def e1820_t586 : ProtocolC.VerifiedReplay.Term := (.add e1820_t17 (.add (.mul (.add e1820_t579 (.add (.mul e1820_t585 e1820_t585) (.var 63))) (.add e1820_t579 (.add (.mul e1820_t585 e1820_t585) (.var 63)))) e1820_t579))
def e1820_t587 : ProtocolC.VerifiedReplay.Term := (.add (.var 54) e1820_t584)
def e1820_t588 : ProtocolC.VerifiedReplay.Term := (.add e1820_t506 (.add (.mul (.add (.var 53) (.add (.mul e1820_t587 e1820_t587) (.var 54))) (.add (.var 53) (.add (.mul e1820_t587 e1820_t587) (.var 54)))) (.var 53)))
def e1820_t589 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t511 e1820_t511)
def e1820_t590 : ProtocolC.VerifiedReplay.Term := (.add e1820_t589 (.succ e1820_t29))
def e1820_t591 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t522 e1820_t522)
def e1820_t592 : ProtocolC.VerifiedReplay.Term := (.add e1820_t591 (.succ e1820_t383))
def e1820_t593 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 80740) (.var 80741)) (.add (.var 80740) (.var 80741))) (.var 80740))
def e1820_t594 : ProtocolC.VerifiedReplay.Term := (.add (.var 80743) (.var 80744))
def e1820_t595 : ProtocolC.VerifiedReplay.Term := (.add e1820_t593 (.add (.mul (.add (.var 80742) (.add (.mul e1820_t594 e1820_t594) (.var 80743))) (.add (.var 80742) (.add (.mul e1820_t594 e1820_t594) (.var 80743)))) (.var 80742)))
def e1820_t596 : ProtocolC.VerifiedReplay.Term := (.add (.var 80741) (.var 80742))
def e1820_t597 : ProtocolC.VerifiedReplay.Term := (.add (.mul (.add (.var 80740) (.add (.mul e1820_t596 e1820_t596) (.var 80741))) (.add (.var 80740) (.add (.mul e1820_t596 e1820_t596) (.var 80741)))) (.var 80740))
def e1820_t598 : ProtocolC.VerifiedReplay.Term := (.add (.var 80744) (.var 80745))
def e1820_t599 : ProtocolC.VerifiedReplay.Term := (.add e1820_t597 (.add (.mul (.add (.var 80743) (.add (.mul e1820_t598 e1820_t598) (.var 80744))) (.add (.var 80743) (.add (.mul e1820_t598 e1820_t598) (.var 80744)))) (.var 80743)))
def e1820_t600 : ProtocolC.VerifiedReplay.Term := (.add (.var 80744) (.var 80746))
def e1820_t601 : ProtocolC.VerifiedReplay.Term := (.add e1820_t597 (.add (.mul (.add (.var 80743) (.add (.mul e1820_t600 e1820_t600) (.var 80744))) (.add (.var 80743) (.add (.mul e1820_t600 e1820_t600) (.var 80744)))) (.var 80743)))
def e1820_t602 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t29) (.add (.mul e1820_t601 e1820_t601) e1820_t597))
def e1820_t603 : ProtocolC.VerifiedReplay.Term := (.add (.var 80744) (.var 80747))
def e1820_t604 : ProtocolC.VerifiedReplay.Term := (.add e1820_t597 (.add (.mul (.add (.var 80743) (.add (.mul e1820_t603 e1820_t603) (.var 80744))) (.add (.var 80743) (.add (.mul e1820_t603 e1820_t603) (.var 80744)))) (.var 80743)))
def e1820_t605 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t29)) (.add (.mul e1820_t604 e1820_t604) e1820_t597))
def e1820_t606 : ProtocolC.VerifiedReplay.Term := (.add (.var 80744) (.var 80748))
def e1820_t607 : ProtocolC.VerifiedReplay.Term := (.add e1820_t597 (.add (.mul (.add (.var 80743) (.add (.mul e1820_t606 e1820_t606) (.var 80744))) (.add (.var 80743) (.add (.mul e1820_t606 e1820_t606) (.var 80744)))) (.var 80743)))
def e1820_t608 : ProtocolC.VerifiedReplay.Term := (.add (.var 80744) (.var 80749))
def e1820_t609 : ProtocolC.VerifiedReplay.Term := (.add e1820_t597 (.add (.mul (.add (.var 80743) (.add (.mul e1820_t608 e1820_t608) (.var 80744))) (.add (.var 80743) (.add (.mul e1820_t608 e1820_t608) (.var 80744)))) (.var 80743)))
def e1820_t610 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t468)) (.add (.mul e1820_t609 e1820_t609) e1820_t597))
def e1820_t611 : ProtocolC.VerifiedReplay.Term := (.add (.var 80744) (.var 80750))
def e1820_t612 : ProtocolC.VerifiedReplay.Term := (.add e1820_t597 (.add (.mul (.add (.var 80743) (.add (.mul e1820_t611 e1820_t611) (.var 80744))) (.add (.var 80743) (.add (.mul e1820_t611 e1820_t611) (.var 80744)))) (.var 80743)))
def e1820_t613 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t383) (.add (.mul e1820_t612 e1820_t612) e1820_t597))
def e1820_t614 : ProtocolC.VerifiedReplay.Term := (.add (.var 80744) (.var 80751))
def e1820_t615 : ProtocolC.VerifiedReplay.Term := (.add e1820_t597 (.add (.mul (.add (.var 80743) (.add (.mul e1820_t614 e1820_t614) (.var 80744))) (.add (.var 80743) (.add (.mul e1820_t614 e1820_t614) (.var 80744)))) (.var 80743)))
def e1820_t616 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t94)))))) (.add (.mul e1820_t615 e1820_t615) e1820_t597))
def e1820_t617 : ProtocolC.VerifiedReplay.Term := (.add (.var 80744) (.var 80752))
def e1820_t618 : ProtocolC.VerifiedReplay.Term := (.add e1820_t597 (.add (.mul (.add (.var 80743) (.add (.mul e1820_t617 e1820_t617) (.var 80744))) (.add (.var 80743) (.add (.mul e1820_t617 e1820_t617) (.var 80744)))) (.var 80743)))
def e1820_t619 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t94)))) (.add (.mul e1820_t618 e1820_t618) e1820_t597))
def e1820_t620 : ProtocolC.VerifiedReplay.Term := (.add (.var 80744) (.var 80753))
def e1820_t621 : ProtocolC.VerifiedReplay.Term := (.add e1820_t597 (.add (.mul (.add (.var 80743) (.add (.mul e1820_t620 e1820_t620) (.var 80744))) (.add (.var 80743) (.add (.mul e1820_t620 e1820_t620) (.var 80744)))) (.var 80743)))
def e1820_t622 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t29))) (.add (.mul e1820_t621 e1820_t621) e1820_t597))
def e1820_t623 : ProtocolC.VerifiedReplay.Term := (.add (.var 80744) (.var 80690))
def e1820_t624 : ProtocolC.VerifiedReplay.Term := (.add e1820_t597 (.add (.mul (.add (.var 80743) (.add (.mul e1820_t623 e1820_t623) (.var 80744))) (.add (.var 80743) (.add (.mul e1820_t623 e1820_t623) (.var 80744)))) (.var 80743)))
def e1820_t625 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t29) (.add (.mul e1820_t624 e1820_t624) e1820_t597))
def e1820_t626 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t29)) (.add (.mul e1820_t624 e1820_t624) e1820_t597))
def e1820_t627 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t468)) (.add (.mul e1820_t624 e1820_t624) e1820_t597))
def e1820_t628 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t383) (.add (.mul e1820_t624 e1820_t624) e1820_t597))
def e1820_t629 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t94)))))) (.add (.mul e1820_t624 e1820_t624) e1820_t597))
def e1820_t630 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t94)))) (.add (.mul e1820_t624 e1820_t624) e1820_t597))
def e1820_t631 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t29))) (.add (.mul e1820_t624 e1820_t624) e1820_t597))
def e1820_t632 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t602 e1820_t602)
def e1820_t633 : ProtocolC.VerifiedReplay.Term := (.add e1820_t632 (.succ e1820_t29))
def e1820_t634 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t613 e1820_t613)
def e1820_t635 : ProtocolC.VerifiedReplay.Term := (.add e1820_t634 (.succ e1820_t383))
def e1820_t636 : ProtocolC.VerifiedReplay.Term := (.mul (.succ .zero) (.var 80745))
def e1820_t637 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t636 (.var 80746))
def e1820_t638 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t637 (.var 80747))
def e1820_t639 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t638 (.var 80748))
def e1820_t640 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t639 (.var 80749))
def e1820_t641 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t640 (.var 80750))
def e1820_t642 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t641 (.var 80751))
def e1820_t643 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t642 (.var 80752))
def e1820_t644 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t643 (.var 80753))
def e1820_t645 : ProtocolC.VerifiedReplay.Term := (.add (.var 80744) (.succ .zero))
def e1820_t646 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t645 e1820_t645)
def e1820_t647 : ProtocolC.VerifiedReplay.Term := (.add e1820_t646 (.var 80744))
def e1820_t648 : ProtocolC.VerifiedReplay.Term := (.add (.var 80743) e1820_t647)
def e1820_t649 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t648 e1820_t648)
def e1820_t650 : ProtocolC.VerifiedReplay.Term := (.add e1820_t649 (.var 80743))
def e1820_t651 : ProtocolC.VerifiedReplay.Term := (.add e1820_t597 e1820_t650)
def e1820_t652 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t651 e1820_t651)
def e1820_t653 : ProtocolC.VerifiedReplay.Term := (.add e1820_t652 e1820_t597)
def e1820_t654 : ProtocolC.VerifiedReplay.Term := (.add e1820_t29 e1820_t653)
def e1820_t655 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t654 e1820_t654)
def e1820_t656 : ProtocolC.VerifiedReplay.Term := (.add e1820_t655 e1820_t29)
def e1820_t657 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t29) e1820_t653)
def e1820_t658 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t657 e1820_t657)
def e1820_t659 : ProtocolC.VerifiedReplay.Term := (.add e1820_t658 (.succ e1820_t29))
def e1820_t660 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t29)) e1820_t653)
def e1820_t661 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t660 e1820_t660)
def e1820_t662 : ProtocolC.VerifiedReplay.Term := (.add e1820_t661 (.succ (.succ e1820_t29)))
def e1820_t663 : ProtocolC.VerifiedReplay.Term := (.add e1820_t468 e1820_t653)
def e1820_t664 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t663 e1820_t663)
def e1820_t665 : ProtocolC.VerifiedReplay.Term := (.add e1820_t664 e1820_t468)
def e1820_t666 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ e1820_t468)) e1820_t653)
def e1820_t667 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t666 e1820_t666)
def e1820_t668 : ProtocolC.VerifiedReplay.Term := (.add e1820_t667 (.succ (.succ e1820_t468)))
def e1820_t669 : ProtocolC.VerifiedReplay.Term := (.add (.succ e1820_t383) e1820_t653)
def e1820_t670 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t669 e1820_t669)
def e1820_t671 : ProtocolC.VerifiedReplay.Term := (.add e1820_t670 (.succ e1820_t383))
def e1820_t672 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ (.succ (.succ e1820_t94)))))) e1820_t653)
def e1820_t673 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t672 e1820_t672)
def e1820_t674 : ProtocolC.VerifiedReplay.Term := (.add e1820_t673 (.succ (.succ (.succ (.succ (.succ (.succ e1820_t94)))))))
def e1820_t675 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ (.succ e1820_t94)))) e1820_t653)
def e1820_t676 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t675 e1820_t675)
def e1820_t677 : ProtocolC.VerifiedReplay.Term := (.add e1820_t676 (.succ (.succ (.succ (.succ e1820_t94)))))
def e1820_t678 : ProtocolC.VerifiedReplay.Term := (.add (.succ (.succ (.succ e1820_t29))) e1820_t653)
def e1820_t679 : ProtocolC.VerifiedReplay.Term := (.mul e1820_t678 e1820_t678)
def e1820_t680 : ProtocolC.VerifiedReplay.Term := (.add e1820_t679 (.succ (.succ (.succ e1820_t29))))
def e1820_t681 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0))))))))
def e1820_t682 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t2))))))))
def e1820_t683 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t138)))))))
def e1820_t684 : ProtocolC.VerifiedReplay.Term := (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ e1820_t4))))))))
def e1820_t685 : ProtocolC.VerifiedReplay.Term := (.add (.add (.var 80760) (.succ (.succ .zero))) (.add (.mul (.succ (.succ (.succ .zero))) (.var 80761)) (.succ (.succ (.succ (.succ (.succ e1820_t437)))))))
def e1820_t686 : ProtocolC.VerifiedReplay.Term := (.add (.var 80765) (.var 80772))
def e1820_t687 : ProtocolC.VerifiedReplay.Term := (.add (.var 80765) (.var 80766))

def e1820_f0 : ProtocolC.VerifiedReplay.Formula := (.eq (.succ (.add e1820_t7 (.var 68701))) (.succ (.add e1820_t7 (.var 80500))))
def e1820_f1 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add (.succ (.var 80510)) (.succ (.var 80511))) (.add (.succ (.var 80510)) (.succ (.var 80511)))) (.succ (.var 80510))) 12)
def e1820_f2 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add (.succ (.var 80510)) (.succ (.var 80512))) (.add (.succ (.var 80510)) (.succ (.var 80512)))) (.succ (.var 80510))) 12)
def e1820_f3 : ProtocolC.VerifiedReplay.Formula := (.allN 80510 (.allN 80511 (.allN 80512 (.imp e1820_f1 (.imp e1820_f2 (.eq (.var 80511) (.var 80512)))))))
def e1820_f4 : ProtocolC.VerifiedReplay.Formula := (.allS 12 (.imp e1820_f3 (.allN 80510 (.allN 80511 (.allN 80512 (.allN 80513 (.allN 80514 (.imp e1820_f1 (.imp e1820_f2 (.and (.eq (.var 80511) (.var 80512)) (.exN 80515 (.eq e1820_t13 e1820_t14))))))))))))
def e1820_f5 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.mem (.add (.mul e1820_t15 e1820_t15) (.succ (.succ (.succ (.succ e1820_t0))))) 0))
def e1820_f6 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.or (.not (.mem (.add (.mul (.add (.succ (.succ (.succ (.succ e1820_t0)))) e1820_t16) (.add (.succ (.succ (.succ (.succ e1820_t0)))) e1820_t16)) (.succ (.succ (.succ (.succ e1820_t0))))) 0)) (.mem (.add (.mul (.add e1820_t17 e1820_t19) (.add e1820_t17 e1820_t19)) e1820_t17) 0))))
def e1820_f7 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t63 0)
def e1820_f8 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t72 0)
def e1820_f9 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or (.not (.mem e1820_t51 0)) (.or (.not e1820_f7) (.not e1820_f8))) (.mem (.add (.mul e1820_t83 e1820_t83) e1820_t73) 0))))))))))
def e1820_f10 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t89 0)
def e1820_f11 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t92 0)
def e1820_f12 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or (.not (.mem e1820_t86 0)) (.or (.not e1820_f10) (.not e1820_f11))) (.mem (.add (.mul e1820_t93 e1820_t93) (.succ (.succ (.succ e1820_t29)))) 0))))))))))
def e1820_f13 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.or (.not (.mem (.add (.mul (.add e1820_t95 (.add e1820_t103 e1820_t16)) (.add e1820_t95 (.add e1820_t103 e1820_t16))) e1820_t95) 0)) (.mem (.add (.mul (.add e1820_t73 (.add (.mul e1820_t110 e1820_t110) e1820_t39)) (.add e1820_t73 (.add (.mul e1820_t110 e1820_t110) e1820_t39))) e1820_t73) 0)))))))
def e1820_f14 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.or (.or (.not (.mem (.add e1820_t112 e1820_t73) 0)) (.not (.mem (.add e1820_t114 e1820_t73) 0))) (.eq (.var 5) (.var 6))))))))))
def e1820_f15 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t95 (.add (.mul e1820_t117 e1820_t117) e1820_t115)) (.add e1820_t95 (.add (.mul e1820_t117 e1820_t117) e1820_t115))) e1820_t95) 0)
def e1820_f16 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t33 (.add (.mul e1820_t121 e1820_t121) e1820_t119)) (.add e1820_t33 (.add (.mul e1820_t121 e1820_t121) e1820_t119))) e1820_t33) 0)
def e1820_f17 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t124 e1820_t124) (.succ (.succ (.succ (.succ e1820_t30))))) 0)
def e1820_f18 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t127 e1820_t127) (.succ (.succ (.succ (.succ (.succ e1820_t32)))))) 0)
def e1820_f19 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t129 e1820_t129) (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0))))))) 0)
def e1820_f20 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f17) (.or (.not e1820_f18) (.not e1820_f19)))
def e1820_f21 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t135 e1820_t135) (.succ (.succ (.succ e1820_t29)))) 0)
def e1820_f22 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f21) (.not (.mem (.add (.mul e1820_t132 e1820_t132) e1820_t17) 0)))
def e1820_f23 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t73 (.add (.mul e1820_t134 e1820_t134) e1820_t119)) (.add e1820_t73 (.add (.mul e1820_t134 e1820_t134) e1820_t119))) e1820_t73) 0)
def e1820_f24 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t73 (.add (.mul e1820_t137 e1820_t137) e1820_t119)) (.add e1820_t73 (.add (.mul e1820_t137 e1820_t137) e1820_t119))) e1820_t73) 0)
def e1820_f25 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f15)
def e1820_f26 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f16)
def e1820_f27 : ProtocolC.VerifiedReplay.Formula := (.or e1820_f26 e1820_f20)
def e1820_f28 : ProtocolC.VerifiedReplay.Formula := (.or e1820_f25 e1820_f27)
def e1820_f29 : ProtocolC.VerifiedReplay.Formula := (.allN 24917 e1820_f28)
def e1820_f30 : ProtocolC.VerifiedReplay.Formula := (.allN 24916 e1820_f29)
def e1820_f31 : ProtocolC.VerifiedReplay.Formula := (.allN 24915 e1820_f30)
def e1820_f32 : ProtocolC.VerifiedReplay.Formula := (.allS 0 (.imp e1820_f5 (.imp e1820_f6 (.imp e1820_f9 (.imp e1820_f12 (.imp e1820_f13 (.imp e1820_f14 (.allN 24910 (.allN 24911 (.allN 24912 (.allN 24913 (.allN 24914 e1820_f31))))))))))))
def e1820_f33 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t138 .zero) (.add e1820_t138 .zero)) e1820_t138) 0)
def e1820_f34 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add e1820_t138 (.var 0)) (.add e1820_t138 (.var 0))) e1820_t138) 0))
def e1820_f35 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.or e1820_f34 (.mem (.add (.mul (.add (.succ (.succ (.succ e1820_t0))) e1820_t139) (.add (.succ (.succ (.succ e1820_t0))) e1820_t139)) (.succ (.succ (.succ e1820_t0)))) 0)))
def e1820_f36 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.mem (.add (.mul (.add e1820_t140 (.add (.mul e1820_t141 e1820_t141) (.var 0))) (.add e1820_t140 (.add (.mul e1820_t141 e1820_t141) (.var 0)))) e1820_t140) 0)))
def e1820_f37 : ProtocolC.VerifiedReplay.Formula := (.or (.or (.not (.mem (.add (.mul (.add (.succ (.succ (.succ e1820_t0))) e1820_t16) (.add (.succ (.succ (.succ e1820_t0))) e1820_t16)) (.succ (.succ (.succ e1820_t0)))) 0)) (.not (.mem (.add (.mul (.add e1820_t140 e1820_t39) (.add e1820_t140 e1820_t39)) e1820_t140) 0))) (.mem (.add (.mul (.add (.succ (.succ (.succ e1820_t0))) e1820_t142) (.add (.succ (.succ (.succ e1820_t0))) e1820_t142)) (.succ (.succ (.succ e1820_t0)))) 0))
def e1820_f38 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add e1820_t143 e1820_t16) (.add e1820_t143 e1820_t16)) e1820_t143) 0))
def e1820_f39 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.or e1820_f38 (.mem (.add (.mul (.add (.succ (.succ (.succ e1820_t140))) e1820_t19) (.add (.succ (.succ (.succ e1820_t140))) e1820_t19)) (.succ (.succ (.succ e1820_t140)))) 0))))
def e1820_f40 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.mem (.add (.mul e1820_t146 e1820_t146) (.succ (.succ e1820_t2))) 0))))
def e1820_f41 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add (.succ (.succ e1820_t2)) e1820_t152) (.add (.succ (.succ e1820_t2)) e1820_t152)) (.succ (.succ e1820_t2))) 0))
def e1820_f42 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.or (.or e1820_f41 (.not (.mem (.add (.mul (.add (.succ (.succ (.succ e1820_t0))) e1820_t98) (.add (.succ (.succ (.succ e1820_t0))) e1820_t98)) (.succ (.succ (.succ e1820_t0)))) 0))) (.mem (.add (.mul (.add e1820_t153 (.add (.mul e1820_t157 e1820_t157) e1820_t16)) (.add e1820_t153 (.add (.mul e1820_t157 e1820_t157) e1820_t16))) e1820_t153) 0)))))))
def e1820_f43 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add (.succ (.succ (.succ e1820_t140))) e1820_t39) (.add (.succ (.succ (.succ e1820_t140))) e1820_t39)) (.succ (.succ (.succ e1820_t140)))) 0))
def e1820_f44 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.or (.or e1820_f43 (.not (.mem (.add (.mul (.add e1820_t153 e1820_t152) (.add e1820_t153 e1820_t152)) e1820_t153) 0))) (.mem (.add (.mul (.add (.succ (.succ (.succ e1820_t140))) e1820_t161) (.add (.succ (.succ (.succ e1820_t140))) e1820_t161)) (.succ (.succ (.succ e1820_t140)))) 0))))))
def e1820_f45 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.mem (.add (.mul e1820_t162 e1820_t162) (.succ e1820_t0)) 0))
def e1820_f46 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.or (.or e1820_f34 (.not (.mem (.add (.mul (.add (.succ e1820_t0) e1820_t16) (.add (.succ e1820_t0) e1820_t16)) (.succ e1820_t0)) 0))) (.mem (.add (.mul (.add (.succ e1820_t143) (.var 1)) (.add (.succ e1820_t143) (.var 1))) (.succ e1820_t143)) 0))))
def e1820_f47 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.or (.not (.mem (.add (.mul (.add (.succ e1820_t143) (.var 0)) (.add (.succ e1820_t143) (.var 0))) (.succ e1820_t143)) 0)) (.mem (.add (.mul (.add (.succ (.succ e1820_t1)) e1820_t139) (.add (.succ (.succ e1820_t1)) e1820_t139)) (.succ (.succ e1820_t1))) 0)))
def e1820_f48 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.or (.or e1820_f43 (.not (.mem (.add (.mul (.add (.succ (.succ e1820_t1)) e1820_t149) (.add (.succ (.succ e1820_t1)) e1820_t149)) (.succ (.succ e1820_t1))) 0))) (.mem (.add (.mul e1820_t166 e1820_t166) (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0))))))) 0))))))
def e1820_f49 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.mem (.add (.mul (.add e1820_t167 (.add (.mul e1820_t168 e1820_t168) (.var 0))) (.add e1820_t167 (.add (.mul e1820_t168 e1820_t168) (.var 0)))) e1820_t167) 0)))
def e1820_f50 : ProtocolC.VerifiedReplay.Formula := (.allN 1 (.allN 2 (.or (.or (.not (.mem (.add (.mul (.add (.succ (.succ e1820_t1)) e1820_t16) (.add (.succ (.succ e1820_t1)) e1820_t16)) (.succ (.succ e1820_t1))) 0)) (.not (.mem (.add (.mul (.add e1820_t167 e1820_t39) (.add e1820_t167 e1820_t39)) e1820_t167) 0))) (.mem (.add (.mul (.add (.succ (.succ e1820_t1)) e1820_t142) (.add (.succ (.succ e1820_t1)) e1820_t142)) (.succ (.succ e1820_t1))) 0))))
def e1820_f51 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add (.succ (.succ (.succ e1820_t0))) e1820_t131) (.add (.succ (.succ (.succ e1820_t0))) e1820_t131)) (.succ (.succ (.succ e1820_t0)))) 0)
def e1820_f52 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f51) (.not (.mem (.add (.mul e1820_t169 e1820_t169) e1820_t140) 0)))
def e1820_f53 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add (.succ (.succ (.succ e1820_t0))) e1820_t170) (.add (.succ (.succ (.succ e1820_t0))) e1820_t170)) (.succ (.succ (.succ e1820_t0)))) 0)
def e1820_f54 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t173 e1820_t173) (.succ (.succ (.succ e1820_t0)))) 0)
def e1820_f55 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add (.succ (.succ (.succ e1820_t0))) e1820_t177) (.add (.succ (.succ (.succ e1820_t0))) e1820_t177)) (.succ (.succ (.succ e1820_t0)))) 0)
def e1820_f56 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add (.succ (.succ (.succ e1820_t0))) e1820_t182) (.add (.succ (.succ (.succ e1820_t0))) e1820_t182)) (.succ (.succ (.succ e1820_t0)))) 0)
def e1820_f57 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t186 e1820_t186) (.succ (.succ (.succ e1820_t140)))) 0)
def e1820_f58 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t188 e1820_t188) (.succ (.succ e1820_t2))) 0))
def e1820_f59 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t191 e1820_t191) (.succ (.succ (.succ e1820_t140)))) 0)
def e1820_f60 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t196 e1820_t196) (.succ (.succ e1820_t2))) 0))
def e1820_f61 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t199 e1820_t199) (.succ (.succ (.succ e1820_t140)))) 0)
def e1820_f62 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add (.succ e1820_t0) e1820_t171) (.add (.succ e1820_t0) e1820_t171)) (.succ e1820_t0)) 0))
def e1820_f63 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add (.succ e1820_t143) (.succ .zero)) (.add (.succ e1820_t143) (.succ .zero))) (.succ e1820_t143)) 0)
def e1820_f64 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add (.succ (.succ e1820_t1)) e1820_t171) (.add (.succ (.succ e1820_t1)) e1820_t171)) (.succ (.succ e1820_t1))) 0)
def e1820_f65 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f64) (.not (.mem (.add (.mul e1820_t200 e1820_t200) e1820_t167) 0)))
def e1820_f66 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add (.succ (.succ e1820_t1)) e1820_t170) (.add (.succ (.succ e1820_t1)) e1820_t170)) (.succ (.succ e1820_t1))) 0)
def e1820_f67 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add (.succ (.succ e1820_t1)) e1820_t202) (.add (.succ (.succ e1820_t1)) e1820_t202)) (.succ (.succ e1820_t1))) 0)
def e1820_f68 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t203 e1820_t203) (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0))))))) 0)
def e1820_f69 : ProtocolC.VerifiedReplay.Formula := (.allN 0 e1820_f50)
def e1820_f70 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f69 e1820_f68)
def e1820_f71 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f49 e1820_f70)
def e1820_f72 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f48 e1820_f71)
def e1820_f73 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f47 e1820_f72)
def e1820_f74 : ProtocolC.VerifiedReplay.Formula := (.allS 0 (.imp e1820_f33 (.imp e1820_f35 (.imp e1820_f36 (.imp (.allN 0 (.allN 1 (.allN 2 e1820_f37))) (.imp (.allN 0 (.mem (.add (.mul e1820_t144 e1820_t144) e1820_t143) 0)) (.imp e1820_f39 (.imp e1820_f40 (.imp e1820_f42 (.imp e1820_f44 (.imp e1820_f45 (.imp e1820_f46 e1820_f73))))))))))))
def e1820_f75 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.or e1820_f38 (.mem (.add (.mul (.add e1820_t204 e1820_t19) (.add e1820_t204 e1820_t19)) e1820_t204) 0))))
def e1820_f76 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.or (.or e1820_f41 (.not (.mem (.add (.mul (.add (.succ e1820_t0) e1820_t98) (.add (.succ e1820_t0) e1820_t98)) (.succ e1820_t0)) 0))) (.mem (.add (.mul e1820_t205 e1820_t205) (.succ e1820_t153)) 0)))))))
def e1820_f77 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.or (.or (.not (.mem (.add (.mul (.add e1820_t204 e1820_t39) (.add e1820_t204 e1820_t39)) e1820_t204) 0)) (.not (.mem (.add (.mul (.add (.succ e1820_t153) e1820_t152) (.add (.succ e1820_t153) e1820_t152)) (.succ e1820_t153)) 0))) (.mem (.add (.mul (.add e1820_t204 e1820_t161) (.add e1820_t204 e1820_t161)) e1820_t204) 0))))))
def e1820_f78 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.mem (.add (.mul e1820_t213 e1820_t213) e1820_t206) 0))))))
def e1820_f79 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.mem (.add (.mul e1820_t221 e1820_t221) e1820_t214) 0))))))
def e1820_f80 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t229 e1820_t229) (.succ (.succ (.succ (.succ (.succ (.succ e1820_t167))))))) 0)
def e1820_f81 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.or (.or (.not (.mem (.add e1820_t223 e1820_t214) 0)) (.not (.mem (.add e1820_t228 (.succ e1820_t0)) 0))) e1820_f80))))))))
def e1820_f82 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t236 0)
def e1820_f83 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or (.not (.mem e1820_t232 0)) (.or (.not e1820_f82) (.not e1820_f8))) (.mem (.add (.mul e1820_t237 e1820_t237) (.succ (.succ (.succ (.succ (.succ e1820_t30)))))) 0))))))))))
def e1820_f84 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t243 0)
def e1820_f85 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or (.not (.mem e1820_t240 0)) (.or (.not e1820_f80) (.not e1820_f84))) (.mem (.add (.mul e1820_t244 e1820_t244) (.succ (.succ (.succ (.succ e1820_t30))))) 0))))))))))
def e1820_f86 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t250 0)
def e1820_f87 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or (.not (.mem e1820_t247 0)) (.or (.not e1820_f86) (.not e1820_f8))) (.mem (.add (.mul e1820_t251 e1820_t251) (.succ (.succ (.succ (.succ (.succ e1820_t32)))))) 0))))))))))
def e1820_f88 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t95 (.add (.mul e1820_t254 e1820_t254) e1820_t252)) (.add e1820_t95 (.add (.mul e1820_t254 e1820_t254) e1820_t252))) e1820_t95) 0)
def e1820_f89 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t33 (.add (.mul e1820_t258 e1820_t258) e1820_t256)) (.add e1820_t33 (.add (.mul e1820_t258 e1820_t258) e1820_t256))) e1820_t33) 0)
def e1820_f90 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t261 e1820_t261) (.succ (.succ (.succ e1820_t30)))) 0)
def e1820_f91 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t233 (.add (.mul e1820_t263 e1820_t263) e1820_t256)) (.add e1820_t233 (.add (.mul e1820_t263 e1820_t263) e1820_t256))) e1820_t233) 0)
def e1820_f92 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t17 (.add (.mul e1820_t264 e1820_t264) (.var 24926))) (.add e1820_t17 (.add (.mul e1820_t264 e1820_t264) (.var 24926)))) e1820_t17) 0)
def e1820_f93 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t17 (.add (.mul e1820_t265 e1820_t265) (.var 24923))) (.add e1820_t17 (.add (.mul e1820_t265 e1820_t265) (.var 24923)))) e1820_t17) 0)
def e1820_f94 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t267 e1820_t267) (.succ (.succ (.succ e1820_t140)))) 0)
def e1820_f95 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t268 e1820_t268) (.succ (.succ e1820_t1))) 0)
def e1820_f96 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t271 e1820_t271) (.succ (.succ (.succ (.succ (.succ e1820_t30)))))) 0)
def e1820_f97 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add e1820_t214 (.add (.mul e1820_t275 e1820_t275) e1820_t256)) (.add e1820_t214 (.add (.mul e1820_t275 e1820_t275) e1820_t256))) e1820_t214) 0))
def e1820_f98 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t278 e1820_t278) (.succ (.succ (.succ (.succ (.succ (.succ e1820_t167))))))) 0)
def e1820_f99 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t204 (.add (.mul e1820_t280 e1820_t280) (.var 24928))) (.add e1820_t204 (.add (.mul e1820_t280 e1820_t280) (.var 24928)))) e1820_t204) 0)
def e1820_f100 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t282 e1820_t282) (.succ (.succ e1820_t2))) 0))
def e1820_f101 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add (.succ e1820_t0) e1820_t283) (.add (.succ e1820_t0) e1820_t283)) (.succ e1820_t0)) 0))
def e1820_f102 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t284 e1820_t284) (.succ e1820_t153)) 0))
def e1820_f103 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t204 (.add (.mul e1820_t285 e1820_t285) (.var 24928))) (.add e1820_t204 (.add (.mul e1820_t285 e1820_t285) (.var 24928)))) e1820_t204) 0)
def e1820_f104 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t288 e1820_t288) (.succ (.succ (.succ (.succ e1820_t30))))) 0)
def e1820_f105 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add e1820_t206 (.add (.mul e1820_t292 e1820_t292) e1820_t256)) (.add e1820_t206 (.add (.mul e1820_t292 e1820_t292) e1820_t256))) e1820_t206) 0))
def e1820_f106 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t295 e1820_t295) (.succ (.succ (.succ (.succ (.succ e1820_t32)))))) 0)
def e1820_f107 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add e1820_t167 (.add (.mul e1820_t296 e1820_t296) (.var 24930))) (.add e1820_t167 (.add (.mul e1820_t296 e1820_t296) (.var 24930)))) e1820_t167) 0))
def e1820_f108 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t297 e1820_t297) (.succ (.succ e1820_t1))) 0)
def e1820_f109 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t299 e1820_t299) (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0))))))) 0)
def e1820_f110 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t300 e1820_t300) (.succ (.succ (.succ (.succ e1820_t0))))) 0))
def e1820_f111 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t302 e1820_t302) (.succ (.succ (.succ e1820_t29)))) 0)
def e1820_f112 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f111) (.not (.mem (.add (.mul e1820_t301 e1820_t301) e1820_t17) 0)))
def e1820_f113 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t73 (.add (.mul e1820_t275 e1820_t275) e1820_t256)) (.add e1820_t73 (.add (.mul e1820_t275 e1820_t275) e1820_t256))) e1820_t73) 0)
def e1820_f114 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t73 (.add (.mul e1820_t277 e1820_t277) e1820_t256)) (.add e1820_t73 (.add (.mul e1820_t277 e1820_t277) e1820_t256))) e1820_t73) 0)
def e1820_f115 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f93) (.or (.not e1820_f94) (.not e1820_f95)))
def e1820_f116 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f90) (.or (.not e1820_f91) (.or (.not e1820_f92) e1820_f115)))
def e1820_f117 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f88)
def e1820_f118 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f89)
def e1820_f119 : ProtocolC.VerifiedReplay.Formula := (.or e1820_f118 e1820_f116)
def e1820_f120 : ProtocolC.VerifiedReplay.Formula := (.or e1820_f117 e1820_f119)
def e1820_f121 : ProtocolC.VerifiedReplay.Formula := (.allN 24931 e1820_f120)
def e1820_f122 : ProtocolC.VerifiedReplay.Formula := (.allN 24930 e1820_f121)
def e1820_f123 : ProtocolC.VerifiedReplay.Formula := (.allN 24929 e1820_f122)
def e1820_f124 : ProtocolC.VerifiedReplay.Formula := (.allN 24928 e1820_f123)
def e1820_f125 : ProtocolC.VerifiedReplay.Formula := (.allN 24927 e1820_f124)
def e1820_f126 : ProtocolC.VerifiedReplay.Formula := (.allN 24926 e1820_f125)
def e1820_f127 : ProtocolC.VerifiedReplay.Formula := (.allN 24925 e1820_f126)
def e1820_f128 : ProtocolC.VerifiedReplay.Formula := (.allN 24924 e1820_f127)
def e1820_f129 : ProtocolC.VerifiedReplay.Formula := (.allN 24923 e1820_f128)
def e1820_f130 : ProtocolC.VerifiedReplay.Formula := (.allN 24922 e1820_f129)
def e1820_f131 : ProtocolC.VerifiedReplay.Formula := (.allN 24921 e1820_f130)
def e1820_f132 : ProtocolC.VerifiedReplay.Formula := (.allN 24920 e1820_f131)
def e1820_f133 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f14 e1820_f132)
def e1820_f134 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f13 e1820_f133)
def e1820_f135 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f12 e1820_f134)
def e1820_f136 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f87 e1820_f135)
def e1820_f137 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f85 e1820_f136)
def e1820_f138 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f83 e1820_f137)
def e1820_f139 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f9 e1820_f138)
def e1820_f140 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f81 e1820_f139)
def e1820_f141 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f79 e1820_f140)
def e1820_f142 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f78 e1820_f141)
def e1820_f143 : ProtocolC.VerifiedReplay.Formula := (.allS 0 (.imp (.allN 0 (.mem (.add (.mul e1820_t144 e1820_t144) e1820_t143) 0)) (.imp e1820_f40 (.imp e1820_f45 (.imp e1820_f48 (.imp e1820_f75 (.imp e1820_f76 (.imp e1820_f77 (.imp e1820_f5 (.imp e1820_f6 (.imp e1820_f49 (.imp e1820_f69 e1820_f142))))))))))))
def e1820_f144 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.mem (.add (.mul e1820_t304 e1820_t304) e1820_t2) 0))))
def e1820_f145 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.or (.or e1820_f41 (.or (.not (.mem (.add e1820_t308 e1820_t2) 0)) (.not (.mem (.add e1820_t310 e1820_t204) 0)))) (.mem (.add (.mul (.add (.succ (.succ e1820_t140)) (.add e1820_t315 e1820_t16)) (.add (.succ (.succ e1820_t140)) (.add e1820_t315 e1820_t16))) (.succ (.succ e1820_t140))) 0))))))))
def e1820_f146 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.or (.or (.not (.mem (.add (.mul (.add e1820_t17 e1820_t39) (.add e1820_t17 e1820_t39)) e1820_t17) 0)) (.not (.mem (.add (.mul (.add (.succ (.succ e1820_t140)) e1820_t152) (.add (.succ (.succ e1820_t140)) e1820_t152)) (.succ (.succ e1820_t140))) 0))) (.mem (.add (.mul (.add e1820_t17 e1820_t161) (.add e1820_t17 e1820_t161)) e1820_t17) 0))))))
def e1820_f147 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t204 (.add (.mul e1820_t317 e1820_t317) (.var 80607))) (.add e1820_t204 (.add (.mul e1820_t317 e1820_t317) (.var 80607)))) e1820_t204) 0)
def e1820_f148 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t204 (.add (.mul e1820_t320 e1820_t320) (.var 80607))) (.add e1820_t204 (.add (.mul e1820_t320 e1820_t320) (.var 80607)))) e1820_t204) 0)
def e1820_f149 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t324 e1820_t324) (.succ (.succ e1820_t2))) 0))
def e1820_f150 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add (.succ e1820_t0) e1820_t325) (.add (.succ e1820_t0) e1820_t325)) (.succ e1820_t0)) 0))
def e1820_f151 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t326 e1820_t326) (.succ e1820_t153)) 0))
def e1820_f152 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t204 (.add (.mul e1820_t327 e1820_t327) (.var 80607))) (.add e1820_t204 (.add (.mul e1820_t327 e1820_t327) (.var 80607)))) e1820_t204) 0)
def e1820_f153 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t17 (.add (.mul e1820_t332 e1820_t332) (.var 80609))) (.add e1820_t17 (.add (.mul e1820_t332 e1820_t332) (.var 80609)))) e1820_t17) 0)
def e1820_f154 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t336 e1820_t336) (.succ (.succ e1820_t2))) 0))
def e1820_f155 : ProtocolC.VerifiedReplay.Formula := (.or (.not (.mem (.add (.mul e1820_t338 e1820_t338) e1820_t2) 0)) (.not (.mem (.add (.mul e1820_t340 e1820_t340) e1820_t204) 0)))
def e1820_f156 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t342 e1820_t342) (.succ (.succ e1820_t140))) 0)
def e1820_f157 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t17 (.add (.mul e1820_t343 e1820_t343) (.var 80609))) (.add e1820_t17 (.add (.mul e1820_t343 e1820_t343) (.var 80609)))) e1820_t17) 0)
def e1820_f158 : ProtocolC.VerifiedReplay.Formula := (.allN 80608 e1820_f148)
def e1820_f159 : ProtocolC.VerifiedReplay.Formula := (.allN 80607 e1820_f158)
def e1820_f160 : ProtocolC.VerifiedReplay.Formula := (.allN 80610 e1820_f153)
def e1820_f161 : ProtocolC.VerifiedReplay.Formula := (.allN 80609 e1820_f160)
def e1820_f162 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f159 e1820_f161)
def e1820_f163 : ProtocolC.VerifiedReplay.Formula := (.allS 0 (.imp (.allN 0 (.mem (.add (.mul e1820_t144 e1820_t144) e1820_t143) 0)) (.imp e1820_f40 (.imp e1820_f45 (.imp e1820_f75 (.imp e1820_f76 (.imp e1820_f77 (.imp e1820_f5 (.imp e1820_f6 (.imp e1820_f144 (.imp e1820_f145 (.imp e1820_f146 e1820_f162))))))))))))
def e1820_f164 : ProtocolC.VerifiedReplay.Formula := (.eq (.add (.succ (.var 80601)) (.var 80602)) (.succ (.add (.var 80601) (.var 80602))))
def e1820_f165 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t345 e1820_t345) (.succ (.succ (.succ e1820_t0)))) 0)
def e1820_f166 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t348 e1820_t348) (.succ (.succ (.succ e1820_t0)))) 0)
def e1820_f167 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t349 e1820_t349) (.succ (.succ e1820_t1))) 0)
def e1820_f168 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t351 e1820_t351) (.succ (.succ e1820_t1))) 0)
def e1820_f169 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t354 e1820_t354) (.succ (.succ (.succ e1820_t140)))) 0)
def e1820_f170 : ProtocolC.VerifiedReplay.Formula := (.allN 80606 (.mem (.add (.mul e1820_t357 e1820_t357) (.succ (.succ (.succ e1820_t140)))) 0))
def e1820_f171 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t363 e1820_t363) (.succ (.succ e1820_t2))) 0))
def e1820_f172 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add (.succ (.succ (.succ e1820_t0))) e1820_t364) (.add (.succ (.succ (.succ e1820_t0))) e1820_t364)) (.succ (.succ (.succ e1820_t0)))) 0))
def e1820_f173 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t366 e1820_t366) (.succ (.succ (.succ e1820_t140)))) 0))
def e1820_f174 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t368 e1820_t368) (.succ (.succ (.succ e1820_t140)))) 0)
def e1820_f175 : ProtocolC.VerifiedReplay.Formula := (.allN 80604 e1820_f167)
def e1820_f176 : ProtocolC.VerifiedReplay.Formula := (.allN 80605 e1820_f170)
def e1820_f177 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f175 e1820_f176)
def e1820_f178 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f69 e1820_f177)
def e1820_f179 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f49 e1820_f178)
def e1820_f180 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f47 e1820_f179)
def e1820_f181 : ProtocolC.VerifiedReplay.Formula := (.allS 0 (.imp e1820_f33 (.imp e1820_f35 (.imp e1820_f36 (.imp (.allN 0 (.allN 1 (.allN 2 e1820_f37))) (.imp (.allN 0 (.mem (.add (.mul e1820_t144 e1820_t144) e1820_t143) 0)) (.imp e1820_f39 (.imp e1820_f40 (.imp e1820_f42 (.imp e1820_f44 (.imp e1820_f45 (.imp e1820_f46 e1820_f180))))))))))))
def e1820_f182 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.mem (.add (.mul e1820_t376 e1820_t376) e1820_t369) 0))))))
def e1820_f183 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add e1820_t378 (.succ (.succ (.succ (.succ (.succ (.succ e1820_t167))))))) 0))
def e1820_f184 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.or (.or e1820_f183 (.not (.mem (.add e1820_t228 (.succ e1820_t0)) 0))) (.mem (.add (.mul e1820_t379 e1820_t379) (.succ (.succ (.succ (.succ (.succ e1820_t167)))))) 0)))))))))
def e1820_f185 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or (.not (.mem e1820_t382 0)) (.or (.not e1820_f80) (.not e1820_f84))) (.mem (.add (.mul e1820_t384 e1820_t384) e1820_t383) 0))))))))))
def e1820_f186 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t390 0)
def e1820_f187 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t393 0)
def e1820_f188 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or (.not (.mem e1820_t387 0)) (.or (.not e1820_f186) (.not e1820_f187))) (.mem (.add (.mul e1820_t394 e1820_t394) (.succ (.succ (.succ e1820_t30)))) 0))))))))))
def e1820_f189 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t396 e1820_t396) (.succ (.succ (.succ e1820_t3)))) 0)
def e1820_f190 : ProtocolC.VerifiedReplay.Formula := (.eq (.add (.succ (.var 313)) (.mul (.var 24923) (.var 24923))) (.succ (.mul (.var 24926) (.var 24927))))
def e1820_f191 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add (.succ e1820_t0) e1820_t174) (.add (.succ e1820_t0) e1820_t174)) (.succ e1820_t0)) 0))
def e1820_f192 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t399 e1820_t399) (.succ (.succ (.succ (.succ (.succ e1820_t167)))))) 0)
def e1820_f193 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add e1820_t369 (.add (.mul e1820_t405 e1820_t405) e1820_t256)) (.add e1820_t369 (.add (.mul e1820_t405 e1820_t405) e1820_t256))) e1820_t369) 0))
def e1820_f194 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add e1820_t204 (.add (.mul e1820_t407 e1820_t407) (.var 24920))) (.add e1820_t204 (.add (.mul e1820_t407 e1820_t407) (.var 24920)))) e1820_t204) 0))
def e1820_f195 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t383 (.add (.mul e1820_t409 e1820_t409) e1820_t256)) (.add e1820_t383 (.add (.mul e1820_t409 e1820_t409) e1820_t256))) e1820_t383) 0)
def e1820_f196 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f91) (.not (.mem (.add (.mul e1820_t412 e1820_t412) e1820_t17) 0)))
def e1820_f197 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t415 e1820_t415) (.succ (.succ (.succ (.succ (.succ e1820_t30)))))) 0)
def e1820_f198 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add e1820_t204 (.add (.mul e1820_t418 e1820_t418) e1820_t410)) (.add e1820_t204 (.add (.mul e1820_t418 e1820_t418) e1820_t410))) e1820_t204) 0))
def e1820_f199 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t421 e1820_t421) (.succ (.succ (.succ (.succ e1820_t30))))) 0)
def e1820_f200 : ProtocolC.VerifiedReplay.Formula := (.or e1820_f105 (.not (.mem (.add (.mul e1820_t424 e1820_t424) e1820_t17) 0)))
def e1820_f201 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t427 e1820_t427) (.succ (.succ (.succ (.succ (.succ e1820_t32)))))) 0)
def e1820_f202 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t430 e1820_t430) (.succ (.succ (.succ e1820_t140)))) 0))
def e1820_f203 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t431 e1820_t431) (.succ (.succ e1820_t1))) 0))
def e1820_f204 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t433 e1820_t433) (.succ (.succ (.succ (.succ (.succ (.succ e1820_t0))))))) 0)
def e1820_f205 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f189) (.or (.not e1820_f91) (.allN 313 (.not e1820_f190))))
def e1820_f206 : ProtocolC.VerifiedReplay.Formula := (.or e1820_f118 e1820_f205)
def e1820_f207 : ProtocolC.VerifiedReplay.Formula := (.or e1820_f117 e1820_f206)
def e1820_f208 : ProtocolC.VerifiedReplay.Formula := (.allN 24927 e1820_f207)
def e1820_f209 : ProtocolC.VerifiedReplay.Formula := (.allN 24926 e1820_f208)
def e1820_f210 : ProtocolC.VerifiedReplay.Formula := (.allN 24925 e1820_f209)
def e1820_f211 : ProtocolC.VerifiedReplay.Formula := (.allN 24924 e1820_f210)
def e1820_f212 : ProtocolC.VerifiedReplay.Formula := (.allN 24923 e1820_f211)
def e1820_f213 : ProtocolC.VerifiedReplay.Formula := (.allN 24922 e1820_f212)
def e1820_f214 : ProtocolC.VerifiedReplay.Formula := (.allN 24921 e1820_f213)
def e1820_f215 : ProtocolC.VerifiedReplay.Formula := (.allN 24920 e1820_f214)
def e1820_f216 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f14 e1820_f215)
def e1820_f217 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f13 e1820_f216)
def e1820_f218 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f12 e1820_f217)
def e1820_f219 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f87 e1820_f218)
def e1820_f220 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f85 e1820_f219)
def e1820_f221 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f83 e1820_f220)
def e1820_f222 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f188 e1820_f221)
def e1820_f223 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f9 e1820_f222)
def e1820_f224 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f185 e1820_f223)
def e1820_f225 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f184 e1820_f224)
def e1820_f226 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f81 e1820_f225)
def e1820_f227 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f79 e1820_f226)
def e1820_f228 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f78 e1820_f227)
def e1820_f229 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f182 e1820_f228)
def e1820_f230 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f69 e1820_f229)
def e1820_f231 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f49 e1820_f230)
def e1820_f232 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f146 e1820_f231)
def e1820_f233 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f145 e1820_f232)
def e1820_f234 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f144 e1820_f233)
def e1820_f235 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f6 e1820_f234)
def e1820_f236 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f5 e1820_f235)
def e1820_f237 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f77 e1820_f236)
def e1820_f238 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f76 e1820_f237)
def e1820_f239 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f75 e1820_f238)
def e1820_f240 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f48 e1820_f239)
def e1820_f241 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f47 e1820_f240)
def e1820_f242 : ProtocolC.VerifiedReplay.Formula := (.allS 0 (.imp e1820_f33 (.imp e1820_f35 (.imp e1820_f36 (.imp (.allN 0 (.allN 1 (.allN 2 e1820_f37))) (.imp (.allN 0 (.mem (.add (.mul e1820_t144 e1820_t144) e1820_t143) 0)) (.imp e1820_f39 (.imp e1820_f40 (.imp e1820_f42 (.imp e1820_f44 (.imp e1820_f45 (.imp e1820_f46 e1820_f241))))))))))))
def e1820_f243 : ProtocolC.VerifiedReplay.Formula := (.eq (.add (.add (.var 80620) (.succ (.succ (.succ .zero)))) (.var 80630)) e1820_t434)
def e1820_f244 : ProtocolC.VerifiedReplay.Formula := (.eq (.add (.add (.var 80620) (.succ (.succ (.succ .zero)))) (.var 80633)) e1820_t439)
def e1820_f245 : ProtocolC.VerifiedReplay.Formula := (.eq (.add (.succ e1820_t143) (.var 80634)) (.add (.succ e1820_t143) e1820_t440))
def e1820_f246 : ProtocolC.VerifiedReplay.Formula := (.allN 80620 (.allN 80621 (.allN 80622 (.allN 80623 (.allN 80624 (.allN 80625 (.allN 80626 (.and (.and (.exN 80630 e1820_f243) (.and (.exN 80631 (.eq e1820_t441 e1820_t442)) (.exN 80632 (.eq e1820_t443 e1820_t436)))) (.and (.eq (.add e1820_t437 e1820_t444) (.succ e1820_t143)) (.and (.exN 80633 e1820_f244) (.exN 80634 e1820_f245)))))))))))
def e1820_f247 : ProtocolC.VerifiedReplay.Formula := (.allN 80701 (.imp (.eq (.add (.var 80701) (.var 80702)) .zero) (.and (.eq (.var 80701) .zero) (.eq (.var 80702) .zero))))
def e1820_f248 : ProtocolC.VerifiedReplay.Formula := (.allN 80703 (.imp (.eq (.mul (.succ (.var 80703)) (.var 80704)) .zero) (.eq (.var 80704) .zero)))
def e1820_f249 : ProtocolC.VerifiedReplay.Formula := (.allN 80705 (.imp (.eq (.mul (.var 80705) (.var 80706)) (.succ .zero)) (.and (.eq (.var 80705) (.succ .zero)) (.eq (.var 80706) (.succ .zero)))))
def e1820_f250 : ProtocolC.VerifiedReplay.Formula := (.imp (.eq (.mul (.var 80705) (.succ (.var 80706))) (.succ .zero)) (.and (.eq (.var 80705) (.succ .zero)) (.eq (.succ (.var 80706)) (.succ .zero))))
def e1820_f251 : ProtocolC.VerifiedReplay.Formula := (.eq (.mul (.mul e1820_t446 (.var 62)) (.var 63)) (.succ .zero))
def e1820_f252 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 55) (.succ .zero))
def e1820_f253 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 56) (.succ .zero))
def e1820_f254 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f252 e1820_f253)
def e1820_f255 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 57) (.succ .zero))
def e1820_f256 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 58) (.succ .zero))
def e1820_f257 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f255 e1820_f256)
def e1820_f258 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f254 e1820_f257)
def e1820_f259 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 59) (.succ .zero))
def e1820_f260 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 60) (.succ .zero))
def e1820_f261 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f259 e1820_f260)
def e1820_f262 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 61) (.succ .zero))
def e1820_f263 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 62) (.succ .zero))
def e1820_f264 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 63) (.succ .zero))
def e1820_f265 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f263 e1820_f264)
def e1820_f266 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f262 e1820_f265)
def e1820_f267 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f261 e1820_f266)
def e1820_f268 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 55) .zero)
def e1820_f269 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f268)
def e1820_f270 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 56) .zero)
def e1820_f271 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f270)
def e1820_f272 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f269 e1820_f271)
def e1820_f273 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 57) .zero)
def e1820_f274 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f273)
def e1820_f275 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 58) .zero)
def e1820_f276 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f275)
def e1820_f277 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f274 e1820_f276)
def e1820_f278 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f272 e1820_f277)
def e1820_f279 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 59) .zero)
def e1820_f280 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f279)
def e1820_f281 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 60) .zero)
def e1820_f282 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f281)
def e1820_f283 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f280 e1820_f282)
def e1820_f284 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 61) .zero)
def e1820_f285 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f284)
def e1820_f286 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 62) .zero)
def e1820_f287 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f286)
def e1820_f288 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 63) .zero)
def e1820_f289 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f288)
def e1820_f290 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f287 e1820_f289)
def e1820_f291 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f285 e1820_f290)
def e1820_f292 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f283 e1820_f291)
def e1820_f293 : ProtocolC.VerifiedReplay.Formula := (.allN 55 (.allN 56 (.allN 57 (.allN 58 (.allN 59 (.allN 60 (.allN 61 (.allN 62 (.allN 63 (.imp e1820_f251 (.and (.and e1820_f258 e1820_f267) (.and e1820_f278 e1820_f292))))))))))))
def e1820_f294 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t449 0)
def e1820_f295 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or e1820_f183 (.or (.not e1820_f294) (.not e1820_f8))) (.mem (.add (.mul e1820_t450 e1820_t450) (.succ (.succ (.succ (.succ (.succ (.succ e1820_t33))))))) 0))))))))))
def e1820_f296 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t456 0)
def e1820_f297 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or (.not (.mem e1820_t453 0)) (.or (.not e1820_f296) (.not e1820_f8))) (.mem (.add (.mul e1820_t457 e1820_t457) (.succ (.succ (.succ (.succ (.succ e1820_t33)))))) 0))))))))))
def e1820_f298 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t463 0)
def e1820_f299 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or (.not (.mem e1820_t460 0)) (.or (.not e1820_f298) (.not e1820_f8))) (.mem (.add (.mul e1820_t464 e1820_t464) (.succ (.succ (.succ (.succ e1820_t33))))) 0))))))))))
def e1820_f300 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t471 0)
def e1820_f301 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or (.not (.mem e1820_t467 0)) (.or (.not e1820_f300) (.not e1820_f8))) (.mem (.add (.mul e1820_t472 e1820_t472) (.succ (.succ (.succ e1820_t33)))) 0))))))))))
def e1820_f302 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t478 0)
def e1820_f303 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or (.not (.mem e1820_t475 0)) (.or (.not e1820_f302) (.not e1820_f8))) (.mem (.add (.mul e1820_t479 e1820_t479) (.succ (.succ e1820_t33))) 0))))))))))
def e1820_f304 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t485 0)
def e1820_f305 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or (.not (.mem e1820_t482 0)) (.or (.not e1820_f304) (.not e1820_f8))) (.mem (.add (.mul e1820_t487 e1820_t487) e1820_t486) 0))))))))))
def e1820_f306 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t493 0)
def e1820_f307 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or (.not (.mem e1820_t490 0)) (.or (.not e1820_f306) (.not e1820_f8))) (.mem (.add (.mul e1820_t494 e1820_t494) (.succ e1820_t33)) 0))))))))))
def e1820_f308 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t500 0)
def e1820_f309 : ProtocolC.VerifiedReplay.Formula := (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5 (.allN 6 (.allN 7 (.or (.or (.not (.mem e1820_t497 0)) (.or (.not e1820_f308) (.not e1820_f8))) (.mem (.add (.mul e1820_t501 e1820_t501) e1820_t33) 0))))))))))
def e1820_f310 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t95 (.add (.mul e1820_t504 e1820_t504) e1820_t502)) (.add e1820_t95 (.add (.mul e1820_t504 e1820_t504) e1820_t502))) e1820_t95) 0)
def e1820_f311 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t29 (.add (.mul e1820_t508 e1820_t508) e1820_t506)) (.add e1820_t29 (.add (.mul e1820_t508 e1820_t508) e1820_t506))) e1820_t29) 0)
def e1820_f312 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t514 e1820_t514) (.succ (.succ e1820_t29))) 0)
def e1820_f313 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t468 (.add (.mul e1820_t516 e1820_t516) e1820_t506)) (.add e1820_t468 (.add (.mul e1820_t516 e1820_t516) e1820_t506))) e1820_t468) 0)
def e1820_f314 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t519 e1820_t519) (.succ (.succ e1820_t468))) 0)
def e1820_f315 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t525 e1820_t525) (.succ (.succ (.succ (.succ (.succ (.succ e1820_t94))))))) 0)
def e1820_f316 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t528 e1820_t528) (.succ (.succ (.succ (.succ e1820_t94))))) 0)
def e1820_f317 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t531 e1820_t531) (.succ (.succ (.succ e1820_t29)))) 0)
def e1820_f318 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul (.add e1820_t214 (.add (.mul e1820_t535 e1820_t535) e1820_t506)) (.add e1820_t214 (.add (.mul e1820_t535 e1820_t535) e1820_t506))) e1820_t214) 0))
def e1820_f319 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t538 e1820_t538) (.succ (.succ (.succ (.succ (.succ (.succ e1820_t167))))))) 0)
def e1820_f320 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f311) (.not (.mem (.add (.mul e1820_t542 e1820_t542) e1820_t17) 0)))
def e1820_f321 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t545 e1820_t545) (.succ (.succ (.succ (.succ (.succ (.succ e1820_t33))))))) 0)
def e1820_f322 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t511 e1820_t511) (.succ e1820_t29)) 0))
def e1820_f323 : ProtocolC.VerifiedReplay.Formula := (.or e1820_f322 (.not (.mem (.add (.mul e1820_t548 e1820_t548) e1820_t17) 0)))
def e1820_f324 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t551 e1820_t551) (.succ (.succ (.succ (.succ (.succ e1820_t33)))))) 0)
def e1820_f325 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f312) (.not (.mem (.add (.mul e1820_t553 e1820_t553) e1820_t17) 0)))
def e1820_f326 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t556 e1820_t556) (.succ (.succ (.succ (.succ e1820_t33))))) 0)
def e1820_f327 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f313) (.not (.mem (.add (.mul e1820_t559 e1820_t559) e1820_t17) 0)))
def e1820_f328 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t562 e1820_t562) (.succ (.succ (.succ e1820_t33)))) 0)
def e1820_f329 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f314) (.not (.mem (.add (.mul e1820_t565 e1820_t565) e1820_t17) 0)))
def e1820_f330 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t568 e1820_t568) (.succ (.succ e1820_t33))) 0)
def e1820_f331 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t522 e1820_t522) (.succ e1820_t383)) 0))
def e1820_f332 : ProtocolC.VerifiedReplay.Formula := (.or e1820_f331 (.not (.mem (.add (.mul e1820_t571 e1820_t571) e1820_t17) 0)))
def e1820_f333 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t486 (.add (.mul e1820_t573 e1820_t573) e1820_t506)) (.add e1820_t486 (.add (.mul e1820_t573 e1820_t573) e1820_t506))) e1820_t486) 0)
def e1820_f334 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f315) (.not (.mem (.add (.mul e1820_t575 e1820_t575) e1820_t17) 0)))
def e1820_f335 : ProtocolC.VerifiedReplay.Formula := (.not (.mem (.add (.mul e1820_t578 e1820_t578) (.succ e1820_t33)) 0))
def e1820_f336 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f316) (.not (.mem (.add (.mul e1820_t581 e1820_t581) e1820_t17) 0)))
def e1820_f337 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t33 (.add (.mul e1820_t583 e1820_t583) e1820_t506)) (.add e1820_t33 (.add (.mul e1820_t583 e1820_t583) e1820_t506))) e1820_t33) 0)
def e1820_f338 : ProtocolC.VerifiedReplay.Formula := (.or (.not e1820_f317) (.not (.mem (.add (.mul e1820_t586 e1820_t586) e1820_t17) 0)))
def e1820_f339 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t73 (.add (.mul e1820_t588 e1820_t588) e1820_t506)) (.add e1820_t73 (.add (.mul e1820_t588 e1820_t588) e1820_t506))) e1820_t73) 0)
def e1820_f340 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t73 (.add (.mul e1820_t537 e1820_t537) e1820_t506)) (.add e1820_t73 (.add (.mul e1820_t537 e1820_t537) e1820_t506))) e1820_t73) 0)
def e1820_f341 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t590 0)
def e1820_f342 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t592 0)
def e1820_f343 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f317 e1820_f251)
def e1820_f344 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f316 e1820_f343)
def e1820_f345 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f315 e1820_f344)
def e1820_f346 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f342 e1820_f345)
def e1820_f347 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f314 e1820_f346)
def e1820_f348 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f313 e1820_f347)
def e1820_f349 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f312 e1820_f348)
def e1820_f350 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f341 e1820_f349)
def e1820_f351 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f311 e1820_f350)
def e1820_f352 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f310 e1820_f351)
def e1820_f353 : ProtocolC.VerifiedReplay.Formula := (.allN 63 e1820_f352)
def e1820_f354 : ProtocolC.VerifiedReplay.Formula := (.allN 62 e1820_f353)
def e1820_f355 : ProtocolC.VerifiedReplay.Formula := (.allN 61 e1820_f354)
def e1820_f356 : ProtocolC.VerifiedReplay.Formula := (.allN 60 e1820_f355)
def e1820_f357 : ProtocolC.VerifiedReplay.Formula := (.allN 59 e1820_f356)
def e1820_f358 : ProtocolC.VerifiedReplay.Formula := (.allN 58 e1820_f357)
def e1820_f359 : ProtocolC.VerifiedReplay.Formula := (.allN 57 e1820_f358)
def e1820_f360 : ProtocolC.VerifiedReplay.Formula := (.allN 56 e1820_f359)
def e1820_f361 : ProtocolC.VerifiedReplay.Formula := (.allN 55 e1820_f360)
def e1820_f362 : ProtocolC.VerifiedReplay.Formula := (.allN 54 e1820_f361)
def e1820_f363 : ProtocolC.VerifiedReplay.Formula := (.allN 53 e1820_f362)
def e1820_f364 : ProtocolC.VerifiedReplay.Formula := (.allN 52 e1820_f363)
def e1820_f365 : ProtocolC.VerifiedReplay.Formula := (.allN 51 e1820_f364)
def e1820_f366 : ProtocolC.VerifiedReplay.Formula := (.allN 50 e1820_f365)
def e1820_f367 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f14 e1820_f366)
def e1820_f368 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f13 e1820_f367)
def e1820_f369 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f9 e1820_f368)
def e1820_f370 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f309 e1820_f369)
def e1820_f371 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f307 e1820_f370)
def e1820_f372 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f305 e1820_f371)
def e1820_f373 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f303 e1820_f372)
def e1820_f374 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f301 e1820_f373)
def e1820_f375 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f299 e1820_f374)
def e1820_f376 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f297 e1820_f375)
def e1820_f377 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f295 e1820_f376)
def e1820_f378 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f81 e1820_f377)
def e1820_f379 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f79 e1820_f378)
def e1820_f380 : ProtocolC.VerifiedReplay.Formula := (.allS 0 (.imp (.allN 0 (.mem (.add (.mul e1820_t144 e1820_t144) e1820_t143) 0)) (.imp e1820_f40 (.imp e1820_f45 (.imp e1820_f75 (.imp e1820_f76 (.imp e1820_f77 (.imp e1820_f5 (.imp e1820_f6 (.imp e1820_f144 (.imp e1820_f145 (.imp e1820_f146 e1820_f379))))))))))))
def e1820_f381 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t95 (.add (.mul e1820_t595 e1820_t595) e1820_t593)) (.add e1820_t95 (.add (.mul e1820_t595 e1820_t595) e1820_t593))) e1820_t95) 0)
def e1820_f382 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t29 (.add (.mul e1820_t599 e1820_t599) e1820_t597)) (.add e1820_t29 (.add (.mul e1820_t599 e1820_t599) e1820_t597))) e1820_t29) 0)
def e1820_f383 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t605 e1820_t605) (.succ (.succ e1820_t29))) 0)
def e1820_f384 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul (.add e1820_t468 (.add (.mul e1820_t607 e1820_t607) e1820_t597)) (.add e1820_t468 (.add (.mul e1820_t607 e1820_t607) e1820_t597))) e1820_t468) 0)
def e1820_f385 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t610 e1820_t610) (.succ (.succ e1820_t468))) 0)
def e1820_f386 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t616 e1820_t616) (.succ (.succ (.succ (.succ (.succ (.succ e1820_t94))))))) 0)
def e1820_f387 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t619 e1820_t619) (.succ (.succ (.succ (.succ e1820_t94))))) 0)
def e1820_f388 : ProtocolC.VerifiedReplay.Formula := (.mem (.add (.mul e1820_t622 e1820_t622) (.succ (.succ (.succ e1820_t29)))) 0)
def e1820_f389 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t633 0)
def e1820_f390 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t635 0)
def e1820_f391 : ProtocolC.VerifiedReplay.Formula := (.eq e1820_t644 (.succ .zero))
def e1820_f392 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80745) (.succ .zero))
def e1820_f393 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80746) (.succ .zero))
def e1820_f394 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f392 e1820_f393)
def e1820_f395 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80747) (.succ .zero))
def e1820_f396 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80748) (.succ .zero))
def e1820_f397 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f395 e1820_f396)
def e1820_f398 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f394 e1820_f397)
def e1820_f399 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80749) (.succ .zero))
def e1820_f400 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80750) (.succ .zero))
def e1820_f401 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f399 e1820_f400)
def e1820_f402 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80751) (.succ .zero))
def e1820_f403 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80752) (.succ .zero))
def e1820_f404 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80753) (.succ .zero))
def e1820_f405 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f403 e1820_f404)
def e1820_f406 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f402 e1820_f405)
def e1820_f407 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f401 e1820_f406)
def e1820_f408 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f398 e1820_f407)
def e1820_f409 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f391 e1820_f408)
def e1820_f410 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80745) .zero)
def e1820_f411 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f410)
def e1820_f412 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80746) .zero)
def e1820_f413 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f412)
def e1820_f414 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f411 e1820_f413)
def e1820_f415 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80747) .zero)
def e1820_f416 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f415)
def e1820_f417 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80748) .zero)
def e1820_f418 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f417)
def e1820_f419 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f416 e1820_f418)
def e1820_f420 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f414 e1820_f419)
def e1820_f421 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80749) .zero)
def e1820_f422 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f421)
def e1820_f423 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80750) .zero)
def e1820_f424 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f423)
def e1820_f425 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f422 e1820_f424)
def e1820_f426 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80751) .zero)
def e1820_f427 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f426)
def e1820_f428 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80752) .zero)
def e1820_f429 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f428)
def e1820_f430 : ProtocolC.VerifiedReplay.Formula := (.eq (.var 80753) .zero)
def e1820_f431 : ProtocolC.VerifiedReplay.Formula := (.not e1820_f430)
def e1820_f432 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f429 e1820_f431)
def e1820_f433 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f427 e1820_f432)
def e1820_f434 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f425 e1820_f433)
def e1820_f435 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f420 e1820_f434)
def e1820_f436 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t656 0)
def e1820_f437 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t659 0)
def e1820_f438 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f436 e1820_f437)
def e1820_f439 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t662 0)
def e1820_f440 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t665 0)
def e1820_f441 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f439 e1820_f440)
def e1820_f442 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f438 e1820_f441)
def e1820_f443 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t668 0)
def e1820_f444 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t671 0)
def e1820_f445 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f443 e1820_f444)
def e1820_f446 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t674 0)
def e1820_f447 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t677 0)
def e1820_f448 : ProtocolC.VerifiedReplay.Formula := (.mem e1820_t680 0)
def e1820_f449 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f447 e1820_f448)
def e1820_f450 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f446 e1820_f449)
def e1820_f451 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f445 e1820_f450)
def e1820_f452 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f442 e1820_f451)
def e1820_f453 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f435 e1820_f452)
def e1820_f454 : ProtocolC.VerifiedReplay.Formula := (.and e1820_f409 e1820_f453)
def e1820_f455 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f388 e1820_f454)
def e1820_f456 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f387 e1820_f455)
def e1820_f457 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f386 e1820_f456)
def e1820_f458 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f390 e1820_f457)
def e1820_f459 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f385 e1820_f458)
def e1820_f460 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f384 e1820_f459)
def e1820_f461 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f383 e1820_f460)
def e1820_f462 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f389 e1820_f461)
def e1820_f463 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f382 e1820_f462)
def e1820_f464 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f381 e1820_f463)
def e1820_f465 : ProtocolC.VerifiedReplay.Formula := (.allN 80753 e1820_f464)
def e1820_f466 : ProtocolC.VerifiedReplay.Formula := (.allN 80752 e1820_f465)
def e1820_f467 : ProtocolC.VerifiedReplay.Formula := (.allN 80751 e1820_f466)
def e1820_f468 : ProtocolC.VerifiedReplay.Formula := (.allN 80750 e1820_f467)
def e1820_f469 : ProtocolC.VerifiedReplay.Formula := (.allN 80749 e1820_f468)
def e1820_f470 : ProtocolC.VerifiedReplay.Formula := (.allN 80748 e1820_f469)
def e1820_f471 : ProtocolC.VerifiedReplay.Formula := (.allN 80747 e1820_f470)
def e1820_f472 : ProtocolC.VerifiedReplay.Formula := (.allN 80746 e1820_f471)
def e1820_f473 : ProtocolC.VerifiedReplay.Formula := (.allN 80745 e1820_f472)
def e1820_f474 : ProtocolC.VerifiedReplay.Formula := (.allN 80744 e1820_f473)
def e1820_f475 : ProtocolC.VerifiedReplay.Formula := (.allN 80743 e1820_f474)
def e1820_f476 : ProtocolC.VerifiedReplay.Formula := (.allN 80742 e1820_f475)
def e1820_f477 : ProtocolC.VerifiedReplay.Formula := (.allN 80741 e1820_f476)
def e1820_f478 : ProtocolC.VerifiedReplay.Formula := (.allN 80740 e1820_f477)
def e1820_f479 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f14 e1820_f478)
def e1820_f480 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f13 e1820_f479)
def e1820_f481 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f9 e1820_f480)
def e1820_f482 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f309 e1820_f481)
def e1820_f483 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f307 e1820_f482)
def e1820_f484 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f305 e1820_f483)
def e1820_f485 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f303 e1820_f484)
def e1820_f486 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f301 e1820_f485)
def e1820_f487 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f299 e1820_f486)
def e1820_f488 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f297 e1820_f487)
def e1820_f489 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f295 e1820_f488)
def e1820_f490 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f81 e1820_f489)
def e1820_f491 : ProtocolC.VerifiedReplay.Formula := (.imp e1820_f79 e1820_f490)
def e1820_f492 : ProtocolC.VerifiedReplay.Formula := (.allS 0 (.imp (.allN 0 (.mem (.add (.mul e1820_t144 e1820_t144) e1820_t143) 0)) (.imp e1820_f40 (.imp e1820_f45 (.imp e1820_f75 (.imp e1820_f76 (.imp e1820_f77 (.imp e1820_f5 (.imp e1820_f6 (.imp e1820_f144 (.imp e1820_f145 (.imp e1820_f146 e1820_f491))))))))))))
def e1820_f493 : ProtocolC.VerifiedReplay.Formula := (.eq (.add (.add (.var 80781) (.var 80782)) (.var 80783)) (.add (.var 80781) (.add (.var 80782) (.var 80783))))
def e1820_f494 : ProtocolC.VerifiedReplay.Formula := (.eq (.add (.succ (.succ .zero)) (.var 80771)) (.add (.succ (.succ .zero)) (.var 80763)))
def e1820_f495 : ProtocolC.VerifiedReplay.Formula := (.eq (.add (.succ (.succ (.succ e1820_t143))) (.var 80773)) (.add (.succ (.succ (.succ e1820_t143))) (.var 80762)))
def e1820_f496 : ProtocolC.VerifiedReplay.Formula := (.allN 80760 (.allN 80761 (.allN 80762 (.allN 80763 (.allN 80764 (.allN 80765 (.allN 80766 (.and (.and (.exN 80770 (.eq (.add e1820_t685 (.var 80770)) (.add e1820_t685 (.var 80762)))) (.and (.exN 80771 e1820_f494) (.eq (.mul (.succ e1820_t143) (.succ e1820_t444)) e1820_t684))) (.and (.eq (.mul (.var 80764) (.succ (.succ .zero))) (.add (.add .zero (.var 80764)) (.var 80764))) (.and (.exN 80772 (.eq e1820_t686 e1820_t687)) (.exN 80773 e1820_f495)))))))))))

end ProtocolC.E11Phase18To20KernelFast

