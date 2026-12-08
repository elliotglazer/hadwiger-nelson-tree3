/-
  Protocol C (`PC-NOSHADOW-BRIDGE`): Reflected Line- & Operand-Level Shadow Checker
  and Verified Input-DAG-to-`noShadowDed` Soundness Bridge (`CheckDedNoShadowBridge`)
  ===================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus, VerifiedReplay,
  NatDedToRWCompiler, AlphaNormalizationNoShadow, LiveShardChecks, RealShardReplay}` ONLY —
  ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO hardcoded paths).

  Directly answers the `checkDed_to_NatDed` -> `noShadowDed` bridge requirement:
    1. `vrFormNoShadow` / `stepOperandsNoShadow` / `checkLinesNoShadow`:
       Fast `O(N log N)` kernel-reducible reflected boolean checker over `VerifiedReplay.DedDAG`
       that verifies `TargetCalculus.noShadowingNNF [] []` on EVERY derived line formula AND
       EVERY rule operand (`hyp`, `barNatPi11`, `comp`, `em`, `orleft`, `orright`, `explode`,
       `subst`, `ind`, `witnessN`, `witnessS`).
    2. `vrFormNoShadow_eq_noShadowingNNF`:
       Exact equivalence between the fast direct AST shadow check and
       `TargetCalculus.noShadowingNNF [] [] (nnf (vrFormToTC f) p)` for both polarities `p`.
    3. `checkDed_to_NatDed_public` & `checkLinesNoShadow_implies_noShadowDed`:
       Transparent, public, rule-for-rule equivalent of `NatDedToRWCompiler.checkDed_to_NatDed`
       (whose internal `LineNatDed`/`StoreNatDed`/`checkDedAux_to_LineNatDed` helpers are `private`
       in `NatDedToRWCompiler.lean`), together with the exact kernel soundness bridge theorem proving
       that `checkLinesNoShadow dag = true` implies `noShadowDed` on the converted `NatDed` tree.
    4. `compileCheckDed_certified_of_noShadow`:
       One-shot end-to-end certified compiler turning `checkDed dag = some f`,
       `dagArithInd dag = true`, and `checkLinesNoShadow dag = true` directly into a genuine typed
       `TargetCalculus.RWProof [nnf (vrFormToTC f) .pos]` with BOTH `checkDomain p` AND the literal
       unshared `TargetCalculus.rwLen` upper bound from `NatDedToRWCompiler.compileNatDedToRW_rwLen_le`.
    5. `checkLinesNoShadow_concl_alphaNorm_noop`:
       Couples cleanly with `AlphaNormalizationNoShadow.alphaNormIfShadowed`, showing zero overhead
       (exact syntactic identity) on every `checkLinesNoShadow`-certified conclusion formula.
    6. Pure-kernel (`rfl`, ZERO `native_decide`) positive certifications on real repository shards
       (`arith_comm_assoc_cert`, `p10_1_cert`, `p10_1_downstream_cut_ded`,
       `m1d_pow2_total_unique_cert`, and the `f1_99` root DAG)
       AND negative rejections on real (`p3_1c_finite_grid_pigeonhole_cert`, `v52` shadowing) and
       synthetic (`v52` `genN`, `v906` `subst`-template, and `V5` set-binder) shadowed DAGs.
-/

import ProtocolC.TargetCalculus
import ProtocolC.VerifiedReplay
import ProtocolC.NatDedToRWCompiler
import ProtocolC.AlphaNormalizationNoShadow
import ProtocolC.LiveShardChecks
import ProtocolC.RealShardReplay

namespace ProtocolC.CheckDedNoShadowBridge

open ProtocolC.TargetCalculus
open ProtocolC.NatDedToRWCompiler
open ProtocolC.AlphaNormalizationNoShadow

/-! ## Section 1. Fast Reflected Line- & Operand-Level No-Shadowing Checker -/

/-- Fast direct binder-shadowing check on `VerifiedReplay.Formula` avoiding intermediate
    `vrFormToTC`/`nnf` allocations during pure-kernel `rfl` reduction. -/
def vrFormNoShadowDirect (ns ss : List Nat) : VerifiedReplay.Formula → Bool
  | .eq _ _   => true
  | .mem _ _  => true
  | .not p    => vrFormNoShadowDirect ns ss p
  | .and p q  => vrFormNoShadowDirect ns ss p && vrFormNoShadowDirect ns ss q
  | .or p q   => vrFormNoShadowDirect ns ss p && vrFormNoShadowDirect ns ss q
  | .imp p q  => vrFormNoShadowDirect ns ss p && vrFormNoShadowDirect ns ss q
  | .allN x p => !VerifiedReplay.listMemNat x ns && vrFormNoShadowDirect (x :: ns) ss p
  | .exN x p  => !VerifiedReplay.listMemNat x ns && vrFormNoShadowDirect (x :: ns) ss p
  | .allS X p => !VerifiedReplay.listMemNat X ss && vrFormNoShadowDirect ns (X :: ss) p
  | .exS X p  => !VerifiedReplay.listMemNat X ss && vrFormNoShadowDirect ns (X :: ss) p

/-- Top-level reflected no-shadowing predicate on `VerifiedReplay.Formula`. -/
def vrFormNoShadow (f : VerifiedReplay.Formula) : Bool :=
  vrFormNoShadowDirect [] [] f

theorem listMemNat_eq_decide_mem (x : Nat) (xs : List Nat) :
    VerifiedReplay.listMemNat x xs = decide (x ∈ xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      simp only [VerifiedReplay.listMemNat, ih]
      by_cases h : y = x
      · subst h; simp
      · have hne : x ≠ y := Ne.symm h
        have hbeq : (y == x) = false := beq_false_of_ne h
        simp [hbeq, hne]

/-- Exact equivalence between `vrFormNoShadowDirect` and `TargetCalculus.noShadowingNNF`
    under `vrFormToTC` and `nnf` for BOTH polarities (`pos` and `neg`). -/
theorem vrFormNoShadowDirect_eq_noShadowingNNF
    (ns ss : List Nat) (f : VerifiedReplay.Formula) (p : Polarity) :
    vrFormNoShadowDirect ns ss f = noShadowingNNF ns ss (nnf (vrFormToTC f) p) := by
  induction f generalizing ns ss p with
  | eq _ _ | mem _ _ => cases p <;> rfl
  | not f ih =>
      exact ih ns ss p.flip
  | and a b iha ihb | or a b iha ihb =>
      cases p <;>
        simp only [vrFormNoShadowDirect, vrFormToTC, nnf, noShadowingNNF] <;>
        rw [iha, ihb]
  | imp a b iha ihb =>
      cases p <;>
        simp only [vrFormNoShadowDirect, vrFormToTC, nnf, noShadowingNNF] <;>
        rw [iha, ihb]
  | allN x body ih | exN x body ih =>
      cases p <;>
        simp only [vrFormNoShadowDirect, vrFormToTC, nnf, noShadowingNNF,
                   listMemNat_eq_decide_mem] <;>
        rw [ih]
  | allS X body ih | exS X body ih =>
      cases p <;>
        simp only [vrFormNoShadowDirect, vrFormToTC, nnf, noShadowingNNF,
                   listMemNat_eq_decide_mem] <;>
        rw [ih]

theorem vrFormNoShadow_eq_noShadowingNNF (f : VerifiedReplay.Formula) (p : Polarity) :
    vrFormNoShadow f = noShadowingNNF [] [] (nnf (vrFormToTC f) p) :=
  vrFormNoShadowDirect_eq_noShadowingNNF [] [] f p

/-- Reflected no-shadowing check on EVERY formula operand carried by a `VerifiedReplay.DedStep`. -/
def stepOperandsNoShadow : VerifiedReplay.DedStep → Bool
  | .hyp f                 => vrFormNoShadow f
  | .barNatPi11 _ mat _ _ _ => vrFormNoShadow mat
  | .comp _ mat _          => vrFormNoShadow mat
  | .em f                  => vrFormNoShadow f
  | .orleft _ other        => vrFormNoShadow other
  | .orright _ other       => vrFormNoShadow other
  | .explode _ _ f         => vrFormNoShadow f
  | .subst _ _ _ tmpl      => vrFormNoShadow tmpl
  | .ind _ _ _ mat         => vrFormNoShadow mat
  | .witnessN _ _ mat _    => vrFormNoShadow mat
  | .witnessS _ _ mat _    => vrFormNoShadow mat
  | _                      => true

/-- Lockstep reference checker verifying `vrFormNoShadow cl.formula && stepOperandsNoShadow s`
    directly against `VerifiedReplay.checkStep` at every line. -/
def checkLinesNoShadowStrictAux
    (store : VerifiedReplay.PTree VerifiedReplay.CheckedLine) (idx : Nat) :
    List VerifiedReplay.DedStep → Bool
  | [] => false
  | [s] =>
      if idx < VerifiedReplay.PTree.maxCap then
        match VerifiedReplay.checkStep store idx s with
        | none => false
        | some cl => vrFormNoShadow cl.formula && stepOperandsNoShadow s
      else false
  | s :: s2 :: rest =>
      if idx < VerifiedReplay.PTree.maxCap then
        match VerifiedReplay.checkStep store idx s with
        | none => false
        | some cl =>
            if vrFormNoShadow cl.formula && stepOperandsNoShadow s then
              checkLinesNoShadowStrictAux (store.set idx cl) (idx + 1) (s2 :: rest)
            else false
      else false

def checkLinesNoShadowStrict (dag : VerifiedReplay.DedDAG) : Bool :=
  checkLinesNoShadowStrictAux .empty 0 dag

theorem checkLinesNoShadowStrictAux_cons_eq
    (store : VerifiedReplay.PTree VerifiedReplay.CheckedLine) (idx : Nat)
    (allNS : Bool) (s s2 : VerifiedReplay.DedStep) (rest : List VerifiedReplay.DedStep)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    {cl0 : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx s = some cl0) :
    (allNS && checkLinesNoShadowStrictAux store idx (s :: s2 :: rest)) =
      ((allNS && (vrFormNoShadow cl0.formula && stepOperandsNoShadow s)) &&
        checkLinesNoShadowStrictAux (store.set idx cl0) (idx + 1) (s2 :: rest)) := by
  simp only [checkLinesNoShadowStrictAux, hIdx, ↓reduceIte, hStep]
  cases h0 : (vrFormNoShadow cl0.formula && stepOperandsNoShadow s) <;>
    cases allNS <;> simp

/-- Lightweight term-free binder skeleton (`BTree`) preserving exact quantifier-nesting
    structure across all 28 rules of `VerifiedReplay.DedStep` (invariant under `substN`/`substS`)
    without re-running `Term` substitution or assumption-list tracking during kernel `rfl`. -/
inductive BTree where
  | atom  : BTree
  | bin   : BTree → BTree → BTree
  | bindN : Nat → BTree → BTree
  | bindS : Nat → BTree → BTree
  deriving DecidableEq, Repr

def BTree.ofFormula : VerifiedReplay.Formula → BTree
  | .eq _ _   => .atom
  | .mem _ _  => .atom
  | .not p    => BTree.ofFormula p
  | .and p q  => .bin (BTree.ofFormula p) (BTree.ofFormula q)
  | .or p q   => .bin (BTree.ofFormula p) (BTree.ofFormula q)
  | .imp p q  => .bin (BTree.ofFormula p) (BTree.ofFormula q)
  | .allN x p => .bindN x (BTree.ofFormula p)
  | .exN x p  => .bindN x (BTree.ofFormula p)
  | .allS X p => .bindS X (BTree.ofFormula p)
  | .exS X p  => .bindS X (BTree.ofFormula p)

def BTree.noShadow (ns ss : List Nat) : BTree → Bool
  | .atom      => true
  | .bin a b   => a.noShadow ns ss && b.noShadow ns ss
  | .bindN x p => !VerifiedReplay.listMemNat x ns && p.noShadow (x :: ns) ss
  | .bindS X p => !VerifiedReplay.listMemNat X ss && p.noShadow ns (X :: ss)

def BTree.hasBindN (x : Nat) : BTree → Bool
  | .atom      => false
  | .bin a b   => a.hasBindN x || b.hasBindN x
  | .bindN y p => (y == x) || p.hasBindN x
  | .bindS _ p => p.hasBindN x

def BTree.hasBindS (X : Nat) : BTree → Bool
  | .atom      => false
  | .bin a b   => a.hasBindS X || b.hasBindS X
  | .bindN _ p => p.hasBindS X
  | .bindS Y p => (Y == X) || p.hasBindS X

theorem BTree.noShadow_ofFormula (ns ss : List Nat) (f : VerifiedReplay.Formula) :
    (BTree.ofFormula f).noShadow ns ss = vrFormNoShadowDirect ns ss f := by
  induction f generalizing ns ss with
  | eq _ _ | mem _ _ => rfl
  | not _ ih => exact ih ns ss
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
      simp [BTree.ofFormula, BTree.noShadow, vrFormNoShadowDirect, iha, ihb]
  | allN _ _ ih | exN _ _ ih | allS _ _ ih | exS _ _ ih =>
      simp [BTree.ofFormula, BTree.noShadow, vrFormNoShadowDirect, ih]

theorem BTree.ofFormula_substN {f f' : VerifiedReplay.Formula} {x : Nat} {t : VerifiedReplay.Term}
    (h : f.substN x t = some f') : BTree.ofFormula f' = BTree.ofFormula f := by
  induction f generalizing f' with
  | eq _ _ | mem _ _ =>
      simp only [VerifiedReplay.Formula.substN, Option.some.injEq] at h; subst h; rfl
  | not p ih =>
      simp only [VerifiedReplay.Formula.substN, Option.map_eq_some_iff] at h
      rcases h with ⟨p', hp', rfl⟩; simp [BTree.ofFormula, ih hp']
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
      simp only [VerifiedReplay.Formula.substN] at h
      cases hp : p.substN x t <;> simp only [hp] at h
      · cases h
      · cases hq : q.substN x t <;> simp only [hq] at h
        · cases h
        · simp only [Option.some.injEq] at h; subst h
          simp [BTree.ofFormula, ihp hp, ihq hq]
  | allN y p ih | exN y p ih =>
      simp only [VerifiedReplay.Formula.substN] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · split at h
        · cases h
        · simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨p', hp', rfl⟩
          simp [BTree.ofFormula, ih hp']
  | allS X p ih | exS X p ih =>
      simp only [VerifiedReplay.Formula.substN, Option.map_eq_some_iff] at h
      rcases h with ⟨p', hp', rfl⟩
      simp [BTree.ofFormula, ih hp']

theorem BTree.ofFormula_substS {f f' : VerifiedReplay.Formula} {X Y : Nat}
    (h : f.substS X Y = some f') : BTree.ofFormula f' = BTree.ofFormula f := by
  induction f generalizing f' with
  | eq _ _ | mem _ _ =>
      simp only [VerifiedReplay.Formula.substS, Option.some.injEq] at h; subst h; rfl
  | not p ih =>
      simp only [VerifiedReplay.Formula.substS, Option.map_eq_some_iff] at h
      rcases h with ⟨p', hp', rfl⟩; simp [BTree.ofFormula, ih hp']
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
      simp only [VerifiedReplay.Formula.substS] at h
      cases hp : p.substS X Y <;> simp only [hp] at h
      · cases h
      · cases hq : q.substS X Y <;> simp only [hq] at h
        · cases h
        · simp only [Option.some.injEq] at h; subst h
          simp [BTree.ofFormula, ihp hp, ihq hq]
  | allN y p ih | exN y p ih =>
      simp only [VerifiedReplay.Formula.substS, Option.map_eq_some_iff] at h
      rcases h with ⟨p', hp', rfl⟩
      simp [BTree.ofFormula, ih hp']
  | allS Z p ih | exS Z p ih =>
      simp only [VerifiedReplay.Formula.substS] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · split at h
        · cases h
        · simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨p', hp', rfl⟩
          simp [BTree.ofFormula, ih hp']

private theorem BTree.noShadow_mono {ns1 ns2 ss1 ss2 : List Nat} {b : BTree}
    (hns : ∀ x, VerifiedReplay.listMemNat x ns2 = true → VerifiedReplay.listMemNat x ns1 = true)
    (hss : ∀ X, VerifiedReplay.listMemNat X ss2 = true → VerifiedReplay.listMemNat X ss1 = true)
    (h : b.noShadow ns1 ss1 = true) : b.noShadow ns2 ss2 = true := by
  induction b generalizing ns1 ns2 ss1 ss2 with
  | atom => rfl
  | bin a b iha ihb =>
      simp only [BTree.noShadow, Bool.and_eq_true] at h ⊢
      exact ⟨iha hns hss h.1, ihb hns hss h.2⟩
  | bindN x p ih =>
      simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      refine ⟨?_, ih (fun z hz => ?_) hss h.2⟩
      · cases hx : VerifiedReplay.listMemNat x ns2
        · rfl
        · have := hns x hx; rw [h.1] at this; cases this
      · simp only [VerifiedReplay.listMemNat, Bool.or_eq_true] at hz ⊢
        rcases hz with hzx | htl
        · exact Or.inl hzx
        · exact Or.inr (hns z htl)
  | bindS X p ih =>
      simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      refine ⟨?_, ih hns (fun Z hZ => ?_) h.2⟩
      · cases hX : VerifiedReplay.listMemNat X ss2
        · rfl
        · have := hss X hX; rw [h.1] at this; cases this
      · simp only [VerifiedReplay.listMemNat, Bool.or_eq_true] at hZ ⊢
        rcases hZ with hZX | htl
        · exact Or.inl hZX
        · exact Or.inr (hss Z htl)

private theorem BTree.noShadow_cons_num {x : Nat} {ns ss : List Nat} {b : BTree}
    (hnb : b.hasBindN x = false) (h : b.noShadow ns ss = true) :
    b.noShadow (x :: ns) ss = true := by
  induction b generalizing ns ss with
  | atom => rfl
  | bin a b iha ihb =>
      simp only [BTree.hasBindN, Bool.or_eq_false_iff] at hnb
      simp only [BTree.noShadow, Bool.and_eq_true] at h ⊢
      exact ⟨iha hnb.1 h.1, ihb hnb.2 h.2⟩
  | bindN y p ih =>
      simp only [BTree.hasBindN, Bool.or_eq_false_iff] at hnb
      simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      have hxy : (x == y) = false := by
        cases hc : (x == y)
        · rfl
        · have heq : x = y := beq_iff_eq.mp hc
          subst heq; simp at hnb
      refine ⟨by simp [VerifiedReplay.listMemNat, hxy, h.1], ?_⟩
      have hp := ih hnb.2 h.2
      exact BTree.noShadow_mono (fun z hz => by
        simp only [VerifiedReplay.listMemNat, Bool.or_eq_true] at hz ⊢
        rcases hz with h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr h3)) (fun _ hm => hm) hp
  | bindS X p ih =>
      simp only [BTree.hasBindN] at hnb
      simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      exact ⟨h.1, ih hnb h.2⟩

private theorem BTree.noShadow_cons_set {X : Nat} {ns ss : List Nat} {b : BTree}
    (hnb : b.hasBindS X = false) (h : b.noShadow ns ss = true) :
    b.noShadow ns (X :: ss) = true := by
  induction b generalizing ns ss with
  | atom => rfl
  | bin a b iha ihb =>
      simp only [BTree.hasBindS, Bool.or_eq_false_iff] at hnb
      simp only [BTree.noShadow, Bool.and_eq_true] at h ⊢
      exact ⟨iha hnb.1 h.1, ihb hnb.2 h.2⟩
  | bindN y p ih =>
      simp only [BTree.hasBindS] at hnb
      simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      exact ⟨h.1, ih hnb h.2⟩
  | bindS Y p ih =>
      simp only [BTree.hasBindS, Bool.or_eq_false_iff] at hnb
      simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      have hXY : (X == Y) = false := by
        cases hc : (X == Y)
        · rfl
        · have heq : X = Y := beq_iff_eq.mp hc
          subst heq; simp at hnb
      refine ⟨by simp [VerifiedReplay.listMemNat, hXY, h.1], ?_⟩
      have hp := ih hnb.2 h.2
      exact BTree.noShadow_mono (fun _ hm => hm) (fun Z hZ => by
        simp only [VerifiedReplay.listMemNat, Bool.or_eq_true] at hZ ⊢
        rcases hZ with h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr h3)) hp

/-- Single-step `O(log N)` reflected binder-skeleton update checking `noShadow` on every
    introduced binder and rule operand without re-evaluating `Term` substitutions or `assumps`. -/
def btreeStep (bstore : VerifiedReplay.PTree BTree) : VerifiedReplay.DedStep → Option BTree
  | .hyp f | .explode _ _ f | .subst _ _ _ f =>
      let b := BTree.ofFormula f
      if b.noShadow [] [] then some b else none
  | .reflex _ | .sym _ | .trans _ _ | .cong _ _ _ => some .atom
  | .addzero | .mulzero | .succnonzero => some (.bindN 20 .atom)
  | .addsucc | .mulsucc => some (.bindN 20 (.bindN 21 .atom))
  | .succinj => some (.bindN 20 (.bindN 21 (.bin .atom .atom)))
  | .barNatPi11 x mat y slack U =>
      let m := BTree.ofFormula mat
      let less := BTree.bindN slack .atom
      let prevM := BTree.bindN y (.bin less m)
      let transM := BTree.bin (.bindN x (.bin prevM m)) (.bindN x m)
      let prevU := BTree.bindN y (.bin less .atom)
      let wf := BTree.bindS U (.bin (.bindN x (.bin prevU .atom)) (.bindN x .atom))
      let res := BTree.bin wf transM
      if m.noShadow [] [] && res.noShadow [] [] then some res else none
  | .comp x mat U =>
      let m := BTree.ofFormula mat
      let res := BTree.bindS U (.bindN x (.bin (.bin m .atom) (.bin .atom m)))
      if m.noShadow [] [] && res.noShadow [] [] then some res else none
  | .specN p _ =>
      match bstore.get p with
      | some (.bindN _ body) => some body
      | _ => none
  | .specS p _ =>
      match bstore.get p with
      | some (.bindS _ body) => some body
      | _ => none
  | .genN p x =>
      match bstore.get p with
      | some b => if !b.hasBindN x then some (.bindN x b) else none
      | none => none
  | .genS p X =>
      match bstore.get p with
      | some b => if !b.hasBindS X then some (.bindS X b) else none
      | none => none
  | .intro pH pB | .both pH pB =>
      match bstore.get pH, bstore.get pB with
      | some b1, some b2 => some (.bin b1 b2)
      | _, _ => none
  | .left p =>
      match bstore.get p with
      | some (.bin a _) => some a
      | _ => none
  | .right p =>
      match bstore.get p with
      | some (.bin _ b) => some b
      | _ => none
  | .apply pI _ =>
      match bstore.get pI with
      | some (.bin _ c) => some c
      | _ => none
  | .em f =>
      let b := BTree.ofFormula f
      if b.noShadow [] [] then some (.bin b b) else none
  | .orleft p other =>
      let bo := BTree.ofFormula other
      if bo.noShadow [] [] then
        match bstore.get p with
        | some bp => some (.bin bp bo)
        | none => none
      else none
  | .orright p other =>
      let bo := BTree.ofFormula other
      if bo.noShadow [] [] then
        match bstore.get p with
        | some bp => some (.bin bo bp)
        | none => none
      else none
  | .cases _ _ pRL _ _ => bstore.get pRL
  | .notintro pH _ _ => bstore.get pH
  | .ind _ _ x mat | .witnessN _ x mat _ =>
      let bm := BTree.ofFormula mat
      if !bm.hasBindN x && bm.noShadow [] [] then some (.bindN x bm) else none
  | .witnessS _ X mat _ =>
      let bm := BTree.ofFormula mat
      if !bm.hasBindS X && bm.noShadow [] [] then some (.bindS X bm) else none
  | .openN _ _ pC _ | .openS _ _ pC _ => bstore.get pC

/-- Fast `O(N log N)` reflected binder-shadowing checker over `VerifiedReplay.DedDAG`,
    checking `noShadowingNNF [] []` on EVERY derived line formula and EVERY rule operand
    using lightweight term-free `BTree` skeletons (`< 600 MB` RSS in pure kernel `rfl`). -/
def checkLinesNoShadowAux (bstore : VerifiedReplay.PTree BTree) (idx : Nat) :
    List VerifiedReplay.DedStep → Bool
  | [] => false
  | [s] =>
      if idx < VerifiedReplay.PTree.maxCap then (btreeStep bstore s).isSome else false
  | s :: s2 :: rest =>
      if idx < VerifiedReplay.PTree.maxCap then
        match btreeStep bstore s with
        | none => false
        | some b => checkLinesNoShadowAux (bstore.set idx b) (idx + 1) (s2 :: rest)
      else false

/-- Top-level reflected no-shadowing checker on `VerifiedReplay.DedDAG`. -/
def checkLinesNoShadow (dag : VerifiedReplay.DedDAG) : Bool :=
  checkLinesNoShadowAux .empty 0 dag

/-- Exact single-step soundness of `btreeStep` against `VerifiedReplay.checkStep`:
    every line accepted by `btreeStep` matches `BTree.ofFormula cl.formula` identically,
    satisfies `noShadow [] [] = true`, AND certifies `stepOperandsNoShadow step = true`. -/
theorem btreeStep_sound
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine}
    {bstore : VerifiedReplay.PTree BTree} {idx : Nat}
    (hRel : ∀ i l, store.get i = some l →
      bstore.get i = some (BTree.ofFormula l.formula) ∧
      (BTree.ofFormula l.formula).noShadow [] [] = true)
    {step : VerifiedReplay.DedStep} {cl : VerifiedReplay.CheckedLine} {b : BTree}
    (hStep : VerifiedReplay.checkStep store idx step = some cl)
    (hBStep : btreeStep bstore step = some b) :
    b = BTree.ofFormula cl.formula ∧
    b.noShadow [] [] = true ∧
    stepOperandsNoShadow step = true := by
  cases step with
  | hyp f =>
      simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; subst hStep
      simp only [btreeStep] at hBStep
      split at hBStep
      · rename_i hns; simp only [Option.some.injEq] at hBStep; subst hBStep
        exact ⟨rfl, hns, by simp [stepOperandsNoShadow, vrFormNoShadow, ← BTree.noShadow_ofFormula, hns]⟩
      · cases hBStep
  | reflex t =>
      simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; subst hStep
      simp only [btreeStep, Option.some.injEq] at hBStep; subst hBStep
      exact ⟨rfl, rfl, rfl⟩
  | barNatPi11 x mat y slack U =>
      simp only [btreeStep] at hBStep
      split at hBStep
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        simp only [Option.some.injEq] at hBStep; subst hBStep
        simp only [VerifiedReplay.checkStep, Option.map_eq_some_iff] at hStep
        rcases hStep with ⟨f, hbar, rfl⟩
        unfold VerifiedReplay.naturalBarFormula at hbar
        split at hbar
        · cases hbar
        · cases hmat : mat with
          | allS Y body =>
              subst hmat
              dsimp only at hbar
              split at hbar
              · cases hbar
              · cases hsub : (VerifiedReplay.Formula.allS Y body).substN x (.var y) with
                | none => rw [hsub] at hbar; cases hbar
                | some matY =>
                    rw [hsub] at hbar; simp only [Option.some.injEq] at hbar; subst hbar
                    have hMy := BTree.ofFormula_substN hsub
                    refine ⟨?_, hc.2, ?_⟩
                    · simp only [BTree.ofFormula, hMy]
                    · simp only [stepOperandsNoShadow, vrFormNoShadow, ← BTree.noShadow_ofFormula]
                      exact hc.1
          | eq _ _ | mem _ _ | not _ | and _ _ | or _ _ | imp _ _ | allN _ _ | exN _ _ | exS _ _ =>
              rw [hmat] at hbar; cases hbar
      · cases hBStep
  | comp x mat U =>
      simp only [btreeStep] at hBStep
      split at hBStep
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        simp only [Option.some.injEq] at hBStep; subst hBStep
        simp only [VerifiedReplay.checkStep, VerifiedReplay.compFormula] at hStep
        split at hStep
        · cases hStep
        · simp only [Option.map_some, Option.some.injEq] at hStep; subst hStep
          exact ⟨rfl, hc.2, by simp [stepOperandsNoShadow, vrFormNoShadow, ← BTree.noShadow_ofFormula, hc.1]⟩
      · cases hBStep
  | addzero | addsucc | mulzero | mulsucc | succinj | succnonzero =>
      simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; subst hStep
      simp only [btreeStep, Option.some.injEq] at hBStep; subst hBStep
      exact ⟨rfl, rfl, rfl⟩
  | specN p t =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases hget : store.get p with
      | none => rw [hget] at hStep; cases hStep
      | some lp =>
          simp only [hget] at hStep
          cases hf : lp.formula with
          | allN x body =>
              simp only [hf] at hStep
              cases hsub : body.substN x t with
              | none => rw [hsub] at hStep; cases hStep
              | some f' =>
                  simp only [hsub, Option.map_some, Option.some.injEq] at hStep; subst hStep
                  rcases hRel p lp hget with ⟨hbget, hbns⟩
                  rw [hf] at hbget hbns
                  simp only [btreeStep, hbget, BTree.ofFormula, Option.some.injEq] at hBStep; subst hBStep
                  have hnsBody : (BTree.ofFormula body).noShadow [] [] = true := by
                    simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hbns
                    exact BTree.noShadow_mono (fun _ h => by cases h) (fun _ h => by cases h) hbns.2
                  exact ⟨(BTree.ofFormula_substN hsub).symm, hnsBody, rfl⟩
          | eq _ _ | mem _ _ | not _ | and _ _ | or _ _ | imp _ _ | exN _ _ | allS _ _ | exS _ _ =>
              rw [hf] at hStep; cases hStep
  | specS p Y =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases hget : store.get p with
      | none => rw [hget] at hStep; cases hStep
      | some lp =>
          simp only [hget] at hStep
          cases hf : lp.formula with
          | allS X body =>
              simp only [hf] at hStep
              cases hsub : body.substS X Y with
              | none => rw [hsub] at hStep; cases hStep
              | some f' =>
                  simp only [hsub, Option.map_some, Option.some.injEq] at hStep; subst hStep
                  rcases hRel p lp hget with ⟨hbget, hbns⟩
                  rw [hf] at hbget hbns
                  simp only [btreeStep, hbget, BTree.ofFormula, Option.some.injEq] at hBStep; subst hBStep
                  have hnsBody : (BTree.ofFormula body).noShadow [] [] = true := by
                    simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hbns
                    exact BTree.noShadow_mono (fun _ h => by cases h) (fun _ h => by cases h) hbns.2
                  exact ⟨(BTree.ofFormula_substS hsub).symm, hnsBody, rfl⟩
          | eq _ _ | mem _ _ | not _ | and _ _ | or _ _ | imp _ _ | allN _ _ | exN _ _ | exS _ _ =>
              rw [hf] at hStep; cases hStep
  | genN p x =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases hget : store.get p with
      | none => rw [hget] at hStep; cases hStep
      | some lp =>
          simp only [hget] at hStep
          split at hStep
          · simp only [Option.some.injEq] at hStep; subst hStep
            rcases hRel p lp hget with ⟨hbget, hbns⟩
            simp only [btreeStep, hbget] at hBStep
            split at hBStep
            · rename_i hnb
              simp only [Bool.not_eq_true'] at hnb
              simp only [Option.some.injEq] at hBStep; subst hBStep
              refine ⟨rfl, ?_, rfl⟩
              simp only [BTree.noShadow, VerifiedReplay.listMemNat, Bool.not_false, Bool.true_and]
              exact BTree.noShadow_cons_num hnb hbns
            · cases hBStep
          · cases hStep
  | genS p X =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases hget : store.get p with
      | none => rw [hget] at hStep; cases hStep
      | some lp =>
          simp only [hget] at hStep
          split at hStep
          · simp only [Option.some.injEq] at hStep; subst hStep
            rcases hRel p lp hget with ⟨hbget, hbns⟩
            simp only [btreeStep, hbget] at hBStep
            split at hBStep
            · rename_i hnb
              simp only [Bool.not_eq_true'] at hnb
              simp only [Option.some.injEq] at hBStep; subst hBStep
              refine ⟨rfl, ?_, rfl⟩
              simp only [BTree.noShadow, VerifiedReplay.listMemNat, Bool.not_false, Bool.true_and]
              exact BTree.noShadow_cons_set hnb hbns
            · cases hBStep
          · cases hStep
  | intro pH pB =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases hgetH : store.get pH with
      | none => rw [hgetH] at hStep; cases hStep
      | some lH =>
          cases hgetB : store.get pB with
          | none => rw [hgetH, hgetB] at hStep; cases hStep
          | some lB =>
              simp only [hgetH, hgetB] at hStep
              split at hStep
              · simp only [Option.some.injEq] at hStep; subst hStep
                rcases hRel pH lH hgetH with ⟨hbH, hnsH⟩
                rcases hRel pB lB hgetB with ⟨hbB, hnsB⟩
                simp only [btreeStep, hbH, hbB, Option.some.injEq] at hBStep; subst hBStep
                exact ⟨rfl, by simp [BTree.noShadow, hnsH, hnsB], rfl⟩
              · cases hStep
  | both pA pB =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases hgetA : store.get pA with
      | none => rw [hgetA] at hStep; cases hStep
      | some lA =>
          cases hgetB : store.get pB with
          | none => rw [hgetA, hgetB] at hStep; cases hStep
          | some lB =>
              simp only [hgetA, hgetB, Option.some.injEq] at hStep; subst hStep
              rcases hRel pA lA hgetA with ⟨hbA, hnsA⟩
              rcases hRel pB lB hgetB with ⟨hbB, hnsB⟩
              simp only [btreeStep, hbA, hbB, Option.some.injEq] at hBStep; subst hBStep
              exact ⟨rfl, by simp [BTree.noShadow, hnsA, hnsB], rfl⟩
  | left p =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases hget : store.get p with
      | none => rw [hget] at hStep; cases hStep
      | some lp =>
          simp only [hget] at hStep
          cases hf : lp.formula with
          | and a c =>
              simp only [hf, Option.some.injEq] at hStep; subst hStep
              rcases hRel p lp hget with ⟨hbget, hbns⟩
              rw [hf] at hbget hbns
              simp only [btreeStep, hbget, BTree.ofFormula, Option.some.injEq] at hBStep; subst hBStep
              simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hbns
              exact ⟨rfl, hbns.1, rfl⟩
          | eq _ _ | mem _ _ | not _ | or _ _ | imp _ _ | allN _ _ | exN _ _ | allS _ _ | exS _ _ =>
              rw [hf] at hStep; cases hStep
  | right p =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases hget : store.get p with
      | none => rw [hget] at hStep; cases hStep
      | some lp =>
          simp only [hget] at hStep
          cases hf : lp.formula with
          | and a c =>
              simp only [hf, Option.some.injEq] at hStep; subst hStep
              rcases hRel p lp hget with ⟨hbget, hbns⟩
              rw [hf] at hbget hbns
              simp only [btreeStep, hbget, BTree.ofFormula, Option.some.injEq] at hBStep; subst hBStep
              simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hbns
              exact ⟨rfl, hbns.2, rfl⟩
          | eq _ _ | mem _ _ | not _ | or _ _ | imp _ _ | allN _ _ | exN _ _ | allS _ _ | exS _ _ =>
              rw [hf] at hStep; cases hStep
  | apply pI pP =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases hgetI : store.get pI with
      | none => rw [hgetI] at hStep; cases hStep
      | some lI =>
          cases hgetP : store.get pP with
          | none => rw [hgetI, hgetP] at hStep; cases hStep
          | some lP =>
              simp only [hgetI, hgetP] at hStep
              cases hf : lI.formula with
              | imp ant cons =>
                  simp only [hf] at hStep
                  split at hStep
                  · simp only [Option.some.injEq] at hStep; subst hStep
                    rcases hRel pI lI hgetI with ⟨hbget, hbns⟩
                    rw [hf] at hbget hbns
                    simp only [btreeStep, hbget, BTree.ofFormula, Option.some.injEq] at hBStep; subst hBStep
                    simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hbns
                    exact ⟨rfl, hbns.2, rfl⟩
                  · cases hStep
              | eq _ _ | mem _ _ | not _ | and _ _ | or _ _ | allN _ _ | exN _ _ | allS _ _ | exS _ _ =>
                  rw [hf] at hStep; cases hStep
  | em f =>
      simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; subst hStep
      simp only [btreeStep] at hBStep
      split at hBStep
      · rename_i hns; simp only [Option.some.injEq] at hBStep; subst hBStep
        exact ⟨rfl, by simp [BTree.noShadow, hns],
               by simp [stepOperandsNoShadow, vrFormNoShadow, ← BTree.noShadow_ofFormula, hns]⟩
      · cases hBStep
  | orleft p other =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases hget : store.get p with
      | none => rw [hget] at hStep; cases hStep
      | some lp =>
          simp only [hget, Option.some.injEq] at hStep; subst hStep
          rcases hRel p lp hget with ⟨hbget, hbns⟩
          simp only [btreeStep] at hBStep
          split at hBStep
          · rename_i hno
            rw [hbget] at hBStep; simp only [Option.some.injEq] at hBStep; subst hBStep
            exact ⟨rfl, by simp [BTree.noShadow, hbns, hno],
                   by simp [stepOperandsNoShadow, vrFormNoShadow, ← BTree.noShadow_ofFormula, hno]⟩
          · cases hBStep
  | orright p other =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases hget : store.get p with
      | none => rw [hget] at hStep; cases hStep
      | some lp =>
          simp only [hget, Option.some.injEq] at hStep; subst hStep
          rcases hRel p lp hget with ⟨hbget, hbns⟩
          simp only [btreeStep] at hBStep
          split at hBStep
          · rename_i hno
            rw [hbget] at hBStep; simp only [Option.some.injEq] at hBStep; subst hBStep
            exact ⟨rfl, by simp [BTree.noShadow, hbns, hno],
                   by simp [stepOperandsNoShadow, vrFormNoShadow, ← BTree.noShadow_ofFormula, hno]⟩
          · cases hBStep
  | cases pOr pHL pRL pHR pRR =>
      simp only [VerifiedReplay.checkStep] at hStep
      match h1 : store.get pOr, h2 : store.get pHL, h3 : store.get pRL, h4 : store.get pHR, h5 : store.get pRR with
      | some lOr, some lHL, some lRL, some lHR, some lRR =>
          simp only [h1, h2, h3, h4, h5] at hStep
          split at hStep
          · simp only [Option.some.injEq] at hStep; subst hStep
            rcases hRel pRL lRL h3 with ⟨hbget, hbns⟩
            simp only [btreeStep, hbget, Option.some.injEq] at hBStep; subst hBStep
            exact ⟨rfl, hbns, rfl⟩
          · cases hStep
      | none, _, _, _, _ | _, none, _, _, _ | _, _, none, _, _ | _, _, _, none, _ | _, _, _, _, none =>
          simp only [h1, h2, h3, h4, h5] at hStep; cases hStep
  | notintro pH pP pN =>
      simp only [VerifiedReplay.checkStep] at hStep
      match h1 : store.get pH, h2 : store.get pP, h3 : store.get pN with
      | some lH, some lP, some lN =>
          simp only [h1, h2, h3] at hStep
          split at hStep
          · simp only [Option.some.injEq] at hStep; subst hStep
            rcases hRel pH lH h1 with ⟨hbget, hbns⟩
            simp only [btreeStep, hbget, Option.some.injEq] at hBStep; subst hBStep
            exact ⟨rfl, hbns, rfl⟩
          · cases hStep
      | none, _, _ | _, none, _ | _, _, none =>
          simp only [h1, h2, h3] at hStep; cases hStep
  | explode pP pN f =>
      simp only [VerifiedReplay.checkStep] at hStep
      match h1 : store.get pP, h2 : store.get pN with
      | some lP, some lN =>
          simp only [h1, h2] at hStep
          split at hStep
          · simp only [Option.some.injEq] at hStep; subst hStep
            simp only [btreeStep] at hBStep
            split at hBStep
            · rename_i hns; simp only [Option.some.injEq] at hBStep; subst hBStep
              exact ⟨rfl, hns, by simp [stepOperandsNoShadow, vrFormNoShadow, ← BTree.noShadow_ofFormula, hns]⟩
            · cases hBStep
          · cases hStep
      | none, _ | _, none =>
          simp only [h1, h2] at hStep; cases hStep
  | sym p =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases h1 : store.get p with
      | none => rw [h1] at hStep; cases hStep
      | some lp =>
          simp only [h1] at hStep
          cases hf : lp.formula <;> simp only [hf] at hStep
          all_goals try cases hStep
          simp only [btreeStep, Option.some.injEq] at hBStep; subst hBStep
          exact ⟨rfl, rfl, rfl⟩
  | trans pA pB =>
      simp only [VerifiedReplay.checkStep] at hStep
      match h1 : store.get pA, h2 : store.get pB with
      | some lA, some lB =>
          simp only [h1, h2] at hStep
          cases hfA : lA.formula with
          | eq a b1 =>
              simp only [hfA] at hStep
              cases hfB : lB.formula with
              | eq b2 c =>
                  simp only [hfB] at hStep
                  split at hStep
                  · simp only [Option.some.injEq] at hStep; subst hStep
                    simp only [btreeStep, Option.some.injEq] at hBStep; subst hBStep
                    exact ⟨rfl, rfl, rfl⟩
                  · cases hStep
              | mem _ _ | not _ | and _ _ | or _ _ | imp _ _ | allN _ _ | exN _ _ | allS _ _ | exS _ _ =>
                  simp only [hfB] at hStep; cases hStep
          | mem _ _ | not _ | and _ _ | or _ _ | imp _ _ | allN _ _ | exN _ _ | allS _ _ | exS _ _ =>
              simp only [hfA] at hStep; cases hStep
      | none, _ | _, none =>
          simp only [h1, h2] at hStep; cases hStep
  | cong pEq x tmpl =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases h1 : store.get pEq with
      | none => rw [h1] at hStep; cases hStep
      | some lE =>
          simp only [h1] at hStep
          cases hf : lE.formula <;> simp only [hf] at hStep
          all_goals try cases hStep
          simp only [btreeStep, Option.some.injEq] at hBStep; subst hBStep
          exact ⟨rfl, rfl, rfl⟩
  | subst pEq pPrem x tmpl =>
      simp only [VerifiedReplay.checkStep] at hStep
      match h1 : store.get pEq, h2 : store.get pPrem with
      | some lE, some lP =>
          simp only [h1, h2] at hStep
          cases hf : lE.formula with
          | eq a b' =>
              simp only [hf] at hStep
              match hs1 : tmpl.substN x a, hs2 : tmpl.substN x b' with
              | some bef, some aft =>
                  simp only [hs1, hs2] at hStep
                  split at hStep
                  · simp only [Option.some.injEq] at hStep; subst hStep
                    simp only [btreeStep] at hBStep
                    split at hBStep
                    · rename_i hns; simp only [Option.some.injEq] at hBStep; subst hBStep
                      exact ⟨(BTree.ofFormula_substN hs2).symm, hns,
                             by simp [stepOperandsNoShadow, vrFormNoShadow, ← BTree.noShadow_ofFormula, hns]⟩
                    · cases hBStep
                  · cases hStep
              | none, _ | _, none =>
                  simp only [hs1, hs2] at hStep; cases hStep
          | mem _ _ | not _ | and _ _ | or _ _ | imp _ _ | allN _ _ | exN _ _ | allS _ _ | exS _ _ =>
              simp only [hf] at hStep; cases hStep
      | none, _ | _, none =>
          simp only [h1, h2] at hStep; cases hStep
  | ind pB pS x mat =>
      simp only [VerifiedReplay.checkStep] at hStep
      match h1 : store.get pB, h2 : store.get pS with
      | some lB, some lS =>
          simp only [h1, h2] at hStep
          split at hStep
          · match hs0 : mat.substN x .zero, hss : mat.substN x (.succ (.var x)) with
            | some baseF, some nextF =>
                simp only [hs0, hss] at hStep
                split at hStep
                · simp only [Option.some.injEq] at hStep; subst hStep
                  simp only [btreeStep] at hBStep
                  split at hBStep
                  · rename_i hc
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
                    simp only [Option.some.injEq] at hBStep; subst hBStep
                    refine ⟨rfl, ?_, by simp [stepOperandsNoShadow, vrFormNoShadow, ← BTree.noShadow_ofFormula, hc.2]⟩
                    simp only [BTree.noShadow, VerifiedReplay.listMemNat, Bool.not_false, Bool.true_and]
                    exact BTree.noShadow_cons_num hc.1 hc.2
                  · cases hBStep
                · cases hStep
            | none, _ | _, none =>
                simp only [hs0, hss] at hStep; cases hStep
          · cases hStep
      | none, _ | _, none =>
          simp only [h1, h2] at hStep; cases hStep
  | witnessN pF x mat t =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases h1 : store.get pF with
      | none => rw [h1] at hStep; cases hStep
      | some lF =>
          simp only [h1] at hStep
          cases hs : mat.substN x t with
          | none => rw [hs] at hStep; cases hStep
          | some inst =>
              simp only [hs] at hStep
              split at hStep
              · simp only [Option.some.injEq] at hStep; subst hStep
                simp only [btreeStep] at hBStep
                split at hBStep
                · rename_i hc
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
                  simp only [Option.some.injEq] at hBStep; subst hBStep
                  refine ⟨rfl, ?_, by simp [stepOperandsNoShadow, vrFormNoShadow, ← BTree.noShadow_ofFormula, hc.2]⟩
                  simp only [BTree.noShadow, VerifiedReplay.listMemNat, Bool.not_false, Bool.true_and]
                  exact BTree.noShadow_cons_num hc.1 hc.2
                · cases hBStep
              · cases hStep
  | witnessS pF X mat Y =>
      simp only [VerifiedReplay.checkStep] at hStep
      cases h1 : store.get pF with
      | none => rw [h1] at hStep; cases hStep
      | some lF =>
          simp only [h1] at hStep
          cases hs : mat.substS X Y with
          | none => rw [hs] at hStep; cases hStep
          | some inst =>
              simp only [hs] at hStep
              split at hStep
              · simp only [Option.some.injEq] at hStep; subst hStep
                simp only [btreeStep] at hBStep
                split at hBStep
                · rename_i hc
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
                  simp only [Option.some.injEq] at hBStep; subst hBStep
                  refine ⟨rfl, ?_, by simp [stepOperandsNoShadow, vrFormNoShadow, ← BTree.noShadow_ofFormula, hc.2]⟩
                  simp only [BTree.noShadow, VerifiedReplay.listMemNat, Bool.not_false, Bool.true_and]
                  exact BTree.noShadow_cons_set hc.1 hc.2
                · cases hBStep
              · cases hStep
  | openN pEx pH pC eigen =>
      simp only [VerifiedReplay.checkStep] at hStep
      match h1 : store.get pEx, h2 : store.get pH, h3 : store.get pC with
      | some lEx, some lH, some lC =>
          simp only [h1, h2, h3] at hStep
          cases hf : lEx.formula with
          | exN x body =>
              simp only [hf] at hStep
              split at hStep
              · cases hs : body.substN x (.var eigen) with
                | none => simp only [hs] at hStep; cases hStep
                | some assumed =>
                    simp only [hs] at hStep
                    split at hStep
                    · simp only [Option.some.injEq] at hStep; subst hStep
                      rcases hRel pC lC h3 with ⟨hbget, hbns⟩
                      simp only [btreeStep, hbget, Option.some.injEq] at hBStep; subst hBStep
                      exact ⟨rfl, hbns, rfl⟩
                    · cases hStep
              · cases hStep
          | eq _ _ | mem _ _ | not _ | and _ _ | or _ _ | imp _ _ | allN _ _ | allS _ _ | exS _ _ =>
              simp only [hf] at hStep; cases hStep
      | none, _, _ | _, none, _ | _, _, none =>
          simp only [h1, h2, h3] at hStep; cases hStep
  | openS pEx pH pC eigen =>
      simp only [VerifiedReplay.checkStep] at hStep
      match h1 : store.get pEx, h2 : store.get pH, h3 : store.get pC with
      | some lEx, some lH, some lC =>
          simp only [h1, h2, h3] at hStep
          cases hf : lEx.formula with
          | exS X body =>
              simp only [hf] at hStep
              split at hStep
              · cases hs : body.substS X eigen with
                | none => simp only [hs] at hStep; cases hStep
                | some assumed =>
                    simp only [hs] at hStep
                    split at hStep
                    · simp only [Option.some.injEq] at hStep; subst hStep
                      rcases hRel pC lC h3 with ⟨hbget, hbns⟩
                      simp only [btreeStep, hbget, Option.some.injEq] at hBStep; subst hBStep
                      exact ⟨rfl, hbns, rfl⟩
                    · cases hStep
              · cases hStep
          | eq _ _ | mem _ _ | not _ | and _ _ | or _ _ | imp _ _ | allN _ _ | exN _ _ | allS _ _ =>
              simp only [hf] at hStep; cases hStep
      | none, _, _ | _, none, _ | _, _, none =>
          simp only [h1, h2, h3] at hStep; cases hStep

/-- Exact trace-level soundness: whenever `checkDedAux` succeeds and the fast `BTree` checker
    `checkLinesNoShadowAux` returns `true`, the full lockstep checker `checkLinesNoShadowStrictAux`
    returns `true` (certifying `noShadowingNNF [] []` on EVERY derived line and EVERY rule operand). -/
theorem checkLinesNoShadowAux_implies_strict
    (steps : List VerifiedReplay.DedStep)
    (store : VerifiedReplay.PTree VerifiedReplay.CheckedLine)
    (bstore : VerifiedReplay.PTree BTree) (idx : Nat)
    (hRel : ∀ i l, store.get i = some l →
      bstore.get i = some (BTree.ofFormula l.formula) ∧
      (BTree.ofFormula l.formula).noShadow [] [] = true)
    {cl : VerifiedReplay.CheckedLine}
    (hRun : VerifiedReplay.checkDedAux store idx steps = some cl)
    (hFast : checkLinesNoShadowAux bstore idx steps = true) :
    checkLinesNoShadowStrictAux store idx steps = true := by
  induction steps generalizing store bstore idx with
  | nil => simp [VerifiedReplay.checkDedAux] at hRun
  | cons s rest ih =>
      cases rest with
      | nil =>
          simp only [VerifiedReplay.checkDedAux] at hRun
          simp only [checkLinesNoShadowAux] at hFast
          simp only [checkLinesNoShadowStrictAux]
          split at hRun
          · rename_i hIdx
            simp only [hIdx, ↓reduceIte] at hFast ⊢
            cases hB : btreeStep bstore s with
            | none => rw [hB] at hFast; cases hFast
            | some b =>
                have ⟨hbEq, hbNS, hOp⟩ := btreeStep_sound hRel hRun hB
                rw [hRun]
                simp only [Bool.and_eq_true, vrFormNoShadow, ← BTree.noShadow_ofFormula, ← hbEq]
                exact ⟨hbNS, hOp⟩
          · cases hRun
      | cons s2 rest' =>
          simp only [VerifiedReplay.checkDedAux] at hRun
          simp only [checkLinesNoShadowAux] at hFast
          simp only [checkLinesNoShadowStrictAux]
          split at hRun
          · rename_i hIdx
            simp only [hIdx, ↓reduceIte] at hFast ⊢
            cases hStep : VerifiedReplay.checkStep store idx s with
            | none => rw [hStep] at hRun; cases hRun
            | some cl0 =>
                rw [hStep] at hRun; dsimp only at hRun
                cases hB : btreeStep bstore s with
                | none => rw [hB] at hFast; cases hFast
                | some b0 =>
                    rw [hB] at hFast; dsimp only at hFast
                    have ⟨hbEq, hbNS, hOp⟩ := btreeStep_sound hRel hStep hB
                    have hCond : (vrFormNoShadow cl0.formula && stepOperandsNoShadow s) = true := by
                      simp only [Bool.and_eq_true, vrFormNoShadow, ← BTree.noShadow_ofFormula, ← hbEq]
                      exact ⟨hbNS, hOp⟩
                    simp only [hCond, ↓reduceIte]
                    refine ih (store.set idx cl0) (bstore.set idx b0) (idx + 1) ?_ hRun hFast
                    intro i l hget
                    by_cases hi : i = idx
                    · rw [hi, VerifiedReplay.PTree.get_set_eq store hIdx cl0] at hget
                      injection hget with hEq; subst hEq
                      rw [hi, VerifiedReplay.PTree.get_set_eq bstore hIdx b0, ← hbEq]
                      exact ⟨rfl, hbNS⟩
                    · rw [VerifiedReplay.PTree.get_set_ne store hIdx (Ne.symm hi) cl0] at hget
                      rw [VerifiedReplay.PTree.get_set_ne bstore hIdx (Ne.symm hi) b0]
                      exact hRel i l hget
          · cases hRun

theorem checkLinesNoShadow_implies_strict
    {dag : VerifiedReplay.DedDAG} {f : VerifiedReplay.Formula}
    (hCheck : VerifiedReplay.checkDed dag = some f)
    (hNS : checkLinesNoShadow dag = true) :
    checkLinesNoShadowStrict dag = true := by
  unfold VerifiedReplay.checkDed at hCheck
  cases hAux : VerifiedReplay.checkDedAux .empty 0 dag with
  | none => rw [hAux] at hCheck; cases hCheck
  | some cl =>
      exact checkLinesNoShadowAux_implies_strict dag .empty .empty 0
        (fun i _ hget => absurd hget (by rw [VerifiedReplay.PTree.get_empty]; simp))
        hAux hNS

/-- If `checkDedAux` and `checkLinesNoShadowStrictAux` both succeed, the final line's formula
    satisfies `noShadowingNNF [] []`. -/
theorem checkLinesNoShadowStrictAux_concl
    (steps : List VerifiedReplay.DedStep)
    (store : VerifiedReplay.PTree VerifiedReplay.CheckedLine) (idx : Nat)
    {cl : VerifiedReplay.CheckedLine}
    (hRun : VerifiedReplay.checkDedAux store idx steps = some cl)
    (hNS : checkLinesNoShadowStrictAux store idx steps = true) :
    vrFormNoShadow cl.formula = true := by
  induction steps generalizing store idx with
  | nil => simp [VerifiedReplay.checkDedAux] at hRun
  | cons s rest ih =>
      cases rest with
      | nil =>
          simp only [VerifiedReplay.checkDedAux] at hRun
          simp only [checkLinesNoShadowStrictAux] at hNS
          split at hRun
          · rename_i hIdx
            simp only [hIdx, ↓reduceIte, hRun, Bool.and_eq_true] at hNS
            exact hNS.1
          · cases hRun
      | cons s2 rest' =>
          simp only [VerifiedReplay.checkDedAux] at hRun
          simp only [checkLinesNoShadowStrictAux] at hNS
          split at hRun
          · rename_i hIdx
            simp only [hIdx, ↓reduceIte] at hNS
            cases hStep : VerifiedReplay.checkStep store idx s with
            | none => rw [hStep] at hRun; cases hRun
            | some cl0 =>
                rw [hStep] at hRun hNS
                dsimp only at hRun hNS
                split at hNS
                · exact ih (store.set idx cl0) (idx + 1) hRun hNS
                · cases hNS
          · cases hRun

theorem checkLinesNoShadow_concl_noShadow
    {dag : VerifiedReplay.DedDAG} {f : VerifiedReplay.Formula}
    (hCheck : VerifiedReplay.checkDed dag = some f)
    (hNS : checkLinesNoShadow dag = true) :
    noShadowingNNF [] [] (nnf (vrFormToTC f) .pos) = true := by
  have hStrict := checkLinesNoShadow_implies_strict hCheck hNS
  unfold VerifiedReplay.checkDed at hCheck
  cases hAux : VerifiedReplay.checkDedAux .empty 0 dag with
  | none => rw [hAux] at hCheck; cases hCheck
  | some cl =>
      rw [hAux] at hCheck
      dsimp only at hCheck
      split at hCheck
      · simp only [Option.some.injEq] at hCheck
        subst hCheck
        rw [← vrFormNoShadow_eq_noShadowingNNF]
        exact checkLinesNoShadowStrictAux_concl dag .empty 0 hAux hStrict
      · cases hCheck

/-- Coupling with `AlphaNormalizationNoShadow`: every `checkLinesNoShadow`-verified conclusion
    formula is already shadowing-free, so `alphaNormIfShadowed` is the exact syntactic identity
    with ZERO canonical ASCII length overhead. -/
theorem checkLinesNoShadow_concl_alphaNorm_noop
    {dag : VerifiedReplay.DedDAG} {f : VerifiedReplay.Formula}
    (hCheck : VerifiedReplay.checkDed dag = some f)
    (hNS : checkLinesNoShadow dag = true) :
    alphaNormIfShadowed (nnf (vrFormToTC f) .pos) = nnf (vrFormToTC f) .pos ∧
    nnfLen (alphaNormIfShadowed (nnf (vrFormToTC f) .pos)) = nnfLen (nnf (vrFormToTC f) .pos) := by
  have h := checkLinesNoShadow_concl_noShadow hCheck hNS
  exact ⟨alphaNormIfShadowed_eq_self_of_noShadow h, alphaNormIfShadowed_nnfLen_eq_of_noShadow h⟩

/-! ## Section 2. Public Transparent `checkDed_to_NatDed_public` & Soundness Bridge

  Note on module boundaries:
  `NatDedToRWCompiler.checkDed_to_NatDed` delegates internally to `private` helpers
  (`LineNatDed`, `StoreNatDed`, `checkStep_to_LineNatDed`, `checkDedAux_to_LineNatDed`),
  so external modules cannot induct over those private accumulators without editing
  `NatDedToRWCompiler.lean`. Below we expose the exact rule-for-rule identical conversion
  `checkDed_to_NatDed_public` (same inputs `hCheck`, `hArith`, same `TargetCalculus.NatDed`
  AST) together with the constructive `noShadowDed` soundness bridge
  `checkLinesNoShadow_implies_noShadowDed` and one-shot certified compiler
  `compileCheckDed_certified_of_noShadow`.
-/

private theorem vrFormToTC_hasFreeN_false (f : VerifiedReplay.Formula) (x : Nat) :
    f.hasFreeN x = false ↔ x ∉ freeVars (vrFormToTC f) := by
  constructor
  · intro h hm
    have ht := (vrFormToTC_hasFreeN f x).mpr hm
    rw [h] at ht; cases ht
  · intro h
    cases hf : f.hasFreeN x
    · rfl
    · exact False.elim (h ((vrFormToTC_hasFreeN f x).mp hf))

private theorem vrFormToTC_hasFreeS_false (f : VerifiedReplay.Formula) (X : Nat) :
    f.hasFreeS X = false ↔ X ∉ freeSetVars (vrFormToTC f) := by
  constructor
  · intro h hm
    have ht := (vrFormToTC_hasFreeS f X).mpr hm
    rw [h] at ht; cases ht
  · intro h
    cases hf : f.hasFreeS X
    · rfl
    · exact False.elim (h ((vrFormToTC_hasFreeS f X).mp hf))

private def natDedCast {Γ : List Form} {f1 f2 : Form} (h : f1 = f2) (d : NatDed Γ f1) :
    NatDed Γ f2 :=
  h ▸ d

private theorem isArithInd_natDedCast {Γ : List Form} {f1 f2 : Form} (h : f1 = f2)
    (d : NatDed Γ f1) (hA : isArithInd d) : isArithInd (natDedCast h d) := by
  subst h; exact hA

private theorem noShadowDed_natDedCast {Γ : List Form} {f1 f2 : Form} (h : f1 = f2)
    (d : NatDed Γ f1) (hNS : noShadowDed d) : noShadowDed (natDedCast h d) := by
  subst h; exact hNS

private def natDedCastCtx {Γ1 Γ2 : List Form} {f : Form} (h : Γ1 = Γ2) (d : NatDed Γ1 f) :
    NatDed Γ2 f :=
  h ▸ d

private theorem isArithInd_natDedCastCtx {Γ1 Γ2 : List Form} {f : Form} (h : Γ1 = Γ2)
    (d : NatDed Γ1 f) (hA : isArithInd d) : isArithInd (natDedCastCtx h d) := by
  subst h; exact hA

private theorem noShadowDed_natDedCastCtx {Γ1 Γ2 : List Form} {f : Form} (h : Γ1 = Γ2)
    (d : NatDed Γ1 f) (hNS : noShadowDed d) : noShadowDed (natDedCastCtx h d) := by
  subst h; exact hNS

/-- Public constructive `NatDed` witness for a verified line, carrying the conditional
    `noShadowDed` guarantee parametrized by the running reflected flag `allNS : Bool`. -/
structure LineNatDedNS (cl : VerifiedReplay.CheckedLine) (allNS : Bool) where
  Γ         : List Form
  hCover    : ∀ g ∈ Γ, ∃ p ∈ cl.assumps, vrFormToTC p.2 = g
  deriv     : NatDed Γ (vrFormToTC cl.formula)
  hArith    : isArithInd deriv
  hNoShadow : allNS = true → noShadowDed deriv

/-- Public constructive store invariant threading `StoreInv`, all-lines-unshadowed invariant,
    and `LineNatDedNS` across `VerifiedReplay.checkDedAux`. -/
structure StoreNatDedNS
    (store : VerifiedReplay.PTree VerifiedReplay.CheckedLine) (nextIdx : Nat) (allNS : Bool) where
  hInv     : VerifiedReplay.StoreInv store nextIdx
  hStoreNS : allNS = true → ∀ i l, store.get i = some l → vrFormNoShadow l.formula = true
  hLine    : ∀ i cl, store.get i = some cl → LineNatDedNS cl allNS

/-- Universal `noShadowSeq` lemma covering ALL 28 `DedStep` rules (including `.hyp`) in one shot
    from `StoreInv_insert` + `hStoreNS` + `vrFormNoShadow cl.formula = true`. -/
private theorem noShadowSeq_of_checkStep
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    {step : VerifiedReplay.DedStep} {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx step = some cl)
    {Γ : List Form}
    (hCover : ∀ g ∈ Γ, ∃ p ∈ cl.assumps, vrFormToTC p.2 = g)
    (hAll : allNS = true)
    (hClNS : vrFormNoShadow cl.formula = true) :
    noShadowSeq (negCtx Γ ++ [nnf (vrFormToTC cl.formula) .pos]) := by
  intro q hq
  rcases List.mem_append.mp hq with hL | hR
  · rcases List.mem_map.mp hL with ⟨g, hg, rfl⟩
    rcases hCover g hg with ⟨p, hp, rfl⟩
    have hInv' := VerifiedReplay.StoreInv_insert inv.hInv hIdx hStep
    have hgetIdx : (store.set idx cl).get idx = some cl :=
      VerifiedReplay.PTree.get_set_eq store hIdx cl
    rcases ((hInv'.2.2 idx cl hgetIdx).2 p hp).2 with ⟨hl, hgetP, hfp⟩
    have hpNS : vrFormNoShadow p.2 = true := by
      by_cases hpi : p.1 = idx
      · rw [hpi, VerifiedReplay.PTree.get_set_eq store hIdx cl] at hgetP
        injection hgetP with hEq; subst hEq; rw [← hfp]; exact hClNS
      · rw [VerifiedReplay.PTree.get_set_ne store hIdx (Ne.symm hpi) cl] at hgetP
        rw [← hfp]; exact inv.hStoreNS hAll p.1 hl hgetP
    rw [← vrFormNoShadow_eq_noShadowingNNF p.2 .neg]
    exact hpNS
  · simp only [List.mem_singleton] at hR; subst hR
    rw [← vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]
    exact hClNS

private theorem hCover_merge_left {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine}
    {xs ys : List (Nat × VerifiedReplay.Formula)} {g : Form}
    (hWxs : ∀ p ∈ xs, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (hWys : ∀ p ∈ ys, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (h : ∃ p ∈ xs, vrFormToTC p.2 = g) :
    ∃ q ∈ VerifiedReplay.mergeAssumps xs ys, vrFormToTC q.2 = g := by
  rcases h with ⟨p, hp, rfl⟩
  rcases VerifiedReplay.exists_in_mergeAssumps_left (ys := ys) hp with ⟨q, hq, hqi⟩
  have hWq : ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 := by
    rcases VerifiedReplay.mem_mergeAssumps_iff hq with hql | hqr
    · exact hWxs q hql
    · exact hWys q hqr
  rcases hWxs p hp with ⟨hl1, hg1, hf1⟩
  rcases hWq with ⟨hl2, hg2, hf2⟩
  rw [hqi, hg1] at hg2; injection hg2 with hEq; subst hEq
  exact ⟨q, hq, by rw [← hf2, hf1]⟩

private theorem hCover_merge_right {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine}
    {xs ys : List (Nat × VerifiedReplay.Formula)} {g : Form}
    (hWxs : ∀ p ∈ xs, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (hWys : ∀ p ∈ ys, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (h : ∃ p ∈ ys, vrFormToTC p.2 = g) :
    ∃ q ∈ VerifiedReplay.mergeAssumps xs ys, vrFormToTC q.2 = g := by
  rcases h with ⟨p, hp, rfl⟩
  rcases VerifiedReplay.exists_in_mergeAssumps_right (xs := xs) hp with ⟨q, hq, hqi⟩
  have hWq : ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 := by
    rcases VerifiedReplay.mem_mergeAssumps_iff hq with hql | hqr
    · exact hWxs q hql
    · exact hWys q hqr
  rcases hWys p hp with ⟨hl1, hg1, hf1⟩
  rcases hWq with ⟨hl2, hg2, hf2⟩
  rw [hqi, hg1] at hg2; injection hg2 with hEq; subst hEq
  exact ⟨q, hq, by rw [← hf2, hf1]⟩

private theorem hCover_erase {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine}
    {pH : Nat} {lH : VerifiedReplay.CheckedLine} {xs : List (Nat × VerifiedReplay.Formula)} {g : Form}
    (hgetH : store.get pH = some lH)
    (hWxs : ∀ p ∈ xs, ∃ hl, store.get p.1 = some hl ∧ hl.formula = p.2)
    (h : ∃ p ∈ xs, vrFormToTC p.2 = g) (hne : g ≠ vrFormToTC lH.formula) :
    ∃ p ∈ VerifiedReplay.eraseAssump pH xs, vrFormToTC p.2 = g := by
  rcases h with ⟨p, hp, hpg⟩
  have hpne : p.1 ≠ pH := by
    intro heq
    rcases hWxs p hp with ⟨hl, hgp, hfp⟩
    rw [heq, hgetH] at hgp; injection hgp with hEq; subst hEq
    exact hne (hpg.symm.trans (congrArg vrFormToTC hfp.symm))
  exact ⟨p, VerifiedReplay.mem_eraseAssump_of_mem hp hpne, hpg⟩

private theorem hCover_freshN {x : Nat} {Γ : List Form} {xs : List (Nat × VerifiedReplay.Formula)}
    (hf : VerifiedReplay.freshAssumpsN x xs = true)
    (hC : ∀ g ∈ Γ, ∃ p ∈ xs, vrFormToTC p.2 = g) :
    ∀ g ∈ Γ, x ∉ freeVars g := by
  intro g hg
  rcases hC g hg with ⟨p, hp, rfl⟩
  exact (vrFormToTC_hasFreeN_false p.2 x).mp (VerifiedReplay.freshAssumpsN_spec hf p hp)

private theorem hCover_freshS {X : Nat} {Γ : List Form} {xs : List (Nat × VerifiedReplay.Formula)}
    (hf : VerifiedReplay.freshAssumpsS X xs = true)
    (hC : ∀ g ∈ Γ, ∃ p ∈ xs, vrFormToTC p.2 = g) :
    ∀ g ∈ Γ, X ∉ freeSetVars g := by
  intro g hg
  rcases hC g hg with ⟨p, hp, rfl⟩
  exact (vrFormToTC_hasFreeS_false p.2 X).mp (VerifiedReplay.freshAssumpsS_spec hf p hp)

private theorem storeWit {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx p : Nat}
    {lp : VerifiedReplay.CheckedLine} (hInv : VerifiedReplay.StoreInv store idx)
    (hget : store.get p = some lp) :
    ∀ q ∈ lp.assumps, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 :=
  fun q hq => ((hInv.2.2 p lp hget).2 q hq).2

private theorem storeWit_erase {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx p pH : Nat}
    {lp : VerifiedReplay.CheckedLine} (hInv : VerifiedReplay.StoreInv store idx)
    (hget : store.get p = some lp) :
    ∀ q ∈ VerifiedReplay.eraseAssump pH lp.assumps, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 :=
  fun q hq => storeWit hInv hget q (VerifiedReplay.mem_of_mem_eraseAssump hq).1

private theorem storeWit_merge {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine}
    {xs ys : List (Nat × VerifiedReplay.Formula)}
    (hWxs : ∀ q ∈ xs, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2)
    (hWys : ∀ q ∈ ys, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2) :
    ∀ q ∈ VerifiedReplay.mergeAssumps xs ys, ∃ hl, store.get q.1 = some hl ∧ hl.formula = q.2 := by
  intro q hq
  rcases VerifiedReplay.mem_mergeAssumps_iff hq with h1 | h2
  · exact hWxs q h1
  · exact hWys q h2

private theorem splitNS {a b c : Bool} (h : (a && (b && c)) = true) :
    a = true ∧ b = true ∧ c = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

private def stepNS_barNatPi11
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (x : Nat) (matrix : VerifiedReplay.Formula) (y : Nat) (slack : Nat) (U : Nat)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.barNatPi11 x matrix y slack U) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.barNatPi11 x matrix y slack U))) :=
  match hmat : matrix, hStep with
  | .allS Y body, hStep =>
      match hsub : (VerifiedReplay.Formula.allS Y body).substN x (.var y), hStep with
      | some matY, hStep =>
          have hcl : ∃ f, VerifiedReplay.naturalBarFormula x (.allS Y body) y slack U = some f ∧
              cl = { formula := f, assumps := [], isHyp := false } := by
            simp only [VerifiedReplay.checkStep, Option.map_eq_some_iff] at hStep
            rcases hStep with ⟨f, hf, hEq⟩; exact ⟨f, hf, hEq.symm⟩
          have hConds : x ≠ y ∧ x ≠ slack ∧ y ≠ slack ∧
              isArithmetic (vrFormToTC body) = true ∧
              y ∉ allVars (.allSet Y (vrFormToTC body)) ∧
              slack ∉ freeVars (.allSet Y (vrFormToTC body)) ∧
              U ∉ allSetVars (.allSet Y (vrFormToTC body)) ∧
              vrFormToTC cl.formula = naturalBarInstance x (.allSet Y (vrFormToTC body)) y slack U ∧
              cl.assumps = [] := by
            rcases hcl with ⟨f, hbar, hEq⟩
            subst hEq
            unfold VerifiedReplay.naturalBarFormula at hbar
            split at hbar
            · cases hbar
            · rename_i hdist
              dsimp only at hbar
              split at hbar
              · cases hbar
              · rename_i hside
                rw [hsub] at hbar
                simp only [Option.some.injEq] at hbar; subst hbar
                have hxy : x ≠ y := fun e => hdist (by simp [e])
                have hxs : x ≠ slack := fun e => hdist (by simp [e])
                have hys : y ≠ slack := fun e => hdist (by simp [e])
                have har : body.isArith = true := by
                  cases ha : body.isArith; exact False.elim (hside (by simp [ha])); rfl
                have hyV : (VerifiedReplay.Formula.allS Y body).hasVarN y = false := by
                  cases hv : (VerifiedReplay.Formula.allS Y body).hasVarN y; rfl; exact False.elim (hside (by simp [hv]))
                have hsF : (VerifiedReplay.Formula.allS Y body).hasFreeN slack = false := by
                  cases hv : (VerifiedReplay.Formula.allS Y body).hasFreeN slack; rfl; exact False.elim (hside (by simp [hv]))
                have hUV : (VerifiedReplay.Formula.allS Y body).hasVarS U = false := by
                  cases hv : (VerifiedReplay.Formula.allS Y body).hasVarS U; rfl; exact False.elim (hside (by simp [hv]))
                have hSubEq := (vrFormToTC_substN hsub).2
                refine ⟨hxy, hxs, hys, by rw [vrFormToTC_isArith]; exact har, ?_, ?_, ?_, ?_, rfl⟩
                · intro hm; have := (vrFormToTC_hasVarN (.allS Y body) y).mpr hm; rw [hyV] at this; cases this
                · intro hm; have := (vrFormToTC_hasFreeN (.allS Y body) slack).mpr hm; rw [hsF] at this; cases this
                · intro hm; have := (vrFormToTC_hasVarS (.allS Y body) U).mpr hm; rw [hUV] at this; cases this
                · simp only [vrFormToTC, vrTermToTC, naturalBarInstance, substForm, substTerm, beq_self_eq_true, ↓reduceIte]
                  rw [hSubEq]; rfl
          let hCov : ∀ g ∈ ([] : List Form), ∃ p ∈ cl.assumps, vrFormToTC p.2 = g :=
            fun _ hg => nomatch hg
          {
            Γ := []
            hCover := hCov
            deriv := natDedCast hConds.2.2.2.2.2.2.2.1.symm
              (NatDed.barNatPi11 x Y (vrFormToTC body) y slack U
                hConds.1 hConds.2.1 hConds.2.2.1 hConds.2.2.2.1
                hConds.2.2.2.2.1 hConds.2.2.2.2.2.1 hConds.2.2.2.2.2.2.1)
            hArith := isArithInd_natDedCast _ _ trivial
            hNoShadow := fun hns =>
              let ⟨hA, hC, _⟩ := splitNS hns
              have hSeq := noShadowSeq_of_checkStep inv hIdx hStep hCov hA hC
              noShadowDed_natDedCast hConds.2.2.2.2.2.2.2.1.symm _
                ⟨by rw [← hConds.2.2.2.2.2.2.2.1]; exact hSeq, trivial⟩
          }
      | none, hStep =>
          absurd hStep (by
            simp only [VerifiedReplay.checkStep, VerifiedReplay.naturalBarFormula]
            split; · simp
            · split; · simp
              · rw [hsub]; simp)
  | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
  | .imp _ _, hStep | .allN _ _, hStep | .exN _ _, hStep | .exS _ _, hStep =>
      absurd hStep (by simp only [VerifiedReplay.checkStep, VerifiedReplay.naturalBarFormula]; split <;> simp)

private def stepNS_comp
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (x : Nat) (matrix : VerifiedReplay.Formula) (U : Nat)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.comp x matrix U) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.comp x matrix U))) :=
  have hConds : isArithmetic (vrFormToTC matrix) = true ∧
      U ∉ allSetVars (vrFormToTC matrix) ∧
      vrFormToTC cl.formula = compForm x (vrFormToTC matrix) U ∧
      cl.assumps = [] := by
    simp only [VerifiedReplay.checkStep, VerifiedReplay.compFormula] at hStep
    split at hStep
    · cases hStep
    · rename_i hside
      simp only [Option.map_some, Option.some.injEq] at hStep; subst hStep
      have har : matrix.isArith = true := by
        cases ha : matrix.isArith; exact False.elim (hside (by simp [ha])); rfl
      have hUV : matrix.hasVarS U = false := by
        cases hv : matrix.hasVarS U; rfl; exact False.elim (hside (by simp [hv]))
      refine ⟨by rw [vrFormToTC_isArith]; exact har, ?_, rfl, rfl⟩
      intro hm; have := (vrFormToTC_hasVarS matrix U).mpr hm; rw [hUV] at this; cases this
  let hCov : ∀ g ∈ ([] : List Form), ∃ p ∈ cl.assumps, vrFormToTC p.2 = g :=
    fun _ hg => nomatch hg
  {
    Γ := []
    hCover := hCov
    deriv := natDedCast hConds.2.2.1.symm (NatDed.comp x (vrFormToTC matrix) U hConds.1 hConds.2.1)
    hArith := isArithInd_natDedCast _ _ trivial
    hNoShadow := fun hns =>
      let ⟨hA, hC, _⟩ := splitNS hns
      have hSeq := noShadowSeq_of_checkStep inv hIdx hStep hCov hA hC
      noShadowDed_natDedCast hConds.2.2.1.symm _ ⟨by rw [← hConds.2.2.1]; exact hSeq, trivial⟩
  }

private def stepNS_specN
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (p : Nat) (t : VerifiedReplay.Term)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.specN p t) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.specN p t))) :=
  match hget : store.get p, hStep with
  | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
  | some lp, hStep =>
      let L := inv.hLine p lp hget
      match hf : lp.formula, hStep with
      | .allN x body, hStep =>
          match hsub : body.substN x t, hStep with
          | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf, hsub])
          | some f', hStep =>
              have hcl : cl = { formula := f', assumps := lp.assumps, isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hget, hf, hsub, Option.map_some, Option.some.injEq] at hStep
                exact hStep.symm
              have hS := vrFormToTC_substN hsub
              hcl ▸ {
                Γ := L.Γ
                hCover := L.hCover
                deriv := natDedCast hS.2.symm
                  (NatDed.specNum (vrTermToTC t) hS.1 (natDedCast (congrArg vrFormToTC hf) L.deriv))
                hArith := isArithInd_natDedCast _ _ (isArithInd_natDedCast _ _ L.hArith)
                hNoShadow := fun hns =>
                  let ⟨hA, hC, _⟩ := splitNS hns
                  have hSeq := noShadowSeq_of_checkStep (cl := { formula := f', assumps := lp.assumps, isHyp := false })
                    inv hIdx (hcl ▸ hStep) L.hCover hA hC
                  noShadowDed_natDedCast hS.2.symm _
                    ⟨by rw [← hS.2]; exact hSeq, noShadowDed_natDedCast _ _ (L.hNoShadow hA)⟩
              }
      | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
      | .imp _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf])

private def stepNS_specS
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (p : Nat) (Y : Nat)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.specS p Y) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.specS p Y))) :=
  match hget : store.get p, hStep with
  | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
  | some lp, hStep =>
      let L := inv.hLine p lp hget
      match hf : lp.formula, hStep with
      | .allS X body, hStep =>
          match hsub : body.substS X Y, hStep with
          | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf, hsub])
          | some f', hStep =>
              have hcl : cl = { formula := f', assumps := lp.assumps, isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hget, hf, hsub, Option.map_some, Option.some.injEq] at hStep
                exact hStep.symm
              have hS := vrFormToTC_substS hsub
              hcl ▸ {
                Γ := L.Γ
                hCover := L.hCover
                deriv := natDedCast hS.2.symm
                  (NatDed.specSet Y hS.1 (natDedCast (congrArg vrFormToTC hf) L.deriv))
                hArith := isArithInd_natDedCast _ _ (isArithInd_natDedCast _ _ L.hArith)
                hNoShadow := fun hns =>
                  let ⟨hA, hC, _⟩ := splitNS hns
                  have hSeq := noShadowSeq_of_checkStep (cl := { formula := f', assumps := lp.assumps, isHyp := false })
                    inv hIdx (hcl ▸ hStep) L.hCover hA hC
                  noShadowDed_natDedCast hS.2.symm _
                    ⟨by rw [← hS.2]; exact hSeq, noShadowDed_natDedCast _ _ (L.hNoShadow hA)⟩
              }
      | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
      | .imp _ _, hStep | .allN _ _, hStep | .exN _ _, hStep | .exS _ _, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf])

private def stepNS_intro
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (pHyp : Nat) (pBody : Nat)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.intro pHyp pBody) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.intro pHyp pBody))) :=
  match hgetH : store.get pHyp, hgetB : store.get pBody, hStep with
  | some lH, some lB, hStep =>
      let LB := inv.hLine pBody lB hgetB
      have hcl : cl = { formula := .imp lH.formula lB.formula
                      , assumps := VerifiedReplay.eraseAssump pHyp lB.assumps
                      , isHyp := false } := by
        simp only [VerifiedReplay.checkStep, hgetH, hgetB] at hStep
        split at hStep
        · simp only [Option.some.injEq] at hStep; exact hStep.symm
        · cases hStep
      let hCov : ∀ g ∈ LB.Γ.filter (· != vrFormToTC lH.formula),
          ∃ p ∈ VerifiedReplay.eraseAssump pHyp lB.assumps, vrFormToTC p.2 = g :=
        fun g hg => by
          rcases List.mem_filter.mp hg with ⟨hgm, hne⟩
          exact hCover_erase hgetH (storeWit inv.hInv hgetB) (LB.hCover g hgm) (bne_iff_ne.mp hne)
      hcl ▸ {
        Γ := LB.Γ.filter (· != vrFormToTC lH.formula)
        hCover := hCov
        deriv := NatDed.intro (vrFormToTC lH.formula) LB.deriv
        hArith := LB.hArith
        hNoShadow := fun hns =>
          let ⟨hA, hC, _⟩ := splitNS hns
          ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) hCov hA hC, LB.hNoShadow hA⟩
      }
  | none, _, hStep | _, none, hStep =>
      absurd hStep (by simp [VerifiedReplay.checkStep, hgetH, hgetB])

private def stepNS_both
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (pA : Nat) (pB : Nat)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.both pA pB) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.both pA pB))) :=
  match hgetA : store.get pA, hgetB : store.get pB, hStep with
  | some lA, some lB, hStep =>
      let LA := inv.hLine pA lA hgetA
      let LB := inv.hLine pB lB hgetB
      have hcl : cl = { formula := .and lA.formula lB.formula
                      , assumps := VerifiedReplay.mergeAssumps lA.assumps lB.assumps
                      , isHyp := false } := by
        simp only [VerifiedReplay.checkStep, hgetA, hgetB, Option.some.injEq] at hStep; exact hStep.symm
      let hCov : ∀ g ∈ LA.Γ ++ LB.Γ,
          ∃ p ∈ VerifiedReplay.mergeAssumps lA.assumps lB.assumps, vrFormToTC p.2 = g :=
        fun g hg => by
          rcases List.mem_append.mp hg with h1 | h2
          · exact hCover_merge_left (storeWit inv.hInv hgetA) (storeWit inv.hInv hgetB) (LA.hCover g h1)
          · exact hCover_merge_right (storeWit inv.hInv hgetA) (storeWit inv.hInv hgetB) (LB.hCover g h2)
      hcl ▸ {
        Γ := LA.Γ ++ LB.Γ
        hCover := hCov
        deriv := NatDed.both LA.deriv LB.deriv
        hArith := ⟨LA.hArith, LB.hArith⟩
        hNoShadow := fun hns =>
          let ⟨hA, hC, _⟩ := splitNS hns
          ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) hCov hA hC,
           LA.hNoShadow hA, LB.hNoShadow hA⟩
      }
  | none, _, hStep | _, none, hStep =>
      absurd hStep (by simp [VerifiedReplay.checkStep, hgetA, hgetB])

private def stepNS_apply
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (pImp : Nat) (pPrem : Nat)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.apply pImp pPrem) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.apply pImp pPrem))) :=
  match hgetI : store.get pImp, hgetP : store.get pPrem, hStep with
  | some lI, some lP, hStep =>
      let LI := inv.hLine pImp lI hgetI
      let LP := inv.hLine pPrem lP hgetP
      match hf : lI.formula, hStep with
      | .imp ant cons, hStep =>
          have hCond : ant = lP.formula ∧
              cl = { formula := cons
                   , assumps := VerifiedReplay.mergeAssumps lI.assumps lP.assumps
                   , isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hgetI, hgetP, hf] at hStep
            split at hStep
            · rename_i heq; simp only [Option.some.injEq] at hStep
              exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
            · cases hStep
          let hCov : ∀ g ∈ LI.Γ ++ LP.Γ,
              ∃ p ∈ VerifiedReplay.mergeAssumps lI.assumps lP.assumps, vrFormToTC p.2 = g :=
            fun g hg => by
              rcases List.mem_append.mp hg with h1 | h2
              · exact hCover_merge_left (storeWit inv.hInv hgetI) (storeWit inv.hInv hgetP) (LI.hCover g h1)
              · exact hCover_merge_right (storeWit inv.hInv hgetI) (storeWit inv.hInv hgetP) (LP.hCover g h2)
          hCond.2 ▸ {
            Γ := LI.Γ ++ LP.Γ
            hCover := hCov
            deriv := NatDed.apply
              (natDedCast (congrArg vrFormToTC hf) LI.deriv)
              (natDedCast (congrArg vrFormToTC hCond.1.symm) LP.deriv)
            hArith := ⟨isArithInd_natDedCast _ _ LI.hArith, isArithInd_natDedCast _ _ LP.hArith⟩
            hNoShadow := fun hns =>
              let ⟨hA, hC, _⟩ := splitNS hns
              ⟨noShadowSeq_of_checkStep inv hIdx (hCond.2 ▸ hStep) hCov hA hC,
               noShadowDed_natDedCast _ _ (LI.hNoShadow hA),
               noShadowDed_natDedCast _ _ (LP.hNoShadow hA)⟩
          }
      | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
      | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetI, hgetP, hf])
  | none, _, hStep | _, none, hStep =>
      absurd hStep (by simp [VerifiedReplay.checkStep, hgetI, hgetP])

private def stepNS_cases
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (pOr : Nat) (pHL : Nat) (pRL : Nat) (pHR : Nat) (pRR : Nat)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.cases pOr pHL pRL pHR pRR) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.cases pOr pHL pRL pHR pRR))) :=
  match hgetOr : store.get pOr, hgetHL : store.get pHL, hgetRL : store.get pRL,
        hgetHR : store.get pHR, hgetRR : store.get pRR, hStep with
  | some lOr, some lHL, some lRL, some lHR, some lRR, hStep =>
      let LOr := inv.hLine pOr lOr hgetOr
      let LRL := inv.hLine pRL lRL hgetRL
      let LRR := inv.hLine pRR lRR hgetRR
      have hCond : lOr.formula = .or lHL.formula lHR.formula ∧
          lRL.formula = lRR.formula ∧
          cl = { formula := lRL.formula
               , assumps := VerifiedReplay.mergeAssumps lOr.assumps
                   (VerifiedReplay.mergeAssumps (VerifiedReplay.eraseAssump pHL lRL.assumps)
                                                (VerifiedReplay.eraseAssump pHR lRR.assumps))
               , isHyp := false } := by
        simp only [VerifiedReplay.checkStep, hgetOr, hgetHL, hgetRL, hgetHR, hgetRR] at hStep
        split at hStep
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          simp only [Option.some.injEq] at hStep
          exact ⟨hc.1.2, hc.2, hStep.symm⟩
        · cases hStep
      let hCov : ∀ g ∈ LOr.Γ ++ LRL.Γ.filter (· != vrFormToTC lHL.formula) ++ LRR.Γ.filter (· != vrFormToTC lHR.formula),
          ∃ p ∈ VerifiedReplay.mergeAssumps lOr.assumps
            (VerifiedReplay.mergeAssumps (VerifiedReplay.eraseAssump pHL lRL.assumps)
                                         (VerifiedReplay.eraseAssump pHR lRR.assumps)),
            vrFormToTC p.2 = g :=
        fun g hg => by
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
      hCond.2.2 ▸ {
        Γ := LOr.Γ ++ LRL.Γ.filter (· != vrFormToTC lHL.formula) ++ LRR.Γ.filter (· != vrFormToTC lHR.formula)
        hCover := hCov
        deriv := NatDed.cases
          (natDedCast (congrArg vrFormToTC hCond.1) LOr.deriv)
          LRL.deriv
          (natDedCast (congrArg vrFormToTC hCond.2.1.symm) LRR.deriv)
        hArith := ⟨isArithInd_natDedCast _ _ LOr.hArith, LRL.hArith, isArithInd_natDedCast _ _ LRR.hArith⟩
        hNoShadow := fun hns =>
          let ⟨hA, hC, _⟩ := splitNS hns
          ⟨noShadowSeq_of_checkStep inv hIdx (hCond.2.2 ▸ hStep) hCov hA hC,
           noShadowDed_natDedCast _ _ (LOr.hNoShadow hA),
           LRL.hNoShadow hA,
           noShadowDed_natDedCast _ _ (LRR.hNoShadow hA)⟩
      }
  | none, _, _, _, _, hStep | _, none, _, _, _, hStep | _, _, none, _, _, hStep
  | _, _, _, none, _, hStep | _, _, _, _, none, hStep =>
      absurd hStep (by simp [VerifiedReplay.checkStep, hgetOr, hgetHL, hgetRL, hgetHR, hgetRR])

private def stepNS_notintro
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (pH : Nat) (pPos : Nat) (pNeg : Nat)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.notintro pH pPos pNeg) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.notintro pH pPos pNeg))) :=
  match hgetH : store.get pH, hgetP : store.get pPos, hgetN : store.get pNeg, hStep with
  | some lH, some lP, some lN, hStep =>
      let LP := inv.hLine pPos lP hgetP
      let LN := inv.hLine pNeg lN hgetN
      have hCond : lN.formula = .not lP.formula ∧
          cl = { formula := .not lH.formula
               , assumps := VerifiedReplay.eraseAssump pH (VerifiedReplay.mergeAssumps lP.assumps lN.assumps)
               , isHyp := false } := by
        simp only [VerifiedReplay.checkStep, hgetH, hgetP, hgetN] at hStep
        split at hStep
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          simp only [Option.some.injEq] at hStep
          exact ⟨hc.2, hStep.symm⟩
        · cases hStep
      let hCov : ∀ g ∈ (LP.Γ ++ LN.Γ).filter (· != vrFormToTC lH.formula),
          ∃ p ∈ VerifiedReplay.eraseAssump pH (VerifiedReplay.mergeAssumps lP.assumps lN.assumps),
            vrFormToTC p.2 = g :=
        fun g hg => by
          rcases List.mem_filter.mp hg with ⟨hgm, hne⟩
          have hWP := storeWit inv.hInv hgetP
          have hWN := storeWit inv.hInv hgetN
          have hM : ∃ p ∈ VerifiedReplay.mergeAssumps lP.assumps lN.assumps, vrFormToTC p.2 = g := by
            rcases List.mem_append.mp hgm with h1 | h2
            · exact hCover_merge_left hWP hWN (LP.hCover g h1)
            · exact hCover_merge_right hWP hWN (LN.hCover g h2)
          exact hCover_erase hgetH (storeWit_merge hWP hWN) hM (bne_iff_ne.mp hne)
      hCond.2 ▸ {
        Γ := (LP.Γ ++ LN.Γ).filter (· != vrFormToTC lH.formula)
        hCover := hCov
        deriv := NatDed.notintro (vrFormToTC lH.formula) LP.deriv
          (natDedCast (congrArg vrFormToTC hCond.1) LN.deriv)
        hArith := ⟨LP.hArith, isArithInd_natDedCast _ _ LN.hArith⟩
        hNoShadow := fun hns =>
          let ⟨hA, hC, _⟩ := splitNS hns
          ⟨noShadowSeq_of_checkStep inv hIdx (hCond.2 ▸ hStep) hCov hA hC,
           LP.hNoShadow hA, noShadowDed_natDedCast _ _ (LN.hNoShadow hA)⟩
      }
  | none, _, _, hStep | _, none, _, hStep | _, _, none, hStep =>
      absurd hStep (by simp [VerifiedReplay.checkStep, hgetH, hgetP, hgetN])

private def stepNS_explode
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (pPos : Nat) (pNeg : Nat) (f : VerifiedReplay.Formula)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.explode pPos pNeg f) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.explode pPos pNeg f))) :=
  match hgetP : store.get pPos, hgetN : store.get pNeg, hStep with
  | some lP, some lN, hStep =>
      let LP := inv.hLine pPos lP hgetP
      let LN := inv.hLine pNeg lN hgetN
      have hCond : lN.formula = .not lP.formula ∧
          cl = { formula := f
               , assumps := VerifiedReplay.mergeAssumps lP.assumps lN.assumps
               , isHyp := false } := by
        simp only [VerifiedReplay.checkStep, hgetP, hgetN] at hStep
        split at hStep
        · rename_i hc; simp only [Option.some.injEq] at hStep
          exact ⟨beq_iff_eq.mp hc, hStep.symm⟩
        · cases hStep
      let hCov : ∀ g ∈ LP.Γ ++ LN.Γ,
          ∃ p ∈ VerifiedReplay.mergeAssumps lP.assumps lN.assumps, vrFormToTC p.2 = g :=
        fun g hg => by
          rcases List.mem_append.mp hg with h1 | h2
          · exact hCover_merge_left (storeWit inv.hInv hgetP) (storeWit inv.hInv hgetN) (LP.hCover g h1)
          · exact hCover_merge_right (storeWit inv.hInv hgetP) (storeWit inv.hInv hgetN) (LN.hCover g h2)
      hCond.2 ▸ {
        Γ := LP.Γ ++ LN.Γ
        hCover := hCov
        deriv := NatDed.explode (vrFormToTC f) LP.deriv
          (natDedCast (congrArg vrFormToTC hCond.1) LN.deriv)
        hArith := ⟨LP.hArith, isArithInd_natDedCast _ _ LN.hArith⟩
        hNoShadow := fun hns =>
          let ⟨hA, hC, _⟩ := splitNS hns
          ⟨noShadowSeq_of_checkStep inv hIdx (hCond.2 ▸ hStep) hCov hA hC,
           LP.hNoShadow hA, noShadowDed_natDedCast _ _ (LN.hNoShadow hA)⟩
      }
  | none, _, hStep | _, none, hStep =>
      absurd hStep (by simp [VerifiedReplay.checkStep, hgetP, hgetN])

private def stepNS_trans
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (pA : Nat) (pB : Nat)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.trans pA pB) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.trans pA pB))) :=
  match hgetA : store.get pA, hgetB : store.get pB, hStep with
  | some lA, some lB, hStep =>
      let LA := inv.hLine pA lA hgetA
      let LB := inv.hLine pB lB hgetB
      match hfA : lA.formula, hfB : lB.formula, hStep with
      | .eq a b1, .eq b2 c, hStep =>
          have hCond : b1 = b2 ∧
              cl = { formula := .eq a c
                   , assumps := VerifiedReplay.mergeAssumps lA.assumps lB.assumps
                   , isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hgetA, hgetB, hfA, hfB] at hStep
            split at hStep
            · rename_i heq; simp only [Option.some.injEq] at hStep
              exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
            · cases hStep
          have hB : vrFormToTC lB.formula = Form.eq (vrTermToTC b1) (vrTermToTC c) := by
            rw [hfB, ← hCond.1]; rfl
          let hCov : ∀ g ∈ LA.Γ ++ LB.Γ,
              ∃ p ∈ VerifiedReplay.mergeAssumps lA.assumps lB.assumps, vrFormToTC p.2 = g :=
            fun g hg => by
              rcases List.mem_append.mp hg with h1 | h2
              · exact hCover_merge_left (storeWit inv.hInv hgetA) (storeWit inv.hInv hgetB) (LA.hCover g h1)
              · exact hCover_merge_right (storeWit inv.hInv hgetA) (storeWit inv.hInv hgetB) (LB.hCover g h2)
          hCond.2 ▸ {
            Γ := LA.Γ ++ LB.Γ
            hCover := hCov
            deriv := NatDed.trans
              (natDedCast (congrArg vrFormToTC hfA) LA.deriv)
              (natDedCast hB LB.deriv)
            hArith := ⟨isArithInd_natDedCast _ _ LA.hArith, isArithInd_natDedCast _ _ LB.hArith⟩
            hNoShadow := fun hns =>
              let ⟨hA, hC, _⟩ := splitNS hns
              ⟨noShadowSeq_of_checkStep inv hIdx (hCond.2 ▸ hStep) hCov hA hC,
               noShadowDed_natDedCast _ _ (LA.hNoShadow hA),
               noShadowDed_natDedCast _ _ (LB.hNoShadow hA)⟩
          }
      | .eq _ _, .mem _ _, hStep | .eq _ _, .not _, hStep | .eq _ _, .and _ _, hStep
      | .eq _ _, .or _ _, hStep | .eq _ _, .imp _ _, hStep | .eq _ _, .allN _ _, hStep
      | .eq _ _, .exN _ _, hStep | .eq _ _, .allS _ _, hStep | .eq _ _, .exS _ _, hStep
      | .mem _ _, _, hStep | .not _, _, hStep | .and _ _, _, hStep | .or _ _, _, hStep
      | .imp _ _, _, hStep | .allN _ _, _, hStep | .exN _ _, _, hStep
      | .allS _ _, _, hStep | .exS _ _, _, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetA, hgetB, hfA, hfB])
  | none, _, hStep | _, none, hStep =>
      absurd hStep (by simp [VerifiedReplay.checkStep, hgetA, hgetB])

private def stepNS_cong
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (pEq : Nat) (x : Nat) (tmpl : VerifiedReplay.Term)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.cong pEq x tmpl) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.cong pEq x tmpl))) :=
  match hget : store.get pEq, hStep with
  | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
  | some lE, hStep =>
      let LE := inv.hLine pEq lE hget
      match hf : lE.formula, hStep with
      | .eq a b, hStep =>
          have hcl : cl = { formula := .eq (tmpl.substN x a) (tmpl.substN x b)
                          , assumps := lE.assumps
                          , isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hget, hf, Option.some.injEq] at hStep; exact hStep.symm
          have hEq : Form.eq (substTerm x (vrTermToTC a) (vrTermToTC tmpl))
              (substTerm x (vrTermToTC b) (vrTermToTC tmpl)) =
              vrFormToTC (.eq (tmpl.substN x a) (tmpl.substN x b)) := by
            simp [vrFormToTC, vrTermToTC_substN]
          hcl ▸ {
            Γ := LE.Γ
            hCover := LE.hCover
            deriv := natDedCast hEq (NatDed.cong x (vrTermToTC tmpl) (natDedCast (congrArg vrFormToTC hf) LE.deriv))
            hArith := isArithInd_natDedCast _ _ (isArithInd_natDedCast _ _ LE.hArith)
            hNoShadow := fun hns =>
              let ⟨hA, hC, _⟩ := splitNS hns
              have hSeq := noShadowSeq_of_checkStep
                (cl := { formula := .eq (tmpl.substN x a) (tmpl.substN x b), assumps := lE.assumps, isHyp := false })
                inv hIdx (hcl ▸ hStep) LE.hCover hA hC
              noShadowDed_natDedCast hEq _
                ⟨by rw [hEq]; exact hSeq, noShadowDed_natDedCast _ _ (LE.hNoShadow hA)⟩
          }
      | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep | .imp _ _, hStep
      | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf])

private def stepNS_subst
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (pEq : Nat) (pPrem : Nat) (x : Nat) (tmpl : VerifiedReplay.Formula)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.subst pEq pPrem x tmpl) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.subst pEq pPrem x tmpl))) :=
  match hgetE : store.get pEq, hgetP : store.get pPrem, hStep with
  | some lE, some lP, hStep =>
      let LE := inv.hLine pEq lE hgetE
      let LP := inv.hLine pPrem lP hgetP
      match hf : lE.formula, hStep with
      | .eq a b, hStep =>
          match hsub1 : tmpl.substN x a, hsub2 : tmpl.substN x b, hStep with
          | some before, some after, hStep =>
              have hCond : lP.formula = before ∧
                  cl = { formula := after
                       , assumps := VerifiedReplay.mergeAssumps lE.assumps lP.assumps
                       , isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hgetE, hgetP, hf, hsub1, hsub2] at hStep
                split at hStep
                · rename_i heq; simp only [Option.some.injEq] at hStep
                  exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
                · cases hStep
              have hS1 := vrFormToTC_substN hsub1
              have hS2 := vrFormToTC_substN hsub2
              have hP1 : vrFormToTC lP.formula = substForm x (vrTermToTC a) (vrFormToTC tmpl) := by
                rw [hCond.1, hS1.2]
              let hCov : ∀ g ∈ LE.Γ ++ LP.Γ,
                  ∃ p ∈ VerifiedReplay.mergeAssumps lE.assumps lP.assumps, vrFormToTC p.2 = g :=
                fun g hg => by
                  rcases List.mem_append.mp hg with h1 | h2
                  · exact hCover_merge_left (storeWit inv.hInv hgetE) (storeWit inv.hInv hgetP) (LE.hCover g h1)
                  · exact hCover_merge_right (storeWit inv.hInv hgetE) (storeWit inv.hInv hgetP) (LP.hCover g h2)
              hCond.2 ▸ {
                Γ := LE.Γ ++ LP.Γ
                hCover := hCov
                deriv := natDedCast hS2.2.symm
                  (NatDed.subst x (vrFormToTC tmpl) hS1.1 hS2.1
                    (natDedCast (congrArg vrFormToTC hf) LE.deriv)
                    (natDedCast hP1 LP.deriv))
                hArith := isArithInd_natDedCast _ _
                  ⟨isArithInd_natDedCast _ _ LE.hArith, isArithInd_natDedCast _ _ LP.hArith⟩
                hNoShadow := fun hns =>
                  let ⟨hA, hC, hOp⟩ := splitNS hns
                  have hSeq := noShadowSeq_of_checkStep inv hIdx (hCond.2 ▸ hStep) hCov hA hC
                  have hTmpl : noShadowingNNF [] [] (nnf (vrFormToTC tmpl) .pos) = true := by
                    rw [← vrFormNoShadow_eq_noShadowingNNF tmpl .pos]
                    exact hOp
                  noShadowDed_natDedCast hS2.2.symm _
                    ⟨by rw [← hS2.2]; exact hSeq, hTmpl,
                     noShadowDed_natDedCast _ _ (LE.hNoShadow hA),
                     noShadowDed_natDedCast _ _ (LP.hNoShadow hA)⟩
              }
          | none, _, hStep | _, none, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hgetE, hgetP, hf, hsub1, hsub2])
      | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep | .imp _ _, hStep
      | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetE, hgetP, hf])
  | none, _, hStep | _, none, hStep =>
      absurd hStep (by simp [VerifiedReplay.checkStep, hgetE, hgetP])

private def stepNS_ind
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (pBase : Nat) (pStep : Nat) (x : Nat) (matrix : VerifiedReplay.Formula)
    (hArithStep : stepArithInd (VerifiedReplay.DedStep.ind pBase pStep x matrix) = true)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.ind pBase pStep x matrix) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.ind pBase pStep x matrix))) :=
  match hgetB : store.get pBase, hgetS : store.get pStep, hStep with
  | some lB, some lS, hStep =>
      let LB := inv.hLine pBase lB hgetB
      let LS := inv.hLine pStep lS hgetS
      match hsub0 : matrix.substN x .zero, hsubs : matrix.substN x (.succ (.var x)), hStep with
      | some baseF, some nextF, hStep =>
          have hCond : VerifiedReplay.freshAssumpsN x (VerifiedReplay.mergeAssumps lB.assumps lS.assumps) = true ∧
              lB.formula = baseF ∧
              lS.formula = .allN x (.imp matrix nextF) ∧
              cl = { formula := .allN x matrix
                   , assumps := VerifiedReplay.mergeAssumps lB.assumps lS.assumps
                   , isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hgetB, hgetS] at hStep
            split at hStep
            · rename_i hfr
              rw [hsub0, hsubs] at hStep
              dsimp only at hStep
              split at hStep
              · rename_i hc
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                simp only [Option.some.injEq] at hStep
                exact ⟨hfr, hc.1, hc.2, hStep.symm⟩
              · cases hStep
            · cases hStep
          have hS0 := vrFormToTC_substN hsub0
          have hSs := vrFormToTC_substN hsubs
          let hCov : ∀ g ∈ LB.Γ ++ LS.Γ,
              ∃ p ∈ VerifiedReplay.mergeAssumps lB.assumps lS.assumps, vrFormToTC p.2 = g :=
            fun g hg => by
              rcases List.mem_append.mp hg with h1 | h2
              · exact hCover_merge_left (storeWit inv.hInv hgetB) (storeWit inv.hInv hgetS) (LB.hCover g h1)
              · exact hCover_merge_right (storeWit inv.hInv hgetB) (storeWit inv.hInv hgetS) (LS.hCover g h2)
          have hB0 : vrFormToTC lB.formula = substForm x .zero (vrFormToTC matrix) := by
            rw [hCond.2.1, hS0.2]; rfl
          have hSt0 : vrFormToTC lS.formula =
              .all x (.imp (vrFormToTC matrix) (substForm x (.succ (.var x)) (vrFormToTC matrix))) := by
            rw [hCond.2.2.1]; simp [vrFormToTC, hSs.2]; rfl
          hCond.2.2.2 ▸ {
            Γ := LB.Γ ++ LS.Γ
            hCover := hCov
            deriv := NatDed.ind x (vrFormToTC matrix) hS0.1 hSs.1
              (hCover_freshN hCond.1 hCov)
              (natDedCast hB0 LB.deriv)
              (natDedCast hSt0 LS.deriv)
            hArith := ⟨by rw [vrFormToTC_isArith]; exact hArithStep,
                       isArithInd_natDedCast _ _ LB.hArith,
                       isArithInd_natDedCast _ _ LS.hArith⟩
            hNoShadow := fun hns =>
              let ⟨hA, hC, _⟩ := splitNS hns
              ⟨noShadowSeq_of_checkStep inv hIdx (hCond.2.2.2 ▸ hStep) hCov hA hC,
               noShadowDed_natDedCast _ _ (LB.hNoShadow hA),
               noShadowDed_natDedCast _ _ (LS.hNoShadow hA)⟩
          }
      | none, _, hStep | _, none, hStep =>
          absurd hStep (by
            simp only [VerifiedReplay.checkStep, hgetB, hgetS]
            split; · simp [hsub0, hsubs]
            · simp)
  | none, _, hStep | _, none, hStep =>
      absurd hStep (by simp [VerifiedReplay.checkStep, hgetB, hgetS])

private def stepNS_witnessN
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (pFact : Nat) (x : Nat) (matrix : VerifiedReplay.Formula) (t : VerifiedReplay.Term)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.witnessN pFact x matrix t) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.witnessN pFact x matrix t))) :=
  match hget : store.get pFact, hStep with
  | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
  | some lF, hStep =>
      let LF := inv.hLine pFact lF hget
      match hsub : matrix.substN x t, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget, hsub])
      | some inst, hStep =>
          have hCond : lF.formula = inst ∧
              cl = { formula := .exN x matrix, assumps := lF.assumps, isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hget, hsub] at hStep
            split at hStep
            · rename_i heq; simp only [Option.some.injEq] at hStep
              exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
            · cases hStep
          have hS := vrFormToTC_substN hsub
          have hF0 : vrFormToTC lF.formula = substForm x (vrTermToTC t) (vrFormToTC matrix) := by
            rw [hCond.1, hS.2]
          hCond.2 ▸ {
            Γ := LF.Γ
            hCover := LF.hCover
            deriv := NatDed.witnessNum x (vrFormToTC matrix) (vrTermToTC t) hS.1
              (natDedCast hF0 LF.deriv)
            hArith := isArithInd_natDedCast _ _ LF.hArith
            hNoShadow := fun hns =>
              let ⟨hA, hC, _⟩ := splitNS hns
              ⟨noShadowSeq_of_checkStep inv hIdx (hCond.2 ▸ hStep) LF.hCover hA hC,
               noShadowDed_natDedCast _ _ (LF.hNoShadow hA)⟩
          }

private def stepNS_witnessS
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (pFact : Nat) (X : Nat) (matrix : VerifiedReplay.Formula) (Y : Nat)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.witnessS pFact X matrix Y) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.witnessS pFact X matrix Y))) :=
  match hget : store.get pFact, hStep with
  | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
  | some lF, hStep =>
      let LF := inv.hLine pFact lF hget
      match hsub : matrix.substS X Y, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget, hsub])
      | some inst, hStep =>
          have hCond : lF.formula = inst ∧
              cl = { formula := .exS X matrix, assumps := lF.assumps, isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hget, hsub] at hStep
            split at hStep
            · rename_i heq; simp only [Option.some.injEq] at hStep
              exact ⟨beq_iff_eq.mp heq, hStep.symm⟩
            · cases hStep
          have hS := vrFormToTC_substS hsub
          have hF0 : vrFormToTC lF.formula = substSetForm X Y (vrFormToTC matrix) := by
            rw [hCond.1, hS.2]
          hCond.2 ▸ {
            Γ := LF.Γ
            hCover := LF.hCover
            deriv := NatDed.witnessSet X (vrFormToTC matrix) Y hS.1
              (natDedCast hF0 LF.deriv)
            hArith := isArithInd_natDedCast _ _ LF.hArith
            hNoShadow := fun hns =>
              let ⟨hA, hC, _⟩ := splitNS hns
              ⟨noShadowSeq_of_checkStep inv hIdx (hCond.2 ▸ hStep) LF.hCover hA hC,
               noShadowDed_natDedCast _ _ (LF.hNoShadow hA)⟩
          }

private def stepNS_openN
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (pEx : Nat) (pH : Nat) (pC : Nat) (eigen : Nat)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.openN pEx pH pC eigen) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.openN pEx pH pC eigen))) :=
  match hgetEx : store.get pEx, hgetH : store.get pH, hgetC : store.get pC, hStep with
  | some lEx, some lH, some lC, hStep =>
      let LEx := inv.hLine pEx lEx hgetEx
      let LC := inv.hLine pC lC hgetC
      match hf : lEx.formula, hStep with
      | .exN x body, hStep =>
          match hsub : body.substN x (.var eigen), hStep with
          | none, hStep =>
              absurd hStep (by simp only [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf]; split <;> simp [hsub])
          | some assumed, hStep =>
              have hCond : lH.formula = assumed ∧
                  lEx.formula.hasFreeN eigen = false ∧
                  lC.formula.hasFreeN eigen = false ∧
                  VerifiedReplay.freshAssumpsN eigen
                    (VerifiedReplay.mergeAssumps lEx.assumps (VerifiedReplay.eraseAssump pH lC.assumps)) = true ∧
                  cl = { formula := lC.formula
                       , assumps := VerifiedReplay.mergeAssumps lEx.assumps (VerifiedReplay.eraseAssump pH lC.assumps)
                       , isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf] at hStep
                split at hStep
                · rw [hsub] at hStep
                  dsimp only at hStep
                  split at hStep
                  · rename_i hc
                    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
                    simp only [Option.some.injEq] at hStep
                    exact ⟨hc.1.1.1, by rw [hf]; exact hc.1.1.2, hc.1.2, hc.2, hStep.symm⟩
                  · cases hStep
                · cases hStep
              have hS := vrFormToTC_substN hsub
              let hCov : ∀ g ∈ LEx.Γ ++ LC.Γ.filter (· != substForm x (.var eigen) (vrFormToTC body)),
                  ∃ p ∈ VerifiedReplay.mergeAssumps lEx.assumps (VerifiedReplay.eraseAssump pH lC.assumps),
                    vrFormToTC p.2 = g :=
                fun g hg => by
                  have hWEx := storeWit inv.hInv hgetEx
                  have hWC := storeWit_erase inv.hInv hgetC (pH := pH)
                  rcases List.mem_append.mp hg with h1 | h2
                  · exact hCover_merge_left hWEx hWC (LEx.hCover g h1)
                  · rcases List.mem_filter.mp h2 with ⟨hgm, hne⟩
                    have hne' : g ≠ vrFormToTC lH.formula := by
                      rw [hCond.1, hS.2]; exact bne_iff_ne.mp hne
                    exact hCover_merge_right hWEx hWC
                      (hCover_erase hgetH (storeWit inv.hInv hgetC) (LC.hCover g hgm) hne')
              have hExF : eigen ∉ freeVars (.ex x (vrFormToTC body)) := by
                have h := (vrFormToTC_hasFreeN_false lEx.formula eigen).mp hCond.2.1
                rw [hf] at h; exact h
              hCond.2.2.2.2 ▸ {
                Γ := LEx.Γ ++ LC.Γ.filter (· != substForm x (.var eigen) (vrFormToTC body))
                hCover := hCov
                deriv := NatDed.openNum eigen hS.1
                  hExF
                  ((vrFormToTC_hasFreeN_false lC.formula eigen).mp hCond.2.2.1)
                  (hCover_freshN hCond.2.2.2.1 hCov)
                  (natDedCast (congrArg vrFormToTC hf) LEx.deriv)
                  LC.deriv
                hArith := ⟨isArithInd_natDedCast _ _ LEx.hArith, LC.hArith⟩
                hNoShadow := fun hns =>
                  let ⟨hA, hC, _⟩ := splitNS hns
                  ⟨noShadowSeq_of_checkStep inv hIdx (hCond.2.2.2.2 ▸ hStep) hCov hA hC,
                   noShadowDed_natDedCast _ _ (LEx.hNoShadow hA),
                   LC.hNoShadow hA⟩
              }
      | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
      | .imp _ _, hStep | .allN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf])
  | none, _, _, hStep | _, none, _, hStep | _, _, none, hStep =>
      absurd hStep (by simp [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC])

private def stepNS_openS
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (pEx : Nat) (pH : Nat) (pC : Nat) (eigen : Nat)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx (VerifiedReplay.DedStep.openS pEx pH pC eigen) = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow (VerifiedReplay.DedStep.openS pEx pH pC eigen))) :=
  match hgetEx : store.get pEx, hgetH : store.get pH, hgetC : store.get pC, hStep with
  | some lEx, some lH, some lC, hStep =>
      let LEx := inv.hLine pEx lEx hgetEx
      let LC := inv.hLine pC lC hgetC
      match hf : lEx.formula, hStep with
      | .exS X body, hStep =>
          match hsub : body.substS X eigen, hStep with
          | none, hStep =>
              absurd hStep (by simp only [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf]; split <;> simp [hsub])
          | some assumed, hStep =>
              have hCond : lH.formula = assumed ∧
                  lEx.formula.hasFreeS eigen = false ∧
                  lC.formula.hasFreeS eigen = false ∧
                  VerifiedReplay.freshAssumpsS eigen
                    (VerifiedReplay.mergeAssumps lEx.assumps (VerifiedReplay.eraseAssump pH lC.assumps)) = true ∧
                  cl = { formula := lC.formula
                       , assumps := VerifiedReplay.mergeAssumps lEx.assumps (VerifiedReplay.eraseAssump pH lC.assumps)
                       , isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf] at hStep
                split at hStep
                · rw [hsub] at hStep
                  dsimp only at hStep
                  split at hStep
                  · rename_i hc
                    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
                    simp only [Option.some.injEq] at hStep
                    exact ⟨hc.1.1.1, by rw [hf]; exact hc.1.1.2, hc.1.2, hc.2, hStep.symm⟩
                  · cases hStep
                · cases hStep
              have hS := vrFormToTC_substS hsub
              let hCov : ∀ g ∈ LEx.Γ ++ LC.Γ.filter (· != substSetForm X eigen (vrFormToTC body)),
                  ∃ p ∈ VerifiedReplay.mergeAssumps lEx.assumps (VerifiedReplay.eraseAssump pH lC.assumps),
                    vrFormToTC p.2 = g :=
                fun g hg => by
                  have hWEx := storeWit inv.hInv hgetEx
                  have hWC := storeWit_erase inv.hInv hgetC (pH := pH)
                  rcases List.mem_append.mp hg with h1 | h2
                  · exact hCover_merge_left hWEx hWC (LEx.hCover g h1)
                  · rcases List.mem_filter.mp h2 with ⟨hgm, hne⟩
                    have hne' : g ≠ vrFormToTC lH.formula := by
                      rw [hCond.1, hS.2]; exact bne_iff_ne.mp hne
                    exact hCover_merge_right hWEx hWC
                      (hCover_erase hgetH (storeWit inv.hInv hgetC) (LC.hCover g hgm) hne')
              have hExF : eigen ∉ freeSetVars (.exSet X (vrFormToTC body)) := by
                have h := (vrFormToTC_hasFreeS_false lEx.formula eigen).mp hCond.2.1
                rw [hf] at h; exact h
              hCond.2.2.2.2 ▸ {
                Γ := LEx.Γ ++ LC.Γ.filter (· != substSetForm X eigen (vrFormToTC body))
                hCover := hCov
                deriv := NatDed.openSet eigen hS.1
                  hExF
                  ((vrFormToTC_hasFreeS_false lC.formula eigen).mp hCond.2.2.1)
                  (hCover_freshS hCond.2.2.2.1 hCov)
                  (natDedCast (congrArg vrFormToTC hf) LEx.deriv)
                  LC.deriv
                hArith := ⟨isArithInd_natDedCast _ _ LEx.hArith, LC.hArith⟩
                hNoShadow := fun hns =>
                  let ⟨hA, hC, _⟩ := splitNS hns
                  ⟨noShadowSeq_of_checkStep inv hIdx (hCond.2.2.2.2 ▸ hStep) hCov hA hC,
                   noShadowDed_natDedCast _ _ (LEx.hNoShadow hA),
                   LC.hNoShadow hA⟩
              }
      | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep
      | .imp _ _, hStep | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep =>
          absurd hStep (by simp [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC, hf])
  | none, _, _, hStep | _, none, _, hStep | _, _, none, hStep =>
      absurd hStep (by simp [VerifiedReplay.checkStep, hgetEx, hgetH, hgetC])

/-- Single-step constructive compilation from `VerifiedReplay.checkStep` to `LineNatDedNS`,
    rule-for-rule identical to `NatDedToRWCompiler.checkStep_to_LineNatDed` plus `hNoShadow`. -/
def checkStep_to_LineNatDedNS
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    (inv : StoreNatDedNS store idx allNS)
    (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (step : VerifiedReplay.DedStep)
    (hArithStep : stepArithInd step = true)
    {cl : VerifiedReplay.CheckedLine}
    (hStep : VerifiedReplay.checkStep store idx step = some cl) :
    LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow step)) :=
  match step, hArithStep, hStep with
  | .hyp f, _, hStep =>
      have hcl : cl = { formula := f, assumps := [(idx, f)], isHyp := true } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      let hCov : ∀ g ∈ [vrFormToTC f], ∃ p ∈ ({ formula := f, assumps := [(idx, f)], isHyp := true } : VerifiedReplay.CheckedLine).assumps, vrFormToTC p.2 = g :=
        fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact ⟨(idx, f), List.mem_cons_self .., rfl⟩
      hcl ▸ {
        Γ := [vrFormToTC f]
        hCover := hCov
        deriv := NatDed.hyp (vrFormToTC f)
        hArith := trivial
        hNoShadow := fun hns =>
          let ⟨hA, hC, _⟩ := splitNS hns
          ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) hCov hA hC, trivial⟩
      }
  | .reflex t, _, hStep =>
      have hcl : cl = { formula := .eq t t, assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      let hCov : ∀ g ∈ ([] : List Form), ∃ p ∈ ({ formula := .eq t t, assumps := [], isHyp := false } : VerifiedReplay.CheckedLine).assumps, vrFormToTC p.2 = g :=
        fun _ hg => nomatch hg
      hcl ▸ {
        Γ := []
        hCover := hCov
        deriv := NatDed.reflex (vrTermToTC t)
        hArith := trivial
        hNoShadow := fun hns =>
          let ⟨hA, hC, _⟩ := splitNS hns
          ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) hCov hA hC, trivial⟩
      }
  | .barNatPi11 x matrix y slack U, _, hStep => stepNS_barNatPi11 inv hIdx x matrix y slack U hStep
  | .comp x matrix U, _, hStep => stepNS_comp inv hIdx x matrix U hStep
  | .addzero, _, hStep =>
      have hcl : cl = { formula := VerifiedReplay.paAddZero, assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.addzero, hArith := trivial
        hNoShadow := fun hns =>
          let ⟨hA, hC, _⟩ := splitNS hns
          ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) (fun _ hg => nomatch hg) hA hC, trivial⟩
      }
  | .addsucc, _, hStep =>
      have hcl : cl = { formula := VerifiedReplay.paAddSucc, assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.addsucc, hArith := trivial
        hNoShadow := fun hns =>
          let ⟨hA, hC, _⟩ := splitNS hns
          ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) (fun _ hg => nomatch hg) hA hC, trivial⟩
      }
  | .mulzero, _, hStep =>
      have hcl : cl = { formula := VerifiedReplay.paMulZero, assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.mulzero, hArith := trivial
        hNoShadow := fun hns =>
          let ⟨hA, hC, _⟩ := splitNS hns
          ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) (fun _ hg => nomatch hg) hA hC, trivial⟩
      }
  | .mulsucc, _, hStep =>
      have hcl : cl = { formula := VerifiedReplay.paMulSucc, assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.mulsucc, hArith := trivial
        hNoShadow := fun hns =>
          let ⟨hA, hC, _⟩ := splitNS hns
          ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) (fun _ hg => nomatch hg) hA hC, trivial⟩
      }
  | .succinj, _, hStep =>
      have hcl : cl = { formula := VerifiedReplay.paSuccInj, assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.succinj, hArith := trivial
        hNoShadow := fun hns =>
          let ⟨hA, hC, _⟩ := splitNS hns
          ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) (fun _ hg => nomatch hg) hA hC, trivial⟩
      }
  | .succnonzero, _, hStep =>
      have hcl : cl = { formula := VerifiedReplay.paSuccNonZero, assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.succnonzero, hArith := trivial
        hNoShadow := fun hns =>
          let ⟨hA, hC, _⟩ := splitNS hns
          ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) (fun _ hg => nomatch hg) hA hC, trivial⟩
      }
  | .specN p t, _, hStep => stepNS_specN inv hIdx p t hStep
  | .specS p Y, _, hStep => stepNS_specS inv hIdx p Y hStep
  | .genN p x, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          have hCond : VerifiedReplay.freshAssumpsN x lp.assumps = true ∧
              cl = { formula := .allN x lp.formula, assumps := lp.assumps, isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hget] at hStep
            split at hStep
            · rename_i hfr; simp only [Option.some.injEq] at hStep; exact ⟨hfr, hStep.symm⟩
            · cases hStep
          hCond.2 ▸ {
            Γ := L.Γ
            hCover := L.hCover
            deriv := NatDed.genNum x (hCover_freshN hCond.1 L.hCover) L.deriv
            hArith := L.hArith
            hNoShadow := fun hns =>
              let ⟨hA, hC, _⟩ := splitNS hns
              ⟨noShadowSeq_of_checkStep inv hIdx (hCond.2 ▸ hStep) L.hCover hA hC, L.hNoShadow hA⟩
          }
  | .genS p X, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          have hCond : VerifiedReplay.freshAssumpsS X lp.assumps = true ∧
              cl = { formula := .allS X lp.formula, assumps := lp.assumps, isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hget] at hStep
            split at hStep
            · rename_i hfr; simp only [Option.some.injEq] at hStep; exact ⟨hfr, hStep.symm⟩
            · cases hStep
          hCond.2 ▸ {
            Γ := L.Γ
            hCover := L.hCover
            deriv := NatDed.genSet X (hCover_freshS hCond.1 L.hCover) L.deriv
            hArith := L.hArith
            hNoShadow := fun hns =>
              let ⟨hA, hC, _⟩ := splitNS hns
              ⟨noShadowSeq_of_checkStep inv hIdx (hCond.2 ▸ hStep) L.hCover hA hC, L.hNoShadow hA⟩
          }
  | .intro pHyp pBody, _, hStep => stepNS_intro inv hIdx pHyp pBody hStep
  | .both pA pB, _, hStep => stepNS_both inv hIdx pA pB hStep
  | .left p, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          match hf : lp.formula, hStep with
          | .and a b, hStep =>
              have hcl : cl = { formula := a, assumps := lp.assumps, isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hget, hf, Option.some.injEq] at hStep; exact hStep.symm
              hcl ▸ {
                Γ := L.Γ
                hCover := L.hCover
                deriv := NatDed.left (natDedCast (congrArg vrFormToTC hf) L.deriv)
                hArith := isArithInd_natDedCast _ _ L.hArith
                hNoShadow := fun hns =>
                  let ⟨hA, hC, _⟩ := splitNS hns
                  ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) L.hCover hA hC,
                   noShadowDed_natDedCast _ _ (L.hNoShadow hA)⟩
              }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .or _ _, hStep | .imp _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf])
  | .right p, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          match hf : lp.formula, hStep with
          | .and a b, hStep =>
              have hcl : cl = { formula := b, assumps := lp.assumps, isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hget, hf, Option.some.injEq] at hStep; exact hStep.symm
              hcl ▸ {
                Γ := L.Γ
                hCover := L.hCover
                deriv := NatDed.right (natDedCast (congrArg vrFormToTC hf) L.deriv)
                hArith := isArithInd_natDedCast _ _ L.hArith
                hNoShadow := fun hns =>
                  let ⟨hA, hC, _⟩ := splitNS hns
                  ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) L.hCover hA hC,
                   noShadowDed_natDedCast _ _ (L.hNoShadow hA)⟩
              }
          | .eq _ _, hStep | .mem _ _, hStep | .not _, hStep | .or _ _, hStep | .imp _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf])
  | .apply pImp pPrem, _, hStep => stepNS_apply inv hIdx pImp pPrem hStep
  | .em f, _, hStep =>
      have hcl : cl = { formula := .or f (.not f), assumps := [], isHyp := false } := by
        simp only [VerifiedReplay.checkStep, Option.some.injEq] at hStep; exact hStep.symm
      hcl ▸ {
        Γ := [], hCover := (fun _ hg => nomatch hg), deriv := NatDed.em (vrFormToTC f), hArith := trivial
        hNoShadow := fun hns =>
          let ⟨hA, hC, _⟩ := splitNS hns
          ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) (fun _ hg => nomatch hg) hA hC, trivial⟩
      }
  | .orleft p other, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          have hcl : cl = { formula := .or lp.formula other, assumps := lp.assumps, isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hget, Option.some.injEq] at hStep; exact hStep.symm
          hcl ▸ {
            Γ := L.Γ
            hCover := L.hCover
            deriv := NatDed.orleft (vrFormToTC other) L.deriv
            hArith := L.hArith
            hNoShadow := fun hns =>
              let ⟨hA, hC, _⟩ := splitNS hns
              ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) L.hCover hA hC, L.hNoShadow hA⟩
          }
  | .orright p other, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          have hcl : cl = { formula := .or other lp.formula, assumps := lp.assumps, isHyp := false } := by
            simp only [VerifiedReplay.checkStep, hget, Option.some.injEq] at hStep; exact hStep.symm
          hcl ▸ {
            Γ := L.Γ
            hCover := L.hCover
            deriv := NatDed.orright (vrFormToTC other) L.deriv
            hArith := L.hArith
            hNoShadow := fun hns =>
              let ⟨hA, hC, _⟩ := splitNS hns
              ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) L.hCover hA hC, L.hNoShadow hA⟩
          }
  | .cases pOr pHL pRL pHR pRR, _, hStep => stepNS_cases inv hIdx pOr pHL pRL pHR pRR hStep
  | .notintro pH pPos pNeg, _, hStep => stepNS_notintro inv hIdx pH pPos pNeg hStep
  | .explode pPos pNeg f, _, hStep => stepNS_explode inv hIdx pPos pNeg f hStep
  | .sym p, _, hStep =>
      match hget : store.get p, hStep with
      | none, hStep => absurd hStep (by simp [VerifiedReplay.checkStep, hget])
      | some lp, hStep =>
          let L := inv.hLine p lp hget
          match hf : lp.formula, hStep with
          | .eq a b, hStep =>
              have hcl : cl = { formula := .eq b a, assumps := lp.assumps, isHyp := false } := by
                simp only [VerifiedReplay.checkStep, hget, hf, Option.some.injEq] at hStep; exact hStep.symm
              hcl ▸ {
                Γ := L.Γ
                hCover := L.hCover
                deriv := NatDed.sym (natDedCast (congrArg vrFormToTC hf) L.deriv)
                hArith := isArithInd_natDedCast _ _ L.hArith
                hNoShadow := fun hns =>
                  let ⟨hA, hC, _⟩ := splitNS hns
                  ⟨noShadowSeq_of_checkStep inv hIdx (hcl ▸ hStep) L.hCover hA hC,
                   noShadowDed_natDedCast _ _ (L.hNoShadow hA)⟩
              }
          | .mem _ _, hStep | .not _, hStep | .and _ _, hStep | .or _ _, hStep | .imp _ _, hStep
          | .allN _ _, hStep | .exN _ _, hStep | .allS _ _, hStep | .exS _ _, hStep =>
              absurd hStep (by simp [VerifiedReplay.checkStep, hget, hf])
  | .trans pA pB, _, hStep => stepNS_trans inv hIdx pA pB hStep
  | .cong pEq x tmpl, _, hStep => stepNS_cong inv hIdx pEq x tmpl hStep
  | .subst pEq pPrem x tmpl, _, hStep => stepNS_subst inv hIdx pEq pPrem x tmpl hStep
  | .ind pBase pStep x matrix, hArithStep, hStep => stepNS_ind inv hIdx pBase pStep x matrix hArithStep hStep
  | .witnessN pFact x matrix t, _, hStep => stepNS_witnessN inv hIdx pFact x matrix t hStep
  | .witnessS pFact X matrix Y, _, hStep => stepNS_witnessS inv hIdx pFact X matrix Y hStep
  | .openN pEx pH pC eigen, _, hStep => stepNS_openN inv hIdx pEx pH pC eigen hStep
  | .openS pEx pH pC eigen, _, hStep => stepNS_openS inv hIdx pEx pH pC eigen hStep

def storeNatDedNS_insert
    {store : VerifiedReplay.PTree VerifiedReplay.CheckedLine} {idx : Nat} {allNS : Bool}
    {step : VerifiedReplay.DedStep} {cl : VerifiedReplay.CheckedLine}
    (inv : StoreNatDedNS store idx allNS) (hIdx : idx < VerifiedReplay.PTree.maxCap)
    (hStep : VerifiedReplay.checkStep store idx step = some cl)
    (Lcl : LineNatDedNS cl (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow step))) :
    StoreNatDedNS (store.set idx cl) (idx + 1)
      (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow step)) where
  hInv := VerifiedReplay.StoreInv_insert inv.hInv hIdx hStep
  hStoreNS := fun hns i l hget => by
    rcases splitNS hns with ⟨hA, hC, _⟩
    by_cases hi : i = idx
    · rw [hi, VerifiedReplay.PTree.get_set_eq store hIdx cl] at hget
      injection hget with hEq; subst hEq; exact hC
    · rw [VerifiedReplay.PTree.get_set_ne store hIdx (Ne.symm hi) cl] at hget
      exact inv.hStoreNS hA i l hget
  hLine := fun i l hget =>
    if hi : i = idx then
      have hEq : l = cl := by
        rw [hi, VerifiedReplay.PTree.get_set_eq store hIdx cl] at hget
        exact Option.some.inj hget.symm
      hEq ▸ Lcl
    else
      have hget' : store.get i = some l := by
        rwa [VerifiedReplay.PTree.get_set_ne store hIdx (Ne.symm hi) cl] at hget
      let Lold := inv.hLine i l hget'
      { Γ := Lold.Γ
        hCover := Lold.hCover
        deriv := Lold.deriv
        hArith := Lold.hArith
        hNoShadow := fun hns => Lold.hNoShadow (splitNS hns).1 }

def storeNatDedNS_empty :
    StoreNatDedNS (.empty : VerifiedReplay.PTree VerifiedReplay.CheckedLine) 0 true where
  hInv := VerifiedReplay.StoreInv_empty
  hStoreNS := fun _ i _ hget => absurd hget (by rw [VerifiedReplay.PTree.get_empty]; simp)
  hLine := fun i _ hget => absurd hget (by rw [VerifiedReplay.PTree.get_empty]; simp)

def checkDedAux_to_LineNatDedNS
    (steps : List VerifiedReplay.DedStep)
    (store : VerifiedReplay.PTree VerifiedReplay.CheckedLine) (idx : Nat) (allNS : Bool)
    (inv : StoreNatDedNS store idx allNS)
    (hArith : steps.all stepArithInd = true)
    {cl : VerifiedReplay.CheckedLine}
    (hRun : VerifiedReplay.checkDedAux store idx steps = some cl) :
    LineNatDedNS cl (allNS && checkLinesNoShadowStrictAux store idx steps) :=
  match steps, hArith, hRun with
  | [], _, hRun => absurd hRun (by simp [VerifiedReplay.checkDedAux])
  | [s], hArith, hRun =>
      if hIdx : idx < VerifiedReplay.PTree.maxCap then
        have hStep : VerifiedReplay.checkStep store idx s = some cl := by
          simpa [VerifiedReplay.checkDedAux, hIdx] using hRun
        have hsA : stepArithInd s = true := by simpa [List.all] using hArith
        have hEqB : (allNS && (vrFormNoShadow cl.formula && stepOperandsNoShadow s)) =
            (allNS && checkLinesNoShadowStrictAux store idx [s]) := by
          simp [checkLinesNoShadowStrictAux, hIdx, hStep]
        hEqB ▸ checkStep_to_LineNatDedNS inv hIdx s hsA hStep
      else
        absurd hRun (by simp [VerifiedReplay.checkDedAux, hIdx])
  | s :: s2 :: rest, hArith, hRun =>
      if hIdx : idx < VerifiedReplay.PTree.maxCap then
        match hStep : VerifiedReplay.checkStep store idx s, hRun with
        | none, hRun =>
            absurd hRun (by simp [VerifiedReplay.checkDedAux, hIdx, hStep])
        | some cl0, hRun =>
            have hA' : stepArithInd s = true ∧ (s2 :: rest).all stepArithInd = true := by
              simpa [List.all, Bool.and_eq_true] using hArith
            have hRun' : VerifiedReplay.checkDedAux (store.set idx cl0) (idx + 1) (s2 :: rest) = some cl := by
              simpa [VerifiedReplay.checkDedAux, hIdx, hStep] using hRun
            let L0 := checkStep_to_LineNatDedNS inv hIdx s hA'.1 hStep
            let Lres := checkDedAux_to_LineNatDedNS (s2 :: rest) (store.set idx cl0) (idx + 1)
              (allNS && (vrFormNoShadow cl0.formula && stepOperandsNoShadow s))
              (storeNatDedNS_insert inv hIdx hStep L0) hA'.2 hRun'
            have hEqB := (checkLinesNoShadowStrictAux_cons_eq store idx allNS s s2 rest hIdx hStep).symm
            hEqB ▸ Lres
      else
        absurd hRun (by simp [VerifiedReplay.checkDedAux, hIdx])

/-- Internal bundle constructing the closed `TargetCalculus.NatDed` together with its
    `isArithInd` and conditional `noShadowDed` certificates in a single `O(N log N)` pass. -/
private def checkDed_to_NatDed_bundle
    (dag : VerifiedReplay.DedDAG) (f : VerifiedReplay.Formula)
    (hCheck : VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true) :
    Σ d : NatDed [] (vrFormToTC f),
      PLift (isArithInd d ∧ (checkLinesNoShadowStrict dag = true → noShadowDed d)) :=
  match hAux : VerifiedReplay.checkDedAux .empty 0 dag, hCheck with
  | none, hCheck => absurd hCheck (by simp [VerifiedReplay.checkDed, hAux])
  | some cl, hCheck =>
      have hCond : cl.assumps = [] ∧ cl.formula = f := by
        simp only [VerifiedReplay.checkDed, hAux] at hCheck
        split at hCheck
        · rename_i hemp
          simp only [Option.some.injEq] at hCheck
          cases ha : cl.assumps with
          | nil => exact ⟨rfl, hCheck⟩
          | cons _ _ => rw [ha] at hemp; cases hemp
        · cases hCheck
      let L := checkDedAux_to_LineNatDedNS dag .empty 0 true storeNatDedNS_empty hArith hAux
      have hΓnil : L.Γ = [] := by
        cases hG : L.Γ with
        | nil => rfl
        | cons g gs =>
            have ⟨p, hp, _⟩ := L.hCover g (by rw [hG]; exact List.mem_cons_self ..)
            rw [hCond.1] at hp; cases hp
      let d0 : NatDed [] (vrFormToTC f) :=
        natDedCast (congrArg vrFormToTC hCond.2) (natDedCastCtx hΓnil L.deriv)
      ⟨d0, ⟨⟨isArithInd_natDedCast _ _ (isArithInd_natDedCastCtx _ _ L.hArith),
             fun hns =>
               noShadowDed_natDedCast _ _ (noShadowDed_natDedCastCtx _ _
                 (L.hNoShadow (by simpa [checkLinesNoShadowStrict] using hns)))⟩⟩⟩

/-- **Public Transparent DAG-to-`NatDed` Conversion (`checkDed_to_NatDed_public`)**:
    Exact rule-for-rule equivalent of `NatDedToRWCompiler.checkDed_to_NatDed`, returning a
    genuine closed `TargetCalculus.NatDed [] (vrFormToTC f)`. -/
def checkDed_to_NatDed_public
    (dag : VerifiedReplay.DedDAG) (f : VerifiedReplay.Formula)
    (hCheck : VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true) :
    NatDed [] (vrFormToTC f) :=
  (checkDed_to_NatDed_bundle dag f hCheck hArith).1

theorem checkDed_to_NatDed_public_isArithInd
    (dag : VerifiedReplay.DedDAG) (f : VerifiedReplay.Formula)
    (hCheck : VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true) :
    isArithInd (checkDed_to_NatDed_public dag f hCheck hArith) :=
  (checkDed_to_NatDed_bundle dag f hCheck hArith).2.down.1

/-- **Exact Kernel Soundness Bridge (`checkLinesNoShadow_implies_noShadowDed`)**:
    Whenever the fast reflected `BTree` checker `checkLinesNoShadow dag` returns `true`, the
    `TargetCalculus.NatDed` derivation produced from `VerifiedReplay.checkDed dag = some f`
    satisfies `noShadowDed`. -/
theorem checkLinesNoShadow_implies_noShadowDed
    (dag : VerifiedReplay.DedDAG) (f : VerifiedReplay.Formula)
    (hCheck : VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true)
    (hNS : checkLinesNoShadow dag = true) :
    noShadowDed (checkDed_to_NatDed_public dag f hCheck hArith) :=
  (checkDed_to_NatDed_bundle dag f hCheck hArith).2.down.2
    (checkLinesNoShadow_implies_strict hCheck hNS)

/-! ## Section 3. One-Shot End-to-End Certified Compilation Corollary -/

/-- **One-Shot Certified Compilation (`compileCheckDed_certified_of_noShadow`)**:
    Given `VerifiedReplay.checkDed dag = some f`, `dagArithInd dag = true`, and
    `checkLinesNoShadow dag = true`, constructively compiles `dag` into a genuine typed
    `TargetCalculus.RWProof [nnf (vrFormToTC f) .pos]` satisfying BOTH:
      1. `TargetCalculus.checkDomain p` (natural-order `Π¹₁`-BI domain + no binder shadowing), AND
      2. the literal unshared ASCII length upper bound
         `rwLen p ≤ dedNodes d * localStepCap (dedMaxWidth d)`
         directly from `NatDedToRWCompiler.compileNatDedToRW_rwLen_le`. -/
def compileCheckDed_certified_of_noShadow
    (dag : VerifiedReplay.DedDAG) (f : VerifiedReplay.Formula)
    (hCheck : VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true)
    (hNS : checkLinesNoShadow dag = true) :
    { p : RWProof [nnf (vrFormToTC f) .pos] //
        checkDomain p ∧
        rwLen p ≤
          dedNodes (checkDed_to_NatDed_public dag f hCheck hArith) *
          localStepCap (dedMaxWidth (checkDed_to_NatDed_public dag f hCheck hArith)) } :=
  let d := checkDed_to_NatDed_public dag f hCheck hArith
  let hA := checkDed_to_NatDed_public_isArithInd dag f hCheck hArith
  ⟨compileNatDedToRW_closed d hA,
   compileNatDedToRW_preserves_domain d hA
     (checkLinesNoShadow_implies_noShadowDed dag f hCheck hArith hNS),
   compileNatDedToRW_rwLen_le d hA⟩

/-- Standard-model soundness corollary for every `compileCheckDed_certified_of_noShadow` proof. -/
theorem compileCheckDed_certified_sound
    (dag : VerifiedReplay.DedDAG) (f : VerifiedReplay.Formula)
    (hCheck : VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true)
    (hNS : checkLinesNoShadow dag = true) :
    ∀ env : Env, holds env (vrFormToTC f) :=
  rwProof_sound (compileCheckDed_certified_of_noShadow dag f hCheck hArith hNS).1

/-! ## Section 4. Pure-Kernel Positive & Negative Certifications (ZERO `native_decide`) -/

section RealShardCertifications

open ProtocolC.LiveShardChecks
open ProtocolC.RealShardReplay

/-! ### 4A. Positive Certifications on Real Unshadowed Shards (`by rfl` + `compileCheckDed_certified_of_noShadow`) -/

/-- `Prop`-valued wrapper around `noShadowDed` (an `inductive`/`structure`, never unfolded by
    `whnf`/`isDefEq`), preventing kernel elaboration from expanding large shared DAG conversions
    into exponential trees when instantiating `noShadowDed` on concrete shards.
    Projecting `.hNoShadow` recovers literal `noShadowDed d` in `O(1)` time. -/
structure HoldsNoShadowDed {Γ : List Form} {f : Form} (d : NatDed Γ f) : Prop where
  hNoShadow : noShadowDed d

theorem checkLinesNoShadow_implies_HoldsNoShadowDed
    (dag : VerifiedReplay.DedDAG) (f : VerifiedReplay.Formula)
    (hCheck : VerifiedReplay.checkDed dag = some f)
    (hArith : dagArithInd dag = true)
    (hNS : checkLinesNoShadow dag = true) :
    HoldsNoShadowDed (checkDed_to_NatDed_public dag f hCheck hArith) :=
  ⟨checkLinesNoShadow_implies_noShadowDed dag f hCheck hArith hNS⟩

theorem arith_comm_assoc_dagArithInd : dagArithInd arith_comm_assoc_cert = true := rfl
theorem arith_comm_assoc_noShadow_check : checkLinesNoShadow arith_comm_assoc_cert = true := rfl

theorem arith_comm_assoc_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public arith_comm_assoc_cert arith_comm_assoc_target
      arith_comm_assoc_kernel_check arith_comm_assoc_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed arith_comm_assoc_cert arith_comm_assoc_target
    arith_comm_assoc_kernel_check arith_comm_assoc_dagArithInd arith_comm_assoc_noShadow_check

def arith_comm_assoc_certified_rwProof :=
  compileCheckDed_certified_of_noShadow arith_comm_assoc_cert arith_comm_assoc_target
    arith_comm_assoc_kernel_check arith_comm_assoc_dagArithInd arith_comm_assoc_noShadow_check

set_option maxRecDepth 8192 in
theorem p10_1_dagArithInd : dagArithInd p10_1_cert = true := rfl
set_option maxRecDepth 8192 in
theorem p10_1_noShadow_check : checkLinesNoShadow p10_1_cert = true := rfl

theorem p10_1_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public p10_1_cert p10_1_target
      p10_1_kernel_check p10_1_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed p10_1_cert p10_1_target
    p10_1_kernel_check p10_1_dagArithInd p10_1_noShadow_check

def p10_1_certified_rwProof :=
  compileCheckDed_certified_of_noShadow p10_1_cert p10_1_target
    p10_1_kernel_check p10_1_dagArithInd p10_1_noShadow_check

def p10_1_downstream_implication : VerifiedReplay.Formula :=
  .imp arith_comm_assoc_target (.imp p10_1_target p10_1_downstream_target)

theorem p10_1_downstream_check :
    VerifiedReplay.checkDed p10_1_downstream_cut_ded = some p10_1_downstream_implication := rfl
theorem p10_1_downstream_dagArithInd : dagArithInd p10_1_downstream_cut_ded = true := rfl
theorem p10_1_downstream_noShadow_check : checkLinesNoShadow p10_1_downstream_cut_ded = true := rfl

def p10_1_downstream_certified_rwProof :=
  compileCheckDed_certified_of_noShadow p10_1_downstream_cut_ded
    p10_1_downstream_implication
    p10_1_downstream_check p10_1_downstream_dagArithInd p10_1_downstream_noShadow_check

theorem m1d_pow2_dagArithInd : dagArithInd m1d_pow2_total_unique_cert = true := rfl
set_option maxRecDepth 4096 in
theorem m1d_pow2_noShadow_check : checkLinesNoShadow m1d_pow2_total_unique_cert = true := rfl

theorem m1d_pow2_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public m1d_pow2_total_unique_cert m1d_pow2_total_unique_target
      m1d_pow2_total_unique_kernel_check m1d_pow2_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed m1d_pow2_total_unique_cert m1d_pow2_total_unique_target
    m1d_pow2_total_unique_kernel_check m1d_pow2_dagArithInd m1d_pow2_noShadow_check

def m1d_pow2_certified_rwProof :=
  compileCheckDed_certified_of_noShadow m1d_pow2_total_unique_cert m1d_pow2_total_unique_target
    m1d_pow2_total_unique_kernel_check m1d_pow2_dagArithInd m1d_pow2_noShadow_check

def f1_99_root_dag : VerifiedReplay.DedDAG := mkF1NodeDed [101, 102] 103
def f1_99_root_implication : VerifiedReplay.Formula :=
  .imp (f1Formula 101) (.imp (f1Formula 102) f1_99_root_formula)

theorem f1_99_root_check : VerifiedReplay.checkDed f1_99_root_dag = some f1_99_root_implication := rfl
theorem f1_99_root_dagArithInd : dagArithInd f1_99_root_dag = true := rfl
theorem f1_99_root_noShadow_check : checkLinesNoShadow f1_99_root_dag = true := rfl

theorem f1_99_root_noShadowDed :
    HoldsNoShadowDed (checkDed_to_NatDed_public f1_99_root_dag f1_99_root_implication
      f1_99_root_check f1_99_root_dagArithInd) :=
  checkLinesNoShadow_implies_HoldsNoShadowDed f1_99_root_dag f1_99_root_implication
    f1_99_root_check f1_99_root_dagArithInd f1_99_root_noShadow_check

def f1_99_root_certified_rwProof :=
  compileCheckDed_certified_of_noShadow f1_99_root_dag f1_99_root_implication
    f1_99_root_check f1_99_root_dagArithInd f1_99_root_noShadow_check

/-! ### 4B. Negative Tests Confirming Rejection of Shadowed Proof DAGs (`by rfl`) -/

set_option maxRecDepth 8192 in
/-- Real shadowed repository shard (`P3-1c`, nested `v52` binder reuse): valid under `checkDed`,
    strictly REJECTED (`false`) by `checkLinesNoShadow`. -/
theorem neg_p3_1c_shadowed_v52_rejected :
    checkLinesNoShadow p3_1c_finite_grid_pigeonhole_cert = false := rfl

/-- Synthetic shadowed `v52` `genN` DAG: `genN` wraps `.allN 52` around a formula that ALREADY
    binds `v52`, introducing shadowing dynamically on line 2. -/
def shadowed_v52_genN_dag : VerifiedReplay.DedDAG :=
  [ .reflex (.var 52)
  , .genN 0 52
  , .genN 1 52
  ]

theorem neg_shadowed_v52_genN_valid_checkDed :
    VerifiedReplay.checkDed shadowed_v52_genN_dag =
      some (.allN 52 (.allN 52 (.eq (.var 52) (.var 52)))) := rfl

theorem neg_shadowed_v52_genN_rejected :
    checkLinesNoShadow shadowed_v52_genN_dag = false := rfl

/-- Synthetic shadowed `v906` `subst`-template DAG: `subst` carries a shadowed template
    `∀ v906, ∀ v906, v0 = v0` whose `x = 0` is replaced (`0 = 0`). Rejected immediately by
    `checkLinesNoShadow` via `stepOperandsNoShadow` & line formula check. -/
def shadowed_v906_subst_tmpl : VerifiedReplay.Formula :=
  .allN 906 (.allN 906 (.eq (.var 0) (.var 0)))

def shadowed_v906_subst_dag : VerifiedReplay.DedDAG :=
  [ .reflex .zero
  , .genN 0 906
  , .genN 1 906
  , .subst 0 2 0 shadowed_v906_subst_tmpl
  ]

theorem neg_shadowed_v906_subst_valid_checkDed :
    VerifiedReplay.checkDed shadowed_v906_subst_dag =
      some (.allN 906 (.allN 906 (.eq .zero .zero))) := rfl

theorem neg_shadowed_v906_subst_rejected :
    checkLinesNoShadow shadowed_v906_subst_dag = false := rfl

/-- Pure rule-operand shadowing test (even when line formulas BEFORE `subst` are clean):
    here `subst` replaces `x = 0` inside a shadowed `v906` operand `∀ v906, ∀ v906, v0 = v0`
    from a clean equality `0 = 0` and hypothesis, caught by `stepOperandsNoShadow`. -/
theorem neg_shadowed_v906_operand_false :
    stepOperandsNoShadow (.subst 0 0 0 shadowed_v906_subst_tmpl) = false := rfl

/-- Synthetic shadowed set-variable (`V5`) binder reuse DAG: valid under `checkDed`,
    strictly REJECTED (`false`) by `checkLinesNoShadow`. -/
def shadowed_set_V5_dag : VerifiedReplay.DedDAG :=
  [ .reflex .zero
  , .genS 0 5
  , .genS 1 5
  ]

theorem neg_shadowed_set_V5_valid_checkDed :
    VerifiedReplay.checkDed shadowed_set_V5_dag =
      some (.allS 5 (.allS 5 (.eq .zero .zero))) := rfl

theorem neg_shadowed_set_V5_rejected :
    checkLinesNoShadow shadowed_set_V5_dag = false := rfl

end RealShardCertifications

end ProtocolC.CheckDedNoShadowBridge

-- Pure-kernel axiom audit: MUST be ⊆ {propext, Classical.choice, Quot.sound}
-- (ZERO sorryAx, ZERO Lean.ofReduceBool, ZERO Lean.trustCompiler!)
#print axioms ProtocolC.CheckDedNoShadowBridge.vrFormNoShadow_eq_noShadowingNNF
#print axioms ProtocolC.CheckDedNoShadowBridge.checkLinesNoShadow_concl_noShadow
#print axioms ProtocolC.CheckDedNoShadowBridge.checkLinesNoShadow_concl_alphaNorm_noop
#print axioms ProtocolC.CheckDedNoShadowBridge.checkDed_to_NatDed_public
#print axioms ProtocolC.CheckDedNoShadowBridge.checkLinesNoShadow_implies_noShadowDed
#print axioms ProtocolC.CheckDedNoShadowBridge.compileCheckDed_certified_of_noShadow
#print axioms ProtocolC.CheckDedNoShadowBridge.compileCheckDed_certified_sound
#print axioms ProtocolC.CheckDedNoShadowBridge.arith_comm_assoc_noShadowDed
#print axioms ProtocolC.CheckDedNoShadowBridge.arith_comm_assoc_certified_rwProof
#print axioms ProtocolC.CheckDedNoShadowBridge.p10_1_noShadowDed
#print axioms ProtocolC.CheckDedNoShadowBridge.p10_1_certified_rwProof
#print axioms ProtocolC.CheckDedNoShadowBridge.m1d_pow2_noShadowDed
#print axioms ProtocolC.CheckDedNoShadowBridge.m1d_pow2_certified_rwProof
#print axioms ProtocolC.CheckDedNoShadowBridge.f1_99_root_noShadowDed
#print axioms ProtocolC.CheckDedNoShadowBridge.f1_99_root_certified_rwProof
#print axioms ProtocolC.CheckDedNoShadowBridge.neg_p3_1c_shadowed_v52_rejected
#print axioms ProtocolC.CheckDedNoShadowBridge.neg_shadowed_v52_genN_rejected
#print axioms ProtocolC.CheckDedNoShadowBridge.neg_shadowed_v906_subst_rejected
#print axioms ProtocolC.CheckDedNoShadowBridge.neg_shadowed_set_V5_rejected
