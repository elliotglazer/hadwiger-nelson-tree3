/-
  Protocol C — Agent `CP-D4-E11-BUDGET-RW`: Literal `checkDomain`-Certified
  `TargetCalculus.RWProof`s for E11 Three-Cover, Coarse-to-Fine `L^2` Replication,
  D4 Half-Radius & Quarter-Out, Mismatch Margins, and 5-Term Cauchy-Schwarz
  ================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.PASemiringLawsRW` ONLY — zero external library
  dependencies, zero placeholders, zero unchecked reflection, zero custom axioms;
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Builds actual, literal `checkDomain`-certified `TargetCalculus.RWProof`s (`CertRW`,
  ZERO proxy cost, `noShadowingNNF [] [] = true`) using a shared-context commutative
  semiring + PA order engine (cutting the universal semiring laws ONCE at the top!):

  1. **E11 Three-Cover Budget & Coarse-to-Fine `L^2` Replication:**
     - `certE11ThreeCoverSum`: `349 + 350 + 32 = 731`
     - `certE11ThreeCoverLtHalf`: `2 * 731 < 2048` (`∃ w, 2 * 731 + S(w) = 2048`)
     - `certCoarseToFineGeneral`: `∀ den num L T s, den * s ≤ num * (T * T) → den * ((L * L) * s) ≤ num * ((L * T) * (L * T))`
     - `certE11CoarseToFine350`: `∀ L T s, 2048 * s ≤ 350 * (T * T) → 2048 * ((L * L) * s) ≤ 350 * ((L * T) * (L * T))`

  2. **D4 Half-Radius & Quarter-Out Subtraction-Free Universal Arithmetic:**
     - `certD4HalfRadius9K4M`: `∀ miss k m, miss + (k + k) = m → m ≤ 9 * miss → 9 * k ≤ 4 * m`
     - `certD4HalfRadius12K5M`: `∀ miss k m, miss + (k + k) = m → m ≤ 6 * miss → 12 * k ≤ 5 * m`
     - `certD4QuarterOut18P13N`: `∀ k n p, 9 * k ≤ 4 * n → p + p ≤ n + k → 18 * p ≤ 13 * n`
     - `certD4QuarterOut24P17N`: `∀ k n p, 12 * k ≤ 5 * n → p + p ≤ n + k → 24 * p ≤ 17 * n`

  3. **D4 Universal Mismatch Margins & 5-Term Cauchy-Schwarz (`∑ A_i ≥ 1/5`):**
     - `certD4Mismatch6x13Lt256`: `6 * 13 < 256` (`13/256 < 1/6`)
     - `certD4Mismatch7x15Lt148`: `7 * 15 < 148`
     - `certD4Mismatch148Lt350`: `148 < 350`
     - `certD4CauchySchwarz5`: `∀ a b c d e, (a + b + c + d + e)^2 ≤ 5 * (a^2 + b^2 + c^2 + d^2 + e^2)`

  4. **Conjoined Portfolio Certificate (`certD4AndE11BudgetsFull`):**
     - Single shared-context `CertRW [d4AndE11BudgetsFullForm]` with `checkDomain = true`,
       `noShadowingNNF [] [] = true`, proved explicit `rwLen` bound, semantic soundness,
       and `certD4AndE11BudgetsFull_extract_nat` extracting all 12 standard `Nat` theorems!
-/
import ProtocolC.PASemiringLawsRW

namespace ProtocolC.D4AndE11BudgetInequalitiesRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW

/-- Universally quantify a list of numeric variables around an `NNFForm`. -/
def wrapAllVars : List Nat → NNFForm → NNFForm
  | [], φ => φ
  | v :: vs, φ => .all v (wrapAllVars vs φ)

/-- Existential numeric introduction preserving `checkDomain`. -/
def certExNumIntro {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hfree : freeForTermNNF x t body = true)
    (hns : noShadowingNNF [] [] (.ex x body) = true) (hside : noShadowSeq side)
    (p : CertRW (substNNF x t body :: side)) : CertRW (.ex x body :: side) :=
  ⟨.exNum side x body t hfree p.1, by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of hns hside, p.2⟩⟩

private theorem noShadowingNNF_mono_subset (bn1 bn2 bs1 bs2 : List Nat) (φ : NNFForm)
    (hn : ∀ v ∈ bn1, v ∈ bn2) (hs : ∀ V ∈ bs1, V ∈ bs2)
    (h : noShadowingNNF bn2 bs2 φ = true) : noShadowingNNF bn1 bs1 φ = true :=
  noShadowingNNF_mono hn hs h

/-! ## Part 1: Compact Binary Terms (`binTerm`) & Peano Order Formulas (`leFormW`, `ltFormW`) -/

/-- Fuel-bounded structural binary Horner numeral term (`O(log n)` width, reduces by `rfl`!). -/
def binTermAux : Nat → Nat → Term
  | 0, _ => .zero
  | _ + 1, 0 => .zero
  | _ + 1, 1 => .succ .zero
  | fuel + 1, n + 2 =>
    if (n + 2) % 2 == 0 then .mul (.succ (.succ .zero)) (binTermAux fuel ((n + 2) / 2))
    else .succ (.mul (.succ (.succ .zero)) (binTermAux fuel ((n + 2) / 2)))

/-- Compact binary Horner numeral term (`O(log n)` depth, structural so `binTerm k` reduces by `rfl`!). -/
def binTerm (n : Nat) : Term := binTermAux (n + 1) n

private theorem binTermAux_indep : ∀ (fuel1 fuel2 n : Nat), n < fuel1 → n < fuel2 →
    binTermAux fuel1 n = binTermAux fuel2 n
  | 0, _, _, h1, _ => False.elim (by omega)
  | _, 0, _, _, h2 => False.elim (by omega)
  | _ + 1, _ + 1, 0, _, _ => rfl
  | _ + 1, _ + 1, 1, _, _ => rfl
  | f1 + 1, f2 + 1, n + 2, h1, h2 => by
    simp only [binTermAux]
    have hd1 : (n + 2) / 2 < f1 := by omega
    have hd2 : (n + 2) / 2 < f2 := by omega
    split <;> rw [binTermAux_indep f1 f2 ((n + 2) / 2) hd1 hd2]

theorem binTerm_step (n : Nat) :
    binTerm (n + 2) =
      if (n + 2) % 2 == 0 then .mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))
      else .succ (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2))) := by
  unfold binTerm
  simp only [binTermAux]
  have heq : binTermAux (n + 2) ((n + 2) / 2) = binTermAux ((n + 2) / 2 + 1) ((n + 2) / 2) :=
    binTermAux_indep (n + 2) ((n + 2) / 2 + 1) ((n + 2) / 2) (by omega) (by omega)
  split <;> rw [heq]

/-- `binTerm n` is closed (`termVars = []`) for EVERY `n`. -/
theorem termVars_binTerm (n : Nat) : termVars (binTerm n) = [] := by
  have aux : ∀ fuel m, termVars (binTermAux fuel m) = [] := by
    intro fuel
    induction fuel with
    | zero => intro m; rfl
    | succ f ih =>
      intro m
      match m with
      | 0 => rfl
      | 1 => rfl
      | k + 2 =>
        simp only [binTermAux]
        split <;> simp [termVars, ih]
  exact aux (n + 1) n

theorem maxVarTerm_binTerm (n : Nat) : maxVarTerm (binTerm n) = 0 := by
  have aux : ∀ fuel m, maxVarTerm (binTermAux fuel m) = 0 := by
    intro fuel
    induction fuel with
    | zero => intro m; rfl
    | succ f ih =>
      intro m
      match m with
      | 0 => rfl
      | 1 => rfl
      | k + 2 =>
        simp only [binTermAux]
        split <;> simp [maxVarTerm, ih]
  exact aux (n + 1) n

theorem evalTerm_binTerm (ρ : Nat → Nat) (n : Nat) : evalTerm ρ (binTerm n) = n := by
  have aux : ∀ fuel m, m < fuel → evalTerm ρ (binTermAux fuel m) = m := by
    intro fuel
    induction fuel with
    | zero => intro m h; omega
    | succ f ih =>
      intro m hm
      match m with
      | 0 => rfl
      | 1 => rfl
      | k + 2 =>
        simp only [binTermAux]
        have hq := ih ((k + 2) / 2) (by omega)
        by_cases hev : (k + 2) % 2 = 0
        · simp only [hev, beq_self_eq_true, ↓reduceIte, evalTerm, hq]; omega
        · have hne : ((k + 2) % 2 == 0) = false := beq_false_of_ne hev
          simp only [hne, Bool.false_eq_true, ↓reduceIte, evalTerm, hq]; omega
  exact aux (n + 1) n (Nat.lt_succ_self n)

/-- Standard Peano `a ≤ b` formula with witness binder `w`: `∃ w, a + w = b`. -/
abbrev leFormW (w : Nat) (a b : Term) : NNFForm :=
  .ex w (.eq (.add a (.var w)) b)

/-- De Morgan dual of `leFormW w a b`: `∀ w, a + w ≠ b`. -/
abbrev notLeFormW (w : Nat) (a b : Term) : NNFForm :=
  .all w (.neq (.add a (.var w)) b)

/-- Standard Peano `a < b` formula with witness binder `w`: `∃ w, a + S(w) = b`. -/
abbrev ltFormW (w : Nat) (a b : Term) : NNFForm :=
  .ex w (.eq (.add a (.succ (.var w))) b)

/-- De Morgan dual of `ltFormW w a b`: `∀ w, a + S(w) ≠ b`. -/
abbrev notLtFormW (w : Nat) (a b : Term) : NNFForm :=
  .all w (.neq (.add a (.succ (.var w))) b)

theorem dualNNF_leFormW (w : Nat) (a b : Term) :
    dualNNF (leFormW w a b) = notLeFormW w a b := rfl

theorem dualNNF_ltFormW (w : Nat) (a b : Term) :
    dualNNF (ltFormW w a b) = notLtFormW w a b := rfl

/-! ## Part 2: Shared High-Binder Semiring Context (`ringCtx`, binders `20, 21, 22`)

By renaming the universal PA semiring laws to high binder IDs `20, 21, 22` and placing their
duals into a single shared sequent context `ringCtx`, every semiring instantiation on terms
with `maxVarTerm < 20` costs only 2–3 `.exNum` steps (~250 chars) instead of re-embedding the
full inductive proofs (`30k–110k` chars each)! -/

abbrev addComm20Form : NNFForm :=
  .all 20 (.all 21 (.eq (.add (.var 20) (.var 21)) (.add (.var 21) (.var 20))))

abbrev addAssoc20Form : NNFForm :=
  .all 20 (.all 21 (.all 22 (.eq (.add (.add (.var 20) (.var 21)) (.var 22))
                                 (.add (.var 20) (.add (.var 21) (.var 22))))))

abbrev mulComm20Form : NNFForm :=
  .all 20 (.all 21 (.eq (.mul (.var 20) (.var 21)) (.mul (.var 21) (.var 20))))

abbrev mulAssoc20Form : NNFForm :=
  .all 20 (.all 21 (.all 22 (.eq (.mul (.mul (.var 20) (.var 21)) (.var 22))
                                 (.mul (.var 20) (.mul (.var 21) (.var 22))))))

abbrev mulLDist20Form : NNFForm :=
  .all 20 (.all 21 (.all 22 (.eq (.mul (.var 20) (.add (.var 21) (.var 22)))
                                 (.add (.mul (.var 20) (.var 21)) (.mul (.var 20) (.var 22))))))

abbrev mulSuccL20Form : NNFForm :=
  .all 20 (.all 21 (.eq (.mul (.succ (.var 20)) (.var 21))
                        (.add (.mul (.var 20) (.var 21)) (.var 21))))

abbrev addSuccL20Form : NNFForm :=
  .all 20 (.all 21 (.eq (.add (.succ (.var 20)) (.var 21)) (.succ (.add (.var 20) (.var 21)))))

abbrev addZeroL20Form : NNFForm :=
  .all 20 (.eq (.add .zero (.var 20)) (.var 20))

abbrev mulZeroL20Form : NNFForm :=
  .all 20 (.eq (.mul .zero (.var 20)) .zero)

abbrev mulOneL20Form : NNFForm :=
  .all 20 (.eq (.mul (.succ .zero) (.var 20)) (.var 20))

abbrev addCancelL20Form : NNFForm :=
  .all 20 (.all 21 (.all 22 (.or (.neq (.add (.var 22) (.var 20)) (.add (.var 22) (.var 21)))
                                 (.eq (.var 20) (.var 21)))))

/-- Certified renaming of `certAddComm`..`certAddCancelLeft` to binders `20, 21, 22`. -/
def certAddComm20 : CertRW [addComm20Form] :=
  certAllNumIntro 20 rfl (certAllNumIntro 21 rfl (certAddCommAt (.var 20) (.var 21)))

def certAddAssoc20 : CertRW [addAssoc20Form] :=
  certAllNumIntro 20 rfl (certAllNumIntro 21 rfl (certAllNumIntro 22 rfl
    (certAddAssocAt (.var 20) (.var 21) (.var 22))))

def certMulComm20 : CertRW [mulComm20Form] :=
  certAllNumIntro 20 rfl (certAllNumIntro 21 rfl (certMulCommAt (.var 20) (.var 21)))

def certMulAssoc20 : CertRW [mulAssoc20Form] :=
  certAllNumIntro 20 rfl (certAllNumIntro 21 rfl (certAllNumIntro 22 rfl
    (certCast (by simp [substTerm])
      (certInst012Eq certMulAssoc (.var 20) (.var 21) (.var 22)
        (by simp [termVars]) (by simp [termVars]) (by simp [termVars])))))

def certMulLDist20 : CertRW [mulLDist20Form] :=
  certAllNumIntro 20 rfl (certAllNumIntro 21 rfl (certAllNumIntro 22 rfl
    (certMulLeftDistribAt (.var 20) (.var 21) (.var 22))))

def certMulSuccL20 : CertRW [mulSuccL20Form] :=
  certAllNumIntro 20 rfl (certAllNumIntro 21 rfl (certMulSuccLeftAt (.var 20) (.var 21)))

def certAddSuccL20 : CertRW [addSuccL20Form] :=
  certAllNumIntro 20 rfl (certAllNumIntro 21 rfl
    (certCast (by simp [substTerm])
      (certInst01Eq certAddSuccLeft (.var 20) (.var 21) (by simp [termVars]))))

def certAddZeroL20 : CertRW [addZeroL20Form] :=
  certAllNumIntro 20 rfl
    (certCast (by simp [substNNF, substTerm])
      (certAllNumInstWithTaut (.var 20) rfl rfl
        (certCast (by simp [substNNF, substTerm])
          (certLitTaut (.eq (.add .zero (.var 20)) (.var 20)) rfl)) certAddZeroLeft))

def certMulZeroL20 : CertRW [mulZeroL20Form] :=
  certAllNumIntro 20 rfl
    (certCast (by simp [substNNF, substTerm])
      (certAllNumInstWithTaut (.var 20) rfl rfl
        (certCast (by simp [substNNF, substTerm])
          (certLitTaut (.eq (.mul .zero (.var 20)) .zero) rfl)) certMulZeroLeft))

def certMulOneL20 : CertRW [mulOneL20Form] :=
  certAllNumIntro 20 rfl
    (certCast (by simp [substNNF, substTerm])
      (certAllNumInstWithTaut (.var 20) rfl rfl
        (certCast (by simp [substNNF, substTerm])
          (certLitTaut (.eq (.mul (.succ .zero) (.var 20)) (.var 20)) rfl)) certMulOneLeft))

def certAddCancelL20 : CertRW [addCancelL20Form] :=
  let body1 : NNFForm := .all 1 (.all 2 (.or (.neq (.add (.var 2) (.var 20)) (.add (.var 2) (.var 1)))
                                              (.eq (.var 20) (.var 1))))
  let p1 : CertRW [body1] :=
    certCast (by simp [body1, substNNF, substTerm])
      (certAllNumInstWithTaut (.var 20) rfl (by decide)
        (certCast (by simp [substNNF, substTerm])
          (certTautAll2OrLitS 1 2 rfl
            (.neq (.add (.var 2) (.var 20)) (.add (.var 2) (.var 1))) (.eq (.var 20) (.var 1)) rfl rfl))
        certAddCancelLeft)
  let body2 : NNFForm := .all 2 (.or (.neq (.add (.var 2) (.var 20)) (.add (.var 2) (.var 21)))
                                     (.eq (.var 20) (.var 21)))
  let p2 : CertRW [body2] :=
    certCast (by simp [body2, substNNF, substTerm])
      (certAllNumInstWithTaut (.var 21) (by decide) (by decide)
        (certCast (by simp [substNNF, substTerm])
          (certTautAllOrLitS 2
            (.neq (.add (.var 2) (.var 20)) (.add (.var 2) (.var 21))) (.eq (.var 20) (.var 21)) rfl rfl))
        p1)
  let p3 : CertRW [.or (.neq (.add (.var 22) (.var 20)) (.add (.var 22) (.var 21)))
                       (.eq (.var 20) (.var 21))] :=
    certCast (by simp [substNNF, substTerm])
      (certAllNumInstWithTaut (.var 22) (by decide) (by decide)
        (certCast (by simp [substNNF, substTerm])
          (certTautOrLit (.neq (.add (.var 22) (.var 20)) (.add (.var 22) (.var 21)))
            (.eq (.var 20) (.var 21)) rfl rfl)) p2)
  certAllNumIntro 20 rfl (certAllNumIntro 21 rfl (certAllNumIntro 22 rfl p3))

/-- The 11-law shared commutative semiring & cancellation context (all closed sentences). -/
def ringLaws : List NNFForm :=
  [addComm20Form, addAssoc20Form, mulComm20Form, mulAssoc20Form, mulLDist20Form,
   mulSuccL20Form, addSuccL20Form, addZeroL20Form, mulZeroL20Form, mulOneL20Form,
   addCancelL20Form]

/-- Shared dual-law sequent context `ringCtx := ringLaws.map dualNNF`. -/
def ringCtx : List NNFForm :=
  ringLaws.map dualNNF

theorem noShadowSeq_ringCtx : noShadowSeq ringCtx := fun f hf => by
  simp only [ringCtx, ringLaws, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ringCtx_freeVars_nil : ∀ q ∈ ringCtx, ∀ v, v ∉ freeVarsNNF q := by
  intro q hq v
  simp only [ringCtx, ringLaws, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [dualNNF, freeVarsNNF, termVars]

theorem ringCtx_freeSetVars_nil : ∀ q ∈ ringCtx, 0 ∉ freeSetVarsNNF q := by
  intro q hq
  simp only [ringCtx, ringLaws, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [dualNNF, freeSetVarsNNF]

private def cutRingLaw (L : NNFForm) (hL : noShadowingNNF [] [] L = true)
    (pL : CertRW [L]) (rest : List NNFForm) (hrest : noShadowSeq rest)
    (q : CertRW (dualNNF L :: rest)) : CertRW rest :=
  let pLW : CertRW (L :: rest) :=
    certWk (fun f hf => by simp at hf; subst hf; exact List.mem_cons_self)
      (noShadowSeq_cons_of hL hrest) pL
  certCut L hrest pLW q

/-- Cut ALL 11 universal semiring laws ONCE to discharge `ringCtx` from `CertRW (φ :: ringCtx)`. -/
def certDischargeRingCtx {φ : NNFForm} (hφ : noShadowingNNF [] [] φ = true)
    (p : CertRW (φ :: ringCtx)) : CertRW [φ] :=
  let s10 := [φ]
  let s9  := dualNNF addCancelL20Form :: s10
  let s8  := dualNNF mulOneL20Form :: s9
  let s7  := dualNNF mulZeroL20Form :: s8
  let s6  := dualNNF addZeroL20Form :: s7
  let s5  := dualNNF addSuccL20Form :: s6
  let s4  := dualNNF mulSuccL20Form :: s5
  let s3  := dualNNF mulLDist20Form :: s4
  let s2  := dualNNF mulAssoc20Form :: s3
  let s1  := dualNNF mulComm20Form :: s2
  let s0  := dualNNF addAssoc20Form :: s1
  have hs10 : noShadowSeq s10 := noShadowSeq_singleton hφ
  have hs9  : noShadowSeq s9  := noShadowSeq_cons_of rfl hs10
  have hs8  : noShadowSeq s8  := noShadowSeq_cons_of rfl hs9
  have hs7  : noShadowSeq s7  := noShadowSeq_cons_of rfl hs8
  have hs6  : noShadowSeq s6  := noShadowSeq_cons_of rfl hs7
  have hs5  : noShadowSeq s5  := noShadowSeq_cons_of rfl hs6
  have hs4  : noShadowSeq s4  := noShadowSeq_cons_of rfl hs5
  have hs3  : noShadowSeq s3  := noShadowSeq_cons_of rfl hs4
  have hs2  : noShadowSeq s2  := noShadowSeq_cons_of rfl hs3
  have hs1  : noShadowSeq s1  := noShadowSeq_cons_of rfl hs2
  have hs0  : noShadowSeq s0  := noShadowSeq_cons_of rfl hs1
  let pRot : CertRW (dualNNF addComm20Form :: s0) :=
    certWk (fun f hf => by
      simp only [ringCtx, ringLaws, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10])
      (noShadowSeq_cons_of rfl hs0) p
  let q0 := cutRingLaw addComm20Form rfl certAddComm20 s0 hs0 pRot
  let q1 := cutRingLaw addAssoc20Form rfl certAddAssoc20 s1 hs1 q0
  let q2 := cutRingLaw mulComm20Form rfl certMulComm20 s2 hs2 q1
  let q3 := cutRingLaw mulAssoc20Form rfl certMulAssoc20 s3 hs3 q2
  let q4 := cutRingLaw mulLDist20Form rfl certMulLDist20 s4 hs4 q3
  let q5 := cutRingLaw mulSuccL20Form rfl certMulSuccL20 s5 hs5 q4
  let q6 := cutRingLaw addSuccL20Form rfl certAddSuccL20 s6 hs6 q5
  let q7 := cutRingLaw addZeroL20Form rfl certAddZeroL20 s7 hs7 q6
  let q8 := cutRingLaw mulZeroL20Form rfl certMulZeroL20 s8 hs8 q7
  let q9 := cutRingLaw mulOneL20Form rfl certMulOneL20 s9 hs9 q8
  cutRingLaw addCancelL20Form rfl certAddCancelL20 s10 hs10 q9

private theorem foldl_add_shift : ∀ (ws : List Nat) (acc : Nat),
    ws.foldl (· + ·) acc = acc + ws.foldl (· + ·) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift xs (acc + x), foldl_add_shift xs x]
    omega

private theorem seqWidth_cons_le (a : NNFForm) (s : List NNFForm) :
    seqWidth (a :: s) ≤ nnfLen a + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift]
  omega

private theorem lt_of_le_add_lt {a c b d e : Nat}
    (h1 : a ≤ c + b) (h2 : b < d) (h3 : c + d ≤ e) : a < e := by omega

private theorem lt_of_eq_add_lt {a c b d e : Nat}
    (h1 : a = c + b) (h2 : b < d) (h3 : c + d ≤ e) : a < e := by omega

private theorem lt_of_eq_add2_lt {a c b t db dt e : Nat}
    (h1 : a = c + b + t) (h2 : b < db) (h3 : t ≤ dt) (h4 : c + db + dt ≤ e) : a < e := by omega

private theorem certAddComm20_rwLen_lt : rwLen certAddComm20.1 < 2 ^ 19 := by
  unfold certAddComm20
  refine lt_of_eq_add_lt (d := 2 ^ 19 - 500) (certAllNumIntro_rwLen 20 rfl _) ?_ (by decide)
  refine lt_of_eq_add_lt (d := 2 ^ 19 - 1000) (certAllNumIntro_rwLen 21 rfl _) ?_ (by decide)
  exact lt_of_le_add_lt (certAddCommAt_rwLen_le (.var 20) (.var 21)) certAddComm_rwLen_lt (by decide)

private theorem certAddAssoc20_rwLen_lt : rwLen certAddAssoc20.1 < 2 ^ 18 := by
  unfold certAddAssoc20
  refine lt_of_eq_add_lt (d := 2 ^ 18 - 1000) (certAllNumIntro_rwLen 20 rfl _) ?_ (by decide)
  refine lt_of_eq_add_lt (d := 2 ^ 18 - 2000) (certAllNumIntro_rwLen 21 rfl _) ?_ (by decide)
  refine lt_of_eq_add_lt (d := 2 ^ 18 - 3000) (certAllNumIntro_rwLen 22 rfl _) ?_ (by decide)
  exact lt_of_le_add_lt (certAddAssocAt_rwLen_le (.var 20) (.var 21) (.var 22)) certAddAssoc_rwLen_lt (by decide)

private theorem certMulComm20_rwLen_lt : rwLen certMulComm20.1 < 2 ^ 20 + 60000 := by
  unfold certMulComm20
  refine lt_of_eq_add_lt (d := 2 ^ 20 + 59000) (certAllNumIntro_rwLen 20 rfl _) ?_ (by decide)
  refine lt_of_eq_add_lt (d := 2 ^ 20 + 58000) (certAllNumIntro_rwLen 21 rfl _) ?_ (by decide)
  exact lt_of_le_add_lt (certMulCommAt_rwLen_le (.var 20) (.var 21)) certMulComm_rwLen_lt (by decide)

private theorem certMulAssoc20_rwLen_lt : rwLen certMulAssoc20.1 < 2 ^ 19 + 100000 := by
  unfold certMulAssoc20
  refine lt_of_eq_add_lt (d := 2 ^ 19 + 99000) (certAllNumIntro_rwLen 20 rfl _) ?_ (by decide)
  refine lt_of_eq_add_lt (d := 2 ^ 19 + 98000) (certAllNumIntro_rwLen 21 rfl _) ?_ (by decide)
  refine lt_of_eq_add_lt (d := 2 ^ 19 + 97000) (certAllNumIntro_rwLen 22 rfl _) ?_ (by decide)
  rw [certCast_rwLen]
  unfold certInst012Eq; dsimp only
  refine lt_of_le_add_lt (d := 2 ^ 19 + 80000) (certAllEqInst_rwLen_le_s _ (.var 22)) ?_ (by decide)
  rw [certCast_rwLen]
  refine lt_of_eq_add2_lt (db := 2 ^ 19 + 50000) (dt := 20000)
    (certAllNumInstWithTaut_rwLen (.var 21) _ _ _ _) ?_ ?_ (by decide)
  · rw [certCast_rwLen]
    refine lt_of_eq_add2_lt (dt := 30000)
      (certAllNumInstWithTaut_rwLen (.var 20) _ _ _ certMulAssoc)
      certMulAssoc_rwLen_lt ?_ (by decide)
    rw [certCast_rwLen]
    exact Nat.le_trans (certTautAll2EqS_rwLen_le 1 2 rfl _ _) (by decide)
  · rw [certCast_rwLen]
    exact Nat.le_trans (certTautAllEqS_rwLen_le 2 _ _) (by decide)

private theorem certMulLDist20_rwLen_lt : rwLen certMulLDist20.1 < 2 ^ 19 := by
  unfold certMulLDist20
  refine lt_of_eq_add_lt (d := 2 ^ 19 - 1000) (certAllNumIntro_rwLen 20 rfl _) ?_ (by decide)
  refine lt_of_eq_add_lt (d := 2 ^ 19 - 2000) (certAllNumIntro_rwLen 21 rfl _) ?_ (by decide)
  refine lt_of_eq_add_lt (d := 2 ^ 19 - 3000) (certAllNumIntro_rwLen 22 rfl _) ?_ (by decide)
  exact lt_of_le_add_lt (certMulLeftDistribAt_rwLen_le (.var 20) (.var 21) (.var 22)) certMulLeftDistrib_rwLen_lt (by decide)

private theorem certMulSuccL20_rwLen_lt : rwLen certMulSuccL20.1 < 2 ^ 19 + 60000 := by
  unfold certMulSuccL20
  refine lt_of_eq_add_lt (d := 2 ^ 19 + 59000) (certAllNumIntro_rwLen 20 rfl _) ?_ (by decide)
  refine lt_of_eq_add_lt (d := 2 ^ 19 + 58000) (certAllNumIntro_rwLen 21 rfl _) ?_ (by decide)
  exact lt_of_le_add_lt (certMulSuccLeftAt_rwLen_le (.var 20) (.var 21)) certMulSuccLeft_rwLen_lt (by decide)

private theorem certAddSuccL20_rwLen_lt : rwLen certAddSuccL20.1 < 2 ^ 17 := by
  unfold certAddSuccL20
  refine lt_of_eq_add_lt (d := 2 ^ 17 - 1000) (certAllNumIntro_rwLen 20 rfl _) ?_ (by decide)
  refine lt_of_eq_add_lt (d := 2 ^ 17 - 2000) (certAllNumIntro_rwLen 21 rfl _) ?_ (by decide)
  rw [certCast_rwLen]
  exact lt_of_le_add_lt (certInst01Eq_rwLen_le certAddSuccLeft (.var 20) (.var 21) (by simp [termVars]))
    certAddSuccLeft_rwLen_lt (by decide)

private theorem certAddZeroL20_rwLen_lt : rwLen certAddZeroL20.1 < 2 ^ 17 := by
  unfold certAddZeroL20
  refine lt_of_eq_add_lt (d := 2 ^ 17 - 1000) (certAllNumIntro_rwLen 20 rfl _) ?_ (by decide)
  rw [certCast_rwLen]
  refine lt_of_eq_add2_lt (dt := 5000)
    (certAllNumInstWithTaut_rwLen (.var 20) rfl rfl _ certAddZeroLeft)
    certAddZeroLeft_rwLen_lt ?_ (by decide)
  rw [certCast_rwLen]
  exact Nat.le_trans (certLitTaut_rwLen_le _ rfl) (by decide)

private theorem certMulZeroL20_rwLen_lt : rwLen certMulZeroL20.1 < 2 ^ 17 := by
  unfold certMulZeroL20
  refine lt_of_eq_add_lt (d := 2 ^ 17 - 1000) (certAllNumIntro_rwLen 20 rfl _) ?_ (by decide)
  rw [certCast_rwLen]
  refine lt_of_eq_add2_lt (dt := 5000)
    (certAllNumInstWithTaut_rwLen (.var 20) rfl rfl _ certMulZeroLeft)
    certMulZeroLeft_rwLen_lt ?_ (by decide)
  rw [certCast_rwLen]
  exact Nat.le_trans (certLitTaut_rwLen_le _ rfl) (by decide)

private theorem certMulOneL20_rwLen_lt : rwLen certMulOneL20.1 < 2 ^ 21 + 20000 := by
  unfold certMulOneL20
  refine lt_of_eq_add_lt (d := 2 ^ 21 + 19000) (certAllNumIntro_rwLen 20 rfl _) ?_ (by decide)
  rw [certCast_rwLen]
  refine lt_of_eq_add2_lt (dt := 5000)
    (certAllNumInstWithTaut_rwLen (.var 20) rfl rfl _ certMulOneLeft)
    certMulOneLeft_rwLen_lt ?_ (by decide)
  rw [certCast_rwLen]
  exact Nat.le_trans (certLitTaut_rwLen_le _ rfl) (by decide)

private theorem certAddCancelL20_rwLen_lt : rwLen certAddCancelL20.1 < 2 ^ 20 + 100000 := by
  unfold certAddCancelL20; dsimp only
  refine lt_of_eq_add_lt (d := 2 ^ 20 + 99000) (certAllNumIntro_rwLen 20 rfl _) ?_ (by decide)
  refine lt_of_eq_add_lt (d := 2 ^ 20 + 98000) (certAllNumIntro_rwLen 21 rfl _) ?_ (by decide)
  refine lt_of_eq_add_lt (d := 2 ^ 20 + 97000) (certAllNumIntro_rwLen 22 rfl _) ?_ (by decide)
  rw [certCast_rwLen]
  refine lt_of_eq_add2_lt (db := 2 ^ 20 + 70000) (dt := 20000)
    (certAllNumInstWithTaut_rwLen (.var 22) _ _ _ _) ?_ ?_ (by decide)
  · rw [certCast_rwLen]
    refine lt_of_eq_add2_lt (db := 2 ^ 20 + 40000) (dt := 20000)
      (certAllNumInstWithTaut_rwLen (.var 21) _ _ _ _) ?_ ?_ (by decide)
    · rw [certCast_rwLen]
      refine lt_of_eq_add2_lt (dt := 30000)
        (certAllNumInstWithTaut_rwLen (.var 20) _ _ _ certAddCancelLeft)
        certAddCancelLeft_rwLen_lt ?_ (by decide)
      rw [certCast_rwLen]
      exact Nat.le_trans (certTautAll2OrLitS_rwLen_le 1 2 rfl _ _ rfl rfl) (by decide)
    · rw [certCast_rwLen]
      exact Nat.le_trans (certTautAllOrLitS_rwLen_le 2 _ _ rfl rfl) (by decide)
  · rw [certCast_rwLen]
    exact Nat.le_trans (certTautOrLit_rwLen_le _ _ rfl rfl) (by decide)

private theorem cutRingLaw_rwLen (L : NNFForm) (hL : noShadowingNNF [] [] L = true)
    (pL : CertRW [L]) (rest : List NNFForm) (hrest : noShadowSeq rest)
    (q : CertRW (dualNNF L :: rest)) :
    rwLen (cutRingLaw L hL pL rest hrest q).1 =
      8 + 2 * seqWidth rest + nnfLen L + rwLen pL.1 + rwLen q.1 := by
  unfold cutRingLaw
  rw [certCut_rwLen, certWk_rwLen]
  omega

private theorem seqWidth_cons_bound {a : NNFForm} {s : List NNFForm} {f c : Nat}
    (ha : nnfLen a ≤ 500) (hs : seqWidth s ≤ f + c) :
    seqWidth (a :: s) ≤ f + (c + 501) := by
  have h := seqWidth_cons_le a s; omega

private theorem cutRingLaw_step_back {L : NNFForm} {hL : noShadowingNNF [] [] L = true}
    {pL : CertRW [L]} {rest : List NNFForm} {hrest : noShadowSeq rest}
    {q : CertRW (dualNNF L :: rest)} {wL f swC pW k qC B : Nat}
    (h1 : rwLen pL.1 < wL) (h3 : seqWidth rest ≤ f + swC) (h4 : nnfLen L ≤ 500)
    (h2 : rwLen q.1 ≤ pW + k * f + qC)
    (hB : qC + wL + 2 * swC + 508 ≤ B) :
    rwLen (cutRingLaw L hL pL rest hrest q).1 ≤ pW + (k + 2) * f + B := by
  have h := cutRingLaw_rwLen L hL pL rest hrest q
  have hmul : (k + 2) * f = k * f + 2 * f := Nat.add_mul k 2 f
  omega

/-- Helper `rwLen` bound for discharging `ringCtx`: exact single-discharge overhead
    `< 22 * nnfLen φ + 2 ^ 23` independent of how many theorems are conjoined inside `φ`! -/
theorem certDischargeRingCtx_rwLen_le {φ : NNFForm} (hφ : noShadowingNNF [] [] φ = true)
    (p : CertRW (φ :: ringCtx)) :
    rwLen (certDischargeRingCtx hφ p).1 < rwLen p.1 + 22 * nnfLen φ + 2 ^ 23 := by
  unfold certDischargeRingCtx
  dsimp only
  have hw10 : seqWidth [φ] ≤ nnfLen φ + 2 := by rw [seqWidth_one]; omega
  have hw9  := seqWidth_cons_bound (a := dualNNF addCancelL20Form) (by decide) hw10
  have hw8  := seqWidth_cons_bound (a := dualNNF mulOneL20Form) (by decide) hw9
  have hw7  := seqWidth_cons_bound (a := dualNNF mulZeroL20Form) (by decide) hw8
  have hw6  := seqWidth_cons_bound (a := dualNNF addZeroL20Form) (by decide) hw7
  have hw5  := seqWidth_cons_bound (a := dualNNF addSuccL20Form) (by decide) hw6
  have hw4  := seqWidth_cons_bound (a := dualNNF mulSuccL20Form) (by decide) hw5
  have hw3  := seqWidth_cons_bound (a := dualNNF mulLDist20Form) (by decide) hw4
  have hw2  := seqWidth_cons_bound (a := dualNNF mulAssoc20Form) (by decide) hw3
  have hw1  := seqWidth_cons_bound (a := dualNNF mulComm20Form) (by decide) hw2
  have hw0  := seqWidth_cons_bound (a := dualNNF addAssoc20Form) (by decide) hw1
  refine Nat.lt_of_le_of_lt ?_ (Nat.add_lt_add_left (by decide : 7600000 < 2 ^ 23) _)
  refine cutRingLaw_step_back (k := 20) (qC := 6400000) certAddCancelL20_rwLen_lt hw10 (by decide) ?_ (by decide)
  refine cutRingLaw_step_back (k := 18) (qC := 4250000) certMulOneL20_rwLen_lt hw9 (by decide) ?_ (by decide)
  refine cutRingLaw_step_back (k := 16) (qC := 4100000) certMulZeroL20_rwLen_lt hw8 (by decide) ?_ (by decide)
  refine cutRingLaw_step_back (k := 14) (qC := 3950000) certAddZeroL20_rwLen_lt hw7 (by decide) ?_ (by decide)
  refine cutRingLaw_step_back (k := 12) (qC := 3800000) certAddSuccL20_rwLen_lt hw6 (by decide) ?_ (by decide)
  refine cutRingLaw_step_back (k := 10) (qC := 3200000) certMulSuccL20_rwLen_lt hw5 (by decide) ?_ (by decide)
  refine cutRingLaw_step_back (k := 8) (qC := 2650000) certMulLDist20_rwLen_lt hw4 (by decide) ?_ (by decide)
  refine cutRingLaw_step_back (k := 6) (qC := 2000000) certMulAssoc20_rwLen_lt hw3 (by decide) ?_ (by decide)
  refine cutRingLaw_step_back (k := 4) (qC := 850000) certMulComm20_rwLen_lt hw2 (by decide) ?_ (by decide)
  refine cutRingLaw_step_back (k := 2) (qC := 550000) certAddAssoc20_rwLen_lt hw1 (by decide) ?_ (by decide)
  refine cutRingLaw_step_back (k := 0) (qC := 0) certAddComm20_rwLen_lt hw0 (by decide) ?_ (by decide)
  rw [certWk_rwLen]; omega

/-! ## Part 3: Ultra-Light Semiring Combinators Inside `ringCtx` (Zero Law Duplication!) -/

private theorem substTerm_lt20 {x : Nat} {s t : Term} (hx : 20 ≤ x) (ht : maxVarTerm t < 20) :
    substTerm x s t = t :=
  substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)

private theorem freeFor_lt20 {x y : Nat} {s : Term} {φ : NNFForm}
    (hy : 20 ≤ y) (hs : maxVarTerm s < 20) (hf : freeForTermNNF x s φ = true) :
    freeForTermNNF x s (.ex y φ) = true := by
  simp only [freeForTermNNF]
  split
  · rfl
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun hm => by have := termVars_le_maxVarTerm hm; omega, hf⟩

/-- Helper wrapper for `RWProof.exNum` eliminating `checkDomain` boilerplate. -/
def mkExNum {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hfree : freeForTermNNF x t body = true)
    (hns : noShadowingNNF [] [] (.ex x body) = true) (hside : noShadowSeq side)
    (p : CertRW (substNNF x t body :: side)) : CertRW (.ex x body :: side) :=
  ⟨.exNum side x body t hfree p.1, by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of hns hside, p.2⟩⟩

/-- Helper wrapper for `RWProof.allNum` eliminating `checkDomain` boilerplate. -/
def mkAllNum {side : List NNFForm} (x : Nat) (body : NNFForm) (e : Nat)
    (hfree : freeForTermNNF x (.var e) body = true)
    (heSide : ∀ q ∈ side, e ∉ freeVarsNNF q)
    (heF : e ∉ freeVarsNNF (.all x body))
    (hns : noShadowingNNF [] [] (.all x body) = true) (hside : noShadowSeq side)
    (p : CertRW (substNNF x (.var e) body :: side)) : CertRW (.all x body :: side) :=
  ⟨.allNum side x body e hfree heSide heF p.1,
   by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of hns hside, p.2⟩⟩

private theorem not_mem_termVars_of_gt {v : Nat} {t : Term} (h : maxVarTerm t < v) :
    v ∉ termVars t :=
  fun hm => by have := termVars_le_maxVarTerm hm; omega

private theorem not_mem_freeVarsNNF_leFormW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (leFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt hb h2

private theorem not_mem_freeVarsNNF_notLeFormW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (notLeFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt hb h2

private theorem not_mem_freeVarsNNF_notLtFormW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (notLtFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt hb h2

private theorem not_mem_freeVarsNNF_neq {v : Nat} {a b : Term}
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (.neq a b) := by
  simp only [freeVarsNNF, List.mem_append]
  rintro (h1 | h2)
  · exact not_mem_termVars_of_gt ha h1
  · exact not_mem_termVars_of_gt hb h2

/-- Lift any closed `CertRW [φ]` into `CertRW (φ :: side)`. -/
def rLift {φ : NNFForm} {side : List NNFForm} (hφ : noShadowingNNF [] [] φ = true)
    (hside : noShadowSeq side) (p : CertRW [φ]) : CertRW (φ :: side) :=
  certWk (fun f hf => by simp at hf; subst hf; exact List.mem_cons_self)
    (noShadowSeq_cons_of hφ hside) p

/-- Swap the top two formulas of a sequent. -/
private def rSwap2 {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : CertRW (a :: b :: s)) : CertRW (b :: a :: s) :=
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
    (noShadowSeq_cons_of hb (noShadowSeq_cons_of ha hs)) p

/-- Pull `.eq s t` from head `.neq s t :: side`. -/
private def rLitHyp0 {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq s t :: .neq s t :: side) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (certLitTaut (.eq s t) rfl)

/-- Pull `.eq s t` from depth-1 `φ :: .neq s t :: side`. -/
private def rLitHyp1 {φ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hside : noShadowSeq side) :
    CertRW (.eq s t :: φ :: .neq s t :: side) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hφ (noShadowSeq_cons_of rfl hside)))
    (certLitTaut (.eq s t) rfl)

/-- Pack `[a, b] ++ s` into `[.or a b] ++ s`. -/
private def rPackOr2 {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : CertRW (a :: b :: s)) : CertRW (.or a b :: s) :=
  have hor : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  let p1 := certOrIntroLeft a b ha hb (noShadowSeq_cons_of hb hs) p
  let p2 := certOrIntroRight a b ha hb (noShadowSeq_cons_of hor hs) (rSwap2 hor hb hs p1)
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ht) (noShadowSeq_cons_of hor hs) p2

/-- Equality reflexivity in any side context. -/
def rRefl {side : List NNFForm} (hside : noShadowSeq side) (t : Term) :
    CertRW (.eq t t :: side) :=
  rLift rfl hside (certEqRefl t)

/-- Equality symmetry in any side context (1 `Cut`). -/
def rSymm {side : List NNFForm} (hside : noShadowSeq side) {s t : Term}
    (p : CertRW (.eq s t :: side)) : CertRW (.eq t s :: side) :=
  let hSide' := noShadowSeq_cons_of rfl hside
  let pW : CertRW (.eq s t :: .eq t s :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hSide') p
  let pSym : CertRW (.neq s t :: .eq t s :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hSide') (certEqSymm s t)
  certCut (.eq s t) hSide' pW pSym

/-- Equality transitivity in any side context (2 `Cut`s). -/
def rTrans {side : List NNFForm} (hside : noShadowSeq side) {a b c : Term}
    (p1 : CertRW (.eq a b :: side)) (p2 : CertRW (.eq b c :: side)) :
    CertRW (.eq a c :: side) :=
  let sAC := .eq a c :: side
  have hAC : noShadowSeq sAC := noShadowSeq_cons_of rfl hside
  let pTr : CertRW (.neq a b :: .neq b c :: sAC) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hAC)) (certEqTrans a b c)
  let p1W : CertRW (.eq a b :: .neq b c :: sAC) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hAC)) p1
  let pMid : CertRW (.neq b c :: sAC) :=
    certCut (.eq a b) (noShadowSeq_cons_of rfl hAC) p1W pTr
  let p2W : CertRW (.eq b c :: sAC) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hAC) p2
  certCut (side := sAC) (.eq b c) hAC p2W pMid

/-- Successor congruence in any side context. -/
def rSuccCong {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    (p : CertRW (.eq a b :: side)) : CertRW (.eq (.succ a) (.succ b) :: side) :=
  let sRes := .eq (.succ a) (.succ b) :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pC : CertRW (.neq a b :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes) (certSuccCong a b)
  let pW : CertRW (.eq a b :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  certCut (side := sRes) (.eq a b) hRes pW pC

/-- Left addition congruence `a = b → a + c = b + c` in any side context. -/
def rAddCongL {side : List NNFForm} (hside : noShadowSeq side) {a b : Term} (c : Term)
    (p : CertRW (.eq a b :: side)) : CertRW (.eq (.add a c) (.add b c) :: side) :=
  let sRes := .eq (.add a c) (.add b c) :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pC : CertRW (.neq a b :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes) (certAddCongLeft a b c)
  let pW : CertRW (.eq a b :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  certCut (side := sRes) (.eq a b) hRes pW pC

/-- Right addition congruence `b = c → a + b = a + c` in any side context. -/
def rAddCongR {side : List NNFForm} (hside : noShadowSeq side) (a : Term) {b c : Term}
    (p : CertRW (.eq b c :: side)) : CertRW (.eq (.add a b) (.add a c) :: side) :=
  let sRes := .eq (.add a b) (.add a c) :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pC : CertRW (.neq b c :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes) (certAddCongRight a b c)
  let pW : CertRW (.eq b c :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  certCut (side := sRes) (.eq b c) hRes pW pC

/-- Two-sided addition congruence `a = b → c = d → a + c = b + d`. -/
def rAddCong {side : List NNFForm} (hside : noShadowSeq side) {a b c d : Term}
    (p1 : CertRW (.eq a b :: side)) (p2 : CertRW (.eq c d :: side)) :
    CertRW (.eq (.add a c) (.add b d) :: side) :=
  rTrans hside (rAddCongL hside c p1) (rAddCongR hside b p2)

/-- Left multiplication congruence `a = b → a * c = b * c`. -/
def rMulCongL {side : List NNFForm} (hside : noShadowSeq side) {a b : Term} (c : Term)
    (p : CertRW (.eq a b :: side)) : CertRW (.eq (.mul a c) (.mul b c) :: side) :=
  let sRes := .eq (.mul a c) (.mul b c) :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pC : CertRW (.neq a b :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes) (certMulCongLeft a b c)
  let pW : CertRW (.eq a b :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  certCut (side := sRes) (.eq a b) hRes pW pC

/-- Right multiplication congruence `b = c → a * b = a * c`. -/
def rMulCongR {side : List NNFForm} (hside : noShadowSeq side) (a : Term) {b c : Term}
    (p : CertRW (.eq b c :: side)) : CertRW (.eq (.mul a b) (.mul a c) :: side) :=
  let sRes := .eq (.mul a b) (.mul a c) :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pC : CertRW (.neq b c :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes) (certMulCongRight a b c)
  let pW : CertRW (.eq b c :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  certCut (side := sRes) (.eq b c) hRes pW pC

/-- Two-sided multiplication congruence `a = b → c = d → a * c = b * d`. -/
def rMulCong {side : List NNFForm} (hside : noShadowSeq side) {a b c d : Term}
    (p1 : CertRW (.eq a b :: side)) (p2 : CertRW (.eq c d :: side)) :
    CertRW (.eq (.mul a c) (.mul b d) :: side) :=
  rTrans hside (rMulCongL hside c p1) (rMulCongR hside b p2)

/-- Instant 1-variable instantiation of `∀ v20, l = r` from any context containing its dual. -/
def rInst1Eq {side : List NNFForm} (hside : noShadowSeq side)
    (l r s : Term)
    (hmem : dualNNF (.all 20 (.eq l r)) ∈ side) :
    CertRW (.eq (substTerm 20 s l) (substTerm 20 s r) :: side) :=
  let ls := substTerm 20 s l
  let rs := substTerm 20 s r
  let pAx : CertRW [.neq ls rs, .eq ls rs] :=
    certLitTaut (.eq ls rs) rfl
  let pW : CertRW (substNNF 20 s (.neq l r) :: .eq ls rs :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pAx
  let pEx : CertRW (.ex 20 (.neq l r) :: .eq ls rs :: side) :=
    mkExNum 20 (.neq l r) s rfl rfl (noShadowSeq_cons_of rfl hside) pW
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | ht
    · exact List.mem_cons_of_mem _ hmem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ht) (noShadowSeq_cons_of rfl hside) pEx

/-- Instant 2-variable instantiation of `∀ v20 ∀ v21, l = r` (`maxVarTerm s < 20`). -/
def rInst2Eq {side : List NNFForm} (hside : noShadowSeq side)
    (l r s t : Term) (hs : maxVarTerm s < 20)
    (hmem : dualNNF (.all 20 (.all 21 (.eq l r))) ∈ side) :
    CertRW (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r)) :: side) :=
  let ls := substTerm 21 t (substTerm 20 s l)
  let rs := substTerm 21 t (substTerm 20 s r)
  let pAx : CertRW [.neq ls rs, .eq ls rs] := certLitTaut (.eq ls rs) rfl
  let pW : CertRW (substNNF 21 t (substNNF 20 s (.neq l r)) :: .eq ls rs :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pAx
  let pEx1 : CertRW (.ex 21 (substNNF 20 s (.neq l r)) :: .eq ls rs :: side) :=
    mkExNum 21 (substNNF 20 s (.neq l r)) t rfl rfl (noShadowSeq_cons_of rfl hside) pW
  let pEx1' : CertRW (substNNF 20 s (.ex 21 (.neq l r)) :: .eq ls rs :: side) :=
    certCast (by simp [substNNF]) pEx1
  let pEx0 : CertRW (.ex 20 (.ex 21 (.neq l r)) :: .eq ls rs :: side) :=
    mkExNum 20 (.ex 21 (.neq l r)) s (freeFor_lt20 (by omega) hs rfl) rfl (noShadowSeq_cons_of rfl hside) pEx1'
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | ht
    · exact List.mem_cons_of_mem _ hmem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ht) (noShadowSeq_cons_of rfl hside) pEx0

/-- Instant 3-variable instantiation of `∀ v20 ∀ v21 ∀ v22, l = r` (`maxVarTerm s, t < 20`). -/
def rInst3Eq {side : List NNFForm} (hside : noShadowSeq side)
    (l r s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20)
    (hmem : dualNNF (.all 20 (.all 21 (.all 22 (.eq l r)))) ∈ side) :
    CertRW (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
                (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) :: side) :=
  let ls := substTerm 22 u (substTerm 21 t (substTerm 20 s l))
  let rs := substTerm 22 u (substTerm 21 t (substTerm 20 s r))
  let pAx : CertRW [.neq ls rs, .eq ls rs] := certLitTaut (.eq ls rs) rfl
  let pW : CertRW (substNNF 22 u (substNNF 21 t (substNNF 20 s (.neq l r))) :: .eq ls rs :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pAx
  let pEx2 : CertRW (.ex 22 (substNNF 21 t (substNNF 20 s (.neq l r))) :: .eq ls rs :: side) :=
    mkExNum 22 (substNNF 21 t (substNNF 20 s (.neq l r))) u rfl rfl (noShadowSeq_cons_of rfl hside) pW
  let pEx2' : CertRW (substNNF 21 t (.ex 22 (substNNF 20 s (.neq l r))) :: .eq ls rs :: side) :=
    certCast (by simp [substNNF]) pEx2
  let pEx1 : CertRW (.ex 21 (.ex 22 (substNNF 20 s (.neq l r))) :: .eq ls rs :: side) :=
    mkExNum 21 (.ex 22 (substNNF 20 s (.neq l r))) t (freeFor_lt20 (by omega) ht rfl) rfl
      (noShadowSeq_cons_of rfl hside) pEx2'
  let pEx1' : CertRW (substNNF 20 s (.ex 21 (.ex 22 (.neq l r))) :: .eq ls rs :: side) :=
    certCast (by simp [substNNF]) pEx1
  let pEx0 : CertRW (.ex 20 (.ex 21 (.ex 22 (.neq l r))) :: .eq ls rs :: side) :=
    mkExNum 20 (.ex 21 (.ex 22 (.neq l r))) s
      (freeFor_lt20 (by omega) hs (freeFor_lt20 (by omega) hs rfl)) rfl (noShadowSeq_cons_of rfl hside) pEx1'
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | htail
    · exact List.mem_cons_of_mem _ hmem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ htail) (noShadowSeq_cons_of rfl hside) pEx0

/-- Side-context predicate asserting `ringCtx ⊆ side`. -/
abbrev HasRing (side : List NNFForm) : Prop := ∀ f ∈ ringCtx, f ∈ side

theorem hasRing_self : HasRing ringCtx := fun _ h => h
theorem hasRing_cons {f : NNFForm} {side : List NNFForm} (h : HasRing side) :
    HasRing (f :: side) := fun x hx => List.mem_cons_of_mem f (h x hx)

def rAddComm {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t : Term) (hs : maxVarTerm s < 20) : CertRW (.eq (.add s t) (.add t s) :: side) :=
  certCast (by simp [substTerm, substTerm_lt20 (x := 21) (by decide) hs])
    (rInst2Eq hside (.add (.var 20) (.var 21)) (.add (.var 21) (.var 20)) s t hs
      (hr _ (by simp [ringCtx, ringLaws, addComm20Form])))

def rAddAssoc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) :
    CertRW (.eq (.add (.add s t) u) (.add s (.add t u)) :: side) :=
  certCast (by simp [substTerm, substTerm_lt20 (x := 21) (by decide) hs,
      substTerm_lt20 (x := 22) (by decide) hs, substTerm_lt20 (x := 22) (by decide) ht])
    (rInst3Eq hside (.add (.add (.var 20) (.var 21)) (.var 22))
      (.add (.var 20) (.add (.var 21) (.var 22))) s t u hs ht
      (hr _ (by simp [ringCtx, ringLaws, addAssoc20Form])))

def rMulComm {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t : Term) (hs : maxVarTerm s < 20) : CertRW (.eq (.mul s t) (.mul t s) :: side) :=
  certCast (by simp [substTerm, substTerm_lt20 (x := 21) (by decide) hs])
    (rInst2Eq hside (.mul (.var 20) (.var 21)) (.mul (.var 21) (.var 20)) s t hs
      (hr _ (by simp [ringCtx, ringLaws, mulComm20Form])))

def rMulAssoc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) :
    CertRW (.eq (.mul (.mul s t) u) (.mul s (.mul t u)) :: side) :=
  certCast (by simp [substTerm, substTerm_lt20 (x := 21) (by decide) hs,
      substTerm_lt20 (x := 22) (by decide) hs, substTerm_lt20 (x := 22) (by decide) ht])
    (rInst3Eq hside (.mul (.mul (.var 20) (.var 21)) (.var 22))
      (.mul (.var 20) (.mul (.var 21) (.var 22))) s t u hs ht
      (hr _ (by simp [ringCtx, ringLaws, mulAssoc20Form])))

def rMulLDist {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) :
    CertRW (.eq (.mul s (.add t u)) (.add (.mul s t) (.mul s u)) :: side) :=
  certCast (by simp [substTerm, substTerm_lt20 (x := 21) (by decide) hs,
      substTerm_lt20 (x := 22) (by decide) hs, substTerm_lt20 (x := 22) (by decide) ht])
    (rInst3Eq hside (.mul (.var 20) (.add (.var 21) (.var 22)))
      (.add (.mul (.var 20) (.var 21)) (.mul (.var 20) (.var 22))) s t u hs ht
      (hr _ (by simp [ringCtx, ringLaws, mulLDist20Form])))

def rMulRDist {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) (hu : maxVarTerm u < 20) :
    CertRW (.eq (.mul (.add s t) u) (.add (.mul s u) (.mul t u)) :: side) :=
  have hst : maxVarTerm (.add s t) < 20 := by simp [maxVarTerm]; omega
  rTrans hside (rMulComm hside hr (.add s t) u hst)
    (rTrans hside (rMulLDist hside hr u s t hu hs)
      (rAddCong hside (rMulComm hside hr u s hu) (rMulComm hside hr u t hu)))

def rMulSuccL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t : Term) (hs : maxVarTerm s < 20) :
    CertRW (.eq (.mul (.succ s) t) (.add (.mul s t) t) :: side) :=
  certCast (by simp [substTerm, substTerm_lt20 (x := 21) (by decide) hs])
    (rInst2Eq hside (.mul (.succ (.var 20)) (.var 21)) (.add (.mul (.var 20) (.var 21)) (.var 21)) s t hs
      (hr _ (by simp [ringCtx, ringLaws, mulSuccL20Form])))

def rAddSuccL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t : Term) (hs : maxVarTerm s < 20) :
    CertRW (.eq (.add (.succ s) t) (.succ (.add s t)) :: side) :=
  certCast (by simp [substTerm, substTerm_lt20 (x := 21) (by decide) hs])
    (rInst2Eq hside (.add (.succ (.var 20)) (.var 21)) (.succ (.add (.var 20) (.var 21))) s t hs
      (hr _ (by simp [ringCtx, ringLaws, addSuccL20Form])))

def rAddZeroL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (t : Term) :
    CertRW (.eq (.add .zero t) t :: side) :=
  certCast (by simp [substTerm])
    (rInst1Eq hside (.add .zero (.var 20)) (.var 20) t
      (hr _ (by simp [ringCtx, ringLaws, addZeroL20Form])))

def rAddZeroR {side : List NNFForm} (hside : noShadowSeq side) (t : Term) :
    CertRW (.eq (.add t .zero) t :: side) :=
  rLift rfl hside (certAddZero t)

def rAddSuccR {side : List NNFForm} (hside : noShadowSeq side) (s t : Term) :
    CertRW (.eq (.add s (.succ t)) (.succ (.add s t)) :: side) :=
  rLift rfl hside (certAddSuccS s t)

def rMulZeroL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (t : Term) :
    CertRW (.eq (.mul .zero t) .zero :: side) :=
  certCast (by simp [substTerm])
    (rInst1Eq hside (.mul .zero (.var 20)) .zero t
      (hr _ (by simp [ringCtx, ringLaws, mulZeroL20Form])))

def rMulZeroR {side : List NNFForm} (hside : noShadowSeq side) (t : Term) :
    CertRW (.eq (.mul t .zero) .zero :: side) :=
  rLift rfl hside (certMulZero t)

def rMulOneL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (t : Term) :
    CertRW (.eq (.mul (.succ .zero) t) t :: side) :=
  certCast (by simp [substTerm])
    (rInst1Eq hside (.mul (.succ .zero) (.var 20)) (.var 20) t
      (hr _ (by simp [ringCtx, ringLaws, mulOneL20Form])))

def rMulOneR {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (ht : maxVarTerm t < 20) : CertRW (.eq (.mul t (.succ .zero)) t :: side) :=
  rTrans hside (rMulComm hside hr t (.succ .zero) ht) (rMulOneL hside hr t)

def rMulSuccR {side : List NNFForm} (hside : noShadowSeq side) (s t : Term) :
    CertRW (.eq (.mul s (.succ t)) (.add (.mul s t) s) :: side) :=
  rLift rfl hside (certMulSuccS s t)

/-- Left additive cancellation in `ringCtx`: from `c + a = c + b`, derive `a = b`! -/
def rAddCancelL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a b c : Term} (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (p : CertRW (.eq (.add c a) (.add c b) :: side)) :
    CertRW (.eq a b :: side) :=
  let sRes := .eq a b :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let body := NNFForm.and (.eq (.add (.var 22) (.var 20)) (.add (.var 22) (.var 21)))
                          (.neq (.var 20) (.var 21))
  let pLeft : CertRW (.eq (.add c a) (.add c b) :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  let pRight : CertRW (.neq a b :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes) (certLitTaut (.eq a b) rfl)
  let pAnd : CertRW (.and (.eq (.add c a) (.add c b)) (.neq a b) :: sRes) :=
    certAndIntro rfl rfl hRes pLeft pRight
  have hSubEq : substNNF 22 c (substNNF 21 b (substNNF 20 a body)) =
      .and (.eq (.add c a) (.add c b)) (.neq a b) := by
    simp [body, substNNF, substTerm,
      substTerm_lt20 (x := 21) (by decide) ha,
      substTerm_lt20 (x := 22) (by decide) ha,
      substTerm_lt20 (x := 22) (by decide) hb]
  let pAnd' : CertRW (substNNF 22 c (substNNF 21 b (substNNF 20 a body)) :: sRes) :=
    certCast (by rw [hSubEq]) pAnd
  let pEx2 : CertRW (.ex 22 (substNNF 21 b (substNNF 20 a body)) :: sRes) :=
    mkExNum 22 (substNNF 21 b (substNNF 20 a body)) c rfl rfl hRes pAnd'
  let pEx2' : CertRW (substNNF 21 b (.ex 22 (substNNF 20 a body)) :: sRes) :=
    certCast (by simp [substNNF]) pEx2
  let pEx1 : CertRW (.ex 21 (.ex 22 (substNNF 20 a body)) :: sRes) :=
    mkExNum 21 (.ex 22 (substNNF 20 a body)) b (freeFor_lt20 (by decide) hb rfl) rfl hRes pEx2'
  let pEx1' : CertRW (substNNF 20 a (.ex 21 (.ex 22 body)) :: sRes) :=
    certCast (by simp [substNNF]) pEx1
  let pEx0 : CertRW (.ex 20 (.ex 21 (.ex 22 body)) :: sRes) :=
    mkExNum 20 (.ex 21 (.ex 22 body)) a
      (freeFor_lt20 (by decide) ha (freeFor_lt20 (by decide) ha rfl)) rfl hRes pEx1'
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | ht
    · exact List.mem_cons_of_mem _ (hr _ (by simp [ringCtx, ringLaws, addCancelL20Form, body, dualNNF]))
    · exact ht) hRes pEx0

/-- Useful derived ring identity: `a * (b * c) = b * (a * c)`. -/
def rMulLeftComm {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) :
    CertRW (.eq (.mul a (.mul b c)) (.mul b (.mul a c)) :: side) :=
  rTrans hside (rSymm hside (rMulAssoc hside hr a b c ha hb))
    (rTrans hside (rMulCongL hside c (rMulComm hside hr a b ha))
      (rMulAssoc hside hr b a c hb ha))

/-- Useful derived ring identity: `a + (b + c) = b + (a + c)`. -/
def rAddLeftComm {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) :
    CertRW (.eq (.add a (.add b c)) (.add b (.add a c)) :: side) :=
  rTrans hside (rSymm hside (rAddAssoc hside hr a b c ha hb))
    (rTrans hside (rAddCongL hside c (rAddComm hside hr a b ha))
      (rAddAssoc hside hr b a c hb ha))

/-- Useful derived ring identity: `(a + b) + (c + d) = (a + c) + (b + d)`. -/
def rAddFourMid {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c d : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20) :
    CertRW (.eq (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d)) :: side) :=
  rTrans hside (rAddAssoc hside hr a b (.add c d) ha hb)
    (rTrans hside (rAddCongR hside a (rAddLeftComm hside hr b c d hb hc))
      (rSymm hside (rAddAssoc hside hr a c (.add b d) ha hc)))

/-- Useful derived ring identity: `binTerm 2 * t = t + t`. -/
def rTwoMulEqAdd {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) : CertRW (.eq (.mul (.succ (.succ .zero)) t) (.add t t) :: side) :=
  rTrans hside (rMulSuccL hside hr (.succ .zero) t (by decide))
    (rAddCongL hside t (rMulOneL hside hr t))

/-! ## Part 4: Certified `O(log n)` Binary Arithmetic Engine Inside `ringCtx` -/

/-- Non-recursive step body for `certBinSuccAux` (avoids 4× equation-compiler duplication). -/
private def certBinSuccStep {side : List NNFForm} (hside : noShadowSeq side)
    (n : Nat) (pRec : CertRW (.eq (.succ (binTerm ((n + 2) / 2))) (binTerm ((n + 2) / 2 + 1)) :: side)) :
    CertRW (.eq (.succ (binTerm (n + 2))) (binTerm (n + 3)) :: side) :=
  if hev : (n + 2) % 2 = 0 then
    have hne : ((n + 3) % 2 == 0) = false := beq_false_of_ne (by omega)
    have hdiv : (n + 3) / 2 = (n + 2) / 2 := by omega
    certCast (by
      congr 1
      rw [binTerm_step n, binTerm_step (n + 1)]
      simp only [hev, beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true, hdiv])
      (rRefl hside (.succ (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2)))))
  else
    have hne : ((n + 2) % 2 == 0) = false := beq_false_of_ne hev
    have hev' : (n + 3) % 2 = 0 := by omega
    have hdiv' : (n + 3) / 2 = (n + 2) / 2 + 1 := by omega
    let q := (n + 2) / 2
    let p1 : CertRW (.eq (.mul (.succ (.succ .zero)) (.succ (binTerm q)))
                         (.succ (.succ (.mul (.succ (.succ .zero)) (binTerm q)))) :: side) :=
      rTrans hside (rMulSuccR hside (.succ (.succ .zero)) (binTerm q))
        (rTrans hside (rAddSuccR hside (.mul (.succ (.succ .zero)) (binTerm q)) (.succ .zero))
          (rSuccCong hside
            (rTrans hside (rAddSuccR hside (.mul (.succ (.succ .zero)) (binTerm q)) .zero)
              (rSuccCong hside (rAddZeroR hside (.mul (.succ (.succ .zero)) (binTerm q)))))))
    let p2 := rTrans hside (rSymm hside p1) (rMulCongR hside (.succ (.succ .zero)) pRec)
    certCast (by
      congr 1
      have hL : binTerm (n + 2) = .succ (.mul (.succ (.succ .zero)) (binTerm q)) := by
        rw [binTerm_step n, hne]; rfl
      have hR : binTerm (n + 3) = .mul (.succ (.succ .zero)) (binTerm (q + 1)) := by
        rw [binTerm_step (n + 1), show ((n + 3) % 2 == 0) = true from beq_iff_eq.mpr hev', hdiv']; rfl
      rw [hL, hR]) p2

/-- Structural fuel-bounded binary successor: `S(binTerm n) = binTerm (n + 1)` in `O(log n)` steps! -/
private def certBinSuccAux {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    (fuel n : Nat) → n < fuel → CertRW (.eq (.succ (binTerm n)) (binTerm (n + 1)) :: side)
  | 0, _, hfuel => False.elim (by omega)
  | _ + 1, 0, _ => rRefl hside (.succ .zero)
  | _ + 1, 1, _ =>
    certCast (by rfl) (rSymm hside (rMulOneR hside hr (.succ (.succ .zero)) (by decide)))
  | fuel + 1, n + 2, hfuel =>
    certBinSuccStep hside n (certBinSuccAux hside hr fuel ((n + 2) / 2) (by omega))

/-- Certified binary successor: `S(binTerm n) = binTerm (n + 1)` in `O(log n)` steps! -/
def certBinSucc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (n : Nat) :
    CertRW (.eq (.succ (binTerm n)) (binTerm (n + 1)) :: side) :=
  certBinSuccAux hside hr (n + 1) n (Nat.lt_succ_self n)

/-- Non-recursive step body for `certBinAddAux` (avoids 4× equation-compiler duplication). -/
private def certBinAddStep {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Nat)
    (pRec : CertRW (.eq (.add (binTerm ((a + 2) / 2)) (binTerm ((b + 2) / 2)))
                        (binTerm ((a + 2) / 2 + (b + 2) / 2)) :: side)) :
    CertRW (.eq (.add (binTerm (a + 2)) (binTerm (b + 2))) (binTerm ((a + 2) + (b + 2))) :: side) :=
  let qa := (a + 2) / 2
  let qb := (b + 2) / 2
  let t2 : Term := .succ (.succ .zero)
  have h2 : maxVarTerm t2 < 20 := by decide
  have hqa : maxVarTerm (binTerm qa) < 20 := by rw [maxVarTerm_binTerm]; omega
  let pEven : CertRW (.eq (.add (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb)))
                          (.mul t2 (binTerm (qa + qb))) :: side) :=
    rTrans hside (rSymm hside (rMulLDist hside hr t2 (binTerm qa) (binTerm qb) h2 hqa))
      (rMulCongR hside t2 pRec)
  if ha : (a + 2) % 2 = 0 then
    if hb : (b + 2) % 2 = 0 then
      have hab : ((a + 2) + (b + 2)) % 2 = 0 := by omega
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb := by omega
      certCast (by
        congr 1
        have hA : binTerm (a + 2) = .mul t2 (binTerm qa) := by rw [binTerm_step]; simp [ha, qa, t2]
        have hB : binTerm (b + 2) = .mul t2 (binTerm qb) := by rw [binTerm_step]; simp [hb, qb, t2]
        have hS : binTerm ((a + 2) + (b + 2)) = .mul t2 (binTerm (qa + qb)) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step]; simp [← hk, hab, hdiv, t2]
        rw [hA, hB, hS]) pEven
    else
      have hbn : ((b + 2) % 2 == 0) = false := beq_false_of_ne hb
      have hab : (((a + 2) + (b + 2)) % 2 == 0) = false := beq_false_of_ne (by omega)
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb := by omega
      let p := rTrans hside (rAddSuccR hside (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb)))
        (rSuccCong hside pEven)
      certCast (by
        congr 1
        have hA : binTerm (a + 2) = .mul t2 (binTerm qa) := by
          rw [binTerm_step a, beq_iff_eq.mpr ha]; rfl
        have hB : binTerm (b + 2) = .succ (.mul t2 (binTerm qb)) := by
          rw [binTerm_step b, hbn]; rfl
        have hS : binTerm ((a + 2) + (b + 2)) = .succ (.mul t2 (binTerm (qa + qb))) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step, ← hk, hab, hdiv]; rfl
        rw [hA, hB, hS]) p
  else
    have han : ((a + 2) % 2 == 0) = false := beq_false_of_ne ha
    have h2qa : maxVarTerm (.mul t2 (binTerm qa)) < 20 := by
      simp [maxVarTerm, t2, maxVarTerm_binTerm]
    if hb : (b + 2) % 2 = 0 then
      have hab : (((a + 2) + (b + 2)) % 2 == 0) = false := beq_false_of_ne (by omega)
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb := by omega
      let p := rTrans hside (rAddSuccL hside hr (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb)) h2qa)
        (rSuccCong hside pEven)
      certCast (by
        congr 1
        have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm qa)) := by
          rw [binTerm_step a, han]; rfl
        have hB : binTerm (b + 2) = .mul t2 (binTerm qb) := by
          rw [binTerm_step b, beq_iff_eq.mpr hb]; rfl
        have hS : binTerm ((a + 2) + (b + 2)) = .succ (.mul t2 (binTerm (qa + qb))) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step, ← hk, hab, hdiv]; rfl
        rw [hA, hB, hS]) p
    else
      have hbn : ((b + 2) % 2 == 0) = false := beq_false_of_ne hb
      have hab : ((a + 2) + (b + 2)) % 2 = 0 := by omega
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb + 1 := by omega
      let p1 := rTrans hside (rAddSuccR hside (.succ (.mul t2 (binTerm qa))) (.mul t2 (binTerm qb)))
        (rSuccCong hside (rTrans hside (rAddSuccL hside hr (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb)) h2qa)
          (rSuccCong hside pEven)))
      let p2 : CertRW (.eq (.mul t2 (.succ (binTerm (qa + qb))))
                           (.succ (.succ (.mul t2 (binTerm (qa + qb))))) :: side) :=
        rTrans hside (rMulSuccR hside t2 (binTerm (qa + qb)))
          (rTrans hside (rAddSuccR hside (.mul t2 (binTerm (qa + qb))) (.succ .zero))
            (rSuccCong hside (rTrans hside (rAddSuccR hside (.mul t2 (binTerm (qa + qb))) .zero)
              (rSuccCong hside (rAddZeroR hside (.mul t2 (binTerm (qa + qb))))))))
      let p := rTrans hside p1 (rTrans hside (rSymm hside p2)
        (rMulCongR hside t2 (certBinSucc hside hr (qa + qb))))
      certCast (by
        congr 1
        have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm qa)) := by
          rw [binTerm_step a, han]; rfl
        have hB : binTerm (b + 2) = .succ (.mul t2 (binTerm qb)) := by
          rw [binTerm_step b, hbn]; rfl
        have hS : binTerm ((a + 2) + (b + 2)) = .mul t2 (binTerm (qa + qb + 1)) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step, ← hk, beq_iff_eq.mpr hab, hdiv]; rfl
        rw [hA, hB, hS]) p

/-- Structural fuel-bounded binary addition: `binTerm a + binTerm b = binTerm (a + b)`! -/
private def certBinAddAux {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    (fuel a b : Nat) → a + b < fuel → CertRW (.eq (.add (binTerm a) (binTerm b)) (binTerm (a + b)) :: side)
  | 0, _, _, hfuel => False.elim (by omega)
  | _ + 1, 0, b, _ => certCast (by rw [Nat.zero_add]; rfl) (rAddZeroL hside hr (binTerm b))
  | _ + 1, a + 1, 0, _ => certCast (by rw [Nat.add_zero]; rfl) (rAddZeroR hside (binTerm (a + 1)))
  | _ + 1, 1, b + 1, _ =>
    let p := rTrans hside (rAddSuccL hside hr .zero (binTerm (b + 1)) (by decide))
      (rTrans hside (rSuccCong hside (rAddZeroL hside hr (binTerm (b + 1))))
        (certBinSucc hside hr (b + 1)))
    certCast (by rw [Nat.add_comm 1 (b + 1)]; rfl) p
  | _ + 1, a + 2, 1, _ =>
    let p := rTrans hside (rAddSuccR hside (binTerm (a + 2)) .zero)
      (rTrans hside (rSuccCong hside (rAddZeroR hside (binTerm (a + 2))))
        (certBinSucc hside hr (a + 2)))
    certCast (by rfl) p
  | fuel + 1, a + 2, b + 2, hfuel =>
    certBinAddStep hside hr a b (certBinAddAux hside hr fuel ((a + 2) / 2) ((b + 2) / 2) (by omega))

/-- Certified `O(log(a + b))` binary addition: `binTerm a + binTerm b = binTerm (a + b)`! -/
def certBinAdd {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (a b : Nat) :
    CertRW (.eq (.add (binTerm a) (binTerm b)) (binTerm (a + b)) :: side) :=
  certBinAddAux hside hr (a + b + 1) a b (Nat.lt_succ_self (a + b))

/-- Non-recursive step body for `certBinMulAux` (avoids 4× equation-compiler duplication). -/
private def certBinMulStep {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Nat) (hb0 : b ≠ 0)
    (pRec : CertRW (.eq (.mul (binTerm ((a + 2) / 2)) (binTerm b)) (binTerm (((a + 2) / 2) * b)) :: side)) :
    CertRW (.eq (.mul (binTerm (a + 2)) (binTerm b)) (binTerm ((a + 2) * b)) :: side) :=
  let q := (a + 2) / 2
  let t2 : Term := .succ (.succ .zero)
  have h2 : maxVarTerm t2 < 20 := by decide
  have hq : maxVarTerm (binTerm q) < 20 := by rw [maxVarTerm_binTerm]; omega
  have hqb_pos : 1 ≤ q * b := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hb0)
  let pEvenProd : CertRW (.eq (.mul (.mul t2 (binTerm q)) (binTerm b)) (binTerm (2 * (q * b))) :: side) :=
    let p1 := rTrans hside (rMulAssoc hside hr t2 (binTerm q) (binTerm b) h2 hq)
      (rMulCongR hside t2 pRec)
    certCast (by
      congr 1
      have hk : 2 * (q * b) = (2 * (q * b) - 2) + 2 := by omega
      have hev : (2 * (q * b)) % 2 = 0 := by omega
      have hdiv : (2 * (q * b)) / 2 = q * b := by omega
      rw [hk, binTerm_step, ← hk, beq_iff_eq.mpr hev, hdiv]; rfl) p1
  if ha : (a + 2) % 2 = 0 then
    have hmul : (a + 2) * b = 2 * (q * b) := by
      have : a + 2 = 2 * q := by omega
      rw [this, Nat.mul_assoc]
    certCast (by
      congr 1
      have hA : binTerm (a + 2) = .mul t2 (binTerm q) := by rw [binTerm_step]; simp [ha, q, t2]
      rw [hA, hmul]) pEvenProd
  else
    have han : ((a + 2) % 2 == 0) = false := beq_false_of_ne ha
    have hmul : (a + 2) * b = 2 * (q * b) + b := by
      have : a + 2 = 2 * q + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have h2q : maxVarTerm (.mul t2 (binTerm q)) < 20 := by
      simp [maxVarTerm, t2, maxVarTerm_binTerm]
    let p := rTrans hside (rMulSuccL hside hr (.mul t2 (binTerm q)) (binTerm b) h2q)
      (rTrans hside (rAddCongL hside (binTerm b) pEvenProd)
        (certBinAdd hside hr (2 * (q * b)) b))
    certCast (by
      congr 1
      have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm q)) := by
        rw [binTerm_step a, han]; rfl
      rw [hA, hmul]) p

/-- Structural fuel-bounded binary multiplication: `binTerm a * binTerm b = binTerm (a * b)`! -/
private def certBinMulAux {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    (fuel a b : Nat) → a < fuel → CertRW (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side)
  | 0, _, _, hfuel => False.elim (by omega)
  | _ + 1, 0, b, _ => certCast (by rw [Nat.zero_mul]; rfl) (rMulZeroL hside hr (binTerm b))
  | _ + 1, 1, b, _ => certCast (by rw [Nat.one_mul]; rfl) (rMulOneL hside hr (binTerm b))
  | fuel + 1, a + 2, b, hfuel =>
    if hb0 : b = 0 then
      certCast (by subst hb0; rw [Nat.mul_zero]; rfl) (rMulZeroR hside (binTerm (a + 2)))
    else
      certBinMulStep hside hr a b hb0 (certBinMulAux hside hr fuel ((a + 2) / 2) b (by omega))

/-- Certified `O((log n)^2)` binary multiplication: `binTerm a * binTerm b = binTerm (a * b)`! -/
def certBinMul {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (a b : Nat) :
    CertRW (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side) :=
  certBinMulAux hside hr (a + 1) a b (Nat.lt_succ_self a)

/-- Certified ground `<` witness in `ringCtx`: for any `a < b`, derives `ltFormW 15 (binTerm a) (binTerm b)`. -/
def certBinLt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Nat) (h : a < b) : CertRW (ltFormW 15 (binTerm a) (binTerm b) :: side) :=
  let d := b - a - 1
  have hab : a + (d + 1) = b := by omega
  let pEq : CertRW (.eq (.add (binTerm a) (.succ (binTerm d))) (binTerm b) :: side) :=
    certCast (by rw [hab])
      (rTrans hside (rAddCongR hside (binTerm a) (certBinSucc hside hr d))
        (certBinAdd hside hr a (d + 1)))
  let pSub : CertRW (substNNF 15 (binTerm d) (.eq (.add (binTerm a) (.succ (.var 15))) (binTerm b)) :: side) :=
    certCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm a) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm b) by rw [termVars_binTerm]; simp)]) pEq
  certExNumIntro 15 (.eq (.add (binTerm a) (.succ (.var 15))) (binTerm b)) (binTerm d)
    rfl rfl hside pSub

/-! ## Part 5: General Arithmetic Induction, `certZeroOrSucc20`, & `certNatLeOrLt20` -/

private theorem substSetNNF_self_local (X : Nat) : ∀ φ : NNFForm, substSetNNF X X φ = φ
  | .eq _ _ | .neq _ _ => rfl
  | .mem t Y => by
    simp only [substSetNNF]
    by_cases h : Y = X
    · subst h; simp
    · simp [beq_false_of_ne h]
  | .nmem t Y => by
    simp only [substSetNNF]
    by_cases h : Y = X
    · subst h; simp
    · simp [beq_false_of_ne h]
  | .and a b => by simp [substSetNNF, substSetNNF_self_local X a, substSetNNF_self_local X b]
  | .or a b => by simp [substSetNNF, substSetNNF_self_local X a, substSetNNF_self_local X b]
  | .all _ f => by simp [substSetNNF, substSetNNF_self_local X f]
  | .ex _ f => by simp [substSetNNF, substSetNNF_self_local X f]
  | .allSet Y f => by
    simp only [substSetNNF]
    by_cases h : Y = X
    · subst h; simp
    · simp [beq_false_of_ne h, substSetNNF_self_local X f]
  | .exSet Y f => by
    simp only [substSetNNF]
    by_cases h : Y = X
    · subst h; simp
    · simp [beq_false_of_ne h, substSetNNF_self_local X f]

private theorem freeForSetNNF_self_local (X : Nat) : ∀ φ : NNFForm, freeForSetNNF X X φ = true
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .and a b => by simp [freeForSetNNF, freeForSetNNF_self_local X a, freeForSetNNF_self_local X b]
  | .or a b => by simp [freeForSetNNF, freeForSetNNF_self_local X a, freeForSetNNF_self_local X b]
  | .all _ f => by simp [freeForSetNNF, freeForSetNNF_self_local X f]
  | .ex _ f => by simp [freeForSetNNF, freeForSetNNF_self_local X f]
  | .allSet Y f => by
    simp only [freeForSetNNF]
    by_cases h : Y = X
    · subst h; simp
    · simp [beq_false_of_ne h, freeForSetNNF_self_local X f]; exact Or.inr h
  | .exSet Y f => by
    simp only [freeForSetNNF]
    by_cases h : Y = X
    · subst h; simp
    · simp [beq_false_of_ne h, freeForSetNNF_self_local X f]; exact Or.inr h

private def cBodyOf (x : Nat) (φ : NNFForm) : NNFForm :=
  .and (.or (dualNNF φ) (.mem (.var x) 0)) (.or (.nmem (.var x) 0) φ)

private def cAllOf (x : Nat) (φ : NNFForm) : NNFForm :=
  .all x (cBodyOf x φ)

private def dCOf (x : Nat) (φ : NNFForm) : NNFForm :=
  dualNNF (cAllOf x φ)

/-- Forward comprehension helper: `⊢ dC, dualNNF (φ[x:=t]), t ∈ V0`. -/
private def certFormIndFwd (x : Nat) (φ : NNFForm) (t : Term)
    (hnsPhi : noShadowingNNF [] [] φ = true)
    (hnsDC : noShadowingNNF [] [] (dCOf x φ) = true)
    (hft : freeForTermNNF x t φ = true) :
    CertRW [dCOf x φ, dualNNF (substNNF x t φ), .mem t 0] :=
  have hnsT : noShadowingNNF [] [] (substNNF x t φ) = true := by
    rw [noShadowingNNF_substNNF]; exact hnsPhi
  have hnsDT : noShadowingNNF [] [] (dualNNF (substNNF x t φ)) = true := noShadowing_dual hnsT
  let locSide : List NNFForm := [dualNNF (substNNF x t φ), .mem t 0]
  have hLocSide : noShadowSeq locSide := noShadowSeq_pair hnsDT rfl
  let p1 : CertRW (substNNF x t φ :: locSide) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self) (noShadowSeq_cons_of hnsT hLocSide)
      (rwProof_alpha_tautology (substNNF x t φ) hnsT)
  let p2 : CertRW (.nmem t 0 :: locSide) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (noShadowSeq_cons_of rfl hLocSide) (certLitTaut (.mem t 0) rfl)
  let pAnd : CertRW (.and (substNNF x t φ) (.nmem t 0) :: locSide) :=
    certAndIntro hnsT rfl hLocSide p1 p2
  let pOr : CertRW (.or (.and (substNNF x t φ) (.nmem t 0))
                        (.and (.mem t 0) (dualNNF (substNNF x t φ))) :: locSide) :=
    certOrIntroLeft _ _ (by simp [noShadowingNNF, hnsT]) (by simp [noShadowingNNF, hnsDT]) hLocSide pAnd
  have hSub : substNNF x t (dualNNF (cBodyOf x φ)) =
      .or (.and (substNNF x t φ) (.nmem t 0)) (.and (.mem t 0) (dualNNF (substNNF x t φ))) := by
    simp only [cBodyOf, dualNNF, substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
      dualNNF_involutive, substNNF_dualNNF]
  have hFreeBody : freeForTermNNF x t (dualNNF (cBodyOf x φ)) = true := by
    have hftD : freeForTermNNF x t (dualNNF φ) = true := by rw [freeForTermNNF_dualNNF]; exact hft
    simp [cBodyOf, dualNNF, freeForTermNNF, dualNNF_involutive, hft, hftD]
  let pOr' : CertRW (substNNF x t (dualNNF (cBodyOf x φ)) :: locSide) := certCast (by rw [hSub]) pOr
  mkExNum x (dualNNF (cBodyOf x φ)) t hFreeBody hnsDC hLocSide pOr'

/-- Backward comprehension helper at `x`: `⊢ dC, x ∉ V0, φ`. -/
private def certFormIndBwd (x : Nat) (φ : NNFForm)
    (hnsPhi : noShadowingNNF [] [] φ = true)
    (hnsDC : noShadowingNNF [] [] (dCOf x φ) = true) :
    CertRW [dCOf x φ, .nmem (.var x) 0, φ] :=
  have hnsDPhi : noShadowingNNF [] [] (dualNNF φ) = true := noShadowing_dual hnsPhi
  let locSide : List NNFForm := [.nmem (.var x) 0, φ]
  have hLocSide : noShadowSeq locSide := noShadowSeq_pair rfl hnsPhi
  let p1 : CertRW (.mem (.var x) 0 :: locSide) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hLocSide) (certLitTaut (.nmem (.var x) 0) rfl)
  let p2 : CertRW (dualNNF φ :: locSide) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (noShadowSeq_cons_of hnsDPhi hLocSide) (rwProof_alpha_tautology φ hnsPhi)
  let pAnd : CertRW (.and (.mem (.var x) 0) (dualNNF φ) :: locSide) :=
    certAndIntro rfl hnsDPhi hLocSide p1 p2
  let pOr : CertRW (.or (.and φ (.nmem (.var x) 0)) (.and (.mem (.var x) 0) (dualNNF φ)) :: locSide) :=
    certOrIntroRight _ _ (by simp [noShadowingNNF, hnsPhi]) (by simp [noShadowingNNF, hnsDPhi]) hLocSide pAnd
  have hSub : substNNF x (.var x) (dualNNF (cBodyOf x φ)) =
      .or (.and φ (.nmem (.var x) 0)) (.and (.mem (.var x) 0) (dualNNF φ)) := by
    rw [substNNF_self]; simp [cBodyOf, dualNNF, dualNNF_involutive]
  let pOr' : CertRW (substNNF x (.var x) (dualNNF (cBodyOf x φ)) :: locSide) := certCast (by rw [hSub]) pOr
  mkExNum x (dualNNF (cBodyOf x φ)) (.var x) (freeForTermNNF_self x _) hnsDC hLocSide pOr'

/-- Induction step transfer helper: `⊢ (∀x, x ∉ V0 ∨ S(x) ∈ V0), dC, side`. -/
private def certFormIndStep {side : List NNFForm} (hside : noShadowSeq side)
    (hsideFv : ∀ q ∈ side, ∀ v, v ∉ freeVarsNNF q)
    (x : Nat) (φ : NNFForm)
    (hnsPhi : noShadowingNNF [] [] φ = true)
    (hnsDC : noShadowingNNF [] [] (dCOf x φ) = true)
    (hFreeS : freeForTermNNF x (.succ (.var x)) φ = true)
    (pStep : CertRW (dualNNF φ :: substNNF x (.succ (.var x)) φ :: side)) :
    CertRW (.all x (.or (.nmem (.var x) 0) (.mem (.succ (.var x)) 0)) :: dCOf x φ :: side) :=
  have hnsDPhi : noShadowingNNF [] [] (dualNNF φ) = true := noShadowing_dual hnsPhi
  have hnsPhiS : noShadowingNNF [] [] (substNNF x (.succ (.var x)) φ) = true := by
    rw [noShadowingNNF_substNNF]; exact hnsPhi
  let dC := dCOf x φ
  let sStep1 := dC :: .nmem (.var x) 0 :: substNNF x (.succ (.var x)) φ :: side
  have hsStep1 : noShadowSeq sStep1 :=
    noShadowSeq_cons_of hnsDC (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hnsPhiS hside))
  let pBx' : CertRW (φ :: sStep1) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_self) (noShadowSeq_cons_of hnsPhi hsStep1) (certFormIndBwd x φ hnsPhi hnsDC)
  let pStepW : CertRW (dualNNF φ :: sStep1) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))))
      (noShadowSeq_cons_of hnsDPhi hsStep1) pStep
  let pToS : CertRW sStep1 := certCut (side := sStep1) φ hsStep1 pBx' pStepW
  let sStep2 := dC :: .nmem (.var x) 0 :: .mem (.succ (.var x)) 0 :: side
  have hsStep2 : noShadowSeq sStep2 :=
    noShadowSeq_cons_of hnsDC (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
  let pToS' : CertRW (substNNF x (.succ (.var x)) φ :: sStep2) :=
    certWk (fun f hf => by
      simp only [sStep1, List.mem_cons] at hf
      rcases hf with rfl | rfl | rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))))
      (noShadowSeq_cons_of hnsPhiS hsStep2) pToS
  let pFS' : CertRW (dualNNF (substNNF x (.succ (.var x)) φ) :: sStep2) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (noShadowSeq_cons_of (noShadowing_dual hnsPhiS) hsStep2)
      (certFormIndFwd x φ (.succ (.var x)) hnsPhi hnsDC hFreeS)
  let pMemStep : CertRW sStep2 := certCut (side := sStep2) (substNNF x (.succ (.var x)) φ) hsStep2 pToS' pFS'
  let stepBody : NNFForm := .or (.nmem (.var x) 0) (.mem (.succ (.var x)) 0)
  let pReord : CertRW (.nmem (.var x) 0 :: .mem (.succ (.var x)) 0 :: dC :: side) :=
    certWk (fun f hf => by
      simp only [sStep2, List.mem_cons] at hf
      rcases hf with rfl | rfl | rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hnsDC hside))) pMemStep
  let pStepOr : CertRW (substNNF x (.var x) stepBody :: dC :: side) :=
    certCast (by rw [substNNF_self]) (rPackOr2 rfl rfl (noShadowSeq_cons_of hnsDC hside) pReord)
  have hx_dCSide : ∀ q ∈ dC :: side, x ∉ freeVarsNNF q := by
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | ht
    · simp [dC, dCOf, cAllOf, dualNNF, freeVarsNNF]
    · exact hsideFv q ht x
  mkAllNum x stepBody x (freeForTermNNF_self x stepBody) hx_dCSide (by simp [freeVarsNNF])
    rfl (noShadowSeq_cons_of hnsDC hside) pStepOr

private def rWk3to3 {a b c : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hc : noShadowingNNF [] [] c = true) (hside : noShadowSeq side)
    (p : CertRW [b, a, c]) : CertRW (a :: b :: c :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hf1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp hf1 with rfl | hf2
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hf2 with rfl | hf3
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · cases hf3)
    (noShadowSeq_cons_of ha (noShadowSeq_cons_of hb (noShadowSeq_cons_of hc hside))) p

private def rWk1Ins2 {a b c : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hc : noShadowingNNF [] [] c = true) (hside : noShadowSeq side)
    (p : CertRW (a :: side)) : CertRW (a :: b :: c :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
    (noShadowSeq_cons_of ha (noShadowSeq_cons_of hb (noShadowSeq_cons_of hc hside))) p

private def rWk2SwapIns1 {a b c : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hc : noShadowingNNF [] [] c = true) (hside : noShadowSeq side)
    (p : CertRW (b :: a :: side)) : CertRW (a :: b :: c :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hf1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp hf1 with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
    (noShadowSeq_cons_of ha (noShadowSeq_cons_of hb (noShadowSeq_cons_of hc hside))) p

private theorem certFormInd_hx_dC {side : List NNFForm}
    (hsideFv : ∀ q ∈ side, ∀ v, v ∉ freeVarsNNF q) (x : Nat) (φ : NNFForm) :
    ∀ q ∈ dCOf x φ :: side, x ∉ freeVarsNNF q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | ht
  · simp [dCOf, cAllOf, dualNNF, freeVarsNNF]
  · exact hsideFv q ht x

/-- Phase 1 of `certFormInd`: from base and step derive `dC :: ∀x (x ∈ V0) :: side`. -/
private def certFormIndAllMem {side : List NNFForm} (hside : noShadowSeq side)
    (hsideFv : ∀ q ∈ side, ∀ v, v ∉ freeVarsNNF q)
    (x : Nat) (φ : NNFForm)
    (hnsPhi : noShadowingNNF [] [] φ = true) (hnsDC : noShadowingNNF [] [] (dCOf x φ) = true)
    (hFree0 : freeForTermNNF x .zero φ = true) (hFreeS : freeForTermNNF x (.succ (.var x)) φ = true)
    (pBase : CertRW (substNNF x .zero φ :: side))
    (pStep : CertRW (dualNNF φ :: substNNF x (.succ (.var x)) φ :: side)) :
    CertRW (dCOf x φ :: .all x (.mem (.var x) 0) :: side) :=
  let dC := dCOf x φ
  have hnsPhi0 : noShadowingNNF [] [] (substNNF x .zero φ) = true := by
    rw [noShadowingNNF_substNNF]; exact hnsPhi
  let sBase := dC :: .mem .zero 0 :: side
  have hsBase : noShadowSeq sBase := noShadowSeq_cons_of hnsDC (noShadowSeq_cons_of rfl hside)
  let pMem0 : CertRW sBase :=
    certCut (side := sBase) (substNNF x .zero φ) hsBase
      (rWk1Ins2 hnsPhi0 hnsDC rfl hside pBase)
      (rWk3to3 (noShadowing_dual hnsPhi0) hnsDC rfl hside (certFormIndFwd x φ .zero hnsPhi hnsDC hFree0))
  let pAllStep := certFormIndStep hside hsideFv x φ hnsPhi hnsDC hFreeS pStep
  let stepBody : NNFForm := .or (.nmem (.var x) 0) (.mem (.succ (.var x)) 0)
  let sInd1 := dC :: .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)) :: .all x (.mem (.var x) 0) :: side
  have hsInd1 : noShadowSeq sInd1 :=
    noShadowSeq_cons_of hnsDC (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
  let pMem0W : CertRW (.mem .zero 0 :: sInd1) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf1
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hf1 with rfl | ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))))
      (noShadowSeq_cons_of rfl hsInd1) pMem0
  let pIndW : CertRW (.nmem .zero 0 :: sInd1) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf1
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hf1 with rfl | hf2
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp hf2 with rfl | hf3
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · cases hf3)
      (noShadowSeq_cons_of rfl hsInd1) (certIndUnpackS x)
  let pAfter0 : CertRW sInd1 := certCut (side := sInd1) (.mem .zero 0) hsInd1 pMem0W pIndW
  let sInd2 := dC :: .all x (.mem (.var x) 0) :: side
  have hsInd2 : noShadowSeq sInd2 := noShadowSeq_cons_of hnsDC (noShadowSeq_cons_of rfl hside)
  let pAllStepW : CertRW (.all x stepBody :: sInd2) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf1
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hf1 with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl hsInd2) pAllStep
  let pAfter0' : CertRW (dualNNF (.all x stepBody) :: sInd2) :=
    rSwap2 hnsDC rfl (noShadowSeq_cons_of rfl hside) pAfter0
  certCut (side := sInd2) (.all x stepBody) hsInd2 pAllStepW pAfter0'

/-- General arithmetic comprehension + induction schema inside ANY closed side context `side`:
    for any arithmetic `F : Form` (`nnf F .pos = φ`, `nnf F .neg = dualNNF φ`), given base
    `substNNF x .zero φ :: side` and step `dualNNF φ :: substNNF x (.succ (.var x)) φ :: side`,
    derives `CertRW (.all x φ :: side)`! -/
def certFormInd {side : List NNFForm} (hside : noShadowSeq side)
    (hsideFv : ∀ q ∈ side, ∀ v, v ∉ freeVarsNNF q)
    (hsideSv : ∀ q ∈ side, 0 ∉ freeSetVarsNNF q)
    (x : Nat) (F : Form)
    (hArith : isArithmetic F = true)
    (hNot0 : 0 ∉ allSetVars F)
    (hDualEq : nnf F .neg = dualNNF (nnf F .pos))
    (hnsCA : noShadowingNNF [] [] (.exSet 0 (.all x (.and (.or (dualNNF (nnf F .pos)) (.mem (.var x) 0))
                                                          (.or (.nmem (.var x) 0) (nnf F .pos))))) = true)
    (hnsAll : noShadowingNNF [] [] (.all x (nnf F .pos)) = true)
    (hSvPhi : 0 ∉ freeSetVarsNNF (nnf F .pos))
    (hFree0 : freeForTermNNF x .zero (nnf F .pos) = true)
    (hFreeS : freeForTermNNF x (.succ (.var x)) (nnf F .pos) = true)
    (pBase : CertRW (substNNF x .zero (nnf F .pos) :: side))
    (pStep : CertRW (dualNNF (nnf F .pos) :: substNNF x (.succ (.var x)) (nnf F .pos) :: side)) :
    CertRW (.all x (nnf F .pos) :: side) :=
  let φ := nnf F .pos
  let cAll := cAllOf x φ
  let dC := dCOf x φ
  have hnsPhi : noShadowingNNF [] [] φ = true :=
    noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) ((Bool.and_eq_true _ _).mp hnsAll).2
  have hnsCAll : noShadowingNNF [] [] cAll = true :=
    noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) ((Bool.and_eq_true _ _).mp hnsCA).2
  have hnsDC : noShadowingNNF [] [] dC = true := noShadowing_dual hnsCAll
  have hCA1 : nnf (compForm x F 0) .pos = .exSet 0 cAll := by
    simp [compForm, nnf, hDualEq, cAll, cAllOf, cBodyOf, φ]
  let pCA : CertRW [.exSet 0 cAll] :=
    certCast (congrArg (· :: []) hCA1) ⟨.ca [] x F 0 hArith hNot0, by
      simp only [checkDomain]; rw [hCA1]; exact noShadowSeq_singleton hnsCA⟩
  let pAllMem := certFormIndAllMem hside hsideFv x φ hnsPhi hnsDC hFree0 hFreeS pBase pStep
  let sPhi := dC :: φ :: side
  have hsPhi : noShadowSeq sPhi := noShadowSeq_cons_of hnsDC (noShadowSeq_cons_of hnsPhi hside)
  let pExNmem : CertRW (.ex x (.nmem (.var x) 0) :: sPhi) :=
    mkExNum x (.nmem (.var x) 0) (.var x) rfl rfl hsPhi
      (certCast (by rw [substNNF_self]) (rWk3to3 rfl hnsDC hnsPhi hside (certFormIndBwd x φ hnsPhi hnsDC)))
  let pPhiC : CertRW sPhi :=
    certCut (side := sPhi) (.all x (.mem (.var x) 0)) hsPhi
      (rWk2SwapIns1 rfl hnsDC hnsPhi hside pAllMem) pExNmem
  let pAllPhiC : CertRW (.all x φ :: dC :: side) :=
    mkAllNum x φ x (freeForTermNNF_self x φ) (certFormInd_hx_dC hsideFv x φ) (by simp [freeVarsNNF])
      hnsAll (noShadowSeq_cons_of hnsDC hside)
      (certCast (by rw [substNNF_self]) (rSwap2 hnsDC hnsPhi hside pPhiC))
  have h0Side : ∀ q ∈ .all x φ :: side, 0 ∉ freeSetVarsNNF q := fun q hq => by
    rcases List.mem_cons.mp hq with rfl | ht
    · exact hSvPhi
    · exact hsideSv q ht
  let pAllPhiCSw : CertRW (substSetNNF 0 0 dC :: .all x φ :: side) :=
    certCast (by rw [substSetNNF_self_local 0 dC]) (rSwap2 hnsAll hnsDC hside pAllPhiC)
  let pAllSet : CertRW (.allSet 0 dC :: .all x φ :: side) :=
    ⟨.allSet (.all x φ :: side) 0 dC 0 (freeForSetNNF_self_local 0 dC) h0Side (by simp [freeSetVarsNNF]) pAllPhiCSw.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of (noShadowing_dual hnsCA) (noShadowSeq_cons_of hnsAll hside), pAllPhiCSw.2⟩⟩
  let pCAW : CertRW (.exSet 0 cAll :: .all x φ :: side) :=
    rLift hnsCA (noShadowSeq_cons_of hnsAll hside) pCA
  certCut (.exSet 0 cAll) (noShadowSeq_cons_of hnsAll hside) pCAW pAllSet

/-- Zero-or-successor trichotomy: `∀ v20, v20 = 0 ∨ ∃ v21, v20 = S(v21)`. -/
def zeroOrSucc20Form : NNFForm :=
  .all 20 (.or (.eq (.var 20) .zero) (.ex 21 (.eq (.var 20) (.succ (.var 21)))))

def certZeroOrSucc20 : CertRW [zeroOrSucc20Form] :=
  let F : Form := .or (.eq (.var 20) .zero) (.ex 21 (.eq (.var 20) (.succ (.var 21))))
  let pBase : CertRW [substNNF 20 .zero (nnf F .pos)] :=
    certCast (by simp [F, nnf, substNNF, substTerm])
      (certOrIntroLeft (.eq .zero .zero) (.ex 21 (.eq .zero (.succ (.var 21))))
        rfl rfl noShadowSeq_nil (certEqRefl .zero))
  let pStepBody : CertRW [.ex 21 (.eq (.succ (.var 20)) (.succ (.var 21)))] :=
    let pRefl : CertRW [substNNF 21 (.var 20) (.eq (.succ (.var 20)) (.succ (.var 21)))] :=
      certCast (by simp [substNNF, substTerm]) (certEqRefl (.succ (.var 20)))
    certExNumIntro 21 (.eq (.succ (.var 20)) (.succ (.var 21))) (.var 20) rfl rfl noShadowSeq_nil pRefl
  let pStep1 : CertRW [substNNF 20 (.succ (.var 20)) (nnf F .pos)] :=
    certCast (by simp [F, nnf, substNNF, substTerm])
      (certOrIntroRight (.eq (.succ (.var 20)) .zero) (.ex 21 (.eq (.succ (.var 20)) (.succ (.var 21))))
        rfl rfl noShadowSeq_nil pStepBody)
  let pStep : CertRW [dualNNF (nnf F .pos), substNNF 20 (.succ (.var 20)) (nnf F .pos)] :=
    certWk (fun f hf => by simp at hf; subst hf; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_pair rfl rfl) pStep1
  certCast (by rfl)
    (certFormInd noShadowSeq_nil (fun _ h => by cases h) (fun _ h => by cases h) 20 F
      rfl (by simp [F, allSetVars]) rfl rfl rfl (by simp [F, nnf, freeSetVarsNNF]) rfl rfl pBase pStep)

/-- Total order on `Nat` inside `TargetCalculus`:
    `∀ v18 ∀ v19, (∃ v17, v18 + v17 = v19) ∨ (∃ v17, v19 + S(v17) = v18)`. -/
def natLeOrLt18Form : NNFForm :=
  .all 18 (.all 19 (.or (leFormW 17 (.var 18) (.var 19)) (ltFormW 17 (.var 19) (.var 18))))

private def natLeOrLtF : Form :=
  .all 19 (.or (.ex 17 (.eq (.add (.var 18) (.var 17)) (.var 19)))
               (.ex 17 (.eq (.add (.var 19) (.succ (.var 17))) (.var 18))))

private theorem subst_natLeOrLtF_zero :
    substNNF 18 .zero (nnf natLeOrLtF .pos) =
      .all 19 (.or (leFormW 17 .zero (.var 19)) (ltFormW 17 (.var 19) .zero)) := rfl

private theorem subst_natLeOrLtF_succ :
    substNNF 18 (.succ (.var 18)) (nnf natLeOrLtF .pos) =
      .all 19 (.or (leFormW 17 (.succ (.var 18)) (.var 19))
                   (ltFormW 17 (.var 19) (.succ (.var 18)))) := rfl

private def natLeOrLtTargetBody : NNFForm :=
  .or (leFormW 17 (.succ (.var 18)) (.var 19)) (ltFormW 17 (.var 19) (.succ (.var 18)))

private def certNatLeOrLt18Base : CertRW (substNNF 18 .zero (nnf natLeOrLtF .pos) :: ringCtx) :=
  let body0 : NNFForm := .or (leFormW 17 .zero (.var 19)) (ltFormW 17 (.var 19) .zero)
  let pZero : CertRW (substNNF 17 (.var 19) (.eq (.add .zero (.var 17)) (.var 19)) :: ringCtx) :=
    certCast (by simp [substNNF, substTerm]) (rAddZeroL noShadowSeq_ringCtx hasRing_self (.var 19))
  let pEx : CertRW (leFormW 17 .zero (.var 19) :: ringCtx) :=
    certExNumIntro 17 (.eq (.add .zero (.var 17)) (.var 19)) (.var 19) rfl rfl noShadowSeq_ringCtx pZero
  let pBaseInner : CertRW (body0 :: ringCtx) :=
    certOrIntroLeft (leFormW 17 .zero (.var 19)) (ltFormW 17 (.var 19) .zero)
      rfl rfl noShadowSeq_ringCtx pEx
  let pSub : CertRW (substNNF 19 (.var 19) body0 :: ringCtx) :=
    certCast (by rw [substNNF_self]) pBaseInner
  certCast (by rw [subst_natLeOrLtF_zero])
    (mkAllNum 19 body0 19 (freeForTermNNF_self 19 _)
      (fun q hq => ringCtx_freeVars_nil q hq 19) (by simp [freeVarsNNF]) rfl noShadowSeq_ringCtx pSub)

private def certNatLeOrLt18BranchA :
    CertRW (notLeFormW 17 (.var 18) (.var 19) :: natLeOrLtTargetBody :: ringCtx) :=
  let sT := natLeOrLtTargetBody :: ringCtx
  have hsT : noShadowSeq sT := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let sA := .neq (.add (.var 18) (.var 16)) (.var 19) :: sT
  have hsA : noShadowSeq sA := noShadowSeq_cons_of rfl hsT
  have hrA : HasRing sA := hasRing_cons (hasRing_cons hasRing_self)
  -- Subcase A1 (`v16 = 0`)
  let sA1 := .neq (.var 16) .zero :: sA
  have hsA1 : noShadowSeq sA1 := noShadowSeq_cons_of rfl hsA
  let h16z : CertRW (.eq (.var 16) .zero :: sA1) := rLitHyp0 hsA
  let hSum16 : CertRW (.eq (.add (.var 18) (.var 16)) (.var 19) :: sA1) := rLitHyp1 rfl hsT
  let h19eq18 := rSymm hsA1 (rTrans hsA1 (rSymm hsA1 (rAddZeroR hsA1 (.var 18)))
    (rTrans hsA1 (rSymm hsA1 (rAddCongR hsA1 (.var 18) h16z)) hSum16))
  let hLt0 := rTrans hsA1 (rAddSuccR hsA1 (.var 19) .zero)
    (rSuccCong hsA1 (rTrans hsA1 (rAddZeroR hsA1 (.var 19)) h19eq18))
  let pA1 : CertRW sA1 :=
    let pEx := certExNumIntro 17 (.eq (.add (.var 19) (.succ (.var 17))) (.succ (.var 18))) .zero rfl rfl hsA1
      (certCast (by simp [substNNF, substTerm]) hLt0)
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hsA1
      (certOrIntroRight (leFormW 17 (.succ (.var 18)) (.var 19))
        (ltFormW 17 (.var 19) (.succ (.var 18))) rfl rfl hsA1 pEx)
  -- Subcase A2 (`v16 = S(v15)`)
  let sA2 := .neq (.var 16) (.succ (.var 15)) :: sA
  have hsA2 : noShadowSeq sA2 := noShadowSeq_cons_of rfl hsA
  have hrA2 : HasRing sA2 := hasRing_cons hrA
  let h16s : CertRW (.eq (.var 16) (.succ (.var 15)) :: sA2) := rLitHyp0 hsA
  let hSum16' : CertRW (.eq (.add (.var 18) (.var 16)) (.var 19) :: sA2) := rLitHyp1 rfl hsT
  let hLe15 := rTrans hsA2 (rAddSuccL hsA2 hrA2 (.var 18) (.var 15) (by decide))
    (rTrans hsA2 (rSymm hsA2 (rAddSuccR hsA2 (.var 18) (.var 15)))
      (rTrans hsA2 (rSymm hsA2 (rAddCongR hsA2 (.var 18) h16s)) hSum16'))
  let pA2inner : CertRW sA2 :=
    let pEx := certExNumIntro 17 (.eq (.add (.succ (.var 18)) (.var 17)) (.var 19)) (.var 15) rfl rfl hsA2
      (certCast (by simp [substNNF, substTerm]) hLe15)
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hsA2
      (certOrIntroLeft (leFormW 17 (.succ (.var 18)) (.var 19))
        (ltFormW 17 (.var 19) (.succ (.var 18))) rfl rfl hsA2 pEx)
  have h15_sA : ∀ q ∈ sA, 15 ∉ freeVarsNNF q := by
    intro q hq
    simp only [sA, sT, natLeOrLtTargetBody, List.mem_cons] at hq
    rcases hq with rfl | rfl | ht
    · simp [freeVarsNNF, termVars]
    · simp [freeVarsNNF, termVars]
    · exact ringCtx_freeVars_nil q ht 15
  let pA2 : CertRW (.all 21 (.neq (.var 16) (.succ (.var 21))) :: sA) :=
    let pSub : CertRW (substNNF 21 (.var 15) (.neq (.var 16) (.succ (.var 21))) :: sA) :=
      certCast (show sA2 = substNNF 21 (.var 15) (.neq (.var 16) (.succ (.var 21))) :: sA from rfl) pA2inner
    mkAllNum 21 (.neq (.var 16) (.succ (.var 21))) 15 rfl h15_sA
      (by simp [freeVarsNNF, termVars]) rfl hsA pSub
  let pZos16 : CertRW [.or (.eq (.var 16) .zero) (.ex 21 (.eq (.var 16) (.succ (.var 21))))] :=
    let zosBody : NNFForm := .or (.eq (.var 20) .zero) (.ex 21 (.eq (.var 20) (.succ (.var 21))))
    let pTaut : CertRW [dualNNF (substNNF 20 (.var 16) zosBody), substNNF 20 (.var 16) zosBody] :=
      certCast (by rfl)
        (rwProof_alpha_tautology (.or (.eq (.var 16) .zero) (.ex 21 (.eq (.var 16) (.succ (.var 21))))) rfl)
    certCast (by rfl) (certAllNumInstWithTaut (.var 16) rfl rfl pTaut certZeroOrSucc20)
  let pA : CertRW sA :=
    certCut (side := sA) (.or (.eq (.var 16) .zero) (.ex 21 (.eq (.var 16) (.succ (.var 21))))) hsA
      (rLift rfl hsA pZos16) (certAndIntro rfl rfl hsA pA1 pA2)
  have h16_sT : ∀ q ∈ sT, 16 ∉ freeVarsNNF q := by
    intro q hq
    simp only [sT, natLeOrLtTargetBody, List.mem_cons] at hq
    rcases hq with rfl | ht
    · simp [freeVarsNNF, termVars]
    · exact ringCtx_freeVars_nil q ht 16
  let pSub : CertRW (substNNF 17 (.var 16) (.neq (.add (.var 18) (.var 17)) (.var 19)) :: sT) :=
    certCast (show sA = substNNF 17 (.var 16) (.neq (.add (.var 18) (.var 17)) (.var 19)) :: sT from rfl) pA
  mkAllNum 17 (.neq (.add (.var 18) (.var 17)) (.var 19)) 16 rfl h16_sT
    (by simp [freeVarsNNF, termVars]) rfl hsT pSub

private def certNatLeOrLt18BranchB :
    CertRW (notLtFormW 17 (.var 19) (.var 18) :: natLeOrLtTargetBody :: ringCtx) :=
  let sT := natLeOrLtTargetBody :: ringCtx
  have hsT : noShadowSeq sT := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let sB := .neq (.add (.var 19) (.succ (.var 16))) (.var 18) :: sT
  have hsB : noShadowSeq sB := noShadowSeq_cons_of rfl hsT
  let hSumB : CertRW (.eq (.add (.var 19) (.succ (.var 16))) (.var 18) :: sB) := rLitHyp0 hsT
  let hLtS := rTrans hsB (rAddSuccR hsB (.var 19) (.succ (.var 16))) (rSuccCong hsB hSumB)
  let pB : CertRW sB :=
    let pEx := certExNumIntro 17 (.eq (.add (.var 19) (.succ (.var 17))) (.succ (.var 18))) (.succ (.var 16))
      rfl rfl hsB (certCast (by simp [substNNF, substTerm]) hLtS)
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hsB
      (certOrIntroRight (leFormW 17 (.succ (.var 18)) (.var 19))
        (ltFormW 17 (.var 19) (.succ (.var 18))) rfl rfl hsB pEx)
  have h16_sT : ∀ q ∈ sT, 16 ∉ freeVarsNNF q := by
    intro q hq
    simp only [sT, natLeOrLtTargetBody, List.mem_cons] at hq
    rcases hq with rfl | ht
    · simp [freeVarsNNF, termVars]
    · exact ringCtx_freeVars_nil q ht 16
  let pSub : CertRW (substNNF 17 (.var 16) (.neq (.add (.var 19) (.succ (.var 17))) (.var 18)) :: sT) :=
    certCast (show sB = substNNF 17 (.var 16) (.neq (.add (.var 19) (.succ (.var 17))) (.var 18)) :: sT from rfl) pB
  mkAllNum 17 (.neq (.add (.var 19) (.succ (.var 17))) (.var 18)) 16 rfl h16_sT
    (by simp [freeVarsNNF, termVars]) rfl hsT pSub

/-- Constructive PA induction proof of `natLeOrLt18Form` inside `ringCtx`! -/
def certNatLeOrLt18InRing : CertRW (natLeOrLt18Form :: ringCtx) :=
  let sT := natLeOrLtTargetBody :: ringCtx
  have hsT : noShadowSeq sT := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pBoth := certAndIntro rfl rfl hsT certNatLeOrLt18BranchA certNatLeOrLt18BranchB
  let ihDual := dualNNF (nnf natLeOrLtF .pos)
  let pStepInner : CertRW (ihDual :: sT) :=
    let pSub := certCast (by rw [substNNF_self]) pBoth
    mkExNum 19 (.and (notLeFormW 17 (.var 18) (.var 19)) (notLtFormW 17 (.var 19) (.var 18)))
      (.var 19) (freeForTermNNF_self 19 _) rfl hsT pSub
  have h19_ih : ∀ q ∈ ihDual :: ringCtx, 19 ∉ freeVarsNNF q := by
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | ht
    · simp [ihDual, natLeOrLtF, nnf, dualNNF, freeVarsNNF]
    · exact ringCtx_freeVars_nil q ht 19
  let pStepSw : CertRW (substNNF 19 (.var 19) natLeOrLtTargetBody :: ihDual :: ringCtx) :=
    certCast (by rw [substNNF_self]) (rSwap2 rfl rfl noShadowSeq_ringCtx pStepInner)
  let pStepAll : CertRW (.all 19 natLeOrLtTargetBody :: ihDual :: ringCtx) :=
    mkAllNum 19 natLeOrLtTargetBody 19 (freeForTermNNF_self 19 _) h19_ih
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pStepSw
  let pStep : CertRW (dualNNF (nnf natLeOrLtF .pos) :: substNNF 18 (.succ (.var 18)) (nnf natLeOrLtF .pos) :: ringCtx) :=
    certCast (by rw [subst_natLeOrLtF_succ]; rfl) (rSwap2 rfl rfl noShadowSeq_ringCtx pStepAll)
  certCast (by rfl)
    (certFormInd noShadowSeq_ringCtx ringCtx_freeVars_nil ringCtx_freeSetVars_nil 18 natLeOrLtF
      rfl (by simp [natLeOrLtF, allSetVars]) rfl rfl rfl (by simp [natLeOrLtF, nnf, freeSetVarsNNF]) rfl rfl
      certNatLeOrLt18Base pStep)

/-- Instantiate `natLeOrLt18Form` at any two terms `s, t` (`maxVarTerm s < 17`, `maxVarTerm t < 17`)
    inside any side context extending `ringCtx`, deriving `[leFormW 17 s t, ltFormW 17 t s] ++ side`! -/
def rLeOrLt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t : Term) (hs : maxVarTerm s < 17) (ht : maxVarTerm t < 17) :
    CertRW (leFormW 17 s t :: ltFormW 17 t s :: side) :=
  let sRes := leFormW 17 s t :: ltFormW 17 t s :: side
  have hsRes : noShadowSeq sRes := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)
  let body18 := NNFForm.all 19 (.or (leFormW 17 (.var 18) (.var 19)) (ltFormW 17 (.var 19) (.var 18)))
  let body19 := NNFForm.or (leFormW 17 (.var 18) (.var 19)) (ltFormW 17 (.var 19) (.var 18))
  let p1 : CertRW (notLeFormW 17 s t :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hsRes) (rwProof_alpha_tautology (leFormW 17 s t) rfl)
  let p2 : CertRW (notLtFormW 17 t s :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (noShadowSeq_cons_of rfl hsRes) (rwProof_alpha_tautology (ltFormW 17 t s) rfl)
  let pAnd : CertRW (.and (notLeFormW 17 s t) (notLtFormW 17 t s) :: sRes) :=
    certAndIntro rfl rfl hsRes p1 p2
  have hSubS17 : substTerm 18 s (.var 17) = .var 17 := rfl
  have hSubT17 : substTerm 19 t (.var 17) = .var 17 := rfl
  have hSubS_t : substTerm 19 t s = s :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hFreeS17 : freeForTermNNF 18 s (notLeFormW 17 (.var 18) (.var 19)) = true := by
    simp only [freeForTermNNF]
    split
    · rfl
    · simp only [Bool.and_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact not_mem_termVars_of_gt (by omega)
  have hFreeS17' : freeForTermNNF 18 s (notLtFormW 17 (.var 19) (.var 18)) = true := by
    simp only [freeForTermNNF]
    split
    · rfl
    · simp only [Bool.and_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact not_mem_termVars_of_gt (by omega)
  have hFreeT17 : freeForTermNNF 19 t (notLeFormW 17 s (.var 19)) = true := by
    simp only [freeForTermNNF]
    split
    · rfl
    · simp only [Bool.and_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact not_mem_termVars_of_gt (by omega)
  have hFreeT17' : freeForTermNNF 19 t (notLtFormW 17 (.var 19) s) = true := by
    simp only [freeForTermNNF]
    split
    · rfl
    · simp only [Bool.and_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact not_mem_termVars_of_gt (by omega)
  let pSub19 : CertRW (substNNF 19 t (.and (notLeFormW 17 s (.var 19)) (notLtFormW 17 (.var 19) s)) :: sRes) :=
    certCast (by simp [substNNF, substTerm, hSubS_t]) pAnd
  let pEx19 : CertRW (.ex 19 (.and (notLeFormW 17 s (.var 19)) (notLtFormW 17 (.var 19) s)) :: sRes) :=
    mkExNum 19 (.and (notLeFormW 17 s (.var 19)) (notLtFormW 17 (.var 19) s)) t
      (by rw [freeForTermNNF, hFreeT17, hFreeT17']; rfl) rfl hsRes pSub19
  let pSub18 : CertRW (substNNF 18 s (dualNNF body18) :: sRes) :=
    certCast (by simp [body18, dualNNF, substNNF, substTerm]) pEx19
  have hFreeS19 : freeForTermNNF 18 s (dualNNF body18) = true := by
    simp only [body18, dualNNF, freeForTermNNF]
    split
    · rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨not_mem_termVars_of_gt (by omega), hFreeS17, hFreeS17'⟩
  let pEx18 : CertRW (dualNNF natLeOrLt18Form :: sRes) :=
    certCast (by rfl) (mkExNum 18 (dualNNF body18) s hFreeS19 rfl hsRes pSub18)
  let pLaw : CertRW (natLeOrLt18Form :: sRes) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hr f ht'))))
      (noShadowSeq_cons_of rfl hsRes) certNatLeOrLt18InRing
  certCut (side := sRes) natLeOrLt18Form hsRes pLaw pEx18

/-! ## Part 6: Certified Additive-Permutation Normalizer (`rSumPerm`) & Order Combinators -/

/-- Right-associated sum of a list of terms. -/
def sumList : List Term → Term
  | [] => .zero
  | [t] => t
  | t :: u :: rest => .add t (sumList (u :: rest))

theorem maxVarTerm_sumList : ∀ (ts : List Term), (∀ t ∈ ts, maxVarTerm t < 20) →
    maxVarTerm (sumList ts) < 20
  | [], _ => by decide
  | [t], h => h t List.mem_cons_self
  | t :: u :: rest, h => by
    simp only [sumList, maxVarTerm]
    have h1 := h t List.mem_cons_self
    have h2 := maxVarTerm_sumList (u :: rest) (fun x hx => h x (List.mem_cons_of_mem t hx))
    omega

/-- Non-recursive base & step helpers for `rPullHead` (avoids 4× equation-compiler duplication). -/
private def rPullHeadTwo {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (x a b : Term) (hmem : x ∈ [a, b]) (hlt : ∀ t ∈ [a, b], maxVarTerm t < 20) :
    CertRW (.eq (sumList [a, b]) (.add x (sumList ([a, b].erase x))) :: side) :=
  if hxa : a == x then
    have hEq : a = x := beq_iff_eq.mp hxa
    certCast (by subst hEq; simp [List.erase, sumList]) (rRefl hside (.add a b))
  else
    have hxb : x = b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact False.elim (hxa (beq_self_eq_true _))
      · rfl
    certCast (by subst hxb; simp [List.erase, hxa, sumList])
      (rAddComm hside hr a b (hlt a List.mem_cons_self))

private def rPullHeadStep {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (x a b c : Term) (rest : List Term) (hxa : ¬ (a == x) = true)
    (hmemTail : x ∈ b :: c :: rest) (haLt : maxVarTerm a < 20) (hxLt : maxVarTerm x < 20)
    (pRec : CertRW (.eq (sumList (b :: c :: rest)) (.add x (sumList ((b :: c :: rest).erase x))) :: side)) :
    CertRW (.eq (sumList (a :: b :: c :: rest)) (.add x (sumList ((a :: b :: c :: rest).erase x))) :: side) :=
  have hErNe : (b :: c :: rest).erase x ≠ [] := by
    intro he; have h1 := List.length_erase_of_mem hmemTail; rw [he] at h1; simp at h1
  have hEqSum : sumList (a :: (b :: c :: rest).erase x) = .add a (sumList ((b :: c :: rest).erase x)) := by
    cases h : (b :: c :: rest).erase x with
    | nil => exact False.elim (hErNe h)
    | cons _ _ => rfl
  have hxaf : (a == x) = false := by cases hc : (a == x) <;> simp_all
  have hErEq : (a :: b :: c :: rest).erase x = a :: (b :: c :: rest).erase x := by simp [List.erase, hxaf]
  let p1 := rAddCongR hside a pRec
  let p2 := rAddLeftComm hside hr a x (sumList ((b :: c :: rest).erase x)) haLt hxLt
  certCast (by rw [hErEq, hEqSum]; rfl) (rTrans hside p1 p2)

/-- Pull a chosen element `x` from `xs` to the front of `sumList xs`:
    `sumList xs = x + sumList (xs.erase x)` (for `xs` of length `≥ 2`)! -/
def rPullHead {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (x : Term) :
    ∀ (xs : List Term), xs.length ≥ 2 → x ∈ xs → (∀ t ∈ xs, maxVarTerm t < 20) →
      CertRW (.eq (sumList xs) (.add x (sumList (xs.erase x))) :: side)
  | [], hlen, _, _ => False.elim (by simp at hlen)
  | [_], hlen, _, _ => False.elim (by simp at hlen)
  | [a, b], _, hmem, hlt => rPullHeadTwo hside hr x a b hmem hlt
  | a :: b :: c :: rest, _, hmem, hlt =>
    if hxa : a == x then
      have hEq : a = x := beq_iff_eq.mp hxa
      certCast (by subst hEq; simp [List.erase, sumList])
        (rRefl hside (.add a (sumList (b :: c :: rest))))
    else
      have hmemTail : x ∈ b :: c :: rest := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact False.elim (hxa (beq_self_eq_true _))
        · exact ht
      rPullHeadStep hside hr x a b c rest hxa hmemTail (hlt a List.mem_cons_self) (hlt x hmem)
        (rPullHead hside hr x (b :: c :: rest) (by simp) hmemTail (fun t ht => hlt t (List.mem_cons_of_mem a ht)))

private theorem count_singleton_ne_two (x y z : Term) (ys : List Term)
    (hcnt : ∀ t, [x].count t = (y :: z :: ys).count t) : False := by
  by_cases hxy : y = x
  · subst hxy
    by_cases hzx : z = y
    · subst hzx
      have h := hcnt z
      simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at h; omega
    · have hz := hcnt z
      simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
        beq_false_of_ne (Ne.symm hzx), Bool.false_eq_true] at hz; omega
  · have hy := hcnt y
    simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
      beq_false_of_ne (Ne.symm hxy), Bool.false_eq_true] at hy; omega

private theorem count_singleton_eq (x y : Term) (hcnt : ∀ t, [x].count t = [y].count t) : x = y := by
  have h := hcnt x
  simp only [List.count_cons_self, List.count_nil, List.count_cons, Nat.zero_add] at h
  by_cases h1 : y == x
  · exact (beq_iff_eq.mp h1).symm
  · simp [h1] at h

private theorem count_erase_step (x : Term) (xs ys : List Term)
    (hcnt : ∀ t, (x :: xs).count t = ys.count t) :
    ∀ t, xs.count t = (ys.erase x).count t := by
  intro t
  rw [List.count_erase]
  have h := hcnt t
  rw [List.count_cons] at h
  by_cases htx : x = t
  · subst htx; simp only [beq_self_eq_true, ↓reduceIte] at h ⊢; omega
  · simp only [beq_false_of_ne htx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero] at h ⊢; exact h

/-- Certified additive permutation equality: for ANY two lists `xs, ys` representing the same
    multiset of terms (`maxVarTerm < 20`), automatically proves `sumList xs = sumList ys`! -/
def rSumPerm {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    ∀ (xs ys : List Term),
      (∀ t ∈ xs, maxVarTerm t < 20) →
      (∀ t ∈ ys, maxVarTerm t < 20) →
      (∀ t, xs.count t = ys.count t) →
      CertRW (.eq (sumList xs) (sumList ys) :: side)
  | [], [], _, _, _ => rRefl hside .zero
  | [], y :: _, _, _, hcnt => False.elim (by have := hcnt y; simp at this)
  | x :: _, [], _, _, hcnt => False.elim (by have := hcnt x; simp at this)
  | [x], [y], _, _, hcnt => certCast (by rw [count_singleton_eq x y hcnt]; rfl) (rRefl hside x)
  | [x], y :: z :: ys, _, _, hcnt => False.elim (count_singleton_ne_two x y z ys hcnt)
  | x :: w :: xs, [y], _, _, hcnt => False.elim (count_singleton_ne_two y x w xs (fun t => (hcnt t).symm))
  | x :: w :: xs, y :: z :: ys, hltX, hltY, hcnt =>
    have hxInY : x ∈ y :: z :: ys := by rw [← List.count_pos_iff, ← hcnt x]; simp
    let pPull := rPullHead hside hr x (y :: z :: ys) (by simp) hxInY hltY
    let pRec := rSumPerm hside hr (w :: xs) ((y :: z :: ys).erase x)
      (fun t ht => hltX t (List.mem_cons_of_mem x ht))
      (fun t ht => hltY t (List.mem_of_mem_erase ht))
      (count_erase_step x (w :: xs) (y :: z :: ys) hcnt)
    rTrans hside (rAddCongR hside x pRec) (rSymm hside pPull)

private theorem noShadowingNNF_wrapAllVars (us ns : List Nat) (body : NNFForm)
    (hndU : us.Nodup) (hdisj : ∀ u ∈ us, u ∉ ns)
    (hbody : noShadowingNNF (us ++ ns) [] body = true) :
    noShadowingNNF ns [] (wrapAllVars us body) = true := by
  induction us generalizing ns with
  | nil => exact hbody
  | cons u us' ih =>
    simp only [List.nodup_cons] at hndU
    simp only [wrapAllVars, noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨hdisj u List.mem_cons_self, ih (u :: ns) hndU.2 ?_ ?_⟩
    · intro w hw hm
      rcases List.mem_cons.mp hm with rfl | ht
      · exact hndU.1 hw
      · exact hdisj w (List.mem_cons_of_mem u hw) ht
    · exact noShadowingNNF_mono_subset (us' ++ u :: ns) ((u :: us') ++ ns) [] [] body
        (fun w hw => by
          simp only [List.mem_append, List.mem_cons] at hw ⊢
          rcases hw with h1 | rfl | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h2)
        (fun _ h => by cases h) hbody

/-- Universally close ANY shadowing-free body over nodup variables `vs` inside `ringCtx`! -/
def rWrapAllVars :
    ∀ (vs : List Nat) (body : NNFForm),
      vs.Nodup → noShadowingNNF vs [] body = true →
      CertRW (body :: ringCtx) → CertRW (wrapAllVars vs body :: ringCtx)
  | [], _, _, _, p => p
  | v :: vs, body, hnd, hns, p =>
    have hnd' : v ∉ vs ∧ vs.Nodup := List.nodup_cons.mp hnd
    have hnsTail : noShadowingNNF vs [] body = true :=
      noShadowingNNF_mono_subset vs (v :: vs) [] [] body
        (fun x hx => List.mem_cons_of_mem v hx) (fun _ h => by cases h) hns
    have hnsAll : noShadowingNNF [] [] (wrapAllVars (v :: vs) body) = true :=
      noShadowingNNF_wrapAllVars (v :: vs) [] body hnd (fun _ _ h => by cases h) (by simpa using hns)
    let pInner : CertRW (wrapAllVars vs body :: ringCtx) := rWrapAllVars vs body hnd'.2 hnsTail p
    mkAllNum v (wrapAllVars vs body) v (freeForTermNNF_self v _)
      (fun q hq => ringCtx_freeVars_nil q hq v) (by simp [freeVarsNNF]) hnsAll noShadowSeq_ringCtx
      (certCast (by rw [substNNF_self]) pInner)

private theorem lt12_13 {n : Nat} (h : n < 12) : n < 13 := Nat.lt_trans h (Nat.lt_succ_self 12)
private theorem lt12_14 {n : Nat} (h : n < 12) : n < 14 := Nat.lt_trans (lt12_13 h) (Nat.lt_succ_self 13)
private theorem lt12_15 {n : Nat} (h : n < 12) : n < 15 := Nat.lt_trans (lt12_14 h) (Nat.lt_succ_self 14)
private theorem lt15_16 {n : Nat} (h : n < 15) : n < 16 := Nat.lt_trans h (Nat.lt_succ_self 15)
private theorem lt15_17 {n : Nat} (h : n < 15) : n < 17 := Nat.lt_trans (lt15_16 h) (Nat.lt_succ_self 16)
private theorem lt15_20 {n : Nat} (h : n < 15) : n < 20 := by omega
private theorem lt12_20 {n : Nat} (h : n < 12) : n < 20 := lt15_20 (lt12_15 h)
private theorem max_lt12_14 {a b : Nat} (ha : a < 12) (hb : b < 12) : max a b < 14 :=
  Nat.max_lt.mpr ⟨lt12_14 ha, lt12_14 hb⟩
private theorem max_lt12_15 {a b : Nat} (ha : a < 12) (hb : b < 12) : max a b < 15 :=
  Nat.max_lt.mpr ⟨lt12_15 ha, lt12_15 hb⟩

/-- Introduce `leFormW 15 a b` from `a + w = b` (`maxVarTerm a, b < 15`). -/
private def rExLe15 {side : List NNFForm} (hside : noShadowSeq side)
    {a b : Term} (w : Term) (ha : maxVarTerm a < 15) (hb : maxVarTerm b < 15)
    (pEq : CertRW (.eq (.add a w) b :: side)) :
    CertRW (leFormW 15 a b :: side) :=
  have hSubA : substTerm 15 w a = a :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hSubB : substTerm 15 w b = b :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  certExNumIntro 15 (.eq (.add a (.var 15)) b) w rfl rfl hside
    (certCast (by simp [substNNF, substTerm, hSubA, hSubB]) pEq)

/-- Absorb head `f` into `f :: side` when `f` is already at index 1 (`f :: a :: f :: rest`). -/
private def rDropDupHead1 {a f : NNFForm} {rest : List NNFForm}
    (hs : noShadowSeq (a :: f :: rest)) (p : CertRW (f :: a :: f :: rest)) :
    CertRW (a :: f :: rest) :=
  certWk (fun q hq => by
    rcases List.mem_cons.mp hq with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact ht) hs p

/-- Eliminate `leFormW 15 a b :: side` via fresh witness variable `v` (`v ≠ 15`). -/
private def rElimLe15 {side : List NNFForm} (hside : noShadowSeq side)
    {a b : Term} (v : Nat) (hv15 : v ≠ 15) (ha : maxVarTerm a < v) (hb : maxVarTerm b < v)
    (ha15 : maxVarTerm a < 15) (hb15 : maxVarTerm b < 15)
    (hfresh : ∀ q ∈ side, v ∉ freeVarsNNF q)
    (pLe : CertRW (leFormW 15 a b :: side))
    (pBody : CertRW (.neq (.add a (.var v)) b :: side)) :
    CertRW side :=
  have hSubA : substTerm 15 (.var v) a = a :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hSubB : substTerm 15 (.var v) b = b :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hv_f : v ∉ freeVarsNNF (notLeFormW 15 a b) :=
    not_mem_freeVarsNNF_notLeFormW hv15 ha hb
  let pAll : CertRW (notLeFormW 15 a b :: side) :=
    mkAllNum 15 (.neq (.add a (.var 15)) b) v rfl hfresh hv_f rfl hside
      (certCast (by simp [substNNF, substTerm, hSubA, hSubB]) pBody)
  certCut (side := side) (leFormW 15 a b) hside pLe pAll

/-- Case split on `x ≤ y` vs `y < x` (using fresh witness `v16`) inside `ringCtx`. -/
private def rLeOrLtCases {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {x y : Term} (hx : maxVarTerm x < 15) (hy : maxVarTerm y < 15)
    (hfresh16 : ∀ q ∈ side, 16 ∉ freeVarsNNF q)
    (pC1 : CertRW (.neq (.add x (.var 16)) y :: side))
    (pC2 : CertRW (.neq (.add y (.succ (.var 16))) x :: side)) :
    CertRW side :=
  have hSubX17 : substTerm 17 (.var 16) x = x :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hSubY17 : substTerm 17 (.var 16) y = y :=
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have h16_f1 : 16 ∉ freeVarsNNF (notLeFormW 17 x y) :=
    not_mem_freeVarsNNF_notLeFormW (by decide) (lt15_16 hx) (lt15_16 hy)
  have h16_f2 : 16 ∉ freeVarsNNF (notLtFormW 17 y x) :=
    not_mem_freeVarsNNF_notLtFormW (by decide) (lt15_16 hy) (lt15_16 hx)
  let pAll1 : CertRW (notLeFormW 17 x y :: side) :=
    mkAllNum 17 (.neq (.add x (.var 17)) y) 16 rfl hfresh16 h16_f1 rfl hside
      (certCast (by simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte, hSubX17, hSubY17]) pC1)
  let pAll2 : CertRW (notLtFormW 17 y x :: side) :=
    mkAllNum 17 (.neq (.add y (.succ (.var 17))) x) 16 rfl hfresh16 h16_f2 rfl hside
      (certCast (by simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte, hSubX17, hSubY17]) pC2)
  let pAll1W : CertRW (notLeFormW 17 x y :: ltFormW 17 y x :: side) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pAll1
  let pCut1 : CertRW (ltFormW 17 y x :: side) :=
    certCut (leFormW 17 x y) (noShadowSeq_cons_of rfl hside)
      (rLeOrLt hside hr x y (lt15_17 hx) (lt15_17 hy)) pAll1W
  certCut (side := side) (ltFormW 17 y x) hside pCut1 pAll2

/-- Rewrite both sides of `leFormW 15 a b` along equalities `a' = a` and `b = b'`. -/
def rLeRewrite {side : List NNFForm} (hside : noShadowSeq side) (_hr : HasRing side)
    {a a' b b' : Term}
    (ha : maxVarTerm a < 12) (ha' : maxVarTerm a' < 12)
    (hb : maxVarTerm b < 12) (hb' : maxVarTerm b' < 12)
    (hfresh14 : ∀ q ∈ side, 14 ∉ freeVarsNNF q)
    (pLe : CertRW (leFormW 15 a b :: side))
    (pEqA : CertRW (.eq a' a :: side))
    (pEqB : CertRW (.eq b b' :: side)) :
    CertRW (leFormW 15 a' b' :: side) :=
  let sRes := leFormW 15 a' b' :: side
  have hsRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let s14 := .neq (.add a (.var 14)) b :: sRes
  have hs14 : noShadowSeq s14 := noShadowSeq_cons_of rfl hsRes
  let lift14 {φ : NNFForm} (hφ : noShadowingNNF [] [] φ = true) (p : CertRW (φ :: side)) :
      CertRW (φ :: s14) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of hφ hs14) p
  let hNew : CertRW (.eq (.add a' (.var 14)) b' :: s14) :=
    rTrans hs14 (rAddCongL hs14 (.var 14) (lift14 rfl pEqA))
      (rTrans hs14 (rLitHyp0 hsRes) (lift14 rfl pEqB))
  let pBody : CertRW s14 :=
    rDropDupHead1 hs14 (rExLe15 hs14 (.var 14) (lt12_15 ha') (lt12_15 hb') hNew)
  have h14_sRes : ∀ q ∈ sRes, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · exact not_mem_freeVarsNNF_leFormW (by decide) (lt12_14 ha') (lt12_14 hb')
    · exact hfresh14 q ht
  let pLeW : CertRW (leFormW 15 a b :: sRes) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hsRes) pLe
  rElimLe15 hsRes 14 (by decide) (lt12_14 ha) (lt12_14 hb) (lt12_15 ha) (lt12_15 hb) h14_sRes pLeW pBody

/-- Add a term `c` on the left of `leFormW 15 a b` → `leFormW 15 (c + a) (c + b)`. -/
def rLeAddLeft {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (c a b : Term) (hc : maxVarTerm c < 12) (ha : maxVarTerm a < 12) (hb : maxVarTerm b < 12)
    (hfresh14 : ∀ q ∈ side, 14 ∉ freeVarsNNF q)
    (pLe : CertRW (leFormW 15 a b :: side)) :
    CertRW (leFormW 15 (.add c a) (.add c b) :: side) :=
  let sRes := leFormW 15 (.add c a) (.add c b) :: side
  have hsRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let s14 := .neq (.add a (.var 14)) b :: sRes
  have hs14 : noShadowSeq s14 := noShadowSeq_cons_of rfl hsRes
  have hr14 : HasRing s14 := hasRing_cons (hasRing_cons hr)
  let hNew : CertRW (.eq (.add (.add c a) (.var 14)) (.add c b) :: s14) :=
    rTrans hs14 (rAddAssoc hs14 hr14 c a (.var 14) (lt12_20 hc) (lt12_20 ha))
      (rAddCongR hs14 c (rLitHyp0 hsRes))
  let pBody : CertRW s14 :=
    rDropDupHead1 hs14 (rExLe15 hs14 (.var 14) (max_lt12_15 hc ha) (max_lt12_15 hc hb) hNew)
  have h14_sRes : ∀ q ∈ sRes, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · exact not_mem_freeVarsNNF_leFormW (by decide) (max_lt12_14 hc ha) (max_lt12_14 hc hb)
    · exact hfresh14 q ht
  let pLeW : CertRW (leFormW 15 a b :: sRes) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hsRes) pLe
  rElimLe15 hsRes 14 (by decide) (lt12_14 ha) (lt12_14 hb) (lt12_15 ha) (lt12_15 hb) h14_sRes pLeW pBody

/-- Sum two inequalities: `leFormW 15 a b` and `leFormW 15 c d` → `leFormW 15 (a + c) (b + d)`! -/
def rLeCombine {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a b c d : Term}
    (ha : maxVarTerm a < 12) (hb : maxVarTerm b < 12)
    (hc : maxVarTerm c < 12) (hd : maxVarTerm d < 12)
    (hfresh13 : ∀ q ∈ side, 13 ∉ freeVarsNNF q)
    (hfresh14 : ∀ q ∈ side, 14 ∉ freeVarsNNF q)
    (p1 : CertRW (leFormW 15 a b :: side))
    (p2 : CertRW (leFormW 15 c d :: side)) :
    CertRW (leFormW 15 (.add a c) (.add b d) :: side) :=
  let sRes := leFormW 15 (.add a c) (.add b d) :: side
  have hsRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let s13 := .neq (.add a (.var 13)) b :: sRes
  have hs13 : noShadowSeq s13 := noShadowSeq_cons_of rfl hsRes
  let s14 := .neq (.add c (.var 14)) d :: s13
  have hs14 : noShadowSeq s14 := noShadowSeq_cons_of rfl hs13
  have hr14 : HasRing s14 := hasRing_cons (hasRing_cons (hasRing_cons hr))
  let hSum : CertRW (.eq (.add (.add a c) (.add (.var 13) (.var 14))) (.add b d) :: s14) :=
    rTrans hs14 (rAddFourMid hs14 hr14 a c (.var 13) (.var 14) (lt12_20 ha) (lt12_20 hc) (by decide))
      (rAddCong hs14 (rLitHyp1 rfl hsRes) (rLitHyp0 hs13))
  let pEx : CertRW (leFormW 15 (.add a c) (.add b d) :: s14) :=
    rExLe15 hs14 (.add (.var 13) (.var 14)) (max_lt12_15 ha hc) (max_lt12_15 hb hd) hSum
  let pBody14 : CertRW s14 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs14 pEx
  have h14_s13 : ∀ q ∈ s13, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq2
    · exact not_mem_freeVarsNNF_neq (Nat.max_lt.mpr ⟨lt12_14 ha, by decide⟩) (lt12_14 hb)
    · rcases List.mem_cons.mp hq2 with rfl | ht
      · exact not_mem_freeVarsNNF_leFormW (by decide) (max_lt12_14 ha hc) (max_lt12_14 hb hd)
      · exact hfresh14 q ht
  let p2W : CertRW (leFormW 15 c d :: s13) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl hs13) p2
  let pCut2 : CertRW s13 :=
    rElimLe15 hs13 14 (by decide) (lt12_14 hc) (lt12_14 hd) (lt12_15 hc) (lt12_15 hd) h14_s13 p2W pBody14
  have h13_sRes : ∀ q ∈ sRes, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · exact not_mem_freeVarsNNF_leFormW (by decide) (Nat.max_lt.mpr ⟨lt12_13 ha, lt12_13 hc⟩)
        (Nat.max_lt.mpr ⟨lt12_13 hb, lt12_13 hd⟩)
    · exact hfresh13 q ht
  let p1W : CertRW (leFormW 15 a b :: sRes) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hsRes) p1
  rElimLe15 hsRes 13 (by decide) (lt12_13 ha) (lt12_13 hb) (lt12_15 ha) (lt12_15 hb) h13_sRes p1W pCut2

/-- Certified `2 * a ≤ 2 * b → a ≤ b` inside `ringCtx`:
    from `(a + a) + w = b + b` (`maxVarTerm < 15`, `16` fresh in `side`), derives `leFormW 15 a b`! -/
def rLeCancelTwo {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b w : Term) (ha : maxVarTerm a < 15) (hb : maxVarTerm b < 15) (hw : maxVarTerm w < 15)
    (hfresh16 : ∀ q ∈ side, 16 ∉ freeVarsNNF q)
    (hEq : CertRW (.eq (.add (.add a a) w) (.add b b) :: side)) :
    CertRW (leFormW 15 a b :: side) :=
  let sRes := leFormW 15 a b :: side
  have hsRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let sC1 := .neq (.add a (.var 16)) b :: sRes
  have hsC1 : noShadowSeq sC1 := noShadowSeq_cons_of rfl hsRes
  let pC1Body : CertRW sC1 :=
    rDropDupHead1 hsC1 (rExLe15 hsC1 (.var 16) ha hb (rLitHyp0 hsRes))
  let sC2 := .neq (.add b (.succ (.var 16))) a :: sRes
  have hsC2 : noShadowSeq sC2 := noShadowSeq_cons_of rfl hsRes
  have hrC2 : HasRing sC2 := hasRing_cons (hasRing_cons hr)
  let hBA : CertRW (.eq (.add b (.succ (.var 16))) a :: sC2) := rLitHyp0 hsRes
  let hEq2 : CertRW (.eq (.add (.add a a) w) (.add b b) :: sC2) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl hsC2) hEq
  let sv := Term.succ (.var 16)
  have hsv : maxVarTerm sv < 20 := by decide
  have hbv : maxVarTerm b < 20 := lt15_20 hb
  have hbb : maxVarTerm (.add b b) < 20 := Nat.max_lt.mpr ⟨hbv, hbv⟩
  let p1 : CertRW (.eq (.add (.add b b) (.add (.add sv sv) w)) (.add (.add b b) .zero) :: sC2) :=
    rTrans hsC2 (rSymm hsC2 (rAddAssoc hsC2 hrC2 (.add b b) (.add sv sv) w hbb (Nat.max_lt.mpr ⟨hsv, hsv⟩)))
      (rTrans hsC2 (rAddCongL hsC2 w
        (rTrans hsC2 (rAddFourMid hsC2 hrC2 b b sv sv hbv hbv hsv)
          (rAddCong hsC2 hBA hBA)))
        (rTrans hsC2 hEq2 (rSymm hsC2 (rAddZeroR hsC2 (.add b b)))))
  let p2 : CertRW (.eq (.add (.add sv sv) w) .zero :: sC2) :=
    rAddCancelL hsC2 hrC2 (Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨hsv, hsv⟩, lt15_20 hw⟩) (by decide) p1
  let rem := Term.add (.add (.var 16) sv) w
  let pS0 : CertRW (.eq (.succ rem) .zero :: sC2) :=
    rTrans hsC2
      (rSymm hsC2
        (rTrans hsC2 (rAddCongL hsC2 w (rAddSuccL hsC2 hrC2 (.var 16) sv (by decide)))
          (rAddSuccL hsC2 hrC2 (.add (.var 16) sv) w (Nat.max_lt.mpr ⟨by decide, hsv⟩))))
      p2
  let pC2Body : CertRW sC2 :=
    certCut (.eq (.succ rem) .zero) hsC2 pS0 (rLift rfl hsC2 (certSuccNonZero rem))
  have h16_sRes : ∀ q ∈ sRes, 16 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · exact not_mem_freeVarsNNF_leFormW (by decide) (lt15_16 ha) (lt15_16 hb)
    · exact hfresh16 q ht
  rLeOrLtCases hsRes (hasRing_cons hr) ha hb h16_sRes pC1Body pC2Body

/-- Pairwise square inequality helper: from `x + d = y`, proves `(x*y + x*y) + d*d = x*x + y*y`! -/
def rPairSqEq {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (x y d : Term) (hx : maxVarTerm x < 20) (_hy : maxVarTerm y < 20) (hd : maxVarTerm d < 20)
    (hEq : CertRW (.eq (.add x d) y :: side)) :
    CertRW (.eq (.add (.add (.mul x y) (.mul x y)) (.mul d d)) (.add (.mul x x) (.mul y y)) :: side) :=
  let hxy : CertRW (.eq (.mul x y) (.add (.mul x x) (.mul x d)) :: side) :=
    rTrans hside (rMulCongR hside x (rSymm hside hEq)) (rMulLDist hside hr x x d hx hx)
  let hxd : CertRW (.eq (.mul x d) (.mul d x) :: side) := rMulComm hside hr x d hx
  let hyy : CertRW (.eq (.mul y y) (.add (.add (.mul x x) (.mul x d)) (.add (.mul d x) (.mul d d))) :: side) :=
    rTrans hside (rMulCong hside (rSymm hside hEq) (rSymm hside hEq))
      (rTrans hside (rMulRDist hside hr x d (.add x d) hx hd (by simp [maxVarTerm]; omega))
        (rAddCong hside (rMulLDist hside hr x x d hx hx) (rMulLDist hside hr d x d hd hx)))
  -- LHS = ((xx + xd) + (xx + xd)) + dd = xx + ((xx + xd) + (dx + dd)) = xx + yy!
  let lhsList := [Term.mul x x, .mul x d, .mul x x, .mul x d, .mul d d]
  let rhsList := [Term.mul x x, .mul x x, .mul x d, .mul x d, .mul d d]
  have hltL : ∀ t ∈ lhsList, maxVarTerm t < 20 := by
    intro t ht; simp only [lhsList, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [maxVarTerm] <;> omega
  have hltR : ∀ t ∈ rhsList, maxVarTerm t < 20 := by
    intro t ht; simp only [rhsList, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [maxVarTerm] <;> omega
  let pPerm := rSumPerm hside hr lhsList rhsList hltL hltR (fun t => by
    simp only [lhsList, rhsList, List.count_cons, List.count_nil]; omega)
  have hxx : maxVarTerm (.mul x x) < 20 := by simp [maxVarTerm]; omega
  have hxdm : maxVarTerm (.mul x d) < 20 := by simp [maxVarTerm]; omega
  have hdd : maxVarTerm (.mul d d) < 20 := by simp [maxVarTerm]; omega
  -- Flatten LHS `((xx + xd) + (xx + xd)) + dd = sumList lhsList`
  let pFlatL : CertRW (.eq (.add (.add (.add (.mul x x) (.mul x d)) (.add (.mul x x) (.mul x d))) (.mul d d))
                           (sumList lhsList) :: side) :=
    rTrans hside (rAddAssoc hside hr (.add (.mul x x) (.mul x d)) (.add (.mul x x) (.mul x d)) (.mul d d)
        (by simp [maxVarTerm]; omega) (by simp [maxVarTerm]; omega))
      (rTrans hside (rAddAssoc hside hr (.mul x x) (.mul x d) (.add (.add (.mul x x) (.mul x d)) (.mul d d)) hxx hxdm)
        (rAddCongR hside (.mul x x) (rAddCongR hside (.mul x d)
          (rAddAssoc hside hr (.mul x x) (.mul x d) (.mul d d) hxx hxdm))))
  -- Unflatten RHS `sumList rhsList = xx + ((xx + xd) + (dx + dd))`
  let pFlatR : CertRW (.eq (sumList rhsList)
                           (.add (.mul x x) (.add (.add (.mul x x) (.mul x d)) (.add (.mul d x) (.mul d d)))) :: side) :=
    rAddCongR hside (.mul x x)
      (rTrans hside (rSymm hside (rAddAssoc hside hr (.mul x x) (.mul x d) (.add (.mul x d) (.mul d d)) hxx hxdm))
        (rAddCongR hside (.add (.mul x x) (.mul x d)) (rAddCongL hside (.mul d d) hxd)))
  rTrans hside (rAddCongL hside (.mul d d) (rAddCong hside hxy hxy))
    (rTrans hside pFlatL
      (rTrans hside pPerm
        (rTrans hside pFlatR (rAddCongR hside (.mul x x) (rSymm hside hyy)))))

/-- Certified `2 * x * y ≤ x^2 + y^2` inside `ringCtx` for ANY `x, y` (`maxVarTerm < 12`, `16` fresh)! -/
def rTwoMulLeSqSum {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (x y : Term) (hx : maxVarTerm x < 12) (hy : maxVarTerm y < 12)
    (hfresh16 : ∀ q ∈ side, 16 ∉ freeVarsNNF q) :
    CertRW (leFormW 15 (.add (.mul x y) (.mul x y)) (.add (.mul x x) (.mul y y)) :: side) :=
  let goal := leFormW 15 (.add (.mul x y) (.mul x y)) (.add (.mul x x) (.mul y y))
  let sRes := goal :: side
  have hsRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  have hxy15 : maxVarTerm (.add (.mul x y) (.mul x y)) < 15 :=
    Nat.max_lt.mpr ⟨max_lt12_15 hx hy, max_lt12_15 hx hy⟩
  have hsq15 : maxVarTerm (.add (.mul x x) (.mul y y)) < 15 :=
    Nat.max_lt.mpr ⟨max_lt12_15 hx hx, max_lt12_15 hy hy⟩
  let sC1 := .neq (.add x (.var 16)) y :: sRes
  have hsC1 : noShadowSeq sC1 := noShadowSeq_cons_of rfl hsRes
  have hrC1 : HasRing sC1 := hasRing_cons (hasRing_cons hr)
  let pEq1 := rPairSqEq hsC1 hrC1 x y (.var 16) (lt12_20 hx) (lt12_20 hy) (by decide) (rLitHyp0 hsRes)
  let pC1Body : CertRW sC1 :=
    rDropDupHead1 hsC1 (rExLe15 hsC1 (.mul (.var 16) (.var 16)) hxy15 hsq15 pEq1)
  let sC2 := .neq (.add y (.succ (.var 16))) x :: sRes
  have hsC2 : noShadowSeq sC2 := noShadowSeq_cons_of rfl hsRes
  have hrC2 : HasRing sC2 := hasRing_cons (hasRing_cons hr)
  let sv := Term.succ (.var 16)
  let pEq2a := rPairSqEq hsC2 hrC2 y x sv (lt12_20 hy) (lt12_20 hx) (by decide) (rLitHyp0 hsRes)
  let pEq2 : CertRW (.eq (.add (.add (.mul x y) (.mul x y)) (.mul sv sv)) (.add (.mul x x) (.mul y y)) :: sC2) :=
    rTrans hsC2
      (rAddCongL hsC2 (.mul sv sv) (rAddCong hsC2 (rMulComm hsC2 hrC2 x y (lt12_20 hx)) (rMulComm hsC2 hrC2 x y (lt12_20 hx))))
      (rTrans hsC2 pEq2a (rAddComm hsC2 hrC2 (.mul y y) (.mul x x) (Nat.max_lt.mpr ⟨lt12_20 hy, lt12_20 hy⟩)))
  let pC2Body : CertRW sC2 :=
    rDropDupHead1 hsC2 (rExLe15 hsC2 (.mul sv sv) hxy15 hsq15 pEq2)
  have h16_sRes : ∀ q ∈ sRes, 16 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · exact not_mem_freeVarsNNF_leFormW (by decide) (lt15_16 hxy15) (lt15_16 hsq15)
    · exact hfresh16 q ht
  rLeOrLtCases hsRes (hasRing_cons hr) (lt12_15 hx) (lt12_15 hy) h16_sRes pC1Body pC2Body

/-! ## Part 7: All 12 Certified E11 & D4 Budget Theorems (Inside `ringCtx` & Standalone!) -/

/-! ### Group A: E11 Three-Cover Budget & Coarse-to-Fine `L^2` Replication Invariant -/

/-- **Budget 1:** `349 + 350 + 32 = 731`. -/
def e11ThreeCoverSumForm : NNFForm :=
  .eq (.add (.add (binTerm 349) (binTerm 350)) (binTerm 32)) (binTerm 731)

def certE11ThreeCoverSumInRing : CertRW (e11ThreeCoverSumForm :: ringCtx) :=
  rTrans noShadowSeq_ringCtx
    (rAddCongL noShadowSeq_ringCtx (binTerm 32) (certBinAdd noShadowSeq_ringCtx hasRing_self 349 350))
    (certBinAdd noShadowSeq_ringCtx hasRing_self 699 32)

def certE11ThreeCoverSum : CertRW [e11ThreeCoverSumForm] :=
  certDischargeRingCtx rfl certE11ThreeCoverSumInRing

/-- **Budget 2:** `2 * 731 < 2048` (`∃ w, 2 * 731 + S(w) = 2048`). -/
def e11ThreeCoverLtHalfForm : NNFForm :=
  ltFormW 15 (.mul (binTerm 2) (binTerm 731)) (binTerm 2048)

def certE11ThreeCoverLtHalfInRing : CertRW (e11ThreeCoverLtHalfForm :: ringCtx) :=
  let hProd : CertRW (.eq (.mul (binTerm 2) (binTerm 731)) (binTerm 1462) :: ringCtx) :=
    certBinMul noShadowSeq_ringCtx hasRing_self 2 731
  let hAdd : CertRW (.eq (.add (.mul (binTerm 2) (binTerm 731)) (.succ (binTerm 585))) (binTerm 2048) :: ringCtx) :=
    rTrans noShadowSeq_ringCtx
      (rAddCong noShadowSeq_ringCtx hProd (certBinSucc noShadowSeq_ringCtx hasRing_self 585))
      (certBinAdd noShadowSeq_ringCtx hasRing_self 1462 586)
  certExNumIntro 15 (.eq (.add (.mul (binTerm 2) (binTerm 731)) (.succ (.var 15))) (binTerm 2048))
    (binTerm 585) rfl rfl noShadowSeq_ringCtx
    (certCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 2) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 731) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 2048) by rw [termVars_binTerm]; simp)]) hAdd)

def certE11ThreeCoverLtHalf : CertRW [e11ThreeCoverLtHalfForm] :=
  certDischargeRingCtx rfl certE11ThreeCoverLtHalfInRing

/-- **Budget 3 (General Universal `L^2` Density-Cap Replication):**
    `∀ den num L T s, den * s ≤ num * (T * T) → den * ((L * L) * s) ≤ num * ((L * T) * (L * T))`. -/
def coarseToFineGeneralForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4]
    (.or (notLeFormW 13 (.mul (.var 0) (.var 4)) (.mul (.var 1) (.mul (.var 3) (.var 3))))
         (leFormW 15 (.mul (.var 0) (.mul (.mul (.var 2) (.var 2)) (.var 4)))
                     (.mul (.var 1) (.mul (.mul (.var 2) (.var 3)) (.mul (.var 2) (.var 3))))))

/-- Reusable `L^2` replication builder for ANY `den, num, L, T, s` (`maxVarTerm < 12`). -/
def rCoarseToFineBody (den num L T s : Term)
    (hden : maxVarTerm den < 12) (hnum : maxVarTerm num < 12)
    (hL : maxVarTerm L < 12) (hT : maxVarTerm T < 12) (hs : maxVarTerm s < 12) :
    CertRW (.or (notLeFormW 13 (.mul den s) (.mul num (.mul T T)))
                (leFormW 15 (.mul den (.mul (.mul L L) s))
                            (.mul num (.mul (.mul L T) (.mul L T)))) :: ringCtx) :=
  let concl := leFormW 15 (.mul den (.mul (.mul L L) s)) (.mul num (.mul (.mul L T) (.mul L T)))
  let prem := notLeFormW 13 (.mul den s) (.mul num (.mul T T))
  let s1 := concl :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s2 := .neq (.add (.mul den s) (.var 13)) (.mul num (.mul T T)) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons hasRing_self)
  let hHyp : CertRW (.eq (.add (.mul den s) (.var 13)) (.mul num (.mul T T)) :: s2) := rLitHyp0 hs1
  let LL := Term.mul L L
  let TT := Term.mul T T
  let LT := Term.mul L T
  have hLL : maxVarTerm LL < 20 := by simp [LL, maxVarTerm]; omega
  have hTT : maxVarTerm TT < 20 := by simp [TT, maxVarTerm]; omega
  -- `(L * L) * (T * T) = (L * T) * (L * T)`
  let hSq : CertRW (.eq (.mul LL TT) (.mul LT LT) :: s2) :=
    rTrans hs2 (rMulAssoc hs2 hr2 L L TT (by omega) (by omega))
      (rTrans hs2 (rMulCongR hs2 L (rMulLeftComm hs2 hr2 L T T (by omega) (by omega)))
        (rSymm hs2 (rMulAssoc hs2 hr2 L T LT (by omega) (by omega))))
  -- `den * ((L * L) * s) + (L * L) * v13 = (L * L) * (den * s + v13) = (L * L) * (num * TT) = num * (LT * LT)`
  let hEq : CertRW (.eq (.add (.mul den (.mul LL s)) (.mul LL (.var 13))) (.mul num (.mul LT LT)) :: s2) :=
    rTrans hs2 (rAddCongL hs2 (.mul LL (.var 13)) (rMulLeftComm hs2 hr2 den LL s (by omega) hLL))
      (rTrans hs2 (rSymm hs2 (rMulLDist hs2 hr2 LL (.mul den s) (.var 13) hLL (by simp [maxVarTerm]; omega)))
        (rTrans hs2 (rMulCongR hs2 LL hHyp)
          (rTrans hs2 (rMulLeftComm hs2 hr2 LL num TT hLL (by omega))
            (rMulCongR hs2 num hSq))))
  have hSubClean : ∀ (t : Term), maxVarTerm t < 12 → substTerm 15 (.mul LL (.var 13)) t = t :=
    fun t ht => substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  let pEx : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add (.mul den (.mul LL s)) (.var 15)) (.mul num (.mul LT LT)))
      (.mul LL (.var 13)) rfl rfl hs2
      (certCast (by
        simp [substNNF, substTerm, LL, LT,
          hSubClean den hden, hSubClean num hnum, hSubClean L hL, hSubClean T hT, hSubClean s hs]) hEq)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs2 pEx
  have h13_s1 : ∀ q ∈ s1, 13 ∉ freeVarsNNF q := by
    intro q hq
    simp only [s1, concl, List.mem_cons] at hq
    rcases hq with rfl | ht
    · exact not_mem_freeVarsNNF_leFormW (by decide) (by simp [maxVarTerm]; omega) (by simp [maxVarTerm]; omega)
    · exact ringCtx_freeVars_nil q ht 13
  let pAll : CertRW (prem :: s1) :=
    let pSub : CertRW (substNNF 13 (.var 13) (.neq (.add (.mul den s) (.var 13)) (.mul num TT)) :: s1) :=
      certCast (by rw [substNNF_self]) pBody
    mkAllNum 13 (.neq (.add (.mul den s) (.var 13)) (.mul num TT)) 13
      (freeForTermNNF_self 13 _) h13_s1 (by simp [freeVarsNNF]) rfl hs1 pSub
  rPackOr2 rfl rfl noShadowSeq_ringCtx pAll

def certCoarseToFineGeneralInRing : CertRW (coarseToFineGeneralForm :: ringCtx) :=
  rWrapAllVars [0, 1, 2, 3, 4] _ (by decide) rfl
    (rCoarseToFineBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
      (by decide) (by decide) (by decide) (by decide) (by decide))

def certCoarseToFineGeneral : CertRW [coarseToFineGeneralForm] :=
  certDischargeRingCtx rfl certCoarseToFineGeneralInRing

/-- **Budget 4 (Exact E11 `350/2048` Coarse-to-Fine `L^2` Replication Invariant):**
    `∀ L T s, 2048 * s ≤ 350 * (T * T) → 2048 * ((L * L) * s) ≤ 350 * ((L * T) * (L * T))`. -/
def e11CoarseToFine350Form : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (notLeFormW 13 (.mul (binTerm 2048) (.var 2)) (.mul (binTerm 350) (.mul (.var 1) (.var 1))))
         (leFormW 15 (.mul (binTerm 2048) (.mul (.mul (.var 0) (.var 0)) (.var 2)))
                     (.mul (binTerm 350) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))))

def certE11CoarseToFine350InRing : CertRW (e11CoarseToFine350Form :: ringCtx) :=
  rWrapAllVars [0, 1, 2] _ (by decide) rfl
    (rCoarseToFineBody (binTerm 2048) (binTerm 350) (.var 0) (.var 1) (.var 2)
      (by rw [maxVarTerm_binTerm]; omega) (by rw [maxVarTerm_binTerm]; omega)
      (by decide) (by decide) (by decide))

def certE11CoarseToFine350 : CertRW [e11CoarseToFine350Form] :=
  certDischargeRingCtx rfl certE11CoarseToFine350InRing

/-! ### Group B: D4 Half-Radius `9K ≤ 4m` & Quarter-Out `18P ≤ 13N` / `24P ≤ 17N` -/

/-- **Budget 5 (`W1b` / `Tree3D4HalfRadiusLoss`):**
    `∀ miss k m, miss + (k + k) = m → m ≤ 9 * miss → 9 * k ≤ 4 * m`. -/
def d4HalfRadius9K4MForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (.neq (.add (.var 0) (.add (.var 1) (.var 1))) (.var 2))
         (.or (notLeFormW 13 (.var 2) (.mul (binTerm 9) (.var 0)))
              (leFormW 15 (.mul (binTerm 9) (.var 1)) (.mul (binTerm 4) (.var 2)))))

def certD4HalfRadius9K4MInRing : CertRW (d4HalfRadius9K4MForm :: ringCtx) :=
  let miss := Term.var 0
  let k := Term.var 1
  let m := Term.var 2
  let t9 := binTerm 9
  let t4 := binTerm 4
  let t8 := binTerm 8
  let t1 := binTerm 1
  let prem1 := NNFForm.neq (.add miss (.add k k)) m
  let prem2 := notLeFormW 13 m (.mul t9 miss)
  let concl := leFormW 15 (.mul t9 k) (.mul t4 m)
  let s1 := prem1 :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s2 := .neq (.add m (.var 13)) (.mul t9 miss) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons hasRing_self)
  let hM : CertRW (.eq (.add miss (.add k k)) m :: s2) := rLitHyp1 rfl noShadowSeq_ringCtx
  let hLe : CertRW (.eq (.add m (.var 13)) (.mul t9 miss) :: s2) := rLitHyp0 hs1
  have ht9 : maxVarTerm t9 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht4 : maxVarTerm t4 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht8 : maxVarTerm t8 < 20 := by rw [maxVarTerm_binTerm]; omega
  -- `9 * miss + (9 * k + 9 * k) = 9 * (miss + (k + k)) = 9 * m = m + (4 * m + 4 * m)`
  let h9eq18 : CertRW (.eq (.mul t9 m) (.add m (.add (.mul t4 m) (.mul t4 m))) :: s2) :=
    let h18 : CertRW (.eq t9 (.add t1 (.add t4 t4)) :: s2) :=
      rSymm hs2 (rTrans hs2 (rAddCongR hs2 t1 (certBinAdd hs2 hr2 4 4)) (certBinAdd hs2 hr2 1 8))
    rTrans hs2 (rMulCongL hs2 m h18)
      (rTrans hs2 (rMulRDist hs2 hr2 t1 (.add t4 t4) m (by rw [maxVarTerm_binTerm]; omega)
          (by simp [maxVarTerm, t4, maxVarTerm_binTerm]) (by decide))
        (rAddCong hs2 (rMulOneL hs2 hr2 m) (rMulRDist hs2 hr2 t4 t4 m ht4 ht4 (by decide))))
  let hCancelArg : CertRW (.eq (.add m (.add (.add (.mul t9 k) (.mul t9 k)) (.var 13)))
                               (.add m (.add (.mul t4 m) (.mul t4 m))) :: s2) :=
    let hL : CertRW (.eq (.add m (.add (.add (.mul t9 k) (.mul t9 k)) (.var 13)))
                         (.add (.add m (.var 13)) (.add (.mul t9 k) (.mul t9 k))) :: s2) :=
      rTrans hs2 (rAddCongR hs2 m (rAddComm hs2 hr2 (.add (.mul t9 k) (.mul t9 k)) (.var 13)
          (by simp [maxVarTerm, t9, k, maxVarTerm_binTerm])))
        (rSymm hs2 (rAddAssoc hs2 hr2 m (.var 13) (.add (.mul t9 k) (.mul t9 k)) (by decide) (by decide)))
    let hMul9 : CertRW (.eq (.add (.mul t9 miss) (.add (.mul t9 k) (.mul t9 k))) (.mul t9 m) :: s2) :=
      rTrans hs2 (rAddCongR hs2 (.mul t9 miss) (rSymm hs2 (rMulLDist hs2 hr2 t9 k k ht9 (by decide))))
        (rTrans hs2 (rSymm hs2 (rMulLDist hs2 hr2 t9 miss (.add k k) ht9 (by decide)))
          (rMulCongR hs2 t9 hM))
    rTrans hs2 hL (rTrans hs2 (rAddCongL hs2 (.add (.mul t9 k) (.mul t9 k)) hLe)
      (rTrans hs2 hMul9 h9eq18))
  let hDouble : CertRW (.eq (.add (.add (.mul t9 k) (.mul t9 k)) (.var 13))
                            (.add (.mul t4 m) (.mul t4 m)) :: s2) :=
    rAddCancelL hs2 hr2
      (by simp [maxVarTerm, t9, k, maxVarTerm_binTerm])
      (by simp [maxVarTerm, t4, m, maxVarTerm_binTerm]) hCancelArg
  have hfresh16 : ∀ q ∈ s2, 16 ∉ freeVarsNNF q := by
    intro q hq
    simp only [s2, s1, prem1, List.mem_cons] at hq
    rcases hq with rfl | rfl | ht
    · simp [freeVarsNNF, termVars, m, miss, t9, termVars_binTerm]
    · simp [freeVarsNNF, termVars, m, miss, k]
    · exact ringCtx_freeVars_nil q ht 16
  let pConcl : CertRW (concl :: s2) :=
    rLeCancelTwo hs2 hr2 (.mul t9 k) (.mul t4 m) (.var 13)
      (by simp [maxVarTerm, t9, k, maxVarTerm_binTerm])
      (by simp [maxVarTerm, t4, m, maxVarTerm_binTerm])
      (by decide) hfresh16 hDouble
  have h13_conclS1 : ∀ q ∈ concl :: s1, 13 ∉ freeVarsNNF q := by
    intro q hq
    simp only [s1, prem1, concl, List.mem_cons] at hq
    rcases hq with rfl | rfl | ht
    · simp [freeVarsNNF, termVars, t9, t4, k, m, termVars_binTerm]
    · simp [freeVarsNNF, termVars, miss, k, m]
    · exact ringCtx_freeVars_nil q ht 13
  let pAll2 : CertRW (prem2 :: concl :: s1) :=
    let pSub : CertRW (substNNF 13 (.var 13) (.neq (.add m (.var 13)) (.mul t9 miss)) :: concl :: s1) :=
      certCast (by rw [substNNF_self]) (rSwap2 rfl rfl hs1 pConcl)
    mkAllNum 13 (.neq (.add m (.var 13)) (.mul t9 miss)) 13
      (freeForTermNNF_self 13 _) h13_conclS1 (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl hs1) pSub
  let pOrInner : CertRW (.or prem2 concl :: prem1 :: ringCtx) := rPackOr2 rfl rfl hs1 pAll2
  let pBody : CertRW (.or prem1 (.or prem2 concl) :: ringCtx) :=
    rPackOr2 rfl rfl noShadowSeq_ringCtx (rSwap2 rfl rfl noShadowSeq_ringCtx pOrInner)
  rWrapAllVars [0, 1, 2] _ (by decide) rfl pBody

def certD4HalfRadius9K4M : CertRW [d4HalfRadius9K4MForm] :=
  certDischargeRingCtx rfl certD4HalfRadius9K4MInRing

/-- **Budget 5b (`12K ≤ 5m`, matching D4 half-radius `12 K_s(1/2) ≤ 5 m_s`):**
    `∀ miss k m, miss + (k + k) = m → m ≤ 6 * miss → 12 * k ≤ 5 * m`. -/
def d4HalfRadius12K5MForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (.neq (.add (.var 0) (.add (.var 1) (.var 1))) (.var 2))
         (.or (notLeFormW 13 (.var 2) (.mul (binTerm 6) (.var 0)))
              (leFormW 15 (.mul (binTerm 12) (.var 1)) (.mul (binTerm 5) (.var 2)))))

def certD4HalfRadius12K5MInRing : CertRW (d4HalfRadius12K5MForm :: ringCtx) :=
  let miss := Term.var 0; let k := Term.var 1; let m := Term.var 2
  let t6 := binTerm 6; let t12 := binTerm 12; let t5 := binTerm 5; let t1 := binTerm 1
  let prem1 := NNFForm.neq (.add miss (.add k k)) m
  let prem2 := notLeFormW 13 m (.mul t6 miss)
  let concl := leFormW 15 (.mul t12 k) (.mul t5 m)
  let s1 := prem1 :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s2 := .neq (.add m (.var 13)) (.mul t6 miss) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons hasRing_self)
  let hM : CertRW (.eq (.add miss (.add k k)) m :: s2) := rLitHyp1 rfl noShadowSeq_ringCtx
  let hLe : CertRW (.eq (.add m (.var 13)) (.mul t6 miss) :: s2) := rLitHyp0 hs1
  have ht6 : maxVarTerm t6 < 20 := by rw [maxVarTerm_binTerm]; omega
  have ht5 : maxVarTerm t5 < 20 := by rw [maxVarTerm_binTerm]; omega
  -- `6 * m = (1 + 5) * m = m + 5 * m`
  let h6m : CertRW (.eq (.mul t6 m) (.add m (.mul t5 m)) :: s2) :=
    rTrans hs2 (rMulCongL hs2 m (rSymm hs2 (certBinAdd hs2 hr2 1 5)))
      (rTrans hs2 (rMulRDist hs2 hr2 t1 t5 m (by rw [maxVarTerm_binTerm]; omega) ht5 (by decide))
        (rAddCongL hs2 (.mul t5 m) (rMulOneL hs2 hr2 m)))
  -- `12 * k = (6 + 6) * k = 6 * k + 6 * k`
  let h12k : CertRW (.eq (.mul t12 k) (.add (.mul t6 k) (.mul t6 k)) :: s2) :=
    rTrans hs2 (rMulCongL hs2 k (rSymm hs2 (certBinAdd hs2 hr2 6 6)))
      (rMulRDist hs2 hr2 t6 t6 k ht6 ht6 (by decide))
  -- `m + (12 * k + v13) = (m + v13) + (6*k + 6*k) = 6*miss + 6*(k+k) = 6*m = m + 5*m`
  let hCancelArg : CertRW (.eq (.add m (.add (.mul t12 k) (.var 13))) (.add m (.mul t5 m)) :: s2) :=
    let hL := rTrans hs2 (rAddCongR hs2 m (rAddComm hs2 hr2 (.mul t12 k) (.var 13)
        (by simp [maxVarTerm, t12, k, maxVarTerm_binTerm])))
      (rSymm hs2 (rAddAssoc hs2 hr2 m (.var 13) (.mul t12 k) (by decide) (by decide)))
    let hMid := rAddCong hs2 hLe h12k
    let hMul6 := rTrans hs2 (rAddCongR hs2 (.mul t6 miss) (rSymm hs2 (rMulLDist hs2 hr2 t6 k k ht6 (by decide))))
      (rTrans hs2 (rSymm hs2 (rMulLDist hs2 hr2 t6 miss (.add k k) ht6 (by decide)))
        (rMulCongR hs2 t6 hM))
    rTrans hs2 hL (rTrans hs2 hMid (rTrans hs2 hMul6 h6m))
  let hEq : CertRW (.eq (.add (.mul t12 k) (.var 13)) (.mul t5 m) :: s2) :=
    rAddCancelL hs2 hr2
      (by simp [maxVarTerm, t12, k, maxVarTerm_binTerm])
      (by simp [maxVarTerm, t5, m, maxVarTerm_binTerm]) hCancelArg
  let pConcl : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add (.mul t12 k) (.var 15)) (.mul t5 m)) (.var 13) rfl rfl hs2
      (certCast (by
        simp [substNNF, substTerm, k, m, t12, t5,
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 12) by rw [termVars_binTerm]; simp),
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 5) by rw [termVars_binTerm]; simp)]) hEq)
  have h13_conclS1 : ∀ q ∈ concl :: s1, 13 ∉ freeVarsNNF q := by
    intro q hq
    simp only [s1, prem1, concl, List.mem_cons] at hq
    rcases hq with rfl | rfl | ht
    · simp [freeVarsNNF, termVars, t12, t5, k, m, termVars_binTerm]
    · simp [freeVarsNNF, termVars, miss, k, m]
    · exact ringCtx_freeVars_nil q ht 13
  let pAll2 : CertRW (prem2 :: concl :: s1) :=
    let pSub : CertRW (substNNF 13 (.var 13) (.neq (.add m (.var 13)) (.mul t6 miss)) :: concl :: s1) :=
      certCast (by rw [substNNF_self]) (rSwap2 rfl rfl hs1 pConcl)
    mkAllNum 13 (.neq (.add m (.var 13)) (.mul t6 miss)) 13
      (freeForTermNNF_self 13 _) h13_conclS1 (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl hs1) pSub
  let pOrInner : CertRW (.or prem2 concl :: prem1 :: ringCtx) := rPackOr2 rfl rfl hs1 pAll2
  let pBody : CertRW (.or prem1 (.or prem2 concl) :: ringCtx) :=
    rPackOr2 rfl rfl noShadowSeq_ringCtx (rSwap2 rfl rfl noShadowSeq_ringCtx pOrInner)
  rWrapAllVars [0, 1, 2] _ (by decide) rfl pBody

def certD4HalfRadius12K5M : CertRW [d4HalfRadius12K5MForm] :=
  certDischargeRingCtx rfl certD4HalfRadius12K5MInRing

/-- **Parametric Quarter-Out Combinator (`rQuarterOutParam`):**
    For ANY `c, d : Nat`, proves inside `ringCtx`:
    `∀ k n p, (c * k ≤ d * n) → (p + p ≤ n + k) → ((c + c) * p ≤ (c + d) * n)`! -/
def quarterOutParamForm (c d : Nat) : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (notLeFormW 13 (.mul (binTerm c) (.var 0)) (.mul (binTerm d) (.var 1)))
         (.or (notLeFormW 14 (.add (.var 2) (.var 2)) (.add (.var 1) (.var 0)))
              (leFormW 15 (.mul (binTerm (c + c)) (.var 2)) (.mul (binTerm (c + d)) (.var 1)))))

def certQuarterOutParamInRing (c d : Nat) : CertRW (quarterOutParamForm c d :: ringCtx) :=
  let k := Term.var 0
  let n := Term.var 1
  let p := Term.var 2
  let tc := binTerm c
  let td := binTerm d
  let t2c := binTerm (c + c)
  let tcd := binTerm (c + d)
  let prem1 := notLeFormW 13 (.mul tc k) (.mul td n)
  let prem2 := notLeFormW 14 (.add p p) (.add n k)
  let concl := leFormW 15 (.mul t2c p) (.mul tcd n)
  let s1 := concl :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s2 := .neq (.add (.mul tc k) (.var 13)) (.mul td n) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let s3 := .neq (.add (.add p p) (.var 14)) (.add n k) :: s2
  have hs3 : noShadowSeq s3 := noShadowSeq_cons_of rfl hs2
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add (.mul tc k) (.var 13)) (.mul td n) :: s3) := rLitHyp1 rfl hs1
  let h2 : CertRW (.eq (.add (.add p p) (.var 14)) (.add n k) :: s3) := rLitHyp0 hs2
  have htc : maxVarTerm tc < 20 := by rw [maxVarTerm_binTerm]; omega
  have htd : maxVarTerm td < 20 := by rw [maxVarTerm_binTerm]; omega
  let wit := Term.add (.mul tc (.var 14)) (.var 13)
  -- `(c + c) * p + (c * v14 + v13) = (c * (p + p) + c * v14) + v13 = c * ((p+p) + v14) + v13 = (c*n + c*k) + v13 = c*n + d*n = (c+d)*n`
  let h2cEq : CertRW (.eq (.mul t2c p) (.mul tc (.add p p)) :: s3) :=
    rTrans hs3 (rMulCongL hs3 p (rSymm hs3 (certBinAdd hs3 hr3 c c)))
      (rTrans hs3 (rMulRDist hs3 hr3 tc tc p htc htc (by decide))
        (rSymm hs3 (rMulLDist hs3 hr3 tc p p htc (by decide))))
  let hcdEq : CertRW (.eq (.add (.mul tc n) (.mul td n)) (.mul tcd n) :: s3) :=
    rTrans hs3 (rSymm hs3 (rMulRDist hs3 hr3 tc td n htc htd (by decide)))
      (rMulCongL hs3 n (certBinAdd hs3 hr3 c d))
  let hGoal : CertRW (.eq (.add (.mul t2c p) wit) (.mul tcd n) :: s3) :=
    rTrans hs3 (rAddCongL hs3 wit h2cEq)
      (rTrans hs3 (rSymm hs3 (rAddAssoc hs3 hr3 (.mul tc (.add p p)) (.mul tc (.var 14)) (.var 13)
          (by simp [maxVarTerm, tc, p, maxVarTerm_binTerm]) (by simp [maxVarTerm, tc, maxVarTerm_binTerm])))
        (rTrans hs3 (rAddCongL hs3 (.var 13)
          (rTrans hs3 (rSymm hs3 (rMulLDist hs3 hr3 tc (.add p p) (.var 14) htc (by decide)))
            (rTrans hs3 (rMulCongR hs3 tc h2)
              (rMulLDist hs3 hr3 tc n k htc (by decide)))))
          (rTrans hs3 (rAddAssoc hs3 hr3 (.mul tc n) (.mul tc k) (.var 13)
              (by simp [maxVarTerm, tc, n, maxVarTerm_binTerm]) (by simp [maxVarTerm, tc, k, maxVarTerm_binTerm]))
            (rTrans hs3 (rAddCongR hs3 (.mul tc n) h1) hcdEq))))
  let pEx : CertRW (concl :: s3) :=
    certExNumIntro 15 (.eq (.add (.mul t2c p) (.var 15)) (.mul tcd n)) wit rfl rfl hs3
      (certCast (by
        simp [substNNF, substTerm, p, n, t2c, tcd,
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm (c + c)) by rw [termVars_binTerm]; simp),
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm (c + d)) by rw [termVars_binTerm]; simp)]) hGoal)
  let pBody3 : CertRW s3 :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs3 pEx
  have h14_s2 : ∀ q ∈ s2, 14 ∉ freeVarsNNF q := by
    intro q hq
    simp only [s2, s1, concl, List.mem_cons] at hq
    rcases hq with rfl | rfl | ht
    · simp [freeVarsNNF, termVars, tc, td, k, n, termVars_binTerm]
    · simp [freeVarsNNF, termVars, t2c, tcd, p, n, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 14
  let pAll2 : CertRW (prem2 :: s2) :=
    let pSub : CertRW (substNNF 14 (.var 14) (.neq (.add (.add p p) (.var 14)) (.add n k)) :: s2) :=
      certCast (by rw [substNNF_self]) pBody3
    mkAllNum 14 (.neq (.add (.add p p) (.var 14)) (.add n k)) 14
      (freeForTermNNF_self 14 _) h14_s2 (by simp [freeVarsNNF]) rfl hs2 pSub
  have h13_prem2S1 : ∀ q ∈ prem2 :: s1, 13 ∉ freeVarsNNF q := by
    intro q hq
    simp only [s1, prem2, concl, List.mem_cons] at hq
    rcases hq with rfl | rfl | ht
    · simp [freeVarsNNF, termVars, p, n, k]
    · simp [freeVarsNNF, termVars, t2c, tcd, p, n, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 13
  let pAll1 : CertRW (prem1 :: prem2 :: s1) :=
    let pSub : CertRW (substNNF 13 (.var 13) (.neq (.add (.mul tc k) (.var 13)) (.mul td n)) :: prem2 :: s1) :=
      certCast (by rw [substNNF_self]) (rSwap2 rfl rfl hs1 pAll2)
    mkAllNum 13 (.neq (.add (.mul tc k) (.var 13)) (.mul td n)) 13
      (freeForTermNNF_self 13 _) h13_prem2S1 (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl hs1) pSub
  let pMove : CertRW (prem2 :: concl :: prem1 :: ringCtx) :=
    certWk (fun f hf => by
      simp only [s1, List.mem_cons] at hf
      rcases hf with rfl | rfl | rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pAll1
  let pIn : CertRW (.or prem2 concl :: prem1 :: ringCtx) :=
    rPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pMove
  let pBody : CertRW (.or prem1 (.or prem2 concl) :: ringCtx) :=
    rPackOr2 rfl rfl noShadowSeq_ringCtx (rSwap2 rfl rfl noShadowSeq_ringCtx pIn)
  rWrapAllVars [0, 1, 2] _ (by decide) rfl pBody

/-- **Budget 6 (`18P ≤ 13N`):** `∀ k n p, 9 * k ≤ 4 * n → p + p ≤ n + k → 18 * p ≤ 13 * n`. -/
abbrev d4QuarterOut18P13NForm : NNFForm := quarterOutParamForm 9 4

def certD4QuarterOut18P13NInRing : CertRW (d4QuarterOut18P13NForm :: ringCtx) :=
  certQuarterOutParamInRing 9 4

def certD4QuarterOut18P13N : CertRW [d4QuarterOut18P13NForm] :=
  certDischargeRingCtx rfl certD4QuarterOut18P13NInRing

/-- **Budget 7 (`24P ≤ 17N`, `12 K_s(1/2) ≤ 5 m_s` → `24 P_same ≤ 17`):**
    `∀ k n p, 12 * k ≤ 5 * n → p + p ≤ n + k → 24 * p ≤ 17 * n`. -/
abbrev d4QuarterOut24P17NForm : NNFForm := quarterOutParamForm 12 5

def certD4QuarterOut24P17NInRing : CertRW (d4QuarterOut24P17NForm :: ringCtx) :=
  certQuarterOutParamInRing 12 5

def certD4QuarterOut24P17N : CertRW [d4QuarterOut24P17NForm] :=
  certDischargeRingCtx rfl certD4QuarterOut24P17NInRing

/-! ### Group C: D4 Mismatch Margins (`6*13 < 256`, `7*15 < 148`, `148 < 350`) & 5-Term Cauchy-Schwarz -/

/-- **Budget 8:** `6 * 13 < 256` (`13/256 < 1/6`). -/
def d4Mismatch6x13Lt256Form : NNFForm :=
  ltFormW 15 (.mul (binTerm 6) (binTerm 13)) (binTerm 256)

def certD4Mismatch6x13Lt256InRing : CertRW (d4Mismatch6x13Lt256Form :: ringCtx) :=
  let hProd := certBinMul noShadowSeq_ringCtx hasRing_self 6 13
  let hAdd : CertRW (.eq (.add (.mul (binTerm 6) (binTerm 13)) (.succ (binTerm 177))) (binTerm 256) :: ringCtx) :=
    rTrans noShadowSeq_ringCtx
      (rAddCong noShadowSeq_ringCtx hProd (certBinSucc noShadowSeq_ringCtx hasRing_self 177))
      (certBinAdd noShadowSeq_ringCtx hasRing_self 78 178)
  certExNumIntro 15 (.eq (.add (.mul (binTerm 6) (binTerm 13)) (.succ (.var 15))) (binTerm 256))
    (binTerm 177) rfl rfl noShadowSeq_ringCtx
    (certCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 6) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 13) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 256) by rw [termVars_binTerm]; simp)]) hAdd)

def certD4Mismatch6x13Lt256 : CertRW [d4Mismatch6x13Lt256Form] :=
  certDischargeRingCtx rfl certD4Mismatch6x13Lt256InRing

/-- **Budget 9:** `7 * 15 < 148`. -/
def d4Mismatch7x15Lt148Form : NNFForm :=
  ltFormW 15 (.mul (binTerm 7) (binTerm 15)) (binTerm 148)

def certD4Mismatch7x15Lt148InRing : CertRW (d4Mismatch7x15Lt148Form :: ringCtx) :=
  let hProd := certBinMul noShadowSeq_ringCtx hasRing_self 7 15
  let hAdd : CertRW (.eq (.add (.mul (binTerm 7) (binTerm 15)) (.succ (binTerm 42))) (binTerm 148) :: ringCtx) :=
    rTrans noShadowSeq_ringCtx
      (rAddCong noShadowSeq_ringCtx hProd (certBinSucc noShadowSeq_ringCtx hasRing_self 42))
      (certBinAdd noShadowSeq_ringCtx hasRing_self 105 43)
  certExNumIntro 15 (.eq (.add (.mul (binTerm 7) (binTerm 15)) (.succ (.var 15))) (binTerm 148))
    (binTerm 42) rfl rfl noShadowSeq_ringCtx
    (certCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 7) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 15) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 148) by rw [termVars_binTerm]; simp)]) hAdd)

def certD4Mismatch7x15Lt148 : CertRW [d4Mismatch7x15Lt148Form] :=
  certDischargeRingCtx rfl certD4Mismatch7x15Lt148InRing

/-- **Budget 10:** `148 < 350`. -/
def d4Mismatch148Lt350Form : NNFForm :=
  ltFormW 15 (binTerm 148) (binTerm 350)

def certD4Mismatch148Lt350InRing : CertRW (d4Mismatch148Lt350Form :: ringCtx) :=
  certBinLt noShadowSeq_ringCtx hasRing_self 148 350 (by omega)

def certD4Mismatch148Lt350 : CertRW [d4Mismatch148Lt350Form] :=
  certDischargeRingCtx rfl certD4Mismatch148Lt350InRing

/-- Right-associated sum of 5 terms `a + (b + (c + (d + e)))`. -/
def sum5 (a b c d e : Term) : Term :=
  .add a (.add b (.add c (.add d e)))

/-- Sum of 5 squares `a^2 + (b^2 + (c^2 + (d^2 + e^2)))`. -/
def sumSq5 (a b c d e : Term) : Term :=
  .add (.mul a a) (.add (.mul b b) (.add (.mul c c) (.add (.mul d d) (.mul e e))))

/-- **Budget 11 (5-Term Cauchy-Schwarz / Zero-Frequency Atom Bound `∑ A_i ≥ 1/5`):**
    `∀ a b c d e, (a + b + c + d + e)^2 ≤ 5 * (a^2 + b^2 + c^2 + d^2 + e^2)`! -/
def d4CauchySchwarz5Form : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4]
    (leFormW 15 (.mul (sum5 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
                      (sum5 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)))
                (.mul (binTerm 5) (sumSq5 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))))

/-- Helper: expand `t * sumList [x0, x1, x2, x3, x4] = sumList [t*x0, t*x1, t*x2, t*x3, t*x4]`. -/
private def rMulSum5 (t x0 x1 x2 x3 x4 : Term)
    (ht : maxVarTerm t < 20) (h0 : maxVarTerm x0 < 20) (h1 : maxVarTerm x1 < 20)
    (h2 : maxVarTerm x2 < 20) (h3 : maxVarTerm x3 < 20) :
    CertRW (.eq (.mul t (sum5 x0 x1 x2 x3 x4))
                (sum5 (.mul t x0) (.mul t x1) (.mul t x2) (.mul t x3) (.mul t x4)) :: ringCtx) :=
  rTrans noShadowSeq_ringCtx (rMulLDist noShadowSeq_ringCtx hasRing_self t x0 (.add x1 (.add x2 (.add x3 x4))) ht h0)
    (rAddCongR noShadowSeq_ringCtx (.mul t x0)
      (rTrans noShadowSeq_ringCtx (rMulLDist noShadowSeq_ringCtx hasRing_self t x1 (.add x2 (.add x3 x4)) ht h1)
        (rAddCongR noShadowSeq_ringCtx (.mul t x1)
          (rTrans noShadowSeq_ringCtx (rMulLDist noShadowSeq_ringCtx hasRing_self t x2 (.add x3 x4) ht h2)
            (rAddCongR noShadowSeq_ringCtx (.mul t x2)
              (rMulLDist noShadowSeq_ringCtx hasRing_self t x3 x4 ht h3))))))

/-- Helper: flatten `sumList xs + sumList ys = sumList (xs ++ ys)` for non-empty `xs, ys`. -/
private def rFlattenAppend :
    ∀ (xs ys : List Term), xs ≠ [] → ys ≠ [] →
      (∀ t ∈ xs, maxVarTerm t < 20) →
      CertRW (.eq (.add (sumList xs) (sumList ys)) (sumList (xs ++ ys)) :: ringCtx)
  | [], _, hne, _, _ => False.elim (hne rfl)
  | [x], y :: ys, _, _, _ => rRefl noShadowSeq_ringCtx (.add x (sumList (y :: ys)))
  | x :: w :: xs, y :: ys, _, _, hlt =>
    have hRec := rFlattenAppend (w :: xs) (y :: ys) (by simp) (by simp)
      (fun t ht => hlt t (List.mem_cons_of_mem x ht))
    rTrans noShadowSeq_ringCtx
      (rAddAssoc noShadowSeq_ringCtx hasRing_self x (sumList (w :: xs)) (sumList (y :: ys))
        (hlt x List.mem_cons_self) (maxVarTerm_sumList (w :: xs) (fun t ht => hlt t (List.mem_cons_of_mem x ht))))
      (rAddCongR noShadowSeq_ringCtx x hRec)

/-- Helper: prove `binTerm 5 * q = q + (q + (q + (q + q)))`. -/
private def rFiveMulEq (q : Term) (hq : maxVarTerm q < 20) :
    CertRW (.eq (.mul (binTerm 5) q) (sum5 q q q q q) :: ringCtx) :=
  -- `binTerm 5 = S(2 * (2 * S(0)))`
  let t2 : Term := .succ (.succ .zero)
  let h2q := rTwoMulEqAdd noShadowSeq_ringCtx hasRing_self q
  let h22q : CertRW (.eq (.mul (.mul t2 (.mul t2 (.succ .zero))) q)
                         (.add q (.add q (.add q q))) :: ringCtx) :=
    rTrans noShadowSeq_ringCtx (rMulAssoc noShadowSeq_ringCtx hasRing_self t2 (.mul t2 (.succ .zero)) q (by decide) (by decide))
      (rTrans noShadowSeq_ringCtx (rMulCongR noShadowSeq_ringCtx t2
        (rTrans noShadowSeq_ringCtx (rMulCongL noShadowSeq_ringCtx q (rMulOneR noShadowSeq_ringCtx hasRing_self t2 (by decide))) h2q))
        (rTrans noShadowSeq_ringCtx (rTwoMulEqAdd noShadowSeq_ringCtx hasRing_self (.add q q))
          (rAddAssoc noShadowSeq_ringCtx hasRing_self q q (.add q q) hq hq)))
  -- `S(4) * q = 4 * q + q = q + (q + (q + (q + q)))`
  rTrans noShadowSeq_ringCtx (rMulSuccL noShadowSeq_ringCtx hasRing_self (.mul t2 (.mul t2 (.succ .zero))) q (by decide))
    (rTrans noShadowSeq_ringCtx (rAddCongL noShadowSeq_ringCtx q h22q)
      (rAddComm noShadowSeq_ringCtx hasRing_self (.add q (.add q (.add q q))) q (by simp [maxVarTerm]; omega)))

private def cs5CrossSum : Term :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3; let e := Term.var 4
  let m01 := Term.mul a b; let m02 := Term.mul a c; let m03 := Term.mul a d; let m04 := Term.mul a e
  let m12 := Term.mul b c; let m13 := Term.mul b d; let m14 := Term.mul b e
  let m23 := Term.mul c d; let m24 := Term.mul c e; let m34 := Term.mul d e
  .add (.add m01 m01) (.add (.add m02 m02) (.add (.add m03 m03)
    (.add (.add m04 m04) (.add (.add m12 m12) (.add (.add m13 m13) (.add (.add m14 m14)
    (.add (.add m23 m23) (.add (.add m24 m24) (.add m34 m34)))))))))

private def cs5PairSqSum : Term :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3; let e := Term.var 4
  let m00 := Term.mul a a; let m11 := Term.mul b b; let m22 := Term.mul c c
  let m33 := Term.mul d d; let m44 := Term.mul e e
  .add (.add m00 m11) (.add (.add m00 m22) (.add (.add m00 m33)
    (.add (.add m00 m44) (.add (.add m11 m22) (.add (.add m11 m33) (.add (.add m11 m44)
    (.add (.add m22 m33) (.add (.add m22 m44) (.add m33 m44)))))))))

private def cs5Flat2 (x y : Term) (rest : List Term) (hrest : rest ≠ [])
    (hx : maxVarTerm x < 20) (hy : maxVarTerm y < 20) :
    CertRW (.eq (.add (.add x y) (sumList rest)) (sumList (x :: y :: rest)) :: ringCtx) :=
  certCast (by cases rest with | nil => exact False.elim (hrest rfl) | cons _ _ => rfl)
    (rAddAssoc noShadowSeq_ringCtx hasRing_self x y (sumList rest) hx hy)

private def cs5PairSum : List (Term × Term) → Term
  | [] => .zero
  | [(x, y)] => .add x y
  | (x, y) :: p :: rest => .add (.add x y) (cs5PairSum (p :: rest))

private def cs5PairFlatList : List (Term × Term) → List Term
  | [] => []
  | (x, y) :: rest => x :: y :: cs5PairFlatList rest

private theorem cs5PairFlatList_ne_nil : ∀ (p : Term × Term) (rest : List (Term × Term)),
    cs5PairFlatList (p :: rest) ≠ [] := by
  intro ⟨_, _⟩ _; simp [cs5PairFlatList]

private def cs5FlatPairs : ∀ (ps : List (Term × Term)),
    (∀ p ∈ ps, maxVarTerm p.1 < 20 ∧ maxVarTerm p.2 < 20) →
    CertRW (.eq (cs5PairSum ps) (sumList (cs5PairFlatList ps)) :: ringCtx)
  | [], _ => rRefl noShadowSeq_ringCtx .zero
  | [(x, y)], _ => rRefl noShadowSeq_ringCtx (.add x y)
  | (x, y) :: p :: rest, hlt =>
    have hxy := hlt (x, y) List.mem_cons_self
    let pRec := cs5FlatPairs (p :: rest) (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
    rTrans noShadowSeq_ringCtx (rAddCongR noShadowSeq_ringCtx (.add x y) pRec)
      (cs5Flat2 x y (cs5PairFlatList (p :: rest)) (cs5PairFlatList_ne_nil p rest) hxy.1 hxy.2)

private theorem maxVarTerm_cs5PairSum : ∀ (ps : List (Term × Term)),
    (∀ p ∈ ps, maxVarTerm p.1 < 12 ∧ maxVarTerm p.2 < 12) →
    maxVarTerm (cs5PairSum ps) < 12
  | [], _ => by decide
  | [(x, y)], h => by
    have := h (x, y) List.mem_cons_self
    exact Nat.max_lt.mpr this
  | (x, y) :: p :: rest, h => by
    have h1 := h (x, y) List.mem_cons_self
    have h2 := maxVarTerm_cs5PairSum (p :: rest) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact Nat.max_lt.mpr ⟨Nat.max_lt.mpr h1, h2⟩

private def cs5CombinePairsStep (x y : Term) (p : Term × Term) (rest : List (Term × Term))
    (hxy : maxVarTerm x < 12 ∧ maxVarTerm y < 12)
    (hrest : ∀ q ∈ p :: rest, maxVarTerm q.1 < 12 ∧ maxVarTerm q.2 < 12)
    (pTail : CertRW (leFormW 15 (cs5PairSum ((p :: rest).map fun q => (.mul q.1 q.2, .mul q.1 q.2)))
                                (cs5PairSum ((p :: rest).map fun q => (.mul q.1 q.1, .mul q.2 q.2))) :: ringCtx)) :
    CertRW (leFormW 15 (cs5PairSum (((x, y) :: p :: rest).map fun q => (.mul q.1 q.2, .mul q.1 q.2)))
                       (cs5PairSum (((x, y) :: p :: rest).map fun q => (.mul q.1 q.1, .mul q.2 q.2))) :: ringCtx) :=
  let pHead := rTwoMulLeSqSum noShadowSeq_ringCtx hasRing_self x y hxy.1 hxy.2
    (fun q hq => ringCtx_freeVars_nil q hq 16)
  rLeCombine noShadowSeq_ringCtx hasRing_self
    (Nat.max_lt.mpr ⟨Nat.max_lt.mpr hxy, Nat.max_lt.mpr hxy⟩)
    (Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨hxy.1, hxy.1⟩, Nat.max_lt.mpr ⟨hxy.2, hxy.2⟩⟩)
    (maxVarTerm_cs5PairSum _ (fun q hq => by
      simp only [List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | ⟨⟨u, v⟩, hm, rfl⟩
      · have hp := hrest p List.mem_cons_self
        exact ⟨Nat.max_lt.mpr hp, Nat.max_lt.mpr hp⟩
      · have huv := hrest (u, v) (List.mem_cons_of_mem _ hm)
        exact ⟨Nat.max_lt.mpr huv, Nat.max_lt.mpr huv⟩))
    (maxVarTerm_cs5PairSum _ (fun q hq => by
      simp only [List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | ⟨⟨u, v⟩, hm, rfl⟩
      · have hp := hrest p List.mem_cons_self
        exact ⟨Nat.max_lt.mpr ⟨hp.1, hp.1⟩, Nat.max_lt.mpr ⟨hp.2, hp.2⟩⟩
      · have huv := hrest (u, v) (List.mem_cons_of_mem _ hm)
        exact ⟨Nat.max_lt.mpr ⟨huv.1, huv.1⟩, Nat.max_lt.mpr ⟨huv.2, huv.2⟩⟩))
    (fun q hq => ringCtx_freeVars_nil q hq 13) (fun q hq => ringCtx_freeVars_nil q hq 14)
    pHead pTail

private def cs5CombinePairs : ∀ (ps : List (Term × Term)),
    ps ≠ [] → (∀ p ∈ ps, maxVarTerm p.1 < 12 ∧ maxVarTerm p.2 < 12) →
    CertRW (leFormW 15 (cs5PairSum (ps.map fun p => (.mul p.1 p.2, .mul p.1 p.2)))
                       (cs5PairSum (ps.map fun p => (.mul p.1 p.1, .mul p.2 p.2))) :: ringCtx)
  | [], hne, _ => False.elim (hne rfl)
  | [(x, y)], _, h =>
    have hxy := h (x, y) List.mem_cons_self
    rTwoMulLeSqSum noShadowSeq_ringCtx hasRing_self x y hxy.1 hxy.2
      (fun q hq => ringCtx_freeVars_nil q hq 16)
  | (x, y) :: p :: rest, _, h =>
    have hrest : ∀ q ∈ p :: rest, maxVarTerm q.1 < 12 ∧ maxVarTerm q.2 < 12 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    cs5CombinePairsStep x y p rest (h (x, y) List.mem_cons_self) hrest
      (cs5CombinePairs (p :: rest) (List.cons_ne_nil _ _) hrest)

private def cs5TenPairs : List (Term × Term) :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3; let e := Term.var 4
  [(a, b), (a, c), (a, d), (a, e), (b, c), (b, d), (b, e), (c, d), (c, e), (d, e)]

private theorem cs5TenPairs_lt12 : ∀ p ∈ cs5TenPairs, maxVarTerm p.1 < 12 ∧ maxVarTerm p.2 < 12 := by
  intro p hp
  simp only [cs5TenPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def cs5WithQ :
    CertRW (leFormW 15 (.add (sumSq5 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) cs5CrossSum)
                       (.add (sumSq5 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) cs5PairSqSum) :: ringCtx) :=
  let Q := sumSq5 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
  let c0 : CertRW (leFormW 15 cs5CrossSum cs5PairSqSum :: ringCtx) :=
    certCast (by rfl) (cs5CombinePairs cs5TenPairs (by decide) cs5TenPairs_lt12)
  rLeAddLeft noShadowSeq_ringCtx hasRing_self Q cs5CrossSum cs5PairSqSum
    (by decide) (by decide) (by decide) (fun q hq => ringCtx_freeVars_nil q hq 14) c0

private theorem cs5_perm_lhs_count (a b c d e t : Term) :
    let m00 := Term.mul a a; let m01 := Term.mul a b; let m02 := Term.mul a c; let m03 := Term.mul a d; let m04 := Term.mul a e
    let m11 := Term.mul b b; let m12 := Term.mul b c; let m13 := Term.mul b d; let m14 := Term.mul b e
    let m22 := Term.mul c c; let m23 := Term.mul c d; let m24 := Term.mul c e
    let m33 := Term.mul d d; let m34 := Term.mul d e; let m44 := Term.mul e e
    (([m00, m01, m02, m03, m04] ++ [m01, m11, m12, m13, m14] ++ [m02, m12, m22, m23, m24] ++
      [m03, m13, m23, m33, m34] ++ [m04, m14, m24, m34, m44]).count t) =
    (([m00, m11, m22, m33, m44] ++
      [m01, m01, m02, m02, m03, m03, m04, m04,
       m12, m12, m13, m13, m14, m14, m23, m23, m24, m24, m34, m34]).count t) := by
  simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]; omega

private theorem cs5_perm_rhs_count (a b c d e t : Term) :
    let m00 := Term.mul a a; let m11 := Term.mul b b; let m22 := Term.mul c c
    let m33 := Term.mul d d; let m44 := Term.mul e e
    let qList := [m00, m11, m22, m33, m44]
    let pairSqList := [m00, m11, m00, m22, m00, m33, m00, m44,
                       m11, m22, m11, m33, m11, m44, m22, m33, m22, m44, m33, m44]
    ((qList ++ pairSqList).count t) =
    ((qList ++ qList ++ qList ++ qList ++ qList).count t) := by
  simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]; omega

private theorem lt20_cons {t : Term} {ts : List Term}
    (ht : maxVarTerm t < 20) (hts : ∀ u ∈ ts, maxVarTerm u < 20) :
    ∀ u ∈ t :: ts, maxVarTerm u < 20 := fun u hu => by
  rcases List.mem_cons.mp hu with rfl | hm
  · exact ht
  · exact hts u hm

private theorem lt20_append {xs ys : List Term}
    (hx : ∀ u ∈ xs, maxVarTerm u < 20) (hy : ∀ u ∈ ys, maxVarTerm u < 20) :
    ∀ u ∈ xs ++ ys, maxVarTerm u < 20 := fun u hu => by
  rcases List.mem_append.mp hu with hm | hm
  · exact hx u hm
  · exact hy u hm

private theorem lt20_nil : ∀ u ∈ ([] : List Term), maxVarTerm u < 20 := fun _ h => nomatch h

private theorem cs5_var_lt20 {i : Nat} (hi : i < 20) : maxVarTerm (.var i) < 20 := hi
private theorem cs5_add_lt20 {x y : Term} (hx : maxVarTerm x < 20) (hy : maxVarTerm y < 20) :
    maxVarTerm (.add x y) < 20 := Nat.max_lt.mpr ⟨hx, hy⟩
private theorem cs5_mul_lt20 {x y : Term} (hx : maxVarTerm x < 20) (hy : maxVarTerm y < 20) :
    maxVarTerm (.mul x y) < 20 := Nat.max_lt.mpr ⟨hx, hy⟩

private theorem cs5_row_lt20 (a b c d e : Term)
    (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20)
    (hd : maxVarTerm d < 20) (he : maxVarTerm e < 20) :
    ∀ u ∈ [a, b, c, d, e], maxVarTerm u < 20 :=
  lt20_cons ha (lt20_cons hb (lt20_cons hc (lt20_cons hd (lt20_cons he lt20_nil))))

private theorem cs5_pairMap_lt20 (f : Term × Term → Term × Term)
    (hf : ∀ p ∈ cs5TenPairs, maxVarTerm (f p).1 < 20 ∧ maxVarTerm (f p).2 < 20) :
    ∀ q ∈ cs5TenPairs.map f, maxVarTerm q.1 < 20 ∧ maxVarTerm q.2 < 20 := by
  intro q hq; rw [List.mem_map] at hq; rcases hq with ⟨p, hm, rfl⟩; exact hf p hm

private theorem cs5_crossList_lt20 :
    let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3; let e := Term.var 4
    let m01 := Term.mul a b; let m02 := Term.mul a c; let m03 := Term.mul a d; let m04 := Term.mul a e
    let m12 := Term.mul b c; let m13 := Term.mul b d; let m14 := Term.mul b e
    let m23 := Term.mul c d; let m24 := Term.mul c e; let m34 := Term.mul d e
    ∀ u ∈ [m01, m01, m02, m02, m03, m03, m04, m04,
           m12, m12, m13, m13, m14, m14, m23, m23, m24, m24, m34, m34], maxVarTerm u < 20 := by
  dsimp only; intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem cs5_pairSqList_lt20 :
    let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3; let e := Term.var 4
    let m00 := Term.mul a a; let m11 := Term.mul b b; let m22 := Term.mul c c
    let m33 := Term.mul d d; let m44 := Term.mul e e
    ∀ u ∈ [m00, m11, m00, m22, m00, m33, m00, m44,
           m11, m22, m11, m33, m11, m44, m22, m33, m22, m44, m33, m44], maxVarTerm u < 20 := by
  dsimp only; intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def cs5ExpandLHS :
    CertRW (.eq (.mul (sum5 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
                      (sum5 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)))
                (.add (sumSq5 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) cs5CrossSum) :: ringCtx) :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3; let e := Term.var 4
  let S := sum5 a b c d e
  let Q := sumSq5 a b c d e
  let m00 := Term.mul a a; let m01 := Term.mul a b; let m02 := Term.mul a c; let m03 := Term.mul a d; let m04 := Term.mul a e
  let m11 := Term.mul b b; let m12 := Term.mul b c; let m13 := Term.mul b d; let m14 := Term.mul b e
  let m22 := Term.mul c c; let m23 := Term.mul c d; let m24 := Term.mul c e
  let m33 := Term.mul d d; let m34 := Term.mul d e; let m44 := Term.mul e e
  let row0 := [m00, m01, m02, m03, m04]
  let row1 := [m01, m11, m12, m13, m14]
  let row2 := [m02, m12, m22, m23, m24]
  let row3 := [m03, m13, m23, m33, m34]
  let row4 := [m04, m14, m24, m34, m44]
  let ha := cs5_var_lt20 (Nat.zero_lt_succ 19)
  let hb := cs5_var_lt20 (by decide : 1 < 20)
  let hc := cs5_var_lt20 (by decide : 2 < 20)
  let hd := cs5_var_lt20 (by decide : 3 < 20)
  let he := cs5_var_lt20 (by decide : 4 < 20)
  let hde := cs5_add_lt20 hd he
  let hcde := cs5_add_lt20 hc hde
  let hbcde := cs5_add_lt20 hb hcde
  let hS := cs5_add_lt20 ha hbcde
  let hr0 := cs5_row_lt20 m00 m01 m02 m03 m04 (cs5_mul_lt20 ha ha) (cs5_mul_lt20 ha hb) (cs5_mul_lt20 ha hc) (cs5_mul_lt20 ha hd) (cs5_mul_lt20 ha he)
  let hr1 := cs5_row_lt20 m01 m11 m12 m13 m14 (cs5_mul_lt20 ha hb) (cs5_mul_lt20 hb hb) (cs5_mul_lt20 hb hc) (cs5_mul_lt20 hb hd) (cs5_mul_lt20 hb he)
  let hr2 := cs5_row_lt20 m02 m12 m22 m23 m24 (cs5_mul_lt20 ha hc) (cs5_mul_lt20 hb hc) (cs5_mul_lt20 hc hc) (cs5_mul_lt20 hc hd) (cs5_mul_lt20 hc he)
  let hr3 := cs5_row_lt20 m03 m13 m23 m33 m34 (cs5_mul_lt20 ha hd) (cs5_mul_lt20 hb hd) (cs5_mul_lt20 hc hd) (cs5_mul_lt20 hd hd) (cs5_mul_lt20 hd he)
  let hr4 := cs5_row_lt20 m04 m14 m24 m34 m44 (cs5_mul_lt20 ha he) (cs5_mul_lt20 hb he) (cs5_mul_lt20 hc he) (cs5_mul_lt20 hd he) (cs5_mul_lt20 he he)
  let hRow0 : CertRW (.eq (.mul a S) (sumList row0) :: ringCtx) :=
    rMulSum5 a a b c d e ha ha hb hc hd
  let hRow1 : CertRW (.eq (.mul b S) (sumList row1) :: ringCtx) :=
    rTrans noShadowSeq_ringCtx (rMulSum5 b a b c d e hb ha hb hc hd)
      (rAddCongL noShadowSeq_ringCtx _ (rMulComm noShadowSeq_ringCtx hasRing_self b a hb))
  let hRow2 : CertRW (.eq (.mul c S) (sumList row2) :: ringCtx) :=
    rTrans noShadowSeq_ringCtx (rMulSum5 c a b c d e hc ha hb hc hd)
      (rAddCong noShadowSeq_ringCtx (rMulComm noShadowSeq_ringCtx hasRing_self c a hc)
        (rAddCongL noShadowSeq_ringCtx _ (rMulComm noShadowSeq_ringCtx hasRing_self c b hc)))
  let hRow3 : CertRW (.eq (.mul d S) (sumList row3) :: ringCtx) :=
    rTrans noShadowSeq_ringCtx (rMulSum5 d a b c d e hd ha hb hc hd)
      (rAddCong noShadowSeq_ringCtx (rMulComm noShadowSeq_ringCtx hasRing_self d a hd)
        (rAddCong noShadowSeq_ringCtx (rMulComm noShadowSeq_ringCtx hasRing_self d b hd)
          (rAddCongL noShadowSeq_ringCtx _ (rMulComm noShadowSeq_ringCtx hasRing_self d c hd))))
  let hRow4 : CertRW (.eq (.mul e S) (sumList row4) :: ringCtx) :=
    rTrans noShadowSeq_ringCtx (rMulSum5 e a b c d e he ha hb hc hd)
      (rAddCong noShadowSeq_ringCtx (rMulComm noShadowSeq_ringCtx hasRing_self e a he)
        (rAddCong noShadowSeq_ringCtx (rMulComm noShadowSeq_ringCtx hasRing_self e b he)
          (rAddCong noShadowSeq_ringCtx (rMulComm noShadowSeq_ringCtx hasRing_self e c he)
            (rAddCongL noShadowSeq_ringCtx _ (rMulComm noShadowSeq_ringCtx hasRing_self e d he)))))
  let hSS_rows : CertRW (.eq (.mul S S) (sumList (row0 ++ row1 ++ row2 ++ row3 ++ row4)) :: ringCtx) :=
    let hDist : CertRW (.eq (.mul S S) (sum5 (.mul a S) (.mul b S) (.mul c S) (.mul d S) (.mul e S)) :: ringCtx) :=
      rTrans noShadowSeq_ringCtx (rMulRDist noShadowSeq_ringCtx hasRing_self a (.add b (.add c (.add d e))) S ha hbcde hS)
        (rAddCongR noShadowSeq_ringCtx (.mul a S)
          (rTrans noShadowSeq_ringCtx (rMulRDist noShadowSeq_ringCtx hasRing_self b (.add c (.add d e)) S hb hcde hS)
            (rAddCongR noShadowSeq_ringCtx (.mul b S)
              (rTrans noShadowSeq_ringCtx (rMulRDist noShadowSeq_ringCtx hasRing_self c (.add d e) S hc hde hS)
                (rAddCongR noShadowSeq_ringCtx (.mul c S)
                  (rMulRDist noShadowSeq_ringCtx hasRing_self d e S hd he hS))))))
    let hSub := rAddCong noShadowSeq_ringCtx hRow0
      (rAddCong noShadowSeq_ringCtx hRow1
        (rAddCong noShadowSeq_ringCtx hRow2
          (rAddCong noShadowSeq_ringCtx hRow3 hRow4)))
    let hF34 := rFlattenAppend row3 row4 (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hr3
    let hF2 := rTrans noShadowSeq_ringCtx (rAddCongR noShadowSeq_ringCtx (sumList row2) hF34)
      (rFlattenAppend row2 (row3 ++ row4) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hr2)
    let hF1 := rTrans noShadowSeq_ringCtx (rAddCongR noShadowSeq_ringCtx (sumList row1) hF2)
      (rFlattenAppend row1 (row2 ++ row3 ++ row4) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hr1)
    let hF0 := rTrans noShadowSeq_ringCtx (rAddCongR noShadowSeq_ringCtx (sumList row0) hF1)
      (rFlattenAppend row0 (row1 ++ row2 ++ row3 ++ row4) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hr0)
    certCast (by simp only [List.append_assoc]) (rTrans noShadowSeq_ringCtx hDist (rTrans noShadowSeq_ringCtx hSub hF0))
  let qList := [m00, m11, m22, m33, m44]
  let crossList := [m01, m01, m02, m02, m03, m03, m04, m04,
                    m12, m12, m13, m13, m14, m14, m23, m23, m24, m24, m34, m34]
  let hqLt := cs5_row_lt20 m00 m11 m22 m33 m44 (cs5_mul_lt20 ha ha) (cs5_mul_lt20 hb hb) (cs5_mul_lt20 hc hc) (cs5_mul_lt20 hd hd) (cs5_mul_lt20 he he)
  let hFlatCross : CertRW (.eq cs5CrossSum (sumList crossList) :: ringCtx) :=
    certCast (by rfl) (cs5FlatPairs (cs5TenPairs.map fun p => (.mul p.1 p.2, .mul p.1 p.2))
      (cs5_pairMap_lt20 _ (fun p hp =>
        let huv := cs5TenPairs_lt12 p hp
        ⟨cs5_mul_lt20 (lt12_20 huv.1) (lt12_20 huv.2), cs5_mul_lt20 (lt12_20 huv.1) (lt12_20 huv.2)⟩)))
  let hFlatLHS : CertRW (.eq (.add Q cs5CrossSum) (sumList (qList ++ crossList)) :: ringCtx) :=
    rTrans noShadowSeq_ringCtx (rAddCongR noShadowSeq_ringCtx Q hFlatCross)
      (rFlattenAppend qList crossList (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hqLt)
  let hPermL := rSumPerm noShadowSeq_ringCtx hasRing_self
    (row0 ++ row1 ++ row2 ++ row3 ++ row4) (qList ++ crossList)
    (lt20_append (lt20_append (lt20_append (lt20_append hr0 hr1) hr2) hr3) hr4)
    (lt20_append hqLt cs5_crossList_lt20) (fun t => cs5_perm_lhs_count a b c d e t)
  rTrans noShadowSeq_ringCtx hSS_rows (rTrans noShadowSeq_ringCtx hPermL (rSymm noShadowSeq_ringCtx hFlatLHS))

private def cs5ExpandRHS :
    CertRW (.eq (.add (sumSq5 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) cs5PairSqSum)
                (.mul (binTerm 5) (sumSq5 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))) :: ringCtx) :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3; let e := Term.var 4
  let Q := sumSq5 a b c d e
  let m00 := Term.mul a a; let m11 := Term.mul b b; let m22 := Term.mul c c
  let m33 := Term.mul d d; let m44 := Term.mul e e
  let qList := [m00, m11, m22, m33, m44]
  let pairSqList := [m00, m11, m00, m22, m00, m33, m00, m44,
                     m11, m22, m11, m33, m11, m44, m22, m33, m22, m44, m33, m44]
  let ha := cs5_var_lt20 (Nat.zero_lt_succ 19)
  let hb := cs5_var_lt20 (by decide : 1 < 20)
  let hc := cs5_var_lt20 (by decide : 2 < 20)
  let hd := cs5_var_lt20 (by decide : 3 < 20)
  let he := cs5_var_lt20 (by decide : 4 < 20)
  let hm00 := cs5_mul_lt20 ha ha; let hm11 := cs5_mul_lt20 hb hb
  let hm22 := cs5_mul_lt20 hc hc; let hm33 := cs5_mul_lt20 hd hd; let hm44 := cs5_mul_lt20 he he
  let hQ := cs5_add_lt20 hm00 (cs5_add_lt20 hm11 (cs5_add_lt20 hm22 (cs5_add_lt20 hm33 hm44)))
  let hqLt := cs5_row_lt20 m00 m11 m22 m33 m44 hm00 hm11 hm22 hm33 hm44
  let hFlatPairSq : CertRW (.eq cs5PairSqSum (sumList pairSqList) :: ringCtx) :=
    certCast (by rfl) (cs5FlatPairs (cs5TenPairs.map fun p => (.mul p.1 p.1, .mul p.2 p.2))
      (cs5_pairMap_lt20 _ (fun p hp =>
        let huv := cs5TenPairs_lt12 p hp
        ⟨cs5_mul_lt20 (lt12_20 huv.1) (lt12_20 huv.1), cs5_mul_lt20 (lt12_20 huv.2) (lt12_20 huv.2)⟩)))
  let hFlatRHS1 : CertRW (.eq (.add Q cs5PairSqSum) (sumList (qList ++ pairSqList)) :: ringCtx) :=
    rTrans noShadowSeq_ringCtx (rAddCongR noShadowSeq_ringCtx Q hFlatPairSq)
      (rFlattenAppend qList pairSqList (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hqLt)
  let hFiveQ : CertRW (.eq (.mul (binTerm 5) Q) (sumList (qList ++ qList ++ qList ++ qList ++ qList)) :: ringCtx) :=
    let h5 := rFiveMulEq Q hQ
    let f34 := rFlattenAppend qList qList (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hqLt
    let f2 := rTrans noShadowSeq_ringCtx (rAddCongR noShadowSeq_ringCtx Q f34)
      (rFlattenAppend qList (qList ++ qList) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hqLt)
    let f1 := rTrans noShadowSeq_ringCtx (rAddCongR noShadowSeq_ringCtx Q f2)
      (rFlattenAppend qList (qList ++ qList ++ qList) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hqLt)
    let f0 := rTrans noShadowSeq_ringCtx (rAddCongR noShadowSeq_ringCtx Q f1)
      (rFlattenAppend qList (qList ++ qList ++ qList ++ qList) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hqLt)
    certCast (by simp only [List.append_assoc]) (rTrans noShadowSeq_ringCtx h5 f0)
  let hPermR := rSumPerm noShadowSeq_ringCtx hasRing_self
    (qList ++ pairSqList) (qList ++ qList ++ qList ++ qList ++ qList)
    (lt20_append hqLt cs5_pairSqList_lt20)
    (lt20_append (lt20_append (lt20_append (lt20_append hqLt hqLt) hqLt) hqLt) hqLt)
    (fun t => cs5_perm_rhs_count a b c d e t)
  rTrans noShadowSeq_ringCtx hFlatRHS1 (rTrans noShadowSeq_ringCtx hPermR (rSymm noShadowSeq_ringCtx hFiveQ))

/-- Constructive 100%-subtraction-free proof of 5-term Cauchy-Schwarz inside `ringCtx`! -/
def certD4CauchySchwarz5InRing : CertRW (d4CauchySchwarz5Form :: ringCtx) :=
  let pBody := rLeRewrite noShadowSeq_ringCtx hasRing_self
    (by decide) (by decide) (by decide) (by decide)
    (fun q hq => ringCtx_freeVars_nil q hq 14) cs5WithQ cs5ExpandLHS cs5ExpandRHS
  rWrapAllVars [0, 1, 2, 3, 4] _ (by decide) rfl pBody

def certD4CauchySchwarz5 : CertRW [d4CauchySchwarz5Form] :=
  certDischargeRingCtx rfl certD4CauchySchwarz5InRing

/-! ## Part 8: Conjoined 12-Budget Portfolio (`certD4AndE11BudgetsFull`), Soundness & `Nat` Extraction -/

/-- Conjunction of ALL 12 E11 & D4 core numerical/universal arithmetic budget sentences. -/
def d4AndE11BudgetsFullForm : NNFForm :=
  .and e11ThreeCoverSumForm
    (.and e11ThreeCoverLtHalfForm
      (.and coarseToFineGeneralForm
        (.and e11CoarseToFine350Form
          (.and d4HalfRadius9K4MForm
            (.and d4HalfRadius12K5MForm
              (.and d4QuarterOut18P13NForm
                (.and d4QuarterOut24P17NForm
                  (.and d4Mismatch6x13Lt256Form
                    (.and d4Mismatch7x15Lt148Form
                      (.and d4Mismatch148Lt350Form d4CauchySchwarz5Form))))))))))

private theorem noShadow_and {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true) :
    noShadowingNNF [] [] (.and a b) = true := by
  simp only [noShadowingNNF, ha, hb, Bool.and_self]

theorem certD4AndE11BudgetsFull_noShadowing :
    noShadowingNNF [] [] d4AndE11BudgetsFullForm = true :=
  noShadow_and rfl (noShadow_and rfl (noShadow_and rfl (noShadow_and rfl
    (noShadow_and rfl (noShadow_and rfl (noShadow_and rfl (noShadow_and rfl
      (noShadow_and rfl (noShadow_and rfl (noShadow_and rfl rfl))))))))))

/-- **Master Conjoined Certificate (`certD4AndE11BudgetsFull`)**:
    Conjoins ALL 12 E11 & D4 budget theorems inside `ringCtx` FIRST, then discharges the 11
    shared semiring laws ONCE at the very top (ZERO law duplication across all 12 theorems!). -/
private def certD4AndE11BudgetsFullInRing : CertRW (d4AndE11BudgetsFullForm :: ringCtx) :=
  let hRing := noShadowSeq_ringCtx
  let h11 : noShadowingNNF [] [] (.and d4Mismatch148Lt350Form d4CauchySchwarz5Form) = true := noShadow_and rfl rfl
  let h10 := noShadow_and (a := d4Mismatch7x15Lt148Form) rfl h11
  let h9  := noShadow_and (a := d4Mismatch6x13Lt256Form) rfl h10
  let h8  := noShadow_and (a := d4QuarterOut24P17NForm) rfl h9
  let h7  := noShadow_and (a := d4QuarterOut18P13NForm) rfl h8
  let h6  := noShadow_and (a := d4HalfRadius12K5MForm) rfl h7
  let h5  := noShadow_and (a := d4HalfRadius9K4MForm) rfl h6
  let h4  := noShadow_and (a := e11CoarseToFine350Form) rfl h5
  let h3  := noShadow_and (a := coarseToFineGeneralForm) rfl h4
  let h2  := noShadow_and (a := e11ThreeCoverLtHalfForm) rfl h3
  certAndIntro rfl h2 hRing certE11ThreeCoverSumInRing
    (certAndIntro rfl h3 hRing certE11ThreeCoverLtHalfInRing
      (certAndIntro rfl h4 hRing certCoarseToFineGeneralInRing
        (certAndIntro rfl h5 hRing certE11CoarseToFine350InRing
          (certAndIntro rfl h6 hRing certD4HalfRadius9K4MInRing
            (certAndIntro rfl h7 hRing certD4HalfRadius12K5MInRing
              (certAndIntro rfl h8 hRing certD4QuarterOut18P13NInRing
                (certAndIntro rfl h9 hRing certD4QuarterOut24P17NInRing
                  (certAndIntro rfl h10 hRing certD4Mismatch6x13Lt256InRing
                    (certAndIntro rfl h11 hRing certD4Mismatch7x15Lt148InRing
                      (certAndIntro rfl rfl hRing certD4Mismatch148Lt350InRing
                        certD4CauchySchwarz5InRing))))))))))

def certD4AndE11BudgetsFull : CertRW [d4AndE11BudgetsFullForm] :=
  certDischargeRingCtx certD4AndE11BudgetsFull_noShadowing certD4AndE11BudgetsFullInRing

theorem certD4AndE11BudgetsFull_checkDomain : checkDomain certD4AndE11BudgetsFull.1 :=
  certD4AndE11BudgetsFull.2

private theorem nnfLen_and (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl

private theorem nnfLen_and_right (a b : NNFForm) : nnfLen b ≤ nnfLen (.and a b) := by
  rw [nnfLen_and]; omega

private theorem certAndIntro_rwLen_ring_mono {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW (a :: ringCtx)) (pb : CertRW (b :: ringCtx))
    {M : Nat} (hpb : rwLen pb.1 ≤ M)
    (hF : nnfLen (.and a b) < 14000) (hW : seqWidth ringCtx < 5000) :
    rwLen (certAndIntro ha hb noShadowSeq_ringCtx pa pb).1 ≤ rwLen pa.1 + M + 40000 := by
  rw [certAndIntro_rwLen]
  have hsw := seqWidth_cons_le (.and a b) ringCtx
  omega

private theorem combine12_rwLen {dis full a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 fLen : Nat}
    (hDis : dis < full + 22 * fLen + 2 ^ 23)
    (hIn : full ≤ a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + (a11 + a12 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000)
    (hF : fLen < 14000) :
    dis < a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + 2 ^ 24 := by omega

/-- Proved shared-context `rwLen` bound for `certD4AndE11BudgetsFull`: all 12 conjoined E11 & D4
    budget certificates pay the 11-law PA semiring discharge overhead ONCE (`< 2 ^ 24`),
    with ZERO law duplication across the 12 theorems! -/
theorem certD4AndE11BudgetsFull_rwLen_bound :
    rwLen certD4AndE11BudgetsFull.1 <
      rwLen certE11ThreeCoverSumInRing.1 + rwLen certE11ThreeCoverLtHalfInRing.1 +
      rwLen certCoarseToFineGeneralInRing.1 + rwLen certE11CoarseToFine350InRing.1 +
      rwLen certD4HalfRadius9K4MInRing.1 + rwLen certD4HalfRadius12K5MInRing.1 +
      rwLen certD4QuarterOut18P13NInRing.1 + rwLen certD4QuarterOut24P17NInRing.1 +
      rwLen certD4Mismatch6x13Lt256InRing.1 + rwLen certD4Mismatch7x15Lt148InRing.1 +
      rwLen certD4Mismatch148Lt350InRing.1 + rwLen certD4CauchySchwarz5InRing.1 + 2 ^ 24 := by
  have hW : seqWidth ringCtx < 5000 := by decide
  have hf1 : nnfLen e11ThreeCoverSumForm < 500 := by decide
  have hf2 : nnfLen e11ThreeCoverLtHalfForm < 500 := by decide
  have hf3 : nnfLen coarseToFineGeneralForm < 1500 := by decide
  have hf4 : nnfLen e11CoarseToFine350Form < 1500 := by decide
  have hf5 : nnfLen d4HalfRadius9K4MForm < 1000 := by decide
  have hf5b : nnfLen d4HalfRadius12K5MForm < 1000 := by decide
  have hf6 : nnfLen d4QuarterOut18P13NForm < 1000 := by decide
  have hf7 : nnfLen d4QuarterOut24P17NForm < 1000 := by decide
  have hf8 : nnfLen d4Mismatch6x13Lt256Form < 500 := by decide
  have hf9 : nnfLen d4Mismatch7x15Lt148Form < 500 := by decide
  have hf10 : nnfLen d4Mismatch148Lt350Form < 500 := by decide
  have hf11 : nnfLen d4CauchySchwarz5Form < 3000 := by decide
  have hF0 : nnfLen d4AndE11BudgetsFullForm < 14000 := by
    simp only [d4AndE11BudgetsFullForm, nnfLen_and]; omega
  have hF1 := Nat.lt_of_le_of_lt (nnfLen_and_right _ _) hF0
  have hF2 := Nat.lt_of_le_of_lt (nnfLen_and_right _ _) hF1
  have hF3 := Nat.lt_of_le_of_lt (nnfLen_and_right _ _) hF2
  have hF4 := Nat.lt_of_le_of_lt (nnfLen_and_right _ _) hF3
  have hF5 := Nat.lt_of_le_of_lt (nnfLen_and_right _ _) hF4
  have hF6 := Nat.lt_of_le_of_lt (nnfLen_and_right _ _) hF5
  have hF7 := Nat.lt_of_le_of_lt (nnfLen_and_right _ _) hF6
  have hF8 := Nat.lt_of_le_of_lt (nnfLen_and_right _ _) hF7
  have hF9 := Nat.lt_of_le_of_lt (nnfLen_and_right _ _) hF8
  have hF10 := Nat.lt_of_le_of_lt (nnfLen_and_right _ _) hF9
  have hIn : rwLen certD4AndE11BudgetsFullInRing.1 ≤
      rwLen certE11ThreeCoverSumInRing.1 +
      (rwLen certE11ThreeCoverLtHalfInRing.1 +
       (rwLen certCoarseToFineGeneralInRing.1 +
        (rwLen certE11CoarseToFine350InRing.1 +
         (rwLen certD4HalfRadius9K4MInRing.1 +
          (rwLen certD4HalfRadius12K5MInRing.1 +
           (rwLen certD4QuarterOut18P13NInRing.1 +
            (rwLen certD4QuarterOut24P17NInRing.1 +
             (rwLen certD4Mismatch6x13Lt256InRing.1 +
              (rwLen certD4Mismatch7x15Lt148InRing.1 +
               (rwLen certD4Mismatch148Lt350InRing.1 +
                rwLen certD4CauchySchwarz5InRing.1 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000 := by
    unfold certD4AndE11BudgetsFullInRing; dsimp only
    exact certAndIntro_rwLen_ring_mono _ _ _ _
      (certAndIntro_rwLen_ring_mono _ _ _ _
        (certAndIntro_rwLen_ring_mono _ _ _ _
          (certAndIntro_rwLen_ring_mono _ _ _ _
            (certAndIntro_rwLen_ring_mono _ _ _ _
              (certAndIntro_rwLen_ring_mono _ _ _ _
                (certAndIntro_rwLen_ring_mono _ _ _ _
                  (certAndIntro_rwLen_ring_mono _ _ _ _
                    (certAndIntro_rwLen_ring_mono _ _ _ _
                      (certAndIntro_rwLen_ring_mono _ _ _ _
                        (certAndIntro_rwLen_ring_mono _ _ _ _ (Nat.le_refl _) hF10 hW)
                        hF9 hW) hF8 hW) hF7 hW) hF6 hW) hF5 hW) hF4 hW) hF3 hW) hF2 hW) hF1 hW) hF0 hW
  exact combine12_rwLen
    (certDischargeRingCtx_rwLen_le certD4AndE11BudgetsFull_noShadowing certD4AndE11BudgetsFullInRing) hIn hF0

/-- Standard-model soundness of `certD4AndE11BudgetsFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certD4AndE11BudgetsFull_sound (env : Env) :
    holdsNNF env d4AndE11BudgetsFullForm := by
  have h := rwProof_sound_sequent certD4AndE11BudgetsFull.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_beq (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- Extract ALL 12 standard `Nat` E11 & D4 budget theorems directly from the single
    kernel-checked `TargetCalculus.RWProof` term `certD4AndE11BudgetsFull`! -/
theorem certD4AndE11BudgetsFull_extract_nat (env : Env) :
    (349 + 350 + 32 = 731) ∧
    (2 * 731 < 2048) ∧
    (∀ den num L T s : Nat, den * s ≤ num * (T * T) → den * ((L * L) * s) ≤ num * ((L * T) * (L * T))) ∧
    (∀ L T s : Nat, 2048 * s ≤ 350 * (T * T) → 2048 * ((L * L) * s) ≤ 350 * ((L * T) * (L * T))) ∧
    (∀ miss k m : Nat, miss + (k + k) = m → m ≤ 9 * miss → 9 * k ≤ 4 * m) ∧
    (∀ miss k m : Nat, miss + (k + k) = m → m ≤ 6 * miss → 12 * k ≤ 5 * m) ∧
    (∀ k n p : Nat, 9 * k ≤ 4 * n → p + p ≤ n + k → 18 * p ≤ 13 * n) ∧
    (∀ k n p : Nat, 12 * k ≤ 5 * n → p + p ≤ n + k → 24 * p ≤ 17 * n) ∧
    (6 * 13 < 256) ∧
    (7 * 15 < 148) ∧
    (148 < 350) ∧
    (∀ a b c d e : Nat,
      (a + (b + (c + (d + e)))) * (a + (b + (c + (d + e)))) ≤
        5 * (a * a + (b * b + (c * c + (d * d + e * e))))) := by
  have h := certD4AndE11BudgetsFull_sound env
  rcases h with ⟨h1, h2, h3, h4, h5, h5b, h6, h7, h8, h9, h10, h11⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [e11ThreeCoverSumForm, holdsNNF, evalTerm] at h1
    revert h1
    rw [evalTerm_binTerm, evalTerm_binTerm, evalTerm_binTerm, evalTerm_binTerm]
    exact id
  · simp only [e11ThreeCoverLtHalfForm, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, ↓reduceIte] at h2
    rcases h2 with ⟨w, hw⟩; exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro den num L T s hle
    have h3' := h3 den num L T s
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h3'
    rcases h3' with hno | ⟨w, hw⟩
    · exact False.elim (hno (num * (T * T) - den * s) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w
  · intro L T s hle
    have h4' := h4 L T s
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      evalTerm_binTerm, envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h4'
    rcases h4' with hno | ⟨w, hw⟩
    · exact False.elim (hno (350 * (T * T) - 2048 * s) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w
  · intro miss k m hm hle
    have h5' := h5 miss k m
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      evalTerm_binTerm, envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5'
    rcases h5' with hne | hno | ⟨w, hw⟩
    · exact False.elim (hne hm)
    · exact False.elim (hno (9 * miss - m) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w
  · intro miss k m hm hle
    have h5b' := h5b miss k m
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      evalTerm_binTerm, envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5b'
    rcases h5b' with hne | hno | ⟨w, hw⟩
    · exact False.elim (hne hm)
    · exact False.elim (hno (6 * miss - m) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w
  · intro k n p hle1 hle2
    have h6' := h6 k n p
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      evalTerm_binTerm, envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h6'
    rcases h6' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (4 * n - 9 * k) (Nat.add_sub_of_le hle1))
    · exact False.elim (hno2 (n + k - (p + p)) (Nat.add_sub_of_le hle2))
    · exact hw ▸ Nat.le_add_right _ w
  · intro k n p hle1 hle2
    have h7' := h7 k n p
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      evalTerm_binTerm, envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h7'
    rcases h7' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (5 * n - 12 * k) (Nat.add_sub_of_le hle1))
    · exact False.elim (hno2 (n + k - (p + p)) (Nat.add_sub_of_le hle2))
    · exact hw ▸ Nat.le_add_right _ w
  · simp only [d4Mismatch6x13Lt256Form, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, ↓reduceIte] at h8
    rcases h8 with ⟨w, hw⟩; exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · simp only [d4Mismatch7x15Lt148Form, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, ↓reduceIte] at h9
    rcases h9 with ⟨w, hw⟩; exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · simp only [d4Mismatch148Lt350Form, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, ↓reduceIte] at h10
    rcases h10 with ⟨w, hw⟩; exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro a b c d e
    have h11' := h11 a b c d e
    simp only [wrapAllVars, leFormW, sum5, sumSq5, holdsNNF, evalTerm,
      evalTerm_binTerm, envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h11'
    rcases h11' with ⟨w, hw⟩; exact hw ▸ Nat.le_add_right _ w

end ProtocolC.D4AndE11BudgetInequalitiesRW


