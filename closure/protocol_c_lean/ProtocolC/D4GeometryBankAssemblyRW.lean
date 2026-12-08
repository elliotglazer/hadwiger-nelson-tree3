/-
  Protocol C — Agent `CP-D4-W5-BANK-ASSEMBLY-RW`:
  Packet W5 (`D4GeometryBankAssemblyRW`) of the 221-Clause `D4GeometryPhysical` /
  `D4Geometry706Denial` `CertRW` Split.

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{D4Geometry221ClausesRW,
  D4GeometryArithBlockRW, D4GeometryScanBlockRW, D4GeometryHornAndReadoutRW,
  D4AndE11BudgetInequalitiesRW}` ONLY — zero Mathlib, zero `lake build`, zero placeholders,
  zero unchecked reflection, zero custom axioms, zero `by decide` on proof terms;
  all public axioms `⊆ {propext, Classical.choice, Quot.sound}`).

  Formalizes Packet W5 bank assembly and zero-overhead superset bank weakening in literal
  `checkDomain`-certified `TargetCalculus.RWProof` (`CertRW`, `noShadowingNNF [] [] = true`):

  1. **`D4E11FlatLiteral.liftBank` `+0` RW-Cost Superset Bank Weakening (`Part 1`):**
     - `certD4BankWeakening_zeroOverhead` + `certD4BankWeakening_zeroOverhead_rwLen`:
       weakens ANY open bank-guarded derivation `CertRW (out :: smallBank.map dualNNF ++ side)`
       to ANY larger `noShadowing` flat bank `bigBank` (`∀ c ∈ smallBank, c ∈ bigBank`, such as
       the 221-clause `D4FiniteHorizonLiteral.clauses` bank, 706-clause `context706`,
       789-guard `08ae60bf` flat bank, or 799-clause `D4Raster799.context`) with **EXACT `+0`
       RW-cost** (`rwLen = rwLen p.1`, proved by `rfl`!).
     - `liftOpenCertRW_to_superset_bank`, `liftOpenCertRW_to_superset_allSet0`:
       lifts open derivations into closed `bankNNF bigBank out` and `.allSet 0 (bankNNF bigBank out)`
       with exact linear algebraic `rwLen` bounds.
     - `certBankPadPrefix`: zero-cut prefix padding `extra ++ smallBank` via `certBankPad`.
     - `certBankWeakeningCutWithTauts`, `liftCertRW_to_superset_bank`,
       `liftAllSet0CertRW_to_superset_bank`: closed-to-closed superset bank weakening for ANY
       `smallBank ⊆ bigBank` regardless of clause ordering/interleaving, with exact tracked
       algebraic `rwLen` bounds.
     - `certW1LiftToSupersetBank`: concrete instantiation lifting W1's 51-clause arithmetic
       derivation `certW1ArithSummary` into ANY superset flat bank `bigBank`, with proved
       `< 2 ^ 35 < tower 5` (for `≤ 800` clauses, `bankLenSum ≤ 2,500,000`) and
       `< 2 ^ 38 < tower 5` (for `≤ 1000` clauses, `bankLenSum ≤ 20,000,000`).

  2. **Unified Bank-Guarded Master W1+W2+W3 Assembly (`Part 2`):**
     - `certD4GeometryW123BankAssembly`: single closed, `checkDomain`-certified,
       `noShadowingNNF`-clean `TargetCalculus.RWProof` combining Packet W1 (all 51 arithmetic
       clauses, 7 ACA₀ inductions, 14 `D4GeometryArithmetic` functions), Packet W2 (all 4 scan
       inductions + 3 readouts + 3 scan laws), and Packet W3 (widest arity-8 `h546`, 2 final
       readout clauses `704, 705` / `793, 794`, 9-factor `f503` unpacker + `ValueAdjacent` laws),
       with proved `rwLen ≤ 12,040,000,000 < 2 ^ 34 < 2 ^ 35 < tower 5`, semantic soundness,
       and full `Nat` extraction (`certD4GeometryW123BankAssembly_extract_nat` +
       `certD4GeometryW123_unpack_all9_unit_readings`).
     - `certD4GeometryW123SupersetGuarded`: parametric W1+W2+W3 assembly lifting W1+W2 into
       ANY superset flat bank `bigBank` (`w1Clauses51 ⊆ bigBank`) with `+0` open weakening cost.

  3. **W1+W2+W3 + E11/D4 Budget Inequalities Assembly (`Part 3`):**
     - `certD4GeometryW123WithBudgets`: conjoins `certD4GeometryW123BankAssembly` with
       `D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull` (all 12 E11 three-cover,
       coarse-to-fine `L²`, D4 half-radius, quarter-out, mismatch margins, and 5-term
       Cauchy-Schwarz certificates) with exact tracked `rwLen`, soundness, and `extract_nat`.

  4. **Modular W4 Plug-In Combinator (`assembleD4FullBankWithColoring`) & W5 Budgets (`Part 4`):**
     - `assembleD4FullBankWithColoring` and `assembleD4SupersetBankWithColoring`: clean modular
       plug-in combinators accepting ANY W4 `AllUnitPathColoring` `CertRW [w4Form]` (without
       waiting on or importing W4), proving `checkDomain`, `noShadowingNNF = true`, soundness,
       and `rwLen < 2 ^ 35 < tower 5` (resp. `< 2 ^ 36 < tower 5` for superset banks).
     - `certDemoBankWeakeningW3Closed`: live-evaluable concrete witness demonstrating exact
       `+0` open weakening cost (`certD4BankWeakening_zeroOverhead_rwLen`).
     - `d4_w5_full_bank_assembly_rwLen_lt_2_36` & `d4_w5_full_bank_assembly_rwLen_lt_tower5`.

  Scope Boundary:
  Packet W5 assembles Packets W1, W2, W3, and `D4AndE11BudgetInequalitiesRW` into unified
  bank-guarded `CertRW` certificates, proves `+0` RW-cost superset bank weakening for arbitrary
  flat banks (221-clause, 706-clause, 789-guard, 799-clause), and provides the modular W4
  plug-in combinators. Instantiating `assembleD4FullBankWithColoring` with the concrete W4
  `D4AllUnitPathColoringRW` module awaits W4 compilation (NOT claimed as instantiated here).
-/

import ProtocolC.D4Geometry221ClausesRW
import ProtocolC.D4GeometryArithBlockRW
import ProtocolC.D4GeometryScanBlockRW
import ProtocolC.D4GeometryHornAndReadoutRW
import ProtocolC.D4AndE11BudgetInequalitiesRW

namespace ProtocolC.D4GeometryBankAssemblyRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.FriedmanBridge
open ProtocolC.D4Geometry221ClausesRW

/-! ## Part 1: Set-Quantifier Hygiene & `D4E11FlatLiteral.liftBank` (`+0` RW-Cost Superset Bank Weakening) -/

/-- Set-quantifier-free predicate enabling uniform `noShadowingNNF [] [0]`,
    `freeForSetNNF 0 0 = true`, and `substSetNNF 0 0 = id` across arbitrary flat banks. -/
def noSetQuantNNF : NNFForm → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | .mem _ _ => true
  | .nmem _ _ => true
  | .and a b => noSetQuantNNF a && noSetQuantNNF b
  | .or a b => noSetQuantNNF a && noSetQuantNNF b
  | .all _ a => noSetQuantNNF a
  | .ex _ a => noSetQuantNNF a
  | .allSet _ _ => false
  | .exSet _ _ => false

theorem noSetQuant_dual (f : NNFForm) (h : noSetQuantNNF f = true) :
    noSetQuantNNF (dualNNF f) = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and a b iha ihb | or a b iha ihb =>
    simp only [noSetQuantNNF, Bool.and_eq_true] at h
    simp only [dualNNF, noSetQuantNNF, Bool.and_eq_true]
    exact ⟨iha h.1, ihb h.2⟩
  | all _ a iha | ex _ a iha => exact iha h
  | allSet _ _ | exSet _ _ => simp [noSetQuantNNF] at h

theorem noSetQuant_bankNNF (ls : List NNFForm) (out : NNFForm)
    (hls : ∀ c ∈ ls, noSetQuantNNF c = true) (hout : noSetQuantNNF out = true) :
    noSetQuantNNF (bankNNF ls out) = true := by
  induction ls with
  | nil => exact hout
  | cons f rest ih =>
    rw [bankNNF_cons]
    simp only [noSetQuantNNF, Bool.and_eq_true]
    exact ⟨noSetQuant_dual f (hls f List.mem_cons_self),
           ih (fun c hc => hls c (List.mem_cons_of_mem f hc))⟩

theorem noShadowing_setBound_of_noSetQuant (bs : List Nat) (f : NNFForm)
    (hns : noShadowingNNF bs [] f = true) (hsq : noSetQuantNNF f = true) :
    ∀ ss, noShadowingNNF bs ss f = true := by
  induction f generalizing bs with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => intro _; rfl
  | and a b iha ihb | or a b iha ihb =>
    intro ss
    simp only [noShadowingNNF, Bool.and_eq_true] at hns ⊢
    simp only [noSetQuantNNF, Bool.and_eq_true] at hsq
    exact ⟨iha bs hns.1 hsq.1 ss, ihb bs hns.2 hsq.2 ss⟩
  | all x a iha | ex x a iha =>
    intro ss
    simp only [noShadowingNNF, Bool.and_eq_true] at hns ⊢
    exact ⟨hns.1, iha (x :: bs) hns.2 hsq ss⟩
  | allSet _ _ | exSet _ _ => simp [noSetQuantNNF] at hsq

theorem freeForSet_0_0_of_noSetQuant (f : NNFForm) (hsq : noSetQuantNNF f = true) :
    freeForSetNNF 0 0 f = true := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and a b iha ihb | or a b iha ihb =>
    simp only [noSetQuantNNF, Bool.and_eq_true] at hsq
    simp only [freeForSetNNF, Bool.and_eq_true]
    exact ⟨iha hsq.1, ihb hsq.2⟩
  | all _ a iha | ex _ a iha => exact iha hsq
  | allSet _ _ | exSet _ _ => simp [noSetQuantNNF] at hsq

theorem substSet_0_0_of_noSetQuant (f : NNFForm) (hsq : noSetQuantNNF f = true) :
    substSetNNF 0 0 f = f := by
  induction f with
  | eq _ _ | neq _ _ => rfl
  | mem t U | nmem t U =>
    simp only [substSetNNF]; split <;> rename_i h
    · simp only [beq_iff_eq] at h; subst h; rfl
    · rfl
  | and a b iha ihb | or a b iha ihb =>
    simp only [noSetQuantNNF, Bool.and_eq_true] at hsq
    simp only [substSetNNF, iha hsq.1, ihb hsq.2]
  | all _ a iha | ex _ a iha =>
    simp only [substSetNNF, iha hsq]
  | allSet _ _ | exSet _ _ => simp [noSetQuantNNF] at hsq

theorem noShadowing_allSet0_of_noSetQuant (body : NNFForm)
    (hns : noShadowingNNF [] [] body = true) (hsq : noSetQuantNNF body = true) :
    noShadowingNNF [] [] (.allSet 0 body) = true := by
  simp only [noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false, Bool.true_and]
  exact noShadowing_setBound_of_noSetQuant [] body hns hsq [0]

theorem noShadowSeq_append {Γ Δ : List NNFForm} (hΓ : noShadowSeq Γ) (hΔ : noShadowSeq Δ) :
    noShadowSeq (Γ ++ Δ) := by
  intro q hq
  rcases List.mem_append.mp hq with h1 | h2
  · exact hΓ q h1
  · exact hΔ q h2

theorem noShadowSeq_map_dual (ls : List NNFForm)
    (hls : ∀ c ∈ ls, noShadowingNNF [] [] c = true) :
    noShadowSeq (ls.map dualNNF) := by
  intro q hq
  rcases List.mem_map.mp hq with ⟨c, hc, rfl⟩
  exact noShadowing_dual (hls c hc)

theorem bankNNF_append (xs ys : List NNFForm) (out : NNFForm) :
    bankNNF (xs ++ ys) out = bankNNF xs (bankNNF ys out) := by
  induction xs with
  | nil => rfl
  | cons c rest ih => simp only [List.cons_append, bankNNF_cons, ih]

theorem bankLenSum_append (xs ys : List NNFForm) :
    bankLenSum (xs ++ ys) = bankLenSum xs + bankLenSum ys := by
  induction xs with
  | nil => simp [bankLenSum]
  | cons c rest ih =>
    have h1 : bankLenSum ((c :: rest) ++ ys) = 3 + 2 * nnfLen c + bankLenSum (rest ++ ys) := rfl
    have h2 : bankLenSum (c :: rest) = 3 + 2 * nnfLen c + bankLenSum rest := rfl
    rw [h1, h2, ih]; omega

/-- Semantic equivalence of `bankNNF ls out` in the standard model `(ℕ, 𝒫(ℕ))`:
    `bankNNF ls out` holds iff `(∀ c ∈ ls, holdsNNF env c) → holdsNNF env out`. -/
theorem holdsNNF_bankNNF_imp (env : Env) (ls : List NNFForm) (out : NNFForm) :
    holdsNNF env (bankNNF ls out) → (∀ c ∈ ls, holdsNNF env c) → holdsNNF env out := by
  induction ls with
  | nil => intro h _; exact h
  | cons c rest ih =>
    rw [bankNNF_cons]
    intro hbank hall
    rcases hbank with hneg | hrest
    · exact False.elim ((holdsNNF_dual_iff env c).mp hneg (hall c List.mem_cons_self))
    · exact ih hrest (fun g hg => hall g (List.mem_cons_of_mem c hg))

/-- **EXACT `+0` RW-Cost Bank Weakening (`certD4BankWeakening_zeroOverhead`):**
    Literal `TargetCalculus.RWProof` counterpart of `D4E11FlatLiteral.liftBank`:
    ANY open bank-guarded `CertRW` over `smallBank` (e.g. `w1Clauses51` or the 221-clause
    `D4FiniteHorizonLiteral.clauses` bank) weakens cleanly to ANY superset `noShadowing` flat
    bank `bigBank` (e.g. 706-clause `context706`, 789-guard `08ae60bf` flat bank, or
    799-clause `D4Raster799.context`) via a single `certWk` step with **EXACTLY `+0` RW-cost**! -/
def certD4BankWeakening_zeroOverhead {side : List NNFForm}
    (smallBank bigBank : List NNFForm) (out : NNFForm)
    (hsub : ∀ c ∈ smallBank, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hout : noShadowingNNF [] [] out = true)
    (hside : noShadowSeq side)
    (p : CertRW (out :: smallBank.map dualNNF ++ side)) :
    CertRW (out :: bigBank.map dualNNF ++ side) :=
  certWk
    (fun q hq => by
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hq ⊢
      rcases hq with (rfl | ⟨c, hc, rfl⟩) | hs
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨c, hsub c hc, rfl⟩)
      · exact Or.inr hs)
    (noShadowSeq_cons_of hout (noShadowSeq_append (noShadowSeq_map_dual bigBank hbig) hside))
    p

/-- **Exact `+0` RW-Cost Theorem (`certD4BankWeakening_zeroOverhead_rwLen`):**
    Bank weakening from `smallBank` to ANY superset bank `bigBank` adds **ZERO** (`+0`)
    to `rwLen`! -/
theorem certD4BankWeakening_zeroOverhead_rwLen {side : List NNFForm}
    (smallBank bigBank : List NNFForm) (out : NNFForm)
    (hsub : ∀ c ∈ smallBank, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hout : noShadowingNNF [] [] out = true)
    (hside : noShadowSeq side)
    (p : CertRW (out :: smallBank.map dualNNF ++ side)) :
    rwLen (certD4BankWeakening_zeroOverhead smallBank bigBank out hsub hbig hout hside p).1 =
      rwLen p.1 := rfl

/-- Open-to-closed superset bank lift (`liftOpenCertRW_to_superset_bank`):
    weakens `CertRW (out :: smallBank.map dualNNF)` to `bigBank` (`+0` RW-cost!) and folds
    into `CertRW [bankNNF bigBank out]` via `certBankIntro`. -/
def liftOpenCertRW_to_superset_bank
    (smallBank bigBank : List NNFForm) (out : NNFForm)
    (hsub : ∀ c ∈ smallBank, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hout : noShadowingNNF [] [] out = true)
    (p : CertRW (out :: smallBank.map dualNNF)) :
    CertRW [bankNNF bigBank out] :=
  let pOpen : CertRW (out :: smallBank.map dualNNF ++ []) :=
    certCast (by simp) p
  let pWk : CertRW (out :: bigBank.map dualNNF ++ []) :=
    certD4BankWeakening_zeroOverhead smallBank bigBank out hsub hbig hout noShadowSeq_nil pOpen
  certBankIntro bigBank out hbig hout noShadowSeq_nil pWk

theorem liftOpenCertRW_to_superset_bank_rwLen_le
    (smallBank bigBank : List NNFForm) (out : NNFForm)
    (hsub : ∀ c ∈ smallBank, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hout : noShadowingNNF [] [] out = true)
    (p : CertRW (out :: smallBank.map dualNNF)) :
    rwLen (liftOpenCertRW_to_superset_bank smallBank bigBank out hsub hbig hout p).1 ≤
      rwLen p.1 + bigBank.length * (48 + 10 * (bankLenSum bigBank + nnfLen out)) := by
  unfold liftOpenCertRW_to_superset_bank; dsimp only
  refine Nat.le_trans (certBankIntro_rwLen_le bigBank [] out hbig hout noShadowSeq_nil _) ?_
  rw [certD4BankWeakening_zeroOverhead_rwLen, certCast_rwLen, seqWidth_nil]
  rw [show 40 + 4 * 2 = 48 from rfl]
  exact Nat.le_refl _

/-- Open-to-closed superset bank lift under `.allSet 0` (`liftOpenCertRW_to_superset_allSet0`):
    weakens `CertRW (out :: smallBank.map dualNNF)` to `bigBank` (`+0` RW-cost!), folds into
    `bankNNF bigBank out`, and closes over set variable `0`. -/
def liftOpenCertRW_to_superset_allSet0
    (smallBank bigBank : List NNFForm) (out : NNFForm)
    (hsub : ∀ c ∈ smallBank, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hout : noShadowingNNF [] [] out = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true)
    (houtSq : noSetQuantNNF out = true)
    (p : CertRW (out :: smallBank.map dualNNF)) :
    CertRW [.allSet 0 (bankNNF bigBank out)] :=
  let body := bankNNF bigBank out
  have hsq : noSetQuantNNF body = true := noSetQuant_bankNNF bigBank out hbigSq houtSq
  have hnsBody : noShadowingNNF [] [] body = true := bankNNF_noShadowing bigBank out hbig hout
  have hnsAll : noShadowingNNF [] [] (.allSet 0 body) = true :=
    noShadowing_allSet0_of_noSetQuant body hnsBody hsq
  let pBank : CertRW [body] := liftOpenCertRW_to_superset_bank smallBank bigBank out hsub hbig hout p
  certAllSetIntro0 body hnsAll (freeForSet_0_0_of_noSetQuant body hsq)
    (by simp [freeSetVarsNNF])
    (certCast (by rw [substSet_0_0_of_noSetQuant body hsq]) pBank)

theorem liftOpenCertRW_to_superset_allSet0_rwLen_le
    (smallBank bigBank : List NNFForm) (out : NNFForm)
    (hsub : ∀ c ∈ smallBank, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hout : noShadowingNNF [] [] out = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true)
    (houtSq : noSetQuantNNF out = true)
    (p : CertRW (out :: smallBank.map dualNNF)) :
    rwLen (liftOpenCertRW_to_superset_allSet0 smallBank bigBank out hsub hbig hout hbigSq houtSq p).1 ≤
      rwLen p.1 +
        bigBank.length * (48 + 10 * (bankLenSum bigBank + nnfLen out)) +
        22 + 2 * (bankLenSum bigBank + nnfLen out) := by
  unfold liftOpenCertRW_to_superset_allSet0; dsimp only
  rw [certAllSetIntro0_rwLen, certCast_rwLen]
  have hbank := liftOpenCertRW_to_superset_bank_rwLen_le smallBank bigBank out hsub hbig hout p
  have hlenBody := nnfLen_bankNNF_le bigBank out
  have hAllLen : nnfLen (.allSet 0 (bankNNF bigBank out)) ≤ 4 + nnfLen (bankNNF bigBank out) := by
    generalize bankNNF bigBank out = b
    simp only [nnfLen]; omega
  omega

/-- Zero-cut prefix padding: lifts ANY already-closed `CertRW (bankNNF smallBank out :: side)`
    to `CertRW (bankNNF (extra ++ smallBank) out :: side)` using `certBankPad`. -/
def certBankPadPrefix {side : List NNFForm}
    (extra smallBank : List NNFForm) (out : NNFForm)
    (hextra : ∀ c ∈ extra, noShadowingNNF [] [] c = true)
    (hsmall : ∀ c ∈ smallBank, noShadowingNNF [] [] c = true)
    (hout : noShadowingNNF [] [] out = true)
    (hside : noShadowSeq side)
    (p : CertRW (bankNNF smallBank out :: side)) :
    CertRW (bankNNF (extra ++ smallBank) out :: side) :=
  certCast (by rw [bankNNF_append])
    (certBankPad extra (bankNNF smallBank out) hextra
      (bankNNF_noShadowing smallBank out hsmall hout) hside p)

theorem certBankPadPrefix_rwLen_le {side : List NNFForm}
    (extra smallBank : List NNFForm) (out : NNFForm)
    (hextra : ∀ c ∈ extra, noShadowingNNF [] [] c = true)
    (hsmall : ∀ c ∈ smallBank, noShadowingNNF [] [] c = true)
    (hout : noShadowingNNF [] [] out = true)
    (hside : noShadowSeq side)
    (p : CertRW (bankNNF smallBank out :: side)) :
    rwLen (certBankPadPrefix extra smallBank out hextra hsmall hout hside p).1 ≤
      rwLen p.1 +
        extra.length * (8 + 2 * seqWidth side + 2 * (bankLenSum extra + bankLenSum smallBank + nnfLen out)) := by
  unfold certBankPadPrefix
  rw [certCast_rwLen]
  refine Nat.le_trans (certBankPad_rwLen_le extra (bankNNF smallBank out) hextra _ hside p) ?_
  have hlen := nnfLen_bankNNF_le smallBank out
  exact Nat.add_le_add_left (Nat.mul_le_mul_left extra.length (by omega)) _

/-- Helper: sum of `rwLen` over per-clause tautology certificates for `smallBank`. -/
def sumTautRwLen : (ls : List NNFForm) → (∀ c ∈ ls, CertRW [dualNNF c, c]) → Nat
  | [], _ => 0
  | c :: rest, f =>
    rwLen (f c List.mem_cons_self).1 +
      sumTautRwLen rest (fun g hg => f g (List.mem_cons_of_mem c hg))

/-- Structural bank-unfolding bridge for arbitrary superset banks `smallBank ⊆ bigBank`:
    derives `CertRW (dualNNF (bankNNF smallBank out) :: out :: bigBank.map dualNNF)`
    purely from per-clause tautologies and `pTautOut`. -/
private def certBankUnfoldBridge
    (smallBank bigBank : List NNFForm) (out : NNFForm)
    (hsub : ∀ c ∈ smallBank, c ∈ bigBank)
    (hsmall : ∀ c ∈ smallBank, noShadowingNNF [] [] c = true)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hout : noShadowingNNF [] [] out = true)
    (pTautOut : CertRW [dualNNF out, out])
    (pTautC : ∀ c ∈ smallBank, CertRW [dualNNF c, c]) :
    CertRW (dualNNF (bankNNF smallBank out) :: out :: bigBank.map dualNNF) :=
  match smallBank with
  | [] =>
    certWk
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        rcases hq with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
      (noShadowSeq_cons_of (noShadowing_dual hout)
        (noShadowSeq_cons_of hout (noShadowSeq_map_dual bigBank hbig)))
      pTautOut
  | c :: rest =>
    have hc : noShadowingNNF [] [] c = true := hsmall c List.mem_cons_self
    have hrest : ∀ g ∈ rest, noShadowingNNF [] [] g = true :=
      fun g hg => hsmall g (List.mem_cons_of_mem c hg)
    have hsubRest : ∀ g ∈ rest, g ∈ bigBank :=
      fun g hg => hsub g (List.mem_cons_of_mem c hg)
    have hside : noShadowSeq (out :: bigBank.map dualNNF) :=
      noShadowSeq_cons_of hout (noShadowSeq_map_dual bigBank hbig)
    have hcd : noShadowingNNF [] [] (dualNNF (dualNNF c)) = true :=
      noShadowing_dual (noShadowing_dual hc)
    have hbankRestD : noShadowingNNF [] [] (dualNNF (bankNNF rest out)) = true :=
      noShadowing_dual (bankNNF_noShadowing rest out hrest hout)
    let pLeft0 : CertRW [dualNNF c, dualNNF (dualNNF c)] :=
      certCast (by rw [dualNNF_involutive]) (pTautC c List.mem_cons_self)
    let pLeft : CertRW (dualNNF (dualNNF c) :: out :: bigBank.map dualNNF) :=
      certWk
        (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hq ⊢
          rcases hq with rfl | rfl
          · exact Or.inr (Or.inr ⟨c, hsub c List.mem_cons_self, rfl⟩)
          · exact Or.inl rfl)
        (noShadowSeq_cons_of hcd hside)
        pLeft0
    let pRight : CertRW (dualNNF (bankNNF rest out) :: out :: bigBank.map dualNNF) :=
      certBankUnfoldBridge rest bigBank out hsubRest hrest hbig hout pTautOut
        (fun g hg => pTautC g (List.mem_cons_of_mem c hg))
    certCast (by rw [bankNNF_cons]; rfl)
      (certAndIntro hcd hbankRestD hside pLeft pRight)

private theorem certBankUnfoldBridge_rwLen_le :
    ∀ (smallBank bigBank : List NNFForm) (out : NNFForm)
      (hsub : ∀ c ∈ smallBank, c ∈ bigBank)
      (hsmall : ∀ c ∈ smallBank, noShadowingNNF [] [] c = true)
      (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
      (hout : noShadowingNNF [] [] out = true)
      (pTautOut : CertRW [dualNNF out, out])
      (pTautC : ∀ c ∈ smallBank, CertRW [dualNNF c, c]),
      rwLen (certBankUnfoldBridge smallBank bigBank out hsub hsmall hbig hout pTautOut pTautC).1 ≤
        rwLen pTautOut.1 + sumTautRwLen smallBank pTautC +
          smallBank.length * (12 + 2 * seqWidth (out :: bigBank.map dualNNF) +
            4 * (bankLenSum smallBank + nnfLen out))
  | [], _, _, _, _, _, _, _, _ => by
    simp only [certBankUnfoldBridge, certWk_rwLen, sumTautRwLen, List.length_nil,
      Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl _
  | c :: rest, bigBank, out, hsub, hsmall, hbig, hout, pTautOut, pTautC => by
    have hrest : ∀ g ∈ rest, noShadowingNNF [] [] g = true :=
      fun g hg => hsmall g (List.mem_cons_of_mem c hg)
    have hsubRest : ∀ g ∈ rest, g ∈ bigBank :=
      fun g hg => hsub g (List.mem_cons_of_mem c hg)
    change rwLen (certCast _ (certAndIntro _ _ _ _ _)).1 ≤ _
    rw [certCast_rwLen, certAndIntro_rwLen, certWk_rwLen, certCast_rwLen]
    have hrec := certBankUnfoldBridge_rwLen_le rest bigBank out hsubRest hrest hbig hout pTautOut
      (fun g hg => pTautC g (List.mem_cons_of_mem c hg))
    have hsw := seqWidth_cons_le
      (.and (dualNNF (dualNNF c)) (dualNNF (bankNNF rest out))) (out :: bigBank.map dualNNF)
    have hlenAnd : nnfLen (.and (dualNNF (dualNNF c)) (dualNNF (bankNNF rest out))) ≤
        2 * (bankLenSum (c :: rest) + nnfLen out) := by
      have hd := nnfLen_dualNNF_le (bankNNF (c :: rest) out)
      have hb := nnfLen_bankNNF_le (c :: rest) out
      have hdeq : dualNNF (bankNNF (c :: rest) out) =
          .and (dualNNF (dualNNF c)) (dualNNF (bankNNF rest out)) := by
        rw [bankNNF_cons]; rfl
      rw [← hdeq]; omega
    have hsum : bankLenSum (c :: rest) = 3 + 2 * nnfLen c + bankLenSum rest := rfl
    have hmul : rest.length * (12 + 2 * seqWidth (out :: bigBank.map dualNNF) +
          4 * (bankLenSum rest + nnfLen out)) ≤
        rest.length * (12 + 2 * seqWidth (out :: bigBank.map dualNNF) +
          4 * (bankLenSum (c :: rest) + nnfLen out)) :=
      Nat.mul_le_mul_left rest.length (by omega)
    have hsumT : sumTautRwLen (c :: rest) pTautC =
        rwLen (pTautC c List.mem_cons_self).1 +
          sumTautRwLen rest (fun g hg => pTautC g (List.mem_cons_of_mem c hg)) := rfl
    rw [hsumT, List.length_cons, Nat.succ_mul]
    omega

/-- **Closed-to-Closed Superset Bank Weakening with Explicit Tautologies
    (`certBankWeakeningCutWithTauts`):**
    Weakens ANY closed `CertRW [bankNNF smallBank out]` to `CertRW [bankNNF bigBank out]` for
    ANY superset bank `bigBank` (`∀ c ∈ smallBank, c ∈ bigBank`, arbitrary order/interleaving!),
    with an explicit closed-form algebraic `rwLen` bound. -/
def certBankWeakeningCutWithTauts
    (smallBank bigBank : List NNFForm) (out : NNFForm)
    (hsub : ∀ c ∈ smallBank, c ∈ bigBank)
    (hsmall : ∀ c ∈ smallBank, noShadowingNNF [] [] c = true)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hout : noShadowingNNF [] [] out = true)
    (pTautOut : CertRW [dualNNF out, out])
    (pTautC : ∀ c ∈ smallBank, CertRW [dualNNF c, c])
    (p : CertRW [bankNNF smallBank out]) :
    CertRW [bankNNF bigBank out] :=
  have hbankSmall : noShadowingNNF [] [] (bankNNF smallBank out) = true :=
    bankNNF_noShadowing smallBank out hsmall hout
  have hside : noShadowSeq (out :: bigBank.map dualNNF) :=
    noShadowSeq_cons_of hout (noShadowSeq_map_dual bigBank hbig)
  let pL : CertRW (bankNNF smallBank out :: out :: bigBank.map dualNNF) :=
    certWk (fun q hq => by simp at hq ⊢; exact Or.inl hq) (noShadowSeq_cons_of hbankSmall hside) p
  let pR : CertRW (dualNNF (bankNNF smallBank out) :: out :: bigBank.map dualNNF) :=
    certBankUnfoldBridge smallBank bigBank out hsub hsmall hbig hout pTautOut pTautC
  let pOpen : CertRW (out :: bigBank.map dualNNF) :=
    certCut (bankNNF smallBank out) hside pL pR
  certBankIntro bigBank out hbig hout noShadowSeq_nil (certCast (by simp) pOpen)

theorem certBankWeakeningCutWithTauts_rwLen_le
    (smallBank bigBank : List NNFForm) (out : NNFForm)
    (hsub : ∀ c ∈ smallBank, c ∈ bigBank)
    (hsmall : ∀ c ∈ smallBank, noShadowingNNF [] [] c = true)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hout : noShadowingNNF [] [] out = true)
    (pTautOut : CertRW [dualNNF out, out])
    (pTautC : ∀ c ∈ smallBank, CertRW [dualNNF c, c])
    (p : CertRW [bankNNF smallBank out]) :
    rwLen (certBankWeakeningCutWithTauts smallBank bigBank out hsub hsmall hbig hout pTautOut pTautC p).1 ≤
      rwLen p.1 + rwLen pTautOut.1 + sumTautRwLen smallBank pTautC +
        8 + 2 * seqWidth (out :: bigBank.map dualNNF) + (bankLenSum smallBank + nnfLen out) +
        smallBank.length * (12 + 2 * seqWidth (out :: bigBank.map dualNNF) +
          4 * (bankLenSum smallBank + nnfLen out)) +
        bigBank.length * (48 + 10 * (bankLenSum bigBank + nnfLen out)) := by
  unfold certBankWeakeningCutWithTauts; dsimp only
  refine Nat.le_trans (certBankIntro_rwLen_le bigBank [] out hbig hout noShadowSeq_nil _) ?_
  rw [certCast_rwLen, certCut_rwLen, certWk_rwLen, seqWidth_nil]
  rw [show 40 + 4 * 2 = 48 from rfl]
  have hbr := certBankUnfoldBridge_rwLen_le smallBank bigBank out hsub hsmall hbig hout pTautOut pTautC
  have hlenS := nnfLen_bankNNF_le smallBank out
  omega

/-- **General Closed-to-Closed Superset Bank Lift (`liftCertRW_to_superset_bank`):**
    Lifts ANY closed `CertRW [bankNNF smallBank out]` to ANY superset `noShadowing` flat bank
    `bigBank` (`∀ c ∈ smallBank, c ∈ bigBank`) automatically using `rwProof_alpha_tautology`! -/
def liftCertRW_to_superset_bank
    (smallBank bigBank : List NNFForm) (out : NNFForm)
    (hsub : ∀ c ∈ smallBank, c ∈ bigBank)
    (hsmall : ∀ c ∈ smallBank, noShadowingNNF [] [] c = true)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hout : noShadowingNNF [] [] out = true)
    (p : CertRW [bankNNF smallBank out]) :
    CertRW [bankNNF bigBank out] :=
  certBankWeakeningCutWithTauts smallBank bigBank out hsub hsmall hbig hout
    (rwProof_alpha_tautology out hout)
    (fun c hc => rwProof_alpha_tautology c (hsmall c hc))
    p

/-- **Closed `.allSet 0` Superset Bank Lift (`liftAllSet0CertRW_to_superset_bank`):**
    Lifts ANY closed bank-guarded sentence `CertRW [.allSet 0 (bankNNF smallBank out)]`
    to `CertRW [.allSet 0 (bankNNF bigBank out)]` for ANY set-quantifier-free, shadowing-free
    superset flat bank `bigBank` (`smallBank ⊆ bigBank`)! -/
def liftAllSet0CertRW_to_superset_bank
    (smallBank bigBank : List NNFForm) (out : NNFForm)
    (hsub : ∀ c ∈ smallBank, c ∈ bigBank)
    (hsmall : ∀ c ∈ smallBank, noShadowingNNF [] [] c = true)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hout : noShadowingNNF [] [] out = true)
    (hsmallSq : ∀ c ∈ smallBank, noSetQuantNNF c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true)
    (houtSq : noSetQuantNNF out = true)
    (p : CertRW [.allSet 0 (bankNNF smallBank out)]) :
    CertRW [.allSet 0 (bankNNF bigBank out)] :=
  let bodyS := bankNNF smallBank out
  let bodyB := bankNNF bigBank out
  have hsqS : noSetQuantNNF bodyS = true := noSetQuant_bankNNF smallBank out hsmallSq houtSq
  have hsqB : noSetQuantNNF bodyB = true := noSetQuant_bankNNF bigBank out hbigSq houtSq
  have hnsS : noShadowingNNF [] [] (.allSet 0 bodyS) = true :=
    noShadowing_allSet0_of_noSetQuant bodyS (bankNNF_noShadowing smallBank out hsmall hout) hsqS
  have hnsB : noShadowingNNF [] [] (.allSet 0 bodyB) = true :=
    noShadowing_allSet0_of_noSetQuant bodyB (bankNNF_noShadowing bigBank out hbig hout) hsqB
  let pInst : CertRW [bodyS] :=
    certCast (by rw [substSet_0_0_of_noSetQuant bodyS hsqS])
      (certAllSetInst 0 hnsS (freeForSet_0_0_of_noSetQuant bodyS hsqS) p)
  let pLift : CertRW [bodyB] :=
    liftCertRW_to_superset_bank smallBank bigBank out hsub hsmall hbig hout pInst
  certAllSetIntro0 bodyB hnsB (freeForSet_0_0_of_noSetQuant bodyB hsqB)
    (by simp [freeSetVarsNNF])
    (certCast (by rw [substSet_0_0_of_noSetQuant bodyB hsqB]) pLift)

private theorem w1ArithSummaryForm_noSetQuant :
    noSetQuantNNF D4GeometryArithBlockRW.w1ArithSummaryForm = true := by
  simp [D4GeometryArithBlockRW.w1ArithSummaryForm,
    D4GeometryArithBlockRW.w1ArithPartA, D4GeometryArithBlockRW.w1ArithPartB,
    D4GeometryArithBlockRW.h67AddForm, D4GeometryArithBlockRW.h157MulForm,
    D4GeometryArithBlockRW.h27PredForm, D4GeometryArithBlockRW.h27SuccForm,
    D4GeometryArithBlockRW.h50ZeroForm, D4GeometryArithBlockRW.h50SuccForm,
    D4GeometryArithBlockRW.h17PosForm, D4GeometryArithBlockRW.h17SuccForm,
    D4GeometryArithBlockRW.h63SubForm, D4GeometryArithBlockRW.h63ZeroRightForm,
    D4GeometryArithBlockRW.h30LeForm, D4GeometryArithBlockRW.h66EqForm,
    D4GeometryArithBlockRW.h99PowerForm, D4GeometryArithBlockRW.h99BaseForm,
    D4GeometryArithBlockRW.h148ChooseForm, D4GeometryArithBlockRW.h131DivrevForm,
    D4GeometryArithBlockRW.h131ZeroRightForm, D4GeometryArithBlockRW.h129QuotForm,
    D4GeometryArithBlockRW.h124RemForm, D4GeometryArithBlockRW.h115DigitForm,
    noSetQuantNNF]

/-- **Concrete W1 → Superset Bank Lift (`certW1LiftToSupersetBank`):**
    Weakens W1's literal 51-clause arithmetic derivation `certW1ArithSummary` into ANY larger
    `noShadowing`, set-quantifier-free flat bank `bigBank` (e.g., 221-clause
    `D4FiniteHorizonLiteral.clauses`, 706-clause `context706`, 789-guard `08ae60bf` flat bank,
    or 799-clause `D4Raster799.context`) with **`+0` open weakening cost** and exact tracked
    closed `rwLen` bound! -/
def certW1LiftToSupersetBank (bigBank : List NNFForm)
    (hsub : ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true) :
    CertRW [.allSet 0 (bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm)] :=
  liftOpenCertRW_to_superset_allSet0 D4GeometryArithBlockRW.w1Clauses51 bigBank
    D4GeometryArithBlockRW.w1ArithSummaryForm hsub hbig
    D4GeometryArithBlockRW.w1ArithSummaryForm_noShadowing hbigSq w1ArithSummaryForm_noSetQuant
    D4GeometryArithBlockRW.certW1ArithSummary

theorem certW1LiftToSupersetBank_rwLen_le (bigBank : List NNFForm)
    (hsub : ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true) :
    rwLen (certW1LiftToSupersetBank bigBank hsub hbig hbigSq).1 ≤
      11300000000 +
        bigBank.length * (48 + 10 * (bankLenSum bigBank + 25000)) +
        22 + 2 * (bankLenSum bigBank + 25000) := by
  unfold certW1LiftToSupersetBank
  refine Nat.le_trans (liftOpenCertRW_to_superset_allSet0_rwLen_le _ _ _ _ _ _ _ _ _) ?_
  have h1 : rwLen (Γ := D4GeometryArithBlockRW.w1ArithSummaryForm ::
      D4GeometryArithBlockRW.w1Clauses51.map dualNNF) D4GeometryArithBlockRW.certW1ArithSummary.1 ≤ 11300000000 :=
    D4GeometryArithBlockRW.certW1ArithSummary_rwLen_le
  have h2 := D4GeometryArithBlockRW.w1ArithSummaryForm_len
  have hmul : bigBank.length * (48 + 10 * (bankLenSum bigBank + nnfLen D4GeometryArithBlockRW.w1ArithSummaryForm)) ≤
      bigBank.length * (48 + 10 * (bankLenSum bigBank + 25000)) :=
    Nat.mul_le_mul_left bigBank.length (by omega)
  omega

/-- For ANY superset flat bank of `≤ 800` clauses (covering 221-clause, 706-clause, 789-guard
    `08ae60bf`, and 799-clause banks) with `bankLenSum ≤ 2,500,000`, the lifted W1 proof stays
    strictly below `2 ^ 35 < tower 5`! -/
theorem certW1LiftToSupersetBank_rwLen_lt_2_35 (bigBank : List NNFForm)
    (hsub : ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true)
    (hlen : bigBank.length ≤ 800) (hsum : bankLenSum bigBank ≤ 2500000) :
    rwLen (certW1LiftToSupersetBank bigBank hsub hbig hbigSq).1 < 2 ^ 35 := by
  have hle := certW1LiftToSupersetBank_rwLen_le bigBank hsub hbig hbigSq
  have hmul : bigBank.length * (48 + 10 * (bankLenSum bigBank + 25000)) ≤
      800 * (48 + 10 * (2500000 + 25000)) :=
    Nat.mul_le_mul hlen (by omega)
  have hpow : 11300000000 + 800 * (48 + 10 * (2500000 + 25000)) + 22 + 2 * (2500000 + 25000) < 2 ^ 35 := by
    omega
  omega

/-- Even for ultra-wide superset banks up to `1000` clauses and `bankLenSum ≤ 20,000,000`,
    the lifted W1 proof stays strictly below `2 ^ 38 < tower 5`! -/
theorem certW1LiftToSupersetBank_rwLen_lt_2_38 (bigBank : List NNFForm)
    (hsub : ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true)
    (hlen : bigBank.length ≤ 1000) (hsum : bankLenSum bigBank ≤ 20000000) :
    rwLen (certW1LiftToSupersetBank bigBank hsub hbig hbigSq).1 < 2 ^ 38 := by
  have hle := certW1LiftToSupersetBank_rwLen_le bigBank hsub hbig hbigSq
  have hmul : bigBank.length * (48 + 10 * (bankLenSum bigBank + 25000)) ≤
      1000 * (48 + 10 * (20000000 + 25000)) :=
    Nat.mul_le_mul hlen (by omega)
  have hpow : 11300000000 + 1000 * (48 + 10 * (20000000 + 25000)) + 22 + 2 * (20000000 + 25000) < 2 ^ 38 := by
    omega
  omega

theorem certW1LiftToSupersetBank_rwLen_lt_tower5 (bigBank : List NNFForm)
    (hsub : ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true)
    (hlen : bigBank.length ≤ 1000) (hsum : bankLenSum bigBank ≤ 20000000) :
    rwLen (certW1LiftToSupersetBank bigBank hsub hbig hbigSq).1 < tower 5 :=
  Nat.lt_trans (certW1LiftToSupersetBank_rwLen_lt_2_38 bigBank hsub hbig hbigSq hlen hsum)
    (Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5)

/-! ## Part 2: Unified Bank-Guarded Master W1+W2+W3 Assembly (`certD4GeometryW123BankAssembly`) -/

/-- Exact closed target sentence of the unified W1+W2+W3 D4 Geometry bank assembly:
    1. **W1 (`d4GeomW1ArithTarget`):** `.allSet 0 (bankNNF w1Clauses51 w1ArithSummaryForm)`
       (all 51 arithmetic clauses, all 7 ACA₀ primitive-recursion inductions, all 14
       `D4GeometryArithmetic` functions + exact PA identities),
    2. **W2 (`d4GeomW2ScanBlockForm`):** all 3 indicator readouts (`pos_read`, `zero_read`,
       `le_read`) + all 3 geometric scan laws (`readings`/`f545`, `pairs`/`f535`, `proper`/`f533`
       + `choose` indicator + `1 ≠ 0`),
    3. **W3 (`d4GeomW3HornReadoutBlockForm`):** closed 2-clause final readout (`cl. 704, 705` /
       `793, 794`) + closed widest arity-8 `h546` (`cl. 699`) + 9-factor `f503` unpacker +
       all 4 `Tree3D4GeometryValueAdjacent` bridge laws. -/
def d4GeometryW123BankAssemblyTarget : NNFForm :=
  .and D4GeometryArithBlockRW.d4GeomW1ArithTarget
    (.and D4GeometryScanBlockRW.d4GeomW2ScanBlockForm
      D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm)

theorem d4GeometryW123BankAssemblyTarget_noShadowing :
    noShadowingNNF [] [] d4GeometryW123BankAssemblyTarget = true := by
  simp only [d4GeometryW123BankAssemblyTarget, noShadowingNNF, Bool.and_eq_true]
  exact ⟨D4GeometryArithBlockRW.d4GeomW1ArithTarget_noShadowing,
    D4GeometryScanBlockRW.certD4GeomW2ScanBlock_noShadowing,
    D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_noShadowing⟩

/-- Compact algebraic `nnfLen` upper bound for the W2+W3 sub-conjunction. -/
private theorem w23Form_nnfLen_le :
    nnfLen (.and D4GeometryScanBlockRW.d4GeomW2ScanBlockForm
      D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm) ≤ 6000 := by
  have h2 : nnfLen D4GeometryScanBlockRW.d4GeomW2ScanBlockForm ≤ 500 := by decide
  have h3 : nnfLen D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm ≤ 5200 := by decide
  simp only [nnfLen]; omega

/-- Compact algebraic `nnfLen` upper bound for W1's closed bank-guarded target. -/
theorem d4GeomW1ArithTarget_nnfLen_le :
    nnfLen D4GeometryArithBlockRW.d4GeomW1ArithTarget ≤ 440000 := by
  have hbank := D4GeometryArithBlockRW.bankLenSum_w1Clauses51_le
  have hout := D4GeometryArithBlockRW.w1ArithSummaryForm_len
  have hbody := nnfLen_bankNNF_le D4GeometryArithBlockRW.w1Clauses51
    D4GeometryArithBlockRW.w1ArithSummaryForm
  have hAll : nnfLen D4GeometryArithBlockRW.d4GeomW1ArithTarget ≤
      4 + nnfLen (bankNNF D4GeometryArithBlockRW.w1Clauses51
        D4GeometryArithBlockRW.w1ArithSummaryForm) := by
    unfold D4GeometryArithBlockRW.d4GeomW1ArithTarget
    generalize bankNNF D4GeometryArithBlockRW.w1Clauses51
      D4GeometryArithBlockRW.w1ArithSummaryForm = b
    simp only [nnfLen]; omega
  omega

theorem d4GeometryW123BankAssemblyTarget_nnfLen_le :
    nnfLen d4GeometryW123BankAssemblyTarget ≤ 450000 := by
  have h1 := d4GeomW1ArithTarget_nnfLen_le
  have h23 := w23Form_nnfLen_le
  have heq : nnfLen d4GeometryW123BankAssemblyTarget =
      1 + nnfLen D4GeometryArithBlockRW.d4GeomW1ArithTarget +
        nnfLen (.and D4GeometryScanBlockRW.d4GeomW2ScanBlockForm
          D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm) := rfl
  omega

/-- Closed empty-context binary conjunction helper with clean algebraic `rwLen` identity. -/
private def certAndClosed {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b]) : CertRW [.and a b] :=
  certAndIntro ha hb noShadowSeq_nil pa pb

private theorem certAndClosed_rwLen {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b]) :
    rwLen (certAndClosed ha hb pa pb).1 =
      12 + 2 * nnfLen (.and a b) + rwLen pa.1 + rwLen pb.1 := by
  unfold certAndClosed
  rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  omega

/-- **MASTER PACKET W5 W1+W2+W3 BANK ASSEMBLY (`certD4GeometryW123BankAssembly`):**
    Single closed, `checkDomain`-certified, `noShadowingNNF`-clean `TargetCalculus.RWProof`
    unifying Packet W1 (`51` arith clauses, `< 2^34`), Packet W2 (`4` scan inductions +
    readouts, `< 2^24`), and Packet W3 (Horn + `h546` arity-8 + 2 readout clauses + 9-factor
    `f503` unpacker + `ValueAdjacent` laws, `< 2^24`)! -/
def certD4GeometryW123BankAssembly : CertRW [d4GeometryW123BankAssemblyTarget] :=
  let pW23 : CertRW [.and D4GeometryScanBlockRW.d4GeomW2ScanBlockForm
      D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm] :=
    certAndClosed
      D4GeometryScanBlockRW.certD4GeomW2ScanBlock_noShadowing
      D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_noShadowing
      D4GeometryScanBlockRW.certD4GeomW2ScanBlock
      D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock
  have hns23 : noShadowingNNF [] []
      (.and D4GeometryScanBlockRW.d4GeomW2ScanBlockForm
        D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm) = true := by
    simp only [noShadowingNNF, Bool.and_eq_true]
    exact ⟨D4GeometryScanBlockRW.certD4GeomW2ScanBlock_noShadowing,
           D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_noShadowing⟩
  certAndClosed
    D4GeometryArithBlockRW.d4GeomW1ArithTarget_noShadowing hns23
    D4GeometryArithBlockRW.certD4GeomW1ArithBlock pW23

theorem certD4GeometryW123BankAssembly_checkDomain :
    checkDomain certD4GeometryW123BankAssembly.1 :=
  certD4GeometryW123BankAssembly.2

theorem certD4GeometryW123BankAssembly_rwLen_le :
    rwLen certD4GeometryW123BankAssembly.1 ≤ 12040000000 := by
  unfold certD4GeometryW123BankAssembly; dsimp only
  change rwLen (certAndClosed _ _ _ _).1 ≤ 12040000000
  rw [certAndClosed_rwLen, certAndClosed_rwLen]
  have h1 := D4GeometryArithBlockRW.certD4GeomW1ArithBlock_rwLen_le
  have h2 := D4GeometryScanBlockRW.certD4GeomW2ScanBlock_rwLen_lt_2_24
  have h3 := D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_rwLen_lt_2_24
  have hlen123 : nnfLen (.and D4GeometryArithBlockRW.d4GeomW1ArithTarget
      (.and D4GeometryScanBlockRW.d4GeomW2ScanBlockForm
        D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm)) ≤ 450000 :=
    d4GeometryW123BankAssemblyTarget_nnfLen_le
  have hlen23 := w23Form_nnfLen_le
  omega

theorem certD4GeometryW123BankAssembly_rwLen_lt_2_34 :
    rwLen certD4GeometryW123BankAssembly.1 < 2 ^ 34 :=
  Nat.lt_of_le_of_lt certD4GeometryW123BankAssembly_rwLen_le (by decide)

theorem certD4GeometryW123BankAssembly_rwLen_lt_2_35 :
    rwLen certD4GeometryW123BankAssembly.1 < 2 ^ 35 :=
  Nat.lt_trans certD4GeometryW123BankAssembly_rwLen_lt_2_34 (by decide)

theorem certD4GeometryW123BankAssembly_rwLen_lt_tower5 :
    rwLen certD4GeometryW123BankAssembly.1 < tower 5 :=
  Nat.lt_trans certD4GeometryW123BankAssembly_rwLen_lt_2_35
    (Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5)

/-- Standard-model soundness of `certD4GeometryW123BankAssembly` in `(ℕ, 𝒫(ℕ))`. -/
theorem certD4GeometryW123BankAssembly_sound (env : Env) :
    holdsNNF env d4GeometryW123BankAssemblyTarget := by
  have h := rwProof_sound_sequent certD4GeometryW123BankAssembly.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-- Exact Cantor pairing matching `D4GeometryArithBlockRW.pairTerm` and `D4NativePathFields.pair`. -/
def d4Pair (a b : Nat) : Nat := (a + b) * (a + b) + a

theorem evalTerm_w1_numTerm (ρ : Nat → Nat) (k : Nat) :
    evalTerm ρ (D4GeometryArithBlockRW.numTerm k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [D4GeometryArithBlockRW.numTerm, evalTerm, ih]

theorem evalTerm_w1_pairTerm (ρ : Nat → Nat) (a b : Term) :
    evalTerm ρ (D4GeometryArithBlockRW.pairTerm a b) = d4Pair (evalTerm ρ a) (evalTerm ρ b) := rfl

private theorem updateNum_eq_beq_w5 (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- **Complete W1+W2+W3 `Nat` Extraction (`certD4GeometryW123BankAssembly_extract_nat`):**
    Extracts the ENTIRE W1+W2+W3 D4 geometry arithmetic, scan, and 9-factor readout contract
    directly from the single kernel-checked `TargetCalculus.RWProof` term
    `certD4GeometryW123BankAssembly`:
    1. **W1 (51-clause bank-guarded arithmetic):** for ANY graph set `S : Nat → Prop`
       satisfying all 51 exact W1 clauses, `S` realizes ALL 14 `D4GeometryArithmetic` functions
       with exact PA identities (`add=67` exact `a+b`, `mul=157` exact `a*b`, `pred=27` total +
       `pred(S a)=a`, `zero=50` total + `zero(S a)=0`, `positive=17` total + `positive(S a)=1`,
       `sub=63` total + `sub a 0=a`, `le=30`, `eq=66`, `power=99` total + `power a 0=1`,
       `choose=148`, `divrev=131` total + `divrev a 0=0`, `quot=129`, `rem=124`, `digit=115`),
    2. **W2 (3 readouts + 3 geometric scan laws + `1 ≠ 0`),**
    3. **W3 (9-factor `f503` unpack + 4 `ValueAdjacent` bridge laws).** -/
theorem certD4GeometryW123BankAssembly_extract_nat (env : Env) :
    -- (1) W1: 51-clause bank-guarded exact graph realizations for all 14 arithmetic functions
    (∀ S : Nat → Prop,
      (∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, holdsNNF (envUpdateSet env 0 S) c) →
      (∀ a b : Nat, S (d4Pair 67 (d4Pair a (d4Pair b (a + b))))) ∧
      (∀ a b : Nat, S (d4Pair 157 (d4Pair a (d4Pair b (a * b))))) ∧
      (∀ a : Nat, ∃ z, S (d4Pair 27 (d4Pair a z))) ∧
      (∀ a : Nat, S (d4Pair 27 (d4Pair (a + 1) a))) ∧
      (∀ a : Nat, ∃ z, S (d4Pair 50 (d4Pair a z))) ∧
      (∀ a : Nat, S (d4Pair 50 (d4Pair (a + 1) 0))) ∧
      (∀ a : Nat, ∃ z, S (d4Pair 17 (d4Pair a z))) ∧
      (∀ a : Nat, S (d4Pair 17 (d4Pair (a + 1) 1))) ∧
      (∀ a b : Nat, ∃ z, S (d4Pair 63 (d4Pair a (d4Pair b z)))) ∧
      (∀ a : Nat, S (d4Pair 63 (d4Pair a (d4Pair 0 a)))) ∧
      (∀ a b : Nat, ∃ z, S (d4Pair 30 (d4Pair a (d4Pair b z)))) ∧
      (∀ a b : Nat, ∃ z, S (d4Pair 66 (d4Pair a (d4Pair b z)))) ∧
      (∀ a b : Nat, ∃ z, S (d4Pair 99 (d4Pair a (d4Pair b z)))) ∧
      (∀ a : Nat, S (d4Pair 99 (d4Pair a (d4Pair 0 1)))) ∧
      (∀ a b c : Nat, ∃ z, S (d4Pair 148 (d4Pair (d4Pair a b) (d4Pair c z)))) ∧
      (∀ a b : Nat, ∃ z, S (d4Pair 131 (d4Pair a (d4Pair b z)))) ∧
      (∀ a : Nat, S (d4Pair 131 (d4Pair a (d4Pair 0 0)))) ∧
      (∀ a b : Nat, ∃ z, S (d4Pair 129 (d4Pair a (d4Pair b z)))) ∧
      (∀ a b : Nat, ∃ z, S (d4Pair 124 (d4Pair a (d4Pair b z)))) ∧
      (∀ a b c : Nat, ∃ z, S (d4Pair 115 (d4Pair (d4Pair a b) (d4Pair c z))))) ∧
    -- (2) W2: 3 readouts + 3 geometric scan laws + 1 ≠ 0
    ((∀ a y : Nat, (a = 0 → y = 0) → y ≠ 0 → 0 < a) ∧
     (∀ a y : Nat, (∀ k : Nat, a = k + 1 → y = 0) → y ≠ 0 → a = 0) ∧
     (∀ a b d y : Nat, (∀ k : Nat, d = k + 1 → y = 0) → (d = 0 → a ≤ b) → y ≠ 0 → a ≤ b) ∧
     (∀ x y : Nat, x + y = 0 → x = 0 ∧ y = 0) ∧
     (∀ a b c d : Nat, a = b → c = d → a + c = b + d) ∧
     (∀ x y : Nat, x * y ≠ 0 → x ≠ 0 ∧ y ≠ 0) ∧
     (∀ a b c d : Nat, a = b → c = d → a * c = b * d) ∧
     (∀ b : Nat, 1 * b + 0 * 1 = b ∧ 0 * b + 1 * 1 = 1) ∧
     ((1 : Nat) ≠ 0)) ∧
    -- (3) W3: 9-factor f503 unpack + 4 ValueAdjacent bridge laws
    ((∀ f1 f2 f3 f4 f5 f6 f7 f8 f9 : Nat,
       (((((((((1 * f1) * f2) * f3) * f4) * f5) * f6) * f7) * f8) * f9) = 1 →
       f1 ≠ 0 ∧ f2 ≠ 0 ∧ f3 ≠ 0 ∧ f4 ≠ 0 ∧ f5 ≠ 0 ∧ f6 ≠ 0 ∧ f7 ≠ 0 ∧ f8 ≠ 0 ∧ f9 ≠ 0) ∧
     (∀ a b q r : Nat, a = b * q + r → r = 0 → a = b * q) ∧
     (∀ d1 d2 y : Nat, (∀ k : Nat, d1 + d2 = k + 1 → y = 0) → y ≠ 0 → d1 = 0 ∧ d2 = 0) ∧
     (∀ x y : Nat, x + 1 ≤ y → x ≤ y) ∧
     (∀ a b c : Nat, (a * b) * c = a * (b * c))) := by
  have ⟨hW1, _, _⟩ := certD4GeometryW123BankAssembly_sound env
  refine ⟨?_, D4GeometryScanBlockRW.certD4GeomW2ScanBlock_extract_nat env,
    D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_extract_nat env⟩
  intro S hS
  have hSum := holdsNNF_bankNNF_imp (envUpdateSet env 0 S)
    D4GeometryArithBlockRW.w1Clauses51 D4GeometryArithBlockRW.w1ArithSummaryForm (hW1 S) hS
  rcases hSum with ⟨⟨⟨⟨⟨h67, h157⟩, ⟨h27, h27s⟩⟩, ⟨⟨h50, h50s⟩, ⟨h17, h17s⟩⟩⟩,
                     ⟨⟨h63, h63z⟩, ⟨h30, h66⟩⟩⟩,
                    ⟨⟨⟨h99, h99b⟩, ⟨h148, h131⟩⟩, ⟨⟨h131z, h129⟩, ⟨h124, h115⟩⟩⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    have h := h67 a b
    simp only [D4GeometryArithBlockRW.gTerm2, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro a b
    have h := h157 a b
    simp only [D4GeometryArithBlockRW.gTerm2, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro a
    rcases h27 a with ⟨z, hz⟩
    simp only [D4GeometryArithBlockRW.gTerm1, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hz
    exact ⟨z, hz⟩
  · intro a
    have h := h27s a
    simp only [D4GeometryArithBlockRW.gTerm1, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, ↓reduceIte] at h
    exact h
  · intro a
    rcases h50 a with ⟨z, hz⟩
    simp only [D4GeometryArithBlockRW.gTerm1, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hz
    exact ⟨z, hz⟩
  · intro a
    have h := h50s a
    simp only [D4GeometryArithBlockRW.gTerm1, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, ↓reduceIte] at h
    exact h
  · intro a
    rcases h17 a with ⟨z, hz⟩
    simp only [D4GeometryArithBlockRW.gTerm1, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hz
    exact ⟨z, hz⟩
  · intro a
    have h := h17s a
    simp only [D4GeometryArithBlockRW.gTerm1, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, ↓reduceIte] at h
    exact h
  · intro a b
    rcases h63 a b with ⟨z, hz⟩
    simp only [D4GeometryArithBlockRW.gTerm2, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hz
    exact ⟨z, hz⟩
  · intro a
    have h := h63z a
    simp only [D4GeometryArithBlockRW.gTerm2, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, ↓reduceIte] at h
    exact h
  · intro a b
    rcases h30 a b with ⟨z, hz⟩
    simp only [D4GeometryArithBlockRW.gTerm2, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hz
    exact ⟨z, hz⟩
  · intro a b
    rcases h66 a b with ⟨z, hz⟩
    simp only [D4GeometryArithBlockRW.gTerm2, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hz
    exact ⟨z, hz⟩
  · intro a b
    rcases h99 a b with ⟨z, hz⟩
    simp only [D4GeometryArithBlockRW.gTerm2, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hz
    exact ⟨z, hz⟩
  · intro a
    have h := h99b a
    simp only [D4GeometryArithBlockRW.gTerm2, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, ↓reduceIte] at h
    exact h
  · intro a b c
    rcases h148 a b c with ⟨z, hz⟩
    simp only [D4GeometryArithBlockRW.gTerm3, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hz
    exact ⟨z, hz⟩
  · intro a b
    rcases h131 a b with ⟨z, hz⟩
    simp only [D4GeometryArithBlockRW.gTerm2, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hz
    exact ⟨z, hz⟩
  · intro a
    have h := h131z a
    simp only [D4GeometryArithBlockRW.gTerm2, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, ↓reduceIte] at h
    exact h
  · intro a b
    rcases h129 a b with ⟨z, hz⟩
    simp only [D4GeometryArithBlockRW.gTerm2, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hz
    exact ⟨z, hz⟩
  · intro a b
    rcases h124 a b with ⟨z, hz⟩
    simp only [D4GeometryArithBlockRW.gTerm2, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hz
    exact ⟨z, hz⟩
  · intro a b c
    rcases h115 a b c with ⟨z, hz⟩
    simp only [D4GeometryArithBlockRW.gTerm3, holdsNNF, evalTerm, evalTerm_w1_pairTerm, evalTerm_w1_numTerm,
      envUpdateNum, envUpdateSet, updateSet, updateNum_eq_beq_w5,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hz
    exact ⟨z, hz⟩

/-- Direct all-9 unit-reading corollary flowing out of `certD4GeometryW123BankAssembly`. -/
theorem certD4GeometryW123_unpack_all9_unit_readings (env : Env)
    (n d w D c pCoarse pFine diffSum : Nat)
    (f415 f416 f417 f454 f456 f425 f534 f532 f418 : Nat)
    (hf503 : (((((((((1 * f415) * f416) * f417) * f454) * f456) * f425) * f534) * f532) * f418) = 1)
    (h415 : n = 0 → f415 = 0)
    (h416 : d = 0 → f416 = 0)
    (h417 : D = 0 → f417 = 0)
    (h454 : ∀ k, d % n = k + 1 → f454 = 0)
    (h456 : ∀ k, D % d = k + 1 → f456 = 0)
    (h425 : ∀ k, (w - c) + (c - w) = k + 1 → f425 = 0)
    (h534 : f534 = pCoarse)
    (h532 : f532 = pFine)
    (h418_succ : ∀ k, ((2 ^ (n + 1) * diffSum + 1) - D * D) = k + 1 → f418 = 0)
    (h418_zero : ((2 ^ (n + 1) * diffSum + 1) - D * D) = 0 → 2 ^ (n + 1) * diffSum + 1 ≤ D * D) :
    0 < n ∧ 0 < d ∧ 0 < D ∧ n ∣ d ∧ d ∣ D ∧ w = c ∧
      pCoarse ≠ 0 ∧ pFine ≠ 0 ∧ 2 ^ (n + 1) * diffSum ≤ D * D :=
  D4GeometryHornAndReadoutRW.certD4GeomW3_unpack_all9_unit_readings env
    n d w D c pCoarse pFine diffSum f415 f416 f417 f454 f456 f425 f534 f532 f418
    hf503 h415 h416 h417 h454 h456 h425 h534 h532 h418_succ h418_zero

/-- **Superset-Bank W1+W2+W3 Assembly (`certD4GeometryW123SupersetGuarded`):**
    Weakens W1 into ANY larger flat `noShadowing` bank `bigBank` (`w1Clauses51 ⊆ bigBank`,
    e.g., 221-clause `D4FiniteHorizonLiteral.clauses`, 706-clause `context706`, 789-guard
    `08ae60bf` flat bank, or 799-clause `D4Raster799.context`) via `+0` open weakening
    (`certD4BankWeakening_zeroOverhead`), and conjoins W2 + W3! -/
def d4GeometryW123SupersetTarget (bigBank : List NNFForm) : NNFForm :=
  .and (.allSet 0 (bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm))
    (.and D4GeometryScanBlockRW.d4GeomW2ScanBlockForm
      D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm)

theorem d4GeometryW123SupersetTarget_noShadowing (bigBank : List NNFForm)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true) :
    noShadowingNNF [] [] (d4GeometryW123SupersetTarget bigBank) = true := by
  have h1 : noShadowingNNF [] []
      (.allSet 0 (bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm)) = true :=
    noShadowing_allSet0_of_noSetQuant _
      (bankNNF_noShadowing bigBank _ hbig D4GeometryArithBlockRW.w1ArithSummaryForm_noShadowing)
      (noSetQuant_bankNNF bigBank _ hbigSq w1ArithSummaryForm_noSetQuant)
  have h2 := D4GeometryScanBlockRW.certD4GeomW2ScanBlock_noShadowing
  have h3 := D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_noShadowing
  change (noShadowingNNF [] [] (.allSet 0 (bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm)) &&
      (noShadowingNNF [] [] D4GeometryScanBlockRW.d4GeomW2ScanBlockForm &&
       noShadowingNNF [] [] D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm)) = true
  rw [h1, h2, h3]; rfl

def certD4GeometryW123SupersetGuarded (bigBank : List NNFForm)
    (hsub : ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true) :
    CertRW [d4GeometryW123SupersetTarget bigBank] :=
  let pW1Lift := certW1LiftToSupersetBank bigBank hsub hbig hbigSq
  let pW23 : CertRW [.and D4GeometryScanBlockRW.d4GeomW2ScanBlockForm
      D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm] :=
    certAndClosed
      D4GeometryScanBlockRW.certD4GeomW2ScanBlock_noShadowing
      D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_noShadowing
      D4GeometryScanBlockRW.certD4GeomW2ScanBlock
      D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock
  have hns1 : noShadowingNNF [] []
      (.allSet 0 (bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm)) = true :=
    noShadowing_allSet0_of_noSetQuant _
      (bankNNF_noShadowing bigBank _ hbig D4GeometryArithBlockRW.w1ArithSummaryForm_noShadowing)
      (noSetQuant_bankNNF bigBank _ hbigSq w1ArithSummaryForm_noSetQuant)
  have hns23 : noShadowingNNF [] []
      (.and D4GeometryScanBlockRW.d4GeomW2ScanBlockForm
        D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm) = true := by
    simp only [noShadowingNNF, Bool.and_eq_true]
    exact ⟨D4GeometryScanBlockRW.certD4GeomW2ScanBlock_noShadowing,
           D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_noShadowing⟩
  certAndClosed hns1 hns23 pW1Lift pW23

theorem certD4GeometryW123SupersetGuarded_rwLen_le (bigBank : List NNFForm)
    (hsub : ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true) :
    rwLen (certD4GeometryW123SupersetGuarded bigBank hsub hbig hbigSq).1 ≤
      11350000000 +
        bigBank.length * (48 + 10 * (bankLenSum bigBank + 25000)) +
        4 * (bankLenSum bigBank + 25000) := by
  unfold certD4GeometryW123SupersetGuarded; dsimp only
  change rwLen (certAndClosed _ _ _ _).1 ≤ _
  rw [certAndClosed_rwLen, certAndClosed_rwLen]
  have h1 := certW1LiftToSupersetBank_rwLen_le bigBank hsub hbig hbigSq
  have h2 := D4GeometryScanBlockRW.certD4GeomW2ScanBlock_rwLen_lt_2_24
  have h3 := D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock_rwLen_lt_2_24
  have hlen23 := w23Form_nnfLen_le
  have hlenB := nnfLen_bankNNF_le bigBank D4GeometryArithBlockRW.w1ArithSummaryForm
  have hout := D4GeometryArithBlockRW.w1ArithSummaryForm_len
  have hlenAll : nnfLen (.allSet 0 (bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm)) ≤
      4 + bankLenSum bigBank + 25000 := by
    have hA : nnfLen (.allSet 0 (bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm)) ≤
        4 + nnfLen (bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm) := by
      generalize bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm = b
      simp only [nnfLen]; omega
    omega
  have hlenTop : nnfLen (d4GeometryW123SupersetTarget bigBank) ≤ 4 + bankLenSum bigBank + 25000 + 6001 := by
    have heq : nnfLen (d4GeometryW123SupersetTarget bigBank) =
        1 + nnfLen (.allSet 0 (bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm)) +
          nnfLen (.and D4GeometryScanBlockRW.d4GeomW2ScanBlockForm
            D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm) := rfl
    omega
  change 12 + 2 * nnfLen (d4GeometryW123SupersetTarget bigBank) +
      rwLen (certW1LiftToSupersetBank bigBank hsub hbig hbigSq).1 +
      (12 + 2 * nnfLen (.and D4GeometryScanBlockRW.d4GeomW2ScanBlockForm
        D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm) +
        rwLen D4GeometryScanBlockRW.certD4GeomW2ScanBlock.1 +
        rwLen D4GeometryHornAndReadoutRW.certD4GeomW3HornReadoutBlock.1) ≤ _
  omega

theorem certD4GeometryW123SupersetGuarded_rwLen_lt_2_35 (bigBank : List NNFForm)
    (hsub : ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true)
    (hlen : bigBank.length ≤ 800) (hsum : bankLenSum bigBank ≤ 2500000) :
    rwLen (certD4GeometryW123SupersetGuarded bigBank hsub hbig hbigSq).1 < 2 ^ 35 := by
  have hle := certD4GeometryW123SupersetGuarded_rwLen_le bigBank hsub hbig hbigSq
  have hmul : bigBank.length * (48 + 10 * (bankLenSum bigBank + 25000)) ≤
      800 * (48 + 10 * (2500000 + 25000)) :=
    Nat.mul_le_mul hlen (by omega)
  have hpow : 11350000000 + 800 * (48 + 10 * (2500000 + 25000)) + 4 * (2500000 + 25000) < 2 ^ 35 := by
    omega
  omega

/-! ## Part 3: Combined W1+W2+W3 + E11/D4 Budget Inequalities Assembly (`certD4GeometryW123WithBudgets`) -/

/-- Closed conjunction of the W1+W2+W3 D4 Geometry bank assembly AND all 12 E11/D4 budget
    inequalities from `D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull`. -/
def d4GeometryW123WithBudgetsTarget : NNFForm :=
  .and d4GeometryW123BankAssemblyTarget D4AndE11BudgetInequalitiesRW.d4AndE11BudgetsFullForm

theorem d4GeometryW123WithBudgetsTarget_noShadowing :
    noShadowingNNF [] [] d4GeometryW123WithBudgetsTarget = true := by
  simp only [d4GeometryW123WithBudgetsTarget, noShadowingNNF, Bool.and_eq_true]
  exact ⟨d4GeometryW123BankAssemblyTarget_noShadowing,
         D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull_noShadowing⟩

def certD4GeometryW123WithBudgets : CertRW [d4GeometryW123WithBudgetsTarget] :=
  certAndClosed
    d4GeometryW123BankAssemblyTarget_noShadowing
    D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull_noShadowing
    certD4GeometryW123BankAssembly
    D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull

theorem certD4GeometryW123WithBudgets_checkDomain :
    checkDomain certD4GeometryW123WithBudgets.1 :=
  certD4GeometryW123WithBudgets.2

theorem certD4GeometryW123WithBudgets_rwLen_le :
    rwLen certD4GeometryW123WithBudgets.1 ≤
      12042000000 + rwLen D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull.1 := by
  unfold certD4GeometryW123WithBudgets
  change rwLen (certAndClosed _ _ _ _).1 ≤ _
  rw [certAndClosed_rwLen]
  have h123 := certD4GeometryW123BankAssembly_rwLen_le
  have hlen123 := d4GeometryW123BankAssemblyTarget_nnfLen_le
  have hlenBud : nnfLen D4AndE11BudgetInequalitiesRW.d4AndE11BudgetsFullForm ≤ 15000 := by decide
  have hlenTot : nnfLen (.and d4GeometryW123BankAssemblyTarget
      D4AndE11BudgetInequalitiesRW.d4AndE11BudgetsFullForm) ≤ 470000 := by
    have heq : nnfLen (.and d4GeometryW123BankAssemblyTarget
        D4AndE11BudgetInequalitiesRW.d4AndE11BudgetsFullForm) =
        1 + nnfLen d4GeometryW123BankAssemblyTarget +
          nnfLen D4AndE11BudgetInequalitiesRW.d4AndE11BudgetsFullForm := rfl
    omega
  omega

theorem certD4GeometryW123WithBudgets_sound (env : Env) :
    holdsNNF env d4GeometryW123WithBudgetsTarget := by
  have h := rwProof_sound_sequent certD4GeometryW123WithBudgets.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-- Combined `Nat` extraction of W1+W2+W3 AND all 12 E11/D4 budget inequalities from
    `certD4GeometryW123WithBudgets`. -/
theorem certD4GeometryW123WithBudgets_extract_nat (env : Env) :
    holdsNNF env d4GeometryW123BankAssemblyTarget ∧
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
        5 * (a * a + (b * b + (c * c + (d * d + e * e))))) :=
  ⟨(certD4GeometryW123WithBudgets_sound env).1,
   D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull_extract_nat env⟩

/-! ## Part 4: Modular W4 Plug-In Combinator (`assembleD4FullBankWithColoring`) & W5 Budget Theorems -/

/-- **Modular W4 Plug-In Combinator (`assembleD4FullBankWithColoring`):**
    Accepts ANY closed, shadowing-free W4 `AllUnitPathColoring` `CertRW [w4Form]` (such as
    `D4AllUnitPathColoringRW.certD4GeomW4AllUnitColoring`) and assembles it directly with
    `certD4GeometryW123BankAssembly` into ONE `checkDomain`-certified, `noShadowingNNF`-clean
    W1+W2+W3+W4 master `TargetCalculus.RWProof`! -/
def assembleD4FullBankWithColoring (w4Form : NNFForm)
    (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form]) :
    CertRW [.and d4GeometryW123BankAssemblyTarget w4Form] :=
  certAndClosed d4GeometryW123BankAssemblyTarget_noShadowing hw4_ns
    certD4GeometryW123BankAssembly pW4

theorem assembleD4FullBankWithColoring_noShadowing (w4Form : NNFForm)
    (hw4_ns : noShadowingNNF [] [] w4Form = true) :
    noShadowingNNF [] [] (.and d4GeometryW123BankAssemblyTarget w4Form) = true := by
  simp only [noShadowingNNF, Bool.and_eq_true]
  exact ⟨d4GeometryW123BankAssemblyTarget_noShadowing, hw4_ns⟩

theorem assembleD4FullBankWithColoring_checkDomain (w4Form : NNFForm)
    (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form]) :
    checkDomain (assembleD4FullBankWithColoring w4Form hw4_ns pW4).1 :=
  (assembleD4FullBankWithColoring w4Form hw4_ns pW4).2

theorem assembleD4FullBankWithColoring_rwLen_le (w4Form : NNFForm)
    (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form]) :
    rwLen (assembleD4FullBankWithColoring w4Form hw4_ns pW4).1 ≤
      12041000000 + 2 * nnfLen w4Form + rwLen pW4.1 := by
  unfold assembleD4FullBankWithColoring
  rw [certAndClosed_rwLen]
  have h123 := certD4GeometryW123BankAssembly_rwLen_le
  have hlen123 := d4GeometryW123BankAssemblyTarget_nnfLen_le
  simp only [nnfLen]
  omega

/-- Whenever W4 meets its `< 2 ^ 32` budget (with `nnfLen w4Form ≤ 1,000,000`), the ENTIRE
    assembled W1+W2+W3+W4 proof has `rwLen < 2 ^ 35 < tower 5`! -/
theorem assembleD4FullBankWithColoring_rwLen_lt_2_35 (w4Form : NNFForm)
    (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form])
    (hW4_len : rwLen pW4.1 < 2 ^ 32) (hW4_form : nnfLen w4Form ≤ 1000000) :
    rwLen (assembleD4FullBankWithColoring w4Form hw4_ns pW4).1 < 2 ^ 35 := by
  have hle := assembleD4FullBankWithColoring_rwLen_le w4Form hw4_ns pW4
  have hnum : 12041000000 + 2 * 1000000 + 2 ^ 32 ≤ 2 ^ 35 := by decide
  omega

theorem assembleD4FullBankWithColoring_rwLen_lt_tower5 (w4Form : NNFForm)
    (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form])
    (hW4_len : rwLen pW4.1 < 2 ^ 32) (hW4_form : nnfLen w4Form ≤ 1000000) :
    rwLen (assembleD4FullBankWithColoring w4Form hw4_ns pW4).1 < tower 5 :=
  Nat.lt_trans (assembleD4FullBankWithColoring_rwLen_lt_2_35 w4Form hw4_ns pW4 hW4_len hW4_form)
    (Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5)

theorem assembleD4FullBankWithColoring_sound (w4Form : NNFForm)
    (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form]) (env : Env) :
    holdsNNF env d4GeometryW123BankAssemblyTarget ∧ holdsNNF env w4Form := by
  have h := rwProof_sound_sequent (assembleD4FullBankWithColoring w4Form hw4_ns pW4).1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-- **Superset-Bank Modular W4 Plug-In Combinator (`assembleD4SupersetBankWithColoring`):**
    Combines `certD4GeometryW123SupersetGuarded` (over ANY superset flat bank `bigBank` with
    `w1Clauses51 ⊆ bigBank`, e.g., 221-clause or 789-guard `08ae60bf` flat bank) with ANY W4
    `AllUnitPathColoring` certificate `pW4 : CertRW [w4Form]`! -/
def assembleD4SupersetBankWithColoring (bigBank : List NNFForm)
    (hsub : ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true)
    (w4Form : NNFForm) (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form]) :
    CertRW [.and (d4GeometryW123SupersetTarget bigBank) w4Form] :=
  certAndClosed (d4GeometryW123SupersetTarget_noShadowing bigBank hbig hbigSq) hw4_ns
    (certD4GeometryW123SupersetGuarded bigBank hsub hbig hbigSq) pW4

theorem assembleD4SupersetBankWithColoring_rwLen_le (bigBank : List NNFForm)
    (hsub : ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true)
    (w4Form : NNFForm) (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form]) :
    rwLen (assembleD4SupersetBankWithColoring bigBank hsub hbig hbigSq w4Form hw4_ns pW4).1 ≤
      11351000000 +
        bigBank.length * (48 + 10 * (bankLenSum bigBank + 25000)) +
        6 * (bankLenSum bigBank + 25000) +
        2 * nnfLen w4Form + rwLen pW4.1 := by
  unfold assembleD4SupersetBankWithColoring
  rw [certAndClosed_rwLen]
  have h123 := certD4GeometryW123SupersetGuarded_rwLen_le bigBank hsub hbig hbigSq
  have hlen23 := w23Form_nnfLen_le
  have hlenB := nnfLen_bankNNF_le bigBank D4GeometryArithBlockRW.w1ArithSummaryForm
  have hout := D4GeometryArithBlockRW.w1ArithSummaryForm_len
  have hlenAll : nnfLen (.allSet 0 (bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm)) ≤
      4 + bankLenSum bigBank + 25000 := by
    have hA : nnfLen (.allSet 0 (bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm)) ≤
        4 + nnfLen (bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm) := by
      generalize bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm = b
      simp only [nnfLen]; omega
    omega
  have hlenTop : nnfLen (d4GeometryW123SupersetTarget bigBank) ≤ 4 + bankLenSum bigBank + 25000 + 6001 := by
    have heq : nnfLen (d4GeometryW123SupersetTarget bigBank) =
        1 + nnfLen (.allSet 0 (bankNNF bigBank D4GeometryArithBlockRW.w1ArithSummaryForm)) +
          nnfLen (.and D4GeometryScanBlockRW.d4GeomW2ScanBlockForm
            D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm) := rfl
    omega
  have heqTop : nnfLen (.and (d4GeometryW123SupersetTarget bigBank) w4Form) =
      1 + nnfLen (d4GeometryW123SupersetTarget bigBank) + nnfLen w4Form := rfl
  omega

theorem assembleD4SupersetBankWithColoring_rwLen_lt_2_36 (bigBank : List NNFForm)
    (hsub : ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true)
    (w4Form : NNFForm) (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form])
    (hlen : bigBank.length ≤ 800) (hsum : bankLenSum bigBank ≤ 2500000)
    (hW4_len : rwLen pW4.1 < 2 ^ 32) (hW4_form : nnfLen w4Form ≤ 1000000) :
    rwLen (assembleD4SupersetBankWithColoring bigBank hsub hbig hbigSq w4Form hw4_ns pW4).1 < 2 ^ 36 := by
  have hle := assembleD4SupersetBankWithColoring_rwLen_le bigBank hsub hbig hbigSq w4Form hw4_ns pW4
  have hmul : bigBank.length * (48 + 10 * (bankLenSum bigBank + 25000)) ≤
      800 * (48 + 10 * (2500000 + 25000)) :=
    Nat.mul_le_mul hlen (by omega)
  have hpow : 11351000000 + 800 * (48 + 10 * (2500000 + 25000)) +
      6 * (2500000 + 25000) + 2 * 1000000 + 2 ^ 32 ≤ 2 ^ 36 := by decide
  omega

theorem assembleD4SupersetBankWithColoring_rwLen_lt_tower5 (bigBank : List NNFForm)
    (hsub : ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true)
    (w4Form : NNFForm) (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form])
    (hlen : bigBank.length ≤ 800) (hsum : bankLenSum bigBank ≤ 2500000)
    (hW4_len : rwLen pW4.1 < 2 ^ 32) (hW4_form : nnfLen w4Form ≤ 1000000) :
    rwLen (assembleD4SupersetBankWithColoring bigBank hsub hbig hbigSq w4Form hw4_ns pW4).1 < tower 5 :=
  Nat.lt_trans
    (assembleD4SupersetBankWithColoring_rwLen_lt_2_36 bigBank hsub hbig hbigSq w4Form hw4_ns pW4
      hlen hsum hW4_len hW4_form)
    (Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5)

theorem assembleD4SupersetBankWithColoring_sound (bigBank : List NNFForm)
    (hsub : ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ bigBank)
    (hbig : ∀ c ∈ bigBank, noShadowingNNF [] [] c = true)
    (hbigSq : ∀ c ∈ bigBank, noSetQuantNNF c = true)
    (w4Form : NNFForm) (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form]) (env : Env) :
    holdsNNF env (d4GeometryW123SupersetTarget bigBank) ∧ holdsNNF env w4Form := by
  have h := rwProof_sound_sequent
    (assembleD4SupersetBankWithColoring bigBank hsub hbig hbigSq w4Form hw4_ns pW4).1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-! ### Live-Evaluable Concrete `+0` Bank-Weakening Witness (`certDemoBankWeakeningOpen` / `Closed`) -/

/-- Small concrete bank (`2` literal guards) lifted into a `5`-guard reordered superset bank
    to allow live `#eval rwLen` verification of exact `+0` open weakening cost. -/
def demoSmallBank2 : List NNFForm :=
  [.mem (.var 0) 0, .mem (.var 1) 0]

def demoBigBank5 : List NNFForm :=
  [.mem (.var 2) 0, .mem (.var 1) 0, .mem (.var 3) 0, .mem (.var 0) 0, .mem (.var 4) 0]

def certDemoSmallBankOpen : CertRW (.mem (.var 0) 0 :: demoSmallBank2.map dualNNF ++ []) :=
  certWk
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, demoSmallBank2,
        List.map_cons, List.map_nil, List.append_nil] at hq ⊢
      rcases hq with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl)
    (by
      intro q hq
      simp only [demoSmallBank2, List.map_cons, List.map_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl)
    (certLitTaut (.mem (.var 0) 0) rfl)

def certDemoBigBankOpen : CertRW (.mem (.var 0) 0 :: demoBigBank5.map dualNNF ++ []) :=
  certD4BankWeakening_zeroOverhead demoSmallBank2 demoBigBank5 (.mem (.var 0) 0)
    (fun c hc => by
      simp only [demoSmallBank2, demoBigBank5, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl rfl))
    (fun c hc => by
      simp only [demoBigBank5, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl)
    rfl noShadowSeq_nil certDemoSmallBankOpen

theorem certDemoBankWeakening_zeroOverhead_eq :
    rwLen certDemoBigBankOpen.1 = rwLen certDemoSmallBankOpen.1 :=
  certD4BankWeakening_zeroOverhead_rwLen demoSmallBank2 demoBigBank5 (.mem (.var 0) 0)
    _ _ rfl noShadowSeq_nil certDemoSmallBankOpen

def certDemoBigBankClosed : CertRW [.allSet 0 (bankNNF demoBigBank5 (.mem (.var 0) 0))] :=
  liftOpenCertRW_to_superset_allSet0 demoSmallBank2 demoBigBank5 (.mem (.var 0) 0)
    (fun c hc => by
      simp only [demoSmallBank2, demoBigBank5, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl rfl))
    (fun c hc => by
      simp only [demoBigBank5, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl)
    rfl
    (fun c hc => by
      simp only [demoBigBank5, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl)
    rfl
    (certCast (by simp) certDemoSmallBankOpen)

/-- **Master Packet W5 Composition Budget Theorems (`< 2 ^ 36 < 2 ^ 40 < tower 5`):**
    Accounting for the complete assembled W1+W2+W3 master certificate (`certD4GeometryW123BankAssembly`),
    W4's full `< 2 ^ 32` budget, superset bank folding up to `800` clauses (`2 ^ 34`),
    and E11/D4 budget certificates (`2 ^ 28`), total `rwLen` stays strictly below
    `2 ^ 36 < 2 ^ 40 < tower 5`! -/
theorem d4_w5_full_bank_assembly_rwLen_lt_2_36 :
    rwLen certD4GeometryW123BankAssembly.1 + 2 ^ 32 + 2 ^ 34 + 2 ^ 28 < 2 ^ 36 := by
  have h123 := certD4GeometryW123BankAssembly_rwLen_lt_2_34
  have h32 : 2 ^ 32 = 16 * 2 ^ 28 := by rw [show (32 : Nat) = 4 + 28 from rfl, Nat.pow_add]
  have h34 : 2 ^ 34 = 64 * 2 ^ 28 := by rw [show (34 : Nat) = 6 + 28 from rfl, Nat.pow_add]
  have h36 : 2 ^ 36 = 256 * 2 ^ 28 := by rw [show (36 : Nat) = 8 + 28 from rfl, Nat.pow_add]
  have hpos : 0 < 2 ^ 28 := Nat.pow_pos (by omega)
  rw [h34] at h123
  rw [h32, h34, h36]
  generalize (2 ^ 28 : Nat) = M at h123 hpos ⊢
  omega

theorem d4_w5_full_bank_assembly_rwLen_lt_tower5 :
    rwLen certD4GeometryW123BankAssembly.1 + 2 ^ 32 + 2 ^ 34 + 2 ^ 28 < tower 5 :=
  Nat.lt_trans d4_w5_full_bank_assembly_rwLen_lt_2_36
    (Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5)

end ProtocolC.D4GeometryBankAssemblyRW
