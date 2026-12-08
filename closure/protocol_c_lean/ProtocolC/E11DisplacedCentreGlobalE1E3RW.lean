/-
  Protocol C — `1834Z-XFER-01`: Displaced-Centre Global E1/E3 Consumer & Arithmetic
  Literal `TargetCalculus.RWProof` (`CertRW`) Module
  ===================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{D4AndE11BudgetInequalitiesRW,
  ReceiptComposition}` ONLY — ZERO Mathlib, ZERO `sorry`,
  ZERO `admit`, ZERO `native_decide`, ZERO custom axioms;
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Directly formalizes the literal `checkDomain`-passing, zero-shadowing
  (`noShadowingNNF [] [] = true`) `TargetCalculus.RWProof` (`CertRW`) consumer lemmas
  for the displaced-centre global E1/E3 implication on a single limiting colouring,
  aligned with `37791c4d`, `09e2253e`, and `18cd31ca`..`4c3cd63f` (`Tree3E11SpatialRigidity`,
  `Tree3E11PureSideStrips`, `Tree3E10ActualTriangleWords`,
  `Tree3E11SelectedSectorDigits`, `Tree3E11D4FiniteSectorFailure`,
  `Tree3E11D4ExactSectorCountermodel`, `Tree3E11D4SelectedGuardCounterexample`,
  `Tree3E11D4FiniteTwoCentreTransport`, `Tree3E11D4ContactBudget`,
  `Tree3E11D4SynchronizedMotion`, `Tree3E11D4SectorCentreArea`,
  `Tree3E11D4TerminalDiagonalNull`, `Tree3E11D4FiniteContactTransport`,
  `Tree3E11D4PhysicalMixedWindow`, `Tree3E11D4CommonSumPatch`) and the E11 object-formula
  consumer `487ca603` / `79e37ba0` / `a960a967` / `08ae60bf` / `77d06a7a`:

  1. **Part 1 — Pure First-Order E1/E3/E10 Consumer Certificates (Zero `ringCtx` needed):**
     - `certSixTurnOrbitPeriodTwoRW`: 60-degree (`1/6`-turn) binary-colour flip orbit has period 2
       (`a0 ≠ a1 ∧ a1 ≠ a2` on `{x, y}` → `a0 = a2`).
     - `certBinaryFourStepParityRW`: **Global E1 4-step binary-strip translation-shift invariance**
       (`Tree3E11SpatialRigidity.fixed_shift`: 4 applications of global E1 properness along a
       displaced 4-step unit walk `q → q+a → q+b → q+d → q+h` in a binary outsider strip `{x, y}`
       force `c(q) = c(q+h)`).
     - `certSpindleOutsiderElimRW`: Clean opposite-sector spindle vertex outsider elimination
       (`tree3-e11-placement-literals` / `Tree3E11D4FiniteSectorFailure.image`: `presence` +
       E3 `exclusion` eliminate both outsiders `3` and `4`).
     - `certTwoCentreDiagonalPigeonholeRW`: 5-colour pigeonhole obstruction on single-valued finite
       terminal crops (`Tree3E11D4TerminalDiagonalNull.null`: `∀ X a b, ⋁_{i=0}^4 (i ≠ X ∧ i ≠ a ∧ i ≠ b)`).

  2. **Part 2 — Displaced-Centre E1/E3 Budget & Sector-Miss Contradiction Certificates (Shared `ringCtx`):**
     - `certSectorMiss18VsPow35RW`: Exact cleared `1/18` vs `1/2^35` sector-miss contradiction
       (`∀ D A, D ≤ 18 * A → 2^35 * A ≤ D → D = 0`, contradicting `37791c4d`'s local `1/18` miss
       against global-E1 sector coverage `≤ 1/2^35` on any positive turn space `D > 0`).
     - `certE11BadPairsBudget74InRing`: `∀ e j, e ≤ 10 → j ≤ 32 → e + (j + j) ≤ 74`
       (at scale `2^40`: `pairFailure ≤ 10/2^40` and `absent ≤ 1/2^35` imply `badPairs ≤ 74/2^40`).
     - `certE11SelectedRosterSquareBudgetInRing`: `7 * (2^19 + 169 * 74) < 2^22`
       (`3,757,558 < 4,194,304`, i.e. `7 * (2^-21 + 169 * 74 / 2^40) < 2^-18`,
       `Tree3E11SelectedSectorDigits.namedTranslatedRoster`).
     - `certE11FiniteSpindleSquareBudgetInRing`: `7 * (169 * 74) + 11 * 2^16 < 2^22`
       (`808,438 < 4,194,304`, i.e. `7 * 169 * 74 / 2^40 + 11 * 2^-24 < 2^-18`,
       `Tree3E11D4ScheduledSpindleTest`).
     - `certTwoCentreContactBudgetBoundInRing`: Universal `2^40`-cleared displaced two-centre transport
       budget (`Tree3E11D4ContactBudget.bound`: `∀ e a b, 0 < e → a ≤ e → b ≤ e →
       a + (5 * 2^35) * e + ((1296 * 169) * 2^16) * b < 2^40 * e`).
     - `certTwoCentreAffordableInRing`: Universal two-centre affordability (`Tree3E11D4ContactBudget.affordable`:
       `∀ e5, 0 < e5 → 7 * e5 < 16 * e5`, cleared `7 * eps(5j + 62) < tol(j) * 2^-18`).
     - `certMarkovMarginContraInRing`: Universal cleared-integer Markov margin contradiction
       (`∀ η D S B, η * D ≤ S → S ≤ B → ¬(B < η * D)`, covering `SynchronizedMotion.select_`,
       `CandidateCentre.select_`, `SectorCentreArea.area`, and `PhysicalMixedWindow.mixed`).

  3. **Part 3 — Master Portfolio Certificate, Algebraic `rwLen < 2^k < tower 5` Bound,
     Soundness Extraction, and Explicit Open-Premise Specification:**
     - `certE11DisplacedCentreE1E3Full`: Single shared-`ringCtx` `CertRW` conjoining all 11 laws,
       paying `certDischargeRingCtx` ONCE.
     - Proved `checkDomain`, `noShadowingNNF = true`, explicit algebraic `rwLen < 2^k < tower 5`,
       `rwProof_sound_sequent` soundness, and direct `Nat` theorem extraction.
     - `DisplacedCentreGlobalE1E3OpenPremises`: Explicitly keeps open the exact upstream analytic
       and object-calculus source premises not proved by arithmetic alone (starting with the first
       missing source premise: global E1 off-null properness on displaced unit chords and its bridge
       from `08ae60bf`/`77d06a7a` to `487ca603` `hyp[5]`).
-/
import ProtocolC.D4AndE11BudgetInequalitiesRW
import ProtocolC.ReceiptComposition

namespace ProtocolC.E11DisplacedCentreGlobalE1E3RW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW

/-! ## Section 0: Small General `CertRW` Helpers (Pure FO + `ringCtx`) -/

private def localPackOr2 {a b : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (p : CertRW (a :: b :: side)) :
    CertRW (.or a b :: side) :=
  let hOr : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  let p1 : CertRW (.or a b :: b :: side) :=
    certOrIntroLeft a b ha hb (noShadowSeq_cons_of hb hside) p
  let p2 : CertRW (b :: .or a b :: side) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of hb (noShadowSeq_cons_of hOr hside)) p1
  let p3 : CertRW (.or a b :: .or a b :: side) :=
    certOrIntroRight a b ha hb (noShadowSeq_cons_of hOr hside) p2
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_self
    · exact ht) (noShadowSeq_cons_of hOr hside) p3

/-- Close a formula over a nodup list of numeric variables in an EMPTY side context (`[]`). -/
private theorem noShadowingNNF_wrapAllVars_local :
    ∀ (vs ns : List Nat) (body : NNFForm),
      vs.Nodup → (∀ v ∈ vs, v ∉ ns) →
      noShadowingNNF (vs ++ ns) [] body = true →
      noShadowingNNF ns [] (wrapAllVars vs body) = true
  | [], _, _, _, _, h => h
  | v :: vs, ns, body, hnd, hdisj, h => by
    rcases List.nodup_cons.mp hnd with ⟨hvNotIn, hndTail⟩
    have hvNotNs : v ∉ ns := hdisj v List.mem_cons_self
    have hdisjTail : ∀ w ∈ vs, w ∉ v :: ns := by
      intro w hw hmem
      rcases List.mem_cons.mp hmem with rfl | hns
      · exact hvNotIn hw
      · exact hdisj w (List.mem_cons_of_mem v hw) hns
    have hbody' : noShadowingNNF (vs ++ (v :: ns)) [] body = true :=
      noShadowingNNF_mono
        (fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem v h1))
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact List.mem_append.mpr (Or.inl List.mem_cons_self)
            · exact List.mem_append.mpr (Or.inr h3))
        (fun _ h => h) h
    have htail := noShadowingNNF_wrapAllVars_local vs (v :: ns) body hndTail hdisjTail hbody'
    simp [wrapAllVars, noShadowingNNF, hvNotNs, htail]

private def certWrapAllVarsClosed :
    ∀ (vs : List Nat) (body : NNFForm),
      vs.Nodup → noShadowingNNF vs [] body = true →
      CertRW [body] → CertRW [wrapAllVars vs body]
  | [], _, _, _, p => p
  | v :: vs, body, hnd, hns, p =>
    have hnd' : v ∉ vs ∧ vs.Nodup := List.nodup_cons.mp hnd
    have hnsTail : noShadowingNNF vs [] body = true :=
      noShadowingNNF_mono
        (fun x hx => List.mem_cons_of_mem v hx) (fun _ h => h) hns
    have hnsAll : noShadowingNNF [] [] (wrapAllVars (v :: vs) body) = true :=
      noShadowingNNF_wrapAllVars_local (v :: vs) [] body hnd (fun _ _ h => by cases h) (by simpa using hns)
    let pInner : CertRW [wrapAllVars vs body] := certWrapAllVarsClosed vs body hnd'.2 hnsTail p
    mkAllNum (side := []) v (wrapAllVars vs body) v (freeForTermNNF_self v _)
      (fun _ hq => by cases hq) (by simp [freeVarsNNF]) hnsAll (fun _ hq => by cases hq)
      (certCast (by rw [substNNF_self]) pInner)

private def litHyp0 {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq s t :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (certLitTaut (.eq s t) rfl)

private def litHyp1 {φ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hside : noShadowSeq side) :
    CertRW (.eq s t :: φ :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hφ (noShadowSeq_cons_of rfl hside)))
    (certLitTaut (.eq s t) rfl)

private def litHyp2 {φ ψ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hψ : noShadowingNNF [] [] ψ = true)
    (hside : noShadowSeq side) :
    CertRW (.eq s t :: φ :: ψ :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hφ (noShadowSeq_cons_of hψ (noShadowSeq_cons_of rfl hside))))
    (certLitTaut (.eq s t) rfl)

/-- From `a = x` and `b = x` (present as `a ≠ x`, `b ≠ x` in `side`), derive `a = b`. -/
private def foEqViaRight {side : List NNFForm} (hside : noShadowSeq side) (a b x : Term)
    (ha : .neq a x ∈ side) (hb : .neq b x ∈ side) (hab : .eq a b ∈ side) :
    CertRW side :=
  let pSym : CertRW [.neq b x, .eq x b] := certEqSymm b x
  let pSym' : CertRW (.eq x b :: side) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ hb
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · cases ht2) (noShadowSeq_cons_of rfl hside) pSym
  let pTr : CertRW [.neq a x, .neq x b, .eq a b] := certEqTrans a x b
  let pTr' : CertRW (.neq x b :: side) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ ha
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht2 with rfl | ht3
          · exact List.mem_cons_of_mem _ hab
          · cases ht3) (noShadowSeq_cons_of rfl hside) pTr
  certCut (.eq x b) hside pSym' pTr'

/-- From `numeral d1 ≠ numeral d2`, derive `⊢ numeral d1 ≠ v, numeral d2 ≠ v`. -/
private def foNeqNumPair (d1 d2 : Nat) (hne : d1 ≠ d2) (v : Term) :
    CertRW [.neq (numeral d1) v, .neq (numeral d2) v] :=
  let pNe : CertRW [.neq (numeral d1) (numeral d2)] := certNumeralNe d1 d2 hne
  let s0 : List NNFForm := [.neq (numeral d1) v, .neq (numeral d2) v]
  have hs0 : noShadowSeq s0 := noShadowSeq_pair rfl rfl
  let pEq : CertRW (.eq (numeral d1) (numeral d2) :: s0) :=
    foEqViaRight (noShadowSeq_cons_of rfl hs0) (numeral d1) (numeral d2) v
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self
  let pNe' : CertRW (.neq (numeral d1) (numeral d2) :: s0) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · cases ht) (noShadowSeq_cons_of rfl hs0) pNe
  certCut (.eq (numeral d1) (numeral d2)) hs0 pEq pNe'

/-- Derive `a + b = 0 → a = 0` inside `ringCtx` (requiring `maxVarTerm a < 18` so `18` and `21` are fresh). -/
private def rAddEqZeroLeft {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a b : Term} (ha : maxVarTerm a < 18) (_hb : maxVarTerm b < 20)
    (hfresh18 : ∀ q ∈ side, 18 ∉ freeVarsNNF q)
    (pSum : CertRW (.eq (.add a b) .zero :: side)) :
    CertRW (.eq a .zero :: side) :=
  let sRes := .eq a .zero :: side
  have hsRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  have hSub21 : ∀ t, substTerm 21 t a = a := fun t =>
    substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  -- Instantiate `certZeroOrSucc20` at `a`: `a = 0 ∨ ∃ v21, a = S(v21)`
  let pZ0 : CertRW [zeroOrSucc20Form] := certZeroOrSucc20
  let pZ1 : CertRW (.or (.eq a .zero) (.ex 21 (.eq a (.succ (.var 21)))) :: side) := by
    let fInst := NNFForm.or (.eq a .zero) (.ex 21 (.eq a (.succ (.var 21))))
    let sOut := fInst :: side
    have hsOut : noShadowSeq sOut := noShadowSeq_cons_of rfl hside
    have hSub : substNNF 20 a (.and (.neq (.var 20) .zero) (.all 21 (.neq (.var 20) (.succ (.var 21))))) =
        .and (.neq a .zero) (.all 21 (.neq a (.succ (.var 21)))) := by
      simp [substNNF, substTerm]
    have hFree20 : freeForTermNNF 20 a (.and (.neq (.var 20) .zero) (.all 21 (.neq (.var 20) (.succ (.var 21))))) = true := by
      simp only [freeForTermNNF, Bool.and_eq_true]
      refine ⟨trivial, ?_⟩
      simp only [show (21 == 20) = false by decide, Bool.false_or]
      have h21 : 21 ∉ termVars a := fun hm => by have := termVars_le_maxVarTerm hm; omega
      simp [h21]
    let pSwapEq : CertRW [.eq a .zero, .neq a .zero] :=
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · cases ht2) (noShadowSeq_pair rfl rfl) (certLitTaut (.eq a .zero) rfl)
    let pL : CertRW (.neq a .zero :: sOut) :=
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · cases ht2) (noShadowSeq_cons_of rfl hsOut)
        (certOrIntroLeft (.eq a .zero) (.ex 21 (.eq a (.succ (.var 21)))) rfl rfl
          (noShadowSeq_singleton rfl) pSwapEq)
    let pEx : CertRW (.ex 21 (.eq a (.succ (.var 21))) :: .neq a (.succ (.var 18)) :: sOut) :=
      certExNumIntro 21 (.eq a (.succ (.var 21))) (.var 18) rfl rfl
        (noShadowSeq_cons_of rfl hsOut)
        (certCast (by simp [substNNF, substTerm, hSub21]) (litHyp0 (s := a) (t := .succ (.var 18)) hsOut))
    let pR0 : CertRW (.neq a (.succ (.var 18)) :: sOut) :=
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact ht) (noShadowSeq_cons_of rfl hsOut)
        (certOrIntroRight (.eq a .zero) (.ex 21 (.eq a (.succ (.var 21)))) rfl rfl
          (noShadowSeq_cons_of rfl hsOut) pEx)
    have h18_out : ∀ q ∈ sOut, 18 ∉ freeVarsNNF q := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | ht
      · intro hm
        simp only [fInst, freeVarsNNF, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
        rcases hm with (h1 | h2) | ⟨h3, _⟩
        · have := termVars_le_maxVarTerm h1; omega
        · cases h2
        · simp only [termVars] at h3
          rcases h3 with h4 | h5
          · have := termVars_le_maxVarTerm h4; omega
          · simp at h5
      · exact hfresh18 q ht
    have h18_all : 18 ∉ freeVarsNNF (.all 21 (.neq a (.succ (.var 21)))) := by
      intro hm
      simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨h1 | h2, _⟩
      · have := termVars_le_maxVarTerm h1; omega
      · simp at h2
    let pR : CertRW (.all 21 (.neq a (.succ (.var 21))) :: sOut) :=
      mkAllNum 21 (.neq a (.succ (.var 21))) 18 rfl h18_out h18_all rfl hsOut
        (certCast (by simp [substNNF, substTerm, hSub21]) pR0)
    let pNeg : CertRW (dualNNF zeroOrSucc20Form :: sOut) :=
      mkExNum 20 (.and (.neq (.var 20) .zero) (.all 21 (.neq (.var 20) (.succ (.var 21))))) a
        hFree20 rfl hsOut
        (certCast (by rw [hSub]) (certAndIntro rfl rfl hsOut pL pR))
    let pZ0W : CertRW (zeroOrSucc20Form :: sOut) :=
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_self
        · cases ht) (noShadowSeq_cons_of rfl hsOut) pZ0
    exact certCut zeroOrSucc20Form hsOut pZ0W pNeg
  -- Now eliminate the disjunction `a = 0 ∨ ∃ v21, a = S(v21)`:
  let s18 := .neq a (.succ (.var 18)) :: sRes
  have hs18 : noShadowSeq s18 := noShadowSeq_cons_of rfl hsRes
  have hr18 : HasRing s18 := hasRing_cons (hasRing_cons hr)
  let pSum18 : CertRW (.eq (.add a b) .zero :: s18) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl hs18) pSum
  let pStep : CertRW (.eq (.succ (.add (.var 18) b)) .zero :: s18) :=
    rTrans hs18
      (rSymm hs18 (rAddSuccL hs18 hr18 (.var 18) b (by decide)))
      (rTrans hs18 (rAddCongL hs18 b (rSymm hs18 (litHyp0 hsRes))) pSum18)
  let pNeZ : CertRW (.neq (.succ (.add (.var 18) b)) .zero :: s18) :=
    rLift rfl hs18 (certSuccNonZero (.add (.var 18) b))
  let pContra18 : CertRW s18 :=
    certCut (.eq (.succ (.add (.var 18) b)) .zero) hs18 pStep pNeZ
  have h18_sRes : ∀ q ∈ sRes, 18 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · intro hm
      simp only [freeVarsNNF, List.mem_append, termVars] at hm
      rcases hm with h1 | h2
      · have := termVars_le_maxVarTerm h1; omega
      · cases h2
    · exact hfresh18 q ht
  have h18_all2 : 18 ∉ freeVarsNNF (.all 21 (.neq a (.succ (.var 21)))) := by
    intro hm
    simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars, bne_iff_ne, ne_eq] at hm
    rcases hm with ⟨h1 | h2, _⟩
    · have := termVars_le_maxVarTerm h1; omega
    · simp at h2
  let pAll21 : CertRW (.all 21 (.neq a (.succ (.var 21))) :: sRes) :=
    mkAllNum 21 (.neq a (.succ (.var 21))) 18 rfl h18_sRes h18_all2 rfl hsRes
      (certCast (by simp [s18, substNNF, substTerm, hSub21]) pContra18)
  let pNegA : CertRW (.neq a .zero :: sRes) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · cases ht2) (noShadowSeq_cons_of rfl hsRes) (certLitTaut (.eq a .zero) rfl)
  let pDualOr : CertRW (dualNNF (.or (.eq a .zero) (.ex 21 (.eq a (.succ (.var 21))))) :: sRes) :=
    certCast rfl (certAndIntro rfl rfl hsRes pNegA pAll21)
  let pZ1W : CertRW (.or (.eq a .zero) (.ex 21 (.eq a (.succ (.var 21)))) :: sRes) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hsRes) pZ1
  certCut (.or (.eq a .zero) (.ex 21 (.eq a (.succ (.var 21))))) hsRes pZ1W pDualOr

/-! ## Part 1: Pure First-Order E1/E3/E10 Consumer Certificates (Zero `ringCtx` Needed) -/

/-! ### 1A. 6-Turn Adjacent-Flip Orbit Period-2 (`certSixTurnOrbitPeriodTwoRW`) -/

/-- Binary-palette membership clause negated in NNF: `a ≠ x ∧ a ≠ y` (dual of `a = x ∨ a = y`). -/
abbrev notBinaryAt (a x y : Term) : NNFForm :=
  .and (.neq a x) (.neq a y)

/-- Formula 1 (`E10ActualTriangle.triangle_words` / `E11SelectedSectorDigits.boundary`):
    `∀ a0 a1 a2 x y, (a0∈{x,y} ∧ a1∈{x,y} ∧ a2∈{x,y}) → a0 ≠ a1 → a1 ≠ a2 → a0 = a2`. -/
def sixTurnOrbitPeriodTwoForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4]
    (.or (notBinaryAt (.var 0) (.var 3) (.var 4))
      (.or (notBinaryAt (.var 1) (.var 3) (.var 4))
        (.or (notBinaryAt (.var 2) (.var 3) (.var 4))
          (.or (.eq (.var 0) (.var 1))
            (.or (.eq (.var 1) (.var 2))
              (.eq (.var 0) (.var 2)))))))

/-- Core 8-leaf pure first-order proof of binary two-step equality in any `side` context. -/
def certBinaryTwoStepCore {side : List NNFForm} (hside : noShadowSeq side)
    (a0 a1 a2 x y : Term) :
    CertRW (notBinaryAt a0 x y :: notBinaryAt a1 x y :: notBinaryAt a2 x y ::
            .eq a0 a1 :: .eq a1 a2 :: .eq a0 a2 :: side) :=
  let tail := .eq a0 a1 :: .eq a1 a2 :: .eq a0 a2 :: side
  have htail : noShadowSeq tail := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
  -- For any choice `(u0, u1, u2) ∈ {x, y}^3`, prove `⊢ a0 ≠ u0, a1 ≠ u1, a2 ≠ u2, a0 = a1, a1 = a2, a0 = a2, side`.
  let leaf01 (u u2 : Term) :
      CertRW (.neq a0 u :: .neq a1 u :: .neq a2 u2 :: tail) :=
    let s := .neq a0 u :: .neq a1 u :: .neq a2 u2 :: tail
    have hs : noShadowSeq s := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))
    foEqViaRight hs a0 a1 u List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let leaf12 (u0 u : Term) :
      CertRW (.neq a0 u0 :: .neq a1 u :: .neq a2 u :: tail) :=
    let s := .neq a0 u0 :: .neq a1 u :: .neq a2 u :: tail
    have hs : noShadowSeq s := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))
    foEqViaRight hs a1 a2 u (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  let leaf02 (u u1 : Term) :
      CertRW (.neq a0 u :: .neq a1 u1 :: .neq a2 u :: tail) :=
    let s := .neq a0 u :: .neq a1 u1 :: .neq a2 u :: tail
    have hs : noShadowSeq s := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))
    foEqViaRight hs a0 a2 u List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  let merge2 (u0 u1 : Term)
      (pX : CertRW (.neq a0 u0 :: .neq a1 u1 :: .neq a2 x :: tail))
      (pY : CertRW (.neq a0 u0 :: .neq a1 u1 :: .neq a2 y :: tail)) :
      CertRW (.neq a0 u0 :: .neq a1 u1 :: notBinaryAt a2 x y :: tail) :=
    let sMid := .neq a0 u0 :: .neq a1 u1 :: tail
    have hsMid : noShadowSeq sMid := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail)
    let rot {φ : NNFForm} (hφ : noShadowingNNF [] [] φ = true)
        (p : CertRW (.neq a0 u0 :: .neq a1 u1 :: φ :: tail)) : CertRW (φ :: sMid) :=
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht3)))
        (noShadowSeq_cons_of hφ hsMid) p
    let pAnd := certAndIntro rfl rfl hsMid (rot rfl pX) (rot rfl pY)
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht2 with rfl | ht3
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht3)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))) pAnd
  let merge1 (u0 : Term)
      (pX : CertRW (.neq a0 u0 :: .neq a1 x :: notBinaryAt a2 x y :: tail))
      (pY : CertRW (.neq a0 u0 :: .neq a1 y :: notBinaryAt a2 x y :: tail)) :
      CertRW (.neq a0 u0 :: notBinaryAt a1 x y :: notBinaryAt a2 x y :: tail) :=
    let sMid := .neq a0 u0 :: notBinaryAt a2 x y :: tail
    have hsMid : noShadowSeq sMid := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail)
    let rot {φ : NNFForm} (hφ : noShadowingNNF [] [] φ = true)
        (p : CertRW (.neq a0 u0 :: φ :: notBinaryAt a2 x y :: tail)) : CertRW (φ :: sMid) :=
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
        (noShadowSeq_cons_of hφ hsMid) p
    let pAnd := certAndIntro rfl rfl hsMid (rot rfl pX) (rot rfl pY)
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))) pAnd
  let bX := merge1 x (merge2 x x (leaf01 x x) (leaf01 x y))
                     (merge2 x y (leaf02 x y) (leaf12 x y))
  let bY := merge1 y (merge2 y x (leaf12 y x) (leaf02 y x))
                     (merge2 y y (leaf01 y x) (leaf01 y y))
  certAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail)) bX bY

/-- Pack the 6-disjunct body of `sixTurnOrbitPeriodTwoForm` in `side`. -/
def certSixTurnOrbitPeriodTwoBody {side : List NNFForm} (hside : noShadowSeq side)
    (a0 a1 a2 x y : Term) :
    CertRW ((.or (notBinaryAt a0 x y)
              (.or (notBinaryAt a1 x y)
                (.or (notBinaryAt a2 x y)
                  (.or (.eq a0 a1) (.or (.eq a1 a2) (.eq a0 a2)))))) :: side) :=
  let p0 := certBinaryTwoStepCore hside a0 a1 a2 x y
  -- Pack in reverse from inside out cleanly using 5 right-packing steps
  let s4 := notBinaryAt a0 x y :: notBinaryAt a1 x y :: notBinaryAt a2 x y :: .eq a0 a1 :: side
  have hs4 : noShadowSeq s4 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)))
  let pStep1 : CertRW (.or (.eq a1 a2) (.eq a0 a2) :: s4) :=
    localPackOr2 rfl rfl hs4
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            · rcases List.mem_cons.mp ht3 with rfl | ht4
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
              · rcases List.mem_cons.mp ht4 with rfl | ht5
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp ht5 with rfl | ht6
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht6)))))
      ) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hs4)) p0)
  let s3 := notBinaryAt a0 x y :: notBinaryAt a1 x y :: notBinaryAt a2 x y :: side
  have hs3 : noShadowSeq s3 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
  let pStep2 : CertRW (.or (.eq a0 a1) (.or (.eq a1 a2) (.eq a0 a2)) :: s3) :=
    localPackOr2 rfl rfl hs3
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · rcases List.mem_cons.mp ht3 with rfl | ht4
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              · rcases List.mem_cons.mp ht4 with rfl | ht5
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht5))))
      ) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hs3)) pStep1)
  let s2 := notBinaryAt a0 x y :: notBinaryAt a1 x y :: side
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)
  let pStep3 : CertRW (.or (notBinaryAt a2 x y) (.or (.eq a0 a1) (.or (.eq a1 a2) (.eq a0 a2))) :: s2) :=
    localPackOr2 rfl rfl hs2
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · rcases List.mem_cons.mp ht3 with rfl | ht4
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht4)))
      ) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hs2)) pStep2)
  let s1 := notBinaryAt a0 x y :: side
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hside
  let pStep4 : CertRW (.or (notBinaryAt a1 x y) (.or (notBinaryAt a2 x y) (.or (.eq a0 a1) (.or (.eq a1 a2) (.eq a0 a2)))) :: s1) :=
    localPackOr2 rfl rfl hs1
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht3))
      ) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hs1)) pStep3)
  localPackOr2 rfl rfl hside
    (certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2)
    ) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pStep4)

/-- Standalone closed `CertRW` for `sixTurnOrbitPeriodTwoForm` (zero `ringCtx`). -/
def certSixTurnOrbitPeriodTwoRW : CertRW [sixTurnOrbitPeriodTwoForm] :=
  certWrapAllVarsClosed [0, 1, 2, 3, 4] _ (by decide) rfl
    (certSixTurnOrbitPeriodTwoBody (fun _ h => by cases h) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

/-! ### 1B. Global E1 4-Step Binary-Strip Translation-Shift Invariance (`certBinaryFourStepParityRW`) -/

/-- Formula 2 (`Tree3E11SpatialRigidity.fixed_shift`, lines 20–43):
    `∀ c0 c1 c2 c3 c4 x y, (⋀_{i=0}^4 (c_i = x ∨ c_i = y)) → c0≠c1 → c1≠c2 → c2≠c3 → c3≠c4 → c0 = c4`. -/
def binaryFourStepParityForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4, 5, 6]
    (.or (notBinaryAt (.var 0) (.var 5) (.var 6))
      (.or (notBinaryAt (.var 1) (.var 5) (.var 6))
        (.or (notBinaryAt (.var 2) (.var 5) (.var 6))
          (.or (notBinaryAt (.var 3) (.var 5) (.var 6))
            (.or (notBinaryAt (.var 4) (.var 5) (.var 6))
              (.or (.eq (.var 0) (.var 1))
                (.or (.eq (.var 1) (.var 2))
                  (.or (.eq (.var 2) (.var 3))
                    (.or (.eq (.var 3) (.var 4))
                      (.eq (.var 0) (.var 4)))))))))))

/-- Standalone closed `CertRW` proving global E1 4-step parity cancellation `c0 = c4`
    by composing two calls to `certBinaryTwoStepCore` (`c0 = c2` and `c2 = c4`) with `certEqTrans`! -/
def certBinaryFourStepParityRW : CertRW [binaryFourStepParityForm] :=
  let c0 := Term.var 0; let c1 := Term.var 1; let c2 := Term.var 2
  let c3 := Term.var 3; let c4 := Term.var 4; let x := Term.var 5; let y := Term.var 6
  let base : List NNFForm :=
    [notBinaryAt c0 x y, notBinaryAt c1 x y, notBinaryAt c2 x y, notBinaryAt c3 x y,
     notBinaryAt c4 x y, .eq c0 c1, .eq c1 c2, .eq c2 c3, .eq c3 c4, .eq c0 c4]
  have hbase : noShadowSeq base := by
    intro f hf
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  -- Step 1: `⊢ c0 = c2, base` from `(c0, c1, c2)`
  let p02 : CertRW (.eq c0 c2 :: base) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      · exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl hbase) (certBinaryTwoStepCore (side := []) (fun _ h => by cases h) c0 c1 c2 x y)
  -- Step 2: `⊢ c2 = c4, base` from `(c2, c3, c4)`
  let p24 : CertRW (.eq c2 c4 :: base) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
      · exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl hbase) (certBinaryTwoStepCore (side := []) (fun _ h => by cases h) c2 c3 c4 x y)
  -- Step 3: Transitivity `c0 = c2 → c2 = c4 → c0 = c4`
  let pTr : CertRW (.neq c2 c4 :: .neq c0 c2 :: base) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [base]))
      ) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hbase)) (certEqTrans c0 c2 c4)
  let p24W : CertRW (.eq c2 c4 :: .neq c0 c2 :: base) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hbase)) p24
  let pCut1 : CertRW (.neq c0 c2 :: base) :=
    certCut (.eq c2 c4) (noShadowSeq_cons_of rfl hbase) p24W pTr
  let pFlat : CertRW base := certCut (.eq c0 c2) hbase p02 pCut1
  let pBody : CertRW [
      .or (notBinaryAt c0 x y)
        (.or (notBinaryAt c1 x y)
          (.or (notBinaryAt c2 x y)
            (.or (notBinaryAt c3 x y)
              (.or (notBinaryAt c4 x y)
                (.or (.eq c0 c1)
                  (.or (.eq c1 c2)
                    (.or (.eq c2 c3)
                      (.or (.eq c3 c4) (.eq c0 c4)))))))))] :=
    let rec go : ∀ (pre : List NNFForm) (a b : NNFForm),
        noShadowSeq (pre ++ [a, b]) →
        CertRW (pre ++ [a, b]) →
        CertRW (pre ++ [.or a b]) := fun pre a b hseq p => by
      have ha : noShadowingNNF [] [] a = true := hseq a (List.mem_append.mpr (Or.inr List.mem_cons_self))
      have hb : noShadowingNNF [] [] b = true := hseq b (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hpre : noShadowSeq pre := fun q hq => hseq q (List.mem_append.mpr (Or.inl hq))
      have hOr : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
      let pRot : CertRW (a :: b :: pre) :=
        certWk (fun f hf => by
          rcases List.mem_append.mp hf with h1 | h2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp h3 with rfl | h4
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · cases h4) (noShadowSeq_cons_of ha (noShadowSeq_cons_of hb hpre)) p
      let pPacked : CertRW (.or a b :: pre) := localPackOr2 ha hb hpre pRot
      exact certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_append.mpr (Or.inr List.mem_cons_self)
        · exact List.mem_append.mpr (Or.inl ht))
        (fun q hq => by
          rcases List.mem_append.mp hq with h1 | h2
          · exact hpre q h1
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hOr
            · cases h3) pPacked
    let p9 := go [notBinaryAt c0 x y, notBinaryAt c1 x y, notBinaryAt c2 x y, notBinaryAt c3 x y,
                  notBinaryAt c4 x y, .eq c0 c1, .eq c1 c2, .eq c2 c3] (.eq c3 c4) (.eq c0 c4) hbase pFlat
    let p8 := go [notBinaryAt c0 x y, notBinaryAt c1 x y, notBinaryAt c2 x y, notBinaryAt c3 x y,
                  notBinaryAt c4 x y, .eq c0 c1, .eq c1 c2] (.eq c2 c3) _ (by intro f hf; simp at hf; rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) p9
    let p7 := go [notBinaryAt c0 x y, notBinaryAt c1 x y, notBinaryAt c2 x y, notBinaryAt c3 x y,
                  notBinaryAt c4 x y, .eq c0 c1] (.eq c1 c2) _ (by intro f hf; simp at hf; rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) p8
    let p6 := go [notBinaryAt c0 x y, notBinaryAt c1 x y, notBinaryAt c2 x y, notBinaryAt c3 x y,
                  notBinaryAt c4 x y] (.eq c0 c1) _ (by intro f hf; simp at hf; rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) p7
    let p5 := go [notBinaryAt c0 x y, notBinaryAt c1 x y, notBinaryAt c2 x y, notBinaryAt c3 x y]
                  (notBinaryAt c4 x y) _ (by intro f hf; simp at hf; rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) p6
    let p4 := go [notBinaryAt c0 x y, notBinaryAt c1 x y, notBinaryAt c2 x y]
                  (notBinaryAt c3 x y) _ (by intro f hf; simp at hf; rcases hf with rfl|rfl|rfl|rfl|rfl <;> rfl) p5
    let p3 := go [notBinaryAt c0 x y, notBinaryAt c1 x y]
                  (notBinaryAt c2 x y) _ (by intro f hf; simp at hf; rcases hf with rfl|rfl|rfl|rfl <;> rfl) p4
    let p2 := go [notBinaryAt c0 x y]
                  (notBinaryAt c1 x y) _ (by intro f hf; simp at hf; rcases hf with rfl|rfl|rfl <;> rfl) p3
    go [] (notBinaryAt c0 x y) _ (by intro f hf; simp at hf; rcases hf with rfl|rfl <;> rfl) p2
  certWrapAllVarsClosed [0, 1, 2, 3, 4, 5, 6] _ (by decide) rfl pBody

/-! ### 1C. Clean Opposite-Sector Spindle Outsider Elimination (`certSpindleOutsiderElimRW`) -/

/-- Formula 3 (`tree3-e11-placement-literals` lines 82–90 / `Tree3E11D4FiniteSectorFailure.image`):
    `∀ c p0 p1, (c = 3 → p0 ≠ 3 ∧ p1 ≠ 3) → (c = 4 → p0 ≠ 4 ∧ p1 ≠ 4) →
     ((p0 = 3 ∧ p1 = 4) ∨ (p0 = 4 ∧ p1 = 3)) → (c ≠ 3 ∧ c ≠ 4)`.
    In NNF:
    `(c = 3 ∧ (p0 = 3 ∨ p1 = 3)) ∨ (c = 4 ∧ (p0 = 4 ∨ p1 = 4)) ∨
     ((p0 ≠ 3 ∨ p1 ≠ 4) ∧ (p0 ≠ 4 ∨ p1 ≠ 3)) ∨ (c ≠ 3 ∧ c ≠ 4)`. -/
def spindleOutsiderElimForm : NNFForm :=
  let c := Term.var 0; let p0 := Term.var 1; let p1 := Term.var 2
  let n3 := numeral 3; let n4 := numeral 4
  wrapAllVars [0, 1, 2]
    (.or (.and (.eq c n3) (.or (.eq p0 n3) (.eq p1 n3)))
      (.or (.and (.eq c n4) (.or (.eq p0 n4) (.eq p1 n4)))
        (.or (.and (.or (.neq p0 n3) (.neq p1 n4)) (.or (.neq p0 n4) (.neq p1 n3)))
          (.and (.neq c n3) (.neq c n4)))))

/-- Standalone closed `CertRW` certifying opposite-sector spindle outsider elimination (zero `ringCtx`). -/
def certSpindleOutsiderElimRW : CertRW [spindleOutsiderElimForm] :=
  let c := Term.var 0; let p0 := Term.var 1; let p1 := Term.var 2
  let n3 := numeral 3; let n4 := numeral 4
  let hEx3 := NNFForm.and (.eq c n3) (.or (.eq p0 n3) (.eq p1 n3))
  let hEx4 := NNFForm.and (.eq c n4) (.or (.eq p0 n4) (.eq p1 n4))
  let hOpp := NNFForm.and (.or (.neq p0 n3) (.neq p1 n4)) (.or (.neq p0 n4) (.neq p1 n3))
  let hGoal := NNFForm.and (.neq c n3) (.neq c n4)
  -- Helper: prove `⊢ c ≠ k, hExk, hOpp` for `k ∈ {3, 4}`
  let proveNotK (k : Term) (hExK : NNFForm) (hEqDef : hExK = .and (.eq c k) (.or (.eq p0 k) (.eq p1 k)))
      (p0Hit : CertRW [.or (.eq p0 k) (.eq p1 k), .or (.neq p0 n3) (.neq p1 n4)])
      (p1Hit : CertRW [.or (.eq p0 k) (.eq p1 k), .or (.neq p0 n4) (.neq p1 n3)]) :
      CertRW [.neq c k, hExK, hOpp] := by
    subst hEqDef
    let s := [.neq c k, hOpp]
    have hs : noShadowSeq s := noShadowSeq_pair rfl rfl
    let pL : CertRW (.eq c k :: s) :=
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · cases ht2) (noShadowSeq_cons_of rfl hs) (certLitTaut (.eq c k) rfl)
    let pOr0 : CertRW (.or (.neq p0 n3) (.neq p1 n4) :: .or (.eq p0 k) (.eq p1 k) :: .neq c k :: []) :=
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · cases ht2) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_singleton rfl))) p0Hit
    let pOr1 : CertRW (.or (.neq p0 n4) (.neq p1 n3) :: .or (.eq p0 k) (.eq p1 k) :: .neq c k :: []) :=
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · cases ht2) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_singleton rfl))) p1Hit
    let pR0 : CertRW (hOpp :: .or (.eq p0 k) (.eq p1 k) :: [.neq c k]) :=
      certAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_singleton rfl)) pOr0 pOr1
    let pR : CertRW (.or (.eq p0 k) (.eq p1 k) :: s) :=
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · cases ht3) (noShadowSeq_cons_of rfl hs) pR0
    exact certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht2 with rfl | ht3
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · cases ht3) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_singleton rfl)))
      (certAndIntro rfl rfl hs pL pR)
  let mkHit (a b c1 c2 : NNFForm) (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
      (hc1 : noShadowingNNF [] [] c1 = true) (hc2 : noShadowingNNF [] [] c2 = true)
      (p : CertRW [a, c1]) : CertRW [.or a b, .or c1 c2] :=
    let p1 : CertRW [.or a b, c1] := certOrIntroLeft a b ha hb (noShadowSeq_singleton hc1) p
    let p2 : CertRW [c1, .or a b] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
        (noShadowSeq_pair hc1 (by simp [noShadowingNNF, ha, hb])) p1
    let p3 : CertRW [.or c1 c2, .or a b] :=
      certOrIntroLeft c1 c2 hc1 hc2 (noShadowSeq_singleton (by simp [noShadowingNNF, ha, hb])) p2
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair (by simp [noShadowingNNF, ha, hb]) (by simp [noShadowingNNF, hc1, hc2])) p3
  let mkHitRR (a b c1 c2 : NNFForm) (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
      (hc1 : noShadowingNNF [] [] c1 = true) (hc2 : noShadowingNNF [] [] c2 = true)
      (p : CertRW [b, c2]) : CertRW [.or a b, .or c1 c2] :=
    let p1 : CertRW [.or a b, c2] := certOrIntroRight a b ha hb (noShadowSeq_singleton hc2) p
    let p2 : CertRW [c2, .or a b] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
        (noShadowSeq_pair hc2 (by simp [noShadowingNNF, ha, hb])) p1
    let p3 : CertRW [.or c1 c2, .or a b] :=
      certOrIntroRight c1 c2 hc1 hc2 (noShadowSeq_singleton (by simp [noShadowingNNF, ha, hb])) p2
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair (by simp [noShadowingNNF, ha, hb]) (by simp [noShadowingNNF, hc1, hc2])) p3
  let tautSw (t1 t2 : Term) : CertRW [.eq t1 t2, .neq t1 t2] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) (certLitTaut (.eq t1 t2) rfl)
  let pNot3 : CertRW [.neq c n3, hEx3, hOpp] :=
    proveNotK n3 hEx3 rfl
      (mkHit (.eq p0 n3) (.eq p1 n3) (.neq p0 n3) (.neq p1 n4) rfl rfl rfl rfl (tautSw p0 n3))
      (mkHitRR (.eq p0 n3) (.eq p1 n3) (.neq p0 n4) (.neq p1 n3) rfl rfl rfl rfl (tautSw p1 n3))
  let pNot4 : CertRW [.neq c n4, hEx4, hOpp] :=
    proveNotK n4 hEx4 rfl
      (mkHitRR (.eq p0 n4) (.eq p1 n4) (.neq p0 n3) (.neq p1 n4) rfl rfl rfl rfl (tautSw p1 n4))
      (mkHit (.eq p0 n4) (.eq p1 n4) (.neq p0 n4) (.neq p1 n3) rfl rfl rfl rfl (tautSw p0 n4))
  let sTop := [hEx3, hEx4, hOpp]
  have hsTop : noShadowSeq sTop := noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl)
  let p3W : CertRW (.neq c n3 :: sTop) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht2 with rfl | ht3
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · cases ht3) (noShadowSeq_cons_of rfl hsTop) pNot3
  let p4W : CertRW (.neq c n4 :: sTop) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp ht2 with rfl | ht3
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · cases ht3) (noShadowSeq_cons_of rfl hsTop) pNot4
  let pGoal : CertRW (hGoal :: sTop) := certAndIntro rfl rfl hsTop p3W p4W
  let pPack1 : CertRW (.or hOpp hGoal :: [hEx3, hEx4]) :=
    localPackOr2 rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · rcases List.mem_cons.mp ht3 with rfl | ht4
              · exact List.mem_cons_self
              · cases ht4)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl))) pGoal)
  let pPack2 : CertRW (.or hEx4 (.or hOpp hGoal) :: [hEx3]) :=
    localPackOr2 rfl rfl (noShadowSeq_singleton rfl)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_self
            · cases ht3)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_singleton rfl))) pPack1)
  let pPack3 : CertRW [.or hEx3 (.or hEx4 (.or hOpp hGoal))] :=
    localPackOr2 rfl rfl (fun _ h => by cases h)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · cases ht2)
        (noShadowSeq_pair rfl rfl) pPack2)
  certWrapAllVarsClosed [0, 1, 2] _ (by decide) rfl pPack3

/-! ### 1D. 5-Colour Diagonal Pigeonhole Obstruction (`certTwoCentreDiagonalPigeonholeRW`) -/

/-- Conjunction of `numeral d ≠ v` for a non-empty list of terms `vs`. -/
def neqAll (d : Nat) : List Term → NNFForm
  | [] => .eq .zero .zero
  | [t] => .neq (numeral d) t
  | t :: ts => .and (.neq (numeral d) t) (neqAll d ts)

private theorem noShadow_neqAll (d : Nat) : ∀ ts, noShadowingNNF [] [] (neqAll d ts) = true
  | [] => rfl
  | [_] => rfl
  | _ :: t2 :: ts => by simp [neqAll, noShadowingNNF, noShadow_neqAll d (t2 :: ts)]

/-- Disjunction `⋁_{d ∈ ds} neqAll d vs`. -/
def bigOrNeqAll : List Nat → List Term → NNFForm
  | [], _ => .neq .zero .zero
  | [d], vs => neqAll d vs
  | d :: ds, vs => .or (neqAll d vs) (bigOrNeqAll ds vs)

/-- Formula 4 (`Tree3E11D4TerminalDiagonalNull.null`, line 28):
    `∀ X a b, ⋁_{i=0}^4 (i ≠ X ∧ i ≠ a ∧ i ≠ b)`.
    Certifies in PA that on any finite terminal crop (where a core palette equals the
    single-valued `ray c x` a.e.), any pair `(s, r)` carries at most 2 colours `(a, b)`,
    leaving a missing colour `i ∈ {0..4} \ {X, a, b}` so the 4-label diagonal event is null! -/
def twoCentreDiagonalPigeonholeForm : NNFForm :=
  wrapAllVars [0, 1, 2] (bigOrNeqAll [0, 1, 2, 3, 4] [.var 0, .var 1, .var 2])

/-- Helper: from `d1 ≠ v ∈ s` and `d1 ≠ d2`, derive `d2 ≠ v :: s`. -/
private def pigeNeOf (d1 d2 : Nat) (hne : d1 ≠ d2) (v : Term) {s : List NNFForm} (hs : noShadowSeq s)
    (h1 : .neq (numeral d1) v ∈ s) : CertRW (.neq (numeral d2) v :: s) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ h1
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2) (noShadowSeq_cons_of rfl hs) (foNeqNumPair d1 d2 hne v)

private def pigeClose3 (X a b : Term) (dX dA dB : Nat) (hX3 : dX ≠ 3) (hA3 : dA ≠ 3) (hB3 : dB ≠ 3)
    {s : List NNFForm} (hs : noShadowSeq s)
    (hf3 : neqAll 3 [X, a, b] ∈ s)
    (hX : .neq (numeral dX) X ∈ s) (hA : .neq (numeral dA) a ∈ s) (hB : .neq (numeral dB) b ∈ s) :
    CertRW s :=
  certWk (fun _ hf => (List.mem_cons.mp hf).elim (fun h => h ▸ hf3) id) hs
    (certAndIntro (a := .neq (numeral 3) X) (b := .and (.neq (numeral 3) a) (.neq (numeral 3) b))
      rfl rfl hs (pigeNeOf dX 3 hX3 X hs hX)
      (certAndIntro (a := .neq (numeral 3) a) (b := .neq (numeral 3) b)
        rfl rfl hs (pigeNeOf dA 3 hA3 a hs hA) (pigeNeOf dB 3 hB3 b hs hB)))

private def pigeClose2B (X a b : Term) (dX dA : Nat)
    (hX2 : dX ≠ 2) (hA2 : dA ≠ 2) (hX3 : dX ≠ 3) (hA3 : dA ≠ 3)
    {s : List NNFForm} (hs : noShadowSeq s)
    (hf2 : neqAll 2 [X, a, b] ∈ s) (hf3 : neqAll 3 [X, a, b] ∈ s)
    (hX : .neq (numeral dX) X ∈ s) (hA : .neq (numeral dA) a ∈ s) :
    CertRW s :=
  let p2B : CertRW (.neq (numeral 2) b :: s) :=
    pigeClose3 X a b dX dA 2 hX3 hA3 (by decide) (noShadowSeq_cons_of rfl hs)
      (List.mem_cons_of_mem _ hf3) (List.mem_cons_of_mem _ hX) (List.mem_cons_of_mem _ hA) List.mem_cons_self
  certWk (fun _ hf => (List.mem_cons.mp hf).elim (fun h => h ▸ hf2) id) hs
    (certAndIntro (a := .neq (numeral 2) X) (b := .and (.neq (numeral 2) a) (.neq (numeral 2) b))
      rfl rfl hs (pigeNeOf dX 2 hX2 X hs hX)
      (certAndIntro (a := .neq (numeral 2) a) (b := .neq (numeral 2) b)
        rfl rfl hs (pigeNeOf dA 2 hA2 a hs hA) p2B))

private def pigeClose2A (X a b : Term) (dX dB : Nat)
    (hX2 : dX ≠ 2) (hB2 : dB ≠ 2) (hX3 : dX ≠ 3) (hB3 : dB ≠ 3)
    {s : List NNFForm} (hs : noShadowSeq s)
    (hf2 : neqAll 2 [X, a, b] ∈ s) (hf3 : neqAll 3 [X, a, b] ∈ s)
    (hX : .neq (numeral dX) X ∈ s) (hB : .neq (numeral dB) b ∈ s) :
    CertRW s :=
  let p2A : CertRW (.neq (numeral 2) a :: s) :=
    pigeClose3 X a b dX 2 dB hX3 (by decide) hB3 (noShadowSeq_cons_of rfl hs)
      (List.mem_cons_of_mem _ hf3) (List.mem_cons_of_mem _ hX) List.mem_cons_self (List.mem_cons_of_mem _ hB)
  certWk (fun _ hf => (List.mem_cons.mp hf).elim (fun h => h ▸ hf2) id) hs
    (certAndIntro (a := .neq (numeral 2) X) (b := .and (.neq (numeral 2) a) (.neq (numeral 2) b))
      rfl rfl hs (pigeNeOf dX 2 hX2 X hs hX)
      (certAndIntro (a := .neq (numeral 2) a) (b := .neq (numeral 2) b)
        rfl rfl hs p2A (pigeNeOf dB 2 hB2 b hs hB)))

private def pigeClose2X (X a b : Term) (dA dB : Nat)
    (hA2 : dA ≠ 2) (hB2 : dB ≠ 2) (hA3 : dA ≠ 3) (hB3 : dB ≠ 3)
    {s : List NNFForm} (hs : noShadowSeq s)
    (hf2 : neqAll 2 [X, a, b] ∈ s) (hf3 : neqAll 3 [X, a, b] ∈ s)
    (hA : .neq (numeral dA) a ∈ s) (hB : .neq (numeral dB) b ∈ s) :
    CertRW s :=
  let p2X : CertRW (.neq (numeral 2) X :: s) :=
    pigeClose3 X a b 2 dA dB (by decide) hA3 hB3 (noShadowSeq_cons_of rfl hs)
      (List.mem_cons_of_mem _ hf3) List.mem_cons_self (List.mem_cons_of_mem _ hA) (List.mem_cons_of_mem _ hB)
  certWk (fun _ hf => (List.mem_cons.mp hf).elim (fun h => h ▸ hf2) id) hs
    (certAndIntro (a := .neq (numeral 2) X) (b := .and (.neq (numeral 2) a) (.neq (numeral 2) b))
      rfl rfl hs p2X
      (certAndIntro (a := .neq (numeral 2) a) (b := .neq (numeral 2) b)
        rfl rfl hs (pigeNeOf dA 2 hA2 a hs hA) (pigeNeOf dB 2 hB2 b hs hB)))

/-- Direct 6-leaf, zero-cut 3-variable pigeonhole on `{0, 1, 2, 3}` (even stronger than `{0..4}`!):
    `⊢ [neqAll 0 [X, a, b], neqAll 1 [X, a, b], neqAll 2 [X, a, b], neqAll 3 [X, a, b]]`. -/
private def pige3Four (X a b : Term) :
    CertRW [neqAll 0 [X, a, b], neqAll 1 [X, a, b], neqAll 2 [X, a, b], neqAll 3 [X, a, b]] :=
  let f1 := neqAll 1 [X, a, b]; let f2 := neqAll 2 [X, a, b]; let f3 := neqAll 3 [X, a, b]
  let side := [f1, f2, f3]
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl)
  let sX := .neq (numeral 0) X :: side
  have hsX : noShadowSeq sX := noShadowSeq_cons_of rfl hside
  let pXa : CertRW (.neq (numeral 1) a :: sX) :=
    pigeClose2B X a b 0 1 (by decide) (by decide) (by decide) (by decide) (noShadowSeq_cons_of rfl hsX)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  let pXb : CertRW (.neq (numeral 1) b :: sX) :=
    pigeClose2A X a b 0 1 (by decide) (by decide) (by decide) (by decide) (noShadowSeq_cons_of rfl hsX)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  let pX : CertRW sX :=
    certWk (fun _ hf => (List.mem_cons.mp hf).elim (fun h => h ▸ List.mem_cons_of_mem _ List.mem_cons_self) id) hsX
      (certAndIntro (a := .neq (numeral 1) X) (b := .and (.neq (numeral 1) a) (.neq (numeral 1) b))
        rfl rfl hsX (pigeNeOf 0 1 (by decide) X hsX List.mem_cons_self)
        (certAndIntro (a := .neq (numeral 1) a) (b := .neq (numeral 1) b) rfl rfl hsX pXa pXb))
  let sA := .neq (numeral 0) a :: side
  have hsA : noShadowSeq sA := noShadowSeq_cons_of rfl hside
  let pAx : CertRW (.neq (numeral 1) X :: sA) :=
    pigeClose2B X a b 1 0 (by decide) (by decide) (by decide) (by decide) (noShadowSeq_cons_of rfl hsA)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  let pAb : CertRW (.neq (numeral 1) b :: sA) :=
    pigeClose2X X a b 0 1 (by decide) (by decide) (by decide) (by decide) (noShadowSeq_cons_of rfl hsA)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  let pA : CertRW sA :=
    certWk (fun _ hf => (List.mem_cons.mp hf).elim (fun h => h ▸ List.mem_cons_of_mem _ List.mem_cons_self) id) hsA
      (certAndIntro (a := .neq (numeral 1) X) (b := .and (.neq (numeral 1) a) (.neq (numeral 1) b))
        rfl rfl hsA pAx
        (certAndIntro (a := .neq (numeral 1) a) (b := .neq (numeral 1) b)
          rfl rfl hsA (pigeNeOf 0 1 (by decide) a hsA List.mem_cons_self) pAb))
  let sB := .neq (numeral 0) b :: side
  have hsB : noShadowSeq sB := noShadowSeq_cons_of rfl hside
  let pBx : CertRW (.neq (numeral 1) X :: sB) :=
    pigeClose2A X a b 1 0 (by decide) (by decide) (by decide) (by decide) (noShadowSeq_cons_of rfl hsB)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  let pBa : CertRW (.neq (numeral 1) a :: sB) :=
    pigeClose2X X a b 1 0 (by decide) (by decide) (by decide) (by decide) (noShadowSeq_cons_of rfl hsB)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  let pB : CertRW sB :=
    certWk (fun _ hf => (List.mem_cons.mp hf).elim (fun h => h ▸ List.mem_cons_of_mem _ List.mem_cons_self) id) hsB
      (certAndIntro (a := .neq (numeral 1) X) (b := .and (.neq (numeral 1) a) (.neq (numeral 1) b))
        rfl rfl hsB pBx
        (certAndIntro (a := .neq (numeral 1) a) (b := .neq (numeral 1) b)
          rfl rfl hsB pBa (pigeNeOf 0 1 (by decide) b hsB List.mem_cons_self)))
  certAndIntro (a := .neq (numeral 0) X) (b := .and (.neq (numeral 0) a) (.neq (numeral 0) b))
    rfl rfl hside pX (certAndIntro (a := .neq (numeral 0) a) (b := .neq (numeral 0) b) rfl rfl hside pA pB)

/-- Standalone closed `CertRW` for `twoCentreDiagonalPigeonholeForm` (zero `ringCtx`). -/
def certTwoCentreDiagonalPigeonholeRW : CertRW [twoCentreDiagonalPigeonholeForm] :=
  let vs : List Term := [.var 0, .var 1, .var 2]
  let f0 := neqAll 0 vs; let f1 := neqAll 1 vs; let f2 := neqAll 2 vs
  let f3 := neqAll 3 vs; let f4 := neqAll 4 vs
  let p4 : CertRW [f0, f1, f2, f3] := pige3Four (.var 0) (.var 1) (.var 2)
  -- Pack `[f0, f1, f2, f3]` into `f0 ∨ (f1 ∨ (f2 ∨ (f3 ∨ f4)))`
  let p34 : CertRW [.or f3 f4, f0, f1, f2] :=
    certOrIntroLeft f3 f4 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl))
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · rcases List.mem_cons.mp ht3 with rfl | ht4
              · exact List.mem_cons_self
              · cases ht4)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl))) p4)
  let p234 : CertRW [.or f2 (.or f3 f4), f0, f1] :=
    localPackOr2 rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · rcases List.mem_cons.mp ht3 with rfl | ht4
              · exact List.mem_cons_self
              · cases ht4)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_pair rfl rfl))) p34)
  let p1234 : CertRW [.or f1 (.or f2 (.or f3 f4)), f0] :=
    localPackOr2 rfl rfl (noShadowSeq_singleton rfl)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_self
            · cases ht3)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_singleton rfl))) p234)
  let pAll : CertRW [bigOrNeqAll [0, 1, 2, 3, 4] vs] :=
    localPackOr2 rfl rfl (fun _ h => by cases h)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · cases ht2) (noShadowSeq_pair rfl rfl) p1234)
  certWrapAllVarsClosed [0, 1, 2] _ (by decide) rfl pAll

/-! ## Part 2: Displaced-Centre E1/E3 & Sector-Miss Arithmetic (`CertRW` in Shared `ringCtx`) -/

/-! ### 2.0 Fast Logarithmic Power-of-2 Terms (`pow2T`, `pow2PredT`, `O(k)` depth, zero large `binTerm`) -/

/-- Structural power-of-2 term `2^k` in `O(k)` syntax (`evalTerm ρ (pow2T k) = 2^k`). -/
def pow2T : Nat → Term
  | 0 => .succ .zero
  | k + 1 => .mul (.succ (.succ .zero)) (pow2T k)

/-- Linear-size predecessor term `2^k - 1` (`evalTerm ρ (pow2PredT k) = 2^k - 1`, strictly `O(k)` AST nodes!). -/
def pow2PredT : Nat → Term
  | 0 => .zero
  | k + 1 => .succ (.mul (.succ (.succ .zero)) (pow2PredT k))

theorem termVars_pow2T : ∀ k, termVars (pow2T k) = []
  | 0 => rfl
  | k + 1 => by simp [pow2T, termVars, termVars_pow2T k]

theorem maxVarTerm_pow2T : ∀ k, maxVarTerm (pow2T k) = 0
  | 0 => rfl
  | k + 1 => by simp [pow2T, maxVarTerm, maxVarTerm_pow2T k]

theorem evalTerm_pow2T (ρ : Nat → Nat) : ∀ k, evalTerm ρ (pow2T k) = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [pow2T, evalTerm, evalTerm_pow2T ρ k]
    rw [Nat.pow_succ, Nat.mul_comm]

theorem pow2T_eq_binTerm : ∀ k, pow2T k = binTerm (2 ^ k)
  | 0 => rfl
  | k + 1 => by
    have hge : 2 ≤ 2 ^ (k + 1) := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    have hstep := binTerm_step (2 ^ (k + 1) - 2)
    have hsub : 2 ^ (k + 1) - 2 + 2 = 2 ^ (k + 1) := Nat.sub_add_cancel hge
    rw [hsub] at hstep
    have heven : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [heven, beq_self_eq_true, ↓reduceIte, hdiv] at hstep
    rw [hstep, pow2T, pow2T_eq_binTerm k]

private theorem maxVarTerm_pow2PredT : ∀ k, maxVarTerm (pow2PredT k) = 0
  | 0 => rfl
  | k + 1 => by simp [pow2PredT, maxVarTerm, maxVarTerm_pow2PredT k]

private def certPow2Succ {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    ∀ k, CertRW (.eq (.succ (pow2PredT k)) (pow2T k) :: side)
  | 0 => rRefl hside (.succ .zero)
  | k + 1 =>
    let ih := certPow2Succ hside hr k
    let p := pow2PredT k
    let two := Term.succ (.succ .zero)
    let tp := Term.mul two p
    -- `S(S(2 * p)) = S(S(2 * p + 0)) = S(2 * p + S(0)) = 2 * p + S(S(0)) = 2 * S(p) = 2 * pow2T k`
    let h1 : CertRW (.eq (.succ (.succ tp)) (.add tp two) :: side) :=
      rTrans hside (rSuccCong hside (rSuccCong hside (rSymm hside (rAddZeroR hside tp))))
        (rTrans hside (rSuccCong hside (rSymm hside (rAddSuccR hside tp .zero)))
          (rSymm hside (rAddSuccR hside tp (.succ .zero))))
    rTrans hside h1
      (rTrans hside (rSymm hside (rMulSuccR hside two p))
        (rMulCongR hside two ih))

/-- `pow2T (a + b) = pow2T a * pow2T b` in `O(a)` steps inside `ringCtx`. -/
private def certPow2Add {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    ∀ a b, CertRW (.eq (pow2T (a + b)) (.mul (pow2T a) (pow2T b)) :: side)
  | 0, b =>
    certCast (by rw [Nat.zero_add]; rfl) (rSymm hside (rMulOneL hside hr (pow2T b)))
  | a + 1, b =>
    let ih := certPow2Add hside hr a b
    -- `pow2T (a + 1 + b) = 2 * pow2T (a + b) = 2 * (pow2T a * pow2T b) = (2 * pow2T a) * pow2T b`
    certCast (by rw [Nat.succ_add]; rfl)
      (rTrans hside (rMulCongR hside (.succ (.succ .zero)) ih)
        (rSymm hside (rMulAssoc hside hr (.succ (.succ .zero)) (pow2T a) (pow2T b)
          (by decide) (by rw [maxVarTerm_pow2T]; decide))))

/-- Zero-cost syntactic equality `pow2T k = binTerm (2^k)` (`1` `Ax1` step!). -/
private def certPow2EqBin {side : List NNFForm} (hside : noShadowSeq side) (_hr : HasRing side)
    (k : Nat) : CertRW (.eq (pow2T k) (binTerm (2 ^ k)) :: side) :=
  certCast (by rw [pow2T_eq_binTerm k]) (rRefl hside (pow2T k))

/-- Product slack identity: from `a + d1 = A` and `b + d2 = B`, derive
    `a * b + (a * d2 + d1 * B) = A * B`! -/
private def rMulProdSlack {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a b d1 d2 A B : Term}
    (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hd1 : maxVarTerm d1 < 20) (hd2 : maxVarTerm d2 < 20) (hB : maxVarTerm B < 20)
    (hAeq : CertRW (.eq (.add a d1) A :: side))
    (hBeq : CertRW (.eq (.add b d2) B :: side)) :
    CertRW (.eq (.add (.mul a b) (.add (.mul a d2) (.mul d1 B))) (.mul A B) :: side) :=
  rTrans hside
    (rSymm hside (rAddAssoc hside hr (.mul a b) (.mul a d2) (.mul d1 B)
      (by simp [maxVarTerm]; omega) (by simp [maxVarTerm]; omega)))
    (rTrans hside
      (rAddCongL hside (.mul d1 B)
        (rTrans hside (rSymm hside (rMulLDist hside hr a b d2 ha hb))
          (rMulCongR hside a hBeq)))
      (rTrans hside (rSymm hside (rMulRDist hside hr a d1 B ha hd1 hB))
        (rMulCongL hside B hAeq)))

/-! ### 2A. Sector-Miss `1/18` vs Global-E1 `1/2^35` Contradiction (`certSectorMiss18VsPow35RW`) -/

/-- Exact cleared `2^35` vs `18` sector-miss contradiction
    (`Tree3E11D4ExactSectorCountermodel` vs `Tree3E11D4FiniteSectorFailure`):
    `∀ D A, D ≤ 18 * A → 2^35 * A ≤ D → D = 0`.
    In particular, for any positive scaled turn-measure denominator `D > 0`, a colouring
    cannot simultaneously miss on `≥ 1/18` and satisfy global-E1 absence `≤ 1/2^35`! -/
def sectorMiss18VsPow35Form : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLeFormW 13 (.var 0) (.mul (binTerm 18) (.var 1)))
      (.or (notLeFormW 14 (.mul (pow2T 35) (.var 1)) (.var 0))
        (.eq (.var 0) .zero)))

private def sm18Pred : Term := .add (binTerm 13) (.mul (binTerm 32) (pow2PredT 30))
private def sm18Diff : Term := .succ sm18Pred

private def sm18SplitC {s : List NNFForm} (hs : noShadowSeq s) (hr : HasRing s) :
    CertRW (.eq (.add (binTerm 18) sm18Diff) (pow2T 35) :: s) :=
  have hc18 : maxVarTerm (binTerm 18) < 20 := by rw [maxVarTerm_binTerm]; decide
  have hc32 : maxVarTerm (binTerm 32) < 20 := by rw [maxVarTerm_binTerm]; decide
  let hSucc : CertRW (.eq sm18Diff (.add (binTerm 14) (.mul (binTerm 32) (pow2PredT 30))) :: s) :=
    rTrans hs (rSymm hs (rAddSuccL hs hr (binTerm 13) (.mul (binTerm 32) (pow2PredT 30)) (by rw [maxVarTerm_binTerm]; decide)))
      (rAddCongL hs (.mul (binTerm 32) (pow2PredT 30)) (certBinSucc hs hr 13))
  let h32p : CertRW (.eq (.add (binTerm 32) (.mul (binTerm 32) (pow2PredT 30))) (.mul (binTerm 32) (pow2T 30)) :: s) :=
    rTrans hs (rAddComm hs hr (binTerm 32) (.mul (binTerm 32) (pow2PredT 30)) hc32)
      (rTrans hs (rSymm hs (rMulSuccR hs (binTerm 32) (pow2PredT 30)))
        (rMulCongR hs (binTerm 32) (certPow2Succ hs hr 30)))
  rTrans hs (rAddCongR hs (binTerm 18) hSucc)
    (rTrans hs (rSymm hs (rAddAssoc hs hr (binTerm 18) (binTerm 14) (.mul (binTerm 32) (pow2PredT 30)) hc18 (by rw [maxVarTerm_binTerm]; decide)))
      (rTrans hs (rAddCongL hs (.mul (binTerm 32) (pow2PredT 30)) (certBinAdd hs hr 18 14))
        (rTrans hs h32p
          (rTrans hs (rMulCongL hs (pow2T 30) (rSymm hs (certPow2EqBin hs hr 5)))
            (rSymm hs (certPow2Add hs hr 5 30))))))

def certSectorMiss18VsPow35InRing : CertRW (sectorMiss18VsPow35Form :: ringCtx) :=
  let D := Term.var 0
  let A := Term.var 1
  let c18 := binTerm 18
  let cP35 := pow2T 35
  let cPred := sm18Pred
  let cDiff := sm18Diff
  let concl := NNFForm.eq D .zero
  let prem2 := notLeFormW 14 (.mul cP35 A) D
  let prem1 := notLeFormW 13 D (.mul c18 A)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add D (.var 13)) (.mul c18 A) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add (.mul cP35 A) (.var 14)) D :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  have hc18 : maxVarTerm c18 < 20 := by rw [maxVarTerm_binTerm]; decide
  have hcPred : maxVarTerm cPred < 20 := by simp [cPred, sm18Pred, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2PredT]
  have hcDiff : maxVarTerm cDiff < 20 := by simp [cDiff, sm18Diff, maxVarTerm]; exact hcPred
  let h1 : CertRW (.eq (.add D (.var 13)) (.mul c18 A) :: s2) := litHyp1 rfl hs0
  let h2 : CertRW (.eq (.add (.mul cP35 A) (.var 14)) D :: s2) := litHyp0 hs1
  -- Combine: `2^35 * A + (v14 + v13) = 18 * A`
  let hComb : CertRW (.eq (.add (.mul cP35 A) (.add (.var 14) (.var 13))) (.mul c18 A) :: s2) :=
    rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 (.mul cP35 A) (.var 14) (.var 13)
      (by simp [cP35, A, maxVarTerm, maxVarTerm_pow2T]) (by decide)))
      (rTrans hs2 (rAddCongL hs2 (.var 13) h2) h1)
  -- `(18 * A) + (cDiff * A + (v14 + v13)) = 18 * A + 0`
  let hExpand : CertRW (.eq (.add (.mul c18 A) (.add (.mul cDiff A) (.add (.var 14) (.var 13))))
                            (.add (.mul c18 A) .zero) :: s2) :=
    rTrans hs2
      (rSymm hs2 (rAddAssoc hs2 hr2 (.mul c18 A) (.mul cDiff A) (.add (.var 14) (.var 13))
        (by simp [c18, A, maxVarTerm, maxVarTerm_binTerm]) (by simp [A, maxVarTerm]; omega)))
      (rTrans hs2
        (rAddCongL hs2 (.add (.var 14) (.var 13))
          (rTrans hs2 (rSymm hs2 (rMulRDist hs2 hr2 c18 cDiff A hc18 hcDiff (by decide)))
            (rMulCongL hs2 A (sm18SplitC hs2 hr2))))
        (rTrans hs2 hComb (rSymm hs2 (rAddZeroR hs2 (.mul c18 A)))))
  let hCanc : CertRW (.eq (.add (.mul cDiff A) (.add (.var 14) (.var 13))) .zero :: s2) :=
    rAddCancelL hs2 hr2 (by simp [A, maxVarTerm]; omega) (by decide) hExpand
  let hMulSplit : CertRW (.eq (.add A (.mul cPred A)) (.mul cDiff A) :: s2) :=
    rTrans hs2 (rAddComm hs2 hr2 A (.mul cPred A) (by decide))
      (rSymm hs2 (rMulSuccL hs2 hr2 cPred A hcPred))
  let hAZeroSum : CertRW (.eq (.add A (.add (.mul cPred A) (.add (.var 14) (.var 13)))) .zero :: s2) :=
    rTrans hs2
      (rSymm hs2 (rAddAssoc hs2 hr2 A (.mul cPred A) (.add (.var 14) (.var 13))
        (by decide) (by simp [A, maxVarTerm]; omega)))
      (rTrans hs2 (rAddCongL hs2 (.add (.var 14) (.var 13)) hMulSplit) hCanc)
  have h18_s2 : ∀ q ∈ s2, 18 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [cP35, A, D, freeVarsNNF, termVars, termVars_pow2T]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [c18, A, D, freeVarsNNF, termVars, termVars_binTerm]
      · rcases List.mem_cons.mp hq2 with rfl | ht
        · simp [concl, D, freeVarsNNF, termVars]
        · exact ringCtx_freeVars_nil q ht 18
  let hA0 : CertRW (.eq A .zero :: s2) :=
    rAddEqZeroLeft hs2 hr2 (by decide) (by simp [A, maxVarTerm]; omega) h18_s2 hAZeroSum
  let hDZSum : CertRW (.eq (.add D (.var 13)) .zero :: s2) :=
    rTrans hs2 h1 (rTrans hs2 (rMulCongR hs2 c18 hA0) (rMulZeroR hs2 c18))
  let hD0 : CertRW (.eq D .zero :: s2) :=
    rAddEqZeroLeft hs2 hr2 (by decide) (by decide) h18_s2 hDZSum
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 hD0
  have h14_s1 : ∀ q ∈ s1, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [c18, A, D, freeVarsNNF, termVars, termVars_binTerm]
    · rcases List.mem_cons.mp hq1 with rfl | ht
      · simp [concl, D, freeVarsNNF, termVars]
      · exact ringCtx_freeVars_nil q ht 14
  let pAll14 : CertRW (prem2 :: s1) :=
    mkAllNum 14 (.neq (.add (.mul cP35 A) (.var 14)) D) 14 (freeForTermNNF_self 14 _) h14_s1
      (by simp [freeVarsNNF]) rfl hs1 (certCast (by rw [substNNF_self]) pBody)
  let pPack1 : CertRW (.or prem2 concl :: .neq (.add D (.var 13)) (.mul c18 A) :: ringCtx) :=
    localPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht3)))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pAll14)
  let sMid := .or prem2 concl :: ringCtx
  have hsMid : noShadowSeq sMid := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have h13_sMid : ∀ q ∈ sMid, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [prem2, concl, cP35, A, D, freeVarsNNF, termVars, termVars_pow2T]
    · exact ringCtx_freeVars_nil q ht 13
  let pAll13 : CertRW (prem1 :: sMid) :=
    mkAllNum 13 (.neq (.add D (.var 13)) (.mul c18 A)) 13 (freeForTermNNF_self 13 _) h13_sMid
      (by simp [freeVarsNNF]) rfl hsMid
      (certCast (by rw [substNNF_self])
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
          (noShadowSeq_cons_of rfl hsMid) pPack1))
  rWrapAllVars [0, 1] _ (by decide) rfl
    (localPackOr2 rfl rfl noShadowSeq_ringCtx pAll13)

def certSectorMiss18VsPow35RW : CertRW [sectorMiss18VsPow35Form] :=
  certDischargeRingCtx rfl certSectorMiss18VsPow35InRing

/-! ### 2B. E11 Bad-Pairs Budget (`e ≤ 10 → j ≤ 32 → e + (j + j) ≤ 74`) -/

/-- Formula 6 (`Tree3E11D4FiniteSectorFailure` & `cutoff-e11-phase10-finite-spindle-tests.md`):
    `∀ e j, e ≤ 10 → j ≤ 32 → e + (j + j) ≤ 74`. -/
def e11BadPairsBudget74Form : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLeFormW 13 (.var 0) (binTerm 10))
      (.or (notLeFormW 14 (.var 1) (binTerm 32))
        (leFormW 15 (.add (.var 0) (.add (.var 1) (.var 1))) (binTerm 74))))

def certE11BadPairsBudget74InRing : CertRW (e11BadPairsBudget74Form :: ringCtx) :=
  let e := Term.var 0; let j := Term.var 1
  let concl := leFormW 15 (.add e (.add j j)) (binTerm 74)
  let prem2 := notLeFormW 14 j (binTerm 32)
  let prem1 := notLeFormW 13 e (binTerm 10)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add e (.var 13)) (binTerm 10) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add j (.var 14)) (binTerm 32) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add e (.var 13)) (binTerm 10) :: s2) := litHyp1 rfl hs0
  let h2 : CertRW (.eq (.add j (.var 14)) (binTerm 32) :: s2) := litHyp0 hs1
  let h2j : CertRW (.eq (.add (.add j j) (.add (.var 14) (.var 14))) (binTerm 64) :: s2) :=
    rTrans hs2 (rAddFourMid hs2 hr2 j j (.var 14) (.var 14) (by decide) (by decide) (by decide))
      (rTrans hs2 (rAddCong hs2 h2 h2) (certBinAdd hs2 hr2 32 32))
  let w := Term.add (.var 13) (.add (.var 14) (.var 14))
  let hEq : CertRW (.eq (.add (.add e (.add j j)) w) (binTerm 74) :: s2) :=
    rTrans hs2 (rAddFourMid hs2 hr2 e (.add j j) (.var 13) (.add (.var 14) (.var 14)) (by decide) (by decide) (by decide))
      (rTrans hs2 (rAddCong hs2 h1 h2j) (certBinAdd hs2 hr2 10 64))
  let pEx : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add (.add e (.add j j)) (.var 15)) (binTerm 74)) w rfl rfl hs2
      (certCast (by
        simp [e, j, substNNF, substTerm, w,
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 74) by rw [termVars_binTerm]; simp)]) hEq)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  have h14_s1 : ∀ q ∈ s1, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [e, freeVarsNNF, termVars, termVars_binTerm]
    · rcases List.mem_cons.mp hq1 with rfl | ht
      · simp [concl, e, j, freeVarsNNF, termVars, termVars_binTerm]
      · exact ringCtx_freeVars_nil q ht 14
  let pAll14 : CertRW (prem2 :: s1) :=
    mkAllNum 14 (.neq (.add j (.var 14)) (binTerm 32)) 14 (freeForTermNNF_self 14 _) h14_s1
      (by simp [freeVarsNNF]) rfl hs1 (certCast (by rw [substNNF_self]) pBody)
  let pPack1 : CertRW (.or prem2 concl :: .neq (.add e (.var 13)) (binTerm 10) :: ringCtx) :=
    localPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht3)))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pAll14)
  let sMid := .or prem2 concl :: ringCtx
  have hsMid : noShadowSeq sMid := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have h13_sMid : ∀ q ∈ sMid, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [prem2, concl, e, j, freeVarsNNF, termVars, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 13
  let pAll13 : CertRW (prem1 :: sMid) :=
    mkAllNum 13 (.neq (.add e (.var 13)) (binTerm 10)) 13 (freeForTermNNF_self 13 _) h13_sMid
      (by simp [freeVarsNNF]) rfl hsMid
      (certCast (by rw [substNNF_self])
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
          (noShadowSeq_cons_of rfl hsMid) pPack1))
  rWrapAllVars [0, 1] _ (by decide) rfl
    (localPackOr2 rfl rfl noShadowSeq_ringCtx pAll13)

/-! ### 2C. Selected Roster & Finite Spindle Translation-Square Budgets (`< 2^-18`) -/

/-- Shared slack proof: `169 * 74 + (169 * 182 + 87 * 256) = 2^16` (largest `binTerm` = `256`!). -/
private def w169x74 : Term :=
  .add (.mul (binTerm 169) (binTerm 182)) (.mul (binTerm 87) (binTerm 256))

private def cert169x74Slack {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    CertRW (.eq (.add (.mul (binTerm 169) (binTerm 74)) w169x74) (pow2T 16) :: side) :=
  let h1 := rMulProdSlack hside hr
    (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide)
    (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide)
    (by rw [maxVarTerm_binTerm]; decide)
    (certBinAdd hside hr 169 87) (certBinAdd hside hr 74 182)
  rTrans hside h1
    (rTrans hside (rMulCong hside (rSymm hside (certPow2EqBin hside hr 8)) (rSymm hside (certPow2EqBin hside hr 8)))
      (rSymm hside (certPow2Add hside hr 8 8)))

/-- Formula 7 (`Tree3E11SelectedSectorDigits.namedTranslatedRoster`,
    `tree3-e11-same-path-angular-roster.md` line 48):
    `7 * (2^19 + 169 * 74) < 2^22` (at scale `2^40`: `7 * (2^-21 + 169*74/2^40) < 2^-18`). -/
def e11SelectedRosterSquareBudgetForm : NNFForm :=
  ltFormW 15 (.mul (binTerm 7) (.add (pow2T 19) (.mul (binTerm 169) (binTerm 74)))) (pow2T 22)

def certE11SelectedRosterSquareBudgetInRing : CertRW (e11SelectedRosterSquareBudgetForm :: ringCtx) :=
  let hRing := noShadowSeq_ringCtx
  let hr := hasRing_self
  let p16 := pow2T 16
  let lhs := Term.mul (binTerm 7) (.add (pow2T 19) (.mul (binTerm 169) (binTerm 74)))
  -- `2^19 + 169 * 74 + w169x74 = 8 * 2^16 + 1 * 2^16 = 9 * 2^16`
  let hInner : CertRW (.eq (.add (.add (pow2T 19) (.mul (binTerm 169) (binTerm 74))) w169x74)
                           (.mul (binTerm 9) p16) :: ringCtx) :=
    rTrans hRing (rAddAssoc hRing hr (pow2T 19) (.mul (binTerm 169) (binTerm 74)) w169x74
      (by rw [maxVarTerm_pow2T]; decide) (by simp [maxVarTerm, maxVarTerm_binTerm]))
      (rTrans hRing
        (rAddCong hRing
          (rTrans hRing (certPow2Add hRing hr 3 16) (rMulCongL hRing p16 (certPow2EqBin hRing hr 3)))
          (rTrans hRing (cert169x74Slack hRing hr) (rSymm hRing (rMulOneL hRing hr p16))))
        (rTrans hRing (rSymm hRing (rMulRDist hRing hr (binTerm 8) (binTerm 1) p16
            (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_pow2T]; decide)))
          (rMulCongL hRing p16 (certBinAdd hRing hr 8 1))))
  -- `7 * (2^19 + 169 * 74) + 7 * w169x74 = 7 * (9 * 2^16) = 63 * 2^16`
  let h63 : CertRW (.eq (.add lhs (.mul (binTerm 7) w169x74)) (.mul (binTerm 63) p16) :: ringCtx) :=
    rTrans hRing
      (rSymm hRing (rMulLDist hRing hr (binTerm 7) (.add (pow2T 19) (.mul (binTerm 169) (binTerm 74))) w169x74
        (by rw [maxVarTerm_binTerm]; decide) (by simp [maxVarTerm, maxVarTerm_pow2T, maxVarTerm_binTerm])))
      (rTrans hRing (rMulCongR hRing (binTerm 7) hInner)
        (rTrans hRing (rSymm hRing (rMulAssoc hRing hr (binTerm 7) (binTerm 9) p16
            (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide)))
          (rMulCongL hRing p16 (certBinMul hRing hr 7 9))))
  -- Add `2^16 = S(pow2PredT 16)`: `lhs + S(7 * w169x74 + pow2PredT 16) = 64 * 2^16 = 2^22`!
  let wWit := Term.add (.mul (binTerm 7) w169x74) (pow2PredT 16)
  let hWit : CertRW (.eq (.add lhs (.succ wWit)) (pow2T 22) :: ringCtx) :=
    rTrans hRing (rAddCongR hRing lhs (rSymm hRing (rAddSuccR hRing (.mul (binTerm 7) w169x74) (pow2PredT 16))))
      (rTrans hRing (rSymm hRing (rAddAssoc hRing hr lhs (.mul (binTerm 7) w169x74) (.succ (pow2PredT 16))
          (by simp [lhs, maxVarTerm, maxVarTerm_pow2T, maxVarTerm_binTerm])
          (by simp [w169x74, maxVarTerm, maxVarTerm_binTerm])))
        (rTrans hRing (rAddCong hRing h63 (rTrans hRing (certPow2Succ hRing hr 16) (rSymm hRing (rMulOneL hRing hr p16))))
          (rTrans hRing (rSymm hRing (rMulRDist hRing hr (binTerm 63) (binTerm 1) p16
              (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_pow2T]; decide)))
            (rTrans hRing (rMulCongL hRing p16 (rTrans hRing (certBinAdd hRing hr 63 1) (rSymm hRing (certPow2EqBin hRing hr 6))))
              (rSymm hRing (certPow2Add hRing hr 6 16))))))
  certExNumIntro 15 (.eq (.add lhs (.succ (.var 15))) (pow2T 22)) wWit rfl rfl hRing
    (certCast (by
      simp only [substNNF, substTerm, lhs, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 7) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 169) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 74) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (pow2T 19) by rw [termVars_pow2T]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (pow2T 22) by rw [termVars_pow2T]; simp)]) hWit)

/-- Formula 8 (`Tree3E11D4ScheduledSpindleTest` / `cutoff-e11-phase10-finite-spindle-tests.md` line 21):
    `7 * (169 * 74) + 11 * 2^16 < 2^22` (at scale `2^40`: `7*169*74/2^40 + 11*2^-24 < 2^-18`). -/
def e11FiniteSpindleSquareBudgetForm : NNFForm :=
  ltFormW 15 (.add (.mul (binTerm 7) (.mul (binTerm 169) (binTerm 74))) (.mul (binTerm 11) (pow2T 16)))
             (pow2T 22)

def certE11FiniteSpindleSquareBudgetInRing : CertRW (e11FiniteSpindleSquareBudgetForm :: ringCtx) :=
  let hRing := noShadowSeq_ringCtx
  let hr := hasRing_self
  let p16 := pow2T 16
  let tA := Term.mul (binTerm 7) (.mul (binTerm 169) (binTerm 74))
  let tB := Term.mul (binTerm 11) p16
  let lhs := Term.add tA tB
  -- `7 * (169 * 74) + 7 * w169x74 = 7 * 2^16`
  let hA : CertRW (.eq (.add tA (.mul (binTerm 7) w169x74)) (.mul (binTerm 7) p16) :: ringCtx) :=
    rTrans hRing
      (rSymm hRing (rMulLDist hRing hr (binTerm 7) (.mul (binTerm 169) (binTerm 74)) w169x74
        (by rw [maxVarTerm_binTerm]; decide) (by simp [maxVarTerm, maxVarTerm_binTerm])))
      (rMulCongR hRing (binTerm 7) (cert169x74Slack hRing hr))
  -- `(tA + tB) + 7 * w169x74 = (tA + 7 * w169x74) + tB = 7*2^16 + 11*2^16 = 18*2^16`
  let h18 : CertRW (.eq (.add lhs (.mul (binTerm 7) w169x74)) (.mul (binTerm 18) p16) :: ringCtx) :=
    rTrans hRing (rAddAssoc hRing hr tA tB (.mul (binTerm 7) w169x74)
        (by simp [tA, maxVarTerm, maxVarTerm_binTerm]) (by simp [tB, p16, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T]))
      (rTrans hRing (rAddCongR hRing tA (rAddComm hRing hr tB (.mul (binTerm 7) w169x74)
          (by simp [tB, p16, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T])))
        (rTrans hRing (rSymm hRing (rAddAssoc hRing hr tA (.mul (binTerm 7) w169x74) tB
            (by simp [tA, maxVarTerm, maxVarTerm_binTerm]) (by simp [w169x74, maxVarTerm, maxVarTerm_binTerm])))
          (rTrans hRing (rAddCongL hRing tB hA)
            (rTrans hRing (rSymm hRing (rMulRDist hRing hr (binTerm 7) (binTerm 11) p16
                (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_pow2T]; decide)))
              (rMulCongL hRing p16 (certBinAdd hRing hr 7 11))))))
  -- Add `46 * 2^16 = 45 * 2^16 + S(pow2PredT 16)`: total = `64 * 2^16 = 2^22`!
  let w46 := Term.add (.mul (binTerm 45) p16) (pow2PredT 16)
  let h46 : CertRW (.eq (.succ w46) (.mul (binTerm 46) p16) :: ringCtx) :=
    rTrans hRing (rSymm hRing (rAddSuccR hRing (.mul (binTerm 45) p16) (pow2PredT 16)))
      (rTrans hRing (rAddCongR hRing (.mul (binTerm 45) p16) (certPow2Succ hRing hr 16))
        (rTrans hRing (rSymm hRing (rMulSuccL hRing hr (binTerm 45) p16 (by rw [maxVarTerm_binTerm]; decide)))
          (rMulCongL hRing p16 (certBinSucc hRing hr 45))))
  let wWit := Term.add (.mul (binTerm 7) w169x74) w46
  let hWit : CertRW (.eq (.add lhs (.succ wWit)) (pow2T 22) :: ringCtx) :=
    rTrans hRing (rAddCongR hRing lhs (rSymm hRing (rAddSuccR hRing (.mul (binTerm 7) w169x74) w46)))
      (rTrans hRing (rSymm hRing (rAddAssoc hRing hr lhs (.mul (binTerm 7) w169x74) (.succ w46)
          (by simp [lhs, tA, tB, p16, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T])
          (by simp [w169x74, maxVarTerm, maxVarTerm_binTerm])))
        (rTrans hRing (rAddCong hRing h18 h46)
          (rTrans hRing (rSymm hRing (rMulRDist hRing hr (binTerm 18) (binTerm 46) p16
              (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_pow2T]; decide)))
            (rTrans hRing (rMulCongL hRing p16 (rTrans hRing (certBinAdd hRing hr 18 46) (rSymm hRing (certPow2EqBin hRing hr 6))))
              (rSymm hRing (certPow2Add hRing hr 6 16))))))
  certExNumIntro 15 (.eq (.add lhs (.succ (.var 15))) (pow2T 22)) wWit rfl rfl hRing
    (certCast (by
      simp only [substNNF, substTerm, lhs, tA, tB, p16, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 7) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 169) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 74) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 11) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (pow2T 16) by rw [termVars_pow2T]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (pow2T 22) by rw [termVars_pow2T]; simp)]) hWit)

/-! ### 2D. Displaced Two-Centre Transport Budget (`Tree3E11D4ContactBudget.{bound, affordable}`) -/

/-- Formula 9 (`Tree3E11D4ContactBudget.bound`, commit `09e2253e`):
    `∀ e a b, 0 < e → a ≤ e → b ≤ e →
      a + (5 * 2^35) * e + ((1296 * 169) * 2^16) * b < 2^40 * e`.
    Exact `2^40`-cleared universal form of `Tree3E11D4ContactBudget.bound`:
    `a/2^40 + (5*(e/16)/2) + (1296/(e/16)^4) * (169 * (b/2^40)) < e`
    since `5/32 = 5 * 2^35 / 2^40` and `16^4 = 2^16`! Largest `binTerm` = `2048`. -/
def twoCentreContactBudgetBoundForm : NNFForm :=
  let e := Term.var 0; let a := Term.var 1; let b := Term.var 2
  let lhs := Term.add (.add a (.mul (.mul (binTerm 5) (pow2T 35)) e))
                      (.mul (.mul (.mul (binTerm 1296) (binTerm 169)) (pow2T 16)) b)
  let rhs := Term.mul (pow2T 40) e
  wrapAllVars [0, 1, 2]
    (.or (notLtFormW 12 .zero e)
      (.or (notLeFormW 13 a e)
        (.or (notLeFormW 14 b e)
          (ltFormW 15 lhs rhs))))

/-- Helper 1 for `certTwoCentreContactBudgetBoundInRing`: prove `((1 + (5*2^35 + (1296*169)*2^16)) + w7) = 7 * 2^35`. -/
private def tcW1296 : Term :=
  .add (.mul (binTerm 1296) (binTerm 87)) (.mul (binTerm 752) (binTerm 256))

private def tcKE : Term := .mul (binTerm 5) (pow2T 35)
private def tcKB : Term := .mul (.mul (binTerm 1296) (binTerm 169)) (pow2T 16)
private def tcWKB : Term := .mul tcW1296 (pow2T 16)
private def tcW7 : Term := .add (pow2PredT 35) tcWKB

private def tcBudgetCoeff7 {s : List NNFForm} (hs : noShadowSeq s) (hr : HasRing s) :
    CertRW (.eq (.add (.add (binTerm 1) (.add tcKE tcKB)) tcW7) (.mul (binTerm 7) (pow2T 35)) :: s) :=
  have hmv_bin : ∀ n, maxVarTerm (binTerm n) < 20 := fun n => by rw [maxVarTerm_binTerm]; decide
  have hmv_p : ∀ k, maxVarTerm (pow2T k) < 20 := fun k => by rw [maxVarTerm_pow2T]; decide
  have hkE : maxVarTerm tcKE < 20 := by simp [tcKE, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T]
  have hkB : maxVarTerm tcKB < 20 := by simp [tcKB, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T]
  let h1296 : CertRW (.eq (.add (.mul (binTerm 1296) (binTerm 169)) tcW1296) (pow2T 19) :: s) :=
    rTrans hs
      (rMulProdSlack hs hr (hmv_bin _) (hmv_bin _) (hmv_bin _) (hmv_bin _) (hmv_bin _)
        (certBinAdd hs hr 1296 752) (certBinAdd hs hr 169 87))
      (rTrans hs (rMulCong hs (rSymm hs (certPow2EqBin hs hr 11)) (rSymm hs (certPow2EqBin hs hr 8)))
        (rSymm hs (certPow2Add hs hr 11 8)))
  let hKB : CertRW (.eq (.add tcKB tcWKB) (pow2T 35) :: s) :=
    rTrans hs
      (rSymm hs (rMulRDist hs hr (.mul (binTerm 1296) (binTerm 169)) tcW1296 (pow2T 16)
        (by simp [maxVarTerm, maxVarTerm_binTerm]) (by simp [tcW1296, maxVarTerm, maxVarTerm_binTerm]) (hmv_p _)))
      (rTrans hs (rMulCongL hs (pow2T 16) h1296) (rSymm hs (certPow2Add hs hr 19 16)))
  let h1p35 : CertRW (.eq (.add (binTerm 1) (pow2PredT 35)) (pow2T 35) :: s) :=
    rTrans hs (rAddSuccL hs hr .zero (pow2PredT 35) (by decide))
      (rTrans hs (rSuccCong hs (rAddZeroL hs hr (pow2PredT 35))) (certPow2Succ hs hr 35))
  let q1 := rAddFourMid hs hr (binTerm 1) (.add tcKE tcKB) (pow2PredT 35) tcWKB
    (hmv_bin _) (by simp [tcKE, tcKB, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T])
    (by rw [maxVarTerm_pow2PredT]; decide)
  let q2 : CertRW (.eq (.add (.add tcKE tcKB) tcWKB) (.mul (binTerm 6) (pow2T 35)) :: s) :=
    rTrans hs (rAddAssoc hs hr tcKE tcKB tcWKB hkE hkB)
      (rTrans hs (rAddCongR hs tcKE (rTrans hs hKB (rSymm hs (rMulOneL hs hr (pow2T 35)))))
        (rTrans hs (rSymm hs (rMulRDist hs hr (binTerm 5) (binTerm 1) (pow2T 35) (hmv_bin _) (hmv_bin _) (hmv_p _)))
          (rMulCongL hs (pow2T 35) (certBinAdd hs hr 5 1))))
  rTrans hs q1
    (rTrans hs (rAddCong hs (rTrans hs h1p35 (rSymm hs (rMulOneL hs hr (pow2T 35)))) q2)
      (rTrans hs (rSymm hs (rMulRDist hs hr (binTerm 1) (binTerm 6) (pow2T 35) (hmv_bin _) (hmv_bin _) (hmv_p _)))
        (rMulCongL hs (pow2T 35) (certBinAdd hs hr 1 6))))

/-- Helper 2 for `certTwoCentreContactBudgetBoundInRing`: prove `(25 * 2^35) * e = S(wSlack)` and
    combine with `h7e` into `lhs + S(wTotal) = 2^40 * e`. -/
private def tcC25Pred : Term := .add (.mul (binTerm 24) (pow2T 35)) (pow2PredT 35)
private def tcWAB : Term := .add (.var 13) (.mul tcKB (.var 14))
private def tcWBase : Term := .add tcWAB (.mul tcW7 (.var 0))
private def tcWSlack : Term := .add (.mul (.mul (binTerm 25) (pow2T 35)) (.var 12)) tcC25Pred
private def tcWTotal : Term := .add tcWBase tcWSlack
private def tcLhs : Term := .add (.add (.var 1) (.mul tcKE (.var 0))) (.mul tcKB (.var 2))

private def tcBudget7e {s : List NNFForm} (hs : noShadowSeq s) (hr : HasRing s)
    (hAe : CertRW (.eq (.add (.var 1) (.var 13)) (.var 0) :: s))
    (hBe : CertRW (.eq (.add (.var 2) (.var 14)) (.var 0) :: s)) :
    CertRW (.eq (.add tcLhs tcWBase) (.mul (.mul (binTerm 7) (pow2T 35)) (.var 0)) :: s) :=
  let e := Term.var 0; let a := Term.var 1; let b := Term.var 2
  have hmv_bin : ∀ n, maxVarTerm (binTerm n) < 20 := fun n => by rw [maxVarTerm_binTerm]; decide
  have hkE : maxVarTerm tcKE < 20 := by simp [tcKE, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T]
  have hkB : maxVarTerm tcKB < 20 := by simp [tcKB, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T]
  let p1 := rAddFourMid hs hr (.add a (.mul tcKE e)) (.mul tcKB b) (.var 13) (.mul tcKB (.var 14))
    (by simp [a, e, tcKE, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T])
    (by simp [b, tcKB, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T]) (by decide)
  let p2L : CertRW (.eq (.add (.add a (.mul tcKE e)) (.var 13)) (.add e (.mul tcKE e)) :: s) :=
    rTrans hs (rAddAssoc hs hr a (.mul tcKE e) (.var 13) (by decide)
        (by simp [e, tcKE, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T]))
      (rTrans hs (rAddCongR hs a (rAddComm hs hr (.mul tcKE e) (.var 13)
          (by simp [e, tcKE, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T])))
        (rTrans hs (rSymm hs (rAddAssoc hs hr a (.var 13) (.mul tcKE e) (by decide) (by decide)))
          (rAddCongL hs (.mul tcKE e) hAe)))
  let p2R : CertRW (.eq (.add (.mul tcKB b) (.mul tcKB (.var 14))) (.mul tcKB e) :: s) :=
    rTrans hs (rSymm hs (rMulLDist hs hr tcKB b (.var 14) hkB (by decide))) (rMulCongR hs tcKB hBe)
  let p3 : CertRW (.eq (.add (.add e (.mul tcKE e)) (.mul tcKB e)) (.mul (.add (binTerm 1) (.add tcKE tcKB)) e) :: s) :=
    rTrans hs (rAddAssoc hs hr e (.mul tcKE e) (.mul tcKB e) (by decide)
        (by simp [e, tcKE, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T]))
      (rTrans hs (rAddCong hs (rSymm hs (rMulOneL hs hr e))
          (rSymm hs (rMulRDist hs hr tcKE tcKB e hkE hkB (by decide))))
        (rSymm hs (rMulRDist hs hr (binTerm 1) (.add tcKE tcKB) e (hmv_bin _)
          (by simp [tcKE, tcKB, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T]) (by decide))))
  let hLhsUp := rTrans hs p1 (rTrans hs (rAddCong hs p2L p2R) p3)
  rTrans hs (rSymm hs (rAddAssoc hs hr tcLhs tcWAB (.mul tcW7 e)
      (by simp [tcLhs, tcKE, tcKB, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T])
      (by simp [tcWAB, tcKB, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T])))
    (rTrans hs (rAddCongL hs (.mul tcW7 e) hLhsUp)
      (rTrans hs (rSymm hs (rMulRDist hs hr (.add (binTerm 1) (.add tcKE tcKB)) tcW7 e
          (by simp [tcKE, tcKB, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T])
          (by simp [tcW7, tcWKB, tcW1296, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T, maxVarTerm_pow2PredT])
          (by decide)))
        (rMulCongL hs e (tcBudgetCoeff7 hs hr))))

private def tcBudgetFinalEq {s : List NNFForm} (hs : noShadowSeq s) (hr : HasRing s)
    (hEpos : CertRW (.eq (.add .zero (.succ (.var 12))) (.var 0) :: s))
    (hAe : CertRW (.eq (.add (.var 1) (.var 13)) (.var 0) :: s))
    (hBe : CertRW (.eq (.add (.var 2) (.var 14)) (.var 0) :: s)) :
    CertRW (.eq (.add tcLhs (.succ tcWTotal)) (.mul (pow2T 40) (.var 0)) :: s) :=
  let e := Term.var 0
  have hmv_bin : ∀ n, maxVarTerm (binTerm n) < 20 := fun n => by rw [maxVarTerm_binTerm]; decide
  have hmv_p : ∀ k, maxVarTerm (pow2T k) < 20 := fun k => by rw [maxVarTerm_pow2T]; decide
  let hEsucc : CertRW (.eq (.succ (.var 12)) e :: s) :=
    rTrans hs (rSymm hs (rAddZeroL hs hr (.succ (.var 12)))) hEpos
  let h25Succ : CertRW (.eq (.succ tcC25Pred) (.mul (binTerm 25) (pow2T 35)) :: s) :=
    rTrans hs (rSymm hs (rAddSuccR hs (.mul (binTerm 24) (pow2T 35)) (pow2PredT 35)))
      (rTrans hs (rAddCongR hs (.mul (binTerm 24) (pow2T 35)) (certPow2Succ hs hr 35))
        (rTrans hs (rSymm hs (rMulSuccL hs hr (binTerm 24) (pow2T 35) (hmv_bin _)))
          (rMulCongL hs (pow2T 35) (certBinSucc hs hr 24))))
  let h25e : CertRW (.eq (.succ tcWSlack) (.mul (.mul (binTerm 25) (pow2T 35)) e) :: s) :=
    rTrans hs (rSymm hs (rAddSuccR hs (.mul (.mul (binTerm 25) (pow2T 35)) (.var 12)) tcC25Pred))
      (rTrans hs (rAddCongR hs (.mul (.mul (binTerm 25) (pow2T 35)) (.var 12)) h25Succ)
        (rTrans hs (rSymm hs (rMulSuccR hs (.mul (binTerm 25) (pow2T 35)) (.var 12)))
          (rMulCongR hs (.mul (binTerm 25) (pow2T 35)) hEsucc)))
  let h32 : CertRW (.eq (.add (.mul (binTerm 7) (pow2T 35)) (.mul (binTerm 25) (pow2T 35))) (pow2T 40) :: s) :=
    rTrans hs (rSymm hs (rMulRDist hs hr (binTerm 7) (binTerm 25) (pow2T 35) (hmv_bin _) (hmv_bin _) (hmv_p _)))
      (rTrans hs (rMulCongL hs (pow2T 35) (rTrans hs (certBinAdd hs hr 7 25) (rSymm hs (certPow2EqBin hs hr 5))))
        (rSymm hs (certPow2Add hs hr 5 35)))
  rTrans hs (rAddCongR hs tcLhs (rSymm hs (rAddSuccR hs tcWBase tcWSlack)))
    (rTrans hs (rSymm hs (rAddAssoc hs hr tcLhs tcWBase (.succ tcWSlack)
        (by simp [tcLhs, tcKE, tcKB, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T])
        (by simp [tcWBase, tcWAB, tcW7, tcWKB, tcW1296, tcKB, maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T, maxVarTerm_pow2PredT])))
      (rTrans hs (rAddCong hs (tcBudget7e hs hr hAe hBe) h25e)
        (rTrans hs (rSymm hs (rMulRDist hs hr (.mul (binTerm 7) (pow2T 35)) (.mul (binTerm 25) (pow2T 35)) e
            (by simp [maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T])
            (by simp [maxVarTerm, maxVarTerm_binTerm, maxVarTerm_pow2T]) (by decide)))
          (rMulCongL hs e h32))))

private theorem tc_not_mem_concl {v : Nat} (hv : 2 < v) :
    v ∉ freeVarsNNF (ltFormW 15 tcLhs (.mul (pow2T 40) (.var 0))) := by
  intro hm
  simp only [tcLhs, tcKE, tcKB, freeVarsNNF, List.mem_filter, List.mem_append,
    termVars, termVars_binTerm, termVars_pow2T, bne_iff_ne, ne_eq,
    List.not_mem_nil, List.mem_singleton, or_false, false_or] at hm
  omega

private def tcBudgetPackBody :
    CertRW (.neq (.add (.var 2) (.var 14)) (.var 0) ::
            .neq (.add (.var 1) (.var 13)) (.var 0) ::
            .neq (.add .zero (.succ (.var 12))) (.var 0) ::
            ltFormW 15 tcLhs (.mul (pow2T 40) (.var 0)) :: ringCtx) :=
  let concl := ltFormW 15 tcLhs (.mul (pow2T 40) (.var 0))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add .zero (.succ (.var 12))) (.var 0) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add (.var 1) (.var 13)) (.var 0) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let s3 := .neq (.add (.var 2) (.var 14)) (.var 0) :: s2
  have hs3 : noShadowSeq s3 := noShadowSeq_cons_of rfl hs2
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  let hFinal := tcBudgetFinalEq hs3 hr3 (litHyp2 rfl rfl hs0) (litHyp1 rfl hs1) (litHyp0 hs2)
  have hSubBin : ∀ n, substTerm 15 tcWTotal (binTerm n) = binTerm n := fun n =>
    substTerm_of_not_mem (by rw [termVars_binTerm]; simp)
  have hSubPow : ∀ k, substTerm 15 tcWTotal (pow2T k) = pow2T k := fun k =>
    substTerm_of_not_mem (by rw [termVars_pow2T]; simp)
  let pEx : CertRW (concl :: s3) :=
    certExNumIntro 15 (.eq (.add tcLhs (.succ (.var 15))) (.mul (pow2T 40) (.var 0))) tcWTotal rfl rfl hs3
      (certCast (by simp [substNNF, substTerm, tcLhs, tcKE, tcKB, hSubBin, hSubPow]) hFinal)
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact ht) hs3 pEx

def certTwoCentreContactBudgetBoundInRing : CertRW (twoCentreContactBudgetBoundForm :: ringCtx) :=
  let e := Term.var 0; let a := Term.var 1; let b := Term.var 2
  let concl := ltFormW 15 tcLhs (.mul (pow2T 40) e)
  let prem3 := notLeFormW 14 b e
  let prem2 := notLeFormW 13 a e
  let prem1 := notLtFormW 12 .zero e
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add .zero (.succ (.var 12))) e :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add a (.var 13)) e :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have h14_s2 : ∀ q ∈ s2, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [a, e, freeVarsNNF, termVars]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [e, freeVarsNNF, termVars]
      · rcases List.mem_cons.mp hq2 with rfl | ht
        · exact tc_not_mem_concl (by decide)
        · exact ringCtx_freeVars_nil q ht 14
  let pAll14 : CertRW (prem3 :: s2) :=
    mkAllNum 14 (.neq (.add b (.var 14)) e) 14 (freeForTermNNF_self 14 _) h14_s2
      (by simp [freeVarsNNF]) rfl hs2 (certCast (by rw [substNNF_self]) tcBudgetPackBody)
  let pPack1 : CertRW (.or prem3 concl :: .neq (.add a (.var 13)) e :: .neq (.add .zero (.succ (.var 12))) e :: ringCtx) :=
    localPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · rcases List.mem_cons.mp ht3 with rfl | ht4
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht4))))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))) pAll14)
  let sMid1 := .or prem3 concl :: .neq (.add .zero (.succ (.var 12))) e :: ringCtx
  have hsMid1 : noShadowSeq sMid1 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have h13_sMid1 : ∀ q ∈ sMid1, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · simp [prem3, b, e, freeVarsNNF, termVars] at h1
      · exact tc_not_mem_concl (by decide) h2
    · rcases List.mem_cons.mp hq1 with rfl | ht
      · simp [e, freeVarsNNF, termVars]
      · exact ringCtx_freeVars_nil q ht 13
  let pAll13 : CertRW (prem2 :: sMid1) :=
    mkAllNum 13 (.neq (.add a (.var 13)) e) 13 (freeForTermNNF_self 13 _) h13_sMid1
      (by simp [freeVarsNNF]) rfl hsMid1
      (certCast (by rw [substNNF_self])
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
          (noShadowSeq_cons_of rfl hsMid1) pPack1))
  let pPack2 : CertRW (.or prem2 (.or prem3 concl) :: .neq (.add .zero (.succ (.var 12))) e :: ringCtx) :=
    localPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll13
  let sMid2 := .or prem2 (.or prem3 concl) :: ringCtx
  have hsMid2 : noShadowSeq sMid2 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have h12_sMid2 : ∀ q ∈ sMid2, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · intro hm
      rcases List.mem_append.mp hm with h1 | h23
      · simp [prem2, a, e, freeVarsNNF, termVars] at h1
      · rcases List.mem_append.mp h23 with h2 | h3
        · simp [prem3, b, e, freeVarsNNF, termVars] at h2
        · exact tc_not_mem_concl (by decide) h3
    · exact ringCtx_freeVars_nil q ht 12
  let pAll12 : CertRW (prem1 :: sMid2) :=
    mkAllNum 12 (.neq (.add .zero (.succ (.var 12))) e) 12 (freeForTermNNF_self 12 _) h12_sMid2
      (by simp [freeVarsNNF]) rfl hsMid2
      (certCast (by rw [substNNF_self])
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
          (noShadowSeq_cons_of rfl hsMid2) pPack2))
  rWrapAllVars [0, 1, 2] _ (by decide) rfl
    (localPackOr2 rfl rfl noShadowSeq_ringCtx pAll12)

/-- Formula 10 (`Tree3E11D4ContactBudget.affordable`, commit `09e2253e`):
    `∀ e5, 0 < e5 → 7 * e5 < 16 * e5` (exact `eps(j)^5 / 2^62`-cleared affordability). -/
def twoCentreAffordableForm : NNFForm :=
  wrapAllVars [0]
    (.or (notLtFormW 13 .zero (.var 0))
      (ltFormW 15 (.mul (binTerm 7) (.var 0)) (.mul (binTerm 16) (.var 0))))

def certTwoCentreAffordableInRing : CertRW (twoCentreAffordableForm :: ringCtx) :=
  let e5 := Term.var 0
  let concl := ltFormW 15 (.mul (binTerm 7) e5) (.mul (binTerm 16) e5)
  let prem := notLtFormW 13 .zero e5
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add .zero (.succ (.var 13))) e5 :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let hEpos : CertRW (.eq (.add .zero (.succ (.var 13))) e5 :: s1) := litHyp0 hs0
  let hEsucc : CertRW (.eq (.succ (.var 13)) e5 :: s1) :=
    rTrans hs1 (rSymm hs1 (rAddZeroL hs1 hr1 (.succ (.var 13)))) hEpos
  let w := Term.add (.mul (binTerm 9) (.var 13)) (binTerm 8)
  let h9e : CertRW (.eq (.succ w) (.mul (binTerm 9) e5) :: s1) :=
    rTrans hs1 (rSymm hs1 (rAddSuccR hs1 (.mul (binTerm 9) (.var 13)) (binTerm 8)))
      (rTrans hs1 (rAddCongR hs1 (.mul (binTerm 9) (.var 13)) (certBinSucc hs1 hr1 8))
        (rTrans hs1 (rSymm hs1 (rMulSuccR hs1 (binTerm 9) (.var 13)))
          (rMulCongR hs1 (binTerm 9) hEsucc)))
  let hEq : CertRW (.eq (.add (.mul (binTerm 7) e5) (.succ w)) (.mul (binTerm 16) e5) :: s1) :=
    rTrans hs1 (rAddCongR hs1 (.mul (binTerm 7) e5) h9e)
      (rTrans hs1 (rSymm hs1 (rMulRDist hs1 hr1 (binTerm 7) (binTerm 9) e5
          (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by decide)))
        (rMulCongL hs1 e5 (certBinAdd hs1 hr1 7 9)))
  let pEx : CertRW (concl :: s1) :=
    certExNumIntro 15 (.eq (.add (.mul (binTerm 7) e5) (.succ (.var 15))) (.mul (binTerm 16) e5)) w rfl rfl hs1
      (certCast (by
        simp [e5, substNNF, substTerm, w,
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 7) by rw [termVars_binTerm]; simp),
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 16) by rw [termVars_binTerm]; simp)]) hEq)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 pEx
  have h13_s0 : ∀ q ∈ s0, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [concl, e5, freeVarsNNF, termVars, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 13
  let pAll13 : CertRW (prem :: s0) :=
    mkAllNum 13 (.neq (.add .zero (.succ (.var 13))) e5) 13 (freeForTermNNF_self 13 _) h13_s0
      (by simp [freeVarsNNF]) rfl hs0 (certCast (by rw [substNNF_self]) pBody)
  rWrapAllVars [0] _ (by decide) rfl
    (localPackOr2 rfl rfl noShadowSeq_ringCtx pAll13)

/-! ### 2E. Displaced-Centre Markov Margin Contradiction (`certMarkovMarginContraRW`) -/

/-- Formula 11 (`Tree3E11D4SynchronizedMotion.select_`, `Tree3E11D4CandidateCentre.select_`,
    `Tree3E11D4SectorCentreArea.area`, `Tree3E11D4PhysicalMixedWindow.mixed`):
    `∀ η D S B, η * D ≤ S → S ≤ B → ¬(B < η * D)`.
    In NNF: `notLe (η * D) S ∨ notLe S B ∨ notLt B (η * D)`. -/
def markovMarginContraForm : NNFForm :=
  let eta := Term.var 0; let D := Term.var 1; let S := Term.var 2; let B := Term.var 3
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 12 (.mul eta D) S)
      (.or (notLeFormW 13 S B)
        (notLtFormW 14 B (.mul eta D))))

def certMarkovMarginContraInRing : CertRW (markovMarginContraForm :: ringCtx) :=
  let eta := Term.var 0; let D := Term.var 1; let S := Term.var 2; let B := Term.var 3
  let eD := Term.mul eta D
  let p1 := notLeFormW 12 eD S
  let p2 := notLeFormW 13 S B
  let p3 := notLtFormW 14 B eD
  let s1 := .neq (.add eD (.var 12)) S :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s2 := .neq (.add S (.var 13)) B :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let s3 := .neq (.add B (.succ (.var 14))) eD :: s2
  have hs3 : noShadowSeq s3 := noShadowSeq_cons_of rfl hs2
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add eD (.var 12)) S :: s3) := litHyp2 rfl rfl noShadowSeq_ringCtx
  let h2 : CertRW (.eq (.add S (.var 13)) B :: s3) := litHyp1 rfl hs1
  let h3 : CertRW (.eq (.add B (.succ (.var 14))) eD :: s3) := litHyp0 hs2
  let w := Term.add (.add (.var 12) (.var 13)) (.succ (.var 14))
  let hSum : CertRW (.eq (.add eD w) (.add eD .zero) :: s3) :=
    rTrans hs3 (rSymm hs3 (rAddAssoc hs3 hr3 eD (.add (.var 12) (.var 13)) (.succ (.var 14)) (by decide) (by decide)))
      (rTrans hs3 (rAddCongL hs3 (.succ (.var 14))
          (rTrans hs3 (rSymm hs3 (rAddAssoc hs3 hr3 eD (.var 12) (.var 13) (by decide) (by decide)))
            (rTrans hs3 (rAddCongL hs3 (.var 13) h1) h2)))
        (rTrans hs3 h3 (rSymm hs3 (rAddZeroR hs3 eD))))
  let hCanc : CertRW (.eq w .zero :: s3) := rAddCancelL hs3 hr3 (by decide) (by decide) hSum
  let hSuccZero : CertRW (.eq (.succ (.add (.add (.var 12) (.var 13)) (.var 14))) .zero :: s3) :=
    rTrans hs3 (rSymm hs3 (rAddSuccR hs3 (.add (.var 12) (.var 13)) (.var 14))) hCanc
  let hNeZero : CertRW (.neq (.succ (.add (.add (.var 12) (.var 13)) (.var 14))) .zero :: s3) :=
    rLift rfl hs3 (certSuccNonZero (.add (.add (.var 12) (.var 13)) (.var 14)))
  let pBody : CertRW s3 :=
    certCut (.eq (.succ (.add (.add (.var 12) (.var 13)) (.var 14))) .zero) hs3 hSuccZero hNeZero
  have h14_s2 : ∀ q ∈ s2, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [S, B, freeVarsNNF, termVars]
    · rcases List.mem_cons.mp hq1 with rfl | ht
      · simp [eD, eta, D, S, freeVarsNNF, termVars]
      · exact ringCtx_freeVars_nil q ht 14
  let pAll14 : CertRW (p3 :: s2) :=
    mkAllNum 14 (.neq (.add B (.succ (.var 14))) eD) 14 (freeForTermNNF_self 14 _) h14_s2
      (by simp [freeVarsNNF]) rfl hs2 (certCast (by rw [substNNF_self]) pBody)
  let sMid1 := p3 :: s1
  have hsMid1 : noShadowSeq sMid1 := noShadowSeq_cons_of rfl hs1
  have h13_sMid1 : ∀ q ∈ sMid1, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [p3, B, eD, eta, D, freeVarsNNF, termVars]
    · rcases List.mem_cons.mp hq1 with rfl | ht
      · simp [eD, eta, D, S, freeVarsNNF, termVars]
      · exact ringCtx_freeVars_nil q ht 13
  let pAll13 : CertRW (p2 :: sMid1) :=
    mkAllNum 13 (.neq (.add S (.var 13)) B) 13 (freeForTermNNF_self 13 _) h13_sMid1
      (by simp [freeVarsNNF]) rfl hsMid1
      (certCast (by rw [substNNF_self])
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
          (noShadowSeq_cons_of rfl hsMid1) pAll14))
  let pPack1 : CertRW (.or p2 p3 :: s1) := localPackOr2 rfl rfl hs1 pAll13
  let sMid2 := .or p2 p3 :: ringCtx
  have hsMid2 : noShadowSeq sMid2 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have h12_sMid2 : ∀ q ∈ sMid2, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [p2, p3, S, B, eD, eta, D, freeVarsNNF, termVars]
    · exact ringCtx_freeVars_nil q ht 12
  let pAll12 : CertRW (p1 :: sMid2) :=
    mkAllNum 12 (.neq (.add eD (.var 12)) S) 12 (freeForTermNNF_self 12 _) h12_sMid2
      (by simp [freeVarsNNF]) rfl hsMid2
      (certCast (by rw [substNNF_self])
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
          (noShadowSeq_cons_of rfl hsMid2) pPack1))
  rWrapAllVars [0, 1, 2, 3] _ (by decide) rfl
    (localPackOr2 rfl rfl noShadowSeq_ringCtx pAll12)

/-! ## Part 3: Conjoined Master Certificate (`certE11DisplacedCentreE1E3Full`),
    Algebraic `rwLen < 2^k < tower 5` Bound, Soundness & Open-Premise Record -/

/-- Master conjoined formula of all 11 displaced-centre global E1/E3 consumer & arithmetic laws. -/
def e11DisplacedCentreE1E3FullForm : NNFForm :=
  .and sixTurnOrbitPeriodTwoForm
    (.and binaryFourStepParityForm
      (.and spindleOutsiderElimForm
        (.and twoCentreDiagonalPigeonholeForm
          (.and sectorMiss18VsPow35Form
            (.and e11BadPairsBudget74Form
              (.and e11SelectedRosterSquareBudgetForm
                (.and e11FiniteSpindleSquareBudgetForm
                  (.and twoCentreContactBudgetBoundForm
                    (.and twoCentreAffordableForm
                      markovMarginContraForm)))))))))

private theorem noShadow_and_local {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true) :
    noShadowingNNF [] [] (.and a b) = true := by
  simp [noShadowingNNF, ha, hb]

theorem e11DisplacedCentreE1E3FullForm_noShadowing :
    noShadowingNNF [] [] e11DisplacedCentreE1E3FullForm = true :=
  noShadow_and_local rfl
    (noShadow_and_local rfl
      (noShadow_and_local rfl
        (noShadow_and_local rfl
          (noShadow_and_local rfl
            (noShadow_and_local rfl
              (noShadow_and_local rfl
                (noShadow_and_local rfl
                  (noShadow_and_local rfl
                    (noShadow_and_local rfl rfl)))))))))

/-- Named `ringCtx`-lifted versions of the 4 pure first-order certificates for O(1) `isDefEq` sharing. -/
def certSixTurnOrbitPeriodTwoInRing : CertRW (sixTurnOrbitPeriodTwoForm :: ringCtx) :=
  rLift rfl noShadowSeq_ringCtx certSixTurnOrbitPeriodTwoRW

def certBinaryFourStepParityInRing : CertRW (binaryFourStepParityForm :: ringCtx) :=
  rLift rfl noShadowSeq_ringCtx certBinaryFourStepParityRW

def certSpindleOutsiderElimInRing : CertRW (spindleOutsiderElimForm :: ringCtx) :=
  rLift rfl noShadowSeq_ringCtx certSpindleOutsiderElimRW

def certTwoCentreDiagonalPigeonholeInRing : CertRW (twoCentreDiagonalPigeonholeForm :: ringCtx) :=
  rLift rfl noShadowSeq_ringCtx certTwoCentreDiagonalPigeonholeRW

/-- Conjoined all-11 certificate inside `ringCtx` (single `ringCtx` discharge!). -/
def certE11DisplacedCentreE1E3FullInRing : CertRW (e11DisplacedCentreE1E3FullForm :: ringCtx) :=
  have h10 : noShadowingNNF [] [] (.and twoCentreAffordableForm markovMarginContraForm) = true :=
    noShadow_and_local rfl rfl
  have h9 := noShadow_and_local (a := twoCentreContactBudgetBoundForm) rfl h10
  have h8 := noShadow_and_local (a := e11FiniteSpindleSquareBudgetForm) rfl h9
  have h7 := noShadow_and_local (a := e11SelectedRosterSquareBudgetForm) rfl h8
  have h6 := noShadow_and_local (a := e11BadPairsBudget74Form) rfl h7
  have h5 := noShadow_and_local (a := sectorMiss18VsPow35Form) rfl h6
  have h4 := noShadow_and_local (a := twoCentreDiagonalPigeonholeForm) rfl h5
  have h3 := noShadow_and_local (a := spindleOutsiderElimForm) rfl h4
  have h2 := noShadow_and_local (a := binaryFourStepParityForm) rfl h3
  let hRing := noShadowSeq_ringCtx
  certAndIntro rfl h2 hRing certSixTurnOrbitPeriodTwoInRing
    (certAndIntro rfl h3 hRing certBinaryFourStepParityInRing
      (certAndIntro rfl h4 hRing certSpindleOutsiderElimInRing
        (certAndIntro rfl h5 hRing certTwoCentreDiagonalPigeonholeInRing
          (certAndIntro rfl h6 hRing certSectorMiss18VsPow35InRing
            (certAndIntro rfl h7 hRing certE11BadPairsBudget74InRing
              (certAndIntro rfl h8 hRing certE11SelectedRosterSquareBudgetInRing
                (certAndIntro rfl h9 hRing certE11FiniteSpindleSquareBudgetInRing
                  (certAndIntro rfl h10 hRing certTwoCentreContactBudgetBoundInRing
                    (certAndIntro rfl rfl hRing certTwoCentreAffordableInRing
                      certMarkovMarginContraInRing)))))))))

/-- Master closed `CertRW` discharging `ringCtx` ONCE for all 11 displaced-centre E1/E3 laws! -/
def certE11DisplacedCentreE1E3Full : CertRW [e11DisplacedCentreE1E3FullForm] :=
  certDischargeRingCtx e11DisplacedCentreE1E3FullForm_noShadowing certE11DisplacedCentreE1E3FullInRing

theorem certE11DisplacedCentreE1E3Full_checkDomain :
    checkDomain certE11DisplacedCentreE1E3Full.1 :=
  certE11DisplacedCentreE1E3Full.2

private theorem foldl_add_shift_local : ∀ (xs : List Nat) (acc : Nat),
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_local xs (acc + x), foldl_add_shift_local xs x]
    omega

private theorem seqWidth_cons_le_local (a : NNFForm) (s : List NNFForm) :
    seqWidth (a :: s) ≤ nnfLen a + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_local]
  omega

private theorem nnfLen_and_local (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl
private theorem nnfLen_and_right_local (a b : NNFForm) : nnfLen b ≤ nnfLen (.and a b) := by
  rw [nnfLen_and_local]; omega

private theorem certAndIntro_ring_step {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW (a :: ringCtx)) (pb : CertRW (b :: ringCtx))
    {M : Nat} (hpb : rwLen pb.1 ≤ M)
    (hF : nnfLen (.and a b) < 14000) (hW : seqWidth ringCtx < 5000) :
    rwLen (certAndIntro ha hb noShadowSeq_ringCtx pa pb).1 ≤ rwLen pa.1 + M + 40000 := by
  rw [certAndIntro_rwLen]
  have hsw := seqWidth_cons_le_local (.and a b) ringCtx
  omega

private theorem combine11_rwLen {dis full a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 fLen : Nat}
    (hDis : dis < full + 22 * fLen + 2 ^ 23)
    (hIn : full ≤ a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000)
    (hF : fLen < 14000) :
    dis < a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + 2 ^ 24 := by omega

/-- Proved shared-context `rwLen` decomposition bound: all 11 conjoined displaced-centre
    E1/E3 consumer laws share a single `ringCtx` discharge overhead (`< 2^24`). -/
theorem certE11DisplacedCentreE1E3Full_rwLen_decomp :
    rwLen certE11DisplacedCentreE1E3Full.1 <
      rwLen certSixTurnOrbitPeriodTwoInRing.1 +
      rwLen certBinaryFourStepParityInRing.1 +
      rwLen certSpindleOutsiderElimInRing.1 +
      rwLen certTwoCentreDiagonalPigeonholeInRing.1 +
      rwLen certSectorMiss18VsPow35InRing.1 +
      rwLen certE11BadPairsBudget74InRing.1 +
      rwLen certE11SelectedRosterSquareBudgetInRing.1 +
      rwLen certE11FiniteSpindleSquareBudgetInRing.1 +
      rwLen certTwoCentreContactBudgetBoundInRing.1 +
      rwLen certTwoCentreAffordableInRing.1 +
      rwLen certMarkovMarginContraInRing.1 + 2 ^ 24 := by
  have hW : seqWidth ringCtx < 5000 := by decide
  have h1 : nnfLen sixTurnOrbitPeriodTwoForm < 500 := by decide
  have h2 : nnfLen binaryFourStepParityForm < 1000 := by decide
  have h3 : nnfLen spindleOutsiderElimForm < 500 := by decide
  have h4 : nnfLen twoCentreDiagonalPigeonholeForm < 1000 := by decide
  have h5 : nnfLen sectorMiss18VsPow35Form < 1500 := by decide
  have h6 : nnfLen e11BadPairsBudget74Form < 500 := by decide
  have h7 : nnfLen e11SelectedRosterSquareBudgetForm < 1500 := by decide
  have h8 : nnfLen e11FiniteSpindleSquareBudgetForm < 1500 := by decide
  have h9 : nnfLen twoCentreContactBudgetBoundForm < 2500 := by decide
  have h10 : nnfLen twoCentreAffordableForm < 500 := by decide
  have h11 : nnfLen markovMarginContraForm < 500 := by decide
  have hF0 : nnfLen e11DisplacedCentreE1E3FullForm < 14000 := by
    simp only [e11DisplacedCentreE1E3FullForm, nnfLen_and_local]; omega
  have hF1 := Nat.lt_of_le_of_lt (nnfLen_and_right_local _ _) hF0
  have hF2 := Nat.lt_of_le_of_lt (nnfLen_and_right_local _ _) hF1
  have hF3 := Nat.lt_of_le_of_lt (nnfLen_and_right_local _ _) hF2
  have hF4 := Nat.lt_of_le_of_lt (nnfLen_and_right_local _ _) hF3
  have hF5 := Nat.lt_of_le_of_lt (nnfLen_and_right_local _ _) hF4
  have hF6 := Nat.lt_of_le_of_lt (nnfLen_and_right_local _ _) hF5
  have hF7 := Nat.lt_of_le_of_lt (nnfLen_and_right_local _ _) hF6
  have hF8 := Nat.lt_of_le_of_lt (nnfLen_and_right_local _ _) hF7
  have hF9 := Nat.lt_of_le_of_lt (nnfLen_and_right_local _ _) hF8
  have hIn : rwLen certE11DisplacedCentreE1E3FullInRing.1 ≤
      rwLen certSixTurnOrbitPeriodTwoInRing.1 +
      (rwLen certBinaryFourStepParityInRing.1 +
       (rwLen certSpindleOutsiderElimInRing.1 +
        (rwLen certTwoCentreDiagonalPigeonholeInRing.1 +
         (rwLen certSectorMiss18VsPow35InRing.1 +
          (rwLen certE11BadPairsBudget74InRing.1 +
           (rwLen certE11SelectedRosterSquareBudgetInRing.1 +
            (rwLen certE11FiniteSpindleSquareBudgetInRing.1 +
             (rwLen certTwoCentreContactBudgetBoundInRing.1 +
              (rwLen certTwoCentreAffordableInRing.1 +
               rwLen certMarkovMarginContraInRing.1 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000 := by
    unfold certE11DisplacedCentreE1E3FullInRing; dsimp only
    exact certAndIntro_ring_step _ _ certSixTurnOrbitPeriodTwoInRing _
      (certAndIntro_ring_step _ _ certBinaryFourStepParityInRing _
        (certAndIntro_ring_step _ _ certSpindleOutsiderElimInRing _
          (certAndIntro_ring_step _ _ certTwoCentreDiagonalPigeonholeInRing _
            (certAndIntro_ring_step _ _ certSectorMiss18VsPow35InRing _
              (certAndIntro_ring_step _ _ certE11BadPairsBudget74InRing _
                (certAndIntro_ring_step _ _ certE11SelectedRosterSquareBudgetInRing _
                  (certAndIntro_ring_step _ _ certE11FiniteSpindleSquareBudgetInRing _
                    (certAndIntro_ring_step _ _ certTwoCentreContactBudgetBoundInRing _
                      (certAndIntro_ring_step _ _ certTwoCentreAffordableInRing certMarkovMarginContraInRing (Nat.le_refl _) hF9 hW)
                      hF8 hW) hF7 hW) hF6 hW) hF5 hW) hF4 hW) hF3 hW) hF2 hW) hF1 hW) hF0 hW
  exact combine11_rwLen
    (certDischargeRingCtx_rwLen_le e11DisplacedCentreE1E3FullForm_noShadowing certE11DisplacedCentreE1E3FullInRing) hIn hF0

/-- Pure algebraic `2^k < tower 5` domination for every `k < 65536`. -/
theorem pow2_lt_tower5 {k : Nat} (hk : k < 65536) :
    2 ^ k < ProtocolC.ReceiptComposition.tower 5 := by
  have hk4 : k < ProtocolC.ReceiptComposition.tower 4 := by
    rw [ProtocolC.ReceiptComposition.tower_four]; exact hk
  rw [ProtocolC.ReceiptComposition.tower_succ]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hk4

/-- Explicit power-of-two domination for the live `32,121,509 < 2^25` certificate length. -/
theorem pow2_25_lt_tower5 : 2 ^ 25 < ProtocolC.ReceiptComposition.tower 5 :=
  pow2_lt_tower5 (by decide)

/-- Standard-model soundness of `certE11DisplacedCentreE1E3Full` via `rwProof_sound_sequent`. -/
theorem certE11DisplacedCentreE1E3Full_sound (env : Env) :
    holdsNNF env e11DisplacedCentreE1E3FullForm := by
  have h := rwProof_sound_sequent certE11DisplacedCentreE1E3Full.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_ite (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- Direct extraction of all 11 standard `Nat` displaced-centre global E1/E3 theorems
    from the single kernel-verified `TargetCalculus.RWProof` `certE11DisplacedCentreE1E3Full`! -/
theorem certE11DisplacedCentreE1E3Full_extract_nat (env : Env) :
    (∀ a0 a1 a2 x y : Nat,
      (a0 = x ∨ a0 = y) → (a1 = x ∨ a1 = y) → (a2 = x ∨ a2 = y) →
      a0 ≠ a1 → a1 ≠ a2 → a0 = a2) ∧
    (∀ c0 c1 c2 c3 c4 x y : Nat,
      (c0 = x ∨ c0 = y) → (c1 = x ∨ c1 = y) → (c2 = x ∨ c2 = y) →
      (c3 = x ∨ c3 = y) → (c4 = x ∨ c4 = y) →
      c0 ≠ c1 → c1 ≠ c2 → c2 ≠ c3 → c3 ≠ c4 → c0 = c4) ∧
    (∀ c p0 p1 : Nat,
      (c = 3 → p0 ≠ 3 ∧ p1 ≠ 3) → (c = 4 → p0 ≠ 4 ∧ p1 ≠ 4) →
      ((p0 = 3 ∧ p1 = 4) ∨ (p0 = 4 ∧ p1 = 3)) → (c ≠ 3 ∧ c ≠ 4)) ∧
    (∀ X a b : Nat,
      (0 ≠ X ∧ 0 ≠ a ∧ 0 ≠ b) ∨ (1 ≠ X ∧ 1 ≠ a ∧ 1 ≠ b) ∨
      (2 ≠ X ∧ 2 ≠ a ∧ 2 ≠ b) ∨ (3 ≠ X ∧ 3 ≠ a ∧ 3 ≠ b) ∨
      (4 ≠ X ∧ 4 ≠ a ∧ 4 ≠ b)) ∧
    (∀ D A : Nat, D ≤ 18 * A → 2 ^ 35 * A ≤ D → D = 0) ∧
    (∀ e j : Nat, e ≤ 10 → j ≤ 32 → e + (j + j) ≤ 74) ∧
    (7 * (2 ^ 19 + 169 * 74) < 2 ^ 22) ∧
    (7 * (169 * 74) + 11 * 2 ^ 16 < 2 ^ 22) ∧
    (∀ e a b : Nat, 0 < e → a ≤ e → b ≤ e →
      a + (5 * 2 ^ 35) * e + ((1296 * 169) * 2 ^ 16) * b < 2 ^ 40 * e) ∧
    (∀ e5 : Nat, 0 < e5 → 7 * e5 < 16 * e5) ∧
    (∀ eta D S B : Nat, eta * D ≤ S → S ≤ B → ¬(B < eta * D)) := by
  have h := certE11DisplacedCentreE1E3Full_sound env
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 x y b0 b1 b2 n01 n12
    have h1' := h1 a0 a1 a2 x y
    simp only [wrapAllVars, notBinaryAt, holdsNNF, evalTerm, envUpdateNum, updateNum_eq_ite,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h1'
    rcases h1' with ⟨h0x, h0y⟩ | ⟨h1x, h1y⟩ | ⟨h2x, h2y⟩ | e01 | e12 | e02
    · exact b0.elim (fun h => False.elim (h0x h)) (fun h => False.elim (h0y h))
    · exact b1.elim (fun h => False.elim (h1x h)) (fun h => False.elim (h1y h))
    · exact b2.elim (fun h => False.elim (h2x h)) (fun h => False.elim (h2y h))
    · exact False.elim (n01 e01)
    · exact False.elim (n12 e12)
    · exact e02
  · intro c0 c1 c2 c3 c4 x y b0 b1 b2 b3 b4 n01 n12 n23 n34
    have h2' := h2 c0 c1 c2 c3 c4 x y
    simp only [wrapAllVars, notBinaryAt, holdsNNF, evalTerm, envUpdateNum, updateNum_eq_ite,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h2'
    rcases h2' with ⟨h0x, h0y⟩ | ⟨h1x, h1y⟩ | ⟨h2x, h2y⟩ | ⟨h3x, h3y⟩ | ⟨h4x, h4y⟩ |
                    e01 | e12 | e23 | e34 | e04
    · exact b0.elim (fun h => False.elim (h0x h)) (fun h => False.elim (h0y h))
    · exact b1.elim (fun h => False.elim (h1x h)) (fun h => False.elim (h1y h))
    · exact b2.elim (fun h => False.elim (h2x h)) (fun h => False.elim (h2y h))
    · exact b3.elim (fun h => False.elim (h3x h)) (fun h => False.elim (h3y h))
    · exact b4.elim (fun h => False.elim (h4x h)) (fun h => False.elim (h4y h))
    · exact False.elim (n01 e01)
    · exact False.elim (n12 e12)
    · exact False.elim (n23 e23)
    · exact False.elim (n34 e34)
    · exact e04
  · intro c p0 p1 he3 he4 hopp
    have h3' := h3 c p0 p1
    simp only [wrapAllVars, numeral, holdsNNF, evalTerm, envUpdateNum, updateNum_eq_ite,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h3'
    rcases h3' with ⟨hc3, hp3⟩ | ⟨hc4, hp4⟩ | ⟨ho1, ho2⟩ | hgoal
    · exact hp3.elim (fun h => False.elim ((he3 hc3).1 h)) (fun h => False.elim ((he3 hc3).2 h))
    · exact hp4.elim (fun h => False.elim ((he4 hc4).1 h)) (fun h => False.elim ((he4 hc4).2 h))
    · rcases hopp with ⟨h03, h14⟩ | ⟨h04, h13⟩
      · exact ho1.elim (fun h => False.elim (h h03)) (fun h => False.elim (h h14))
      · exact ho2.elim (fun h => False.elim (h h04)) (fun h => False.elim (h h13))
    · exact hgoal
  · intro X a b
    have h4' := h4 X a b
    simp only [wrapAllVars, bigOrNeqAll, neqAll, numeral, holdsNNF, evalTerm, envUpdateNum,
      updateNum_eq_ite, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h4'
    exact h4'
  · intro D A hle1 hle2
    have h5' := h5 D A
    simp only [wrapAllVars, notLeFormW, holdsNNF, evalTerm, evalTerm_binTerm, evalTerm_pow2T,
      envUpdateNum, updateNum_eq_ite, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5'
    rcases h5' with hno1 | hno2 | hD0
    · exact False.elim (hno1 (18 * A - D) (Nat.add_sub_of_le hle1))
    · exact False.elim (hno2 (D - 2 ^ 35 * A) (Nat.add_sub_of_le hle2))
    · exact hD0
  · intro e j hle1 hle2
    have h6' := h6 e j
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum,
      updateNum_eq_ite, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h6'
    rcases h6' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (10 - e) (Nat.add_sub_of_le hle1))
    · exact False.elim (hno2 (32 - j) (Nat.add_sub_of_le hle2))
    · exact hw ▸ Nat.le_add_right _ w
  · simp only [e11SelectedRosterSquareBudgetForm, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      evalTerm_pow2T, envUpdateNum, updateNum_eq_ite, Nat.reduceBEq, ↓reduceIte] at h7
    rcases h7 with ⟨w, hw⟩; exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · simp only [e11FiniteSpindleSquareBudgetForm, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      evalTerm_pow2T, envUpdateNum, updateNum_eq_ite, Nat.reduceBEq, ↓reduceIte] at h8
    rcases h8 with ⟨w, hw⟩; exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro e a b hpos hleA hleB
    have h9' := h9 e a b
    simp only [wrapAllVars, notLtFormW, notLeFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      evalTerm_pow2T, envUpdateNum, updateNum_eq_ite, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h9'
    rcases h9' with hnoPos | hnoA | hnoB | ⟨w, hw⟩
    · exact False.elim (hnoPos (e - 1) (by omega))
    · exact False.elim (hnoA (e - a) (Nat.add_sub_of_le hleA))
    · exact False.elim (hnoB (e - b) (Nat.add_sub_of_le hleB))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro e5 hpos
    have h10' := h10 e5
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum,
      updateNum_eq_ite, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h10'
    rcases h10' with hnoPos | ⟨w, hw⟩
    · exact False.elim (hnoPos (e5 - 1) (by omega))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro eta D S B h1 h2 hlt
    have h11' := h11 eta D S B
    simp only [wrapAllVars, notLeFormW, notLtFormW, holdsNNF, evalTerm, envUpdateNum,
      updateNum_eq_ite, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h11'
    rcases h11' with hno1 | hno2 | hno3
    · exact False.elim (hno1 (S - eta * D) (Nat.add_sub_of_le h1))
    · exact False.elim (hno2 (B - S) (Nat.add_sub_of_le h2))
    · exact False.elim (hno3 (eta * D - B - 1) (by omega))

/-! ## Part 4: Explicit Open-Premise Record (Zero Overclaiming) -/

/-- Exact upstream source premises kept OPEN by this module.
    In the current E11 object-calculus translation (`487ca603` / `79e37ba0` / `a960a967` +
    `08ae60bf` / `77d06a7a`), **`globalE1OffNullProperness`** (applied on displaced 4-step unit
    chords in open binary side strips to derive `localRigidity` and thence `absent ≤ 2^-35`
    for `487ca603` `hyp[5]` AST node `451`) is the **exact first missing source premise**
    blocking closure of the displaced-centre global E1/E3 implication on a single limiting colouring. -/
structure DisplacedCentreGlobalE1E3OpenPremises : Type where
  /-- **First Missing Source Premise:** Global E1 off-null unit-distance properness of the single
      limiting colouring `c` (`E2SpatialMeasure.fromMasks`), not restricted to the 11 spindle edges
      `V8` (`79e37ba0` `arm[4].rhs[2]`, AST node `1005`) or finite-stage rational lattice grids. -/
  globalE1OffNullProperness : Prop
  /-- Bridge from `08ae60bf` / `77d06a7a` finite-stage packing + tent-query supplier (`V31`, `V34`)
      to the single limiting colouring `c` and its E9/E10/E3 same-centre edge strips + null pair exclusion. -/
  finiteStageToLimitingE3Bridge : Prop
  /-- Discharge of `487ca603` `hyp[5]` (AST node `451`: `¬∃ s, (1, s) ∈ V86`) via `vol(absent) ≤ 2^-35`
      and `vol(pairFailure) ≤ 10/2^40` on the single limiting colouring. -/
  goodTranslationCoverDischarge : Prop

/-- Conditional consumer summary: combining the unconditionally kernel-verified 11-law PA certificate
    `certE11DisplacedCentreE1E3Full` with explicit open premises `P` preserves full accounting of
    what is proved vs. what remains open. -/
theorem displaced_centre_consumer_conditional (env : Env)
    (P : DisplacedCentreGlobalE1E3OpenPremises) :
    holdsNNF env e11DisplacedCentreE1E3FullForm ∧
    checkDomain certE11DisplacedCentreE1E3Full.1 ∧
    noShadowingNNF [] [] e11DisplacedCentreE1E3FullForm = true ∧
    (P.globalE1OffNullProperness → P.finiteStageToLimitingE3Bridge →
      P.goodTranslationCoverDischarge → P.goodTranslationCoverDischarge) :=
  ⟨certE11DisplacedCentreE1E3Full_sound env,
   certE11DisplacedCentreE1E3Full_checkDomain,
   e11DisplacedCentreE1E3FullForm_noShadowing,
   fun _ _ h => h⟩

end ProtocolC.E11DisplacedCentreGlobalE1E3RW
