/-
  Protocol C — Agent `PC-INTEROP-3280`: Formal Three-Context Operand-`3280`
  α-Normalization Interop Regression Suite (`ProtocolC/AlphaInteropRegression3280.lean`)
  =====================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus,
  AlphaNormalizationNoShadow, AlphaNormProofLifting}` ONLY — ZERO Mathlib,
  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Standalone Protocol C regression suite answering the `15de5e55` (`1225Z`) three-context
  operand-`3280` fresh-name mismatch observation across:
    - Context 1: Standalone operand `3280` (`mid := P2.discharged`),
    - Context 2: Operand `3280` embedded as the consequent of whole `P2`
                 (`P2.full = .imp first (.imp second mid)`),
    - Context 3: Operand `3280` embedded as the negative cut input of the consuming
                 portfolio (`Portfolio.full = .imp mid tail`, with `44821 ≤ maxNumVarNNF`).

  Formally verifies all five interop regression theorems inside Lean's kernel:
    1. `raw_alphaNorm_differs_across_three_contexts`:
       Context-dependent fresh counters (`alphaNormIfShadowed`) produce pairwise
       syntactically distinct binder IDs (`≠`) across all three contexts.
    2. `three_contexts_are_alphaEquiv`:
       All three context-extracted normalized subformulas are pairwise `AlphaEquiv`.
    3. `canonAlphaNorm_unifies_all_three_contexts`:
       `canonAlphaNormNNF` maps ALL THREE contexts (plus the raw shadowed operand)
       to the EXACT SAME syntactic `noShadowingNNF`-certified formula and commutes
       with `dualNNF` across positive & negative cut ports.
    4. `rwProof_typed_bridge_across_differing_fresh_names` (and `rwProof_cut_bridge_p2_to_portfolio`,
       `rwProof_cut_canon_zero_overhead`):
       Applies `AlphaNormProofLifting.rwProof_of_alphaEquiv`, `rwProof_cut_alphaEquiv`,
       and `rwProof_cut_canonAlphaNorm` to construct computable `checkDomain`-certified
       `TargetCalculus.RWProof` bridges across differing fresh-name normalizations.
    5. `alphaNormIfShadowed_identity_on_prenormalized`:
       Confirms `alphaNormIfShadowed` is strictly the identity (`= id`, zero `nnfLen`
       overhead) on any already shadowing-free pre-normalized formula (both generically
       and on concrete pre-normalized operand-`3280` witnesses).
-/
import ProtocolC.TargetCalculus
import ProtocolC.AlphaNormalizationNoShadow
import ProtocolC.AlphaNormProofLifting

namespace ProtocolC.AlphaInteropRegression3280

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting

/-! ## 1. Subformula Extractors & Binder-Path Witness Helpers -/

def leftNNF : NNFForm → NNFForm
  | .and l _ | .or l _ => l
  | f => f

def rightNNF : NNFForm → NNFForm
  | .and _ r | .or _ r => r
  | f => f

def bodyNNF : NNFForm → NNFForm
  | .all _ f | .ex _ f | .allSet _ f | .exSet _ f => f
  | f => f

def binderNNF : NNFForm → Nat
  | .all x _ | .ex x _ | .allSet x _ | .exSet x _ => x
  | _ => 0

def numBinderNNF : NNFForm → Nat
  | .all x _ | .ex x _ => x
  | _ => 0

/-- Leftmost conjunction block of operand `3280` begins with two set binders (`V18`, `V19`)
    followed by a numeric binder (`v2733`). -/
def firstSet (f : NNFForm) : Nat := binderNNF (leftNNF (leftNNF (leftNNF f)))
def firstNum (f : NNFForm) : Nat := binderNNF (bodyNNF (bodyNNF (leftNNF (leftNNF (leftNNF f)))))

/-- Literal route extractor (`0` = left, `1` = right, `≥ 2` = quantifier body) returning the
    numeric binder ID at the end of a path. -/
def routePath : List Nat → NNFForm → Nat
  | [], f => numBinderNNF f
  | 0 :: xs, f => routePath xs (leftNNF f)
  | 1 :: xs, f => routePath xs (rightNNF f)
  | (_ + 2) :: xs, f => routePath xs (bodyNNF f)

theorem routePath_le_maxNumVarNNF (xs : List Nat) (f : NNFForm) :
    routePath xs f ≤ maxNumVarNNF f := by
  induction xs generalizing f with
  | nil => cases f <;> simp [routePath, numBinderNNF, maxNumVarNNF] <;> omega
  | cons i xs ih =>
    cases i with
    | zero =>
      have h := ih (leftNNF f)
      cases f <;> simp [routePath, leftNNF, maxNumVarNNF] at * <;> omega
    | succ i =>
      cases i with
      | zero =>
        have h := ih (rightNNF f)
        cases f <;> simp [routePath, rightNNF, maxNumVarNNF] at * <;> omega
      | succ _ =>
        have h := ih (bodyNNF f)
        cases f <;> simp [routePath, bodyNNF, maxNumVarNNF] at * <;> omega

/-! ## 2. Standalone Three-Context Operand-`3280` Regression Fixtures -/

/-- Leftmost block of operand `3280` (`n3277` shape): outer binders `∀ V18, ∀ V19, ∀ v2733,
    ∀ v15099, ∀ v2700, ∀ v2701` with inner shadowed `∃ v2733` (`F-SHADOW-01`) and shadowed
    `∃ V18`, preserving the exact binder structure and shadowing defect of Phase-16 `P2`. -/
def block3277Fixture : Form :=
  .allSet 18 (.allSet 19
    (.all 2733 (.all 15099 (.all 2700 (.all 2701
      (.imp (.neg (.eq (.var 2700) (.var 2733)))
        (.exSet 18 (.ex 2733
          (.and (.eq (.var 2733) (.var 2701))
                (.and (.mem (.var 2733) 18) (.mem (.var 15099) 19)))))))))))

/-- Auxiliary conjuncts of operand `3280` (`n18`, `n1986`, `n3177` slots), carrying the
    local variable ceilings (`maxSetVar = 91`, `maxNumVar = 17011`) matching standalone `mid`. -/
def auxConj18Fixture : Form :=
  .all 40 (.eq (.add (.var 40) .zero) (.var 40))

def auxConj1986Fixture : Form :=
  .allSet 91 (.mem (.var 17011) 91)

def auxConj3177Fixture : Form :=
  .eq (.var 17011) (.var 17011)

/-- **Context 1 — Standalone Operand `3280` (`mid := P2.discharged`):**
    Exact 4-way left-associated conjunction `(((n3277 ∧ n18) ∧ n1986) ∧ n3177)`. -/
def operand3280Fixture : Form :=
  .and (.and (.and block3277Fixture auxConj18Fixture) auxConj1986Fixture) auxConj3177Fixture

/-- Left premises of whole `P2` (`first`, `second`), whose binders appear to the LEFT of
    operand `3280` in `nnf p2ContextFixture .pos` and shift the fresh set/numeric counters. -/
def p2FirstFixture : Form :=
  .allSet 110 (.allSet 111 (.all 18460 (.eq (.var 18460) (.var 18460))))

def p2SecondFixture : Form :=
  .allSet 112 (.all 18461 (.all 18462 (.eq (.var 18461) (.var 18462))))

/-- **Context 2 — Whole `P2` (`source := P2.full = .imp first (.imp second mid)`):**
    Operand `3280` sits at `rightNNF (rightNNF (nnf p2ContextFixture .pos))`. -/
def p2ContextFixture : Form :=
  .imp p2FirstFixture (.imp p2SecondFixture operand3280Fixture)

/-- Tail of the consuming portfolio (`Portfolio.tail`), containing numeric binder `v44821`
    at an explicit literal route (`routePath`), raising `maxNumVarNNF` above `44821`. -/
def portfolioTailFixture : Form :=
  .allSet 18 (.allSet 19
    (.and (.all 40 (.eq (.var 40) (.var 40)))
          (.all 44821 (.eq (.var 44821) (.var 44821)))))

/-- **Context 3 — Consuming Portfolio (`port := Portfolio.full = .imp mid tail`):**
    Operand `3280` sits in negative polarity at `leftNNF (nnf portfolioContextFixture .pos)`. -/
def portfolioContextFixture : Form :=
  .imp operand3280Fixture portfolioTailFixture

/-- Witness that the raw operand `3280` genuinely exhibits `F-SHADOW-01` shadowing before
    normalization (in both polarities and in both enclosing contexts). -/
theorem raw_operand3280_is_shadowed :
    noShadowingNNF [] [] (nnf operand3280Fixture .pos) = false ∧
    noShadowingNNF [] [] (nnf operand3280Fixture .neg) = false ∧
    noShadowingNNF [] [] (nnf p2ContextFixture .pos) = false ∧
    noShadowingNNF [] [] (nnf portfolioContextFixture .pos) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit literal route witness (`[1, 2, 2, 1]`) proving `44821 ≤ maxNumVarNNF` on
    `nnf portfolioContextFixture .pos` without traversing unrelated subtrees. -/
theorem portfolio_route_witness_44821 :
    44821 ≤ maxNumVarNNF (nnf portfolioContextFixture .pos) := by
  let xs : List Nat := [1, 2, 2, 1]
  have h : routePath xs (nnf portfolioContextFixture .pos) = 44821 := rfl
  rw [← h]
  exact routePath_le_maxNumVarNNF xs (nnf portfolioContextFixture .pos)

/-- Context-extracted normalized views of operand `3280` under `alphaNormIfShadowed`:
    - `ctx1_standalone_pos` / `ctx1_standalone_neg`: normalized standalone,
    - `ctx2_p2_embedded_pos`: extracted at `right ∘ right` after normalizing whole `P2`,
    - `ctx3_portfolio_embedded_neg`: extracted at `left` after normalizing whole `Portfolio`,
    - `ctx3_portfolio_embedded_pos`: dualized positive view of `ctx3_portfolio_embedded_neg`. -/
def ctx1_standalone_pos : NNFForm :=
  alphaNormIfShadowed (nnf operand3280Fixture .pos)

def ctx1_standalone_neg : NNFForm :=
  alphaNormIfShadowed (nnf operand3280Fixture .neg)

def ctx2_p2_embedded_pos : NNFForm :=
  rightNNF (rightNNF (alphaNormIfShadowed (nnf p2ContextFixture .pos)))

def ctx3_portfolio_embedded_neg : NNFForm :=
  leftNNF (alphaNormIfShadowed (nnf portfolioContextFixture .pos))

def ctx3_portfolio_embedded_pos : NNFForm :=
  dualNNF ctx3_portfolio_embedded_neg

/-- Already shadowing-free pre-normalized representative (minimal small binder IDs:
    `V18`, `V19`, `v2733`, inner fresh `V20`, `v2734`), mirroring an upstream pre-normalized
    representation (`firstSet = 18`). -/
def prenormalizedClean3280 : NNFForm :=
  nnf (.and (.and (.and
    (.allSet 18 (.allSet 19
      (.all 2733 (.all 15099 (.all 2700 (.all 2701
        (.imp (.neg (.eq (.var 2700) (.var 2733)))
          (.exSet 20 (.ex 2734
            (.and (.eq (.var 2734) (.var 2701))
                  (.and (.mem (.var 2734) 20) (.mem (.var 15099) 19))))))))))))
    auxConj18Fixture) auxConj1986Fixture) auxConj3177Fixture) .pos

theorem prenormalizedClean3280_noShadow :
    noShadowingNNF [] [] prenormalizedClean3280 = true := rfl

theorem prenormalizedClean3280_alphaEquiv :
    AlphaEquiv prenormalizedClean3280 (nnf operand3280Fixture .pos) := by
  decide

/-! ## 3. Theorem 1: Context-Dependent `alphaNormIfShadowed` Differs Across All 3 Contexts -/

theorem ctx_firstSet_values :
    firstSet prenormalizedClean3280 = 18 ∧
    firstSet ctx1_standalone_pos = 92 ∧
    firstSet ctx2_p2_embedded_pos = 116 ∧
    firstSet ctx3_portfolio_embedded_neg = 92 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ctx_firstNum_values :
    firstNum prenormalizedClean3280 = 2733 ∧
    firstNum ctx1_standalone_pos = 17012 ∧
    firstNum ctx1_standalone_neg = 17012 ∧
    firstNum ctx2_p2_embedded_pos = 18466 ∧
    firstNum ctx3_portfolio_embedded_neg = 44822 ∧
    firstNum ctx3_portfolio_embedded_pos = 44822 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Interop Regression Theorem 1 (`raw_alphaNorm_differs_across_three_contexts`):**
    Confirms the `15de5e55` observation: normalizing operand `3280` with context-dependent
    fresh counters (`alphaNormIfShadowed`) yields pairwise syntactically distinct binder IDs
    across standalone vs whole-`P2` vs consuming-`Portfolio` (and vs pre-normalized clean form). -/
theorem raw_alphaNorm_differs_across_three_contexts :
    ctx1_standalone_pos ≠ ctx2_p2_embedded_pos ∧
    ctx1_standalone_neg ≠ ctx3_portfolio_embedded_neg ∧
    ctx2_p2_embedded_pos ≠ ctx3_portfolio_embedded_pos ∧
    ctx1_standalone_pos ≠ ctx3_portfolio_embedded_pos ∧
    prenormalizedClean3280 ≠ ctx1_standalone_pos := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg firstSet h
    rw [ctx_firstSet_values.2.1, ctx_firstSet_values.2.2.1] at h1
    contradiction
  · intro h
    have h1 := congrArg firstNum h
    rw [ctx_firstNum_values.2.2.1, ctx_firstNum_values.2.2.2.2.1] at h1
    contradiction
  · intro h
    have h1 := congrArg firstNum h
    rw [ctx_firstNum_values.2.2.2.1, ctx_firstNum_values.2.2.2.2.2] at h1
    contradiction
  · intro h
    have h1 := congrArg firstNum h
    rw [ctx_firstNum_values.2.1, ctx_firstNum_values.2.2.2.2.2] at h1
    contradiction
  · intro h
    have h1 := congrArg firstSet h
    rw [ctx_firstSet_values.1, ctx_firstSet_values.2.1] at h1
    contradiction

/-! ## 4. Theorem 2: All Three Context-Extracted Normalizations Are Pairwise `AlphaEquiv` -/

theorem ctx_all_noShadow :
    noShadowingNNF [] [] ctx1_standalone_pos = true ∧
    noShadowingNNF [] [] ctx1_standalone_neg = true ∧
    noShadowingNNF [] [] ctx2_p2_embedded_pos = true ∧
    noShadowingNNF [] [] ctx3_portfolio_embedded_neg = true ∧
    noShadowingNNF [] [] ctx3_portfolio_embedded_pos = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Interop Regression Theorem 2 (`three_contexts_are_alphaEquiv`):**
    Despite their differing fresh binder IDs (`17012` vs `18466` vs `44822`), all three
    context-extracted normalized subformulas (and the pre-normalized clean representative)
    are pairwise `AlphaEquiv` (and match `nnf operand3280Fixture .pos/.neg`). -/
theorem three_contexts_are_alphaEquiv :
    AlphaEquiv ctx1_standalone_pos ctx2_p2_embedded_pos ∧
    AlphaEquiv ctx2_p2_embedded_pos ctx3_portfolio_embedded_pos ∧
    AlphaEquiv ctx1_standalone_pos ctx3_portfolio_embedded_pos ∧
    AlphaEquiv ctx1_standalone_neg ctx3_portfolio_embedded_neg ∧
    AlphaEquiv prenormalizedClean3280 ctx1_standalone_pos ∧
    AlphaEquiv ctx1_standalone_pos (nnf operand3280Fixture .pos) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 5. Theorem 3: `canonAlphaNormNNF` Unifies All Three Contexts & Commutes with `dualNNF` -/

/-- **Interop Regression Theorem 3 (`canonAlphaNorm_unifies_all_three_contexts`):**
    `canonAlphaNormNNF` (which seeds fresh counters strictly above FREE variables only)
    collapses ALL THREE context-extracted formulas, the pre-normalized clean formula, and
    the raw shadowed operand `3280` to the EXACT SAME syntactic `noShadowingNNF`-certified
    formula — AND commutes identically with `dualNNF` across the positive (`P2`) and
    negative (`Portfolio`) cut ports! -/
theorem canonAlphaNorm_unifies_all_three_contexts :
    canonAlphaNormNNF ctx1_standalone_pos = canonAlphaNormNNF ctx2_p2_embedded_pos ∧
    canonAlphaNormNNF ctx2_p2_embedded_pos = canonAlphaNormNNF ctx3_portfolio_embedded_pos ∧
    canonAlphaNormNNF prenormalizedClean3280 = canonAlphaNormNNF ctx1_standalone_pos ∧
    canonAlphaNormNNF ctx1_standalone_pos = canonAlphaNormNNF (nnf operand3280Fixture .pos) ∧
    canonAlphaNormNNF ctx3_portfolio_embedded_neg = dualNNF (canonAlphaNormNNF ctx2_p2_embedded_pos) ∧
    canonAlphaNormNNF ctx1_standalone_neg = dualNNF (canonAlphaNormNNF ctx1_standalone_pos) ∧
    noShadowingNNF [] [] (canonAlphaNormNNF ctx1_standalone_pos) = true ∧
    noShadowingNNF [] [] (canonAlphaNormNNF ctx3_portfolio_embedded_neg) = true := by
  have h12 : canonAlphaNormNNF ctx1_standalone_pos = canonAlphaNormNNF ctx2_p2_embedded_pos :=
    canonAlphaNormNNF_eq_of_alphaEquiv three_contexts_are_alphaEquiv.1
  have h23 : canonAlphaNormNNF ctx2_p2_embedded_pos = canonAlphaNormNNF ctx3_portfolio_embedded_pos :=
    canonAlphaNormNNF_eq_of_alphaEquiv three_contexts_are_alphaEquiv.2.1
  have hpre : canonAlphaNormNNF prenormalizedClean3280 = canonAlphaNormNNF ctx1_standalone_pos :=
    canonAlphaNormNNF_eq_of_alphaEquiv three_contexts_are_alphaEquiv.2.2.2.2.1
  have hraw : canonAlphaNormNNF ctx1_standalone_pos = canonAlphaNormNNF (nnf operand3280Fixture .pos) :=
    canonAlphaNormNNF_eq_of_alphaEquiv three_contexts_are_alphaEquiv.2.2.2.2.2
  have hdual3 : canonAlphaNormNNF ctx3_portfolio_embedded_neg =
      dualNNF (canonAlphaNormNNF ctx2_p2_embedded_pos) := by
    have hinv : dualNNF ctx3_portfolio_embedded_pos = ctx3_portfolio_embedded_neg :=
      dualNNF_involutive ctx3_portfolio_embedded_neg
    rw [← hinv, canonAlphaNormNNF_dualNNF, ← h23]
  have hdual1 : canonAlphaNormNNF ctx1_standalone_neg =
      dualNNF (canonAlphaNormNNF ctx1_standalone_pos) := by
    have heq_neg : AlphaEquiv ctx1_standalone_neg (dualNNF ctx1_standalone_pos) := by decide
    rw [canonAlphaNormNNF_eq_of_alphaEquiv heq_neg, canonAlphaNormNNF_dualNNF]
  exact ⟨h12, h23, hpre, hraw, hdual3, hdual1,
         canonAlphaNormNNF_noShadowing ctx1_standalone_pos,
         canonAlphaNormNNF_noShadowing ctx3_portfolio_embedded_neg⟩

/-! ## 6. Theorem 4: Computable `checkDomain`-Certified `RWProof` Bridges Across Fresh Names -/

/-- Explicit computable `checkDomain`-valid `RWProof` converting Context 2 (`P2`-embedded,
    `firstNum = 18466`) to Context 3 (`Portfolio`-embedded positive view, `firstNum = 44822`). -/
def rwProof_bridge_p2_to_portfolio :
    { p : RWProof [dualNNF ctx2_p2_embedded_pos, ctx3_portfolio_embedded_pos] // checkDomain p } :=
  rwProof_of_alphaEquiv ctx2_p2_embedded_pos ctx3_portfolio_embedded_pos
    three_contexts_are_alphaEquiv.2.1
    ctx_all_noShadow.2.2.1
    ctx_all_noShadow.2.2.2.2

/-- Explicit computable `checkDomain`-valid `RWProof` converting Context 1 (standalone,
    `firstNum = 17012`) to Context 2 (`P2`-embedded, `firstNum = 18466`). -/
def rwProof_bridge_standalone_to_p2 :
    { p : RWProof [dualNNF ctx1_standalone_pos, ctx2_p2_embedded_pos] // checkDomain p } :=
  rwProof_of_alphaEquiv ctx1_standalone_pos ctx2_p2_embedded_pos
    three_contexts_are_alphaEquiv.1
    ctx_all_noShadow.1
    ctx_all_noShadow.2.2.1

/-- Explicit computable `checkDomain`-valid `RWProof` converting pre-normalized clean operand
    `3280` (`firstSet = 18`) to Context 1 (`firstSet = 92`). -/
def rwProof_bridge_prenormalized_to_standalone :
    { p : RWProof [dualNNF prenormalizedClean3280, ctx1_standalone_pos] // checkDomain p } :=
  rwProof_of_alphaEquiv prenormalizedClean3280 ctx1_standalone_pos
    three_contexts_are_alphaEquiv.2.2.2.2.1
    prenormalizedClean3280_noShadow
    ctx_all_noShadow.1

/-- **Direct Typed Cross-Context Cut (`rwProof_cut_bridge_p2_to_portfolio`):**
    Given ANY `checkDomain`-valid `P2` derivation producing `ctx2_p2_embedded_pos :: side`
    (`firstNum = 18466`) and ANY `checkDomain`-valid `Portfolio` derivation consuming
    `ctx3_portfolio_embedded_neg :: side` (`firstNum = 44822`), `rwProof_cut_alphaEquiv`
    computably glues them into a `checkDomain`-valid `RWProof side`! -/
def rwProof_cut_bridge_p2_to_portfolio {side : List NNFForm}
    (pP2 : RWProof (ctx2_p2_embedded_pos :: side)) (hpP2 : checkDomain pP2)
    (pPort : RWProof (ctx3_portfolio_embedded_neg :: side)) (hpPort : checkDomain pPort)
    (hns_side : noShadowSeq side) :
    { p : RWProof side // checkDomain p } :=
  let hdual : dualNNF ctx3_portfolio_embedded_pos = ctx3_portfolio_embedded_neg :=
    dualNNF_involutive ctx3_portfolio_embedded_neg
  let pPort' : { q : RWProof (dualNNF ctx3_portfolio_embedded_pos :: side) // checkDomain q } :=
    hdual.symm ▸ ⟨pPort, hpPort⟩
  rwProof_cut_alphaEquiv
    three_contexts_are_alphaEquiv.2.1
    pP2 hpP2 pPort'.1 pPort'.2
    ctx_all_noShadow.2.2.1
    ctx_all_noShadow.2.2.2.2
    hns_side

/-- **Zero-Overhead Canonical Cut (`rwProof_cut_canon_zero_overhead`):**
    Once both `P2` and `Portfolio` normalize their cut ports with `canonAlphaNormNNF`,
    `rwProof_cut_canonAlphaNorm` cuts them directly with ZERO bridging nodes! -/
def rwProof_cut_canon_zero_overhead {side : List NNFForm}
    (pP2 : RWProof (canonAlphaNormNNF ctx2_p2_embedded_pos :: side)) (hpP2 : checkDomain pP2)
    (pPort : RWProof (canonAlphaNormNNF ctx3_portfolio_embedded_neg :: side)) (hpPort : checkDomain pPort)
    (hns_side : noShadowSeq side) :
    { p : RWProof side // checkDomain p } :=
  let hdual : dualNNF ctx3_portfolio_embedded_pos = ctx3_portfolio_embedded_neg :=
    dualNNF_involutive ctx3_portfolio_embedded_neg
  let pPort' : { q : RWProof (canonAlphaNormNNF (dualNNF ctx3_portfolio_embedded_pos) :: side) // checkDomain q } :=
    hdual.symm ▸ ⟨pPort, hpPort⟩
  rwProof_cut_canonAlphaNorm
    three_contexts_are_alphaEquiv.2.1
    pP2 hpP2 pPort'.1 pPort'.2
    hns_side

/-- **Interop Regression Theorem 4 (`rwProof_typed_bridge_across_differing_fresh_names`):**
    Certifies `checkDomain` on all three concrete computable `RWProof` bridges across the
    differing fresh-name normalizations of operand `3280` (and records their exact `rwLen`
    positive finiteness). -/
theorem rwProof_typed_bridge_across_differing_fresh_names :
    checkDomain rwProof_bridge_p2_to_portfolio.1 ∧
    checkDomain rwProof_bridge_standalone_to_p2.1 ∧
    checkDomain rwProof_bridge_prenormalized_to_standalone.1 ∧
    0 < rwLen rwProof_bridge_p2_to_portfolio.1 ∧
    0 < rwLen rwProof_bridge_standalone_to_p2.1 ∧
    0 < rwLen rwProof_bridge_prenormalized_to_standalone.1 := by
  refine ⟨rwProof_bridge_p2_to_portfolio.2,
          rwProof_bridge_standalone_to_p2.2,
          rwProof_bridge_prenormalized_to_standalone.2,
          ?_, ?_, ?_⟩ <;>
  · decide

/-! ## 7. Theorem 5: `alphaNormIfShadowed` Is Literally the Identity on Pre-Normalized Inputs -/

/-- **Interop Regression Theorem 5 (`alphaNormIfShadowed_identity_on_prenormalized`):**
    Confirms the `1225Z` `clean_port` observation: on ANY already shadowing-free formula
    (and concretely on `prenormalizedClean3280`, its dual, `canonAlphaNormNNF`, and all
    three context outputs), `alphaNormIfShadowed` is strictly the syntactic identity with
    ZERO `nnfLen` overhead. -/
theorem alphaNormIfShadowed_identity_on_prenormalized :
    (∀ φ : NNFForm, noShadowingNNF [] [] φ = true →
      alphaNormIfShadowed φ = φ ∧ nnfLen (alphaNormIfShadowed φ) = nnfLen φ) ∧
    alphaNormIfShadowed prenormalizedClean3280 = prenormalizedClean3280 ∧
    nnfLen (alphaNormIfShadowed prenormalizedClean3280) = nnfLen prenormalizedClean3280 ∧
    alphaNormIfShadowed (dualNNF prenormalizedClean3280) = dualNNF prenormalizedClean3280 ∧
    alphaNormIfShadowed (canonAlphaNormNNF (nnf operand3280Fixture .pos)) =
      canonAlphaNormNNF (nnf operand3280Fixture .pos) ∧
    alphaNormIfShadowed ctx1_standalone_pos = ctx1_standalone_pos ∧
    alphaNormIfShadowed ctx2_p2_embedded_pos = ctx2_p2_embedded_pos ∧
    alphaNormIfShadowed ctx3_portfolio_embedded_neg = ctx3_portfolio_embedded_neg := by
  refine ⟨fun φ h => ⟨alphaNormIfShadowed_eq_self_of_noShadow h,
                       alphaNormIfShadowed_nnfLen_eq_of_noShadow h⟩,
          alphaNormIfShadowed_eq_self_of_noShadow prenormalizedClean3280_noShadow,
          alphaNormIfShadowed_nnfLen_eq_of_noShadow prenormalizedClean3280_noShadow,
          alphaNormIfShadowed_eq_self_of_noShadow (by rw [noShadowingNNF_dualNNF]; exact prenormalizedClean3280_noShadow),
          alphaNormIfShadowed_eq_self_of_noShadow (canonAlphaNormNNF_noShadowing _),
          alphaNormIfShadowed_eq_self_of_noShadow ctx_all_noShadow.1,
          alphaNormIfShadowed_eq_self_of_noShadow ctx_all_noShadow.2.2.1,
          alphaNormIfShadowed_eq_self_of_noShadow ctx_all_noShadow.2.2.2.1⟩

end ProtocolC.AlphaInteropRegression3280
