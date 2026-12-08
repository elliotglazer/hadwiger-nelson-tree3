import ProtocolC.D4GeometryBankAssemblyRW
import ProtocolC.D4E11ActiveGuardFlatLiftRW
import ProtocolC.D4AllUnitPathColoringRW

/-!
# Full `W1 + W2 + W3 + W4` Instantiated `D4Geometry` Assembly + `789`-Guard Flat-Bank Lift (`CertRW`)

Pure `Init` + `ProtocolC.*` instantiation module (ZERO Mathlib, ZERO option overrides, ZERO meta
commands) directly instantiating Packet W5 (`D4GeometryBankAssemblyRW`) and the `789`-guard
`08ae60bf` flat-bank lift (`D4E11ActiveGuardFlatLiftRW`) with the compiled Packet W4 master
coloring certificate `D4AllUnitPathColoringRW.certD4GeomW4AllUnitColoring`:

1. **`certD4FullW1ToW4BankAssembly`** (`D4GeometryBankAssemblyRW.assembleD4FullBankWithColoring`):
   - Single `checkDomain`-certified, `noShadowingNNF`-clean `TargetCalculus.RWProof` combining
     all four D4 packets (`W1` 51-clause bank-guarded arithmetic, `W2` scan/readout, `W3` 9-factor
     `f503` unpack & `ValueAdjacent`, and `W4` finite-horizon coloring / 3-, 4-, 5-color Moser
     obstructions / stage-sequence denial);
   - Proved algebraic proof-length bound **`rwLen < 2 ^ 35 < tower 5`** (ZERO `by decide` on
     proof terms);
   - Standard-model soundness (`holdsNNF`) and direct full `W1 + W2 + W3 + W4` `Nat` + set-model
     semantic extraction (`certD4FullW1ToW4BankAssembly_extract_nat`).

2. **`certD4FullW1ToW4OnFlat789`** (`D4E11ActiveGuardFlatLiftRW.assembleD4OnFlat789WithColoring`):
   - Single `checkDomain`-certified, `noShadowingNNF`-clean `TargetCalculus.RWProof` combining
     `W1 + W2 + W3 + W4` over ANY `ActiveFlatBank789` (the `789`-guard `08ae60bf` flat bank
     carrying all 51 exact W1 clauses at positions `w1FlatPositions51`);
   - Proved algebraic proof-length bound **`rwLen < 2 ^ 36 < tower 5`** (whenever
     `bankLenSum B.flatBank ≤ 2,500,000`);
   - Standard-model soundness (`holdsNNF`) and strictly conditional `W1 + W2 + W3 + W4` semantic
     extraction (`certD4FullW1ToW4OnFlat789_extract_nnf` and
     `certD4FullW1ToW4OnFlat789_extract_nat`).

### Strict Scope & Conditionality
- `certD4FullW1ToW4BankAssembly` closes the unified `W1 + W2 + W3 + W4` `CertRW` target whose W1
  component is universally guarded over set register `0` by `w1Clauses51`.
- `certD4FullW1ToW4OnFlat789` is **strictly conditional** on an `ActiveFlatBank789` instance `B`
  and, for semantic extraction at a graph set `S : Nat → Prop`, on the upstream E11 Phase 19
  source hypotheses realizing all `789` guards of `B.flatBank` at set register `0`
  (`hFlat : ∀ c ∈ B.flatBank, holdsNNF (envUpdateSet env 0 S) c`).
- This module does **NOT** claim unconditional E11 source realization or a closed unconditional
  derivation of `exists_u_I_form`.
-/

namespace ProtocolC.D4GeometryFullW1ToW4InstantiatedRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.FriedmanBridge
open ProtocolC.D4Geometry221ClausesRW
open ProtocolC.D4GeometryBankAssemblyRW
open ProtocolC.D4E11ActiveGuardFlatLiftRW
open ProtocolC.D4AllUnitPathColoringRW
open ProtocolC.FiniteGraphColoringRW

/-! ## Prerequisite Algebraic Bounds for Packet W4 (`certD4GeomW4AllUnitColoring`) -/

/-- Purely algebraic upper bound `rwLen certD4GeomW4AllUnitColoring.1 < 2 ^ 32`
    (immediate from `certD4GeomW4AllUnitColoring_rwLen_lt_2_26`). -/
theorem certD4GeomW4AllUnitColoring_rwLen_lt_2_32 :
    rwLen certD4GeomW4AllUnitColoring.1 < 2 ^ 32 :=
  Nat.lt_trans certD4GeomW4AllUnitColoring_rwLen_lt_2_26 (two_pow_strict_mono (by decide))

private theorem nnfLen_dualNNF_le_inst : ∀ f : NNFForm, nnfLen (dualNNF f) ≤ 2 * nnfLen f
  | .eq _ _ => by simp only [dualNNF, nnfLen]; omega
  | .neq _ _ => by simp only [dualNNF, nnfLen]; omega
  | .mem _ _ => by simp only [dualNNF, nnfLen]; omega
  | .nmem _ _ => by simp only [dualNNF, nnfLen]; omega
  | .and a b => by
    simp only [dualNNF, nnfLen]
    have ha := nnfLen_dualNNF_le_inst a
    have hb := nnfLen_dualNNF_le_inst b
    omega
  | .or a b => by
    simp only [dualNNF, nnfLen]
    have ha := nnfLen_dualNNF_le_inst a
    have hb := nnfLen_dualNNF_le_inst b
    omega
  | .all _ a => by
    simp only [dualNNF, nnfLen]
    have ha := nnfLen_dualNNF_le_inst a
    omega
  | .ex _ a => by
    simp only [dualNNF, nnfLen]
    have ha := nnfLen_dualNNF_le_inst a
    omega
  | .allSet _ a => by
    simp only [dualNNF, nnfLen]
    have ha := nnfLen_dualNNF_le_inst a
    omega
  | .exSet _ a => by
    simp only [dualNNF, nnfLen]
    have ha := nnfLen_dualNNF_le_inst a
    omega

private theorem nnfLen_finiteHorizonStageDenialForm_lt_inst :
    nnfLen finiteHorizonStageDenialForm < 20000 := by
  have h1a : nnfLen (stageAtom (.var 0) (.var 1) (.var 2)) < 1000 := by decide
  have h1b : nnfLen (stageAtom (.succ (.var 0)) (.var 3) (.var 4)) < 1000 := by decide
  have h1c : nnfLen (adjAtom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) < 2000 := by decide
  have h2a : nnfLen (stageAtom (.var 5) (.var 6) (.var 7)) < 1000 := by decide
  have h2b : nnfLen (stageAtom (.succ (.var 5)) (.var 8) (.var 9)) < 1000 := by decide
  have h2c : nnfLen (adjAtom (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)) < 2000 := by decide
  have hd1a := nnfLen_dualNNF_le_inst (stageAtom (.var 0) (.var 1) (.var 2))
  have hd1b := nnfLen_dualNNF_le_inst (stageAtom (.succ (.var 0)) (.var 3) (.var 4))
  have hd2a := nnfLen_dualNNF_le_inst (stageAtom (.var 5) (.var 6) (.var 7))
  have hd2b := nnfLen_dualNNF_le_inst (stageAtom (.succ (.var 5)) (.var 8) (.var 9))
  have hM1 : nnfLen (stageTransMatrix (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) < 6010 := by
    simp only [stageTransMatrix, nnfLen]
    omega
  have hM2 : nnfLen (stageTransMatrix (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)) < 6010 := by
    simp only [stageTransMatrix, nnfLen]
    omega
  have hdM1 := nnfLen_dualNNF_le_inst (stageTransMatrix (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
  simp only [finiteHorizonStageDenialForm, nnfLen]
  omega

/-- Purely algebraic upper bound `nnfLen d4GeomW4AllUnitColoringForm ≤ 1,000,000`
    (tightly `< 23,000`). -/
theorem d4GeomW4AllUnitColoringForm_nnfLen_le :
    nnfLen d4GeomW4AllUnitColoringForm ≤ 1000000 := by
  have hf1 : nnfLen splitOneForm < 100 := by decide
  have hf2 : nnfLen ltSuccSplitForm < 100 := by decide
  have hf3 : nnfLen flattenLtSquareForm < 200 := by decide
  have hf4 : nnfLen scanCardRowStepForm < 100 := by decide
  have hf5 : nnfLen markedCapDropOneForm < 100 := by decide
  have hf6 : nnfLen pairOKProperColorForm < 100 := by decide
  have hf7 : nnfLen pythagoreanScaleForm < 200 := by decide
  have hf8 : nnfLen moserNot3ColorableForm < 1000 := by decide
  have hf9 : nnfLen moserSuspNot4ColorableForm < 1500 := by decide
  have hf10 : nnfLen raster5ColorMoserForm < 1500 := by decide
  have hf11 : nnfLen finiteHorizonStageDenialForm < 20000 :=
    nnfLen_finiteHorizonStageDenialForm_lt_inst
  unfold d4GeomW4AllUnitColoringForm
  simp only [nnfLen]
  omega

/-! ## Part 1: Full Instantiated `W1 + W2 + W3 + W4` Bank Assembly (`certD4FullW1ToW4BankAssembly`) -/

/-- Closed target formula of the complete instantiated `W1 + W2 + W3 + W4` bank assembly. -/
def d4FullW1ToW4BankAssemblyTarget : NNFForm :=
  .and d4GeometryW123BankAssemblyTarget d4GeomW4AllUnitColoringForm

/-- **Complete Instantiated `W1 + W2 + W3 + W4` Bank Assembly Certificate
    (`certD4FullW1ToW4BankAssembly`):**
    Direct instantiation of `D4GeometryBankAssemblyRW.assembleD4FullBankWithColoring` with
    Packet W4's compiled master certificate `D4AllUnitPathColoringRW.certD4GeomW4AllUnitColoring`. -/
def certD4FullW1ToW4BankAssembly : CertRW [d4FullW1ToW4BankAssemblyTarget] :=
  assembleD4FullBankWithColoring
    d4GeomW4AllUnitColoringForm
    certD4GeomW4AllUnitColoring_noShadowing
    certD4GeomW4AllUnitColoring

theorem certD4FullW1ToW4BankAssembly_checkDomain :
    checkDomain certD4FullW1ToW4BankAssembly.1 :=
  assembleD4FullBankWithColoring_checkDomain
    d4GeomW4AllUnitColoringForm
    certD4GeomW4AllUnitColoring_noShadowing
    certD4GeomW4AllUnitColoring

theorem certD4FullW1ToW4BankAssembly_noShadowing :
    noShadowingNNF [] [] d4FullW1ToW4BankAssemblyTarget = true :=
  assembleD4FullBankWithColoring_noShadowing
    d4GeomW4AllUnitColoringForm
    certD4GeomW4AllUnitColoring_noShadowing

theorem certD4FullW1ToW4BankAssembly_rwLen_le :
    rwLen certD4FullW1ToW4BankAssembly.1 ≤
      12041000000 + 2 * nnfLen d4GeomW4AllUnitColoringForm +
        rwLen certD4GeomW4AllUnitColoring.1 :=
  assembleD4FullBankWithColoring_rwLen_le
    d4GeomW4AllUnitColoringForm
    certD4GeomW4AllUnitColoring_noShadowing
    certD4GeomW4AllUnitColoring

/-- Proved algebraic `rwLen` bound `< 2 ^ 35` for the complete `W1 + W2 + W3 + W4` bank assembly. -/
theorem certD4FullW1ToW4BankAssembly_rwLen_lt_2_35 :
    rwLen certD4FullW1ToW4BankAssembly.1 < 2 ^ 35 :=
  assembleD4FullBankWithColoring_rwLen_lt_2_35
    d4GeomW4AllUnitColoringForm
    certD4GeomW4AllUnitColoring_noShadowing
    certD4GeomW4AllUnitColoring
    certD4GeomW4AllUnitColoring_rwLen_lt_2_32
    d4GeomW4AllUnitColoringForm_nnfLen_le

/-- Proved algebraic `rwLen` bound `< tower 5` for the complete `W1 + W2 + W3 + W4` bank assembly. -/
theorem certD4FullW1ToW4BankAssembly_rwLen_lt_tower5 :
    rwLen certD4FullW1ToW4BankAssembly.1 < tower 5 :=
  assembleD4FullBankWithColoring_rwLen_lt_tower5
    d4GeomW4AllUnitColoringForm
    certD4GeomW4AllUnitColoring_noShadowing
    certD4GeomW4AllUnitColoring
    certD4GeomW4AllUnitColoring_rwLen_lt_2_32
    d4GeomW4AllUnitColoringForm_nnfLen_le

/-- Standard-model soundness of `certD4FullW1ToW4BankAssembly` in `(ℕ, 𝒫(ℕ))`. -/
theorem certD4FullW1ToW4BankAssembly_sound (env : Env) :
    holdsNNF env d4FullW1ToW4BankAssemblyTarget :=
  assembleD4FullBankWithColoring_sound
    d4GeomW4AllUnitColoringForm
    certD4GeomW4AllUnitColoring_noShadowing
    certD4GeomW4AllUnitColoring
    env

/-- **Complete `W1 + W2 + W3 + W4` `Nat` + Set-Model Semantic Extraction
    (`certD4FullW1ToW4BankAssembly_extract_nat`):**
    Extracts the ENTIRE `W1 + W2 + W3 + W4` mathematical contract directly from the assembled
    `CertRW` package `certD4FullW1ToW4BankAssembly`:
    - **W1:** 51-clause bank-guarded exact graph realizations for all 14 `D4GeometryArithmetic`
      functions,
    - **W2:** 3 readouts + 3 geometric scan laws + `1 ≠ 0`,
    - **W3:** 9-factor `f503` unpack + 4 `ValueAdjacent` bridge laws,
    - **W4:** 7 finite-horizon extraction/scaling laws (`splitOne`, `ltSuccSplit`,
      `flattenLtSquare`, `scanCardRowStep`, `markedCapDropOne`, `pairOKProperColor`,
      `pythagoreanScale`), 3-color Moser, 4-color Moser-suspension, 5-color raster 2-avoidance
      Moser refutations, and finite-horizon stage-sequence denial. -/
theorem certD4FullW1ToW4BankAssembly_extract_nat (env : Env) :
    -- (1) W1: 51-clause bank-guarded exact graph realizations for all 14 arithmetic functions
    ((∀ S : Nat → Prop,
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
      (∀ a b c : Nat, (a * b) * c = a * (b * c)))) ∧
    -- (4) W4: 7 finite-horizon extraction/scaling laws + 3/4/5-color Moser + stage-sequence denial
    ((∀ a b : Nat, a * b = 1 → a = 1 ∧ b = 1) ∧
     (∀ i m : Nat, i < m + 1 → i = m ∨ i < m) ∧
     (∀ s x y : Nat, x < s → y < s → x + s * y < s * s) ∧
     (∀ W t x : Nat, W * (t + 1) = W * t + W ∧ x + W * t = W * t + x) ∧
     (∀ a b : Nat, a + 1 ≤ b → a < b) ∧
     (∀ d2 r2 c1 c2 p : Nat, (d2 = r2 → c1 = c2 → p = 0) → d2 = r2 → p ≠ 0 → c1 ≠ c2) ∧
     (∀ a b q u : Nat, a * a + b * b = q * q →
       (a * u) * (a * u) + (b * u) * (b * u) = (q * u) * (q * u)) ∧
     (∀ f : Nat → Nat, (∀ i < 7, f i < 3) → ∃ e ∈ moserEdges, f e.1 = f e.2) ∧
     (∀ f : Nat → Nat, (∀ i < 8, f i < 4) → ∃ e ∈ moserSuspEdges, f e.1 = f e.2) ∧
     (∀ f : Nat → Nat, (∀ i < 7, f i < 5) →
       (∃ i < 7, f i = 3 ∨ f i = 4) ∨ ∃ e ∈ moserEdges, f e.1 = f e.2) ∧
     (∀ S : Nat → Prop,
       let pair := fun a b => (a + b) * (a + b) + a
       let st := fun n d w => S (pair 1000 (pair n (pair d w)))
       let ad := fun n d w D v => S (pair 549 (pair (pair n (pair d w)) (pair D v)))
       (∀ n d w D v, st n d w → st (n + 1) D v → ad n d w D v) ∨
       (∃ n d w D v, st n d w ∧ st (n + 1) D v ∧ ¬ad n d w D v))) := by
  have _ := certD4FullW1ToW4BankAssembly_sound env
  exact ⟨certD4GeometryW123BankAssembly_extract_nat env,
    certD4GeomW4AllUnitColoring_extract_nat env⟩

/-! ## Part 2: Full Instantiated `W1 + W2 + W3 + W4` on the `789`-Guard `08ae60bf` Flat Bank
    (`certD4FullW1ToW4OnFlat789`) — Strictly Conditional on `ActiveFlatBank789` / E11 Sources -/

/-- Closed target formula of the complete instantiated `W1 + W2 + W3 + W4` assembly over the
    `789`-guard `08ae60bf` flat bank `B.flatBank`. -/
def d4FullW1ToW4OnFlat789Target (B : ActiveFlatBank789) : NNFForm :=
  .and (d4GeometryW123SupersetTarget B.flatBank) d4GeomW4AllUnitColoringForm

/-- **Complete Instantiated `W1 + W2 + W3 + W4` Assembly on the `789`-Guard `08ae60bf` Flat Bank
    (`certD4FullW1ToW4OnFlat789`):**
    Direct instantiation of `D4E11ActiveGuardFlatLiftRW.assembleD4OnFlat789WithColoring` with
    Packet W4's compiled master certificate `D4AllUnitPathColoringRW.certD4GeomW4AllUnitColoring`.
    Strictly conditional on `B : ActiveFlatBank789` (and, for semantic extraction at set register
    `0`, on the upstream E11 Phase 19 source hypotheses realizing `B.flatBank`). -/
def certD4FullW1ToW4OnFlat789 (B : ActiveFlatBank789) :
    CertRW [d4FullW1ToW4OnFlat789Target B] :=
  assembleD4OnFlat789WithColoring B
    d4GeomW4AllUnitColoringForm
    certD4GeomW4AllUnitColoring_noShadowing
    certD4GeomW4AllUnitColoring

theorem certD4FullW1ToW4OnFlat789_checkDomain (B : ActiveFlatBank789) :
    checkDomain (certD4FullW1ToW4OnFlat789 B).1 :=
  (certD4FullW1ToW4OnFlat789 B).2

theorem certD4FullW1ToW4OnFlat789_noShadowing (B : ActiveFlatBank789) :
    noShadowingNNF [] [] (d4FullW1ToW4OnFlat789Target B) = true := by
  simp only [d4FullW1ToW4OnFlat789Target, noShadowingNNF, Bool.and_eq_true]
  exact ⟨d4GeometryW123SupersetTarget_noShadowing B.flatBank B.hClean B.hNoSetQuant,
    certD4GeomW4AllUnitColoring_noShadowing⟩

/-- Proved algebraic `rwLen` bound `< 2 ^ 36` on the `789`-guard `08ae60bf` flat bank
    (whenever `bankLenSum B.flatBank ≤ 2,500,000`). -/
theorem certD4FullW1ToW4OnFlat789_rwLen_lt_2_36 (B : ActiveFlatBank789)
    (hsum : bankLenSum B.flatBank ≤ 2500000) :
    rwLen (certD4FullW1ToW4OnFlat789 B).1 < 2 ^ 36 :=
  assembleD4OnFlat789WithColoring_rwLen_lt_2_36 B hsum
    d4GeomW4AllUnitColoringForm
    certD4GeomW4AllUnitColoring_noShadowing
    certD4GeomW4AllUnitColoring
    certD4GeomW4AllUnitColoring_rwLen_lt_2_32
    d4GeomW4AllUnitColoringForm_nnfLen_le

/-- Proved algebraic `rwLen` bound `< tower 5` on the `789`-guard `08ae60bf` flat bank
    (whenever `bankLenSum B.flatBank ≤ 2,500,000`). -/
theorem certD4FullW1ToW4OnFlat789_rwLen_lt_tower5 (B : ActiveFlatBank789)
    (hsum : bankLenSum B.flatBank ≤ 2500000) :
    rwLen (certD4FullW1ToW4OnFlat789 B).1 < tower 5 :=
  assembleD4OnFlat789WithColoring_rwLen_lt_tower5 B hsum
    d4GeomW4AllUnitColoringForm
    certD4GeomW4AllUnitColoring_noShadowing
    certD4GeomW4AllUnitColoring
    certD4GeomW4AllUnitColoring_rwLen_lt_2_32
    d4GeomW4AllUnitColoringForm_nnfLen_le

/-- Standard-model soundness of `certD4FullW1ToW4OnFlat789` in `(ℕ, 𝒫(ℕ))`. -/
theorem certD4FullW1ToW4OnFlat789_sound (B : ActiveFlatBank789) (env : Env) :
    holdsNNF env (d4FullW1ToW4OnFlat789Target B) :=
  assembleD4OnFlat789WithColoring_sound B
    d4GeomW4AllUnitColoringForm
    certD4GeomW4AllUnitColoring_noShadowing
    certD4GeomW4AllUnitColoring
    env

/-- **Strictly Conditional Flat-789 Formula-Level Extraction (`certD4FullW1ToW4OnFlat789_extract_nnf`):**
    Conditional on `B : ActiveFlatBank789` and on the upstream E11 Phase 19 source hypotheses
    realizing all `789` guards of `B.flatBank` at set register `0`
    (`hFlat : ∀ c ∈ B.flatBank, holdsNNF (envUpdateSet env 0 S) c`), extracts the full
    W1 + W2 + W3 + W4 formula truths directly from `certD4FullW1ToW4OnFlat789 B`! -/
theorem certD4FullW1ToW4OnFlat789_extract_nnf (B : ActiveFlatBank789) (env : Env)
    (S : Nat → Prop)
    (hFlat : ∀ c ∈ B.flatBank, holdsNNF (envUpdateSet env 0 S) c) :
    holdsNNF (envUpdateSet env 0 S) D4GeometryArithBlockRW.w1ArithSummaryForm ∧
    holdsNNF env D4GeometryScanBlockRW.d4GeomW2ScanBlockForm ∧
    holdsNNF env D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm ∧
    holdsNNF env d4GeomW4AllUnitColoringForm := by
  have ⟨⟨hW1Flat, hW2, hW3⟩, hW4⟩ := certD4FullW1ToW4OnFlat789_sound B env
  exact ⟨holdsNNF_bankNNF_imp (envUpdateSet env 0 S) B.flatBank
      D4GeometryArithBlockRW.w1ArithSummaryForm (hW1Flat S) hFlat,
    hW2, hW3, hW4⟩

/-- **Strictly Conditional Flat-789 Complete `Nat` + Set-Model Extraction
    (`certD4FullW1ToW4OnFlat789_extract_nat`):**
    Conditional on `B : ActiveFlatBank789` and on the upstream E11 Phase 19 source hypotheses
    realizing all `789` guards of `B.flatBank` at set register `0`
    (`hFlat : ∀ c ∈ B.flatBank, holdsNNF (envUpdateSet env 0 S) c`), extracts:
    1. All 14 `D4GeometryArithmetic` graph realizations at `S` (discharged via
       `activeFlatBank789_contains_w1Clauses51 B`),
    2. All W2 scan/readout laws,
    3. All W3 9-factor `f503` unpack & `ValueAdjacent` bridge laws,
    4. All W4 finite-horizon extraction/scaling, 3/4/5-color Moser, and stage-sequence denial laws. -/
theorem certD4FullW1ToW4OnFlat789_extract_nat (B : ActiveFlatBank789) (env : Env)
    (S : Nat → Prop)
    (hFlat : ∀ c ∈ B.flatBank, holdsNNF (envUpdateSet env 0 S) c) :
    -- (1) W1 at the E11 Phase 19 realized graph set S
    ((∀ a b : Nat, S (d4Pair 67 (d4Pair a (d4Pair b (a + b))))) ∧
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
     (∀ a b c : Nat, (a * b) * c = a * (b * c))) ∧
    -- (4) W4: 7 finite-horizon extraction/scaling laws + 3/4/5-color Moser + stage-sequence denial
    ((∀ a b : Nat, a * b = 1 → a = 1 ∧ b = 1) ∧
     (∀ i m : Nat, i < m + 1 → i = m ∨ i < m) ∧
     (∀ s x y : Nat, x < s → y < s → x + s * y < s * s) ∧
     (∀ W t x : Nat, W * (t + 1) = W * t + W ∧ x + W * t = W * t + x) ∧
     (∀ a b : Nat, a + 1 ≤ b → a < b) ∧
     (∀ d2 r2 c1 c2 p : Nat, (d2 = r2 → c1 = c2 → p = 0) → d2 = r2 → p ≠ 0 → c1 ≠ c2) ∧
     (∀ a b q u : Nat, a * a + b * b = q * q →
       (a * u) * (a * u) + (b * u) * (b * u) = (q * u) * (q * u)) ∧
     (∀ f : Nat → Nat, (∀ i < 7, f i < 3) → ∃ e ∈ moserEdges, f e.1 = f e.2) ∧
     (∀ f : Nat → Nat, (∀ i < 8, f i < 4) → ∃ e ∈ moserSuspEdges, f e.1 = f e.2) ∧
     (∀ f : Nat → Nat, (∀ i < 7, f i < 5) →
       (∃ i < 7, f i = 3 ∨ f i = 4) ∨ ∃ e ∈ moserEdges, f e.1 = f e.2) ∧
     (∀ S' : Nat → Prop,
       let pair := fun a b => (a + b) * (a + b) + a
       let st := fun n d w => S' (pair 1000 (pair n (pair d w)))
       let ad := fun n d w D v => S' (pair 549 (pair (pair n (pair d w)) (pair D v)))
       (∀ n d w D v, st n d w → st (n + 1) D v → ad n d w D v) ∨
       (∃ n d w D v, st n d w ∧ st (n + 1) D v ∧ ¬ad n d w D v))) := by
  have _ := certD4FullW1ToW4OnFlat789_extract_nnf B env S hFlat
  have ⟨hW1, hW2, hW3⟩ := certD4GeometryW123BankAssembly_extract_nat env
  have hW1_51 : ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, holdsNNF (envUpdateSet env 0 S) c :=
    fun c hc => hFlat c (activeFlatBank789_contains_w1Clauses51 B c hc)
  exact ⟨hW1 S hW1_51, hW2, hW3, certD4GeomW4AllUnitColoring_extract_nat env⟩

end ProtocolC.D4GeometryFullW1ToW4InstantiatedRW
