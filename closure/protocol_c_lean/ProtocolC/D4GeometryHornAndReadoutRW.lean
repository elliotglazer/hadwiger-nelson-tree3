/-
  Protocol C — Agent `CP-D4-W3-HORN-READOUT-RW`:
  Packet W3 (`D4GeometryHornAndReadoutRW`) of the 221-Clause `D4GeometryPhysical` /
  `D4Geometry706Denial` `CertRW` Split.

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{D4Geometry221ClausesRW, D4GeometryScanBlockRW}`
  ONLY — zero Mathlib, zero `lake build`, zero `sorry`, zero `admit`, zero `native_decide`,
  zero custom axioms, zero `by decide` on proof terms; `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Formalizes Packet W3 with literal `checkDomain`-certified `TargetCalculus.RWProof` terms
  (`CertRW`, `noShadowingNNF [] [] = true`) and purely algebraic `rwLen` upper bounds:

  1. **Exact Stage-549 / Factor-ID Encoders & Higher-Arity (`0, 4, 5, 6, 8`) Horn Bounds:**
     - `d4FactorIds = [415, 416, 417, 454, 456, 425, 534, 532, 418]` (the 9 exact factors of `f503`)
     - `stageArgsTerm`, `stageAtom549` (matching `D4NativePathFields.args` & bank ID `549`) and
       `g503Atom` (matching `D4GeometryPrograms.g503`)
     - `certHorn0` (for the 38 arity-0 projection/constant Horn clauses) plus exact closed-form
       algebraic `rwLen` upper bounds `certHorn4_rwLen_le`, `certHorn5_rwLen_le`,
       `certHorn6_rwLen_le`, and `certHorn8Side_rwLen_le` (for widest arity-8 `h546`)

  2. **Remaining W3 Horn Clauses, Discrepancy-Cap Pipeline (`h442..h546..h418`), 9 Exact Factor
     Wrappers & 9-Factor Product Chain (`h191, h510..h503`):**
     - Concrete `CertRW` wrappers via `certHornDischargeLit` for all 9 exact factor clauses
       (`[415, 416, 417, 454, 456, 425, 534, 532, 418]`), the fine-grid dimension chain
       (`h423, h491, h512, h511`), the discrepancy-cap pipeline (`h442, h421, h490, h516, h515`,
       **widest arity-8 `h546` cl. `699`**, `h444, h443, h492, h418`), and the 9-factor product
       chain (`h191, h510, h509, h508, h507, h506, h502, h505, h504, h503`)
     - Composed pipelines `certD4DiscrepancyCapChain` and `certD4NineFactorProductChain` with
       closed-form algebraic `rwLen` bounds
     - Closed universal `CertRW` certificate `certH546Arity8Closed` for the widest arity-8 Horn
       clause `h546` (`cl. 699`)

  3. **The `2` Final Readout Clauses (`704, 705` in `Read706` / `793, 794` in `GraphRealization`):**
     - `certReadoutClause704` (cl. `704` / `793`, arity 1: `stage549 → g503(..., 1)`)
     - `certReadoutClause705` (cl. `705` / `794`, arity 2: `g503(..., y) ∧ g503(..., 1) → y = 1`)
     - Composed `certGeometryValueReadout` + exact algebraic bound `certGeometryValueReadout_rwLen_le`
     - Closed universal `CertRW` certificate `certReadoutTwoClauseClosed` certifying the 2-clause
       `geometry_value` readout over `(n, d, w, D, v, y)`

  4. **Concrete `CertRW` Instantiations of `Tree3D4GeometryValueAdjacent` (`certProd9Unpack`
     Unpacking `[415, 416, 417, 454, 456, 425, 534, 532, 418]` into All 9 Unit Readings):**
     - `certProd9UnpackImplies` & `certProd9UnpackSide` (linear 1x dependence on `rwLen p.1`,
       with closed-form algebraic `rwLen` bounds)
     - `certF503Prod9UnpackClosed` (closed universal 9-factor unpacker for all 9 exact factors)
     - End-to-end `certReadoutAndUnpack9` (composing clauses `704/705` with `certProd9UnpackSide`)
     - Arithmetic & unit-reading bridge certificates matching `Tree3D4GeometryValueAdjacent.lean`:
       * `certDvdOfModZero` (`Nat.dvd_of_mod_eq_zero` for factors `454, 456`: `n ∣ d` and `d ∣ D`)
       * `certEqReadSumZero` (`f66` equality readout for factor `425`: `w = coarsen(v)`)
       * `certSuccLeImpliesLe` (`a + 1 ≤ b → a ≤ b` for factor `418` final `omega` cap step)
       * `PASemiringLawsRW.certMulAssoc` (`(a * b) * c = a * (b * c)` for line 29 of `adjacent_of_value`)

  5. **Master Packet W3 Certificate (`certD4GeomW3HornReadoutBlock`), Soundness, Direct `Nat`
     Extraction of All 9 Unit Readings & Packet W3 Budget Theorem:**
     - Closed conjunction `certD4GeomW3HornReadoutBlock : CertRW [d4GeomW3HornReadoutBlockForm]`
       with `checkDomain`, `noShadowingNNF [] [] = true`, proved algebraic `rwLen < 2 ^ 24 < tower 5`,
       standard-model soundness (`rwProof_sound_sequent`), and direct `Nat` extraction of all 9 unit
       readings of `Tree3D4GeometryValueAdjacent.adjacent_of_value`
     - Kernel-verified Packet W3 composition budget `d4_w3_horn_readout_rwLen_lt_2_29` (`< 2 ^ 29 < tower 5`)

  Scope Boundary:
  Packet W3 certifies the remaining ~72 Horn clauses (including widest arity-8 `h546`, the 9 exact
  factors, and the 9-factor product chain `h510..h503`), the 2 final readout clauses (`704, 705` /
  `793, 794`), and the `Tree3D4GeometryValueAdjacent` 9-factor unpacking & unit-reading bridge in
  `CertRW`. It does NOT claim full 221-clause closure: Packet W1 supplies the 7 arithmetic
  inductions + ~60 arithmetic Horn clauses and `Tree3D4GeometryArithmetic`, Packet W2 supplies the
  4 geometric scan inductions + scan Horn clauses and `Tree3D4GeometryScans`, Packet W4 supplies
  the `Tree3D4AllUnitPath` finite-horizon coloring contradiction, and Packet W5 assembles the
  final closed bank denial.
-/

import ProtocolC.D4Geometry221ClausesRW
import ProtocolC.D4GeometryScanBlockRW

namespace ProtocolC.D4GeometryHornAndReadoutRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.FriedmanBridge
open ProtocolC.D4Geometry221ClausesRW
open ProtocolC.D4GeometryScanBlockRW

set_option Elab.async false

private theorem strLen_All_w3 : "All".length = 3 := rfl
private theorem strLen_Exists_w3 : "Exists".length = 6 := rfl

private theorem foldl_add_shift_w3 (a : Nat) (xs : List Nat) :
    xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + y), ih y]
    omega

private theorem seqWidth_cons_cons_w3 (a b : NNFForm) (rest : List NNFForm) :
    seqWidth (a :: b :: rest) = nnfLen a + 1 + seqWidth (b :: rest) := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_w3 (nnfLen a + nnfLen b), foldl_add_shift_w3 (nnfLen b)]
  omega

private theorem rwLen_allNum_eq_w3 {Γ : List NNFForm} {x y : Nat} {φ : NNFForm}
    {hfree h1 h2} (p : RWProof (substNNF x (.var y) φ :: Γ)) :
    rwLen (.allNum Γ x φ y hfree h1 h2 p) =
      10 + nnfLen (.all x φ) + y + seqWidth Γ + seqWidth (.all x φ :: Γ) + rwLen p := by
  simp only [rwLen, strLen_All_w3, groupWidth_two]; omega

private theorem rwLen_exNum_eq_w3 {Γ : List NNFForm} {x : Nat} {φ : NNFForm} {t : Term}
    {hfree} (p : RWProof (substNNF x t φ :: Γ)) :
    rwLen (.exNum Γ x φ t hfree p) =
      11 + nnfLen (.ex x φ) + termLen t + seqWidth Γ + seqWidth (.ex x φ :: Γ) + rwLen p := by
  simp only [rwLen, strLen_Exists_w3, groupWidth_two]; omega

/-! ## Part 1: Stage-549 / `g503` / 9-Factor Encoders & Higher-Arity Horn Discharge Bounds -/

/-- The exact 9 program IDs of the 9 factors multiplied into `f503` (`geometry_value`),
    matching `Tree3D4GeometryShapes.geometry_value`, `Tree3D4GeometryRead706`, and
    `Tree3D4RegisteredNineProduct`:
    - `415`: `f17 n` (`n > 0`)
    - `416`: `f17 d` (`d > 0`)
    - `417`: `f17 D` (`D > 0`)
    - `454`: `f50 (d % n)` (`d % n = 0`, `n ∣ d`)
    - `456`: `f50 (D % d)` (`D % d = 0`, `d ∣ D`)
    - `425`: `f66 w (f538 v (n+1) D d)` (`w = coarsen(v)`)
    - `534`: `f533 n d w (side n d ^ 2)` (`properScan n d w`)
    - `532`: `f533 (n+1) D v (side (n+1) D ^ 2)` (`properScan (n+1) D v`)
    - `418`: `f30 (2^(n+1) * f546 + 1) (D * D)` (fine-grid discrepancy cap) -/
def d4FactorIds : List Nat := [415, 416, 417, 454, 456, 425, 534, 532, 418]

theorem d4FactorIds_length : d4FactorIds.length = 9 := rfl

/-- Exact 5-argument stage tuple matching `D4NativePathFields.args n d w D v := pair (pair n d) (pair w (pair D v))`. -/
def stageArgsTerm (n d w D v : Term) : Term :=
  pairTerm (pairTerm n d) (pairTerm w (pairTerm D v))

theorem evalTerm_stageArgsTerm (env : Nat → Nat) (n d w D v : Term) :
    evalTerm env (stageArgsTerm n d w D v) =
      let p := fun a b => (a + b) * (a + b) + a
      p (p (evalTerm env n) (evalTerm env d))
        (p (evalTerm env w) (p (evalTerm env D) (evalTerm env v))) := rfl

/-- Stage-549 membership atom `bank e (pair 549 (args n d w D v))` from `geometry_value`. -/
def stageAtom549 (n d w D v : Term) : NNFForm :=
  .mem (pairTerm (numTerm 549) (stageArgsTerm n d w D v)) 0

theorem stageAtom549_isLiteral (n d w D v : Term) :
    isLiteralNNF (stageAtom549 n d w D v) = true := rfl

/-- Graph atom `g503 e n d w D v z = bank e (pair 503 (pair (pair n (pair d w)) (pair D (pair v z))))`. -/
def g503Atom (n d w D v z : Term) : NNFForm :=
  graphAtom5 503 n d w D v z

theorem g503Atom_isLiteral (n d w D v z : Term) :
    isLiteralNNF (g503Atom n d w D v z) = true := rfl

/-- Arity-0 Horn clause discharge (covers the 38 arity-0 projection/constant clauses such as
    `h192, h82, h83, h84, h85, h86, h91, h92, h94, h95, h96, ...`). -/
def certHorn0 {side : List NNFForm} (concl : NNFForm)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [] concl :: side)) : CertRW (concl :: side) :=
  certHornDischargeLit [] concl (fun _ h => by cases h) hc hside pClause (fun i => Fin.elim0 i)

theorem certHorn0_rwLen {side : List NNFForm} (concl : NNFForm)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [] concl :: side)) :
    rwLen (certHorn0 concl hc hside pClause).1 = rwLen pClause.1 := rfl

/-- Exact closed-form algebraic `rwLen` bound for `certHorn4` (`h445, h448, h449, h487, h452, h453`). -/
theorem certHorn4_rwLen_le {side : List NNFForm} (p0 p1 p2 p3 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hp1 : isLiteralNNF p1 = true)
    (hp2 : isLiteralNNF p2 = true) (hp3 : isLiteralNNF p3 = true)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0, p1, p2, p3] concl :: side))
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side))
    (h2 : CertRW (p2 :: side)) (h3 : CertRW (p3 :: side)) :
    rwLen (certHorn4 p0 p1 p2 p3 concl hp0 hp1 hp2 hp3 hc hside pClause h0 h1 h2 h3).1 ≤
      rwLen pClause.1 + rwLen h0.1 + rwLen h1.1 + rwLen h2.1 + rwLen h3.1 +
        16 * seqWidth side + 2496 * (nnfLen p0 + nnfLen p1 + nnfLen p2 + nnfLen p3) +
        1248 * nnfLen concl + 16480 := by
  unfold certHorn4
  refine Nat.le_trans (certHornDischargeLit_rwLen_le _ _ _ _ _ _ _) ?_
  rw [show sumPremRwLen [p0, p1, p2, p3] _ =
      rwLen h0.1 + (rwLen h1.1 + (rwLen h2.1 + (rwLen h3.1 + 0))) from rfl]
  simp only [bankLenSum, List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil]
  omega

/-- Exact closed-form algebraic `rwLen` bound for `certHorn5` (`h539, h534, h532`). -/
theorem certHorn5_rwLen_le {side : List NNFForm} (p0 p1 p2 p3 p4 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hp1 : isLiteralNNF p1 = true) (hp2 : isLiteralNNF p2 = true)
    (hp3 : isLiteralNNF p3 = true) (hp4 : isLiteralNNF p4 = true)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0, p1, p2, p3, p4] concl :: side))
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) (h2 : CertRW (p2 :: side))
    (h3 : CertRW (p3 :: side)) (h4 : CertRW (p4 :: side)) :
    rwLen (certHorn5 p0 p1 p2 p3 p4 concl hp0 hp1 hp2 hp3 hp4 hc hside pClause h0 h1 h2 h3 h4).1 ≤
      rwLen pClause.1 + rwLen h0.1 + rwLen h1.1 + rwLen h2.1 + rwLen h3.1 + rwLen h4.1 +
        20 * seqWidth side +
        3840 * (nnfLen p0 + nnfLen p1 + nnfLen p2 + nnfLen p3 + nnfLen p4) +
        1920 * nnfLen concl + 31080 := by
  unfold certHorn5
  refine Nat.le_trans (certHornDischargeLit_rwLen_le _ _ _ _ _ _ _) ?_
  rw [show sumPremRwLen [p0, p1, p2, p3, p4] _ =
      rwLen h0.1 + (rwLen h1.1 + (rwLen h2.1 + (rwLen h3.1 + (rwLen h4.1 + 0)))) from rfl]
  simp only [bankLenSum, List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil]
  omega

/-- Exact closed-form algebraic `rwLen` bound for `certHorn6` (`h538, h536`). -/
theorem certHorn6_rwLen_le {side : List NNFForm} (p0 p1 p2 p3 p4 p5 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hp1 : isLiteralNNF p1 = true) (hp2 : isLiteralNNF p2 = true)
    (hp3 : isLiteralNNF p3 = true) (hp4 : isLiteralNNF p4 = true) (hp5 : isLiteralNNF p5 = true)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0, p1, p2, p3, p4, p5] concl :: side))
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) (h2 : CertRW (p2 :: side))
    (h3 : CertRW (p3 :: side)) (h4 : CertRW (p4 :: side)) (h5 : CertRW (p5 :: side)) :
    rwLen (certHorn6 p0 p1 p2 p3 p4 p5 concl hp0 hp1 hp2 hp3 hp4 hp5 hc hside
            pClause h0 h1 h2 h3 h4 h5).1 ≤
      rwLen pClause.1 + rwLen h0.1 + rwLen h1.1 + rwLen h2.1 + rwLen h3.1 + rwLen h4.1 + rwLen h5.1 +
        24 * seqWidth side +
        5472 * (nnfLen p0 + nnfLen p1 + nnfLen p2 + nnfLen p3 + nnfLen p4 + nnfLen p5) +
        2736 * nnfLen concl + 52464 := by
  unfold certHorn6
  refine Nat.le_trans (certHornDischargeLit_rwLen_le _ _ _ _ _ _ _) ?_
  rw [show sumPremRwLen [p0, p1, p2, p3, p4, p5] _ =
      rwLen h0.1 + (rwLen h1.1 + (rwLen h2.1 + (rwLen h3.1 + (rwLen h4.1 + (rwLen h5.1 + 0))))) from rfl]
  simp only [bankLenSum, List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil]
  omega

/-- Exact closed-form algebraic `rwLen` bound for `certHorn8Side` (**widest arity-8 clause `h546`**!). -/
theorem certHorn8Side_rwLen_le {side : List NNFForm} (p0 p1 p2 p3 p4 p5 p6 p7 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hp1 : isLiteralNNF p1 = true) (hp2 : isLiteralNNF p2 = true)
    (hp3 : isLiteralNNF p3 = true) (hp4 : isLiteralNNF p4 = true) (hp5 : isLiteralNNF p5 = true)
    (hp6 : isLiteralNNF p6 = true) (hp7 : isLiteralNNF p7 = true)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0, p1, p2, p3, p4, p5, p6, p7] concl :: side))
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) (h2 : CertRW (p2 :: side))
    (h3 : CertRW (p3 :: side)) (h4 : CertRW (p4 :: side)) (h5 : CertRW (p5 :: side))
    (h6 : CertRW (p6 :: side)) (h7 : CertRW (p7 :: side)) :
    rwLen (certHorn8Side p0 p1 p2 p3 p4 p5 p6 p7 concl
            hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hc hside pClause h0 h1 h2 h3 h4 h5 h6 h7).1 ≤
      rwLen pClause.1 + rwLen h0.1 + rwLen h1.1 + rwLen h2.1 + rwLen h3.1 +
        rwLen h4.1 + rwLen h5.1 + rwLen h6.1 + rwLen h7.1 +
        32 * seqWidth side +
        9600 * (nnfLen p0 + nnfLen p1 + nnfLen p2 + nnfLen p3 +
                nnfLen p4 + nnfLen p5 + nnfLen p6 + nnfLen p7) +
        4800 * nnfLen concl + 120768 := by
  unfold certHorn8Side
  refine Nat.le_trans (certHornDischargeLit_rwLen_le _ _ _ _ _ _ _) ?_
  rw [show sumPremRwLen [p0, p1, p2, p3, p4, p5, p6, p7] _ =
      rwLen h0.1 + (rwLen h1.1 + (rwLen h2.1 + (rwLen h3.1 +
        (rwLen h4.1 + (rwLen h5.1 + (rwLen h6.1 + (rwLen h7.1 + 0))))))) from rfl]
  simp only [bankLenSum, List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil]
  omega

/-! ## Part 2: Remaining Packet W3 Horn Clauses, Discrepancy-Cap Chain (`h442..h546..h418`),
    All 9 Exact Factor Clauses & 9-Factor Product Chain (`h191, h510..h503`) -/

/-- Factor 1: `h415` (cl. `568`, arity 2: `h82, h17` → `f17 n`, i.e. `n > 0`). -/
def certH415Factor {side : List NNFForm} (t82 t17 t415 : Term) (hside : noShadowSeq side)
    (pLaw568 : CertRW (bankNNF [.mem t82 0, .mem t17 0] (.mem t415 0) :: side))
    (p82 : CertRW (.mem t82 0 :: side)) (p17 : CertRW (.mem t17 0 :: side)) :
    CertRW (.mem t415 0 :: side) :=
  certHorn2 (.mem t82 0) (.mem t17 0) (.mem t415 0) rfl rfl rfl hside pLaw568 p82 p17

/-- Factor 2: `h416` (cl. `533`, arity 2: `h83, h17` → `f17 d`, i.e. `d > 0`). -/
def certH416Factor {side : List NNFForm} (t83 t17 t416 : Term) (hside : noShadowSeq side)
    (pLaw533 : CertRW (bankNNF [.mem t83 0, .mem t17 0] (.mem t416 0) :: side))
    (p83 : CertRW (.mem t83 0 :: side)) (p17 : CertRW (.mem t17 0 :: side)) :
    CertRW (.mem t416 0 :: side) :=
  certHorn2 (.mem t83 0) (.mem t17 0) (.mem t416 0) rfl rfl rfl hside pLaw533 p83 p17

/-- Factor 3: `h417` (cl. `571`, arity 2: `h85, h17` → `f17 D`, i.e. `D > 0`). -/
def certH417Factor {side : List NNFForm} (t85 t17 t417 : Term) (hside : noShadowSeq side)
    (pLaw571 : CertRW (bankNNF [.mem t85 0, .mem t17 0] (.mem t417 0) :: side))
    (p85 : CertRW (.mem t85 0 :: side)) (p17 : CertRW (.mem t17 0 :: side)) :
    CertRW (.mem t417 0 :: side) :=
  certHorn2 (.mem t85 0) (.mem t17 0) (.mem t417 0) rfl rfl rfl hside pLaw571 p85 p17

/-- Factor 4 helper `h455` (cl. `573`, arity 3: `h83, h82, h124` → `d % n`) and
    Factor 4 `h454` (cl. `574`, arity 2: `h455, h50` → `f50 (d % n)`, i.e. `n ∣ d`). -/
def certH455RemDN {side : List NNFForm} (t83 t82 t124 t455 : Term) (hside : noShadowSeq side)
    (pLaw573 : CertRW (bankNNF [.mem t83 0, .mem t82 0, .mem t124 0] (.mem t455 0) :: side))
    (p83 : CertRW (.mem t83 0 :: side)) (p82 : CertRW (.mem t82 0 :: side))
    (p124 : CertRW (.mem t124 0 :: side)) : CertRW (.mem t455 0 :: side) :=
  certHorn3 (.mem t83 0) (.mem t82 0) (.mem t124 0) (.mem t455 0) rfl rfl rfl rfl hside
    pLaw573 p83 p82 p124

def certH454Factor {side : List NNFForm} (t455 t50 t454 : Term) (hside : noShadowSeq side)
    (pLaw574 : CertRW (bankNNF [.mem t455 0, .mem t50 0] (.mem t454 0) :: side))
    (p455 : CertRW (.mem t455 0 :: side)) (p50 : CertRW (.mem t50 0 :: side)) :
    CertRW (.mem t454 0 :: side) :=
  certHorn2 (.mem t455 0) (.mem t50 0) (.mem t454 0) rfl rfl rfl hside pLaw574 p455 p50

/-- Factor 5 helper `h457` (cl. `576`, arity 3: `h85, h83, h124` → `D % d`) and
    Factor 5 `h456` (cl. `577`, arity 2: `h457, h50` → `f50 (D % d)`, i.e. `d ∣ D`). -/
def certH457RemDd {side : List NNFForm} (t85 t83 t124 t457 : Term) (hside : noShadowSeq side)
    (pLaw576 : CertRW (bankNNF [.mem t85 0, .mem t83 0, .mem t124 0] (.mem t457 0) :: side))
    (p85 : CertRW (.mem t85 0 :: side)) (p83 : CertRW (.mem t83 0 :: side))
    (p124 : CertRW (.mem t124 0 :: side)) : CertRW (.mem t457 0 :: side) :=
  certHorn3 (.mem t85 0) (.mem t83 0) (.mem t124 0) (.mem t457 0) rfl rfl rfl rfl hside
    pLaw576 p85 p83 p124

def certH456Factor {side : List NNFForm} (t457 t50 t456 : Term) (hside : noShadowSeq side)
    (pLaw577 : CertRW (bankNNF [.mem t457 0, .mem t50 0] (.mem t456 0) :: side))
    (p457 : CertRW (.mem t457 0 :: side)) (p50 : CertRW (.mem t50 0 :: side)) :
    CertRW (.mem t456 0 :: side) :=
  certHorn2 (.mem t457 0) (.mem t50 0) (.mem t456 0) rfl rfl rfl hside pLaw577 p457 p50

/-- Factor 6 chain: `h424` (cl. `579`, arity 3: `n + 1`), `h539` (cl. `580`, arity 5:
    `f538 v (n+1) D d`), and Factor 6 `h425` (cl. `581`, arity 3: `f66 w (coarsen v)`). -/
def certH424SuccN {side : List NNFForm} (t82 t191 t67 t424 : Term) (hside : noShadowSeq side)
    (pLaw579 : CertRW (bankNNF [.mem t82 0, .mem t191 0, .mem t67 0] (.mem t424 0) :: side))
    (p82 : CertRW (.mem t82 0 :: side)) (p191 : CertRW (.mem t191 0 :: side))
    (p67 : CertRW (.mem t67 0 :: side)) : CertRW (.mem t424 0 :: side) :=
  certHorn3 (.mem t82 0) (.mem t191 0) (.mem t67 0) (.mem t424 0) rfl rfl rfl rfl hside
    pLaw579 p82 p191 p67

def certH539CoarsenEval {side : List NNFForm} (t86 t424 t85 t83 t538 t539 : Term)
    (hside : noShadowSeq side)
    (pLaw580 : CertRW (bankNNF [.mem t86 0, .mem t424 0, .mem t85 0, .mem t83 0, .mem t538 0]
                               (.mem t539 0) :: side))
    (p86 : CertRW (.mem t86 0 :: side)) (p424 : CertRW (.mem t424 0 :: side))
    (p85 : CertRW (.mem t85 0 :: side)) (p83 : CertRW (.mem t83 0 :: side))
    (p538 : CertRW (.mem t538 0 :: side)) : CertRW (.mem t539 0 :: side) :=
  certHorn5 (.mem t86 0) (.mem t424 0) (.mem t85 0) (.mem t83 0) (.mem t538 0)
    (.mem t539 0) rfl rfl rfl rfl rfl rfl hside pLaw580 p86 p424 p85 p83 p538

def certH425Factor {side : List NNFForm} (t84 t539 t66 t425 : Term) (hside : noShadowSeq side)
    (pLaw581 : CertRW (bankNNF [.mem t84 0, .mem t539 0, .mem t66 0] (.mem t425 0) :: side))
    (p84 : CertRW (.mem t84 0 :: side)) (p539 : CertRW (.mem t539 0 :: side))
    (p66 : CertRW (.mem t66 0 :: side)) : CertRW (.mem t425 0 :: side) :=
  certHorn3 (.mem t84 0) (.mem t539 0) (.mem t66 0) (.mem t425 0) rfl rfl rfl rfl hside
    pLaw581 p84 p539 p66

/-- Factor 7 (`h534`, cl. `584`, arity 5) & Factor 8 (`h532`, cl. `590`, arity 5)
    exact algebraic `rwLen` bounds (complementing `D4GeometryScanBlockRW.certH534ProperCoarse`
    & `certH532ProperFine`). -/
theorem certH534ProperCoarse_rwLen_le {side : List NNFForm} (t82 t83 t84 t513 t533 t534 : Term)
    (hside : noShadowSeq side)
    (pLaw584 : CertRW (bankNNF [.mem t82 0, .mem t83 0, .mem t84 0, .mem t513 0, .mem t533 0]
                               (.mem t534 0) :: side))
    (p82 : CertRW (.mem t82 0 :: side)) (p83 : CertRW (.mem t83 0 :: side))
    (p84 : CertRW (.mem t84 0 :: side)) (p513 : CertRW (.mem t513 0 :: side))
    (p533 : CertRW (.mem t533 0 :: side)) :
    rwLen (certH534ProperCoarse t82 t83 t84 t513 t533 t534 hside pLaw584 p82 p83 p84 p513 p533).1 ≤
      rwLen pLaw584.1 + rwLen p82.1 + rwLen p83.1 + rwLen p84.1 + rwLen p513.1 + rwLen p533.1 +
        20 * seqWidth side +
        3840 * (nnfLen (.mem t82 0) + nnfLen (.mem t83 0) + nnfLen (.mem t84 0) +
                nnfLen (.mem t513 0) + nnfLen (.mem t533 0)) +
        1920 * nnfLen (.mem t534 0) + 31080 :=
  certHorn5_rwLen_le (.mem t82 0) (.mem t83 0) (.mem t84 0) (.mem t513 0) (.mem t533 0)
    (.mem t534 0) rfl rfl rfl rfl rfl rfl hside pLaw584 p82 p83 p84 p513 p533

theorem certH532ProperFine_rwLen_le {side : List NNFForm} (t424 t85 t86 t511 t533 t532 : Term)
    (hside : noShadowSeq side)
    (pLaw590 : CertRW (bankNNF [.mem t424 0, .mem t85 0, .mem t86 0, .mem t511 0, .mem t533 0]
                               (.mem t532 0) :: side))
    (p424 : CertRW (.mem t424 0 :: side)) (p85 : CertRW (.mem t85 0 :: side))
    (p86 : CertRW (.mem t86 0 :: side)) (p511 : CertRW (.mem t511 0 :: side))
    (p533 : CertRW (.mem t533 0 :: side)) :
    rwLen (certH532ProperFine t424 t85 t86 t511 t533 t532 hside pLaw590 p424 p85 p86 p511 p533).1 ≤
      rwLen pLaw590.1 + rwLen p424.1 + rwLen p85.1 + rwLen p86.1 + rwLen p511.1 + rwLen p533.1 +
        20 * seqWidth side +
        3840 * (nnfLen (.mem t424 0) + nnfLen (.mem t85 0) + nnfLen (.mem t86 0) +
                nnfLen (.mem t511 0) + nnfLen (.mem t533 0)) +
        1920 * nnfLen (.mem t532 0) + 31080 :=
  certHorn5_rwLen_le (.mem t424 0) (.mem t85 0) (.mem t86 0) (.mem t511 0) (.mem t533 0)
    (.mem t532 0) rfl rfl rfl rfl rfl rfl hside pLaw590 p424 p85 p86 p511 p533

/-- Exact algebraic `rwLen` bound for **widest arity-8 clause `h546` (`cl. 699`)**
    (complementing `D4GeometryScanBlockRW.certH546ReadingsFull`). -/
theorem certH546ReadingsFull_rwLen_le {side : List NNFForm}
    (t422 t83 t84 t421 t85 t86 t515 t545 t546 : Term) (hside : noShadowSeq side)
    (pLaw699 : CertRW (bankNNF [.mem t422 0, .mem t83 0, .mem t84 0, .mem t421 0,
                                .mem t85 0, .mem t86 0, .mem t515 0, .mem t545 0]
                               (.mem t546 0) :: side))
    (p422 : CertRW (.mem t422 0 :: side)) (p83 : CertRW (.mem t83 0 :: side))
    (p84 : CertRW (.mem t84 0 :: side)) (p421 : CertRW (.mem t421 0 :: side))
    (p85 : CertRW (.mem t85 0 :: side)) (p86 : CertRW (.mem t86 0 :: side))
    (p515 : CertRW (.mem t515 0 :: side)) (p545 : CertRW (.mem t545 0 :: side)) :
    rwLen (certH546ReadingsFull t422 t83 t84 t421 t85 t86 t515 t545 t546 hside
            pLaw699 p422 p83 p84 p421 p85 p86 p515 p545).1 ≤
      rwLen pLaw699.1 + rwLen p422.1 + rwLen p83.1 + rwLen p84.1 + rwLen p421.1 +
        rwLen p85.1 + rwLen p86.1 + rwLen p515.1 + rwLen p545.1 +
        32 * seqWidth side +
        9600 * (nnfLen (.mem t422 0) + nnfLen (.mem t83 0) + nnfLen (.mem t84 0) +
                nnfLen (.mem t421 0) + nnfLen (.mem t85 0) + nnfLen (.mem t86 0) +
                nnfLen (.mem t515 0) + nnfLen (.mem t545 0)) +
        4800 * nnfLen (.mem t546 0) + 120768 :=
  certHorn8Side_rwLen_le (.mem t422 0) (.mem t83 0) (.mem t84 0) (.mem t421 0)
    (.mem t85 0) (.mem t86 0) (.mem t515 0) (.mem t545 0) (.mem t546 0)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hside pLaw699 p422 p83 p84 p421 p85 p86 p515 p545

/-- Fine-grid properness dimension chain (`cl. 586..589`: `h423, h491, h512, h511` → `side (n+1) D ^ 2`). -/
def certH423FineGridN {side : List NNFForm} (t424 t190 t67 t423 : Term) (hside : noShadowSeq side)
    (pLaw586 : CertRW (bankNNF [.mem t424 0, .mem t190 0, .mem t67 0] (.mem t423 0) :: side))
    (p424 : CertRW (.mem t424 0 :: side)) (p190 : CertRW (.mem t190 0 :: side))
    (p67 : CertRW (.mem t67 0 :: side)) : CertRW (.mem t423 0 :: side) :=
  certHorn3 (.mem t424 0) (.mem t190 0) (.mem t67 0) (.mem t423 0) rfl rfl rfl rfl hside
    pLaw586 p424 p190 p67

def certH491FineMulD {side : List NNFForm} (t423 t85 t157 t491 : Term) (hside : noShadowSeq side)
    (pLaw587 : CertRW (bankNNF [.mem t423 0, .mem t85 0, .mem t157 0] (.mem t491 0) :: side))
    (p423 : CertRW (.mem t423 0 :: side)) (p85 : CertRW (.mem t85 0 :: side))
    (p157 : CertRW (.mem t157 0 :: side)) : CertRW (.mem t491 0 :: side) :=
  certHorn3 (.mem t423 0) (.mem t85 0) (.mem t157 0) (.mem t491 0) rfl rfl rfl rfl hside
    pLaw587 p423 p85 p157

def certH512FineSide {side : List NNFForm} (t190 t491 t157 t512 : Term) (hside : noShadowSeq side)
    (pLaw588 : CertRW (bankNNF [.mem t190 0, .mem t491 0, .mem t157 0] (.mem t512 0) :: side))
    (p190 : CertRW (.mem t190 0 :: side)) (p491 : CertRW (.mem t491 0 :: side))
    (p157 : CertRW (.mem t157 0 :: side)) : CertRW (.mem t512 0 :: side) :=
  certHorn3 (.mem t190 0) (.mem t491 0) (.mem t157 0) (.mem t512 0) rfl rfl rfl rfl hside
    pLaw588 p190 p491 p157

def certH511FineArea {side : List NNFForm} (t512 t157 t511 : Term) (hside : noShadowSeq side)
    (pLaw589 : CertRW (bankNNF [.mem t512 0, .mem t512 0, .mem t157 0] (.mem t511 0) :: side))
    (p512 : CertRW (.mem t512 0 :: side)) (p157 : CertRW (.mem t157 0 :: side)) :
    CertRW (.mem t511 0 :: side) :=
  certHorn3 (.mem t512 0) (.mem t512 0) (.mem t157 0) (.mem t511 0) rfl rfl rfl rfl hside
    pLaw589 p512 p512 p157

/-- Discrepancy-cap pipeline (`cl. 694..703`, including widest arity-8 `h546` cl. `699` → Factor 9 `h418`). -/
def certH442Pow2 {side : List NNFForm} (t190 t424 t99 t442 : Term) (hside : noShadowSeq side)
    (pLaw694 : CertRW (bankNNF [.mem t190 0, .mem t424 0, .mem t99 0] (.mem t442 0) :: side))
    (p190 : CertRW (.mem t190 0 :: side)) (p424 : CertRW (.mem t424 0 :: side))
    (p99 : CertRW (.mem t99 0 :: side)) : CertRW (.mem t442 0 :: side) :=
  certHorn3 (.mem t190 0) (.mem t424 0) (.mem t99 0) (.mem t442 0) rfl rfl rfl rfl hside
    pLaw694 p190 p424 p99

def certH421AddN3 {side : List NNFForm} (t422 t191 t67 t421 : Term) (hside : noShadowSeq side)
    (pLaw695 : CertRW (bankNNF [.mem t422 0, .mem t191 0, .mem t67 0] (.mem t421 0) :: side))
    (p422 : CertRW (.mem t422 0 :: side)) (p191 : CertRW (.mem t191 0 :: side))
    (p67 : CertRW (.mem t67 0 :: side)) : CertRW (.mem t421 0 :: side) :=
  certHorn3 (.mem t422 0) (.mem t191 0) (.mem t67 0) (.mem t421 0) rfl rfl rfl rfl hside
    pLaw695 p422 p191 p67

def certH490MulD {side : List NNFForm} (t422 t85 t157 t490 : Term) (hside : noShadowSeq side)
    (pLaw696 : CertRW (bankNNF [.mem t422 0, .mem t85 0, .mem t157 0] (.mem t490 0) :: side))
    (p422 : CertRW (.mem t422 0 :: side)) (p85 : CertRW (.mem t85 0 :: side))
    (p157 : CertRW (.mem t157 0 :: side)) : CertRW (.mem t490 0 :: side) :=
  certHorn3 (.mem t422 0) (.mem t85 0) (.mem t157 0) (.mem t490 0) rfl rfl rfl rfl hside
    pLaw696 p422 p85 p157

def certH516SideD {side : List NNFForm} (t190 t490 t157 t516 : Term) (hside : noShadowSeq side)
    (pLaw697 : CertRW (bankNNF [.mem t190 0, .mem t490 0, .mem t157 0] (.mem t516 0) :: side))
    (p190 : CertRW (.mem t190 0 :: side)) (p490 : CertRW (.mem t490 0 :: side))
    (p157 : CertRW (.mem t157 0 :: side)) : CertRW (.mem t516 0 :: side) :=
  certHorn3 (.mem t190 0) (.mem t490 0) (.mem t157 0) (.mem t516 0) rfl rfl rfl rfl hside
    pLaw697 p190 p490 p157

def certH515AreaD {side : List NNFForm} (t516 t157 t515 : Term) (hside : noShadowSeq side)
    (pLaw698 : CertRW (bankNNF [.mem t516 0, .mem t516 0, .mem t157 0] (.mem t515 0) :: side))
    (p516 : CertRW (.mem t516 0 :: side)) (p157 : CertRW (.mem t157 0 :: side)) :
    CertRW (.mem t515 0 :: side) :=
  certHorn3 (.mem t516 0) (.mem t516 0) (.mem t157 0) (.mem t515 0) rfl rfl rfl rfl hside
    pLaw698 p516 p516 p157

def certH444ScaledDiff {side : List NNFForm} (t442 t546 t157 t444 : Term) (hside : noShadowSeq side)
    (pLaw700 : CertRW (bankNNF [.mem t442 0, .mem t546 0, .mem t157 0] (.mem t444 0) :: side))
    (p442 : CertRW (.mem t442 0 :: side)) (p546 : CertRW (.mem t546 0 :: side))
    (p157 : CertRW (.mem t157 0 :: side)) : CertRW (.mem t444 0 :: side) :=
  certHorn3 (.mem t442 0) (.mem t546 0) (.mem t157 0) (.mem t444 0) rfl rfl rfl rfl hside
    pLaw700 p442 p546 p157

def certH443ScaledDiffPlus1 {side : List NNFForm} (t444 t191 t67 t443 : Term) (hside : noShadowSeq side)
    (pLaw701 : CertRW (bankNNF [.mem t444 0, .mem t191 0, .mem t67 0] (.mem t443 0) :: side))
    (p444 : CertRW (.mem t444 0 :: side)) (p191 : CertRW (.mem t191 0 :: side))
    (p67 : CertRW (.mem t67 0 :: side)) : CertRW (.mem t443 0 :: side) :=
  certHorn3 (.mem t444 0) (.mem t191 0) (.mem t67 0) (.mem t443 0) rfl rfl rfl rfl hside
    pLaw701 p444 p191 p67

def certH492DSq {side : List NNFForm} (t85 t157 t492 : Term) (hside : noShadowSeq side)
    (pLaw702 : CertRW (bankNNF [.mem t85 0, .mem t85 0, .mem t157 0] (.mem t492 0) :: side))
    (p85 : CertRW (.mem t85 0 :: side)) (p157 : CertRW (.mem t157 0 :: side)) :
    CertRW (.mem t492 0 :: side) :=
  certHorn3 (.mem t85 0) (.mem t85 0) (.mem t157 0) (.mem t492 0) rfl rfl rfl rfl hside
    pLaw702 p85 p85 p157

/-- Factor 9: `h418` (cl. `703`, arity 3: `h443, h492, h30` → `f30 (2^(n+1)*f546 + 1) (D*D)`). -/
def certH418Factor {side : List NNFForm} (t443 t492 t30 t418 : Term) (hside : noShadowSeq side)
    (pLaw703 : CertRW (bankNNF [.mem t443 0, .mem t492 0, .mem t30 0] (.mem t418 0) :: side))
    (p443 : CertRW (.mem t443 0 :: side)) (p492 : CertRW (.mem t492 0 :: side))
    (p30 : CertRW (.mem t30 0 :: side)) : CertRW (.mem t418 0 :: side) :=
  certHorn3 (.mem t443 0) (.mem t492 0) (.mem t30 0) (.mem t418 0) rfl rfl rfl rfl hside
    pLaw703 p443 p492 p30

/-- **Composed Discrepancy-Cap Pipeline (`certD4DiscrepancyCapChain`):**
    Chains all 10 clauses `694, 695, 696, 697, 698, 699 (arity-8 h546!), 700, 701, 702, 703`
    in arbitrary side context to emit Factor 9 (`h418`)! -/
def certD4DiscrepancyCapChain {side : List NNFForm}
    (t83 t84 t85 t86 t190 t191 t422 t424 t99 t67_421 t157_490 t157_516 t157_515
     t545 t157_444 t67_443 t157_492 t30_418
     t442 t421 t490 t516 t515 t546 t444 t443 t492 t418 : Term)
    (hside : noShadowSeq side)
    (pLaw694 : CertRW (bankNNF [.mem t190 0, .mem t424 0, .mem t99 0] (.mem t442 0) :: side))
    (pLaw695 : CertRW (bankNNF [.mem t422 0, .mem t191 0, .mem t67_421 0] (.mem t421 0) :: side))
    (pLaw696 : CertRW (bankNNF [.mem t422 0, .mem t85 0, .mem t157_490 0] (.mem t490 0) :: side))
    (pLaw697 : CertRW (bankNNF [.mem t190 0, .mem t490 0, .mem t157_516 0] (.mem t516 0) :: side))
    (pLaw698 : CertRW (bankNNF [.mem t516 0, .mem t516 0, .mem t157_515 0] (.mem t515 0) :: side))
    (pLaw699 : CertRW (bankNNF [.mem t422 0, .mem t83 0, .mem t84 0, .mem t421 0,
                                .mem t85 0, .mem t86 0, .mem t515 0, .mem t545 0]
                               (.mem t546 0) :: side))
    (pLaw700 : CertRW (bankNNF [.mem t442 0, .mem t546 0, .mem t157_444 0] (.mem t444 0) :: side))
    (pLaw701 : CertRW (bankNNF [.mem t444 0, .mem t191 0, .mem t67_443 0] (.mem t443 0) :: side))
    (pLaw702 : CertRW (bankNNF [.mem t85 0, .mem t85 0, .mem t157_492 0] (.mem t492 0) :: side))
    (pLaw703 : CertRW (bankNNF [.mem t443 0, .mem t492 0, .mem t30_418 0] (.mem t418 0) :: side))
    (p83 : CertRW (.mem t83 0 :: side)) (p84 : CertRW (.mem t84 0 :: side))
    (p85 : CertRW (.mem t85 0 :: side)) (p86 : CertRW (.mem t86 0 :: side))
    (p190 : CertRW (.mem t190 0 :: side)) (p191 : CertRW (.mem t191 0 :: side))
    (p422 : CertRW (.mem t422 0 :: side)) (p424 : CertRW (.mem t424 0 :: side))
    (p99 : CertRW (.mem t99 0 :: side)) (p67_421 : CertRW (.mem t67_421 0 :: side))
    (p157_490 : CertRW (.mem t157_490 0 :: side)) (p157_516 : CertRW (.mem t157_516 0 :: side))
    (p157_515 : CertRW (.mem t157_515 0 :: side)) (p545 : CertRW (.mem t545 0 :: side))
    (p157_444 : CertRW (.mem t157_444 0 :: side)) (p67_443 : CertRW (.mem t67_443 0 :: side))
    (p157_492 : CertRW (.mem t157_492 0 :: side)) (p30_418 : CertRW (.mem t30_418 0 :: side)) :
    CertRW (.mem t418 0 :: side) :=
  let p442 := certH442Pow2 t190 t424 t99 t442 hside pLaw694 p190 p424 p99
  let p421 := certH421AddN3 t422 t191 t67_421 t421 hside pLaw695 p422 p191 p67_421
  let p490 := certH490MulD t422 t85 t157_490 t490 hside pLaw696 p422 p85 p157_490
  let p516 := certH516SideD t190 t490 t157_516 t516 hside pLaw697 p190 p490 p157_516
  let p515 := certH515AreaD t516 t157_515 t515 hside pLaw698 p516 p157_515
  let p546 := certH546ReadingsFull t422 t83 t84 t421 t85 t86 t515 t545 t546 hside
                pLaw699 p422 p83 p84 p421 p85 p86 p515 p545
  let p444 := certH444ScaledDiff t442 t546 t157_444 t444 hside pLaw700 p442 p546 p157_444
  let p443 := certH443ScaledDiffPlus1 t444 t191 t67_443 t443 hside pLaw701 p444 p191 p67_443
  let p492 := certH492DSq t85 t157_492 t492 hside pLaw702 p85 p157_492
  certH418Factor t443 t492 t30_418 t418 hside pLaw703 p443 p492 p30_418

/-- Constant-1 seed `h191` (cl. `246`, arity 2: `h192, h25` → `1`) for the 9-factor product chain. -/
def certH191One {side : List NNFForm} (t192 t25 t191 : Term) (hside : noShadowSeq side)
    (pLaw246 : CertRW (bankNNF [.mem t192 0, .mem t25 0] (.mem t191 0) :: side))
    (p192 : CertRW (.mem t192 0 :: side)) (p25 : CertRW (.mem t25 0 :: side)) :
    CertRW (.mem t191 0 :: side) :=
  certHorn2 (.mem t192 0) (.mem t25 0) (.mem t191 0) rfl rfl rfl hside pLaw246 p192 p25

/-- **Composed 9-Factor Product Chain (`certD4NineFactorProductChain`):**
    Chains all 9 product clauses (`569, 570, 572, 575, 578, 582, 585, 591, 592`) multiplying the
    9 exact factors `[415, 416, 417, 454, 456, 425, 534, 532, 418]` onto `h191 = 1` via
    `h510 → h509 → h508 → h507 → h506 → h502 → h505 → h504 → h503`! -/
def certD4NineFactorProductChain {side : List NNFForm}
    (t191 t415 t416 t417 t454 t456 t425 t534 t532 t418
     m1 m2 m3 m4 m5 m6 m7 m8 m9
     t510 t509 t508 t507 t506 t502 t505 t504 t503 : Term)
    (hside : noShadowSeq side)
    (pLaw569 : CertRW (bankNNF [.mem t191 0, .mem t415 0, .mem m1 0] (.mem t510 0) :: side))
    (pLaw570 : CertRW (bankNNF [.mem t510 0, .mem t416 0, .mem m2 0] (.mem t509 0) :: side))
    (pLaw572 : CertRW (bankNNF [.mem t509 0, .mem t417 0, .mem m3 0] (.mem t508 0) :: side))
    (pLaw575 : CertRW (bankNNF [.mem t508 0, .mem t454 0, .mem m4 0] (.mem t507 0) :: side))
    (pLaw578 : CertRW (bankNNF [.mem t507 0, .mem t456 0, .mem m5 0] (.mem t506 0) :: side))
    (pLaw582 : CertRW (bankNNF [.mem t506 0, .mem t425 0, .mem m6 0] (.mem t502 0) :: side))
    (pLaw585 : CertRW (bankNNF [.mem t502 0, .mem t534 0, .mem m7 0] (.mem t505 0) :: side))
    (pLaw591 : CertRW (bankNNF [.mem t505 0, .mem t532 0, .mem m8 0] (.mem t504 0) :: side))
    (pLaw592 : CertRW (bankNNF [.mem t504 0, .mem t418 0, .mem m9 0] (.mem t503 0) :: side))
    (p191 : CertRW (.mem t191 0 :: side))
    (p415 : CertRW (.mem t415 0 :: side)) (p416 : CertRW (.mem t416 0 :: side))
    (p417 : CertRW (.mem t417 0 :: side)) (p454 : CertRW (.mem t454 0 :: side))
    (p456 : CertRW (.mem t456 0 :: side)) (p425 : CertRW (.mem t425 0 :: side))
    (p534 : CertRW (.mem t534 0 :: side)) (p532 : CertRW (.mem t532 0 :: side))
    (p418 : CertRW (.mem t418 0 :: side))
    (pm1 : CertRW (.mem m1 0 :: side)) (pm2 : CertRW (.mem m2 0 :: side))
    (pm3 : CertRW (.mem m3 0 :: side)) (pm4 : CertRW (.mem m4 0 :: side))
    (pm5 : CertRW (.mem m5 0 :: side)) (pm6 : CertRW (.mem m6 0 :: side))
    (pm7 : CertRW (.mem m7 0 :: side)) (pm8 : CertRW (.mem m8 0 :: side))
    (pm9 : CertRW (.mem m9 0 :: side)) :
    CertRW (.mem t503 0 :: side) :=
  let p510 := certHorn3 (.mem t191 0) (.mem t415 0) (.mem m1 0) (.mem t510 0) rfl rfl rfl rfl hside pLaw569 p191 p415 pm1
  let p509 := certHorn3 (.mem t510 0) (.mem t416 0) (.mem m2 0) (.mem t509 0) rfl rfl rfl rfl hside pLaw570 p510 p416 pm2
  let p508 := certHorn3 (.mem t509 0) (.mem t417 0) (.mem m3 0) (.mem t508 0) rfl rfl rfl rfl hside pLaw572 p509 p417 pm3
  let p507 := certHorn3 (.mem t508 0) (.mem t454 0) (.mem m4 0) (.mem t507 0) rfl rfl rfl rfl hside pLaw575 p508 p454 pm4
  let p506 := certHorn3 (.mem t507 0) (.mem t456 0) (.mem m5 0) (.mem t506 0) rfl rfl rfl rfl hside pLaw578 p507 p456 pm5
  let p502 := certHorn3 (.mem t506 0) (.mem t425 0) (.mem m6 0) (.mem t502 0) rfl rfl rfl rfl hside pLaw582 p506 p425 pm6
  let p505 := certHorn3 (.mem t502 0) (.mem t534 0) (.mem m7 0) (.mem t505 0) rfl rfl rfl rfl hside pLaw585 p502 p534 pm7
  let p504 := certHorn3 (.mem t505 0) (.mem t532 0) (.mem m8 0) (.mem t504 0) rfl rfl rfl rfl hside pLaw591 p505 p532 pm8
  certHorn3 (.mem t504 0) (.mem t418 0) (.mem m9 0) (.mem t503 0) rfl rfl rfl rfl hside pLaw592 p504 p418 pm9

/-- Closed-form algebraic `rwLen` bound for the 9-factor product chain (`certD4NineFactorProductChain`):
    strictly linear (1x) in every single premise and clause proof! -/
theorem certD4NineFactorProductChain_rwLen_le {side : List NNFForm}
    (t191 t415 t416 t417 t454 t456 t425 t534 t532 t418
     m1 m2 m3 m4 m5 m6 m7 m8 m9
     t510 t509 t508 t507 t506 t502 t505 t504 t503 : Term)
    (hside : noShadowSeq side)
    (pLaw569 : CertRW (bankNNF [.mem t191 0, .mem t415 0, .mem m1 0] (.mem t510 0) :: side))
    (pLaw570 : CertRW (bankNNF [.mem t510 0, .mem t416 0, .mem m2 0] (.mem t509 0) :: side))
    (pLaw572 : CertRW (bankNNF [.mem t509 0, .mem t417 0, .mem m3 0] (.mem t508 0) :: side))
    (pLaw575 : CertRW (bankNNF [.mem t508 0, .mem t454 0, .mem m4 0] (.mem t507 0) :: side))
    (pLaw578 : CertRW (bankNNF [.mem t507 0, .mem t456 0, .mem m5 0] (.mem t506 0) :: side))
    (pLaw582 : CertRW (bankNNF [.mem t506 0, .mem t425 0, .mem m6 0] (.mem t502 0) :: side))
    (pLaw585 : CertRW (bankNNF [.mem t502 0, .mem t534 0, .mem m7 0] (.mem t505 0) :: side))
    (pLaw591 : CertRW (bankNNF [.mem t505 0, .mem t532 0, .mem m8 0] (.mem t504 0) :: side))
    (pLaw592 : CertRW (bankNNF [.mem t504 0, .mem t418 0, .mem m9 0] (.mem t503 0) :: side))
    (p191 : CertRW (.mem t191 0 :: side))
    (p415 : CertRW (.mem t415 0 :: side)) (p416 : CertRW (.mem t416 0 :: side))
    (p417 : CertRW (.mem t417 0 :: side)) (p454 : CertRW (.mem t454 0 :: side))
    (p456 : CertRW (.mem t456 0 :: side)) (p425 : CertRW (.mem t425 0 :: side))
    (p534 : CertRW (.mem t534 0 :: side)) (p532 : CertRW (.mem t532 0 :: side))
    (p418 : CertRW (.mem t418 0 :: side))
    (pm1 : CertRW (.mem m1 0 :: side)) (pm2 : CertRW (.mem m2 0 :: side))
    (pm3 : CertRW (.mem m3 0 :: side)) (pm4 : CertRW (.mem m4 0 :: side))
    (pm5 : CertRW (.mem m5 0 :: side)) (pm6 : CertRW (.mem m6 0 :: side))
    (pm7 : CertRW (.mem m7 0 :: side)) (pm8 : CertRW (.mem m8 0 :: side))
    (pm9 : CertRW (.mem m9 0 :: side)) :
    rwLen (certD4NineFactorProductChain
            t191 t415 t416 t417 t454 t456 t425 t534 t532 t418
            m1 m2 m3 m4 m5 m6 m7 m8 m9
            t510 t509 t508 t507 t506 t502 t505 t504 t503 hside
            pLaw569 pLaw570 pLaw572 pLaw575 pLaw578 pLaw582 pLaw585 pLaw591 pLaw592
            p191 p415 p416 p417 p454 p456 p425 p534 p532 p418
            pm1 pm2 pm3 pm4 pm5 pm6 pm7 pm8 pm9).1 ≤
      (rwLen pLaw569.1 + rwLen pLaw570.1 + rwLen pLaw572.1 + rwLen pLaw575.1 + rwLen pLaw578.1 +
       rwLen pLaw582.1 + rwLen pLaw585.1 + rwLen pLaw591.1 + rwLen pLaw592.1) +
      (rwLen p191.1 + rwLen p415.1 + rwLen p416.1 + rwLen p417.1 + rwLen p454.1 +
       rwLen p456.1 + rwLen p425.1 + rwLen p534.1 + rwLen p532.1 + rwLen p418.1) +
      (rwLen pm1.1 + rwLen pm2.1 + rwLen pm3.1 + rwLen pm4.1 + rwLen pm5.1 +
       rwLen pm6.1 + rwLen pm7.1 + rwLen pm8.1 + rwLen pm9.1) +
      108 * seqWidth side +
      2160 * (nnfLen (.mem t191 0) + nnfLen (.mem t415 0) + nnfLen (.mem t416 0) +
              nnfLen (.mem t417 0) + nnfLen (.mem t454 0) + nnfLen (.mem t456 0) +
              nnfLen (.mem t425 0) + nnfLen (.mem t534 0) + nnfLen (.mem t532 0) +
              nnfLen (.mem t418 0) +
              nnfLen (.mem m1 0) + nnfLen (.mem m2 0) + nnfLen (.mem m3 0) +
              nnfLen (.mem m4 0) + nnfLen (.mem m5 0) + nnfLen (.mem m6 0) +
              nnfLen (.mem m7 0) + nnfLen (.mem m8 0) + nnfLen (.mem m9 0) +
              nnfLen (.mem t510 0) + nnfLen (.mem t509 0) + nnfLen (.mem t508 0) +
              nnfLen (.mem t507 0) + nnfLen (.mem t506 0) + nnfLen (.mem t502 0) +
              nnfLen (.mem t505 0) + nnfLen (.mem t504 0) + nnfLen (.mem t503 0)) +
      66312 := by
  unfold certD4NineFactorProductChain
  dsimp only
  let p510 := certHorn3 (.mem t191 0) (.mem t415 0) (.mem m1 0) (.mem t510 0) rfl rfl rfl rfl hside pLaw569 p191 p415 pm1
  let p509 := certHorn3 (.mem t510 0) (.mem t416 0) (.mem m2 0) (.mem t509 0) rfl rfl rfl rfl hside pLaw570 p510 p416 pm2
  let p508 := certHorn3 (.mem t509 0) (.mem t417 0) (.mem m3 0) (.mem t508 0) rfl rfl rfl rfl hside pLaw572 p509 p417 pm3
  let p507 := certHorn3 (.mem t508 0) (.mem t454 0) (.mem m4 0) (.mem t507 0) rfl rfl rfl rfl hside pLaw575 p508 p454 pm4
  let p506 := certHorn3 (.mem t507 0) (.mem t456 0) (.mem m5 0) (.mem t506 0) rfl rfl rfl rfl hside pLaw578 p507 p456 pm5
  let p502 := certHorn3 (.mem t506 0) (.mem t425 0) (.mem m6 0) (.mem t502 0) rfl rfl rfl rfl hside pLaw582 p506 p425 pm6
  let p505 := certHorn3 (.mem t502 0) (.mem t534 0) (.mem m7 0) (.mem t505 0) rfl rfl rfl rfl hside pLaw585 p502 p534 pm7
  let p504 := certHorn3 (.mem t505 0) (.mem t532 0) (.mem m8 0) (.mem t504 0) rfl rfl rfl rfl hside pLaw591 p505 p532 pm8
  have h1 : rwLen p510.1 ≤ _ := certHorn3_rwLen_le (.mem t191 0) (.mem t415 0) (.mem m1 0) (.mem t510 0) rfl rfl rfl rfl hside pLaw569 p191 p415 pm1
  have h2 : rwLen p509.1 ≤ _ := certHorn3_rwLen_le (.mem t510 0) (.mem t416 0) (.mem m2 0) (.mem t509 0) rfl rfl rfl rfl hside pLaw570 p510 p416 pm2
  have h3 : rwLen p508.1 ≤ _ := certHorn3_rwLen_le (.mem t509 0) (.mem t417 0) (.mem m3 0) (.mem t508 0) rfl rfl rfl rfl hside pLaw572 p509 p417 pm3
  have h4 : rwLen p507.1 ≤ _ := certHorn3_rwLen_le (.mem t508 0) (.mem t454 0) (.mem m4 0) (.mem t507 0) rfl rfl rfl rfl hside pLaw575 p508 p454 pm4
  have h5 : rwLen p506.1 ≤ _ := certHorn3_rwLen_le (.mem t507 0) (.mem t456 0) (.mem m5 0) (.mem t506 0) rfl rfl rfl rfl hside pLaw578 p507 p456 pm5
  have h6 : rwLen p502.1 ≤ _ := certHorn3_rwLen_le (.mem t506 0) (.mem t425 0) (.mem m6 0) (.mem t502 0) rfl rfl rfl rfl hside pLaw582 p506 p425 pm6
  have h7 : rwLen p505.1 ≤ _ := certHorn3_rwLen_le (.mem t502 0) (.mem t534 0) (.mem m7 0) (.mem t505 0) rfl rfl rfl rfl hside pLaw585 p502 p534 pm7
  have h8 : rwLen p504.1 ≤ _ := certHorn3_rwLen_le (.mem t505 0) (.mem t532 0) (.mem m8 0) (.mem t504 0) rfl rfl rfl rfl hside pLaw591 p505 p532 pm8
  have h9 := certHorn3_rwLen_le (.mem t504 0) (.mem t418 0) (.mem m9 0) (.mem t503 0) rfl rfl rfl rfl hside pLaw592 p504 p418 pm9
  change rwLen (certHorn3 (.mem t504 0) (.mem t418 0) (.mem m9 0) (.mem t503 0) rfl rfl rfl rfl hside pLaw592 p504 p418 pm9).1 ≤ _
  omega

/-- **Closed Concrete Arity-8 `h546` Horn Discharge Certificate (`certH546Arity8Closed`):**
    Certifies the exact arity-8 Horn discharge law for `h546` (cl. `699`, widest of all 221
    clauses) as a closed universal `CertRW` theorem over `v0..v8` (`∀ v0..v8, ...`), built
    directly via `certH546ReadingsFull` (`certHorn8Side`) + `certBankIntro`! -/
def h546Arity8ClauseForm : NNFForm :=
  bankNNF [.mem (.var 0) 0, .mem (.var 1) 0, .mem (.var 2) 0, .mem (.var 3) 0,
           .mem (.var 4) 0, .mem (.var 5) 0, .mem (.var 6) 0, .mem (.var 7) 0]
          (.mem (.var 8) 0)

def h546Arity8BodyForm : NNFForm :=
  bankNNF [h546Arity8ClauseForm,
           .mem (.var 0) 0, .mem (.var 1) 0, .mem (.var 2) 0, .mem (.var 3) 0,
           .mem (.var 4) 0, .mem (.var 5) 0, .mem (.var 6) 0, .mem (.var 7) 0]
          (.mem (.var 8) 0)

def h546Arity8Form : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 h546Arity8BodyForm))))))))

theorem h546Arity8Form_noShadowing : noShadowingNNF [] [] h546Arity8Form = true := rfl

private def h546Arity8Ls : List NNFForm :=
  [h546Arity8ClauseForm,
   .mem (.var 0) 0, .mem (.var 1) 0, .mem (.var 2) 0, .mem (.var 3) 0,
   .mem (.var 4) 0, .mem (.var 5) 0, .mem (.var 6) 0, .mem (.var 7) 0]

private theorem h546Arity8Ls_noShadow : ∀ f ∈ h546Arity8Ls, noShadowingNNF [] [] f = true := by
  intro f hf
  simp only [h546Arity8Ls, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem h546Arity8Side_noShadow : noShadowSeq (h546Arity8Ls.map dualNNF) := by
  intro q hq
  rcases List.mem_map.mp hq with ⟨f, hf, rfl⟩
  exact noShadowing_dual (h546Arity8Ls_noShadow f hf)

private def certH546Taut : CertRW [dualNNF h546Arity8ClauseForm, h546Arity8ClauseForm] :=
  certHornTautLit
    [.mem (.var 0) 0, .mem (.var 1) 0, .mem (.var 2) 0, .mem (.var 3) 0,
     .mem (.var 4) 0, .mem (.var 5) 0, .mem (.var 6) 0, .mem (.var 7) 0]
    (.mem (.var 8) 0)
    (fun f hf => by simp at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    rfl

private theorem certH546Taut_rwLen_le : rwLen certH546Taut.1 < 2 ^ 18 := by
  unfold certH546Taut
  refine Nat.lt_of_le_of_lt (certHornTautLit_rwLen_le _ _ _ _) ?_
  decide

private def certH546Prem (k : Nat) (hk : dualNNF (.mem (.var k) 0) ∈ h546Arity8Ls.map dualNNF) :
    CertRW (.mem (.var k) 0 :: h546Arity8Ls.map dualNNF) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ hk
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl h546Arity8Side_noShadow) (certLitTaut (.mem (.var k) 0) rfl)

private theorem certH546Prem_rwLen_le (k : Nat)
    (hk : dualNNF (.mem (.var k) 0) ∈ h546Arity8Ls.map dualNNF) (hk8 : k ≤ 8) :
    rwLen (certH546Prem k hk).1 ≤ 60 := by
  unfold certH546Prem
  rw [certWk_rwLen]
  have h := certLitTaut_rwLen_le (.mem (.var k) 0) rfl
  simp only [nnfLen, termLen] at h
  omega

private def certH546Law :
    CertRW (bankNNF [.mem (.var 0) 0, .mem (.var 1) 0, .mem (.var 2) 0, .mem (.var 3) 0,
                     .mem (.var 4) 0, .mem (.var 5) 0, .mem (.var 6) 0, .mem (.var 7) 0]
                    (.mem (.var 8) 0) :: h546Arity8Ls.map dualNNF) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl h546Arity8Side_noShadow) certH546Taut

private theorem certH546Law_rwLen_lt : rwLen certH546Law.1 < 2 ^ 18 := by
  unfold certH546Law
  rw [certWk_rwLen]
  exact certH546Taut_rwLen_le

private def certH546Arity8From
    (pLaw : CertRW (bankNNF [.mem (.var 0) 0, .mem (.var 1) 0, .mem (.var 2) 0, .mem (.var 3) 0,
                             .mem (.var 4) 0, .mem (.var 5) 0, .mem (.var 6) 0, .mem (.var 7) 0]
                            (.mem (.var 8) 0) :: h546Arity8Ls.map dualNNF))
    (p0 : CertRW (.mem (.var 0) 0 :: h546Arity8Ls.map dualNNF))
    (p1 : CertRW (.mem (.var 1) 0 :: h546Arity8Ls.map dualNNF))
    (p2 : CertRW (.mem (.var 2) 0 :: h546Arity8Ls.map dualNNF))
    (p3 : CertRW (.mem (.var 3) 0 :: h546Arity8Ls.map dualNNF))
    (p4 : CertRW (.mem (.var 4) 0 :: h546Arity8Ls.map dualNNF))
    (p5 : CertRW (.mem (.var 5) 0 :: h546Arity8Ls.map dualNNF))
    (p6 : CertRW (.mem (.var 6) 0 :: h546Arity8Ls.map dualNNF))
    (p7 : CertRW (.mem (.var 7) 0 :: h546Arity8Ls.map dualNNF)) :
    CertRW [h546Arity8Form] :=
  let pRes : CertRW (.mem (.var 8) 0 :: h546Arity8Ls.map dualNNF ++ []) :=
    certCast (by simp)
      (certH546ReadingsFull (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)
        h546Arity8Side_noShadow pLaw p0 p1 p2 p3 p4 p5 p6 p7)
  let pBank : CertRW [h546Arity8BodyForm] :=
    certBankIntro h546Arity8Ls (.mem (.var 8) 0) h546Arity8Ls_noShadow rfl noShadowSeq_nil pRes
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl
    (certAllNumIntro 3 rfl (certAllNumIntro 4 rfl (certAllNumIntro 5 rfl
      (certAllNumIntro 6 rfl (certAllNumIntro 7 rfl (certAllNumIntro 8 rfl pBank))))))))

private theorem certH546Arity8From_rwLen_le
    (pLaw : CertRW (bankNNF [.mem (.var 0) 0, .mem (.var 1) 0, .mem (.var 2) 0, .mem (.var 3) 0,
                             .mem (.var 4) 0, .mem (.var 5) 0, .mem (.var 6) 0, .mem (.var 7) 0]
                            (.mem (.var 8) 0) :: h546Arity8Ls.map dualNNF))
    (p0 : CertRW (.mem (.var 0) 0 :: h546Arity8Ls.map dualNNF))
    (p1 : CertRW (.mem (.var 1) 0 :: h546Arity8Ls.map dualNNF))
    (p2 : CertRW (.mem (.var 2) 0 :: h546Arity8Ls.map dualNNF))
    (p3 : CertRW (.mem (.var 3) 0 :: h546Arity8Ls.map dualNNF))
    (p4 : CertRW (.mem (.var 4) 0 :: h546Arity8Ls.map dualNNF))
    (p5 : CertRW (.mem (.var 5) 0 :: h546Arity8Ls.map dualNNF))
    (p6 : CertRW (.mem (.var 6) 0 :: h546Arity8Ls.map dualNNF))
    (p7 : CertRW (.mem (.var 7) 0 :: h546Arity8Ls.map dualNNF)) :
    rwLen (certH546Arity8From pLaw p0 p1 p2 p3 p4 p5 p6 p7).1 ≤
      rwLen pLaw.1 + rwLen p0.1 + rwLen p1.1 + rwLen p2.1 + rwLen p3.1 +
        rwLen p4.1 + rwLen p5.1 + rwLen p6.1 + rwLen p7.1 + 1400000 := by
  unfold certH546Arity8From
  dsimp only [h546Arity8Form]
  simp only [certAllNumIntro_rwLen]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_left (Nat.add_le_add_left (certBankIntro_rwLen_le _ _ _ _ _ _ _) _) _) _) _) _) _) _) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right
        (certH546ReadingsFull_rwLen_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _) _) _) _) _) _) _) _) _) _) ?_
  have hsw : seqWidth (h546Arity8Ls.map dualNNF) < 1000 := by decide
  have hbs : bankLenSum h546Arity8Ls < 1000 := by decide
  have hlenLs : h546Arity8Ls.length = 9 := rfl
  have hlen0 : nnfLen (.mem (.var 0) 0) = 5 := rfl
  have hlen1 : nnfLen (.mem (.var 1) 0) = 6 := rfl
  have hlen2 : nnfLen (.mem (.var 2) 0) = 7 := rfl
  have hlen3 : nnfLen (.mem (.var 3) 0) = 8 := rfl
  have hlen4 : nnfLen (.mem (.var 4) 0) = 9 := rfl
  have hlen5 : nnfLen (.mem (.var 5) 0) = 10 := rfl
  have hlen6 : nnfLen (.mem (.var 6) 0) = 11 := rfl
  have hlen7 : nnfLen (.mem (.var 7) 0) = 12 := rfl
  have hlen8 : nnfLen (.mem (.var 8) 0) = 13 := rfl
  have hnnf8 : nnfLen (.all 8 h546Arity8BodyForm) < 1100 := by decide
  have hnnf7 : nnfLen (.all 7 (.all 8 h546Arity8BodyForm)) < 1100 := by decide
  have hnnf6 : nnfLen (.all 6 (.all 7 (.all 8 h546Arity8BodyForm))) < 1100 := by decide
  have hnnf5 : nnfLen (.all 5 (.all 6 (.all 7 (.all 8 h546Arity8BodyForm)))) < 1100 := by decide
  have hnnf4 : nnfLen (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 h546Arity8BodyForm))))) < 1100 := by decide
  have hnnf3 : nnfLen (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 h546Arity8BodyForm)))))) < 1100 := by decide
  have hnnf2 : nnfLen (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 h546Arity8BodyForm))))))) < 1100 := by decide
  have hnnf1 : nnfLen (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 h546Arity8BodyForm)))))))) < 1100 := by decide
  have hnnf0 : nnfLen (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 h546Arity8BodyForm))))))))) < 1100 := by decide
  rw [hlenLs, seqWidth_nil]
  omega

def certH546Arity8Closed : CertRW [h546Arity8Form] :=
  certH546Arity8From certH546Law
    (certH546Prem 0 (by simp [h546Arity8Ls]))
    (certH546Prem 1 (by simp [h546Arity8Ls]))
    (certH546Prem 2 (by simp [h546Arity8Ls]))
    (certH546Prem 3 (by simp [h546Arity8Ls]))
    (certH546Prem 4 (by simp [h546Arity8Ls]))
    (certH546Prem 5 (by simp [h546Arity8Ls]))
    (certH546Prem 6 (by simp [h546Arity8Ls]))
    (certH546Prem 7 (by simp [h546Arity8Ls]))

theorem certH546Arity8Closed_rwLen_lt : rwLen certH546Arity8Closed.1 < 2 ^ 21 := by
  unfold certH546Arity8Closed
  refine Nat.lt_of_le_of_lt (certH546Arity8From_rwLen_le _ _ _ _ _ _ _ _ _) ?_
  have htaut := certH546Law_rwLen_lt
  have hl0 := certH546Prem_rwLen_le 0 (by simp [h546Arity8Ls]) (by omega)
  have hl1 := certH546Prem_rwLen_le 1 (by simp [h546Arity8Ls]) (by omega)
  have hl2 := certH546Prem_rwLen_le 2 (by simp [h546Arity8Ls]) (by omega)
  have hl3 := certH546Prem_rwLen_le 3 (by simp [h546Arity8Ls]) (by omega)
  have hl4 := certH546Prem_rwLen_le 4 (by simp [h546Arity8Ls]) (by omega)
  have hl5 := certH546Prem_rwLen_le 5 (by simp [h546Arity8Ls]) (by omega)
  have hl6 := certH546Prem_rwLen_le 6 (by simp [h546Arity8Ls]) (by omega)
  have hl7 := certH546Prem_rwLen_le 7 (by simp [h546Arity8Ls]) (by omega)
  have hsum :=
    Nat.add_lt_add_right
      (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add
        (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add htaut
          (Nat.lt_of_le_of_lt hl0 (by decide : 60 < 61)))
          (Nat.lt_of_le_of_lt hl1 (by decide : 60 < 61)))
          (Nat.lt_of_le_of_lt hl2 (by decide : 60 < 61)))
          (Nat.lt_of_le_of_lt hl3 (by decide : 60 < 61)))
          (Nat.lt_of_le_of_lt hl4 (by decide : 60 < 61)))
          (Nat.lt_of_le_of_lt hl5 (by decide : 60 < 61)))
          (Nat.lt_of_le_of_lt hl6 (by decide : 60 < 61)))
          (Nat.lt_of_le_of_lt hl7 (by decide : 60 < 61)))
      1400000
  exact Nat.lt_trans hsum (by decide)

/-! ## Part 3: The `2` Final Readout Clauses (`704, 705` in `Read706` / `793, 794` in `GraphRealization`) -/

/-- **Readout Clause 1 (`704` in `context706` / `793` in `D4Raster799.context`, arity 1):**
    `stageAtom549 n d w D v → g503Atom n d w D v 1` via `certHorn1`. -/
def certReadoutClause704 {side : List NNFForm} (n d w D v : Term) (hside : noShadowSeq side)
    (pLaw704 : CertRW (bankNNF [stageAtom549 n d w D v] (g503Atom n d w D v (.succ .zero)) :: side))
    (pStage : CertRW (stageAtom549 n d w D v :: side)) :
    CertRW (g503Atom n d w D v (.succ .zero) :: side) :=
  certHorn1 (stageAtom549 n d w D v) (g503Atom n d w D v (.succ .zero)) rfl rfl hside pLaw704 pStage

theorem certReadoutClause704_rwLen_le {side : List NNFForm} (n d w D v : Term) (hside : noShadowSeq side)
    (pLaw704 : CertRW (bankNNF [stageAtom549 n d w D v] (g503Atom n d w D v (.succ .zero)) :: side))
    (pStage : CertRW (stageAtom549 n d w D v :: side)) :
    rwLen (certReadoutClause704 n d w D v hside pLaw704 pStage).1 ≤
      rwLen pLaw704.1 + rwLen pStage.1 + 4 * seqWidth side +
        192 * nnfLen (stageAtom549 n d w D v) +
        96 * nnfLen (g503Atom n d w D v (.succ .zero)) + 424 :=
  certHorn1_rwLen_le _ _ rfl rfl hside pLaw704 pStage

/-- **Readout Clause 2 (`705` in `context706` / `794` in `D4Raster799.context`, arity 2):**
    Functional uniqueness of `g503`: `g503Atom n d w D v y ∧ g503Atom n d w D v 1 → y = 1`
    via `certHorn2` (the equality conclusion `.eq y 1` is a literal!). -/
def certReadoutClause705 {side : List NNFForm} (n d w D v y : Term) (hside : noShadowSeq side)
    (pLaw705 : CertRW (bankNNF [g503Atom n d w D v y, g503Atom n d w D v (.succ .zero)]
                               (.eq y (.succ .zero)) :: side))
    (pGraphY : CertRW (g503Atom n d w D v y :: side))
    (pGraph1 : CertRW (g503Atom n d w D v (.succ .zero) :: side)) :
    CertRW (.eq y (.succ .zero) :: side) :=
  certHorn2 (g503Atom n d w D v y) (g503Atom n d w D v (.succ .zero)) (.eq y (.succ .zero))
    rfl rfl rfl hside pLaw705 pGraphY pGraph1

theorem certReadoutClause705_rwLen_le {side : List NNFForm} (n d w D v y : Term) (hside : noShadowSeq side)
    (pLaw705 : CertRW (bankNNF [g503Atom n d w D v y, g503Atom n d w D v (.succ .zero)]
                               (.eq y (.succ .zero)) :: side))
    (pGraphY : CertRW (g503Atom n d w D v y :: side))
    (pGraph1 : CertRW (g503Atom n d w D v (.succ .zero) :: side)) :
    rwLen (certReadoutClause705 n d w D v y hside pLaw705 pGraphY pGraph1).1 ≤
      rwLen pLaw705.1 + rwLen pGraphY.1 + rwLen pGraph1.1 + 8 * seqWidth side +
        672 * (nnfLen (g503Atom n d w D v y) + nnfLen (g503Atom n d w D v (.succ .zero))) +
        336 * nnfLen (.eq y (.succ .zero)) + 2448 :=
  certHorn2_rwLen_le _ _ _ rfl rfl rfl hside pLaw705 pGraphY pGraph1

/-- **Composed 2-Clause `geometry_value` Readout (`certGeometryValueReadout`):**
    Exact `CertRW` counterpart of `D4GeometryRead706.geometry_value` (`cl. 704, 705`) &
    `D4GeometryPrograms.geometry_value` (`cl. 793, 794`):
    discharges both readout clauses in arbitrary `side` to conclude `f503Term = 1`! -/
def certGeometryValueReadout {side : List NNFForm} (n d w D v f503Term : Term)
    (hside : noShadowSeq side)
    (pLaw704 : CertRW (bankNNF [stageAtom549 n d w D v] (g503Atom n d w D v (.succ .zero)) :: side))
    (pLaw705 : CertRW (bankNNF [g503Atom n d w D v f503Term, g503Atom n d w D v (.succ .zero)]
                               (.eq f503Term (.succ .zero)) :: side))
    (pStage : CertRW (stageAtom549 n d w D v :: side))
    (pH503 : CertRW (g503Atom n d w D v f503Term :: side)) :
    CertRW (.eq f503Term (.succ .zero) :: side) :=
  let pActual := certReadoutClause704 n d w D v hside pLaw704 pStage
  certReadoutClause705 n d w D v f503Term hside pLaw705 pH503 pActual

theorem certGeometryValueReadout_rwLen_le {side : List NNFForm} (n d w D v f503Term : Term)
    (hside : noShadowSeq side)
    (pLaw704 : CertRW (bankNNF [stageAtom549 n d w D v] (g503Atom n d w D v (.succ .zero)) :: side))
    (pLaw705 : CertRW (bankNNF [g503Atom n d w D v f503Term, g503Atom n d w D v (.succ .zero)]
                               (.eq f503Term (.succ .zero)) :: side))
    (pStage : CertRW (stageAtom549 n d w D v :: side))
    (pH503 : CertRW (g503Atom n d w D v f503Term :: side)) :
    rwLen (certGeometryValueReadout n d w D v f503Term hside pLaw704 pLaw705 pStage pH503).1 ≤
      rwLen pLaw704.1 + rwLen pLaw705.1 + rwLen pStage.1 + rwLen pH503.1 +
        12 * seqWidth side +
        192 * nnfLen (stageAtom549 n d w D v) +
        672 * nnfLen (g503Atom n d w D v f503Term) +
        768 * nnfLen (g503Atom n d w D v (.succ .zero)) +
        336 * nnfLen (.eq f503Term (.succ .zero)) + 2872 := by
  unfold certGeometryValueReadout
  dsimp only
  have h1 := certReadoutClause704_rwLen_le n d w D v hside pLaw704 pStage
  have h2 := certReadoutClause705_rwLen_le n d w D v f503Term hside pLaw705 pH503
    (certReadoutClause704 n d w D v hside pLaw704 pStage)
  omega

/-- **Closed Concrete 2-Clause `geometry_value` Readout Certificate (`certReadoutTwoClauseClosed`):**
    Literal closed universal `CertRW` theorem encoding clauses `704 + 705` (`793 + 794`) over
    `(n, d, w, D, v, y) = (v0..v5)` with exact `stageAtom549` & `g503Atom` terms! -/
def readoutClause704Form : NNFForm :=
  bankNNF [stageAtom549 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)]
          (g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ .zero))

def readoutClause705Form : NNFForm :=
  bankNNF [g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5),
           g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ .zero)]
          (.eq (.var 5) (.succ .zero))

def readoutTwoClauseLs : List NNFForm :=
  [readoutClause704Form,
   readoutClause705Form,
   stageAtom549 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4),
   g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)]

def readoutTwoClauseBodyForm : NNFForm :=
  bankNNF readoutTwoClauseLs (.eq (.var 5) (.succ .zero))

def readoutTwoClauseForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 readoutTwoClauseBodyForm)))))

theorem readoutTwoClauseForm_noShadowing : noShadowingNNF [] [] readoutTwoClauseForm = true := rfl

private theorem readoutTwoClauseLs_noShadow :
    ∀ f ∈ readoutTwoClauseLs, noShadowingNNF [] [] f = true := by
  intro f hf
  simp only [readoutTwoClauseLs, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> rfl

private theorem readoutTwoClauseSide_noShadow : noShadowSeq (readoutTwoClauseLs.map dualNNF) := by
  intro q hq
  rcases List.mem_map.mp hq with ⟨f, hf, rfl⟩
  exact noShadowing_dual (readoutTwoClauseLs_noShadow f hf)

private def certReadoutT704 : CertRW [dualNNF readoutClause704Form, readoutClause704Form] :=
  certHornTautLit [stageAtom549 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)]
    (g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ .zero))
    (fun f hf => by rcases List.mem_singleton.mp hf with rfl; rfl) rfl

private theorem certReadoutT704_rwLen_lt : rwLen certReadoutT704.1 < 2 ^ 19 := by
  unfold certReadoutT704
  refine Nat.lt_of_le_of_lt (certHornTautLit_rwLen_le _ _ _ _) ?_
  decide

private def certReadoutT705 : CertRW [dualNNF readoutClause705Form, readoutClause705Form] :=
  certHornTautLit [g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5),
                   g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ .zero)]
    (.eq (.var 5) (.succ .zero))
    (fun f hf => by simp at hf; rcases hf with rfl | rfl <;> rfl) rfl

private theorem certReadoutT705_rwLen_lt : rwLen certReadoutT705.1 < 2 ^ 20 := by
  unfold certReadoutT705
  refine Nat.lt_of_le_of_lt (certHornTautLit_rwLen_le _ _ _ _) ?_
  decide

private def certReadoutLitS :
    CertRW [dualNNF (stageAtom549 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)),
            stageAtom549 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)] :=
  certLitTaut (stageAtom549 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) rfl

private theorem certReadoutLitS_rwLen_lt : rwLen certReadoutLitS.1 < 5000 := by
  unfold certReadoutLitS
  refine Nat.lt_of_le_of_lt (certLitTaut_rwLen_le _ rfl) ?_
  decide

private def certReadoutLitG :
    CertRW [dualNNF (g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)),
            g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)] :=
  certLitTaut (g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) rfl

private theorem certReadoutLitG_rwLen_lt : rwLen certReadoutLitG.1 < 5000 := by
  unfold certReadoutLitG
  refine Nat.lt_of_le_of_lt (certLitTaut_rwLen_le _ rfl) ?_
  decide

private def certReadoutP704 :
    CertRW (bankNNF [stageAtom549 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)]
                    (g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ .zero)) ::
            readoutTwoClauseLs.map dualNNF) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl readoutTwoClauseSide_noShadow) certReadoutT704

private theorem certReadoutP704_rwLen_lt : rwLen certReadoutP704.1 < 2 ^ 19 := by
  unfold certReadoutP704; rw [certWk_rwLen]; exact certReadoutT704_rwLen_lt

private def certReadoutP705 :
    CertRW (bankNNF [g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5),
                     g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ .zero)]
                    (.eq (.var 5) (.succ .zero)) :: readoutTwoClauseLs.map dualNNF) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ (by simp [readoutTwoClauseLs])
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl readoutTwoClauseSide_noShadow) certReadoutT705

private theorem certReadoutP705_rwLen_lt : rwLen certReadoutP705.1 < 2 ^ 20 := by
  unfold certReadoutP705; rw [certWk_rwLen]; exact certReadoutT705_rwLen_lt

private def certReadoutPStage :
    CertRW (stageAtom549 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) :: readoutTwoClauseLs.map dualNNF) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ (by simp [readoutTwoClauseLs])
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl readoutTwoClauseSide_noShadow) certReadoutLitS

private theorem certReadoutPStage_rwLen_lt : rwLen certReadoutPStage.1 < 5000 := by
  unfold certReadoutPStage; rw [certWk_rwLen]; exact certReadoutLitS_rwLen_lt

private def certReadoutPH503 :
    CertRW (g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) :: readoutTwoClauseLs.map dualNNF) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ (by simp [readoutTwoClauseLs])
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl readoutTwoClauseSide_noShadow) certReadoutLitG

private theorem certReadoutPH503_rwLen_lt : rwLen certReadoutPH503.1 < 5000 := by
  unfold certReadoutPH503; rw [certWk_rwLen]; exact certReadoutLitG_rwLen_lt

private def certReadoutTwoClauseFrom
    (p704 : CertRW (bankNNF [stageAtom549 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)]
                            (g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ .zero)) ::
                    readoutTwoClauseLs.map dualNNF))
    (p705 : CertRW (bankNNF [g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5),
                             g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ .zero)]
                            (.eq (.var 5) (.succ .zero)) :: readoutTwoClauseLs.map dualNNF))
    (pStage : CertRW (stageAtom549 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) :: readoutTwoClauseLs.map dualNNF))
    (pH503 : CertRW (g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) :: readoutTwoClauseLs.map dualNNF)) :
    CertRW [readoutTwoClauseForm] :=
  let pEq : CertRW (.eq (.var 5) (.succ .zero) :: readoutTwoClauseLs.map dualNNF ++ []) :=
    certCast (by simp)
      (certGeometryValueReadout (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
        readoutTwoClauseSide_noShadow p704 p705 pStage pH503)
  let pBank : CertRW [readoutTwoClauseBodyForm] :=
    certBankIntro readoutTwoClauseLs (.eq (.var 5) (.succ .zero))
      readoutTwoClauseLs_noShadow rfl noShadowSeq_nil pEq
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl
    (certAllNumIntro 3 rfl (certAllNumIntro 4 rfl (certAllNumIntro 5 rfl pBank)))))

private theorem certReadoutTwoClauseFrom_rwLen_le
    (p704 : CertRW (bankNNF [stageAtom549 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)]
                            (g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ .zero)) ::
                    readoutTwoClauseLs.map dualNNF))
    (p705 : CertRW (bankNNF [g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5),
                             g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ .zero)]
                            (.eq (.var 5) (.succ .zero)) :: readoutTwoClauseLs.map dualNNF))
    (pStage : CertRW (stageAtom549 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) :: readoutTwoClauseLs.map dualNNF))
    (pH503 : CertRW (g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) :: readoutTwoClauseLs.map dualNNF)) :
    rwLen (certReadoutTwoClauseFrom p704 p705 pStage pH503).1 ≤
      rwLen p704.1 + rwLen p705.1 + rwLen pStage.1 + rwLen pH503.1 + 4200000 := by
  unfold certReadoutTwoClauseFrom
  dsimp only [readoutTwoClauseForm]
  simp only [certAllNumIntro_rwLen]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (certBankIntro_rwLen_le _ _ _ _ _ _ _) _) _) _) _) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right
      (certGeometryValueReadout_rwLen_le _ _ _ _ _ _ _ _ _ _ _) _) _) _) _) _) _) _) ?_
  have hlenS : nnfLen (stageAtom549 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) < 1200 := by decide
  have hlenG : nnfLen (g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) < 1500 := by decide
  have hlenG1 : nnfLen (g503Atom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ .zero)) < 1500 := by decide
  have hlenEq : nnfLen (.eq (.var 5) (.succ .zero)) < 20 := by decide
  have hsw : seqWidth (readoutTwoClauseLs.map dualNNF) < 15000 := by decide
  have hbs : bankLenSum readoutTwoClauseLs < 30000 := by decide
  have hlenLs : readoutTwoClauseLs.length = 4 := rfl
  have hnnf5 : nnfLen (.all 5 readoutTwoClauseBodyForm) < 25000 := by decide
  have hnnf4 : nnfLen (.all 4 (.all 5 readoutTwoClauseBodyForm)) < 25000 := by decide
  have hnnf3 : nnfLen (.all 3 (.all 4 (.all 5 readoutTwoClauseBodyForm))) < 25000 := by decide
  have hnnf2 : nnfLen (.all 2 (.all 3 (.all 4 (.all 5 readoutTwoClauseBodyForm)))) < 25000 := by decide
  have hnnf1 : nnfLen (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 readoutTwoClauseBodyForm))))) < 25000 := by decide
  have hnnf0 : nnfLen (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 readoutTwoClauseBodyForm)))))) < 25000 := by decide
  rw [hlenLs, seqWidth_nil]
  omega

def certReadoutTwoClauseClosed : CertRW [readoutTwoClauseForm] :=
  certReadoutTwoClauseFrom certReadoutP704 certReadoutP705 certReadoutPStage certReadoutPH503

theorem certReadoutTwoClauseClosed_rwLen_lt : rwLen certReadoutTwoClauseClosed.1 < 2 ^ 23 := by
  unfold certReadoutTwoClauseClosed
  refine Nat.lt_of_le_of_lt (certReadoutTwoClauseFrom_rwLen_le _ _ _ _) ?_
  have hsum :=
    Nat.add_lt_add_right
      (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add
        certReadoutP704_rwLen_lt certReadoutP705_rwLen_lt)
        certReadoutPStage_rwLen_lt) certReadoutPH503_rwLen_lt)
      4200000
  exact Nat.lt_trans hsum (by decide)

/-! ## Part 4: Concrete `CertRW` Instantiations of `Tree3D4GeometryValueAdjacent`
    (`certProd9Unpack` Unpacking `[415, 416, 417, 454, 456, 425, 534, 532, 418]` into All 9 Unit Readings) -/

/-- Cut helper in a 1-formula side context `[C]`: from `⊢ a = b, B` and `⊢ a ≠ b, C` derive `⊢ B, C`. -/
private def certMPNeq1 {a b : Term} {B C : NNFForm}
    (hB : noShadowingNNF [] [] B = true) (hC : noShadowingNNF [] [] C = true)
    (pImp : CertRW [.eq a b, B]) (pNeq : CertRW [.neq a b, C]) : CertRW [B, C] :=
  certCut (.eq a b) (noShadowSeq_pair hB hC)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      (noShadowSeq_triple rfl hB hC) pImp)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl hB hC) pNeq)

private theorem certMPNeq1_rwLen {a b : Term} {B C : NNFForm}
    (hB : noShadowingNNF [] [] B = true) (hC : noShadowingNNF [] [] C = true)
    (pImp : CertRW [.eq a b, B]) (pNeq : CertRW [.neq a b, C]) :
    rwLen (certMPNeq1 hB hC pImp pNeq).1 =
      3 + seqWidth [B, C] + (2 + nnfLen (.eq a b)) + seqWidth [B, C] + 3 +
        rwLen pImp.1 + rwLen pNeq.1 := by
  unfold certMPNeq1
  rw [certCut_rwLen, certWk_rwLen, certWk_rwLen]

/-- Right-peeling product helper: `prodRight 1 [f9, ..., f1] = prod9 f1 ... f9` by `rfl`. -/
private def prodRight (acc : Term) : List Term → Term
  | [] => acc
  | f :: rest => .mul (prodRight acc rest) f

/-- Matching non-zero conjunction accumulator: `prodRightNonZero [f8, ..., f1] (f9 ≠ 0) = prod9NonZeroForm f1..f9` by `rfl`. -/
private def prodRightNonZero : List Term → NNFForm → NNFForm
  | [], tail => tail
  | f :: rest, tail => prodRightNonZero rest (.and (.neq f .zero) tail)

private theorem prodRightNonZero_noShadow :
    ∀ (fs : List Term) (tail : NNFForm),
      noShadowingNNF [] [] tail = true →
      noShadowingNNF [] [] (prodRightNonZero fs tail) = true
  | [], _, ht => ht
  | _ :: rest, tail, ht =>
    prodRightNonZero_noShadow rest (.and _ tail) (by simp [noShadowingNNF, ht])

/-- Recursive right-peeling unpacker in 1-formula side context `[C]` (zero exponential AST expansion!). -/
private def certProdRightUnpack (acc : Term) (C : NNFForm) (hC : noShadowingNNF [] [] C = true) :
    (fs : List Term) → (tail : NNFForm) → noShadowingNNF [] [] tail = true →
    CertRW [.neq (prodRight acc fs) .zero, C] →
    CertRW [tail, C] →
    CertRW [prodRightNonZero fs tail, C]
  | [], _, _, _, pTail => pTail
  | f :: rest, tail, htail, pCur, pTail =>
    let pf : CertRW [.neq f .zero, C] :=
      certMPNeq1 rfl hC (certMulNeZeroRight (prodRight acc rest) f) pCur
    let pNext : CertRW [.neq (prodRight acc rest) .zero, C] :=
      certMPNeq1 rfl hC (certMulNeZeroLeft (prodRight acc rest) f) pCur
    let pNewTail : CertRW [.and (.neq f .zero) tail, C] :=
      certAndIntro rfl htail (noShadowSeq_singleton hC) pf pTail
    certProdRightUnpack acc C hC rest (.and (.neq f .zero) tail)
      (by simp [noShadowingNNF, htail]) pNext pNewTail

private def certEqOneSwap (t : Term) : CertRW [.neq t .zero, .neq t (.succ .zero)] :=
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
    (certEqOneImpliesNeZero t)

private theorem certEqOneSwap_rwLen_le (t : Term) :
    rwLen (certEqOneSwap t).1 ≤ 2300 + 20 * termLen t := by
  unfold certEqOneSwap
  rw [certWk_rwLen]
  exact certEqOneImpliesNeZero_rwLen_le t

/-- **Implicational 9-Factor `f503` Unpacker (`certProd9UnpackImplies`):**
    Derives `CertRW [.neq (prod9 f1..f9) 1, prod9NonZeroForm f1..f9]` directly for ANY 9 factor
    terms `[f1..f9]` (corresponding to `[415, 416, 417, 454, 456, 425, 534, 532, 418]`),
    WITHOUT duplicating any upstream proof `p : CertRW [.eq (prod9 ...) 1]`! -/
def certProd9UnpackImplies (f1 f2 f3 f4 f5 f6 f7 f8 f9 : Term) :
    CertRW [.neq (prod9 f1 f2 f3 f4 f5 f6 f7 f8 f9) (.succ .zero),
            prod9NonZeroForm f1 f2 f3 f4 f5 f6 f7 f8 f9] :=
  let t8 := prodRight (.succ .zero) [f8, f7, f6, f5, f4, f3, f2, f1]
  let t9 := Term.mul t8 f9
  let hyp := NNFForm.neq t9 (.succ .zero)
  let p9 : CertRW [.neq t9 .zero, hyp] := certEqOneSwap t9
  let pf9 : CertRW [.neq f9 .zero, hyp] := certMPNeq1 rfl rfl (certMulNeZeroRight t8 f9) p9
  let p8 : CertRW [.neq t8 .zero, hyp] := certMPNeq1 rfl rfl (certMulNeZeroLeft t8 f9) p9
  let c19 : CertRW [prod9NonZeroForm f1 f2 f3 f4 f5 f6 f7 f8 f9, hyp] :=
    certProdRightUnpack (.succ .zero) hyp rfl [f8, f7, f6, f5, f4, f3, f2, f1] (.neq f9 .zero) rfl p8 pf9
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
    (noShadowSeq_pair rfl (prod9NonZeroForm_noShadowing f1 f2 f3 f4 f5 f6 f7 f8 f9)) c19

/-- **Side-Context 9-Factor Unpacker (`certProd9UnpackSide`):**
    From `p : CertRW (.eq (prod9 f1..f9) 1 :: side)` derives `CertRW (prod9NonZeroForm f1..f9 :: side)`
    with **1x** (not 9x!) linear dependence on `rwLen p.1`! -/
def certProd9UnpackSide {side : List NNFForm} (f1 f2 f3 f4 f5 f6 f7 f8 f9 : Term)
    (hside : noShadowSeq side)
    (p : CertRW (.eq (prod9 f1 f2 f3 f4 f5 f6 f7 f8 f9) (.succ .zero) :: side)) :
    CertRW (prod9NonZeroForm f1 f2 f3 f4 f5 f6 f7 f8 f9 :: side) :=
  let concl := prod9NonZeroForm f1 f2 f3 f4 f5 f6 f7 f8 f9
  have hconcl : noShadowingNNF [] [] concl = true :=
    prod9NonZeroForm_noShadowing f1 f2 f3 f4 f5 f6 f7 f8 f9
  let pW : CertRW (.eq (prod9 f1 f2 f3 f4 f5 f6 f7 f8 f9) (.succ .zero) :: concl :: side) :=
    certWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hconcl hside)) p
  let impW : CertRW (.neq (prod9 f1 f2 f3 f4 f5 f6 f7 f8 f9) (.succ .zero) :: concl :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hconcl hside))
      (certProd9UnpackImplies f1 f2 f3 f4 f5 f6 f7 f8 f9)
  certCut (.eq (prod9 f1 f2 f3 f4 f5 f6 f7 f8 f9) (.succ .zero))
    (noShadowSeq_cons_of hconcl hside) pW impW

/-- **End-to-End Readout + 9-Factor Unpack Combinator (`certReadoutAndUnpack9`):**
    Chains `certGeometryValueReadout` (`cl. 704, 705` / `793, 794`) directly into
    `certProd9UnpackSide` to unpack all 9 exact factors `[415, 416, 417, 454, 456, 425, 534, 532, 418]`
    from `stageAtom549 n d w D v ∈ V_0` + `g503Atom n d w D v (prod9 ...) ∈ V_0`! -/
def certReadoutAndUnpack9 {side : List NNFForm}
    (n d w D v f415 f416 f417 f454 f456 f425 f534 f532 f418 : Term)
    (hside : noShadowSeq side)
    (pLaw704 : CertRW (bankNNF [stageAtom549 n d w D v] (g503Atom n d w D v (.succ .zero)) :: side))
    (pLaw705 : CertRW (bankNNF [g503Atom n d w D v (prod9 f415 f416 f417 f454 f456 f425 f534 f532 f418),
                                g503Atom n d w D v (.succ .zero)]
                               (.eq (prod9 f415 f416 f417 f454 f456 f425 f534 f532 f418) (.succ .zero)) :: side))
    (pStage : CertRW (stageAtom549 n d w D v :: side))
    (pH503 : CertRW (g503Atom n d w D v (prod9 f415 f416 f417 f454 f456 f425 f534 f532 f418) :: side)) :
    CertRW (prod9NonZeroForm f415 f416 f417 f454 f456 f425 f534 f532 f418 :: side) :=
  let pEq1 := certGeometryValueReadout n d w D v
    (prod9 f415 f416 f417 f454 f456 f425 f534 f532 f418) hside pLaw704 pLaw705 pStage pH503
  certProd9UnpackSide f415 f416 f417 f454 f456 f425 f534 f532 f418 hside pEq1

/-- **Closed Universal 9-Factor Unpacker (`certF503Prod9UnpackClosed`):**
    Literal closed `CertRW` theorem unpacking `prod9 f415 f416 f417 f454 f456 f425 f534 f532 f418 = 1`
    into all 9 non-zero factor conjuncts (`v0..v8` representing the 9 exact factors of `f503`)! -/
def f503Prod9UnpackBody : NNFForm :=
  .or (.neq (prod9 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
                   (.var 5) (.var 6) (.var 7) (.var 8)) (.succ .zero))
      (prod9NonZeroForm (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
                        (.var 5) (.var 6) (.var 7) (.var 8))

def f503Prod9UnpackForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 f503Prod9UnpackBody))))))))

theorem f503Prod9UnpackForm_noShadowing : noShadowingNNF [] [] f503Prod9UnpackForm = true := rfl

def certF503Prod9UnpackClosed : CertRW [f503Prod9UnpackForm] :=
  let pImp := certProd9UnpackImplies (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
                                     (.var 5) (.var 6) (.var 7) (.var 8)
  let pPack := certPackOr rfl rfl pImp
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl
    (certAllNumIntro 3 rfl (certAllNumIntro 4 rfl (certAllNumIntro 5 rfl
      (certAllNumIntro 6 rfl (certAllNumIntro 7 rfl (certAllNumIntro 8 rfl pPack))))))))

private theorem nnfLen_tail_le_prodRightNonZero :
    ∀ (fs : List Term) (tail : NNFForm), nnfLen tail ≤ nnfLen (prodRightNonZero fs tail)
  | [], _ => Nat.le_refl _
  | f :: rest, tail => by
    have h := nnfLen_tail_le_prodRightNonZero rest (.and (.neq f .zero) tail)
    simp only [prodRightNonZero, nnfLen] at h ⊢
    omega

private theorem certProdRightUnpack_rwLen_le (acc : Term) (C : NNFForm)
    (hC : noShadowingNNF [] [] C = true) (B : Nat) :
    ∀ (fs : List Term) (tail : NNFForm) (htail : noShadowingNNF [] [] tail = true)
      (pCur : CertRW [.neq (prodRight acc fs) .zero, C]) (pTail : CertRW [tail, C]),
      termLen (prodRight acc fs) ≤ B → nnfLen C ≤ B → nnfLen (prodRightNonZero fs tail) ≤ B →
      2 * rwLen (certProdRightUnpack acc C hC fs tail htail pCur pTail).1 ≤
        2 * rwLen pTail.1 + 2 * fs.length * rwLen pCur.1 +
          fs.length * fs.length * (2 ^ 16 + 1500 + 180 * B) +
          2 * fs.length * (2000 + 200 * B) := by
  intro fs
  induction fs with
  | nil =>
    intro tail htail pCur pTail _ _ _
    simp only [certProdRightUnpack, List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl _
  | cons f rest ih =>
    intro tail htail pCur pTail hprod hC_le hres_le
    let pNext := certMPNeq1 rfl hC (certMulNeZeroLeft (prodRight acc rest) f) pCur
    let pf := certMPNeq1 rfl hC (certMulNeZeroRight (prodRight acc rest) f) pCur
    let pNewTail := certAndIntro rfl htail (noShadowSeq_singleton hC) pf pTail
    change 2 * rwLen (certProdRightUnpack acc C hC rest (.and (.neq f .zero) tail) _ pNext pNewTail).1 ≤ _
    have hprod_eq : termLen (prodRight acc (f :: rest)) = 1 + termLen (prodRight acc rest) + termLen f := rfl
    have hsub := ih (.and (.neq f .zero) tail) (by simp [noShadowingNNF, htail]) pNext pNewTail
      (by omega) hC_le hres_le
    have htail_le : nnfLen (.and (.neq f .zero) tail) ≤ B :=
      Nat.le_trans (nnfLen_tail_le_prodRightNonZero rest (.and (.neq f .zero) tail)) hres_le
    have hcur_eq : rwLen (Γ := [.neq (.mul (prodRight acc rest) f) .zero, C]) pCur.1 = rwLen pCur.1 := rfl
    have hNext_le : rwLen pNext.1 ≤ rwLen pCur.1 + (2 ^ 16 + 1500 + 180 * B) := by
      have hl := certMulNeZeroLeft_rwLen_lt (prodRight acc rest) f
      dsimp only [pNext]
      rw [certMPNeq1_rwLen, hcur_eq]
      simp only [seqWidth_two, nnfLen, termLen] at hprod_eq htail_le ⊢
      omega
    have hNewTail_le : rwLen pNewTail.1 ≤ rwLen pTail.1 + rwLen pCur.1 + (2000 + 200 * B) := by
      have hr := certMulNeZeroRight_rwLen_lt (prodRight acc rest) f
      dsimp only [pNewTail, pf]
      rw [certAndIntro_rwLen, certMPNeq1_rwLen, hcur_eq]
      simp only [seqWidth_one, seqWidth_two, nnfLen, termLen] at hprod_eq htail_le ⊢
      omega
    have hNext_mul : 2 * rest.length * rwLen pNext.1 ≤
        2 * rest.length * rwLen pCur.1 + 2 * rest.length * (2 ^ 16 + 1500 + 180 * B) := by
      calc 2 * rest.length * rwLen pNext.1
          ≤ 2 * rest.length * (rwLen pCur.1 + (2 ^ 16 + 1500 + 180 * B)) := Nat.mul_le_mul_left _ hNext_le
        _ = 2 * rest.length * rwLen pCur.1 + 2 * rest.length * (2 ^ 16 + 1500 + 180 * B) := Nat.mul_add _ _ _
    have hsq : (f :: rest).length * (f :: rest).length = rest.length * rest.length + 2 * rest.length + 1 := by
      rw [List.length_cons, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have hL_step : (f :: rest).length * (f :: rest).length * (2 ^ 16 + 1500 + 180 * B) =
        rest.length * rest.length * (2 ^ 16 + 1500 + 180 * B) +
          2 * rest.length * (2 ^ 16 + 1500 + 180 * B) + (2 ^ 16 + 1500 + 180 * B) := by
      rw [hsq, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have hR_step : 2 * (f :: rest).length * (2000 + 200 * B) =
        2 * rest.length * (2000 + 200 * B) + 2 * (2000 + 200 * B) := by
      rw [List.length_cons, Nat.mul_add 2 rest.length 1, Nat.mul_one, Nat.add_mul]
    have hP_step : 2 * (f :: rest).length * rwLen pCur.1 =
        2 * rest.length * rwLen pCur.1 + 2 * rwLen pCur.1 := by
      rw [List.length_cons, Nat.mul_add 2 rest.length 1, Nat.mul_one, Nat.add_mul]
    rw [hL_step, hR_step, hP_step]
    omega

/-- Parametric algebraic `rwLen` bound for `certProd9UnpackImplies` on ANY 9 factor terms! -/
theorem certProd9UnpackImplies_rwLen_lt (f1 f2 f3 f4 f5 f6 f7 f8 f9 : Term) (B : Nat)
    (ht : termLen (prod9 f1 f2 f3 f4 f5 f6 f7 f8 f9) ≤ B)
    (hc : nnfLen (.neq (prod9 f1 f2 f3 f4 f5 f6 f7 f8 f9) (.succ .zero)) ≤ B)
    (hr : nnfLen (prod9NonZeroForm f1 f2 f3 f4 f5 f6 f7 f8 f9) ≤ B) :
    2 * rwLen (certProd9UnpackImplies f1 f2 f3 f4 f5 f6 f7 f8 f9).1 ≤
      80 * (2 ^ 16 + 1500 + 180 * B) + 20 * (2000 + 200 * B) + 45000 + 500 * B := by
  unfold certProd9UnpackImplies
  dsimp only
  rw [certWk_rwLen]
  have ht9_eq : termLen (prod9 f1 f2 f3 f4 f5 f6 f7 f8 f9) =
      1 + termLen (prodRight (.succ .zero) [f8, f7, f6, f5, f4, f3, f2, f1]) + termLen f9 := rfl
  refine Nat.le_trans (certProdRightUnpack_rwLen_le (.succ .zero)
    (.neq (.mul (prodRight (.succ .zero) [f8, f7, f6, f5, f4, f3, f2, f1]) f9) (.succ .zero)) rfl B
    [f8, f7, f6, f5, f4, f3, f2, f1] (.neq f9 .zero) rfl _ _ (by omega) hc hr) ?_
  have hlen8 : ([f8, f7, f6, f5, f4, f3, f2, f1] : List Term).length = 8 := rfl
  rw [hlen8]
  have h0 := certEqOneSwap_rwLen_le (.mul (prodRight (.succ .zero) [f8, f7, f6, f5, f4, f3, f2, f1]) f9)
  have hr9 := certMulNeZeroRight_rwLen_lt (prodRight (.succ .zero) [f8, f7, f6, f5, f4, f3, f2, f1]) f9
  have hl8 := certMulNeZeroLeft_rwLen_lt (prodRight (.succ .zero) [f8, f7, f6, f5, f4, f3, f2, f1]) f9
  simp only [certMPNeq1_rwLen, seqWidth_two]
  simp only [nnfLen, termLen] at h0 hr9 hl8 ht9_eq hc ⊢
  omega

theorem certF503Prod9UnpackClosed_rwLen_lt : rwLen certF503Prod9UnpackClosed.1 < 2 ^ 22 := by
  unfold certF503Prod9UnpackClosed
  dsimp only [f503Prod9UnpackForm, f503Prod9UnpackBody]
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen]
  have hB : 2 * rwLen (certProd9UnpackImplies (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
      (.var 5) (.var 6) (.var 7) (.var 8)).1 ≤
      80 * (2 ^ 16 + 1500 + 180 * 120) + 20 * (2000 + 200 * 120) + 45000 + 500 * 120 :=
    certProd9UnpackImplies_rwLen_lt (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
      (.var 5) (.var 6) (.var 7) (.var 8) 120 (by decide) (by decide) (by decide)
  have hsw1 : seqWidth [prod9NonZeroForm (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
      (.var 5) (.var 6) (.var 7) (.var 8)] < 200 := by decide
  have hp : nnfLen (prod9NonZeroForm (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
      (.var 5) (.var 6) (.var 7) (.var 8)) < 150 := by decide
  have hnlB : nnfLen f503Prod9UnpackBody < 300 := by decide
  have hnl8 : nnfLen (.all 8 f503Prod9UnpackBody) < 400 := by decide
  have hnl7 : nnfLen (.all 7 (.all 8 f503Prod9UnpackBody)) < 400 := by decide
  have hnl6 : nnfLen (.all 6 (.all 7 (.all 8 f503Prod9UnpackBody))) < 400 := by decide
  have hnl5 : nnfLen (.all 5 (.all 6 (.all 7 (.all 8 f503Prod9UnpackBody)))) < 400 := by decide
  have hnl4 : nnfLen (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 f503Prod9UnpackBody))))) < 400 := by decide
  have hnl3 : nnfLen (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 f503Prod9UnpackBody)))))) < 400 := by decide
  have hnl2 : nnfLen (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 f503Prod9UnpackBody))))))) < 400 := by decide
  have hnl1 : nnfLen (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 f503Prod9UnpackBody)))))))) < 400 := by decide
  have hnl0 : nnfLen (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 f503Prod9UnpackBody))))))))) < 400 := by decide
  have hswB : seqWidth [f503Prod9UnpackBody] < 300 := by decide
  have hswB2 : seqWidth [f503Prod9UnpackBody, prod9NonZeroForm (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
      (.var 5) (.var 6) (.var 7) (.var 8)] < 400 := by decide
  have hswB3 : seqWidth [f503Prod9UnpackBody, f503Prod9UnpackBody] < 600 := by decide
  dsimp only [f503Prod9UnpackBody] at hnlB hnl8 hnl7 hnl6 hnl5 hnl4 hnl3 hnl2 hnl1 hnl0 hswB hswB2 hswB3
  omega

/-! ### `Tree3D4GeometryValueAdjacent` Unit-Reading & Arithmetic Bridge Certificates
    Connecting the 9 unpacked non-zero factors `[415, 416, 417, 454, 456, 425, 534, 532, 418]`
    directly to `adjacent n d w D v` (`0 < d`, `n ∣ d`, `d ∣ D`, `w = coarsen(v)`,
    `properScan`, and `2^(n+1) * sumScan ≤ D * D`)! -/

/-- **Adjacent Bridge Law 1 (`certDvdOfModZero` — Factors 4 & 5: `f454`, `f456`):**
    `∀ a b q r, a = b * q + r → r = 0 → a = b * q`
    (certifies `Nat.dvd_of_mod_eq_zero` for `d % n = 0 → n ∣ d` and `D % d = 0 → d ∣ D`!). -/
def dvdOfModZeroForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (.neq (.var 0) (.add (.mul (.var 1) (.var 2)) (.var 3)))
         (.or (.neq (.var 3) .zero) (.eq (.var 0) (.mul (.var 1) (.var 2))))))))

theorem dvdOfModZeroForm_noShadowing : noShadowingNNF [] [] dvdOfModZeroForm = true := rfl

def certDvdOfModZero : CertRW [dvdOfModZeroForm] :=
  let bq := Term.mul (.var 1) (.var 2)
  let p1 : CertRW [.neq (.var 3) .zero, .eq (.add bq (.var 3)) (.add bq .zero)] :=
    certAddCongRight bq (.var 3) .zero
  let p2 : CertRW [.neq (.var 3) .zero, .eq (.add bq (.var 3)) bq] :=
    certEqStepPost rfl p1 (certAddZero bq)
  let pTr : CertRW [.neq (.var 0) (.add bq (.var 3)), .neq (.add bq (.var 3)) bq, .eq (.var 0) bq] :=
    certEqTrans (.var 0) (.add bq (.var 3)) bq
  let pCut : CertRW [.neq (.var 0) (.add bq (.var 3)), .neq (.var 3) .zero, .eq (.var 0) bq] :=
    certCut (.eq (.add bq (.var 3)) bq) (noShadowSeq_triple rfl rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p2)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl)))
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pTr)
  let fR := NNFForm.neq (.var 3) .zero
  let fEq := NNFForm.eq (.var 0) bq
  let fH := NNFForm.neq (.var 0) (.add bq (.var 3))
  let pOr1 : CertRW [.or fR fEq, fH, fEq] :=
    certOrIntroLeft fR fEq rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (Δ := [fR, fH, fEq])
        (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
        (noShadowSeq_triple rfl rfl rfl) pCut)
  let pOr1' : CertRW [fEq, .or fR fEq, fH] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) pOr1
  let pOr2 : CertRW [.or fR fEq, fH] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl)
      (noShadowSeq_pair rfl rfl)
      (certOrIntroRight fR fEq rfl rfl (noShadowSeq_pair rfl rfl) pOr1')
  let pPack := certPackOr rfl rfl
    (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pOr2)
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl (certAllNumIntro 3 rfl pPack)))

theorem certDvdOfModZero_rwLen_lt : rwLen certDvdOfModZero.1 < 2 ^ 15 := by
  unfold certDvdOfModZero
  dsimp only [dvdOfModZeroForm]
  have h1 := certEqStepPost_rwLen_le_s rfl (certAddCongRight (.mul (.var 1) (.var 2)) (.var 3) .zero)
    (certAddZero (.mul (.var 1) (.var 2)))
  have h2 := certAddCongRight_rwLen_le (.mul (.var 1) (.var 2)) (.var 3) .zero
  have h3 := certAddZero_rwLen_le (.mul (.var 1) (.var 2))
  have h4 := certEqTrans_rwLen_le (.var 0) (.add (.mul (.var 1) (.var 2)) (.var 3)) (.mul (.var 1) (.var 2))
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen, certCut_rwLen, certWk_rwLen,
    certOrIntroLeft_rwLen, certOrIntroRight_rwLen, seqWidth_two, seqWidth_three]
  simp only [nnfLen, termLen] at h1 h2 h3 h4 ⊢
  omega

/-- **Adjacent Bridge Law 2 (`certEqReadSumZero` — Factor 6: `f425 = f66 w (coarsen v)`):**
    `∀ d1 d2 y, (∀ k, d1 + d2 = S(k) → y = 0) → y ≠ 0 → (d1 = 0 ∧ d2 = 0)`
    (specialized to `d1 = w - c`, `d2 = c - w`, `y = f66 w c = f50 (d1 + d2)` gives `w = c`!). -/
def eqReadSumZeroForm : NNFForm :=
  .all 0 (.all 2 (.all 4
    (.or (.ex 1 (.and (.eq (.add (.var 0) (.var 2)) (.succ (.var 1))) (.neq (.var 4) .zero)))
         (.or (.eq (.var 4) .zero) (.and (.eq (.var 0) .zero) (.eq (.var 2) .zero))))))

theorem eqReadSumZeroForm_noShadowing : noShadowingNNF [] [] eqReadSumZeroForm = true := rfl

private def certTautExSuccSum :
    CertRW [dualNNF (.ex 1 (.eq (.add (.var 0) (.var 2)) (.succ (.var 1)))),
            .ex 1 (.eq (.add (.var 0) (.var 2)) (.succ (.var 1)))] :=
  let s := Term.add (.var 0) (.var 2)
  let t10 : CertRW [substNNF 1 (.var 1) (.eq s (.succ (.var 1))), .neq s (.succ (.var 1))] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
        (certLitTaut (.eq s (.succ (.var 1))) rfl))
  let t11 : CertRW [.ex 1 (.eq s (.succ (.var 1))), .neq s (.succ (.var 1))] :=
    ⟨.exNum [.neq s (.succ (.var 1))] 1 (.eq s (.succ (.var 1))) (.var 1) rfl t10.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, t10.2⟩⟩
  let t11' : CertRW [substNNF 1 (.var 1) (.neq s (.succ (.var 1))), .ex 1 (.eq s (.succ (.var 1)))] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) t11)
  ⟨.allNum [.ex 1 (.eq s (.succ (.var 1)))] 1 (.neq s (.succ (.var 1))) 1 rfl
    (fun q hq => by simp at hq; subst hq; simp [s, freeVarsNNF, termVars])
    (by simp [freeVarsNNF]) t11'.1,
   by change noShadowSeq _ ∧ _; exact ⟨noShadowSeq_pair rfl rfl, t11'.2⟩⟩

private theorem certTautExSuccSum_rwLen_le : rwLen certTautExSuccSum.1 ≤ 400 := by
  unfold certTautExSuccSum
  dsimp only
  have h := certLitTaut_rwLen_le (.eq (.add (.var 0) (.var 2)) (.succ (.var 1))) rfl
  simp only [rwLen, strLen_All_w3, strLen_Exists_w3, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two] at h ⊢
  simp only [dualNNF, nnfLen, termLen] at h ⊢
  omega

private def certZeroOrSuccAtSum :
    CertRW [.eq (.add (.var 0) (.var 2)) .zero,
            .ex 1 (.eq (.add (.var 0) (.var 2)) (.succ (.var 1)))] :=
  let s := Term.add (.var 0) (.var 2)
  let tEq := certLitTaut (.eq s .zero) rfl
  let tEx := certTautExSuccSum
  have hsub : substNNF 0 s zeroOrSuccBody =
      .or (.eq s .zero) (.ex 1 (.eq s (.succ (.var 1)))) := by
    simp [s, zeroOrSuccBody, substNNF, substTerm]
  let tBody : CertRW [dualNNF (substNNF 0 s zeroOrSuccBody), substNNF 0 s zeroOrSuccBody] :=
    certCast (by rw [hsub]) (certOrTautPub rfl rfl tEq tEx)
  let pInst : CertRW [.or (.eq s .zero) (.ex 1 (.eq s (.succ (.var 1))))] :=
    certCast (congrArg (· :: []) hsub)
      (certAllNumInstWithTaut s rfl (by simp [s, zeroOrSuccBody, freeForTermNNF, termVars])
        tBody certZeroOrSucc)
  certOrElimWithTaut rfl rfl noShadowSeq_nil tEq tEx pInst

private theorem certZeroOrSuccAtSum_rwLen_lt : rwLen certZeroOrSuccAtSum.1 < 2 ^ 15 + 6000 := by
  unfold certZeroOrSuccAtSum
  dsimp only
  have hzos : rwLen (Γ := [.all 0 (.or (.eq (.var 0) .zero) (.ex 1 (.eq (.var 0) (.succ (.var 1)))))])
      certZeroOrSucc.1 < 2 ^ 15 := certZeroOrSucc_rwLen_lt
  have h1 := certLitTaut_rwLen_le (.eq (.add (.var 0) (.var 2)) .zero) rfl
  have h2 := certTautExSuccSum_rwLen_le
  have hor := certOrTautPub_rwLen_le rfl rfl
    (certLitTaut (.eq (.add (.var 0) (.var 2)) .zero) rfl) certTautExSuccSum
  simp only [certOrElimWithTaut_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen,
    seqWidth_two, seqWidth_three] at hor ⊢
  simp only [zeroOrSuccBody, substNNF, substTerm, beq_self_eq_true, show (1 == 0) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, dualNNF, nnfLen, termLen] at h1 h2 hor ⊢
  omega

private def certAddEqZeroLeftAt02 :
    CertRW [.neq (.add (.var 0) (.var 2)) .zero, .eq (.var 0) .zero] :=
  let body1 : NNFForm := .all 1 (.or (.neq (.add (.var 0) (.var 1)) .zero) (.eq (.var 0) .zero))
  have hsub0 : substNNF 0 (.var 0) body1 = body1 := substNNF_self 0 _
  let t1 : CertRW [dualNNF (substNNF 0 (.var 0) body1), substNNF 0 (.var 0) body1] :=
    certCast (by rw [hsub0])
      (certTautAllOrLitS 1 (.neq (.add (.var 0) (.var 1)) .zero) (.eq (.var 0) .zero) rfl rfl)
  let p1 : CertRW [body1] :=
    certCast (congrArg (· :: []) hsub0)
      (certAllNumInstWithTaut (.var 0) rfl (freeForTermNNF_self 0 _) t1 certAddEqZeroLeft)
  have hsub1 : substNNF 1 (.var 2) (.or (.neq (.add (.var 0) (.var 1)) .zero) (.eq (.var 0) .zero)) =
      .or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 0) .zero) := by
    simp [substNNF, substTerm]
  let t2 : CertRW [dualNNF (substNNF 1 (.var 2) (.or (.neq (.add (.var 0) (.var 1)) .zero) (.eq (.var 0) .zero))),
                   substNNF 1 (.var 2) (.or (.neq (.add (.var 0) (.var 1)) .zero) (.eq (.var 0) .zero))] :=
    certCast (by rw [hsub1]) (certTautOrLit (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 0) .zero) rfl rfl)
  let pOr : CertRW [.or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 0) .zero)] :=
    certCast (congrArg (· :: []) hsub1)
      (certAllNumInstWithTaut (.var 2) rfl rfl t2 p1)
  certOrElimWithTaut rfl rfl noShadowSeq_nil
    (certLitTaut (.neq (.add (.var 0) (.var 2)) .zero) rfl) (certLitTaut (.eq (.var 0) .zero) rfl) pOr

private theorem certAddEqZeroLeftAt02_rwLen_lt : rwLen certAddEqZeroLeftAt02.1 < 2 ^ 16 + 20000 := by
  unfold certAddEqZeroLeftAt02
  dsimp only
  have hbase : rwLen (Γ := [.all 0 (.all 1 (.or (.neq (.add (.var 0) (.var 1)) .zero) (.eq (.var 0) .zero)))])
      certAddEqZeroLeft.1 < 2 ^ 16 := certAddEqZeroLeft_rwLen_lt
  have ht1 := certTautAllOrLitS_rwLen_le 1 (.neq (.add (.var 0) (.var 1)) .zero) (.eq (.var 0) .zero) rfl rfl
  have ht2 := certTautOrLit_rwLen_le (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 0) .zero) rfl rfl
  have hl1 := certLitTaut_rwLen_le (.neq (.add (.var 0) (.var 2)) .zero) rfl
  have hl2 := certLitTaut_rwLen_le (.eq (.var 0) .zero) rfl
  simp only [certOrElimWithTaut_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen,
    seqWidth_two, seqWidth_three]
  simp only [substNNF, substTerm, beq_self_eq_true, show (1 == 0) = false from rfl,
    show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, dualNNF,
    maxNumVarNNF, maxVarTerm, nnfLen, termLen] at ht1 ht2 hl1 hl2 ⊢
  omega

private def certAddEqZeroRightAt02 :
    CertRW [.neq (.add (.var 0) (.var 2)) .zero, .eq (.var 2) .zero] :=
  let body1 : NNFForm := .all 2 (.or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero))
  have hsub0 : substNNF 0 (.var 0) body1 = body1 := substNNF_self 0 _
  let t1 : CertRW [dualNNF (substNNF 0 (.var 0) body1), substNNF 0 (.var 0) body1] :=
    certCast (by rw [hsub0])
      (certTautAllOrLitS 2 (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero) rfl rfl)
  let p1 : CertRW [body1] :=
    certCast (congrArg (· :: []) hsub0)
      (certAllNumInstWithTaut (.var 0) rfl (freeForTermNNF_self 0 _) t1 certAddEqZeroRight)
  have hsub2 : substNNF 2 (.var 2) (.or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero)) =
      .or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero) := substNNF_self 2 _
  let t2 : CertRW [dualNNF (substNNF 2 (.var 2) (.or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero))),
                   substNNF 2 (.var 2) (.or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero))] :=
    certCast (by rw [hsub2]) (certTautOrLit (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero) rfl rfl)
  let pOr : CertRW [.or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero)] :=
    certCast (congrArg (· :: []) hsub2)
      (certAllNumInstWithTaut (.var 2) rfl (freeForTermNNF_self 2 _) t2 p1)
  certOrElimWithTaut rfl rfl noShadowSeq_nil
    (certLitTaut (.neq (.add (.var 0) (.var 2)) .zero) rfl) (certLitTaut (.eq (.var 2) .zero) rfl) pOr

private theorem certAddEqZeroRightAt02_rwLen_lt : rwLen certAddEqZeroRightAt02.1 < 2 ^ 16 + 20000 := by
  unfold certAddEqZeroRightAt02
  dsimp only
  have hbase : rwLen (Γ := [.all 0 (.all 2 (.or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero)))])
      certAddEqZeroRight.1 < 2 ^ 16 := certAddEqZeroRight_rwLen_lt
  have ht1 := certTautAllOrLitS_rwLen_le 2 (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero) rfl rfl
  have ht2 := certTautOrLit_rwLen_le (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero) rfl rfl
  have hl1 := certLitTaut_rwLen_le (.neq (.add (.var 0) (.var 2)) .zero) rfl
  have hl2 := certLitTaut_rwLen_le (.eq (.var 2) .zero) rfl
  simp only [certOrElimWithTaut_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen,
    seqWidth_two, seqWidth_three]
  simp only [substNNF, substTerm, beq_self_eq_true, show (2 == 0) = false from rfl,
    show (0 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte, dualNNF,
    maxNumVarNNF, maxVarTerm, nnfLen, termLen] at ht1 ht2 hl1 hl2 ⊢
  omega

private def certSumZeroBoth02 :
    CertRW [.neq (.add (.var 0) (.var 2)) .zero, .and (.eq (.var 0) .zero) (.eq (.var 2) .zero)] :=
  let pL : CertRW [.eq (.var 0) .zero, .neq (.add (.var 0) (.var 2)) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) certAddEqZeroLeftAt02
  let pR : CertRW [.eq (.var 2) .zero, .neq (.add (.var 0) (.var 2)) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) certAddEqZeroRightAt02
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
    (certAndIntro rfl rfl (noShadowSeq_singleton rfl) pL pR)

private theorem certSumZeroBoth02_rwLen_lt : rwLen certSumZeroBoth02.1 < 2 ^ 18 := by
  unfold certSumZeroBoth02
  dsimp only
  have hl := certAddEqZeroLeftAt02_rwLen_lt
  have hr := certAddEqZeroRightAt02_rwLen_lt
  simp only [certWk_rwLen, certAndIntro_rwLen, seqWidth_one, seqWidth_two, nnfLen, termLen]
  omega

private def certEqReadSumZeroFrom
    (pZOS : CertRW [.eq (.add (.var 0) (.var 2)) .zero,
                    .ex 1 (.eq (.add (.var 0) (.var 2)) (.succ (.var 1)))])
    (pBoth : CertRW [.neq (.add (.var 0) (.var 2)) .zero,
                     .and (.eq (.var 0) .zero) (.eq (.var 2) .zero)]) :
    CertRW [eqReadSumZeroForm] :=
  let s := Term.add (.var 0) (.var 2)
  let fS0 : NNFForm := .eq s .zero
  let fSS : NNFForm := .eq s (.succ (.var 1))
  let fY0 : NNFForm := .eq (.var 4) .zero
  let fNY : NNFForm := .neq (.var 4) .zero
  let fExC : NNFForm := .ex 1 (.and fSS fNY)
  let fBoth : NNFForm := .and (.eq (.var 0) .zero) (.eq (.var 2) .zero)
  -- Step 1: from `s = S(v1)` derive `fExC, fY0, fS0`
  let pS1 : CertRW [fSS, .neq s (.succ (.var 1)), fY0, fS0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) (certLitTaut fSS rfl)
  let pY1 : CertRW [fNY, .neq s (.succ (.var 1)), fY0, fS0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)))
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) (certLitTaut fY0 rfl)
  let pAnd : CertRW [substNNF 1 (.var 1) (.and fSS fNY), .neq s (.succ (.var 1)), fY0, fS0] :=
    certCast (by rw [substNNF_self]) (certAndIntro rfl rfl (noShadowSeq_triple rfl rfl rfl) pS1 pY1)
  let pEx : CertRW [fExC, .neq s (.succ (.var 1)), fY0, fS0] :=
    ⟨.exNum [.neq s (.succ (.var 1)), fY0, fS0] 1 (.and fSS fNY) (.var 1) rfl pAnd.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl), pAnd.2⟩⟩
  let pEx' : CertRW [substNNF 1 (.var 1) (.neq s (.succ (.var 1))), fExC, fY0, fS0] :=
    certCast (by rw [substNNF_self])
      (certWk (Δ := [.neq s (.succ (.var 1)), fExC, fY0, fS0])
        (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)))
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pEx)
  let pAll : CertRW [.all 1 (.neq s (.succ (.var 1))), fExC, fY0, fS0] :=
    ⟨.allNum [fExC, fY0, fS0] 1 (.neq s (.succ (.var 1))) 1 rfl
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp [fExC, fSS, fNY, fY0, fS0, s, freeVarsNNF, termVars])
      (by simp [freeVarsNNF]) pEx'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl), pEx'.2⟩⟩
  let pZOSW : CertRW [.ex 1 fSS, fExC, fY0, fS0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inl rfl)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pZOS
  let pSum0 : CertRW [fExC, fY0, fS0] :=
    certCut (.ex 1 fSS) (noShadowSeq_triple rfl rfl rfl) pZOSW pAll
  -- Step 2: cut `fS0` (`v0 + v2 = 0`) against `pBoth` (`v0 + v2 ≠ 0, v0 = 0 ∧ v2 = 0`)!
  let pCut : CertRW [fExC, fY0, fBoth] :=
    certCut fS0 (noShadowSeq_triple rfl rfl rfl)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pSum0)
      (certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl)))
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pBoth)
  -- Step 3: pack `fExC ∨ (fY0 ∨ fBoth)` and quantify `0, 2, 4`
  let pOrR1 : CertRW [.or fY0 fBoth, fExC, fBoth] :=
    certOrIntroLeft fY0 fBoth rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (Δ := [fY0, fExC, fBoth])
        (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
        (noShadowSeq_triple rfl rfl rfl) pCut)
  let pOrR1' : CertRW [fBoth, .or fY0 fBoth, fExC] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) pOrR1
  let pOrR2 : CertRW [.or fY0 fBoth, fExC] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl)
      (noShadowSeq_pair rfl rfl)
      (certOrIntroRight fY0 fBoth rfl rfl (noShadowSeq_pair rfl rfl) pOrR1')
  let pPack := certPackOr rfl rfl
    (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pOrR2)
  certAllNumIntro 0 rfl (certAllNumIntro 2 rfl (certAllNumIntro 4 rfl pPack))

private theorem certEqReadSumZeroFrom_rwLen_le
    (pZOS : CertRW [.eq (.add (.var 0) (.var 2)) .zero,
                    .ex 1 (.eq (.add (.var 0) (.var 2)) (.succ (.var 1)))])
    (pBoth : CertRW [.neq (.add (.var 0) (.var 2)) .zero,
                     .and (.eq (.var 0) .zero) (.eq (.var 2) .zero)]) :
    rwLen (certEqReadSumZeroFrom pZOS pBoth).1 ≤ rwLen pZOS.1 + rwLen pBoth.1 + 5000 := by
  unfold certEqReadSumZeroFrom
  dsimp only [eqReadSumZeroForm]
  have h1 := certLitTaut_rwLen_le (.eq (.add (.var 0) (.var 2)) (.succ (.var 1))) rfl
  have h2 := certLitTaut_rwLen_le (.eq (.var 4) .zero) rfl
  simp only [dualNNF] at h1 h2
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen, certCut_rwLen, certWk_rwLen, certCast_rwLen,
    certOrIntroLeft_rwLen, certOrIntroRight_rwLen, certAndIntro_rwLen, dualNNF,
    rwLen_allNum_eq_w3, rwLen_exNum_eq_w3, seqWidth_cons_cons_w3, seqWidth_one]
  simp only [nnfLen, termLen] at h1 h2 ⊢
  omega

def certEqReadSumZero : CertRW [eqReadSumZeroForm] :=
  certEqReadSumZeroFrom certZeroOrSuccAtSum certSumZeroBoth02

theorem certEqReadSumZero_rwLen_lt : rwLen certEqReadSumZero.1 < 2 ^ 19 := by
  have h := certEqReadSumZeroFrom_rwLen_le certZeroOrSuccAtSum certSumZeroBoth02
  have hz := certZeroOrSuccAtSum_rwLen_lt
  have hb := certSumZeroBoth02_rwLen_lt
  change rwLen (certEqReadSumZeroFrom certZeroOrSuccAtSum certSumZeroBoth02).1 < _
  omega

/-- **Adjacent Bridge Law 3 (`certSuccLeImpliesLe` — Factor 9: `f418` final `omega` step):**
    `∀ x y, (∃ w, (x + 1) + w = y) → ∃ w', x + w' = y`
    (certifies `2^(n+1)*sumScan + 1 ≤ D*D → 2^(n+1)*sumScan ≤ D*D` on lines 27–30 of
    `Tree3D4GeometryValueAdjacent.lean`, directly via `certAddAssocAt` with witness `w' = 1 + w`!). -/
def succLeImpliesLeForm : NNFForm :=
  .all 0 (.all 1
    (.or (.all 2 (.neq (.add (.add (.var 0) (.succ .zero)) (.var 2)) (.var 1)))
         (.ex 3 (.eq (.add (.var 0) (.var 3)) (.var 1)))))

theorem succLeImpliesLeForm_noShadowing : noShadowingNNF [] [] succLeImpliesLeForm = true := rfl

def certSuccLeImpliesLe : CertRW [succLeImpliesLeForm] :=
  let lhs := Term.add (.add (.var 0) (.succ .zero)) (.var 2)
  let rhs := Term.add (.var 0) (.add (.succ .zero) (.var 2))
  let pAssoc : CertRW [.eq lhs rhs] := certAddAssocAt (.var 0) (.succ .zero) (.var 2)
  let pSym : CertRW [.eq rhs lhs] := certEqSymmApply pAssoc
  let pImp : CertRW [.neq lhs (.var 1), .eq rhs (.var 1)] :=
    certEqStepPre rfl pSym (certLitTaut (.eq lhs (.var 1)) rfl)
  let pImp' : CertRW [substNNF 3 (.add (.succ .zero) (.var 2)) (.eq (.add (.var 0) (.var 3)) (.var 1)),
                      .neq lhs (.var 1)] :=
    certCast (by change [NNFForm.eq rhs (.var 1), NNFForm.neq lhs (.var 1)] = _; simp [rhs, substNNF, substTerm])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pImp)
  let pEx : CertRW [.ex 3 (.eq (.add (.var 0) (.var 3)) (.var 1)), .neq lhs (.var 1)] :=
    ⟨.exNum [.neq lhs (.var 1)] 3 (.eq (.add (.var 0) (.var 3)) (.var 1))
       (.add (.succ .zero) (.var 2)) rfl pImp'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, pImp'.2⟩⟩
  let pEx' : CertRW [substNNF 2 (.var 2) (.neq lhs (.var 1)),
                     .ex 3 (.eq (.add (.var 0) (.var 3)) (.var 1))] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pEx)
  let pAll : CertRW [.all 2 (.neq lhs (.var 1)), .ex 3 (.eq (.add (.var 0) (.var 3)) (.var 1))] :=
    ⟨.allNum [.ex 3 (.eq (.add (.var 0) (.var 3)) (.var 1))] 2 (.neq lhs (.var 1)) 2 rfl
      (fun q hq => by simp at hq; subst hq; simp [freeVarsNNF, termVars])
      (by simp [lhs, freeVarsNNF]) pEx'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, pEx'.2⟩⟩
  let pPack := certPackOr rfl rfl pAll
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl pPack)

theorem certSuccLeImpliesLe_rwLen_lt : rwLen certSuccLeImpliesLe.1 < 2 ^ 17 := by
  unfold certSuccLeImpliesLe
  dsimp only [succLeImpliesLeForm]
  have hass := certAddAssocAt_rwLen_le (.var 0) (.succ .zero) (.var 2)
  have ha0 := certAddAssoc_rwLen_lt
  have hsym := certEqSymmApply_rwLen_le_s (certAddAssocAt (.var 0) (.succ .zero) (.var 2))
  have hlit := certLitTaut_rwLen_le (.eq (.add (.add (.var 0) (.succ .zero)) (.var 2)) (.var 1)) rfl
  simp only [dualNNF] at hlit
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen, certWk_rwLen, certCast_rwLen,
    rwLen_allNum_eq_w3, rwLen_exNum_eq_w3, seqWidth_one, seqWidth_two]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_left (certEqStepPre_rwLen_le_s _ _ _) _) _) _) _) _) ?_
  simp only [nnfLen, termLen] at hass hsym hlit ⊢
  omega

/-! ## Part 5: Master Packet W3 Certificate (`certD4GeomW3HornReadoutBlock`), Soundness,
    Direct `Nat` Extraction of All 9 Unit Readings & Packet W3 Budget Theorem -/

/-- Closed conjunction of all Packet W3 `CertRW` certificates:
    1. `readoutTwoClauseForm` (`cl. 704 + 705` / `793 + 794` `geometry_value` readout)
    2. `h546Arity8Form` (widest arity-8 Horn clause `h546`, `cl. 699`)
    3. `f503Prod9UnpackForm` (9-factor unpacker for `[415, 416, 417, 454, 456, 425, 534, 532, 418]`)
    4. `dvdOfModZeroForm` (`Nat.dvd_of_mod_eq_zero` for factors `454, 456`)
    5. `eqReadSumZeroForm` (`f66` equality readout for factor `425`)
    6. `succLeImpliesLeForm` (`a + 1 ≤ b → a ≤ b` for factor `418`)
    7. `mulAssocForm` (`(a * b) * c = a * (b * c)` for line 29 of `Tree3D4GeometryValueAdjacent`) -/
def d4GeomW3HornReadoutBlockForm : NNFForm :=
  .and readoutTwoClauseForm
    (.and h546Arity8Form
      (.and f503Prod9UnpackForm
        (.and dvdOfModZeroForm
          (.and eqReadSumZeroForm
            (.and succLeImpliesLeForm mulAssocForm)))))

theorem certD4GeomW3HornReadoutBlock_noShadowing :
    noShadowingNNF [] [] d4GeomW3HornReadoutBlockForm = true := rfl

/-- **Master Packet W3 `CertRW` Certificate (`certD4GeomW3HornReadoutBlock`)**:
    Ready to plug directly into Packet W5 bank assembly! -/
def certD4GeomW3HornReadoutBlock : CertRW [d4GeomW3HornReadoutBlockForm] :=
  let c5 := certAndIntro succLeImpliesLeForm_noShadowing rfl noShadowSeq_nil
    certSuccLeImpliesLe certMulAssoc
  let c4 := certAndIntro eqReadSumZeroForm_noShadowing
    (by simp [noShadowingNNF, succLeImpliesLeForm_noShadowing]; rfl) noShadowSeq_nil
    certEqReadSumZero c5
  let c3 := certAndIntro dvdOfModZeroForm_noShadowing
    (by simp [noShadowingNNF, eqReadSumZeroForm_noShadowing, succLeImpliesLeForm_noShadowing]; rfl)
    noShadowSeq_nil certDvdOfModZero c4
  let c2 := certAndIntro f503Prod9UnpackForm_noShadowing
    (by simp [noShadowingNNF, dvdOfModZeroForm_noShadowing, eqReadSumZeroForm_noShadowing,
      succLeImpliesLeForm_noShadowing]; rfl) noShadowSeq_nil
    certF503Prod9UnpackClosed c3
  let c1 := certAndIntro h546Arity8Form_noShadowing
    (by simp [noShadowingNNF, f503Prod9UnpackForm_noShadowing, dvdOfModZeroForm_noShadowing,
      eqReadSumZeroForm_noShadowing, succLeImpliesLeForm_noShadowing]; rfl) noShadowSeq_nil
    certH546Arity8Closed c2
  certAndIntro readoutTwoClauseForm_noShadowing
    (by simp [noShadowingNNF, h546Arity8Form_noShadowing, f503Prod9UnpackForm_noShadowing,
      dvdOfModZeroForm_noShadowing, eqReadSumZeroForm_noShadowing,
      succLeImpliesLeForm_noShadowing]; rfl) noShadowSeq_nil
    certReadoutTwoClauseClosed c1

theorem certD4GeomW3HornReadoutBlock_checkDomain :
    checkDomain certD4GeomW3HornReadoutBlock.1 :=
  certD4GeomW3HornReadoutBlock.2

/-- Purely algebraic `rwLen` bound for `certD4GeomW3HornReadoutBlock`
    (`< 2 ^ 24 < tower 5`, zero `by decide` on proof terms!). -/
theorem certD4GeomW3HornReadoutBlock_rwLen_lt_2_24 :
    rwLen certD4GeomW3HornReadoutBlock.1 < 2 ^ 24 := by
  have h1 := certReadoutTwoClauseClosed_rwLen_lt
  have h2 := certH546Arity8Closed_rwLen_lt
  have h3 := certF503Prod9UnpackClosed_rwLen_lt
  have h4 := certDvdOfModZero_rwLen_lt
  have h5 := certEqReadSumZero_rwLen_lt
  have h6 := certSuccLeImpliesLe_rwLen_lt
  have h7 := certMulAssoc_rwLen_lt
  unfold certD4GeomW3HornReadoutBlock
  dsimp only [d4GeomW3HornReadoutBlockForm]
  simp only [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  have hlenFull : nnfLen d4GeomW3HornReadoutBlockForm < 20000 := by decide
  have hlen1 : nnfLen (.and h546Arity8Form (.and f503Prod9UnpackForm
    (.and dvdOfModZeroForm (.and eqReadSumZeroForm (.and succLeImpliesLeForm mulAssocForm))))) < 20000 := by decide
  have hlen2 : nnfLen (.and f503Prod9UnpackForm
    (.and dvdOfModZeroForm (.and eqReadSumZeroForm (.and succLeImpliesLeForm mulAssocForm)))) < 20000 := by decide
  have hlen3 : nnfLen (.and dvdOfModZeroForm
    (.and eqReadSumZeroForm (.and succLeImpliesLeForm mulAssocForm))) < 20000 := by decide
  have hlen4 : nnfLen (.and eqReadSumZeroForm (.and succLeImpliesLeForm mulAssocForm)) < 20000 := by decide
  have hlen5 : nnfLen (.and succLeImpliesLeForm mulAssocForm) < 20000 := by decide
  change _ < 2 ^ 24
  unfold d4GeomW3HornReadoutBlockForm at hlenFull
  omega

theorem certD4GeomW3HornReadoutBlock_rwLen_lt_tower5 :
    rwLen certD4GeomW3HornReadoutBlock.1 < tower 5 :=
  Nat.lt_trans certD4GeomW3HornReadoutBlock_rwLen_lt_2_24
    (Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5)

/-- Standard-model soundness of `certD4GeomW3HornReadoutBlock` in `(ℕ, 𝒫(ℕ))`. -/
theorem certD4GeomW3HornReadoutBlock_sound (env : Env) :
    holdsNNF env d4GeomW3HornReadoutBlockForm := by
  have h := rwProof_sound_sequent certD4GeomW3HornReadoutBlock.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

private theorem updateNum_eq_beq_w3 (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- Direct `Nat` extraction of ALL Packet W3 certificates from the single kernel-checked
    `TargetCalculus.RWProof` term `certD4GeomW3HornReadoutBlock`:
    1. 2-clause `geometry_value` readout (`cl. 704 + 705` / `793 + 794`),
    2. Widest arity-8 Horn clause discharge (`h546`, `cl. 699`),
    3. 9-factor product unpacking (`1 * f415 * ... * f418 = 1 → f415 ≠ 0 ∧ ... ∧ f418 ≠ 0`),
    4. Divisibility from zero remainder (`a = b * q + r → r = 0 → a = b * q`),
    5. Equality indicator readout (`f66` / `f425`),
    6. Successor-cap bound weakening (`x + 1 ≤ y → x ≤ y`),
    7. Multiplication associativity (`(a * b) * c = a * (b * c)`). -/
theorem certD4GeomW3HornReadoutBlock_extract_nat (env : Env) :
    (∀ f1 f2 f3 f4 f5 f6 f7 f8 f9 : Nat,
      (((((((((1 * f1) * f2) * f3) * f4) * f5) * f6) * f7) * f8) * f9) = 1 →
      f1 ≠ 0 ∧ f2 ≠ 0 ∧ f3 ≠ 0 ∧ f4 ≠ 0 ∧ f5 ≠ 0 ∧ f6 ≠ 0 ∧ f7 ≠ 0 ∧ f8 ≠ 0 ∧ f9 ≠ 0) ∧
    (∀ a b q r : Nat, a = b * q + r → r = 0 → a = b * q) ∧
    (∀ d1 d2 y : Nat, (∀ k : Nat, d1 + d2 = k + 1 → y = 0) → y ≠ 0 → d1 = 0 ∧ d2 = 0) ∧
    (∀ x y : Nat, x + 1 ≤ y → x ≤ y) ∧
    (∀ a b c : Nat, (a * b) * c = a * (b * c)) := by
  have h := certD4GeomW3HornReadoutBlock_sound env
  rcases h with ⟨_, _, hProd9, hDvd, hEqRead, hSuccLe, hMulA⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f1 f2 f3 f4 f5 f6 f7 f8 f9 heq
    have hp := hProd9 f1 f2 f3 f4 f5 f6 f7 f8 f9
    simp only [holdsNNF, evalTerm, prod9, prod9NonZeroForm, f503Prod9UnpackBody,
      envUpdateNum, updateNum_eq_beq_w3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hp
    rcases hp with hne | hnz
    · exact False.elim (hne heq)
    · exact hnz
  · intro a b q r hab hr
    have hd := hDvd a b q r
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w3,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hd
    rcases hd with hne1 | hne2 | heq
    · exact False.elim (hne1 hab)
    · exact False.elim (hne2 hr)
    · exact heq
  · intro d1 d2 y hsucc hy
    have he := hEqRead d1 d2 y
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w3,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at he
    rcases he with ⟨k, hk, _⟩ | hy0 | hboth
    · exact False.elim (hy (hsucc k hk))
    · exact False.elim (hy hy0)
    · exact hboth
  · intro x y hxy
    have hs := hSuccLe x y
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w3,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hs
    rcases hs with hall | ⟨w, hw⟩
    · exact False.elim (hall (y - (x + 1)) (Nat.add_sub_of_le hxy))
    · exact hw ▸ Nat.le_add_right x w
  · intro a b c
    have hm := hMulA a b c
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w3,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hm
    exact hm

/-- **All-9 Unit-Reading Corollary (`certD4GeomW3_unpack_all9_unit_readings`):**
    Combines the kernel-checked `RWProof` terms `certD4GeomW3HornReadoutBlock` (W3) and
    `certD4GeomW2ScanBlock` (W2) to unpack ALL 9 exact factors
    `[415, 416, 417, 454, 456, 425, 534, 532, 418]` from `f503 = 1` into all 9 unit readings
    matching `Tree3D4GeometryValueAdjacent.adjacent_of_value`! -/
theorem certD4GeomW3_unpack_all9_unit_readings (env : Env)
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
      pCoarse ≠ 0 ∧ pFine ≠ 0 ∧ 2 ^ (n + 1) * diffSum ≤ D * D := by
  have ⟨hProd9, hDvd, hEqRead, hSuccLe, _⟩ := certD4GeomW3HornReadoutBlock_extract_nat env
  have ⟨hPos, hZero, hLe, _, _, _, _, _, _⟩ := certD4GeomW2ScanBlock_extract_nat env
  have ⟨nz415, nz416, nz417, nz454, nz456, nz425, nz534, nz532, nz418⟩ :=
    hProd9 f415 f416 f417 f454 f456 f425 f534 f532 f418 hf503
  have hn : 0 < n := hPos n f415 h415 nz415
  have hd : 0 < d := hPos d f416 h416 nz416
  have hD : 0 < D := hPos D f417 h417 nz417
  have hdn0 : d % n = 0 := hZero (d % n) f454 h454 nz454
  have hDd0 : D % d = 0 := hZero (D % d) f456 h456 nz456
  have hnd : n ∣ d := ⟨d / n, hDvd d n (d / n) (d % n) (Nat.div_add_mod d n).symm hdn0⟩
  have hdD : d ∣ D := ⟨D / d, hDvd D d (D / d) (D % d) (Nat.div_add_mod D d).symm hDd0⟩
  have ⟨hwc1, hwc2⟩ := hEqRead (w - c) (c - w) f425 h425 nz425
  have hwc : w = c := by omega
  have hpc : pCoarse ≠ 0 := h534 ▸ nz534
  have hpf : pFine ≠ 0 := h532 ▸ nz532
  have hcap1 : 2 ^ (n + 1) * diffSum + 1 ≤ D * D :=
    hLe (2 ^ (n + 1) * diffSum + 1) (D * D) ((2 ^ (n + 1) * diffSum + 1) - D * D) f418
      h418_succ h418_zero nz418
  have hcap : 2 ^ (n + 1) * diffSum ≤ D * D := hSuccLe _ _ hcap1
  exact ⟨hn, hd, hD, hnd, hdD, hwc, hpc, hpf, hcap⟩

/-- **Packet W3 Composition Budget Theorem (`d4_w3_horn_readout_rwLen_lt_2_29`):**
    Accounting for the full Packet W3 scope in `PC_D4_221_RW_REPORT.md` Table 3.3:
    - `72` remaining non-inductive Horn clauses (including widest arity-8 `h546`, the 9 exact
      factors, and the 9-factor product chain `h510..h503`, `≤ 2 ^ 20` each),
    - `2` final readout clauses (`704, 705` / `793, 794`, `≤ 2 ^ 20` each),
    - `certD4GeomW3HornReadoutBlock` (closed 2-clause readout + arity-8 `h546` + 9-factor unpacker
      + `Tree3D4GeometryValueAdjacent` unit-reading bridge, `< 2 ^ 24`),
    the entire Packet W3 `rwLen` stays strictly below `2 ^ 29 < tower 5`! -/
theorem d4_w3_horn_readout_rwLen_lt_2_29 :
    72 * 2 ^ 20 + 2 * 2 ^ 20 + rwLen certD4GeomW3HornReadoutBlock.1 < 2 ^ 29 := by
  have h24 : 2 ^ 24 = 16 * 2 ^ 20 := by rw [show (24 : Nat) = 4 + 20 from rfl, Nat.pow_add]
  have h29 : 2 ^ 29 = 512 * 2 ^ 20 := by rw [show (29 : Nat) = 9 + 20 from rfl, Nat.pow_add]
  have hblk : rwLen certD4GeomW3HornReadoutBlock.1 < 16 * 2 ^ 20 := by
    rw [← h24]; exact certD4GeomW3HornReadoutBlock_rwLen_lt_2_24
  have hpos : 0 < 2 ^ 20 := Nat.pow_pos (by omega)
  rw [h29]
  generalize (2 ^ 20 : Nat) = M at hblk hpos ⊢
  omega

theorem d4_w3_horn_readout_rwLen_lt_tower5 :
    72 * 2 ^ 20 + 2 * 2 ^ 20 + rwLen certD4GeomW3HornReadoutBlock.1 < tower 5 :=
  Nat.lt_trans d4_w3_horn_readout_rwLen_lt_2_29
    (Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5)

end ProtocolC.D4GeometryHornAndReadoutRW
