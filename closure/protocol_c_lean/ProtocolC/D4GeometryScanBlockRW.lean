/-
  Protocol C — Agent `CP-D4-W2-SCAN-BLOCK-RW`:
  Packet W2 (`D4GeometryScanBlockRW`) of the 221-Clause `D4GeometryPhysical` /
  `D4Geometry706Denial` `CertRW` Split.

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.D4Geometry221ClausesRW` ONLY —
  zero external library dependencies, zero placeholders, zero unchecked reflection,
  zero custom axioms; `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Formalizes Packet W2 with literal `checkDomain`-certified `TargetCalculus.RWProof`
  terms (`CertRW`, `noShadowingNNF [] [] = true`) and purely algebraic `rwLen` bounds:

  1. **Bank Pairing, Graph-Atom Encoders & Arity-1..6 / Arity-8 Horn Discharge Wrappers:**
     - `pairTerm` matching `D4NativePathFields.pair a b := (a + b) * (a + b) + a`
     - Exact arity-4/5/6/7/8 bank graph-atom encoders (`graphAtom4`, `graphAtom5`, `graphAtom6`,
       `graphAtom7`, `graphAtom8`) matching `D4GeometryPrograms` (`g537`, `g535`, `g533`, `g545`,
       `g517`, `g538`, `g498`, `g536`, `g493`, `g534`, `g532`, `g441`, `g546`)
     - Counted side-context wrappers `certHorn1`..`certHorn6`, `certHorn8Side` over
       `D4Geometry221ClausesRW.certHornDischargeLit` with closed-form algebraic `rwLen` bounds

  2. **The `4` Geometric Scan Primitive-Recursion Inductions (`h537`, `h535`, `h533`, `h545`):**
     - Generic primitive-recursion discharge `certScanPrimRec` built directly from
       `D4Geometry221ClausesRW.certMemIndSide` + `D4Geometry221ClausesRW.certHornDischargeLit`
     - Concrete `CertRW` instantiations for all 4 geometric scan inductions matching
       `Tree3D4GeometryRead706` (`context706`) & `Tree3D4GeometryGraphRealization` (`D4Raster799`):
       * `certH537ScanInd` (clauses `596` base + `615` step, `induction x4`)
       * `certH535ScanInd` (clauses `623` base + `625` step, `induction x4`)
       * `certH533ScanInd` (clauses `626` base + `629` step, `induction x3`)
       * `certH545ScanInd` (clauses `665` base + `667` step, `induction x6`)
     - All `9` primary supporting scan Horn composition wrappers (`certH517Step`, `certH538Coarsen`,
       `certH498Step`, `certH536PairsFull`, `certH493Step`, `certH534ProperCoarse`,
       `certH532ProperFine`, `certH441Step`, `certH546ReadingsFull`) via `certHornDischargeLit`
     - Public counted membership induction `certScanMemIndCounted` + exact closed-form algebraic
       `certScanMemIndCounted_rwLen_le` (zero opaque helper costs)

  3. **Concrete `CertRW` Certificates for the `3` Indicator Readouts & `3` Geometric Scans
     (`Tree3D4GeometryScans.lean`):**
     - Indicator readouts: `certPosRead` (`pos_read`: `f17 a ≠ 0 → 0 < a`),
       `certZeroRead` (`zero_read`: `f50 a ≠ 0 → a = 0`),
       `certLeRead` (`le_read`: `f30 a b ≠ 0 → a ≤ b`)
     - Geometric scan recurrence & readout laws:
       * `readings` (`f545` = `sumScan`): `certReadingsSumScanZero` & `certReadingsStepCong`
       * `pairs` (`f535` = `productScan`): `certPairsProdScanNonZero`, `certPairsStepCong`,
         & `certPairsChooseReadout` (`f148` indicator readout `1*b + 0*1 = b ∧ 0*b + 1*1 = 1`)
       * `proper` (`f533` = nested `productScan` over `f535`): `certProperBaseAndStep`

  4. **Master Packet W2 Certificate (`certD4GeomW2ScanBlock`) & W2 Budget Theorem:**
     - Closed conjunction `certD4GeomW2ScanBlock : CertRW [d4GeomW2ScanBlockForm]` with
       `checkDomain`, `noShadowingNNF [] [] = true`, proved algebraic
       `rwLen < 2 ^ 24 < tower 5`, semantic soundness (`certD4GeomW2ScanBlock_sound`),
       and direct `Nat` extraction (`certD4GeomW2ScanBlock_extract_nat`)
     - Kernel-verified Packet W2 composition budget `d4_w2_scan_block_rwLen_lt_2_29` (`< 2 ^ 29 < tower 5`)

  Scope Boundary:
  Packet W2 certifies the 4 geometric scan inductions, supporting scan Horn composition steps,
  and the 3 scan / 3 readout theorems of `Tree3D4GeometryScans.lean`. It does NOT claim full
  221-clause closure: Packet W1 supplies the 7 arithmetic inductions + ~60 arithmetic Horn clauses
  and `Tree3D4GeometryArithmetic`, Packet W3 supplies the remaining Horn/readout clauses +
  `Tree3D4GeometryValueAdjacent`, Packet W4 supplies the `Tree3D4AllUnitPath` finite-horizon
  contradiction, and Packet W5 assembles the final closed bank denial.
-/

import ProtocolC.D4Geometry221ClausesRW

namespace ProtocolC.D4GeometryScanBlockRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.FriedmanBridge
open ProtocolC.D4Geometry221ClausesRW

set_option Elab.async false

private theorem strLen_All_w2 : "All".length = 3 := rfl
private theorem strLen_Exists_w2 : "Exists".length = 6 := rfl
private theorem strLen_CA_w2 : "CA".length = 2 := rfl
private theorem strLen_Ax2Subst_w2 : "Ax2Subst".length = 8 := rfl

private theorem foldl_add_shift (a : Nat) (xs : List Nat) :
    xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + y), ih y]
    omega

private theorem seqWidth_cons_cons (a b : NNFForm) (rest : List NNFForm) :
    seqWidth (a :: b :: rest) = nnfLen a + 1 + seqWidth (b :: rest) := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift (nnfLen a + nnfLen b), foldl_add_shift (nnfLen b)]
  omega

private theorem rwLen_allNum_eq {Γ : List NNFForm} {x y : Nat} {φ : NNFForm}
    {hfree h1 h2} (p : RWProof (substNNF x (.var y) φ :: Γ)) :
    rwLen (.allNum Γ x φ y hfree h1 h2 p) =
      10 + nnfLen (.all x φ) + y + seqWidth Γ + seqWidth (.all x φ :: Γ) + rwLen p := by
  simp only [rwLen, strLen_All_w2, groupWidth_two]; omega

private theorem rwLen_exNum_eq {Γ : List NNFForm} {x : Nat} {φ : NNFForm} {t : Term}
    {hfree} (p : RWProof (substNNF x t φ :: Γ)) :
    rwLen (.exNum Γ x φ t hfree p) =
      11 + nnfLen (.ex x φ) + termLen t + seqWidth Γ + seqWidth (.ex x φ :: Γ) + rwLen p := by
  simp only [rwLen, strLen_Exists_w2, groupWidth_two]; omega

private theorem rwLen_allSet_eq {Γ : List NNFForm} {X Y : Nat} {φ : NNFForm}
    {hfree h1 h2} (p : RWProof (substSetNNF X Y φ :: Γ)) :
    rwLen (.allSet Γ X φ Y hfree h1 h2 p) =
      10 + nnfLen (.allSet X φ) + Y + seqWidth Γ + seqWidth (.allSet X φ :: Γ) + rwLen p := by
  simp only [rwLen, strLen_All_w2, groupWidth_two]; omega

private theorem rwLen_ax2Subst_eq {Γ : List NNFForm} {x : Nat} {φ : NNFForm} {t1 t2 : Term}
    {hfree} :
    rwLen (.ax2Subst Γ x φ t1 t2 hfree) =
      17 + x + nnfLen φ + termLen t1 + termLen t2 + seqWidth Γ +
        seqWidth (.neq t1 t2 :: dualNNF (substNNF x t1 φ) :: substNNF x t2 φ :: Γ) := by
  simp only [rwLen, strLen_Ax2Subst_w2, groupWidth_four]; omega

/-! ## Part 1: Pairing, Bank Graph-Atom Encoders & Counted Horn Discharge Wrappers -/

/-- Exact `TargetCalculus.Term` pairing matching `D4NativePathFields.pair a b := (a + b) * (a + b) + a`. -/
def pairTerm (a b : Term) : Term :=
  .add (.mul (.add a b) (.add a b)) a

theorem evalTerm_pairTerm (env : Nat → Nat) (a b : Term) :
    evalTerm env (pairTerm a b) =
      (evalTerm env a + evalTerm env b) * (evalTerm env a + evalTerm env b) + evalTerm env a := rfl

theorem termLen_pairTerm (a b : Term) :
    termLen (pairTerm a b) = 3 * termLen a + 2 * termLen b + 4 := by
  simp only [pairTerm, termLen]; omega

/-- Compact `O(log n)` binary numeral encoder in `TargetCalculus.Term` for program IDs `0..706`. -/
def numTermAux : Nat → Nat → Term
  | 0, _ => .zero
  | _ + 1, 0 => .zero
  | _ + 1, 1 => .succ .zero
  | fuel + 1, n + 2 =>
    let q := numTermAux fuel ((n + 2) / 2)
    let dbl := Term.mul (.succ (.succ .zero)) q
    if (n + 2) % 2 == 0 then dbl else .succ dbl

def numTerm (n : Nat) : Term := numTermAux (n + 1) n

private theorem evalTerm_numTermAux (env : Nat → Nat) :
    ∀ (fuel n : Nat), n < fuel → evalTerm env (numTermAux fuel n) = n
  | 0, _, h => False.elim (by omega)
  | _ + 1, 0, _ => rfl
  | _ + 1, 1, _ => rfl
  | fuel + 1, n + 2, h => by
    simp only [numTermAux]
    have hq : (n + 2) / 2 < fuel := by omega
    have ih := evalTerm_numTermAux env fuel ((n + 2) / 2) hq
    split
    · rename_i heq
      have hmod : (n + 2) % 2 = 0 := beq_iff_eq.mp heq
      simp only [evalTerm, ih]; omega
    · rename_i hne
      have hmod : (n + 2) % 2 ≠ 0 := fun h0 => hne (beq_iff_eq.mpr h0)
      simp only [evalTerm, ih]; omega

theorem evalTerm_numTerm (env : Nat → Nat) (n : Nat) :
    evalTerm env (numTerm n) = n :=
  evalTerm_numTermAux env (n + 1) n (Nat.lt_succ_self n)

/-- Bank graph-membership atoms matching `D4GeometryPrograms.g_id` (set variable `0`). -/
def graphAtom4 (id : Nat) (x0 x1 x2 x3 z : Term) : NNFForm :=
  .mem (pairTerm (numTerm id) (pairTerm (pairTerm x0 x1) (pairTerm x2 (pairTerm x3 z)))) 0

def graphAtom5 (id : Nat) (x0 x1 x2 x3 x4 z : Term) : NNFForm :=
  .mem (pairTerm (numTerm id) (pairTerm (pairTerm x0 (pairTerm x1 x2)) (pairTerm x3 (pairTerm x4 z)))) 0

def graphAtom6 (id : Nat) (x0 x1 x2 x3 x4 x5 z : Term) : NNFForm :=
  .mem (pairTerm (numTerm id)
    (pairTerm (pairTerm x0 (pairTerm x1 x2)) (pairTerm x3 (pairTerm x4 (pairTerm x5 z))))) 0

def graphAtom7 (id : Nat) (x0 x1 x2 x3 x4 x5 x6 z : Term) : NNFForm :=
  .mem (pairTerm (numTerm id)
    (pairTerm (pairTerm (pairTerm x0 x1) (pairTerm x2 x3))
              (pairTerm (pairTerm x4 x5) (pairTerm x6 z)))) 0

def graphAtom8 (id : Nat) (x0 x1 x2 x3 x4 x5 x6 x7 z : Term) : NNFForm :=
  .mem (pairTerm (numTerm id)
    (pairTerm (pairTerm (pairTerm x0 x1) (pairTerm x2 x3))
              (pairTerm (pairTerm x4 x5) (pairTerm x6 (pairTerm x7 z))))) 0

theorem graphAtom4_isLiteral (id : Nat) (x0 x1 x2 x3 z : Term) :
    isLiteralNNF (graphAtom4 id x0 x1 x2 x3 z) = true := rfl
theorem graphAtom5_isLiteral (id : Nat) (x0 x1 x2 x3 x4 z : Term) :
    isLiteralNNF (graphAtom5 id x0 x1 x2 x3 x4 z) = true := rfl
theorem graphAtom6_isLiteral (id : Nat) (x0 x1 x2 x3 x4 x5 z : Term) :
    isLiteralNNF (graphAtom6 id x0 x1 x2 x3 x4 x5 z) = true := rfl
theorem graphAtom7_isLiteral (id : Nat) (x0 x1 x2 x3 x4 x5 x6 z : Term) :
    isLiteralNNF (graphAtom7 id x0 x1 x2 x3 x4 x5 x6 z) = true := rfl
theorem graphAtom8_isLiteral (id : Nat) (x0 x1 x2 x3 x4 x5 x6 x7 z : Term) :
    isLiteralNNF (graphAtom8 id x0 x1 x2 x3 x4 x5 x6 x7 z) = true := rfl

/-! ### Counted Arity-1..6 & Arity-8 Horn Discharge Combinators over `certHornDischargeLit` -/

private def hornPrem1 {side : List NNFForm} {p0 : NNFForm}
    (h0 : CertRW (p0 :: side)) : (i : Fin [p0].length) → CertRW ([p0][i] :: side)
  | ⟨0, _⟩ => h0

private def hornPrem2 {side : List NNFForm} {p0 p1 : NNFForm}
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) :
    (i : Fin [p0, p1].length) → CertRW ([p0, p1][i] :: side)
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private def hornPrem3 {side : List NNFForm} {p0 p1 p2 : NNFForm}
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) (h2 : CertRW (p2 :: side)) :
    (i : Fin [p0, p1, p2].length) → CertRW ([p0, p1, p2][i] :: side)
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-- Arity-1 literal Horn discharge in arbitrary `side` (base cases of `h537, h535, h533, h545`). -/
def certHorn1 {side : List NNFForm} (p0 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0] concl :: side))
    (h0 : CertRW (p0 :: side)) : CertRW (concl :: side) :=
  certHornDischargeLit [p0] concl
    (fun q hq => by rcases List.mem_singleton.mp hq with rfl; exact hp0)
    hc hside pClause (hornPrem1 h0)

theorem certHorn1_rwLen_le {side : List NNFForm} (p0 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0] concl :: side)) (h0 : CertRW (p0 :: side)) :
    rwLen (certHorn1 p0 concl hp0 hc hside pClause h0).1 ≤
      rwLen pClause.1 + rwLen h0.1 + 4 * seqWidth side + 192 * nnfLen p0 + 96 * nnfLen concl + 424 := by
  unfold certHorn1
  have h := certHornDischargeLit_rwLen_le [p0] concl
    (fun q hq => by rcases List.mem_singleton.mp hq with rfl; exact hp0)
    hc hside pClause (hornPrem1 h0)
  have hsum : sumPremRwLen [p0] (hornPrem1 h0) = rwLen h0.1 := rfl
  rw [hsum] at h
  simp only [bankLenSum, List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil] at h
  omega

/-- Arity-2 literal Horn discharge in arbitrary `side` (step cases of `h537, h535, h533, h545`). -/
def certHorn2 {side : List NNFForm} (p0 p1 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hp1 : isLiteralNNF p1 = true)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0, p1] concl :: side))
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) : CertRW (concl :: side) :=
  certHornDischargeLit [p0, p1] concl
    (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq1
      · exact hp0
      · rcases List.mem_singleton.mp hq1 with rfl; exact hp1)
    hc hside pClause (hornPrem2 h0 h1)

theorem certHorn2_rwLen_le {side : List NNFForm} (p0 p1 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hp1 : isLiteralNNF p1 = true)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0, p1] concl :: side))
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) :
    rwLen (certHorn2 p0 p1 concl hp0 hp1 hc hside pClause h0 h1).1 ≤
      rwLen pClause.1 + rwLen h0.1 + rwLen h1.1 +
        8 * seqWidth side + 672 * (nnfLen p0 + nnfLen p1) + 336 * nnfLen concl + 2448 := by
  unfold certHorn2
  have h := certHornDischargeLit_rwLen_le [p0, p1] concl
    (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq1
      · exact hp0
      · rcases List.mem_singleton.mp hq1 with rfl; exact hp1)
    hc hside pClause (hornPrem2 h0 h1)
  have hsum : sumPremRwLen [p0, p1] (hornPrem2 h0 h1) = rwLen h0.1 + rwLen h1.1 := by
    simp [sumPremRwLen, hornPrem2]
  rw [hsum] at h
  simp only [bankLenSum, List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil] at h
  omega

/-- Arity-3 literal Horn discharge in arbitrary `side` (`h517, h498, h493, h441`, etc.). -/
def certHorn3 {side : List NNFForm} (p0 p1 p2 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hp1 : isLiteralNNF p1 = true) (hp2 : isLiteralNNF p2 = true)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0, p1, p2] concl :: side))
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) (h2 : CertRW (p2 :: side)) :
    CertRW (concl :: side) :=
  certHornDischargeLit [p0, p1, p2] concl
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption)
    hc hside pClause (hornPrem3 h0 h1 h2)

theorem certHorn3_rwLen_le {side : List NNFForm} (p0 p1 p2 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hp1 : isLiteralNNF p1 = true) (hp2 : isLiteralNNF p2 = true)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0, p1, p2] concl :: side))
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) (h2 : CertRW (p2 :: side)) :
    rwLen (certHorn3 p0 p1 p2 concl hp0 hp1 hp2 hc hside pClause h0 h1 h2).1 ≤
      rwLen pClause.1 + rwLen h0.1 + rwLen h1.1 + rwLen h2.1 +
        12 * seqWidth side + 1440 * (nnfLen p0 + nnfLen p1 + nnfLen p2) + 720 * nnfLen concl + 7368 := by
  unfold certHorn3
  have h := certHornDischargeLit_rwLen_le [p0, p1, p2] concl
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption)
    hc hside pClause (hornPrem3 h0 h1 h2)
  have hsum : sumPremRwLen [p0, p1, p2] (hornPrem3 h0 h1 h2) =
      rwLen h0.1 + (rwLen h1.1 + rwLen h2.1) := by
    simp [sumPremRwLen, hornPrem3]
  rw [hsum] at h
  simp only [bankLenSum, List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil] at h
  omega

/-- Arity-4 literal Horn discharge in arbitrary `side` (`h445, h448, h452, h453`). -/
def certHorn4 {side : List NNFForm} (p0 p1 p2 p3 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hp1 : isLiteralNNF p1 = true)
    (hp2 : isLiteralNNF p2 = true) (hp3 : isLiteralNNF p3 = true)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0, p1, p2, p3] concl :: side))
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side))
    (h2 : CertRW (p2 :: side)) (h3 : CertRW (p3 :: side)) : CertRW (concl :: side) :=
  certHornDischargeLit [p0, p1, p2, p3] concl
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption)
    hc hside pClause
    (fun i => by
      rcases i with ⟨v, hv⟩
      match v with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3)

/-- Arity-5 literal Horn discharge in arbitrary `side` (`h539, h534, h532`). -/
def certHorn5 {side : List NNFForm} (p0 p1 p2 p3 p4 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hp1 : isLiteralNNF p1 = true) (hp2 : isLiteralNNF p2 = true)
    (hp3 : isLiteralNNF p3 = true) (hp4 : isLiteralNNF p4 = true)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0, p1, p2, p3, p4] concl :: side))
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) (h2 : CertRW (p2 :: side))
    (h3 : CertRW (p3 :: side)) (h4 : CertRW (p4 :: side)) : CertRW (concl :: side) :=
  certHornDischargeLit [p0, p1, p2, p3, p4] concl
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption)
    hc hside pClause
    (fun i => by
      rcases i with ⟨v, hv⟩
      match v with
      | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4)

/-- Arity-6 literal Horn discharge in arbitrary `side` (`h538, h536`). -/
def certHorn6 {side : List NNFForm} (p0 p1 p2 p3 p4 p5 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hp1 : isLiteralNNF p1 = true) (hp2 : isLiteralNNF p2 = true)
    (hp3 : isLiteralNNF p3 = true) (hp4 : isLiteralNNF p4 = true) (hp5 : isLiteralNNF p5 = true)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0, p1, p2, p3, p4, p5] concl :: side))
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) (h2 : CertRW (p2 :: side))
    (h3 : CertRW (p3 :: side)) (h4 : CertRW (p4 :: side)) (h5 : CertRW (p5 :: side)) :
    CertRW (concl :: side) :=
  certHornDischargeLit [p0, p1, p2, p3, p4, p5] concl
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    hc hside pClause
    (fun i => by
      rcases i with ⟨v, hv⟩
      match v with
      | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
      | 3 => exact h3 | 4 => exact h4 | 5 => exact h5)

/-- Arity-8 literal Horn discharge in arbitrary `side` (`h546`, widest clause of all 221). -/
def certHorn8Side {side : List NNFForm} (p0 p1 p2 p3 p4 p5 p6 p7 concl : NNFForm)
    (hp0 : isLiteralNNF p0 = true) (hp1 : isLiteralNNF p1 = true) (hp2 : isLiteralNNF p2 = true)
    (hp3 : isLiteralNNF p3 = true) (hp4 : isLiteralNNF p4 = true) (hp5 : isLiteralNNF p5 = true)
    (hp6 : isLiteralNNF p6 = true) (hp7 : isLiteralNNF p7 = true)
    (hc : isLiteralNNF concl = true) (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF [p0, p1, p2, p3, p4, p5, p6, p7] concl :: side))
    (h0 : CertRW (p0 :: side)) (h1 : CertRW (p1 :: side)) (h2 : CertRW (p2 :: side))
    (h3 : CertRW (p3 :: side)) (h4 : CertRW (p4 :: side)) (h5 : CertRW (p5 :: side))
    (h6 : CertRW (p6 :: side)) (h7 : CertRW (p7 :: side)) :
    CertRW (concl :: side) :=
  certHornDischargeLit [p0, p1, p2, p3, p4, p5, p6, p7] concl
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    hc hside pClause
    (fun i => by
      rcases i with ⟨v, hv⟩
      match v with
      | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
      | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7)

/-! ## Part 2: The 4 Geometric Scan Primitive-Recursion Inductions (`h537, h535, h533, h545`)
    via `D4Geometry221ClausesRW.certMemIndSide` + Supporting Scan Horn Wrappers +
    Exact Algebraic Counted Induction Overhead Bound -/

/-- Generic bank-membership primitive-recursion induction step built directly from
    `D4Geometry221ClausesRW.certMemIndSide` + `D4Geometry221ClausesRW.certHornDischargeLit`:
    - Base clause: `bankNNF [.mem basePrem 0] (.mem (substTerm x .zero body) 0)`
    - Step clause: `bankNNF [.mem body 0, .mem stepPrem 0] (.mem (substTerm x (.succ (.var x)) body) 0)`
    Discharges both clauses in `side` and closes `∀ x, body ∈ V_0` via `certMemIndSide`! -/
def certScanPrimRec {side : List NNFForm} (x : Nat) (body basePrem stepPrem : Term)
    (hside : noShadowSeq side)
    (hx_side : ∀ q ∈ side, x ∉ freeVarsNNF q)
    (h1_side : ∀ q ∈ side, 1 ∉ freeSetVarsNNF q)
    (pBaseClause : CertRW (bankNNF [.mem basePrem 0] (.mem (substTerm x .zero body) 0) :: side))
    (pBaseWitness : CertRW (.mem basePrem 0 :: side))
    (pStepClause : CertRW (bankNNF [.mem body 0, .mem stepPrem 0]
                                   (.mem (substTerm x (.succ (.var x)) body) 0) :: side))
    (pStepWitness : CertRW (.mem stepPrem 0 :: side)) :
    CertRW (.all x (.mem body 0) :: side) :=
  let pBase : CertRW (.mem (substTerm x .zero body) 0 :: side) :=
    certHorn1 (.mem basePrem 0) (.mem (substTerm x .zero body) 0) rfl rfl hside
      pBaseClause pBaseWitness
  let sideStep := NNFForm.nmem body 0 :: side
  have hsideStep : noShadowSeq sideStep := noShadowSeq_cons_of rfl hside
  let pIH : CertRW (.mem body 0 :: sideStep) :=
    certWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq1
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_singleton.mp hq1 with rfl; exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl hsideStep) (certLitTaut (.mem body 0) rfl)
  let pStepClauseW : CertRW (bankNNF [.mem body 0, .mem stepPrem 0]
      (.mem (substTerm x (.succ (.var x)) body) 0) :: sideStep) :=
    certWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
      (noShadowSeq_cons_of rfl hsideStep) pStepClause
  let pStepWitnessW : CertRW (.mem stepPrem 0 :: sideStep) :=
    certWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
      (noShadowSeq_cons_of rfl hsideStep) pStepWitness
  let pStep1 : CertRW (.mem (substTerm x (.succ (.var x)) body) 0 :: sideStep) :=
    certHorn2 (.mem body 0) (.mem stepPrem 0) (.mem (substTerm x (.succ (.var x)) body) 0)
      rfl rfl rfl hsideStep pStepClauseW pIH pStepWitnessW
  let pStep : CertRW (.nmem body 0 :: .mem (substTerm x (.succ (.var x)) body) 0 :: side) :=
    certWk (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq1
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hq1 with rfl | hs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pStep1
  certMemIndSide x body hside hx_side h1_side pBase pStep

/-- **Geometric Scan Induction 1 (`h537` — coarsening / projection scan):**
    Matches `Tree3D4GeometryRead706.h537` & `Tree3D4GeometryGraphRealization.h537`:
    `induction x4` (var `4`), base clause `596` (`h269`), step clause `615` (`ih + h517`). -/
def certH537ScanInd {side : List NNFForm} (body537 base269 step517 : Term)
    (hside : noShadowSeq side)
    (h4_side : ∀ q ∈ side, 4 ∉ freeVarsNNF q)
    (h1_side : ∀ q ∈ side, 1 ∉ freeSetVarsNNF q)
    (pLaw596 : CertRW (bankNNF [.mem base269 0] (.mem (substTerm 4 .zero body537) 0) :: side))
    (pH269 : CertRW (.mem base269 0 :: side))
    (pLaw615 : CertRW (bankNNF [.mem body537 0, .mem step517 0]
                               (.mem (substTerm 4 (.succ (.var 4)) body537) 0) :: side))
    (pH517 : CertRW (.mem step517 0 :: side)) :
    CertRW (.all 4 (.mem body537 0) :: side) :=
  certScanPrimRec 4 body537 base269 step517 hside h4_side h1_side pLaw596 pH269 pLaw615 pH517

/-- **Geometric Scan Induction 2 (`h535` — inner pair-properness scan):**
    Matches `Tree3D4GeometryRead706.h535` & `Tree3D4GeometryGraphRealization.h535`:
    `induction x4` (var `4`), base clause `623` (`h268`), step clause `625` (`ih + h498`). -/
def certH535ScanInd {side : List NNFForm} (body535 base268 step498 : Term)
    (hside : noShadowSeq side)
    (h4_side : ∀ q ∈ side, 4 ∉ freeVarsNNF q)
    (h1_side : ∀ q ∈ side, 1 ∉ freeSetVarsNNF q)
    (pLaw623 : CertRW (bankNNF [.mem base268 0] (.mem (substTerm 4 .zero body535) 0) :: side))
    (pH268 : CertRW (.mem base268 0 :: side))
    (pLaw625 : CertRW (bankNNF [.mem body535 0, .mem step498 0]
                               (.mem (substTerm 4 (.succ (.var 4)) body535) 0) :: side))
    (pH498 : CertRW (.mem step498 0 :: side)) :
    CertRW (.all 4 (.mem body535 0) :: side) :=
  certScanPrimRec 4 body535 base268 step498 hside h4_side h1_side pLaw623 pH268 pLaw625 pH498

/-- **Geometric Scan Induction 3 (`h533` — outer properness scan):**
    Matches `Tree3D4GeometryRead706.h533` & `Tree3D4GeometryGraphRealization.h533`:
    `induction x3` (var `3`), base clause `626` (`h184`), step clause `629` (`ih + h493`). -/
def certH533ScanInd {side : List NNFForm} (body533 base184 step493 : Term)
    (hside : noShadowSeq side)
    (h3_side : ∀ q ∈ side, 3 ∉ freeVarsNNF q)
    (h1_side : ∀ q ∈ side, 1 ∉ freeSetVarsNNF q)
    (pLaw626 : CertRW (bankNNF [.mem base184 0] (.mem (substTerm 3 .zero body533) 0) :: side))
    (pH184 : CertRW (.mem base184 0 :: side))
    (pLaw629 : CertRW (bankNNF [.mem body533 0, .mem step493 0]
                               (.mem (substTerm 3 (.succ (.var 3)) body533) 0) :: side))
    (pH493 : CertRW (.mem step493 0 :: side)) :
    CertRW (.all 3 (.mem body533 0) :: side) :=
  certScanPrimRec 3 body533 base184 step493 hside h3_side h1_side pLaw626 pH184 pLaw629 pH493

/-- **Geometric Scan Induction 4 (`h545` — disagreement sum scan):**
    Matches `Tree3D4GeometryRead706.h545` & `Tree3D4GeometryGraphRealization.h545`:
    `induction x6` (var `6`), base clause `665` (`h547`), step clause `667` (`ih + h441`). -/
def certH545ScanInd {side : List NNFForm} (body545 base547 step441 : Term)
    (hside : noShadowSeq side)
    (h6_side : ∀ q ∈ side, 6 ∉ freeVarsNNF q)
    (h1_side : ∀ q ∈ side, 1 ∉ freeSetVarsNNF q)
    (pLaw665 : CertRW (bankNNF [.mem base547 0] (.mem (substTerm 6 .zero body545) 0) :: side))
    (pH547 : CertRW (.mem base547 0 :: side))
    (pLaw667 : CertRW (bankNNF [.mem body545 0, .mem step441 0]
                               (.mem (substTerm 6 (.succ (.var 6)) body545) 0) :: side))
    (pH441 : CertRW (.mem step441 0 :: side)) :
    CertRW (.all 6 (.mem body545 0) :: side) :=
  certScanPrimRec 6 body545 base547 step441 hside h6_side h1_side pLaw665 pH547 pLaw667 pH441

/-! ### Supporting Geometric Scan Horn Composition Steps (Exact Clauses in `context706` / `D4Raster799`) -/

/-- `h517` (clause `614`, arity 3: `h518, h445, h67` → step witness for `h537`). -/
def certH517Step {side : List NNFForm} (t518 t445 t67 t517 : Term) (hside : noShadowSeq side)
    (pLaw614 : CertRW (bankNNF [.mem t518 0, .mem t445 0, .mem t67 0] (.mem t517 0) :: side))
    (p518 : CertRW (.mem t518 0 :: side)) (p445 : CertRW (.mem t445 0 :: side))
    (p67 : CertRW (.mem t67 0 :: side)) : CertRW (.mem t517 0 :: side) :=
  certHorn3 (.mem t518 0) (.mem t445 0) (.mem t67 0) (.mem t517 0) rfl rfl rfl rfl hside
    pLaw614 p518 p445 p67

/-- `h538` (clause `621`, arity 6: `h75, h78, h79, h81, h500, h537` → coarsened word). -/
def certH538Coarsen {side : List NNFForm} (t75 t78 t79 t81 t500 t537 t538 : Term)
    (hside : noShadowSeq side)
    (pLaw621 : CertRW (bankNNF [.mem t75 0, .mem t78 0, .mem t79 0, .mem t81 0,
                                .mem t500 0, .mem t537 0] (.mem t538 0) :: side))
    (p75 : CertRW (.mem t75 0 :: side)) (p78 : CertRW (.mem t78 0 :: side))
    (p79 : CertRW (.mem t79 0 :: side)) (p81 : CertRW (.mem t81 0 :: side))
    (p500 : CertRW (.mem t500 0 :: side)) (p537 : CertRW (.mem t537 0 :: side)) :
    CertRW (.mem t538 0 :: side) :=
  certHorn6 (.mem t75 0) (.mem t78 0) (.mem t79 0) (.mem t81 0) (.mem t500 0) (.mem t537 0)
    (.mem t538 0) rfl rfl rfl rfl rfl rfl rfl hside pLaw621 p75 p78 p79 p81 p500 p537

/-- `h498` (clause `624`, arity 3: `h439, h487, h157` → step witness for `h535`). -/
def certH498Step {side : List NNFForm} (t439 t487 t157 t498 : Term) (hside : noShadowSeq side)
    (pLaw624 : CertRW (bankNNF [.mem t439 0, .mem t487 0, .mem t157 0] (.mem t498 0) :: side))
    (p439 : CertRW (.mem t439 0 :: side)) (p487 : CertRW (.mem t487 0 :: side))
    (p157 : CertRW (.mem t157 0 :: side)) : CertRW (.mem t498 0 :: side) :=
  certHorn3 (.mem t439 0) (.mem t487 0) (.mem t157 0) (.mem t498 0) rfl rfl rfl rfl hside
    pLaw624 p439 p487 p157

/-- `h536` (clause `627`, arity 6: `h82, h83, h84, h85, h513, h535` → row pair-properness). -/
def certH536PairsFull {side : List NNFForm} (t82 t83 t84 t85 t513 t535 t536 : Term)
    (hside : noShadowSeq side)
    (pLaw627 : CertRW (bankNNF [.mem t82 0, .mem t83 0, .mem t84 0, .mem t85 0,
                                .mem t513 0, .mem t535 0] (.mem t536 0) :: side))
    (p82 : CertRW (.mem t82 0 :: side)) (p83 : CertRW (.mem t83 0 :: side))
    (p84 : CertRW (.mem t84 0 :: side)) (p85 : CertRW (.mem t85 0 :: side))
    (p513 : CertRW (.mem t513 0 :: side)) (p535 : CertRW (.mem t535 0 :: side)) :
    CertRW (.mem t536 0 :: side) :=
  certHorn6 (.mem t82 0) (.mem t83 0) (.mem t84 0) (.mem t85 0) (.mem t513 0) (.mem t535 0)
    (.mem t536 0) rfl rfl rfl rfl rfl rfl rfl hside pLaw627 p82 p83 p84 p85 p513 p535

/-- `h493` (clause `628`, arity 3: `h86, h536, h157` → step witness for `h533`). -/
def certH493Step {side : List NNFForm} (t86 t536 t157 t493 : Term) (hside : noShadowSeq side)
    (pLaw628 : CertRW (bankNNF [.mem t86 0, .mem t536 0, .mem t157 0] (.mem t493 0) :: side))
    (p86 : CertRW (.mem t86 0 :: side)) (p536 : CertRW (.mem t536 0 :: side))
    (p157 : CertRW (.mem t157 0 :: side)) : CertRW (.mem t493 0 :: side) :=
  certHorn3 (.mem t86 0) (.mem t536 0) (.mem t157 0) (.mem t493 0) rfl rfl rfl rfl hside
    pLaw628 p86 p536 p157

/-- `h534` (clause `584`, arity 5: `h82, h83, h84, h513, h533` → coarse-grid properness). -/
def certH534ProperCoarse {side : List NNFForm} (t82 t83 t84 t513 t533 t534 : Term)
    (hside : noShadowSeq side)
    (pLaw584 : CertRW (bankNNF [.mem t82 0, .mem t83 0, .mem t84 0, .mem t513 0, .mem t533 0]
                               (.mem t534 0) :: side))
    (p82 : CertRW (.mem t82 0 :: side)) (p83 : CertRW (.mem t83 0 :: side))
    (p84 : CertRW (.mem t84 0 :: side)) (p513 : CertRW (.mem t513 0 :: side))
    (p533 : CertRW (.mem t533 0 :: side)) : CertRW (.mem t534 0 :: side) :=
  certHorn5 (.mem t82 0) (.mem t83 0) (.mem t84 0) (.mem t513 0) (.mem t533 0)
    (.mem t534 0) rfl rfl rfl rfl rfl rfl hside pLaw584 p82 p83 p84 p513 p533

/-- `h532` (clause `590`, arity 5: `h424, h85, h86, h511, h533` → fine-grid properness). -/
def certH532ProperFine {side : List NNFForm} (t424 t85 t86 t511 t533 t532 : Term)
    (hside : noShadowSeq side)
    (pLaw590 : CertRW (bankNNF [.mem t424 0, .mem t85 0, .mem t86 0, .mem t511 0, .mem t533 0]
                               (.mem t532 0) :: side))
    (p424 : CertRW (.mem t424 0 :: side)) (p85 : CertRW (.mem t85 0 :: side))
    (p86 : CertRW (.mem t86 0 :: side)) (p511 : CertRW (.mem t511 0 :: side))
    (p533 : CertRW (.mem t533 0 :: side)) : CertRW (.mem t532 0 :: side) :=
  certHorn5 (.mem t424 0) (.mem t85 0) (.mem t86 0) (.mem t511 0) (.mem t533 0)
    (.mem t532 0) rfl rfl rfl rfl rfl rfl hside pLaw590 p424 p85 p86 p511 p533

/-- `h441` (clause `666`, arity 3: `h96, h450, h67` → step witness for `h545`). -/
def certH441Step {side : List NNFForm} (t96 t450 t67 t441 : Term) (hside : noShadowSeq side)
    (pLaw666 : CertRW (bankNNF [.mem t96 0, .mem t450 0, .mem t67 0] (.mem t441 0) :: side))
    (p96 : CertRW (.mem t96 0 :: side)) (p450 : CertRW (.mem t450 0 :: side))
    (p67 : CertRW (.mem t67 0 :: side)) : CertRW (.mem t441 0 :: side) :=
  certHorn3 (.mem t96 0) (.mem t450 0) (.mem t67 0) (.mem t441 0) rfl rfl rfl rfl hside
    pLaw666 p96 p450 p67

/-- `h546` (clause `699`, arity 8: `h422, h83, h84, h421, h85, h86, h515, h545` → disagreement total). -/
def certH546ReadingsFull {side : List NNFForm} (t422 t83 t84 t421 t85 t86 t515 t545 t546 : Term)
    (hside : noShadowSeq side)
    (pLaw699 : CertRW (bankNNF [.mem t422 0, .mem t83 0, .mem t84 0, .mem t421 0,
                                .mem t85 0, .mem t86 0, .mem t515 0, .mem t545 0]
                               (.mem t546 0) :: side))
    (p422 : CertRW (.mem t422 0 :: side)) (p83 : CertRW (.mem t83 0 :: side))
    (p84 : CertRW (.mem t84 0 :: side)) (p421 : CertRW (.mem t421 0 :: side))
    (p85 : CertRW (.mem t85 0 :: side)) (p86 : CertRW (.mem t86 0 :: side))
    (p515 : CertRW (.mem t515 0 :: side)) (p545 : CertRW (.mem t545 0 :: side)) :
    CertRW (.mem t546 0 :: side) :=
  certHorn8Side (.mem t422 0) (.mem t83 0) (.mem t84 0) (.mem t421 0)
    (.mem t85 0) (.mem t86 0) (.mem t515 0) (.mem t545 0) (.mem t546 0)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hside pLaw699 p422 p83 p84 p421 p85 p86 p515 p545

/-! ### Self-Contained Counted Membership Induction with Exact Closed-Form Algebraic `rwLen` Bound -/

private def certScanCompFwd (x : Nat) (t u : Term) :
    CertRW [.nmem (substTerm x u t) 0, .mem u 1, dualNNF (memCompAll x t)] :=
  let φd := dualNNF (memCompAll x t)
  have hns_φd : noShadowingNNF [] [] φd = true := rfl
  let tu := substTerm x u t
  let pA : CertRW [.mem tu 0, .nmem tu 0, .mem u 1] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem tu 0) rfl)
  let pAxU : CertRW [.nmem u 1, .nmem tu 0, .mem u 1] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem u 1) rfl)
  let pAnd := certAndIntro rfl rfl (noShadowSeq_pair rfl rfl) pA pAxU
  have hsub : substNNF x u (dualNNF (memCompBody x t)) =
      .or (.and (.mem tu 0) (.nmem u 1)) (.and (.mem u 1) (.nmem tu 0)) := by
    change substNNF x u (.or (.and (.mem t 0) (.nmem (.var x) 1))
                             (.and (.mem (.var x) 1) (.nmem t 0))) = _
    simp [substNNF, substTerm, tu]
  let pBodyD : CertRW [substNNF x u (dualNNF (memCompBody x t)), .nmem tu 0, .mem u 1] :=
    certCast (by rw [hsub])
      (certOrIntroLeft (.and (.mem tu 0) (.nmem u 1)) (.and (.mem u 1) (.nmem tu 0)) rfl rfl
        (noShadowSeq_pair rfl rfl) pAnd)
  let pEx : CertRW [φd, .nmem tu 0, .mem u 1] :=
    ⟨.exNum [.nmem tu 0, .mem u 1] x (dualNNF (memCompBody x t)) u rfl pBodyD.1,
     ⟨noShadowSeq_triple hns_φd rfl rfl, pBodyD.2⟩⟩
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl))
    (noShadowSeq_triple rfl rfl hns_φd) pEx

private theorem certScanCompFwd_rwLen_le (x : Nat) (t u : Term) :
    rwLen (certScanCompFwd x t u).1 ≤ 280 + 16 * x + 10 * termLen t + 36 * termLen (substTerm x u t) + 36 * termLen u := by
  unfold certScanCompFwd
  dsimp only
  have h1 := certLitTaut_rwLen_le (.mem (substTerm x u t) 0) rfl
  have h2 := certLitTaut_rwLen_le (.mem u 1) rfl
  simp only [rwLen, strLen_Exists_w2, certWk_rwLen, certCast_rwLen, certOrIntroLeft_rwLen,
    certAndIntro_rwLen, seqWidth_two, seqWidth_three, groupWidth_two]
  simp only [memCompBody, dualNNF, nnfLen, termLen] at h1 h2 ⊢
  omega

private def certScanCompBwd (x : Nat) (t u : Term) :
    CertRW [.nmem u 1, .mem (substTerm x u t) 0, dualNNF (memCompAll x t)] :=
  let φd := dualNNF (memCompAll x t)
  have hns_φd : noShadowingNNF [] [] φd = true := rfl
  let tu := substTerm x u t
  let pAxU : CertRW [.mem u 1, .nmem u 1, .mem tu 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem u 1) rfl)
  let pAxT : CertRW [.nmem tu 0, .nmem u 1, .mem tu 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem tu 0) rfl)
  let pAnd := certAndIntro rfl rfl (noShadowSeq_pair rfl rfl) pAxU pAxT
  have hsub : substNNF x u (dualNNF (memCompBody x t)) =
      .or (.and (.mem tu 0) (.nmem u 1)) (.and (.mem u 1) (.nmem tu 0)) := by
    change substNNF x u (.or (.and (.mem t 0) (.nmem (.var x) 1))
                             (.and (.mem (.var x) 1) (.nmem t 0))) = _
    simp [substNNF, substTerm, tu]
  let pBodyD : CertRW [substNNF x u (dualNNF (memCompBody x t)), .nmem u 1, .mem tu 0] :=
    certCast (by rw [hsub])
      (certOrIntroRight (.and (.mem tu 0) (.nmem u 1)) (.and (.mem u 1) (.nmem tu 0)) rfl rfl
        (noShadowSeq_pair rfl rfl) pAnd)
  let pEx : CertRW [φd, .nmem u 1, .mem tu 0] :=
    ⟨.exNum [.nmem u 1, .mem tu 0] x (dualNNF (memCompBody x t)) u rfl pBodyD.1,
     ⟨noShadowSeq_triple hns_φd rfl rfl, pBodyD.2⟩⟩
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl))
    (noShadowSeq_triple rfl rfl hns_φd) pEx

private theorem certScanCompBwd_rwLen_le (x : Nat) (t u : Term) :
    rwLen (certScanCompBwd x t u).1 ≤ 280 + 16 * x + 10 * termLen t + 36 * termLen (substTerm x u t) + 36 * termLen u := by
  unfold certScanCompBwd
  dsimp only
  have h1 := certLitTaut_rwLen_le (.mem (substTerm x u t) 0) rfl
  have h2 := certLitTaut_rwLen_le (.mem u 1) rfl
  simp only [rwLen, strLen_Exists_w2, certWk_rwLen, certCast_rwLen, certOrIntroRight_rwLen,
    certAndIntro_rwLen, seqWidth_two, seqWidth_three, groupWidth_two]
  simp only [memCompBody, dualNNF, nnfLen, termLen] at h1 h2 ⊢
  omega

private def certScanTautIndStep (x : Nat) :
    CertRW [dualNNF (.ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))),
            .ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))] :=
  let a2 : NNFForm := .ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))
  let b1 : NNFForm := .mem (.var x) 1
  let b2 : NNFForm := .nmem (.succ (.var x)) 1
  let tb1' := certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
    (certOrIntroLeft (dualNNF b1) (dualNNF b2) rfl rfl (noShadowSeq_singleton rfl) (certLitTaut b1 rfl))
  let tb2' := certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
    (certOrIntroRight (dualNNF b1) (dualNNF b2) rfl rfl (noShadowSeq_singleton rfl) (certLitTaut b2 rfl))
  let tAndB' : CertRW [substNNF x (.var x) (.and b1 b2), .or (dualNNF b1) (dualNNF b2)] :=
    certCast (by rw [substNNF_self]) (certAndIntro rfl rfl (noShadowSeq_singleton rfl) tb1' tb2')
  let tExB : CertRW [a2, .or (dualNNF b1) (dualNNF b2)] :=
    ⟨.exNum [.or (dualNNF b1) (dualNNF b2)] x (.and b1 b2) (.var x) rfl tAndB'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, tAndB'.2⟩⟩
  let tExB' : CertRW [substNNF x (.var x) (.or (dualNNF b1) (dualNNF b2)), a2] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) tExB)
  ⟨.allNum [a2] x (.or (dualNNF b1) (dualNNF b2)) x (freeForTermNNF_self x _)
    (fun q hq => by simp at hq; subst hq; simp [a2, freeVarsNNF])
    (by simp [freeVarsNNF]) tExB'.1,
   by change noShadowSeq _ ∧ _; exact ⟨noShadowSeq_pair rfl rfl, tExB'.2⟩⟩

private theorem certScanTautIndStep_rwLen_le (x : Nat) :
    rwLen (certScanTautIndStep x).1 ≤ 700 + 80 * x := by
  unfold certScanTautIndStep
  have h1 := certLitTaut_rwLen_le (.mem (.var x) 1) rfl
  have h2 := certLitTaut_rwLen_le (.nmem (.succ (.var x)) 1) rfl
  simp only [dualNNF, rwLen, strLen_All_w2, strLen_Exists_w2, certAndIntro_rwLen,
    certOrIntroLeft_rwLen, certOrIntroRight_rwLen, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two] at h1 h2 ⊢
  simp only [nnfLen, termLen] at h1 h2 ⊢
  omega

private def certScanTautAllMem (x : Nat) :
    CertRW [dualNNF (.all x (.mem (.var x) 1)), .all x (.mem (.var x) 1)] :=
  let a3 : NNFForm := .all x (.mem (.var x) 1)
  let t30 : CertRW [substNNF x (.var x) (.nmem (.var x) 1), .mem (.var x) 1] :=
    certCast (by rw [substNNF_self]; rfl) (certLitTaut (.mem (.var x) 1) rfl)
  let t31 : CertRW [.ex x (.nmem (.var x) 1), .mem (.var x) 1] :=
    ⟨.exNum [.mem (.var x) 1] x (.nmem (.var x) 1) (.var x) rfl t30.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, t30.2⟩⟩
  let t31' : CertRW [substNNF x (.var x) (.mem (.var x) 1), .ex x (.nmem (.var x) 1)] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) t31)
  let t32 : CertRW [a3, .ex x (.nmem (.var x) 1)] :=
    ⟨.allNum [.ex x (.nmem (.var x) 1)] x (.mem (.var x) 1) x rfl
      (fun q hq => by simp at hq; subst hq; simp [freeVarsNNF])
      (by simp [freeVarsNNF]) t31'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, t31'.2⟩⟩
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) t32

private theorem certScanTautAllMem_rwLen_le (x : Nat) :
    rwLen (certScanTautAllMem x).1 ≤ 250 + 30 * x := by
  unfold certScanTautAllMem
  have h1 := certLitTaut_rwLen_le (.mem (.var x) 1) rfl
  simp only [dualNNF, rwLen, strLen_All_w2, strLen_Exists_w2, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two] at h1 ⊢
  simp only [nnfLen, termLen] at h1 ⊢
  omega

private def certScanIndUnpack1 (x : Nat) :
    CertRW [.nmem .zero 1, .ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1)),
            .all x (.mem (.var x) 1)] :=
  let a1 : NNFForm := .nmem .zero 1
  let a2 : NNFForm := .ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))
  let a3 : NNFForm := .all x (.mem (.var x) 1)
  let indBody : NNFForm := .or (.or a1 a2) a3
  let pIA : CertRW [.allSet 1 indBody] := certCast (by rfl) (certIndWrap [] x 1 noShadowSeq_nil)
  have hfree : freeForSetNNF 1 1 indBody = true := by simp [indBody, a1, a2, a3, freeForSetNNF]
  have hsub : substSetNNF 1 1 indBody = indBody := by simp [indBody, a1, a2, a3, substSetNNF]
  let t1 := certLitTaut a1 rfl
  let t2 := certScanTautIndStep x
  let t3 := certScanTautAllMem x
  let t12 := certOrTautPub rfl rfl t1 t2
  let tBody := certOrTautPub rfl rfl t12 t3
  let pInst : CertRW [indBody] :=
    certCast (congrArg (· :: []) hsub)
      (certAllSetInstWithTaut 1 (inductionForm_noShadowing x 1) hfree
        (certCast (by rw [hsub]) tBody) pIA)
  let p1 : CertRW [.or a1 a2, a3] :=
    certOrElimWithTaut rfl rfl noShadowSeq_nil t12 t3 pInst
  certOrElimWithTaut rfl rfl (noShadowSeq_singleton rfl) t1 t2 p1

private theorem certScanIndUnpack1_rwLen_le (x : Nat) :
    rwLen (certScanIndUnpack1 x).1 ≤ 12000 + 1200 * x := by
  unfold certScanIndUnpack1
  dsimp only
  simp only [certOrElimWithTaut_rwLen, certCast_rwLen, certAllSetInstWithTaut_rwLen,
    certIndWrap_nil_rwLen, seqWidth_two, seqWidth_three]
  have h_all := certScanTautAllMem_rwLen_le x
  have h_step := certScanTautIndStep_rwLen_le x
  have h_f0 := certLitTaut_rwLen_le (.nmem .zero 1) rfl
  have h_or1 := certOrTautPub_rwLen_le (a := .nmem .zero 1)
    (b := .ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))) rfl rfl
    (certLitTaut (.nmem .zero 1) rfl) (certScanTautIndStep x)
  have h_body := certOrTautPub_rwLen_le
    (a := .or (.nmem .zero 1) (.ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))))
    (b := .all x (.mem (.var x) 1)) rfl rfl
    (certOrTautPub rfl rfl (certLitTaut (.nmem .zero 1) rfl) (certScanTautIndStep x))
    (certScanTautAllMem x)
  have hsub : substSetNNF 1 1
      (.or (.or (.nmem .zero 1) (.ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))))
           (.all x (.mem (.var x) 1))) =
      (.or (.or (.nmem .zero 1) (.ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))))
           (.all x (.mem (.var x) 1))) := by simp [substSetNNF]
  have hseq4 : ∀ a b c d : NNFForm,
      seqWidth [a, b, c, d] = 5 + nnfLen a + nnfLen b + nnfLen c + nnfLen d := by
    intro a b c d; simp [seqWidth, groupWidth]; omega
  simp only [hsub, hseq4, inductionForm, nnf, dualNNF, nnfLen, termLen] at h_all h_step h_f0 h_or1 h_body ⊢
  omega

/-- Public counted counterpart of `certMemIndSide` (same ACA₀ comprehension `certMemComp` +
    induction over `V_1`) carrying an exact closed-form algebraic `rwLen` bound! -/
def certScanMemIndCounted {side : List NNFForm} (x : Nat) (t : Term)
    (hside : noShadowSeq side)
    (hx_side : ∀ q ∈ side, x ∉ freeVarsNNF q)
    (h1_side : ∀ q ∈ side, 1 ∉ freeSetVarsNNF q)
    (pBase : CertRW (.mem (substTerm x .zero t) 0 :: side))
    (pStep : CertRW (.nmem t 0 :: .mem (substTerm x (.succ (.var x)) t) 0 :: side)) :
    CertRW (.all x (.mem t 0) :: side) :=
  let φd : NNFForm := dualNNF (memCompAll x t)
  have hns_φd : noShadowingNNF [] [] φd = true := rfl
  let t0 := substTerm x .zero t
  let ts := substTerm x (.succ (.var x)) t
  have hsideΦ : noShadowSeq (φd :: side) := noShadowSeq_cons_of hns_φd hside
  let pFwd0 : CertRW (.nmem t0 0 :: .mem .zero 1 :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp [φd, t0])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) (certScanCompFwd x t .zero)
  let pBaseW : CertRW (.mem t0 0 :: .mem .zero 1 :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr hs)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pBase
  let pU0 : CertRW (.mem .zero 1 :: φd :: side) :=
    certCut (.mem t0 0) (noShadowSeq_cons_of rfl hsideΦ) pBaseW pFwd0
  have hsub_id : substTerm x (.var x) t = t := substTerm_self x t
  let pBwdX_raw : CertRW [.nmem (.var x) 1, .mem t 0, φd] :=
    certCast (by simp only [φd, hsub_id]) (certScanCompBwd x t (.var x))
  let pBwdXW : CertRW (.mem t 0 :: .mem ts 0 :: .nmem (.var x) 1 :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))) pBwdX_raw
  let pStepW : CertRW (.nmem t 0 :: .mem ts 0 :: .nmem (.var x) 1 :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hs))))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))) pStep
  let pMid : CertRW (.mem ts 0 :: .nmem (.var x) 1 :: φd :: side) :=
    certCut (.mem t 0) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pBwdXW pStepW
  let pFwdS : CertRW (.nmem ts 0 :: .nmem (.var x) 1 :: .mem (.succ (.var x)) 1 :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp [φd, ts])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)))
      (certScanCompFwd x t (.succ (.var x)))
  let pMidW : CertRW (.mem ts 0 :: .nmem (.var x) 1 :: .mem (.succ (.var x)) 1 :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hs))))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))) pMid
  let pUStep0 := certCut (.mem ts 0) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pMidW pFwdS
  let stepDisj : NNFForm := .or (.nmem (.var x) 1) (.mem (.succ (.var x)) 1)
  let pUStep1 := certOrIntroLeft (.nmem (.var x) 1) (.mem (.succ (.var x)) 1) rfl rfl
    (noShadowSeq_cons_of rfl hsideΦ) pUStep0
  let pUStep2 : CertRW (.mem (.succ (.var x)) 1 :: stepDisj :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | rfl | hs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hs)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pUStep1
  let pUStep3 := certOrIntroRight (.nmem (.var x) 1) (.mem (.succ (.var x)) 1) rfl rfl
    (noShadowSeq_cons_of rfl hsideΦ) pUStep2
  let pUStep4 : CertRW (stepDisj :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr hs) (noShadowSeq_cons_of rfl hsideΦ) pUStep3
  have hx_not_sideΦ : ∀ q ∈ (φd :: side), x ∉ freeVarsNNF q := fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hs
    · simp [φd, memCompAll, dualNNF, freeVarsNNF]
    · exact hx_side q hs
  let pUStep4' : CertRW (substNNF x (.var x) stepDisj :: φd :: side) :=
    certCast (by rw [substNNF_self]) pUStep4
  let pUStep : CertRW (.all x stepDisj :: φd :: side) :=
    ⟨.allNum (φd :: side) x stepDisj x (freeForTermNNF_self x stepDisj) hx_not_sideΦ
      (by simp [freeVarsNNF]) pUStep4'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of rfl hsideΦ, pUStep4'.2⟩⟩
  let fStepEx : NNFForm := .ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))
  let fAllU : NNFForm := .all x (.mem (.var x) 1)
  let pIndW : CertRW (.nmem .zero 1 :: fStepEx :: fAllU :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp [fStepEx, fAllU])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)))
      (certScanIndUnpack1 x)
  let pU0W : CertRW (.mem .zero 1 :: fStepEx :: fAllU :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hs))))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))) pU0
  let pInd1 := certCut (.mem .zero 1) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pU0W pIndW
  let pUStepW : CertRW (.all x stepDisj :: fAllU :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hs)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pUStep
  let pUAll := certCut (.all x stepDisj) (noShadowSeq_cons_of rfl hsideΦ) pUStepW pInd1
  let pBwdX2' : CertRW [substNNF x (.var x) (.nmem (.var x) 1), .mem t 0, φd] :=
    certCast (by rw [substNNF_self]) pBwdX_raw
  let pExU : CertRW [.ex x (.nmem (.var x) 1), .mem t 0, φd] :=
    ⟨.exNum [.mem t 0, φd] x (.nmem (.var x) 1) (.var x) rfl pBwdX2'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_triple rfl rfl hns_φd, pBwdX2'.2⟩⟩
  let pExU' : CertRW [substNNF x (.var x) (.mem t 0), .ex x (.nmem (.var x) 1), φd] :=
    certCast (by rw [substNNF_self])
      (certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl hns_φd) pExU)
  let pTrans : CertRW [.all x (.mem t 0), .ex x (.nmem (.var x) 1), φd] :=
    ⟨.allNum [.ex x (.nmem (.var x) 1), φd] x (.mem t 0) x rfl
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · simp [freeVarsNNF]
        · simp [φd, memCompAll, dualNNF, freeVarsNNF])
      (by simp [freeVarsNNF]) pExU'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_triple rfl rfl hns_φd, pExU'.2⟩⟩
  let pTransW : CertRW (.ex x (.nmem (.var x) 1) :: .all x (.mem t 0) :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pTrans
  let pUAllW : CertRW (fAllU :: .all x (.mem t 0) :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hs)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pUAll
  let pAlmost := certCut fAllU (noShadowSeq_cons_of rfl hsideΦ) pUAllW pTransW
  let pAlmost' : CertRW (φd :: .all x (.mem t 0) :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hs))
      (noShadowSeq_cons_of hns_φd (noShadowSeq_cons_of rfl hside)) pAlmost
  have hsubS : substSetNNF 1 1 φd = φd := by simp [φd, memCompAll, memCompBody, dualNNF, substSetNNF]
  have hfreeS : freeForSetNNF 1 1 φd = true := by simp [φd, memCompAll, memCompBody, dualNNF, freeForSetNNF]
  let pAlmost'' : CertRW (substSetNNF 1 1 φd :: .all x (.mem t 0) :: side) :=
    certCast (by rw [hsubS]) pAlmost'
  let pAllSet : CertRW (.allSet 1 φd :: .all x (.mem t 0) :: side) :=
    ⟨.allSet (.all x (.mem t 0) :: side) 1 φd 1 hfreeS
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hs
        · simp [freeSetVarsNNF]
        · exact h1_side q hs)
      (by simp [freeSetVarsNNF]) pAlmost''.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside), pAlmost''.2⟩⟩
  let pCompW : CertRW (.exSet 1 (memCompAll x t) :: .all x (.mem t 0) :: side) :=
    certWk (fun q hq => by simp at hq ⊢; exact Or.inl hq)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (certMemComp x t)
  certCut (.exSet 1 (memCompAll x t)) (noShadowSeq_cons_of rfl hside) pCompW pAllSet

/-- Exact closed-form algebraic `rwLen` theorem for side-context set-membership induction
    (linear in `pBase`, `pStep`, `seqWidth side`, `termLen t`, and `x` — ZERO `by decide`!). -/
theorem certScanMemIndCounted_rwLen_le {side : List NNFForm} (x : Nat) (t : Term)
    (hside : noShadowSeq side)
    (hx_side : ∀ q ∈ side, x ∉ freeVarsNNF q)
    (h1_side : ∀ q ∈ side, 1 ∉ freeSetVarsNNF q)
    (pBase : CertRW (.mem (substTerm x .zero t) 0 :: side))
    (pStep : CertRW (.nmem t 0 :: .mem (substTerm x (.succ (.var x)) t) 0 :: side)) :
    rwLen (certScanMemIndCounted x t hside hx_side h1_side pBase pStep).1 ≤
      rwLen pBase.1 + rwLen pStep.1 + 26 * seqWidth side +
        200 * termLen t + 80 * termLen (substTerm x .zero t) +
        80 * termLen (substTerm x (.succ (.var x)) t) + 1800 * x + 15000 := by
  unfold certScanMemIndCounted
  dsimp only
  have hF0 := certScanCompFwd_rwLen_le x t .zero
  have hFS := certScanCompFwd_rwLen_le x t (.succ (.var x))
  have hBX := certScanCompBwd_rwLen_le x t (.var x)
  have hInd := certScanIndUnpack1_rwLen_le x
  have hComp : rwLen (certMemComp x t).1 ≤ 20 + 2 * x + 2 * termLen t + 2 * nnfLen (.exSet 1 (memCompAll x t)) := by
    unfold certMemComp
    rw [certCast_rwLen]
    simp only [rwLen, strLen_CA_w2, seqWidth_nil, seqWidth_one, groupWidth_three, asciiLen,
      compForm, nnf, memCompAll, memCompBody, nnfLen, termLen]
    omega
  have hsub_len : termLen (substTerm x (.var x) t) = termLen t := congrArg termLen (substTerm_self x t)
  rw [hsub_len] at hBX
  simp only [certCut_rwLen, certWk_rwLen, certCast_rwLen, certOrIntroLeft_rwLen,
    certOrIntroRight_rwLen, dualNNF, rwLen_allSet_eq, rwLen_allNum_eq, rwLen_exNum_eq,
    seqWidth_cons_cons, seqWidth_one]
  have hsw1 := seqWidth_cons_le (.all x (.mem t 0)) side
  have hsw2 := seqWidth_cons_le (dualNNF (memCompAll x t)) side
  simp only [memCompAll, memCompBody, dualNNF, nnfLen, termLen] at hF0 hFS hBX hComp hsw1 hsw2 ⊢
  omega

/-! ## Part 3: Concrete `CertRW` Certificates for the 3 Indicator Readouts
    (`Tree3D4GeometryScans.lean`: `pos_read`, `zero_read`, `le_read`) -/

/-- Reusable tautology for `∃ v1, v = S(v1)`. -/
private def certTautExSucc (v : Term) :
    CertRW [dualNNF (.ex 1 (.eq v (.succ (.var 1)))), .ex 1 (.eq v (.succ (.var 1)))] :=
  let eqF := NNFForm.eq v (.succ (.var 1))
  let neqF := NNFForm.neq v (.succ (.var 1))
  let t1 : CertRW [substNNF 1 (.var 1) eqF, neqF] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) (certLitTaut eqF rfl))
  let t2 : CertRW [.ex 1 eqF, neqF] :=
    ⟨.exNum [neqF] 1 eqF (.var 1) rfl t1.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, t1.2⟩⟩
  let t3 : CertRW [substNNF 1 (.var 1) neqF, .ex 1 eqF] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) t2)
  ⟨.allNum [.ex 1 eqF] 1 neqF 1 rfl
    (fun q hq => by simp at hq; subst hq; simp [eqF, freeVarsNNF, termVars])
    (by simp [neqF, freeVarsNNF]) t3.1,
   by change noShadowSeq _ ∧ _; exact ⟨noShadowSeq_pair rfl rfl, t3.2⟩⟩

private theorem certTautExSucc_rwLen_le (v : Term) :
    rwLen (certTautExSucc v).1 ≤ 260 + 24 * termLen v := by
  unfold certTautExSucc
  dsimp only
  have ht := certLitTaut_rwLen_le (.eq v (.succ (.var 1))) rfl
  simp only [dualNNF, rwLen_allNum_eq, rwLen_exNum_eq, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two] at ht ⊢
  simp only [nnfLen, termLen] at ht ⊢
  omega

/-- Helper: unpack `certZeroOrSucc` into `[v0 = 0, ∃ v1, v0 = S(v1)]` with algebraic `rwLen` bound. -/
private def certZeroOrSuccSplit :
    CertRW [.eq (.var 0) .zero, .ex 1 (.eq (.var 0) (.succ (.var 1)))] :=
  let tEq := certLitTaut (.eq (.var 0) .zero) rfl
  let tEx := certTautExSucc (.var 0)
  let tBody : CertRW [dualNNF (substNNF 0 (.var 0) zeroOrSuccBody),
                      substNNF 0 (.var 0) zeroOrSuccBody] :=
    certCast (by rw [substNNF_self]; rfl) (certOrTautPub rfl rfl tEq tEx)
  let pInst : CertRW [.or (.eq (.var 0) .zero) (.ex 1 (.eq (.var 0) (.succ (.var 1))))] :=
    certCast (by rw [substNNF_self]; rfl)
      (certAllNumInstWithTaut (.var 0) rfl (freeForTermNNF_self 0 _) tBody certZeroOrSucc)
  certOrElimWithTaut rfl rfl noShadowSeq_nil tEq tEx pInst

private theorem certZeroOrSuccSplit_rwLen_lt : rwLen certZeroOrSuccSplit.1 < 2 ^ 15 + 4000 := by
  unfold certZeroOrSuccSplit
  dsimp only
  have hzos : rwLen (Γ := [.all 0 (.or (.eq (.var 0) .zero) (.ex 1 (.eq (.var 0) (.succ (.var 1)))))])
      certZeroOrSucc.1 < 2 ^ 15 := certZeroOrSucc_rwLen_lt
  have h1 := certLitTaut_rwLen_le (.eq (.var 0) .zero) rfl
  have h2 := certTautExSucc_rwLen_le (.var 0)
  have hor := certOrTautPub_rwLen_le rfl rfl
    (certLitTaut (.eq (.var 0) .zero) rfl) (certTautExSucc (.var 0))
  simp only [certOrElimWithTaut_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen,
    seqWidth_two, seqWidth_three] at hor ⊢
  simp only [zeroOrSuccBody, substNNF, substTerm, beq_self_eq_true, show (1 == 0) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, dualNNF, nnfLen, termLen] at h1 h2 hor ⊢
  omega

/-- **Readout 1 (`pos_read` from `Tree3D4GeometryScans.lean`):**
    `∀ a y, (a = 0 → y = 0) → y ≠ 0 → ∃ k, a = S(k)` (i.e. `f17 a ≠ 0 → 0 < a`). -/
def posReadForm : NNFForm :=
  .all 0 (.all 2
    (.or (.and (.eq (.var 0) .zero) (.neq (.var 2) .zero))
         (.or (.eq (.var 2) .zero) (.ex 1 (.eq (.var 0) (.succ (.var 1)))))))

theorem posReadForm_noShadowing : noShadowingNNF [] [] posReadForm = true := rfl

def certPosRead : CertRW [posReadForm] :=
  let fA : NNFForm := .eq (.var 0) .zero
  let fE : NNFForm := .ex 1 (.eq (.var 0) (.succ (.var 1)))
  let fY : NNFForm := .eq (.var 2) .zero
  let fNY : NNFForm := .neq (.var 2) .zero
  let p1 : CertRW [fA, fY, fE] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl rfl rfl) certZeroOrSuccSplit
  let p2 : CertRW [fNY, fY, fE] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut fY rfl)
  let pAnd : CertRW [.and fA fNY, fY, fE] :=
    certAndIntro rfl rfl (noShadowSeq_pair rfl rfl) p1 p2
  let pOrR1 : CertRW [.or fY fE, .and fA fNY, fE] :=
    certOrIntroLeft fY fE rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (Δ := [fY, .and fA fNY, fE])
        (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
        (noShadowSeq_triple rfl rfl rfl) pAnd)
  let pOrR1' : CertRW [fE, .or fY fE, .and fA fNY] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) pOrR1
  let pOrR2 : CertRW [.or fY fE, .and fA fNY] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl)
      (noShadowSeq_pair rfl rfl)
      (certOrIntroRight fY fE rfl rfl (noShadowSeq_pair rfl rfl) pOrR1')
  let pPack : CertRW [.or (.and fA fNY) (.or fY fE)] :=
    certPackOr rfl rfl
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pOrR2)
  certAllNumIntro 0 rfl (certAllNumIntro 2 rfl pPack)

theorem certPosRead_rwLen_lt : rwLen certPosRead.1 < 2 ^ 16 := by
  unfold certPosRead
  dsimp only [posReadForm]
  have hz := certZeroOrSuccSplit_rwLen_lt
  have ht := certLitTaut_rwLen_le (.eq (.var 2) .zero) rfl
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen, certWk_rwLen, certOrIntroLeft_rwLen,
    certOrIntroRight_rwLen, certAndIntro_rwLen, seqWidth_two, seqWidth_three]
  simp only [nnfLen, termLen] at ht ⊢
  omega

/-- **Readout 2 (`zero_read` from `Tree3D4GeometryScans.lean`):**
    `∀ a y, (∀ k, a = S(k) → y = 0) → y ≠ 0 → a = 0` (i.e. `f50 a ≠ 0 → a = 0`). -/
def zeroReadForm : NNFForm :=
  .all 0 (.all 2
    (.or (.ex 1 (.and (.eq (.var 0) (.succ (.var 1))) (.neq (.var 2) .zero)))
         (.or (.eq (.var 2) .zero) (.eq (.var 0) .zero))))

theorem zeroReadForm_noShadowing : noShadowingNNF [] [] zeroReadForm = true := rfl

def certZeroRead : CertRW [zeroReadForm] :=
  let fA : NNFForm := .eq (.var 0) .zero
  let fS : NNFForm := .eq (.var 0) (.succ (.var 1))
  let fY : NNFForm := .eq (.var 2) .zero
  let fNY : NNFForm := .neq (.var 2) .zero
  let fExC : NNFForm := .ex 1 (.and fS fNY)
  -- From `v0 = S(v1)` derive `fExC ∨ (v2 = 0 ∨ v0 = 0)`
  let pS1 : CertRW [fS, .neq (.var 0) (.succ (.var 1)), fY, fA] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) (certLitTaut fS rfl)
  let pY1 : CertRW [fNY, .neq (.var 0) (.succ (.var 1)), fY, fA] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)))
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) (certLitTaut fY rfl)
  let pAnd : CertRW [.and fS fNY, .neq (.var 0) (.succ (.var 1)), fY, fA] :=
    certAndIntro rfl rfl (noShadowSeq_triple rfl rfl rfl) pS1 pY1
  let pAnd' : CertRW [substNNF 1 (.var 1) (.and fS fNY), .neq (.var 0) (.succ (.var 1)), fY, fA] :=
    certCast (by rw [substNNF_self]) pAnd
  let pEx : CertRW [fExC, .neq (.var 0) (.succ (.var 1)), fY, fA] :=
    ⟨.exNum [.neq (.var 0) (.succ (.var 1)), fY, fA] 1 (.and fS fNY) (.var 1) rfl pAnd'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl), pAnd'.2⟩⟩
  let pEx' : CertRW [substNNF 1 (.var 1) (.neq (.var 0) (.succ (.var 1))), fExC, fY, fA] :=
    certCast (by rw [substNNF_self])
      (certWk (Δ := [.neq (.var 0) (.succ (.var 1)), fExC, fY, fA])
        (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)))
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pEx)
  let pAll : CertRW [.all 1 (.neq (.var 0) (.succ (.var 1))), fExC, fY, fA] :=
    ⟨.allNum [fExC, fY, fA] 1 (.neq (.var 0) (.succ (.var 1))) 1 rfl
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp [fExC, fS, fNY, fY, fA, freeVarsNNF, termVars])
      (by simp [freeVarsNNF]) pEx'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl), pEx'.2⟩⟩
  let pZOS : CertRW [.ex 1 fS, fExC, fY, fA] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inl rfl)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) certZeroOrSuccSplit
  let pCut : CertRW [fExC, fY, fA] :=
    certCut (.ex 1 fS) (noShadowSeq_triple rfl rfl rfl) pZOS pAll
  let pOrR1 : CertRW [.or fY fA, fExC, fA] :=
    certOrIntroLeft fY fA rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (Δ := [fY, fExC, fA])
        (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
        (noShadowSeq_triple rfl rfl rfl) pCut)
  let pOrR1' : CertRW [fA, .or fY fA, fExC] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) pOrR1
  let pOrR2 : CertRW [.or fY fA, fExC] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl)
      (noShadowSeq_pair rfl rfl)
      (certOrIntroRight fY fA rfl rfl (noShadowSeq_pair rfl rfl) pOrR1')
  let pPack : CertRW [.or fExC (.or fY fA)] :=
    certPackOr rfl rfl
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pOrR2)
  certAllNumIntro 0 rfl (certAllNumIntro 2 rfl pPack)

theorem certZeroRead_rwLen_lt : rwLen certZeroRead.1 < 2 ^ 16 := by
  unfold certZeroRead
  dsimp only [zeroReadForm]
  have hz := certZeroOrSuccSplit_rwLen_lt
  have h1 := certLitTaut_rwLen_le (.eq (.var 0) (.succ (.var 1))) rfl
  have h2 := certLitTaut_rwLen_le (.eq (.var 2) .zero) rfl
  simp only [dualNNF] at h1 h2
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen, certCut_rwLen, certWk_rwLen, certCast_rwLen,
    certOrIntroLeft_rwLen, certOrIntroRight_rwLen, certAndIntro_rwLen, dualNNF,
    rwLen_allNum_eq, rwLen_exNum_eq, seqWidth_cons_cons, seqWidth_one]
  simp only [nnfLen, termLen] at h1 h2 ⊢
  omega

/-- **Readout 3 (`le_read` from `Tree3D4GeometryScans.lean`):**
    `∀ a b d y, (∀ k, d = S(k) → y = 0) → (d = 0 → ∃ w, a + w = b) → y ≠ 0 → ∃ w, a + w = b`
    (when specialized to `d = a - b`, `y = f30 a b = f50 (a - b)`, directly gives `f30 a b ≠ 0 → a ≤ b`!). -/
def leReadForm : NNFForm :=
  .all 0 (.all 3 (.all 4 (.all 2
    (.or (.ex 1 (.and (.eq (.var 4) (.succ (.var 1))) (.neq (.var 2) .zero)))
         (.or (.and (.eq (.var 4) .zero) (.all 5 (.neq (.add (.var 0) (.var 5)) (.var 3))))
              (.or (.eq (.var 2) .zero) (.ex 5 (.eq (.add (.var 0) (.var 5)) (.var 3)))))))))

theorem leReadForm_noShadowing : noShadowingNNF [] [] leReadForm = true := rfl

private def certTautExAdd :
    CertRW [dualNNF (.ex 5 (.eq (.add (.var 0) (.var 5)) (.var 3))),
            .ex 5 (.eq (.add (.var 0) (.var 5)) (.var 3))] :=
  let eqF := NNFForm.eq (.add (.var 0) (.var 5)) (.var 3)
  let neqF := NNFForm.neq (.add (.var 0) (.var 5)) (.var 3)
  let t1 : CertRW [substNNF 5 (.var 5) eqF, neqF] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) (certLitTaut eqF rfl))
  let t2 : CertRW [.ex 5 eqF, neqF] :=
    ⟨.exNum [neqF] 5 eqF (.var 5) rfl t1.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, t1.2⟩⟩
  let t3 : CertRW [substNNF 5 (.var 5) neqF, .ex 5 eqF] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) t2)
  ⟨.allNum [.ex 5 eqF] 5 neqF 5 rfl
    (fun q hq => by simp at hq; subst hq; simp [eqF, freeVarsNNF, termVars])
    (by simp [neqF, freeVarsNNF]) t3.1,
   by change noShadowSeq _ ∧ _; exact ⟨noShadowSeq_pair rfl rfl, t3.2⟩⟩

private theorem certTautExAdd_rwLen_le : rwLen certTautExAdd.1 ≤ 450 := by
  unfold certTautExAdd
  dsimp only
  have ht := certLitTaut_rwLen_le (.eq (.add (.var 0) (.var 5)) (.var 3)) rfl
  simp only [rwLen, strLen_All_w2, strLen_Exists_w2, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two] at ht ⊢
  simp only [nnfLen, termLen] at ht ⊢
  omega

private def certZeroOrSuccAt4 :
    CertRW [.eq (.var 4) .zero, .ex 1 (.eq (.var 4) (.succ (.var 1)))] :=
  let tEq := certLitTaut (.eq (.var 4) .zero) rfl
  let tEx := certTautExSucc (.var 4)
  have hsub4 : substNNF 0 (.var 4) zeroOrSuccBody =
      .or (.eq (.var 4) .zero) (.ex 1 (.eq (.var 4) (.succ (.var 1)))) := by
    simp [zeroOrSuccBody, substNNF, substTerm]
  let tBody : CertRW [dualNNF (substNNF 0 (.var 4) zeroOrSuccBody),
                      substNNF 0 (.var 4) zeroOrSuccBody] :=
    certCast (by rw [hsub4]) (certOrTautPub rfl rfl tEq tEx)
  let pInst : CertRW [.or (.eq (.var 4) .zero) (.ex 1 (.eq (.var 4) (.succ (.var 1))))] :=
    certCast (congrArg (· :: []) hsub4)
      (certAllNumInstWithTaut (.var 4) rfl (by simp [zeroOrSuccBody, freeForTermNNF, termVars])
        tBody certZeroOrSucc)
  certOrElimWithTaut rfl rfl noShadowSeq_nil tEq tEx pInst

private theorem certZeroOrSuccAt4_rwLen_lt : rwLen certZeroOrSuccAt4.1 < 2 ^ 15 + 5000 := by
  unfold certZeroOrSuccAt4
  dsimp only
  have hzos : rwLen (Γ := [.all 0 (.or (.eq (.var 0) .zero) (.ex 1 (.eq (.var 0) (.succ (.var 1)))))])
      certZeroOrSucc.1 < 2 ^ 15 := certZeroOrSucc_rwLen_lt
  have h1 := certLitTaut_rwLen_le (.eq (.var 4) .zero) rfl
  have h2 := certTautExSucc_rwLen_le (.var 4)
  have hor := certOrTautPub_rwLen_le rfl rfl
    (certLitTaut (.eq (.var 4) .zero) rfl) (certTautExSucc (.var 4))
  simp only [certOrElimWithTaut_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen,
    seqWidth_two, seqWidth_three] at hor ⊢
  simp only [zeroOrSuccBody, substNNF, substTerm, beq_self_eq_true, show (1 == 0) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, dualNNF, nnfLen, termLen] at h1 h2 hor ⊢
  omega

private def certLeReadD0 :
    CertRW [.eq (.var 4) .zero,
            .ex 1 (.and (.eq (.var 4) (.succ (.var 1))) (.neq (.var 2) .zero)),
            .eq (.var 2) .zero,
            .ex 5 (.eq (.add (.var 0) (.var 5)) (.var 3))] :=
  let fD0 : NNFForm := .eq (.var 4) .zero
  let fDS : NNFForm := .eq (.var 4) (.succ (.var 1))
  let fY0 : NNFForm := .eq (.var 2) .zero
  let fNY : NNFForm := .neq (.var 2) .zero
  let fExC : NNFForm := .ex 1 (.and fDS fNY)
  let fLe : NNFForm := .ex 5 (.eq (.add (.var 0) (.var 5)) (.var 3))
  let pS1 : CertRW [fDS, .neq (.var 4) (.succ (.var 1)), fY0, fD0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) (certLitTaut fDS rfl)
  let pY1 : CertRW [fNY, .neq (.var 4) (.succ (.var 1)), fY0, fD0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)))
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) (certLitTaut fY0 rfl)
  let pAndS : CertRW [substNNF 1 (.var 1) (.and fDS fNY), .neq (.var 4) (.succ (.var 1)), fY0, fD0] :=
    certCast (by rw [substNNF_self]) (certAndIntro rfl rfl (noShadowSeq_triple rfl rfl rfl) pS1 pY1)
  let pExS : CertRW [fExC, .neq (.var 4) (.succ (.var 1)), fY0, fD0] :=
    ⟨.exNum [.neq (.var 4) (.succ (.var 1)), fY0, fD0] 1 (.and fDS fNY) (.var 1) rfl pAndS.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl), pAndS.2⟩⟩
  let pExS' : CertRW [substNNF 1 (.var 1) (.neq (.var 4) (.succ (.var 1))), fExC, fY0, fD0] :=
    certCast (by rw [substNNF_self])
      (certWk (Δ := [.neq (.var 4) (.succ (.var 1)), fExC, fY0, fD0])
        (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)))
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pExS)
  let pAllS : CertRW [.all 1 (.neq (.var 4) (.succ (.var 1))), fExC, fY0, fD0] :=
    ⟨.allNum [fExC, fY0, fD0] 1 (.neq (.var 4) (.succ (.var 1))) 1 rfl
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp [fExC, fDS, fNY, fY0, fD0, freeVarsNNF, termVars])
      (by simp [freeVarsNNF]) pExS'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl), pExS'.2⟩⟩
  let pZOSW : CertRW [.ex 1 fDS, fExC, fY0, fD0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inl rfl)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) certZeroOrSuccAt4
  certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl)
    (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
    (certCut (.ex 1 fDS) (noShadowSeq_triple rfl rfl rfl) pZOSW pAllS)

private theorem certLeReadD0_rwLen_lt : rwLen certLeReadD0.1 < 2 ^ 15 + 8000 := by
  unfold certLeReadD0
  dsimp only
  have hz := certZeroOrSuccAt4_rwLen_lt
  have h1 := certLitTaut_rwLen_le (.eq (.var 4) (.succ (.var 1))) rfl
  have h2 := certLitTaut_rwLen_le (.eq (.var 2) .zero) rfl
  simp only [dualNNF] at h1 h2
  simp only [certCut_rwLen, certWk_rwLen, certCast_rwLen, certAndIntro_rwLen, dualNNF,
    rwLen_allNum_eq, rwLen_exNum_eq, seqWidth_cons_cons, seqWidth_one]
  simp only [nnfLen, termLen] at h1 h2 ⊢
  omega

private def certLeReadFrom
    (pD0 : CertRW [.eq (.var 4) .zero,
                   .ex 1 (.and (.eq (.var 4) (.succ (.var 1))) (.neq (.var 2) .zero)),
                   .eq (.var 2) .zero,
                   .ex 5 (.eq (.add (.var 0) (.var 5)) (.var 3))])
    (pTaut : CertRW [.all 5 (.neq (.add (.var 0) (.var 5)) (.var 3)),
                     .ex 5 (.eq (.add (.var 0) (.var 5)) (.var 3))]) :
    CertRW [leReadForm] :=
  let fD0 : NNFForm := .eq (.var 4) .zero
  let fDS : NNFForm := .eq (.var 4) (.succ (.var 1))
  let fY0 : NNFForm := .eq (.var 2) .zero
  let fNY : NNFForm := .neq (.var 2) .zero
  let fExC : NNFForm := .ex 1 (.and fDS fNY)
  let fNotLe : NNFForm := .all 5 (.neq (.add (.var 0) (.var 5)) (.var 3))
  let fLe : NNFForm := .ex 5 (.eq (.add (.var 0) (.var 5)) (.var 3))
  let pNotLe : CertRW [fNotLe, fExC, fY0, fLe] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl)))
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pTaut
  let pConj : CertRW [.and fD0 fNotLe, fExC, fY0, fLe] :=
    certAndIntro rfl rfl (noShadowSeq_triple rfl rfl rfl) pD0 pNotLe
  let fTail := NNFForm.or fY0 fLe
  let fMid := NNFForm.or (.and fD0 fNotLe) fTail
  let pT1 : CertRW [fTail, .and fD0 fNotLe, fExC, fLe] :=
    certOrIntroLeft fY0 fLe rfl rfl (noShadowSeq_triple rfl rfl rfl)
      (certWk (Δ := [fY0, .and fD0 fNotLe, fExC, fLe])
        (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl)))
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pConj)
  let pT1' : CertRW [fLe, fTail, .and fD0 fNotLe, fExC] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inl rfl)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pT1
  let pT2 : CertRW [fTail, .and fD0 fNotLe, fExC] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl rfl rfl)
      (certOrIntroRight fY0 fLe rfl rfl (noShadowSeq_triple rfl rfl rfl) pT1')
  let pM1 : CertRW [fMid, fTail, fExC] :=
    certOrIntroLeft (.and fD0 fNotLe) fTail rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (Δ := [.and fD0 fNotLe, fTail, fExC])
        (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
        (noShadowSeq_triple rfl rfl rfl) pT2)
  let pM1' : CertRW [fTail, fMid, fExC] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl rfl rfl) pM1
  let pM2 : CertRW [fMid, fExC] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl)
      (noShadowSeq_pair rfl rfl)
      (certOrIntroRight (.and fD0 fNotLe) fTail rfl rfl (noShadowSeq_pair rfl rfl) pM1')
  let pPack : CertRW [.or fExC fMid] :=
    certPackOr rfl rfl
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pM2)
  certAllNumIntro 0 rfl (certAllNumIntro 3 rfl (certAllNumIntro 4 rfl (certAllNumIntro 2 rfl pPack)))

private theorem certLeReadFrom_rwLen_le
    (pD0 : CertRW [.eq (.var 4) .zero,
                   .ex 1 (.and (.eq (.var 4) (.succ (.var 1))) (.neq (.var 2) .zero)),
                   .eq (.var 2) .zero,
                   .ex 5 (.eq (.add (.var 0) (.var 5)) (.var 3))])
    (pTaut : CertRW [.all 5 (.neq (.add (.var 0) (.var 5)) (.var 3)),
                     .ex 5 (.eq (.add (.var 0) (.var 5)) (.var 3))]) :
    rwLen (certLeReadFrom pD0 pTaut).1 ≤ rwLen pD0.1 + rwLen pTaut.1 + 4000 := by
  unfold certLeReadFrom
  dsimp only [leReadForm]
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen, certWk_rwLen,
    certOrIntroLeft_rwLen, certOrIntroRight_rwLen, certAndIntro_rwLen,
    seqWidth_cons_cons, seqWidth_one]
  simp only [nnfLen, termLen]
  omega

def certLeRead : CertRW [leReadForm] :=
  certLeReadFrom certLeReadD0 certTautExAdd

theorem certLeRead_rwLen_lt : rwLen certLeRead.1 < 2 ^ 17 := by
  have h := certLeReadFrom_rwLen_le certLeReadD0 certTautExAdd
  have hd0 := certLeReadD0_rwLen_lt
  have ht := certTautExAdd_rwLen_le
  simp only [dualNNF] at ht
  change rwLen (certLeReadFrom certLeReadD0 certTautExAdd).1 < _
  omega

/-! ## Part 4: Concrete `CertRW` Certificates for the 3 Geometric Scans
    (`Tree3D4GeometryScans.lean`: `readings`/`f545`, `pairs`/`f535`, `proper`/`f533`) -/

/-- **Scan Law 1A (`readings` / `sumScan` bilateral zero-sum law):**
    `∀ v0 ∀ v2, v0 + v2 ≠ 0 ∨ (v0 = 0 ∧ v2 = 0)` — combines `certAddEqZeroRight` with
    `certAddCommAt` so `sumScan` vanishes iff both prefix and step disagreement vanish! -/
def readingsSumScanZeroForm : NNFForm :=
  .all 0 (.all 2 (.or (.neq (.add (.var 0) (.var 2)) .zero)
                      (.and (.eq (.var 0) .zero) (.eq (.var 2) .zero))))

theorem readingsSumScanZeroForm_noShadowing : noShadowingNNF [] [] readingsSumScanZeroForm = true := rfl

private def certAddEqZeroInst (a b : Term) (ha2 : 2 ∉ termVars a) :
    CertRW [.neq (.add a b) .zero, .eq b .zero] :=
  let body1 : NNFForm := .all 2 (.or (.neq (.add a (.var 2)) .zero) (.eq (.var 2) .zero))
  have hfree0 : freeForTermNNF 0 a (.all 2 (.or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero))) = true := by
    simp [freeForTermNNF, ha2]
  have hsub0 : substNNF 0 a (.all 2 (.or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero))) = body1 := by
    simp [body1, substNNF, substTerm]
  let t1 : CertRW [dualNNF (substNNF 0 a (.all 2 (.or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero)))),
                   substNNF 0 a (.all 2 (.or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero)))] :=
    certCast (by rw [hsub0])
      (certTautAllOrLitS 2 (.neq (.add a (.var 2)) .zero) (.eq (.var 2) .zero) rfl rfl)
  let p1 : CertRW [body1] :=
    certCast (congrArg (· :: []) hsub0)
      (certAllNumInstWithTaut a rfl hfree0 t1 certAddEqZeroRight)
  have hsub2 : substNNF 2 b (.or (.neq (.add a (.var 2)) .zero) (.eq (.var 2) .zero)) =
      .or (.neq (.add a b) .zero) (.eq b .zero) := by
    have hna : substTerm 2 b a = a := substTerm_of_not_mem ha2
    simp [substNNF, substTerm, hna]
  let t2 : CertRW [dualNNF (substNNF 2 b (.or (.neq (.add a (.var 2)) .zero) (.eq (.var 2) .zero))),
                   substNNF 2 b (.or (.neq (.add a (.var 2)) .zero) (.eq (.var 2) .zero))] :=
    certCast (by rw [hsub2]) (certTautOrLit (.neq (.add a b) .zero) (.eq b .zero) rfl rfl)
  let pOr : CertRW [.or (.neq (.add a b) .zero) (.eq b .zero)] :=
    certCast (congrArg (· :: []) hsub2)
      (certAllNumInstWithTaut b rfl rfl t2 p1)
  certOrElimWithTaut rfl rfl noShadowSeq_nil
    (certLitTaut (.neq (.add a b) .zero) rfl) (certLitTaut (.eq b .zero) rfl) pOr

private theorem certAddEqZeroInst_rwLen_lt (a b : Term) (ha2 : 2 ∉ termVars a)
    (ha : termLen a ≤ 20) (hb : termLen b ≤ 20) (hm : maxNumVarNNF (.all 2 (.or (.neq (.add a (.var 2)) .zero) (.eq (.var 2) .zero))) ≤ 10) :
    rwLen (certAddEqZeroInst a b ha2).1 < 2 ^ 16 + 20000 := by
  unfold certAddEqZeroInst
  dsimp only
  have hbase : rwLen (Γ := [.all 0 (.all 2 (.or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero)))])
      certAddEqZeroRight.1 < 2 ^ 16 := certAddEqZeroRight_rwLen_lt
  have ht1 := certTautAllOrLitS_rwLen_le 2 (.neq (.add a (.var 2)) .zero) (.eq (.var 2) .zero) rfl rfl
  have ht2 := certTautOrLit_rwLen_le (.neq (.add a b) .zero) (.eq b .zero) rfl rfl
  have hl1 := certLitTaut_rwLen_le (.neq (.add a b) .zero) rfl
  have hl2 := certLitTaut_rwLen_le (.eq b .zero) rfl
  have hna : substTerm 2 b a = a := substTerm_of_not_mem ha2
  have hna2 : ∀ z, substTerm 2 (.var z) a = a := fun _ => substTerm_of_not_mem ha2
  simp only [certOrElimWithTaut_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen,
    seqWidth_two, seqWidth_three]
  simp only [substNNF, substTerm, beq_self_eq_true, show (2 == 0) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, hna, hna2, dualNNF, nnfLen, termLen] at ht1 ht2 hl1 hl2 ⊢
  omega

def certReadingsSumScanZero : CertRW [readingsSumScanZeroForm] :=
  -- Right component: `⊢ v0 + v2 ≠ 0, v2 = 0`
  let pRight : CertRW [.neq (.add (.var 0) (.var 2)) .zero, .eq (.var 2) .zero] :=
    certAddEqZeroInst (.var 0) (.var 2) (by simp [termVars])
  -- Left component: from `v0 = S(v3)` derive `v0 + v2 = S(v3 + v2) ≠ 0`, then `allNum` with eigenvariable `3`!
  let pC1 : CertRW [.neq (.var 0) (.succ (.var 3)), .eq (.add (.var 0) (.var 2)) (.add (.succ (.var 3)) (.var 2))] :=
    certAddCongLeft (.var 0) (.succ (.var 3)) (.var 2)
  let pASL : CertRW [.eq (.add (.succ (.var 3)) (.var 2)) (.succ (.add (.var 3) (.var 2)))] :=
    certCast (by simp [substTerm]) (certInst01Eq certAddSuccLeft (.var 3) (.var 2) (by simp [termVars]))
  let pC2 : CertRW [.neq (.var 0) (.succ (.var 3)), .eq (.add (.var 0) (.var 2)) (.succ (.add (.var 3) (.var 2)))] :=
    certEqStepPost rfl pC1 pASL
  let pSub : CertRW [.neq (.add (.var 0) (.var 2)) (.succ (.add (.var 3) (.var 2))),
                     .neq (.add (.var 0) (.var 2)) .zero,
                     .eq (.succ (.add (.var 3) (.var 2))) .zero] :=
    ⟨.ax2Subst [] 5 (.eq (.var 5) .zero) (.add (.var 0) (.var 2)) (.succ (.add (.var 3) (.var 2))) rfl,
     noShadowSeq_triple rfl rfl rfl⟩
  let pImp1 : CertRW [.neq (.add (.var 0) (.var 2)) (.succ (.add (.var 3) (.var 2))),
                      .neq (.add (.var 0) (.var 2)) .zero] :=
    certCut (.eq (.succ (.add (.var 3) (.var 2))) .zero) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) pSub)
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
        (noShadowSeq_triple rfl rfl rfl) (certSuccNonZero (.add (.var 3) (.var 2))))
  let pImp2_raw : CertRW [.neq (.var 0) (.succ (.var 3)), .neq (.add (.var 0) (.var 2)) .zero] :=
    certCut (.eq (.add (.var 0) (.var 2)) (.succ (.add (.var 3) (.var 2))))
      (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
        (noShadowSeq_triple rfl rfl rfl) pC2)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
        (noShadowSeq_triple rfl rfl rfl) pImp1)
  let pImp2 : CertRW [substNNF 1 (.var 3) (.neq (.var 0) (.succ (.var 1))), .neq (.add (.var 0) (.var 2)) .zero] :=
    certCast (by simp [substNNF, substTerm]) pImp2_raw
  let pAll1 : CertRW [.all 1 (.neq (.var 0) (.succ (.var 1))), .neq (.add (.var 0) (.var 2)) .zero] :=
    ⟨.allNum [.neq (.add (.var 0) (.var 2)) .zero] 1 (.neq (.var 0) (.succ (.var 1))) 3 rfl
      (fun q hq => by simp at hq; subst hq; simp [freeVarsNNF, termVars])
      (by simp [freeVarsNNF, termVars]) pImp2.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, pImp2.2⟩⟩
  let pLeft : CertRW [.eq (.var 0) .zero, .neq (.add (.var 0) (.var 2)) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
      (certCut (.ex 1 (.eq (.var 0) (.succ (.var 1)))) (noShadowSeq_pair rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inr rfl); exact Or.inl rfl)
          (noShadowSeq_triple rfl rfl rfl) certZeroOrSuccSplit)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
          (noShadowSeq_triple rfl rfl rfl) pAll1))
  let pRight' : CertRW [.eq (.var 2) .zero, .neq (.add (.var 0) (.var 2)) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pRight
  let pConj : CertRW [.and (.eq (.var 0) .zero) (.eq (.var 2) .zero), .neq (.add (.var 0) (.var 2)) .zero] :=
    certAndIntro rfl rfl (noShadowSeq_singleton rfl) pLeft pRight'
  let pPack := certPackOr rfl rfl
    (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pConj)
  certAllNumIntro 0 rfl (certAllNumIntro 2 rfl pPack)

theorem certReadingsSumScanZero_rwLen_lt : rwLen certReadingsSumScanZero.1 < 2 ^ 18 := by
  unfold certReadingsSumScanZero
  dsimp only [readingsSumScanZeroForm]
  have hr := certAddEqZeroInst_rwLen_lt (.var 0) (.var 2) (by simp [termVars]) (by decide) (by decide) (by decide)
  have hz := certZeroOrSuccSplit_rwLen_lt
  have hc1 := certAddCongLeft_rwLen_le (.var 0) (.succ (.var 3)) (.var 2)
  have hasl := certInst01Eq_rwLen_le certAddSuccLeft (.var 3) (.var 2) (by simp [termVars])
  have hasl_lt : rwLen (Γ := [.all 0 (.all 1 (.eq (.add (.succ (.var 0)) (.var 1)) (.succ (.add (.var 0) (.var 1)))))])
      certAddSuccLeft.1 < 2 ^ 16 := certAddSuccLeft_rwLen_lt
  have hsnz := certSuccNonZero_rwLen_le (.add (.var 3) (.var 2))
  have hm : maxNumVarNNF (.all 1 (.eq (substTerm 0 (.var 3) (.add (.succ (.var 0)) (.var 1)))
      (substTerm 0 (.var 3) (.succ (.add (.var 0) (.var 1)))))) = 3 := rfl
  rw [hm] at hasl
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen, certAndIntro_rwLen, certCut_rwLen,
    certWk_rwLen, certCast_rwLen, dualNNF, rwLen_allNum_eq,
    seqWidth_cons_cons, seqWidth_one]
  have hax : rwLen (Γ := [.neq (.add (.var 0) (.var 2)) (.succ (.add (.var 3) (.var 2))),
                          .neq (.add (.var 0) (.var 2)) .zero,
                          .eq (.succ (.add (.var 3) (.var 2))) .zero])
      (RWProof.ax2Subst [] 5 (.eq (.var 5) .zero) (.add (.var 0) (.var 2)) (.succ (.add (.var 3) (.var 2))) rfl) ≤ 250 := by
    change rwLen (RWProof.ax2Subst [] 5 (.eq (.var 5) .zero) (.add (.var 0) (.var 2)) (.succ (.add (.var 3) (.var 2))) rfl) ≤ 250
    rw [rwLen_ax2Subst_eq]
    simp only [seqWidth_nil, seqWidth_three, dualNNF, substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
      nnfLen, termLen]
    omega
  have hc2 := certEqStepPost_rwLen_le_s rfl (certAddCongLeft (.var 0) (.succ (.var 3)) (.var 2))
    (certCast (by simp [substTerm]) (certInst01Eq certAddSuccLeft (.var 3) (.var 2) (by simp [termVars])) :
      CertRW [.eq (.add (.succ (.var 3)) (.var 2)) (.succ (.add (.var 3) (.var 2)))])
  simp only [certCast_rwLen] at hc2
  simp only [substTerm, beq_self_eq_true, show (1 == 0) = false from rfl,
    show (3 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, nnfLen, termLen] at hc1 hasl hsnz hc2 ⊢
  omega

/-- **Scan Law 1B (`readings` / `f545` step congruence):**
    `∀ v0 ∀ v1 ∀ v2 ∀ v3, v0 ≠ v1 ∨ v2 ≠ v3 ∨ v0 + v2 = v1 + v3`. -/
def readingsStepCongForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (.neq (.var 0) (.var 1)) (.or (.neq (.var 2) (.var 3))
         (.eq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))))))))

theorem readingsStepCongForm_noShadowing : noShadowingNNF [] [] readingsStepCongForm = true := rfl

def certReadingsStepCong : CertRW [readingsStepCongForm] :=
  let pL := certAddCongLeft (.var 0) (.var 1) (.var 2)
  let pR := certAddCongRight (.var 1) (.var 2) (.var 3)
  let pTr := certEqTrans (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)) (.add (.var 1) (.var 3))
  let p1 : CertRW [.neq (.var 0) (.var 1), .neq (.add (.var 1) (.var 2)) (.add (.var 1) (.var 3)),
                   .eq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))] :=
    certCut (.eq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)))
      (noShadowSeq_triple rfl rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pL)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)))
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pTr)
  let p2 : CertRW [.neq (.var 0) (.var 1), .neq (.var 2) (.var 3),
                   .eq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))] :=
    certCut (.eq (.add (.var 1) (.var 2)) (.add (.var 1) (.var 3)))
      (noShadowSeq_triple rfl rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pR)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl)))
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p1)
  let f23 := NNFForm.neq (.var 2) (.var 3)
  let fEq := NNFForm.eq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))
  let pOr1 : CertRW [.or f23 fEq, .neq (.var 0) (.var 1), fEq] :=
    certOrIntroLeft f23 fEq rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (Δ := [f23, .neq (.var 0) (.var 1), fEq])
        (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
        (noShadowSeq_triple rfl rfl rfl) p2)
  let pOr1' : CertRW [fEq, .or f23 fEq, .neq (.var 0) (.var 1)] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) pOr1
  let pOr2 : CertRW [.or f23 fEq, .neq (.var 0) (.var 1)] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl)
      (noShadowSeq_pair rfl rfl)
      (certOrIntroRight f23 fEq rfl rfl (noShadowSeq_pair rfl rfl) pOr1')
  let pPack := certPackOr rfl rfl
    (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pOr2)
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl (certAllNumIntro 3 rfl pPack)))

theorem certReadingsStepCong_rwLen_lt : rwLen certReadingsStepCong.1 < 2 ^ 15 := by
  unfold certReadingsStepCong
  dsimp only [readingsStepCongForm]
  have h1 := certAddCongLeft_rwLen_le (.var 0) (.var 1) (.var 2)
  have h2 := certAddCongRight_rwLen_le (.var 1) (.var 2) (.var 3)
  have h3 := certEqTrans_rwLen_le (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)) (.add (.var 1) (.var 3))
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen, certCut_rwLen, certWk_rwLen,
    certOrIntroLeft_rwLen, certOrIntroRight_rwLen, seqWidth_two, seqWidth_three]
  simp only [nnfLen, termLen] at h1 h2 h3 ⊢
  omega

/-- **Scan Law 2A (`pairs` / `f535` & `proper` / `f533` product non-zero split):**
    `∀ v0 ∀ v1, v0 * v1 = 0 ∨ (v0 ≠ 0 ∧ v1 ≠ 0)`. -/
def pairsProdScanNonZeroForm : NNFForm :=
  .all 0 (.all 1 (.or (.eq (.mul (.var 0) (.var 1)) .zero)
                      (.and (.neq (.var 0) .zero) (.neq (.var 1) .zero))))

theorem pairsProdScanNonZeroForm_noShadowing : noShadowingNNF [] [] pairsProdScanNonZeroForm = true := rfl

def certPairsProdScanNonZero : CertRW [pairsProdScanNonZeroForm] :=
  let pSplit := certProdNeZeroSplit (.var 0) (.var 1)
  let pPack := certPackOr rfl rfl pSplit
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl pPack)

theorem certPairsProdScanNonZero_rwLen_lt : rwLen certPairsProdScanNonZero.1 < 2 ^ 18 := by
  unfold certPairsProdScanNonZero certProdNeZeroSplit
  dsimp only [pairsProdScanNonZeroForm]
  have hl := certMulNeZeroLeft_rwLen_lt (.var 0) (.var 1)
  have hr := certMulNeZeroRight_rwLen_lt (.var 0) (.var 1)
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen, certAndIntro_rwLen, certWk_rwLen,
    seqWidth_one, seqWidth_two]
  simp only [nnfLen, termLen] at hl hr ⊢
  omega

/-- **Scan Law 2B (`pairs` / `f535` & `proper` / `f533` product step congruence):**
    `∀ v0 ∀ v1 ∀ v2 ∀ v3, v0 ≠ v1 ∨ v2 ≠ v3 ∨ v0 * v2 = v1 * v3`. -/
def pairsStepCongForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (.neq (.var 0) (.var 1)) (.or (.neq (.var 2) (.var 3))
         (.eq (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))))))

theorem pairsStepCongForm_noShadowing : noShadowingNNF [] [] pairsStepCongForm = true := rfl

def certPairsStepCong : CertRW [pairsStepCongForm] :=
  let pL := certMulCongLeft (.var 0) (.var 1) (.var 2)
  let pR := certMulCongRight (.var 1) (.var 2) (.var 3)
  let pTr := certEqTrans (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 3))
  let p1 : CertRW [.neq (.var 0) (.var 1), .neq (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 3)),
                   .eq (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))] :=
    certCut (.eq (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
      (noShadowSeq_triple rfl rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pL)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)))
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pTr)
  let p2 : CertRW [.neq (.var 0) (.var 1), .neq (.var 2) (.var 3),
                   .eq (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))] :=
    certCut (.eq (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 3)))
      (noShadowSeq_triple rfl rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pR)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl)))
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p1)
  let f23 := NNFForm.neq (.var 2) (.var 3)
  let fEq := NNFForm.eq (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))
  let pOr1 : CertRW [.or f23 fEq, .neq (.var 0) (.var 1), fEq] :=
    certOrIntroLeft f23 fEq rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (Δ := [f23, .neq (.var 0) (.var 1), fEq])
        (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
        (noShadowSeq_triple rfl rfl rfl) p2)
  let pOr1' : CertRW [fEq, .or f23 fEq, .neq (.var 0) (.var 1)] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) pOr1
  let pOr2 : CertRW [.or f23 fEq, .neq (.var 0) (.var 1)] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl)
      (noShadowSeq_pair rfl rfl)
      (certOrIntroRight f23 fEq rfl rfl (noShadowSeq_pair rfl rfl) pOr1')
  let pPack := certPackOr rfl rfl
    (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pOr2)
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl (certAllNumIntro 3 rfl pPack)))

theorem certPairsStepCong_rwLen_lt : rwLen certPairsStepCong.1 < 2 ^ 15 := by
  unfold certPairsStepCong
  dsimp only [pairsStepCongForm]
  have h1 := certMulCongLeft_rwLen_le (.var 0) (.var 1) (.var 2)
  have h2 := certMulCongRight_rwLen_le (.var 1) (.var 2) (.var 3)
  have h3 := certEqTrans_rwLen_le (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 3))
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen, certCut_rwLen, certWk_rwLen,
    certOrIntroLeft_rwLen, certOrIntroRight_rwLen, seqWidth_two, seqWidth_three]
  simp only [nnfLen, termLen] at h1 h2 h3 ⊢
  omega

/-- **Scan Law 2C (`f148` `choose` indicator readout used inside `pairs_step`):**
    `∀ v0, ((1 * v0) + (0 * 1) = v0) ∧ ((0 * v0) + (1 * 1) = 1)`.
    Certifies both branches of `f148 a b 1 = (f17 a * b) + (f50 a * 1)` inside `CertRW`! -/
def pairsChooseReadoutForm : NNFForm :=
  .all 0
    (.and (.eq (.add (.mul (.succ .zero) (.var 0)) (.mul .zero (.succ .zero))) (.var 0))
          (.eq (.add (.mul .zero (.var 0)) (.mul (.succ .zero) (.succ .zero))) (.succ .zero)))

theorem pairsChooseReadoutForm_noShadowing : noShadowingNNF [] [] pairsChooseReadoutForm = true := rfl

private def certEqTransApply {a b c : Term} (p1 : CertRW [.eq a b]) (p2 : CertRW [.eq b c]) :
    CertRW [.eq a c] :=
  let q1 : CertRW [.neq b c, .eq a c] :=
    certCut (.eq a b) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) p1)
      (certEqTrans a b c)
  certMPEq rfl q1 p2

private theorem certEqTransApply_rwLen_le {a b c : Term}
    (p1 : CertRW [.eq a b]) (p2 : CertRW [.eq b c]) :
    rwLen (certEqTransApply p1 p2).1 ≤
      rwLen p1.1 + rwLen p2.1 + 400 + 40 * termLen a + 40 * termLen b + 40 * termLen c := by
  unfold certEqTransApply
  dsimp only
  have ht := certEqTrans_rwLen_le a b c
  simp only [certMPEq_rwLen, certCut_rwLen, certWk_rwLen, seqWidth_two]
  simp only [dualNNF, nnfLen] at ht ⊢
  omega

private def certCB1_01 : CertRW [.eq (.mul .zero (.succ .zero)) .zero] :=
  certCast (by simp [substTerm]) (certAllEqInst certMulZeroLeft (.succ .zero))

private def certCB1a :
    CertRW [.eq (.add (.mul (.succ .zero) (.var 0)) (.mul .zero (.succ .zero)))
                (.add (.mul (.succ .zero) (.var 0)) .zero)] :=
  certAddCongRightApply (.mul (.succ .zero) (.var 0)) certCB1_01

private def certCB1b :
    CertRW [.eq (.add (.mul (.succ .zero) (.var 0)) .zero) (.mul (.succ .zero) (.var 0))] :=
  certAddZero (.mul (.succ .zero) (.var 0))

private def certCB1c : CertRW [.eq (.mul (.succ .zero) (.var 0)) (.var 0)] :=
  certCast (by simp [substTerm]) (certAllEqInst certMulOneLeft (.var 0))

private def certChooseBranch1 :
    CertRW [.eq (.add (.mul (.succ .zero) (.var 0)) (.mul .zero (.succ .zero))) (.var 0)] :=
  certEqTransApply (certEqTransApply certCB1a certCB1b) certCB1c

private theorem certChooseBranch1_rwLen_lt : rwLen certChooseBranch1.1 < 2 ^ 21 + 2 ^ 17 := by
  have h1 := certEqTransApply_rwLen_le (certEqTransApply certCB1a certCB1b) certCB1c
  have h2 := certEqTransApply_rwLen_le certCB1a certCB1b
  have h3 : rwLen certCB1a.1 ≤ rwLen certCB1_01.1 + 400 := by
    have := certAddCongRightApply_rwLen_le (.mul (.succ .zero) (.var 0)) certCB1_01
    simp only [termLen] at this; exact Nat.le_trans this (by omega)
  have h4 : rwLen certCB1_01.1 < 2 ^ 16 + 300 := by
    unfold certCB1_01
    rw [certCast_rwLen]
    have ha := certAllEqInst_rwLen_le_s certMulZeroLeft (.succ .zero)
    have hm : rwLen (Γ := [.all 0 (.eq (.mul .zero (.var 0)) .zero)]) certMulZeroLeft.1 < 2 ^ 16 :=
      certMulZeroLeft_rwLen_lt
    exact Nat.lt_of_le_of_lt ha (by simp only [substTerm, beq_self_eq_true, ↓reduceIte, termLen]; omega)
  have h5 : rwLen certCB1b.1 ≤ 300 := by
    unfold certCB1b
    have := certAddZero_rwLen_le (.mul (.succ .zero) (.var 0))
    simp only [termLen] at this; omega
  have h6 : rwLen certCB1c.1 < 2 ^ 21 + 300 := by
    unfold certCB1c
    rw [certCast_rwLen]
    have ha := certAllEqInst_rwLen_le_s certMulOneLeft (.var 0)
    have hm : rwLen (Γ := [.all 0 (.eq (.mul (.succ .zero) (.var 0)) (.var 0))]) certMulOneLeft.1 < 2 ^ 21 :=
      certMulOneLeft_rwLen_lt
    exact Nat.lt_of_le_of_lt ha (by simp only [substTerm, beq_self_eq_true, ↓reduceIte, termLen]; omega)
  change rwLen (certEqTransApply (certEqTransApply certCB1a certCB1b) certCB1c).1 < _
  simp only [termLen] at h1 h2
  omega

private def certCB2_0v : CertRW [.eq (.mul .zero (.var 0)) .zero] :=
  certCast (by simp [substTerm]) (certAllEqInst certMulZeroLeft (.var 0))

private def certCB2a :
    CertRW [.eq (.add (.mul .zero (.var 0)) (.mul (.succ .zero) (.succ .zero)))
                (.add .zero (.mul (.succ .zero) (.succ .zero)))] :=
  certAddCongLeftApply certCB2_0v (.mul (.succ .zero) (.succ .zero))

private def certCB2b :
    CertRW [.eq (.add .zero (.mul (.succ .zero) (.succ .zero)))
                (.mul (.succ .zero) (.succ .zero))] :=
  certCast (by simp [substTerm]) (certAllEqInst certAddZeroLeft (.mul (.succ .zero) (.succ .zero)))

private def certCB2c : CertRW [.eq (.mul (.succ .zero) (.succ .zero)) (.succ .zero)] :=
  certCast (by simp [substTerm]) (certAllEqInst certMulOneLeft (.succ .zero))

private def certChooseBranch2 :
    CertRW [.eq (.add (.mul .zero (.var 0)) (.mul (.succ .zero) (.succ .zero))) (.succ .zero)] :=
  certEqTransApply (certEqTransApply certCB2a certCB2b) certCB2c

private theorem certChooseBranch2_rwLen_lt : rwLen certChooseBranch2.1 < 2 ^ 21 + 2 ^ 18 := by
  have h1 := certEqTransApply_rwLen_le (certEqTransApply certCB2a certCB2b) certCB2c
  have h2 := certEqTransApply_rwLen_le certCB2a certCB2b
  have h3 : rwLen certCB2a.1 ≤ rwLen certCB2_0v.1 + 400 := by
    have := certAddCongLeftApply_rwLen_le certCB2_0v (.mul (.succ .zero) (.succ .zero))
    simp only [termLen] at this; exact Nat.le_trans this (by omega)
  have h4 : rwLen certCB2_0v.1 < 2 ^ 16 + 300 := by
    unfold certCB2_0v
    rw [certCast_rwLen]
    have ha := certAllEqInst_rwLen_le_s certMulZeroLeft (.var 0)
    have hm : rwLen (Γ := [.all 0 (.eq (.mul .zero (.var 0)) .zero)]) certMulZeroLeft.1 < 2 ^ 16 :=
      certMulZeroLeft_rwLen_lt
    exact Nat.lt_of_le_of_lt ha (by simp only [substTerm, beq_self_eq_true, ↓reduceIte, termLen]; omega)
  have h5 : rwLen certCB2b.1 < 2 ^ 16 + 300 := by
    unfold certCB2b
    rw [certCast_rwLen]
    have ha := certAllEqInst_rwLen_le_s certAddZeroLeft (.mul (.succ .zero) (.succ .zero))
    have hm : rwLen (Γ := [.all 0 (.eq (.add .zero (.var 0)) (.var 0))]) certAddZeroLeft.1 < 2 ^ 16 :=
      certAddZeroLeft_rwLen_lt
    exact Nat.lt_of_le_of_lt ha (by simp only [substTerm, beq_self_eq_true, ↓reduceIte, termLen]; omega)
  have h6 : rwLen certCB2c.1 < 2 ^ 21 + 300 := by
    unfold certCB2c
    rw [certCast_rwLen]
    have ha := certAllEqInst_rwLen_le_s certMulOneLeft (.succ .zero)
    have hm : rwLen (Γ := [.all 0 (.eq (.mul (.succ .zero) (.var 0)) (.var 0))]) certMulOneLeft.1 < 2 ^ 21 :=
      certMulOneLeft_rwLen_lt
    exact Nat.lt_of_le_of_lt ha (by simp only [substTerm, beq_self_eq_true, ↓reduceIte, termLen]; omega)
  change rwLen (certEqTransApply (certEqTransApply certCB2a certCB2b) certCB2c).1 < _
  simp only [termLen] at h1 h2
  omega

def certPairsChooseReadout : CertRW [pairsChooseReadoutForm] :=
  certAllNumIntro 0 rfl (certAndIntro rfl rfl noShadowSeq_nil certChooseBranch1 certChooseBranch2)

theorem certPairsChooseReadout_rwLen_lt : rwLen certPairsChooseReadout.1 < 2 ^ 22 + 2 ^ 19 := by
  unfold certPairsChooseReadout
  dsimp only [pairsChooseReadoutForm]
  have h1 := certChooseBranch1_rwLen_lt
  have h2 := certChooseBranch2_rwLen_lt
  simp only [certAllNumIntro_rwLen, certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  simp only [nnfLen, termLen]
  omega

/-! ## Part 5: Master Packet W2 Certificate (`certD4GeomW2ScanBlock`), Soundness,
    Direct `Nat` Extraction & Packet W2 Budget Theorem -/

/-- Closed conjunction of all Packet W2 `Tree3D4GeometryScans` readout & scan certificates:
    - Readouts: `posReadForm`, `zeroReadForm`, `leReadForm`
    - `readings` (`f545`/`sumScan`): `readingsSumScanZeroForm`, `readingsStepCongForm`
    - `pairs` (`f535`/`productScan`) & `proper` (`f533`/nested `productScan`):
      `pairsProdScanNonZeroForm`, `pairsStepCongForm`, `pairsChooseReadoutForm`, `1 ≠ 0` (`proper_base`) -/
def d4GeomW2ScanBlockForm : NNFForm :=
  .and posReadForm
    (.and zeroReadForm
      (.and leReadForm
        (.and readingsSumScanZeroForm
          (.and readingsStepCongForm
            (.and pairsProdScanNonZeroForm
              (.and pairsStepCongForm
                (.and pairsChooseReadoutForm (.neq (.succ .zero) .zero))))))))

theorem certD4GeomW2ScanBlock_noShadowing :
    noShadowingNNF [] [] d4GeomW2ScanBlockForm = true := rfl

/-- **Master Packet W2 `CertRW` Certificate (`certD4GeomW2ScanBlock`)**:
    Ready to plug directly into Packet W5 bank assembly! -/
def certD4GeomW2ScanBlock : CertRW [d4GeomW2ScanBlockForm] :=
  let c7 := certAndIntro pairsChooseReadoutForm_noShadowing rfl noShadowSeq_nil
    certPairsChooseReadout certOneNeZero
  let c6 := certAndIntro pairsStepCongForm_noShadowing
    (by simp [noShadowingNNF, pairsChooseReadoutForm_noShadowing]) noShadowSeq_nil
    certPairsStepCong c7
  let c5 := certAndIntro pairsProdScanNonZeroForm_noShadowing
    (by simp [noShadowingNNF, pairsStepCongForm_noShadowing, pairsChooseReadoutForm_noShadowing])
    noShadowSeq_nil certPairsProdScanNonZero c6
  let c4 := certAndIntro readingsStepCongForm_noShadowing
    (by simp [noShadowingNNF, pairsProdScanNonZeroForm_noShadowing, pairsStepCongForm_noShadowing,
      pairsChooseReadoutForm_noShadowing]) noShadowSeq_nil certReadingsStepCong c5
  let c3 := certAndIntro readingsSumScanZeroForm_noShadowing
    (by simp [noShadowingNNF, readingsStepCongForm_noShadowing, pairsProdScanNonZeroForm_noShadowing,
      pairsStepCongForm_noShadowing, pairsChooseReadoutForm_noShadowing]) noShadowSeq_nil
    certReadingsSumScanZero c4
  let c2 := certAndIntro leReadForm_noShadowing
    (by simp [noShadowingNNF, readingsSumScanZeroForm_noShadowing, readingsStepCongForm_noShadowing,
      pairsProdScanNonZeroForm_noShadowing, pairsStepCongForm_noShadowing, pairsChooseReadoutForm_noShadowing])
    noShadowSeq_nil certLeRead c3
  let c1 := certAndIntro zeroReadForm_noShadowing
    (by simp [noShadowingNNF, leReadForm_noShadowing, readingsSumScanZeroForm_noShadowing,
      readingsStepCongForm_noShadowing, pairsProdScanNonZeroForm_noShadowing,
      pairsStepCongForm_noShadowing, pairsChooseReadoutForm_noShadowing])
    noShadowSeq_nil certZeroRead c2
  certAndIntro posReadForm_noShadowing
    (by simp [noShadowingNNF, zeroReadForm_noShadowing, leReadForm_noShadowing,
      readingsSumScanZeroForm_noShadowing, readingsStepCongForm_noShadowing,
      pairsProdScanNonZeroForm_noShadowing, pairsStepCongForm_noShadowing,
      pairsChooseReadoutForm_noShadowing])
    noShadowSeq_nil certPosRead c1

theorem certD4GeomW2ScanBlock_checkDomain : checkDomain certD4GeomW2ScanBlock.1 :=
  certD4GeomW2ScanBlock.2

/-- Purely algebraic `rwLen` bound for `certD4GeomW2ScanBlock` (`< 2 ^ 24`, zero `by decide` on proof terms!). -/
theorem certD4GeomW2ScanBlock_rwLen_lt_2_24 : rwLen certD4GeomW2ScanBlock.1 < 2 ^ 24 := by
  have h1 := certPosRead_rwLen_lt
  have h2 := certZeroRead_rwLen_lt
  have h3 := certLeRead_rwLen_lt
  have h4 := certReadingsSumScanZero_rwLen_lt
  have h5 := certReadingsStepCong_rwLen_lt
  have h6 := certPairsProdScanNonZero_rwLen_lt
  have h7 := certPairsStepCong_rwLen_lt
  have h8 := certPairsChooseReadout_rwLen_lt
  have h9 := certOneNeZero_rwLen_le
  unfold certD4GeomW2ScanBlock
  dsimp only [d4GeomW2ScanBlockForm]
  simp only [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  simp only [posReadForm, zeroReadForm, leReadForm, readingsSumScanZeroForm, readingsStepCongForm,
    pairsProdScanNonZeroForm, pairsStepCongForm, pairsChooseReadoutForm] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  simp only [nnfLen, termLen]
  omega

theorem certD4GeomW2ScanBlock_rwLen_lt_tower5 : rwLen certD4GeomW2ScanBlock.1 < tower 5 :=
  Nat.lt_trans certD4GeomW2ScanBlock_rwLen_lt_2_24
    (Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5)

/-- Standard-model soundness of `certD4GeomW2ScanBlock` in `(ℕ, 𝒫(ℕ))`. -/
theorem certD4GeomW2ScanBlock_sound (env : Env) :
    holdsNNF env d4GeomW2ScanBlockForm := by
  have h := rwProof_sound_sequent certD4GeomW2ScanBlock.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

private theorem updateNum_eq_beq_w2 (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- Extract ALL 3 indicator readouts (`pos_read`, `zero_read`, `le_read`) and ALL 3 geometric
    scan laws (`readings`, `pairs`, `proper`) over `Nat` directly from the single
    kernel-checked `TargetCalculus.RWProof` term `certD4GeomW2ScanBlock`! -/
theorem certD4GeomW2ScanBlock_extract_nat (env : Env) :
    (∀ a y : Nat, (a = 0 → y = 0) → y ≠ 0 → 0 < a) ∧
    (∀ a y : Nat, (∀ k : Nat, a = k + 1 → y = 0) → y ≠ 0 → a = 0) ∧
    (∀ a b d y : Nat, (∀ k : Nat, d = k + 1 → y = 0) → (d = 0 → a ≤ b) → y ≠ 0 → a ≤ b) ∧
    (∀ x y : Nat, x + y = 0 → x = 0 ∧ y = 0) ∧
    (∀ a b c d : Nat, a = b → c = d → a + c = b + d) ∧
    (∀ x y : Nat, x * y ≠ 0 → x ≠ 0 ∧ y ≠ 0) ∧
    (∀ a b c d : Nat, a = b → c = d → a * c = b * d) ∧
    (∀ b : Nat, 1 * b + 0 * 1 = b ∧ 0 * b + 1 * 1 = 1) ∧
    ((1 : Nat) ≠ 0) := by
  have h := certD4GeomW2ScanBlock_sound env
  rcases h with ⟨hPos, hZero, hLe, hSum0, hAddC, hProdNz, hMulC, hChoose, h1ne0⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a y ha0 hy
    have hp := hPos a y
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w2,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hp
    rcases hp with ⟨h0, _⟩ | hy0 | ⟨k, hk⟩
    · exact False.elim (hy (ha0 h0))
    · exact False.elim (hy hy0)
    · rw [hk]; exact Nat.succ_pos k
  · intro a y hsucc hy
    have hz := hZero a y
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w2,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hz
    rcases hz with ⟨k, hk, _⟩ | hy0 | ha0
    · exact False.elim (hy (hsucc k hk))
    · exact False.elim (hy hy0)
    · exact ha0
  · intro a b d y hsucc hd0 hy
    have hl := hLe a b d y
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w2,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hl
    rcases hl with ⟨k, hk, _⟩ | ⟨h0, hno⟩ | hy0 | ⟨w, hw⟩
    · exact False.elim (hy (hsucc k hk))
    · exact False.elim (hno (b - a) (Nat.add_sub_of_le (hd0 h0)))
    · exact False.elim (hy hy0)
    · exact hw ▸ Nat.le_add_right a w
  · intro x y hxy
    have hs := hSum0 x y
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w2,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hs
    rcases hs with hne | hboth
    · exact False.elim (hne hxy)
    · exact hboth
  · intro a b c d hab hcd
    have hc := hAddC a b c d
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w2,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hc
    rcases hc with hne1 | hne2 | heq
    · exact False.elim (hne1 hab)
    · exact False.elim (hne2 hcd)
    · exact heq
  · intro x y hnz
    have hp := hProdNz x y
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w2,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hp
    rcases hp with hz | hboth
    · exact False.elim (hnz hz)
    · exact hboth
  · intro a b c d hab hcd
    have hc := hMulC a b c d
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w2,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hc
    rcases hc with hne1 | hne2 | heq
    · exact False.elim (hne1 hab)
    · exact False.elim (hne2 hcd)
    · exact heq
  · intro b
    have hc := hChoose b
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_w2,
      Nat.reduceBEq, ↓reduceIte] at hc
    exact hc
  · simp only [holdsNNF, evalTerm] at h1ne0
    exact h1ne0

/-- **Packet W2 Composition Budget Theorem (`d4_w2_scan_block_rwLen_lt_2_29`):**
    Accounting for the full Packet W2 scope in `PC_D4_221_RW_REPORT.md` Table 3.3:
    - `4` geometric scan inductions (`h537, h535, h533, h545` ≤ `2 ^ 24` each),
    - `65` supporting geometric/scan Horn clauses via `certHornDischargeLit` (≤ `2 ^ 20` each),
    - `certD4GeomW2ScanBlock` (all 3 readouts + all 3 scan certificates, `< 2 ^ 24`),
    the entire Packet W2 `rwLen` stays strictly below `2 ^ 29 < tower 5`! -/
theorem d4_w2_scan_block_rwLen_lt_2_29 :
    4 * 2 ^ 24 + 65 * 2 ^ 20 + rwLen certD4GeomW2ScanBlock.1 < 2 ^ 29 := by
  have h24 : 2 ^ 24 = 16 * 2 ^ 20 := by rw [show (24 : Nat) = 4 + 20 from rfl, Nat.pow_add]
  have h29 : 2 ^ 29 = 512 * 2 ^ 20 := by rw [show (29 : Nat) = 9 + 20 from rfl, Nat.pow_add]
  have hblk : rwLen certD4GeomW2ScanBlock.1 < 16 * 2 ^ 20 := by
    rw [← h24]; exact certD4GeomW2ScanBlock_rwLen_lt_2_24
  have hpos : 0 < 2 ^ 20 := Nat.pow_pos (by omega)
  rw [h24, h29]
  generalize (2 ^ 20 : Nat) = M at hblk hpos ⊢
  omega

theorem d4_w2_scan_block_rwLen_lt_tower5 :
    4 * 2 ^ 24 + 65 * 2 ^ 20 + rwLen certD4GeomW2ScanBlock.1 < tower 5 :=
  Nat.lt_trans d4_w2_scan_block_rwLen_lt_2_29
    (Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5)

end ProtocolC.D4GeometryScanBlockRW
