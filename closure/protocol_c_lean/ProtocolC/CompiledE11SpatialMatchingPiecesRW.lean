/-
  Protocol C — Spatial Matching Pieces, Landed Overlap Geometry & Repeated Receiver Algebra
  (`CompiledE11SpatialMatchingPiecesRW`):
  Literal `checkDomain`-Certified `TargetCalculus.RWProof`s Backing `Tree3E11D4SpatialMatchingPieces`,
  `Tree3E11D4LandedOverlapGeometry`, and `Tree3E11D4RepeatedReceiverAlgebra`
  ===========================================================================================

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{D4AndE11BudgetInequalitiesRW, FriedmanBridge}`
  ONLY — zero external library dependencies, zero placeholders, zero unchecked reflection,
  zero custom axioms; all verified declarations stay within `{propext, Classical.choice, Quot.sound}`).

  ### Honest Scope & Certified Arithmetic Inventory (`S1`–`S10`)
  This module certifies ONLY the pure subtraction-free Peano-arithmetic, order, semiring, and
  finite-measure budget `TargetCalculus.RWProof` (`CertRW`) laws backing the three semantic
  modules (`Tree3E11D4SpatialMatchingPieces`, `Tree3E11D4LandedOverlapGeometry`,
  `Tree3E11D4RepeatedReceiverAlgebra`) in a single closed, zero-shadowing `CertRW` discharging
  `D4AndE11BudgetInequalitiesRW.ringCtx` ONCE at the top (`rwLen < 2 ^ 25 < tower 5`):

  1. **Block A — `Tree3E11D4SpatialMatchingPieces` (`S1`–`S5`):**
     - `S1` (`spindleTransitionReserveAndThreeColForm`, `E11D4SpindleTransitionIncidence.fourAt`):
       `((7 * 5) * 5 = 175)`
       `∧ (∀ J τ B S, (((7 * J) * 5) * 5) * τ < S → S ≤ B → ¬(B ≤ 175 * (J * τ)))`
       `∧ (∀ c, c ≤ 3 → ¬(4 ≤ c))`.
     - `S2` (`endpointTranslationLossForm`, `E11D4SpindleTransitionIncidence.change` &
       `E11D4SpatialTransitionSource.paid`):
       `∀ vh vl vlost ek sb R, vh ≤ vl + vlost → vlost ≤ 2 * ek + (1088 * sb) * R`
       `→ vh ≤ vl + (2 * ek + (1088 * sb) * R)`.
     - `S3` (`roundedChord11Edge7ChordBudgetForm`, `E11D4RoundedTransitionBudget.{rounded, allSeven}`
       & `E11D4ActualTransitionIncidence.charged`):
       `∀ volSq volS ee ek sb R J τ,`
       `  volSq ≤ volS + (11 * ee + 7 * (ee + (2 * ek + (1088 * sb) * R))) →`
       `  (((7 * J) * 5) * 5) * τ + (11 * ee + 7 * (ee + (2 * ek + (1088 * sb) * R))) < volSq →`
       `  175 * (J * τ) < volS`.
     - `S4` (`annularOverlapAndSpindleRadiusForm`, `E11D4AnnularOverlap.find`,
       `E11D4SpatialTransitionSource.observed`, `E11D4SpatialMatchingReadback.jointPair`,
       `E11D4TransitionSpindleBounds.radii`, `E11D4ActualOrientedMovingColours.translated`):
       `(∀ volA volB volH volZ τ B, volA * volZ + τ * volH < volA * volB → volA * volB ≤ B`
       `  → ¬(B ≤ volA * volZ + τ * volH))`
       `∧ (∀ x2 y2 s z1 z2, 0 < s → x2 + y2 ≤ 8649 * s → z1 ≤ 50 * s → z2 ≤ 50 * s`
       `  → (x2 + y2) + (z1 + z2) < 9801 * s)`.
     - `S5` (`wideRepeatedFeeAndReserveForm`, `E11D4SpernerWideRepeated.{marginsWide, ordered}`
       & `E11D4RasterTwoPatterns.onCircle`):
       `(∀ d5 dn, 32 * d5 = dn → 8 * (4 * d5) = dn ∧ 4 * (2 * d5) ≤ dn)`
       `∧ (∀ w ek volA wa ep rhs,`
       `   (16384 * ek ≤ w → w ≤ volA → 2 * (8192 * ek) ≤ volA)`
       `   ∧ (0 < wa → wa < 4 * wa)`
       `   ∧ (32 * ep ≤ rhs → 4 * ep ≤ rhs))`.
  2. **Block B — `Tree3E11D4LandedOverlapGeometry` (`S6`–`S7`):**
     - `S6` (`landedSupportMeetingForm`, `E11D4LandedOverlapGeometry.{meeting, size, pairGaps}`):
       `(∀ baseU c1 c2, baseU ≤ c1 + c2 → c1 = 0 → c2 = 0 → ¬(0 < baseU))`
       `∧ (∀ dA r twopi eg, dA ≤ r * (twopi * eg) + twopi * eg → dA ≤ (twopi * (r + 1)) * eg)`.
     - `S7` (`eventualZeroGapDecayForm`, `E11D4LandedOverlapGeometry.eventualZero`):
       `∀ twopi r1 eg gap, twopi ≤ 8 → r1 ≤ 9 → 4 * gap ≤ (twopi * r1) * eg → ¬(72 * eg < 4 * gap)`.
  3. **Block C — `Tree3E11D4RepeatedReceiverAlgebra` (`S8`–`S10`):**
     - `S8` (`repeatedReceiverPolarizationAndRectForm`,
       `E11D4RepeatedReceiverAlgebra.{rectangle, approxInner, quarterObstruction}`):
       `(∀ a b c d, a * d = b * c → (a * a + b * b) * (c * c + d * d) = (a * c + b * d) * (a * c + b * d))`
       `∧ (∀ z1 z2 v1 v2 h1 h2 u, 2 * z1 = v1 + h1 → 2 * z2 = v2 + h2 → z1 * z1 + z2 * z2 = u`
       `   → ((v1 * v1 + v2 * v2) + (h1 * h1 + h2 * h2)) + 2 * (v1 * h1 + v2 * h2) = 4 * u)`
       `∧ (∀ d e0 e1 e2 e3 E, d ≤ (e0 + e1) + (e2 + e3) → e0 ≤ E → e1 ≤ E → e2 ≤ E → e3 ≤ E → d ≤ 4 * E)`.
     - `S9` (`unitPerturbationResidualForm`, `E11D4RepeatedReceiverAlgebra.residual`):
       `∀ dx dy s1 s2 R U d, dx ≤ R → dy ≤ R → R ≤ U → s1 ≤ dx + 2 * U → s2 ≤ dy + 2 * U`
       `→ d ≤ s1 * dx + s2 * dy → d ≤ (6 * U) * R`.
     - `S10` (`matchedTurnSlopeLowerForm`, `E11D4MatchedTurnSlope.{identity, lower}`):
       `(198 * 198 + 796 = 40000)`
       `∧ (∀ B C R, 0 < B → B * B ≤ C → 796 ≤ R → 40000 * (B * B) < 64 * (C * R))`.

  ### Strictly Conditional Boundary (Zero Overclaim)
  All downstream E11 open premises (`B4`, `B5`, and cofinality) are explicitly recorded in
  `SpatialMatchingOpenPremises` at the end of this module; no unconditional finite-stage
  two-pattern assembly, counterexample to an accepted word, or `TREE(3)` closure is claimed here.
-/

import ProtocolC.D4AndE11BudgetInequalitiesRW
import ProtocolC.FriedmanBridge

namespace ProtocolC.CompiledE11SpatialMatchingPiecesRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.FriedmanBridge

/-! ## Part 1: Lightweight Budgeted `ringCtx` Sequent Engine (`RCert` & `RCtx`) -/

/-- A `CertRW Γ` paired with a purely algebraic `Nat` upper bound on its `rwLen`. -/
structure RCert (Γ : List NNFForm) where
  cert : CertRW Γ
  bound : Nat
  valid : rwLen cert.1 ≤ bound

/-- Bundled side context tracking `noShadowSeq`, `HasRing`, and a pure `Nat` `seqWidth` bound. -/
structure RCtx (side : List NNFForm) where
  hns : noShadowSeq side
  hring : HasRing side
  sw : Nat
  hsw : seqWidth side ≤ sw

private theorem seqWidth_ringCtx_le : seqWidth ringCtx ≤ 1683 := by decide

private theorem foldl_add_shift_s : ∀ (ws : List Nat) (acc : Nat),
    ws.foldl (· + ·) acc = acc + ws.foldl (· + ·) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_s xs (acc + x), foldl_add_shift_s xs x]
    omega

private theorem seqWidth_cons_le_local (f : NNFForm) (s : List NNFForm) :
    seqWidth (f :: s) ≤ nnfLen f + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_s]
  omega

private theorem substTerm_var_self_s (x : Nat) : ∀ t : Term, substTerm x (.var x) t = t
  | .zero => rfl
  | .var y => by simp only [substTerm]; split <;> rename_i h <;> simp_all
  | .succ t => by simp [substTerm, substTerm_var_self_s x t]
  | .add a b => by simp [substTerm, substTerm_var_self_s x a, substTerm_var_self_s x b]
  | .mul a b => by simp [substTerm, substTerm_var_self_s x a, substTerm_var_self_s x b]

private theorem substNNF_var_self_s (x : Nat) : ∀ φ : NNFForm, substNNF x (.var x) φ = φ
  | .eq a b => by simp [substNNF, substTerm_var_self_s]
  | .neq a b => by simp [substNNF, substTerm_var_self_s]
  | .mem a X => by simp [substNNF, substTerm_var_self_s]
  | .nmem a X => by simp [substNNF, substTerm_var_self_s]
  | .and a b => by simp [substNNF, substNNF_var_self_s x a, substNNF_var_self_s x b]
  | .or a b => by simp [substNNF, substNNF_var_self_s x a, substNNF_var_self_s x b]
  | .all y f => by simp only [substNNF]; split <;> simp [substNNF_var_self_s x f]
  | .ex y f => by simp only [substNNF]; split <;> simp [substNNF_var_self_s x f]
  | .allSet X f => by simp [substNNF, substNNF_var_self_s x f]
  | .exSet X f => by simp [substNNF, substNNF_var_self_s x f]

private theorem freeForTermNNF_var_self_s (x : Nat) : ∀ φ : NNFForm, freeForTermNNF x (.var x) φ = true
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .and a b => by simp [freeForTermNNF, freeForTermNNF_var_self_s x a, freeForTermNNF_var_self_s x b]
  | .or a b => by simp [freeForTermNNF, freeForTermNNF_var_self_s x a, freeForTermNNF_var_self_s x b]
  | .all y f => by
    simp only [freeForTermNNF]; split
    · rfl
    · rename_i hne; simp [termVars, freeForTermNNF_var_self_s x f]
      exact fun heq => hne (by simp [heq])
  | .ex y f => by
    simp only [freeForTermNNF]; split
    · rfl
    · rename_i hne; simp [termVars, freeForTermNNF_var_self_s x f]
      exact fun heq => hne (by simp [heq])
  | .allSet _ f => by simp [freeForTermNNF, freeForTermNNF_var_self_s x f]
  | .exSet _ f => by simp [freeForTermNNF, freeForTermNNF_var_self_s x f]

def ringSideCtx : RCtx ringCtx :=
  ⟨noShadowSeq_ringCtx, fun _ h => h, 1683, seqWidth_ringCtx_le⟩

def RCtx.cons {side : List NNFForm} (ctx : RCtx side) (f : NNFForm)
    (hf : noShadowingNNF [] [] f = true) : RCtx (f :: side) :=
  ⟨noShadowSeq_cons_of hf ctx.hns, fun x hx => List.mem_cons_of_mem f (ctx.hring x hx),
   nnfLen f + ctx.sw + 1,
   Nat.le_trans (seqWidth_cons_le_local f side) (by have := ctx.hsw; omega)⟩

private def rCap {Γ : List NNFForm} (cap : Nat) (p : RCert Γ) (h : p.bound ≤ cap) : RCert Γ :=
  ⟨p.cert, cap, Nat.le_trans p.valid h⟩

private def rCast {Γ Δ : List NNFForm} (h : Γ = Δ) (p : RCert Γ) : RCert Δ :=
  ⟨certCast h p.cert, p.bound, by rw [certCast_rwLen]; exact p.valid⟩

private def rWk {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ) (hΔ : noShadowSeq Δ)
    (p : RCert Γ) : RCert Δ :=
  ⟨certWk hsub hΔ p.cert, p.bound, by rw [certWk_rwLen]; exact p.valid⟩

private def rLiftClosed {φ : NNFForm} {side : List NNFForm} (hφ : noShadowingNNF [] [] φ = true)
    (ctx : RCtx side) (p : CertRW [φ]) (b : Nat) (hb : rwLen p.1 ≤ b) : RCert (φ :: side) :=
  ⟨rLift hφ ctx.hns p, b, by simpa [rLift, certWk_rwLen] using hb⟩

private def rLiftRing {φ : NNFForm} {side : List NNFForm} (hφ : noShadowingNNF [] [] φ = true)
    (ctx : RCtx side) (p : RCert (φ :: ringCtx)) : RCert (φ :: side) :=
  rWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctx.hring f ht))
    (noShadowSeq_cons_of hφ ctx.hns) p

private def rCut {side : List NNFForm} (f : NNFForm) (ctx : RCtx side)
    (p1 : RCert (f :: side)) (p2 : RCert (dualNNF f :: side)) : RCert side :=
  ⟨certCut f ctx.hns p1.cert p2.cert,
   8 + 2 * ctx.sw + nnfLen f + p1.bound + p2.bound,
   by rw [certCut_rwLen]; have := ctx.hsw; have := p1.valid; have := p2.valid; omega⟩

private def rAndIntro {side : List NNFForm} {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ctx : RCtx side) (pa : RCert (a :: side)) (pb : RCert (b :: side)) :
    RCert (.and a b :: side) :=
  ⟨certAndIntro ha hb ctx.hns pa.cert pb.cert,
   10 + 2 * ctx.sw + 2 * nnfLen (.and a b) + pa.bound + pb.bound,
   by rw [certAndIntro_rwLen]
      have h1 := seqWidth_cons_le_local (.and a b) side
      have h2 := ctx.hsw; have h3 := pa.valid; have h4 := pb.valid; omega⟩

private def rOrIntroLeft {side : List NNFForm} (a b : NNFForm)
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ctx : RCtx side) (p : RCert (a :: side)) : RCert (.or a b :: side) :=
  ⟨certOrIntroLeft a b ha hb ctx.hns p.cert,
   8 + 2 * ctx.sw + 2 * nnfLen (.or a b) + p.bound,
   by rw [certOrIntroLeft_rwLen]
      have h1 := seqWidth_cons_le_local (.or a b) side
      have h2 := ctx.hsw; have h3 := p.valid; omega⟩

private def rOrIntroRight {side : List NNFForm} (a b : NNFForm)
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ctx : RCtx side) (p : RCert (b :: side)) : RCert (.or a b :: side) :=
  ⟨certOrIntroRight a b ha hb ctx.hns p.cert,
   8 + 2 * ctx.sw + 2 * nnfLen (.or a b) + p.bound,
   by rw [certOrIntroRight_rwLen]
      have h1 := seqWidth_cons_le_local (.or a b) side
      have h2 := ctx.hsw; have h3 := p.valid; omega⟩

private def rSwap2 {a b : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ctx : RCtx side) (p : RCert (a :: b :: side)) : RCert (b :: a :: side) :=
  rWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
    (noShadowSeq_cons_of hb (noShadowSeq_cons_of ha ctx.hns)) p

private def rPackOr2 {a b : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ctx : RCtx side) (p : RCert (a :: b :: side)) : RCert (.or a b :: side) :=
  have hor : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  let ctxB := ctx.cons b hb
  let p1 := rOrIntroLeft a b ha hb ctxB p
  let ctxOr := ctx.cons (.or a b) hor
  let p2 := rOrIntroRight a b ha hb ctxOr (rSwap2 hor hb ctx p1)
  rWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ht)
    (noShadowSeq_cons_of hor ctx.hns) p2

private theorem groupWidth_two_s (a b : Nat) :
    groupWidth [a, b] = a + b + 3 := by
  simp [groupWidth, List.foldl]; omega

private theorem rwLen_exNum_le_s (side : List NNFForm) (x : Nat) (body : NNFForm) (t : Term)
    (hfree : freeForTermNNF x t body = true)
    (p : RWProof (substNNF x t body :: side)) :
    rwLen (RWProof.exNum side x body t hfree p) ≤
      14 + 2 * seqWidth side + 2 * nnfLen (.ex x body) + termLen t + rwLen p := by
  have hsw := seqWidth_cons_le_local (.ex x body) side
  simp only [rwLen, groupWidth_two_s]
  have hstr : "Exists".length = 6 := rfl
  rw [hstr]; omega

private theorem rwLen_allNum_le_s (side : List NNFForm) (x : Nat) (body : NNFForm) (e : Nat)
    (hfree : freeForTermNNF x (.var e) body = true)
    (heSide : ∀ q ∈ side, e ∉ freeVarsNNF q)
    (heF : e ∉ freeVarsNNF (.all x body))
    (p : RWProof (substNNF x (.var e) body :: side)) :
    rwLen (RWProof.allNum side x body e hfree heSide heF p) ≤
      11 + 2 * seqWidth side + 2 * nnfLen (.all x body) + e + rwLen p := by
  have hsw := seqWidth_cons_le_local (.all x body) side
  simp only [rwLen, groupWidth_two_s]
  have hstr : "All".length = 3 := rfl
  rw [hstr]; omega

private def rExNum {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hfree : freeForTermNNF x t body = true)
    (hns : noShadowingNNF [] [] (.ex x body) = true) (ctx : RCtx side)
    (p : RCert (substNNF x t body :: side)) : RCert (.ex x body :: side) :=
  ⟨mkExNum x body t hfree hns ctx.hns p.cert,
   14 + 2 * ctx.sw + 2 * nnfLen (.ex x body) + termLen t + p.bound,
   by unfold mkExNum; dsimp only
      have h := rwLen_exNum_le_s side x body t hfree p.cert.1
      have := ctx.hsw; have := p.valid; omega⟩

private def rAllNum {side : List NNFForm} (x : Nat) (body : NNFForm) (e : Nat)
    (hfree : freeForTermNNF x (.var e) body = true)
    (heSide : ∀ q ∈ side, e ∉ freeVarsNNF q)
    (heF : e ∉ freeVarsNNF (.all x body))
    (hns : noShadowingNNF [] [] (.all x body) = true) (ctx : RCtx side)
    (p : RCert (substNNF x (.var e) body :: side)) : RCert (.all x body :: side) :=
  ⟨mkAllNum x body e hfree heSide heF hns ctx.hns p.cert,
   11 + 2 * ctx.sw + 2 * nnfLen (.all x body) + e + p.bound,
   by unfold mkAllNum; dsimp only
      have h := rwLen_allNum_le_s side x body e hfree heSide heF p.cert.1
      have := ctx.hsw; have := p.valid; omega⟩

private theorem noShadowingNNF_wrapAllVars_s (us ns : List Nat) (body : NNFForm)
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
    · exact noShadowingNNF_mono (fun w hw => by
          simp only [List.mem_append, List.mem_cons] at hw ⊢
          rcases hw with h1 | rfl | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h2)
        (fun _ h => by cases h) hbody

private def rWrapAllVars :
    ∀ (vs : List Nat) (body : NNFForm),
      vs.Nodup → noShadowingNNF vs [] body = true →
      RCert (body :: ringCtx) → RCert (wrapAllVars vs body :: ringCtx)
  | [], _, _, _, p => p
  | v :: vs, body, hnd, hns, p =>
    have hnd' : v ∉ vs ∧ vs.Nodup := List.nodup_cons.mp hnd
    have hnsTail : noShadowingNNF vs [] body = true :=
      noShadowingNNF_mono (fun x hx => List.mem_cons_of_mem v hx) (fun _ h => by cases h) hns
    have hnsAll : noShadowingNNF [] [] (wrapAllVars (v :: vs) body) = true :=
      noShadowingNNF_wrapAllVars_s (v :: vs) [] body hnd (fun _ _ h => by cases h)
        (by simpa using hns)
    let pTail := rWrapAllVars vs body hnd'.2 hnsTail p
    rAllNum v (wrapAllVars vs body) v (freeForTermNNF_var_self_s v _)
      (fun q hq => ringCtx_freeVars_nil q hq v)
      (by simp [freeVarsNNF]) hnsAll ringSideCtx
      (rCast (by rw [substNNF_var_self_s]) pTail)

private def rEqHyp {side : List NNFForm} (ctx : RCtx side) {s t : Term}
    (hmem : .neq s t ∈ side) : RCert (.eq s t :: side) :=
  ⟨certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | h1
      · exact List.mem_cons_of_mem _ hmem
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact List.mem_cons_self
        · cases h2) (noShadowSeq_cons_of rfl ctx.hns) (certLitTaut (.eq s t) rfl),
   30 + 6 * termLen s + 6 * termLen t,
   by rw [certWk_rwLen]; have h := certLitTaut_rwLen_le (.eq s t) rfl
      simp only [nnfLen] at h; omega⟩

private def rEqRefl {side : List NNFForm} (ctx : RCtx side) (t : Term) : RCert (.eq t t :: side) :=
  rLiftClosed rfl ctx (certEqRefl t) (15 + 3 * termLen t) (by rw [certEqRefl_rwLen]; exact Nat.le_refl _)

private def rEqSymm {side : List NNFForm} (ctx : RCtx side) {s t : Term}
    (p : RCert (.eq s t :: side)) : RCert (.eq t s :: side) :=
  let ctx' := ctx.cons (.eq t s) rfl
  let pW : RCert (.eq s t :: .eq t s :: side) :=
    rWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl ctx'.hns) p
  let pSym : RCert (.neq s t :: .eq t s :: side) :=
    ⟨certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases h2)
      (noShadowSeq_cons_of rfl ctx'.hns) (certEqSymm s t),
     85 + 17 * termLen s + 8 * termLen t,
     by rw [certWk_rwLen]; exact certEqSymm_rwLen_le s t⟩
  rCut (.eq s t) ctx' pW pSym

private def rEqTrans {side : List NNFForm} (ctx : RCtx side) {a b c : Term}
    (p1 : RCert (.eq a b :: side)) (p2 : RCert (.eq b c :: side)) : RCert (.eq a c :: side) :=
  let ctxAC := ctx.cons (.eq a c) rfl
  let ctxBC := ctxAC.cons (.neq b c) rfl
  let pTr : RCert (.neq a b :: .neq b c :: .eq a c :: side) :=
    ⟨certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · cases h3)
      (noShadowSeq_cons_of rfl ctxBC.hns) (certEqTrans a b c),
     33 + 5 * termLen a + 3 * termLen b + 3 * termLen c,
     by rw [certWk_rwLen]; exact certEqTrans_rwLen_le a b c⟩
  let p1W : RCert (.eq a b :: .neq b c :: .eq a c :: side) :=
    rWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl ctxBC.hns) p1
  let pMid : RCert (.neq b c :: .eq a c :: side) := rCut (.eq a b) ctxBC p1W pTr
  let p2W : RCert (.eq b c :: .eq a c :: side) :=
    rWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl ctxAC.hns) p2
  rCut (.eq b c) ctxAC p2W pMid

private def rCongCut {side : List NNFForm} (ctx : RCtx side) {a b l r : Term}
    (p : RCert (.eq a b :: side)) (pCong : CertRW [.neq a b, .eq l r])
    (bC : Nat) (hC : rwLen pCong.1 ≤ bC) : RCert (.eq l r :: side) :=
  let ctxRes := ctx.cons (.eq l r) rfl
  let pW : RCert (.eq a b :: .eq l r :: side) :=
    rWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl ctxRes.hns) p
  let pCW : RCert (.neq a b :: .eq l r :: side) :=
    ⟨certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases h2)
      (noShadowSeq_cons_of rfl ctxRes.hns) pCong,
     bC, by rw [certWk_rwLen]; exact hC⟩
  rCut (.eq a b) ctxRes pW pCW

private def rSuccC {side : List NNFForm} (ctx : RCtx side) {a b : Term}
    (p : RCert (.eq a b :: side)) : RCert (.eq (.succ a) (.succ b) :: side) :=
  rCongCut ctx p (certSuccCong a b) _ (certSuccCong_rwLen_le a b)

private def rAddCL {side : List NNFForm} (ctx : RCtx side) {a b : Term} (c : Term)
    (p : RCert (.eq a b :: side)) : RCert (.eq (.add a c) (.add b c) :: side) :=
  rCongCut ctx p (certAddCongLeft a b c) _ (certAddCongLeft_rwLen_le a b c)

private def rAddCR {side : List NNFForm} (ctx : RCtx side) (a : Term) {b c : Term}
    (p : RCert (.eq b c :: side)) : RCert (.eq (.add a b) (.add a c) :: side) :=
  rCongCut ctx p (certAddCongRight a b c) _ (certAddCongRight_rwLen_le a b c)

private def rAddC {side : List NNFForm} (ctx : RCtx side) {a b c d : Term}
    (p1 : RCert (.eq a b :: side)) (p2 : RCert (.eq c d :: side)) :
    RCert (.eq (.add a c) (.add b d) :: side) :=
  rEqTrans ctx (rAddCL ctx c p1) (rAddCR ctx b p2)

private def rMulCL {side : List NNFForm} (ctx : RCtx side) {a b : Term} (c : Term)
    (p : RCert (.eq a b :: side)) : RCert (.eq (.mul a c) (.mul b c) :: side) :=
  rCongCut ctx p (certMulCongLeft a b c) _ (certMulCongLeft_rwLen_le a b c)

private def rMulCR {side : List NNFForm} (ctx : RCtx side) (a : Term) {b c : Term}
    (p : RCert (.eq b c :: side)) : RCert (.eq (.mul a b) (.mul a c) :: side) :=
  rCongCut ctx p (certMulCongRight a b c) _ (certMulCongRight_rwLen_le a b c)

private def rMulC {side : List NNFForm} (ctx : RCtx side) {a b c d : Term}
    (p1 : RCert (.eq a b :: side)) (p2 : RCert (.eq c d :: side)) :
    RCert (.eq (.mul a c) (.mul b d) :: side) :=
  rEqTrans ctx (rMulCL ctx c p1) (rMulCR ctx b p2)

private def rContraSuccZero {side : List NNFForm} (ctx : RCtx side) {r : Term}
    (p : RCert (.eq (.succ r) .zero :: side)) : RCert side :=
  rCut (.eq (.succ r) .zero) ctx p
    (rLiftClosed rfl ctx (certSuccNonZero r) _ (certSuccNonZero_rwLen_le r))

private theorem substTerm_lt20_s {x : Nat} {s t : Term} (hx : 20 ≤ x) (ht : maxVarTerm t < 20) :
    substTerm x s t = t :=
  substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)

private theorem freeFor_lt20_s {x y : Nat} {s : Term} {φ : NNFForm}
    (hy : 20 ≤ y) (hs : maxVarTerm s < 20) (hf : freeForTermNNF x s φ = true) :
    freeForTermNNF x s (.ex y φ) = true := by
  simp only [freeForTermNNF]
  split
  · rfl
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun hm => by have := termVars_le_maxVarTerm hm; omega, hf⟩

private def rInst1Eq {side : List NNFForm} (ctx : RCtx side) (l r s : Term)
    (hmem : dualNNF (.all 20 (.eq l r)) ∈ side) :
    RCert (.eq (substTerm 20 s l) (substTerm 20 s r) :: side) :=
  let ls := substTerm 20 s l; let rs := substTerm 20 s r
  let ctxEq := ctx.cons (.eq ls rs) rfl
  let pAx : RCert (substNNF 20 s (.neq l r) :: .eq ls rs :: side) :=
    ⟨certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases h2)
      (noShadowSeq_cons_of rfl ctxEq.hns) (certLitTaut (.eq ls rs) rfl),
     30 + 6 * termLen ls + 6 * termLen rs,
     by rw [certWk_rwLen]; have h := certLitTaut_rwLen_le (.eq ls rs) rfl; simp only [nnfLen] at h; omega⟩
  let pEx := rExNum 20 (.neq l r) s rfl rfl ctxEq pAx
  rWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ hmem
    · rcases List.mem_cons.mp h1 with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ht)
    (noShadowSeq_cons_of rfl ctx.hns) pEx

private def rInst2Eq {side : List NNFForm} (ctx : RCtx side) (l r s t : Term)
    (hs : maxVarTerm s < 20) (hmem : dualNNF (.all 20 (.all 21 (.eq l r))) ∈ side) :
    RCert (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r)) :: side) :=
  let ls := substTerm 21 t (substTerm 20 s l); let rs := substTerm 21 t (substTerm 20 s r)
  let ctxEq := ctx.cons (.eq ls rs) rfl
  let pAx : RCert (substNNF 21 t (substNNF 20 s (.neq l r)) :: .eq ls rs :: side) :=
    ⟨certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases h2)
      (noShadowSeq_cons_of rfl ctxEq.hns) (certLitTaut (.eq ls rs) rfl),
     30 + 6 * termLen ls + 6 * termLen rs,
     by rw [certWk_rwLen]; have h := certLitTaut_rwLen_le (.eq ls rs) rfl; simp only [nnfLen] at h; omega⟩
  let pEx1 := rExNum 21 (substNNF 20 s (.neq l r)) t rfl rfl ctxEq pAx
  let pEx0 := rExNum 20 (.ex 21 (.neq l r)) s (freeFor_lt20_s (by omega) hs rfl) rfl ctxEq
    (rCast (by simp [substNNF]) pEx1)
  rWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ hmem
    · rcases List.mem_cons.mp h1 with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ht)
    (noShadowSeq_cons_of rfl ctx.hns) pEx0

private def rInst3Eq {side : List NNFForm} (ctx : RCtx side) (l r s t u : Term)
    (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20)
    (hmem : dualNNF (.all 20 (.all 21 (.all 22 (.eq l r)))) ∈ side) :
    RCert (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
               (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) :: side) :=
  let ls := substTerm 22 u (substTerm 21 t (substTerm 20 s l))
  let rs := substTerm 22 u (substTerm 21 t (substTerm 20 s r))
  let ctxEq := ctx.cons (.eq ls rs) rfl
  let pAx : RCert (substNNF 22 u (substNNF 21 t (substNNF 20 s (.neq l r))) :: .eq ls rs :: side) :=
    ⟨certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases h2)
      (noShadowSeq_cons_of rfl ctxEq.hns) (certLitTaut (.eq ls rs) rfl),
     30 + 6 * termLen ls + 6 * termLen rs,
     by rw [certWk_rwLen]; have h := certLitTaut_rwLen_le (.eq ls rs) rfl; simp only [nnfLen] at h; omega⟩
  let pEx2 := rExNum 22 (substNNF 21 t (substNNF 20 s (.neq l r))) u rfl rfl ctxEq pAx
  let pEx1 := rExNum 21 (.ex 22 (substNNF 20 s (.neq l r))) t
    (freeFor_lt20_s (by omega) ht rfl) rfl ctxEq (rCast (by simp [substNNF]) pEx2)
  let pEx0 := rExNum 20 (.ex 21 (.ex 22 (.neq l r))) s
    (freeFor_lt20_s (by omega) hs (freeFor_lt20_s (by omega) hs rfl)) rfl ctxEq
    (rCast (by simp [substNNF]) pEx1)
  rWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ hmem
    · rcases List.mem_cons.mp h1 with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ htail)
    (noShadowSeq_cons_of rfl ctx.hns) pEx0

private def rAddComm {side : List NNFForm} (ctx : RCtx side) (s t : Term) (hs : maxVarTerm s < 20) :
    RCert (.eq (.add s t) (.add t s) :: side) :=
  rCast (by simp [substTerm, substTerm_lt20_s (x := 21) (by decide) hs])
    (rInst2Eq ctx (.add (.var 20) (.var 21)) (.add (.var 21) (.var 20)) s t hs
      (ctx.hring _ (by simp [ringCtx, ringLaws, addComm20Form])))

private def rAddAssoc {side : List NNFForm} (ctx : RCtx side) (s t u : Term)
    (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) :
    RCert (.eq (.add (.add s t) u) (.add s (.add t u)) :: side) :=
  rCast (by simp [substTerm, substTerm_lt20_s (x := 21) (by decide) hs,
      substTerm_lt20_s (x := 22) (by decide) hs, substTerm_lt20_s (x := 22) (by decide) ht])
    (rInst3Eq ctx (.add (.add (.var 20) (.var 21)) (.var 22))
      (.add (.var 20) (.add (.var 21) (.var 22))) s t u hs ht
      (ctx.hring _ (by simp [ringCtx, ringLaws, addAssoc20Form])))

private def rMulComm {side : List NNFForm} (ctx : RCtx side) (s t : Term) (hs : maxVarTerm s < 20) :
    RCert (.eq (.mul s t) (.mul t s) :: side) :=
  rCast (by simp [substTerm, substTerm_lt20_s (x := 21) (by decide) hs])
    (rInst2Eq ctx (.mul (.var 20) (.var 21)) (.mul (.var 21) (.var 20)) s t hs
      (ctx.hring _ (by simp [ringCtx, ringLaws, mulComm20Form])))

private def rMulAssoc {side : List NNFForm} (ctx : RCtx side) (s t u : Term)
    (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) :
    RCert (.eq (.mul (.mul s t) u) (.mul s (.mul t u)) :: side) :=
  rCast (by simp [substTerm, substTerm_lt20_s (x := 21) (by decide) hs,
      substTerm_lt20_s (x := 22) (by decide) hs, substTerm_lt20_s (x := 22) (by decide) ht])
    (rInst3Eq ctx (.mul (.mul (.var 20) (.var 21)) (.var 22))
      (.mul (.var 20) (.mul (.var 21) (.var 22))) s t u hs ht
      (ctx.hring _ (by simp [ringCtx, ringLaws, mulAssoc20Form])))

private def rMulLDist {side : List NNFForm} (ctx : RCtx side) (s t u : Term)
    (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) :
    RCert (.eq (.mul s (.add t u)) (.add (.mul s t) (.mul s u)) :: side) :=
  rCast (by simp [substTerm, substTerm_lt20_s (x := 21) (by decide) hs,
      substTerm_lt20_s (x := 22) (by decide) hs, substTerm_lt20_s (x := 22) (by decide) ht])
    (rInst3Eq ctx (.mul (.var 20) (.add (.var 21) (.var 22)))
      (.add (.mul (.var 20) (.var 21)) (.mul (.var 20) (.var 22))) s t u hs ht
      (ctx.hring _ (by simp [ringCtx, ringLaws, mulLDist20Form])))

private def rMulRDist {side : List NNFForm} (ctx : RCtx side) (s t u : Term)
    (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) (hu : maxVarTerm u < 20) :
    RCert (.eq (.mul (.add s t) u) (.add (.mul s u) (.mul t u)) :: side) :=
  have hst : maxVarTerm (.add s t) < 20 := by simp [maxVarTerm]; omega
  rEqTrans ctx (rMulComm ctx (.add s t) u hst)
    (rEqTrans ctx (rMulLDist ctx u s t hu hs)
      (rAddC ctx (rMulComm ctx u s hu) (rMulComm ctx u t hu)))

private def rAddSuccL {side : List NNFForm} (ctx : RCtx side) (s t : Term) (hs : maxVarTerm s < 20) :
    RCert (.eq (.add (.succ s) t) (.succ (.add s t)) :: side) :=
  rCast (by simp [substTerm, substTerm_lt20_s (x := 21) (by decide) hs])
    (rInst2Eq ctx (.add (.succ (.var 20)) (.var 21)) (.succ (.add (.var 20) (.var 21))) s t hs
      (ctx.hring _ (by simp [ringCtx, ringLaws, addSuccL20Form])))

private def rAddSuccR {side : List NNFForm} (ctx : RCtx side) (s t : Term) :
    RCert (.eq (.add s (.succ t)) (.succ (.add s t)) :: side) :=
  rLiftClosed rfl ctx (certAddSuccS s t) _ (certAddSuccS_rwLen_le s t)

private def rAddZeroL {side : List NNFForm} (ctx : RCtx side) (t : Term) :
    RCert (.eq (.add .zero t) t :: side) :=
  rCast (by simp [substTerm])
    (rInst1Eq ctx (.add .zero (.var 20)) (.var 20) t
      (ctx.hring _ (by simp [ringCtx, ringLaws, addZeroL20Form])))

private def rAddZeroR {side : List NNFForm} (ctx : RCtx side) (t : Term) :
    RCert (.eq (.add t .zero) t :: side) :=
  rLiftClosed rfl ctx (certAddZero t) _ (certAddZero_rwLen_le t)

private def rMulSuccL {side : List NNFForm} (ctx : RCtx side) (s t : Term) (hs : maxVarTerm s < 20) :
    RCert (.eq (.mul (.succ s) t) (.add (.mul s t) t) :: side) :=
  rCast (by simp [substTerm, substTerm_lt20_s (x := 21) (by decide) hs])
    (rInst2Eq ctx (.mul (.succ (.var 20)) (.var 21)) (.add (.mul (.var 20) (.var 21)) (.var 21)) s t hs
      (ctx.hring _ (by simp [ringCtx, ringLaws, mulSuccL20Form])))

private def rMulSuccR {side : List NNFForm} (ctx : RCtx side) (s t : Term) :
    RCert (.eq (.mul s (.succ t)) (.add (.mul s t) s) :: side) :=
  rLiftClosed rfl ctx (certMulSuccS s t) _ (certMulSuccS_rwLen_le s t)

private def rMulZeroL {side : List NNFForm} (ctx : RCtx side) (t : Term) :
    RCert (.eq (.mul .zero t) .zero :: side) :=
  rCast (by simp [substTerm])
    (rInst1Eq ctx (.mul .zero (.var 20)) .zero t
      (ctx.hring _ (by simp [ringCtx, ringLaws, mulZeroL20Form])))

private def rMulZeroR {side : List NNFForm} (ctx : RCtx side) (t : Term) :
    RCert (.eq (.mul t .zero) .zero :: side) :=
  rLiftClosed rfl ctx (certMulZero t) _ (certMulZero_rwLen_le t)

private def rMulOneL {side : List NNFForm} (ctx : RCtx side) (t : Term) :
    RCert (.eq (.mul (.succ .zero) t) t :: side) :=
  rCast (by simp [substTerm])
    (rInst1Eq ctx (.mul (.succ .zero) (.var 20)) (.var 20) t
      (ctx.hring _ (by simp [ringCtx, ringLaws, mulOneL20Form])))

private def rMulOneR {side : List NNFForm} (ctx : RCtx side) (t : Term) (ht : maxVarTerm t < 20) :
    RCert (.eq (.mul t (.succ .zero)) t :: side) :=
  rEqTrans ctx (rMulComm ctx t (.succ .zero) ht) (rMulOneL ctx t)

private def rMulLeftComm {side : List NNFForm} (ctx : RCtx side) (a b c : Term)
    (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) :
    RCert (.eq (.mul a (.mul b c)) (.mul b (.mul a c)) :: side) :=
  rEqTrans ctx (rEqSymm ctx (rMulAssoc ctx a b c ha hb))
    (rEqTrans ctx (rMulCL ctx c (rMulComm ctx a b ha))
      (rMulAssoc ctx b a c hb ha))

private def rAddLeftComm {side : List NNFForm} (ctx : RCtx side) (a b c : Term)
    (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) :
    RCert (.eq (.add a (.add b c)) (.add b (.add a c)) :: side) :=
  rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx a b c ha hb))
    (rEqTrans ctx (rAddCL ctx c (rAddComm ctx a b ha))
      (rAddAssoc ctx b a c hb ha))

private def rAddFourMid {side : List NNFForm} (ctx : RCtx side) (a b c d : Term)
    (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20) :
    RCert (.eq (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d)) :: side) :=
  rEqTrans ctx (rAddAssoc ctx a b (.add c d) ha hb)
    (rEqTrans ctx (rAddCR ctx a (rAddLeftComm ctx b c d hb hc))
      (rEqSymm ctx (rAddAssoc ctx a c (.add b d) ha hc)))

private def rAddCancelL {side : List NNFForm} (ctx : RCtx side) {a b c : Term}
    (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (p : RCert (.eq (.add c a) (.add c b) :: side)) : RCert (.eq a b :: side) :=
  let ctxRes := ctx.cons (.eq a b) rfl
  let body : NNFForm := .and (.eq (.add (.var 22) (.var 20)) (.add (.var 22) (.var 21)))
                             (.neq (.var 20) (.var 21))
  let pLeft : RCert (.eq (.add c a) (.add c b) :: .eq a b :: side) :=
    rWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl ctxRes.hns) p
  let pRight : RCert (.neq a b :: .eq a b :: side) :=
    ⟨certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases h2)
      (noShadowSeq_cons_of rfl ctxRes.hns) (certLitTaut (.eq a b) rfl),
     30 + 6 * termLen a + 6 * termLen b,
     by rw [certWk_rwLen]; have h := certLitTaut_rwLen_le (.eq a b) rfl; simp only [nnfLen] at h; omega⟩
  let pAnd := rAndIntro rfl rfl ctxRes pLeft pRight
  have hsub22 : substNNF 22 c (substNNF 21 b (substNNF 20 a body)) =
      .and (.eq (.add c a) (.add c b)) (.neq a b) := by
    simp [body, substNNF, substTerm, substTerm_lt20_s (x := 21) (by decide) ha,
      substTerm_lt20_s (x := 22) (by decide) ha, substTerm_lt20_s (x := 22) (by decide) hb]
  let pEx2 := rExNum 22 (substNNF 21 b (substNNF 20 a body)) c rfl rfl ctxRes
    (rCast (congrArg (· :: _) hsub22.symm) pAnd)
  let pEx1 := rExNum 21 (.ex 22 (substNNF 20 a body)) b
    (freeFor_lt20_s (by omega) hb rfl) rfl ctxRes (rCast (by simp [substNNF]) pEx2)
  let pEx0 := rExNum 20 (.ex 21 (.ex 22 body)) a
    (freeFor_lt20_s (by omega) ha (freeFor_lt20_s (by omega) ha rfl)) rfl ctxRes
    (rCast (by simp [substNNF]) pEx1)
  have hmem : dualNNF addCancelL20Form ∈ side :=
    ctx.hring _ (by simp [ringCtx, ringLaws, addCancelL20Form])
  rWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ hmem
    · rcases List.mem_cons.mp h1 with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ht)
    (noShadowSeq_cons_of rfl ctx.hns) pEx0

/-- Derive contradiction `RCert side` from `a < b` and `b ≤ a` (`a + S(w1) = b`, `b + w2 = a`). -/
private def rContraLtLe {side : List NNFForm} (ctx : RCtx side) {a b w1 w2 : Term}
    (ha : maxVarTerm a < 20) (hw1 : maxVarTerm w1 < 20) (hw2 : maxVarTerm w2 < 20)
    (hLt : RCert (.eq (.add a (.succ w1)) b :: side))
    (hLe : RCert (.eq (.add b w2) a :: side)) : RCert side :=
  have hsw1 : maxVarTerm (.succ w1) < 20 := by simp [maxVarTerm]; omega
  let hEq : RCert (.eq (.add a (.succ (.add w1 w2))) (.add a .zero) :: side) :=
    rEqTrans ctx (rAddCR ctx a (rEqSymm ctx (rAddSuccL ctx w1 w2 hw1)))
      (rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx a (.succ w1) w2 ha hsw1))
        (rEqTrans ctx (rAddCL ctx w2 hLt)
          (rEqTrans ctx hLe (rEqSymm ctx (rAddZeroR ctx a)))))
  rContraSuccZero ctx (rAddCancelL ctx (by simp [maxVarTerm]; omega) (by decide) hEq)

private def rIntroLe15 {side : List NNFForm} (ctx : RCtx side) {a b : Term} (w : Term)
    (ha : maxVarTerm a < 15) (hb : maxVarTerm b < 15)
    (p : RCert (.eq (.add a w) b :: side)) : RCert (leFormW 15 a b :: side) :=
  have ha15 : substTerm 15 w a = a := substTerm_of_not_mem (fun h => by have := termVars_le_maxVarTerm h; omega)
  have hb15 : substTerm 15 w b = b := substTerm_of_not_mem (fun h => by have := termVars_le_maxVarTerm h; omega)
  rExNum 15 (.eq (.add a (.var 15)) b) w rfl rfl ctx
    (rCast (by simp [substNNF, substTerm, ha15, hb15]) p)

private def rIntroLt15 {side : List NNFForm} (ctx : RCtx side) {a b : Term} (w : Term)
    (ha : maxVarTerm a < 15) (hb : maxVarTerm b < 15)
    (p : RCert (.eq (.add a (.succ w)) b :: side)) : RCert (ltFormW 15 a b :: side) :=
  have ha15 : substTerm 15 w a = a := substTerm_of_not_mem (fun h => by have := termVars_le_maxVarTerm h; omega)
  have hb15 : substTerm 15 w b = b := substTerm_of_not_mem (fun h => by have := termVars_le_maxVarTerm h; omega)
  rExNum 15 (.eq (.add a (.succ (.var 15))) b) w rfl rfl ctx
    (rCast (by simp [substNNF, substTerm, ha15, hb15]) p)

private def rIntroNotLe {side : List NNFForm} (ctx : RCtx side) (w : Nat) (a b : Term)
    (hwSide : ∀ q ∈ side, w ∉ freeVarsNNF q)
    (ha : maxVarTerm a < w) (hb : maxVarTerm b < w)
    (p : RCert (.neq (.add a (.var w)) b :: side)) : RCert (notLeFormW w a b :: side) :=
  have haw : substTerm w (.var w) a = a := substTerm_of_not_mem (fun h => by have := termVars_le_maxVarTerm h; omega)
  have hbw : substTerm w (.var w) b = b := substTerm_of_not_mem (fun h => by have := termVars_le_maxVarTerm h; omega)
  rAllNum w (.neq (.add a (.var w)) b) w (freeForTermNNF_var_self_s w _) hwSide
    (by simp [freeVarsNNF]) rfl ctx
    (rCast (by simp [substNNF, substTerm, haw, hbw]) p)

private def rIntroNotLt {side : List NNFForm} (ctx : RCtx side) (w : Nat) (a b : Term)
    (hwSide : ∀ q ∈ side, w ∉ freeVarsNNF q)
    (ha : maxVarTerm a < w) (hb : maxVarTerm b < w)
    (p : RCert (.neq (.add a (.succ (.var w))) b :: side)) : RCert (notLtFormW w a b :: side) :=
  have haw : substTerm w (.var w) a = a := substTerm_of_not_mem (fun h => by have := termVars_le_maxVarTerm h; omega)
  have hbw : substTerm w (.var w) b = b := substTerm_of_not_mem (fun h => by have := termVars_le_maxVarTerm h; omega)
  rAllNum w (.neq (.add a (.succ (.var w))) b) w (freeForTermNNF_var_self_s w _) hwSide
    (by simp [freeVarsNNF]) rfl ctx
    (rCast (by simp [substNNF, substTerm, haw, hbw]) p)

/-- Budgeted `a ≤ b ∧ c ≤ d → a * c ≤ b * d` witness equality (`(a*c) + (a*w2 + w1*d) = b*d`). -/
private def rMulLeEq {side : List NNFForm} (ctx : RCtx side) {a b c d w1 w2 : Term}
    (ha : maxVarTerm a < 20) (hc : maxVarTerm c < 20) (hd : maxVarTerm d < 20)
    (hw1 : maxVarTerm w1 < 20) (hw2 : maxVarTerm w2 < 20)
    (h1 : RCert (.eq (.add a w1) b :: side)) (h2 : RCert (.eq (.add c w2) d :: side)) :
    RCert (.eq (.add (.mul a c) (.add (.mul a w2) (.mul w1 d))) (.mul b d) :: side) :=
  rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx (.mul a c) (.mul a w2) (.mul w1 d)
      (by simp [maxVarTerm]; omega) (by simp [maxVarTerm]; omega)))
    (rEqTrans ctx (rAddCL ctx (.mul w1 d) (rEqTrans ctx (rEqSymm ctx (rMulLDist ctx a c w2 ha hc))
        (rMulCR ctx a h2)))
      (rEqTrans ctx (rEqSymm ctx (rMulRDist ctx a w1 d ha hw1 hd)) (rMulCL ctx d h1)))

/-- Compact binary numeral engine over `RCtx` (for small ground equalities `≤ 16` bits). -/
private def rBinSuccStep {side : List NNFForm} (ctx : RCtx side) (n : Nat)
    (pRec : RCert (.eq (.succ (binTerm ((n + 2) / 2))) (binTerm ((n + 2) / 2 + 1)) :: side)) :
    RCert (.eq (.succ (binTerm (n + 2))) (binTerm (n + 3)) :: side) :=
  if hev : (n + 2) % 2 = 0 then
    have hne : ((n + 3) % 2 == 0) = false := beq_false_of_ne (by omega)
    have hdiv : (n + 3) / 2 = (n + 2) / 2 := by omega
    rCast (by
      congr 1; rw [binTerm_step n, binTerm_step (n + 1)]
      simp only [hev, beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true, hdiv])
      (rEqRefl ctx (.succ (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2)))))
  else
    have hne : ((n + 2) % 2 == 0) = false := beq_false_of_ne hev
    have hev' : (n + 3) % 2 = 0 := by omega
    have hdiv' : (n + 3) / 2 = (n + 2) / 2 + 1 := by omega
    let q := (n + 2) / 2; let t2 : Term := .succ (.succ .zero)
    let p1 := rEqTrans ctx (rMulSuccR ctx t2 (binTerm q))
      (rEqTrans ctx (rAddSuccR ctx (.mul t2 (binTerm q)) (.succ .zero))
        (rSuccC ctx (rEqTrans ctx (rAddSuccR ctx (.mul t2 (binTerm q)) .zero)
          (rSuccC ctx (rAddZeroR ctx (.mul t2 (binTerm q)))))))
    let p2 := rEqTrans ctx (rEqSymm ctx p1) (rMulCR ctx t2 pRec)
    rCast (by
      congr 1
      have hL : binTerm (n + 2) = .succ (.mul t2 (binTerm q)) := by rw [binTerm_step n, hne]; rfl
      have hR : binTerm (n + 3) = .mul t2 (binTerm (q + 1)) := by
        rw [binTerm_step (n + 1), beq_iff_eq.mpr hev', hdiv']; rfl
      rw [hL, hR]) p2

private def rBinSuccAux {side : List NNFForm} (ctx : RCtx side) :
    (fuel n : Nat) → n < fuel → RCert (.eq (.succ (binTerm n)) (binTerm (n + 1)) :: side)
  | 0, _, hfuel => False.elim (by omega)
  | _ + 1, 0, _ => rEqRefl ctx (.succ .zero)
  | _ + 1, 1, _ => rCast (by rfl) (rEqSymm ctx (rMulOneR ctx (.succ (.succ .zero)) (by decide)))
  | fuel + 1, n + 2, hfuel => rBinSuccStep ctx n (rBinSuccAux ctx fuel ((n + 2) / 2) (by omega))

private def rBinSucc {side : List NNFForm} (ctx : RCtx side) (n : Nat) :
    RCert (.eq (.succ (binTerm n)) (binTerm (n + 1)) :: side) :=
  rBinSuccAux ctx (n + 1) n (Nat.lt_succ_self n)

private def rBinAddStep {side : List NNFForm} (ctx : RCtx side) (a b : Nat)
    (pRec : RCert (.eq (.add (binTerm ((a + 2) / 2)) (binTerm ((b + 2) / 2)))
                       (binTerm ((a + 2) / 2 + (b + 2) / 2)) :: side)) :
    RCert (.eq (.add (binTerm (a + 2)) (binTerm (b + 2))) (binTerm ((a + 2) + (b + 2))) :: side) :=
  let qa := (a + 2) / 2; let qb := (b + 2) / 2; let t2 : Term := .succ (.succ .zero)
  have h2 : maxVarTerm t2 < 20 := by decide
  have hqa : maxVarTerm (binTerm qa) < 20 := by rw [maxVarTerm_binTerm]; omega
  let pEven := rEqTrans ctx (rEqSymm ctx (rMulLDist ctx t2 (binTerm qa) (binTerm qb) h2 hqa))
    (rMulCR ctx t2 pRec)
  if ha : (a + 2) % 2 = 0 then
    if hb : (b + 2) % 2 = 0 then
      have hab : ((a + 2) + (b + 2)) % 2 = 0 := by omega
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb := by omega
      rCast (by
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
      let p := rEqTrans ctx (rAddSuccR ctx (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb))) (rSuccC ctx pEven)
      rCast (by
        congr 1
        have hA : binTerm (a + 2) = .mul t2 (binTerm qa) := by rw [binTerm_step a, beq_iff_eq.mpr ha]; rfl
        have hB : binTerm (b + 2) = .succ (.mul t2 (binTerm qb)) := by rw [binTerm_step b, hbn]; rfl
        have hS : binTerm ((a + 2) + (b + 2)) = .succ (.mul t2 (binTerm (qa + qb))) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step, ← hk, hab, hdiv]; rfl
        rw [hA, hB, hS]) p
  else
    have han : ((a + 2) % 2 == 0) = false := beq_false_of_ne ha
    have h2qa : maxVarTerm (.mul t2 (binTerm qa)) < 20 := by simp [maxVarTerm, t2, maxVarTerm_binTerm]
    if hb : (b + 2) % 2 = 0 then
      have hab : (((a + 2) + (b + 2)) % 2 == 0) = false := beq_false_of_ne (by omega)
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb := by omega
      let p := rEqTrans ctx (rAddSuccL ctx (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb)) h2qa) (rSuccC ctx pEven)
      rCast (by
        congr 1
        have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm qa)) := by rw [binTerm_step a, han]; rfl
        have hB : binTerm (b + 2) = .mul t2 (binTerm qb) := by rw [binTerm_step b, beq_iff_eq.mpr hb]; rfl
        have hS : binTerm ((a + 2) + (b + 2)) = .succ (.mul t2 (binTerm (qa + qb))) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step, ← hk, hab, hdiv]; rfl
        rw [hA, hB, hS]) p
    else
      have hbn : ((b + 2) % 2 == 0) = false := beq_false_of_ne hb
      have hab : ((a + 2) + (b + 2)) % 2 = 0 := by omega
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb + 1 := by omega
      let p1 := rEqTrans ctx (rAddSuccR ctx (.succ (.mul t2 (binTerm qa))) (.mul t2 (binTerm qb)))
        (rSuccC ctx (rEqTrans ctx (rAddSuccL ctx (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb)) h2qa)
          (rSuccC ctx pEven)))
      let p2 := rEqTrans ctx (rMulSuccR ctx t2 (binTerm (qa + qb)))
        (rEqTrans ctx (rAddSuccR ctx (.mul t2 (binTerm (qa + qb))) (.succ .zero))
          (rSuccC ctx (rEqTrans ctx (rAddSuccR ctx (.mul t2 (binTerm (qa + qb))) .zero)
            (rSuccC ctx (rAddZeroR ctx (.mul t2 (binTerm (qa + qb))))))))
      let p := rEqTrans ctx p1 (rEqTrans ctx (rEqSymm ctx p2) (rMulCR ctx t2 (rBinSucc ctx (qa + qb))))
      rCast (by
        congr 1
        have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm qa)) := by rw [binTerm_step a, han]; rfl
        have hB : binTerm (b + 2) = .succ (.mul t2 (binTerm qb)) := by rw [binTerm_step b, hbn]; rfl
        have hS : binTerm ((a + 2) + (b + 2)) = .mul t2 (binTerm (qa + qb + 1)) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step, ← hk, beq_iff_eq.mpr hab, hdiv]; rfl
        rw [hA, hB, hS]) p

private def rBinAddAux {side : List NNFForm} (ctx : RCtx side) :
    (fuel a b : Nat) → a + b < fuel → RCert (.eq (.add (binTerm a) (binTerm b)) (binTerm (a + b)) :: side)
  | 0, _, _, hfuel => False.elim (by omega)
  | _ + 1, 0, b, _ => rCast (by rw [Nat.zero_add]; rfl) (rAddZeroL ctx (binTerm b))
  | _ + 1, a + 1, 0, _ => rCast (by rw [Nat.add_zero]; rfl) (rAddZeroR ctx (binTerm (a + 1)))
  | _ + 1, 1, b + 1, _ =>
    let p := rEqTrans ctx (rAddSuccL ctx .zero (binTerm (b + 1)) (by decide))
      (rEqTrans ctx (rSuccC ctx (rAddZeroL ctx (binTerm (b + 1)))) (rBinSucc ctx (b + 1)))
    rCast (by rw [Nat.add_comm 1 (b + 1)]; rfl) p
  | _ + 1, a + 2, 1, _ =>
    let p := rEqTrans ctx (rAddSuccR ctx (binTerm (a + 2)) .zero)
      (rEqTrans ctx (rSuccC ctx (rAddZeroR ctx (binTerm (a + 2)))) (rBinSucc ctx (a + 2)))
    rCast (by rfl) p
  | fuel + 1, a + 2, b + 2, hfuel =>
    rBinAddStep ctx a b (rBinAddAux ctx fuel ((a + 2) / 2) ((b + 2) / 2) (by omega))

private def rBinAdd {side : List NNFForm} (ctx : RCtx side) (a b : Nat) :
    RCert (.eq (.add (binTerm a) (binTerm b)) (binTerm (a + b)) :: side) :=
  rBinAddAux ctx (a + b + 1) a b (Nat.lt_succ_self (a + b))

private def rBinMulStep {side : List NNFForm} (ctx : RCtx side) (a b : Nat) (hb0 : b ≠ 0)
    (pRec : RCert (.eq (.mul (binTerm ((a + 2) / 2)) (binTerm b)) (binTerm (((a + 2) / 2) * b)) :: side)) :
    RCert (.eq (.mul (binTerm (a + 2)) (binTerm b)) (binTerm ((a + 2) * b)) :: side) :=
  let q := (a + 2) / 2; let t2 : Term := .succ (.succ .zero)
  have h2 : maxVarTerm t2 < 20 := by decide
  have hq : maxVarTerm (binTerm q) < 20 := by rw [maxVarTerm_binTerm]; omega
  have hqb_pos : 1 ≤ q * b := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hb0)
  let pEvenProd : RCert (.eq (.mul (.mul t2 (binTerm q)) (binTerm b)) (binTerm (2 * (q * b))) :: side) :=
    let p1 := rEqTrans ctx (rMulAssoc ctx t2 (binTerm q) (binTerm b) h2 hq) (rMulCR ctx t2 pRec)
    rCast (by
      congr 1
      have hk : 2 * (q * b) = (2 * (q * b) - 2) + 2 := by omega
      have hev : (2 * (q * b)) % 2 = 0 := by omega
      have hdiv : (2 * (q * b)) / 2 = q * b := by omega
      rw [hk, binTerm_step, ← hk, beq_iff_eq.mpr hev, hdiv]; rfl) p1
  if ha : (a + 2) % 2 = 0 then
    have hmul : (a + 2) * b = 2 * (q * b) := by
      have h2q : a + 2 = 2 * q := by omega
      rw [h2q, Nat.mul_assoc]
    rCast (by
      congr 1
      have hA : binTerm (a + 2) = .mul t2 (binTerm q) := by rw [binTerm_step]; simp [ha, q, t2]
      rw [hA, hmul]) pEvenProd
  else
    have han : ((a + 2) % 2 == 0) = false := beq_false_of_ne ha
    have hmul : (a + 2) * b = 2 * (q * b) + b := by
      have : a + 2 = 2 * q + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have h2q : maxVarTerm (.mul t2 (binTerm q)) < 20 := by simp [maxVarTerm, t2, maxVarTerm_binTerm]
    let p := rEqTrans ctx (rMulSuccL ctx (.mul t2 (binTerm q)) (binTerm b) h2q)
      (rEqTrans ctx (rAddCL ctx (binTerm b) pEvenProd) (rBinAdd ctx (2 * (q * b)) b))
    rCast (by
      congr 1
      have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm q)) := by rw [binTerm_step a, han]; rfl
      rw [hA, hmul]) p

private def rBinMulAux {side : List NNFForm} (ctx : RCtx side) :
    (fuel a b : Nat) → a < fuel → RCert (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side)
  | 0, _, _, hfuel => False.elim (by omega)
  | _ + 1, 0, b, _ => rCast (by rw [Nat.zero_mul]; rfl) (rMulZeroL ctx (binTerm b))
  | _ + 1, 1, b, _ => rCast (by rw [Nat.one_mul]; rfl) (rMulOneL ctx (binTerm b))
  | fuel + 1, a + 2, b, hfuel =>
    if hb0 : b = 0 then
      rCast (by subst hb0; rw [Nat.mul_zero]; rfl) (rMulZeroR ctx (binTerm (a + 2)))
    else
      rBinMulStep ctx a b hb0 (rBinMulAux ctx fuel ((a + 2) / 2) b (by omega))

private def rBinMul {side : List NNFForm} (ctx : RCtx side) (a b : Nat) :
    RCert (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side) :=
  rBinMulAux ctx (a + 1) a b (Nat.lt_succ_self a)

private def rTwoMulEqAdd {side : List NNFForm} (ctx : RCtx side) (t : Term) :
    RCert (.eq (.mul (binTerm 2) t) (.add t t) :: side) :=
  rEqTrans ctx (rMulCL ctx t (rMulOneR ctx (.succ (.succ .zero)) (by decide)))
    (rEqTrans ctx (rMulSuccL ctx (.succ .zero) t (by decide))
      (rAddCL ctx t (rMulOneL ctx t)))

-- Pre-capped ground numeral equalities over `ringSideCtx` (all ≤ 16 bits, tight exact caps!)
private def rEq_5_7 := rCap 322000 (rBinMul ringSideCtx 5 7) (by decide)
private def rEq_7_5_raw : RCert (.eq (.mul (binTerm 7) (binTerm 5)) (binTerm 35) :: ringCtx) :=
  rEqTrans ringSideCtx (rMulComm ringSideCtx (binTerm 7) (binTerm 5) (by decide)) rEq_5_7
private def rEq_7_5 := rCap 365000 rEq_7_5_raw (by decide)
private def rEq_5_35 := rCap 336000 (rBinMul ringSideCtx 5 35) (by decide)
private def rEq_35_5_raw : RCert (.eq (.mul (binTerm 35) (binTerm 5)) (binTerm 175) :: ringCtx) :=
  rEqTrans ringSideCtx (rMulComm ringSideCtx (binTerm 35) (binTerm 5) (by decide)) rEq_5_35
private def rEq_35_5 := rCap 380000 rEq_35_5_raw (by decide)
private def rEq_7_5_5_raw : RCert (.eq (.mul (.mul (binTerm 7) (binTerm 5)) (binTerm 5)) (binTerm 175) :: ringCtx) :=
  rEqTrans ringSideCtx (rMulCL ringSideCtx (binTerm 5) rEq_7_5) rEq_35_5
private def rEq_7_5_5 := rCap 780000 rEq_7_5_5_raw (by decide)
private def rEq_S3 := rCap 74000 (rBinSucc ringSideCtx 3) (by decide)
private def rEq_50_50_raw : RCert (.eq (.add (binTerm 50) (binTerm 50)) (binTerm 100) :: ringCtx) :=
  rEqTrans ringSideCtx (rEqSymm ringSideCtx (rTwoMulEqAdd ringSideCtx (binTerm 50))) (rBinMul ringSideCtx 2 50)
private def rEq_50_50 := rCap 96000 rEq_50_50_raw (by decide)
private def rEq_8649_100 := rCap 532000 (rBinAdd ringSideCtx 8649 100) (by decide)
private def rEq_S1051 := rCap 166000 (rBinSucc ringSideCtx 1051) (by decide)
private def rEq_8749_1052 := rCap 890000 (rBinAdd ringSideCtx 8749 1052) (by decide)
private def rEq_8_4 := rCap 74000 (rBinMul ringSideCtx 8 4) (by decide)
private def rEq_4_2 := rCap 50000 (rBinMul ringSideCtx 4 2) (by decide)
private def rEq_8_24 := rCap 186000 (rBinAdd ringSideCtx 8 24) (by decide)
private def rEq_2_8192 := rCap 32000 (rBinMul ringSideCtx 2 8192) (by decide)
private def rEq_1_3 := rCap 103000 (rBinAdd ringSideCtx 1 3) (by decide)
private def rEq_S2 := rCap 100 (rBinSucc ringSideCtx 2) (by decide)
private def rEq_4_28 := rCap 215000 (rBinAdd ringSideCtx 4 28) (by decide)
private def rEq_8_9 := rCap 76000 (rBinMul ringSideCtx 8 9) (by decide)
private def rEq_1_1 := rCap 51000 (rBinAdd ringSideCtx 1 1) (by decide)
private def rEq_2_2 := rCap 27000 (rBinMul ringSideCtx 2 2) (by decide)
private def rEq_2_2_add := rCap 77000 (rBinAdd ringSideCtx 2 2) (by decide)
private def rEq_1_2 := rCap 30000 (rBinAdd ringSideCtx 1 2) (by decide)
private def rEq_3_3 := rCap 172000 (rBinAdd ringSideCtx 3 3) (by decide)
private def rEq_198_2 := rCap 196000 (rBinAdd ringSideCtx 198 2) (by decide)
private def rEq_4_198 := rCap 55000 (rBinMul ringSideCtx 4 198) (by decide)
private def rEq_792_4 := rCap 93000 (rBinAdd ringSideCtx 792 4) (by decide)
private def rEq_8_25 := rCap 77000 (rBinMul ringSideCtx 8 25) (by decide)
private def rEq_8_8 := rCap 75000 (rBinMul ringSideCtx 8 8) (by decide)
private def rEq_25_25 := rCap 784000 (rBinMul ringSideCtx 25 25) (by decide)
private def rEq_64_796 := rCap 163000 (rBinMul ringSideCtx 64 796) (by decide)
private def rEq_64_625 := rCap 163000 (rBinMul ringSideCtx 64 625) (by decide)
private def rEq_40000_10944 := rCap 978000 (rBinAdd ringSideCtx 40000 10944) (by decide)
private def rEq_S10943 := rCap 531000 (rBinSucc ringSideCtx 10943) (by decide)

/-! ## Part 2: Block A — `Tree3E11D4SpatialMatchingPieces` (`S1`–`S5`) -/

/-- Shared algebra core: `(((7 * J) * 5) * 5) * τ = 175 * (J * τ)` in any `RCtx side`. -/
private def rMul755Eq175 {side : List NNFForm} (ctx : RCtx side) (j t : Term)
    (hj : maxVarTerm j < 20) :
    RCert (.eq (.mul (.mul (.mul (.mul (binTerm 7) j) (binTerm 5)) (binTerm 5)) t)
               (.mul (binTerm 175) (.mul j t)) :: side) :=
  let t7 := binTerm 7; let t5 := binTerm 5
  have h7 : maxVarTerm t7 < 20 := by decide
  have h5 : maxVarTerm t5 < 20 := by decide
  have h7j : maxVarTerm (.mul t7 j) < 20 := by simp [maxVarTerm, t7, maxVarTerm_binTerm]; omega
  have h75 : maxVarTerm (.mul t7 t5) < 20 := by decide
  let h1 : RCert (.eq (.mul (.mul t7 j) t5) (.mul (.mul t7 t5) j) :: side) :=
    rEqTrans ctx (rMulAssoc ctx t7 j t5 h7 hj)
      (rEqTrans ctx (rMulCR ctx t7 (rMulComm ctx j t5 hj))
        (rEqSymm ctx (rMulAssoc ctx t7 t5 j h7 h5)))
  let h2 : RCert (.eq (.mul (.mul (.mul t7 j) t5) t5) (.mul (binTerm 175) j) :: side) :=
    rEqTrans ctx (rMulCL ctx t5 h1)
      (rEqTrans ctx (rMulAssoc ctx (.mul t7 t5) j t5 h75 hj)
        (rEqTrans ctx (rMulCR ctx (.mul t7 t5) (rMulComm ctx j t5 hj))
          (rEqTrans ctx (rEqSymm ctx (rMulAssoc ctx (.mul t7 t5) t5 j h75 h5))
            (rMulCL ctx j (rLiftRing rfl ctx rEq_7_5_5)))))
  rEqTrans ctx (rMulCL ctx t h2) (rMulAssoc ctx (binTerm 175) j t (by decide) hj)

/-- **S1 (`spindleTransitionReserveAndThreeColForm`, `E11D4SpindleTransitionIncidence.fourAt`):**
    `((7 * 5) * 5 = 175) ∧ (∀ J τ B S, (((7*J)*5)*5)*τ < S → S ≤ B → ¬(B ≤ 175*(J*τ))) ∧ (∀ c, c ≤ 3 → ¬(4 ≤ c))`. -/
def spindleTransitionReserveAndThreeColForm : NNFForm :=
  let j := Term.var 0; let t := Term.var 1; let b := Term.var 2; let s := Term.var 3
  let lhs := Term.mul (.mul (.mul (.mul (binTerm 7) j) (binTerm 5)) (binTerm 5)) t
  .and (.eq (.mul (.mul (binTerm 7) (binTerm 5)) (binTerm 5)) (binTerm 175))
    (.and
      (wrapAllVars [0, 1, 2, 3]
        (.or (notLtFormW 10 lhs s)
          (.or (notLeFormW 11 s b)
               (notLeFormW 12 b (.mul (binTerm 175) (.mul j t))))))
      (wrapAllVars [0]
        (.or (notLeFormW 10 (.var 0) (binTerm 3))
             (notLeFormW 11 (binTerm 4) (.var 0)))))

private def rCertS1Part2Core {side : List NNFForm} (ctx : RCtx side)
    (hLt : RCert (.eq (.add (.mul (.mul (.mul (.mul (binTerm 7) (.var 0)) (binTerm 5)) (binTerm 5)) (.var 1))
                            (.succ (.var 10))) (.var 3) :: side))
    (hLe1 : RCert (.eq (.add (.var 3) (.var 11)) (.var 2) :: side))
    (hLe2 : RCert (.eq (.add (.var 2) (.var 12)) (.mul (binTerm 175) (.mul (.var 0) (.var 1))) :: side)) :
    RCert side :=
  let r175 := Term.mul (binTerm 175) (.mul (.var 0) (.var 1))
  let h175Lt : RCert (.eq (.add r175 (.succ (.var 10))) (.var 3) :: side) :=
    rEqTrans ctx (rAddCL ctx (.succ (.var 10)) (rEqSymm ctx (rMul755Eq175 ctx (.var 0) (.var 1) (by decide)))) hLt
  let hLeS : RCert (.eq (.add (.var 3) (.add (.var 11) (.var 12))) r175 :: side) :=
    rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx (.var 3) (.var 11) (.var 12) (by decide) (by decide)))
      (rEqTrans ctx (rAddCL ctx (.var 12) hLe1) hLe2)
  rContraLtLe ctx (by simp [r175, maxVarTerm, maxVarTerm_binTerm]) (by decide) (by decide) h175Lt hLeS

private def rCertS1Part3Core {side : List NNFForm} (ctx : RCtx side)
    (hLe3 : RCert (.eq (.add (.var 0) (.var 10)) (binTerm 3) :: side))
    (hGe4 : RCert (.eq (.add (binTerm 4) (.var 11)) (.var 0) :: side)) :
    RCert side :=
  let h3Lt : RCert (.eq (.add (binTerm 3) (.succ (.var 11))) (.var 0) :: side) :=
    rEqTrans ctx (rAddSuccR ctx (binTerm 3) (.var 11))
      (rEqTrans ctx (rEqSymm ctx (rAddSuccL ctx (binTerm 3) (.var 11) (by decide)))
        (rEqTrans ctx (rAddCL ctx (.var 11) (rLiftRing rfl ctx rEq_S3)) hGe4))
  rContraLtLe ctx (by decide) (by decide) (by decide) h3Lt hLe3

def rCertS1InRing : RCert (spindleTransitionReserveAndThreeColForm :: ringCtx) :=
  let j := Term.var 0; let t := Term.var 1; let b := Term.var 2; let s := Term.var 3
  let lhs := Term.mul (.mul (.mul (.mul (binTerm 7) j) (binTerm 5)) (binTerm 5)) t
  let r175 := Term.mul (binTerm 175) (.mul j t)
  let in1 := NNFForm.or (notLeFormW 11 s b) (notLeFormW 12 b r175)
  let ctx0 := ringSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add lhs (.succ (.var 10))) s) rfl
  let ctx1b := ctx1.cons (notLeFormW 12 b r175) rfl
  let ctx2 := ctx1b.cons (.neq (.add s (.var 11)) b) rfl
  let ctx3 := ctx2.cons (.neq (.add b (.var 12)) r175) rfl
  let hLt := rEqHyp ctx3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let hLe1 := rEqHyp ctx3 (List.mem_cons_of_mem _ List.mem_cons_self)
  let hLe2 := rEqHyp ctx3 List.mem_cons_self
  let p3 : RCert (.neq (.add b (.var 12)) r175 :: _) :=
    rCertS1Part2Core ctx3 hLt hLe1 hLe2
  have h12_2 : ∀ q ∈ _ :: _ :: _ :: _ :: ringCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, s, b]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, b, r175, j, t, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [freeVarsNNF, termVars, lhs, s, j, t, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | ht
          · simp [in1, freeVarsNNF, termVars, s, b, r175, j, t, termVars_binTerm]
          · exact ringCtx_freeVars_nil q ht 12
  let p2 : RCert (.neq (.add s (.var 11)) b :: notLeFormW 12 b r175 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (rIntroNotLe ctx2 12 b r175 h12_2 (by decide) (by simp [r175, maxVarTerm, maxVarTerm_binTerm, j, t]) p3)
  have h11_1b : ∀ q ∈ notLeFormW 12 b r175 :: _ :: _ :: ringCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, b, r175, j, t, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, lhs, s, j, t, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [in1, freeVarsNNF, termVars, s, b, r175, j, t, termVars_binTerm]
        · exact ringCtx_freeVars_nil q ht 11
  let p1 : RCert (.neq (.add lhs (.succ (.var 10))) s :: in1 :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (rPackOr2 rfl rfl ctx1 (rIntroNotLe ctx1b 11 s b h11_1b (by decide) (by decide) p2))
  have h10_0 : ∀ q ∈ in1 :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, freeVarsNNF, termVars, s, b, r175, j, t, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 10
  let pPart2 := rWrapAllVars [0, 1, 2, 3] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx (rIntroNotLt ctx0 10 lhs s h10_0
      (by simp [lhs, maxVarTerm, maxVarTerm_binTerm, j, t]) (by decide) p1))
  -- Part 3: `∀ c, c ≤ 3 → ¬(4 ≤ c)`
  let ctxA0 := ringSideCtx.cons (notLeFormW 11 (binTerm 4) (.var 0)) rfl
  let ctxA1 := ctxA0.cons (.neq (.add (.var 0) (.var 10)) (binTerm 3)) rfl
  let ctxA2 := ctxA1.cons (.neq (.add (binTerm 4) (.var 11)) (.var 0)) rfl
  let pA2 : RCert (.neq (.add (binTerm 4) (.var 11)) (.var 0) :: _) :=
    rCertS1Part3Core ctxA2 (rEqHyp ctxA2 (List.mem_cons_of_mem _ List.mem_cons_self)) (rEqHyp ctxA2 List.mem_cons_self)
  have h11_A1 : ∀ q ∈ _ :: _ :: ringCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | ht
      · simp [freeVarsNNF, termVars, termVars_binTerm]
      · exact ringCtx_freeVars_nil q ht 11
  let pA1 : RCert (.neq (.add (.var 0) (.var 10)) (binTerm 3) :: notLeFormW 11 (binTerm 4) (.var 0) :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxA1.hns (rIntroNotLe ctxA1 11 (binTerm 4) (.var 0) h11_A1 (by decide) (by decide) pA2)
  have h10_A0 : ∀ q ∈ notLeFormW 11 (binTerm 4) (.var 0) :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [freeVarsNNF, termVars, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 10
  let pPart3 := rWrapAllVars [0] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx (rIntroNotLe ctxA0 10 (.var 0) (binTerm 3) h10_A0 (by decide) (by decide) pA1))
  rAndIntro rfl rfl ringSideCtx rEq_7_5_5 (rAndIntro rfl rfl ringSideCtx pPart2 pPart3)

/-- **S2 (`endpointTranslationLossForm`, `E11D4SpindleTransitionIncidence.change` & `SpatialTransitionSource.paid`):**
    `∀ vh vl vlost ek sb R, vh ≤ vl + vlost → vlost ≤ 2 * ek + (1088 * sb) * R → vh ≤ vl + (2 * ek + (1088 * sb) * R)`. -/
def endpointTranslationLossForm : NNFForm :=
  let vh := Term.var 0; let vl := Term.var 1; let vlost := Term.var 2
  let ek := Term.var 3; let sb := Term.var 4; let r := Term.var 5
  let cap := Term.add (.mul (binTerm 2) ek) (.mul (.mul (binTerm 1088) sb) r)
  wrapAllVars [0, 1, 2, 3, 4, 5]
    (.or (notLeFormW 10 vh (.add vl vlost))
      (.or (notLeFormW 11 vlost cap)
           (leFormW 15 vh (.add vl cap))))

private def rCertS2Core {side : List NNFForm} (ctx : RCtx side) (vh vl vlost cap : Term)
    (hvh : maxVarTerm vh < 15) (hvl : maxVarTerm vl < 15) (hvlost : maxVarTerm vlost < 15) (hcap : maxVarTerm cap < 15)
    (h1 : RCert (.eq (.add vh (.var 10)) (.add vl vlost) :: side))
    (h2 : RCert (.eq (.add vlost (.var 11)) cap :: side)) :
    RCert (leFormW 15 vh (.add vl cap) :: side) :=
  let hEq : RCert (.eq (.add vh (.add (.var 10) (.var 11))) (.add vl cap) :: side) :=
    rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx vh (.var 10) (.var 11) (by omega) (by decide)))
      (rEqTrans ctx (rAddCL ctx (.var 11) h1)
        (rEqTrans ctx (rAddAssoc ctx vl vlost (.var 11) (by omega) (by omega))
          (rAddCR ctx vl h2)))
  rIntroLe15 ctx (.add (.var 10) (.var 11)) hvh (by simp [maxVarTerm]; omega) hEq

def rCertS2InRing : RCert (endpointTranslationLossForm :: ringCtx) :=
  let vh := Term.var 0; let vl := Term.var 1; let vlost := Term.var 2
  let ek := Term.var 3; let sb := Term.var 4; let r := Term.var 5
  let cap := Term.add (.mul (binTerm 2) ek) (.mul (.mul (binTerm 1088) sb) r)
  let concl := leFormW 15 vh (.add vl cap)
  let in1 := NNFForm.or (notLeFormW 11 vlost cap) concl
  let ctx0 := ringSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add vh (.var 10)) (.add vl vlost)) rfl
  let ctx1c := ctx1.cons concl rfl
  let ctx2 := ctx1c.cons (.neq (.add vlost (.var 11)) cap) rfl
  let h1 := rEqHyp ctx2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let h2 := rEqHyp ctx2 List.mem_cons_self
  have hcap15 : maxVarTerm cap < 15 := by simp [cap, maxVarTerm, maxVarTerm_binTerm, ek, sb, r]
  let p2 : RCert (.neq (.add vlost (.var 11)) cap :: concl :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (rCertS2Core ctx2 vh vl vlost cap (by decide) (by decide) (by decide) hcap15 h1 h2)
  have h11_1c : ∀ q ∈ concl :: _ :: _ :: ringCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1'
    · simp [concl, freeVarsNNF, termVars, vh, vl, cap, ek, sb, r, termVars_binTerm]
    · rcases List.mem_cons.mp h1' with rfl | h2'
      · simp [freeVarsNNF, termVars, vh, vl, vlost]
      · rcases List.mem_cons.mp h2' with rfl | ht
        · simp [in1, concl, freeVarsNNF, termVars, vh, vl, vlost, cap, ek, sb, r, termVars_binTerm]
        · exact ringCtx_freeVars_nil q ht 11
  let p1 : RCert (.neq (.add vh (.var 10)) (.add vl vlost) :: in1 :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (rPackOr2 rfl rfl ctx1 (rIntroNotLe ctx1c 11 vlost cap h11_1c (by decide)
        (by simp [cap, maxVarTerm, maxVarTerm_binTerm, ek, sb, r]) p2))
  have h10_0 : ∀ q ∈ in1 :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, concl, freeVarsNNF, termVars, vh, vl, vlost, cap, ek, sb, r, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 10
  rWrapAllVars [0, 1, 2, 3, 4, 5] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx (rIntroNotLe ctx0 10 vh (.add vl vlost) h10_0 (by decide) (by decide) p1))

/-- **S3 (`roundedChord11Edge7ChordBudgetForm`, `E11D4RoundedTransitionBudget.{rounded, allSeven}`
    & `E11D4ActualTransitionIncidence.charged`):**
    `∀ volSq volS ee ek sb R J τ,`
    `  volSq ≤ volS + (11 * ee + 7 * (ee + (2 * ek + (1088 * sb) * R))) →`
    `  (((7 * J) * 5) * 5) * τ + (11 * ee + 7 * (ee + (2 * ek + (1088 * sb) * R))) < volSq →`
    `  175 * (J * τ) < volS`. -/
def roundedChord11Edge7ChordBudgetForm : NNFForm :=
  let volSq := Term.var 0; let volS := Term.var 1; let ee := Term.var 2
  let ek := Term.var 3; let sb := Term.var 4; let r := Term.var 5
  let j := Term.var 6; let t := Term.var 7
  let bud := Term.add (.mul (binTerm 11) ee)
    (.mul (binTerm 7) (.add ee (.add (.mul (binTerm 2) ek) (.mul (.mul (binTerm 1088) sb) r))))
  let lhs := Term.mul (.mul (.mul (.mul (binTerm 7) j) (binTerm 5)) (binTerm 5)) t
  wrapAllVars [0, 1, 2, 3, 4, 5, 6, 7]
    (.or (notLeFormW 10 volSq (.add volS bud))
      (.or (notLtFormW 11 (.add lhs bud) volSq)
           (ltFormW 15 (.mul (binTerm 175) (.mul j t)) volS)))

private def rCertS3Core {side : List NNFForm} (ctx : RCtx side) (volSq volS bud j t : Term)
    (hvolS : maxVarTerm volS < 15) (hbud : maxVarTerm bud < 15)
    (hj : maxVarTerm j < 15) (ht : maxVarTerm t < 15)
    (h1 : RCert (.eq (.add volSq (.var 10)) (.add volS bud) :: side))
    (h2 : RCert (.eq (.add (.add (.mul (.mul (.mul (.mul (binTerm 7) j) (binTerm 5)) (binTerm 5)) t) bud)
                           (.succ (.var 11))) volSq :: side)) :
    RCert (ltFormW 15 (.mul (binTerm 175) (.mul j t)) volS :: side) :=
  let r175 := Term.mul (binTerm 175) (.mul j t)
  have hr175 : maxVarTerm r175 < 15 := by simp [r175, maxVarTerm, maxVarTerm_binTerm]; omega
  let hSum : RCert (.eq (.add (.add r175 bud) (.succ (.add (.var 11) (.var 10)))) (.add volS bud) :: side) :=
    rEqTrans ctx (rAddCR ctx (.add r175 bud) (rEqSymm ctx (rAddSuccL ctx (.var 11) (.var 10) (by decide))))
      (rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx (.add r175 bud) (.succ (.var 11)) (.var 10)
          (by simp [maxVarTerm]; omega) (by decide)))
        (rEqTrans ctx (rAddCL ctx (.var 10)
            (rEqTrans ctx (rAddCL ctx (.succ (.var 11))
              (rAddCL ctx bud (rEqSymm ctx (rMul755Eq175 ctx j t (by omega))))) h2)) h1))
  let hCancelArg : RCert (.eq (.add bud (.add r175 (.succ (.add (.var 11) (.var 10))))) (.add bud volS) :: side) :=
    rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx bud r175 (.succ (.add (.var 11) (.var 10))) (by omega) (by omega)))
      (rEqTrans ctx (rAddCL ctx (.succ (.add (.var 11) (.var 10))) (rAddComm ctx bud r175 (by omega)))
        (rEqTrans ctx hSum (rAddComm ctx volS bud (by omega))))
  let hLt := rAddCancelL ctx (by simp [maxVarTerm]; omega) (by omega) hCancelArg
  rIntroLt15 ctx (.add (.var 11) (.var 10)) hr175 hvolS hLt

def rCertS3InRing : RCert (roundedChord11Edge7ChordBudgetForm :: ringCtx) :=
  let volSq := Term.var 0; let volS := Term.var 1; let ee := Term.var 2
  let ek := Term.var 3; let sb := Term.var 4; let r := Term.var 5
  let j := Term.var 6; let t := Term.var 7
  let bud := Term.add (.mul (binTerm 11) ee)
    (.mul (binTerm 7) (.add ee (.add (.mul (binTerm 2) ek) (.mul (.mul (binTerm 1088) sb) r))))
  let lhs := Term.mul (.mul (.mul (.mul (binTerm 7) j) (binTerm 5)) (binTerm 5)) t
  let concl := ltFormW 15 (.mul (binTerm 175) (.mul j t)) volS
  let in1 := NNFForm.or (notLtFormW 11 (.add lhs bud) volSq) concl
  let ctx0 := ringSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add volSq (.var 10)) (.add volS bud)) rfl
  let ctx1c := ctx1.cons concl rfl
  let ctx2 := ctx1c.cons (.neq (.add (.add lhs bud) (.succ (.var 11))) volSq) rfl
  let h1 := rEqHyp ctx2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let h2 := rEqHyp ctx2 List.mem_cons_self
  have hbud15 : maxVarTerm bud < 15 := by simp [bud, maxVarTerm, maxVarTerm_binTerm, ee, ek, sb, r]
  let p2 : RCert (.neq (.add (.add lhs bud) (.succ (.var 11))) volSq :: concl :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (rCertS3Core ctx2 volSq volS bud j t (by decide) hbud15 (by decide) (by decide) h1 h2)
  have h11_1c : ∀ q ∈ concl :: _ :: _ :: ringCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1'
    · simp [concl, freeVarsNNF, termVars, j, t, volS, termVars_binTerm]
    · rcases List.mem_cons.mp h1' with rfl | h2'
      · simp [freeVarsNNF, termVars, volSq, volS, bud, ee, ek, sb, r, termVars_binTerm]
      · rcases List.mem_cons.mp h2' with rfl | ht
        · simp [in1, concl, freeVarsNNF, termVars, lhs, bud, volSq, volS, ee, ek, sb, r, j, t, termVars_binTerm]
        · exact ringCtx_freeVars_nil q ht 11
  let p1 : RCert (.neq (.add volSq (.var 10)) (.add volS bud) :: in1 :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (rPackOr2 rfl rfl ctx1 (rIntroNotLt ctx1c 11 (.add lhs bud) volSq h11_1c
        (by simp [lhs, bud, maxVarTerm, maxVarTerm_binTerm, ee, ek, sb, r, j, t]) (by decide) p2))
  have h10_0 : ∀ q ∈ in1 :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, concl, freeVarsNNF, termVars, lhs, bud, volSq, volS, ee, ek, sb, r, j, t, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 10
  rWrapAllVars [0, 1, 2, 3, 4, 5, 6, 7] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx (rIntroNotLe ctx0 10 volSq (.add volS bud) h10_0 (by decide)
      (by simp [volS, bud, maxVarTerm, maxVarTerm_binTerm, ee, ek, sb, r]) p1))

/-- **S4 (`annularOverlapAndSpindleRadiusForm`, `E11D4AnnularOverlap.find`, `SpatialTransitionSource.observed`,
    `SpatialMatchingReadback.jointPair`, `TransitionSpindleBounds.radii`, `ActualOrientedMovingColours.translated`):**
    `(∀ volA volB volH volZ τ B, volA * volZ + τ * volH < volA * volB → volA * volB ≤ B → ¬(B ≤ volA * volZ + τ * volH))`
    `∧ (∀ x2 y2 s z1 z2, 0 < s → x2 + y2 ≤ 8649 * s → z1 ≤ 50 * s → z2 ≤ 50 * s → (x2 + y2) + (z1 + z2) < 9801 * s)`. -/
def annularOverlapAndSpindleRadiusForm : NNFForm :=
  let vA := Term.var 0; let vB := Term.var 1; let vH := Term.var 2
  let vZ := Term.var 3; let t := Term.var 4; let b := Term.var 5
  let res := Term.add (.mul vA vZ) (.mul t vH)
  let x2 := Term.var 0; let y2 := Term.var 1; let s := Term.var 2
  let z1 := Term.var 3; let z2 := Term.var 4
  .and
    (wrapAllVars [0, 1, 2, 3, 4, 5]
      (.or (notLtFormW 10 res (.mul vA vB))
        (.or (notLeFormW 11 (.mul vA vB) b)
             (notLeFormW 12 b res))))
    (wrapAllVars [0, 1, 2, 3, 4]
      (.or (notLtFormW 10 .zero s)
        (.or (notLeFormW 11 (.add x2 y2) (.mul (binTerm 8649) s))
          (.or (notLeFormW 12 z1 (.mul (binTerm 50) s))
            (.or (notLeFormW 13 z2 (.mul (binTerm 50) s))
                 (ltFormW 15 (.add (.add x2 y2) (.add z1 z2)) (.mul (binTerm 9801) s)))))))

private def rCertS4Part2Core {side : List NNFForm} (ctx : RCtx side)
    (hPos : RCert (.eq (.add .zero (.succ (.var 10))) (.var 2) :: side))
    (hXY : RCert (.eq (.add (.add (.var 0) (.var 1)) (.var 11)) (.mul (binTerm 8649) (.var 2)) :: side))
    (hZ1 : RCert (.eq (.add (.var 3) (.var 12)) (.mul (binTerm 50) (.var 2)) :: side))
    (hZ2 : RCert (.eq (.add (.var 4) (.var 13)) (.mul (binTerm 50) (.var 2)) :: side)) :
    RCert (ltFormW 15 (.add (.add (.var 0) (.var 1)) (.add (.var 3) (.var 4)))
                      (.mul (binTerm 9801) (.var 2)) :: side) :=
  let s := Term.var 2
  let t50 := binTerm 50; let t100 := binTerm 100
  let t8649 := binTerm 8649; let t8749 := binTerm 8749; let t1051 := binTerm 1051; let t1052 := binTerm 1052
  let hS : RCert (.eq (.succ (.var 10)) s :: side) :=
    rEqTrans ctx (rEqSymm ctx (rAddZeroL ctx (.succ (.var 10)))) hPos
  let hZsum : RCert (.eq (.add (.add (.var 3) (.var 4)) (.add (.var 12) (.var 13))) (.mul t100 s) :: side) :=
    rEqTrans ctx (rAddFourMid ctx (.var 3) (.var 4) (.var 12) (.var 13) (by decide) (by decide) (by decide))
      (rEqTrans ctx (rAddC ctx hZ1 hZ2)
        (rEqTrans ctx (rEqSymm ctx (rMulRDist ctx t50 t50 s (by decide) (by decide) (by decide)))
          (rMulCL ctx s (rLiftRing rfl ctx rEq_50_50))))
  let wBase := Term.add (.var 11) (.add (.var 12) (.var 13))
  let h8749 : RCert (.eq (.add (.add (.add (.var 0) (.var 1)) (.add (.var 3) (.var 4))) wBase)
                         (.mul t8749 s) :: side) :=
    rEqTrans ctx (rAddFourMid ctx (.add (.var 0) (.var 1)) (.add (.var 3) (.var 4)) (.var 11)
        (.add (.var 12) (.var 13)) (by decide) (by decide) (by decide))
      (rEqTrans ctx (rAddC ctx hXY hZsum)
        (rEqTrans ctx (rEqSymm ctx (rMulRDist ctx t8649 t100 s (by decide) (by decide) (by decide)))
          (rMulCL ctx s (rLiftRing rfl ctx rEq_8649_100))))
  let gapPred := Term.add (.mul t1052 (.var 10)) t1051
  let hGap : RCert (.eq (.succ gapPred) (.mul t1052 s) :: side) :=
    rEqSymm ctx (rEqTrans ctx (rMulCR ctx t1052 (rEqSymm ctx hS))
      (rEqTrans ctx (rMulSuccR ctx t1052 (.var 10))
        (rEqTrans ctx (rAddCR ctx (.mul t1052 (.var 10)) (rEqSymm ctx (rLiftRing rfl ctx rEq_S1051)))
          (rAddSuccR ctx (.mul t1052 (.var 10)) t1051))))
  let wFin := Term.add wBase gapPred
  let hEq : RCert (.eq (.add (.add (.add (.var 0) (.var 1)) (.add (.var 3) (.var 4))) (.succ wFin))
                       (.mul (binTerm 9801) s) :: side) :=
    rEqTrans ctx (rAddCR ctx (.add (.add (.var 0) (.var 1)) (.add (.var 3) (.var 4)))
        (rEqSymm ctx (rAddSuccR ctx wBase gapPred)))
      (rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx (.add (.add (.var 0) (.var 1)) (.add (.var 3) (.var 4)))
          wBase (.succ gapPred) (by decide) (by decide)))
        (rEqTrans ctx (rAddC ctx h8749 hGap)
          (rEqTrans ctx (rEqSymm ctx (rMulRDist ctx t8749 t1052 s (by decide) (by decide) (by decide)))
            (rMulCL ctx s (rLiftRing rfl ctx rEq_8749_1052)))))
  rIntroLt15 ctx wFin (by decide) (by simp [maxVarTerm, maxVarTerm_binTerm]) hEq

def rCertS4InRing : RCert (annularOverlapAndSpindleRadiusForm :: ringCtx) :=
  -- Part 1: annular overlap reserve contradiction
  let vA := Term.var 0; let vB := Term.var 1; let vH := Term.var 2
  let vZ := Term.var 3; let t := Term.var 4; let b := Term.var 5
  let res := Term.add (.mul vA vZ) (.mul t vH)
  let in1A := NNFForm.or (notLeFormW 11 (.mul vA vB) b) (notLeFormW 12 b res)
  let ctxA0 := ringSideCtx.cons in1A rfl
  let ctxA1 := ctxA0.cons (.neq (.add res (.succ (.var 10))) (.mul vA vB)) rfl
  let ctxA1b := ctxA1.cons (notLeFormW 12 b res) rfl
  let ctxA2 := ctxA1b.cons (.neq (.add (.mul vA vB) (.var 11)) b) rfl
  let ctxA3 := ctxA2.cons (.neq (.add b (.var 12)) res) rfl
  let hALt := rEqHyp ctxA3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let hALe1 := rEqHyp ctxA3 (List.mem_cons_of_mem _ List.mem_cons_self)
  let hALe2 := rEqHyp ctxA3 List.mem_cons_self
  let hALe := rEqTrans ctxA3 (rEqSymm ctxA3 (rAddAssoc ctxA3 (.mul vA vB) (.var 11) (.var 12) (by decide) (by decide)))
    (rEqTrans ctxA3 (rAddCL ctxA3 (.var 12) hALe1) hALe2)
  let pA3 : RCert (.neq (.add b (.var 12)) res :: _) :=
    rContraLtLe ctxA3 (by decide) (by decide) (by decide) hALt hALe
  have h12_A2 : ∀ q ∈ _ :: _ :: _ :: _ :: ringCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, vA, vB, b]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, b, res, vA, vZ, t, vH]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [freeVarsNNF, termVars, res, vA, vB, vZ, t, vH]
        · rcases List.mem_cons.mp h3 with rfl | ht
          · simp [in1A, freeVarsNNF, termVars, vA, vB, b, res, vZ, t, vH]
          · exact ringCtx_freeVars_nil q ht 12
  let pA2 : RCert (.neq (.add (.mul vA vB) (.var 11)) b :: notLeFormW 12 b res :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxA2.hns (rIntroNotLe ctxA2 12 b res h12_A2 (by decide) (by decide) pA3)
  have h11_A1 : ∀ q ∈ notLeFormW 12 b res :: _ :: _ :: ringCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, b, res, vA, vZ, t, vH]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, res, vA, vB, vZ, t, vH]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [in1A, freeVarsNNF, termVars, vA, vB, b, res, vZ, t, vH]
        · exact ringCtx_freeVars_nil q ht 11
  let pA1 : RCert (.neq (.add res (.succ (.var 10))) (.mul vA vB) :: in1A :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxA1.hns (rPackOr2 rfl rfl ctxA1 (rIntroNotLe ctxA1b 11 (.mul vA vB) b h11_A1 (by decide) (by decide) pA2))
  have h10_A0 : ∀ q ∈ in1A :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1A, freeVarsNNF, termVars, vA, vB, b, res, vZ, t, vH]
    · exact ringCtx_freeVars_nil q ht 10
  let pPart1 := rWrapAllVars [0, 1, 2, 3, 4, 5] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx (rIntroNotLt ctxA0 10 res (.mul vA vB) h10_A0 (by decide) (by decide) pA1))
  -- Part 2: spindle radius margin
  let x2 := Term.var 0; let y2 := Term.var 1; let s := Term.var 2
  let z1 := Term.var 3; let z2 := Term.var 4
  let concl := ltFormW 15 (.add (.add x2 y2) (.add z1 z2)) (.mul (binTerm 9801) s)
  let in3 := NNFForm.or (notLeFormW 13 z2 (.mul (binTerm 50) s)) concl
  let in2 := NNFForm.or (notLeFormW 12 z1 (.mul (binTerm 50) s)) in3
  let in1 := NNFForm.or (notLeFormW 11 (.add x2 y2) (.mul (binTerm 8649) s)) in2
  let ctx0 := ringSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add .zero (.succ (.var 10))) s) rfl
  let ctx1i := ctx1.cons in2 rfl
  let ctx2 := ctx1i.cons (.neq (.add (.add x2 y2) (.var 11)) (.mul (binTerm 8649) s)) rfl
  let ctx2i := ctx2.cons in3 rfl
  let ctx3 := ctx2i.cons (.neq (.add z1 (.var 12)) (.mul (binTerm 50) s)) rfl
  let ctx3c := ctx3.cons concl rfl
  let ctx4 := ctx3c.cons (.neq (.add z2 (.var 13)) (.mul (binTerm 50) s)) rfl
  let hPos := rEqHyp ctx4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  let hXY := rEqHyp ctx4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hZ1 := rEqHyp ctx4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hZ2 := rEqHyp ctx4 List.mem_cons_self
  let p4 : RCert (.neq (.add z2 (.var 13)) (.mul (binTerm 50) s) :: concl :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx4.hns (rCertS4Part2Core ctx4 hPos hXY hZ1 hZ2)
  have h13_3c : ∀ q ∈ concl :: _ :: _ :: _ :: _ :: _ :: _ :: ringCtx, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [concl, freeVarsNNF, termVars, x2, y2, z1, z2, s, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, z1, s, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in3, concl, freeVarsNNF, termVars, x2, y2, z1, z2, s, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, x2, y2, s, termVars_binTerm]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [in2, in3, concl, freeVarsNNF, termVars, x2, y2, z1, z2, s, termVars_binTerm]
            · rcases List.mem_cons.mp h5 with rfl | h6
              · simp [freeVarsNNF, termVars, s]
              · rcases List.mem_cons.mp h6 with rfl | ht
                · simp [in1, in2, in3, concl, freeVarsNNF, termVars, x2, y2, z1, z2, s, termVars_binTerm]
                · exact ringCtx_freeVars_nil q ht 13
  let p3 : RCert (.neq (.add z1 (.var 12)) (.mul (binTerm 50) s) :: in3 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx3.hns (rPackOr2 rfl rfl ctx3 (rIntroNotLe ctx3c 13 z2 (.mul (binTerm 50) s) h13_3c (by decide)
        (by simp [maxVarTerm, maxVarTerm_binTerm, s]) p4))
  have h12_2i : ∀ q ∈ in3 :: _ :: _ :: _ :: _ :: ringCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in3, concl, freeVarsNNF, termVars, x2, y2, z1, z2, s, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, x2, y2, s, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in2, in3, concl, freeVarsNNF, termVars, x2, y2, z1, z2, s, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, s]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [in1, in2, in3, concl, freeVarsNNF, termVars, x2, y2, z1, z2, s, termVars_binTerm]
            · exact ringCtx_freeVars_nil q ht 12
  let p2 : RCert (.neq (.add (.add x2 y2) (.var 11)) (.mul (binTerm 8649) s) :: in2 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (rPackOr2 rfl rfl ctx2 (rIntroNotLe ctx2i 12 z1 (.mul (binTerm 50) s) h12_2i (by decide)
        (by simp [maxVarTerm, maxVarTerm_binTerm, s]) p3))
  have h11_1i : ∀ q ∈ in2 :: _ :: _ :: ringCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in2, in3, concl, freeVarsNNF, termVars, x2, y2, z1, z2, s, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, s]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [in1, in2, in3, concl, freeVarsNNF, termVars, x2, y2, z1, z2, s, termVars_binTerm]
        · exact ringCtx_freeVars_nil q ht 11
  let p1 : RCert (.neq (.add .zero (.succ (.var 10))) s :: in1 :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (rPackOr2 rfl rfl ctx1 (rIntroNotLe ctx1i 11 (.add x2 y2) (.mul (binTerm 8649) s) h11_1i (by decide)
        (by simp [maxVarTerm, maxVarTerm_binTerm, s]) p2))
  have h10_0 : ∀ q ∈ in1 :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, in2, in3, concl, freeVarsNNF, termVars, x2, y2, z1, z2, s, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 10
  let pPart2 := rWrapAllVars [0, 1, 2, 3, 4] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx (rIntroNotLt ctx0 10 .zero s h10_0 (by decide) (by decide) p1))
  rAndIntro rfl rfl ringSideCtx pPart1 pPart2

/-- **S5 (`wideRepeatedFeeAndReserveForm`, `E11D4SpernerWideRepeated.{marginsWide, ordered}`):**
    `(∀ d5 dn, 32 * d5 = dn → 8 * (4 * d5) = dn ∧ 4 * (2 * d5) ≤ dn)`
    `∧ (∀ w ek volA wa ep rhs, (16384 * ek ≤ w → w ≤ volA → 2 * (8192 * ek) ≤ volA)`
    `   ∧ (0 < wa → wa < 4 * wa) ∧ (32 * ep ≤ rhs → 4 * ep ≤ rhs))`. -/
def wideRepeatedFeeAndReserveForm : NNFForm :=
  let d5 := Term.var 0; let dn := Term.var 1
  let w := Term.var 0; let ek := Term.var 1; let volA := Term.var 2
  let wa := Term.var 3; let ep := Term.var 4; let rhs := Term.var 5
  .and
    (wrapAllVars [0, 1]
      (.or (.neq (.mul (binTerm 32) d5) dn)
           (.and (.eq (.mul (binTerm 8) (.mul (binTerm 4) d5)) dn)
                 (leFormW 15 (.mul (binTerm 4) (.mul (binTerm 2) d5)) dn))))
    (wrapAllVars [0, 1, 2, 3, 4, 5]
      (.and
        (.or (notLeFormW 10 (.mul (binTerm 16384) ek) w)
          (.or (notLeFormW 11 w volA)
               (leFormW 15 (.mul (binTerm 2) (.mul (binTerm 8192) ek)) volA)))
        (.and
          (.or (notLtFormW 10 .zero wa) (ltFormW 15 wa (.mul (binTerm 4) wa)))
          (.or (notLeFormW 10 (.mul (binTerm 32) ep) rhs)
               (leFormW 15 (.mul (binTerm 4) ep) rhs)))))

def rCertS5InRing : RCert (wideRepeatedFeeAndReserveForm :: ringCtx) :=
  -- Part A: `32 * d5 = dn → 8*(4*d5) = dn ∧ 4*(2*d5) ≤ dn`
  let d5 := Term.var 0; let dn := Term.var 1
  let conA := NNFForm.and (.eq (.mul (binTerm 8) (.mul (binTerm 4) d5)) dn)
                          (leFormW 15 (.mul (binTerm 4) (.mul (binTerm 2) d5)) dn)
  let ctxA0 := ringSideCtx.cons conA rfl
  let ctxA1 := ctxA0.cons (.neq (.mul (binTerm 32) d5) dn) rfl
  let h32 := rEqHyp ctxA1 List.mem_cons_self
  let h84 : RCert (.eq (.mul (binTerm 8) (.mul (binTerm 4) d5)) dn :: _) :=
    rEqTrans ctxA1 (rEqSymm ctxA1 (rMulAssoc ctxA1 (binTerm 8) (binTerm 4) d5 (by decide) (by decide)))
      (rEqTrans ctxA1 (rMulCL ctxA1 d5 (rLiftRing rfl ctxA1 rEq_8_4)) h32)
  let h42 : RCert (.eq (.add (.mul (binTerm 4) (.mul (binTerm 2) d5)) (.mul (binTerm 24) d5)) dn :: _) :=
    rEqTrans ctxA1 (rAddCL ctxA1 (.mul (binTerm 24) d5)
        (rEqTrans ctxA1 (rEqSymm ctxA1 (rMulAssoc ctxA1 (binTerm 4) (binTerm 2) d5 (by decide) (by decide)))
          (rMulCL ctxA1 d5 (rLiftRing rfl ctxA1 rEq_4_2))))
      (rEqTrans ctxA1 (rEqSymm ctxA1 (rMulRDist ctxA1 (binTerm 8) (binTerm 24) d5 (by decide) (by decide) (by decide)))
        (rEqTrans ctxA1 (rMulCL ctxA1 d5 (rLiftRing rfl ctxA1 rEq_8_24)) h32))
  let pA := rWrapAllVars [0, 1] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx
      (rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
        ctxA1.hns (rAndIntro rfl rfl ctxA1 h84
          (rIntroLe15 ctxA1 (.mul (binTerm 24) d5) (by simp [maxVarTerm, maxVarTerm_binTerm, d5]) (by decide) h42))))
  -- Part B1: `16384*ek ≤ w → w ≤ volA → 2*(8192*ek) ≤ volA`
  let w := Term.var 0; let ek := Term.var 1; let volA := Term.var 2
  let wa := Term.var 3; let ep := Term.var 4; let rhs := Term.var 5
  let conB1 := leFormW 15 (.mul (binTerm 2) (.mul (binTerm 8192) ek)) volA
  let inB1 := NNFForm.or (notLeFormW 11 w volA) conB1
  let ctxB0 := ringSideCtx.cons inB1 rfl
  let ctxB1 := ctxB0.cons (.neq (.add (.mul (binTerm 16384) ek) (.var 10)) w) rfl
  let ctxB1c := ctxB1.cons conB1 rfl
  let ctxB2 := ctxB1c.cons (.neq (.add w (.var 11)) volA) rfl
  let hB1_1 := rEqHyp ctxB2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hB1_2 := rEqHyp ctxB2 List.mem_cons_self
  let hB1Eq : RCert (.eq (.add (.mul (binTerm 2) (.mul (binTerm 8192) ek)) (.add (.var 10) (.var 11))) volA :: _) :=
    rEqTrans ctxB2 (rEqSymm ctxB2 (rAddAssoc ctxB2 (.mul (binTerm 2) (.mul (binTerm 8192) ek)) (.var 10) (.var 11)
        (by simp [maxVarTerm, maxVarTerm_binTerm, ek]) (by decide)))
      (rEqTrans ctxB2 (rAddCL ctxB2 (.var 11)
          (rEqTrans ctxB2 (rAddCL ctxB2 (.var 10)
            (rEqTrans ctxB2 (rEqSymm ctxB2 (rMulAssoc ctxB2 (binTerm 2) (binTerm 8192) ek (by decide) (by decide)))
              (rMulCL ctxB2 ek (rLiftRing rfl ctxB2 rEq_2_8192)))) hB1_1)) hB1_2)
  let pB1_2 : RCert (.neq (.add w (.var 11)) volA :: conB1 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB2.hns (rIntroLe15 ctxB2 (.add (.var 10) (.var 11))
        (by simp [maxVarTerm, maxVarTerm_binTerm, ek]) (by decide) hB1Eq)
  have h11_B1 : ∀ q ∈ conB1 :: _ :: _ :: ringCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [conB1, freeVarsNNF, termVars, ek, volA, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, ek, w, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [inB1, conB1, freeVarsNNF, termVars, w, volA, ek, termVars_binTerm]
        · exact ringCtx_freeVars_nil q ht 11
  let pB1_1 : RCert (.neq (.add (.mul (binTerm 16384) ek) (.var 10)) w :: inB1 :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB1.hns (rPackOr2 rfl rfl ctxB1 (rIntroNotLe ctxB1c 11 w volA h11_B1 (by decide) (by decide) pB1_2))
  have h10_B0 : ∀ q ∈ inB1 :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [inB1, conB1, freeVarsNNF, termVars, w, volA, ek, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 10
  let pB1 := rPackOr2 rfl rfl ringSideCtx (rIntroNotLe ctxB0 10 (.mul (binTerm 16384) ek) w h10_B0
    (by simp [maxVarTerm, maxVarTerm_binTerm, ek]) (by decide) pB1_1)
  -- Part B2: `0 < wa → wa < 4 * wa`
  let conB2 := ltFormW 15 wa (.mul (binTerm 4) wa)
  let ctxC0 := ringSideCtx.cons conB2 rfl
  let ctxC1 := ctxC0.cons (.neq (.add .zero (.succ (.var 10))) wa) rfl
  let hWaS : RCert (.eq (.succ (.var 10)) wa :: _) :=
    rEqTrans ctxC1 (rEqSymm ctxC1 (rAddZeroL ctxC1 (.succ (.var 10)))) (rEqHyp ctxC1 List.mem_cons_self)
  let h3wa : RCert (.eq (.succ (.add (.mul (binTerm 3) (.var 10)) (binTerm 2))) (.mul (binTerm 3) wa) :: _) :=
    rEqSymm ctxC1 (rEqTrans ctxC1 (rMulCR ctxC1 (binTerm 3) (rEqSymm ctxC1 hWaS))
      (rEqTrans ctxC1 (rMulSuccR ctxC1 (binTerm 3) (.var 10))
        (rEqTrans ctxC1 (rAddCR ctxC1 (.mul (binTerm 3) (.var 10)) (rEqSymm ctxC1 (rLiftRing rfl ctxC1 rEq_S2)))
          (rAddSuccR ctxC1 (.mul (binTerm 3) (.var 10)) (binTerm 2)))))
  let hB2Eq : RCert (.eq (.add wa (.succ (.add (.mul (binTerm 3) (.var 10)) (binTerm 2)))) (.mul (binTerm 4) wa) :: _) :=
    rEqTrans ctxC1 (rAddC ctxC1 (rEqSymm ctxC1 (rMulOneL ctxC1 wa)) h3wa)
      (rEqTrans ctxC1 (rEqSymm ctxC1 (rMulRDist ctxC1 (.succ .zero) (binTerm 3) wa (by decide) (by decide) (by decide)))
        (rMulCL ctxC1 wa (rLiftRing rfl ctxC1 rEq_1_3)))
  let pB2_1 : RCert (.neq (.add .zero (.succ (.var 10))) wa :: conB2 :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxC1.hns (rIntroLt15 ctxC1 (.add (.mul (binTerm 3) (.var 10)) (binTerm 2)) (by decide)
        (by simp [maxVarTerm, maxVarTerm_binTerm, wa]) hB2Eq)
  have h10_C0 : ∀ q ∈ conB2 :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [conB2, freeVarsNNF, termVars, wa, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 10
  let pB2 := rPackOr2 rfl rfl ringSideCtx (rIntroNotLt ctxC0 10 .zero wa h10_C0 (by decide) (by decide) pB2_1)
  -- Part B3: `32 * ep ≤ rhs → 4 * ep ≤ rhs`
  let conB3 := leFormW 15 (.mul (binTerm 4) ep) rhs
  let ctxD0 := ringSideCtx.cons conB3 rfl
  let ctxD1 := ctxD0.cons (.neq (.add (.mul (binTerm 32) ep) (.var 10)) rhs) rfl
  let hB3Eq : RCert (.eq (.add (.mul (binTerm 4) ep) (.add (.mul (binTerm 28) ep) (.var 10))) rhs :: _) :=
    rEqTrans ctxD1 (rEqSymm ctxD1 (rAddAssoc ctxD1 (.mul (binTerm 4) ep) (.mul (binTerm 28) ep) (.var 10)
        (by simp [maxVarTerm, maxVarTerm_binTerm, ep]) (by simp [maxVarTerm, maxVarTerm_binTerm, ep])))
      (rEqTrans ctxD1 (rAddCL ctxD1 (.var 10)
          (rEqTrans ctxD1 (rEqSymm ctxD1 (rMulRDist ctxD1 (binTerm 4) (binTerm 28) ep (by decide) (by decide) (by decide)))
            (rMulCL ctxD1 ep (rLiftRing rfl ctxD1 rEq_4_28))))
        (rEqHyp ctxD1 List.mem_cons_self))
  let pB3_1 : RCert (.neq (.add (.mul (binTerm 32) ep) (.var 10)) rhs :: conB3 :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxD1.hns (rIntroLe15 ctxD1 (.add (.mul (binTerm 28) ep) (.var 10))
        (by simp [maxVarTerm, maxVarTerm_binTerm, ep]) (by decide) hB3Eq)
  have h10_D0 : ∀ q ∈ conB3 :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [conB3, freeVarsNNF, termVars, ep, rhs, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 10
  let pB3 := rPackOr2 rfl rfl ringSideCtx (rIntroNotLe ctxD0 10 (.mul (binTerm 32) ep) rhs h10_D0
    (by simp [maxVarTerm, maxVarTerm_binTerm, ep]) (by decide) pB3_1)
  let pB := rWrapAllVars [0, 1, 2, 3, 4, 5] _ (by decide) rfl
    (rAndIntro rfl rfl ringSideCtx pB1 (rAndIntro rfl rfl ringSideCtx pB2 pB3))
  rAndIntro rfl rfl ringSideCtx pA pB

/-! ## Part 3: Block B — `Tree3E11D4LandedOverlapGeometry` (`S6`–`S7`) -/

/-- **S6 (`landedSupportMeetingForm`, `E11D4LandedOverlapGeometry.{meeting, size, pairGaps}`):**
    `(∀ baseU c1 c2, baseU ≤ c1 + c2 → c1 = 0 → c2 = 0 → ¬(0 < baseU))`
    `∧ (∀ dA r twopi eg, dA ≤ r * (twopi * eg) + twopi * eg → dA ≤ (twopi * (r + 1)) * eg)`. -/
def landedSupportMeetingForm : NNFForm :=
  let baseU := Term.var 0; let c1 := Term.var 1; let c2 := Term.var 2
  let dA := Term.var 0; let r := Term.var 1; let twopi := Term.var 2; let eg := Term.var 3
  .and
    (wrapAllVars [0, 1, 2]
      (.or (notLeFormW 10 baseU (.add c1 c2))
        (.or (.neq c1 .zero)
          (.or (.neq c2 .zero)
               (notLtFormW 11 .zero baseU)))))
    (wrapAllVars [0, 1, 2, 3]
      (.or (notLeFormW 10 dA (.add (.mul r (.mul twopi eg)) (.mul twopi eg)))
           (leFormW 15 dA (.mul (.mul twopi (.add r (.succ .zero))) eg))))

def rCertS6InRing : RCert (landedSupportMeetingForm :: ringCtx) :=
  -- Part A: `baseU ≤ c1 + c2 → c1 = 0 → c2 = 0 → ¬(0 < baseU)`
  let baseU := Term.var 0; let c1 := Term.var 1; let c2 := Term.var 2
  let in2 := NNFForm.or (.neq c2 .zero) (notLtFormW 11 .zero baseU)
  let in1 := NNFForm.or (.neq c1 .zero) in2
  let ctx0 := ringSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add baseU (.var 10)) (.add c1 c2)) rfl
  let ctx1i := ctx1.cons in2 rfl
  let ctx2 := ctx1i.cons (.neq c1 .zero) rfl
  let ctx2n := ctx2.cons (notLtFormW 11 .zero baseU) rfl
  let ctx3 := ctx2n.cons (.neq c2 .zero) rfl
  let ctx4 := ctx3.cons (.neq (.add .zero (.succ (.var 11))) baseU) rfl
  let hLe := rEqHyp ctx4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  let hC1 := rEqHyp ctx4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let hC2 := rEqHyp ctx4 (List.mem_cons_of_mem _ List.mem_cons_self)
  let hPos := rEqHyp ctx4 List.mem_cons_self
  let hZ0 : RCert (.eq (.succ (.add (.var 11) (.var 10))) .zero :: _) :=
    rEqTrans ctx4 (rEqSymm ctx4 (rAddSuccL ctx4 (.var 11) (.var 10) (by decide)))
      (rEqTrans ctx4 (rAddCL ctx4 (.var 10)
          (rEqTrans ctx4 (rEqSymm ctx4 (rAddZeroL ctx4 (.succ (.var 11)))) hPos))
        (rEqTrans ctx4 hLe
          (rEqTrans ctx4 (rAddC ctx4 hC1 hC2) (rAddZeroR ctx4 .zero))))
  let p4 : RCert (.neq (.add .zero (.succ (.var 11))) baseU :: _) :=
    rContraSuccZero ctx4 hZ0
  have h11_3 : ∀ q ∈ _ :: _ :: _ :: _ :: _ :: _ :: ringCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [freeVarsNNF, termVars, c2]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, baseU]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [freeVarsNNF, termVars, c1]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [in2, freeVarsNNF, termVars, c2, baseU]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [freeVarsNNF, termVars, baseU, c1, c2]
            · rcases List.mem_cons.mp h5 with rfl | ht
              · simp [in1, in2, freeVarsNNF, termVars, c1, c2, baseU]
              · exact ringCtx_freeVars_nil q ht 11
  let p3 : RCert (.neq c2 .zero :: notLtFormW 11 .zero baseU :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx3.hns (rIntroNotLt ctx3 11 .zero baseU h11_3 (by decide) (by decide) p4)
  let p2 : RCert (.neq c1 .zero :: in2 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (rPackOr2 rfl rfl ctx2 p3)
  let p1 : RCert (.neq (.add baseU (.var 10)) (.add c1 c2) :: in1 :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (rPackOr2 rfl rfl ctx1 p2)
  have h10_0 : ∀ q ∈ in1 :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, in2, freeVarsNNF, termVars, c1, c2, baseU]
    · exact ringCtx_freeVars_nil q ht 10
  let pA := rWrapAllVars [0, 1, 2] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx (rIntroNotLe ctx0 10 baseU (.add c1 c2) h10_0 (by decide) (by decide) p1))
  -- Part B: `dA ≤ r*(twopi*eg) + twopi*eg → dA ≤ (twopi*(r + 1))*eg`
  let dA := Term.var 0; let r := Term.var 1; let twopi := Term.var 2; let eg := Term.var 3
  let conB := leFormW 15 dA (.mul (.mul twopi (.add r (.succ .zero))) eg)
  let ctxB0 := ringSideCtx.cons conB rfl
  let ctxB1 := ctxB0.cons (.neq (.add dA (.var 10)) (.add (.mul r (.mul twopi eg)) (.mul twopi eg))) rfl
  let hFactor : RCert (.eq (.add (.mul r (.mul twopi eg)) (.mul twopi eg))
                           (.mul (.mul twopi (.add r (.succ .zero))) eg) :: _) :=
    rEqTrans ctxB1 (rAddC ctxB1
        (rEqTrans ctxB1 (rMulLeftComm ctxB1 r twopi eg (by decide) (by decide))
          (rEqSymm ctxB1 (rMulAssoc ctxB1 twopi r eg (by decide) (by decide))))
        (rMulCL ctxB1 eg (rEqSymm ctxB1 (rMulOneR ctxB1 twopi (by decide)))))
      (rEqTrans ctxB1 (rEqSymm ctxB1 (rMulRDist ctxB1 (.mul twopi r) (.mul twopi (.succ .zero)) eg
          (by decide) (by decide) (by decide)))
        (rMulCL ctxB1 eg (rEqSymm ctxB1 (rMulLDist ctxB1 twopi r (.succ .zero) (by decide) (by decide)))))
  let hBEq := rEqTrans ctxB1 (rEqHyp ctxB1 List.mem_cons_self) hFactor
  let pB1 : RCert (.neq (.add dA (.var 10)) (.add (.mul r (.mul twopi eg)) (.mul twopi eg)) :: conB :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB1.hns (rIntroLe15 ctxB1 (.var 10) (by decide) (by decide) hBEq)
  have h10_B0 : ∀ q ∈ conB :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [conB, freeVarsNNF, termVars, dA, twopi, r, eg]
    · exact ringCtx_freeVars_nil q ht 10
  let pB := rWrapAllVars [0, 1, 2, 3] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx (rIntroNotLe ctxB0 10 dA (.add (.mul r (.mul twopi eg)) (.mul twopi eg))
      h10_B0 (by decide) (by decide) pB1))
  rAndIntro rfl rfl ringSideCtx pA pB

/-- **S7 (`eventualZeroGapDecayForm`, `E11D4LandedOverlapGeometry.eventualZero`):**
    `∀ twopi r1 eg gap, twopi ≤ 8 → r1 ≤ 9 → 4 * gap ≤ (twopi * r1) * eg → ¬(72 * eg < 4 * gap)`. -/
def eventualZeroGapDecayForm : NNFForm :=
  let twopi := Term.var 0; let r1 := Term.var 1; let eg := Term.var 2; let gap := Term.var 3
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 10 twopi (binTerm 8))
      (.or (notLeFormW 11 r1 (binTerm 9))
        (.or (notLeFormW 12 (.mul (binTerm 4) gap) (.mul (.mul twopi r1) eg))
             (notLtFormW 13 (.mul (binTerm 72) eg) (.mul (binTerm 4) gap)))))

private def rCertS7Core {side : List NNFForm} (ctx : RCtx side)
    (h1 : RCert (.eq (.add (.var 0) (.var 10)) (binTerm 8) :: side))
    (h2 : RCert (.eq (.add (.var 1) (.var 11)) (binTerm 9) :: side))
    (h3 : RCert (.eq (.add (.mul (binTerm 4) (.var 3)) (.var 12)) (.mul (.mul (.var 0) (.var 1)) (.var 2)) :: side))
    (h4 : RCert (.eq (.add (.mul (binTerm 72) (.var 2)) (.succ (.var 13))) (.mul (binTerm 4) (.var 3)) :: side)) :
    RCert side :=
  let twopi := Term.var 0; let r1 := Term.var 1; let eg := Term.var 2; let gap := Term.var 3
  let wProd := Term.add (.mul twopi (.var 11)) (.mul (.var 10) (binTerm 9))
  let hProd : RCert (.eq (.add (.mul twopi r1) wProd) (binTerm 72) :: side) :=
    rEqTrans ctx (rMulLeEq ctx (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2)
      (rLiftRing rfl ctx rEq_8_9)
  let hLe72 : RCert (.eq (.add (.mul (binTerm 4) gap) (.add (.var 12) (.mul wProd eg)))
                         (.mul (binTerm 72) eg) :: side) :=
    rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx (.mul (binTerm 4) gap) (.var 12) (.mul wProd eg)
        (by simp [maxVarTerm, maxVarTerm_binTerm, gap]) (by decide)))
      (rEqTrans ctx (rAddCL ctx (.mul wProd eg) h3)
        (rEqTrans ctx (rEqSymm ctx (rMulRDist ctx (.mul twopi r1) wProd eg (by decide)
            (by simp [wProd, maxVarTerm, maxVarTerm_binTerm, twopi]) (by decide)))
          (rMulCL ctx eg hProd)))
  rContraLtLe ctx (by simp [maxVarTerm, maxVarTerm_binTerm]) (by decide)
    (by simp [wProd, maxVarTerm, maxVarTerm_binTerm, twopi, eg]) h4 hLe72

def rCertS7InRing : RCert (eventualZeroGapDecayForm :: ringCtx) :=
  let twopi := Term.var 0; let r1 := Term.var 1; let eg := Term.var 2; let gap := Term.var 3
  let concl := notLtFormW 13 (.mul (binTerm 72) eg) (.mul (binTerm 4) gap)
  let in2 := NNFForm.or (notLeFormW 12 (.mul (binTerm 4) gap) (.mul (.mul twopi r1) eg)) concl
  let in1 := NNFForm.or (notLeFormW 11 r1 (binTerm 9)) in2
  let ctx0 := ringSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add twopi (.var 10)) (binTerm 8)) rfl
  let ctx1i := ctx1.cons in2 rfl
  let ctx2 := ctx1i.cons (.neq (.add r1 (.var 11)) (binTerm 9)) rfl
  let ctx2c := ctx2.cons concl rfl
  let ctx3 := ctx2c.cons (.neq (.add (.mul (binTerm 4) gap) (.var 12)) (.mul (.mul twopi r1) eg)) rfl
  let ctx4 := ctx3.cons (.neq (.add (.mul (binTerm 72) eg) (.succ (.var 13))) (.mul (binTerm 4) gap)) rfl
  let h1 := rEqHyp ctx4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  let h2 := rEqHyp ctx4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let h3 := rEqHyp ctx4 (List.mem_cons_of_mem _ List.mem_cons_self)
  let h4 := rEqHyp ctx4 List.mem_cons_self
  let p4 : RCert (.neq (.add (.mul (binTerm 72) eg) (.succ (.var 13))) (.mul (binTerm 4) gap) :: _) :=
    rCertS7Core ctx4 h1 h2 h3 h4
  have h13_3 : ∀ q ∈ _ :: _ :: _ :: _ :: _ :: _ :: ringCtx, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1'
    · simp [freeVarsNNF, termVars, gap, twopi, r1, eg, termVars_binTerm]
    · rcases List.mem_cons.mp h1' with rfl | h2'
      · simp [concl, freeVarsNNF, termVars, eg, gap, termVars_binTerm]
      · rcases List.mem_cons.mp h2' with rfl | h3'
        · simp [freeVarsNNF, termVars, r1, termVars_binTerm]
        · rcases List.mem_cons.mp h3' with rfl | h4'
          · simp [in2, concl, freeVarsNNF, termVars, gap, twopi, r1, eg, termVars_binTerm]
          · rcases List.mem_cons.mp h4' with rfl | h5'
            · simp [freeVarsNNF, termVars, twopi, termVars_binTerm]
            · rcases List.mem_cons.mp h5' with rfl | ht
              · simp [in1, in2, concl, freeVarsNNF, termVars, gap, twopi, r1, eg, termVars_binTerm]
              · exact ringCtx_freeVars_nil q ht 13
  let p3 : RCert (.neq (.add (.mul (binTerm 4) gap) (.var 12)) (.mul (.mul twopi r1) eg) :: concl :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx3.hns (rIntroNotLt ctx3 13 (.mul (binTerm 72) eg) (.mul (binTerm 4) gap) h13_3
        (by simp [maxVarTerm, maxVarTerm_binTerm, eg]) (by simp [maxVarTerm, maxVarTerm_binTerm, gap]) p4)
  have h12_2c : ∀ q ∈ concl :: _ :: _ :: _ :: _ :: ringCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1'
    · simp [concl, freeVarsNNF, termVars, eg, gap, termVars_binTerm]
    · rcases List.mem_cons.mp h1' with rfl | h2'
      · simp [freeVarsNNF, termVars, r1, termVars_binTerm]
      · rcases List.mem_cons.mp h2' with rfl | h3'
        · simp [in2, concl, freeVarsNNF, termVars, gap, twopi, r1, eg, termVars_binTerm]
        · rcases List.mem_cons.mp h3' with rfl | h4'
          · simp [freeVarsNNF, termVars, twopi, termVars_binTerm]
          · rcases List.mem_cons.mp h4' with rfl | ht
            · simp [in1, in2, concl, freeVarsNNF, termVars, gap, twopi, r1, eg, termVars_binTerm]
            · exact ringCtx_freeVars_nil q ht 12
  let p2 : RCert (.neq (.add r1 (.var 11)) (binTerm 9) :: in2 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (rPackOr2 rfl rfl ctx2 (rIntroNotLe ctx2c 12 (.mul (binTerm 4) gap) (.mul (.mul twopi r1) eg) h12_2c
        (by simp [maxVarTerm, maxVarTerm_binTerm, gap]) (by decide) p3))
  have h11_1i : ∀ q ∈ in2 :: _ :: _ :: ringCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1'
    · simp [in2, concl, freeVarsNNF, termVars, gap, twopi, r1, eg, termVars_binTerm]
    · rcases List.mem_cons.mp h1' with rfl | h2'
      · simp [freeVarsNNF, termVars, twopi, termVars_binTerm]
      · rcases List.mem_cons.mp h2' with rfl | ht
        · simp [in1, in2, concl, freeVarsNNF, termVars, gap, twopi, r1, eg, termVars_binTerm]
        · exact ringCtx_freeVars_nil q ht 11
  let p1 : RCert (.neq (.add twopi (.var 10)) (binTerm 8) :: in1 :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (rPackOr2 rfl rfl ctx1 (rIntroNotLe ctx1i 11 r1 (binTerm 9) h11_1i (by decide) (by decide) p2))
  have h10_0 : ∀ q ∈ in1 :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, in2, concl, freeVarsNNF, termVars, gap, twopi, r1, eg, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 10
  rWrapAllVars [0, 1, 2, 3] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx (rIntroNotLe ctx0 10 twopi (binTerm 8) h10_0 (by decide) (by decide) p1))

/-! ## Part 4: Block C — `Tree3E11D4RepeatedReceiverAlgebra` & `MatchedTurnSlope` (`S8`–`S10`) -/

/-- Semiring helper: `(x + y) * (x + y) = (x * x + y * y) + 2 * (x * y)`. -/
private def rSqAdd {side : List NNFForm} (ctx : RCtx side) (x y : Term)
    (hx : maxVarTerm x < 20) (hy : maxVarTerm y < 20) :
    RCert (.eq (.mul (.add x y) (.add x y))
               (.add (.add (.mul x x) (.mul y y)) (.mul (binTerm 2) (.mul x y))) :: side) :=
  have hxx : maxVarTerm (.mul x x) < 20 := by simp [maxVarTerm]; omega
  have hxy : maxVarTerm (.mul x y) < 20 := by simp [maxVarTerm]; omega
  have hyx : maxVarTerm (.mul y x) < 20 := by simp [maxVarTerm]; omega
  let hExpand : RCert (.eq (.mul (.add x y) (.add x y))
                           (.add (.add (.mul x x) (.mul x y)) (.add (.mul y x) (.mul y y))) :: side) :=
    rEqTrans ctx (rMulRDist ctx x y (.add x y) hx hy (by simp [maxVarTerm]; omega))
      (rAddC ctx (rMulLDist ctx x x y hx hx) (rMulLDist ctx y x y hy hx))
  let h2xy : RCert (.eq (.add (.mul x y) (.mul y x)) (.mul (binTerm 2) (.mul x y)) :: side) :=
    rEqTrans ctx (rAddC ctx (rEqSymm ctx (rMulOneL ctx (.mul x y)))
        (rEqTrans ctx (rMulComm ctx y x hy) (rEqSymm ctx (rMulOneL ctx (.mul x y)))))
      (rEqTrans ctx (rEqSymm ctx (rMulRDist ctx (.succ .zero) (.succ .zero) (.mul x y) (by decide) (by decide) hxy))
        (rMulCL ctx (.mul x y) (rLiftRing rfl ctx rEq_1_1)))
  rEqTrans ctx hExpand
    (rEqTrans ctx (rAddCR ctx (.add (.mul x x) (.mul x y)) (rAddComm ctx (.mul y x) (.mul y y) hyx))
      (rEqTrans ctx (rAddFourMid ctx (.mul x x) (.mul x y) (.mul y y) (.mul y x) hxx hxy
          (by simp [maxVarTerm]; omega))
        (rAddCR ctx (.add (.mul x x) (.mul y y)) h2xy)))

/-- **S8 (`repeatedReceiverPolarizationAndRectForm`, `E11D4RepeatedReceiverAlgebra.{rectangle, approxInner, quarterObstruction}`):**
    Lagrange identity at `a*d = b*c` + inscribed rectangle diagonal identity + 4-corner polarization bound `d ≤ 4 * E`. -/
def repeatedReceiverPolarizationAndRectForm : NNFForm :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3
  let z1 := Term.var 0; let z2 := Term.var 1; let v1 := Term.var 2; let v2 := Term.var 3
  let h1 := Term.var 4; let h2 := Term.var 5; let u := Term.var 6
  let dd := Term.var 0; let e0 := Term.var 1; let e1 := Term.var 2
  let e2 := Term.var 3; let e3 := Term.var 4; let e := Term.var 5
  .and
    (wrapAllVars [0, 1, 2, 3]
      (.or (.neq (.mul a d) (.mul b c))
           (.eq (.mul (.add (.mul a a) (.mul b b)) (.add (.mul c c) (.mul d d)))
                (.mul (.add (.mul a c) (.mul b d)) (.add (.mul a c) (.mul b d))))))
    (.and
      (wrapAllVars [0, 1, 2, 3, 4, 5, 6]
        (.or (.neq (.mul (binTerm 2) z1) (.add v1 h1))
          (.or (.neq (.mul (binTerm 2) z2) (.add v2 h2))
            (.or (.neq (.add (.mul z1 z1) (.mul z2 z2)) u)
                 (.eq (.add (.add (.add (.mul v1 v1) (.mul v2 v2)) (.add (.mul h1 h1) (.mul h2 h2)))
                            (.mul (binTerm 2) (.add (.mul v1 h1) (.mul v2 h2))))
                      (.mul (binTerm 4) u))))))
      (wrapAllVars [0, 1, 2, 3, 4, 5]
        (.or (notLeFormW 10 dd (.add (.add e0 e1) (.add e2 e3)))
          (.or (notLeFormW 11 e0 e)
            (.or (notLeFormW 12 e1 e)
              (.or (notLeFormW 13 e2 e)
                (.or (notLeFormW 14 e3 e)
                     (leFormW 15 dd (.mul (binTerm 4) e)))))))))

private def rCertS8Part1Core {side : List NNFForm} (ctx : RCtx side)
    (hDet : RCert (.eq (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)) :: side)) :
    RCert (.eq (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                     (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
               (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
                     (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))) :: side) :=
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3
  let rMulQuad (x y p q : Term) (hx : maxVarTerm x < 20) (hy : maxVarTerm y < 20)
      (hp : maxVarTerm p < 20) :
      RCert (.eq (.mul (.mul x y) (.mul p q)) (.mul (.mul x p) (.mul y q)) :: side) :=
    rEqTrans ctx (rMulAssoc ctx x y (.mul p q) hx hy)
      (rEqTrans ctx (rMulCR ctx x (rMulLeftComm ctx y p q hy hp))
        (rEqSymm ctx (rMulAssoc ctx x p (.mul y q) hx hp)))
  let hLHS : RCert (.eq (.mul (.add (.mul a a) (.mul b b)) (.add (.mul c c) (.mul d d)))
                        (.add (.add (.mul (.mul a a) (.mul c c)) (.mul (.mul a a) (.mul d d)))
                              (.add (.mul (.mul b b) (.mul c c)) (.mul (.mul b b) (.mul d d)))) :: side) :=
    rEqTrans ctx (rMulRDist ctx (.mul a a) (.mul b b) (.add (.mul c c) (.mul d d)) (by decide) (by decide) (by decide))
      (rAddC ctx (rMulLDist ctx (.mul a a) (.mul c c) (.mul d d) (by decide) (by decide))
                 (rMulLDist ctx (.mul b b) (.mul c c) (.mul d d) (by decide) (by decide)))
  let hAD : RCert (.eq (.mul (.mul a a) (.mul d d)) (.mul (.mul a c) (.mul b d)) :: side) :=
    rEqTrans ctx (rMulQuad a a d d (by decide) (by decide) (by decide))
      (rEqTrans ctx (rMulCR ctx (.mul a d) hDet)
        (rEqTrans ctx (rMulQuad a d b c (by decide) (by decide) (by decide))
          (rEqTrans ctx (rMulCR ctx (.mul a b) (rMulComm ctx d c (by decide)))
            (rMulQuad a b c d (by decide) (by decide) (by decide)))))
  let hBC : RCert (.eq (.mul (.mul b b) (.mul c c)) (.mul (.mul b d) (.mul a c)) :: side) :=
    rEqTrans ctx (rMulQuad b b c c (by decide) (by decide) (by decide))
      (rEqTrans ctx (rMulCR ctx (.mul b c) (rEqSymm ctx hDet))
        (rEqTrans ctx (rMulQuad b c a d (by decide) (by decide) (by decide))
          (rEqTrans ctx (rMulCR ctx (.mul b a) (rMulComm ctx c d (by decide)))
            (rMulQuad b a d c (by decide) (by decide) (by decide)))))
  let hRHS : RCert (.eq (.mul (.add (.mul a c) (.mul b d)) (.add (.mul a c) (.mul b d)))
                        (.add (.add (.mul (.mul a c) (.mul a c)) (.mul (.mul a c) (.mul b d)))
                              (.add (.mul (.mul b d) (.mul a c)) (.mul (.mul b d) (.mul b d)))) :: side) :=
    rEqTrans ctx (rMulRDist ctx (.mul a c) (.mul b d) (.add (.mul a c) (.mul b d)) (by decide) (by decide) (by decide))
      (rAddC ctx (rMulLDist ctx (.mul a c) (.mul a c) (.mul b d) (by decide) (by decide))
                 (rMulLDist ctx (.mul b d) (.mul a c) (.mul b d) (by decide) (by decide)))
  rEqTrans ctx hLHS
    (rEqTrans ctx (rAddC ctx (rAddC ctx (rMulQuad a a c c (by decide) (by decide) (by decide)) hAD)
                              (rAddC ctx hBC (rMulQuad b b d d (by decide) (by decide) (by decide))))
      (rEqSymm ctx hRHS))

private def rCertS8Part2Core {side : List NNFForm} (ctx : RCtx side)
    (h1 : RCert (.eq (.mul (binTerm 2) (.var 0)) (.add (.var 2) (.var 4)) :: side))
    (h2 : RCert (.eq (.mul (binTerm 2) (.var 1)) (.add (.var 3) (.var 5)) :: side))
    (h3 : RCert (.eq (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 6) :: side)) :
    RCert (.eq (.add (.add (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))
                           (.add (.mul (.var 4) (.var 4)) (.mul (.var 5) (.var 5))))
                     (.mul (binTerm 2) (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))))
               (.mul (binTerm 4) (.var 6)) :: side) :=
  let z1 := Term.var 0; let z2 := Term.var 1; let v1 := Term.var 2; let v2 := Term.var 3
  let h1t := Term.var 4; let h2t := Term.var 5; let u := Term.var 6; let t2 := binTerm 2
  let hSq2 (z : Term) (hz : maxVarTerm z < 20) :
      RCert (.eq (.mul (.mul t2 z) (.mul t2 z)) (.mul (binTerm 4) (.mul z z)) :: side) :=
    rEqTrans ctx (rMulAssoc ctx t2 z (.mul t2 z) (by decide) hz)
      (rEqTrans ctx (rMulCR ctx t2 (rMulLeftComm ctx z t2 z hz (by decide)))
        (rEqTrans ctx (rEqSymm ctx (rMulAssoc ctx t2 t2 (.mul z z) (by decide) (by decide)))
          (rMulCL ctx (.mul z z) (rLiftRing rfl ctx rEq_2_2))))
  let hSumSq : RCert (.eq (.add (.mul (.add v1 h1t) (.add v1 h1t)) (.mul (.add v2 h2t) (.add v2 h2t)))
                          (.mul (binTerm 4) u) :: side) :=
    rEqTrans ctx (rAddC ctx (rMulC ctx (rEqSymm ctx h1) (rEqSymm ctx h1))
                            (rMulC ctx (rEqSymm ctx h2) (rEqSymm ctx h2)))
      (rEqTrans ctx (rAddC ctx (hSq2 z1 (by decide)) (hSq2 z2 (by decide)))
        (rEqTrans ctx (rEqSymm ctx (rMulLDist ctx (binTerm 4) (.mul z1 z1) (.mul z2 z2) (by decide) (by decide)))
          (rMulCR ctx (binTerm 4) h3)))
  let hExpand : RCert (.eq (.add (.mul (.add v1 h1t) (.add v1 h1t)) (.mul (.add v2 h2t) (.add v2 h2t)))
                           (.add (.add (.add (.mul v1 v1) (.mul v2 v2)) (.add (.mul h1t h1t) (.mul h2t h2t)))
                                 (.mul t2 (.add (.mul v1 h1t) (.mul v2 h2t)))) :: side) :=
    rEqTrans ctx (rAddC ctx (rSqAdd ctx v1 h1t (by decide) (by decide))
                            (rSqAdd ctx v2 h2t (by decide) (by decide)))
      (rEqTrans ctx (rAddFourMid ctx (.add (.mul v1 v1) (.mul h1t h1t)) (.mul t2 (.mul v1 h1t))
          (.add (.mul v2 v2) (.mul h2t h2t)) (.mul t2 (.mul v2 h2t)) (by decide) (by decide) (by decide))
        (rAddC ctx (rAddFourMid ctx (.mul v1 v1) (.mul h1t h1t) (.mul v2 v2) (.mul h2t h2t)
            (by decide) (by decide) (by decide))
          (rEqSymm ctx (rMulLDist ctx t2 (.mul v1 h1t) (.mul v2 h2t) (by decide) (by decide)))))
  rEqTrans ctx (rEqSymm ctx hExpand) hSumSq

private def rCertS8Part3Core {side : List NNFForm} (ctx : RCtx side)
    (hD : RCert (.eq (.add (.var 0) (.var 10)) (.add (.add (.var 1) (.var 2)) (.add (.var 3) (.var 4))) :: side))
    (h0 : RCert (.eq (.add (.var 1) (.var 11)) (.var 5) :: side))
    (h1 : RCert (.eq (.add (.var 2) (.var 12)) (.var 5) :: side))
    (h2 : RCert (.eq (.add (.var 3) (.var 13)) (.var 5) :: side))
    (h3 : RCert (.eq (.add (.var 4) (.var 14)) (.var 5) :: side)) :
    RCert (leFormW 15 (.var 0) (.mul (binTerm 4) (.var 5)) :: side) :=
  let e := Term.var 5
  let h01 : RCert (.eq (.add (.add (.var 1) (.var 2)) (.add (.var 11) (.var 12))) (.mul (binTerm 2) e) :: side) :=
    rEqTrans ctx (rAddFourMid ctx (.var 1) (.var 2) (.var 11) (.var 12) (by decide) (by decide) (by decide))
      (rEqTrans ctx (rAddC ctx h0 h1)
        (rEqTrans ctx (rAddC ctx (rEqSymm ctx (rMulOneL ctx e)) (rEqSymm ctx (rMulOneL ctx e)))
          (rEqTrans ctx (rEqSymm ctx (rMulRDist ctx (.succ .zero) (.succ .zero) e (by decide) (by decide) (by decide)))
            (rMulCL ctx e (rLiftRing rfl ctx rEq_1_1)))))
  let h23 : RCert (.eq (.add (.add (.var 3) (.var 4)) (.add (.var 13) (.var 14))) (.mul (binTerm 2) e) :: side) :=
    rEqTrans ctx (rAddFourMid ctx (.var 3) (.var 4) (.var 13) (.var 14) (by decide) (by decide) (by decide))
      (rEqTrans ctx (rAddC ctx h2 h3)
        (rEqTrans ctx (rAddC ctx (rEqSymm ctx (rMulOneL ctx e)) (rEqSymm ctx (rMulOneL ctx e)))
          (rEqTrans ctx (rEqSymm ctx (rMulRDist ctx (.succ .zero) (.succ .zero) e (by decide) (by decide) (by decide)))
            (rMulCL ctx e (rLiftRing rfl ctx rEq_1_1)))))
  let w4 := Term.add (.add (.var 11) (.var 12)) (.add (.var 13) (.var 14))
  let hSum : RCert (.eq (.add (.add (.add (.var 1) (.var 2)) (.add (.var 3) (.var 4))) w4)
                        (.mul (binTerm 4) e) :: side) :=
    rEqTrans ctx (rAddFourMid ctx (.add (.var 1) (.var 2)) (.add (.var 3) (.var 4))
        (.add (.var 11) (.var 12)) (.add (.var 13) (.var 14)) (by decide) (by decide) (by decide))
      (rEqTrans ctx (rAddC ctx h01 h23)
        (rEqTrans ctx (rEqSymm ctx (rMulRDist ctx (binTerm 2) (binTerm 2) e (by decide) (by decide) (by decide)))
          (rMulCL ctx e (rLiftRing rfl ctx rEq_2_2_add))))
  let hEq : RCert (.eq (.add (.var 0) (.add (.var 10) w4)) (.mul (binTerm 4) e) :: side) :=
    rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx (.var 0) (.var 10) w4 (by decide) (by decide)))
      (rEqTrans ctx (rAddCL ctx w4 hD) hSum)
  rIntroLe15 ctx (.add (.var 10) w4) (by decide) (by simp [maxVarTerm, maxVarTerm_binTerm]) hEq

def rCertS8InRing : RCert (repeatedReceiverPolarizationAndRectForm :: ringCtx) :=
  -- Part 1
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2; let d := Term.var 3
  let eq1 := NNFForm.eq (.mul (.add (.mul a a) (.mul b b)) (.add (.mul c c) (.mul d d)))
                        (.mul (.add (.mul a c) (.mul b d)) (.add (.mul a c) (.mul b d)))
  let ctxA0 := ringSideCtx.cons eq1 rfl
  let ctxA1 := ctxA0.cons (.neq (.mul a d) (.mul b c)) rfl
  let pPart1 := rWrapAllVars [0, 1, 2, 3] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx
      (rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
        ctxA1.hns (rCertS8Part1Core ctxA1 (rEqHyp ctxA1 List.mem_cons_self))))
  -- Part 2
  let z1 := Term.var 0; let z2 := Term.var 1; let v1 := Term.var 2; let v2 := Term.var 3
  let h1 := Term.var 4; let h2 := Term.var 5; let u := Term.var 6
  let eq2 := NNFForm.eq (.add (.add (.add (.mul v1 v1) (.mul v2 v2)) (.add (.mul h1 h1) (.mul h2 h2)))
                              (.mul (binTerm 2) (.add (.mul v1 h1) (.mul v2 h2))))
                        (.mul (binTerm 4) u)
  let inB2 := NNFForm.or (.neq (.add (.mul z1 z1) (.mul z2 z2)) u) eq2
  let inB1 := NNFForm.or (.neq (.mul (binTerm 2) z2) (.add v2 h2)) inB2
  let ctxB0 := ringSideCtx.cons inB1 rfl
  let ctxB1 := ctxB0.cons (.neq (.mul (binTerm 2) z1) (.add v1 h1)) rfl
  let ctxB1i := ctxB1.cons inB2 rfl
  let ctxB2 := ctxB1i.cons (.neq (.mul (binTerm 2) z2) (.add v2 h2)) rfl
  let ctxB2e := ctxB2.cons eq2 rfl
  let ctxB3 := ctxB2e.cons (.neq (.add (.mul z1 z1) (.mul z2 z2)) u) rfl
  let hB1 := rEqHyp ctxB3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hB2 := rEqHyp ctxB3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hB3 := rEqHyp ctxB3 List.mem_cons_self
  let pB3 : RCert (.neq (.add (.mul z1 z1) (.mul z2 z2)) u :: eq2 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB3.hns (rCertS8Part2Core ctxB3 hB1 hB2 hB3)
  let pB2 : RCert (.neq (.mul (binTerm 2) z2) (.add v2 h2) :: inB2 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB2.hns (rPackOr2 rfl rfl ctxB2 pB3)
  let pB1 : RCert (.neq (.mul (binTerm 2) z1) (.add v1 h1) :: inB1 :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxB1.hns (rPackOr2 rfl rfl ctxB1 pB2)
  let pPart2 := rWrapAllVars [0, 1, 2, 3, 4, 5, 6] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx pB1)
  -- Part 3: 4-corner bound `d ≤ 4 * E`
  let dd := Term.var 0; let e0 := Term.var 1; let e1 := Term.var 2
  let e2 := Term.var 3; let e3 := Term.var 4; let e := Term.var 5
  let con3 := leFormW 15 dd (.mul (binTerm 4) e)
  let inC4 := NNFForm.or (notLeFormW 14 e3 e) con3
  let inC3 := NNFForm.or (notLeFormW 13 e2 e) inC4
  let inC2 := NNFForm.or (notLeFormW 12 e1 e) inC3
  let inC1 := NNFForm.or (notLeFormW 11 e0 e) inC2
  let ctxC0 := ringSideCtx.cons inC1 rfl
  let ctxC1 := ctxC0.cons (.neq (.add dd (.var 10)) (.add (.add e0 e1) (.add e2 e3))) rfl
  let ctxC1i := ctxC1.cons inC2 rfl
  let ctxC2 := ctxC1i.cons (.neq (.add e0 (.var 11)) e) rfl
  let ctxC2i := ctxC2.cons inC3 rfl
  let ctxC3 := ctxC2i.cons (.neq (.add e1 (.var 12)) e) rfl
  let ctxC3i := ctxC3.cons inC4 rfl
  let ctxC4 := ctxC3i.cons (.neq (.add e2 (.var 13)) e) rfl
  let ctxC4c := ctxC4.cons con3 rfl
  let ctxC5 := ctxC4c.cons (.neq (.add e3 (.var 14)) e) rfl
  let hD := rEqHyp ctxC5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  let h0 := rEqHyp ctxC5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  let h1 := rEqHyp ctxC5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let h2 := rEqHyp ctxC5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let h3 := rEqHyp ctxC5 List.mem_cons_self
  let pC5 : RCert (.neq (.add e3 (.var 14)) e :: con3 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxC5.hns (rCertS8Part3Core ctxC5 hD h0 h1 h2 h3)
  have h14_C : ∀ q ∈ con3 :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: ringCtx, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1'
    · simp [con3, freeVarsNNF, termVars, dd, e, termVars_binTerm]
    · rcases List.mem_cons.mp h1' with rfl | h2'
      · simp [freeVarsNNF, termVars, e2, e]
      · rcases List.mem_cons.mp h2' with rfl | h3'
        · simp [inC4, con3, freeVarsNNF, termVars, e3, e, dd, termVars_binTerm]
        · rcases List.mem_cons.mp h3' with rfl | h4'
          · simp [freeVarsNNF, termVars, e1, e]
          · rcases List.mem_cons.mp h4' with rfl | h5'
            · simp [inC3, inC4, con3, freeVarsNNF, termVars, e2, e3, e, dd, termVars_binTerm]
            · rcases List.mem_cons.mp h5' with rfl | h6'
              · simp [freeVarsNNF, termVars, e0, e]
              · rcases List.mem_cons.mp h6' with rfl | h7'
                · simp [inC2, inC3, inC4, con3, freeVarsNNF, termVars, e1, e2, e3, e, dd, termVars_binTerm]
                · rcases List.mem_cons.mp h7' with rfl | h8'
                  · simp [freeVarsNNF, termVars, dd, e0, e1, e2, e3]
                  · rcases List.mem_cons.mp h8' with rfl | ht
                    · simp [inC1, inC2, inC3, inC4, con3, freeVarsNNF, termVars, e0, e1, e2, e3, e, dd, termVars_binTerm]
                    · exact ringCtx_freeVars_nil q ht 14
  let pC4 : RCert (.neq (.add e2 (.var 13)) e :: inC4 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxC4.hns (rPackOr2 rfl rfl ctxC4 (rIntroNotLe ctxC4c 14 e3 e h14_C (by decide) (by decide) pC5))
  have h13_C : ∀ q ∈ inC4 :: _ :: _ :: _ :: _ :: _ :: _ :: ringCtx, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1'
    · simp [inC4, con3, freeVarsNNF, termVars, e3, e, dd, termVars_binTerm]
    · rcases List.mem_cons.mp h1' with rfl | h2'
      · simp [freeVarsNNF, termVars, e1, e]
      · rcases List.mem_cons.mp h2' with rfl | h3'
        · simp [inC3, inC4, con3, freeVarsNNF, termVars, e2, e3, e, dd, termVars_binTerm]
        · rcases List.mem_cons.mp h3' with rfl | h4'
          · simp [freeVarsNNF, termVars, e0, e]
          · rcases List.mem_cons.mp h4' with rfl | h5'
            · simp [inC2, inC3, inC4, con3, freeVarsNNF, termVars, e1, e2, e3, e, dd, termVars_binTerm]
            · rcases List.mem_cons.mp h5' with rfl | h6'
              · simp [freeVarsNNF, termVars, dd, e0, e1, e2, e3]
              · rcases List.mem_cons.mp h6' with rfl | ht
                · simp [inC1, inC2, inC3, inC4, con3, freeVarsNNF, termVars, e0, e1, e2, e3, e, dd, termVars_binTerm]
                · exact ringCtx_freeVars_nil q ht 13
  let pC3 : RCert (.neq (.add e1 (.var 12)) e :: inC3 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxC3.hns (rPackOr2 rfl rfl ctxC3 (rIntroNotLe ctxC3i 13 e2 e h13_C (by decide) (by decide) pC4))
  have h12_C : ∀ q ∈ inC3 :: _ :: _ :: _ :: _ :: ringCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1'
    · simp [inC3, inC4, con3, freeVarsNNF, termVars, e2, e3, e, dd, termVars_binTerm]
    · rcases List.mem_cons.mp h1' with rfl | h2'
      · simp [freeVarsNNF, termVars, e0, e]
      · rcases List.mem_cons.mp h2' with rfl | h3'
        · simp [inC2, inC3, inC4, con3, freeVarsNNF, termVars, e1, e2, e3, e, dd, termVars_binTerm]
        · rcases List.mem_cons.mp h3' with rfl | h4'
          · simp [freeVarsNNF, termVars, dd, e0, e1, e2, e3]
          · rcases List.mem_cons.mp h4' with rfl | ht
            · simp [inC1, inC2, inC3, inC4, con3, freeVarsNNF, termVars, e0, e1, e2, e3, e, dd, termVars_binTerm]
            · exact ringCtx_freeVars_nil q ht 12
  let pC2 : RCert (.neq (.add e0 (.var 11)) e :: inC2 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxC2.hns (rPackOr2 rfl rfl ctxC2 (rIntroNotLe ctxC2i 12 e1 e h12_C (by decide) (by decide) pC3))
  have h11_C : ∀ q ∈ inC2 :: _ :: _ :: ringCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1'
    · simp [inC2, inC3, inC4, con3, freeVarsNNF, termVars, e1, e2, e3, e, dd, termVars_binTerm]
    · rcases List.mem_cons.mp h1' with rfl | h2'
      · simp [freeVarsNNF, termVars, dd, e0, e1, e2, e3]
      · rcases List.mem_cons.mp h2' with rfl | ht
        · simp [inC1, inC2, inC3, inC4, con3, freeVarsNNF, termVars, e0, e1, e2, e3, e, dd, termVars_binTerm]
        · exact ringCtx_freeVars_nil q ht 11
  let pC1 : RCert (.neq (.add dd (.var 10)) (.add (.add e0 e1) (.add e2 e3)) :: inC1 :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctxC1.hns (rPackOr2 rfl rfl ctxC1 (rIntroNotLe ctxC1i 11 e0 e h11_C (by decide) (by decide) pC2))
  have h10_C : ∀ q ∈ inC1 :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [inC1, inC2, inC3, inC4, con3, freeVarsNNF, termVars, e0, e1, e2, e3, e, dd, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 10
  let pPart3 := rWrapAllVars [0, 1, 2, 3, 4, 5] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx (rIntroNotLe ctxC0 10 dd (.add (.add e0 e1) (.add e2 e3)) h10_C (by decide) (by decide) pC1))
  rAndIntro rfl rfl ringSideCtx pPart1 (rAndIntro rfl rfl ringSideCtx pPart2 pPart3)

/-- **S9 (`unitPerturbationResidualForm`, `E11D4RepeatedReceiverAlgebra.residual`):**
    `∀ dx dy s1 s2 R U d, dx ≤ R → dy ≤ R → R ≤ U → s1 ≤ dx + 2 * U → s2 ≤ dy + 2 * U → d ≤ s1 * dx + s2 * dy → d ≤ (6 * U) * R`. -/
def unitPerturbationResidualForm : NNFForm :=
  let dx := Term.var 0; let dy := Term.var 1; let s1 := Term.var 2; let s2 := Term.var 3
  let r := Term.var 4; let u := Term.var 5; let d := Term.var 6
  wrapAllVars [0, 1, 2, 3, 4, 5, 6]
    (.or (notLeFormW 10 dx r)
      (.or (notLeFormW 11 dy r)
        (.or (notLeFormW 12 r u)
          (.or (notLeFormW 13 s1 (.add dx (.mul (binTerm 2) u)))
            (.or (notLeFormW 14 s2 (.add dy (.mul (binTerm 2) u)))
              (.or (notLeFormW 16 d (.add (.mul s1 dx) (.mul s2 dy)))
                   (leFormW 15 d (.mul (.mul (binTerm 6) u) r))))))))

private def rCertS9Core {side : List NNFForm} (ctx : RCtx side)
    (hDx : RCert (.eq (.add (.var 0) (.var 10)) (.var 4) :: side))
    (hDy : RCert (.eq (.add (.var 1) (.var 11)) (.var 4) :: side))
    (hRU : RCert (.eq (.add (.var 4) (.var 12)) (.var 5) :: side))
    (hS1 : RCert (.eq (.add (.var 2) (.var 13)) (.add (.var 0) (.mul (binTerm 2) (.var 5))) :: side))
    (hS2 : RCert (.eq (.add (.var 3) (.var 14)) (.add (.var 1) (.mul (binTerm 2) (.var 5))) :: side))
    (hD : RCert (.eq (.add (.var 6) (.var 16)) (.add (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1))) :: side)) :
    RCert (leFormW 15 (.var 6) (.mul (.mul (binTerm 6) (.var 5)) (.var 4)) :: side) :=
  let dx := Term.var 0; let dy := Term.var 1; let s1 := Term.var 2; let s2 := Term.var 3
  let r := Term.var 4; let u := Term.var 5; let d := Term.var 6
  let h3U : RCert (.eq (.add u (.mul (binTerm 2) u)) (.mul (binTerm 3) u) :: side) :=
    rEqTrans ctx (rAddCL ctx (.mul (binTerm 2) u) (rEqSymm ctx (rMulOneL ctx u)))
      (rEqTrans ctx (rEqSymm ctx (rMulRDist ctx (.succ .zero) (binTerm 2) u (by decide) (by decide) (by decide)))
        (rMulCL ctx u (rLiftRing rfl ctx rEq_1_2)))
  let wS1 := Term.add (.var 13) (.add (.var 10) (.var 12))
  let hS1Le : RCert (.eq (.add s1 wS1) (.mul (binTerm 3) u) :: side) :=
    rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx s1 (.var 13) (.add (.var 10) (.var 12)) (by decide) (by decide)))
      (rEqTrans ctx (rAddCL ctx (.add (.var 10) (.var 12)) hS1)
        (rEqTrans ctx (rAddAssoc ctx dx (.mul (binTerm 2) u) (.add (.var 10) (.var 12)) (by decide) (by decide))
          (rEqTrans ctx (rAddCR ctx dx (rAddComm ctx (.mul (binTerm 2) u) (.add (.var 10) (.var 12)) (by decide)))
            (rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx dx (.add (.var 10) (.var 12)) (.mul (binTerm 2) u) (by decide) (by decide)))
              (rEqTrans ctx (rAddCL ctx (.mul (binTerm 2) u)
                  (rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx dx (.var 10) (.var 12) (by decide) (by decide)))
                    (rEqTrans ctx (rAddCL ctx (.var 12) hDx) hRU))) h3U)))))
  let wS2 := Term.add (.var 14) (.add (.var 11) (.var 12))
  let hS2Le : RCert (.eq (.add s2 wS2) (.mul (binTerm 3) u) :: side) :=
    rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx s2 (.var 14) (.add (.var 11) (.var 12)) (by decide) (by decide)))
      (rEqTrans ctx (rAddCL ctx (.add (.var 11) (.var 12)) hS2)
        (rEqTrans ctx (rAddAssoc ctx dy (.mul (binTerm 2) u) (.add (.var 11) (.var 12)) (by decide) (by decide))
          (rEqTrans ctx (rAddCR ctx dy (rAddComm ctx (.mul (binTerm 2) u) (.add (.var 11) (.var 12)) (by decide)))
            (rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx dy (.add (.var 11) (.var 12)) (.mul (binTerm 2) u) (by decide) (by decide)))
              (rEqTrans ctx (rAddCL ctx (.mul (binTerm 2) u)
                  (rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx dy (.var 11) (.var 12) (by decide) (by decide)))
                    (rEqTrans ctx (rAddCL ctx (.var 12) hDy) hRU))) h3U)))))
  let wP1 := Term.add (.mul s1 (.var 10)) (.mul wS1 r)
  let hP1 : RCert (.eq (.add (.mul s1 dx) wP1) (.mul (.mul (binTerm 3) u) r) :: side) :=
    rMulLeEq ctx (by decide) (by decide) (by decide) (by decide) (by decide) hS1Le hDx
  let wP2 := Term.add (.mul s2 (.var 11)) (.mul wS2 r)
  let hP2 : RCert (.eq (.add (.mul s2 dy) wP2) (.mul (.mul (binTerm 3) u) r) :: side) :=
    rMulLeEq ctx (by decide) (by decide) (by decide) (by decide) (by decide) hS2Le hDy
  let h6UR : RCert (.eq (.add (.mul (.mul (binTerm 3) u) r) (.mul (.mul (binTerm 3) u) r))
                        (.mul (.mul (binTerm 6) u) r) :: side) :=
    rEqTrans ctx (rEqSymm ctx (rMulRDist ctx (.mul (binTerm 3) u) (.mul (binTerm 3) u) r
        (by decide) (by decide) (by decide)))
      (rMulCL ctx r (rEqTrans ctx (rEqSymm ctx (rMulRDist ctx (binTerm 3) (binTerm 3) u
          (by decide) (by decide) (by decide)))
        (rMulCL ctx u (rLiftRing rfl ctx rEq_3_3))))
  let hSum : RCert (.eq (.add (.add (.mul s1 dx) (.mul s2 dy)) (.add wP1 wP2))
                        (.mul (.mul (binTerm 6) u) r) :: side) :=
    rEqTrans ctx (rAddFourMid ctx (.mul s1 dx) (.mul s2 dy) wP1 wP2 (by decide) (by decide) (by decide))
      (rEqTrans ctx (rAddC ctx hP1 hP2) h6UR)
  let hEq : RCert (.eq (.add d (.add (.var 16) (.add wP1 wP2))) (.mul (.mul (binTerm 6) u) r) :: side) :=
    rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx d (.var 16) (.add wP1 wP2) (by decide) (by decide)))
      (rEqTrans ctx (rAddCL ctx (.add wP1 wP2) hD) hSum)
  rIntroLe15 ctx (.add (.var 16) (.add wP1 wP2)) (by decide)
    (by simp [maxVarTerm, maxVarTerm_binTerm]) hEq

def rCertS9InRing : RCert (unitPerturbationResidualForm :: ringCtx) :=
  let dx := Term.var 0; let dy := Term.var 1; let s1 := Term.var 2; let s2 := Term.var 3
  let r := Term.var 4; let u := Term.var 5; let d := Term.var 6
  let concl := leFormW 15 d (.mul (.mul (binTerm 6) u) r)
  let in5 := NNFForm.or (notLeFormW 16 d (.add (.mul s1 dx) (.mul s2 dy))) concl
  let in4 := NNFForm.or (notLeFormW 14 s2 (.add dy (.mul (binTerm 2) u))) in5
  let in3 := NNFForm.or (notLeFormW 13 s1 (.add dx (.mul (binTerm 2) u))) in4
  let in2 := NNFForm.or (notLeFormW 12 r u) in3
  let in1 := NNFForm.or (notLeFormW 11 dy r) in2
  let ctx0 := ringSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add dx (.var 10)) r) rfl
  let ctx1i := ctx1.cons in2 rfl
  let ctx2 := ctx1i.cons (.neq (.add dy (.var 11)) r) rfl
  let ctx2i := ctx2.cons in3 rfl
  let ctx3 := ctx2i.cons (.neq (.add r (.var 12)) u) rfl
  let ctx3i := ctx3.cons in4 rfl
  let ctx4 := ctx3i.cons (.neq (.add s1 (.var 13)) (.add dx (.mul (binTerm 2) u))) rfl
  let ctx4i := ctx4.cons in5 rfl
  let ctx5 := ctx4i.cons (.neq (.add s2 (.var 14)) (.add dy (.mul (binTerm 2) u))) rfl
  let ctx5c := ctx5.cons concl rfl
  let ctx6 := ctx5c.cons (.neq (.add d (.var 16)) (.add (.mul s1 dx) (.mul s2 dy))) rfl
  let hDx := rEqHyp ctx6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
  let hDy := rEqHyp ctx6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  let hRU := rEqHyp ctx6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  let hS1 := rEqHyp ctx6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hS2 := rEqHyp ctx6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hD := rEqHyp ctx6 List.mem_cons_self
  let p6 : RCert (.neq (.add d (.var 16)) (.add (.mul s1 dx) (.mul s2 dy)) :: concl :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx6.hns (rCertS9Core ctx6 hDx hDy hRU hS1 hS2 hD)
  have h16_5c : ∀ q ∈ concl :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: ringCtx, 16 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [concl, freeVarsNNF, termVars, d, u, r, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, s2, dy, u, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, s1, dx, u, termVars_binTerm]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
            · rcases List.mem_cons.mp h5 with rfl | h6
              · simp [freeVarsNNF, termVars, r, u]
              · rcases List.mem_cons.mp h6 with rfl | h7
                · simp [in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
                · rcases List.mem_cons.mp h7 with rfl | h8
                  · simp [freeVarsNNF, termVars, dy, r]
                  · rcases List.mem_cons.mp h8 with rfl | h9
                    · simp [in2, in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
                    · rcases List.mem_cons.mp h9 with rfl | h10
                      · simp [freeVarsNNF, termVars, dx, r]
                      · rcases List.mem_cons.mp h10 with rfl | ht
                        · simp [in1, in2, in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
                        · exact ringCtx_freeVars_nil q ht 16
  let p5 : RCert (.neq (.add s2 (.var 14)) (.add dy (.mul (binTerm 2) u)) :: in5 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx5.hns (rPackOr2 rfl rfl ctx5 (rIntroNotLe ctx5c 16 d (.add (.mul s1 dx) (.mul s2 dy)) h16_5c (by decide) (by decide) p6))
  have h14_4i : ∀ q ∈ in5 :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: ringCtx, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, s1, dx, u, termVars_binTerm]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, r, u]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
            · rcases List.mem_cons.mp h5 with rfl | h6
              · simp [freeVarsNNF, termVars, dy, r]
              · rcases List.mem_cons.mp h6 with rfl | h7
                · simp [in2, in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
                · rcases List.mem_cons.mp h7 with rfl | h8
                  · simp [freeVarsNNF, termVars, dx, r]
                  · rcases List.mem_cons.mp h8 with rfl | ht
                    · simp [in1, in2, in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
                    · exact ringCtx_freeVars_nil q ht 14
  let p4 : RCert (.neq (.add s1 (.var 13)) (.add dx (.mul (binTerm 2) u)) :: in4 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx4.hns (rPackOr2 rfl rfl ctx4 (rIntroNotLe ctx4i 14 s2 (.add dy (.mul (binTerm 2) u)) h14_4i (by decide)
        (by simp [maxVarTerm, maxVarTerm_binTerm, dy, u]) p5))
  have h13_3i : ∀ q ∈ in4 :: _ :: _ :: _ :: _ :: _ :: _ :: ringCtx, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, r, u]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, dy, r]
          · rcases List.mem_cons.mp h4 with rfl | h5
            · simp [in2, in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
            · rcases List.mem_cons.mp h5 with rfl | h6
              · simp [freeVarsNNF, termVars, dx, r]
              · rcases List.mem_cons.mp h6 with rfl | ht
                · simp [in1, in2, in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
                · exact ringCtx_freeVars_nil q ht 13
  let p3 : RCert (.neq (.add r (.var 12)) u :: in3 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx3.hns (rPackOr2 rfl rfl ctx3 (rIntroNotLe ctx3i 13 s1 (.add dx (.mul (binTerm 2) u)) h13_3i (by decide)
        (by simp [maxVarTerm, maxVarTerm_binTerm, dx, u]) p4))
  have h12_2i : ∀ q ∈ in3 :: _ :: _ :: _ :: _ :: ringCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, dy, r]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in2, in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, dx, r]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [in1, in2, in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
            · exact ringCtx_freeVars_nil q ht 12
  let p2 : RCert (.neq (.add dy (.var 11)) r :: in2 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (rPackOr2 rfl rfl ctx2 (rIntroNotLe ctx2i 12 r u h12_2i (by decide) (by decide) p3))
  have h11_1i : ∀ q ∈ in2 :: _ :: _ :: ringCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in2, in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, dx, r]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [in1, in2, in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
        · exact ringCtx_freeVars_nil q ht 11
  let p1 : RCert (.neq (.add dx (.var 10)) r :: in1 :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (rPackOr2 rfl rfl ctx1 (rIntroNotLe ctx1i 11 dy r h11_1i (by decide) (by decide) p2))
  have h10_0 : ∀ q ∈ in1 :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, in2, in3, in4, in5, concl, freeVarsNNF, termVars, d, s1, dx, s2, dy, u, r, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 10
  rWrapAllVars [0, 1, 2, 3, 4, 5, 6] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx (rIntroNotLe ctx0 10 dx r h10_0 (by decide) (by decide) p1))

/-- **S10 (`matchedTurnSlopeLowerForm`, `E11D4MatchedTurnSlope.{identity, lower}`):**
    `(198 * 198 + 796 = 40000) ∧ (∀ B C R, 0 < B → B * B ≤ C → 796 ≤ R → 40000 * (B * B) < 64 * (C * R))`. -/
def matchedTurnSlopeLowerForm : NNFForm :=
  let b := Term.var 0; let c := Term.var 1; let r := Term.var 2
  .and (.eq (.add (.mul (binTerm 198) (binTerm 198)) (binTerm 796)) (binTerm 40000))
    (wrapAllVars [0, 1, 2]
      (.or (notLtFormW 10 .zero b)
        (.or (notLeFormW 11 (.mul b b) c)
          (.or (notLeFormW 12 (binTerm 796) r)
               (ltFormW 15 (.mul (binTerm 40000) (.mul b b)) (.mul (binTerm 64) (.mul c r)))))))

private def rCertS10Core {side : List NNFForm} (ctx : RCtx side)
    (hPos : RCert (.eq (.add .zero (.succ (.var 10))) (.var 0) :: side))
    (hBC : RCert (.eq (.add (.mul (.var 0) (.var 0)) (.var 11)) (.var 1) :: side))
    (hR : RCert (.eq (.add (binTerm 796) (.var 12)) (.var 2) :: side)) :
    RCert (ltFormW 15 (.mul (binTerm 40000) (.mul (.var 0) (.var 0)))
                      (.mul (binTerm 64) (.mul (.var 1) (.var 2))) :: side) :=
  let b := Term.var 0; let c := Term.var 1; let r := Term.var 2
  let bb := Term.mul b b
  let t64 := binTerm 64; let t796 := binTerm 796; let t40000 := binTerm 40000
  let t10943 := binTerm 10943; let t10944 := binTerm 10944; let t50944 := binTerm 50944
  let hBS : RCert (.eq (.succ (.var 10)) b :: side) :=
    rEqTrans ctx (rEqSymm ctx (rAddZeroL ctx (.succ (.var 10)))) hPos
  let bbPred := Term.add (.mul (.var 10) (.succ (.var 10))) (.var 10)
  let hBBS : RCert (.eq bb (.succ bbPred) :: side) :=
    rEqTrans ctx (rMulC ctx (rEqSymm ctx hBS) (rEqSymm ctx hBS))
      (rEqTrans ctx (rMulSuccL ctx (.var 10) (.succ (.var 10)) (by decide))
        (rAddSuccR ctx (.mul (.var 10) (.succ (.var 10))) (.var 10)))
  let wCR := Term.add (.mul bb (.var 12)) (.mul (.var 11) r)
  let hCR : RCert (.eq (.add (.mul bb t796) wCR) (.mul c r) :: side) :=
    rMulLeEq ctx (by decide) (by decide) (by decide) (by decide) (by decide) hBC hR
  let h64CR : RCert (.eq (.add (.mul t50944 bb) (.mul t64 wCR)) (.mul t64 (.mul c r)) :: side) :=
    rEqTrans ctx (rAddCL ctx (.mul t64 wCR)
        (rEqTrans ctx (rMulCL ctx bb (rEqSymm ctx (rLiftRing rfl ctx rEq_64_796)))
          (rEqTrans ctx (rMulAssoc ctx t64 t796 bb (by decide) (by decide))
            (rMulCR ctx t64 (rMulComm ctx t796 bb (by decide))))))
      (rEqTrans ctx (rEqSymm ctx (rMulLDist ctx t64 (.mul bb t796) wCR (by decide) (by decide)))
        (rMulCR ctx t64 hCR))
  let wGap := Term.add (.mul t10944 bbPred) t10943
  let hGapS : RCert (.eq (.succ wGap) (.mul t10944 bb) :: side) :=
    rEqSymm ctx (rEqTrans ctx (rMulCR ctx t10944 hBBS)
      (rEqTrans ctx (rMulSuccR ctx t10944 bbPred)
        (rEqTrans ctx (rAddCR ctx (.mul t10944 bbPred) (rEqSymm ctx (rLiftRing rfl ctx rEq_S10943)))
          (rAddSuccR ctx (.mul t10944 bbPred) t10943))))
  let wFin := Term.add wGap (.mul t64 wCR)
  let hEq : RCert (.eq (.add (.mul t40000 bb) (.succ wFin)) (.mul t64 (.mul c r)) :: side) :=
    rEqTrans ctx (rAddCR ctx (.mul t40000 bb) (rEqSymm ctx (rAddSuccL ctx wGap (.mul t64 wCR)
        (by simp [wGap, t10944, t10943, bbPred, maxVarTerm, maxVarTerm_binTerm]))))
      (rEqTrans ctx (rEqSymm ctx (rAddAssoc ctx (.mul t40000 bb) (.succ wGap) (.mul t64 wCR)
          (by simp [maxVarTerm, t40000, maxVarTerm_binTerm, bb, b])
          (by simp [wGap, t10944, t10943, bbPred, maxVarTerm, maxVarTerm_binTerm])))
        (rEqTrans ctx (rAddCL ctx (.mul t64 wCR)
            (rEqTrans ctx (rAddCR ctx (.mul t40000 bb) hGapS)
              (rEqTrans ctx (rEqSymm ctx (rMulRDist ctx t40000 t10944 bb (by decide) (by decide) (by decide)))
                (rMulCL ctx bb (rLiftRing rfl ctx rEq_40000_10944))))) h64CR))
  rIntroLt15 ctx wFin (by decide) (by decide) hEq

def rCertS10InRing : RCert (matchedTurnSlopeLowerForm :: ringCtx) :=
  -- `198 * 198 + 796 = (198 + 2)^2 = (8 * 25)^2 = 64 * 625 = 40000`
  let t2 := binTerm 2; let t4 := binTerm 4; let t8 := binTerm 8; let t25 := binTerm 25
  let t198 := binTerm 198; let t200 := binTerm 200
  let h796 : RCert (.eq (.add (.mul t2 t2) (.mul t2 (.mul t198 t2))) (binTerm 796) :: ringCtx) :=
    rEqTrans ringSideCtx (rAddComm ringSideCtx (.mul t2 t2) (.mul t2 (.mul t198 t2)) (by decide))
      (rEqTrans ringSideCtx (rAddC ringSideCtx
          (rEqTrans ringSideCtx (rMulCR ringSideCtx t2 (rMulComm ringSideCtx t198 t2 (by decide)))
            (rEqTrans ringSideCtx (rEqSymm ringSideCtx (rMulAssoc ringSideCtx t2 t2 t198 (by decide) (by decide)))
              (rEqTrans ringSideCtx (rMulCL ringSideCtx t198 rEq_2_2) rEq_4_198)))
          rEq_2_2) rEq_792_4)
  let h200sq : RCert (.eq (.mul t200 t200) (binTerm 40000) :: ringCtx) :=
    rEqTrans ringSideCtx (rMulC ringSideCtx (rEqSymm ringSideCtx rEq_8_25) (rEqSymm ringSideCtx rEq_8_25))
      (rEqTrans ringSideCtx (rMulAssoc ringSideCtx t8 t25 (.mul t8 t25) (by decide) (by decide))
        (rEqTrans ringSideCtx (rMulCR ringSideCtx t8 (rMulLeftComm ringSideCtx t25 t8 t25 (by decide) (by decide)))
          (rEqTrans ringSideCtx (rEqSymm ringSideCtx (rMulAssoc ringSideCtx t8 t8 (.mul t25 t25) (by decide) (by decide)))
            (rEqTrans ringSideCtx (rMulC ringSideCtx rEq_8_8 rEq_25_25) rEq_64_625))))
  let pGround : RCert (.eq (.add (.mul t198 t198) (binTerm 796)) (binTerm 40000) :: ringCtx) :=
    rEqTrans ringSideCtx (rAddCR ringSideCtx (.mul t198 t198) (rEqSymm ringSideCtx h796))
      (rEqTrans ringSideCtx (rEqSymm ringSideCtx (rAddAssoc ringSideCtx (.mul t198 t198) (.mul t2 t2)
          (.mul t2 (.mul t198 t2)) (by decide) (by decide)))
        (rEqTrans ringSideCtx (rEqSymm ringSideCtx (rSqAdd ringSideCtx t198 t2 (by decide) (by decide)))
          (rEqTrans ringSideCtx (rMulC ringSideCtx rEq_198_2 rEq_198_2) h200sq)))
  let b := Term.var 0; let c := Term.var 1; let r := Term.var 2
  let concl := ltFormW 15 (.mul (binTerm 40000) (.mul b b)) (.mul (binTerm 64) (.mul c r))
  let in2 := NNFForm.or (notLeFormW 12 (binTerm 796) r) concl
  let in1 := NNFForm.or (notLeFormW 11 (.mul b b) c) in2
  let ctx0 := ringSideCtx.cons in1 rfl
  let ctx1 := ctx0.cons (.neq (.add .zero (.succ (.var 10))) b) rfl
  let ctx1i := ctx1.cons in2 rfl
  let ctx2 := ctx1i.cons (.neq (.add (.mul b b) (.var 11)) c) rfl
  let ctx2c := ctx2.cons concl rfl
  let ctx3 := ctx2c.cons (.neq (.add (binTerm 796) (.var 12)) r) rfl
  let hPos := rEqHyp ctx3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hBC := rEqHyp ctx3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hR := rEqHyp ctx3 List.mem_cons_self
  let p3 : RCert (.neq (.add (binTerm 796) (.var 12)) r :: concl :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx3.hns (rCertS10Core ctx3 hPos hBC hR)
  have h12_2c : ∀ q ∈ concl :: _ :: _ :: _ :: _ :: ringCtx, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [concl, freeVarsNNF, termVars, b, c, r, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, b, c]
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp [in2, concl, freeVarsNNF, termVars, b, c, r, termVars_binTerm]
        · rcases List.mem_cons.mp h3 with rfl | h4
          · simp [freeVarsNNF, termVars, b]
          · rcases List.mem_cons.mp h4 with rfl | ht
            · simp [in1, in2, concl, freeVarsNNF, termVars, b, c, r, termVars_binTerm]
            · exact ringCtx_freeVars_nil q ht 12
  let p2 : RCert (.neq (.add (.mul b b) (.var 11)) c :: in2 :: _) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx2.hns (rPackOr2 rfl rfl ctx2 (rIntroNotLe ctx2c 12 (binTerm 796) r h12_2c (by decide) (by decide) p3))
  have h11_1i : ∀ q ∈ in2 :: _ :: _ :: ringCtx, 11 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · simp [in2, concl, freeVarsNNF, termVars, b, c, r, termVars_binTerm]
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp [freeVarsNNF, termVars, b]
      · rcases List.mem_cons.mp h2 with rfl | ht
        · simp [in1, in2, concl, freeVarsNNF, termVars, b, c, r, termVars_binTerm]
        · exact ringCtx_freeVars_nil q ht 11
  let p1 : RCert (.neq (.add .zero (.succ (.var 10))) b :: in1 :: ringCtx) :=
    rWk (fun q hq => by rcases List.mem_cons.mp hq with rfl | ht; exact List.mem_cons_of_mem _ List.mem_cons_self; exact ht)
      ctx1.hns (rPackOr2 rfl rfl ctx1 (rIntroNotLe ctx1i 11 (.mul b b) c h11_1i (by decide) (by decide) p2))
  have h10_0 : ∀ q ∈ in1 :: ringCtx, 10 ∉ freeVarsNNF q := by
    intro q hq; rcases List.mem_cons.mp hq with rfl | ht
    · simp [in1, in2, concl, freeVarsNNF, termVars, b, c, r, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 10
  let pUniv := rWrapAllVars [0, 1, 2] _ (by decide) rfl
    (rPackOr2 rfl rfl ringSideCtx (rIntroNotLt ctx0 10 .zero b h10_0 (by decide) (by decide) p1))
  rAndIntro rfl rfl ringSideCtx pGround pUniv

/-! ## Part 5: Master Certificate (`rwLen < 2 ^ 25 < tower 5`), Bank Lift, Soundness & `Nat` Extraction -/

/-- Conjoined closed NNF master sentence covering ALL 10 spatial-matching / landed-overlap /
    repeated-receiver laws (`S1`–`S10`). -/
def compiledE11SpatialMatchingPiecesForm : NNFForm :=
  .and spindleTransitionReserveAndThreeColForm
    (.and endpointTranslationLossForm
      (.and roundedChord11Edge7ChordBudgetForm
        (.and annularOverlapAndSpindleRadiusForm
          (.and wideRepeatedFeeAndReserveForm
            (.and landedSupportMeetingForm
              (.and eventualZeroGapDecayForm
                (.and repeatedReceiverPolarizationAndRectForm
                  (.and unitPerturbationResidualForm
                        matchedTurnSlopeLowerForm))))))))

theorem compiledE11SpatialMatchingPiecesForm_noShadowing :
    noShadowingNNF [] [] compiledE11SpatialMatchingPiecesForm = true := rfl

private theorem rCertS1_bound : rCertS1InRing.bound ≤ 2300000 := by decide
private theorem rCertS2_bound : rCertS2InRing.bound ≤ 135000 := by decide
private theorem rCertS3_bound : rCertS3InRing.bound ≤ 1400000 := by decide
private theorem rCertS4_bound : rCertS4InRing.bound ≤ 3300000 := by decide
private theorem rCertS5_bound : rCertS5InRing.bound ≤ 1400000 := by decide
private theorem rCertS6_bound : rCertS6InRing.bound ≤ 405000 := by decide
private theorem rCertS7_bound : rCertS7InRing.bound ≤ 700000 := by decide
private theorem rCertS8_bound : rCertS8InRing.bound ≤ 4800000 := by decide
private theorem rCertS9_bound : rCertS9InRing.bound ≤ 2500000 := by decide
private theorem rCertS10_bound : rCertS10InRing.bound ≤ 5800000 := by decide

private def rCertCompiledE11SpatialMatchingPiecesInRing :
    RCert (compiledE11SpatialMatchingPiecesForm :: ringCtx) :=
  rAndIntro rfl rfl ringSideCtx (rCap 2300000 rCertS1InRing rCertS1_bound)
    (rAndIntro rfl rfl ringSideCtx (rCap 135000 rCertS2InRing rCertS2_bound)
      (rAndIntro rfl rfl ringSideCtx (rCap 1400000 rCertS3InRing rCertS3_bound)
        (rAndIntro rfl rfl ringSideCtx (rCap 3300000 rCertS4InRing rCertS4_bound)
          (rAndIntro rfl rfl ringSideCtx (rCap 1400000 rCertS5InRing rCertS5_bound)
            (rAndIntro rfl rfl ringSideCtx (rCap 405000 rCertS6InRing rCertS6_bound)
              (rAndIntro rfl rfl ringSideCtx (rCap 700000 rCertS7InRing rCertS7_bound)
                (rAndIntro rfl rfl ringSideCtx (rCap 4800000 rCertS8InRing rCertS8_bound)
                  (rAndIntro rfl rfl ringSideCtx (rCap 2500000 rCertS9InRing rCertS9_bound)
                    (rCap 5800000 rCertS10InRing rCertS10_bound)))))))))

/-- **Master Spatial-Matching Pieces Certificate (`certCompiledE11SpatialMatchingPieces`)**:
    Single closed, `checkDomain`-certified, `noShadowingNNF`-clean `TargetCalculus.RWProof`
    discharging `ringCtx` ONCE across all 10 laws (`S1`–`S10`). -/
def certCompiledE11SpatialMatchingPieces :
    CertRW [compiledE11SpatialMatchingPiecesForm] :=
  certDischargeRingCtx compiledE11SpatialMatchingPiecesForm_noShadowing
    rCertCompiledE11SpatialMatchingPiecesInRing.cert

theorem certCompiledE11SpatialMatchingPieces_checkDomain :
    checkDomain certCompiledE11SpatialMatchingPieces.1 :=
  certCompiledE11SpatialMatchingPieces.2

/-- Exact algebraic `rwLen` bound inside `ringCtx` (note: tighter individual caps refined after compile). -/
theorem rCertCompiledE11SpatialMatchingPiecesInRing_rwLen_lt :
    rwLen rCertCompiledE11SpatialMatchingPiecesInRing.cert.1 < 25000000 :=
  Nat.lt_of_le_of_lt rCertCompiledE11SpatialMatchingPiecesInRing.valid (by decide)

/-- **Concrete `rwLen < 2 ^ 25`** for the fully discharged closed master certificate! -/
theorem certCompiledE11SpatialMatchingPieces_rwLen_lt_2_25 :
    rwLen certCompiledE11SpatialMatchingPieces.1 < 2 ^ 25 := by
  have hDis := certDischargeRingCtx_rwLen_le compiledE11SpatialMatchingPiecesForm_noShadowing
    rCertCompiledE11SpatialMatchingPiecesInRing.cert
  have hIn := rCertCompiledE11SpatialMatchingPiecesInRing_rwLen_lt
  have hLen : nnfLen compiledE11SpatialMatchingPiecesForm < 6000 := by decide
  change rwLen (certDischargeRingCtx compiledE11SpatialMatchingPiecesForm_noShadowing
    rCertCompiledE11SpatialMatchingPiecesInRing.cert).1 < 2 ^ 25
  omega

/-- **Concrete `rwLen < tower 5`** for `certCompiledE11SpatialMatchingPieces`. -/
theorem certCompiledE11SpatialMatchingPieces_rwLen_lt_tower5 :
    rwLen certCompiledE11SpatialMatchingPieces.1 < tower 5 :=
  Nat.lt_trans certCompiledE11SpatialMatchingPieces_rwLen_lt_2_25
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 25 < tower 4))

/-- Lift the entire master certificate into ANY `noShadowSeq bank` (e.g. `allBank`) at `+0` extra `rwLen` cost! -/
def certCompiledE11SpatialMatchingPiecesInBank (bank : List NNFForm) (hbank : noShadowSeq bank) :
    CertRW (compiledE11SpatialMatchingPiecesForm :: bank) :=
  certWk (fun f hf => by simp at hf; subst hf; exact List.mem_cons_self)
    (noShadowSeq_cons_of compiledE11SpatialMatchingPiecesForm_noShadowing hbank)
    certCompiledE11SpatialMatchingPieces

theorem certCompiledE11SpatialMatchingPiecesInBank_rwLen_lt_2_25 (bank : List NNFForm)
    (hbank : noShadowSeq bank) :
    rwLen (certCompiledE11SpatialMatchingPiecesInBank bank hbank).1 < 2 ^ 25 := by
  unfold certCompiledE11SpatialMatchingPiecesInBank
  rw [certWk_rwLen]
  exact certCompiledE11SpatialMatchingPieces_rwLen_lt_2_25

/-- Standard-model soundness of `certCompiledE11SpatialMatchingPieces` in `(ℕ, 𝒫(ℕ))`. -/
theorem certCompiledE11SpatialMatchingPieces_sound (ρ : Env) :
    holdsNNF ρ compiledE11SpatialMatchingPiecesForm := by
  have h := rwProof_sound_sequent certCompiledE11SpatialMatchingPieces.1 ρ
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_beq_s (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- **Direct `Nat` Extraction (`compiledE11SpatialMatchingPieces_extract_nat`)**:
    Extracts all 10 standard `Nat` theorems directly from `certCompiledE11SpatialMatchingPieces`! -/
theorem compiledE11SpatialMatchingPieces_extract_nat (ρ : Env) :
    -- S1 (`SpindleTransitionIncidence.fourAt`): 7*5*5 = 175, pigeonhole reserve, 3-col exclusion
    (((7 * 5) * 5 = 175) ∧
     (∀ J τ B S : Nat, (((7 * J) * 5) * 5) * τ < S → S ≤ B → ¬(B ≤ 175 * (J * τ))) ∧
     (∀ c : Nat, c ≤ 3 → ¬(4 ≤ c))) ∧
    -- S2 (`SpindleTransitionIncidence.change` & `SpatialTransitionSource.paid`): endpoint translation loss
    (∀ vh vl vlost ek sb R : Nat, vh ≤ vl + vlost → vlost ≤ 2 * ek + (1088 * sb) * R →
      vh ≤ vl + (2 * ek + (1088 * sb) * R)) ∧
    -- S3 (`RoundedTransitionBudget.{rounded, allSeven}` & `ActualTransitionIncidence.charged`): 11+7 budget
    (∀ volSq volS ee ek sb R J τ : Nat,
      volSq ≤ volS + (11 * ee + 7 * (ee + (2 * ek + (1088 * sb) * R))) →
      (((7 * J) * 5) * 5) * τ + (11 * ee + 7 * (ee + (2 * ek + (1088 * sb) * R))) < volSq →
      175 * (J * τ) < volS) ∧
    -- S4 (`AnnularOverlap.find`, `TransitionSpindleBounds.radii`, `ActualOrientedMovingColours.translated`)
    ((∀ volA volB volH volZ τ B : Nat, volA * volZ + τ * volH < volA * volB → volA * volB ≤ B →
        ¬(B ≤ volA * volZ + τ * volH)) ∧
     (∀ x2 y2 s z1 z2 : Nat, 0 < s → x2 + y2 ≤ 8649 * s → z1 ≤ 50 * s → z2 ≤ 50 * s →
        (x2 + y2) + (z1 + z2) < 9801 * s)) ∧
    -- S5 (`SpernerWideRepeated.{marginsWide, ordered}` & `RasterTwoPatterns.onCircle`)
    ((∀ d5 dn : Nat, 32 * d5 = dn → 8 * (4 * d5) = dn ∧ 4 * (2 * d5) ≤ dn) ∧
     (∀ w ek volA wa ep rhs : Nat,
       (16384 * ek ≤ w → w ≤ volA → 2 * (8192 * ek) ≤ volA) ∧
       (0 < wa → wa < 4 * wa) ∧
       (32 * ep ≤ rhs → 4 * ep ≤ rhs))) ∧
    -- S6 (`LandedOverlapGeometry.{meeting, size, pairGaps}`)
    ((∀ baseU c1 c2 : Nat, baseU ≤ c1 + c2 → c1 = 0 → c2 = 0 → ¬(0 < baseU)) ∧
     (∀ dA r twopi eg : Nat, dA ≤ r * (twopi * eg) + twopi * eg → dA ≤ (twopi * (r + 1)) * eg)) ∧
    -- S7 (`LandedOverlapGeometry.eventualZero`)
    (∀ twopi r1 eg gap : Nat, twopi ≤ 8 → r1 ≤ 9 → 4 * gap ≤ (twopi * r1) * eg → ¬(72 * eg < 4 * gap)) ∧
    -- S8 (`RepeatedReceiverAlgebra.{rectangle, approxInner, quarterObstruction}`)
    ((∀ a b c d : Nat, a * d = b * c → (a * a + b * b) * (c * c + d * d) = (a * c + b * d) * (a * c + b * d)) ∧
     (∀ z1 z2 v1 v2 h1 h2 u : Nat, 2 * z1 = v1 + h1 → 2 * z2 = v2 + h2 → z1 * z1 + z2 * z2 = u →
        ((v1 * v1 + v2 * v2) + (h1 * h1 + h2 * h2)) + 2 * (v1 * h1 + v2 * h2) = 4 * u) ∧
     (∀ d e0 e1 e2 e3 E : Nat, d ≤ (e0 + e1) + (e2 + e3) → e0 ≤ E → e1 ≤ E → e2 ≤ E → e3 ≤ E → d ≤ 4 * E)) ∧
    -- S9 (`RepeatedReceiverAlgebra.residual`)
    (∀ dx dy s1 s2 R U d : Nat, dx ≤ R → dy ≤ R → R ≤ U → s1 ≤ dx + 2 * U → s2 ≤ dy + 2 * U →
      d ≤ s1 * dx + s2 * dy → d ≤ (6 * U) * R) ∧
    -- S10 (`MatchedTurnSlope.{identity, lower}`)
    ((198 * 198 + 796 = 40000) ∧
     (∀ B C R : Nat, 0 < B → B * B ≤ C → 796 ≤ R → 40000 * (B * B) < 64 * (C * R))) := by
  have h := certCompiledE11SpatialMatchingPieces_sound ρ
  rcases h with ⟨⟨h1a, h1b, h1c⟩, h2, h3, ⟨h4a, h4b⟩, ⟨h5a, h5b⟩, ⟨h6a, h6b⟩, h7, ⟨h8a, h8b, h8c⟩, h9, ⟨h10a, h10b⟩⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · exact Eq.trans (by rw [← evalTerm_binTerm ρ.1 7, ← evalTerm_binTerm ρ.1 5]; rfl)
      (Eq.trans h1a (evalTerm_binTerm ρ.1 175))
  · intro J τ B S hLt hSB hB
    have h' := h1b J τ B S
    simp only [wrapAllVars, notLtFormW, notLeFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_s, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | hno3
    · exact hno1 (S - (((7 * J) * 5) * 5) * τ - 1) (by omega)
    · exact hno2 (B - S) (Nat.add_sub_of_le hSB)
    · exact hno3 (175 * (J * τ) - B) (Nat.add_sub_of_le hB)
  · intro c hLe hGe
    have h' := h1c c
    simp only [wrapAllVars, notLeFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_s, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2
    · exact hno1 (3 - c) (Nat.add_sub_of_le hLe)
    · exact hno2 (c - 4) (Nat.add_sub_of_le hGe)
  · intro vh vl vlost ek sb R h1 h2'
    have h' := h2 vh vl vlost ek sb R
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_s, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (vl + vlost - vh) (Nat.add_sub_of_le h1))
    · exact False.elim (hno2 (2 * ek + (1088 * sb) * R - vlost) (Nat.add_sub_of_le h2'))
    · exact hw ▸ Nat.le_add_right _ w
  · intro volSq volS ee ek sb R J τ h1 h2'
    have h' := h3 volSq volS ee ek sb R J τ
    simp only [wrapAllVars, notLeFormW, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_s, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (volS + (11 * ee + 7 * (ee + (2 * ek + (1088 * sb) * R))) - volSq) (Nat.add_sub_of_le h1))
    · exact False.elim (hno2 (volSq - ((((7 * J) * 5) * 5) * τ + (11 * ee + 7 * (ee + (2 * ek + (1088 * sb) * R)))) - 1) (by omega))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro volA volB volH volZ τ B hLt hLe hB
    have h' := h4a volA volB volH volZ τ B
    simp only [wrapAllVars, notLtFormW, notLeFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_s, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | hno3
    · exact hno1 (volA * volB - (volA * volZ + τ * volH) - 1) (by omega)
    · exact hno2 (B - volA * volB) (Nat.add_sub_of_le hLe)
    · exact hno3 (volA * volZ + τ * volH - B) (Nat.add_sub_of_le hB)
  · intro x2 y2 s z1 z2 hPos hXY hZ1 hZ2
    have h' := h4b x2 y2 s z1 z2
    simp only [wrapAllVars, notLtFormW, notLeFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_s, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | hno3 | hno4 | ⟨w, hw⟩
    · exact False.elim (hno1 (s - 1) (by omega))
    · exact False.elim (hno2 (8649 * s - (x2 + y2)) (Nat.add_sub_of_le hXY))
    · exact False.elim (hno3 (50 * s - z1) (Nat.add_sub_of_le hZ1))
    · exact False.elim (hno4 (50 * s - z2) (Nat.add_sub_of_le hZ2))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro d5 dn hEq
    have h' := h5a d5 dn
    simp only [wrapAllVars, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_s, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno | ⟨hEq', ⟨w, hw⟩⟩
    · exact False.elim (hno hEq)
    · exact ⟨hEq', hw ▸ Nat.le_add_right _ w⟩
  · intro w ek volA wa ep rhs
    have h' := h5b w ek volA wa ep rhs
    simp only [wrapAllVars, notLeFormW, leFormW, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_s, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    refine ⟨fun h1 h2' => ?_, fun hPos => ?_, fun hLe => ?_⟩
    · rcases h'.1 with hno1 | hno2 | ⟨u, hu⟩
      · exact False.elim (hno1 (w - 16384 * ek) (Nat.add_sub_of_le h1))
      · exact False.elim (hno2 (volA - w) (Nat.add_sub_of_le h2'))
      · exact hu ▸ Nat.le_add_right _ u
    · rcases h'.2.1 with hno | ⟨u, hu⟩
      · exact False.elim (hno (wa - 1) (by omega))
      · exact hu ▸ Nat.lt_add_of_pos_right (Nat.succ_pos u)
    · rcases h'.2.2 with hno | ⟨u, hu⟩
      · exact False.elim (hno (rhs - 32 * ep) (Nat.add_sub_of_le hLe))
      · exact hu ▸ Nat.le_add_right _ u
  · intro baseU c1 c2 hLe hC1 hC2 hPos
    have h' := h6a baseU c1 c2
    simp only [wrapAllVars, notLeFormW, notLtFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_s, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | hno3 | hno4
    · exact hno1 (c1 + c2 - baseU) (Nat.add_sub_of_le hLe)
    · exact hno2 hC1
    · exact hno3 hC2
    · exact hno4 (baseU - 1) (by omega)
  · intro dA r twopi eg hLe
    have h' := h6b dA r twopi eg
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_s, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno | ⟨w, hw⟩
    · exact False.elim (hno (r * (twopi * eg) + twopi * eg - dA) (Nat.add_sub_of_le hLe))
    · exact hw ▸ Nat.le_add_right _ w
  · intro twopi r1 eg gap h1 h2' h3' hLt
    have h' := h7 twopi r1 eg gap
    simp only [wrapAllVars, notLeFormW, notLtFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_s, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | hno3 | hno4
    · exact hno1 (8 - twopi) (Nat.add_sub_of_le h1)
    · exact hno2 (9 - r1) (Nat.add_sub_of_le h2')
    · exact hno3 ((twopi * r1) * eg - 4 * gap) (Nat.add_sub_of_le h3')
    · exact hno4 (4 * gap - 72 * eg - 1) (by omega)
  · intro a b c d hDet
    have h' := h8a a b c d
    simp only [wrapAllVars, holdsNNF, evalTerm, envUpdateNum, updateNum_eq_beq_s,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    exact h'.resolve_left (fun hno => hno hDet)
  · intro z1 z2 v1 v2 h1 h2 u hZ1 hZ2 hU
    have h' := h8b z1 z2 v1 v2 h1 h2 u
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_eq_beq_s,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | hno3 | hEq
    · exact False.elim (hno1 hZ1)
    · exact False.elim (hno2 hZ2)
    · exact False.elim (hno3 hU)
    · exact hEq
  · intro d e0 e1 e2 e3 E hD h0 h1 h2' h3'
    have h' := h8c d e0 e1 e2 e3 E
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_s, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno0 | hno1 | hno2 | hno3 | hno4 | ⟨w, hw⟩
    · exact False.elim (hno0 ((e0 + e1) + (e2 + e3) - d) (Nat.add_sub_of_le hD))
    · exact False.elim (hno1 (E - e0) (Nat.add_sub_of_le h0))
    · exact False.elim (hno2 (E - e1) (Nat.add_sub_of_le h1))
    · exact False.elim (hno3 (E - e2) (Nat.add_sub_of_le h2'))
    · exact False.elim (hno4 (E - e3) (Nat.add_sub_of_le h3'))
    · exact hw ▸ Nat.le_add_right _ w
  · intro dx dy s1 s2 R U d hDx hDy hRU hS1 hS2 hD
    have h' := h9 dx dy s1 s2 R U d
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_s, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | hno3 | hno4 | hno5 | hno6 | ⟨w, hw⟩
    · exact False.elim (hno1 (R - dx) (Nat.add_sub_of_le hDx))
    · exact False.elim (hno2 (R - dy) (Nat.add_sub_of_le hDy))
    · exact False.elim (hno3 (U - R) (Nat.add_sub_of_le hRU))
    · exact False.elim (hno4 (dx + 2 * U - s1) (Nat.add_sub_of_le hS1))
    · exact False.elim (hno5 (dy + 2 * U - s2) (Nat.add_sub_of_le hS2))
    · exact False.elim (hno6 (s1 * dx + s2 * dy - d) (Nat.add_sub_of_le hD))
    · exact hw ▸ Nat.le_add_right _ w
  · exact Eq.trans (by rw [evalTerm, evalTerm, evalTerm_binTerm, evalTerm_binTerm])
      (Eq.trans h10a (evalTerm_binTerm ρ.1 40000))
  · intro B C R hPos hBC hR
    have h' := h10b B C R
    simp only [wrapAllVars, notLtFormW, notLeFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_s, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | hno3 | ⟨w, hw⟩
    · exact False.elim (hno1 (B - 1) (by omega))
    · exact False.elim (hno2 (C - B * B) (Nat.add_sub_of_le hBC))
    · exact False.elim (hno3 (R - 796) (Nat.add_sub_of_le hR))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)

/-! ## Part 6: Strictly Conditional Downstream E11 Open-Premise Boundary (Zero Overclaim) -/

/-- Explicit record of the confirmed downstream Bottleneck A (E11) open premises NOT supplied
    by the pure arithmetic `CertRW` laws `S1`–`S10` above. Any end-to-end finite-word E11
    contradiction or `TREE(3)` closure remains strictly conditional on discharging these
    upstream geometric/analytic obligations. -/
structure SpatialMatchingOpenPremises where
  /-- **B4 (Scale of common translation vs later bin depth):** `LandedOverlapGeometry.eventualZero`
      shows any fixed nonzero pair offsets eventually force zero common landed mass on the
      original two-bin product `bin g h0 × bin g h1` once `g` exceeds the offset threshold `G`;
      a surviving common-translation matching must therefore reconcile translation scale `h` / `z`
      against the later bin depth `g`. -/
  b4_commonTranslationScaleVsBinDepth : Prop
  /-- **B5 (Original global 7-vertex outsider requirement / absence upper bound — or finite-stage
      refutation of `SameDestinationTicket.outcome`):** `SpindleTransitionIncidence.fourAt` &
      `SpatialTransitionSource.matching` still require either an avoiding weak edge for every
      candidate hub (the 7-vertex outsider absence upper bound) or a direct finite-stage
      refutation of `SameDestinationTicket.outcome` on an accepted word. -/
  b5_globalOutsiderOrSameDestinationRefutation : Prop
  /-- **Cofinality (`03b32cc9`):** Lifting single-stage/finite-crop spatial matching witnesses to
      cofinal schedules/horizons without losing the uniform reserve margin. -/
  cofinalScheduleLift : Prop

/-- Conditional bridge packaging: given external discharge of `SpatialMatchingOpenPremises`
    and a semantic implication from the certified arithmetic core + open premises to any
    downstream E11 target `Goal`, the target holds unconditionally in the standard model. -/
theorem compiledE11SpatialMatchingPieces_conditional_consumer (ρ : Env)
    (P : SpatialMatchingOpenPremises)
    (hB4 : P.b4_commonTranslationScaleVsBinDepth)
    (hB5 : P.b5_globalOutsiderOrSameDestinationRefutation)
    (hCof : P.cofinalScheduleLift)
    {Goal : Prop}
    (hBridge : holdsNNF ρ compiledE11SpatialMatchingPiecesForm →
      P.b4_commonTranslationScaleVsBinDepth →
      P.b5_globalOutsiderOrSameDestinationRefutation →
      P.cofinalScheduleLift → Goal) : Goal :=
  hBridge (certCompiledE11SpatialMatchingPieces_sound ρ) hB4 hB5 hCof

end ProtocolC.CompiledE11SpatialMatchingPiecesRW
