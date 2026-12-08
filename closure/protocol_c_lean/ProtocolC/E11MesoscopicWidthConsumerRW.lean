/-
  Protocol C — `CP-E11-MESOSCOPIC-WIDTH-CONSUMER-RW`:
  Kernel-Verified Pure-`Init` `CertRW` / `RWProof` Mesoscopic-Width Consumer for E11-05 S2b
  (Replacing the Vacuous Frozen Terminal-Core Interface).
  ==========================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{D4AndE11BudgetInequalitiesRW,
  D4E11ActiveGuardFlatLiftRW}` ONLY — zero Mathlib, zero `lake build`, zero edits to any
  existing file, zero placeholders, zero unchecked reflection, zero custom axioms, zero
  `by decide` on proof terms; all public axioms `⊆ {propext, Classical.choice, Quot.sound}`).

  Scope & Honest Conditional Boundary (ZERO overclaim):
  0. **Pinned `b3d7ff44` Sperner Mesoscopic Triple Digests (`Part 0`):**
     - Pins the exact read-only SHA-256 digests of `Tree3E11D4SpernerSpatialTriple.lean`
       (`857851f8...`), `Tree3E11D4SpernerMixedTriangle.lean` (`487973e5...`), and
       `Tree3E11D4SpernerMesoscopicEdges.lean` (`e342ee31...`), while keeping the 4th-colour /
       common-circle / node-451 transfer strictly conditional!
  1. **Finite-Combinatorial `CertRW` Laws (`Part 1` — Pure Cut-Free Sequent Calculus):**
     - `certTransversal4Cycle`: Cardinality-free 5-colour 4-cycle transversal over set register `V0`:
       `∀ S, (2∈S ∨ 3∈S ∨ 4∈S) → (0∈S ∨ 3∈S ∨ 4∈S) → (0∈S ∨ 1∈S ∨ 4∈S) → (1∈S ∨ 2∈S ∨ 4∈S) →
              4∈S ∨ (0∈S ∧ 2∈S) ∨ (1∈S ∧ 3∈S)` (no `|S| ≤ 2` cap required!).
     - `certOverlapGraphTrichotomy`: Exact 4-vertex connected-overlap-graph trichotomy on active
       colours `{0,1,2,3}` (edge codes `0..5`): no isolated vertex implies EITHER two disjoint
       edges `(e01 ∧ e23) ∨ (e02 ∧ e13) ∨ (e03 ∧ e12)` OR a star `K_{1,3}` at one of the 4 hubs.
     - `certTrianglePlusFourthDisjointEdges`: Angular's direct triangle + 4th-colour attachment
       forcing: `(e01 ∧ e02 ∧ e12) ∧ (e03 ∨ e13 ∨ e23) → (e01 ∧ e23) ∨ (e02 ∧ e13) ∨ (e03 ∧ e12)`.
  2. **Mesoscopic-Width Palette, `PairExclusion` Margin (`659/1024 < 1`), Dyadic Density, and
     Unit-Circle Common-Centre Chord Arithmetic (`Part 2` — Shared-Context PA `CertRW`):**
     - `certMesoSum659InRing`: `256 + (160 + 243) = 659` (`(1/4 + 5/32 + 243/1024) = 659/1024`).
     - `certMesoSlack659Lt1024InRing`: `(659 + 365 = 1024) ∧ (659 < 1024)` (explicit slack `365`).
     - `certDyadicDensitySqInRing`: `(255 * 255 = 65025) ∧ (127 * 512 < 65025) ∧ (65025 < 65536) ∧ (128 < 2 * 127)`
       (exact cleared-denominator `(255/256)^2 = 65025/65536 > 127/128 > 1/2`).
     - `certMesoShiftGridBoundInRing`: `∀ D δ eps, 1 ≤ D → 40 * (D * δ) ≤ eps → (32 * D + 8) * δ ≤ eps`.
     - `certMesoMarginScaleInRing`: `∀ E tol, 1024 * E ≤ 659 * tol → 1 ≤ tol → 1024 * E < 1024 * tol`
       (extracting strict `E < tol` for every positive `tol ≥ 1`).
     - `certCommonCirclePythagInRing`: `∀ d2 h2 R2, d2 + 4 * h2 = 4 * R2 → 1 ≤ h2 → d2 < 4 * R2`.
     - `certCommonCircleChordScaleInRing`: `∀ d2 R2 L, d2 < 4 * R2 → 1 ≤ L → (L * L) * d2 < 4 * ((L * L) * R2)`.
  3. **Master Conjoined Consumer & Honest Conditional Flat-Bank Wiring (`Part 3`):**
     - `certE11MesoscopicConsumerFull`: Single closed `CertRW [e11MesoscopicConsumerFullForm]`
       with `checkDomain = true`, `noShadowingNNF [] [] = true`, proved algebraic
       `rwLen < 2 ^ 27 < tower 5`, standard-model soundness, and
       `certE11MesoscopicConsumerFull_extract_nat` extracting all 10 standard Lean theorems!
     - `certE11MesoscopicWithD4Budgets`: Conjoins `certE11MesoscopicConsumerFull` with
       `D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull`.
     - `wireMesoscopicConsumerOnFlat789`: Strictly conditional mesoscopic-width consumer plugging
       ANY upstream mesoscopic S2b `CertRW [mesoS2bForm]` + `certE11MesoscopicConsumerFull` into
       `D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789 B`, with proved `rwLen < 2 ^ 36 < tower 5`
       and strictly conditional `Nat` extraction (`wireMesoscopicConsumerOnFlat789_extract_nat`).
       Unconditional closure of upstream analytic mesoscopic S2b hypotheses is NOT claimed here.
-/

import ProtocolC.D4AndE11BudgetInequalitiesRW
import ProtocolC.D4E11ActiveGuardFlatLiftRW

namespace ProtocolC.E11MesoscopicWidthConsumerRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.FriedmanBridge
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.D4GeometryBankAssemblyRW
open ProtocolC.D4E11ActiveGuardFlatLiftRW

/-! ## Part 0: Pinned `b3d7ff44` Sperner Mesoscopic Triple Digests & General Sequent Helpers -/

/-- Pinned SHA-256 of `Tree3E11D4SpernerSpatialTriple.lean` (`b3d7ff44`, `E11D4SpernerSpatialTriple.uniform`). -/
def spernerSpatialTripleSha256 : String :=
  "857851f878b169be62a40e0a99044b28ac8f55f2a0894a7cbc4e92135914bbc7"

/-- Pinned SHA-256 of `Tree3E11D4SpernerMixedTriangle.lean` (`b3d7ff44`, `E11D4SpernerMixedTriangle.uniform`). -/
def spernerMixedTriangleSha256 : String :=
  "487973e57077e235cc554c93034e369e7fce73bed7383ebabd71af6ed4079c79"

/-- Pinned SHA-256 of `Tree3E11D4SpernerMesoscopicEdges.lean` (`b3d7ff44`). -/
def spernerMesoscopicEdgesSha256 : String :=
  "e342ee31e2d20cf2267667a703bdf03267b87765420d69168f27c70f2d9a710d"

/-- Pinned SHA-256 of `tree3-e11-quantitative-four-replay.json` (`4ce5217e`, `E11D4RotatedPairBands.uniform`,
    disjoint-pair turn-product area `≥ (2^(-(n+3))/64)^2` after E3 exclusion on one original word). -/
def rotatedPairBandsReplaySha256 : String :=
  "33e0a8ae2cb69c402a41fc4e864f1bfec5329028e2a2a7ef05cea4502b628e51"

/-- Pinned SHA-256 of `Tree3E11D4QuantitativeFourComposite.lean` (`4ce5217e`). -/
def quantitativeFourCompositeSha256 : String :=
  "38904118b6a91ec7a93184e9383ebf588556e18e27bb8acae33f26d54cdc5217"

/-- Pinned SHA-256 of `tree3-e11-rotated-spindle-replay.json` (`dd36d663` / `4ce5217e`). -/
def rotatedSpindleReplaySha256 : String :=
  "adcc7716b901199e47d699a1cb3fcafa1fa9aaebabd47c1caf29e18891d0e945"

/-- Pinned SHA-256 of `Tree3E11D4RotatedSpindleComposite.lean` (`4ce5217e`). -/
def rotatedSpindleCompositeSha256 : String :=
  "bf43b2a84cb61445c0bd321b8d86ab3b78397767811e2f14948905326b4e7107"

private theorem noShadow_and {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true) :
    noShadowingNNF [] [] (.and a b) = true := by
  simp only [noShadowingNNF, ha, hb, Bool.and_self]

private theorem noShadow_or {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true) :
    noShadowingNNF [] [] (.or a b) = true := by
  simp only [noShadowingNNF, ha, hb, Bool.and_self]

private theorem nnfLen_and (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl
private theorem nnfLen_or (a b : NNFForm) : nnfLen (.or a b) = 1 + nnfLen a + nnfLen b := rfl

private theorem foldl_add_shift : ∀ (l : List Nat) (a b : Nat),
    l.foldl (· + ·) (a + b) = a + l.foldl (· + ·) b
  | [], _, _ => rfl
  | x :: xs, a, b => by
    simp only [List.foldl_cons, Nat.add_assoc]; exact foldl_add_shift xs a (b + x)

private theorem seqWidth_cons_bound (f : NNFForm) (s : List NNFForm) :
    seqWidth (f :: s) ≤ nnfLen f + 1 + seqWidth s := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons]
  have h : (s.map nnfLen).foldl (· + ·) (0 + nnfLen f) = nnfLen f + (s.map nnfLen).foldl (· + ·) 0 := by
    rw [Nat.zero_add]; simpa [Nat.add_zero] using foldl_add_shift (s.map nnfLen) (nnfLen f) 0
  rw [h]; omega

private theorem rwLen_certExNumIntro {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hfree : freeForTermNNF x t body = true)
    (hns : noShadowingNNF [] [] (.ex x body) = true) (hside : noShadowSeq side)
    (p : CertRW (substNNF x t body :: side)) :
    rwLen (certExNumIntro x body t hfree hns hside p).1 ≤
      15 + 2 * nnfLen (.ex x body) + termLen t + 2 * seqWidth side + rwLen p.1 := by
  unfold certExNumIntro; dsimp only [rwLen, groupWidth]
  have h1 := seqWidth_cons_bound (.ex x body) side
  have hstr : "Exists".length = 6 := rfl
  simp only [List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  omega

private theorem certAndIntro_rwLen_bound {side : List NNFForm} {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (pa : CertRW (a :: side)) (pb : CertRW (b :: side)) :
    rwLen (certAndIntro ha hb hside pa pb).1 ≤
      14 + 2 * (nnfLen (.and a b) + seqWidth side) + rwLen pa.1 + rwLen pb.1 := by
  rw [certAndIntro_rwLen]
  have h := seqWidth_cons_bound (.and a b) side
  omega

/-- Pack two head formulas `[a, b] ++ s` into `[.or a b] ++ s` with tight `rwLen` bound (`certWk` is `+0`!). -/
private def mPackOr {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : CertRW (a :: b :: s)) : CertRW (.or a b :: s) :=
  have hor : noShadowingNNF [] [] (.or a b) = true := noShadow_or ha hb
  let p1 : CertRW (.or a b :: b :: s) :=
    certOrIntroLeft a b ha hb (noShadowSeq_cons_of hb hs) p
  let p1s : CertRW (b :: .or a b :: s) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of hb (noShadowSeq_cons_of hor hs)) p1
  let p2 : CertRW (.or a b :: .or a b :: s) :=
    certOrIntroRight a b ha hb (noShadowSeq_cons_of hor hs) p1s
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ht) (noShadowSeq_cons_of hor hs) p2

private theorem mPackOr_rwLen_le {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : CertRW (a :: b :: s)) :
    rwLen (mPackOr ha hb hs p).1 ≤
      rwLen p.1 + 40 + 8 * (nnfLen a + nnfLen b) + 4 * seqWidth s := by
  unfold mPackOr; dsimp only
  rw [certWk_rwLen, certOrIntroRight_rwLen, certWk_rwLen, certOrIntroLeft_rwLen]
  have h1 := seqWidth_cons_bound (.or a b) s
  have h2 := seqWidth_cons_bound (.or a b) (.or a b :: s)
  have h3 := seqWidth_cons_bound b s
  have h4 := seqWidth_cons_bound (.or a b) (b :: s)
  have ho : nnfLen (.or a b) = 1 + nnfLen a + nnfLen b := rfl
  omega

/-- Introduce `.all v` over a side context (`v` fresh in `side`). -/
private def mAllNum {side : List NNFForm} (v : Nat) (body : NNFForm)
    (hns : noShadowingNNF [] [] (.all v body) = true)
    (hside : noShadowSeq side)
    (hfresh : ∀ q ∈ side, v ∉ freeVarsNNF q)
    (p : CertRW (body :: side)) : CertRW (.all v body :: side) :=
  let p' : CertRW (substNNF v (.var v) body :: side) := certCast (by rw [substNNF_self]) p
  ⟨.allNum side v body v (freeForTermNNF_self v body) hfresh (by simp [freeVarsNNF]) p'.1,
   by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of hns hside, p'.2⟩⟩

private theorem mAllNum_rwLen_le {side : List NNFForm} (v : Nat) (body : NNFForm)
    (hns : noShadowingNNF [] [] (.all v body) = true)
    (hside : noShadowSeq side)
    (hfresh : ∀ q ∈ side, v ∉ freeVarsNNF q)
    (p : CertRW (body :: side)) :
    rwLen (mAllNum v body hns hside hfresh p).1 ≤
      15 + 2 * nnfLen (.all v body) + v + 2 * seqWidth side + rwLen p.1 := by
  unfold mAllNum; dsimp only [rwLen, groupWidth]
  rw [certCast_rwLen]
  have h := seqWidth_cons_bound (.all v body) side
  have hstr : "All".length = 3 := rfl
  simp only [List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  omega

/-- Combinator-style `≤` helpers with ALL proof/formula arguments IMPLICIT and `seqWidth side ≤ W`
    abstracted out so `omega` NEVER touches `ringCtx` in `whnf`! -/
private theorem certAndIntro_le {a b : NNFForm} {side : List NNFForm}
    {ha : noShadowingNNF [] [] a = true} {hb : noShadowingNNF [] [] b = true}
    {hside : noShadowSeq side} {pa : CertRW (a :: side)} {pb : CertRW (b :: side)} {Ba Bb W C : Nat}
    (hpa : rwLen pa.1 ≤ Ba) (hpb : rwLen pb.1 ≤ Bb) (hsw : seqWidth side ≤ W)
    (hC : Ba + Bb + 18 + 4 * nnfLen (.and a b) + 2 * W ≤ C) :
    rwLen (certAndIntro ha hb hside pa pb).1 ≤ C :=
  Nat.le_trans (certAndIntro_rwLen_bound ha hb hside pa pb) (by omega)

private theorem mPackOr_le {a b : NNFForm} {s : List NNFForm}
    {ha : noShadowingNNF [] [] a = true} {hb : noShadowingNNF [] [] b = true}
    {hs : noShadowSeq s} {p : CertRW (a :: b :: s)} {B W C : Nat}
    (hp : rwLen p.1 ≤ B) (hsw : seqWidth s ≤ W)
    (hC : B + 40 + 8 * (nnfLen a + nnfLen b) + 4 * W ≤ C) :
    rwLen (mPackOr ha hb hs p).1 ≤ C :=
  Nat.le_trans (mPackOr_rwLen_le ha hb hs p) (by omega)

private theorem mAllNum_le {side : List NNFForm} {v : Nat} {body : NNFForm}
    {hns : noShadowingNNF [] [] (.all v body) = true} {hside : noShadowSeq side}
    {hfresh : ∀ q ∈ side, v ∉ freeVarsNNF q} {p : CertRW (body :: side)} {B W C : Nat}
    (hp : rwLen p.1 ≤ B) (hsw : seqWidth side ≤ W)
    (hC : 15 + 2 * nnfLen (.all v body) + v + 2 * W + B ≤ C) :
    rwLen (mAllNum v body hns hside hfresh p).1 ≤ C :=
  Nat.le_trans (mAllNum_rwLen_le v body hns hside hfresh p) (by omega)

private theorem certExNumIntro_le {side : List NNFForm} {x : Nat} {body : NNFForm} {t : Term}
    {hfree : freeForTermNNF x t body = true} {hns : noShadowingNNF [] [] (.ex x body) = true}
    {hside : noShadowSeq side} {p : CertRW (substNNF x t body :: side)} {B W C : Nat}
    (hp : rwLen p.1 ≤ B) (hsw : seqWidth side ≤ W)
    (hC : B + 16 + 2 * W + 2 * nnfLen (.ex x body) + termLen t ≤ C) :
    rwLen (certExNumIntro x body t hfree hns hside p).1 ≤ C := by
  have h := rwLen_certExNumIntro x body t hfree hns hside p
  have hsw' := seqWidth_cons_bound (.ex x body) side
  omega

private theorem rLift_rwLen_le {φ : NNFForm} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hside : noShadowSeq side) (p : CertRW [φ]) :
    rwLen (rLift hφ hside p).1 = rwLen p.1 := by
  unfold rLift; exact certWk_rwLen _ _ p

private def mLitHyp0 {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq s t :: .neq s t :: side) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (certLitTaut (.eq s t) rfl)

private theorem mLitHyp0_rwLen_le {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    rwLen (mLitHyp0 (s := s) (t := t) hside).1 ≤ 60 + 8 * (termLen s + termLen t) := by
  unfold mLitHyp0; rw [certWk_rwLen]
  have hT := certLitTaut_rwLen_le (.eq s t) rfl
  simp only [nnfLen] at hT; omega

private def mLitHyp1 {φ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hside : noShadowSeq side) :
    CertRW (.eq s t :: φ :: .neq s t :: side) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hφ (noShadowSeq_cons_of rfl hside)))
    (certLitTaut (.eq s t) rfl)

private theorem mLitHyp1_rwLen_le {φ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hside : noShadowSeq side) :
    rwLen (mLitHyp1 (φ := φ) (s := s) (t := t) hφ hside).1 ≤ 60 + 8 * (termLen s + termLen t) := by
  unfold mLitHyp1; rw [certWk_rwLen]
  have hT := certLitTaut_rwLen_le (.eq s t) rfl
  simp only [nnfLen] at hT; omega

/-! ## Part 1: Pure Cut-Free Finite-Combinatorial `CertRW` Laws (Transversal & Connected Overlap) -/

abbrev mem0 (k : Nat) : NNFForm := .mem (binTerm k) 0
abbrev nmem0 (k : Nat) : NNFForm := .nmem (binTerm k) 0

private theorem nnfLen_mem0_le (k : Nat) (hk : k ≤ 5) : nnfLen (mem0 k) ≤ 20 := by
  match k with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
  | _ + 6 => omega

private theorem nnfLen_nmem0_le (k : Nat) (hk : k ≤ 5) : nnfLen (nmem0 k) ≤ 20 := by
  match k with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
  | _ + 6 => omega

private def closeNmem {side : List NNFForm} (k : Nat)
    (hside : noShadowSeq side) (hmem : mem0 k ∈ side) : CertRW (nmem0 k :: side) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hmem) (noShadowSeq_cons_of rfl hside)
    (certLitTaut (mem0 k) rfl)

private theorem closeNmem_rwLen_le {side : List NNFForm} (k : Nat) (hk : k ≤ 5)
    (hside : noShadowSeq side) (hmem : mem0 k ∈ side) :
    rwLen (closeNmem k hside hmem).1 ≤ 120 := by
  unfold closeNmem; rw [certWk_rwLen]
  have h2 := certLitTaut_rwLen_le (mem0 k) rfl
  have h3 := nnfLen_mem0_le k hk; omega

private def closeMem {side : List NNFForm} (k : Nat)
    (hside : noShadowSeq side) (hmem : nmem0 k ∈ side) : CertRW (mem0 k :: side) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ hmem
    · exact List.mem_cons_self) (noShadowSeq_cons_of rfl hside)
    (certLitTaut (mem0 k) rfl)

private theorem closeMem_rwLen_le {side : List NNFForm} (k : Nat) (hk : k ≤ 5)
    (hside : noShadowSeq side) (hmem : nmem0 k ∈ side) :
    rwLen (closeMem k hside hmem).1 ≤ 120 := by
  unfold closeMem; rw [certWk_rwLen]
  have h2 := certLitTaut_rwLen_le (mem0 k) rfl
  have h3 := nnfLen_mem0_le k hk; omega

abbrev negAnd3 (a b c : Nat) : NNFForm := .and (nmem0 a) (.and (nmem0 b) (nmem0 c))

private def closeNegAnd3InSide {side : List NNFForm} (a b c : Nat)
    (hside : noShadowSeq side) (hClause : negAnd3 a b c ∈ side)
    (ha : mem0 a ∈ side) (hb : mem0 b ∈ side) (hc : mem0 c ∈ side) : CertRW side :=
  let pBC : CertRW (.and (nmem0 b) (nmem0 c) :: side) :=
    certAndIntro rfl rfl hside (closeNmem b hside hb) (closeNmem c hside hc)
  let pABC : CertRW (negAnd3 a b c :: side) :=
    certAndIntro rfl rfl hside (closeNmem a hside ha) pBC
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | ht
    · exact hClause
    · exact ht) hside pABC

private theorem closeNegAnd3InSide_rwLen_le {side : List NNFForm} (a b c : Nat)
    (ha5 : a ≤ 5) (hb5 : b ≤ 5) (hc5 : c ≤ 5)
    (hside : noShadowSeq side) (hClause : negAnd3 a b c ∈ side)
    (ha : mem0 a ∈ side) (hb : mem0 b ∈ side) (hc : mem0 c ∈ side) :
    rwLen (closeNegAnd3InSide a b c hside hClause ha hb hc).1 ≤ 700 + 4 * seqWidth side := by
  unfold closeNegAnd3InSide; dsimp only; rw [certWk_rwLen]
  have hABC := certAndIntro_rwLen_bound (a := nmem0 a) (b := .and (nmem0 b) (nmem0 c)) rfl rfl hside
    (closeNmem a hside ha) (certAndIntro rfl rfl hside (closeNmem b hside hb) (closeNmem c hside hc))
  have hBC := certAndIntro_rwLen_bound (a := nmem0 b) (b := nmem0 c) rfl rfl hside
    (closeNmem b hside hb) (closeNmem c hside hc)
  have hca := closeNmem_rwLen_le a ha5 hside ha
  have hcb := closeNmem_rwLen_le b hb5 hside hb
  have hcc := closeNmem_rwLen_le c hc5 hside hc
  have hla := nnfLen_nmem0_le a ha5; have hlb := nnfLen_nmem0_le b hb5; have hlc := nnfLen_nmem0_le c hc5
  have hlen1 : nnfLen (.and (nmem0 b) (nmem0 c)) ≤ 41 := by rw [nnfLen_and]; omega
  have hlen2 : nnfLen (.and (nmem0 a) (.and (nmem0 b) (nmem0 c))) ≤ 62 := by
    rw [nnfLen_and]; omega
  omega

private def mSwapHead {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : CertRW (a :: b :: s)) : CertRW (b :: a :: s) :=
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
    (noShadowSeq_cons_of hb (noShadowSeq_cons_of ha hs)) p

private theorem mSwapHead_rwLen {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : CertRW (a :: b :: s)) :
    rwLen (mSwapHead ha hb hs p).1 = rwLen p.1 := by
  unfold mSwapHead; exact certWk_rwLen _ _ p

private def mAbsorbHead {a : NNFForm} {s : List NNFForm}
    (hs : noShadowSeq s) (hmem : a ∈ s) (p : CertRW (a :: s)) : CertRW s :=
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | ht
    · exact hmem
    · exact ht) hs p

private theorem mAbsorbHead_rwLen {a : NNFForm} {s : List NNFForm}
    (hs : noShadowSeq s) (hmem : a ∈ s) (p : CertRW (a :: s)) :
    rwLen (mAbsorbHead hs hmem p).1 = rwLen p.1 := by
  unfold mAbsorbHead; exact certWk_rwLen _ _ p

/-- Closed `.allSet 0` introduction over empty side context (`mAllSet0`). -/
private def mAllSet0 (body : NNFForm)
    (hns : noShadowingNNF [] [] (.allSet 0 body) = true)
    (hfree : freeForSetNNF 0 0 body = true)
    (p : CertRW [substSetNNF 0 0 body]) : CertRW [.allSet 0 body] :=
  ⟨.allSet [] 0 body 0 hfree (fun _ h => by cases h) (by simp [freeSetVarsNNF]) p.1,
   by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of hns noShadowSeq_nil, p.2⟩⟩

private theorem mAllSet0_rwLen (body : NNFForm)
    (hns : noShadowingNNF [] [] (.allSet 0 body) = true)
    (hfree : freeForSetNNF 0 0 body = true)
    (p : CertRW [substSetNNF 0 0 body]) :
    rwLen (mAllSet0 body hns hfree p).1 ≤ 18 + 2 * nnfLen (.allSet 0 body) + rwLen p.1 := by
  unfold mAllSet0; dsimp only [rwLen, groupWidth, seqWidth]
  have hstr : "All".length = 3 := rfl
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  omega

private def foldStep {x rest : NNFForm} {pre : List NNFForm}
    (hx : noShadowingNNF [] [] x = true) (hrest : noShadowingNNF [] [] rest = true)
    (hpre : noShadowSeq pre) (p : CertRW (rest :: (pre ++ [x]))) : CertRW (.or x rest :: pre) :=
  let p1 : CertRW (x :: rest :: pre) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | hp | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hp)
      · exact Or.inl rfl) (noShadowSeq_cons_of hx (noShadowSeq_cons_of hrest hpre)) p
  mPackOr hx hrest hpre p1

private theorem foldStep_rwLen_le {x rest : NNFForm} {pre : List NNFForm}
    (hx : noShadowingNNF [] [] x = true) (hrest : noShadowingNNF [] [] rest = true)
    (hpre : noShadowSeq pre) (p : CertRW (rest :: (pre ++ [x]))) :
    rwLen (foldStep hx hrest hpre p).1 ≤
      rwLen p.1 + 40 + 8 * (nnfLen x + nnfLen rest) + 4 * seqWidth pre := by
  unfold foldStep; dsimp only
  refine Nat.le_trans (mPackOr_rwLen_le hx hrest hpre _) ?_
  rw [certWk_rwLen]; exact Nat.le_refl _

private def foldOr7 {a b c d e f g : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hc : noShadowingNNF [] [] c = true) (hd : noShadowingNNF [] [] d = true)
    (he : noShadowingNNF [] [] e = true) (hf : noShadowingNNF [] [] f = true)
    (hg : noShadowingNNF [] [] g = true)
    (p : CertRW [a, b, c, d, e, f, g]) :
    CertRW [.or a (.or b (.or c (.or d (.or e (.or f g)))))] :=
  have h1 : noShadowSeq [a] := noShadowSeq_cons_of ha noShadowSeq_nil
  have h2 : noShadowSeq [a, b] := noShadowSeq_cons_of ha (noShadowSeq_cons_of hb noShadowSeq_nil)
  have h3 : noShadowSeq [a, b, c] :=
    noShadowSeq_cons_of ha (noShadowSeq_cons_of hb (noShadowSeq_cons_of hc noShadowSeq_nil))
  have h4 : noShadowSeq [a, b, c, d] :=
    noShadowSeq_cons_of ha (noShadowSeq_cons_of hb (noShadowSeq_cons_of hc (noShadowSeq_cons_of hd noShadowSeq_nil)))
  have h5 : noShadowSeq [a, b, c, d, e] :=
    noShadowSeq_cons_of ha (noShadowSeq_cons_of hb (noShadowSeq_cons_of hc (noShadowSeq_cons_of hd (noShadowSeq_cons_of he noShadowSeq_nil))))
  have h5f : noShadowSeq (g :: ([a, b, c, d, e] ++ [f])) :=
    noShadowSeq_cons_of hg (noShadowSeq_cons_of ha (noShadowSeq_cons_of hb (noShadowSeq_cons_of hc
      (noShadowSeq_cons_of hd (noShadowSeq_cons_of he (noShadowSeq_cons_of hf noShadowSeq_nil))))))
  let q0 : CertRW (g :: ([a, b, c, d, e] ++ [f])) :=
    certWk (fun x hx => by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl) h5f p
  foldStep ha (noShadow_or hb (noShadow_or hc (noShadow_or hd (noShadow_or he (noShadow_or hf hg))))) noShadowSeq_nil
    (foldStep hb (noShadow_or hc (noShadow_or hd (noShadow_or he (noShadow_or hf hg)))) h1
      (foldStep hc (noShadow_or hd (noShadow_or he (noShadow_or hf hg))) h2
        (foldStep hd (noShadow_or he (noShadow_or hf hg)) h3
          (foldStep he (noShadow_or hf hg) h4
            (foldStep hf hg h5 q0)))))

private theorem foldOr7_rwLen_le {a b c d e f g : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hc : noShadowingNNF [] [] c = true) (hd : noShadowingNNF [] [] d = true)
    (he : noShadowingNNF [] [] e = true) (hf : noShadowingNNF [] [] f = true)
    (hg : noShadowingNNF [] [] g = true) (p : CertRW [a, b, c, d, e, f, g])
    {M : Nat} (hM : nnfLen a + nnfLen b + nnfLen c + nnfLen d + nnfLen e + nnfLen f + nnfLen g ≤ M) :
    rwLen (foldOr7 ha hb hc hd he hf hg p).1 ≤ rwLen p.1 + 800 + 72 * M := by
  have stepLe {x rest : NNFForm} {pre : List NNFForm} {q : CertRW (rest :: (pre ++ [x]))} {B C : Nat}
      {hx : noShadowingNNF [] [] x = true} {hr : noShadowingNNF [] [] rest = true}
      {hp : noShadowSeq pre} (hq : rwLen q.1 ≤ B)
      (hC : B + 40 + 8 * (nnfLen x + nnfLen rest) + 4 * seqWidth pre ≤ C) :
      rwLen (foldStep hx hr hp q).1 ≤ C :=
    Nat.le_trans (foldStep_rwLen_le hx hr hp q) (by omega)
  have sw0 : seqWidth [] = 2 := rfl
  have sw1 := seqWidth_cons_bound a []
  have sw2 := seqWidth_cons_bound a [b]; have sw2' := seqWidth_cons_bound b []
  have sw3 := seqWidth_cons_bound a [b, c]; have sw3' := seqWidth_cons_bound b [c]; have sw3'' := seqWidth_cons_bound c []
  have sw4 := seqWidth_cons_bound a [b, c, d]; have sw4' := seqWidth_cons_bound b [c, d]; have sw4'' := seqWidth_cons_bound c [d]; have sw4''' := seqWidth_cons_bound d []
  have sw5 := seqWidth_cons_bound a [b, c, d, e]; have sw5' := seqWidth_cons_bound b [c, d, e]; have sw5'' := seqWidth_cons_bound c [d, e]; have sw5''' := seqWidth_cons_bound d [e]; have sw5'''' := seqWidth_cons_bound e []
  unfold foldOr7; dsimp only
  refine stepLe (B := rwLen p.1 + 650 + 60 * M) ?_ (by simp only [nnfLen_or]; omega)
  refine stepLe (B := rwLen p.1 + 520 + 48 * M) ?_ (by simp only [nnfLen_or, List.nil_append]; omega)
  refine stepLe (B := rwLen p.1 + 390 + 36 * M) ?_ (by simp only [nnfLen_or, List.nil_append, List.cons_append]; omega)
  refine stepLe (B := rwLen p.1 + 260 + 24 * M) ?_ (by simp only [nnfLen_or, List.nil_append, List.cons_append]; omega)
  refine stepLe (B := rwLen p.1 + 130 + 12 * M) ?_ (by simp only [nnfLen_or, List.nil_append, List.cons_append]; omega)
  refine stepLe (B := rwLen p.1) ?_ (by simp only [List.nil_append, List.cons_append]; omega)
  simp only [certWk, rwLen]; exact Nat.le_refl _

/-! ### Theorem 1: Cardinality-Free 5-Colour 4-Cycle Transversal (`transversal4CycleForm`) -/

def transversal4CycleBody : NNFForm :=
  .or (negAnd3 2 3 4)
    (.or (negAnd3 0 3 4)
      (.or (negAnd3 0 1 4)
        (.or (negAnd3 1 2 4)
          (.or (mem0 4)
            (.or (.and (mem0 0) (mem0 2)) (.and (mem0 1) (mem0 3)))))))

def transversal4CycleForm : NNFForm := .allSet 0 transversal4CycleBody

theorem transversal4CycleForm_noShadowing :
    noShadowingNNF [] [] transversal4CycleForm = true := rfl

private def transversalSeq : List NNFForm :=
  [negAnd3 2 3 4, negAnd3 0 3 4, negAnd3 0 1 4, negAnd3 1 2 4,
   mem0 4, .and (mem0 0) (mem0 2), .and (mem0 1) (mem0 3)]

private theorem noShadowSeq_transversalSeq : noShadowSeq transversalSeq := fun f hf => by
  simp only [transversalSeq, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def certTransversalSeq : CertRW transversalSeq :=
  let hS := noShadowSeq_transversalSeq
  let s0 := mem0 0 :: transversalSeq; let s2 := mem0 2 :: transversalSeq
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl hS
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hS
  let p01 : CertRW (mem0 1 :: s0) :=
    closeNegAnd3InSide 0 1 4 (noShadowSeq_cons_of rfl hs0)
      (by simp [s0, transversalSeq]) (by simp [s0]) List.mem_cons_self (by simp [s0, transversalSeq])
  let p03 : CertRW (mem0 3 :: s0) :=
    closeNegAnd3InSide 0 3 4 (noShadowSeq_cons_of rfl hs0)
      (by simp [s0, transversalSeq]) (by simp [s0]) List.mem_cons_self (by simp [s0, transversalSeq])
  let p0 : CertRW s0 := mAbsorbHead hs0 (by simp [s0, transversalSeq]) (certAndIntro rfl rfl hs0 p01 p03)
  let p21 : CertRW (mem0 1 :: s2) :=
    closeNegAnd3InSide 1 2 4 (noShadowSeq_cons_of rfl hs2)
      (by simp [s2, transversalSeq]) List.mem_cons_self (by simp [s2]) (by simp [s2, transversalSeq])
  let p23 : CertRW (mem0 3 :: s2) :=
    closeNegAnd3InSide 2 3 4 (noShadowSeq_cons_of rfl hs2)
      (by simp [s2, transversalSeq]) (by simp [s2]) List.mem_cons_self (by simp [s2, transversalSeq])
  let p2 : CertRW s2 := mAbsorbHead hs2 (by simp [s2, transversalSeq]) (certAndIntro rfl rfl hs2 p21 p23)
  mAbsorbHead hS (by simp [transversalSeq]) (certAndIntro rfl rfl hS p0 p2)

/-- **Theorem 1 (`certTransversal4Cycle`):** Closed cut-free `CertRW` for the cardinality-free
    5-colour 4-cycle transversal lemma. -/
def certTransversal4Cycle : CertRW [transversal4CycleForm] :=
  mAllSet0 transversal4CycleBody rfl rfl
    (certCast rfl (foldOr7 rfl rfl rfl rfl rfl rfl rfl certTransversalSeq))

private theorem sw_transversalSeq : seqWidth transversalSeq ≤ 400 := by decide
private theorem sw_transversalSeq0 : seqWidth (mem0 0 :: transversalSeq) ≤ 430 :=
  Nat.le_trans (seqWidth_cons_bound (mem0 0) transversalSeq) (Nat.le_trans (Nat.add_le_add_left sw_transversalSeq _) (by decide))
private theorem sw_transversalSeq2 : seqWidth (mem0 2 :: transversalSeq) ≤ 430 :=
  Nat.le_trans (seqWidth_cons_bound (mem0 2) transversalSeq) (Nat.le_trans (Nat.add_le_add_left sw_transversalSeq _) (by decide))

theorem certTransversal4Cycle_rwLen_lt : rwLen certTransversal4Cycle.1 < 50000 := by
  have hSeq : rwLen certTransversalSeq.1 ≤ 15000 := by
    have hLeaf (a b c k : Nat) (ha : a ≤ 5) (hb : b ≤ 5) (hc : c ≤ 5) (hk : k ≤ 5)
        (base : List NNFForm) (hBase : seqWidth base ≤ 430)
        (hs : noShadowSeq (mem0 k :: base)) (hCl : negAnd3 a b c ∈ mem0 k :: base)
        (hA : mem0 a ∈ mem0 k :: base) (hB : mem0 b ∈ mem0 k :: base) (hC : mem0 c ∈ mem0 k :: base) :
        rwLen (closeNegAnd3InSide a b c hs hCl hA hB hC).1 ≤ 2800 := by
      have h1 := closeNegAnd3InSide_rwLen_le a b c ha hb hc hs hCl hA hB hC
      have h2 := seqWidth_cons_bound (mem0 k) base; have h3 := nnfLen_mem0_le k hk; omega
    unfold certTransversalSeq; dsimp only; rw [mAbsorbHead_rwLen]
    refine certAndIntro_le (Ba := 6800) (Bb := 6800) ?_ ?_ sw_transversalSeq (by decide)
    · rw [mAbsorbHead_rwLen]
      exact certAndIntro_le (Ba := 2800) (Bb := 2800)
        (hLeaf 0 1 4 1 (by decide) (by decide) (by decide) (by decide) _ sw_transversalSeq0 _ _ _ _ _)
        (hLeaf 0 3 4 3 (by decide) (by decide) (by decide) (by decide) _ sw_transversalSeq0 _ _ _ _ _) sw_transversalSeq0 (by decide)
    · rw [mAbsorbHead_rwLen]
      exact certAndIntro_le (Ba := 2800) (Bb := 2800)
        (hLeaf 1 2 4 1 (by decide) (by decide) (by decide) (by decide) _ sw_transversalSeq2 _ _ _ _ _)
        (hLeaf 2 3 4 3 (by decide) (by decide) (by decide) (by decide) _ sw_transversalSeq2 _ _ _ _ _) sw_transversalSeq2 (by decide)
  have hBody : rwLen (foldOr7 rfl rfl rfl rfl rfl rfl rfl certTransversalSeq).1 ≤ 15000 + 800 + 72 * 400 :=
    Nat.le_trans (foldOr7_rwLen_le _ _ _ _ _ _ _ _ (M := 400) (by decide)) (Nat.add_le_add_right (Nat.add_le_add_right hSeq _) _)
  unfold certTransversal4Cycle
  refine Nat.lt_of_le_of_lt (mAllSet0_rwLen _ _ _ _) ?_
  rw [certCast_rwLen]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hBody _) (by decide)

/-! ### Theorem 2: Exact 4-Vertex Connected-Overlap-Graph Trichotomy (`overlapGraphTrichotomyForm`) -/

def overlapGraphTrichotomyBody : NNFForm :=
  .or (negAnd3 0 1 2)
    (.or (negAnd3 0 3 4)
      (.or (negAnd3 1 3 5)
        (.or (negAnd3 2 4 5)
          (.or (.and (mem0 0) (mem0 5))
            (.or (.and (mem0 1) (mem0 4))
              (.or (.and (mem0 2) (mem0 3))
                (.or (negAnd3 3 4 5)
                  (.or (negAnd3 1 2 5)
                    (.or (negAnd3 0 2 4) (negAnd3 0 1 3))))))))))

def overlapGraphTrichotomyForm : NNFForm := .allSet 0 overlapGraphTrichotomyBody

theorem overlapGraphTrichotomyForm_noShadowing :
    noShadowingNNF [] [] overlapGraphTrichotomyForm = true := rfl

private def overlapSeq : List NNFForm :=
  [negAnd3 0 1 2, negAnd3 0 3 4, negAnd3 1 3 5, negAnd3 2 4 5,
   .and (mem0 0) (mem0 5), .and (mem0 1) (mem0 4), .and (mem0 2) (mem0 3),
   negAnd3 3 4 5, negAnd3 1 2 5, negAnd3 0 2 4, negAnd3 0 1 3]

private theorem noShadowSeq_overlapSeq : noShadowSeq overlapSeq := fun f hf => by
  simp only [overlapSeq, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def certOverlapSeq : CertRW overlapSeq :=
  let hS := noShadowSeq_overlapSeq
  let branchM3 (sUV : List NNFForm) (hsUV : noShadowSeq sUV)
      (hSub : ∀ f ∈ overlapSeq, f ∈ sUV)
      (p2 : CertRW (mem0 2 :: sUV)) (p3 : CertRW (mem0 3 :: sUV)) : CertRW sUV :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf; rcases hf with rfl | ht
      · exact hSub _ (by simp [overlapSeq])
      · exact ht) hsUV (certAndIntro rfl rfl hsUV p2 p3)
  let s0 := mem0 0 :: overlapSeq; let s5 := mem0 5 :: overlapSeq
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl hS
  have hs5 : noShadowSeq s5 := noShadowSeq_cons_of rfl hS
  let s01 := mem0 1 :: s0; have hs01 : noShadowSeq s01 := noShadowSeq_cons_of rfl hs0
  let s04 := mem0 4 :: s0; have hs04 : noShadowSeq s04 := noShadowSeq_cons_of rfl hs0
  let s51 := mem0 1 :: s5; have hs51 : noShadowSeq s51 := noShadowSeq_cons_of rfl hs5
  let s54 := mem0 4 :: s5; have hs54 : noShadowSeq s54 := noShadowSeq_cons_of rfl hs5
  let l012 := closeNegAnd3InSide 0 1 2 (noShadowSeq_cons_of rfl hs01) (by simp [s01, s0, overlapSeq])
    (by simp [s01, s0]) (by simp [s01]) List.mem_cons_self
  let l013 := closeNegAnd3InSide 0 1 3 (noShadowSeq_cons_of rfl hs01) (by simp [s01, s0, overlapSeq])
    (by simp [s01, s0]) (by simp [s01]) List.mem_cons_self
  let l042 := closeNegAnd3InSide 0 2 4 (noShadowSeq_cons_of rfl hs04) (by simp [s04, s0, overlapSeq])
    (by simp [s04, s0]) List.mem_cons_self (by simp [s04])
  let l043 := closeNegAnd3InSide 0 3 4 (noShadowSeq_cons_of rfl hs04) (by simp [s04, s0, overlapSeq])
    (by simp [s04, s0]) List.mem_cons_self (by simp [s04])
  let l512 := closeNegAnd3InSide 1 2 5 (noShadowSeq_cons_of rfl hs51) (by simp [s51, s5, overlapSeq])
    (by simp [s51]) List.mem_cons_self (by simp [s51, s5])
  let l513 := closeNegAnd3InSide 1 3 5 (noShadowSeq_cons_of rfl hs51) (by simp [s51, s5, overlapSeq])
    (by simp [s51]) List.mem_cons_self (by simp [s51, s5])
  let l542 := closeNegAnd3InSide 2 4 5 (noShadowSeq_cons_of rfl hs54) (by simp [s54, s5, overlapSeq])
    List.mem_cons_self (by simp [s54]) (by simp [s54, s5])
  let l543 := closeNegAnd3InSide 3 4 5 (noShadowSeq_cons_of rfl hs54) (by simp [s54, s5, overlapSeq])
    List.mem_cons_self (by simp [s54]) (by simp [s54, s5])
  let p01 := branchM3 s01 hs01 (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) l012 l013
  let p04 := branchM3 s04 hs04 (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) l042 l043
  let p51 := branchM3 s51 hs51 (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) l512 l513
  let p54 := branchM3 s54 hs54 (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) l542 l543
  let p0 : CertRW s0 := mAbsorbHead hs0 (by simp [s0, overlapSeq]) (certAndIntro rfl rfl hs0 p01 p04)
  let p5 : CertRW s5 := mAbsorbHead hs5 (by simp [s5, overlapSeq]) (certAndIntro rfl rfl hs5 p51 p54)
  mAbsorbHead hS (by simp [overlapSeq]) (certAndIntro rfl rfl hS p0 p5)

private def certOverlapBody : CertRW [overlapGraphTrichotomyBody] :=
  let d0 := negAnd3 0 1 2; let d1 := negAnd3 0 3 4; let d2 := negAnd3 1 3 5; let d3 := negAnd3 2 4 5
  let m1 := NNFForm.and (mem0 0) (mem0 5); let m2 := NNFForm.and (mem0 1) (mem0 4)
  let m3 := NNFForm.and (mem0 2) (mem0 3)
  let s0 := negAnd3 3 4 5; let s1 := negAnd3 1 2 5; let s2 := negAnd3 0 2 4; let s3 := negAnd3 0 1 3
  have hPre1 : noShadowSeq [d0] := noShadowSeq_cons_of rfl noShadowSeq_nil
  have hPre2 : noShadowSeq [d0, d1] := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil)
  have hPre3 : noShadowSeq [d0, d1, d2] := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil))
  have hPre4 : noShadowSeq [d0, d1, d2, d3] := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil)))
  have hPre5 : noShadowSeq [d0, d1, d2, d3, m1] := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil))))
  have hPre6 : noShadowSeq [d0, d1, d2, d3, m1, m2] := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil)))))
  have hPre7 : noShadowSeq [d0, d1, d2, d3, m1, m2, m3] := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil))))))
  have hPre8 : noShadowSeq [d0, d1, d2, d3, m1, m2, m3, s0] := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil)))))))
  have hPre9 : noShadowSeq [d0, d1, d2, d3, m1, m2, m3, s0, s1] := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil))))))))
  let q0 : CertRW (s3 :: ([d0, d1, d2, d3, m1, m2, m3, s0, s1] ++ [s2])) :=
    certWk (fun f hf => by
      simp only [overlapSeq, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
          (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil)))))))))))
      certOverlapSeq
  foldStep rfl rfl noShadowSeq_nil
    (foldStep rfl rfl hPre1
      (foldStep rfl rfl hPre2
        (foldStep rfl rfl hPre3
          (foldStep rfl rfl hPre4
            (foldStep rfl rfl hPre5
              (foldStep rfl rfl hPre6
                (foldStep rfl rfl hPre7
                  (foldStep rfl rfl hPre8
                    (foldStep rfl rfl hPre9 q0)))))))))

/-- **Theorem 2 (`certOverlapGraphTrichotomy`):** Closed cut-free `CertRW` for the 4-vertex
    connected-overlap-graph trichotomy (two disjoint edges OR star `K_{1,3}`). -/
def certOverlapGraphTrichotomy : CertRW [overlapGraphTrichotomyForm] :=
  mAllSet0 overlapGraphTrichotomyBody rfl rfl (certCast rfl certOverlapBody)

private theorem sw_overlapSeq : seqWidth overlapSeq ≤ 700 := by decide
private theorem sw_overlapSeq0 : seqWidth (mem0 0 :: overlapSeq) ≤ 730 :=
  Nat.le_trans (seqWidth_cons_bound (mem0 0) overlapSeq) (Nat.le_trans (Nat.add_le_add_left sw_overlapSeq _) (by decide))
private theorem sw_overlapSeq5 : seqWidth (mem0 5 :: overlapSeq) ≤ 730 :=
  Nat.le_trans (seqWidth_cons_bound (mem0 5) overlapSeq) (Nat.le_trans (Nat.add_le_add_left sw_overlapSeq _) (by decide))
private theorem sw_overlapSeq01 : seqWidth (mem0 1 :: mem0 0 :: overlapSeq) ≤ 760 :=
  Nat.le_trans (seqWidth_cons_bound (mem0 1) _) (Nat.le_trans (Nat.add_le_add_left sw_overlapSeq0 _) (by decide))
private theorem sw_overlapSeq04 : seqWidth (mem0 4 :: mem0 0 :: overlapSeq) ≤ 760 :=
  Nat.le_trans (seqWidth_cons_bound (mem0 4) _) (Nat.le_trans (Nat.add_le_add_left sw_overlapSeq0 _) (by decide))
private theorem sw_overlapSeq51 : seqWidth (mem0 1 :: mem0 5 :: overlapSeq) ≤ 760 :=
  Nat.le_trans (seqWidth_cons_bound (mem0 1) _) (Nat.le_trans (Nat.add_le_add_left sw_overlapSeq5 _) (by decide))
private theorem sw_overlapSeq54 : seqWidth (mem0 4 :: mem0 5 :: overlapSeq) ≤ 760 :=
  Nat.le_trans (seqWidth_cons_bound (mem0 4) _) (Nat.le_trans (Nat.add_le_add_left sw_overlapSeq5 _) (by decide))

theorem certOverlapGraphTrichotomy_rwLen_lt : rwLen certOverlapGraphTrichotomy.1 < 120000 := by
  have hSeq : rwLen certOverlapSeq.1 < 50000 := by
    have hLeaf (a b c : Nat) (ha : a ≤ 5) (hb : b ≤ 5) (hc : c ≤ 5)
        (k : Nat) (hk : k ≤ 5) (base : List NNFForm) (hBase : seqWidth base ≤ 760)
        (hs : noShadowSeq (mem0 k :: base)) (hCl : negAnd3 a b c ∈ mem0 k :: base)
        (hA : mem0 a ∈ mem0 k :: base) (hB : mem0 b ∈ mem0 k :: base) (hC : mem0 c ∈ mem0 k :: base) :
        rwLen (closeNegAnd3InSide a b c hs hCl hA hB hC).1 ≤ 4200 := by
      have h1 := closeNegAnd3InSide_rwLen_le a b c ha hb hc hs hCl hA hB hC
      have h2 := seqWidth_cons_bound (mem0 k) base; have h3 := nnfLen_mem0_le k hk; omega
    have hSeqLe : rwLen certOverlapSeq.1 ≤ 49000 := by
      unfold certOverlapSeq; dsimp only; rw [mAbsorbHead_rwLen]
      refine certAndIntro_le (Ba := 23500) (Bb := 23500) ?_ ?_ sw_overlapSeq (by decide)
      · rw [mAbsorbHead_rwLen]
        refine certAndIntro_le (Ba := 10200) (Bb := 10200) ?_ ?_ sw_overlapSeq0 (by decide)
        · simp only [certWk, rwLen]
          exact certAndIntro_le (Ba := 4200) (Bb := 4200)
            (hLeaf 0 1 2 (by decide) (by decide) (by decide) 2 (by decide) _ sw_overlapSeq01 _ _ _ _ _)
            (hLeaf 0 1 3 (by decide) (by decide) (by decide) 3 (by decide) _ sw_overlapSeq01 _ _ _ _ _) sw_overlapSeq01 (by decide)
        · simp only [certWk, rwLen]
          exact certAndIntro_le (Ba := 4200) (Bb := 4200)
            (hLeaf 0 2 4 (by decide) (by decide) (by decide) 2 (by decide) _ sw_overlapSeq04 _ _ _ _ _)
            (hLeaf 0 3 4 (by decide) (by decide) (by decide) 3 (by decide) _ sw_overlapSeq04 _ _ _ _ _) sw_overlapSeq04 (by decide)
      · rw [mAbsorbHead_rwLen]
        refine certAndIntro_le (Ba := 10200) (Bb := 10200) ?_ ?_ sw_overlapSeq5 (by decide)
        · simp only [certWk, rwLen]
          exact certAndIntro_le (Ba := 4200) (Bb := 4200)
            (hLeaf 1 2 5 (by decide) (by decide) (by decide) 2 (by decide) _ sw_overlapSeq51 _ _ _ _ _)
            (hLeaf 1 3 5 (by decide) (by decide) (by decide) 3 (by decide) _ sw_overlapSeq51 _ _ _ _ _) sw_overlapSeq51 (by decide)
        · simp only [certWk, rwLen]
          exact certAndIntro_le (Ba := 4200) (Bb := 4200)
            (hLeaf 2 4 5 (by decide) (by decide) (by decide) 2 (by decide) _ sw_overlapSeq54 _ _ _ _ _)
            (hLeaf 3 4 5 (by decide) (by decide) (by decide) 3 (by decide) _ sw_overlapSeq54 _ _ _ _ _) sw_overlapSeq54 (by decide)
    omega
  have hBody : rwLen certOverlapBody.1 < 115000 := by
    have cAll :
      40 + 8 * (nnfLen (negAnd3 0 1 2) + nnfLen (.or (negAnd3 0 3 4) (.or (negAnd3 1 3 5) (.or (negAnd3 2 4 5) (.or (.and (mem0 0) (mem0 5)) (.or (.and (mem0 1) (mem0 4)) (.or (.and (mem0 2) (mem0 3)) (.or (negAnd3 3 4 5) (.or (negAnd3 1 2 5) (.or (negAnd3 0 2 4) (negAnd3 0 1 3))))))))))) + 4 * seqWidth [] < 6000 ∧
      40 + 8 * (nnfLen (negAnd3 0 3 4) + nnfLen (.or (negAnd3 1 3 5) (.or (negAnd3 2 4 5) (.or (.and (mem0 0) (mem0 5)) (.or (.and (mem0 1) (mem0 4)) (.or (.and (mem0 2) (mem0 3)) (.or (negAnd3 3 4 5) (.or (negAnd3 1 2 5) (.or (negAnd3 0 2 4) (negAnd3 0 1 3)))))))))) + 4 * seqWidth [negAnd3 0 1 2] < 6000 ∧
      40 + 8 * (nnfLen (negAnd3 1 3 5) + nnfLen (.or (negAnd3 2 4 5) (.or (.and (mem0 0) (mem0 5)) (.or (.and (mem0 1) (mem0 4)) (.or (.and (mem0 2) (mem0 3)) (.or (negAnd3 3 4 5) (.or (negAnd3 1 2 5) (.or (negAnd3 0 2 4) (negAnd3 0 1 3))))))))) + 4 * seqWidth [negAnd3 0 1 2, negAnd3 0 3 4] < 6000 ∧
      40 + 8 * (nnfLen (negAnd3 2 4 5) + nnfLen (.or (.and (mem0 0) (mem0 5)) (.or (.and (mem0 1) (mem0 4)) (.or (.and (mem0 2) (mem0 3)) (.or (negAnd3 3 4 5) (.or (negAnd3 1 2 5) (.or (negAnd3 0 2 4) (negAnd3 0 1 3)))))))) + 4 * seqWidth [negAnd3 0 1 2, negAnd3 0 3 4, negAnd3 1 3 5] < 6000 ∧
      40 + 8 * (nnfLen (.and (mem0 0) (mem0 5)) + nnfLen (.or (.and (mem0 1) (mem0 4)) (.or (.and (mem0 2) (mem0 3)) (.or (negAnd3 3 4 5) (.or (negAnd3 1 2 5) (.or (negAnd3 0 2 4) (negAnd3 0 1 3))))))) + 4 * seqWidth [negAnd3 0 1 2, negAnd3 0 3 4, negAnd3 1 3 5, negAnd3 2 4 5] < 6000 ∧
      40 + 8 * (nnfLen (.and (mem0 1) (mem0 4)) + nnfLen (.or (.and (mem0 2) (mem0 3)) (.or (negAnd3 3 4 5) (.or (negAnd3 1 2 5) (.or (negAnd3 0 2 4) (negAnd3 0 1 3)))))) + 4 * seqWidth [negAnd3 0 1 2, negAnd3 0 3 4, negAnd3 1 3 5, negAnd3 2 4 5, .and (mem0 0) (mem0 5)] < 6000 ∧
      40 + 8 * (nnfLen (.and (mem0 2) (mem0 3)) + nnfLen (.or (negAnd3 3 4 5) (.or (negAnd3 1 2 5) (.or (negAnd3 0 2 4) (negAnd3 0 1 3))))) + 4 * seqWidth [negAnd3 0 1 2, negAnd3 0 3 4, negAnd3 1 3 5, negAnd3 2 4 5, .and (mem0 0) (mem0 5), .and (mem0 1) (mem0 4)] < 6000 ∧
      40 + 8 * (nnfLen (negAnd3 3 4 5) + nnfLen (.or (negAnd3 1 2 5) (.or (negAnd3 0 2 4) (negAnd3 0 1 3)))) + 4 * seqWidth [negAnd3 0 1 2, negAnd3 0 3 4, negAnd3 1 3 5, negAnd3 2 4 5, .and (mem0 0) (mem0 5), .and (mem0 1) (mem0 4), .and (mem0 2) (mem0 3)] < 6000 ∧
      40 + 8 * (nnfLen (negAnd3 1 2 5) + nnfLen (.or (negAnd3 0 2 4) (negAnd3 0 1 3))) + 4 * seqWidth [negAnd3 0 1 2, negAnd3 0 3 4, negAnd3 1 3 5, negAnd3 2 4 5, .and (mem0 0) (mem0 5), .and (mem0 1) (mem0 4), .and (mem0 2) (mem0 3), negAnd3 3 4 5] < 6000 ∧
      40 + 8 * (nnfLen (negAnd3 0 2 4) + nnfLen (negAnd3 0 1 3)) + 4 * seqWidth [negAnd3 0 1 2, negAnd3 0 3 4, negAnd3 1 3 5, negAnd3 2 4 5, .and (mem0 0) (mem0 5), .and (mem0 1) (mem0 4), .and (mem0 2) (mem0 3), negAnd3 3 4 5, negAnd3 1 2 5] < 6000 := by decide
    have stepLt {x rest : NNFForm} {pre : List NNFForm} {B : Nat}
        {hx : noShadowingNNF [] [] x = true} {hr : noShadowingNNF [] [] rest = true}
        {hp : noShadowSeq pre} {q : CertRW (rest :: (pre ++ [x]))}
        (hq : rwLen q.1 < B) (hc : 40 + 8 * (nnfLen x + nnfLen rest) + 4 * seqWidth pre < 6000) :
        rwLen (foldStep hx hr hp q).1 < B + 6000 :=
      Nat.lt_of_le_of_lt (foldStep_rwLen_le hx hr hp q) (by omega)
    have h110 : rwLen certOverlapBody.1 < 50000 + 6000 + 6000 + 6000 + 6000 + 6000 + 6000 + 6000 + 6000 + 6000 + 6000 := by
      unfold certOverlapBody; dsimp only
      refine stepLt (stepLt (stepLt (stepLt (stepLt (stepLt (stepLt (stepLt
        (stepLt (stepLt (by simp only [certWk, rwLen]; exact hSeq)
          cAll.2.2.2.2.2.2.2.2.2) cAll.2.2.2.2.2.2.2.2.1) cAll.2.2.2.2.2.2.2.1)
          cAll.2.2.2.2.2.2.1) cAll.2.2.2.2.2.1) cAll.2.2.2.2.1) cAll.2.2.2.1)
          cAll.2.2.1) cAll.2.1) cAll.1
    exact Nat.lt_trans h110 (by decide)
  unfold certOverlapGraphTrichotomy
  refine Nat.lt_of_le_of_lt (mAllSet0_rwLen _ _ _ _) ?_
  rw [certCast_rwLen]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt hBody) _) (by decide)

/-! ### Theorem 3: Direct Triangle + 4th-Colour Attachment Disjoint-Edge Forcing -/

def trianglePlusFourthBody : NNFForm :=
  .or (nmem0 0)
    (.or (nmem0 1)
      (.or (nmem0 3)
        (.or (negAnd3 2 4 5)
          (.or (.and (mem0 0) (mem0 5))
            (.or (.and (mem0 1) (mem0 4)) (.and (mem0 2) (mem0 3)))))))

def trianglePlusFourthForm : NNFForm := .allSet 0 trianglePlusFourthBody

theorem trianglePlusFourthForm_noShadowing :
    noShadowingNNF [] [] trianglePlusFourthForm = true := rfl

private def triSeq : List NNFForm :=
  [nmem0 0, nmem0 1, nmem0 3, negAnd3 2 4 5,
   .and (mem0 0) (mem0 5), .and (mem0 1) (mem0 4), .and (mem0 2) (mem0 3)]

private theorem noShadowSeq_triSeq : noShadowSeq triSeq := fun f hf => by
  simp only [triSeq, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def certTriSeq : CertRW triSeq :=
  let hS := noShadowSeq_triSeq
  let s2 := nmem0 2 :: triSeq; have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hS
  let p2 : CertRW s2 :=
    mAbsorbHead hs2 (by simp [s2, triSeq])
      (certAndIntro rfl rfl hs2 (closeMem 2 hs2 List.mem_cons_self) (closeMem 3 hs2 (by simp [s2, triSeq])))
  let s4 := nmem0 4 :: triSeq; have hs4 : noShadowSeq s4 := noShadowSeq_cons_of rfl hS
  let p4 : CertRW s4 :=
    mAbsorbHead hs4 (by simp [s4, triSeq])
      (certAndIntro rfl rfl hs4 (closeMem 1 hs4 (by simp [s4, triSeq])) (closeMem 4 hs4 List.mem_cons_self))
  let s5 := nmem0 5 :: triSeq; have hs5 : noShadowSeq s5 := noShadowSeq_cons_of rfl hS
  let p5 : CertRW s5 :=
    mAbsorbHead hs5 (by simp [s5, triSeq])
      (certAndIntro rfl rfl hs5 (closeMem 0 hs5 (by simp [s5, triSeq])) (closeMem 5 hs5 List.mem_cons_self))
  let p45 := certAndIntro rfl rfl hS p4 p5
  let p245 := certAndIntro rfl rfl hS p2 p45
  mAbsorbHead hS (by simp [triSeq]) p245

/-- **Theorem 3 (`certTrianglePlusFourthDisjointEdges`):** Closed cut-free `CertRW` for
    Angular's direct triangle + 4th-colour attachment forcing. -/
def certTrianglePlusFourthDisjointEdges : CertRW [trianglePlusFourthForm] :=
  mAllSet0 trianglePlusFourthBody rfl rfl
    (certCast rfl (foldOr7 rfl rfl rfl rfl rfl rfl rfl certTriSeq))

private theorem sw_triSeq : seqWidth triSeq ≤ 300 := by decide
private theorem sw_triSeq2 : seqWidth (nmem0 2 :: triSeq) ≤ 330 :=
  Nat.le_trans (seqWidth_cons_bound (nmem0 2) triSeq) (Nat.le_trans (Nat.add_le_add_left sw_triSeq _) (by decide))
private theorem sw_triSeq4 : seqWidth (nmem0 4 :: triSeq) ≤ 330 :=
  Nat.le_trans (seqWidth_cons_bound (nmem0 4) triSeq) (Nat.le_trans (Nat.add_le_add_left sw_triSeq _) (by decide))
private theorem sw_triSeq5 : seqWidth (nmem0 5 :: triSeq) ≤ 330 :=
  Nat.le_trans (seqWidth_cons_bound (nmem0 5) triSeq) (Nat.le_trans (Nat.add_le_add_left sw_triSeq _) (by decide))

theorem certTrianglePlusFourthDisjointEdges_rwLen_lt :
    rwLen certTrianglePlusFourthDisjointEdges.1 < 35000 := by
  have hTri : rwLen certTriSeq.1 ≤ 10000 := by
    unfold certTriSeq; dsimp only; rw [mAbsorbHead_rwLen]
    refine certAndIntro_le (Ba := 2000) (Bb := 5500) ?_ ?_ sw_triSeq (by decide)
    · rw [mAbsorbHead_rwLen]
      exact certAndIntro_le (Ba := 120) (Bb := 120)
        (closeMem_rwLen_le 2 (by decide) _ _) (closeMem_rwLen_le 3 (by decide) _ _) sw_triSeq2 (by decide)
    · refine certAndIntro_le (Ba := 2000) (Bb := 2000) ?_ ?_ sw_triSeq (by decide)
      · rw [mAbsorbHead_rwLen]
        exact certAndIntro_le (Ba := 120) (Bb := 120)
          (closeMem_rwLen_le 1 (by decide) _ _) (closeMem_rwLen_le 4 (by decide) _ _) sw_triSeq4 (by decide)
      · rw [mAbsorbHead_rwLen]
        exact certAndIntro_le (Ba := 120) (Bb := 120)
          (closeMem_rwLen_le 0 (by decide) _ _) (closeMem_rwLen_le 5 (by decide) _ _) sw_triSeq5 (by decide)
  have hBody : rwLen (foldOr7 rfl rfl rfl rfl rfl rfl rfl certTriSeq).1 ≤ 10000 + 800 + 72 * 300 :=
    Nat.le_trans (foldOr7_rwLen_le _ _ _ _ _ _ _ _ (M := 300) (by decide)) (Nat.add_le_add_right (Nat.add_le_add_right hTri _) _)
  unfold certTrianglePlusFourthDisjointEdges
  refine Nat.lt_of_le_of_lt (mAllSet0_rwLen _ _ _ _) ?_
  rw [certCast_rwLen]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hBody _) (by decide)

/-! ## Part 2: Tight Algebraic `rwLen`-Tracked PA Semiring & Bit-Fuel Binary Engine in `ringCtx` -/

private theorem termLen_binTerm_le (n : Nat) (hn : n ≤ 70000) : termLen (binTerm n) ≤ 105 := by
  have auxBit : ∀ fuel b m, m < fuel → m < 2 ^ b → termLen (binTermAux fuel m) ≤ 6 * b + 2 := by
    intro fuel
    induction fuel with
    | zero => intro _ _ h _; omega
    | succ f ih =>
      intro b m hm hb
      match m with
      | 0 => simp [binTermAux, termLen]
      | 1 => simp [binTermAux, termLen]
      | k + 2 =>
        cases b with
        | zero => omega
        | succ b' =>
          have hdiv : (k + 2) / 2 < 2 ^ b' := by
            have : 2 ^ (b' + 1) = 2 * 2 ^ b' := by rw [Nat.pow_succ, Nat.mul_comm]
            omega
          have hrec := ih b' ((k + 2) / 2) (by omega) hdiv
          simp only [binTermAux]; split <;> simp only [termLen] <;> omega
  have h := auxBit (n + 1) 17 n (Nat.lt_succ_self n) (by omega)
  unfold binTerm; omega

private theorem seqWidth_ringCtx_le : seqWidth ringCtx ≤ 4600 := by decide
private theorem seqWidth_ringCtx_4800 : seqWidth ringCtx ≤ 4800 := Nat.le_trans seqWidth_ringCtx_le (by decide)

private theorem rRefl_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (t : Term) :
    rwLen (rRefl hside t).1 ≤ 20 + 6 * termLen t := by
  unfold rRefl; rw [rLift_rwLen_le, certEqRefl_rwLen]; omega

private theorem rSymm_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {s t : Term}
    (p : CertRW (.eq s t :: side)) :
    rwLen (rSymm hside p).1 ≤ rwLen p.1 + 120 + 24 * (termLen s + termLen t) + 2 * seqWidth side := by
  unfold rSymm; dsimp only
  have hCut : "Cut".length = 3 := rfl
  simp only [certCut, certWk, rwLen, groupWidth, List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  have hSym := certEqSymm_rwLen_le s t
  have h1 := seqWidth_cons_bound (.eq t s) side
  simp only [nnfLen] at h1 ⊢; omega

private theorem rTrans_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {a b c : Term}
    (p1 : CertRW (.eq a b :: side)) (p2 : CertRW (.eq b c :: side)) :
    rwLen (rTrans hside p1 p2).1 ≤
      rwLen p1.1 + rwLen p2.1 + 160 + 36 * (termLen a + termLen b + termLen c) + 4 * seqWidth side := by
  unfold rTrans; dsimp only
  have hCut : "Cut".length = 3 := rfl
  simp only [certCut, certWk, rwLen, groupWidth, List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  have hTr := certEqTrans_rwLen_le a b c
  have h1 := seqWidth_cons_bound (.eq a c) side
  have h2 := seqWidth_cons_bound (.neq b c) (.eq a c :: side)
  simp only [dualNNF, nnfLen] at h1 h2 ⊢; omega

private theorem rSuccCong_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    (p : CertRW (.eq a b :: side)) :
    rwLen (rSuccCong hside p).1 ≤ rwLen p.1 + 120 + 24 * (termLen a + termLen b) + 2 * seqWidth side := by
  unfold rSuccCong; dsimp only
  have hCut : "Cut".length = 3 := rfl
  simp only [certCut, certWk, rwLen, groupWidth, List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  have hC := certSuccCong_rwLen_le a b
  have h1 := seqWidth_cons_bound (.eq (.succ a) (.succ b)) side
  simp only [nnfLen, termLen] at h1 ⊢; omega

private theorem rAddCongL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {a b : Term} (c : Term)
    (p : CertRW (.eq a b :: side)) :
    rwLen (rAddCongL hside c p).1 ≤ rwLen p.1 + 130 + 26 * (termLen a + termLen b + termLen c) + 2 * seqWidth side := by
  unfold rAddCongL; dsimp only
  have hCut : "Cut".length = 3 := rfl
  simp only [certCut, certWk, rwLen, groupWidth, List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  have hC := certAddCongLeft_rwLen_le a b c
  have h1 := seqWidth_cons_bound (.eq (.add a c) (.add b c)) side
  simp only [nnfLen, termLen] at h1 ⊢; omega

private theorem rAddCongR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (a : Term) {b c : Term}
    (p : CertRW (.eq b c :: side)) :
    rwLen (rAddCongR hside a p).1 ≤ rwLen p.1 + 130 + 26 * (termLen a + termLen b + termLen c) + 2 * seqWidth side := by
  unfold rAddCongR; dsimp only
  have hCut : "Cut".length = 3 := rfl
  simp only [certCut, certWk, rwLen, groupWidth, List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  have hC := certAddCongRight_rwLen_le a b c
  have h1 := seqWidth_cons_bound (.eq (.add a b) (.add a c)) side
  simp only [nnfLen, termLen] at h1 ⊢; omega

private theorem rMulCongL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {a b : Term} (c : Term)
    (p : CertRW (.eq a b :: side)) :
    rwLen (rMulCongL hside c p).1 ≤ rwLen p.1 + 130 + 26 * (termLen a + termLen b + termLen c) + 2 * seqWidth side := by
  unfold rMulCongL; dsimp only
  have hCut : "Cut".length = 3 := rfl
  simp only [certCut, certWk, rwLen, groupWidth, List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  have hC := certMulCongLeft_rwLen_le a b c
  have h1 := seqWidth_cons_bound (.eq (.mul a c) (.mul b c)) side
  simp only [nnfLen, termLen] at h1 ⊢; omega

private theorem rMulCongR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (a : Term) {b c : Term}
    (p : CertRW (.eq b c :: side)) :
    rwLen (rMulCongR hside a p).1 ≤ rwLen p.1 + 130 + 26 * (termLen a + termLen b + termLen c) + 2 * seqWidth side := by
  unfold rMulCongR; dsimp only
  have hCut : "Cut".length = 3 := rfl
  simp only [certCut, certWk, rwLen, groupWidth, List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  have hC := certMulCongRight_rwLen_le a b c
  have h1 := seqWidth_cons_bound (.eq (.mul a b) (.mul a c)) side
  simp only [nnfLen, termLen] at h1 ⊢; omega

private theorem rAddZeroR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (t : Term) :
    rwLen (rAddZeroR hside t).1 ≤ 180 + 20 * termLen t := by
  unfold rAddZeroR; rw [rLift_rwLen_le]; exact Nat.le_trans (certAddZero_rwLen_le t) (by omega)

private theorem rAddSuccR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (s t : Term) :
    rwLen (rAddSuccR hside s t).1 ≤ 1200 + 280 * termLen s + 40 * termLen t := by
  unfold rAddSuccR; rw [rLift_rwLen_le]; exact PASemiringLawsRW.certAddSuccS_rwLen_le s t

private theorem rMulSuccR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (s t : Term) :
    rwLen (rMulSuccR hside s t).1 ≤ 1200 + 380 * termLen s + 40 * termLen t := by
  unfold rMulSuccR; rw [rLift_rwLen_le]; exact PASemiringLawsRW.certMulSuccS_rwLen_le s t

/-- Implicit-proof, `W`-abstracted `≤` combinators for `r*` steps (zero `_` placeholders & zero `ringCtx` in `omega`!). -/
private theorem rSymm_le {side : List NNFForm} {hside : noShadowSeq side} {s t : Term}
    {p : CertRW (.eq s t :: side)} {B W C : Nat} (hp : rwLen p.1 ≤ B) (hsw : seqWidth side ≤ W)
    (hC : B + 120 + 24 * (termLen s + termLen t) + 2 * W ≤ C) :
    rwLen (rSymm hside p).1 ≤ C :=
  Nat.le_trans (rSymm_rwLen_le hside p) (by omega)

private theorem rTrans_le {side : List NNFForm} {hside : noShadowSeq side} {a b c : Term}
    {p1 : CertRW (.eq a b :: side)} {p2 : CertRW (.eq b c :: side)} {B1 B2 W C : Nat}
    (h1 : rwLen p1.1 ≤ B1) (h2 : rwLen p2.1 ≤ B2) (hsw : seqWidth side ≤ W)
    (hC : B1 + B2 + 160 + 36 * (termLen a + termLen b + termLen c) + 4 * W ≤ C) :
    rwLen (rTrans hside p1 p2).1 ≤ C :=
  Nat.le_trans (rTrans_rwLen_le hside p1 p2) (by omega)

private theorem rSuccCong_le {side : List NNFForm} {hside : noShadowSeq side} {a b : Term}
    {p : CertRW (.eq a b :: side)} {B W C : Nat} (hp : rwLen p.1 ≤ B) (hsw : seqWidth side ≤ W)
    (hC : B + 120 + 24 * (termLen a + termLen b) + 2 * W ≤ C) :
    rwLen (rSuccCong hside p).1 ≤ C :=
  Nat.le_trans (rSuccCong_rwLen_le hside p) (by omega)

private theorem rAddCongL_le {side : List NNFForm} {hside : noShadowSeq side} {a b c : Term}
    {p : CertRW (.eq a b :: side)} {B W C : Nat} (hp : rwLen p.1 ≤ B) (hsw : seqWidth side ≤ W)
    (hC : B + 130 + 26 * (termLen a + termLen b + termLen c) + 2 * W ≤ C) :
    rwLen (rAddCongL hside c p).1 ≤ C :=
  Nat.le_trans (rAddCongL_rwLen_le hside c p) (by omega)

private theorem rAddCongR_le {side : List NNFForm} {hside : noShadowSeq side} {a b c : Term}
    {p : CertRW (.eq b c :: side)} {B W C : Nat} (hp : rwLen p.1 ≤ B) (hsw : seqWidth side ≤ W)
    (hC : B + 130 + 26 * (termLen a + termLen b + termLen c) + 2 * W ≤ C) :
    rwLen (rAddCongR hside a p).1 ≤ C :=
  Nat.le_trans (rAddCongR_rwLen_le hside a p) (by omega)

private theorem rMulCongL_le {side : List NNFForm} {hside : noShadowSeq side} {a b c : Term}
    {p : CertRW (.eq a b :: side)} {B W C : Nat} (hp : rwLen p.1 ≤ B) (hsw : seqWidth side ≤ W)
    (hC : B + 130 + 26 * (termLen a + termLen b + termLen c) + 2 * W ≤ C) :
    rwLen (rMulCongL hside c p).1 ≤ C :=
  Nat.le_trans (rMulCongL_rwLen_le hside c p) (by omega)

private theorem rMulCongR_le {side : List NNFForm} {hside : noShadowSeq side} {a b c : Term}
    {p : CertRW (.eq b c :: side)} {B W C : Nat} (hp : rwLen p.1 ≤ B) (hsw : seqWidth side ≤ W)
    (hC : B + 130 + 26 * (termLen a + termLen b + termLen c) + 2 * W ≤ C) :
    rwLen (rMulCongR hside a p).1 ≤ C :=
  Nat.le_trans (rMulCongR_rwLen_le hside a p) (by omega)

private theorem rInst1Eq_rwLen_le {side : List NNFForm} (hside : noShadowSeq side)
    (l r s : Term) (hmem : dualNNF (.all 20 (.eq l r)) ∈ side) :
    rwLen (rInst1Eq hside l r s hmem).1 ≤
      260 + 8 * (termLen l + termLen r + termLen s +
        termLen (substTerm 20 s l) + termLen (substTerm 20 s r)) + 2 * seqWidth side := by
  unfold rInst1Eq mkExNum; dsimp only
  simp only [certWk, rwLen, groupWidth, List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  have hstr : "Exists".length = 6 := rfl
  have h1 := seqWidth_cons_bound (.eq (substTerm 20 s l) (substTerm 20 s r)) side
  have h2 := seqWidth_cons_bound (.ex 20 (.neq l r)) (.eq (substTerm 20 s l) (substTerm 20 s r) :: side)
  refine Nat.le_trans (Nat.add_le_add_left (certLitTaut_rwLen_le _ rfl) _) ?_
  simp only [nnfLen] at h1 h2 ⊢; omega

private theorem rInst2Eq_rwLen_le {side : List NNFForm} (hside : noShadowSeq side)
    (l r s t : Term) (hs : maxVarTerm s < 20)
    (hmem : dualNNF (.all 20 (.all 21 (.eq l r))) ∈ side) :
    rwLen (rInst2Eq hside l r s t hs hmem).1 ≤
      420 + 12 * (termLen l + termLen r + termLen s + termLen t +
        termLen (substTerm 20 s l) + termLen (substTerm 20 s r) +
        termLen (substTerm 21 t (substTerm 20 s l)) + termLen (substTerm 21 t (substTerm 20 s r))) +
      4 * seqWidth side := by
  unfold rInst2Eq mkExNum; dsimp only
  simp only [certWk, certCast_rwLen, rwLen, groupWidth, List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  have hstr : "Exists".length = 6 := rfl
  have h1 := seqWidth_cons_bound (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r))) side
  have h2 := seqWidth_cons_bound (.ex 20 (.ex 21 (.neq l r))) (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r)) :: side)
  have h3 := seqWidth_cons_bound (.ex 21 (substNNF 20 s (.neq l r))) (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r)) :: side)
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (certLitTaut_rwLen_le _ rfl) _) _) ?_
  simp only [nnfLen, substNNF] at h1 h2 h3 ⊢; omega

private theorem rInst3Eq_rwLen_le {side : List NNFForm} (hside : noShadowSeq side)
    (l r s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20)
    (hmem : dualNNF (.all 20 (.all 21 (.all 22 (.eq l r)))) ∈ side) :
    rwLen (rInst3Eq hside l r s t u hs ht hmem).1 ≤
      600 + 16 * (termLen l + termLen r + termLen s + termLen t + termLen u +
        termLen (substTerm 20 s l) + termLen (substTerm 20 s r) +
        termLen (substTerm 21 t (substTerm 20 s l)) + termLen (substTerm 21 t (substTerm 20 s r)) +
        termLen (substTerm 22 u (substTerm 21 t (substTerm 20 s l))) +
        termLen (substTerm 22 u (substTerm 21 t (substTerm 20 s r)))) +
      6 * seqWidth side := by
  unfold rInst3Eq mkExNum; dsimp only
  simp only [certWk, certCast_rwLen, rwLen, groupWidth, List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  have hstr : "Exists".length = 6 := rfl
  have h1 := seqWidth_cons_bound (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l))) (substTerm 22 u (substTerm 21 t (substTerm 20 s r)))) side
  have h2 := seqWidth_cons_bound (.ex 20 (.ex 21 (.ex 22 (.neq l r)))) (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l))) (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) :: side)
  have h3 := seqWidth_cons_bound (.ex 21 (.ex 22 (substNNF 20 s (.neq l r)))) (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l))) (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) :: side)
  have h4 := seqWidth_cons_bound (.ex 22 (substNNF 21 t (substNNF 20 s (.neq l r)))) (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l))) (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) :: side)
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (certLitTaut_rwLen_le _ rfl) _) _) _) ?_
  simp only [nnfLen, substNNF] at h1 h2 h3 h4 ⊢; omega

private theorem rAddZeroL_rwLen_lt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (ht : termLen t ≤ 200) (hsw : seqWidth side ≤ 4800) :
    rwLen (rAddZeroL hside hr t).1 < 16000 := by
  unfold rAddZeroL; rw [certCast_rwLen]
  refine Nat.lt_of_le_of_lt (rInst1Eq_rwLen_le hside (.add .zero (.var 20)) (.var 20) t _) ?_
  have hs1 : termLen (substTerm 20 t (.add .zero (.var 20))) = 2 + termLen t := by simp [substTerm, termLen]
  have hs2 : termLen (substTerm 20 t (.var 20)) = termLen t := by simp [substTerm]
  have hl : termLen (.add .zero (.var 20)) = 24 := rfl; have hr' : termLen (.var 20) = 22 := rfl; omega

private theorem rMulOneL_rwLen_lt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (ht : termLen t ≤ 200) (hsw : seqWidth side ≤ 4800) :
    rwLen (rMulOneL hside hr t).1 < 16000 := by
  unfold rMulOneL; rw [certCast_rwLen]
  refine Nat.lt_of_le_of_lt (rInst1Eq_rwLen_le hside (.mul (.succ .zero) (.var 20)) (.var 20) t _) ?_
  have hs1 : termLen (substTerm 20 t (.mul (.succ .zero) (.var 20))) = 3 + termLen t := by simp [substTerm, termLen]
  have hs2 : termLen (substTerm 20 t (.var 20)) = termLen t := by simp [substTerm]
  have hl : termLen (.mul (.succ .zero) (.var 20)) = 25 := rfl; have hr' : termLen (.var 20) = 22 := rfl; omega

private theorem rAddComm_rwLen_lt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t : Term) (hs : maxVarTerm s < 20)
    (hls : termLen s ≤ 250) (hlt : termLen t ≤ 250) (hsw : seqWidth side ≤ 4800) :
    rwLen (rAddComm hside hr s t hs).1 < 48000 := by
  unfold rAddComm; rw [certCast_rwLen]
  refine Nat.lt_of_le_of_lt (rInst2Eq_rwLen_le hside (.add (.var 20) (.var 21)) (.add (.var 21) (.var 20)) s t hs _) ?_
  have hsub : substTerm 21 t s = s := substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  simp only [substTerm, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hsub, termLen]; omega

private theorem rMulComm_rwLen_lt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t : Term) (hs : maxVarTerm s < 20)
    (hls : termLen s ≤ 250) (hlt : termLen t ≤ 250) (hsw : seqWidth side ≤ 4800) :
    rwLen (rMulComm hside hr s t hs).1 < 48000 := by
  unfold rMulComm; rw [certCast_rwLen]
  refine Nat.lt_of_le_of_lt (rInst2Eq_rwLen_le hside (.mul (.var 20) (.var 21)) (.mul (.var 21) (.var 20)) s t hs _) ?_
  have hsub : substTerm 21 t s = s := substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  simp only [substTerm, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hsub, termLen]; omega

private theorem rAddSuccL_rwLen_lt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t : Term) (hs : maxVarTerm s < 20)
    (hls : termLen s ≤ 250) (hlt : termLen t ≤ 250) (hsw : seqWidth side ≤ 4800) :
    rwLen (rAddSuccL hside hr s t hs).1 < 48000 := by
  unfold rAddSuccL; rw [certCast_rwLen]
  refine Nat.lt_of_le_of_lt (rInst2Eq_rwLen_le hside (.add (.succ (.var 20)) (.var 21)) (.succ (.add (.var 20) (.var 21))) s t hs _) ?_
  have hsub : substTerm 21 t s = s := substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  simp only [substTerm, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hsub, termLen]; omega

private theorem rMulSuccL_rwLen_lt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t : Term) (hs : maxVarTerm s < 20)
    (hls : termLen s ≤ 250) (hlt : termLen t ≤ 250) (hsw : seqWidth side ≤ 4800) :
    rwLen (rMulSuccL hside hr s t hs).1 < 54000 := by
  unfold rMulSuccL; rw [certCast_rwLen]
  refine Nat.lt_of_le_of_lt (rInst2Eq_rwLen_le hside (.mul (.succ (.var 20)) (.var 21)) (.add (.mul (.var 20) (.var 21)) (.var 21)) s t hs _) ?_
  have hsub : substTerm 21 t s = s := substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  simp only [substTerm, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hsub, termLen]; omega

private theorem rMulOneR_rwLen_lt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (ht : maxVarTerm t < 20) (hlt : termLen t ≤ 200) (hsw : seqWidth side ≤ 4800) :
    rwLen (rMulOneR hside hr t ht).1 < 115000 := by
  unfold rMulOneR
  have hTr := rTrans_rwLen_le hside (rMulComm hside hr t (.succ .zero) ht) (rMulOneL hside hr t)
  have hC := rMulComm_rwLen_lt hside hr t (.succ .zero) ht (by omega) (by decide) hsw
  have h1 := rMulOneL_rwLen_lt hside hr t hlt hsw
  simp only [termLen] at hTr; omega

private theorem rAddAssoc_rwLen_lt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20)
    (hls : termLen s ≤ 200) (hlt : termLen t ≤ 200) (hlu : termLen u ≤ 200) (hsw : seqWidth side ≤ 4800) :
    rwLen (rAddAssoc hside hr s t u hs ht).1 < 95000 := by
  unfold rAddAssoc; rw [certCast_rwLen]
  refine Nat.lt_of_le_of_lt (rInst3Eq_rwLen_le hside (.add (.add (.var 20) (.var 21)) (.var 22)) (.add (.var 20) (.add (.var 21) (.var 22))) s t u hs ht _) ?_
  have hs21 : substTerm 21 t s = s := substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hs22 : substTerm 22 u s = s := substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have ht22 : substTerm 22 u t = t := substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  simp only [substTerm, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hs21, hs22, ht22, termLen]; omega

private theorem rMulAssoc_rwLen_lt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20)
    (hls : termLen s ≤ 200) (hlt : termLen t ≤ 200) (hlu : termLen u ≤ 200) (hsw : seqWidth side ≤ 4800) :
    rwLen (rMulAssoc hside hr s t u hs ht).1 < 95000 := by
  unfold rMulAssoc; rw [certCast_rwLen]
  refine Nat.lt_of_le_of_lt (rInst3Eq_rwLen_le hside (.mul (.mul (.var 20) (.var 21)) (.var 22)) (.mul (.var 20) (.mul (.var 21) (.var 22))) s t u hs ht _) ?_
  have hs21 : substTerm 21 t s = s := substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hs22 : substTerm 22 u s = s := substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have ht22 : substTerm 22 u t = t := substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  simp only [substTerm, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hs21, hs22, ht22, termLen]; omega

private theorem rMulLDist_rwLen_lt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20)
    (hls : termLen s ≤ 200) (hlt : termLen t ≤ 200) (hlu : termLen u ≤ 200) (hsw : seqWidth side ≤ 4800) :
    rwLen (rMulLDist hside hr s t u hs ht).1 < 110000 := by
  unfold rMulLDist; rw [certCast_rwLen]
  refine Nat.lt_of_le_of_lt (rInst3Eq_rwLen_le hside (.mul (.var 20) (.add (.var 21) (.var 22))) (.add (.mul (.var 20) (.var 21)) (.mul (.var 20) (.var 22))) s t u hs ht _) ?_
  have hs21 : substTerm 21 t s = s := substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hs22 : substTerm 22 u s = s := substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have ht22 : substTerm 22 u t = t := substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  simp only [substTerm, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hs21, hs22, ht22, termLen]; omega

private theorem rMulRDist_rwLen_lt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) (hu : maxVarTerm u < 20)
    (hls : termLen s ≤ 100) (hlt : termLen t ≤ 100) (hlu : termLen u ≤ 100) (hsw : seqWidth side ≤ 4800) :
    rwLen (rMulRDist hside hr s t u hs ht hu).1 < 540000 := by
  have hLe : rwLen (rMulRDist hside hr s t u hs ht hu).1 ≤ 535000 := by
    unfold rMulRDist rAddCong
    refine rTrans_le (B1 := 48000) (B2 := 420000) ?_ ?_ hsw (by simp only [termLen]; omega)
    · exact Nat.le_of_lt (rMulComm_rwLen_lt hside hr (.add s t) u (by simp [maxVarTerm]; omega)
        (by simp only [termLen]; omega) (by omega) hsw)
    · refine rTrans_le (B1 := 110000) (B2 := 240000) ?_ ?_ hsw (by simp only [termLen]; omega)
      · exact Nat.le_of_lt (rMulLDist_rwLen_lt hside hr u s t hu hs (by omega) (by omega) (by omega) hsw)
      · refine rTrans_le (B1 := 80000) (B2 := 80000) ?_ ?_ hsw (by simp only [termLen]; omega)
        · exact rAddCongL_le (Nat.le_of_lt (rMulComm_rwLen_lt hside hr u s hu (by omega) (by omega) hsw)) hsw (by simp only [termLen]; omega)
        · exact rAddCongR_le (Nat.le_of_lt (rMulComm_rwLen_lt hside hr u t hu (by omega) (by omega) hsw)) hsw (by simp only [termLen]; omega)
  omega

private theorem rAddCancelL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a b c : Term} (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hla : termLen a ≤ 150) (hlb : termLen b ≤ 150) (hlc : termLen c ≤ 150) (hsw : seqWidth side ≤ 4800)
    (p : CertRW (.eq (.add c a) (.add c b) :: side)) :
    rwLen (rAddCancelL hside hr ha hb p).1 ≤ rwLen p.1 + 75000 := by
  unfold rAddCancelL mkExNum; dsimp only
  simp only [certWk, certCast_rwLen, rwLen, groupWidth, List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil]
  have hstr : "Exists".length = 6 := rfl
  have ha21 : substTerm 21 b a = a := substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)
  have hsRes : seqWidth (.eq a b :: side) ≤ 5110 := by
    have := seqWidth_cons_bound (.eq a b) side; simp only [nnfLen] at this; omega
  have hsw1 := seqWidth_cons_bound (.ex 20 (.ex 21 (.ex 22 (.and (.eq (.add (.var 22) (.var 20)) (.add (.var 22) (.var 21))) (.neq (.var 20) (.var 21)))))) (.eq a b :: side)
  have hsw2 := seqWidth_cons_bound (.ex 21 (.ex 22 (substNNF 20 a (.and (.eq (.add (.var 22) (.var 20)) (.add (.var 22) (.var 21))) (.neq (.var 20) (.var 21)))))) (.eq a b :: side)
  have hsw3 := seqWidth_cons_bound (.ex 22 (substNNF 21 b (substNNF 20 a (.and (.eq (.add (.var 22) (.var 20)) (.add (.var 22) (.var 21))) (.neq (.var 20) (.var 21)))))) (.eq a b :: side)
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (certAndIntro_le (Ba := rwLen p.1) (Bb := 2600) (C := rwLen p.1 + 17000) ?_ ?_ hsRes ?_) _) _) _) ?_
  · simp only [rwLen]; exact Nat.le_refl _
  · simp only [rwLen]; have hT := certLitTaut_rwLen_le (.eq a b) rfl; simp only [nnfLen] at hT; omega
  · simp only [nnfLen, termLen]; omega
  · simp only [substNNF, substTerm, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, ha21, nnfLen, termLen] at hsw1 hsw2 hsw3 ⊢; omega

private theorem rAddCancelL_le {side : List NNFForm} {hside : noShadowSeq side} {hr : HasRing side}
    {a b c : Term} {ha : maxVarTerm a < 20} {hb : maxVarTerm b < 20}
    (hla : termLen a ≤ 150) (hlb : termLen b ≤ 150) (hlc : termLen c ≤ 150) (hsw : seqWidth side ≤ 4800)
    {p : CertRW (.eq (.add c a) (.add c b) :: side)} {B C : Nat} (hp : rwLen p.1 ≤ B) (hC : B + 75000 ≤ C) :
    rwLen (rAddCancelL hside hr ha hb p).1 ≤ C :=
  Nat.le_trans (rAddCancelL_rwLen_le hside hr ha hb hla hlb hlc hsw p) (by omega)

private theorem rMulLeftComm_rwLen_lt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hla : termLen a ≤ 100) (hlb : termLen b ≤ 100) (hlc : termLen c ≤ 100) (hsw : seqWidth side ≤ 4800) :
    rwLen (rMulLeftComm hside hr a b c ha hb).1 < 440000 := by
  have hLe : rwLen (rMulLeftComm hside hr a b c ha hb).1 ≤ 430000 := by
    unfold rMulLeftComm
    refine rTrans_le (B1 := 130000) (B2 := 240000) ?_ ?_ hsw (by simp only [termLen]; omega)
    · exact rSymm_le (Nat.le_of_lt (rMulAssoc_rwLen_lt hside hr a b c ha hb (by omega) (by omega) (by omega) hsw)) hsw (by simp only [termLen]; omega)
    · refine rTrans_le (B1 := 72000) (B2 := 95000) ?_ ?_ hsw (by simp only [termLen]; omega)
      · exact rMulCongL_le (Nat.le_of_lt (rMulComm_rwLen_lt hside hr a b ha (by omega) (by omega) hsw)) hsw (by simp only [termLen]; omega)
      · exact Nat.le_of_lt (rMulAssoc_rwLen_lt hside hr b a c hb ha (by omega) (by omega) (by omega) hsw)
  omega

/-! ### Bit-Fuel (`fuel = 17`) Carry-Tracked Binary Engine (`mBinSucc`, `mBinAdd`, `mBinLt`, `mBinMulPow2`) -/

private def mBinSuccStep {side : List NNFForm} (hside : noShadowSeq side)
    (n : Nat) (pRec : CertRW (.eq (.succ (binTerm ((n + 2) / 2))) (binTerm ((n + 2) / 2 + 1)) :: side)) :
    CertRW (.eq (.succ (binTerm (n + 2))) (binTerm (n + 3)) :: side) :=
  if hev : (n + 2) % 2 = 0 then
    have hne : ((n + 3) % 2 == 0) = false := beq_false_of_ne (by omega)
    have hdiv : (n + 3) / 2 = (n + 2) / 2 := by omega
    certCast (by
      congr 1; rw [binTerm_step n, binTerm_step (n + 1)]
      simp only [hev, beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true, hdiv])
      (rRefl hside (.succ (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2)))))
  else
    have hne : ((n + 2) % 2 == 0) = false := beq_false_of_ne hev
    have hev' : (n + 3) % 2 = 0 := by omega
    have hdiv' : (n + 3) / 2 = (n + 2) / 2 + 1 := by omega
    let q := (n + 2) / 2; let t2 : Term := .succ (.succ .zero)
    let p1 : CertRW (.eq (.mul t2 (.succ (binTerm q))) (.succ (.succ (.mul t2 (binTerm q)))) :: side) :=
      rTrans hside (rMulSuccR hside t2 (binTerm q))
        (rTrans hside (rAddSuccR hside (.mul t2 (binTerm q)) (.succ .zero))
          (rSuccCong hside
            (rTrans hside (rAddSuccR hside (.mul t2 (binTerm q)) .zero)
              (rSuccCong hside (rAddZeroR hside (.mul t2 (binTerm q)))))))
    let p2 := rTrans hside (rSymm hside p1) (rMulCongR hside t2 pRec)
    certCast (by
      congr 1
      have hL : binTerm (n + 2) = .succ (.mul t2 (binTerm q)) := by rw [binTerm_step n, hne]; rfl
      have hR : binTerm (n + 3) = .mul t2 (binTerm (q + 1)) := by
        rw [binTerm_step (n + 1), show ((n + 3) % 2 == 0) = true from beq_iff_eq.mpr hev', hdiv']; rfl
      rw [hL, hR]) p2

/-- Bit-fuel successor cost (`fuel ≤ 17`, evaluates in microseconds in kernel!). -/
private def succCost : Nat → Nat → Nat
  | 0, _ => 8000
  | _ + 1, 0 => 8000
  | _ + 1, 1 => 135000
  | f + 1, n + 2 => if (n + 2) % 2 = 0 then 8000 else 295000 + succCost f ((n + 2) / 2)

private def mBinSuccAux {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    (fuel n : Nat) → n < 2 ^ fuel → CertRW (.eq (.succ (binTerm n)) (binTerm (n + 1)) :: side)
  | 0, 0, _ => rRefl hside (.succ .zero)
  | 0, _ + 1, hfuel => False.elim (by simp at hfuel)
  | _ + 1, 0, _ => rRefl hside (.succ .zero)
  | _ + 1, 1, _ => certCast rfl (rSymm hside (rMulOneR hside hr (.succ (.succ .zero)) (by decide)))
  | fuel + 1, n + 2, hfuel =>
    have hdiv : (n + 2) / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    mBinSuccStep hside n (mBinSuccAux hside hr fuel ((n + 2) / 2) hdiv)

private theorem mBinSuccAux_rwLen_cost {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (hsw : seqWidth side ≤ 4800) :
    ∀ fuel n (hf : n < 2 ^ fuel), n ≤ 69995 → rwLen (mBinSuccAux hside hr fuel n hf).1 ≤ succCost fuel n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hf _
    match n with
    | 0 =>
      simp only [mBinSuccAux, succCost]
      exact Nat.le_trans (rRefl_rwLen_le hside (.succ .zero)) (by simp [termLen])
    | _ + 1 => simp at hf
  | succ f ih =>
    intro n hf hn
    match n with
    | 0 =>
      simp only [mBinSuccAux, succCost]
      exact Nat.le_trans (rRefl_rwLen_le hside (.succ .zero)) (by simp [termLen])
    | 1 =>
      simp only [mBinSuccAux, succCost]; rw [certCast_rwLen]
      exact rSymm_le (B := 115000) (Nat.le_of_lt (rMulOneR_rwLen_lt hside hr (.succ (.succ .zero)) (by decide) (by decide) hsw)) hsw (by decide)
    | k + 2 =>
      simp only [mBinSuccAux, succCost, mBinSuccStep]
      have hq : termLen (binTerm ((k + 2) / 2)) ≤ 105 := termLen_binTerm_le _ (by omega)
      have hq1 : termLen (binTerm ((k + 2) / 2 + 1)) ≤ 105 := termLen_binTerm_le _ (by omega)
      by_cases hev : (k + 2) % 2 = 0
      · simp only [hev, ↓reduceDIte, ↓reduceIte]; rw [certCast_rwLen]
        have hR := rRefl_rwLen_le hside (.succ (.mul (.succ (.succ .zero)) (binTerm ((k + 2) / 2))))
        simp only [termLen] at hR; omega
      · simp only [hev, ↓reduceDIte, ↓reduceIte]; rw [certCast_rwLen]
        have hdiv : (k + 2) / 2 < 2 ^ f := by
          have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have hRec := ih ((k + 2) / 2) hdiv (by omega)
        refine rTrans_le (B1 := 240000) (B2 := succCost f ((k + 2) / 2) + 20000) ?_ ?_ hsw (by simp only [termLen]; omega)
        · refine rSymm_le (B := 220000) ?_ hsw (by simp only [termLen]; omega)
          refine rTrans_le (B1 := 7500) (B2 := 175000) ?_ ?_ hsw (by simp only [termLen]; omega)
          · exact Nat.le_trans (rMulSuccR_rwLen_le hside (.succ (.succ .zero)) (binTerm ((k + 2) / 2))) (by simp only [termLen]; omega)
          · refine rTrans_le (B1 := 33000) (B2 := 105000) ?_ ?_ hsw (by simp only [termLen]; omega)
            · exact Nat.le_trans (rAddSuccR_rwLen_le hside (.mul (.succ (.succ .zero)) (binTerm ((k + 2) / 2))) (.succ .zero)) (by simp only [termLen]; omega)
            · refine rSuccCong_le (B := 87000) ?_ hsw (by simp only [termLen]; omega)
              refine rTrans_le (B1 := 33000) (B2 := 19000) ?_ ?_ hsw (by simp only [termLen]; omega)
              · exact Nat.le_trans (rAddSuccR_rwLen_le hside (.mul (.succ (.succ .zero)) (binTerm ((k + 2) / 2))) .zero) (by simp only [termLen]; omega)
              · exact rSuccCong_le (B := 2600) (Nat.le_trans (rAddZeroR_rwLen_le hside _) (by simp only [termLen]; omega)) hsw (by simp only [termLen]; omega)
        · exact rMulCongR_le hRec hsw (by simp only [termLen]; omega)

private def mBinSucc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (n : Nat) (hn : n < 2 ^ 17) : CertRW (.eq (.succ (binTerm n)) (binTerm (n + 1)) :: side) :=
  mBinSuccAux hside hr 17 n hn

private theorem mBinSucc_rwLen_cost {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (hsw : seqWidth side ≤ 4800) (n : Nat) (hn : n ≤ 69995) :
    rwLen (mBinSucc hside hr n (by omega)).1 ≤ succCost 17 n :=
  mBinSuccAux_rwLen_cost hside hr hsw 17 n (by omega) hn

private def mBinAddStep {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Nat) (hq : (a + 2) / 2 + (b + 2) / 2 < 2 ^ 17)
    (pRec : CertRW (.eq (.add (binTerm ((a + 2) / 2)) (binTerm ((b + 2) / 2)))
                        (binTerm ((a + 2) / 2 + (b + 2) / 2)) :: side)) :
    CertRW (.eq (.add (binTerm (a + 2)) (binTerm (b + 2))) (binTerm ((a + 2) + (b + 2))) :: side) :=
  let qa := (a + 2) / 2; let qb := (b + 2) / 2; let t2 : Term := .succ (.succ .zero)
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
      let p := rTrans hside (rAddSuccR hside (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb))) (rSuccCong hside pEven)
      certCast (by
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
      let p := rTrans hside (rAddSuccL hside hr (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb)) h2qa) (rSuccCong hside pEven)
      certCast (by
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
        (rMulCongR hside t2 (mBinSucc hside hr (qa + qb) hq)))
      certCast (by
        congr 1
        have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm qa)) := by rw [binTerm_step a, han]; rfl
        have hB : binTerm (b + 2) = .succ (.mul t2 (binTerm qb)) := by rw [binTerm_step b, hbn]; rfl
        have hS : binTerm ((a + 2) + (b + 2)) = .mul t2 (binTerm (qa + qb + 1)) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step, ← hk, beq_iff_eq.mpr hab, hdiv]; rfl
        rw [hA, hB, hS]) p

/-- Bit-fuel addition cost (`fuel = 17`!). -/
private def addCost : Nat → Nat → Nat → Nat
  | 0, _, _ => 25000
  | _ + 1, 0, _ => 25000
  | _ + 1, _ + 1, 0 => 25000
  | _ + 1, 1, b + 1 => 160000 + succCost 17 (b + 1)
  | _ + 1, a + 2, 1 => 160000 + succCost 17 (a + 2)
  | f + 1, a + 2, b + 2 =>
    let q := (a + 2) / 2 + (b + 2) / 2
    let step := if (a + 2) % 2 = 0 ∨ (b + 2) % 2 = 0 then 320000 else 820000 + succCost 17 q
    step + addCost f ((a + 2) / 2) ((b + 2) / 2)

private def mBinAddAux {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    (fuel a b : Nat) → a + b < 2 ^ fuel → a + b < 2 ^ 17 →
    CertRW (.eq (.add (binTerm a) (binTerm b)) (binTerm (a + b)) :: side)
  | 0, 0, 0, _, _ => certCast rfl (rAddZeroL hside hr .zero)
  | 0, 0, _ + 1, hfuel, _ => False.elim (by simp at hfuel)
  | 0, _ + 1, _, hfuel, _ => False.elim (by simp at hfuel)
  | _ + 1, 0, b, _, _ => certCast (by rw [Nat.zero_add]; rfl) (rAddZeroL hside hr (binTerm b))
  | _ + 1, a + 1, 0, _, _ => certCast (by rw [Nat.add_zero]; rfl) (rAddZeroR hside (binTerm (a + 1)))
  | _ + 1, 1, b + 1, _, h17 =>
    let p := rTrans hside (rAddSuccL hside hr .zero (binTerm (b + 1)) (by decide))
      (rTrans hside (rSuccCong hside (rAddZeroL hside hr (binTerm (b + 1)))) (mBinSucc hside hr (b + 1) (by omega)))
    certCast (by rw [Nat.add_comm 1 (b + 1)]; rfl) p
  | _ + 1, a + 2, 1, _, h17 =>
    let p := rTrans hside (rAddSuccR hside (binTerm (a + 2)) .zero)
      (rTrans hside (rSuccCong hside (rAddZeroR hside (binTerm (a + 2)))) (mBinSucc hside hr (a + 2) (by omega)))
    certCast rfl p
  | fuel + 1, a + 2, b + 2, hfuel, h17 =>
    have hdiv : (a + 2) / 2 + (b + 2) / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    mBinAddStep hside hr a b (by omega) (mBinAddAux hside hr fuel ((a + 2) / 2) ((b + 2) / 2) hdiv (by omega))

private theorem mBinAddAux_rwLen_cost {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (hsw : seqWidth side ≤ 4800) :
    ∀ fuel a b (hf : a + b < 2 ^ fuel) (h17 : a + b < 2 ^ 17), a + b ≤ 69995 →
      rwLen (mBinAddAux hside hr fuel a b hf h17).1 ≤ addCost fuel a b := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b hf _ _
    match a, b with
    | 0, 0 =>
      simp only [mBinAddAux, addCost]; rw [certCast_rwLen]
      exact Nat.le_of_lt (Nat.lt_trans (rAddZeroL_rwLen_lt hside hr .zero (by decide) hsw) (by decide))
    | 0, _ + 1 => simp at hf
    | _ + 1, _ => simp at hf
  | succ f ih =>
    intro a b hf h17 hsum
    match a, b with
    | 0, b =>
      simp only [mBinAddAux, addCost]; rw [certCast_rwLen]
      exact Nat.le_of_lt (Nat.lt_trans (rAddZeroL_rwLen_lt hside hr (binTerm b) (Nat.le_trans (termLen_binTerm_le b (by omega)) (by decide)) hsw) (by decide))
    | a + 1, 0 =>
      simp only [mBinAddAux, addCost]; rw [certCast_rwLen]
      have h := rAddZeroR_rwLen_le hside (binTerm (a + 1)); have ht := termLen_binTerm_le (a + 1) (by omega); omega
    | 1, b + 1 =>
      simp only [mBinAddAux, addCost]; rw [certCast_rwLen]
      have ht1 := termLen_binTerm_le (b + 1) (by omega); have ht2 := termLen_binTerm_le (b + 1 + 1) (by omega)
      refine rTrans_le (B1 := 48000) (B2 := 72000 + succCost 17 (b + 1)) ?_ ?_ hsw (by simp only [termLen]; omega)
      · exact Nat.le_of_lt (rAddSuccL_rwLen_lt hside hr .zero (binTerm (b + 1)) (by decide) (by decide) (by omega) hsw)
      · refine rTrans_le (B1 := 34000) (B2 := succCost 17 (b + 1)) ?_ (mBinSucc_rwLen_cost hside hr hsw (b + 1) (by omega)) hsw (by simp only [termLen]; omega)
        exact rSuccCong_le (B := 16000) (Nat.le_of_lt (rAddZeroL_rwLen_lt hside hr (binTerm (b + 1)) (by omega) hsw)) hsw (by simp only [termLen]; omega)
    | a + 2, 1 =>
      simp only [mBinAddAux, addCost]; rw [certCast_rwLen]
      have ht1 := termLen_binTerm_le (a + 2) (by omega); have ht2 := termLen_binTerm_le (a + 2 + 1) (by omega)
      refine rTrans_le (B1 := 32000) (B2 := 60000 + succCost 17 (a + 2)) ?_ ?_ hsw (by simp only [termLen]; omega)
      · exact Nat.le_trans (rAddSuccR_rwLen_le hside (binTerm (a + 2)) .zero) (by simp only [termLen]; omega)
      · refine rTrans_le (B1 := 22000) (B2 := succCost 17 (a + 2)) ?_ (mBinSucc_rwLen_cost hside hr hsw (a + 2) (by omega)) hsw (by simp only [termLen]; omega)
        exact rSuccCong_le (B := 2500) (Nat.le_trans (rAddZeroR_rwLen_le hside (binTerm (a + 2))) (by omega)) hsw (by simp only [termLen]; omega)
    | a + 2, b + 2 =>
      have hdiv : (a + 2) / 2 + (b + 2) / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hRec := ih ((a + 2) / 2) ((b + 2) / 2) hdiv (by omega) (by omega)
      have hqa : termLen (binTerm ((a + 2) / 2)) ≤ 105 := termLen_binTerm_le _ (by omega)
      have hqb : termLen (binTerm ((b + 2) / 2)) ≤ 105 := termLen_binTerm_le _ (by omega)
      have hqs : termLen (binTerm ((a + 2) / 2 + (b + 2) / 2)) ≤ 105 := termLen_binTerm_le _ (by omega)
      have hqs1 : termLen (binTerm ((a + 2) / 2 + (b + 2) / 2 + 1)) ≤ 105 := termLen_binTerm_le _ (by omega)
      have hpEven : rwLen (rTrans hside
          (rSymm hside (rMulLDist hside hr (.succ (.succ .zero)) (binTerm ((a + 2) / 2)) (binTerm ((b + 2) / 2)) (by decide)
            (by rw [maxVarTerm_binTerm]; omega)))
          (rMulCongR hside (.succ (.succ .zero)) (mBinAddAux hside hr f ((a + 2) / 2) ((b + 2) / 2) hdiv (by omega)))).1 ≤
          addCost f ((a + 2) / 2) ((b + 2) / 2) + 200000 := by
        refine rTrans_le (B1 := 135000) (B2 := addCost f ((a + 2) / 2) ((b + 2) / 2) + 20000) ?_ ?_ hsw (by simp only [termLen]; omega)
        · exact rSymm_le (B := 110000) (Nat.le_of_lt (rMulLDist_rwLen_lt hside hr (.succ (.succ .zero)) (binTerm ((a + 2) / 2)) (binTerm ((b + 2) / 2))
            (by decide) (by rw [maxVarTerm_binTerm]; omega) (by decide) (by omega) (by omega) hsw)) hsw (by simp only [termLen]; omega)
        · exact rMulCongR_le hRec hsw (by simp only [termLen]; omega)
      simp only [mBinAddAux, addCost, mBinAddStep]
      by_cases ha : (a + 2) % 2 = 0
      · by_cases hb : (b + 2) % 2 = 0
        · simp only [ha, hb, true_or, ↓reduceDIte, ↓reduceIte]; rw [certCast_rwLen]; exact Nat.le_trans hpEven (by omega)
        · simp only [ha, hb, true_or, ↓reduceDIte, ↓reduceIte]; rw [certCast_rwLen]
          refine rTrans_le (B1 := 38000) (B2 := addCost f ((a + 2) / 2) ((b + 2) / 2) + 220000) ?_ ?_ hsw (by simp only [termLen]; omega)
          · exact Nat.le_trans (rAddSuccR_rwLen_le hside _ _) (by simp only [termLen]; omega)
          · exact rSuccCong_le hpEven hsw (by simp only [termLen]; omega)
      · by_cases hb : (b + 2) % 2 = 0
        · simp only [ha, hb, or_true, ↓reduceDIte, ↓reduceIte]; rw [certCast_rwLen]
          refine rTrans_le (B1 := 48000) (B2 := addCost f ((a + 2) / 2) ((b + 2) / 2) + 220000) ?_ ?_ hsw (by simp only [termLen]; omega)
          · exact Nat.le_of_lt (rAddSuccL_rwLen_lt hside hr _ _
              (by simp [maxVarTerm, maxVarTerm_binTerm]) (by simp only [termLen]; omega) (by simp only [termLen]; omega) hsw)
          · exact rSuccCong_le hpEven hsw (by simp only [termLen]; omega)
        · simp only [ha, hb, or_self, ↓reduceDIte, ↓reduceIte]; rw [certCast_rwLen]
          refine rTrans_le (B1 := addCost f ((a + 2) / 2) ((b + 2) / 2) + 430000) (B2 := 310000 + succCost 17 ((a + 2) / 2 + (b + 2) / 2)) ?_ ?_ hsw (by simp only [termLen]; omega)
          · refine rTrans_le (B1 := 39000) (B2 := addCost f ((a + 2) / 2) ((b + 2) / 2) + 340000) ?_ ?_ hsw (by simp only [termLen]; omega)
            · exact Nat.le_trans (rAddSuccR_rwLen_le hside _ _) (by simp only [termLen]; omega)
            · refine rSuccCong_le (B := addCost f ((a + 2) / 2) ((b + 2) / 2) + 320000) ?_ hsw (by simp only [termLen]; omega)
              refine rTrans_le (B1 := 48000) (B2 := addCost f ((a + 2) / 2) ((b + 2) / 2) + 220000) ?_ ?_ hsw (by simp only [termLen]; omega)
              · exact Nat.le_of_lt (rAddSuccL_rwLen_lt hside hr _ _
                  (by simp [maxVarTerm, maxVarTerm_binTerm]) (by simp only [termLen]; omega) (by simp only [termLen]; omega) hsw)
              · exact rSuccCong_le hpEven hsw (by simp only [termLen]; omega)
          · refine rTrans_le (B1 := 240000) (B2 := succCost 17 ((a + 2) / 2 + (b + 2) / 2) + 20000) ?_ ?_ hsw (by simp only [termLen]; omega)
            · refine rSymm_le (B := 220000) ?_ hsw (by simp only [termLen]; omega)
              refine rTrans_le (B1 := 7500) (B2 := 175000) ?_ ?_ hsw (by simp only [termLen]; omega)
              · exact Nat.le_trans (rMulSuccR_rwLen_le hside _ _) (by simp only [termLen]; omega)
              · refine rTrans_le (B1 := 33000) (B2 := 105000) ?_ ?_ hsw (by simp only [termLen]; omega)
                · exact Nat.le_trans (rAddSuccR_rwLen_le hside _ (.succ .zero)) (by simp only [termLen]; omega)
                · refine rSuccCong_le (B := 87000) ?_ hsw (by simp only [termLen]; omega)
                  refine rTrans_le (B1 := 33000) (B2 := 19000) ?_ ?_ hsw (by simp only [termLen]; omega)
                  · exact Nat.le_trans (rAddSuccR_rwLen_le hside _ .zero) (by simp only [termLen]; omega)
                  · exact rSuccCong_le (B := 2600) (Nat.le_trans (rAddZeroR_rwLen_le hside _) (by simp only [termLen]; omega)) hsw (by simp only [termLen]; omega)
            · exact rMulCongR_le (mBinSucc_rwLen_cost hside hr hsw _ (by omega)) hsw (by simp only [termLen]; omega)

private def mBinAdd {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Nat) (hab : a + b < 2 ^ 17) : CertRW (.eq (.add (binTerm a) (binTerm b)) (binTerm (a + b)) :: side) :=
  mBinAddAux hside hr 17 a b hab hab

private theorem mBinAdd_rwLen_cost {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (hsw : seqWidth side ≤ 4800) (a b : Nat) (hsum : a + b ≤ 69995) :
    rwLen (mBinAdd hside hr a b (by omega)).1 ≤ addCost 17 a b :=
  mBinAddAux_rwLen_cost hside hr hsw 17 a b (by omega) (by omega) hsum

private def mBinLt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Nat) (h : a < b) (hb : b < 2 ^ 17) : CertRW (ltFormW 15 (binTerm a) (binTerm b) :: side) :=
  let d := b - a - 1
  have hab : a + (d + 1) = b := by omega
  let pEq : CertRW (.eq (.add (binTerm a) (.succ (binTerm d))) (binTerm b) :: side) :=
    certCast (by rw [hab])
      (rTrans hside (rAddCongR hside (binTerm a) (mBinSucc hside hr d (by omega)))
        (mBinAdd hside hr a (d + 1) (by omega)))
  let pSub : CertRW (substNNF 15 (binTerm d) (.eq (.add (binTerm a) (.succ (.var 15))) (binTerm b)) :: side) :=
    certCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm a) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm b) by rw [termVars_binTerm]; simp)]) pEq
  certExNumIntro 15 (.eq (.add (binTerm a) (.succ (.var 15))) (binTerm b)) (binTerm d) rfl rfl hside pSub

private theorem mBinLt_rwLen_cost {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (hsw : seqWidth side ≤ 4800) (a b : Nat) (h : a < b) (hb : b ≤ 69995) :
    rwLen (mBinLt hside hr a b h (by omega)).1 ≤
      succCost 17 (b - a - 1) + addCost 17 a (b - a) + 85000 := by
  unfold mBinLt; dsimp only
  have hta := termLen_binTerm_le a (by omega); have htd := termLen_binTerm_le (b - a - 1) (by omega)
  have htd1 := termLen_binTerm_le (b - a - 1 + 1) (by omega); have htb := termLen_binTerm_le b (by omega)
  have htab := termLen_binTerm_le (a + (b - a - 1 + 1)) (by omega)
  refine certExNumIntro_le (B := succCost 17 (b - a - 1) + addCost 17 a (b - a) + 70000) ?_ hsw (by simp only [nnfLen, termLen]; omega)
  rw [certCast_rwLen, certCast_rwLen]
  refine rTrans_le (B1 := succCost 17 (b - a - 1) + 20000) (B2 := addCost 17 a (b - a)) ?_ ?_ hsw (by simp only [termLen]; omega)
  · exact rAddCongR_le (mBinSucc_rwLen_cost hside hr hsw (b - a - 1) (by omega)) hsw (by simp only [termLen]; omega)
  · have hA := mBinAdd_rwLen_cost hside hr hsw a (b - a - 1 + 1) (by omega)
    have hd1 : b - a - 1 + 1 = b - a := by omega
    have hEq : addCost 17 a (b - a - 1 + 1) = addCost 17 a (b - a) := congrArg (addCost 17 a) hd1
    omega

private def mBinMulTwo {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (pRec : CertRW (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side)) :
    CertRW (.eq (.mul (binTerm (2 * a)) (binTerm b)) (binTerm ((2 * a) * b)) :: side) :=
  let t2 : Term := .succ (.succ .zero)
  have h2 : maxVarTerm t2 < 20 := by decide
  have ha20 : maxVarTerm (binTerm a) < 20 := by rw [maxVarTerm_binTerm]; omega
  have hA : binTerm (2 * a) = .mul t2 (binTerm a) := by
    have hk : 2 * a = (2 * a - 2) + 2 := by omega
    have hev : (2 * a) % 2 = 0 := by omega
    have hdiv : (2 * a) / 2 = a := by omega
    rw [hk, binTerm_step, ← hk, beq_iff_eq.mpr hev, hdiv]; rfl
  have hP : binTerm ((2 * a) * b) = .mul t2 (binTerm (a * b)) := by
    have hpos : 1 ≤ a * b := Nat.mul_pos ha hb
    have hmul : (2 * a) * b = 2 * (a * b) := Nat.mul_assoc 2 a b
    have hk : (2 * a) * b = ((2 * a) * b - 2) + 2 := by omega
    have hev : ((2 * a) * b) % 2 = 0 := by omega
    have hdiv : ((2 * a) * b) / 2 = a * b := by omega
    rw [hk, binTerm_step, ← hk, beq_iff_eq.mpr hev, hdiv]; rfl
  certCast (by congr 1; rw [hA, hP])
    (rTrans hside (rMulAssoc hside hr t2 (binTerm a) (binTerm b) h2 ha20) (rMulCongR hside t2 pRec))

private theorem mBinMulTwo_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (hsw : seqWidth side ≤ 4800) (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (hprod : 2 * a * b ≤ 70000)
    (pRec : CertRW (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side)) :
    rwLen (mBinMulTwo hside hr a b ha hb pRec).1 ≤ rwLen pRec.1 + 160000 := by
  unfold mBinMulTwo; dsimp only; rw [certCast_rwLen]
  have hab_le : a * b ≤ 70000 := by have : 2 * a * b = 2 * (a * b) := Nat.mul_assoc 2 a b; omega
  have ha_le : a ≤ 70000 := Nat.le_trans (Nat.le_mul_of_pos_right a hb) hab_le
  have hb_le : b ≤ 70000 := Nat.le_trans (Nat.le_mul_of_pos_left b ha) hab_le
  have hta := termLen_binTerm_le a ha_le; have htb := termLen_binTerm_le b hb_le
  have htab := termLen_binTerm_le (a * b) hab_le
  refine rTrans_le (B1 := 95000) (B2 := rwLen pRec.1 + 20000) ?_ ?_ hsw (by simp only [termLen]; omega)
  · exact Nat.le_of_lt (rMulAssoc_rwLen_lt hside hr (.succ (.succ .zero)) (binTerm a) (binTerm b) (by decide)
      (by rw [maxVarTerm_binTerm]; omega) (by decide) (by omega) (by omega) hsw)
  · exact rMulCongR_le (Nat.le_refl _) hsw (by simp only [termLen]; omega)

private def mBinMulPow2 {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    (k b : Nat) → 1 ≤ b → CertRW (.eq (.mul (binTerm (2 ^ k)) (binTerm b)) (binTerm (2 ^ k * b)) :: side)
  | 0, b, _ => certCast (by simp [binTerm, binTermAux]) (rMulOneL hside hr (binTerm b))
  | k + 1, b, hb =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    certCast (by rw [hpow])
      (mBinMulTwo hside hr (2 ^ k) b Nat.one_le_two_pow hb (mBinMulPow2 hside hr k b hb))

private theorem mBinMulPow2_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (hsw : seqWidth side ≤ 4800) :
    ∀ k b (hb : 1 ≤ b), 2 ^ k * b ≤ 70000 →
      rwLen (mBinMulPow2 hside hr k b hb).1 ≤ 20000 + k * 160000 := by
  intro k
  induction k with
  | zero =>
    intro b hb hp; simp only [mBinMulPow2]; rw [certCast_rwLen]
    have hb_le : b ≤ 70000 := by simp at hp; omega
    have h := rMulOneL_rwLen_lt hside hr (binTerm b) (Nat.le_trans (termLen_binTerm_le b hb_le) (by decide)) hsw; omega
  | succ k' ih =>
    intro b hb hp; simp only [mBinMulPow2]; rw [certCast_rwLen]
    have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    have hRec := ih b hb (by rw [hpow, Nat.mul_assoc] at hp; omega)
    have hm : (k' + 1) * 160000 = k' * 160000 + 160000 := Nat.add_mul k' 1 160000
    exact Nat.le_trans (mBinMulTwo_rwLen_le hside hr hsw (2 ^ k') b Nat.one_le_two_pow hb (by rw [← hpow]; exact hp) _) (by omega)

/-! ### Part 2A: Ground Mesoscopic Margin (`659/1024 < 1`) & Dyadic Density `CertRW`s in `ringCtx` -/

/-- **Theorem 4 (`mesoSum659Form`):** `256 + (160 + 243) = 659` (`(1/4 + 5/32 + 243/1024) = 659/1024`). -/
def mesoSum659Form : NNFForm :=
  .eq (.add (binTerm 256) (.add (binTerm 160) (binTerm 243))) (binTerm 659)

def certMesoSum659InRing : CertRW (mesoSum659Form :: ringCtx) :=
  rTrans noShadowSeq_ringCtx
    (rAddCongR noShadowSeq_ringCtx (binTerm 256) (mBinAdd noShadowSeq_ringCtx hasRing_self 160 243 (by decide)))
    (mBinAdd noShadowSeq_ringCtx hasRing_self 256 403 (by decide))

private theorem certMesoSum659InRing_rwLen_lt : rwLen certMesoSum659InRing.1 < 7600000 := by
  have hLe : rwLen certMesoSum659InRing.1 ≤ 7500000 := by
    unfold certMesoSum659InRing
    refine rTrans_le (B1 := 4300000) (B2 := 3100000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
    · exact rAddCongR_le (B := 4250000) (Nat.le_trans (mBinAdd_rwLen_cost noShadowSeq_ringCtx hasRing_self seqWidth_ringCtx_4800 160 243 (by decide)) (by decide))
        seqWidth_ringCtx_4800 (by decide)
    · exact Nat.le_trans (mBinAdd_rwLen_cost noShadowSeq_ringCtx hasRing_self seqWidth_ringCtx_4800 256 403 (by decide)) (by decide)
  omega

/-- **Theorem 5 (`mesoSlack659Lt1024Form`):** `(659 + 365 = 1024) ∧ (659 < 1024)` (explicit slack `365`). -/
def mesoSlack659Lt1024Form : NNFForm :=
  .and (.eq (.add (binTerm 659) (binTerm 365)) (binTerm 1024))
       (ltFormW 15 (binTerm 659) (binTerm 1024))

def certMesoSlack659Lt1024InRing : CertRW (mesoSlack659Lt1024Form :: ringCtx) :=
  let pEq := mBinAdd noShadowSeq_ringCtx hasRing_self 659 365 (by decide)
  let pLtEq : CertRW (.eq (.add (binTerm 659) (.succ (binTerm 364))) (binTerm 1024) :: ringCtx) :=
    rTrans noShadowSeq_ringCtx
      (rAddCongR noShadowSeq_ringCtx (binTerm 659) (mBinSucc noShadowSeq_ringCtx hasRing_self 364 (by decide))) pEq
  let pLtSub : CertRW (substNNF 15 (binTerm 364) (.eq (.add (binTerm 659) (.succ (.var 15))) (binTerm 1024)) :: ringCtx) :=
    certCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 659) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 1024) by rw [termVars_binTerm]; simp)]) pLtEq
  let pLt : CertRW (ltFormW 15 (binTerm 659) (binTerm 1024) :: ringCtx) :=
    certExNumIntro 15 (.eq (.add (binTerm 659) (.succ (.var 15))) (binTerm 1024)) (binTerm 364) rfl rfl noShadowSeq_ringCtx pLtSub
  certAndIntro rfl rfl noShadowSeq_ringCtx pEq pLt

private theorem certMesoSlack659Lt1024InRing_rwLen_lt :
    rwLen certMesoSlack659Lt1024InRing.1 < 15600000 := by
  have hLe : rwLen certMesoSlack659Lt1024InRing.1 ≤ 15500000 := by
    unfold certMesoSlack659Lt1024InRing; dsimp only
    refine certAndIntro_le (Ba := 7600000) (Bb := 7800000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
    · exact Nat.le_trans (mBinAdd_rwLen_cost noShadowSeq_ringCtx hasRing_self seqWidth_ringCtx_4800 659 365 (by decide)) (by decide)
    · refine certExNumIntro_le (B := 7750000) ?_ seqWidth_ringCtx_4800 (by decide)
      rw [certCast_rwLen]
      refine rTrans_le (B1 := 50000) (B2 := 7600000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
      · exact rAddCongR_le (B := 10000) (Nat.le_trans (mBinSucc_rwLen_cost noShadowSeq_ringCtx hasRing_self seqWidth_ringCtx_4800 364 (by decide)) (by decide))
          seqWidth_ringCtx_4800 (by decide)
      · exact Nat.le_trans (mBinAdd_rwLen_cost noShadowSeq_ringCtx hasRing_self seqWidth_ringCtx_4800 659 365 (by decide)) (by decide)
  omega

/-- **Theorem 6 (`dyadicDensitySqForm`):** Exact cleared-denominator `(255/256)^2 = 65025/65536 > 127/128 > 1/2`. -/
def dyadicDensitySqForm : NNFForm :=
  .and (.eq (.mul (binTerm 255) (binTerm 255)) (binTerm 65025))
    (.and (ltFormW 15 (.mul (binTerm 127) (binTerm 512)) (binTerm 65025))
      (.and (ltFormW 15 (binTerm 65025) (binTerm 65536))
            (ltFormW 15 (binTerm 128) (.mul (binTerm 2) (binTerm 127)))))

private def cert255SqInRing :
    CertRW (.eq (.mul (binTerm 255) (binTerm 255)) (binTerm 65025) :: ringCtx) :=
  let t255 := binTerm 255; let t256 := binTerm 256; let t65025 := binTerm 65025; let t65280 := binTerm 65280
  have h255 : maxVarTerm t255 < 20 := by rw [maxVarTerm_binTerm]; omega
  have h255sq : maxVarTerm (.mul t255 t255) < 20 := by simp [maxVarTerm, t255, maxVarTerm_binTerm]
  have h65025 : maxVarTerm t65025 < 20 := by rw [maxVarTerm_binTerm]; omega
  let p256x255 : CertRW (.eq (.mul t256 t255) t65280 :: ringCtx) :=
    certCast rfl (mBinMulPow2 noShadowSeq_ringCtx hasRing_self 8 255 (by decide))
  let pSucc := mBinSucc noShadowSeq_ringCtx hasRing_self 255 (by decide)
  let pLHS : CertRW (.eq (.add t255 (.mul t255 t255)) t65280 :: ringCtx) :=
    rTrans noShadowSeq_ringCtx (rAddComm noShadowSeq_ringCtx hasRing_self t255 (.mul t255 t255) h255)
      (rTrans noShadowSeq_ringCtx (rSymm noShadowSeq_ringCtx (rMulSuccL noShadowSeq_ringCtx hasRing_self t255 t255 h255))
        (rTrans noShadowSeq_ringCtx (rMulCongL noShadowSeq_ringCtx t255 pSucc) p256x255))
  let pRHS : CertRW (.eq (.add t255 t65025) t65280 :: ringCtx) :=
    rTrans noShadowSeq_ringCtx (rAddComm noShadowSeq_ringCtx hasRing_self t255 t65025 h255)
      (mBinAdd noShadowSeq_ringCtx hasRing_self 65025 255 (by decide))
  rAddCancelL noShadowSeq_ringCtx hasRing_self h255sq h65025
    (rTrans noShadowSeq_ringCtx pLHS (rSymm noShadowSeq_ringCtx pRHS))

private theorem cert255SqInRing_rwLen_lt : rwLen cert255SqInRing.1 < 12600000 := by
  have hLe : rwLen cert255SqInRing.1 ≤ 12500000 := by
    unfold cert255SqInRing; dsimp only
    refine rAddCancelL_le (by decide) (by decide) (by decide) seqWidth_ringCtx_4800 (B := 12400000) ?_ (by decide)
    refine rTrans_le (B1 := 4300000) (B2 := 7900000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
    · refine rTrans_le (B1 := 48000) (B2 := 4200000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
      · exact Nat.le_of_lt (rAddComm_rwLen_lt noShadowSeq_ringCtx hasRing_self (binTerm 255) (.mul (binTerm 255) (binTerm 255))
          (by decide) (by decide) (by decide) seqWidth_ringCtx_4800)
      · refine rTrans_le (B1 := 80000) (B2 := 4060000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
        · exact rSymm_le (B := 54000)
            (Nat.le_of_lt (rMulSuccL_rwLen_lt noShadowSeq_ringCtx hasRing_self (binTerm 255) (binTerm 255)
              (by decide) (by decide) (by decide) seqWidth_ringCtx_4800)) seqWidth_ringCtx_4800 (by decide)
        · refine rTrans_le (B1 := 2640000) (B2 := 1350000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
          · exact rMulCongL_le (B := 2600000) (Nat.le_trans (mBinSucc_rwLen_cost noShadowSeq_ringCtx hasRing_self seqWidth_ringCtx_4800 255 (by decide)) (by decide))
              seqWidth_ringCtx_4800 (by decide)
          · rw [certCast_rwLen]
            exact Nat.le_trans (mBinMulPow2_rwLen_le noShadowSeq_ringCtx hasRing_self seqWidth_ringCtx_4800 8 255 (by decide) (by decide)) (by decide)
    · refine rSymm_le (B := 7820000) ?_ seqWidth_ringCtx_4800 (by decide)
      refine rTrans_le (B1 := 48000) (B2 := 7700000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
      · exact Nat.le_of_lt (rAddComm_rwLen_lt noShadowSeq_ringCtx hasRing_self (binTerm 255) (binTerm 65025)
          (by decide) (by decide) (by decide) seqWidth_ringCtx_4800)
      · exact Nat.le_trans (mBinAdd_rwLen_cost noShadowSeq_ringCtx hasRing_self seqWidth_ringCtx_4800 65025 255 (by decide)) (by decide)
  omega

def certDyadicDensitySqInRing : CertRW (dyadicDensitySqForm :: ringCtx) :=
  let p1 := cert255SqInRing
  let p512x127 : CertRW (.eq (.mul (binTerm 127) (binTerm 512)) (binTerm 65024) :: ringCtx) :=
    rTrans noShadowSeq_ringCtx
      (rMulComm noShadowSeq_ringCtx hasRing_self (binTerm 127) (binTerm 512) (by rw [maxVarTerm_binTerm]; omega))
      (certCast rfl (mBinMulPow2 noShadowSeq_ringCtx hasRing_self 9 127 (by decide)))
  let p2Eq : CertRW (.eq (.add (.mul (binTerm 127) (binTerm 512)) (.succ .zero)) (binTerm 65025) :: ringCtx) :=
    rTrans noShadowSeq_ringCtx (rAddCongL noShadowSeq_ringCtx (.succ .zero) p512x127)
      (rTrans noShadowSeq_ringCtx (rAddSuccR noShadowSeq_ringCtx (binTerm 65024) .zero)
        (rTrans noShadowSeq_ringCtx (rSuccCong noShadowSeq_ringCtx (rAddZeroR noShadowSeq_ringCtx (binTerm 65024)))
          (mBinSucc noShadowSeq_ringCtx hasRing_self 65024 (by decide))))
  let p2Sub : CertRW (substNNF 15 .zero (.eq (.add (.mul (binTerm 127) (binTerm 512)) (.succ (.var 15))) (binTerm 65025)) :: ringCtx) :=
    certCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 127) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 512) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 65025) by rw [termVars_binTerm]; simp)]) p2Eq
  let p2 : CertRW (ltFormW 15 (.mul (binTerm 127) (binTerm 512)) (binTerm 65025) :: ringCtx) :=
    certExNumIntro 15 _ .zero rfl rfl noShadowSeq_ringCtx p2Sub
  let p3 := mBinLt noShadowSeq_ringCtx hasRing_self 65025 65536 (by decide) (by decide)
  let p2x127 : CertRW (.eq (.mul (binTerm 2) (binTerm 127)) (binTerm 254) :: ringCtx) :=
    certCast rfl (mBinMulPow2 noShadowSeq_ringCtx hasRing_self 1 127 (by decide))
  let p4Eq : CertRW (.eq (.add (binTerm 128) (.succ (binTerm 125))) (.mul (binTerm 2) (binTerm 127)) :: ringCtx) :=
    rTrans noShadowSeq_ringCtx
      (rTrans noShadowSeq_ringCtx (rAddCongR noShadowSeq_ringCtx (binTerm 128) (mBinSucc noShadowSeq_ringCtx hasRing_self 125 (by decide)))
        (mBinAdd noShadowSeq_ringCtx hasRing_self 128 126 (by decide)))
      (rSymm noShadowSeq_ringCtx p2x127)
  let p4Sub : CertRW (substNNF 15 (binTerm 125) (.eq (.add (binTerm 128) (.succ (.var 15))) (.mul (binTerm 2) (binTerm 127))) :: ringCtx) :=
    certCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 128) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 2) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (binTerm 127) by rw [termVars_binTerm]; simp)]) p4Eq
  let p4 : CertRW (ltFormW 15 (binTerm 128) (.mul (binTerm 2) (binTerm 127)) :: ringCtx) :=
    certExNumIntro 15 _ (binTerm 125) rfl rfl noShadowSeq_ringCtx p4Sub
  certAndIntro rfl (noShadow_and rfl (noShadow_and rfl rfl)) noShadowSeq_ringCtx p1
    (certAndIntro rfl (noShadow_and rfl rfl) noShadowSeq_ringCtx p2
      (certAndIntro rfl rfl noShadowSeq_ringCtx p3 p4))

private theorem certDyadicDensitySqInRing_rwLen_lt : rwLen certDyadicDensitySqInRing.1 < 30500000 := by
  have hLe : rwLen certDyadicDensitySqInRing.1 ≤ 30400000 := by
    unfold certDyadicDensitySqInRing; dsimp only
    refine certAndIntro_le (Ba := 12600000) (Bb := 17700000) (Nat.le_of_lt cert255SqInRing_rwLen_lt) ?_ seqWidth_ringCtx_4800 (by decide)
    refine certAndIntro_le (Ba := 2100000) (Bb := 15500000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
    · refine certExNumIntro_le (B := 2050000) ?_ seqWidth_ringCtx_4800 (by decide)
      rw [certCast_rwLen]
      refine rTrans_le (B1 := 1680000) (B2 := 260000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
      · refine rAddCongL_le (B := 1630000) ?_ seqWidth_ringCtx_4800 (by decide)
        refine rTrans_le (B1 := 48000) (B2 := 1500000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
        · exact Nat.le_of_lt (rMulComm_rwLen_lt noShadowSeq_ringCtx hasRing_self (binTerm 127) (binTerm 512)
            (by decide) (by decide) (by decide) seqWidth_ringCtx_4800)
        · rw [certCast_rwLen]
          exact Nat.le_trans (mBinMulPow2_rwLen_le noShadowSeq_ringCtx hasRing_self seqWidth_ringCtx_4800 9 127 (by decide) (by decide)) (by decide)
      · refine rTrans_le (B1 := 33000) (B2 := 160000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
        · exact Nat.le_trans (rAddSuccR_rwLen_le noShadowSeq_ringCtx (binTerm 65024) .zero) (by decide)
        · refine rTrans_le (B1 := 20000) (B2 := 20000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
          · exact rSuccCong_le (B := 2500)
              (Nat.le_trans (rAddZeroR_rwLen_le noShadowSeq_ringCtx (binTerm 65024)) (by decide)) seqWidth_ringCtx_4800 (by decide)
          · exact Nat.le_trans (mBinSucc_rwLen_cost noShadowSeq_ringCtx hasRing_self seqWidth_ringCtx_4800 65024 (by decide)) (by decide)
    · refine certAndIntro_le (Ba := 11500000) (Bb := 3800000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
      · exact Nat.le_trans (mBinLt_rwLen_cost noShadowSeq_ringCtx hasRing_self seqWidth_ringCtx_4800 65025 65536 (by decide) (by decide)) (by decide)
      · refine certExNumIntro_le (B := 3750000) ?_ seqWidth_ringCtx_4800 (by decide)
        rw [certCast_rwLen]
        refine rTrans_le (B1 := 3300000) (B2 := 250000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
        · refine rTrans_le (B1 := 380000) (B2 := 2800000) ?_ ?_ seqWidth_ringCtx_4800 (by decide)
          · exact rAddCongR_le (B := 350000) (Nat.le_trans (mBinSucc_rwLen_cost noShadowSeq_ringCtx hasRing_self seqWidth_ringCtx_4800 125 (by decide)) (by decide)) seqWidth_ringCtx_4800 (by decide)
          · exact Nat.le_trans (mBinAdd_rwLen_cost noShadowSeq_ringCtx hasRing_self seqWidth_ringCtx_4800 128 126 (by decide)) (by decide)
        · refine rSymm_le (B := 200000) ?_ seqWidth_ringCtx_4800 (by decide)
          rw [certCast_rwLen]
          exact Nat.le_trans (mBinMulPow2_rwLen_le noShadowSeq_ringCtx hasRing_self seqWidth_ringCtx_4800 1 127 (by decide) (by decide)) (by decide)
  omega

/-! ### Part 2B: Universal PA Theorems in `ringCtx` (Grid Strip, Scaled Margin, Unit-Circle Chord) -/

/-- **Theorem 7 (`mesoShiftGridBoundForm`):**
    `∀ D δ eps, 1 ≤ D → 40 * (D * δ) ≤ eps → (32 * D + 8) * δ ≤ eps`. -/
def mesoShiftGridBoundForm : NNFForm :=
  let D := Term.var 0; let δ := Term.var 1; let eps := Term.var 2
  wrapAllVars [0, 1, 2]
    (.or (notLeFormW 3 (binTerm 1) D)
      (.or (notLeFormW 4 (.mul (binTerm 40) (.mul D δ)) eps)
           (leFormW 5 (.mul (.add (.mul (binTerm 32) D) (binTerm 8)) δ) eps)))

def certMesoShiftGridBoundInRing : CertRW (mesoShiftGridBoundForm :: ringCtx) :=
  let D := Term.var 0; let δ := Term.var 1; let eps := Term.var 2; let w := Term.var 3; let v := Term.var 4
  let h1 := NNFForm.neq (.add (binTerm 1) w) D
  let h2 := NNFForm.neq (.add (.mul (binTerm 40) (.mul D δ)) v) eps
  let side2 : List NNFForm := h2 :: h1 :: ringCtx
  have hS2 : noShadowSeq side2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hR2 : HasRing side2 := hasRing_cons (hasRing_cons hasRing_self)
  let pH1 := mLitHyp1 (φ := h2) (s := .add (binTerm 1) w) (t := D) rfl noShadowSeq_ringCtx
  let pH2 := mLitHyp0 (s := .add (.mul (binTerm 40) (.mul D δ)) v) (t := eps) (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let z := Term.add (.mul (.mul (binTerm 8) w) δ) v
  let p8D : CertRW (.eq (.add (binTerm 8) (.mul (binTerm 8) w)) (.mul (binTerm 8) D) :: side2) :=
    rTrans hS2 (rAddCongL hS2 (.mul (binTerm 8) w) (rSymm hS2 (rMulOneR hS2 hR2 (binTerm 8) (by decide))))
      (rTrans hS2 (rSymm hS2 (rMulLDist hS2 hR2 (binTerm 8) (binTerm 1) w (by decide) (by decide)))
        (rMulCongR hS2 (binTerm 8) pH1))
  let p40D : CertRW (.eq (.add (.add (.mul (binTerm 32) D) (binTerm 8)) (.mul (binTerm 8) w)) (.mul (binTerm 40) D) :: side2) :=
    rTrans hS2 (rAddAssoc hS2 hR2 (.mul (binTerm 32) D) (binTerm 8) (.mul (binTerm 8) w) (by decide) (by decide))
      (rTrans hS2 (rAddCongR hS2 (.mul (binTerm 32) D) p8D)
        (rTrans hS2 (rSymm hS2 (rMulRDist hS2 hR2 (binTerm 32) (binTerm 8) D (by decide) (by decide) (by decide)))
          (rMulCongL hS2 D (mBinAdd hS2 hR2 32 8 (by decide)))))
  let p40Dδ : CertRW (.eq (.add (.mul (.add (.mul (binTerm 32) D) (binTerm 8)) δ) (.mul (.mul (binTerm 8) w) δ))
                          (.mul (binTerm 40) (.mul D δ)) :: side2) :=
    rTrans hS2 (rSymm hS2 (rMulRDist hS2 hR2 (.add (.mul (binTerm 32) D) (binTerm 8)) (.mul (binTerm 8) w) δ (by decide) (by decide) (by decide)))
      (rTrans hS2 (rMulCongL hS2 δ p40D) (rMulAssoc hS2 hR2 (binTerm 40) D δ (by decide) (by decide)))
  let pGoalEq : CertRW (.eq (.add (.mul (.add (.mul (binTerm 32) D) (binTerm 8)) δ) z) eps :: side2) :=
    rTrans hS2 (rSymm hS2 (rAddAssoc hS2 hR2 (.mul (.add (.mul (binTerm 32) D) (binTerm 8)) δ) (.mul (.mul (binTerm 8) w) δ) v (by decide) (by decide)))
      (rTrans hS2 (rAddCongL hS2 v p40Dδ) pH2)
  let pSub : CertRW (substNNF 5 z (.eq (.add (.mul (.add (.mul (binTerm 32) D) (binTerm 8)) δ) (.var 5)) eps) :: side2) :=
    certCast (by
      simp only [substNNF, substTerm, D, δ, eps, z, beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
        substTerm_of_not_mem (show 5 ∉ termVars (binTerm 32) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 5 ∉ termVars (binTerm 8) by rw [termVars_binTerm]; simp)]) pGoalEq
  let leT := leFormW 5 (.mul (.add (.mul (binTerm 32) D) (binTerm 8)) δ) eps
  let pLe : CertRW (leT :: h2 :: h1 :: ringCtx) := certExNumIntro 5 _ z rfl rfl hS2 pSub
  let pH2Head : CertRW (h2 :: leT :: h1 :: ringCtx) :=
    mSwapHead rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pLe
  let pAll4 := mAllNum 4 h2 rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
    (fun q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hr
      · simp [leT, D, δ, eps, freeVarsNNF, termVars, termVars_binTerm]
      · simp [h1, D, w, freeVarsNNF, termVars, termVars_binTerm]
      · exact ringCtx_freeVars_nil q hr 4) pH2Head
  let pOr2 := mPackOr rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll4
  let or2 := NNFForm.or (notLeFormW 4 (.mul (binTerm 40) (.mul D δ)) eps) leT
  let pH1Head : CertRW (h1 :: or2 :: ringCtx) :=
    mSwapHead rfl rfl noShadowSeq_ringCtx pOr2
  let pAll3 := mAllNum 3 h1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
    (fun q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hr
      · simp [or2, leT, D, δ, eps, freeVarsNNF, termVars, termVars_binTerm]
      · exact ringCtx_freeVars_nil q hr 3) pH1Head
  let pOr1 := mPackOr rfl rfl noShadowSeq_ringCtx pAll3
  mAllNum 0 _ rfl noShadowSeq_ringCtx (fun q hq => ringCtx_freeVars_nil q hq 0)
    (mAllNum 1 _ rfl noShadowSeq_ringCtx (fun q hq => ringCtx_freeVars_nil q hq 1)
      (mAllNum 2 _ rfl noShadowSeq_ringCtx (fun q hq => ringCtx_freeVars_nil q hq 2) pOr1))

private theorem sw_shift_h1 : seqWidth (NNFForm.neq (.add (binTerm 1) (.var 3)) (.var 0) :: ringCtx) ≤ 4650 :=
  Nat.le_trans (seqWidth_cons_bound _ ringCtx) (Nat.le_trans (Nat.add_le_add_left seqWidth_ringCtx_le _) (by decide))
private theorem sw_shift_s2 : seqWidth (NNFForm.neq (.add (.mul (binTerm 40) (.mul (.var 0) (.var 1))) (.var 4)) (.var 2) :: NNFForm.neq (.add (binTerm 1) (.var 3)) (.var 0) :: ringCtx) ≤ 4750 :=
  Nat.le_trans (seqWidth_cons_bound _ _) (Nat.le_trans (Nat.add_le_add_left sw_shift_h1 _) (by decide))
private theorem sw_shift_s2_4800 : seqWidth (NNFForm.neq (.add (.mul (binTerm 40) (.mul (.var 0) (.var 1))) (.var 4)) (.var 2) :: NNFForm.neq (.add (binTerm 1) (.var 3)) (.var 0) :: ringCtx) ≤ 4800 :=
  Nat.le_trans sw_shift_s2 (by decide)
private theorem sw_shift_le : seqWidth (leFormW 5 (.mul (.add (.mul (binTerm 32) (.var 0)) (binTerm 8)) (.var 1)) (.var 2) :: NNFForm.neq (.add (binTerm 1) (.var 3)) (.var 0) :: ringCtx) ≤ 4800 :=
  Nat.le_trans (seqWidth_cons_bound _ _) (Nat.le_trans (Nat.add_le_add_left sw_shift_h1 _) (by decide))
private theorem sw_shift_or2 : seqWidth (.or (notLeFormW 4 (.mul (binTerm 40) (.mul (.var 0) (.var 1))) (.var 2)) (leFormW 5 (.mul (.add (.mul (binTerm 32) (.var 0)) (binTerm 8)) (.var 1)) (.var 2)) :: ringCtx) ≤ 4900 :=
  Nat.le_trans (seqWidth_cons_bound _ ringCtx) (Nat.le_trans (Nat.add_le_add_left seqWidth_ringCtx_le _) (by decide))

private theorem certMesoShiftGridBoundInRing_rwLen_lt : rwLen certMesoShiftGridBoundInRing.1 < 4600000 := by
  let D := Term.var 0; let δ := Term.var 1; let w := Term.var 3
  have hLe : rwLen certMesoShiftGridBoundInRing.1 ≤ 4550000 := by
    unfold certMesoShiftGridBoundInRing; dsimp only
    refine mAllNum_le (B := 4530000) ?_ seqWidth_ringCtx_le (by decide)
    refine mAllNum_le (B := 4510000) ?_ seqWidth_ringCtx_le (by decide)
    refine mAllNum_le (B := 4490000) ?_ seqWidth_ringCtx_le (by decide)
    refine mPackOr_le (B := 4460000) ?_ seqWidth_ringCtx_le (by decide)
    refine mAllNum_le (B := 4440000) ?_ sw_shift_or2 (by decide)
    rw [mSwapHead_rwLen]
    refine mPackOr_le (B := 4410000) ?_ sw_shift_h1 (by decide)
    refine mAllNum_le (B := 4390000) ?_ sw_shift_le (by decide)
    rw [mSwapHead_rwLen]
    refine certExNumIntro_le (B := 4350000) ?_ sw_shift_s2 (by decide)
    rw [certCast_rwLen]
    refine rTrans_le (B1 := 130000) (B2 := 4180000) ?_ ?_ sw_shift_s2 (by decide)
    · exact rSymm_le (B := 95000) (Nat.le_of_lt (rAddAssoc_rwLen_lt _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) sw_shift_s2_4800)) sw_shift_s2 (by decide)
    · refine rTrans_le (B1 := 4120000) (B2 := 5000) ?_ ?_ sw_shift_s2 (by decide)
      · refine rAddCongL_le (B := 4090000) ?_ sw_shift_s2 (by decide)
        refine rTrans_le (B1 := 570000) (B2 := 3460000) ?_ ?_ sw_shift_s2 (by decide)
        · exact rSymm_le (B := 540000) (Nat.le_of_lt (rMulRDist_rwLen_lt _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sw_shift_s2_4800)) sw_shift_s2 (by decide)
        · refine rTrans_le (B1 := 3320000) (B2 := 95000) ?_ ?_ sw_shift_s2 (by decide)
          · refine rMulCongL_le (B := 3290000) ?_ sw_shift_s2 (by decide)
            refine rTrans_le (B1 := 95000) (B2 := 3150000) ?_ ?_ sw_shift_s2 (by decide)
            · exact Nat.le_of_lt (rAddAssoc_rwLen_lt _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) sw_shift_s2_4800)
            · refine rTrans_le (B1 := 410000) (B2 := 2700000) ?_ ?_ sw_shift_s2 (by decide)
              · refine rAddCongR_le (B := 385000) ?_ sw_shift_s2 (by decide)
                refine rTrans_le (B1 := 160000) (B2 := 185000) ?_ ?_ sw_shift_s2 (by decide)
                · refine rAddCongL_le (B := 140000) ?_ sw_shift_s2 (by decide)
                  exact rSymm_le (B := 115000) (Nat.le_of_lt (rMulOneR_rwLen_lt _ _ (binTerm 8) (by decide) (by decide) sw_shift_s2_4800)) sw_shift_s2 (by decide)
                · refine rTrans_le (B1 := 130000) (B2 := 18000) ?_ ?_ sw_shift_s2 (by decide)
                  · exact rSymm_le (B := 110000) (Nat.le_of_lt (rMulLDist_rwLen_lt _ _ (binTerm 8) (binTerm 1) w (by decide) (by decide) (by decide) (by decide) (by decide) sw_shift_s2_4800)) sw_shift_s2 (by decide)
                  · exact rMulCongR_le (B := 2000) (Nat.le_trans (mLitHyp1_rwLen_le rfl noShadowSeq_ringCtx) (by decide)) sw_shift_s2 (by decide)
              · refine rTrans_le (B1 := 570000) (B2 := 2050000) ?_ ?_ sw_shift_s2 (by decide)
                · exact rSymm_le (B := 540000) (Nat.le_of_lt (rMulRDist_rwLen_lt _ _ (binTerm 32) (binTerm 8) D (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sw_shift_s2_4800)) sw_shift_s2 (by decide)
                · exact rMulCongL_le (B := 2000000) (Nat.le_trans (mBinAdd_rwLen_cost _ _ sw_shift_s2_4800 32 8 (by decide)) (by decide)) sw_shift_s2 (by decide)
          · exact Nat.le_of_lt (rMulAssoc_rwLen_lt _ _ (binTerm 40) D δ (by decide) (by decide) (by decide) (by decide) (by decide) sw_shift_s2_4800)
      · exact Nat.le_trans (mLitHyp0_rwLen_le _) (by decide)
  omega

/-- **Theorem 8 (`mesoMarginScaleForm`):**
    `∀ E tol, 1024 * E ≤ 659 * tol → 1 ≤ tol → 1024 * E < 1024 * tol` (extracting `E < tol`). -/
def mesoMarginScaleForm : NNFForm :=
  let E := Term.var 0; let tol := Term.var 1
  wrapAllVars [0, 1]
    (.or (notLeFormW 2 (.mul (binTerm 1024) E) (.mul (binTerm 659) tol))
      (.or (notLeFormW 3 (binTerm 1) tol)
           (ltFormW 4 (.mul (binTerm 1024) E) (.mul (binTerm 1024) tol))))

def certMesoMarginScaleInRing : CertRW (mesoMarginScaleForm :: ringCtx) :=
  let E := Term.var 0; let tol := Term.var 1; let u := Term.var 2; let v := Term.var 3
  let h1 := NNFForm.neq (.add (.mul (binTerm 1024) E) u) (.mul (binTerm 659) tol)
  let h2 := NNFForm.neq (.add (binTerm 1) v) tol
  let side2 : List NNFForm := h2 :: h1 :: ringCtx
  have hS2 : noShadowSeq side2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hR2 : HasRing side2 := hasRing_cons (hasRing_cons hasRing_self)
  let pH1 := mLitHyp1 (φ := h2) (s := .add (.mul (binTerm 1024) E) u) (t := .mul (binTerm 659) tol) rfl noShadowSeq_ringCtx
  let pH2 := mLitHyp0 (s := .add (binTerm 1) v) (t := tol) (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let z := Term.add u (.add (.mul (binTerm 365) v) (binTerm 364))
  let p365Tol : CertRW (.eq (.succ (.add (.mul (binTerm 365) v) (binTerm 364))) (.mul (binTerm 365) tol) :: side2) :=
    rTrans hS2 (rSymm hS2 (rAddSuccR hS2 (.mul (binTerm 365) v) (binTerm 364)))
      (rTrans hS2 (rAddCongR hS2 (.mul (binTerm 365) v) (mBinSucc hS2 hR2 364 (by decide)))
        (rTrans hS2 (rAddComm hS2 hR2 (.mul (binTerm 365) v) (binTerm 365) (by decide))
          (rTrans hS2 (rAddCongL hS2 (.mul (binTerm 365) v) (rSymm hS2 (rMulOneR hS2 hR2 (binTerm 365) (by decide))))
            (rTrans hS2 (rSymm hS2 (rMulLDist hS2 hR2 (binTerm 365) (binTerm 1) v (by decide) (by decide)))
              (rMulCongR hS2 (binTerm 365) pH2)))))
  let pSz : CertRW (.eq (.succ z) (.add u (.mul (binTerm 365) tol)) :: side2) :=
    rTrans hS2 (rSymm hS2 (rAddSuccR hS2 u (.add (.mul (binTerm 365) v) (binTerm 364)))) (rAddCongR hS2 u p365Tol)
  let pGoalEq : CertRW (.eq (.add (.mul (binTerm 1024) E) (.succ z)) (.mul (binTerm 1024) tol) :: side2) :=
    rTrans hS2 (rAddCongR hS2 (.mul (binTerm 1024) E) pSz)
      (rTrans hS2 (rSymm hS2 (rAddAssoc hS2 hR2 (.mul (binTerm 1024) E) u (.mul (binTerm 365) tol) (by decide) (by decide)))
        (rTrans hS2 (rAddCongL hS2 (.mul (binTerm 365) tol) pH1)
          (rTrans hS2 (rSymm hS2 (rMulRDist hS2 hR2 (binTerm 659) (binTerm 365) tol (by decide) (by decide) (by decide)))
            (rMulCongL hS2 tol (mBinAdd hS2 hR2 659 365 (by decide))))))
  let pSub : CertRW (substNNF 4 z (.eq (.add (.mul (binTerm 1024) E) (.succ (.var 4))) (.mul (binTerm 1024) tol)) :: side2) :=
    certCast (by
      simp only [substNNF, substTerm, E, tol, z, beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
        substTerm_of_not_mem (show 4 ∉ termVars (binTerm 1024) by rw [termVars_binTerm]; simp)]) pGoalEq
  let ltT := ltFormW 4 (.mul (binTerm 1024) E) (.mul (binTerm 1024) tol)
  let pLt : CertRW (ltT :: h2 :: h1 :: ringCtx) := certExNumIntro 4 _ z rfl rfl hS2 pSub
  let pH2Head : CertRW (h2 :: ltT :: h1 :: ringCtx) :=
    mSwapHead rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pLt
  let pAll3 := mAllNum 3 h2 rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
    (fun q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hr
      · simp [ltT, E, tol, freeVarsNNF, termVars, termVars_binTerm]
      · simp [h1, E, tol, u, freeVarsNNF, termVars, termVars_binTerm]
      · exact ringCtx_freeVars_nil q hr 3) pH2Head
  let pOr2 := mPackOr rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll3
  let or2 := NNFForm.or (notLeFormW 3 (binTerm 1) tol) ltT
  let pH1Head : CertRW (h1 :: or2 :: ringCtx) :=
    mSwapHead rfl rfl noShadowSeq_ringCtx pOr2
  let pAll2 := mAllNum 2 h1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
    (fun q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hr
      · simp [or2, ltT, E, tol, freeVarsNNF, termVars, termVars_binTerm]
      · exact ringCtx_freeVars_nil q hr 2) pH1Head
  let pOr1 := mPackOr rfl rfl noShadowSeq_ringCtx pAll2
  mAllNum 0 _ rfl noShadowSeq_ringCtx (fun q hq => ringCtx_freeVars_nil q hq 0)
    (mAllNum 1 _ rfl noShadowSeq_ringCtx (fun q hq => ringCtx_freeVars_nil q hq 1) pOr1)

private theorem sw_margin_h1 : seqWidth (NNFForm.neq (.add (.mul (binTerm 1024) (.var 0)) (.var 2)) (.mul (binTerm 659) (.var 1)) :: ringCtx) ≤ 4780 :=
  Nat.le_trans (seqWidth_cons_bound _ ringCtx) (Nat.le_trans (Nat.add_le_add_left seqWidth_ringCtx_le _) (by decide))
private theorem sw_margin_s2 : seqWidth (NNFForm.neq (.add (binTerm 1) (.var 3)) (.var 1) :: NNFForm.neq (.add (.mul (binTerm 1024) (.var 0)) (.var 2)) (.mul (binTerm 659) (.var 1)) :: ringCtx) ≤ 4800 :=
  Nat.le_trans (seqWidth_cons_bound _ _) (Nat.le_trans (Nat.add_le_add_left sw_margin_h1 _) (by decide))
private theorem sw_margin_lt : seqWidth (ltFormW 4 (.mul (binTerm 1024) (.var 0)) (.mul (binTerm 1024) (.var 1)) :: NNFForm.neq (.add (.mul (binTerm 1024) (.var 0)) (.var 2)) (.mul (binTerm 659) (.var 1)) :: ringCtx) ≤ 4950 :=
  Nat.le_trans (seqWidth_cons_bound _ _) (Nat.le_trans (Nat.add_le_add_left sw_margin_h1 _) (by decide))
private theorem sw_margin_or2 : seqWidth (.or (notLeFormW 3 (binTerm 1) (.var 1)) (ltFormW 4 (.mul (binTerm 1024) (.var 0)) (.mul (binTerm 1024) (.var 1))) :: ringCtx) ≤ 4950 :=
  Nat.le_trans (seqWidth_cons_bound _ ringCtx) (Nat.le_trans (Nat.add_le_add_left seqWidth_ringCtx_le _) (by decide))

private theorem certMesoMarginScaleInRing_rwLen_lt : rwLen certMesoMarginScaleInRing.1 < 9500000 := by
  let tol := Term.var 1; let u := Term.var 2; let v := Term.var 3
  have hLe : rwLen certMesoMarginScaleInRing.1 ≤ 9450000 := by
    unfold certMesoMarginScaleInRing; dsimp only
    refine mAllNum_le (B := 9430000) ?_ seqWidth_ringCtx_le (by decide)
    refine mAllNum_le (B := 9410000) ?_ seqWidth_ringCtx_le (by decide)
    refine mPackOr_le (B := 9380000) ?_ seqWidth_ringCtx_le (by decide)
    refine mAllNum_le (B := 9360000) ?_ sw_margin_or2 (by decide)
    rw [mSwapHead_rwLen]
    refine mPackOr_le (B := 9330000) ?_ sw_margin_h1 (by decide)
    refine mAllNum_le (B := 9310000) ?_ sw_margin_lt (by decide)
    rw [mSwapHead_rwLen]
    refine certExNumIntro_le (B := 9280000) ?_ sw_margin_s2 (by decide)
    rw [certCast_rwLen]
    refine rTrans_le (B1 := 790000) (B2 := 8440000) ?_ ?_ sw_margin_s2 (by decide)
    · refine rAddCongR_le (B := 750000) ?_ sw_margin_s2 (by decide)
      refine rTrans_le (B1 := 24000) (B2 := 690000) ?_ ?_ sw_margin_s2 (by decide)
      · exact rSymm_le (B := 8000) (Nat.le_trans (rAddSuccR_rwLen_le _ u _) (by decide)) sw_margin_s2 (by decide)
      · refine rAddCongR_le (B := 660000) ?_ sw_margin_s2 (by decide)
        refine rTrans_le (B1 := 52000) (B2 := 570000) ?_ ?_ sw_margin_s2 (by decide)
        · exact rSymm_le (B := 36000) (Nat.le_trans (rAddSuccR_rwLen_le _ _ _) (by decide)) sw_margin_s2 (by decide)
        · refine rTrans_le (B1 := 48000) (B2 := 480000) ?_ ?_ sw_margin_s2 (by decide)
          · exact rAddCongR_le (B := 10000) (Nat.le_trans (mBinSucc_rwLen_cost _ _ sw_margin_s2 364 (by decide)) (by decide)) sw_margin_s2 (by decide)
          · refine rTrans_le (B1 := 48000) (B2 := 390000) ?_ ?_ sw_margin_s2 (by decide)
            · exact Nat.le_of_lt (rAddComm_rwLen_lt _ _ _ _ (by decide) (by decide) (by decide) sw_margin_s2)
            · refine rTrans_le (B1 := 150000) (B2 := 185000) ?_ ?_ sw_margin_s2 (by decide)
              · refine rAddCongL_le (B := 132000) ?_ sw_margin_s2 (by decide)
                exact rSymm_le (B := 115000) (Nat.le_of_lt (rMulOneR_rwLen_lt _ _ (binTerm 365) (by decide) (by decide) sw_margin_s2)) sw_margin_s2 (by decide)
              · refine rTrans_le (B1 := 125000) (B2 := 18000) ?_ ?_ sw_margin_s2 (by decide)
                · exact rSymm_le (B := 110000) (Nat.le_of_lt (rMulLDist_rwLen_lt _ _ (binTerm 365) (binTerm 1) v (by decide) (by decide) (by decide) (by decide) (by decide) sw_margin_s2)) sw_margin_s2 (by decide)
                · exact rMulCongR_le (B := 2000) (Nat.le_trans (mLitHyp0_rwLen_le _) (by decide)) sw_margin_s2 (by decide)
    · refine rTrans_le (B1 := 125000) (B2 := 8270000) ?_ ?_ sw_margin_s2 (by decide)
      · exact rSymm_le (B := 95000) (Nat.le_of_lt (rAddAssoc_rwLen_lt _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) sw_margin_s2)) sw_margin_s2 (by decide)
      · refine rTrans_le (B1 := 28000) (B2 := 8200000) ?_ ?_ sw_margin_s2 (by decide)
        · exact rAddCongL_le (B := 3000) (Nat.le_trans (mLitHyp1_rwLen_le rfl noShadowSeq_ringCtx) (by decide)) sw_margin_s2 (by decide)
        · refine rTrans_le (B1 := 570000) (B2 := 7500000) ?_ ?_ sw_margin_s2 (by decide)
          · exact rSymm_le (B := 540000) (Nat.le_of_lt (rMulRDist_rwLen_lt _ _ (binTerm 659) (binTerm 365) tol (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sw_margin_s2)) sw_margin_s2 (by decide)
          · exact rMulCongL_le (B := 7450000) (Nat.le_trans (mBinAdd_rwLen_cost _ _ sw_margin_s2 659 365 (by decide)) (by decide)) sw_margin_s2 (by decide)
  omega

/-- **Theorem 9 (`commonCirclePythagForm`):**
    `∀ d2 h2 R2, d2 + 4 * h2 = 4 * R2 → 1 ≤ h2 → d2 < 4 * R2`. -/
def commonCirclePythagForm : NNFForm :=
  let d2 := Term.var 0; let h2 := Term.var 1; let R2 := Term.var 2
  wrapAllVars [0, 1, 2]
    (.or (.neq (.add d2 (.mul (binTerm 4) h2)) (.mul (binTerm 4) R2))
      (.or (notLeFormW 3 (binTerm 1) h2)
           (ltFormW 4 d2 (.mul (binTerm 4) R2))))

def certCommonCirclePythagInRing : CertRW (commonCirclePythagForm :: ringCtx) :=
  let d2 := Term.var 0; let h2 := Term.var 1; let R2 := Term.var 2; let v := Term.var 3
  let hEq := NNFForm.neq (.add d2 (.mul (binTerm 4) h2)) (.mul (binTerm 4) R2)
  let hPos := NNFForm.neq (.add (binTerm 1) v) h2
  let side2 : List NNFForm := hPos :: hEq :: ringCtx
  have hS2 : noShadowSeq side2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hR2 : HasRing side2 := hasRing_cons (hasRing_cons hasRing_self)
  let pEq := mLitHyp1 (φ := hPos) (s := .add d2 (.mul (binTerm 4) h2)) (t := .mul (binTerm 4) R2) rfl noShadowSeq_ringCtx
  let pPos := mLitHyp0 (s := .add (binTerm 1) v) (t := h2) (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let z := Term.add (.mul (binTerm 4) v) (binTerm 3)
  let p4h2 : CertRW (.eq (.succ z) (.mul (binTerm 4) h2) :: side2) :=
    rTrans hS2 (rSymm hS2 (rAddSuccR hS2 (.mul (binTerm 4) v) (binTerm 3)))
      (rTrans hS2 (rAddCongR hS2 (.mul (binTerm 4) v) (mBinSucc hS2 hR2 3 (by decide)))
        (rTrans hS2 (rAddComm hS2 hR2 (.mul (binTerm 4) v) (binTerm 4) (by decide))
          (rTrans hS2 (rAddCongL hS2 (.mul (binTerm 4) v) (rSymm hS2 (rMulOneR hS2 hR2 (binTerm 4) (by decide))))
            (rTrans hS2 (rSymm hS2 (rMulLDist hS2 hR2 (binTerm 4) (binTerm 1) v (by decide) (by decide)))
              (rMulCongR hS2 (binTerm 4) pPos)))))
  let pGoal : CertRW (.eq (.add d2 (.succ z)) (.mul (binTerm 4) R2) :: side2) :=
    rTrans hS2 (rAddCongR hS2 d2 p4h2) pEq
  let pSub : CertRW (substNNF 4 z (.eq (.add d2 (.succ (.var 4))) (.mul (binTerm 4) R2)) :: side2) :=
    certCast (by
      simp only [substNNF, substTerm, d2, R2, z, beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
        substTerm_of_not_mem (show 4 ∉ termVars (binTerm 4) by rw [termVars_binTerm]; simp)]) pGoal
  let ltT := ltFormW 4 d2 (.mul (binTerm 4) R2)
  let pLt : CertRW (ltT :: hPos :: hEq :: ringCtx) := certExNumIntro 4 _ z rfl rfl hS2 pSub
  let pPosHead : CertRW (hPos :: ltT :: hEq :: ringCtx) :=
    mSwapHead rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pLt
  let pAll3 := mAllNum 3 hPos rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
    (fun q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hr
      · simp [ltT, d2, R2, freeVarsNNF, termVars, termVars_binTerm]
      · simp [hEq, d2, h2, R2, freeVarsNNF, termVars, termVars_binTerm]
      · exact ringCtx_freeVars_nil q hr 3) pPosHead
  let pOr2 := mPackOr rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll3
  let or2 := NNFForm.or (notLeFormW 3 (binTerm 1) h2) ltT
  let pEqHead : CertRW (hEq :: or2 :: ringCtx) :=
    mSwapHead rfl rfl noShadowSeq_ringCtx pOr2
  let pOr1 := mPackOr rfl rfl noShadowSeq_ringCtx pEqHead
  mAllNum 0 _ rfl noShadowSeq_ringCtx (fun q hq => ringCtx_freeVars_nil q hq 0)
    (mAllNum 1 _ rfl noShadowSeq_ringCtx (fun q hq => ringCtx_freeVars_nil q hq 1)
      (mAllNum 2 _ rfl noShadowSeq_ringCtx (fun q hq => ringCtx_freeVars_nil q hq 2) pOr1))

private theorem sw_pythag_hEq : seqWidth (NNFForm.neq (.add (.var 0) (.mul (binTerm 4) (.var 1))) (.mul (binTerm 4) (.var 2)) :: ringCtx) ≤ 4680 :=
  Nat.le_trans (seqWidth_cons_bound _ ringCtx) (Nat.le_trans (Nat.add_le_add_left seqWidth_ringCtx_le _) (by decide))
private theorem sw_pythag_s2 : seqWidth (NNFForm.neq (.add (binTerm 1) (.var 3)) (.var 1) :: NNFForm.neq (.add (.var 0) (.mul (binTerm 4) (.var 1))) (.mul (binTerm 4) (.var 2)) :: ringCtx) ≤ 4720 :=
  Nat.le_trans (seqWidth_cons_bound _ _) (Nat.le_trans (Nat.add_le_add_left sw_pythag_hEq _) (by decide))
private theorem sw_pythag_s2_4800 : seqWidth (NNFForm.neq (.add (binTerm 1) (.var 3)) (.var 1) :: NNFForm.neq (.add (.var 0) (.mul (binTerm 4) (.var 1))) (.mul (binTerm 4) (.var 2)) :: ringCtx) ≤ 4800 :=
  Nat.le_trans sw_pythag_s2 (by decide)
private theorem sw_pythag_lt : seqWidth (ltFormW 4 (.var 0) (.mul (binTerm 4) (.var 2)) :: NNFForm.neq (.add (.var 0) (.mul (binTerm 4) (.var 1))) (.mul (binTerm 4) (.var 2)) :: ringCtx) ≤ 4760 :=
  Nat.le_trans (seqWidth_cons_bound _ _) (Nat.le_trans (Nat.add_le_add_left sw_pythag_hEq _) (by decide))

private theorem certCommonCirclePythagInRing_rwLen_lt : rwLen certCommonCirclePythagInRing.1 < 1600000 := by
  let v := Term.var 3
  have hLe : rwLen certCommonCirclePythagInRing.1 ≤ 1550000 := by
    unfold certCommonCirclePythagInRing; dsimp only
    refine mAllNum_le (B := 1530000) ?_ seqWidth_ringCtx_le (by decide)
    refine mAllNum_le (B := 1510000) ?_ seqWidth_ringCtx_le (by decide)
    refine mAllNum_le (B := 1490000) ?_ seqWidth_ringCtx_le (by decide)
    refine mPackOr_le (B := 1460000) ?_ seqWidth_ringCtx_le (by decide)
    rw [mSwapHead_rwLen]
    refine mPackOr_le (B := 1430000) ?_ sw_pythag_hEq (by decide)
    refine mAllNum_le (B := 1410000) ?_ sw_pythag_lt (by decide)
    rw [mSwapHead_rwLen]
    refine certExNumIntro_le (B := 1380000) ?_ sw_pythag_s2 (by decide)
    rw [certCast_rwLen]
    refine rTrans_le (B1 := 1320000) (B2 := 2000) ?_ ?_ sw_pythag_s2 (by decide)
    · refine rAddCongR_le (B := 1300000) ?_ sw_pythag_s2 (by decide)
      refine rTrans_le (B1 := 25000) (B2 := 1240000) ?_ ?_ sw_pythag_s2 (by decide)
      · exact rSymm_le (B := 12000) (Nat.le_trans (rAddSuccR_rwLen_le _ _ _) (by decide)) sw_pythag_s2 (by decide)
      · refine rTrans_le (B1 := 480000) (B2 := 720000) ?_ ?_ sw_pythag_s2 (by decide)
        · exact rAddCongR_le (B := 460000) (Nat.le_trans (mBinSucc_rwLen_cost _ _ sw_pythag_s2_4800 3 (by decide)) (by decide)) sw_pythag_s2 (by decide)
        · refine rTrans_le (B1 := 48000) (B2 := 630000) ?_ ?_ sw_pythag_s2 (by decide)
          · exact Nat.le_of_lt (rAddComm_rwLen_lt _ _ _ _ (by decide) (by decide) (by decide) sw_pythag_s2_4800)
          · refine rTrans_le (B1 := 160000) (B2 := 190000) ?_ ?_ sw_pythag_s2 (by decide)
            · refine rAddCongL_le (B := 140000) ?_ sw_pythag_s2 (by decide)
              exact rSymm_le (B := 115000) (Nat.le_of_lt (rMulOneR_rwLen_lt _ _ (binTerm 4) (by decide) (by decide) sw_pythag_s2_4800)) sw_pythag_s2 (by decide)
            · refine rTrans_le (B1 := 130000) (B2 := 18000) ?_ ?_ sw_pythag_s2 (by decide)
              · exact rSymm_le (B := 110000) (Nat.le_of_lt (rMulLDist_rwLen_lt _ _ (binTerm 4) (binTerm 1) v (by decide) (by decide) (by decide) (by decide) (by decide) sw_pythag_s2_4800)) sw_pythag_s2 (by decide)
              · exact rMulCongR_le (B := 2000) (Nat.le_trans (mLitHyp0_rwLen_le _) (by decide)) sw_pythag_s2 (by decide)
    · exact Nat.le_trans (mLitHyp1_rwLen_le rfl noShadowSeq_ringCtx) (by decide)
  omega

/-- **Theorem 10 (`commonCircleChordScaleForm`):**
    `∀ d2 R2 L, d2 < 4 * R2 → 1 ≤ L → (L * L) * d2 < 4 * ((L * L) * R2)`. -/
def commonCircleChordScaleForm : NNFForm :=
  let d2 := Term.var 0; let R2 := Term.var 1; let L := Term.var 2
  wrapAllVars [0, 1, 2]
    (.or (notLtFormW 3 d2 (.mul (binTerm 4) R2))
      (.or (notLeFormW 4 (binTerm 1) L)
           (ltFormW 5 (.mul (.mul L L) d2) (.mul (binTerm 4) (.mul (.mul L L) R2)))))

def certCommonCircleChordScaleInRing : CertRW (commonCircleChordScaleForm :: ringCtx) :=
  let d2 := Term.var 0; let R2 := Term.var 1; let L := Term.var 2; let u := Term.var 3; let v := Term.var 4
  let LL := Term.mul L L
  let h1 := NNFForm.neq (.add d2 (.succ u)) (.mul (binTerm 4) R2)
  let h2 := NNFForm.neq (.add (binTerm 1) v) L
  let side2 : List NNFForm := h2 :: h1 :: ringCtx
  have hS2 : noShadowSeq side2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hR2 : HasRing side2 := hasRing_cons (hasRing_cons hasRing_self)
  let pH1 := mLitHyp1 (φ := h2) (s := .add d2 (.succ u)) (t := .mul (binTerm 4) R2) rfl noShadowSeq_ringCtx
  let pH2 := mLitHyp0 (s := .add (binTerm 1) v) (t := L) (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pSvEqL : CertRW (.eq (.succ v) L :: side2) :=
    rTrans hS2 (rSuccCong hS2 (rSymm hS2 (rAddZeroL hS2 hR2 v)))
      (rTrans hS2 (rSymm hS2 (rAddSuccL hS2 hR2 .zero v (by decide))) pH2)
  let L2pred := Term.add v (.add v (.mul v v))
  let pLL : CertRW (.eq (.succ L2pred) LL :: side2) :=
    let pStep1 := rMulSuccL hS2 hR2 v (.succ v) (by decide)
    let pStep2 := rAddCongL hS2 (.succ v) (rMulSuccR hS2 v v)
    let pStep3 := rAddSuccR hS2 (.add (.mul v v) v) v
    let pStep4 := rTrans hS2 (rAddComm hS2 hR2 (.add (.mul v v) v) v (by decide))
      (rAddCongR hS2 v (rAddComm hS2 hR2 (.mul v v) v (by decide)))
    let pSvSv := rTrans hS2 pStep1 (rTrans hS2 pStep2 (rTrans hS2 pStep3 (rSuccCong hS2 pStep4)))
    rTrans hS2 (rSymm hS2 pSvSv) (rMulCong hS2 pSvEqL pSvEqL)
  let z := Term.add (.mul LL u) L2pred
  let pSz : CertRW (.eq (.succ z) (.mul LL (.succ u)) :: side2) :=
    rTrans hS2 (rSymm hS2 (rAddSuccR hS2 (.mul LL u) L2pred))
      (rTrans hS2 (rAddCongR hS2 (.mul LL u) pLL) (rSymm hS2 (rMulSuccR hS2 LL u)))
  let pGoal : CertRW (.eq (.add (.mul LL d2) (.succ z)) (.mul (binTerm 4) (.mul LL R2)) :: side2) :=
    rTrans hS2 (rAddCongR hS2 (.mul LL d2) pSz)
      (rTrans hS2 (rSymm hS2 (rMulLDist hS2 hR2 LL d2 (.succ u) (by decide) (by decide)))
        (rTrans hS2 (rMulCongR hS2 LL pH1) (rMulLeftComm hS2 hR2 LL (binTerm 4) R2 (by decide) (by decide))))
  let pSub : CertRW (substNNF 5 z (.eq (.add (.mul LL d2) (.succ (.var 5))) (.mul (binTerm 4) (.mul LL R2))) :: side2) :=
    certCast (by
      simp only [substNNF, substTerm, d2, R2, L, LL, z, beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
        substTerm_of_not_mem (show 5 ∉ termVars (binTerm 4) by rw [termVars_binTerm]; simp)]) pGoal
  let ltT := ltFormW 5 (.mul LL d2) (.mul (binTerm 4) (.mul LL R2))
  let pLt : CertRW (ltT :: h2 :: h1 :: ringCtx) := certExNumIntro 5 _ z rfl rfl hS2 pSub
  let pH2Head : CertRW (h2 :: ltT :: h1 :: ringCtx) :=
    mSwapHead rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pLt
  let pAll4 := mAllNum 4 h2 rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
    (fun q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hr
      · simp [ltT, d2, R2, L, LL, freeVarsNNF, termVars, termVars_binTerm]
      · simp [h1, d2, R2, u, freeVarsNNF, termVars, termVars_binTerm]
      · exact ringCtx_freeVars_nil q hr 4) pH2Head
  let pOr2 := mPackOr rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll4
  let or2 := NNFForm.or (notLeFormW 4 (binTerm 1) L) ltT
  let pH1Head : CertRW (h1 :: or2 :: ringCtx) :=
    mSwapHead rfl rfl noShadowSeq_ringCtx pOr2
  let pAll3 := mAllNum 3 h1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
    (fun q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hr
      · simp [or2, ltT, d2, R2, L, LL, freeVarsNNF, termVars, termVars_binTerm]
      · exact ringCtx_freeVars_nil q hr 3) pH1Head
  let pOr1 := mPackOr rfl rfl noShadowSeq_ringCtx pAll3
  mAllNum 0 _ rfl noShadowSeq_ringCtx (fun q hq => ringCtx_freeVars_nil q hq 0)
    (mAllNum 1 _ rfl noShadowSeq_ringCtx (fun q hq => ringCtx_freeVars_nil q hq 1)
      (mAllNum 2 _ rfl noShadowSeq_ringCtx (fun q hq => ringCtx_freeVars_nil q hq 2) pOr1))

private theorem sw_chord_h1 : seqWidth (NNFForm.neq (.add (.var 0) (.succ (.var 3))) (.mul (binTerm 4) (.var 1)) :: ringCtx) ≤ 4660 :=
  Nat.le_trans (seqWidth_cons_bound _ ringCtx) (Nat.le_trans (Nat.add_le_add_left seqWidth_ringCtx_le _) (by decide))
private theorem sw_chord_s2 : seqWidth (NNFForm.neq (.add (binTerm 1) (.var 4)) (.var 2) :: NNFForm.neq (.add (.var 0) (.succ (.var 3))) (.mul (binTerm 4) (.var 1)) :: ringCtx) ≤ 4700 :=
  Nat.le_trans (seqWidth_cons_bound _ _) (Nat.le_trans (Nat.add_le_add_left sw_chord_h1 _) (by decide))
private theorem sw_chord_s2_4800 : seqWidth (NNFForm.neq (.add (binTerm 1) (.var 4)) (.var 2) :: NNFForm.neq (.add (.var 0) (.succ (.var 3))) (.mul (binTerm 4) (.var 1)) :: ringCtx) ≤ 4800 :=
  Nat.le_trans sw_chord_s2 (by decide)
private theorem sw_chord_lt : seqWidth (ltFormW 5 (.mul (.mul (.var 2) (.var 2)) (.var 0)) (.mul (binTerm 4) (.mul (.mul (.var 2) (.var 2)) (.var 1))) :: NNFForm.neq (.add (.var 0) (.succ (.var 3))) (.mul (binTerm 4) (.var 1)) :: ringCtx) ≤ 4760 :=
  Nat.le_trans (seqWidth_cons_bound _ _) (Nat.le_trans (Nat.add_le_add_left sw_chord_h1 _) (by decide))
private theorem sw_chord_or2 : seqWidth (.or (notLeFormW 4 (binTerm 1) (.var 2)) (ltFormW 5 (.mul (.mul (.var 2) (.var 2)) (.var 0)) (.mul (binTerm 4) (.mul (.mul (.var 2) (.var 2)) (.var 1)))) :: ringCtx) ≤ 4760 :=
  Nat.le_trans (seqWidth_cons_bound _ ringCtx) (Nat.le_trans (Nat.add_le_add_left seqWidth_ringCtx_le _) (by decide))

private theorem certCommonCircleChordScaleInRing_rwLen_lt :
    rwLen certCommonCircleChordScaleInRing.1 < 3000000 := by
  let d2 := Term.var 0; let R2 := Term.var 1; let L := Term.var 2; let u := Term.var 3; let v := Term.var 4
  let LL := Term.mul L L
  let h1f := NNFForm.neq (.add d2 (.succ u)) (.mul (binTerm 4) R2)
  let h2f := NNFForm.neq (.add (binTerm 1) v) L
  let side2 : List NNFForm := h2f :: h1f :: ringCtx
  have hS2 : noShadowSeq side2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hR2 : HasRing side2 := hasRing_cons (hasRing_cons hasRing_self)
  have hSvLe : rwLen (rTrans hS2 (rSuccCong hS2 (rSymm hS2 (rAddZeroL hS2 hR2 v)))
      (rTrans hS2 (rSymm hS2 (rAddSuccL hS2 hR2 .zero v (by decide)))
        (mLitHyp0 (s := .add (binTerm 1) v) (t := L) (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))).1 ≤ 225000 := by
    refine rTrans_le (B1 := 50000) (B2 := 120000) ?_ ?_ sw_chord_s2 (by decide)
    · refine rSuccCong_le (B := 32000) ?_ sw_chord_s2 (by decide)
      exact rSymm_le (B := 16000) (Nat.le_of_lt (rAddZeroL_rwLen_lt hS2 hR2 v (by decide) sw_chord_s2_4800)) sw_chord_s2 (by decide)
    · refine rTrans_le (B1 := 68000) (B2 := 2000) ?_ ?_ sw_chord_s2 (by decide)
      · exact rSymm_le (B := 48000) (Nat.le_of_lt (rAddSuccL_rwLen_lt hS2 hR2 .zero v (by decide) (by decide) (by decide) sw_chord_s2_4800)) sw_chord_s2 (by decide)
      · exact Nat.le_trans (mLitHyp0_rwLen_le _) (by decide)
  have hLe : rwLen certCommonCircleChordScaleInRing.1 ≤ 2950000 := by
    unfold certCommonCircleChordScaleInRing; dsimp only
    refine mAllNum_le (B := 2930000) ?_ seqWidth_ringCtx_le (by decide)
    refine mAllNum_le (B := 2910000) ?_ seqWidth_ringCtx_le (by decide)
    refine mAllNum_le (B := 2890000) ?_ seqWidth_ringCtx_le (by decide)
    refine mPackOr_le (B := 2860000) ?_ seqWidth_ringCtx_le (by decide)
    refine mAllNum_le (B := 2840000) ?_ sw_chord_or2 (by decide)
    rw [mSwapHead_rwLen]
    refine mPackOr_le (B := 2810000) ?_ sw_chord_h1 (by decide)
    refine mAllNum_le (B := 2790000) ?_ sw_chord_lt (by decide)
    rw [mSwapHead_rwLen]
    refine certExNumIntro_le (B := 2760000) ?_ sw_chord_s2 (by decide)
    rw [certCast_rwLen]
    refine rTrans_le (B1 := 1650000) (B2 := 750000) ?_ ?_ sw_chord_s2 (by decide)
    · refine rAddCongR_le (B := 1620000) ?_ sw_chord_s2 (by decide)
      refine rTrans_le (B1 := 25000) (B2 := 1560000) ?_ ?_ sw_chord_s2 (by decide)
      · exact rSymm_le (B := 12000) (Nat.le_trans (rAddSuccR_rwLen_le _ _ _) (by decide)) sw_chord_s2 (by decide)
      · refine rTrans_le (B1 := 1500000) (B2 := 25000) ?_ ?_ sw_chord_s2 (by decide)
        · refine rAddCongR_le (B := 1470000) ?_ sw_chord_s2 (by decide)
          refine rTrans_le (B1 := 560000) (B2 := 540000) ?_ ?_ sw_chord_s2 (by decide)
          · refine rSymm_le (B := 540000) ?_ sw_chord_s2 (by decide)
            refine rTrans_le (B1 := 54000) (B2 := 450000) ?_ ?_ sw_chord_s2 (by decide)
            · exact Nat.le_of_lt (rMulSuccL_rwLen_lt _ _ v (.succ v) (by decide) (by decide) (by decide) sw_chord_s2_4800)
            · refine rTrans_le (B1 := 22000) (B2 := 395000) ?_ ?_ sw_chord_s2 (by decide)
              · exact rAddCongL_le (B := 4000) (Nat.le_trans (rMulSuccR_rwLen_le _ v v) (by decide)) sw_chord_s2 (by decide)
              · refine rTrans_le (B1 := 12000) (B2 := 350000) ?_ ?_ sw_chord_s2 (by decide)
                · exact Nat.le_trans (rAddSuccR_rwLen_le _ _ _) (by decide)
                · refine rSuccCong_le (B := 330000) ?_ sw_chord_s2 (by decide)
                  refine rTrans_le (B1 := 48000) (B2 := 75000) ?_ ?_ sw_chord_s2 (by decide)
                  · exact Nat.le_of_lt (rAddComm_rwLen_lt _ _ _ _ (by decide) (by decide) (by decide) sw_chord_s2_4800)
                  · exact rAddCongR_le (B := 48000) (Nat.le_of_lt (rAddComm_rwLen_lt _ _ _ _ (by decide) (by decide) (by decide) sw_chord_s2_4800)) sw_chord_s2 (by decide)
          · unfold rMulCong
            refine rTrans_le (B1 := 245000) (B2 := 245000) ?_ ?_ sw_chord_s2 (by decide)
            · exact rMulCongL_le hSvLe sw_chord_s2 (by decide)
            · exact rMulCongR_le hSvLe sw_chord_s2 (by decide)
        · exact rSymm_le (B := 12000) (Nat.le_trans (rMulSuccR_rwLen_le _ LL u) (by decide)) sw_chord_s2 (by decide)
    · refine rTrans_le (B1 := 130000) (B2 := 560000) ?_ ?_ sw_chord_s2 (by decide)
      · exact rSymm_le (B := 110000) (Nat.le_of_lt (rMulLDist_rwLen_lt _ _ LL d2 (.succ u) (by decide) (by decide) (by decide) (by decide) (by decide) sw_chord_s2_4800)) sw_chord_s2 (by decide)
      · refine rTrans_le (B1 := 22000) (B2 := 440000) ?_ ?_ sw_chord_s2 (by decide)
        · exact rMulCongR_le (B := 2000) (Nat.le_trans (mLitHyp1_rwLen_le rfl noShadowSeq_ringCtx) (by decide)) sw_chord_s2 (by decide)
        · exact Nat.le_of_lt (rMulLeftComm_rwLen_lt _ _ LL (binTerm 4) R2 (by decide) (by decide) (by decide) (by decide) (by decide) sw_chord_s2_4800)
  omega

/-! ## Part 3: Master Conjoined Mesoscopic-Width Consumer (`certE11MesoscopicConsumerFull`) &
    Honest Conditional Flat-Bank Wiring (`wireMesoscopicConsumerOnFlat789`) -/

def e11MesoscopicArithBlockForm : NNFForm :=
  .and mesoSum659Form
    (.and mesoSlack659Lt1024Form
      (.and dyadicDensitySqForm
        (.and mesoShiftGridBoundForm
          (.and mesoMarginScaleForm
            (.and commonCirclePythagForm commonCircleChordScaleForm)))))

theorem e11MesoscopicArithBlockForm_noShadowing :
    noShadowingNNF [] [] e11MesoscopicArithBlockForm = true :=
  noShadow_and rfl (noShadow_and rfl (noShadow_and rfl (noShadow_and rfl (noShadow_and rfl (noShadow_and rfl rfl)))))

private theorem nnfLen_arithBlock_lt : nnfLen e11MesoscopicArithBlockForm < 4500 := by
  have t1 := termLen_binTerm_le 1 (by decide); have t2 := termLen_binTerm_le 2 (by decide)
  have t4 := termLen_binTerm_le 4 (by decide); have t8 := termLen_binTerm_le 8 (by decide)
  have t32 := termLen_binTerm_le 32 (by decide); have t40 := termLen_binTerm_le 40 (by decide)
  have t127 := termLen_binTerm_le 127 (by decide); have t128 := termLen_binTerm_le 128 (by decide)
  have t160 := termLen_binTerm_le 160 (by decide); have t243 := termLen_binTerm_le 243 (by decide)
  have t255 := termLen_binTerm_le 255 (by decide); have t256 := termLen_binTerm_le 256 (by decide)
  have t365 := termLen_binTerm_le 365 (by decide); have t512 := termLen_binTerm_le 512 (by decide)
  have t659 := termLen_binTerm_le 659 (by decide); have t1024 := termLen_binTerm_le 1024 (by decide)
  have t65025 := termLen_binTerm_le 65025 (by decide); have t65536 := termLen_binTerm_le 65536 (by decide)
  simp only [e11MesoscopicArithBlockForm, mesoSum659Form, mesoSlack659Lt1024Form, dyadicDensitySqForm,
    mesoShiftGridBoundForm, mesoMarginScaleForm, commonCirclePythagForm, commonCircleChordScaleForm,
    wrapAllVars, leFormW, notLeFormW, ltFormW, notLtFormW, nnfLen, termLen]
  omega

private def certE11MesoscopicArithBlockInRing : CertRW (e11MesoscopicArithBlockForm :: ringCtx) :=
  let h6 := noShadow_and (a := commonCirclePythagForm) (b := commonCircleChordScaleForm) rfl rfl
  let h5 := noShadow_and (a := mesoMarginScaleForm) rfl h6
  let h4 := noShadow_and (a := mesoShiftGridBoundForm) rfl h5
  let h3 := noShadow_and (a := dyadicDensitySqForm) rfl h4
  let h2 := noShadow_and (a := mesoSlack659Lt1024Form) rfl h3
  certAndIntro rfl h2 noShadowSeq_ringCtx certMesoSum659InRing
    (certAndIntro rfl h3 noShadowSeq_ringCtx certMesoSlack659Lt1024InRing
      (certAndIntro rfl h4 noShadowSeq_ringCtx certDyadicDensitySqInRing
        (certAndIntro rfl h5 noShadowSeq_ringCtx certMesoShiftGridBoundInRing
          (certAndIntro rfl h6 noShadowSeq_ringCtx certMesoMarginScaleInRing
            (certAndIntro rfl rfl noShadowSeq_ringCtx
              certCommonCirclePythagInRing certCommonCircleChordScaleInRing)))))

/-- Discharged closed `CertRW` for all 7 mesoscopic PA arithmetic laws (`ringCtx` discharged ONCE!). -/
def certE11MesoscopicArithBlock : CertRW [e11MesoscopicArithBlockForm] :=
  certDischargeRingCtx e11MesoscopicArithBlockForm_noShadowing certE11MesoscopicArithBlockInRing

private theorem certE11MesoscopicArithBlock_rwLen_lt :
    rwLen certE11MesoscopicArithBlock.1 < 83000000 := by
  have hIn : rwLen certE11MesoscopicArithBlockInRing.1 ≤ 73000000 := by
    unfold certE11MesoscopicArithBlockInRing; dsimp only
    refine certAndIntro_le (Ba := 7600000) (Bb := 65300000)
      (Nat.le_of_lt certMesoSum659InRing_rwLen_lt) ?_ seqWidth_ringCtx_le (by decide)
    refine certAndIntro_le (Ba := 15600000) (Bb := 49600000)
      (Nat.le_of_lt certMesoSlack659Lt1024InRing_rwLen_lt) ?_ seqWidth_ringCtx_le (by decide)
    refine certAndIntro_le (Ba := 30500000) (Bb := 19000000)
      (Nat.le_of_lt certDyadicDensitySqInRing_rwLen_lt) ?_ seqWidth_ringCtx_le (by decide)
    refine certAndIntro_le (Ba := 4600000) (Bb := 14300000)
      (Nat.le_of_lt certMesoShiftGridBoundInRing_rwLen_lt) ?_ seqWidth_ringCtx_le (by decide)
    refine certAndIntro_le (Ba := 9500000) (Bb := 4700000)
      (Nat.le_of_lt certMesoMarginScaleInRing_rwLen_lt) ?_ seqWidth_ringCtx_le (by decide)
    exact certAndIntro_le (Ba := 1600000) (Bb := 3000000)
      (Nat.le_of_lt certCommonCirclePythagInRing_rwLen_lt)
      (Nat.le_of_lt certCommonCircleChordScaleInRing_rwLen_lt) seqWidth_ringCtx_le (by decide)
  unfold certE11MesoscopicArithBlock
  have hDis := certDischargeRingCtx_rwLen_le e11MesoscopicArithBlockForm_noShadowing certE11MesoscopicArithBlockInRing
  have hTail : 73000000 + 8000000 + 30 * nnfLen e11MesoscopicArithBlockForm < 83000000 := by decide
  omega

def e11MesoscopicCombBlockForm : NNFForm :=
  .and transversal4CycleForm (.and overlapGraphTrichotomyForm trianglePlusFourthForm)

theorem e11MesoscopicCombBlockForm_noShadowing :
    noShadowingNNF [] [] e11MesoscopicCombBlockForm = true :=
  noShadow_and rfl (noShadow_and rfl rfl)

def certE11MesoscopicCombBlock : CertRW [e11MesoscopicCombBlockForm] :=
  certAndIntro rfl (noShadow_and rfl rfl) noShadowSeq_nil certTransversal4Cycle
    (certAndIntro rfl rfl noShadowSeq_nil certOverlapGraphTrichotomy certTrianglePlusFourthDisjointEdges)

theorem certE11MesoscopicCombBlock_rwLen_lt : rwLen certE11MesoscopicCombBlock.1 < 220000 := by
  have hW0 : seqWidth [] ≤ 2 := Nat.le_refl 2
  have hLe : rwLen certE11MesoscopicCombBlock.1 ≤ 218000 := by
    unfold certE11MesoscopicCombBlock
    refine certAndIntro_le (Ba := 50000) (Bb := 162000)
      (Nat.le_of_lt certTransversal4Cycle_rwLen_lt) ?_ hW0 (by decide)
    exact certAndIntro_le (Ba := 120000) (Bb := 35000)
      (Nat.le_of_lt certOverlapGraphTrichotomy_rwLen_lt)
      (Nat.le_of_lt certTrianglePlusFourthDisjointEdges_rwLen_lt) hW0 (by decide)
  omega

/-- **Master Mesoscopic-Width Consumer Formula (`e11MesoscopicConsumerFullForm`):**
    Conjoins all 3 finite-combinatorial laws + all 7 mesoscopic PA margin/density/chord laws. -/
def e11MesoscopicConsumerFullForm : NNFForm :=
  .and e11MesoscopicCombBlockForm e11MesoscopicArithBlockForm

theorem e11MesoscopicConsumerFullForm_noShadowing :
    noShadowingNNF [] [] e11MesoscopicConsumerFullForm = true :=
  noShadow_and e11MesoscopicCombBlockForm_noShadowing e11MesoscopicArithBlockForm_noShadowing

/-- **Master Closed Mesoscopic-Width Consumer Certificate (`certE11MesoscopicConsumerFull`).** -/
def certE11MesoscopicConsumerFull : CertRW [e11MesoscopicConsumerFullForm] :=
  certAndIntro e11MesoscopicCombBlockForm_noShadowing e11MesoscopicArithBlockForm_noShadowing
    noShadowSeq_nil certE11MesoscopicCombBlock certE11MesoscopicArithBlock

theorem certE11MesoscopicConsumerFull_checkDomain :
    checkDomain certE11MesoscopicConsumerFull.1 :=
  certE11MesoscopicConsumerFull.2

private theorem nnfLen_mesoscopicConsumerFull_lt : nnfLen e11MesoscopicConsumerFullForm < 6600 := by
  decide

/-- Concrete algebraic proof that `rwLen certE11MesoscopicConsumerFull.1 < 2 ^ 27`! -/
theorem certE11MesoscopicConsumerFull_rwLen_lt_2_27 :
    rwLen certE11MesoscopicConsumerFull.1 < 2 ^ 27 := by
  have hLe : rwLen certE11MesoscopicConsumerFull.1 ≤ 84000000 := by
    unfold certE11MesoscopicConsumerFull
    exact certAndIntro_le (Ba := 220000) (Bb := 83000000)
      (Nat.le_of_lt certE11MesoscopicCombBlock_rwLen_lt)
      (Nat.le_of_lt certE11MesoscopicArithBlock_rwLen_lt)
      (Nat.le_refl (seqWidth [])) (by decide)
  exact Nat.lt_of_le_of_lt hLe (by decide)

theorem certE11MesoscopicConsumerFull_rwLen_lt_tower5 :
    rwLen certE11MesoscopicConsumerFull.1 < tower 5 :=
  Nat.lt_trans certE11MesoscopicConsumerFull_rwLen_lt_2_27
    (Nat.lt_trans (two_pow_strict_mono (by decide)) D4Geometry221ClausesRW.pow2_40_lt_tower5)

/-- Standard-model soundness of `certE11MesoscopicConsumerFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certE11MesoscopicConsumerFull_sound (env : Env) :
    holdsNNF env e11MesoscopicConsumerFullForm := by
  have h := rwProof_sound_sequent certE11MesoscopicConsumerFull.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_beq (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by simp [updateNum]

private theorem updateSet_eq_beq (s : Nat → Nat → Prop) (X : Nat) (P : Nat → Prop) (Y : Nat) :
    updateSet s X P Y = if (Y == X) then P else s Y := by simp [updateSet]

/-- **Kernel-Verified `Nat` & Set-Combinatorial Extraction (`certE11MesoscopicConsumerFull_extract_nat`):**
    Extracts ALL 10 standard Lean theorems directly from the single `RWProof` term
    `certE11MesoscopicConsumerFull`! -/
theorem certE11MesoscopicConsumerFull_extract_nat (env : Env) :
    (∀ S : Nat → Prop,
      (S 2 ∨ S 3 ∨ S 4) → (S 0 ∨ S 3 ∨ S 4) → (S 0 ∨ S 1 ∨ S 4) → (S 1 ∨ S 2 ∨ S 4) →
      S 4 ∨ (S 0 ∧ S 2) ∨ (S 1 ∧ S 3)) ∧
    (∀ E : Nat → Prop,
      (E 0 ∨ E 1 ∨ E 2) → (E 0 ∨ E 3 ∨ E 4) → (E 1 ∨ E 3 ∨ E 5) → (E 2 ∨ E 4 ∨ E 5) →
      ((E 0 ∧ E 5) ∨ (E 1 ∧ E 4) ∨ (E 2 ∧ E 3)) ∨
      ((¬E 3 ∧ ¬E 4 ∧ ¬E 5) ∨ (¬E 1 ∧ ¬E 2 ∧ ¬E 5) ∨ (¬E 0 ∧ ¬E 2 ∧ ¬E 4) ∨ (¬E 0 ∧ ¬E 1 ∧ ¬E 3))) ∧
    (∀ E : Nat → Prop,
      E 0 → E 1 → E 3 → (E 2 ∨ E 4 ∨ E 5) → (E 0 ∧ E 5) ∨ (E 1 ∧ E 4) ∨ (E 2 ∧ E 3)) ∧
    (256 + (160 + 243) = 659) ∧
    (659 + 365 = 1024 ∧ 659 < 1024) ∧
    (255 * 255 = 65025 ∧ 127 * 512 < 65025 ∧ 65025 < 65536 ∧ 128 < 2 * 127) ∧
    (∀ D δ eps : Nat, 1 ≤ D → 40 * (D * δ) ≤ eps → (32 * D + 8) * δ ≤ eps) ∧
    (∀ E tol : Nat, 1024 * E ≤ 659 * tol → 1 ≤ tol → 1024 * E < 1024 * tol ∧ E < tol) ∧
    (∀ d2 h2 R2 : Nat, d2 + 4 * h2 = 4 * R2 → 1 ≤ h2 → d2 < 4 * R2) ∧
    (∀ d2 R2 L : Nat, d2 < 4 * R2 → 1 ≤ L → (L * L) * d2 < 4 * ((L * L) * R2)) := by
  have ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6, h7, h8, h9, h10⟩⟩ := certE11MesoscopicConsumerFull_sound env
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S c01 c12 c23 c30
    have hs := h1 S
    simp only [transversal4CycleBody, negAnd3, mem0, nmem0, holdsNNF, evalTerm_binTerm,
      envUpdateSet, updateSet_eq_beq, beq_self_eq_true, ↓reduceIte] at hs
    rcases hs with ⟨n2, n3, n4⟩ | ⟨n0, n3, n4⟩ | ⟨n0, n1, n4⟩ | ⟨n1, n2, n4⟩ | h4s | h02 | h13
    · exact False.elim (c01.elim n2 (fun h => h.elim n3 n4))
    · exact False.elim (c12.elim n0 (fun h => h.elim n3 n4))
    · exact False.elim (c23.elim n0 (fun h => h.elim n1 n4))
    · exact False.elim (c30.elim n1 (fun h => h.elim n2 n4))
    · exact Or.inl h4s
    · exact Or.inr (Or.inl h02)
    · exact Or.inr (Or.inr h13)
  · intro E d0 d1 d2 d3
    have he := h2 E
    simp only [overlapGraphTrichotomyBody, negAnd3, mem0, nmem0, holdsNNF, evalTerm_binTerm,
      envUpdateSet, updateSet_eq_beq, beq_self_eq_true, ↓reduceIte] at he
    rcases he with ⟨n0, n1, n2⟩ | ⟨n0, n3, n4⟩ | ⟨n1, n3, n5⟩ | ⟨n2, n4, n5⟩ | m1 | m2 | m3 | s0 | s1 | s2 | s3
    · exact False.elim (d0.elim n0 (fun h => h.elim n1 n2))
    · exact False.elim (d1.elim n0 (fun h => h.elim n3 n4))
    · exact False.elim (d2.elim n1 (fun h => h.elim n3 n5))
    · exact False.elim (d3.elim n2 (fun h => h.elim n4 n5))
    · exact Or.inl (Or.inl m1)
    · exact Or.inl (Or.inr (Or.inl m2))
    · exact Or.inl (Or.inr (Or.inr m3))
    · exact Or.inr (Or.inl s0)
    · exact Or.inr (Or.inr (Or.inl s1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl s2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr s3)))
  · intro E e0 e1 e3 att
    have he := h3 E
    simp only [trianglePlusFourthBody, negAnd3, mem0, nmem0, holdsNNF, evalTerm_binTerm,
      envUpdateSet, updateSet_eq_beq, beq_self_eq_true, ↓reduceIte] at he
    rcases he with n0 | n1 | n3 | ⟨n2, n4, n5⟩ | m1 | m2 | m3
    · exact False.elim (n0 e0)
    · exact False.elim (n1 e1)
    · exact False.elim (n3 e3)
    · exact False.elim (att.elim n2 (fun h => h.elim n4 n5))
    · exact Or.inl m1
    · exact Or.inr (Or.inl m2)
    · exact Or.inr (Or.inr m3)
  · dsimp only [mesoSum659Form, holdsNNF, evalTerm] at h4
    rewrite [evalTerm_binTerm, evalTerm_binTerm, evalTerm_binTerm, evalTerm_binTerm] at h4
    exact h4
  · rcases h5 with ⟨heq, hlt⟩
    dsimp only [holdsNNF, evalTerm] at heq
    rw [evalTerm_binTerm, evalTerm_binTerm, evalTerm_binTerm] at heq
    simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_eq_beq] at hlt
    rcases hlt with ⟨w, hw⟩
    exact ⟨heq, hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)⟩
  · rcases h6 with ⟨hsq, hl1, hl2, hl3⟩
    dsimp only [holdsNNF, evalTerm] at hsq
    rw [evalTerm_binTerm, evalTerm_binTerm] at hsq
    simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_eq_beq] at hl1 hl2 hl3
    rcases hl1 with ⟨w1, hw1⟩; rcases hl2 with ⟨w2, hw2⟩; rcases hl3 with ⟨w3, hw3⟩
    exact ⟨hsq, hw1 ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w1),
      hw2 ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w2),
      hw3 ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w3)⟩
  · intro D δ eps hD h40
    have h7' := h7 D δ eps
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h7'
    rcases h7' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (D - 1) (Nat.add_sub_of_le hD))
    · exact False.elim (hno2 (eps - 40 * (D * δ)) (Nat.add_sub_of_le h40))
    · exact hw ▸ Nat.le_add_right _ w
  · intro E tol hle htol
    have h8' := h8 E tol
    simp only [wrapAllVars, notLeFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h8'
    rcases h8' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (659 * tol - 1024 * E) (Nat.add_sub_of_le hle))
    · exact False.elim (hno2 (tol - 1) (Nat.add_sub_of_le htol))
    · have hlt : 1024 * E < 1024 * tol := hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
      exact ⟨hlt, by omega⟩
  · intro d2 h2 R2 heq hh2
    have h9' := h9 d2 h2 R2
    simp only [wrapAllVars, notLeFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h9'
    rcases h9' with hne | hno | ⟨w, hw⟩
    · exact False.elim (hne heq)
    · exact False.elim (hno (h2 - 1) (Nat.add_sub_of_le hh2))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro d2 R2 L hlt hL
    have h10' := h10 d2 R2 L
    simp only [wrapAllVars, notLtFormW, notLeFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h10'
    rcases h10' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (4 * R2 - d2 - 1) (by omega))
    · exact False.elim (hno2 (L - 1) (Nat.add_sub_of_le hL))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)

/-! ### Honest Conditional Mesoscopic Consumer Wiring into `D4AndE11BudgetInequalitiesRW` &
    `D4E11ActiveGuardFlatLiftRW` -/

def e11MesoscopicWithD4BudgetsForm : NNFForm :=
  .and e11MesoscopicConsumerFullForm d4AndE11BudgetsFullForm

theorem e11MesoscopicWithD4BudgetsForm_noShadowing :
    noShadowingNNF [] [] e11MesoscopicWithD4BudgetsForm = true :=
  noShadow_and e11MesoscopicConsumerFullForm_noShadowing certD4AndE11BudgetsFull_noShadowing

def certE11MesoscopicWithD4Budgets : CertRW [e11MesoscopicWithD4BudgetsForm] :=
  certAndIntro e11MesoscopicConsumerFullForm_noShadowing certD4AndE11BudgetsFull_noShadowing
    noShadowSeq_nil certE11MesoscopicConsumerFull certD4AndE11BudgetsFull

theorem certE11MesoscopicWithD4Budgets_sound (env : Env) :
    holdsNNF env e11MesoscopicConsumerFullForm ∧ holdsNNF env d4AndE11BudgetsFullForm := by
  have h := rwProof_sound_sequent certE11MesoscopicWithD4Budgets.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

/-- **Strictly Conditional Mesoscopic-Width Consumer Wiring on the `789`-Guard `08ae60bf` Flat Bank
    (`wireMesoscopicConsumerOnFlat789`):**
    Plugs ANY upstream mesoscopic S2b `CertRW [mesoS2bForm]` + `certE11MesoscopicConsumerFull`
    into `D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789 B`. Strictly conditional on `pMesoS2b`
    and `hFlat` (zero overclaim!). -/
def wireMesoscopicConsumerOnFlat789 (B : ActiveFlatBank789)
    (mesoS2bForm : NNFForm) (hMeso_ns : noShadowingNNF [] [] mesoS2bForm = true)
    (pMesoS2b : CertRW [mesoS2bForm]) :
    CertRW [.and (d4GeometryW123SupersetTarget B.flatBank)
                 (.and e11MesoscopicConsumerFullForm mesoS2bForm)] :=
  let hPair : noShadowingNNF [] [] (.and e11MesoscopicConsumerFullForm mesoS2bForm) = true :=
    noShadow_and e11MesoscopicConsumerFullForm_noShadowing hMeso_ns
  let pPair : CertRW [.and e11MesoscopicConsumerFullForm mesoS2bForm] :=
    certAndIntro e11MesoscopicConsumerFullForm_noShadowing hMeso_ns noShadowSeq_nil
      certE11MesoscopicConsumerFull pMesoS2b
  assembleD4OnFlat789WithColoring B (.and e11MesoscopicConsumerFullForm mesoS2bForm) hPair pPair

theorem wireMesoscopicConsumerOnFlat789_checkDomain (B : ActiveFlatBank789)
    (mesoS2bForm : NNFForm) (hMeso_ns : noShadowingNNF [] [] mesoS2bForm = true)
    (pMesoS2b : CertRW [mesoS2bForm]) :
    checkDomain (wireMesoscopicConsumerOnFlat789 B mesoS2bForm hMeso_ns pMesoS2b).1 :=
  (wireMesoscopicConsumerOnFlat789 B mesoS2bForm hMeso_ns pMesoS2b).2

theorem wireMesoscopicConsumerOnFlat789_rwLen_lt_2_36 (B : ActiveFlatBank789)
    (hsum : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000)
    (mesoS2bForm : NNFForm) (hMeso_ns : noShadowingNNF [] [] mesoS2bForm = true)
    (pMesoS2b : CertRW [mesoS2bForm])
    (hMeso_len : rwLen pMesoS2b.1 < 2 ^ 31) (hMeso_form : nnfLen mesoS2bForm ≤ 900000) :
    rwLen (wireMesoscopicConsumerOnFlat789 B mesoS2bForm hMeso_ns pMesoS2b).1 < 2 ^ 36 := by
  unfold wireMesoscopicConsumerOnFlat789
  apply assembleD4OnFlat789WithColoring_rwLen_lt_2_36 B hsum
  · have hA := certAndIntro_rwLen_bound e11MesoscopicConsumerFullForm_noShadowing hMeso_ns
      noShadowSeq_nil certE11MesoscopicConsumerFull pMesoS2b
    have hC := certE11MesoscopicConsumerFull_rwLen_lt_2_27
    have hL1 := nnfLen_mesoscopicConsumerFull_lt
    have hL2 : nnfLen (.and e11MesoscopicConsumerFullForm mesoS2bForm) ≤ 1 + 6600 + 900000 := by
      rw [nnfLen_and]; omega
    have hW0 : seqWidth [] = 2 := rfl
    omega
  · have hL1 := nnfLen_mesoscopicConsumerFull_lt
    rw [nnfLen_and]; omega

theorem wireMesoscopicConsumerOnFlat789_rwLen_lt_tower5 (B : ActiveFlatBank789)
    (hsum : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000)
    (mesoS2bForm : NNFForm) (hMeso_ns : noShadowingNNF [] [] mesoS2bForm = true)
    (pMesoS2b : CertRW [mesoS2bForm])
    (hMeso_len : rwLen pMesoS2b.1 < 2 ^ 31) (hMeso_form : nnfLen mesoS2bForm ≤ 900000) :
    rwLen (wireMesoscopicConsumerOnFlat789 B mesoS2bForm hMeso_ns pMesoS2b).1 < tower 5 :=
  Nat.lt_trans (wireMesoscopicConsumerOnFlat789_rwLen_lt_2_36 B hsum mesoS2bForm hMeso_ns pMesoS2b hMeso_len hMeso_form)
    (Nat.lt_trans (two_pow_strict_mono (by decide)) D4Geometry221ClausesRW.pow2_40_lt_tower5)

theorem wireMesoscopicConsumerOnFlat789_extract_nat (B : ActiveFlatBank789)
    (mesoS2bForm : NNFForm) (hMeso_ns : noShadowingNNF [] [] mesoS2bForm = true)
    (pMesoS2b : CertRW [mesoS2bForm]) (env : Env)
    (S : Nat → Prop) (hFlat : ∀ c ∈ B.flatBank, holdsNNF (envUpdateSet env 0 S) c) :
    holdsNNF (envUpdateSet env 0 S) D4GeometryArithBlockRW.w1ArithSummaryForm ∧
    holdsNNF env D4GeometryScanBlockRW.d4GeomW2ScanBlockForm ∧
    holdsNNF env D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm ∧
    holdsNNF env e11MesoscopicConsumerFullForm ∧
    holdsNNF env mesoS2bForm := by
  have ⟨hW123, hMeso, hS2b⟩ := assembleD4OnFlat789WithColoring_sound B
    (.and e11MesoscopicConsumerFullForm mesoS2bForm)
    (noShadow_and e11MesoscopicConsumerFullForm_noShadowing hMeso_ns)
    (certAndIntro e11MesoscopicConsumerFullForm_noShadowing hMeso_ns noShadowSeq_nil
      certE11MesoscopicConsumerFull pMesoS2b) env
  rcases hW123 with ⟨hW1Flat, hW2, hW3⟩
  exact ⟨holdsNNF_bankNNF_imp (envUpdateSet env 0 S) B.flatBank
      D4GeometryArithBlockRW.w1ArithSummaryForm (hW1Flat S) hFlat,
    hW2, hW3, hMeso, hS2b⟩

end ProtocolC.E11MesoscopicWidthConsumerRW
