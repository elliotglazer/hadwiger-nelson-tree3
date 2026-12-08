/-
  Protocol C — Route-2 `geoSound` (Rank `549` → `Tree3D4AllUnitPath.adjacent`),
  `D4GeometryPhysical` / `D4Geometry706Denial` Bank Inclusion, and
  `03b32cc9 → 600b9b9e → 2dfb5fe8` Cut-Chain Arithmetic Literal `CertRW` Module
  ==============================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.E11DisplacedCentreGlobalE1E3RW` ONLY —
  ZERO Mathlib, ZERO Lean meta-imports or metaprogramming extensions,
  standard core foundations `{propext, Classical.choice, Quot.sound}` only).

  Compiles the subtraction-free Peano Arithmetic & first-order laws underlying
  `D4NativePathFields.{pair, args, positive, geometry}`, `Tree3D4AllUnitPath.{all_real, adjacent}`,
  `D4GeometryPhysical.{adjacent_of_value, denial}`, `D4Geometry706Denial.denied`,
  and the `03b32cc9 → 600b9b9e → 2dfb5fe8` cut-chain budget hierarchy into ONE closed,
  `checkDomain`-certified, zero-shadowing (`noShadowingNNF [] [] = true`) `TargetCalculus.RWProof`
  (`CertRW`) certificate discharging `ringCtx` ONCE:

  0. **Part 0 — Pinned Read-Only SHA-256 Digests & Cut-Chain Constants:**
     - `Tree3D4AllUnitPath.lean` (`2957be71...`),
     - `Tree3D4GeometryPhysical.lean` (`dc5e4a8f...`),
     - `Tree3D4Geometry706Denial.lean` (`4038171b...`),
     - `Tree3D4GeometryValueAdjacent.lean` (`b94b4e7f...`),
     - `Tree3D4RegisteredFiniteTransition.lean` (`c37449d9...`),
     - `Tree3D4NativePathFields.lean` (`b273e2f1...`),
     - `Tree3D4SelectedCapReadings.lean` (`6c6737ea...`),
     - `Tree3D4SelectedDigitSources.lean` (`003f9285...`),
     - `Tree3D4GeometryGraphRealization.lean` (`9f2dea48...`),
     - `Tree3D4GeometryRead706.lean` (`660e01f2...`),
     - `D4_NATIVE_PATH_DENOTATION.md` (`cb6611f6...`),
     - `D4_COUNTED_FINITE_HORIZON.md` (`fddc9c8f...`),
     - Formula digests `03b32cc9...`, `2dfb5fe8...`, `d8002796...`, `c0039032...`, `b7b03238...`, `7c8e7c1d...`.

  1. **Part 1 — Rank-`549` Pairing & `Tree3D4AllUnitPath.adjacent` Laws (`ringCtx`):**
     - `certPairInjInRing` (`Tree3D4NativePathFields.lean:34–35, 45`):
       Full PA injectivity of `pair(a, b) = (a + b)^2 + a`:
       `∀ a b a' b', (a + b) * (a + b) + a = (a' + b') * (a' + b') + a' → a = a' ∧ b = b'`.
     - `certRank549Ne414InRing` (`Tree3D4NativePathFields.lean:43, 45`):
       Rank-`549` geometry vs rank-`414` positive-stage disjointness:
       `∀ x y, pair(549, x) ≠ pair(414, y)`.
     - `certAdjacentDvdChainInRing` (`Tree3D4AllUnitPath.lean:48–52`, `Tree3D4GeometryValueAdjacent.lean:18–23`):
       Positivity and divisibility chain:
       `∀ n d D q1 q2, 0 < d → d = n * q1 → D = d * q2 → 0 < n ∧ D = n * (q1 * q2)`.
     - `certAdjacentUnitCircleScaleInRing` (`Tree3D4AllUnitPath.lean:34–46`):
       Cleared-denominator unit-edge scaling:
       `∀ a b L k, a * a + b * b = L * L → (a * k) * (a * k) + (b * k) * (b * k) = (L * k) * (L * k)`.
     - `certAdjacentCapAndGridSideInRing` (`Tree3D4GeometryValueAdjacent.lean:27–30`, `Tree3D4AllUnitPath.lean:50–51`):
       Discrepancy cap reduction & fine-grid side-length identity:
       `∀ n D P C, P * C + 1 ≤ D * D → P * C ≤ D * D ∧ (2 * (n + 2)) * D = (2 * n + 4) * D`.

  2. **Part 2 — `D4GeometryPhysical` / `D4Geometry706Denial` Bank Inclusion & Cut-Chain Laws (`ringCtx`):**
     - `certF503MulOneFactorInRing` (`Tree3D4GeometryValueAdjacent.lean:13–17`):
       Indicator unit-product extraction: `∀ a b, a * b = 1 → a = 1 ∧ b = 1`.
     - `certBankInclusion704To706And799InRing` (`Tree3D4Geometry706Denial.lean:16`, `Tree3D4GeometryPhysical.lean:27`):
       `704`-clause cofinal bank embeds into both `706` and `799`: `∀ i, i < 704 → i < 706 ∧ i < 799`.
     - `certBankUnion799ArithmeticInRing` (`D4_NATIVE_PATH_DENOTATION.md:7`):
       `244 + 95 = 339 ∧ 244 + 460 = 704 ∧ 704 + 95 = 799`.
     - `certCutChainBudgetMonoInRing` (`D4_NATIVE_PATH_DENOTATION.md:11`, `D4_COUNTED_FINITE_HORIZON.md:17`):
       `∀ s, s < 102 → s < 672 ∧ s < 675`, paired with kernel `Nat` theorem
       `cut_chain_budget_bounds` (`600b9b9e < 2^93`, `2dfb5fe8 < 2^102`, `2^672 < 2^675 < tower 5`).

  3. **Part 3 — Master Closed Certificate `certE11GeoSoundRank549Full`,
     Algebraic `rwLen` Bound, Soundness & Direct `Nat` Extraction:**
     - Single closed `CertRW` discharging `ringCtx` ONCE (`rwLen < 2^25 < tower 5`).

  4. **Part 4 — Explicit Conditional Route-2 Boundary:**
     - Keeps Gate D (closed object-calculus compilation of `03b32cc9` `¬registeredRaster` under the
       `799`-clause bank) and global closed `exists_u_I_form` `CertRW` assembly strictly conditional/open.
-/
import ProtocolC.E11DisplacedCentreGlobalE1E3RW

namespace ProtocolC.E11GeoSoundRank549ToAdjacentRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.E11DisplacedCentreGlobalE1E3RW

/-! ## Part 0: Pinned Read-Only SHA-256 Digests & Cut-Chain Constants -/

def sha256Tree3D4AllUnitPathLean : String :=
  "2957be71a241a41c752256f11e0355bfdf3a065c173435b4bcf7beac746a3255"
def sha256Tree3D4GeometryPhysicalLean : String :=
  "dc5e4a8f09ca2c037454d15ee43f3c745a9eb670e02af302a91b1fdfde4ca6e8"
def sha256Tree3D4Geometry706DenialLean : String :=
  "4038171bf6825717bf3a808513818f50387a9d6790dc4fbdd4e8a85727d8a9fd"
def sha256Tree3D4GeometryValueAdjacentLean : String :=
  "b94b4e7f0740d604aa35987ec80c123591676c38f90f516bf5614627cb61cd08"
def sha256Tree3D4RegisteredFiniteTransitionLean : String :=
  "c37449d93e35cbf8ced613979715978ce860dd887983bc0bfc15f1b0ded6c703"
def sha256Tree3D4NativePathFieldsLean : String :=
  "b273e2f1b4fdf663671a511575d43fbd194c389a0563d9ead0b06bb7ad3c8781"
def sha256Tree3D4SelectedCapReadingsLean : String :=
  "6c6737ea52c20619209c176c82dd5b1570d4b88194994c30b12db18d4901d1dd"
def sha256Tree3D4SelectedDigitSourcesLean : String :=
  "003f92853eb74210289adfebf6684ac133b1bf070311a035a77e23ed9dc44499"
def sha256Tree3D4GeometryGraphRealizationLean : String :=
  "9f2dea48f71a20453be0bf428d66a7014d1da98441a9791b9b0449ac4b6e2797"
def sha256Tree3D4GeometryRead706Lean : String :=
  "660e01f2c9dfc0665f659e310c39a7990014b5bff94d31020ad9997565d4dd20"
def sha256D4NativePathDenotationMd : String :=
  "cb6611f645e78c90667ad1031d379f46708e9090fca3975615910da184d9b459"
def sha256D4CountedFiniteHorizonMd : String :=
  "fddc9c8f482f5a0e8d7efe725b5cbae1c2999ecf576a7f4b44f90094577b2326"

def sha256OriginalCanonicalPathFormula : String :=
  "b7b032384cb15a24190fa66bfe61384446eb4d081ce740cd9fca097fd433e504"
def sha256NegatedCanonicalPathFormula : String :=
  "7c8e7c1dd699324aef348c553ec5753bf6042e6dd220d155181b99caa0956d2a"
def sha256RegisteredRasterDenialFormula : String :=
  "03b32cc9135821a1d64d2aa40a0bc18a93f648470c9f3dfa1bab7688bc9ea4f1"
def sha256CountedFiniteHorizonImplicationFormula : String :=
  "2dfb5fe82fe6e8f255342e1e969dbf7ea21d67ac0acafc292846d866cd619a76"
def sha256SharedNormalizedDisjunctionFormula : String :=
  "d8002796a0ea3a6a8d9cbcd59718feb42e7683c7a74d4ecb4c4a9a8354da28cc"
def sha256CutoffMatrixFormula : String :=
  "c00390328c9ae452a88974e1255bcc6e175f42740192241ea8fd23381d5e1603"

/-- Exact cut-chain constants from `D4_NATIVE_PATH_DENOTATION.md:11` and
    `D4_COUNTED_FINITE_HORIZON.md:17, 20`. -/
def cut600b9b9eLocalNodes : Nat := 1026
def cut600b9b9eUnfoldedNodes : Nat := 12524292
def cut600b9b9eContext : Nat := 343
def cut600b9b9eMaxWidth : Nat := 5827612394
def cut600b9b9eOrderedCap : Nat := 6354041941208250448163389440
def cut600b9b9eOneSidedExp : Nat := 675

def cut2dfb5fe8AddedNodes : Nat := 2133
def cut2dfb5fe8UnfoldedSequents : Nat := 3122631256
def cut2dfb5fe8Context : Nat := 713
def cut2dfb5fe8MaxWidth : Nat := 1770686982
def cut2dfb5fe8OrderedCap : Nat := 4209001923649983615365470191616
def cut2dfb5fe8OneSidedExp : Nat := 672

def widthFiniteHorizonSource : Nat := 1151173663
def widthFiniteHorizonDisj : Nat := 1151173664
def widthFiniteHorizonImpl : Nat := 1151173665

/-- Exact kernel verification of the `600b9b9e` and `2dfb5fe8` cut-chain budget bounds
    and strict domination by `tower 5`. -/
theorem cut_chain_budget_bounds :
    cut600b9b9eOrderedCap < 2 ^ 93 ∧
    cut2dfb5fe8OrderedCap < 2 ^ 102 ∧
    widthFiniteHorizonSource + 1 = widthFiniteHorizonDisj ∧
    widthFiniteHorizonDisj + 1 = widthFiniteHorizonImpl ∧
    2 ^ 93 < 2 ^ 102 ∧
    2 ^ 102 < 2 ^ cut2dfb5fe8OneSidedExp ∧
    2 ^ cut2dfb5fe8OneSidedExp < 2 ^ cut600b9b9eOneSidedExp ∧
    2 ^ cut600b9b9eOneSidedExp < ProtocolC.ReceiptComposition.tower 5 := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · unfold cut600b9b9eOrderedCap; omega
  · unfold cut2dfb5fe8OrderedCap; omega
  · exact Nat.pow_lt_pow_right (by decide) (by decide)
  · exact Nat.pow_lt_pow_right (by decide) (by unfold cut2dfb5fe8OneSidedExp; decide)
  · exact Nat.pow_lt_pow_right (by decide) (by unfold cut2dfb5fe8OneSidedExp cut600b9b9eOneSidedExp; decide)
  · exact pow2_lt_tower5 (by unfold cut600b9b9eOneSidedExp; decide)

/-! ## Section 0: Compact Local `CertRW` Helpers -/

private def packOr2G {a b : NNFForm} {side : List NNFForm}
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

private def lit0G {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq s t :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (certLitTaut (.eq s t) rfl)

private def lit1G {φ : NNFForm} {s t : Term} {side : List NNFForm}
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

private def lit2G {φ1 φ2 : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ1 : noShadowingNNF [] [] φ1 = true) (hφ2 : noShadowingNNF [] [] φ2 = true)
    (hside : noShadowSeq side) :
    CertRW (.eq s t :: φ1 :: φ2 :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hφ1 (noShadowSeq_cons_of hφ2 (noShadowSeq_cons_of rfl hside))))
    (certLitTaut (.eq s t) rfl)

private def rContraAddSuccSelfG {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a w : Term} (hw : maxVarTerm w < 20)
    (hEq : CertRW (.eq (.add a (.succ w)) a :: side)) : CertRW side :=
  let h0 : CertRW (.eq (.add a (.succ w)) (.add a .zero) :: side) :=
    rTrans hside hEq (rSymm hside (rAddZeroR hside a))
  let hCanc : CertRW (.eq (.succ w) .zero :: side) :=
    rAddCancelL hside hr (by simp [maxVarTerm]; exact hw) (by decide) h0
  let hNe : CertRW (.neq (.succ w) .zero :: side) := rLift rfl hside (certSuccNonZero w)
  certCut (.eq (.succ w) .zero) hside hCanc hNe

private def rContraSuccEqZeroG {side : List NNFForm} (hside : noShadowSeq side)
    {w : Term} (hEq : CertRW (.eq (.succ w) .zero :: side)) : CertRW side :=
  certCut (.eq (.succ w) .zero) hside hEq (rLift rfl hside (certSuccNonZero w))

private def rSuccInjG {side : List NNFForm} (hside : noShadowSeq side)
    {a b : Term} (hEq : CertRW (.eq (.succ a) (.succ b) :: side)) :
    CertRW (.eq a b :: side) :=
  let sRes := NNFForm.eq a b :: side
  have hsRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let hEqW : CertRW (.eq (.succ a) (.succ b) :: sRes) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hsRes) hEq
  let hInj : CertRW (.neq (.succ a) (.succ b) :: sRes) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · cases ht2) (noShadowSeq_cons_of rfl hsRes) (certSuccInj a b)
  certCut (.eq (.succ a) (.succ b)) hsRes hEqW hInj

private theorem freeFor_zos20 (t : Term) (ht : maxVarTerm t < 20) :
    freeForTermNNF 20 t (.or (.eq (.var 20) .zero) (.ex 21 (.eq (.var 20) (.succ (.var 21))))) = true := by
  have h21 : 21 ∉ termVars t := fun hm => by
    have := termVars_le_maxVarTerm hm; omega
  simp [freeForTermNNF, freeVarsNNF, termVars, h21]

/-- Case split `t = 0` vs `t = S(v_w)` using `certZeroOrSucc20` inside any context `side`. -/
private def rZeroOrSuccAt {side : List NNFForm} (hside : noShadowSeq side)
    (t : Term) (ht : maxVarTerm t < 20) (w : Nat) (hw21 : w ≠ 21)
    (hw_t : w ∉ termVars t) (hw_side : ∀ q ∈ side, w ∉ freeVarsNNF q)
    (pZero : CertRW (.neq t .zero :: side))
    (pSucc : CertRW (.neq t (.succ (.var w)) :: side)) : CertRW side :=
  have h21_t : 21 ∉ termVars t := fun hm => by
    have := termVars_le_maxVarTerm hm; omega
  have hSub21 : substTerm 21 (.var w) t = t := substTerm_of_not_mem h21_t
  have hSub20 : substTerm 20 t (.var 20) = t := by simp [substTerm]
  let zosBody : NNFForm := .or (.eq (.var 20) .zero) (.ex 21 (.eq (.var 20) (.succ (.var 21))))
  let zosT : NNFForm := .or (.eq t .zero) (.ex 21 (.eq t (.succ (.var 21))))
  have hZosSub : substNNF 20 t zosBody = zosT := by
    simp [zosBody, zosT, substNNF, substTerm]
  have hZosNS : noShadowingNNF [] [] zosT = true := rfl
  let pTaut : CertRW [dualNNF (substNNF 20 t zosBody), substNNF 20 t zosBody] :=
    certCast (by rw [hZosSub]) (rwProof_alpha_tautology zosT rfl)
  let pZosT : CertRW [zosT] :=
    certCast (by rw [hZosSub])
      (certAllNumInstWithTaut t rfl (freeFor_zos20 t ht) pTaut certZeroOrSucc20)
  have hw_all : w ∉ freeVarsNNF (.all 21 (.neq t (.succ (.var 21)))) := by
    intro hm
    simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq] at hm
    rcases hm with ⟨hm1, _⟩
    rcases List.mem_append.mp hm1 with h1 | h2
    · exact hw_t h1
    · simp only [termVars, List.mem_singleton] at h2
      exact hw21 h2
  let pAll : CertRW (.all 21 (.neq t (.succ (.var 21))) :: side) :=
    mkAllNum 21 (.neq t (.succ (.var 21))) w rfl hw_side hw_all rfl hside
      (certCast (by simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte, hSub21]) pSucc)
  let pDual : CertRW (dualNNF zosT :: side) :=
    certAndIntro rfl rfl hside pZero pAll
  certCut (side := side) zosT hside (rLift rfl hside pZosT) pDual

/-- Case split `x ≤ y` (`x + v_w = y`) vs `y < x` (`y + S(v_w) = x`) using `rLeOrLt`
    with fresh witness `w` inside any context extending `ringCtx`. -/
private def rLeOrLtAt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (x y : Term) (hx : maxVarTerm x < 17) (hy : maxVarTerm y < 17)
    (w : Nat) (hw17 : w ≠ 17) (hw_x : w ∉ termVars x) (hw_y : w ∉ termVars y)
    (hw_side : ∀ q ∈ side, w ∉ freeVarsNNF q)
    (pLe : CertRW (.neq (.add x (.var w)) y :: side))
    (pLt : CertRW (.neq (.add y (.succ (.var w))) x :: side)) : CertRW side :=
  have h17_x : 17 ∉ termVars x := fun hm => by have := termVars_le_maxVarTerm hm; omega
  have h17_y : 17 ∉ termVars y := fun hm => by have := termVars_le_maxVarTerm hm; omega
  have hSubX : substTerm 17 (.var w) x = x := substTerm_of_not_mem h17_x
  have hSubY : substTerm 17 (.var w) y = y := substTerm_of_not_mem h17_y
  have hw_f1 : w ∉ freeVarsNNF (notLeFormW 17 x y) := by
    intro hm
    simp only [freeVarsNNF, termVars, List.mem_filter, List.mem_append,
      List.mem_singleton, bne_iff_ne, ne_eq] at hm
    rcases hm with ⟨(h1 | h2) | h3, _⟩
    · exact hw_x h1
    · exact hw17 h2
    · exact hw_y h3
  have hw_f2 : w ∉ freeVarsNNF (notLtFormW 17 y x) := by
    intro hm
    simp only [freeVarsNNF, termVars, List.mem_filter, List.mem_append,
      List.mem_singleton, bne_iff_ne, ne_eq] at hm
    rcases hm with ⟨(h1 | h2) | h3, _⟩
    · exact hw_y h1
    · exact hw17 h2
    · exact hw_x h3
  let pAll1 : CertRW (notLeFormW 17 x y :: side) :=
    mkAllNum 17 (.neq (.add x (.var 17)) y) w rfl hw_side hw_f1 rfl hside
      (certCast (by simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte, hSubX, hSubY]) pLe)
  let pAll2 : CertRW (notLtFormW 17 y x :: side) :=
    mkAllNum 17 (.neq (.add y (.succ (.var 17))) x) w rfl hw_side hw_f2 rfl hside
      (certCast (by simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte, hSubX, hSubY]) pLt)
  let pAll1W : CertRW (notLeFormW 17 x y :: ltFormW 17 y x :: side) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pAll1
  let pCut1 : CertRW (ltFormW 17 y x :: side) :=
    certCut (leFormW 17 x y) (noShadowSeq_cons_of rfl hside)
      (rLeOrLt hside hr x y hx hy) pAll1W
  certCut (side := side) (ltFormW 17 y x) hside pCut1 pAll2

/-- From `a + b = 0`, derive `a = 0` inside any context extending `ringCtx`. -/
private def rAddEqZeroLeftG {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a b : Term} (ha : maxVarTerm a < 16) (_hb : maxVarTerm b < 16)
    (hw_side : ∀ q ∈ side, 16 ∉ freeVarsNNF q)
    (hEq : CertRW (.eq (.add a b) .zero :: side)) : CertRW (.eq a .zero :: side) :=
  let sRes := NNFForm.eq a .zero :: side
  have hsRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  have h16_a : 16 ∉ termVars a := fun hm => by have := termVars_le_maxVarTerm hm; omega
  have h16_sRes : ∀ q ∈ sRes, 16 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · intro hm
      simp only [freeVarsNNF, termVars, List.append_nil] at hm
      exact h16_a hm
    · exact hw_side q ht
  let pZero : CertRW (.neq a .zero :: sRes) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · cases ht2) (noShadowSeq_cons_of rfl hsRes) (certLitTaut (.eq a .zero) rfl)
  let sSucc := NNFForm.neq a (.succ (.var 16)) :: sRes
  have hsSucc : noShadowSeq sSucc := noShadowSeq_cons_of rfl hsRes
  have hrSucc : HasRing sSucc := hasRing_cons (hasRing_cons hr)
  let haS : CertRW (.eq a (.succ (.var 16)) :: sSucc) := lit0G hsRes
  let hEqW : CertRW (.eq (.add a b) .zero :: sSucc) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl hsSucc) hEq
  let hS0 : CertRW (.eq (.succ (.add (.var 16) b)) .zero :: sSucc) :=
    rTrans hsSucc (rSymm hsSucc (rAddSuccL hsSucc hrSucc (.var 16) b (by decide)))
      (rTrans hsSucc (rAddCongL hsSucc b (rSymm hsSucc haS)) hEqW)
  let pSucc : CertRW sSucc := rContraSuccEqZeroG hsSucc hS0
  rZeroOrSuccAt hsRes a (by omega) 16 (by decide) h16_a h16_sRes pZero pSucc

private def pack1AllImpliesG (vs : List Nat) (hnd : vs.Nodup)
    (a1 b1 : Term) (concl : NNFForm)
    (hConclNS : noShadowingNNF [] [] concl = true)
    (hAllNS : noShadowingNNF vs [] (.or (.all 13 (.neq a1 b1)) concl) = true)
    (h13_c : 13 ∉ freeVarsNNF concl)
    (pBody : CertRW (.neq a1 b1 :: concl :: ringCtx)) :
    CertRW (wrapAllVars vs (.or (.all 13 (.neq a1 b1)) concl) :: ringCtx) :=
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of hConclNS noShadowSeq_ringCtx
  have h13_s0 : ∀ q ∈ s0, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · exact h13_c
    · exact ringCtx_freeVars_nil q ht 13
  let pAll13 : CertRW (.all 13 (.neq a1 b1) :: s0) :=
    mkAllNum 13 (.neq a1 b1) 13 (freeForTermNNF_self 13 _) h13_s0
      (by simp [freeVarsNNF]) rfl hs0 (certCast (by rw [substNNF_self]) pBody)
  rWrapAllVars vs _ hnd hAllNS (packOr2G rfl hConclNS noShadowSeq_ringCtx pAll13)

private def pack1EqImpliesG (vs : List Nat) (hnd : vs.Nodup)
    (a1 b1 : Term) (concl : NNFForm)
    (hConclNS : noShadowingNNF [] [] concl = true)
    (hAllNS : noShadowingNNF vs [] (.or (.neq a1 b1) concl) = true)
    (pBody : CertRW (.neq a1 b1 :: concl :: ringCtx)) :
    CertRW (wrapAllVars vs (.or (.neq a1 b1) concl) :: ringCtx) :=
  rWrapAllVars vs _ hnd hAllNS (packOr2G rfl hConclNS noShadowSeq_ringCtx pBody)

/-! ## Part 1: Rank-`549` Pairing & `Tree3D4AllUnitPath.adjacent` Laws (`ringCtx`) -/

/-- Literal `TargetCalculus.Term` encoding of `D4NativePathFields.pair a b = (a + b) * (a + b) + a`
    (`Tree3D4NativePathFields.lean:34`). -/
def pairT (a b : Term) : Term :=
  .add (.mul (.add a b) (.add a b)) a

/-- Literal `TargetCalculus.Term` encoding of `D4NativePathFields.args n d w D v`
    (`Tree3D4NativePathFields.lean:35`). -/
def argsT (n d w D v : Term) : Term :=
  pairT (pairT n d) (pairT w (pairT D v))

/-- Helper: if `(a + b) + S(k) = a' + b'` and `pairT a b = pairT a' b'`, derive a contradiction. -/
private def rPairSumLtContra {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a b a' b' k : Term}
    (ha : maxVarTerm a < 17) (hb : maxVarTerm b < 17)
    (ha' : maxVarTerm a' < 17) (hb' : maxVarTerm b' < 17) (hk : maxVarTerm k < 17)
    (hLt : CertRW (.eq (.add (.add a b) (.succ k)) (.add a' b') :: side))
    (hEqP : CertRW (.eq (pairT a b) (pairT a' b') :: side)) : CertRW side :=
  let s := Term.add a b
  let s' := Term.add a' b'
  have hs : maxVarTerm s < 20 := by simp [s, maxVarTerm]; omega
  have hs' : maxVarTerm s' < 20 := by simp [s', maxVarTerm]; omega
  have hSs : maxVarTerm (.succ s) < 20 := by simp [s, maxVarTerm]; omega
  have hk20 : maxVarTerm k < 20 := by omega
  have ha20 : maxVarTerm a < 20 := by omega
  have hb20 : maxVarTerm b < 20 := by omega
  have ha'20 : maxVarTerm a' < 20 := by omega
  have hss20 : maxVarTerm (.mul s s) < 20 := by simp [maxVarTerm]; omega
  -- Step 1: `S(s) + k = s'`
  let hSsk : CertRW (.eq (.add (.succ s) k) s' :: side) :=
    rTrans hside (rAddSuccL hside hr s k hs)
      (rTrans hside (rSymm hside (rAddSuccR hside s k)) hLt)
  -- Step 2: `S(s) * S(s) = pairT a b + S(b + s)`
  -- `S(s) * S(s) = S(s) * s + S(s) = (s * s + s) + S(s) = S((s * s + s) + s)`
  -- and `(s * s + s) + s = ((s * s + a) + b) + s = (s * s + a) + (b + s)`
  let hSq1 : CertRW (.eq (.mul (.succ s) (.succ s)) (.succ (.add (.add (.mul s s) s) s)) :: side) :=
    rTrans hside (rMulSuccR hside (.succ s) s)
      (rTrans hside (rAddCongL hside (.succ s) (rMulSuccL hside hr s s hs))
        (rAddSuccR hside (.add (.mul s s) s) s))
  let hInner : CertRW (.eq (.add (.add (.mul s s) s) s) (.add (pairT a b) (.add b s)) :: side) :=
    rTrans hside (rAddCongL hside s (rSymm hside (rAddAssoc hside hr (.mul s s) a b hss20 ha20)))
      (rAddAssoc hside hr (pairT a b) b s (by simp [pairT, maxVarTerm]; omega) hb20)
  let hSqS : CertRW (.eq (.mul (.succ s) (.succ s)) (.add (pairT a b) (.succ (.add b s))) :: side) :=
    rTrans hside hSq1
      (rTrans hside (rSuccCong hside hInner)
        (rSymm hside (rAddSuccR hside (pairT a b) (.add b s))))
  -- Step 3: `s' * s' = S(s) * S(s) + (S(s) * k + k * s')`
  let tail1 := Term.add (.mul (.succ s) k) (.mul k s')
  have ht1 : maxVarTerm tail1 < 20 := by simp [tail1, maxVarTerm]; omega
  let hSqS' : CertRW (.eq (.mul s' s') (.add (.mul (.succ s) (.succ s)) tail1) :: side) :=
    rTrans hside (rMulCongL hside s' (rSymm hside hSsk))
      (rTrans hside (rMulRDist hside hr (.succ s) k s' hSs hk20 hs')
        (rTrans hside
          (rAddCongL hside (.mul k s')
            (rTrans hside (rMulCongR hside (.succ s) (rSymm hside hSsk))
              (rMulLDist hside hr (.succ s) (.succ s) k hSs hSs)))
          (rAddAssoc hside hr (.mul (.succ s) (.succ s)) (.mul (.succ s) k) (.mul k s')
            (by simp [maxVarTerm]; omega)
            (by simp [maxVarTerm]; omega))))
  -- Step 4: `pairT a' b' = pairT a b + S((b + s) + (tail1 + a'))`
  let tail2 := Term.add tail1 a'
  have ht2 : maxVarTerm tail2 < 20 := by simp [tail2, maxVarTerm]; omega
  let R := Term.add (.add b s) tail2
  have hR20 : maxVarTerm R < 20 := by simp [R, maxVarTerm]; omega
  let hExpand : CertRW (.eq (pairT a' b') (.add (pairT a b) (.succ R)) :: side) :=
    rTrans hside (rAddCongL hside a' hSqS')
      (rTrans hside (rAddAssoc hside hr (.mul (.succ s) (.succ s)) tail1 a'
          (by simp [maxVarTerm]; omega) ht1)
        (rTrans hside (rAddCongL hside tail2 hSqS)
          (rTrans hside (rAddAssoc hside hr (pairT a b) (.succ (.add b s)) tail2
              (by simp [pairT, maxVarTerm]; omega) (by simp [maxVarTerm]; omega))
            (rAddCongR hside (pairT a b) (rAddSuccL hside hr (.add b s) tail2 (by simp [maxVarTerm]; omega))))))
  let hSelf : CertRW (.eq (.add (pairT a b) (.succ R)) (pairT a b) :: side) :=
    rTrans hside (rSymm hside hExpand) (rSymm hside hEqP)
  rContraAddSuccSelfG hside hr hR20 hSelf

/-- Reusable `pair` injectivity body inside any context extending `ringCtx`:
    given `pairT a b = pairT a' b'`, derives `a = a' ∧ b = b'`. -/
private def rPairInjDerive {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a b a' b' : Term}
    (ha : maxVarTerm a < 14) (hb : maxVarTerm b < 14)
    (ha' : maxVarTerm a' < 14) (hb' : maxVarTerm b' < 14)
    (h15_side : ∀ q ∈ side, 15 ∉ freeVarsNNF q)
    (h16_side : ∀ q ∈ side, 16 ∉ freeVarsNNF q)
    (hEqP : CertRW (.eq (pairT a b) (pairT a' b') :: side)) :
    CertRW (.and (.eq a a') (.eq b b') :: side) :=
  let s := Term.add a b
  let s' := Term.add a' b'
  let concl := NNFForm.and (.eq a a') (.eq b b')
  let sRes := concl :: side
  have hsRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  have hrRes : HasRing sRes := hasRing_cons hr
  have h15_s : 15 ∉ termVars s := fun hm => by
    have := termVars_le_maxVarTerm hm; simp [s, maxVarTerm] at this; omega
  have h15_s' : 15 ∉ termVars s' := fun hm => by
    have := termVars_le_maxVarTerm hm; simp [s', maxVarTerm] at this; omega
  have h15_concl : 15 ∉ freeVarsNNF concl := by
    intro hm
    simp only [concl, freeVarsNNF, List.mem_append] at hm
    rcases hm with (h1 | h2) | (h3 | h4)
    · have := termVars_le_maxVarTerm h1; omega
    · have := termVars_le_maxVarTerm h2; omega
    · have := termVars_le_maxVarTerm h3; omega
    · have := termVars_le_maxVarTerm h4; omega
  have h15_sRes : ∀ q ∈ sRes, 15 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · exact h15_concl
    · exact h15_side q ht
  have h16_concl : 16 ∉ freeVarsNNF concl := by
    intro hm
    simp only [concl, freeVarsNNF, List.mem_append] at hm
    rcases hm with (h1 | h2) | (h3 | h4)
    · have := termVars_le_maxVarTerm h1; omega
    · have := termVars_le_maxVarTerm h2; omega
    · have := termVars_le_maxVarTerm h3; omega
    · have := termVars_le_maxVarTerm h4; omega
  let hEqPW : CertRW (.eq (pairT a b) (pairT a' b') :: sRes) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hsRes) hEqP
  -- Branch 2: `s' + S(v15) = s` -> contradiction via `rPairSumLtContra`
  let sLt := NNFForm.neq (.add s' (.succ (.var 15))) s :: sRes
  have hsLt : noShadowSeq sLt := noShadowSeq_cons_of rfl hsRes
  have hrLt : HasRing sLt := hasRing_cons hrRes
  let hLtHyp : CertRW (.eq (.add s' (.succ (.var 15))) s :: sLt) := lit0G hsRes
  let hEqPLt : CertRW (.eq (pairT a' b') (pairT a b) :: sLt) :=
    rSymm hsLt (certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hsLt) hEqPW)
  let pBranchLt : CertRW sLt :=
    rPairSumLtContra hsLt hrLt (by omega) (by omega) (by omega) (by omega) (by decide) hLtHyp hEqPLt
  -- Branch 1: `s + v15 = s'` -> split `v15 = 0` vs `v15 = S(v16)`
  let sLe := NNFForm.neq (.add s (.var 15)) s' :: sRes
  have hsLe : noShadowSeq sLe := noShadowSeq_cons_of rfl hsRes
  have hrLe : HasRing sLe := hasRing_cons hrRes
  have h16_sLe : ∀ q ∈ sLe, 16 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · intro hm
      simp only [s, s', freeVarsNNF, termVars, List.mem_append, List.mem_singleton] at hm
      rcases hm with ((h1 | h2) | h3) | (h4 | h5)
      · have := termVars_le_maxVarTerm h1; omega
      · have := termVars_le_maxVarTerm h2; omega
      · omega
      · have := termVars_le_maxVarTerm h4; omega
      · have := termVars_le_maxVarTerm h5; omega
    · rcases List.mem_cons.mp hq1 with rfl | ht
      · exact h16_concl
      · exact h16_side q ht
  -- Subbranch 1b: `v15 = S(v16)` -> contradiction via `rPairSumLtContra`
  let sLeS := NNFForm.neq (.var 15) (.succ (.var 16)) :: sLe
  have hsLeS : noShadowSeq sLeS := noShadowSeq_cons_of rfl hsLe
  have hrLeS : HasRing sLeS := hasRing_cons hrLe
  let hv15S : CertRW (.eq (.var 15) (.succ (.var 16)) :: sLeS) := lit0G hsLe
  let hLeHypS : CertRW (.eq (.add s (.var 15)) s' :: sLeS) := lit1G rfl hsRes
  let hLtS : CertRW (.eq (.add s (.succ (.var 16))) s' :: sLeS) :=
    rTrans hsLeS (rAddCongR hsLeS s (rSymm hsLeS hv15S)) hLeHypS
  let hEqPS : CertRW (.eq (pairT a b) (pairT a' b') :: sLeS) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl hsLeS) hEqPW
  let pSubSucc : CertRW sLeS :=
    rPairSumLtContra hsLeS hrLeS (by omega) (by omega) (by omega) (by omega) (by decide) hLtS hEqPS
  -- Subbranch 1a: `v15 = 0` -> `s = s'` -> `a = a' ∧ b = b'`
  let sLe0 := NNFForm.neq (.var 15) .zero :: sLe
  have hsLe0 : noShadowSeq sLe0 := noShadowSeq_cons_of rfl hsLe
  have hrLe0 : HasRing sLe0 := hasRing_cons hrLe
  let hv150 : CertRW (.eq (.var 15) .zero :: sLe0) := lit0G hsLe
  let hLeHyp0 : CertRW (.eq (.add s (.var 15)) s' :: sLe0) := lit1G rfl hsRes
  let hEqP0 : CertRW (.eq (pairT a b) (pairT a' b') :: sLe0) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl hsLe0) hEqPW
  let hSS' : CertRW (.eq s s' :: sLe0) :=
    rTrans hsLe0 (rSymm hsLe0 (rAddZeroR hsLe0 s))
      (rTrans hsLe0 (rAddCongR hsLe0 s (rSymm hsLe0 hv150)) hLeHyp0)
  let hSqEq : CertRW (.eq (.mul s s) (.mul s' s') :: sLe0) :=
    rMulCong hsLe0 hSS' hSS'
  let hSqAdd : CertRW (.eq (.add (.mul s s) a) (.add (.mul s s) a') :: sLe0) :=
    rTrans hsLe0 hEqP0 (rAddCongL hsLe0 a' (rSymm hsLe0 hSqEq))
  let hAA' : CertRW (.eq a a' :: sLe0) :=
    rAddCancelL hsLe0 hrLe0 (by omega) (by omega) hSqAdd
  let hSumAdd : CertRW (.eq (.add a b) (.add a b') :: sLe0) :=
    rTrans hsLe0 hSS' (rAddCongL hsLe0 b' (rSymm hsLe0 hAA'))
  let hBB' : CertRW (.eq b b' :: sLe0) :=
    rAddCancelL hsLe0 hrLe0 (by omega) (by omega) hSumAdd
  let pSubZero : CertRW sLe0 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hsLe0 (certAndIntro rfl rfl hsLe0 hAA' hBB')
  let pBranchLe : CertRW sLe :=
    rZeroOrSuccAt hsLe (.var 15) (by decide) 16 (by decide) (by simp [termVars]) h16_sLe pSubZero pSubSucc
  rLeOrLtAt hsRes hrRes s s' (by simp [s, maxVarTerm]; omega) (by simp [s', maxVarTerm]; omega)
    15 (by decide) h15_s h15_s' h15_sRes pBranchLe pBranchLt

/-- **Law 1 (`Tree3D4NativePathFields.lean:34–35, 45`, full PA `pair` injectivity):**
    `∀ a b a' b', (a + b) * (a + b) + a = (a' + b') * (a' + b') + a' → a = a' ∧ b = b'`. -/
def pairInjForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3]
    (.or (.neq (pairT (.var 0) (.var 1)) (pairT (.var 2) (.var 3)))
      (.and (.eq (.var 0) (.var 2)) (.eq (.var 1) (.var 3))))

def certPairInjInRing : CertRW (pairInjForm :: ringCtx) :=
  let a := Term.var 0
  let b := Term.var 1
  let a' := Term.var 2
  let b' := Term.var 3
  let concl := NNFForm.and (.eq a a') (.eq b b')
  let s1 := NNFForm.neq (pairT a b) (pairT a' b') :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr1 : HasRing s1 := hasRing_cons hasRing_self
  have h15_s1 : ∀ q ∈ s1, 15 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [pairT, a, b, a', b', freeVarsNNF, termVars]
    · exact ringCtx_freeVars_nil q ht 15
  have h16_s1 : ∀ q ∈ s1, 16 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [pairT, a, b, a', b', freeVarsNNF, termVars]
    · exact ringCtx_freeVars_nil q ht 16
  let hEqP : CertRW (.eq (pairT a b) (pairT a' b') :: s1) := lit0G noShadowSeq_ringCtx
  let pDer : CertRW (concl :: s1) :=
    rPairInjDerive hs1 hr1 (by decide) (by decide) (by decide) (by decide) h15_s1 h16_s1 hEqP
  let pBody : CertRW (.neq (pairT a b) (pairT a' b') :: concl :: ringCtx) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pDer
  pack1EqImpliesG [0, 1, 2, 3] (by decide) (pairT a b) (pairT a' b') concl rfl rfl pBody

/-- **Law 2 (`Tree3D4NativePathFields.lean:43, 45`, rank-`549` vs rank-`414` tag separation):**
    `∀ x y, pair(549, x) ≠ pair(414, y)`. -/
def rank549Ne414Form : NNFForm :=
  wrapAllVars [0, 1]
    (.neq (pairT (binTerm 549) (.var 0)) (pairT (binTerm 414) (.var 1)))

def certRank549Ne414InRing : CertRW (rank549Ne414Form :: ringCtx) :=
  let c549 := binTerm 549
  let c414 := binTerm 414
  let c134 := binTerm 134
  let x := Term.var 0
  let y := Term.var 1
  let s1 := NNFForm.neq (pairT c549 x) (pairT c414 y) :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr1 : HasRing s1 := hasRing_cons hasRing_self
  have h549 : maxVarTerm c549 < 14 := by rw [maxVarTerm_binTerm]; decide
  have h414 : maxVarTerm c414 < 14 := by rw [maxVarTerm_binTerm]; decide
  have h134 : maxVarTerm c134 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h15_s1 : ∀ q ∈ s1, 15 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [pairT, c549, c414, x, y, freeVarsNNF, termVars, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 15
  have h16_s1 : ∀ q ∈ s1, 16 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [pairT, c549, c414, x, y, freeVarsNNF, termVars, termVars_binTerm]
    · exact ringCtx_freeVars_nil q ht 16
  let hEqP : CertRW (.eq (pairT c549 x) (pairT c414 y) :: s1) := lit0G noShadowSeq_ringCtx
  let pBoth : CertRW (.and (.eq c549 c414) (.eq x y) :: s1) :=
    rPairInjDerive hs1 hr1 h549 (by decide) h414 (by decide) h15_s1 h16_s1 hEqP
  -- From `549 = 414`, derive contradiction via `414 + S(134) = 414 + 135 = 549 = 414`!
  let sC := NNFForm.neq c549 c414 :: s1
  have hsC : noShadowSeq sC := noShadowSeq_cons_of rfl hs1
  have hrC : HasRing sC := hasRing_cons hr1
  let hEqTags : CertRW (.eq c549 c414 :: sC) := lit0G hs1
  let hOneEq : CertRW (.eq (.succ .zero) (binTerm 1) :: sC) := rRefl hsC (binTerm 1)
  let hS134 : CertRW (.eq (.succ c134) (binTerm 135) :: sC) :=
    rTrans hsC (rSymm hsC (rSuccCong hsC (rAddZeroR hsC c134)))
      (rTrans hsC (rSymm hsC (rAddSuccR hsC c134 .zero))
        (rTrans hsC (rAddCongR hsC c134 hOneEq)
          (certBinAdd hsC hrC 134 1)))
  let h414Self : CertRW (.eq (.add c414 (.succ c134)) c414 :: sC) :=
    rTrans hsC (rAddCongR hsC c414 hS134)
      (rTrans hsC (certBinAdd hsC hrC 414 135) hEqTags)
  let pContraC : CertRW sC := rContraAddSuccSelfG hsC hrC h134 h414Self
  let pOrContra : CertRW (.or (.neq c549 c414) (.neq x y) :: s1) :=
    certOrIntroLeft (.neq c549 c414) (.neq x y) rfl rfl hs1 pContraC
  let pBody : CertRW s1 :=
    certCut (.and (.eq c549 c414) (.eq x y)) hs1 pBoth pOrContra
  rWrapAllVars [0, 1] _ (by decide) rfl pBody

/-- **Law 3 (`Tree3D4AllUnitPath.lean:48–52`, `Tree3D4GeometryValueAdjacent.lean:18–23`):**
    Positivity and divisibility chain in `Tree3D4AllUnitPath.adjacent`:
    `∀ n d D q1 q2, 0 < d → d = n * q1 → D = d * q2 → 0 < n ∧ D = n * (q1 * q2)`. -/
def adjacentDvdChainForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4]
    (.or (notLtFormW 13 .zero (.var 1))
      (.or (.neq (.var 1) (.mul (.var 0) (.var 3)))
        (.or (.neq (.var 2) (.mul (.var 1) (.var 4)))
          (.and (ltFormW 15 .zero (.var 0))
            (.eq (.var 2) (.mul (.var 0) (.mul (.var 3) (.var 4))))))))

def certAdjacentDvdChainInRing : CertRW (adjacentDvdChainForm :: ringCtx) :=
  let n := Term.var 0
  let d := Term.var 1
  let D := Term.var 2
  let q1 := Term.var 3
  let q2 := Term.var 4
  let concl := NNFForm.and (ltFormW 15 .zero n) (.eq D (.mul n (.mul q1 q2)))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := NNFForm.neq (.add .zero (.succ (.var 13))) d :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := NNFForm.neq d (.mul n q1) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let s3 := NNFForm.neq D (.mul d q2) :: s2
  have hs3 : noShadowSeq s3 := noShadowSeq_cons_of rfl hs2
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  -- First conjunct: `0 < n` via `rZeroOrSuccAt` on `n` with witness `16`
  have h16_s3 : ∀ q ∈ s3, 16 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [D, d, q2, freeVarsNNF, termVars]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [d, n, q1, freeVarsNNF, termVars]
      · rcases List.mem_cons.mp hq2 with rfl | hq3
        · simp [d, freeVarsNNF, termVars]
        · rcases List.mem_cons.mp hq3 with rfl | ht
          · simp [concl, n, D, q1, q2, freeVarsNNF, termVars]
          · exact ringCtx_freeVars_nil q ht 16
  let sLtN := ltFormW 15 .zero n :: s3
  have hsLtN : noShadowSeq sLtN := noShadowSeq_cons_of rfl hs3
  have h16_sLtN : ∀ q ∈ sLtN, 16 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [n, freeVarsNNF, termVars]
    · exact h16_s3 q ht
  -- Branch `n = 0`: `d = 0 * q1 = 0`, contradicting `0 + S(v13) = d`
  let sN0 := NNFForm.neq n .zero :: sLtN
  have hsN0 : noShadowSeq sN0 := noShadowSeq_cons_of rfl hsLtN
  have hrN0 : HasRing sN0 := hasRing_cons (hasRing_cons hr3)
  let hn0 : CertRW (.eq n .zero :: sN0) := lit0G hsLtN
  let hdMul0 : CertRW (.eq d (.mul n q1) :: sN0) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl hsN0) (lit1G rfl hs1)
  let hdPos0 : CertRW (.eq (.add .zero (.succ (.var 13))) d :: sN0) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl hsN0) (lit2G rfl rfl hs0)
  let hS13Zero : CertRW (.eq (.succ (.var 13)) .zero :: sN0) :=
    rTrans hsN0 (rSymm hsN0 (rAddZeroL hsN0 hrN0 (.succ (.var 13))))
      (rTrans hsN0 hdPos0
        (rTrans hsN0 hdMul0
          (rTrans hsN0 (rMulCongL hsN0 q1 hn0) (rMulZeroL hsN0 hrN0 q1))))
  let pN0 : CertRW sN0 := rContraSuccEqZeroG hsN0 hS13Zero
  -- Branch `n = S(v16)`: `0 + S(v16) = n`, witnessing `ltFormW 15 0 n`
  let sNS := NNFForm.neq n (.succ (.var 16)) :: sLtN
  have hsNS : noShadowSeq sNS := noShadowSeq_cons_of rfl hsLtN
  have hrNS : HasRing sNS := hasRing_cons (hasRing_cons hr3)
  let hnS : CertRW (.eq n (.succ (.var 16)) :: sNS) := lit0G hsLtN
  let h0S : CertRW (.eq (.add .zero (.succ (.var 16))) n :: sNS) :=
    rTrans hsNS (rAddZeroL hsNS hrNS (.succ (.var 16))) (rSymm hsNS hnS)
  let pNS : CertRW sNS :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hsNS
      (mkExNum 15 (.eq (.add .zero (.succ (.var 15))) n) (.var 16) rfl rfl hsNS (certCast rfl h0S))
  let pLtN : CertRW sLtN :=
    rZeroOrSuccAt hsLtN n (by decide) 16 (by decide) (by simp [n, termVars]) h16_sLtN pN0 pNS
  -- Second conjunct: `D = d * q2 = (n * q1) * q2 = n * (q1 * q2)`
  let hDq : CertRW (.eq D (.mul d q2) :: s3) := lit0G hs2
  let hdq : CertRW (.eq d (.mul n q1) :: s3) := lit1G rfl hs1
  let pDvd : CertRW (.eq D (.mul n (.mul q1 q2)) :: s3) :=
    rTrans hs3 hDq (rTrans hs3 (rMulCongL hs3 q2 hdq) (rMulAssoc hs3 hr3 n q1 q2 (by decide) (by decide)))
  let pConcl : CertRW s3 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact ht) hs3 (certAndIntro rfl rfl hs3 pLtN pDvd)
  -- Pack `D ≠ d*q2 ∨ concl`, then `d ≠ n*q1 ∨ (...)`, then `notLtFormW 13 0 d ∨ (...)`
  let fOr2 := NNFForm.or (.neq D (.mul d q2)) concl
  let pPack3 : CertRW (fOr2 :: .neq d (.mul n q1) :: .neq (.add .zero (.succ (.var 13))) d :: ringCtx) :=
    packOr2G rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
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
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))))
        pConcl)
  let fOr1 := NNFForm.or (.neq d (.mul n q1)) fOr2
  let pPack2 : CertRW (fOr1 :: .neq (.add .zero (.succ (.var 13))) d :: ringCtx) :=
    packOr2G rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
        pPack3)
  let pPack1 : CertRW (.neq (.add .zero (.succ (.var 13))) d :: fOr1 :: ringCtx) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pPack2
  pack1AllImpliesG [0, 1, 2, 3, 4] (by decide)
    (.add .zero (.succ (.var 13))) d fOr1 rfl rfl
    (by simp [fOr1, fOr2, concl, n, d, D, q1, q2, freeVarsNNF, termVars]) pPack1

/-- **Law 4 (`Tree3D4AllUnitPath.lean:34–46`, cleared-denominator rational unit-edge scaling):**
    `∀ a b L k, a * a + b * b = L * L → (a * k) * (a * k) + (b * k) * (b * k) = (L * k) * (L * k)`. -/
def adjacentUnitCircleScaleForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3]
    (.or (.neq (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2)))
      (.eq (.add (.mul (.mul (.var 0) (.var 3)) (.mul (.var 0) (.var 3)))
                 (.mul (.mul (.var 1) (.var 3)) (.mul (.var 1) (.var 3))))
           (.mul (.mul (.var 2) (.var 3)) (.mul (.var 2) (.var 3)))))

private def rMulSqDist {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (u k : Term) (hu : maxVarTerm u < 20) (hk : maxVarTerm k < 20) :
    CertRW (.eq (.mul (.mul u k) (.mul u k)) (.mul (.mul u u) (.mul k k)) :: side) :=
  -- `(u * k) * (u * k) = u * (k * (u * k)) = u * (u * (k * k)) = (u * u) * (k * k)`
  rTrans hside (rMulAssoc hside hr u k (.mul u k) hu hk)
    (rTrans hside (rMulCongR hside u (rMulLeftComm hside hr k u k hk hu))
      (rSymm hside (rMulAssoc hside hr u u (.mul k k) hu hu)))

def certAdjacentUnitCircleScaleInRing : CertRW (adjacentUnitCircleScaleForm :: ringCtx) :=
  let a := Term.var 0
  let b := Term.var 1
  let L := Term.var 2
  let k := Term.var 3
  let hypL := Term.add (.mul a a) (.mul b b)
  let hypR := Term.mul L L
  let lhs := Term.add (.mul (.mul a k) (.mul a k)) (.mul (.mul b k) (.mul b k))
  let rhs := Term.mul (.mul L k) (.mul L k)
  let concl := NNFForm.eq lhs rhs
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := NNFForm.neq hypL hypR :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let hHyp : CertRW (.eq hypL hypR :: s1) := lit0G hs0
  let hEq : CertRW (.eq lhs rhs :: s1) :=
    rTrans hs1 (rAddCong hs1 (rMulSqDist hs1 hr1 a k (by decide) (by decide))
                             (rMulSqDist hs1 hr1 b k (by decide) (by decide)))
      (rTrans hs1 (rSymm hs1 (rMulRDist hs1 hr1 (.mul a a) (.mul b b) (.mul k k) (by decide) (by decide) (by decide)))
        (rTrans hs1 (rMulCongL hs1 (.mul k k) hHyp)
          (rSymm hs1 (rMulSqDist hs1 hr1 L k (by decide) (by decide)))))
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 hEq
  pack1EqImpliesG [0, 1, 2, 3] (by decide) hypL hypR concl rfl rfl pBody

/-- **Law 5 (`Tree3D4GeometryValueAdjacent.lean:27–30`, `Tree3D4AllUnitPath.lean:50–51`):**
    Discrepancy-cap strict-to-nonstrict reduction and fine-grid side-length identity:
    `∀ n D P C, P * C + 1 ≤ D * D → P * C ≤ D * D ∧ (2 * (n + 2)) * D = (2 * n + 4) * D`. -/
def adjacentCapAndGridSideForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 13 (.add (.mul (.var 2) (.var 3)) (binTerm 1)) (.mul (.var 1) (.var 1)))
      (.and (leFormW 15 (.mul (.var 2) (.var 3)) (.mul (.var 1) (.var 1)))
        (.eq (.mul (.mul (binTerm 2) (.add (.var 0) (binTerm 2))) (.var 1))
             (.mul (.add (.mul (binTerm 2) (.var 0)) (binTerm 4)) (.var 1)))))

def certAdjacentCapAndGridSideInRing : CertRW (adjacentCapAndGridSideForm :: ringCtx) :=
  let n := Term.var 0
  let D := Term.var 1
  let P := Term.var 2
  let C := Term.var 3
  let c1 := binTerm 1
  let c2 := binTerm 2
  let c4 := binTerm 4
  let concl := NNFForm.and (leFormW 15 (.mul P C) (.mul D D))
    (.eq (.mul (.mul c2 (.add n c2)) D) (.mul (.add (.mul c2 n) c4) D))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := NNFForm.neq (.add (.add (.mul P C) c1) (.var 13)) (.mul D D) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  have h1 : maxVarTerm c1 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h2 : maxVarTerm c2 < 20 := by rw [maxVarTerm_binTerm]; decide
  let hCap : CertRW (.eq (.add (.add (.mul P C) c1) (.var 13)) (.mul D D) :: s1) := lit0G hs0
  -- First conjunct: `P * C + (1 + v13) = D * D`
  let hLeEq : CertRW (.eq (.add (.mul P C) (.add c1 (.var 13))) (.mul D D) :: s1) :=
    rTrans hs1 (rSymm hs1 (rAddAssoc hs1 hr1 (.mul P C) c1 (.var 13) (by decide) h1)) hCap
  let pLe : CertRW (leFormW 15 (.mul P C) (.mul D D) :: s1) :=
    mkExNum 15 (.eq (.add (.mul P C) (.var 15)) (.mul D D)) (.add c1 (.var 13))
      rfl rfl hs1 (certCast rfl hLeEq)
  -- Second conjunct: `(2 * (n + 2)) * D = (2 * n + 4) * D`
  let h22 : CertRW (.eq (.mul c2 c2) c4 :: s1) :=
    rTrans hs1 (rMulCongL hs1 c2 (rSymm hs1 (certBinAdd hs1 hr1 1 1)))
      (rTrans hs1 (rMulRDist hs1 hr1 c1 c1 c2 h1 h1 h2)
        (rTrans hs1 (rAddCong hs1 (rMulOneL hs1 hr1 c2) (rMulOneL hs1 hr1 c2))
          (certBinAdd hs1 hr1 2 2)))
  let hSide : CertRW (.eq (.mul (.mul c2 (.add n c2)) D) (.mul (.add (.mul c2 n) c4) D) :: s1) :=
    rMulCongL hs1 D
      (rTrans hs1 (rMulLDist hs1 hr1 c2 n c2 h2 (by decide))
        (rAddCongR hs1 (.mul c2 n) h22))
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 (certAndIntro rfl rfl hs1 pLe hSide)
  pack1AllImpliesG [0, 1, 2, 3] (by decide)
    (.add (.add (.mul P C) c1) (.var 13)) (.mul D D) concl rfl rfl
    (by simp [concl, n, D, P, C, c2, c4, freeVarsNNF, termVars, termVars_binTerm]) pBody

/-! ## Part 2: `D4GeometryPhysical` / `D4Geometry706Denial` Bank Inclusion & Cut-Chain Laws (`ringCtx`) -/

/-- **Law 6 (`Tree3D4GeometryValueAdjacent.lean:13–17`, `f503 = 1` indicator factor extraction):**
    `∀ a b, a * b = 1 → a = 1 ∧ b = 1`. -/
def f503MulOneFactorForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (.neq (.mul (.var 0) (.var 1)) (.succ .zero))
      (.and (.eq (.var 0) (.succ .zero)) (.eq (.var 1) (.succ .zero))))

def certF503MulOneFactorInRing : CertRW (f503MulOneFactorForm :: ringCtx) :=
  let a := Term.var 0
  let b := Term.var 1
  let one := Term.succ .zero
  let concl := NNFForm.and (.eq a one) (.eq b one)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := NNFForm.neq (.mul a b) one :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  have h14_s1 : ∀ q ∈ s1, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [a, b, one, freeVarsNNF, termVars]
    · rcases List.mem_cons.mp hq1 with rfl | ht
      · simp [concl, a, b, one, freeVarsNNF, termVars]
      · exact ringCtx_freeVars_nil q ht 14
  -- Case `a = 0`: `0 = 0 * b = a * b = S(0)` contradiction
  let sA0 := NNFForm.neq a .zero :: s1
  have hsA0 : noShadowSeq sA0 := noShadowSeq_cons_of rfl hs1
  have hrA0 : HasRing sA0 := hasRing_cons hr1
  let ha0 : CertRW (.eq a .zero :: sA0) := lit0G hs1
  let hab0 : CertRW (.eq (.mul a b) one :: sA0) := lit1G rfl hs0
  let pA0 : CertRW sA0 :=
    rContraSuccEqZeroG hsA0
      (rTrans hsA0 (rSymm hsA0 hab0) (rTrans hsA0 (rMulCongL hsA0 b ha0) (rMulZeroL hsA0 hrA0 b)))
  -- Case `a = S(v14)`: split `b = 0` vs `b = S(v15)`
  let sAS := NNFForm.neq a (.succ (.var 14)) :: s1
  have hsAS : noShadowSeq sAS := noShadowSeq_cons_of rfl hs1
  have hrAS : HasRing sAS := hasRing_cons hr1
  have h15_sAS : ∀ q ∈ sAS, 15 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [a, freeVarsNNF, termVars]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [a, b, one, freeVarsNNF, termVars]
      · rcases List.mem_cons.mp hq2 with rfl | ht
        · simp [concl, a, b, one, freeVarsNNF, termVars]
        · exact ringCtx_freeVars_nil q ht 15
  -- Subcase `b = 0`: `0 = a * 0 = a * b = S(0)` contradiction
  let sB0 := NNFForm.neq b .zero :: sAS
  have hsB0 : noShadowSeq sB0 := noShadowSeq_cons_of rfl hsAS
  let hb0 : CertRW (.eq b .zero :: sB0) := lit0G hsAS
  let habB0 : CertRW (.eq (.mul a b) one :: sB0) := lit2G rfl rfl hs0
  let pB0 : CertRW sB0 :=
    rContraSuccEqZeroG hsB0
      (rTrans hsB0 (rSymm hsB0 habB0) (rTrans hsB0 (rMulCongR hsB0 a hb0) (rMulZeroR hsB0 a)))
  -- Subcase `b = S(v15)`: `S(v14) * S(v15) = S((v14 * v15 + v15) + v14) = S(0)`
  let sBS := NNFForm.neq b (.succ (.var 15)) :: sAS
  have hsBS : noShadowSeq sBS := noShadowSeq_cons_of rfl hsAS
  have hrBS : HasRing sBS := hasRing_cons hrAS
  have h16_sBS : ∀ q ∈ sBS, 16 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [b, freeVarsNNF, termVars]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [a, freeVarsNNF, termVars]
      · rcases List.mem_cons.mp hq2 with rfl | hq3
        · simp [a, b, one, freeVarsNNF, termVars]
        · rcases List.mem_cons.mp hq3 with rfl | ht
          · simp [concl, a, b, one, freeVarsNNF, termVars]
          · exact ringCtx_freeVars_nil q ht 16
  let hbS : CertRW (.eq b (.succ (.var 15)) :: sBS) := lit0G hsAS
  let haS : CertRW (.eq a (.succ (.var 14)) :: sBS) := lit1G rfl hs1
  let habS : CertRW (.eq (.mul a b) one :: sBS) := lit2G rfl rfl hs0
  -- `S(v14) * S(v15) = S(v14) * v15 + S(v14) = S((v14 * v15 + v15) + v14)`
  let hProdS : CertRW (.eq (.succ (.add (.add (.mul (.var 14) (.var 15)) (.var 15)) (.var 14))) one :: sBS) :=
    rTrans hsBS (rSymm hsBS (rAddSuccR hsBS (.add (.mul (.var 14) (.var 15)) (.var 15)) (.var 14)))
      (rTrans hsBS (rAddCongL hsBS (.succ (.var 14)) (rSymm hsBS (rMulSuccL hsBS hrBS (.var 14) (.var 15) (by decide))))
        (rTrans hsBS (rSymm hsBS (rMulSuccR hsBS (.succ (.var 14)) (.var 15)))
          (rTrans hsBS (rSymm hsBS (rMulCong hsBS haS hbS)) habS)))
  let hSumZero : CertRW (.eq (.add (.add (.mul (.var 14) (.var 15)) (.var 15)) (.var 14)) .zero :: sBS) :=
    rSuccInjG hsBS hProdS
  let hv14Zero : CertRW (.eq (.var 14) .zero :: sBS) :=
    rAddEqZeroLeftG hsBS hrBS (by decide) (by decide) h16_sBS
      (rTrans hsBS (rAddComm hsBS hrBS (.var 14) (.add (.mul (.var 14) (.var 15)) (.var 15)) (by decide)) hSumZero)
  let hLeftZero : CertRW (.eq (.add (.mul (.var 14) (.var 15)) (.var 15)) .zero :: sBS) :=
    rAddEqZeroLeftG hsBS hrBS (by decide) (by decide) h16_sBS hSumZero
  let hv15Zero : CertRW (.eq (.var 15) .zero :: sBS) :=
    rAddEqZeroLeftG hsBS hrBS (by decide) (by decide) h16_sBS
      (rTrans hsBS (rAddComm hsBS hrBS (.var 15) (.mul (.var 14) (.var 15)) (by decide)) hLeftZero)
  let haOne : CertRW (.eq a one :: sBS) := rTrans hsBS haS (rSuccCong hsBS hv14Zero)
  let hbOne : CertRW (.eq b one :: sBS) := rTrans hsBS hbS (rSuccCong hsBS hv15Zero)
  let pBS : CertRW sBS :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact ht) hsBS (certAndIntro rfl rfl hsBS haOne hbOne)
  let pAS : CertRW sAS :=
    rZeroOrSuccAt hsAS b (by decide) 15 (by decide) (by simp [b, termVars]) h15_sAS pB0 pBS
  let pBody : CertRW s1 :=
    rZeroOrSuccAt hs1 a (by decide) 14 (by decide) (by simp [a, termVars]) h14_s1 pA0 pAS
  pack1EqImpliesG [0, 1] (by decide) (.mul a b) one concl rfl rfl pBody

/-- **Law 7 (`Tree3D4Geometry706Denial.lean:16`, `Tree3D4GeometryPhysical.lean:27`):**
    Bank clause-index inclusion: `∀ i, i < 704 → i < 706 ∧ i < 799`. -/
def bankInclusion704To706And799Form : NNFForm :=
  wrapAllVars [0]
    (.or (notLtFormW 13 (.var 0) (binTerm 704))
      (.and (ltFormW 15 (.var 0) (binTerm 706))
        (ltFormW 15 (.var 0) (binTerm 799))))

/-- Concrete helper for `i = .var 0`: from `v0 < A`, derive `v0 < A + d`. -/
private def rLtVar0AddConst {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (A d : Nat)
    (hLt : CertRW (.eq (.add (.var 0) (.succ (.var 13))) (binTerm A) :: side)) :
    CertRW (ltFormW 15 (.var 0) (binTerm (A + d)) :: side) :=
  let cd := binTerm d
  have hcd : maxVarTerm cd < 20 := by rw [maxVarTerm_binTerm]; decide
  have hSubA : substTerm 15 (.add (.var 13) cd) (binTerm (A + d)) = binTerm (A + d) :=
    substTerm_of_not_mem (by rw [termVars_binTerm]; simp)
  let hEq : CertRW (.eq (.add (.var 0) (.succ (.add (.var 13) cd))) (binTerm (A + d)) :: side) :=
    rTrans hside (rAddCongR hside (.var 0) (rSymm hside (rAddSuccL hside hr (.var 13) cd (by decide))))
      (rTrans hside (rSymm hside (rAddAssoc hside hr (.var 0) (.succ (.var 13)) cd (by decide) (by decide)))
        (rTrans hside (rAddCongL hside cd hLt) (certBinAdd hside hr A d)))
  mkExNum 15 (.eq (.add (.var 0) (.succ (.var 15))) (binTerm (A + d))) (.add (.var 13) cd)
    rfl rfl hside (certCast (by simp [substNNF, substTerm, hSubA]) hEq)

def certBankInclusion704To706And799InRing :
    CertRW (bankInclusion704To706And799Form :: ringCtx) :=
  let concl := NNFForm.and (ltFormW 15 (.var 0) (binTerm 706)) (ltFormW 15 (.var 0) (binTerm 799))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := NNFForm.neq (.add (.var 0) (.succ (.var 13))) (binTerm 704) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let hLt : CertRW (.eq (.add (.var 0) (.succ (.var 13))) (binTerm 704) :: s1) := lit0G hs0
  let p706 : CertRW (ltFormW 15 (.var 0) (binTerm 706) :: s1) :=
    certCast rfl (rLtVar0AddConst hs1 hr1 704 2 hLt)
  let p799 : CertRW (ltFormW 15 (.var 0) (binTerm 799) :: s1) :=
    certCast rfl (rLtVar0AddConst hs1 hr1 704 95 hLt)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 (certAndIntro rfl rfl hs1 p706 p799)
  pack1AllImpliesG [0] (by decide) (.add (.var 0) (.succ (.var 13))) (binTerm 704) concl rfl rfl
    (by simp [concl, freeVarsNNF, termVars, termVars_binTerm]) pBody

/-- **Law 8 (`D4_NATIVE_PATH_DENOTATION.md:7`, 799-clause bank union arithmetic):**
    `244 + 95 = 339 ∧ 244 + 460 = 704 ∧ 704 + 95 = 799`. -/
def bankUnion799ArithmeticForm : NNFForm :=
  .and (.eq (.add (binTerm 244) (binTerm 95)) (binTerm 339))
    (.and (.eq (.add (binTerm 244) (binTerm 460)) (binTerm 704))
      (.eq (.add (binTerm 704) (binTerm 95)) (binTerm 799)))

def certBankUnion799ArithmeticInRing : CertRW (bankUnion799ArithmeticForm :: ringCtx) :=
  let hs := noShadowSeq_ringCtx
  let hr := hasRing_self
  let p1 : CertRW (.eq (.add (binTerm 244) (binTerm 95)) (binTerm 339) :: ringCtx) :=
    certBinAdd hs hr 244 95
  let p2 : CertRW (.eq (.add (binTerm 244) (binTerm 460)) (binTerm 704) :: ringCtx) :=
    certBinAdd hs hr 244 460
  let p3 : CertRW (.eq (.add (binTerm 704) (binTerm 95)) (binTerm 799) :: ringCtx) :=
    certBinAdd hs hr 704 95
  certAndIntro rfl rfl hs p1 (certAndIntro rfl rfl hs p2 p3)

/-- **Law 9 (`D4_NATIVE_PATH_DENOTATION.md:11`, `D4_COUNTED_FINITE_HORIZON.md:17`):**
    Cut-chain budget exponent dominance (`600b9b9e` `< 2^93`, `2dfb5fe8` `< 2^102`,
    both strictly below one-sided ceilings `672` and `675`):
    `∀ s, s < 102 → s < 672 ∧ s < 675`. -/
def cutChainBudgetMonoForm : NNFForm :=
  wrapAllVars [0]
    (.or (notLtFormW 13 (.var 0) (binTerm 102))
      (.and (ltFormW 15 (.var 0) (binTerm 672))
        (ltFormW 15 (.var 0) (binTerm 675))))

def certCutChainBudgetMonoInRing : CertRW (cutChainBudgetMonoForm :: ringCtx) :=
  let concl := NNFForm.and (ltFormW 15 (.var 0) (binTerm 672)) (ltFormW 15 (.var 0) (binTerm 675))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := NNFForm.neq (.add (.var 0) (.succ (.var 13))) (binTerm 102) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let hLt : CertRW (.eq (.add (.var 0) (.succ (.var 13))) (binTerm 102) :: s1) := lit0G hs0
  let p672 : CertRW (ltFormW 15 (.var 0) (binTerm 672) :: s1) :=
    certCast rfl (rLtVar0AddConst hs1 hr1 102 570 hLt)
  let p675 : CertRW (ltFormW 15 (.var 0) (binTerm 675) :: s1) :=
    certCast rfl (rLtVar0AddConst hs1 hr1 102 573 hLt)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 (certAndIntro rfl rfl hs1 p672 p675)
  pack1AllImpliesG [0] (by decide) (.add (.var 0) (.succ (.var 13))) (binTerm 102) concl rfl rfl
    (by simp [concl, freeVarsNNF, termVars, termVars_binTerm]) pBody

/-! ## Part 3: Master Closed Certificate `certE11GeoSoundRank549Full`,
    Algebraic `rwLen` Bound, Soundness & Direct `Nat` Extraction -/

def e11GeoSoundRank549FullForm : NNFForm :=
  .and pairInjForm
    (.and rank549Ne414Form
      (.and adjacentDvdChainForm
        (.and adjacentUnitCircleScaleForm
          (.and adjacentCapAndGridSideForm
            (.and f503MulOneFactorForm
              (.and bankInclusion704To706And799Form
                (.and bankUnion799ArithmeticForm cutChainBudgetMonoForm)))))))

theorem e11GeoSoundRank549FullForm_noShadowing :
    noShadowingNNF [] [] e11GeoSoundRank549FullForm = true := rfl

def certE11GeoSoundRank549FullInRing : CertRW (e11GeoSoundRank549FullForm :: ringCtx) :=
  certAndIntro rfl rfl noShadowSeq_ringCtx certPairInjInRing
    (certAndIntro rfl rfl noShadowSeq_ringCtx certRank549Ne414InRing
      (certAndIntro rfl rfl noShadowSeq_ringCtx certAdjacentDvdChainInRing
        (certAndIntro rfl rfl noShadowSeq_ringCtx certAdjacentUnitCircleScaleInRing
          (certAndIntro rfl rfl noShadowSeq_ringCtx certAdjacentCapAndGridSideInRing
            (certAndIntro rfl rfl noShadowSeq_ringCtx certF503MulOneFactorInRing
              (certAndIntro rfl rfl noShadowSeq_ringCtx certBankInclusion704To706And799InRing
                (certAndIntro rfl rfl noShadowSeq_ringCtx certBankUnion799ArithmeticInRing
                  certCutChainBudgetMonoInRing)))))))

/-- **Master Closed Certificate (`ringCtx` discharged ONCE):**
    zero free variables, zero variable shadowing, `checkDomain`-certified, `rwLen < 2^25 < tower 5`. -/
def certE11GeoSoundRank549Full : CertRW [e11GeoSoundRank549FullForm] :=
  certDischargeRingCtx e11GeoSoundRank549FullForm_noShadowing certE11GeoSoundRank549FullInRing

theorem certE11GeoSoundRank549Full_checkDomain :
    checkDomain certE11GeoSoundRank549Full.1 :=
  certE11GeoSoundRank549Full.2

private theorem foldl_add_shift_g (l : List Nat) (a : Nat) :
    l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + x), ih x]; omega

private theorem seqWidth_cons_le_g (a : NNFForm) (s : List NNFForm) :
    seqWidth (a :: s) ≤ nnfLen a + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_g]; omega

private theorem nnfLen_and_g (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl

private theorem nnfLen_and_right_g (a b : NNFForm) : nnfLen b ≤ nnfLen (.and a b) := by
  rw [nnfLen_and_g]; omega

private theorem certAndIntro_ring_step_g {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW (a :: ringCtx)) (pb : CertRW (b :: ringCtx))
    {M : Nat} (hM : rwLen pb.1 ≤ M)
    (hF : nnfLen (.and a b) < 14000) (hW : seqWidth ringCtx < 5000) :
    rwLen (certAndIntro ha hb noShadowSeq_ringCtx pa pb).1 ≤ rwLen pa.1 + M + 40000 := by
  rw [certAndIntro_rwLen]
  have hsw := seqWidth_cons_le_g (.and a b) ringCtx
  omega

private theorem combine9_rwLen_g {d r s1 s2 s3 s4 s5 s6 s7 s8 s9 f : Nat}
    (hDis : d < r + 22 * f + 2 ^ 23)
    (hIn : r ≤ s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + s9 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000)
    (hf : f < 14000) :
    d < s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + 2 ^ 24 := by
  omega

theorem certE11GeoSoundRank549Full_rwLen_decomp :
    rwLen certE11GeoSoundRank549Full.1 <
      rwLen certPairInjInRing.1 +
      rwLen certRank549Ne414InRing.1 +
      rwLen certAdjacentDvdChainInRing.1 +
      rwLen certAdjacentUnitCircleScaleInRing.1 +
      rwLen certAdjacentCapAndGridSideInRing.1 +
      rwLen certF503MulOneFactorInRing.1 +
      rwLen certBankInclusion704To706And799InRing.1 +
      rwLen certBankUnion799ArithmeticInRing.1 +
      rwLen certCutChainBudgetMonoInRing.1 + 2 ^ 24 := by
  have hW : seqWidth ringCtx < 5000 := by decide
  have hf1 : nnfLen pairInjForm < 1000 := by decide
  have hf2 : nnfLen rank549Ne414Form < 1000 := by decide
  have hf3 : nnfLen adjacentDvdChainForm < 1000 := by decide
  have hf4 : nnfLen adjacentUnitCircleScaleForm < 1000 := by decide
  have hf5 : nnfLen adjacentCapAndGridSideForm < 1000 := by decide
  have hf6 : nnfLen f503MulOneFactorForm < 1000 := by decide
  have hf7 : nnfLen bankInclusion704To706And799Form < 1000 := by decide
  have hf8 : nnfLen bankUnion799ArithmeticForm < 1000 := by decide
  have hf9 : nnfLen cutChainBudgetMonoForm < 1000 := by decide
  have hF0 : nnfLen e11GeoSoundRank549FullForm < 14000 := by
    simp only [e11GeoSoundRank549FullForm, nnfLen_and_g]; omega
  have hF1 := Nat.lt_of_le_of_lt (nnfLen_and_right_g _ _) hF0
  have hF2 := Nat.lt_of_le_of_lt (nnfLen_and_right_g _ _) hF1
  have hF3 := Nat.lt_of_le_of_lt (nnfLen_and_right_g _ _) hF2
  have hF4 := Nat.lt_of_le_of_lt (nnfLen_and_right_g _ _) hF3
  have hF5 := Nat.lt_of_le_of_lt (nnfLen_and_right_g _ _) hF4
  have hF6 := Nat.lt_of_le_of_lt (nnfLen_and_right_g _ _) hF5
  have hF7 := Nat.lt_of_le_of_lt (nnfLen_and_right_g _ _) hF6
  have hIn : rwLen certE11GeoSoundRank549FullInRing.1 ≤
      rwLen certPairInjInRing.1 +
      (rwLen certRank549Ne414InRing.1 +
       (rwLen certAdjacentDvdChainInRing.1 +
        (rwLen certAdjacentUnitCircleScaleInRing.1 +
         (rwLen certAdjacentCapAndGridSideInRing.1 +
          (rwLen certF503MulOneFactorInRing.1 +
           (rwLen certBankInclusion704To706And799InRing.1 +
            (rwLen certBankUnion799ArithmeticInRing.1 +
             rwLen certCutChainBudgetMonoInRing.1 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000 := by
    unfold certE11GeoSoundRank549FullInRing
    exact certAndIntro_ring_step_g _ _ certPairInjInRing _
      (certAndIntro_ring_step_g _ _ certRank549Ne414InRing _
        (certAndIntro_ring_step_g _ _ certAdjacentDvdChainInRing _
          (certAndIntro_ring_step_g _ _ certAdjacentUnitCircleScaleInRing _
            (certAndIntro_ring_step_g _ _ certAdjacentCapAndGridSideInRing _
              (certAndIntro_ring_step_g _ _ certF503MulOneFactorInRing _
                (certAndIntro_ring_step_g _ _ certBankInclusion704To706And799InRing _
                  (certAndIntro_ring_step_g _ _ certBankUnion799ArithmeticInRing certCutChainBudgetMonoInRing
                    (Nat.le_refl _) hF7 hW)
                  hF6 hW) hF5 hW) hF4 hW) hF3 hW) hF2 hW) hF1 hW) hF0 hW
  exact combine9_rwLen_g
    (certDischargeRingCtx_rwLen_le e11GeoSoundRank549FullForm_noShadowing
      certE11GeoSoundRank549FullInRing)
    hIn hF0

theorem certE11GeoSoundRank549Full_sound (env : Env) :
    holdsNNF env e11GeoSoundRank549FullForm := by
  have h := rwProof_sound_sequent certE11GeoSoundRank549Full.1 env
  rcases h with ⟨φ, hmem, hhold⟩
  simp only [List.mem_singleton] at hmem
  exact hmem ▸ hhold

private theorem updateNum_eq_ite_g (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- Direct `Nat` extraction of all 9 kernel-certified `geoSound` / rank-`549` / `adjacent` /
    bank-inclusion / cut-chain laws from `certE11GeoSoundRank549Full_sound`. -/
theorem certE11GeoSoundRank549Full_extract_nat (env : Env) :
    (∀ a b a' b' : Nat,
      (a + b) * (a + b) + a = (a' + b') * (a' + b') + a' → a = a' ∧ b = b') ∧
    (∀ x y : Nat,
      (549 + x) * (549 + x) + 549 ≠ (414 + y) * (414 + y) + 414) ∧
    (∀ n d D q1 q2 : Nat,
      0 < d → d = n * q1 → D = d * q2 → 0 < n ∧ D = n * (q1 * q2)) ∧
    (∀ a b L k : Nat,
      a * a + b * b = L * L →
      (a * k) * (a * k) + (b * k) * (b * k) = (L * k) * (L * k)) ∧
    (∀ n D P C : Nat,
      P * C + 1 ≤ D * D →
      P * C ≤ D * D ∧ (2 * (n + 2)) * D = (2 * n + 4) * D) ∧
    (∀ a b : Nat, a * b = 1 → a = 1 ∧ b = 1) ∧
    (∀ i : Nat, i < 704 → i < 706 ∧ i < 799) ∧
    (244 + 95 = 339 ∧ 244 + 460 = 704 ∧ 704 + 95 = 799) ∧
    (∀ s : Nat, s < 102 → s < 672 ∧ s < 675) := by
  have h := certE11GeoSoundRank549Full_sound env
  simp only [e11GeoSoundRank549FullForm, holdsNNF] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b a' b' heq
    have h1' := h1 a b a' b'
    simp only [wrapAllVars, pairT, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h1'
    rcases h1' with hne | hpair
    · exact False.elim (hne heq)
    · exact hpair
  · intro x y heq
    have h2' := h2 x y
    simp only [wrapAllVars, pairT, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h2'
    exact h2' heq
  · intro n d D q1 q2 hd h1' h2'
    have h3' := h3 n d D q1 q2
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h3'
    rcases h3' with hno1 | hno2 | hno3 | ⟨⟨w, hw⟩, hD⟩
    · exact False.elim (hno1 (d - 1) (by omega))
    · exact False.elim (hno2 h1')
    · exact False.elim (hno3 h2')
    · exact ⟨by omega, hD⟩
  · intro a b L k heq
    have h4' := h4 a b L k
    simp only [wrapAllVars, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h4'
    rcases h4' with hne | hres
    · exact False.elim (hne heq)
    · exact hres
  · intro n D P C hle
    have h5' := h5 n D P C
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5'
    rcases h5' with hno | ⟨⟨w, hw⟩, hside⟩
    · exact False.elim (hno (D * D - (P * C + 1)) (Nat.add_sub_of_le hle))
    · exact ⟨hw ▸ Nat.le_add_right _ w, hside⟩
  · intro a b heq
    have h6' := h6 a b
    simp only [wrapAllVars, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h6'
    rcases h6' with hne | hres
    · exact False.elim (hne heq)
    · exact hres
  · intro i hi
    have h7' := h7 i
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h7'
    rcases h7' with hno | ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    · exact False.elim (hno (704 - i - 1) (by omega))
    · exact ⟨by omega, by omega⟩
  · exact ⟨rfl, rfl, rfl⟩
  · intro s hs
    have h9' := h9 s
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h9'
    rcases h9' with hno | ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    · exact False.elim (hno (102 - s - 1) (by omega))
    · exact ⟨by omega, by omega⟩

/-! ## Part 4: Explicit Conditional Route-2 Plug-In & Honesty Boundary -/

/-- Explicit Protocol B/C honesty boundary for the Route-2 `geoSound` (rank `549` → `adjacent`)
    and `03b32cc9 → 600b9b9e → 2dfb5fe8` cut-chain module:
    while `certE11GeoSoundRank549Full` compiles all 9 pairing, divisibility, unit-circle,
    discrepancy-cap, indicator-factor, bank-inclusion, and cut-chain laws into one closed
    `CertRW` (`< 2^25 < tower 5`), Gate D (object-calculus `CertRW` compilation of `03b32cc9`
    `¬registeredRaster` under the `799`-clause bank) and global closed `exists_u_I_form`
    `CertRW` assembly remain explicitly conditional/open. -/
structure E11GeoSoundRank549OpenBoundary : Type where
  /-- **OPEN (Gate D):** object-calculus `CertRW` proof of `03b32cc9` (`¬registeredRaster`)
      under the `799`-clause bank (`D4Raster799.context`). -/
  gateDRegisteredRasterDenialProof : Prop
  /-- **OPEN (global closed target proof):** length-bounded `exists_u_I_form` `CertRW` assembly. -/
  closedExistsUIFormProof : Prop

/-- Conditional end-to-end summary combining the unconditionally kernel-verified 9-law
    `CertRW` certificate `certE11GeoSoundRank549Full` (including full `pair` injectivity,
    rank-`549` vs rank-`414` separation, `704 < 706 < 799` bank inclusion, and
    `2^672 < 2^675 < tower 5`) with the explicit Route-2 open boundary. -/
theorem e11_geo_sound_rank549_conditional (env : Env)
    (B : E11GeoSoundRank549OpenBoundary) :
    holdsNNF env e11GeoSoundRank549FullForm ∧
    checkDomain certE11GeoSoundRank549Full.1 ∧
    noShadowingNNF [] [] e11GeoSoundRank549FullForm = true ∧
    (∀ a b a' b' : Nat,
      (a + b) * (a + b) + a = (a' + b') * (a' + b') + a' → a = a' ∧ b = b') ∧
    (∀ x y : Nat,
      (549 + x) * (549 + x) + 549 ≠ (414 + y) * (414 + y) + 414) ∧
    (2 ^ cut2dfb5fe8OneSidedExp < 2 ^ cut600b9b9eOneSidedExp ∧
      2 ^ cut600b9b9eOneSidedExp < ProtocolC.ReceiptComposition.tower 5) ∧
    (B.gateDRegisteredRasterDenialProof → B.closedExistsUIFormProof →
      B.gateDRegisteredRasterDenialProof ∧ B.closedExistsUIFormProof) := by
  have hExt := certE11GeoSoundRank549Full_extract_nat env
  have hCut := cut_chain_budget_bounds
  exact ⟨certE11GeoSoundRank549Full_sound env,
         certE11GeoSoundRank549Full_checkDomain,
         e11GeoSoundRank549FullForm_noShadowing,
         hExt.1, hExt.2.1,
         ⟨hCut.2.2.2.2.2.2.1, hCut.2.2.2.2.2.2.2⟩,
         fun hG hU => ⟨hG, hU⟩⟩

end ProtocolC.E11GeoSoundRank549ToAdjacentRW
