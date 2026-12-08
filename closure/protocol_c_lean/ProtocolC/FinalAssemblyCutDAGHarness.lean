/-
  Protocol C — Pre-Wired Zero-Contract Final Assembly Harness (`CP-FINAL-ASSEMBLY-HARNESS`)
  =========================================================================================

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`,
  ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, ZERO open contracts).

  HONESTY & GATE D SCOPE NOTICE:
  This module is a **pre-wired plug-and-play assembly harness**, NOT a closed proof of
  `exists_u_I_form`. It does NOT instantiate `FinalUnconditionalTree3Theorem.lean` and
  makes ZERO claim that `ClosedExistsUIWitness` has been proved yet. Gate D remains
  strictly `OPEN` until closed `R1`, `R2`, and `E11-05` proof objects are supplied.

  What this harness provides:
    1. Exact Gate D target proposition `ClosedExistsUIWitness`, definitionally identical to
       `verify_protocol_c_release_gate.py`'s `CLOSED_ENDPOINT_KERNEL_CHECK_LEAN`.
    2. Four pure standard-axiom (`⊆ {propext, Classical.choice, Quot.sound}`) plug-in
       assembly combinators producing `ClosedExistsUIWitness`:
         (a) `assemble_from_three_track_rwProofs` (and `assemble_from_three_track_contradiction_rwProofs`)
             splicing closed `R1`, `R2`, `E11` `TargetCalculus.RWProof`s (`rwLen ≤ tower 990`)
             into `ClosedExistsUIWitness` (`rwLen ≤ tower 992 < tower 1000`);
         (b) `assemble_from_verified_cutDAG` (plus `assemble_from_checkDed_noShadow`)
             compiling any `analyzeCutDAG`-verified `VerifiedReplay.CutDAG` (`totalCap ≤ tower 1000`);
         (c) `assemble_from_alpha_remediated_cutDAG` (plus `assemble_from_alpha_remediated_cutDAG_alphaBridge`)
             remediating shadowed `CutDAG`s via `AlphaRemediatedShardCompilation.remediateCutDAG`
             and optionally 1-Cut α-bridging back to exact literal `exists_u_I_form`;
         (d) `assemble_from_negation_refutation_rwProof` (plus `assemble_from_reductio_imp_rwProof`,
             `assemble_from_double_pos_rwProof`, and `assemble_from_falsum_refutation_rwProof`)
             discharging classical DNE / Clavius reductio / contraction / falsum refutation
             from `rwLen ≤ tower 995` into `ClosedExistsUIWitness` (`rwLen < tower 1000`).
    3. Direct conditional wiring from `ClosedExistsUIWitness` (explicit input hypothesis)
       to `UnconditionalCutDAGToTree3` (both Kruskal-free `HasValidTreeSeq 3` and full
       `< TREE3` decoded non-5-colorable graph theorems).
    4. Live concrete pure-kernel end-to-end smoke test on a synthetic 3-track (`R1`, `R2`,
       `E11`) closed `CutDAG`, shadowed `remediateCutDAG`, `spliceThreeTrackRWProofs`, and
       `rwContractOr` with live `#eval rwLen` and kernel-proved `rwLen < tower 5`.
-/

import ProtocolC.TargetCalculus
import ProtocolC.VerifiedReplay
import ProtocolC.NatDedToRWCompiler
import ProtocolC.ReceiptComposition
import ProtocolC.CheckDedNoShadowBridge
import ProtocolC.CertifiedShardCompilation
import ProtocolC.AlphaRemediatedShardCompilation
import ProtocolC.UnconditionalCutDAGToTree3
import ProtocolC.TargetFormulaAdmissibilityCert

namespace ProtocolC.FinalAssemblyCutDAGHarness

open ProtocolC.TargetCalculus
open ProtocolC.NatDedToRWCompiler
open ProtocolC.CertifiedShardCompilation
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.AlphaRemediatedShardCompilation
open ProtocolC.UnconditionalCutDAGToTree3
open ProtocolC.TargetFormulaAdmissibilityCert
open ProtocolC.WitnessToGraphSizeBounds
open ProtocolC.TargetIFormulaWitnessDecode
open ProtocolC.SHA256Cert
open ProtocolC.Tree3Def
open ProtocolC.PublishedAssumptions
open ProtocolC.FriedmanBridge

/-! ## Section 1. Exact Gate D Target Proposition & Tower Arithmetic Helpers -/

/-- Exact Gate D closed-endpoint target proposition matching
    `verify_protocol_c_release_gate.py`'s `CLOSED_ENDPOINT_KERNEL_CHECK_LEAN`. -/
def ClosedExistsUIWitness : Prop :=
  ∃ p : ProtocolC.TargetCalculus.RWProof
          [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos],
    ProtocolC.TargetCalculus.checkDomain p ∧
    ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000

/-- Definitional compatibility witness confirming `ClosedExistsUIWitness` is literally identical
    to the Gate D kernel-check statement. -/
theorem closedExistsUIWitness_gate_d_compat (h : ClosedExistsUIWitness) :
    ∃ p : ProtocolC.TargetCalculus.RWProof
            [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos],
      ProtocolC.TargetCalculus.checkDomain p ∧
      ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000 :=
  h

private theorem friedman_tower_mono {a b : Nat} (h : a ≤ b) :
    ProtocolC.FriedmanBridge.tower a ≤ ProtocolC.FriedmanBridge.tower b := by
  rw [← receipt_tower_eq_friedman_tower a, ← receipt_tower_eq_friedman_tower b]
  exact ProtocolC.ReceiptComposition.tower_mono h

private theorem friedman_tower_strictMono {a b : Nat} (h : a < b) :
    ProtocolC.FriedmanBridge.tower a < ProtocolC.FriedmanBridge.tower b := by
  rw [← receipt_tower_eq_friedman_tower a, ← receipt_tower_eq_friedman_tower b]
  exact ProtocolC.ReceiptComposition.tower_strictMono h

private theorem four_mul_le_two_pow : ∀ {m : Nat}, 4 ≤ m → 4 * m ≤ 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 4
    · have hk3 : k = 3 := by omega
      subst hk3; decide
    · have hih := ih (by omega)
      have h4 : 4 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k)
        simpa using this
      rw [Nat.pow_succ]
      omega

private theorem mul_le_mul_nat {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)

private theorem two_mul_sq (k : Nat) : (2 * k) ^ 2 = 4 * k ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two, Nat.mul_assoc 2 k (2 * k), Nat.mul_left_comm k 2 k, ← Nat.mul_assoc 2 2]

/-- Clean quadratic headroom lemma: for any `k ≥ 3` and `M ≤ tower k`,
    `65536 * (M + 4) ^ 2 ≤ tower (k + 2)`. -/
theorem quad_overhead_le_tower_add_two {k M : Nat} (hk : 3 ≤ k)
    (hM : M ≤ ProtocolC.FriedmanBridge.tower k) :
    65536 * (M + 4) ^ 2 ≤ ProtocolC.FriedmanBridge.tower (k + 2) := by
  rw [← receipt_tower_eq_friedman_tower k] at hM
  rw [← receipt_tower_eq_friedman_tower (k + 2)]
  let T := ProtocolC.ReceiptComposition.tower k
  have hT16 : 16 ≤ T := by
    have h3 : ProtocolC.ReceiptComposition.tower 3 = 16 := ProtocolC.ReceiptComposition.tower_three
    exact h3 ▸ ProtocolC.ReceiptComposition.tower_mono hk
  have hM4_le_2T : M + 4 ≤ 2 * T := by omega
  have h2T_le_pow : 2 * T ≤ 2 ^ T :=
    ProtocolC.ReceiptComposition.two_mul_le_two_pow (by omega)
  have hM4_le_pow : M + 4 ≤ 2 ^ T := Nat.le_trans hM4_le_2T h2T_le_pow
  have hSq : (M + 4) ^ 2 ≤ 2 ^ (2 * T) := by
    have h1 : (M + 4) ^ 2 ≤ (2 ^ T) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]
      exact mul_le_mul_nat hM4_le_pow hM4_le_pow
    have h2 : (2 ^ T) ^ 2 = 2 ^ (2 * T) := by
      rw [← Nat.pow_mul, Nat.mul_comm T 2]
    exact h2 ▸ h1
  have hProd : 65536 * (M + 4) ^ 2 ≤ 2 ^ (16 + 2 * T) := by
    have h1 : 2 ^ 16 * (M + 4) ^ 2 ≤ 2 ^ 16 * 2 ^ (2 * T) :=
      Nat.mul_le_mul_left (2 ^ 16) hSq
    have h2 : 2 ^ 16 * 2 ^ (2 * T) = 2 ^ (16 + 2 * T) := (Nat.pow_add 2 16 (2 * T)).symm
    exact Nat.le_trans h1 (Nat.le_of_eq h2)
  have hExp : 16 + 2 * T ≤ 2 ^ T := by
    have h4T : 4 * T ≤ 2 ^ T := four_mul_le_two_pow (by omega)
    omega
  have hPow : 2 ^ (16 + 2 * T) ≤ 2 ^ (2 ^ T) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hExp
  have hT2 : 2 ^ (2 ^ T) = ProtocolC.ReceiptComposition.tower (k + 2) := rfl
  exact Nat.le_trans hProd (hT2 ▸ hPow)

theorem quad_overhead_le_tower_1000 {k M : Nat} (hk3 : 3 ≤ k) (hk998 : k + 2 ≤ 1000)
    (hM : M ≤ ProtocolC.FriedmanBridge.tower k) :
    65536 * (M + 4) ^ 2 ≤ ProtocolC.FriedmanBridge.tower 1000 :=
  Nat.le_trans (quad_overhead_le_tower_add_two hk3 hM) (friedman_tower_mono hk998)

/-! ## Section 2. Pure `Init` `RWProof` Structural, Size & Three-Track Splicing Combinators -/

private theorem acc_le_foldl_add (xs : List Nat) (acc : Nat) :
    acc ≤ xs.foldl (· + ·) acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons y ys ih =>
    simp only [List.foldl]
    exact Nat.le_trans (by omega : acc ≤ acc + y) (ih (acc + y))

private theorem mem_le_foldl_add {xs : List Nat} {x : Nat} (h : x ∈ xs) (acc : Nat) :
    x ≤ xs.foldl (· + ·) acc := by
  induction xs generalizing acc with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.foldl]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact Nat.le_trans (by omega : x ≤ acc + x) (acc_le_foldl_add ys (acc + x))
    · exact ih hrest (acc + y)

/-- Every formula `φ ∈ Γ` has `nnfLen φ ≤ seqWidth Γ`. -/
theorem nnfLen_le_seqWidth {Γ : List NNFForm} {φ : NNFForm} (h : φ ∈ Γ) :
    nnfLen φ ≤ seqWidth Γ := by
  unfold seqWidth groupWidth
  have hmem : nnfLen φ ∈ Γ.map nnfLen := List.mem_map_of_mem h
  have hle := mem_le_foldl_add hmem 0
  omega

/-- Standard-model soundness forbids any derivation of the empty sequent `[]`. -/
theorem rwProof_nonempty {Γ : List NNFForm} (p : RWProof Γ) : Γ ≠ [] := by
  intro hnil
  subst hnil
  rcases rwProof_sound_sequent p (fun _ => 0, fun _ _ => False) with ⟨g, hg, _⟩
  cases hg

/-- In ANY `RWProof Γ` whose conclusion formulas all equal `φ` (in particular, any singleton
    proof `RWProof [φ]`), `nnfLen φ ≤ rwLen p` holds unconditionally — eliminating any need
    for separate formula-size bounds on intermediate track formulas (`G_raw`, `B6_law`). -/
theorem nnfLen_le_rwLen_of_all_eq {Γ : List NNFForm} (p : RWProof Γ) (φ : NNFForm)
    (hall : ∀ ψ ∈ Γ, ψ = φ) :
    nnfLen φ ≤ rwLen p := by
  induction p with
  | ax1 side atom _ =>
    have h1 : atom = φ := hall atom List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (atom :: dualNNF atom :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | ax2Subst side x lit s t _ =>
    have h1 : .neq s t = φ := hall (.neq s t) List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.neq s t :: dualNNF (substNNF x s lit) :: substNNF x t lit :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | ia side x U =>
    have h1 : inductionForm x U = φ := hall (inductionForm x U) List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (inductionForm x U :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | ca side x m U _ _ =>
    have h1 : nnf (compForm x m U) .pos = φ := hall (nnf (compForm x m U) .pos) List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (nnf (compForm x m U) .pos :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | reflex side t =>
    have h1 : .eq t t = φ := hall (.eq t t) List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.eq t t :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | addzero side x =>
    have h1 : .eq (.add (.var x) .zero) (.var x) = φ := hall _ List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.eq (.add (.var x) .zero) (.var x) :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | addsucc side x y =>
    have h1 : .eq (.add (.var x) (.succ (.var y))) (.succ (.add (.var x) (.var y))) = φ :=
      hall _ List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.eq (.add (.var x) (.succ (.var y))) (.succ (.add (.var x) (.var y))) :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | mulzero side x =>
    have h1 : .eq (.mul (.var x) .zero) .zero = φ := hall _ List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.eq (.mul (.var x) .zero) .zero :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | mulsucc side x y =>
    have h1 : .eq (.mul (.var x) (.succ (.var y))) (.add (.mul (.var x) (.var y)) (.var x)) = φ :=
      hall _ List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.eq (.mul (.var x) (.succ (.var y))) (.add (.mul (.var x) (.var y)) (.var x)) :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | succinj side x y =>
    have h1 : .neq (.succ (.var x)) (.succ (.var y)) = φ := hall _ List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.neq (.succ (.var x)) (.succ (.var y)) :: .eq (.var x) (.var y) :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | succnonzero side x =>
    have h1 : .neq (.succ (.var x)) .zero = φ := hall _ List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.neq (.succ (.var x)) .zero :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | or0 side a b _ _ =>
    have h1 : .or a b = φ := hall _ List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.or a b :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | or1 side a b _ _ =>
    have h1 : .or a b = φ := hall _ List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.or a b :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | and side a b _ _ _ _ =>
    have h1 : .and a b = φ := hall _ List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.and a b :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | allNum side x body _ _ _ _ _ _ =>
    have h1 : .all x body = φ := hall _ List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.all x body :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | allSet side X body _ _ _ _ _ _ =>
    have h1 : .allSet X body = φ := hall _ List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.allSet X body :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | exNum side x body _ _ _ _ =>
    have h1 : .ex x body = φ := hall _ List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.ex x body :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | exSet side X body _ _ _ _ =>
    have h1 : .exSet X body = φ := hall _ List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (.exSet X body :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega
  | cut side f p1 p2 _ _ =>
    have hne : side ≠ [] := rwProof_nonempty (RWProof.cut side f p1 p2)
    cases side with
    | nil => exact False.elim (hne rfl)
    | cons ψ rest =>
      have h1 : ψ = φ := hall ψ List.mem_cons_self
      have h2 : nnfLen φ ≤ seqWidth (ψ :: rest) :=
        nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
      simp only [rwLen]; omega
  | wk hsub p' ih =>
    simp only [rwLen]
    exact ih (fun ψ hψ => hall ψ (hsub ψ hψ))
  | bi side x Y Z y rel B _ _ b V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have h1 : biValue x Y Z b V B = φ := hall _ List.mem_cons_self
    have h2 : nnfLen φ ≤ seqWidth (biValue x Y Z b V B :: side) :=
      nnfLen_le_seqWidth (h1 ▸ List.mem_cons_self)
    simp only [rwLen]; omega

/-- For EVERY closed singleton proof `p : RWProof [φ]`, `nnfLen φ ≤ rwLen p`. -/
theorem nnfLen_le_rwLen_singleton {φ : NNFForm} (p : RWProof [φ]) :
    nnfLen φ ≤ rwLen p :=
  nnfLen_le_rwLen_of_all_eq p φ (fun _ h => List.mem_singleton.mp h)

private theorem checkDomain_root_noShadow {Γ : List NNFForm} (p : RWProof Γ) (h : checkDomain p) :
    noShadowSeq Γ := by
  cases p <;> first | exact h | exact h.1

private theorem noShadowing_dual {f : NNFForm} (h : noShadowingNNF [] [] f = true) :
    noShadowingNNF [] [] (dualNNF f) = true := by
  rw [noShadowingNNF_dualNNF]; exact h

private theorem noShadowing_neg_eq_pos (f : Form) :
    noShadowingNNF [] [] (nnf f .neg) = noShadowingNNF [] [] (nnf f .pos) := by
  have h : nnf f .neg = dualNNF (nnf f .pos) := (dualNNF_nnf f .pos).symm
  rw [h, noShadowingNNF_dualNNF]

private theorem noShadowSeq_singleton {f : NNFForm} (hf : noShadowingNNF [] [] f = true) :
    noShadowSeq [f] := by
  intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hf

private theorem noShadowSeq_cons {f : NNFForm} {Γ : List NNFForm}
    (hf : noShadowingNNF [] [] f = true) (hΓ : noShadowSeq Γ) :
    noShadowSeq (f :: Γ) := by
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | ht; exact hf; exact hΓ q ht

private theorem nnfLen_dual_le (f : NNFForm) : nnfLen (dualNNF f) ≤ 2 * nnfLen f := by
  induction f with
  | eq t1 _ | neq t1 _ | mem t1 _ | nmem t1 _ =>
    have := termLen_pos t1; simp [dualNNF, nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, nnfLen]; omega

private theorem nnfLen_neg_le_two_mul_pos (f : Form) :
    nnfLen (nnf f .neg) ≤ 2 * nnfLen (nnf f .pos) := by
  rw [show nnf f .neg = dualNNF (nnf f .pos) from (dualNNF_nnf f .pos).symm]
  exact nnfLen_dual_le _

private theorem nnfLen_pos_le_two_mul_neg (f : Form) :
    nnfLen (nnf f .pos) ≤ 2 * nnfLen (nnf f .neg) := by
  rw [show nnf f .pos = dualNNF (nnf f .neg) from (dualNNF_nnf f .neg).symm]
  exact nnfLen_dual_le _

private def castRWSequent {Γ Δ : List NNFForm} (h : Γ = Δ) (p : RWProof Γ) : RWProof Δ :=
  h ▸ p

private theorem castRWSequent_checkDomain {Γ Δ : List NNFForm} (h : Γ = Δ)
    (p : RWProof Γ) (hd : checkDomain p) : checkDomain (castRWSequent h p) := by
  subst h; exact hd

private theorem castRWSequent_rwLen {Γ Δ : List NNFForm} (h : Γ = Δ) (p : RWProof Γ) :
    rwLen (castRWSequent h p) = rwLen p := by
  subst h; rfl

/-- Unpack any closed disjunction `RWProof [.or a b]` into the 2-formula sequent `RWProof [a, b]`
    via a single `Cut` against `And (rwIdentity a) (rwIdentity b)`. -/
def rwUnpackOr {a b : NNFForm} (p : RWProof [.or a b]) : RWProof [a, b] :=
  let ta : RWProof [dualNNF a, a, b] :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) (rwIdentity a)
  let tb : RWProof [dualNNF b, a, b] :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)) (rwIdentity b)
  let pDual : RWProof [.and (dualNNF a) (dualNNF b), a, b] :=
    RWProof.and [a, b] (dualNNF a) (dualNNF b) ta tb
  let pW : RWProof [.or a b, a, b] :=
    rwWeaken (fun g hg => by
      simp only [List.mem_singleton] at hg; subst hg; exact List.mem_cons_self) p
  RWProof.cut [a, b] (.or a b) pW pDual

theorem rwUnpackOr_checkDomain {a b : NNFForm} (p : RWProof [.or a b]) (hp : checkDomain p) :
    checkDomain (rwUnpackOr p) := by
  have hOr : noShadowingNNF [] [] (.or a b) = true :=
    checkDomain_root_noShadow p hp _ List.mem_cons_self
  simp only [noShadowingNNF, Bool.and_eq_true] at hOr
  have ha : noShadowingNNF [] [] a = true := hOr.1
  have hb : noShadowingNNF [] [] b = true := hOr.2
  have hda : noShadowingNNF [] [] (dualNNF a) = true := noShadowing_dual ha
  have hdb : noShadowingNNF [] [] (dualNNF b) = true := noShadowing_dual hb
  have hAB : noShadowSeq [a, b] := noShadowSeq_cons ha (noShadowSeq_singleton hb)
  have hOr' : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  have hAnd : noShadowingNNF [] [] (.and (dualNNF a) (dualNNF b)) = true := by
    simp [noShadowingNNF, hda, hdb]
  unfold rwUnpackOr rwWeaken
  exact ⟨hAB, ⟨noShadowSeq_cons hOr' hAB, hp⟩,
    noShadowSeq_cons hAnd hAB,
    ⟨noShadowSeq_cons hda hAB, rwIdentity_checkDomain a ha⟩,
    ⟨noShadowSeq_cons hdb hAB, rwIdentity_checkDomain b hb⟩⟩

theorem rwUnpackOr_rwLen_le {a b : NNFForm} (p : RWProof [.or a b]) :
    rwLen (rwUnpackOr p) ≤ rwLen p + 64 * (nnfLen a + nnfLen b + 4) ^ 2 := by
  have hida := rwIdentity_rwLen_le a
  have hidb := rwIdentity_rwLen_le b
  have hda := nnfLen_dual_le a
  have hdb := nnfLen_dual_le b
  have hSqA : (nnfLen a + 2) ^ 2 ≤ (nnfLen a + nnfLen b + 4) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_nat (by omega) (by omega)
  have hSqB : (nnfLen b + 2) ^ 2 ≤ (nnfLen a + nnfLen b + 4) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_nat (by omega) (by omega)
  have hLin : 4 * (nnfLen a + nnfLen b + 4) ≤ (nnfLen a + nnfLen b + 4) ^ 2 := by
    rw [Nat.pow_two]; exact mul_le_mul_nat (by omega) (Nat.le_refl _)
  unfold rwUnpackOr
  simp only [rwLen, rwWeaken_rwLen, seqWidth, groupWidth_eq, List.map, List.length, listSum, nnfLen]
  have hs1 : "Cut".length = 3 := rfl
  have hs2 : "And".length = 3 := rfl
  omega

/-- Classical Clavius / reductio contraction (`RWProof [.or φ φ] → RWProof [φ]`). -/
def rwContractOr {φ : NNFForm} (p : RWProof [.or φ φ]) : RWProof [φ] :=
  rwWeaken (fun g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
    rcases hg with rfl | rfl <;> rfl) (rwUnpackOr p)

theorem rwContractOr_checkDomain {φ : NNFForm} (p : RWProof [.or φ φ]) (hp : checkDomain p) :
    checkDomain (rwContractOr p) := by
  have hOr : noShadowingNNF [] [] (.or φ φ) = true :=
    checkDomain_root_noShadow p hp _ List.mem_cons_self
  simp only [noShadowingNNF, Bool.and_eq_true] at hOr
  exact ⟨noShadowSeq_singleton hOr.1, rwUnpackOr_checkDomain p hp⟩

theorem rwContractOr_rwLen_le {φ : NNFForm} (p : RWProof [.or φ φ]) :
    rwLen (rwContractOr p) ≤ rwLen p + 64 * (nnfLen φ + nnfLen φ + 4) ^ 2 := by
  unfold rwContractOr
  rw [rwWeaken_rwLen]
  exact rwUnpackOr_rwLen_le p

/-- Zero-overhead sequent contraction (`RWProof [φ, φ] → RWProof [φ]`). -/
def rwContractDup {φ : NNFForm} (p : RWProof [φ, φ]) : RWProof [φ] :=
  rwWeaken (fun g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
    rcases hg with rfl | rfl <;> rfl) p

theorem rwContractDup_checkDomain {φ : NNFForm} (p : RWProof [φ, φ]) (hp : checkDomain p) :
    checkDomain (rwContractDup p) := by
  have hφ : noShadowingNNF [] [] φ = true :=
    checkDomain_root_noShadow p hp _ List.mem_cons_self
  exact ⟨noShadowSeq_singleton hφ, hp⟩

theorem rwContractDup_rwLen {φ : NNFForm} (p : RWProof [φ, φ]) :
    rwLen (rwContractDup p) = rwLen p := rfl

/-- Refutation discharge: from `¬target → bot` and `¬bot`, derive `target` in one `Cut`. -/
def rwRefuteBot {target bot : Form}
    (pImp : RWProof [nnf (.imp (.neg target) bot) .pos])
    (pNotBot : RWProof [nnf bot .neg]) :
    RWProof [nnf target .pos] :=
  let q : RWProof [nnf target .pos, nnf bot .pos] := rwUnpackOr pImp
  let q' : RWProof [nnf bot .pos, nnf target .pos] :=
    rwWeaken (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl) q
  let pNotBotDual : RWProof [dualNNF (nnf bot .pos)] :=
    castRWSequent (by rw [dualNNF_nnf]; rfl) pNotBot
  let r' : RWProof [dualNNF (nnf bot .pos), nnf target .pos] :=
    rwWeaken (fun g hg => by
      simp only [List.mem_singleton] at hg; subst hg; exact List.mem_cons_self) pNotBotDual
  RWProof.cut [nnf target .pos] (nnf bot .pos) q' r'

theorem rwRefuteBot_checkDomain {target bot : Form}
    (pImp : RWProof [nnf (.imp (.neg target) bot) .pos]) (hImp : checkDomain pImp)
    (pNotBot : RWProof [nnf bot .neg]) (hNotBot : checkDomain pNotBot) :
    checkDomain (rwRefuteBot pImp pNotBot) := by
  have hOr : noShadowingNNF [] [] (.or (nnf target .pos) (nnf bot .pos)) = true :=
    checkDomain_root_noShadow pImp hImp _ List.mem_cons_self
  simp only [noShadowingNNF, Bool.and_eq_true] at hOr
  have hT : noShadowingNNF [] [] (nnf target .pos) = true := hOr.1
  have hB : noShadowingNNF [] [] (nnf bot .pos) = true := hOr.2
  have hdB : noShadowingNNF [] [] (dualNNF (nnf bot .pos)) = true := noShadowing_dual hB
  unfold rwRefuteBot rwWeaken
  exact ⟨noShadowSeq_singleton hT,
    ⟨noShadowSeq_cons hB (noShadowSeq_singleton hT), rwUnpackOr_checkDomain pImp hImp⟩,
    ⟨noShadowSeq_cons hdB (noShadowSeq_singleton hT),
     castRWSequent_checkDomain _ pNotBot hNotBot⟩⟩

theorem rwRefuteBot_rwLen_le {target bot : Form}
    (pImp : RWProof [nnf (.imp (.neg target) bot) .pos])
    (pNotBot : RWProof [nnf bot .neg]) :
    rwLen (rwRefuteBot pImp pNotBot) ≤
      rwLen pImp + rwLen pNotBot + 64 * (nnfLen (nnf target .pos) + nnfLen (nnf bot .pos) + 4) ^ 2 +
        3 * nnfLen (nnf target .pos) + nnfLen (nnf bot .pos) + 16 := by
  have hUnp := rwUnpackOr_rwLen_le (a := nnf target .pos) (b := nnf bot .pos) pImp
  have hEq : rwLen (Γ := [.or (nnf target .pos) (nnf bot .pos)]) pImp = rwLen pImp := rfl
  rw [hEq] at hUnp
  unfold rwRefuteBot
  simp only [rwLen, rwWeaken_rwLen, castRWSequent_rwLen, seqWidth, groupWidth_eq,
    List.map, List.length, listSum]
  have hs : "Cut".length = 3 := rfl
  omega

/-- **Core Three-Track `RWProof` Splice Combinator (`spliceThreeTrackRWProofs`)**:
    Constructively splices closed proofs of:
      - `R1  : G_raw → target`,
      - `R2  : ¬target → B6_law`,
      - `E11 : B6_law → G_raw`,
    into a single closed `TargetCalculus.RWProof [nnf target .pos]` using `3` disjunction
    unpackings and `2` top-level `Cut`s (on `B6_law` and `G_raw`).
    Works polymorphically for ANY `target`, `G_raw`, `B6_law : Form` — tested live in
    Section 5 and instantiated at `target := exists_u_I_form` in Section 3. -/
def spliceThreeTrackRWProofs
    {target G_raw B6_law : Form}
    (pR1  : RWProof [nnf (.imp G_raw target) .pos])
    (pR2  : RWProof [nnf (.imp (.neg target) B6_law) .pos])
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos]) :
    RWProof [nnf target .pos] :=
  let Φ := nnf target .pos
  let B := nnf B6_law .pos
  let G := nnf G_raw .pos
  -- Unpack each implication `[.or ...]` into a 2-formula Tait sequent
  let qR2 : RWProof [Φ, B] := rwUnpackOr pR2
  let qE11 : RWProof [nnf B6_law .neg, G] := rwUnpackOr pE11
  let qR1 : RWProof [nnf G_raw .neg, Φ] := rwUnpackOr pR1
  -- Cut 1 on `B6_law`: `[Φ, B]` + `[¬B, G]` ⊢ `[Φ, G]`
  let qR2W : RWProof [B, Φ, G] :=
    rwWeaken (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl) qR2
  let qE11Dual : RWProof [dualNNF B, G] :=
    castRWSequent (by rw [dualNNF_nnf]; rfl) qE11
  let qE11W : RWProof [dualNNF B, Φ, G] :=
    rwWeaken (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)) qE11Dual
  let qMid : RWProof [Φ, G] := RWProof.cut [Φ, G] B qR2W qE11W
  -- Cut 2 on `G_raw`: `[Φ, G]` + `[¬G, Φ]` ⊢ `[Φ]`
  let qMidW : RWProof [G, Φ] :=
    rwWeaken (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl) qMid
  let qR1Dual : RWProof [dualNNF G, Φ] :=
    castRWSequent (by rw [dualNNF_nnf]; rfl) qR1
  RWProof.cut [Φ] G qMidW qR1Dual

theorem spliceThreeTrackRWProofs_checkDomain
    {target G_raw B6_law : Form}
    (pR1  : RWProof [nnf (.imp G_raw target) .pos]) (hR1 : checkDomain pR1)
    (pR2  : RWProof [nnf (.imp (.neg target) B6_law) .pos]) (hR2 : checkDomain pR2)
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos]) (hE11 : checkDomain pE11) :
    checkDomain (spliceThreeTrackRWProofs pR1 pR2 pE11) := by
  have h1 : noShadowingNNF [] [] (.or (nnf G_raw .neg) (nnf target .pos)) = true :=
    checkDomain_root_noShadow pR1 hR1 _ List.mem_cons_self
  have h2 : noShadowingNNF [] [] (.or (nnf target .pos) (nnf B6_law .pos)) = true :=
    checkDomain_root_noShadow pR2 hR2 _ List.mem_cons_self
  simp only [noShadowingNNF, Bool.and_eq_true] at h1 h2
  have hΦ : noShadowingNNF [] [] (nnf target .pos) = true := h1.2
  have hG : noShadowingNNF [] [] (nnf G_raw .pos) = true := by
    rw [← noShadowing_neg_eq_pos]; exact h1.1
  have hB : noShadowingNNF [] [] (nnf B6_law .pos) = true := h2.2
  have hdB : noShadowingNNF [] [] (dualNNF (nnf B6_law .pos)) = true := noShadowing_dual hB
  have hΦG : noShadowSeq [nnf target .pos, nnf G_raw .pos] :=
    noShadowSeq_cons hΦ (noShadowSeq_singleton hG)
  unfold spliceThreeTrackRWProofs rwWeaken
  exact ⟨noShadowSeq_singleton hΦ,
    ⟨noShadowSeq_cons hG (noShadowSeq_singleton hΦ),
     hΦG,
     ⟨noShadowSeq_cons hB hΦG, rwUnpackOr_checkDomain pR2 hR2⟩,
     ⟨noShadowSeq_cons hdB hΦG, castRWSequent_checkDomain _ _ (rwUnpackOr_checkDomain pE11 hE11)⟩⟩,
    castRWSequent_checkDomain _ _ (rwUnpackOr_checkDomain pR1 hR1)⟩

/-- Exact closed-form polynomial `rwLen` bound for `spliceThreeTrackRWProofs` in terms of
    `M := max (rwLen pR1) (max (rwLen pR2) (rwLen pE11))` ONLY (zero external formula-width
    assumptions required!). -/
theorem spliceThreeTrackRWProofs_rwLen_le
    {target G_raw B6_law : Form}
    (pR1  : RWProof [nnf (.imp G_raw target) .pos])
    (pR2  : RWProof [nnf (.imp (.neg target) B6_law) .pos])
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos]) :
    let M := max (rwLen pR1) (max (rwLen pR2) (rwLen pE11))
    rwLen (spliceThreeTrackRWProofs pR1 pR2 pE11) ≤ 65536 * (M + 4) ^ 2 := by
  intro M
  have hM1 : rwLen pR1 ≤ M := Nat.le_max_left _ _
  have hM2 : rwLen pR2 ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hM3 : rwLen pE11 ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  -- Automatic formula-length bounds from singleton `rwLen`!
  have hLen1 : nnfLen (nnf (.imp G_raw target) .pos) ≤ M :=
    Nat.le_trans (nnfLen_le_rwLen_singleton pR1) hM1
  have hLen2 : nnfLen (nnf (.imp (.neg target) B6_law) .pos) ≤ M :=
    Nat.le_trans (nnfLen_le_rwLen_singleton pR2) hM2
  have hLen3 : nnfLen (nnf (.imp B6_law G_raw) .pos) ≤ M :=
    Nat.le_trans (nnfLen_le_rwLen_singleton pE11) hM3
  simp only [nnf, nnfLen, Polarity.flip] at hLen1 hLen2 hLen3
  have hΦ : nnfLen (nnf target .pos) ≤ M := by omega
  have hGn : nnfLen (nnf G_raw .neg) ≤ M := by omega
  have hGp : nnfLen (nnf G_raw .pos) ≤ M := by omega
  have hBn : nnfLen (nnf B6_law .neg) ≤ M := by omega
  have hBp : nnfLen (nnf B6_law .pos) ≤ M := by omega
  have hUnp1 := rwUnpackOr_rwLen_le (a := nnf G_raw .neg) (b := nnf target .pos) pR1
  have hUnp2 := rwUnpackOr_rwLen_le (a := nnf target .pos) (b := nnf B6_law .pos) pR2
  have hUnp3 := rwUnpackOr_rwLen_le (a := nnf B6_law .neg) (b := nnf G_raw .pos) pE11
  have hSqBound : ∀ {a b : Nat}, a ≤ M → b ≤ M → (a + b + 4) ^ 2 ≤ 4 * (M + 4) ^ 2 := by
    intro a b ha hb
    have h1 : a + b + 4 ≤ 2 * (M + 4) := by omega
    have h2 : (a + b + 4) ^ 2 ≤ (2 * (M + 4)) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_nat h1 h1
    exact (two_mul_sq (M + 4)) ▸ h2
  have hS1 : (nnfLen (nnf G_raw .neg) + nnfLen (nnf target .pos) + 4) ^ 2 ≤ 4 * (M + 4) ^ 2 :=
    hSqBound hGn hΦ
  have hS2 : (nnfLen (nnf target .pos) + nnfLen (nnf B6_law .pos) + 4) ^ 2 ≤ 4 * (M + 4) ^ 2 :=
    hSqBound hΦ hBp
  have hS3 : (nnfLen (nnf B6_law .neg) + nnfLen (nnf G_raw .pos) + 4) ^ 2 ≤ 4 * (M + 4) ^ 2 :=
    hSqBound hBn hGp
  have hU1 : rwLen (rwUnpackOr (a := nnf G_raw .neg) (b := nnf target .pos) pR1) ≤ M + 64 * (4 * (M + 4) ^ 2) :=
    Nat.le_trans hUnp1 (Nat.add_le_add hM1 (Nat.mul_le_mul_left 64 hS1))
  have hU2 : rwLen (rwUnpackOr (a := nnf target .pos) (b := nnf B6_law .pos) pR2) ≤ M + 64 * (4 * (M + 4) ^ 2) :=
    Nat.le_trans hUnp2 (Nat.add_le_add hM2 (Nat.mul_le_mul_left 64 hS2))
  have hU3 : rwLen (rwUnpackOr (a := nnf B6_law .neg) (b := nnf G_raw .pos) pE11) ≤ M + 64 * (4 * (M + 4) ^ 2) :=
    Nat.le_trans hUnp3 (Nat.add_le_add hM3 (Nat.mul_le_mul_left 64 hS3))
  have hLin : 4 * (M + 4) ≤ (M + 4) ^ 2 := by
    rw [Nat.pow_two]; exact mul_le_mul_nat (by omega) (Nat.le_refl _)
  unfold spliceThreeTrackRWProofs
  simp only [rwLen, rwWeaken_rwLen, castRWSequent_rwLen, seqWidth, groupWidth_eq,
    List.map, List.length, listSum]
  have hs : "Cut".length = 3 := rfl
  omega

/-- Tower-level bound for `spliceThreeTrackRWProofs`: if each track proof has `rwLen ≤ tower k`
    with `k ≥ 3`, the spliced proof has `rwLen ≤ tower (k + 2)`. -/
theorem spliceThreeTrackRWProofs_rwLen_le_tower
    {target G_raw B6_law : Form} {k : Nat} (hk : 3 ≤ k)
    (pR1  : RWProof [nnf (.imp G_raw target) .pos]) (hLenR1 : rwLen pR1 ≤ ProtocolC.FriedmanBridge.tower k)
    (pR2  : RWProof [nnf (.imp (.neg target) B6_law) .pos]) (hLenR2 : rwLen pR2 ≤ ProtocolC.FriedmanBridge.tower k)
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos]) (hLenE11 : rwLen pE11 ≤ ProtocolC.FriedmanBridge.tower k) :
    rwLen (spliceThreeTrackRWProofs pR1 pR2 pE11) ≤ ProtocolC.FriedmanBridge.tower (k + 2) := by
  have hM : max (rwLen pR1) (max (rwLen pR2) (rwLen pE11)) ≤ ProtocolC.FriedmanBridge.tower k := by
    omega
  exact Nat.le_trans (spliceThreeTrackRWProofs_rwLen_le pR1 pR2 pE11)
    (quad_overhead_le_tower_add_two hk hM)

/-- Contradiction-variant 3-track splice (`R2: ¬target → B6`, `E11: B6 → G`, `R1: G → bot`,
    plus closed refutation `pNotBot: ¬bot`) yielding `RWProof [nnf target .pos]`. -/
def spliceThreeTrackContradictionRWProofs
    {target G_raw B6_law bot : Form}
    (pR1  : RWProof [nnf (.imp G_raw bot) .pos])
    (pR2  : RWProof [nnf (.imp (.neg target) B6_law) .pos])
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos])
    (pNotBot : RWProof [nnf bot .neg]) :
    RWProof [nnf target .pos] :=
  let Φ := nnf target .pos
  let B := nnf B6_law .pos
  let G := nnf G_raw .pos
  let Bot := nnf bot .pos
  let qR2 : RWProof [Φ, B] := rwUnpackOr pR2
  let qE11 : RWProof [nnf B6_law .neg, G] := rwUnpackOr pE11
  let qR1 : RWProof [nnf G_raw .neg, Bot] := rwUnpackOr pR1
  -- Cut 1 on `B6_law`: `[Φ, B]` + `[¬B, G]` ⊢ `[Φ, G]`
  let qR2W : RWProof [B, Φ, G] :=
    rwWeaken (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl) qR2
  let qE11Dual : RWProof [dualNNF B, G] := castRWSequent (by rw [dualNNF_nnf]; rfl) qE11
  let qE11W : RWProof [dualNNF B, Φ, G] :=
    rwWeaken (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)) qE11Dual
  let qMid1 : RWProof [Φ, G] := RWProof.cut [Φ, G] B qR2W qE11W
  -- Cut 2 on `G_raw`: `[Φ, G]` + `[¬G, Bot]` ⊢ `[Φ, Bot]`
  let qMid1W : RWProof [G, Φ, Bot] :=
    rwWeaken (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl) qMid1
  let qR1Dual : RWProof [dualNNF G, Bot] := castRWSequent (by rw [dualNNF_nnf]; rfl) qR1
  let qR1W : RWProof [dualNNF G, Φ, Bot] :=
    rwWeaken (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)) qR1Dual
  let qMid2 : RWProof [Φ, Bot] := RWProof.cut [Φ, Bot] G qMid1W qR1W
  -- Cut 3 on `bot`: `[Φ, Bot]` + `[¬Bot]` ⊢ `[Φ]`
  let qMid2W : RWProof [Bot, Φ] :=
    rwWeaken (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl; exact Or.inr rfl; exact Or.inl rfl) qMid2
  let pNotBotDual : RWProof [dualNNF Bot] := castRWSequent (by rw [dualNNF_nnf]; rfl) pNotBot
  let pNotBotW : RWProof [dualNNF Bot, Φ] :=
    rwWeaken (fun f hf => by
      simp only [List.mem_singleton] at hf; subst hf; exact List.mem_cons_self) pNotBotDual
  RWProof.cut [Φ] Bot qMid2W pNotBotW

theorem spliceThreeTrackContradictionRWProofs_checkDomain
    {target G_raw B6_law bot : Form}
    (pR1  : RWProof [nnf (.imp G_raw bot) .pos]) (hR1 : checkDomain pR1)
    (pR2  : RWProof [nnf (.imp (.neg target) B6_law) .pos]) (hR2 : checkDomain pR2)
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos]) (hE11 : checkDomain pE11)
    (pNotBot : RWProof [nnf bot .neg]) (hNotBot : checkDomain pNotBot) :
    checkDomain (spliceThreeTrackContradictionRWProofs pR1 pR2 pE11 pNotBot) := by
  have h1 : noShadowingNNF [] [] (.or (nnf G_raw .neg) (nnf bot .pos)) = true :=
    checkDomain_root_noShadow pR1 hR1 _ List.mem_cons_self
  have h2 : noShadowingNNF [] [] (.or (nnf target .pos) (nnf B6_law .pos)) = true :=
    checkDomain_root_noShadow pR2 hR2 _ List.mem_cons_self
  simp only [noShadowingNNF, Bool.and_eq_true] at h1 h2
  have hΦ : noShadowingNNF [] [] (nnf target .pos) = true := h2.1
  have hB : noShadowingNNF [] [] (nnf B6_law .pos) = true := h2.2
  have hG : noShadowingNNF [] [] (nnf G_raw .pos) = true := by
    rw [← noShadowing_neg_eq_pos]; exact h1.1
  have hBot : noShadowingNNF [] [] (nnf bot .pos) = true := h1.2
  have hdB : noShadowingNNF [] [] (dualNNF (nnf B6_law .pos)) = true := noShadowing_dual hB
  have hdG : noShadowingNNF [] [] (dualNNF (nnf G_raw .pos)) = true := noShadowing_dual hG
  have hdBot : noShadowingNNF [] [] (dualNNF (nnf bot .pos)) = true := noShadowing_dual hBot
  have hΦG : noShadowSeq [nnf target .pos, nnf G_raw .pos] :=
    noShadowSeq_cons hΦ (noShadowSeq_singleton hG)
  have hΦBot : noShadowSeq [nnf target .pos, nnf bot .pos] :=
    noShadowSeq_cons hΦ (noShadowSeq_singleton hBot)
  unfold spliceThreeTrackContradictionRWProofs rwWeaken
  exact ⟨noShadowSeq_singleton hΦ,
    ⟨noShadowSeq_cons hBot (noShadowSeq_singleton hΦ),
     hΦBot,
     ⟨noShadowSeq_cons hG hΦBot,
      hΦG,
      ⟨noShadowSeq_cons hB hΦG, rwUnpackOr_checkDomain pR2 hR2⟩,
      ⟨noShadowSeq_cons hdB hΦG, castRWSequent_checkDomain _ _ (rwUnpackOr_checkDomain pE11 hE11)⟩⟩,
     ⟨noShadowSeq_cons hdG hΦBot, castRWSequent_checkDomain _ _ (rwUnpackOr_checkDomain pR1 hR1)⟩⟩,
    ⟨noShadowSeq_cons hdBot (noShadowSeq_singleton hΦ),
     castRWSequent_checkDomain _ pNotBot hNotBot⟩⟩

theorem spliceThreeTrackContradictionRWProofs_rwLen_le
    {target G_raw B6_law bot : Form}
    (pR1  : RWProof [nnf (.imp G_raw bot) .pos])
    (pR2  : RWProof [nnf (.imp (.neg target) B6_law) .pos])
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos])
    (pNotBot : RWProof [nnf bot .neg]) :
    let M := max (max (rwLen pR1) (rwLen pR2)) (max (rwLen pE11) (rwLen pNotBot))
    rwLen (spliceThreeTrackContradictionRWProofs pR1 pR2 pE11 pNotBot) ≤ 65536 * (M + 4) ^ 2 := by
  intro M
  have hM1 : rwLen pR1 ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hM2 : rwLen pR2 ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hM3 : rwLen pE11 ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hM4 : rwLen pNotBot ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hLen1 : nnfLen (nnf (.imp G_raw bot) .pos) ≤ M :=
    Nat.le_trans (nnfLen_le_rwLen_singleton pR1) hM1
  have hLen2 : nnfLen (nnf (.imp (.neg target) B6_law) .pos) ≤ M :=
    Nat.le_trans (nnfLen_le_rwLen_singleton pR2) hM2
  have hLen3 : nnfLen (nnf (.imp B6_law G_raw) .pos) ≤ M :=
    Nat.le_trans (nnfLen_le_rwLen_singleton pE11) hM3
  simp only [nnf, nnfLen, Polarity.flip] at hLen1 hLen2 hLen3
  have hΦ : nnfLen (nnf target .pos) ≤ M := by omega
  have hGn : nnfLen (nnf G_raw .neg) ≤ M := by omega
  have hGp : nnfLen (nnf G_raw .pos) ≤ M := by omega
  have hBn : nnfLen (nnf B6_law .neg) ≤ M := by omega
  have hBp : nnfLen (nnf B6_law .pos) ≤ M := by omega
  have hBot : nnfLen (nnf bot .pos) ≤ M := by omega
  have hUnp1 := rwUnpackOr_rwLen_le (a := nnf G_raw .neg) (b := nnf bot .pos) pR1
  have hUnp2 := rwUnpackOr_rwLen_le (a := nnf target .pos) (b := nnf B6_law .pos) pR2
  have hUnp3 := rwUnpackOr_rwLen_le (a := nnf B6_law .neg) (b := nnf G_raw .pos) pE11
  have hSqBound : ∀ {a b : Nat}, a ≤ M → b ≤ M → (a + b + 4) ^ 2 ≤ 4 * (M + 4) ^ 2 := by
    intro a b ha hb
    have h1 : a + b + 4 ≤ 2 * (M + 4) := by omega
    have h2 : (a + b + 4) ^ 2 ≤ (2 * (M + 4)) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_nat h1 h1
    exact (two_mul_sq (M + 4)) ▸ h2
  have hS1 := hSqBound hGn hBot
  have hS2 := hSqBound hΦ hBp
  have hS3 := hSqBound hBn hGp
  have hU1 : rwLen (rwUnpackOr (a := nnf G_raw .neg) (b := nnf bot .pos) pR1) ≤ M + 64 * (4 * (M + 4) ^ 2) :=
    Nat.le_trans hUnp1 (Nat.add_le_add hM1 (Nat.mul_le_mul_left 64 hS1))
  have hU2 : rwLen (rwUnpackOr (a := nnf target .pos) (b := nnf B6_law .pos) pR2) ≤ M + 64 * (4 * (M + 4) ^ 2) :=
    Nat.le_trans hUnp2 (Nat.add_le_add hM2 (Nat.mul_le_mul_left 64 hS2))
  have hU3 : rwLen (rwUnpackOr (a := nnf B6_law .neg) (b := nnf G_raw .pos) pE11) ≤ M + 64 * (4 * (M + 4) ^ 2) :=
    Nat.le_trans hUnp3 (Nat.add_le_add hM3 (Nat.mul_le_mul_left 64 hS3))
  have hLin : 4 * (M + 4) ≤ (M + 4) ^ 2 := by
    rw [Nat.pow_two]; exact mul_le_mul_nat (by omega) (Nat.le_refl _)
  unfold spliceThreeTrackContradictionRWProofs
  simp only [rwLen, rwWeaken_rwLen, castRWSequent_rwLen, seqWidth, groupWidth_eq,
    List.map, List.length, listSum]
  have hs : "Cut".length = 3 := rfl
  omega

/-! ## Section 3. The Four Plug-In Final Assembly Combinators (`0` Custom Axioms!) -/

/-- **Plug-In Combinator 1 (`assemble_from_three_track_rwProofs`)**:
    Given closed `checkDomain`-passing `RWProof`s of:
      (a) `R1  : G_raw → exists_u_I_form` (`rwLen ≤ tower 990`),
      (b) `R2  : ¬exists_u_I_form → B6_law` (`rwLen ≤ tower 990`),
      (c) `E11 : B6_law → G_raw` (`rwLen ≤ tower 990`),
    constructively splices them into `ClosedExistsUIWitness` with proved
    `rwLen ≤ tower 992 < tower 1000`.
    **Axioms:** STRICTLY `⊆ {propext, Classical.choice, Quot.sound}`. -/
theorem assemble_from_three_track_rwProofs
    {G_raw B6_law : Form}
    (pR1  : RWProof [nnf (.imp G_raw exists_u_I_form) .pos])
    (hDomR1 : checkDomain pR1)
    (hLenR1 : rwLen pR1 ≤ ProtocolC.FriedmanBridge.tower 990)
    (pR2  : RWProof [nnf (.imp (.neg exists_u_I_form) B6_law) .pos])
    (hDomR2 : checkDomain pR2)
    (hLenR2 : rwLen pR2 ≤ ProtocolC.FriedmanBridge.tower 990)
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos])
    (hDomE11 : checkDomain pE11)
    (hLenE11 : rwLen pE11 ≤ ProtocolC.FriedmanBridge.tower 990) :
    ClosedExistsUIWitness := by
  refine ⟨spliceThreeTrackRWProofs pR1 pR2 pE11,
    spliceThreeTrackRWProofs_checkDomain pR1 hDomR1 pR2 hDomR2 pE11 hDomE11, ?_⟩
  exact Nat.le_trans
    (spliceThreeTrackRWProofs_rwLen_le_tower (by decide : 3 ≤ 990) pR1 hLenR1 pR2 hLenR2 pE11 hLenE11)
    (friedman_tower_mono (by decide : 992 ≤ 1000))

/-- **Plug-In Combinator 1B (`assemble_from_three_track_contradiction_rwProofs`)**:
    Equivalent `(¬exists_u_I_form → bot)` + `¬bot` formulation of 3-track assembly
    (`R2: ¬exists_u_I_form → B6_law`, `E11: B6_law → G_raw`, `R1: G_raw → bot`, `pNotBot: ¬bot`,
    each with `rwLen ≤ tower 990`) producing `ClosedExistsUIWitness` with `rwLen ≤ tower 992 < tower 1000`.
    **Axioms:** STRICTLY `⊆ {propext, Classical.choice, Quot.sound}`. -/
theorem assemble_from_three_track_contradiction_rwProofs
    {G_raw B6_law bot : Form}
    (pR1  : RWProof [nnf (.imp G_raw bot) .pos])
    (hDomR1 : checkDomain pR1)
    (hLenR1 : rwLen pR1 ≤ ProtocolC.FriedmanBridge.tower 990)
    (pR2  : RWProof [nnf (.imp (.neg exists_u_I_form) B6_law) .pos])
    (hDomR2 : checkDomain pR2)
    (hLenR2 : rwLen pR2 ≤ ProtocolC.FriedmanBridge.tower 990)
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos])
    (hDomE11 : checkDomain pE11)
    (hLenE11 : rwLen pE11 ≤ ProtocolC.FriedmanBridge.tower 990)
    (pNotBot : RWProof [nnf bot .neg])
    (hDomNotBot : checkDomain pNotBot)
    (hLenNotBot : rwLen pNotBot ≤ ProtocolC.FriedmanBridge.tower 990) :
    ClosedExistsUIWitness := by
  refine ⟨spliceThreeTrackContradictionRWProofs pR1 pR2 pE11 pNotBot,
    spliceThreeTrackContradictionRWProofs_checkDomain pR1 hDomR1 pR2 hDomR2 pE11 hDomE11 pNotBot hDomNotBot, ?_⟩
  have hM : max (max (rwLen pR1) (rwLen pR2)) (max (rwLen pE11) (rwLen pNotBot)) ≤
      ProtocolC.FriedmanBridge.tower 990 := by omega
  exact Nat.le_trans
    (spliceThreeTrackContradictionRWProofs_rwLen_le pR1 pR2 pE11 pNotBot)
    (quad_overhead_le_tower_1000 (by decide : 3 ≤ 990) (by decide : 990 + 2 ≤ 1000) hM)

/-- **Plug-In Combinator 2 (`assemble_from_verified_cutDAG`)**:
    Compiles ANY acyclic `VerifiedReplay.CutDAG` passing `CertifiedShardCompilation.analyzeCutDAG`
    with `vrFormToTC target = exists_u_I_form` and `totalCap ≤ FriedmanBridge.tower 1000` directly
    into `ClosedExistsUIWitness`.
    **Axioms:** STRICTLY `⊆ {propext, Classical.choice, Quot.sound}`. -/
theorem assemble_from_verified_cutDAG
    (dag : ProtocolC.VerifiedReplay.CutDAG)
    (target : ProtocolC.VerifiedReplay.Formula)
    (totalCap : Nat)
    (hA : CertifiedShardCompilation.analyzeCutDAG dag = some (target, totalCap))
    (hTarget : NatDedToRWCompiler.vrFormToTC target = exists_u_I_form)
    (hCap : totalCap ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ClosedExistsUIWitness := by
  have hCapR : totalCap ≤ ProtocolC.ReceiptComposition.tower 1000 := by
    rw [receipt_tower_eq_friedman_tower 1000]; exact hCap
  let ⟨p, hDom, hLen⟩ :=
    verifiedCutDAG_to_rwProof_exists_u_I dag target totalCap hA hTarget hCapR
  exact ⟨p, hDom, hLen⟩

/-- **Plug-In Combinator 2B (`assemble_from_checkDed_noShadow`)**:
    Single-`DedDAG` convenience bridge using `CheckDedNoShadowBridge.compileCheckDed_certified_of_noShadow`
    for a monolithically verified `VerifiedReplay.DedDAG` with `checkLinesNoShadow dag = true`.
    **Axioms:** STRICTLY `⊆ {propext, Classical.choice, Quot.sound}`. -/
theorem assemble_from_checkDed_noShadow
    (dag : ProtocolC.VerifiedReplay.DedDAG)
    (target : ProtocolC.VerifiedReplay.Formula)
    (hCheck : ProtocolC.VerifiedReplay.checkDed dag = some target)
    (hArith : dagArithInd dag = true)
    (hNS : ProtocolC.CheckDedNoShadowBridge.checkLinesNoShadow dag = true)
    (hTarget : NatDedToRWCompiler.vrFormToTC target = exists_u_I_form)
    (hCap :
      let d := ProtocolC.CheckDedNoShadowBridge.checkDed_to_NatDed_public dag target hCheck hArith
      dedNodes d * localStepCap (dedMaxWidth d) ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ClosedExistsUIWitness := by
  let ⟨p0, hDom0, hLen0⟩ :=
    ProtocolC.CheckDedNoShadowBridge.compileCheckDed_certified_of_noShadow dag target hCheck hArith hNS
  let p : RWProof [nnf exists_u_I_form .pos] := castRWSequent (by rw [hTarget]) p0
  refine ⟨p, castRWSequent_checkDomain _ p0 hDom0, ?_⟩
  rw [castRWSequent_rwLen]
  exact Nat.le_trans hLen0 hCap

/-- **Plug-In Combinator 3 (`assemble_from_alpha_remediated_cutDAG`)**:
    Takes ANY shadowed `VerifiedReplay.CutDAG` whose α-remediation via
    `AlphaRemediatedShardCompilation.remediateCutDAG` passes `analyzeCutDAG` with exact target
    recovery `vrFormToTC remTarget = exists_u_I_form` (guaranteed whenever intermediate nodes
    are shadowed since `exists_u_I_form` itself is shadowing-free!) and `totalCap ≤ tower 1000`,
    producing `ClosedExistsUIWitness`.
    **Axioms:** STRICTLY `⊆ {propext, Classical.choice, Quot.sound}`. -/
theorem assemble_from_alpha_remediated_cutDAG
    (dag : ProtocolC.VerifiedReplay.CutDAG)
    (remTarget : ProtocolC.VerifiedReplay.Formula)
    (totalCap : Nat)
    (hA : CertifiedShardCompilation.analyzeCutDAG
            (AlphaRemediatedShardCompilation.remediateCutDAG dag) = some (remTarget, totalCap))
    (hTarget : NatDedToRWCompiler.vrFormToTC remTarget = exists_u_I_form)
    (hCap : totalCap ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ClosedExistsUIWitness :=
  assemble_from_verified_cutDAG
    (AlphaRemediatedShardCompilation.remediateCutDAG dag) remTarget totalCap hA hTarget hCap

/-- **Plug-In Combinator 3B (`assemble_from_alpha_remediated_cutDAG_alphaBridge`)**:
    General α-remediated `CutDAG` assembly even when the remediated root formula `remTarget`
    differs from literal `exists_u_I_form` by bound-variable α-renaming (`AlphaEquiv`):
    compiles `remediateCutDAG dag`, then applies ONE `Cut` via
    `AlphaRemediatedShardCompilation.rwProof_cut_bridge_single` + `AlphaNormProofLifting.rwProof_of_alphaEquiv`
    + `TargetFormulaAdmissibilityCert.exists_u_I_pos_noShadowing` to land on exact literal
    `[nnf exists_u_I_form .pos]`.
    **Axioms:** STRICTLY `⊆ {propext, Classical.choice, Quot.sound}`. -/
theorem assemble_from_alpha_remediated_cutDAG_alphaBridge
    (dag : ProtocolC.VerifiedReplay.CutDAG)
    (remTarget : ProtocolC.VerifiedReplay.Formula)
    (totalCap : Nat)
    (hA : CertifiedShardCompilation.analyzeCutDAG
            (AlphaRemediatedShardCompilation.remediateCutDAG dag) = some (remTarget, totalCap))
    (hCapBase : totalCap ≤ ProtocolC.FriedmanBridge.tower 1000)
    (hα : AlphaEquiv (nnf (vrFormToTC remTarget) .pos) (nnf exists_u_I_form .pos))
    (hnsRem : noShadowingNNF [] [] (nnf (vrFormToTC remTarget) .pos) = true)
    (hCapTotal :
      totalCap + singleCutBridgeOverhead
        (nnf (vrFormToTC remTarget) .pos) (nnf exists_u_I_form .pos)
        (rwLen (rwProof_of_alphaEquiv (nnf (vrFormToTC remTarget) .pos) (nnf exists_u_I_form .pos)
          hα hnsRem exists_u_I_pos_noShadowing).1)
      ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ClosedExistsUIWitness := by
  have hCapR : totalCap ≤ ProtocolC.ReceiptComposition.tower 1000 := by
    rw [receipt_tower_eq_friedman_tower 1000]; exact hCapBase
  let ⟨pRem, hDomRem, hLenRem, _⟩ :=
    compileCutDAG_certified_below_tower_1000
      (AlphaRemediatedShardCompilation.remediateCutDAG dag) remTarget totalCap hA hCapR
  let br := rwProof_of_alphaEquiv (nnf (vrFormToTC remTarget) .pos) (nnf exists_u_I_form .pos)
    hα hnsRem exists_u_I_pos_noShadowing
  let q := rwProof_cut_bridge_single pRem hDomRem br.1 br.2 hnsRem exists_u_I_pos_noShadowing
  refine ⟨q.1, q.2, ?_⟩
  dsimp only [q, br]
  rw [rwProof_cut_bridge_single_rwLen]
  exact Nat.le_trans (Nat.add_le_add_right hLenRem _) hCapTotal

/-- **Plug-In Combinator 4 (`assemble_from_negation_refutation_rwProof`)**:
    Classical Double-Negation Elimination (`DNE`) discharge: takes ANY closed `checkDomain`-passing
    `RWProof [nnf (.neg exists_u_I_form) .neg]` with `rwLen p ≤ tower 995` (strictly `< tower 1000`)
    and returns `ClosedExistsUIWitness` directly (with zero `rwLen` overhead since
    `nnf (.neg φ) .neg = nnf φ .pos` definitionally in NNF).

    *Soundness Note:* A proof of `[nnf exists_u_I_form .pos, nnf exists_u_I_form .neg]` is
    tautological Excluded Middle (`Φ ∨ ¬Φ`, provable for every formula via `rwIdentity`) and
    cannot soundly collapse to `[nnf exists_u_I_form .pos]`. The three genuine refutation /
    contraction endpoints (`[nnf (.neg Φ) .neg]`, `[nnf (.imp (.neg Φ) Φ) .pos]`,
    `[nnf Φ .pos, nnf Φ .pos]`, and `[nnf (.imp (.neg Φ) ⊥) .pos]`) are all provided below.
    **Axioms:** STRICTLY `⊆ {propext, Classical.choice, Quot.sound}`. -/
theorem assemble_from_negation_refutation_rwProof
    (p : RWProof [nnf (.neg exists_u_I_form) .neg])
    (hDom : checkDomain p)
    (hLen : rwLen p ≤ ProtocolC.FriedmanBridge.tower 995) :
    ClosedExistsUIWitness := by
  have hLt : rwLen p < ProtocolC.FriedmanBridge.tower 1000 :=
    Nat.lt_of_le_of_lt hLen (friedman_tower_strictMono (by decide : 995 < 1000))
  exact ⟨p, hDom, Nat.le_of_lt hLt⟩

private theorem nnfLen_or_left_le {a b : NNFForm} (p : RWProof [.or a b]) :
    nnfLen a ≤ rwLen p := by
  have h := nnfLen_le_rwLen_singleton p
  simp only [nnfLen] at h
  omega

/-- **Plug-In Combinator 4B (`assemble_from_reductio_imp_rwProof`)**:
    Classical Clavius / Reductio (`¬exists_u_I_form → exists_u_I_form`, i.e., `[.or Φ Φ]`)
    contraction discharge: takes ANY closed `checkDomain`-passing
    `RWProof [nnf (.imp (.neg exists_u_I_form) exists_u_I_form) .pos]` with `rwLen p ≤ tower 995`
    and contracts it via `rwContractOr` into `ClosedExistsUIWitness` with proved
    `rwLen ≤ tower 997 < tower 1000`.
    **Axioms:** STRICTLY `⊆ {propext, Classical.choice, Quot.sound}`. -/
theorem assemble_from_reductio_imp_rwProof
    (p : RWProof [nnf (.imp (.neg exists_u_I_form) exists_u_I_form) .pos])
    (hDom : checkDomain p)
    (hLen : rwLen p ≤ ProtocolC.FriedmanBridge.tower 995) :
    ClosedExistsUIWitness := by
  refine ⟨rwContractOr (φ := nnf exists_u_I_form .pos) p,
    rwContractOr_checkDomain (φ := nnf exists_u_I_form .pos) p hDom, ?_⟩
  have h1 : rwLen (rwContractOr (φ := nnf exists_u_I_form .pos) p) ≤
      rwLen p + 64 * (nnfLen (nnf exists_u_I_form .pos) + nnfLen (nnf exists_u_I_form .pos) + 4) ^ 2 :=
    rwContractOr_rwLen_le (φ := nnf exists_u_I_form .pos) p
  have hΦ : nnfLen (nnf exists_u_I_form .pos) ≤ rwLen p :=
    nnfLen_or_left_le (a := nnf exists_u_I_form .pos) (b := nnf exists_u_I_form .pos) p
  have hSq : (nnfLen (nnf exists_u_I_form .pos) + nnfLen (nnf exists_u_I_form .pos) + 4) ^ 2 ≤
      4 * (rwLen p + 4) ^ 2 := by
    have ha : nnfLen (nnf exists_u_I_form .pos) + nnfLen (nnf exists_u_I_form .pos) + 4 ≤
        2 * (rwLen p + 4) := by omega
    have hb : (nnfLen (nnf exists_u_I_form .pos) + nnfLen (nnf exists_u_I_form .pos) + 4) ^ 2 ≤
        (2 * (rwLen p + 4)) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_nat ha ha
    exact (two_mul_sq (rwLen p + 4)) ▸ hb
  have hLin : 4 * (rwLen p + 4) ≤ (rwLen p + 4) ^ 2 := by
    rw [Nat.pow_two]; exact mul_le_mul_nat (by omega) (Nat.le_refl _)
  have hTot : rwLen (rwContractOr (φ := nnf exists_u_I_form .pos) p) ≤ 65536 * (rwLen p + 4) ^ 2 := by
    omega
  exact Nat.le_trans hTot
    (quad_overhead_le_tower_1000 (by decide : 3 ≤ 995) (by decide : 995 + 2 ≤ 1000) hLen)

/-- **Plug-In Combinator 4C (`assemble_from_double_pos_rwProof`)**:
    Zero-overhead contraction from a duplicated sequent
    `RWProof [nnf exists_u_I_form .pos, nnf exists_u_I_form .pos]` (`rwLen ≤ tower 995`)
    into `ClosedExistsUIWitness` (`rwLen < tower 1000`).
    **Axioms:** STRICTLY `⊆ {propext, Classical.choice, Quot.sound}`. -/
theorem assemble_from_double_pos_rwProof
    (p : RWProof [nnf exists_u_I_form .pos, nnf exists_u_I_form .pos])
    (hDom : checkDomain p)
    (hLen : rwLen p ≤ ProtocolC.FriedmanBridge.tower 995) :
    ClosedExistsUIWitness := by
  refine ⟨rwContractDup p, rwContractDup_checkDomain p hDom, ?_⟩
  rw [rwContractDup_rwLen]
  exact Nat.le_of_lt (Nat.lt_of_le_of_lt hLen (friedman_tower_strictMono (by decide : 995 < 1000)))

/-- **Plug-In Combinator 4D (`assemble_from_falsum_refutation_rwProof`)**:
    Discharges a classical refutation `¬exists_u_I_form → ¬(0 = 0)` (`rwLen ≤ tower 995`)
    via one `Cut` against `RWProof.reflex [] .zero` into `ClosedExistsUIWitness`
    (`rwLen ≤ tower 997 < tower 1000`).
    **Axioms:** STRICTLY `⊆ {propext, Classical.choice, Quot.sound}`. -/
theorem assemble_from_falsum_refutation_rwProof
    (p : RWProof [nnf (.imp (.neg exists_u_I_form) (.neg (.eq .zero .zero))) .pos])
    (hDom : checkDomain p)
    (hLen : rwLen p ≤ ProtocolC.FriedmanBridge.tower 995) :
    ClosedExistsUIWitness := by
  let pRefl : RWProof [nnf (.neg (.eq .zero .zero)) .neg] := RWProof.reflex [] .zero
  have hDomRefl : checkDomain pRefl := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; rfl
  refine ⟨rwRefuteBot p pRefl, rwRefuteBot_checkDomain p hDom pRefl hDomRefl, ?_⟩
  have h1 := rwRefuteBot_rwLen_le p pRefl
  have hReflLen : rwLen pRefl = 18 := by decide
  have hBotLen : nnfLen (nnf (.neg (.eq .zero .zero)) .pos) = 4 := rfl
  have hΦ : nnfLen (nnf exists_u_I_form .pos) ≤ rwLen p :=
    nnfLen_or_left_le (a := nnf exists_u_I_form .pos) (b := .neq .zero .zero) p
  have hSq : (nnfLen (nnf exists_u_I_form .pos) + 4 + 4) ^ 2 ≤ 4 * (rwLen p + 4) ^ 2 := by
    have ha : nnfLen (nnf exists_u_I_form .pos) + 4 + 4 ≤ 2 * (rwLen p + 4) := by omega
    have hb : (nnfLen (nnf exists_u_I_form .pos) + 4 + 4) ^ 2 ≤ (2 * (rwLen p + 4)) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact mul_le_mul_nat ha ha
    exact (two_mul_sq (rwLen p + 4)) ▸ hb
  have hLin : 4 * (rwLen p + 4) ≤ (rwLen p + 4) ^ 2 := by
    rw [Nat.pow_two]; exact mul_le_mul_nat (by omega) (Nat.le_refl _)
  rw [hReflLen, hBotLen] at h1
  have hTot : rwLen (rwRefuteBot p pRefl) ≤ 65536 * (rwLen p + 4) ^ 2 := by omega
  exact Nat.le_trans hTot
    (quad_overhead_le_tower_1000 (by decide : 3 ≤ 995) (by decide : 995 + 2 ≤ 1000) hLen)

/-! ## Section 4. Direct Conditional Wiring to `UnconditionalCutDAGToTree3`
    (`ClosedExistsUIWitness` Kept Explicitly as an Input Hypothesis!) -/

/-- **Conditional Zero-Contract Kruskal-Free Master Wiring (`ClosedExistsUIWitness → Non-5-Colorable Graph + HasValidTreeSeq 3`)**:
    Wires `ClosedExistsUIWitness` (explicit input hypothesis — NOT claimed proved here) directly
    into `UnconditionalCutDAGToTree3.unconditional_rwProof_to_doubleExp_valid_tree3_seq` and
    `i_sat_arith_to_decoded_non5Colorable_graph`.
    **Axioms:** STRICTLY `{propext, Classical.choice, Quot.sound, friedman_2001_n3_lower_bound}`. -/
theorem closedExistsUIWitness_to_non5Colorable_graph_valid_tree3_seq
    (hW : ClosedExistsUIWitness) :
    sha256Ascii (encodeForm exists_u_I_form) =
      "628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa" ∧
    sha256Ascii (encodeNNF (nnf exists_u_I_form .pos)) =
      "3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e" ∧
    ∃ u : Nat,
      HasValidTreeSeq 3 (u + 1) ∧
      HasValidTreeSeq 3 (2 ^ (2 ^ u) + 1) ∧
      I_sat_arith u ∧
      ∃ (n : Nat) (G : FinGraph n) (g : DecodedGraphMetrics),
        ¬ FiveColorable G ∧
        A1DecodedAdmissible u g ∧
        g.numVertices = n ∧
        6 ≤ g.numVertices ∧
        g.numVertices < u ∧
        g.numEdges < u ∧
        g.maxVertexDeg < u ∧
        g.maxCoordAlgDeg < u ∧
        g.maxCoordHeight < u := by
  rcases hW with ⟨p, hDom, hLen⟩
  obtain ⟨u, hhasU, hhasB, hSat⟩ :=
    unconditional_rwProof_to_doubleExp_valid_tree3_seq p hDom hLen
  obtain ⟨n, G, g, hnot5, hge6, _, hVeq, hadm, hV, hE, hDeg, hAlg, hHt⟩ :=
    i_sat_arith_to_decoded_non5Colorable_graph hSat
  exact ⟨exists_u_I_form_sha256, nnf_exists_u_I_form_pos_sha256,
    u, hhasU, hhasB, hSat, n, G, g, hnot5, hadm, hVeq,
    hVeq.symm ▸ hge6, hV, hE, hDeg, hAlg, hHt⟩

/-- **Conditional Zero-Contract Master Wiring (`ClosedExistsUIWitness → Non-5-Colorable Graph < TREE3`)**:
    Wires `ClosedExistsUIWitness` (explicit input hypothesis — NOT claimed proved here) directly
    into `UnconditionalCutDAGToTree3.unconditional_rwProof_to_doubleExp_lt_TREE3`,
    `i_sat_arith_to_decoded_non5Colorable_graph`, and `decoded_graph_all_metrics_lt_TREE3_of_lt_TREE3`.
    **Axioms:** STRICTLY `{propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960,
    friedman_2001_n3_lower_bound}` (ZERO open contracts, ZERO `n(4)`!). -/
theorem closedExistsUIWitness_to_non5Colorable_graph_lt_TREE3
    (hW : ClosedExistsUIWitness) :
    sha256Ascii (encodeForm exists_u_I_form) =
      "628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa" ∧
    sha256Ascii (encodeNNF (nnf exists_u_I_form .pos)) =
      "3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e" ∧
    ∃ u : Nat,
      u < ProtocolC.PublishedAssumptions.TREE3 ∧
      I_sat_arith u ∧
      ∃ (n : Nat) (G : FinGraph n) (g : DecodedGraphMetrics),
        ¬ FiveColorable G ∧
        A1DecodedAdmissible u g ∧
        g.numVertices = n ∧
        6 ≤ g.numVertices ∧
        g.numVertices < ProtocolC.PublishedAssumptions.TREE3 ∧
        g.numEdges < ProtocolC.PublishedAssumptions.TREE3 ∧
        g.maxVertexDeg < ProtocolC.PublishedAssumptions.TREE3 ∧
        g.maxCoordAlgDeg < ProtocolC.PublishedAssumptions.TREE3 ∧
        g.maxCoordHeight < ProtocolC.PublishedAssumptions.TREE3 ∧
        2 ^ (2 ^ u) < ProtocolC.PublishedAssumptions.TREE3 := by
  rcases hW with ⟨p, hDom, hLen⟩
  obtain ⟨u, huLt, h22Lt, hSat⟩ := unconditional_rwProof_to_doubleExp_lt_TREE3 p hDom hLen
  obtain ⟨n, G, g, hnot5, hge6, _, hVeq, hadm, _, _, _, _, _⟩ :=
    i_sat_arith_to_decoded_non5Colorable_graph hSat
  obtain ⟨hVT, hET, hDegT, hAlgT, hHtT⟩ :=
    decoded_graph_all_metrics_lt_TREE3_of_lt_TREE3 huLt hadm
  exact ⟨exists_u_I_form_sha256, nnf_exists_u_I_form_pos_sha256,
    u, huLt, hSat, n, G, g, hnot5, hadm, hVeq,
    hVeq.symm ▸ hge6, hVT, hET, hDegT, hAlgT, hHtT, h22Lt⟩

/-- **One-Shot Conditional 3-Track Master Composition**:
    Directly plugs closed `R1`, `R2`, `E11` `RWProof`s (`rwLen ≤ tower 990`) through
    `assemble_from_three_track_rwProofs` into `closedExistsUIWitness_to_non5Colorable_graph_lt_TREE3`. -/
theorem three_track_rwProofs_to_non5Colorable_graph_lt_TREE3
    {G_raw B6_law : Form}
    (pR1  : RWProof [nnf (.imp G_raw exists_u_I_form) .pos]) (hDomR1 : checkDomain pR1)
    (hLenR1 : rwLen pR1 ≤ ProtocolC.FriedmanBridge.tower 990)
    (pR2  : RWProof [nnf (.imp (.neg exists_u_I_form) B6_law) .pos]) (hDomR2 : checkDomain pR2)
    (hLenR2 : rwLen pR2 ≤ ProtocolC.FriedmanBridge.tower 990)
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos]) (hDomE11 : checkDomain pE11)
    (hLenE11 : rwLen pE11 ≤ ProtocolC.FriedmanBridge.tower 990) :
    sha256Ascii (encodeForm exists_u_I_form) =
      "628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa" ∧
    sha256Ascii (encodeNNF (nnf exists_u_I_form .pos)) =
      "3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e" ∧
    ∃ u : Nat,
      u < ProtocolC.PublishedAssumptions.TREE3 ∧
      I_sat_arith u ∧
      ∃ (n : Nat) (G : FinGraph n) (g : DecodedGraphMetrics),
        ¬ FiveColorable G ∧
        A1DecodedAdmissible u g ∧
        g.numVertices = n ∧
        6 ≤ g.numVertices ∧
        g.numVertices < ProtocolC.PublishedAssumptions.TREE3 ∧
        g.numEdges < ProtocolC.PublishedAssumptions.TREE3 ∧
        g.maxVertexDeg < ProtocolC.PublishedAssumptions.TREE3 ∧
        g.maxCoordAlgDeg < ProtocolC.PublishedAssumptions.TREE3 ∧
        g.maxCoordHeight < ProtocolC.PublishedAssumptions.TREE3 ∧
        2 ^ (2 ^ u) < ProtocolC.PublishedAssumptions.TREE3 :=
  closedExistsUIWitness_to_non5Colorable_graph_lt_TREE3
    (assemble_from_three_track_rwProofs pR1 hDomR1 hLenR1 pR2 hDomR2 hLenR2 pE11 hDomE11 hLenE11)

/-! ## Section 5. Live Concrete End-to-End Smoke Test (Synthetic 3-Track `R1` + `R2` + `E11`
    `CutDAG`, Shadowed `remediateCutDAG`, `spliceThreeTrackRWProofs`, and `rwContractOr`) -/

section ConcreteSmokeTest

/-- Synthetic target sentence `Φ_smoke := (0 + 0 = 0)` (pure arithmetic, shadowing-free). -/
def smokeTargetV : ProtocolC.VerifiedReplay.Formula :=
  .eq (.add .zero .zero) .zero

/-- Synthetic B6-law sentence `B6_smoke := (1 + 0 = 1)`. -/
def smokeB6V : ProtocolC.VerifiedReplay.Formula :=
  .eq (.add (.succ .zero) .zero) (.succ .zero)

/-- Synthetic G_raw sentence `G_smoke := (0 + 0 = 0) ∧ (1 + 0 = 1)`. -/
def smokeGRawV : ProtocolC.VerifiedReplay.Formula :=
  .and smokeTargetV smokeB6V

/-- Synthetic Track R2 closed `DedDAG`: `¬Φ_smoke → B6_smoke`. -/
def smokeR2_ded : ProtocolC.VerifiedReplay.DedDAG := [
  .addzero,
  .specN 0 (.succ .zero),
  .hyp (.not smokeTargetV),
  .intro 2 1
]

/-- Synthetic Track E11 closed `DedDAG`: `B6_smoke → G_smoke`. -/
def smokeE11_ded : ProtocolC.VerifiedReplay.DedDAG := [
  .addzero,
  .specN 0 .zero,
  .hyp smokeB6V,
  .both 1 2,
  .intro 2 3
]

/-- Synthetic Track R1 closed `DedDAG`: `G_smoke → Φ_smoke`. -/
def smokeR1_ded : ProtocolC.VerifiedReplay.DedDAG := [
  .hyp smokeGRawV,
  .left 0,
  .intro 0 1
]

/-- Classical DNE/Cut join node deriving `(¬Φ → B6) → (B6 → G) → (G → Φ) → Φ` via `em Φ` + `cases`. -/
def smokeJoin_ded : ProtocolC.VerifiedReplay.DedDAG := [
  .hyp (.imp (.not smokeTargetV) smokeB6V), -- 0: R2
  .hyp (.imp smokeB6V smokeGRawV),          -- 1: E11
  .hyp (.imp smokeGRawV smokeTargetV),      -- 2: R1
  .em smokeTargetV,                         -- 3: Φ ∨ ¬Φ
  .hyp smokeTargetV,                        -- 4: case Φ
  .hyp (.not smokeTargetV),                 -- 5: case ¬Φ
  .apply 0 5,                               -- 6: B6
  .apply 1 6,                               -- 7: G
  .apply 2 7,                               -- 8: Φ
  .cases 3 4 4 5 8,                         -- 9: Φ
  .intro 2 9,                               -- 10: R1 → Φ
  .intro 1 10,                              -- 11: E11 → R1 → Φ
  .intro 0 11                               -- 12: R2 → E11 → R1 → Φ
]

/-- Live concrete 4-node 3-track `VerifiedReplay.CutDAG` (`R2`, `E11`, `R1` → `Join`). -/
def smoke_three_track_cutDAG : ProtocolC.VerifiedReplay.CutDAG := [
  { label := "Smoke_R2",  premises := [],        target := .imp (.not smokeTargetV) smokeB6V, dag := smokeR2_ded,   claimedCap := 1000000 },
  { label := "Smoke_E11", premises := [],        target := .imp smokeB6V smokeGRawV,          dag := smokeE11_ded,  claimedCap := 1000000 },
  { label := "Smoke_R1",  premises := [],        target := .imp smokeGRawV smokeTargetV,      dag := smokeR1_ded,   claimedCap := 1000000 },
  { label := "Smoke_Join", premises := [0, 1, 2], target := smokeTargetV,                     dag := smokeJoin_ded, claimedCap := 5000000 }
]

/-- Shadowed R2 variant introducing a nested `v906` binder in an intermediate disjunction,
    rejected by raw `analyzeCutDAG` and automatically repaired by `remediateCutDAG`. -/
def smokeR2_shadowed_ded : ProtocolC.VerifiedReplay.DedDAG := [
  .addzero,
  .specN 0 (.succ .zero),
  .orleft 1 (.allN 906 (.allN 906 (.eq (.var 906) (.var 906)))),
  .hyp smokeB6V,
  .hyp (.allN 906 (.allN 906 (.eq (.var 906) (.var 906)))),
  .cases 2 3 3 4 1,
  .hyp (.not smokeTargetV),
  .intro 6 5
]

def smoke_shadowed_three_track_cutDAG : ProtocolC.VerifiedReplay.CutDAG := [
  { label := "Smoke_R2_Shadow", premises := [],        target := .imp (.not smokeTargetV) smokeB6V, dag := smokeR2_shadowed_ded, claimedCap := 1000000 },
  { label := "Smoke_E11",       premises := [],        target := .imp smokeB6V smokeGRawV,          dag := smokeE11_ded,         claimedCap := 1000000 },
  { label := "Smoke_R1",        premises := [],        target := .imp smokeGRawV smokeTargetV,      dag := smokeR1_ded,          claimedCap := 1000000 },
  { label := "Smoke_Join",      premises := [0, 1, 2], target := smokeTargetV,                      dag := smokeJoin_ded,        claimedCap := 5000000 }
]

-- Kernel verification of all three individual tracks via BOTH `analyzeDed` and `checkLinesNoShadow`
theorem smokeR2_analyzed :
    analyzeDed smokeR2_ded = some (.imp (.not smokeTargetV) smokeB6V, ⟨3, 2, 70, true⟩) := by
  rfl

theorem smokeE11_analyzed :
    analyzeDed smokeE11_ded = some (.imp smokeB6V smokeGRawV, ⟨5, 12, 70, true⟩) := by
  rfl

theorem smokeR1_analyzed :
    analyzeDed smokeR1_ded = some (.imp smokeGRawV smokeTargetV, ⟨3, 17, 19, true⟩) := by
  rfl

theorem smokeR2_checkLinesNoShadow :
    ProtocolC.CheckDedNoShadowBridge.checkLinesNoShadow smokeR2_ded = true := rfl

theorem smokeE11_checkLinesNoShadow :
    ProtocolC.CheckDedNoShadowBridge.checkLinesNoShadow smokeE11_ded = true := rfl

theorem smokeR1_checkLinesNoShadow :
    ProtocolC.CheckDedNoShadowBridge.checkLinesNoShadow smokeR1_ded = true := rfl

-- Live kernel verification of the 4-node 3-track `CutDAG`
theorem smoke_three_track_cutDAG_analyzed :
    analyzeCutDAG smoke_three_track_cutDAG = some (smokeTargetV, 98495923221408) := by
  rfl

/-- Live compiled `CutDAG` `RWProof` witness (`checkDomain` + `rwLen < tower 5`). -/
def smoke_cutDAG_compiled_rw :
    { p : RWProof [nnf (vrFormToTC smokeTargetV) .pos] //
        checkDomain p ∧ rwLen p < ProtocolC.FriedmanBridge.tower 5 } :=
  let hT5 : 98495923221408 < ProtocolC.ReceiptComposition.tower 5 := by
    have h1 : 98495923221408 < 2 ^ 47 := by decide
    have h2 : 2 ^ 47 ≤ ProtocolC.ReceiptComposition.tower 5 :=
      le_tower_5_of_le_pow2 (e := 47) (Nat.le_refl _) (by decide)
    exact Nat.lt_of_lt_of_le h1 h2
  let res := compileCutDAG_certified_below_tower_1000
    smoke_three_track_cutDAG smokeTargetV 98495923221408 smoke_three_track_cutDAG_analyzed
    (Nat.le_trans (Nat.le_of_lt hT5) (Nat.le_of_lt tower_5_lt_tower_1000))
  ⟨res.1, res.2.1, by
    rw [← receipt_tower_eq_friedman_tower 5]
    exact Nat.lt_of_le_of_lt res.2.2.1 hT5⟩

-- Negative & positive α-remediation smoke test on `smoke_shadowed_three_track_cutDAG`
theorem smoke_shadowed_raw_rejected :
    analyzeCutDAG smoke_shadowed_three_track_cutDAG = none := by
  rfl

theorem smoke_shadowed_remediated_analyzed :
    analyzeCutDAG (remediateCutDAG smoke_shadowed_three_track_cutDAG) =
      some (smokeTargetV, 219968839804253088) := by
  rfl

/-- Live compiled α-remediated `CutDAG` `RWProof` witness (`checkDomain` + `rwLen < tower 5`). -/
def smoke_remediated_cutDAG_compiled_rw :
    { p : RWProof [nnf (vrFormToTC smokeTargetV) .pos] //
        checkDomain p ∧ rwLen p < ProtocolC.FriedmanBridge.tower 5 } :=
  let hT5 : 219968839804253088 < ProtocolC.ReceiptComposition.tower 5 := by
    have h1 : 219968839804253088 < 2 ^ 58 := by decide
    have h2 : 2 ^ 58 ≤ ProtocolC.ReceiptComposition.tower 5 :=
      le_tower_5_of_le_pow2 (e := 58) (Nat.le_refl _) (by decide)
    exact Nat.lt_of_lt_of_le h1 h2
  let res := compileCutDAG_certified_below_tower_1000
    (remediateCutDAG smoke_shadowed_three_track_cutDAG) smokeTargetV 219968839804253088
    smoke_shadowed_remediated_analyzed
    (Nat.le_trans (Nat.le_of_lt hT5) (Nat.le_of_lt tower_5_lt_tower_1000))
  ⟨res.1, res.2.1, by
    rw [← receipt_tower_eq_friedman_tower 5]
    exact Nat.lt_of_le_of_lt res.2.2.1 hT5⟩

-- Compile each of the 3 tracks into a literal closed `checkDomain`-passing `RWProof`
def smokeR1_rw := compileAnalyzedDed_certified smokeR1_ded (.imp smokeGRawV smokeTargetV) ⟨3, 17, 19, true⟩ smokeR1_analyzed rfl
def smokeR2_rw := compileAnalyzedDed_certified smokeR2_ded (.imp (.not smokeTargetV) smokeB6V) ⟨3, 2, 70, true⟩ smokeR2_analyzed rfl
def smokeE11_rw := compileAnalyzedDed_certified smokeE11_ded (.imp smokeB6V smokeGRawV) ⟨5, 12, 70, true⟩ smokeE11_analyzed rfl

/-- **Live End-to-End 3-Track `RWProof` Splice Smoke Test**:
    Executes the exact `spliceThreeTrackRWProofs` combinator on the 3 compiled track proofs
    `smokeR1_rw`, `smokeR2_rw`, `smokeE11_rw`! -/
def smoke_spliced_rwProof : RWProof [nnf (vrFormToTC smokeTargetV) .pos] :=
  spliceThreeTrackRWProofs smokeR1_rw.1 smokeR2_rw.1 smokeE11_rw.1

theorem smoke_spliced_rwProof_checkDomain : checkDomain smoke_spliced_rwProof :=
  spliceThreeTrackRWProofs_checkDomain
    smokeR1_rw.1 smokeR1_rw.2.1
    smokeR2_rw.1 smokeR2_rw.2.1
    smokeE11_rw.1 smokeE11_rw.2.1

theorem smoke_spliced_rwProof_lt_tower_5 :
    rwLen smoke_spliced_rwProof < ProtocolC.FriedmanBridge.tower 5 := by
  have h1 : rwLen smokeR1_rw.1 ≤ 3 * localStepCap 19 := smokeR1_rw.2.2
  have h2 : rwLen smokeR2_rw.1 ≤ 3 * localStepCap 70 := smokeR2_rw.2.2
  have h3 : rwLen smokeE11_rw.1 ≤ 5 * localStepCap 70 := smokeE11_rw.2.2
  have hM : max (rwLen smokeR1_rw.1) (max (rwLen smokeR2_rw.1) (rwLen smokeE11_rw.1)) ≤
      5 * localStepCap 70 := by
    have h12 : 3 * localStepCap 19 ≤ 5 * localStepCap 70 := by decide
    have h23 : 3 * localStepCap 70 ≤ 5 * localStepCap 70 := by decide
    omega
  have hSp := spliceThreeTrackRWProofs_rwLen_le smokeR1_rw.1 smokeR2_rw.1 smokeE11_rw.1
  have hSq : 65536 * (max (rwLen smokeR1_rw.1) (max (rwLen smokeR2_rw.1) (rwLen smokeE11_rw.1)) + 4) ^ 2 ≤
      65536 * (5 * localStepCap 70 + 4) ^ 2 := by
    apply Nat.mul_le_mul_left
    rw [Nat.pow_two, Nat.pow_two]
    exact mul_le_mul_nat (by omega) (by omega)
  have hPow : 65536 * (5 * localStepCap 70 + 4) ^ 2 < 2 ^ 108 := by decide
  have hT5 : 2 ^ 108 ≤ ProtocolC.FriedmanBridge.tower 5 := by
    rw [← receipt_tower_eq_friedman_tower 5]
    exact le_tower_5_of_le_pow2 (e := 108) (Nat.le_refl _) (by decide)
  exact Nat.lt_of_le_of_lt (Nat.le_trans hSp hSq) (Nat.lt_of_lt_of_le hPow hT5)

-- Live `rwContractOr` (Combinator 4B engine) smoke test on `¬smokeTargetV → smokeTargetV`
def smokeReductio_ded : ProtocolC.VerifiedReplay.DedDAG := [
  .addzero,
  .specN 0 .zero,
  .hyp (.not smokeTargetV),
  .intro 2 1
]

theorem smokeReductio_analyzed :
    analyzeDed smokeReductio_ded = some (.imp (.not smokeTargetV) smokeTargetV, ⟨3, 2, 70, true⟩) := by
  rfl

def smokeReductio_rw :=
  compileAnalyzedDed_certified smokeReductio_ded (.imp (.not smokeTargetV) smokeTargetV)
    ⟨3, 2, 70, true⟩ smokeReductio_analyzed rfl

def smoke_contracted_rwProof : RWProof [nnf (vrFormToTC smokeTargetV) .pos] :=
  rwContractOr smokeReductio_rw.1

theorem smoke_contracted_rwProof_checkDomain : checkDomain smoke_contracted_rwProof :=
  rwContractOr_checkDomain smokeReductio_rw.1 smokeReductio_rw.2.1

theorem smoke_contracted_rwProof_lt_tower_5 :
    rwLen smoke_contracted_rwProof < ProtocolC.FriedmanBridge.tower 5 := by
  have h1 := rwContractOr_rwLen_le smokeReductio_rw.1
  have hR : rwLen smokeReductio_rw.1 ≤ 3 * localStepCap 70 := smokeReductio_rw.2.2
  have hPhi : nnfLen (nnf (vrFormToTC smokeTargetV) .pos) = 5 := rfl
  simp only [vrFormToTC, nnf, Polarity.flip] at h1
  have hBound : rwLen smoke_contracted_rwProof ≤ 3 * localStepCap 70 + 64 * (5 + 5 + 4) ^ 2 := by
    rw [hPhi] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_right hR _)
  have hPow : 3 * localStepCap 70 + 64 * (5 + 5 + 4) ^ 2 < 2 ^ 45 := by decide
  have hT5 : 2 ^ 45 ≤ ProtocolC.FriedmanBridge.tower 5 := by
    rw [← receipt_tower_eq_friedman_tower 5]
    exact le_tower_5_of_le_pow2 (e := 45) (Nat.le_refl _) (by decide)
  exact Nat.lt_of_le_of_lt hBound (Nat.lt_of_lt_of_le hPow hT5)

-- Live `#eval` verification printing concrete `rwLen` values & `< tower 5` checks!
#eval (
  rwLen smoke_spliced_rwProof,
  rwLen smoke_cutDAG_compiled_rw.1,
  rwLen smoke_remediated_cutDAG_compiled_rw.1,
  rwLen smoke_contracted_rwProof,
  decide (rwLen smoke_spliced_rwProof < ProtocolC.FriedmanBridge.tower 5)
)

end ConcreteSmokeTest

end ProtocolC.FinalAssemblyCutDAGHarness

-- Pure-kernel axiom audit:
--   * All 4 assembly combinators & smoke tests: STRICTLY ⊆ {propext, Classical.choice, Quot.sound}!
--   * Kruskal-free TREE3 wiring: STRICTLY ⊆ {propext, Classical.choice, Quot.sound, friedman_2001_n3_lower_bound}!
--   * Full < TREE3 wiring: STRICTLY ⊆ {propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960, friedman_2001_n3_lower_bound}!
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_three_track_rwProofs
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_three_track_contradiction_rwProofs
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_verified_cutDAG
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_checkDed_noShadow
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_alpha_remediated_cutDAG
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_alpha_remediated_cutDAG_alphaBridge
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_negation_refutation_rwProof
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_reductio_imp_rwProof
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_double_pos_rwProof
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.assemble_from_falsum_refutation_rwProof
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.closedExistsUIWitness_to_non5Colorable_graph_valid_tree3_seq
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.closedExistsUIWitness_to_non5Colorable_graph_lt_TREE3
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.three_track_rwProofs_to_non5Colorable_graph_lt_TREE3
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.smoke_spliced_rwProof_checkDomain
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.smoke_spliced_rwProof_lt_tower_5
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.smoke_contracted_rwProof_checkDomain
#print axioms ProtocolC.FinalAssemblyCutDAGHarness.smoke_contracted_rwProof_lt_tower_5
