/-
Copyright (c) 2026 Hadwiger-Nelson Protocol C Formalization Team (PC-5c).
Pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, zero `native_decide`).

Unites the bounded-rank 3-letter startup cutoff (matching Astra's `Tree3ThreeLetterStartup.lean`,
commit `27d67004`) with the kernel-proved 14-starter + 5-comb + guarded-tree PR-padding theorem
(`ProtocolC.CombStartup.combStartupAndPadding_proved`), COMPLETELY ELIMINATING:
1. `PA-02` (`friedman_2001_n4_lower_bound`) — replaced by the peer-reviewed 3-letter lower bound
   `PA-02-JCTA2001` (`friedman_2001_n3_lower_bound`, Friedman 2001 JCT-A 95(1):102–144);
2. `CombStartupAndPaddingContract` as an open hypothesis — discharged with ZERO custom axioms!

Covers both manuscript pure-source PR rank `28 ≤ 7197` and wrapped `norm_iface` PR rank `285 ≤ 7197`.
-/

import ProtocolC.Tree3Def
import ProtocolC.PublishedAssumptions
import ProtocolC.FriedmanBridge
import ProtocolC.CombStartup

namespace ProtocolC.ThreeLetterCombBridge

open ProtocolC.Tree3Def
open ProtocolC.PublishedAssumptions
open ProtocolC.FriedmanBridge
open ProtocolC.CombStartup

/-! ### Part 1: Peer-Reviewed Published Axiom `PA-02-JCTA2001` (3-Letter `n(3)` Lower Bound) -/

/--
**Published Theorem `PA-02-JCTA2001` (Friedman's 3-Letter `n(3)` Lower Bound, 2001).**
- **Citation:** H. M. Friedman, *"Long Finite Sequences"*,
  *Journal of Combinatorial Theory, Series A*, Vol. 95, No. 1 (July 2001), pp. 102–144,
  DOI `10.1006/jcta.2000.3154`.
- **Statement:** There exists a 3-letter block-bad word `w : List (Fin 3)` (avoiding
  `x_i ... x_{2i} ⊑ x_j ... x_{2j}` for all `1 ≤ i < j ≤ ⌊|w|/2⌋`) of length strictly greater
  than `A_7198(158386)` (Friedman's published `n(3) > A_{7198}(158386)` lower bound).
- **Edition & Provenance Note (`FABLE-011`):** Stated as Theorem 6.8 in Friedman's
  8 October 1998 preprint (`LongFinSeq98`), with a secondary citation referencing 6.9;
  verification of the exact typeset theorem number inside the paywalled JCT-A 95(1) PDF
  remains pending direct journal access. Computer assistance by R. Dougherty is disclosed
  in `PROTOCOL_C_ASSUMPTIONS.md`. -/
axiom friedman_2001_n3_lower_bound :
  ∃ w : List (Fin 3), IsBlockBadWord 3 w ∧ A_ack 7198 158386 < w.length

/-! ### Part 2: Bounded-Rank Cutoff `B_pad d x ≤ A_ack 7198 158386` and `Fin 3 → Fin 4` Lift
    (Zero Custom Axioms — Pure `Init` Proofs Compatible with `Tree3ThreeLetterStartup.lean`) -/

private theorem ack_step_arg {k : Nat} (hk : 1 ≤ k) (n : Nat) :
    A_ack (k + 1) (n + 1) = A_ack k (A_ack (k + 1) n) := by
  cases k with
  | zero => omega
  | succ k => rfl

/--
**Bounded-Rank Three-Letter Cutoff (Zero Custom Axioms):**
For every PR rank `d ≤ 7197` (covering both unconditional pure-source rank `28` and wrapped
`norm_iface` rank `285`) and every seed `x ≤ tower 1006`, `B_pad d x ≤ A_ack 7198 158386`.
-/
theorem B_pad_le_A7198 {d x : Nat} (hd : d ≤ 7197) (hx : x ≤ tower 1006) :
    B_pad d x ≤ A_ack 7198 158386 := by
  let c := A_ack 7198 4
  let z := A_ack 7198 5
  have hc : B_iter 3 1 ≤ c := by
    rw [B_iter_succ 2 1, B_iter_2, B_diag_eq]
    exact A_ack_mono_rank (by decide : 1 ≤ 4) (by decide : 4 ≤ 7198) (by decide : 1 ≤ 4)
  have hs := (rank_and_seed_lt_M 0 x (Nat.zero_le _) hx).2
  have harg : 2 * max 2 x ≤ c := Nat.le_trans (Nat.le_of_lt hs) hc
  have hcz : c ≤ z := A_ack_mono_arg (by decide : 1 ≤ 7198) (by decide : 4 ≤ 5)
  have hsmall : 2 ^ 32 ≤ c := by
    apply Nat.le_trans _ hc
    rw [B_iter_3]
    calc
      2 ^ 32 ≤ 2 ^ tower 4 := two_pow_mono (by rw [tower_4]; decide)
      _ = tower 5 := (tower_succ 4).symm
      _ ≤ tower 65536 := tower_mono (by decide)
  have hscale : scale d ≤ z := by
    have hsq := Nat.pow_le_pow_left hd 2
    have hsc : scale d ≤ scale 7197 := by unfold scale; omega
    exact Nat.le_trans hsc (Nat.le_trans (by decide : scale 7197 ≤ 2 ^ 32)
      (Nat.le_trans hsmall hcz))
  have hH : H_iter d (max 2 x) ≤ z := by
    have hbase := hierarchy_comparison_lemma_3_10 d (max 2 x) (by omega)
    have hrank : A_ack (max 1 d) (2 * max 2 x) ≤ A_ack 7197 (2 * max 2 x) :=
      A_ack_mono_rank (by omega) (by omega) (by omega)
    have hstep : A_ack 7197 c = z := (ack_step_arg (by decide : 1 ≤ 7197) 4).symm
    have hb := Nat.le_trans hbase (Nat.le_trans hrank
      (A_ack_mono_arg (by decide : 1 ≤ 7197) harg))
    rw [hstep] at hb
    omega
  have hz : 32 ≤ z := Nat.le_trans (by decide : 32 ≤ 2 ^ 32) (Nat.le_trans hsmall hcz)
  have hquad := pow2_dominates_1024_sq z hz
  calc
    B_pad d x ≤ z * z := Nat.mul_le_mul hscale hH
    _ = z ^ 2 := (Nat.pow_two z).symm
    _ ≤ 2 ^ z := by omega
    _ = A_ack 2 z := (A_ack_2 z).symm
    _ ≤ A_ack 7197 z := A_ack_mono_rank (by decide) (by decide) (by omega)
    _ = A_ack 7198 6 := (ack_step_arg (by decide : 1 ≤ 7197) 5).symm
    _ ≤ A_ack 7198 158386 := A_ack_mono_arg (by decide) (by decide)

private theorem map_subseq {α β : Type} {xs ys : List α} (f : α → β) (h : IsSubseq xs ys) :
    IsSubseq (xs.map f) (ys.map f) := by
  induction h with
  | nil _ => exact .nil _
  | cons_match _ ih => exact .cons_match ih
  | cons_skip _ ih => exact .cons_skip ih

/-- Lifting a 3-letter block-bad word via `Fin.castSucc : Fin 3 → Fin 4` preserves block-badness. -/
theorem lift_three_to_four {w : List (Fin 3)} (hw : IsBlockBadWord 3 w) :
    IsBlockBadWord 4 (w.map Fin.castSucc) := by
  let back (i : Fin 4) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  have undo (i : Fin 3) : back i.castSucc = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  intro i j hi hij hj h
  apply hw i j hi hij (by simpa using hj)
  have restored := map_subseq back h
  simpa [block, ← List.map_take, ← List.map_drop, List.map_map, Function.comp_def, undo] using restored

/-- From any 3-letter block-bad word of length `> A_ack 7198 158386`, produce the 4-letter word
    satisfying `B_pad d x ≤ 14 + 5 * (v.length / 2)` for all `d ≤ 7197` and `x ≤ tower 1006`. -/
theorem startup_from_three_letter_word {d x : Nat} (hd : d ≤ 7197) (hx : x ≤ tower 1006)
    (word : ∃ w : List (Fin 3), IsBlockBadWord 3 w ∧ A_ack 7198 158386 < w.length) :
    ∃ v : List (Fin 4), IsBlockBadWord 4 v ∧ B_pad d x < v.length ∧
      B_pad d x ≤ 14 + 5 * (v.length / 2) := by
  obtain ⟨w, hw, hlen⟩ := word
  have hlt := Nat.lt_of_le_of_lt (B_pad_le_A7198 hd hx) hlen
  refine ⟨w.map Fin.castSucc, lift_three_to_four hw, ?_, ?_⟩
  · simpa using hlt
  · simp only [List.length_map]
    omega

/-! ### Part 3: Bounded-Rank Extraction Contract & Full Discharged Master Theorems -/

/--
Bounded-rank specialization of `A2ControlledDescentContract` (Sections 2 & 3.1–3.4):
given any closed `checkDomain` `RWProof` of `exists_u_I` with `asciiLength p ≤ tower 1000`,
extracts a true witness `u` (`sys.I_sat_arith u`) and a PR-bounded bad unlabelled tree sequence
of rank `d ≤ rankCap` (e.g., `28` unconditional pure-source or `285` wrapped `norm_iface`, both `≤ 7197`),
seed `x ≤ tower 1006`, and length `seq.len > u`.
-/
def A2BoundedRankDescentContract (sys : RWProofSystem) (rankCap : Nat) : Prop :=
  ∀ p : sys.RWProof,
    sys.isClosed p →
    sys.checkDomain p →
    sys.proves p sys.exists_u_I →
    sys.asciiLength p ≤ tower 1000 →
    ∃ (u d x : Nat) (seq : PRBoundedBadTreeSeq d x),
      sys.I_sat_arith u ∧
      d ≤ rankCap ∧
      x ≤ tower 1006 ∧
      u < seq.len

theorem A2BoundedRankDescentContract.mono {sys : RWProofSystem} {r₁ r₂ : Nat}
    (hr : r₁ ≤ r₂) (h : A2BoundedRankDescentContract sys r₁) :
    A2BoundedRankDescentContract sys r₂ := by
  intro p hClosed hDom hProves hLen
  obtain ⟨u, d, x, seq, hI, hd, hx, hu⟩ := h p hClosed hDom hProves hLen
  exact ⟨u, d, x, seq, hI, Nat.le_trans hd hr, hx, hu⟩

/--
**Zero-Axiom Conditional Bridge (Explicit 3-Letter Word Parameter):**
Discharges `CombStartupAndPaddingContract` completely via `combStartupAndPadding_proved`,
using ZERO custom axioms (`[propext, Classical.choice, Quot.sound]` only!).
-/
theorem bounded_rank_valid_tree3_seq_from_word
    (sys : RWProofSystem)
    (hA2 : A2BoundedRankDescentContract sys 7197)
    (word : ∃ w : List (Fin 3), IsBlockBadWord 3 w ∧ A_ack 7198 158386 < w.length)
    (p : sys.RWProof)
    (hClosed : sys.isClosed p)
    (hDom : sys.checkDomain p)
    (hProves : sys.proves p sys.exists_u_I)
    (hLen : sys.asciiLength p ≤ tower 1000) :
    ∃ u : Nat, HasValidTreeSeq 3 (u + 1) ∧ sys.I_sat_arith u := by
  obtain ⟨u, d, x, seq, hI, hd, hx, hu_lt⟩ := hA2 p hClosed hDom hProves hLen
  obtain ⟨v, hv_bad, _, hpad_le⟩ := startup_from_three_letter_word hd hx word
  obtain ⟨ts, hvalid, hts_len⟩ := combStartupAndPadding_proved d x v seq hv_bad hpad_le
  have hhas : HasValidTreeSeq 3 ts.length := ⟨ts, hvalid, rfl⟩
  exact ⟨u, hhas.mono (Nat.le_trans (Nat.succ_le_of_lt hu_lt) hts_len), hI⟩

/--
**Kruskal-Free Master Bridge from `PA-02-JCTA2001` (`n(3)`):**
Uses ONLY `friedman_2001_n3_lower_bound` (ZERO `n(4)` axiom, ZERO Kruskal axiom,
ZERO `CombStartupAndPaddingContract` parameter!).
-/
theorem bounded_rank_valid_tree3_seq_from_n3
    (sys : RWProofSystem)
    (hA2 : A2BoundedRankDescentContract sys 7197)
    (p : sys.RWProof)
    (hClosed : sys.isClosed p)
    (hDom : sys.checkDomain p)
    (hProves : sys.proves p sys.exists_u_I)
    (hLen : sys.asciiLength p ≤ tower 1000) :
    ∃ u : Nat, HasValidTreeSeq 3 (u + 1) ∧ sys.I_sat_arith u :=
  bounded_rank_valid_tree3_seq_from_word sys hA2 friedman_2001_n3_lower_bound
    p hClosed hDom hProves hLen

/--
**Top-Level Protocol C Master Bridge Theorem (`u < TREE3` from `n(3)` + Kruskal 1960 ONLY!):**
Given any `sys : RWProofSystem`, any closed `checkDomain` `RWProof` `p` of `sys.exists_u_I` with
`sys.asciiLength p ≤ tower 1000`, and `A2BoundedRankDescentContract sys 7197` (covering both
manuscript pure-source rank `28` and wrapped `norm_iface` rank `285`), proves:
  `∃ u : Nat, u < TREE3 ∧ sys.I_sat_arith u`.

- **ZERO `PA-02` (`n(4)`) axiom!**
- **ZERO `CombStartupAndPaddingContract` parameter!**
- **EXACT `#print axioms`:** `[propext, Classical.choice, Quot.sound,
  ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960,
  ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound]`.
-/
theorem bounded_rank_witness_lt_TREE3_from_n3
    (sys : RWProofSystem)
    (hA2 : A2BoundedRankDescentContract sys 7197)
    (p : sys.RWProof)
    (hClosed : sys.isClosed p)
    (hDom : sys.checkDomain p)
    (hProves : sys.proves p sys.exists_u_I)
    (hLen : sys.asciiLength p ≤ tower 1000) :
    ∃ u : Nat, u < TREE3 ∧ sys.I_sat_arith u := by
  obtain ⟨u, hseq, hI⟩ :=
    bounded_rank_valid_tree3_seq_from_n3 sys hA2 p hClosed hDom hProves hLen
  exact ⟨u, (lt_TREE_iff 3 u).mpr hseq, hI⟩

/-- Direct specialization for manuscript unconditional pure-source PR rank `28`. -/
theorem rank28_witness_lt_TREE3_from_n3
    (sys : RWProofSystem)
    (hA2 : A2BoundedRankDescentContract sys 28)
    (p : sys.RWProof)
    (hClosed : sys.isClosed p)
    (hDom : sys.checkDomain p)
    (hProves : sys.proves p sys.exists_u_I)
    (hLen : sys.asciiLength p ≤ tower 1000) :
    ∃ u : Nat, u < TREE3 ∧ sys.I_sat_arith u :=
  bounded_rank_witness_lt_TREE3_from_n3 sys (hA2.mono (by decide)) p hClosed hDom hProves hLen

/-- Direct specialization for manuscript wrapped `norm_iface` PR rank `285`. -/
theorem rank285_witness_lt_TREE3_from_n3
    (sys : RWProofSystem)
    (hA2 : A2BoundedRankDescentContract sys 285)
    (p : sys.RWProof)
    (hClosed : sys.isClosed p)
    (hDom : sys.checkDomain p)
    (hProves : sys.proves p sys.exists_u_I)
    (hLen : sys.asciiLength p ≤ tower 1000) :
    ∃ u : Nat, u < TREE3 ∧ sys.I_sat_arith u :=
  bounded_rank_witness_lt_TREE3_from_n3 sys (hA2.mono (by decide)) p hClosed hDom hProves hLen

end ProtocolC.ThreeLetterCombBridge
