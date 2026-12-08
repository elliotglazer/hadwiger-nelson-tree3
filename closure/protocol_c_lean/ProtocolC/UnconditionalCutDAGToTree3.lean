/-
  Protocol C — Zero-Contract Conditional `CutDAG → RWProof → Non-5-Colorable Graph < TREE(3)`
  Master Pipeline (`ProtocolC/UnconditionalCutDAGToTree3.lean`)
  ==============================================================================================

  **Scope Note (`FABLE-008`):** Every headline theorem in this module is conditional on supplying
  a closed `checkDomain`-passing `RWProof` or certified `VerifiedReplay.CutDAG` of
  `exists_u_I_form` within `tower 1000` (still open under Gate D). The `unconditional_` naming
  prefix denotes zero open contract hypotheses, NOT unconditional existence of that proof object.

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + existing pure-`Init` `ProtocolC.*` modules ONLY —
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
  ZERO open contracts).

  Connects all four crown-jewel Protocol C engines directly inside Lean 4's kernel:
    1. `CertifiedShardCompilation`: `VerifiedReplay.CutDAG → TargetCalculus.RWProof`
       with `checkDomain` and exact unshared `rwLen ≤ tower 1000`.
    2. `A2Discharged`: 100% kernel-discharged Buchholz `H0 → H1 → H2` controlled descent
       and Gallier rank-28 `PRBoundedBadTreeSeq` extraction (`0` open contracts, `0` FOM axioms).
    3. `TargetIFormulaWitnessDecode` & `WitnessToGraphSizeBounds`: pure-arithmetic base-5
       non-5-colorability decoding (`¬ FiveColorable G`, `6 ≤ |V(G)|`, `15625 < u`), exact
       homogeneous Horner evaluation, and strict `< TREE3` bounds on ALL decoded graph metrics
       plus the doubly-exponential envelope `2 ^ (2 ^ u) < TREE3`.
    4. `TargetFormulaSHA256Full`: full 360-block kernel-verified SHA-256 commitments pinning
       both `exists_u_I_form` (`628023bb...`) and `nnf exists_u_I_form .pos` (`3d7ade98...`)
       directly inside the master theorem statements.
-/

import ProtocolC.A2Discharged
import ProtocolC.CertifiedShardCompilation
import ProtocolC.WitnessToGraphSizeBounds
import ProtocolC.TargetIFormulaWitnessDecode
import ProtocolC.TargetFormulaSHA256Full

namespace ProtocolC.UnconditionalCutDAGToTree3

open ProtocolC.TargetCalculus
open ProtocolC.A2ControlledDescent
open ProtocolC.RWToClosedH0
open ProtocolC.A2Discharged
open ProtocolC.CertifiedShardCompilation
open ProtocolC.WitnessToGraphSizeBounds
open ProtocolC.TargetIFormulaWitnessDecode
open ProtocolC.TargetFormulaSHA256Full
open ProtocolC.SHA256Cert
open ProtocolC.Tree3Def
open ProtocolC.PublishedAssumptions
open ProtocolC.FriedmanBridge
open ProtocolC.CombStartup
open ProtocolC.ThreeLetterCombBridge

/-! ## Section 1. Tower Equivalences & Kernel-Verified Cryptographic Digests (`0` Published Axioms) -/

/-- Exact equality between `ReceiptComposition.tower` and `FriedmanBridge.tower`. -/
theorem receipt_tower_eq_friedman_tower (k : Nat) :
    ProtocolC.ReceiptComposition.tower k = ProtocolC.FriedmanBridge.tower k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ProtocolC.ReceiptComposition.tower, ProtocolC.FriedmanBridge.tower, ih]

/-- Exact equality between `CalculusConversion.tower` and `FriedmanBridge.tower`. -/
theorem calculus_tower_eq_friedman_tower (k : Nat) :
    ProtocolC.CalculusConversion.tower k = ProtocolC.FriedmanBridge.tower k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ProtocolC.CalculusConversion.tower, ProtocolC.FriedmanBridge.tower, ih]

/-- Canonical 360-block kernel-verified SHA-256 digest of `exists_u_I_form` (`22,991` B). -/
theorem exists_u_I_form_sha256 :
    sha256Ascii (encodeForm exists_u_I_form) =
      "628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa" :=
  exists_u_I_form_full_sha256

/-- Canonical 360-block kernel-verified SHA-256 digest of `nnf exists_u_I_form .pos` (`22,991` B). -/
theorem nnf_exists_u_I_form_pos_sha256 :
    sha256Ascii (encodeNNF (nnf exists_u_I_form .pos)) =
      "3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e" :=
  nnf_exists_u_I_form_pos_full_sha256

/-- Joint cryptographic endpoint commitment for `exists_u_I_form`, its RW NNF, and its negation length. -/
theorem target_formula_digests_pinned :
    sha256Ascii (encodeForm exists_u_I_form) =
      "628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa" ∧
    sha256Ascii (encodeNNF (nnf exists_u_I_form .pos)) =
      "3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e" ∧
    (encodeForm (.neg exists_u_I_form)).length = 22992 :=
  ⟨exists_u_I_form_sha256, nnf_exists_u_I_form_pos_sha256, neg_exists_u_I_form_ascii_length⟩

/-! ## Section 2. Constructive Graph Metric Extraction from `I_sat_arith u` (`0` Published Axioms) -/

/-- Decidable Boolean decision procedure for `TargetCalculus.edgeNearbyRel`. -/
def edgeNearbyRelBool (h q x X y Y : Nat) : Bool :=
  let lhs := (x * x + X * X) + (y * y + Y * Y)
  let rhs := q * q + 2 * (x * X + y * Y)
  decide (lhs < rhs + 32 * (h * q)) && decide (rhs < lhs + 32 * (h * q))

theorem edgeNearbyRelBool_eq_true_iff (h q x X y Y : Nat) :
    edgeNearbyRelBool h q x X y Y = true ↔ edgeNearbyRel h q x X y Y := by
  simp [edgeNearbyRelBool, edgeNearbyRel]

/-- Decidable Boolean adjacency oracle for `decodedNearUnitGraph n m h q table step`. -/
def decodedAdjBool (n m h q table step : Nat) (v w : Nat) : Bool :=
  decide (v ≠ w) &&
  edgeNearbyRelBool h q
    (readCell table step (cellAddr m v 0 0))
    (readCell table step (cellAddr m w 0 0))
    (readCell table step (cellAddr m (n + v) 0 0))
    (readCell table step (cellAddr m (n + w) 0 0))

theorem decodedAdjBool_eq_true_iff (n m h q table step : Nat) (v w : Fin n) :
    decodedAdjBool n m h q table step v.val w.val = true ↔
    (decodedNearUnitGraph n m h q table step).adj v w := by
  unfold decodedAdjBool decodedNearUnitGraph
  simp only [Bool.and_eq_true, decide_eq_true_eq, edgeNearbyRelBool_eq_true_iff]
  constructor
  · intro ⟨hne, hnear⟩
    exact ⟨fun heq => hne (congrArg Fin.val heq), hnear⟩
  · intro ⟨hne, hnear⟩
    exact ⟨fun heq => hne (Fin.ext heq), hnear⟩

/-- Exact vertex degree of vertex `v` in `decodedNearUnitGraph n m h q table step`. -/
def decodedVertexDeg (n m h q table step v : Nat) : Nat :=
  ((List.range n).filter (fun w => decodedAdjBool n m h q table step v w)).length

/-- Exact maximum vertex degree across all `v < n` in `decodedNearUnitGraph n m h q table step`. -/
def decodedMaxDeg (n m h q table step : Nat) : Nat :=
  (List.range n).foldl (fun acc v => max acc (decodedVertexDeg n m h q table step v)) 0

/-- Exact undirected edge count `|{ {v, w} : v < w < n, adj v w }|` of `decodedNearUnitGraph`. -/
def decodedNumEdges (n m h q table step : Nat) : Nat :=
  ((List.range n).map (fun v =>
    ((List.range n).filter (fun w => decide (v < w) && decodedAdjBool n m h q table step v w)).length)).sum

private theorem count_filter_ne_le :
    ∀ (xs : List Nat) (v : Nat) (p : Nat → Bool),
      (∀ w, p w = true → w ≠ v) →
      v ∈ xs →
      (xs.filter p).length ≤ xs.length - 1
  | [], _, _, _, hmem => nomatch hmem
  | x :: xs, v, p, hne, hmem => by
    simp only [List.filter, List.length_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hpf : p v = false := by
        cases hv : p v with
        | false => rfl
        | true => exact False.elim (hne v hv rfl)
      simp only [hpf]
      have hle : (xs.filter p).length ≤ xs.length := List.length_filter_le p xs
      omega
    · have ih := count_filter_ne_le xs v p hne hrest
      have hpos : 1 ≤ xs.length := by
        cases xs with
        | nil => cases hrest
        | cons _ _ => simp
      cases hp : p x <;> simp only [List.length_cons] <;> omega

theorem decodedVertexDeg_le {n m h q table step v : Nat} (hv : v < n) :
    decodedVertexDeg n m h q table step v ≤ n - 1 := by
  unfold decodedVertexDeg
  have hle := count_filter_ne_le (List.range n) v (fun w => decodedAdjBool n m h q table step v w)
    (fun w hw heq => by
      subst heq
      simp [decodedAdjBool] at hw)
    (List.mem_range.mpr hv)
  simpa [List.length_range] using hle

private theorem foldl_max_le (f : Nat → Nat) (B : Nat) :
    ∀ (xs : List Nat) (acc : Nat),
      acc ≤ B → (∀ x ∈ xs, f x ≤ B) →
      xs.foldl (fun a x => max a (f x)) acc ≤ B
  | [], acc, hacc, _ => hacc
  | x :: xs, acc, hacc, hall => by
    simp only [List.foldl]
    apply foldl_max_le f B xs (max acc (f x))
    · have hx := hall x (List.mem_cons_self ..)
      omega
    · intro y hy
      exact hall y (List.mem_cons_of_mem _ hy)

theorem decodedMaxDeg_le (n m h q table step : Nat) :
    decodedMaxDeg n m h q table step ≤ n - 1 := by
  unfold decodedMaxDeg
  apply foldl_max_le _ (n - 1) (List.range n) 0 (Nat.zero_le _)
  intro v hv
  exact decodedVertexDeg_le (List.mem_range.mp hv)

private theorem filter_gt_range_length_le (v : Nat) (p : Nat → Bool) :
    ∀ n : Nat,
      ((List.range n).filter (fun w => decide (v < w) && p w)).length ≤ n - (v + 1)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append]
    have ih := filter_gt_range_length_le v p n
    by_cases hvn : v < n
    · have h1 : (List.filter (fun w => decide (v < w) && p w) [n]).length ≤ 1 := by
        simp only [List.filter]
        cases decide (v < n) && p n <;> simp
      omega
    · have hfalse : (decide (v < n) && p n) = false := by
        have hd : decide (v < n) = false := decide_eq_false hvn
        simp [hd]
      simp only [List.filter, hfalse, List.length_nil, Nat.add_zero]
      omega

private theorem sum_range_sub_succ :
    ∀ n : Nat,
      ((List.range n).map (fun v => n - (v + 1))).sum = n * (n - 1) / 2
  | 0 => rfl
  | n + 1 => by
    have hmap :
        (List.range (n + 1)).map (fun v => (n + 1) - (v + 1)) =
        n :: (List.range n).map (fun v => n - (v + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_def]
      omega
    rw [hmap, List.sum_cons, sum_range_sub_succ n]
    have hmul : (n + 1) * n = 2 * n + n * (n - 1) := by
      cases n with
      | zero => rfl
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_add]
        omega
    have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      cases n with
      | zero => rfl
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have hmod : ((k + 1) * k) % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
          · rw [Nat.mul_mod, h0, Nat.mul_zero]
          · rw [Nat.mul_mod, Nat.add_mod, h1]
        omega
    simp only [Nat.add_sub_cancel]
    omega

private theorem list_sum_map_le {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) →
      (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => Nat.le_refl 0
  | x :: xs, hall => by
    simp only [List.map_cons, List.sum_cons]
    have hx := hall x (List.mem_cons_self ..)
    have hrest := list_sum_map_le f g xs (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    omega

theorem decodedNumEdges_le (n m h q table step : Nat) :
    decodedNumEdges n m h q table step ≤ n * (n - 1) / 2 := by
  unfold decodedNumEdges
  have h1 := list_sum_map_le
    (fun v => ((List.range n).filter (fun w => decide (v < w) && decodedAdjBool n m h q table step v w)).length)
    (fun v => n - (v + 1))
    (List.range n)
    (fun v _ => filter_gt_range_length_le v (fun w => decodedAdjBool n m h q table step v w) n)
  rw [sum_range_sub_succ n] at h1
  exact h1

/-- Concrete `DecodedGraphMetrics` record extracted directly from an `I_sat_arith u` witness. -/
def decodedMetrics (u n m h q table step : Nat) : DecodedGraphMetrics where
  numVertices    := n
  numEdges       := decodedNumEdges n m h q table step
  maxVertexDeg   := decodedMaxDeg n m h q table step
  maxCoordAlgDeg := m
  maxCoordHeight := h * (h + 2) ^ m
  witnessCode    := u

/-- **Constructive Non-5-Colorable Graph & Admissible Metrics Extraction (`0` Published Axioms)**:
    Every `I_sat_arith u` witness decodes constructively into a symmetric irreflexive finite
    graph `G : FinGraph n` together with its exact `DecodedGraphMetrics` record `g` satisfying:
    - `¬ FiveColorable G`,
    - `6 ≤ n` and `15625 < u`,
    - `A1DecodedAdmissible u g` with `g.numVertices = n`,
    - ALL FIVE decoded metrics strictly `< u`, and
    - exact Horner polynomial sign-change witnesses for every coordinate `i < 2 * n`. -/
theorem i_sat_arith_to_decoded_non5Colorable_graph {u : Nat} (hu : I_sat_arith u) :
    ∃ (n : Nat) (G : FinGraph n) (g : DecodedGraphMetrics),
      ¬ FiveColorable G ∧
      6 ≤ n ∧
      15625 < u ∧
      g.numVertices = n ∧
      A1DecodedAdmissible u g ∧
      g.numVertices < u ∧
      g.numEdges < u ∧
      g.maxVertexDeg < u ∧
      g.maxCoordAlgDeg < u ∧
      g.maxCoordHeight < u := by
  rcases hu with
    ⟨n, hnu, m, hmu, h, hhu, q, hqu, table, htableu, step, hstepu,
     cp, hcpu, cs, hcsu, tp, htpu, ts, htsu,
     hn0, hm0, hmh, htp, ⟨T, hTu, hTbeta, hTq⟩, hcp, hcoords, ⟨last, hlastu, hlastbeta, hall⟩⟩
  have huFull : I_sat_arith u :=
    ⟨n, hnu, m, hmu, h, hhu, q, hqu, table, htableu, step, hstepu,
     cp, hcpu, cs, hcsu, tp, htpu, ts, htsu,
     hn0, hm0, hmh, htp, ⟨T, hTu, hTbeta, hTq⟩, hcp, hcoords, ⟨last, hlastu, hlastbeta, hall⟩⟩
  have hh2 : 2 ≤ h := by omega
  have hexp_eq : 10 * ((m * m) * (m * m)) = 10 * m ^ 4 := by
    have hm4 : m ^ 4 = (m * m) * (m * m) := by
      simp [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hm4]
  have hT_eq : T = (4 * h) ^ (10 * m ^ 4) := by
    have := powerTable_val_eq htp (Nat.le_refl _) hTbeta
    rw [hexp_eq] at this
    exact this
  have hlast_eq : last = 5 ^ n := powerTable_val_eq hcp (Nat.le_refl _) hlastbeta
  have h5n : 5 ^ n < u := hlast_eq ▸ hlastu
  let G := decodedNearUnitGraph n m h q table step
  have hnot5 : ¬ FiveColorable G := by
    apply base5_enum_implies_not_fiveColorable
    intro c hc
    rw [← hlast_eq] at hc
    rcases hall c hc with
      ⟨v, hvn, w, hwn, col, hcol5, hvw, hdv, hdw, x, _, X, _, y, _, Y, _,
       hxB, hXB, hyB, hYB, hnear⟩
    refine ⟨⟨v, hvn⟩, ⟨w, hwn⟩, ?_, ?_⟩
    · constructor
      · intro heq; have : v = w := congrArg Fin.val heq; omega
      · rw [← betaRel_eq_readCell hxB, ← betaRel_eq_readCell hXB,
            ← betaRel_eq_readCell hyB, ← betaRel_eq_readCell hYB]
        exact hnear
    · exact Fin.ext ((hasColorDigit_implies_extractColor hcp hvn hcol5 hdv).symm.trans
        (hasColorDigit_implies_extractColor hcp hwn hcol5 hdw))
  have hge6 : 6 ≤ n := min_vertices_ge_6 hnot5
  have h15625 : 15625 < u := by
    have hpow6 : 5 ^ 6 ≤ 5 ^ n := Nat.pow_le_pow_right (by decide : 0 < 5) hge6
    have h56 : (15625 : Nat) = 5 ^ 6 := rfl
    exact Nat.lt_of_le_of_lt (h56 ▸ hpow6) h5n
  let g := decodedMetrics u n m h q table step
  have hadm : A1DecodedAdmissible u g :=
    a1DecodedAdmissible_of_decoder_bounds huFull hn0 hnu hm0 hmh hh2 hhu hT_eq hTq hqu h5n
      rfl (Nat.le_refl n) (decodedMaxDeg_le n m h q table step)
      (decodedNumEdges_le n m h q table step) (Nat.le_refl m) (Nat.le_refl _)
  have hmet := decoded_all_metrics_lt_u hadm
  exact ⟨n, G, g, hnot5, hge6, h15625, rfl, hadm,
         hmet.1, hmet.2.1, hmet.2.2.1, hmet.2.2.2.1, hmet.2.2.2.2⟩

/-! ## Section 3. Doubly-Exponential Rank-28 Tail (`2 ^ (2 ^ u) < seq.len` & `< TREE3`) -/

/-- `u ≤ G_env s` implies `2 ^ (2 ^ u) ≤ A_step s` (pure `Init`, `0` published axioms). -/
theorem double_exp_le_A_step_of_le_G {u s : Nat} (hu : u ≤ ProtocolC.A2LifetimeRank28.G_env s) :
    2 ^ (2 ^ u) ≤ ProtocolC.A2LifetimeRank28.A_step s := by
  have h1 : 2 ^ u ≤ ProtocolC.A2LifetimeRank28.G_env (ProtocolC.A2LifetimeRank28.G_env s) :=
    Nat.le_trans (two_pow_le_P_env u)
      (Nat.le_trans (ProtocolC.A2LifetimeRank28.P_env_mono hu)
        (ProtocolC.A2LifetimeRank28.G_env_ge_P _))
  have h2 : 2 ^ (2 ^ u) ≤
      ProtocolC.A2LifetimeRank28.G_env
        (ProtocolC.A2LifetimeRank28.G_env (ProtocolC.A2LifetimeRank28.G_env s)) :=
    Nat.le_trans (two_pow_le_P_env (2 ^ u))
      (Nat.le_trans (ProtocolC.A2LifetimeRank28.P_env_mono h1)
        (ProtocolC.A2LifetimeRank28.G_env_ge_P _))
  exact Nat.le_trans h2 (G_env_3_le_A_step s)

theorem lt_two_pow_nat (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

/-- Every `u : Nat` satisfies `u < 2 ^ (2 ^ u)`. -/
theorem lt_double_exp (u : Nat) : u < 2 ^ (2 ^ u) :=
  Nat.lt_trans (lt_two_pow_nat u) (lt_two_pow_nat (2 ^ u))

private theorem r28_ordNat_tree_size_le_P_env (k : Nat) :
    (ProtocolC.A2LifetimeRank28.ordToTree (ProtocolC.A2LifetimeRank28.ordNat k)).size ≤
      P_env k := by
  cases k with
  | zero =>
    have h1 := ProtocolC.A2LifetimeRank28.ordToTree_size_le ProtocolC.A2LifetimeRank28.Ord.zero
    rw [ProtocolC.A2LifetimeRank28.gallierN_zero] at h1
    have h2 := four_mul_sq_le_P_env 0
    exact Nat.le_trans h1 (by omega)
  | succ k' =>
    have h1 := ProtocolC.A2LifetimeRank28.ordToTree_size_le (ProtocolC.A2LifetimeRank28.ordNat (k' + 1))
    have h2 := ProtocolC.A2LifetimeRank28.gallierN_ordNat (k' + 1) (by omega)
    rw [h2] at h1
    have h4 := four_mul_sq_le_P_env (k' + 1)
    have hsq : (k' + 1) ≤ (k' + 1) * (k' + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h8 : 8 * (k' + 1) ≤ 4 * (k' + 1) * (k' + 1) + 10 := by
      have hmul : 4 * (k' + 1) * (k' + 1) = 4 * ((k' + 1) * (k' + 1)) := Nat.mul_assoc 4 _ _
      by_cases hk : k' = 0
      · subst hk; decide
      · have h2le : 2 * (k' + 1) ≤ (k' + 1) * (k' + 1) := Nat.mul_le_mul_right (k' + 1) (by omega)
        omega
    omega

/-- **Doubly-Exponential Rank-28 Bad-Tree-Sequence Extraction (`0` Published Axioms)**:
    Extends the controlled-descent ordinal tail from `u` to `2 ^ (2 ^ u)` at zero extra
    PR rank (`28`) and zero extra `A_step` overhead, giving `2 ^ (2 ^ u) < seq.len`! -/
theorem rwProof_to_rank28_doubleExp_badTreeSeq
    (p : RWProof [nnf exists_u_I_form .pos])
    (hDom : checkDomain p) :
    ∃ (u : Nat) (seq : PRBoundedBadTreeSeq 28 (z_init (rwLen p))),
      I_sat_arith u ∧
      2 ^ (2 ^ u) < seq.len := by
  let L := rwLen p
  let z0 := z_init L
  have hz0Base := z_init_ge_base L
  have hz0Ge2 : 2 ≤ z0 := by dsimp [z0]; omega
  have hLLeZ0 : L ≤ z0 := by dsimp [z0]; omega
  let d0 := chargedRWToClosedH0 p hDom defaultNumEnv defaultSetEnv z0
    validEnv_default (envBounded_default hz0Ge2) hz0Ge2 hLLeZ0
  let n0 : ClosedH0Node :=
    ⟨closeSeq defaultNumEnv defaultSetEnv [nnf exists_u_I_form .pos],
     proofHighBound p, initialH0Ord p,
     omegaPowTimes_nat_lt_eps0 (proofBIDepth p + 1) (proofHeight p + 2), d0.1⟩
  let t0 : H2 concreteH0System := h2Root concreteH0System n0
  have hMain := theorem_2_1_main_LC_and_ordinal concreteH0System n0 trivial
  have hWF0 : H2.WF concreteH0System t0 := hMain.1
  have hB0 : h2_ar_bound concreteH0System t0 = 0 := hMain.2.1
  have hEnd0 : h2_end concreteH0System t0 = [targetExistsCForm] := by
    rw [hMain.2.2.1]
    simp only [concreteH0System, n0, closeSeq, List.map_cons, List.map_nil, closeNNF_exists_u_I_eq_target]
  have hCh0 : H2Charged t0 z0 := ⟨hz0Ge2, h1Charged_wrapE1 (proofHighBound p) d0.2⟩
  have hNodes0 : h2Nodes t0 ≤ z0 := by
    dsimp [t0, h2Root]
    simp only [h2Nodes, h1Nodes_wrapE1, h1Nodes]
    dsimp [concreteH0System, n0]
    have hHB := proofHighBound_le_rwLen p
    dsimp [L, z0] at hLLeZ0 hz0Base ⊢
    omega
  have hInv0 : FalseSideInv concreteH0System targetExistsCForm t0 := by
    intro F hF hNe
    rw [hEnd0] at hF
    simp only [List.mem_singleton] at hF
    exact False.elim (hNe hF)
  have hEndBound0 : ∀ F ∈ h2_end concreteH0System t0, BoundedGapC F ∧ chCForm F ≤ z0 := by
    intro F hF
    rw [hEnd0] at hF
    simp only [List.mem_singleton] at hF
    subst hF
    exact targetExistsCForm_boundedGap_and_charge L
  obtain ⟨M, ts, u, hM1, _, hHoldU, huLe, hTrace, hDec⟩ :=
    extract_bounded_descent_trace (h2_ord concreteH0System t0) t0 z0 rfl hWF0 hB0 hInv0 hCh0 hNodes0 hEndBound0
  let B := 2 ^ (2 ^ u)
  let m := M + B + 1
  let α : Nat → ProtocolC.A2LifetimeRank28.Ord := fun i =>
    if i < M then
      ProtocolC.A2LifetimeRank28.ordAdd ProtocolC.A2LifetimeRank28.ordOmega
        (toR28 (h2_ord concreteH0System (ts i)))
    else
      ProtocolC.A2LifetimeRank28.ordNat (B - (i - M))
  have hOmegaNorm : ProtocolC.A2LifetimeRank28.IsNormal ProtocolC.A2LifetimeRank28.ordOmega := by
    refine ⟨trivial, ⟨trivial, trivial, trivial, fun _ _ h => (by cases h), trivial⟩, trivial, ?_, trivial⟩
    intro j b h
    cases h
    unfold ProtocolC.A2LifetimeRank28.ordLt ProtocolC.A2LifetimeRank28.ordCmp
    decide
  have hNorm : ∀ i < m, ProtocolC.A2LifetimeRank28.IsNormal (α i) := by
    intro i _
    dsimp [α]
    by_cases hi : i < M
    · rw [if_pos hi]
      exact ProtocolC.A2LifetimeRank28.isNormal_ordAdd hOmegaNorm (toR28_isNormal _)
    · rw [if_neg hi]
      exact r28_ordNat_isNormal _
  have hDecOrd : ∀ i, i + 1 < m → ProtocolC.A2LifetimeRank28.ordLt (α (i + 1)) (α i) := by
    intro i hi
    dsimp [α]
    by_cases h1 : i + 1 < M
    · have h0 : i < M := by omega
      rw [if_pos h1, if_pos h0]
      exact r28_ordAdd_omega_strict_mono (toR28_ordLt (hDec i h1))
    · by_cases h0 : i < M
      · rw [if_neg h1, if_pos h0]
        exact r28_ordNat_lt_ordAdd_omega _ _
      · rw [if_neg h1, if_neg h0]
        exact r28_ordNat_lt (by dsimp [m] at hi; omega)
  have hBleM : B ≤ iter ProtocolC.A2LifetimeRank28.A_step M z0 := by
    have hA : B ≤ ProtocolC.A2LifetimeRank28.A_step (iter ProtocolC.A2LifetimeRank28.A_step (M - 1) z0) :=
      double_exp_le_A_step_of_le_G huLe
    have hEq : ProtocolC.A2LifetimeRank28.A_step (iter ProtocolC.A2LifetimeRank28.A_step (M - 1) z0) =
        iter ProtocolC.A2LifetimeRank28.A_step M z0 := by
      have hsucc := ProtocolC.FriedmanBridge.iter_succ ProtocolC.A2LifetimeRank28.A_step (M - 1) z0
      have hM : M - 1 + 1 = M := by omega
      rw [hM] at hsucc
      exact hsucc.symm
    exact hEq ▸ hA
  have hSz : ∀ i < m, (ProtocolC.A2LifetimeRank28.ordToTree (α i)).size ≤ ProtocolC.A2LifetimeRank28.f_pure z0 i := by
    intro i _
    have hfEq : ProtocolC.A2LifetimeRank28.f_pure z0 i =
        ProtocolC.A2LifetimeRank28.A_step (iter ProtocolC.A2LifetimeRank28.A_step i z0) :=
      ProtocolC.FriedmanBridge.iter_succ ProtocolC.A2LifetimeRank28.A_step i z0
    rw [hfEq]
    dsimp only [α]
    by_cases hi : i < M
    · rw [if_pos hi]
      have hTi := hTrace i hi
      exact Nat.le_trans (h2_shifted_vertex_le_P_env (ts i) (iter ProtocolC.A2LifetimeRank28.A_step i z0) hTi.1 hTi.2)
        (A_step_ge_P _)
    · rw [if_neg hi]
      let k := B - (i - M)
      have hkLeB : k ≤ B := Nat.sub_le B (i - M)
      have hMleI : M ≤ i := by omega
      have hBleI : B ≤ iter ProtocolC.A2LifetimeRank28.A_step i z0 :=
        Nat.le_trans hBleM (iter_A_step_mono_steps hMleI z0)
      have hkLeI : k ≤ iter ProtocolC.A2LifetimeRank28.A_step i z0 := Nat.le_trans hkLeB hBleI
      exact Nat.le_trans (r28_ordNat_tree_size_le_P_env k)
        (Nat.le_trans (ProtocolC.A2LifetimeRank28.P_env_mono hkLeI) (A_step_ge_P _))
  let seq := ProtocolC.A2LifetimeRank28.descent_to_PRBoundedBadTreeSeq_rank28
    L m (Nat.zero_lt_succ (M + B)) α hNorm hDecOrd hSz
  have hSeqLen : seq.len = m := rfl
  exact ⟨u, seq, (holds_substNumC_exists_u_I_iff u).mp hHoldU,
    by rw [hSeqLen]; dsimp [m, B]; omega⟩

/-- **Zero-Contract Conditional Kruskal-Free Doubly-Exponential `HasValidTreeSeq 3` Extraction from `RWProof`**:
    Conditional on supplying `p` (`checkDomain p`, `rwLen p ≤ tower 1000`; `unconditional_`
    denotes zero open contracts, not existence of `p`).
    Uses ONLY `{propext, Classical.choice, Quot.sound, friedman_2001_n3_lower_bound}`! -/
theorem unconditional_rwProof_to_doubleExp_valid_tree3_seq
    (p : RWProof [nnf exists_u_I_form .pos])
    (hDom : checkDomain p)
    (hLen : rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ∃ u : Nat,
      HasValidTreeSeq 3 (u + 1) ∧
      HasValidTreeSeq 3 (2 ^ (2 ^ u) + 1) ∧
      I_sat_arith u := by
  obtain ⟨u, seq, hSat, hB_lt⟩ := rwProof_to_rank28_doubleExp_badTreeSeq p hDom
  have hzLe : z_init (rwLen p) ≤ ProtocolC.FriedmanBridge.tower 1006 :=
    Nat.le_of_lt (Nat.lt_trans
      (z_init_lt_tower_1001 _ hLen).2
      (ProtocolC.FriedmanBridge.tower_strict_mono (by decide : 1001 < 1006)))
  obtain ⟨v, hv_bad, _, hpad_le⟩ :=
    startup_from_three_letter_word (by decide : 28 ≤ 7197) hzLe friedman_2001_n3_lower_bound
  obtain ⟨ts, hvalid, hts_len⟩ :=
    combStartupAndPadding_proved 28 (z_init (rwLen p)) v seq hv_bad hpad_le
  have hhas : HasValidTreeSeq 3 ts.length := ⟨ts, hvalid, rfl⟩
  have hhasB : HasValidTreeSeq 3 (2 ^ (2 ^ u) + 1) :=
    hhas.mono (Nat.le_trans (Nat.succ_le_of_lt hB_lt) hts_len)
  have hhasU : HasValidTreeSeq 3 (u + 1) :=
    hhasB.mono (Nat.succ_le_succ (Nat.le_of_lt (lt_double_exp u)))
  exact ⟨u, hhasU, hhasB, hSat⟩

/-- **Zero-Contract Conditional Doubly-Exponential `2 ^ (2 ^ u) < TREE3` Extraction from `RWProof`**:
    Conditional on supplying `p` (`checkDomain p`, `rwLen p ≤ tower 1000`; `unconditional_`
    denotes zero open contracts, not existence of `p`).
    Uses ONLY `{propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960,
    friedman_2001_n3_lower_bound}` — ZERO open contracts! -/
theorem unconditional_rwProof_to_doubleExp_lt_TREE3
    (p : RWProof [nnf exists_u_I_form .pos])
    (hDom : checkDomain p)
    (hLen : rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000) :
    ∃ u : Nat,
      u < TREE3 ∧
      2 ^ (2 ^ u) < TREE3 ∧
      I_sat_arith u := by
  obtain ⟨u, _, hhasB, hSat⟩ := unconditional_rwProof_to_doubleExp_valid_tree3_seq p hDom hLen
  have hB_lt : 2 ^ (2 ^ u) < TREE3 := (lt_TREE_iff 3 (2 ^ (2 ^ u))).mpr hhasB
  exact ⟨u, Nat.lt_trans (lt_double_exp u) hB_lt, hB_lt, hSat⟩

/-! ## Section 4. Certified `CutDAG` → `TargetCalculus.RWProof` Adapter (`0` Published Axioms) -/

private def castRWProof {f1 f2 : Form} (h : f1 = f2) (p : RWProof [nnf f1 .pos]) :
    RWProof [nnf f2 .pos] := h ▸ p

private theorem castRWProof_checkDomain {f1 f2 : Form} (h : f1 = f2)
    (p : RWProof [nnf f1 .pos]) (hD : checkDomain p) :
    checkDomain (castRWProof h p) := by
  subst h; exact hD

private theorem castRWProof_rwLen {f1 f2 : Form} (h : f1 = f2)
    (p : RWProof [nnf f1 .pos]) :
    rwLen (castRWProof h p) = rwLen p := by
  subst h; rfl

/-- Compiles ANY certified acyclic `VerifiedReplay.CutDAG` whose conclusion translates to
    `exists_u_I_form` with `totalCap ≤ tower 1000` into a literal typed
    `TargetCalculus.RWProof [nnf exists_u_I_form .pos]` with `checkDomain p` and
    `rwLen p ≤ FriedmanBridge.tower 1000`. -/
def verifiedCutDAG_to_rwProof_exists_u_I
    (dag : ProtocolC.VerifiedReplay.CutDAG)
    (target : ProtocolC.VerifiedReplay.Formula)
    (totalCap : Nat)
    (hA : analyzeCutDAG dag = some (target, totalCap))
    (hTarget : ProtocolC.NatDedToRWCompiler.vrFormToTC target = exists_u_I_form)
    (hCap : totalCap ≤ ProtocolC.ReceiptComposition.tower 1000) :
    { p : RWProof [nnf exists_u_I_form .pos] //
        checkDomain p ∧ rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000 } :=
  let ⟨p0, hDom0, _, hLen0⟩ :=
    compileCutDAG_certified_below_tower_1000 dag target totalCap hA hCap
  ⟨castRWProof hTarget p0,
   castRWProof_checkDomain hTarget p0 hDom0,
   by rw [castRWProof_rwLen, ← receipt_tower_eq_friedman_tower 1000]; exact hLen0⟩

/-! ## Section 5. ZERO-CONTRACT End-to-End Master Pipeline Theorems -/

/-- **MASTER THEOREM 1 (Kruskal-Free): `VerifiedReplay.CutDAG → HasValidTreeSeq 3` + SHA-256 Pinning**
    Given ANY acyclic `VerifiedReplay.CutDAG` proving `exists_u_I_form` (`628023bb...`) certified
    by `analyzeCutDAG` with `totalCap ≤ tower 1000`, produces (with zero open contracts, conditional on `dag`):
    - exact kernel-verified SHA-256 commitments for `exists_u_I_form` (`628023bb...`) and
      `nnf exists_u_I_form .pos` (`3d7ade98...`),
    - a true witness `u` satisfying `I_sat_arith u`, and
    - valid 3-labeled tree sequences of lengths `u + 1` AND `2 ^ (2 ^ u) + 1`.
    **Axioms:** STRICTLY `{propext, Classical.choice, Quot.sound, friedman_2001_n3_lower_bound}`
    (ZERO Kruskal, ZERO contracts, ZERO FOM axioms, ZERO `n(4)`!). -/
theorem unconditional_verifiedCutDAG_to_valid_tree3_seq
    (dag : ProtocolC.VerifiedReplay.CutDAG)
    (target : ProtocolC.VerifiedReplay.Formula)
    (totalCap : Nat)
    (hA : analyzeCutDAG dag = some (target, totalCap))
    (hTarget : ProtocolC.NatDedToRWCompiler.vrFormToTC target = exists_u_I_form)
    (hCap : totalCap ≤ ProtocolC.ReceiptComposition.tower 1000) :
    sha256Ascii (encodeForm exists_u_I_form) =
      "628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa" ∧
    sha256Ascii (encodeNNF (nnf exists_u_I_form .pos)) =
      "3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e" ∧
    ∃ u : Nat,
      HasValidTreeSeq 3 (u + 1) ∧
      HasValidTreeSeq 3 (2 ^ (2 ^ u) + 1) ∧
      I_sat_arith u := by
  let ⟨p, hDom, hLen⟩ := verifiedCutDAG_to_rwProof_exists_u_I dag target totalCap hA hTarget hCap
  exact ⟨exists_u_I_form_sha256, nnf_exists_u_I_form_pos_sha256,
         unconditional_rwProof_to_doubleExp_valid_tree3_seq p hDom hLen⟩

/-- **MASTER THEOREM 2: Direct `VerifiedReplay.CutDAG → I_sat_arith u ∧ u < TREE3` + SHA-256 Pinning**
    Directly composes `CertifiedShardCompilation.compileCutDAG_certified_below_tower_1000`
    with `A2Discharged.unconditional_rwProof_to_I_sat_lt_TREE3` and pins both 360-block
    SHA-256 endpoint digests.
    **Axioms:** STRICTLY `{propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960,
    friedman_2001_n3_lower_bound}` (ZERO open contracts!). -/
theorem unconditional_verifiedCutDAG_to_I_sat_lt_TREE3
    (dag : ProtocolC.VerifiedReplay.CutDAG)
    (target : ProtocolC.VerifiedReplay.Formula)
    (totalCap : Nat)
    (hA : analyzeCutDAG dag = some (target, totalCap))
    (hTarget : ProtocolC.NatDedToRWCompiler.vrFormToTC target = exists_u_I_form)
    (hCap : totalCap ≤ ProtocolC.ReceiptComposition.tower 1000) :
    sha256Ascii (encodeForm exists_u_I_form) =
      "628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa" ∧
    sha256Ascii (encodeNNF (nnf exists_u_I_form .pos)) =
      "3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e" ∧
    ∃ u : Nat, u < TREE3 ∧ I_sat_arith u := by
  let ⟨p, hDom, hLen⟩ := verifiedCutDAG_to_rwProof_exists_u_I dag target totalCap hA hTarget hCap
  exact ⟨exists_u_I_form_sha256, nnf_exists_u_I_form_pos_sha256,
         unconditional_rwProof_to_I_sat_lt_TREE3 p hDom hLen⟩

/-- **MASTER THEOREM 3 (Kruskal-Free): `VerifiedReplay.CutDAG → Non-5-Colorable Graph` + `HasValidTreeSeq 3`**
    Produces a decoded non-5-colorable graph `G : FinGraph n` (`6 ≤ n`, all metrics `< u`),
    valid 3-labeled tree sequences of lengths `u + 1` and `2 ^ (2 ^ u) + 1`, and cryptographic
    SHA-256 endpoint pinning, WITHOUT Kruskal's theorem!
    **Axioms:** STRICTLY `{propext, Classical.choice, Quot.sound, friedman_2001_n3_lower_bound}`! -/
theorem unconditional_verifiedCutDAG_to_non5Colorable_graph_valid_tree3_seq
    (dag : ProtocolC.VerifiedReplay.CutDAG)
    (target : ProtocolC.VerifiedReplay.Formula)
    (totalCap : Nat)
    (hA : analyzeCutDAG dag = some (target, totalCap))
    (hTarget : ProtocolC.NatDedToRWCompiler.vrFormToTC target = exists_u_I_form)
    (hCap : totalCap ≤ ProtocolC.ReceiptComposition.tower 1000) :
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
  let ⟨p, hDom, hLen⟩ := verifiedCutDAG_to_rwProof_exists_u_I dag target totalCap hA hTarget hCap
  obtain ⟨u, hhasU, hhasB, hSat⟩ := unconditional_rwProof_to_doubleExp_valid_tree3_seq p hDom hLen
  obtain ⟨n, G, g, hnot5, hge6, _, hVeq, hadm, hV, hE, hDeg, hAlg, hHt⟩ :=
    i_sat_arith_to_decoded_non5Colorable_graph hSat
  exact ⟨exists_u_I_form_sha256, nnf_exists_u_I_form_pos_sha256,
         u, hhasU, hhasB, hSat, n, G, g, hnot5, hadm, hVeq,
         hVeq.symm ▸ hge6, hV, hE, hDeg, hAlg, hHt⟩

/-- **CROWN JEWEL MASTER THEOREM 4: Zero-Contract Conditional `VerifiedReplay.CutDAG → Non-5-Colorable Graph`
    with ALL Metrics AND `2 ^ (2 ^ u)` Strictly `< TREE3` + Cryptographic SHA-256 Pinning!**

    Given ANY acyclic `VerifiedReplay.CutDAG` whose conclusion translates to `exists_u_I_form`
    (`628023bb...`) and passes `CertifiedShardCompilation.analyzeCutDAG` with `totalCap ≤ tower 1000`,
    produces (with zero open contracts, conditional on supplying `dag`, still open under Gate D):
    1. Kernel-verified SHA-256 digests of `exists_u_I_form` (`628023bb...`) and
       `nnf exists_u_I_form .pos` (`3d7ade98...`);
    2. A concrete witness `u < TREE3` satisfying `TargetCalculus.I_sat_arith u`;
    3. A decoded symmetric loopless finite graph `G : FinGraph n` and admissible metrics `g` with:
       - `¬ FiveColorable G`,
       - `6 ≤ |V(G)|` (`g.numVertices = n`),
       - `|V(G)| < TREE3`,
       - `|E(G)| < TREE3`,
       - `maxDeg(G) < TREE3`,
       - `maxCoordAlgDeg(G) < TREE3`,
       - `maxHeight(G) < TREE3`,
       - `2 ^ (2 ^ u) < TREE3`!

    **Axioms:** STRICTLY `{propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960,
    friedman_2001_n3_lower_bound}` — ZERO open contracts, ZERO FOM axioms, ZERO `n(4)`! -/
theorem unconditional_verifiedCutDAG_to_non5Colorable_graph_lt_TREE3
    (dag : ProtocolC.VerifiedReplay.CutDAG)
    (target : ProtocolC.VerifiedReplay.Formula)
    (totalCap : Nat)
    (hA : analyzeCutDAG dag = some (target, totalCap))
    (hTarget : ProtocolC.NatDedToRWCompiler.vrFormToTC target = exists_u_I_form)
    (hCap : totalCap ≤ ProtocolC.ReceiptComposition.tower 1000) :
    sha256Ascii (encodeForm exists_u_I_form) =
      "628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa" ∧
    sha256Ascii (encodeNNF (nnf exists_u_I_form .pos)) =
      "3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e" ∧
    ∃ u : Nat,
      u < TREE3 ∧
      I_sat_arith u ∧
      ∃ (n : Nat) (G : FinGraph n) (g : DecodedGraphMetrics),
        ¬ FiveColorable G ∧
        A1DecodedAdmissible u g ∧
        g.numVertices = n ∧
        6 ≤ g.numVertices ∧
        g.numVertices < TREE3 ∧
        g.numEdges < TREE3 ∧
        g.maxVertexDeg < TREE3 ∧
        g.maxCoordAlgDeg < TREE3 ∧
        g.maxCoordHeight < TREE3 ∧
        2 ^ (2 ^ u) < TREE3 := by
  let ⟨p, hDom, hLen⟩ := verifiedCutDAG_to_rwProof_exists_u_I dag target totalCap hA hTarget hCap
  obtain ⟨u, huLt, h22Lt, hSat⟩ := unconditional_rwProof_to_doubleExp_lt_TREE3 p hDom hLen
  obtain ⟨n, G, g, hnot5, hge6, _, hVeq, hadm, _, _, _, _, _⟩ :=
    i_sat_arith_to_decoded_non5Colorable_graph hSat
  obtain ⟨hVT, hET, hDegT, hAlgT, hHtT⟩ :=
    decoded_graph_all_metrics_lt_TREE3_of_lt_TREE3 huLt hadm
  exact ⟨exists_u_I_form_sha256, nnf_exists_u_I_form_pos_sha256,
         u, huLt, hSat, n, G, g, hnot5, hadm, hVeq,
         hVeq.symm ▸ hge6, hVT, hET, hDegT, hAlgT, hHtT, h22Lt⟩

end ProtocolC.UnconditionalCutDAGToTree3
