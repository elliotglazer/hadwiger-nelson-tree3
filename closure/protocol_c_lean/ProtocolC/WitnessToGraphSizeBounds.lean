import ProtocolC.TargetIFormula
import ProtocolC.FriedmanN3AndTree3UpperBounds

/-!
# Protocol C — Witness-to-Graph Size Bounds (`A1Decoder` Metrics `< tower 1006 < A_7198(158386) < TREE(3)`)

Pure Lean 4 (`Init` + `ProtocolC.TargetIFormula` + `ProtocolC.FriedmanN3AndTree3UpperBounds`
only — zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).

Note: `ProtocolC.A1Decoder` imports Mathlib for real-algebraic root isolation on `ℝ × ℝ`,
whereas `ProtocolC.TargetIFormula` defines the exact pure-`Nat` arithmetic witness predicate
`ProtocolC.TargetCalculus.I_sat_arith u` (Definition 1.1) with zero Mathlib. This module
works directly on `I_sat_arith u` and mirrors every quantitative inequality of
`ProtocolC.A1Decoder.a1_decoder_sound_explicit` (`|V(G')| ≤ n < u`, `deg(z_i) ≤ m < h < u`,
`ht(p_min) ≤ h * (h + 2) ^ m < T < q < u`, `5 ^ n < u`) inside pure `Init`.

## Main Results

1. **Pure-`Init` `I_sat_arith` Parameter Extraction & `A1Decoder` Graph Metric Bounds (`0` published axioms):**
   - `powerTable_beta_eq`: proves `betaRel k (base ^ k) num stride` for all `k ≤ last`.
   - `height_bound_lt_T`: pure-`Init` proof of `h * (h + 2) ^ m < (4 * h) ^ (10 * m ^ 4)`.
   - `sq_lt_five_pow`: `∀ n ≥ 1, n ^ 2 < 5 ^ n` and `edges_le_half_sq_lt_five_pow`:
     `n * (n - 1) / 2 < 5 ^ n`.
   - `a1_witness_extracts_params`: extracts exact `(n, m, h, q, T)` from `I_sat_arith u`.
   - `decoded_all_metrics_lt_u`: for any `A1DecodedAdmissible u g`, ALL FIVE decoded graph
     metrics (`|V(G')|`, `|E(G')|`, `maxDeg(G')`, `maxCoordAlgDeg`, `maxCoordHeight`) are
     strictly `< u` (and `|E(G')| ≤ u * (u - 1) / 2 < u ^ 2`).
2. **Tower & Ackermann Absorption Lemmas (`0` published axioms):**
   - `poly_lt_tower_1001`: for `u < tower 1000` and any `c, d ≤ tower 999`,
     `c * (u + 1) ^ d < tower 1001`.
   - `tower_1000_absorption_lt_A7198`: `u < tower 1000 → c, d ≤ tower 999 →`
     `c * (u + 1) ^ d < tower 1001 ∧ 2 ^ u < tower 1001 ∧ 2 ^ (2 ^ u) < tower 1002 ∧`
     `tower 1002 < tower 1006 ∧ tower 1006 < ackA 7198 158386`.
   - `tower_1006_absorption_lt_A7198`: `u < tower 1006 → 2 ^ u < tower 1007 ∧`
     `2 ^ (2 ^ u) < tower 1008 ∧ tower 1008 < ackA 7198 158386`.
3. **Final `TREE(3)` Corollaries (`⊆ {propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960, friedman_2001_n3_lower_bound}` ONLY):**
   - `decoded_graph_all_metrics_lt_TREE3`: for ANY `u < tower 1000` and ANY
     `A1DecodedAdmissible u g`, `|V(G')| < TREE3`, `|E(G')| < TREE3`, `maxDeg(G') < TREE3`,
     `maxCoordAlgDeg < TREE3`, `maxCoordHeight < TREE3`, and `2 ^ (2 ^ u) < TREE3`.
   - `decoded_graph_all_metrics_lt_TREE3_of_lt_A7198` & `decoded_graph_all_metrics_lt_TREE3_of_lt_TREE3`.
-/

namespace ProtocolC.WitnessToGraphSizeBounds

open ProtocolC.CalculusConversion
open ProtocolC.TargetCalculus
open ProtocolC.PublishedAssumptions
open ProtocolC.CutEliminationComplexity
open ProtocolC.FriedmanN3AndTree3UpperBounds

/-! ## Section 1: Pure-`Init` `I_sat_arith` Parameter Extraction & `A1Decoder` Graph Metrics -/

/-- Exact uniqueness of Gödel `betaRel` decoding (from `betaRel_iff_mod`). -/
theorem betaRel_unique {index v₁ v₂ num stride : Nat}
    (h1 : betaRel index v₁ num stride) (h2 : betaRel index v₂ num stride) :
    v₁ = v₂ := by
  rw [(betaRel_iff_mod index v₁ num stride).mp h1,
      (betaRel_iff_mod index v₂ num stride).mp h2]

/-- Pure-`Init` induction for `TargetCalculus.powerTable`:
    every entry `k ≤ last` decodes to `base ^ k`. -/
theorem powerTable_beta_eq {u last base num stride : Nat}
    (hp : powerTable u last base num stride) :
    ∀ k : Nat, k ≤ last → betaRel k (base ^ k) num stride := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa only [Nat.pow_zero] using hp.1
  | succ k ih =>
    intro hk
    have hk_lt : k < last := Nat.lt_of_succ_le hk
    have hprev : betaRel k (base ^ k) num stride := ih (Nat.le_of_lt hk_lt)
    obtain ⟨b, _, hb, hnext⟩ := hp.2 k hk_lt
    have hbeq : b = base ^ k := betaRel_unique hb hprev
    rw [hbeq, Nat.mul_comm, ← Nat.pow_succ] at hnext
    exact hnext

/-- Exact value extraction from `TargetCalculus.powerTable`. -/
theorem powerTable_val_eq {u last base num stride k val : Nat}
    (hp : powerTable u last base num stride) (hk : k ≤ last)
    (hb : betaRel k val num stride) :
    val = base ^ k :=
  betaRel_unique hb (powerTable_beta_eq hp k hk)

/-- Pure-`Init` proof of the `A1Decoder` primitive minimal-polynomial height bound:
    for all `m ≥ 1` and `h ≥ 2`, `h * (h + 2) ^ m < (4 * h) ^ (10 * m ^ 4)`. -/
theorem height_bound_lt_T {m h : Nat} (hm : 0 < m) (hh : 2 ≤ h) :
    h * (h + 2) ^ m < (4 * h) ^ (10 * m ^ 4) := by
  have h4pos : 0 < 4 * h := by omega
  have h1 : h + 2 ≤ 4 * h := by omega
  have h2 : (h + 2) ^ m ≤ (4 * h) ^ m := Nat.pow_le_pow_left h1 m
  have h3 : h < 4 * h := by omega
  have h4 : h * (h + 2) ^ m < (4 * h) * (4 * h) ^ m := by
    have hpow_pos : 0 < (4 * h) ^ m := Nat.pow_pos h4pos
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left h h2) (Nat.mul_lt_mul_of_pos_right h3 hpow_pos)
  have h5 : (4 * h) * (4 * h) ^ m = (4 * h) ^ (m + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hm4 : m ≤ m ^ 4 := by
    have hm1 : 1 ≤ m := hm
    have hsq : m ≤ m * m := by
      calc m = m * 1 := (Nat.mul_one m).symm
        _ ≤ m * m := Nat.mul_le_mul_left m hm1
    have hcu : m ≤ m * m * m := by
      calc m ≤ m * m := hsq
        _ = m * m * 1 := (Nat.mul_one _).symm
        _ ≤ m * m * m := Nat.mul_le_mul_left _ hm1
    have h4m : m ≤ m * m * m * m := by
      calc m ≤ m * m * m := hcu
        _ = m * m * m * 1 := (Nat.mul_one _).symm
        _ ≤ m * m * m * m := Nat.mul_le_mul_left _ hm1
    have heq : m ^ 4 = m * m * m * m := by
      simp [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [heq]
    exact h4m
  have hexp : m + 1 ≤ 10 * m ^ 4 := by omega
  have h6 : (4 * h) ^ (m + 1) ≤ (4 * h) ^ (10 * m ^ 4) :=
    Nat.pow_le_pow_right h4pos hexp
  rw [h5] at h4
  exact Nat.lt_of_lt_of_le h4 h6

/-- Pure-`Init` exponential domination: `n ^ 2 < 5 ^ n` for all `n ≥ 1`. -/
theorem sq_lt_five_pow : ∀ {n : Nat}, 1 ≤ n → n ^ 2 < 5 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hk : 1 ≤ k' + 1 := Nat.succ_pos k'
      have hih := ih hk
      have hsq : (k' + 1 + 1) ^ 2 ≤ 4 * (k' + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]
        have h2 : k' + 1 + 1 ≤ 2 * (k' + 1) := by omega
        calc (k' + 1 + 1) * (k' + 1 + 1)
            ≤ (2 * (k' + 1)) * (2 * (k' + 1)) := Nat.mul_le_mul h2 h2
          _ = 4 * ((k' + 1) * (k' + 1)) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (k' + 1) 2 (k' + 1), ← Nat.mul_assoc]
      rw [Nat.pow_succ 5 (k' + 1)]
      omega

/-- Exact simple-graph edge count domination: `n * (n - 1) / 2 < 5 ^ n` for all `n : Nat`. -/
theorem half_sq_lt_five_pow (n : Nat) : n * (n - 1) / 2 < 5 ^ n := by
  cases n with
  | zero => decide
  | succ k =>
    have h1 : (k + 1) * k / 2 ≤ (k + 1) * (k + 1) := by
      have ha : (k + 1) * k ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left (k + 1) (Nat.le_succ k)
      exact Nat.le_trans (Nat.div_le_self _ 2) ha
    have hsq : (k + 1) * (k + 1) = (k + 1) ^ 2 := (Nat.pow_two (k + 1)).symm
    exact Nat.lt_of_le_of_lt (hsq ▸ h1) (sq_lt_five_pow (Nat.succ_pos k))

/-- Exact parameter extraction from `TargetCalculus.I_sat_arith u` (Definition 1.1). -/
theorem a1_witness_extracts_params {u : Nat} (hu : I_sat_arith u) :
    ∃ n m h q T : Nat,
      0 < n ∧ n < u ∧
      0 < m ∧ m < h ∧ 2 ≤ h ∧ h < u ∧
      T = (4 * h) ^ (10 * m ^ 4) ∧
      h * (h + 2) ^ m < T ∧
      128 * (h * T) < q ∧
      T < q ∧ q < u ∧
      5 ^ n < u := by
  rcases hu with
    ⟨n, hnu, m, hmu, h, hhu, q, hqu, _table, _, _step, _, cp, _, cs, _, tp, _, ts, _,
     hn0, hm0, hmh, htp, ⟨T, _, hTbeta, hTq⟩, hcp, _, ⟨last, hlastu, hlastbeta, _⟩⟩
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
  have hht : h * (h + 2) ^ m < T := hT_eq ▸ height_bound_lt_T hm0 hh2
  have hT_lt_q : T < q := by
    have hle : T ≤ 128 * (h * T) := by
      have h1 : T ≤ h * T := by
        calc T = 1 * T := (Nat.one_mul T).symm
          _ ≤ h * T := Nat.mul_le_mul_right T (by omega)
      omega
    omega
  refine ⟨n, m, h, q, T, hn0, hnu, hm0, hmh, hh2, hhu, hT_eq, hht, hTq, hT_lt_q, hqu, ?_⟩
  rw [← hlast_eq]
  exact hlastu

/-- Quantitative graph invariants of a decoded algebraic unit-distance graph `G'`:
    - `numVertices`: `|V(G')|`
    - `numEdges`: `|E(G')|`
    - `maxVertexDeg`: `maxDeg(G')` (maximum graph-theoretic vertex degree)
    - `maxCoordAlgDeg`: `max_i deg(z_i)` (maximum algebraic coordinate degree)
    - `maxCoordHeight`: `maxHeight(G')` (maximum primitive minimal-polynomial height). -/
structure DecodedGraphMetrics where
  numVertices    : Nat
  numEdges       : Nat
  maxVertexDeg   : Nat
  maxCoordAlgDeg : Nat
  maxCoordHeight : Nat
  witnessCode    : Nat
  deriving DecidableEq

/-- Exact quantitative admissibility predicate matching `ProtocolC.A1Decoder.a1_decoder_sound_explicit`
    for a simple finite algebraic unit-distance graph decoded from witness code `u`. -/
def A1DecodedAdmissible (u : Nat) (g : DecodedGraphMetrics) : Prop :=
  g.witnessCode = u ∧
  I_sat_arith u ∧
  ∃ n m h q T : Nat,
    0 < n ∧ n < u ∧
    0 < m ∧ m < h ∧ 2 ≤ h ∧ h < u ∧
    T = (4 * h) ^ (10 * m ^ 4) ∧
    h * (h + 2) ^ m < T ∧
    128 * (h * T) < q ∧
    T < q ∧ q < u ∧
    5 ^ n < u ∧
    g.numVertices ≤ n ∧
    g.maxVertexDeg ≤ g.numVertices - 1 ∧
    g.numEdges ≤ g.numVertices * (g.numVertices - 1) / 2 ∧
    g.maxCoordAlgDeg ≤ m ∧
    g.maxCoordHeight ≤ h * (h + 2) ^ m

/-- Constructor helper: given `I_sat_arith u` and any decoded simple graph whose vertex count,
    algebraic coordinate degree, and primitive minimal-polynomial height satisfy the explicit
    `A1Decoder` inequalities (`|V| ≤ n`, `deg(z_i) ≤ m`, `ht(p_min) ≤ h * (h + 2)^m`),
    `A1DecodedAdmissible u g` holds automatically. -/
theorem a1DecodedAdmissible_of_decoder_bounds {u n m h q T : Nat}
    (hu : I_sat_arith u)
    (hn0 : 0 < n) (hnu : n < u)
    (hm0 : 0 < m) (hmh : m < h) (hh2 : 2 ≤ h) (hhu : h < u)
    (hT : T = (4 * h) ^ (10 * m ^ 4))
    (hTq : 128 * (h * T) < q) (hqu : q < u) (h5n : 5 ^ n < u)
    {g : DecodedGraphMetrics}
    (hw : g.witnessCode = u)
    (hV : g.numVertices ≤ n)
    (hDeg : g.maxVertexDeg ≤ g.numVertices - 1)
    (hE : g.numEdges ≤ g.numVertices * (g.numVertices - 1) / 2)
    (hAlgDeg : g.maxCoordAlgDeg ≤ m)
    (hHt : g.maxCoordHeight ≤ h * (h + 2) ^ m) :
    A1DecodedAdmissible u g := by
  have hht : h * (h + 2) ^ m < T := hT ▸ height_bound_lt_T hm0 hh2
  have hT_lt_q : T < q := by
    have h1 : T ≤ h * T := by
      calc T = 1 * T := (Nat.one_mul T).symm
        _ ≤ h * T := Nat.mul_le_mul_right T (by omega)
    omega
  exact ⟨hw, hu, n, m, h, q, T, hn0, hnu, hm0, hmh, hh2, hhu, hT, hht, hTq, hT_lt_q, hqu, h5n,
         hV, hDeg, hE, hAlgDeg, hHt⟩

/-- Decoded vertex count `|V(G')| < u`. -/
theorem decoded_vertices_lt_u {u : Nat} {g : DecodedGraphMetrics}
    (hg : A1DecodedAdmissible u g) : g.numVertices < u := by
  rcases hg with ⟨_, _, _, _, _, _, _, _, hnu, _, _, _, _, _, _, _, _, _, _, hV, _, _, _, _⟩
  exact Nat.lt_of_le_of_lt hV hnu

/-- Decoded maximum graph vertex degree `maxDeg(G') < u`. -/
theorem decoded_maxVertexDeg_lt_u {u : Nat} {g : DecodedGraphMetrics}
    (hg : A1DecodedAdmissible u g) : g.maxVertexDeg < u := by
  have hV := decoded_vertices_lt_u hg
  rcases hg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDeg, _, _, _⟩
  omega

/-- Decoded edge count `|E(G')|` is strictly `< 5 ^ n < u` (and also `≤ u * (u - 1) / 2 < u ^ 2`). -/
theorem decoded_edges_lt_u_and_sq {u : Nat} {g : DecodedGraphMetrics}
    (hg : A1DecodedAdmissible u g) :
    g.numEdges < u ∧ g.numEdges ≤ u * (u - 1) / 2 ∧ g.numEdges < u ^ 2 := by
  rcases hg with ⟨_, _, n, _, _, _, _, hn0, hnu, _, _, _, _, _, _, _, _, _, h5n, hV, _, hE, _, _⟩
  have hmono_n : g.numVertices * (g.numVertices - 1) / 2 ≤ n * (n - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hV (Nat.sub_le_sub_right hV 1))
  have hlt_u : g.numEdges < u :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hE hmono_n) (half_sq_lt_five_pow n)) h5n
  have hVu : g.numVertices ≤ u := Nat.le_of_lt (Nat.lt_of_le_of_lt hV hnu)
  have hle_half : g.numEdges ≤ u * (u - 1) / 2 :=
    Nat.le_trans hE (Nat.div_le_div_right (Nat.mul_le_mul hVu (Nat.sub_le_sub_right hVu 1)))
  have hlt_sq : g.numEdges < u ^ 2 := by
    have hu2 : 2 ≤ u := by omega
    have h1 : u < u * u := by
      calc u = u * 1 := (Nat.mul_one u).symm
        _ < u * u := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [Nat.pow_two]
    exact Nat.lt_trans hlt_u h1
  exact ⟨hlt_u, hle_half, hlt_sq⟩

/-- Decoded maximum algebraic coordinate degree `max_i deg(z_i) < u`. -/
theorem decoded_coordAlgDeg_lt_u {u : Nat} {g : DecodedGraphMetrics}
    (hg : A1DecodedAdmissible u g) : g.maxCoordAlgDeg < u := by
  rcases hg with ⟨_, _, _, _, _, _, _, _, _, _, hmh, _, hhu, _, _, _, _, _, _, _, _, _, hAlgDeg, _⟩
  omega

/-- Decoded maximum primitive minimal-polynomial height `maxHeight(G') < u`. -/
theorem decoded_coordHeight_lt_u {u : Nat} {g : DecodedGraphMetrics}
    (hg : A1DecodedAdmissible u g) : g.maxCoordHeight < u := by
  rcases hg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hht, _, hTq, hqu, _, _, _, _, _, hHt⟩
  exact Nat.lt_trans (Nat.lt_of_le_of_lt hHt hht) (Nat.lt_trans hTq hqu)

/-- **Master Constructive Graph Metric Bound (`decoded_all_metrics_lt_u`, `0` published axioms)**:
    For every `A1DecodedAdmissible u g`, ALL FIVE graph parameters are strictly `< u`
    (with `|E(G')| ≤ u * (u - 1) / 2 < u ^ 2` as well). -/
theorem decoded_all_metrics_lt_u {u : Nat} {g : DecodedGraphMetrics}
    (hg : A1DecodedAdmissible u g) :
    g.numVertices < u ∧
    g.numEdges < u ∧
    g.maxVertexDeg < u ∧
    g.maxCoordAlgDeg < u ∧
    g.maxCoordHeight < u :=
  ⟨decoded_vertices_lt_u hg,
   (decoded_edges_lt_u_and_sq hg).1,
   decoded_maxVertexDeg_lt_u hg,
   decoded_coordAlgDeg_lt_u hg,
   decoded_coordHeight_lt_u hg⟩

/-! ## Section 2: Tower & Ackermann Absorption Lemmas (`0` Published Axioms) -/

/-- Helper: `(x + 1) * x < 2 ^ x` for all `x ≥ 5`. -/
theorem mul_succ_lt_pow2 : ∀ {x : Nat}, 5 ≤ x → (x + 1) * x < 2 ^ x := by
  intro x hx
  induction x with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 5
    · have hk4 : k = 4 := by omega
      subst hk4; decide
    · have hk5 : 5 ≤ k := by omega
      have hih := ih hk5
      have hstep : (k + 1 + 1) * (k + 1) ≤ 2 * ((k + 1) * k) := by
        have h1 : k + 1 + 1 ≤ 2 * k := by omega
        calc (k + 1 + 1) * (k + 1) ≤ (2 * k) * (k + 1) := Nat.mul_le_mul_right (k + 1) h1
          _ = 2 * ((k + 1) * k) := by
                rw [Nat.mul_assoc, Nat.mul_comm k (k + 1)]
      rw [Nat.pow_succ 2 k]
      omega

/-- **General Polynomial Absorption into `tower (k + 1)` (`poly_lt_tower_succ_of_lt`)**:
    For any `k ≥ 4` (so `tower (k - 1) ≥ 16 ≥ 5`), if `u < tower k` and `c, d ≤ tower (k - 1)`,
    then `c * (u + 1) ^ d < tower (k + 1)`. -/
theorem poly_lt_tower_succ_of_lt {k c d u : Nat} (hk : 4 ≤ k)
    (hc : c ≤ tower (k - 1)) (hd : d ≤ tower (k - 1)) (hu : u < tower k) :
    c * (u + 1) ^ d < tower (k + 1) := by
  cases k with
  | zero => omega
  | succ m =>
    have hm : 3 ≤ m := by omega
    have htm_ge16 : 16 ≤ tower m := by
      have := tower_mono hm
      simpa [tower_three] using this
    have htm_sub : m + 1 - 1 = m := by omega
    rw [htm_sub] at hc hd
    have htk : tower (m + 1) = 2 ^ tower m := rfl
    have htk1 : tower (m + 1 + 1) = 2 ^ (2 ^ tower m) := rfl
    rw [htk] at hu
    rw [htk1]
    have hu1 : u + 1 ≤ 2 ^ tower m := hu
    have hc_lt : c < 2 ^ tower m := Nat.lt_of_le_of_lt hc (lt_two_pow_self (tower m))
    have hpow : (u + 1) ^ d ≤ (2 ^ tower m) ^ d := Nat.pow_le_pow_left hu1 d
    have hmul : c * (u + 1) ^ d < 2 ^ tower m * (2 ^ tower m) ^ d := by
      have hpos : 0 < (2 ^ tower m) ^ d := Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c hpow)
        (Nat.mul_lt_mul_of_pos_right hc_lt hpos)
    have hcomb : 2 ^ tower m * (2 ^ tower m) ^ d = 2 ^ ((d + 1) * tower m) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_one_mul, Nat.add_comm, Nat.mul_comm (tower m) d]
    rw [hcomb] at hmul
    have hexp : (d + 1) * tower m < 2 ^ tower m := by
      have hle : (d + 1) * tower m ≤ (tower m + 1) * tower m :=
        Nat.mul_le_mul_right (tower m) (Nat.add_le_add_right hd 1)
      exact Nat.lt_of_le_of_lt hle (mul_succ_lt_pow2 (by omega))
    exact Nat.lt_trans hmul (Nat.pow_lt_pow_right (by decide : 1 < 2) hexp)

/-- **Tower-1000 Polynomial & Doubly-Exponential Absorption (`tower_1000_absorption_lt_A7198`)**
    (`0` published axioms — strictly `[propext, Quot.sound]`!):
    For any witness `u < tower 1000` and ANY polynomial degree/coefficient `c, d ≤ tower 999`:
    - `c * (u + 1) ^ d < tower 1001`
    - `2 ^ u < tower 1001`
    - `2 ^ (2 ^ u) < tower 1002`
    - `tower 1002 < tower 1006`
    - `tower 1006 < ackA 7198 158386`. -/
theorem tower_1000_absorption_lt_A7198 {u c d : Nat}
    (hu : u < tower 1000) (hc : c ≤ tower 999) (hd : d ≤ tower 999) :
    c * (u + 1) ^ d < tower 1001 ∧
    2 ^ u < tower 1001 ∧
    2 ^ (2 ^ u) < tower 1002 ∧
    tower 1002 < tower 1006 ∧
    tower 1006 < ackA 7198 158386 := by
  have hpoly : c * (u + 1) ^ d < tower 1001 :=
    poly_lt_tower_succ_of_lt (by decide : 4 ≤ 1000) hc hd hu
  have hexp1 : 2 ^ u < tower 1001 := by
    rw [show (1001 : Nat) = 1000 + 1 from rfl, tower_succ]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hu
  have hexp2 : 2 ^ (2 ^ u) < tower 1002 := by
    rw [show (1002 : Nat) = 1001 + 1 from rfl, tower_succ]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hexp1
  have h1002_1006 : tower 1002 < tower 1006 :=
    CalculusConversion.tower_strictMono (by decide : 1002 < 1006)
  have h1006_A := protocol_c_budget_lt_A7198.2.2
  exact ⟨hpoly, hexp1, hexp2, h1002_1006, h1006_A⟩

/-- **Tower-1006 Doubly-Exponential Absorption (`tower_1006_absorption_lt_A7198`)**
    (`0` published axioms!):
    Even for `u < tower 1006`, `2 ^ u < tower 1007`, `2 ^ (2 ^ u) < tower 1008`,
    and `tower 1008 < ackA 7198 158386`. -/
theorem tower_1006_absorption_lt_A7198 {u : Nat} (hu : u < tower 1006) :
    2 ^ u < tower 1007 ∧
    2 ^ (2 ^ u) < tower 1008 ∧
    tower 1008 < ackA 7198 158386 := by
  have h1 : 2 ^ u < tower 1007 := by
    rw [show (1007 : Nat) = 1006 + 1 from rfl, tower_succ]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hu
  have h2 : 2 ^ (2 ^ u) < tower 1008 := by
    rw [show (1008 : Nat) = 1007 + 1 from rfl, tower_succ]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) h1
  have h3 : tower 1008 < ackA 7198 158386 := by
    rw [← ackA_three 1008]
    have ha : ackA 3 1008 < ackA 4 1008 := ackA_three_lt_four (by decide : 3 ≤ 1008)
    have hb : ackA 4 1008 ≤ ackA 4 158386 := ackA_mono_right 4 (by decide : 1008 ≤ 158386)
    have hc : ackA 4 158386 ≤ ackA 7198 158386 :=
      ackA_mono_left (by decide : 4 ≤ 7198) (by decide : 1 ≤ 158386)
    exact Nat.lt_of_lt_of_le ha (Nat.le_trans hb hc)
  exact ⟨h1, h2, h3⟩

/-! ## Section 3: Final `TREE(3)` Corollaries (`n(3)` + Kruskal 1960 ONLY) -/

/-- **General Monotonicity Corollary (`decoded_graph_all_metrics_lt_TREE3_of_lt_TREE3`)**:
    Given ANY witness `u < TREE3` and ANY `A1DecodedAdmissible u g`, ALL FIVE decoded graph
    metrics are strictly `< TREE3` (uses ZERO published axioms beyond `u < TREE3` itself!). -/
theorem decoded_graph_all_metrics_lt_TREE3_of_lt_TREE3 {u : Nat} {g : DecodedGraphMetrics}
    (hu : u < TREE3) (hg : A1DecodedAdmissible u g) :
    g.numVertices < TREE3 ∧
    g.numEdges < TREE3 ∧
    g.maxVertexDeg < TREE3 ∧
    g.maxCoordAlgDeg < TREE3 ∧
    g.maxCoordHeight < TREE3 := by
  have ⟨hV, hE, hDeg, hAlg, hHt⟩ := decoded_all_metrics_lt_u hg
  exact ⟨Nat.lt_trans hV hu, Nat.lt_trans hE hu, Nat.lt_trans hDeg hu,
         Nat.lt_trans hAlg hu, Nat.lt_trans hHt hu⟩

/-- **Ackermann-Level Corollary (`decoded_graph_all_metrics_lt_TREE3_of_lt_A7198`)**:
    For ANY `u < ackA 7198 158386` and ANY `A1DecodedAdmissible u g`, ALL FIVE decoded graph
    metrics are strictly `< TREE3` (strictly `⊆ {propext, Classical.choice, Quot.sound,
    kruskal_tree_theorem_1960, friedman_2001_n3_lower_bound}` — ZERO `n(4)`, ZERO FOM!). -/
theorem decoded_graph_all_metrics_lt_TREE3_of_lt_A7198 {u : Nat} {g : DecodedGraphMetrics}
    (hu : u < ackA 7198 158386) (hg : A1DecodedAdmissible u g) :
    g.numVertices < TREE3 ∧
    g.numEdges < TREE3 ∧
    g.maxVertexDeg < TREE3 ∧
    g.maxCoordAlgDeg < TREE3 ∧
    g.maxCoordHeight < TREE3 :=
  decoded_graph_all_metrics_lt_TREE3_of_lt_TREE3
    (Nat.lt_trans hu protocol_c_full_chain_lt_TREE3.2.2.2.1) hg

/-- **Master `PC-GRAPH-BOUND` Corollary (`decoded_graph_all_metrics_lt_TREE3`)**:
    For ANY decoded `A1Decoder` witness with `u < tower 1000`, ALL FIVE graph parameters
    (`|V(G')|`, `|E(G')|`, `maxDeg(G')`, `maxCoordAlgDeg`, `maxHeight(G')`) AND even the
    doubly-exponential envelope `2 ^ (2 ^ u)` are strictly `< TREE3`!
    Strictly `⊆ {propext, Classical.choice, Quot.sound, kruskal_tree_theorem_1960,
    friedman_2001_n3_lower_bound}` — ZERO `n(4)`, ZERO FOM #271–#273! -/
theorem decoded_graph_all_metrics_lt_TREE3 {u : Nat} {g : DecodedGraphMetrics}
    (hu : u < tower 1000) (hg : A1DecodedAdmissible u g) :
    g.numVertices < TREE3 ∧
    g.numEdges < TREE3 ∧
    g.maxVertexDeg < TREE3 ∧
    g.maxCoordAlgDeg < TREE3 ∧
    g.maxCoordHeight < TREE3 ∧
    2 ^ (2 ^ u) < TREE3 := by
  have hchain := protocol_c_full_chain_lt_TREE3
  have habs := tower_1000_absorption_lt_A7198 hu (Nat.le_refl _) (Nat.le_refl _)
  have hu_lt_A : u < ackA 7198 158386 :=
    Nat.lt_trans hu (Nat.lt_trans hchain.2.1 hchain.2.2.1)
  have hmetrics := decoded_graph_all_metrics_lt_TREE3_of_lt_A7198 hu_lt_A hg
  have h22 : 2 ^ (2 ^ u) < TREE3 :=
    Nat.lt_trans habs.2.2.1 (Nat.lt_trans habs.2.2.2.1 (Nat.lt_trans habs.2.2.2.2 hchain.2.2.2.1))
  exact ⟨hmetrics.1, hmetrics.2.1, hmetrics.2.2.1, hmetrics.2.2.2.1, hmetrics.2.2.2.2, h22⟩

end ProtocolC.WitnessToGraphSizeBounds
