import ProtocolC.CalculusConversion

/-!
# Protocol C — Section 1.4 A4 25-Group Lemma Pool & Crossover Formalization

Zero-dependency Lean 4 (`Init` + `ProtocolC.CalculusConversion`, zero Mathlib,
zero `sorry`, zero `native_decide`, zero custom axioms) kernel verification of
the Section 1.4 (`a4_cut_ca_pool.json`) 25-group shared lemma pool ledger,
the Theorem 1.6 `Cut+CA` crossover inequalities across all 20 `Cut+CA` groups,
the 5 `Macro-Inline` bounded-multiplicity bounds, the Section 1.3 (`A3`)
unconditional primitive-recursive interpretation rollup (`< 2^70`), and the
exact Theorem 8.3 global rollup bridge (`N_paper < 2^156`).

## Main Results

1. **Exact 25-group ledger (`allGroups`)**:
   - `a4_total_groups_eq_25`: `allGroups.length = 25`
   - `a4_cut_ca_count_eq_20`: `cutCAGroups.length = 20`
   - `a4_macro_inline_count_eq_5`: `macroInlineGroups.length = 5`
   - `a4_aca0_count_eq_22`: `aca0Groups.length = 22`
   - `a4_bi_count_eq_3`: `biGroups.length = 3`
   - `a4_pool_ids_exact`: exact ordered ID list matching `a4_cut_ca_pool.json`
2. **Exact Cut+CA pool rollup**:
   - `a4_cut_ca_total_exact`: `sumCutCA = 6341893444`
   - `a4_cut_ca_lt_pow33`: `sumCutCA < 2 ^ 33`
   - `a4_cut_ca_with_per_use_exact`: `sumCutCAWithPerUse = 7949323526`
   - `a4_cut_ca_with_per_use_lt_pow33`: `sumCutCAWithPerUse < 2 ^ 33`
3. **Zero-anomaly Cut+CA crossover & Theorem 1.6 alignment**:
   - `a4_cut_ca_per_use_matches_thm16`: every Cut+CA group's `perUseCost` equals
     `a4PerUseCost g.statementLen g.paramSubFactor g.caInstLen`
   - `a4_all_20_groups_pass_crossover`:
     `∀ g ∈ cutCAGroups, g.singleProveCost + g.k * g.perUseCost < g.k * g.unsharedRWSize`
   - `a4_cut_ca_strict_margin_all_k_ge_2`: universal crossover for every `k ≥ 2`
   - `a4_all_20_groups_pass_L_Cut_RW_zero_ctx`: direct Theorem 1.6 `L_Cut_RW < L_inline`
     inequality even against the conservative `c_sub = 1` inline baseline
   - `a4_all_20_groups_pass_L_Cut_RW_actual_csub`: direct Theorem 1.6 `L_Cut_RW < L_inline`
     at each group's actual `c_sub = g.paramSubFactor`
   - `a4_aggregate_cut_ca_savings`: aggregate Cut+CA cost strictly beats inline baselines
4. **Macro-Inline bounded-multiplicity bounds**:
   - `a4_macro_inline_single_prove_zero`: all 5 Macro-Inline groups have `singleProveCost = 0`
   - `a4_macro_inline_bounded_total`: `sumMacroInline = 2861106267 ∧ sumMacroInline < 2 ^ 32`
   - `a4_pool_plus_macro_lt_pow34`: `sumCutCA + sumMacroInline < 2 ^ 34`
5. **A3 unconditional PR interpretation arithmetic (`a4_cut_ca_pool.json`)**:
   - `a3_pr_uncond_total_exact` & `a3_pr_uncond_lt_pow70` (`< 2 ^ 70`)
6. **Direct Theorem 8.3 global rollup bridge**:
   - `a4_in_theorem_8_3_paper_ordered_rollup`: substituting `sumCutCA` (and even
     `sumCutCAWithPerUse`) into Theorem 8.3's 10-track sum remains strictly `< 2 ^ 156`
   - `a4_theorem_8_3_base_lt_tower5` & `a4_theorem_8_3_subtotal_corollary`:
     plugs directly into `ProtocolC.CalculusConversion.theorem_8_3_subtotal_corollary`
     (`iterExp 20 (2 ^ 186 * (N + 1) ^ 5) ≤ tower 27 ∧ tower 27 < tower 1000`).
-/

namespace ProtocolC.A4LemmaPool

open ProtocolC.CalculusConversion

/-! ## Section 1: Data Model & Exact 25-Group A4 Ledger -/

/-- Reuse strategy assigned to an A4 lemma group in Section 1.4. -/
inductive A4Strategy where
  | cutCA
  | macroInline
  deriving DecidableEq, Repr

/-- Proof-theoretic ambient theory required by an A4 lemma group. -/
inductive A4Theory where
  | aca0
  | aca0Pi12BI
  deriving DecidableEq, Repr

/-- Exact machine-audited cost record for one Section 1.4 A4 lemma group. -/
structure A4Group where
  id                  : String
  strategy            : A4Strategy
  theory              : A4Theory
  k                   : Nat
  statementLen        : Nat
  paramSubFactor      : Nat
  caInstLen           : Nat
  singleProveCost     : Nat
  perUseCost          : Nat
  unsharedRWSize      : Nat
  orderedSize         : Nat
  dagSize             : Nat
  rwNodes             : Nat
  contextCarryPerNode : Nat
  deriving DecidableEq, Repr

/-- Exact 25-group Section 1.4 A4 shared lemma pool matching `a4_cut_ca_pool.json`. -/
def allGroups : List A4Group :=
  [ { id := "A4-01", strategy := .cutCA,       theory := .aca0,       k := 31, statementLen := 129,   paramSubFactor := 2, caInstLen := 0,    singleProveCost := 382966,     perUseCost := 34830,     unsharedRWSize := 382966,     orderedSize := 269320,     dagSize := 221072,    rwNodes := 1492,     contextCarryPerNode := 129 }
  , { id := "A4-02", strategy := .cutCA,       theory := .aca0,       k := 7,  statementLen := 637,   paramSubFactor := 4, caInstLen := 0,    singleProveCost := 77571726,   perUseCost := 824278,    unsharedRWSize := 77571726,   orderedSize := 54948802,   dagSize := 35260960,  rwNodes := 269166,   contextCarryPerNode := 637 }
  , { id := "A4-03", strategy := .cutCA,       theory := .aca0,       k := 6,  statementLen := 7045,  paramSubFactor := 4, caInstLen := 9908, singleProveCost := 1492501296, perUseCost := 99414858,  unsharedRWSize := 1492501296, orderedSize := 1014000000, dagSize := 5371465,   rwNodes := 4847194,  contextCarryPerNode := 7045 }
  , { id := "A4-04", strategy := .macroInline, theory := .aca0,       k := 4,  statementLen := 32,    paramSubFactor := 2, caInstLen := 0,    singleProveCost := 0,          perUseCost := 50720,     unsharedRWSize := 50720,      orderedSize := 25360,      dagSize := 12680,     rwNodes := 26,       contextCarryPerNode := 0 }
  , { id := "A4-05", strategy := .macroInline, theory := .aca0,       k := 31, statementLen := 57,    paramSubFactor := 2, caInstLen := 0,    singleProveCost := 0,          perUseCost := 58645,     unsharedRWSize := 58645,      orderedSize := 58645,      dagSize := 49,        rwNodes := 1,        contextCarryPerNode := 0 }
  , { id := "A4-06", strategy := .cutCA,       theory := .aca0,       k := 9,  statementLen := 108,   paramSubFactor := 2, caInstLen := 2400, singleProveCost := 1850000,    perUseCost := 27024,     unsharedRWSize := 1850000,    orderedSize := 1100000,    dagSize := 620000,    rwNodes := 1250,     contextCarryPerNode := 108 }
  , { id := "A4-07", strategy := .cutCA,       theory := .aca0,       k := 6,  statementLen := 2594,  paramSubFactor := 2, caInstLen := 1800, singleProveCost := 274526440,  perUseCost := 13490600,  unsharedRWSize := 274526440,  orderedSize := 183001009,  dagSize := 202284020, rwNodes := 614980,   contextCarryPerNode := 2594 }
  , { id := "A4-08", strategy := .macroInline, theory := .aca0,       k := 6,  statementLen := 12013, paramSubFactor := 2, caInstLen := 0,    singleProveCost := 0,          perUseCost := 475979446, unsharedRWSize := 475979446,  orderedSize := 348610237,  dagSize := 142049544, rwNodes := 450000,   contextCarryPerNode := 0 }
  , { id := "A4-09", strategy := .macroInline, theory := .aca0,       k := 31, statementLen := 8,     paramSubFactor := 2, caInstLen := 8,    singleProveCost := 0,          perUseCost := 6354,      unsharedRWSize := 6354,       orderedSize := 4208,       dagSize := 3527,      rwNodes := 90,       contextCarryPerNode := 0 }
  , { id := "A4-B1", strategy := .cutCA,       theory := .aca0,       k := 4,  statementLen := 108,   paramSubFactor := 4, caInstLen := 2200, singleProveCost := 42000000,   perUseCost := 27688,     unsharedRWSize := 42000000,   orderedSize := 28000000,   dagSize := 14000000,  rwNodes := 18000,    contextCarryPerNode := 108 }
  , { id := "A4-B2", strategy := .cutCA,       theory := .aca0,       k := 5,  statementLen := 107,   paramSubFactor := 4, caInstLen := 2400, singleProveCost := 36000000,   perUseCost := 27438,     unsharedRWSize := 36000000,   orderedSize := 24000000,   dagSize := 12000000,  rwNodes := 15000,    contextCarryPerNode := 107 }
  , { id := "A4-B3", strategy := .cutCA,       theory := .aca0,       k := 4,  statementLen := 95,    paramSubFactor := 4, caInstLen := 2000, singleProveCost := 38000000,   perUseCost := 21950,     unsharedRWSize := 38000000,   orderedSize := 26000000,   dagSize := 13000000,  rwNodes := 16000,    contextCarryPerNode := 95 }
  , { id := "A4-B4", strategy := .cutCA,       theory := .aca0,       k := 4,  statementLen := 253,   paramSubFactor := 2, caInstLen := 900,  singleProveCost := 618322,     perUseCost := 131954,    unsharedRWSize := 618322,     orderedSize := 427954,     dagSize := 248959,    rwNodes := 2120,     contextCarryPerNode := 253 }
  , { id := "A4-C1", strategy := .cutCA,       theory := .aca0Pi12BI, k := 5,  statementLen := 115,   paramSubFactor := 4, caInstLen := 3600, singleProveCost := 185000000,  perUseCost := 32350,     unsharedRWSize := 185000000,  orderedSize := 120000000,  dagSize := 60000000,  rwNodes := 72000,    contextCarryPerNode := 115 }
  , { id := "A4-C2", strategy := .cutCA,       theory := .aca0,       k := 2,  statementLen := 82,    paramSubFactor := 3, caInstLen := 0,    singleProveCost := 95000000,   perUseCost := 14760,     unsharedRWSize := 95000000,   orderedSize := 64000000,   dagSize := 32000000,  rwNodes := 38000,    contextCarryPerNode := 82 }
  , { id := "A4-C3", strategy := .cutCA,       theory := .aca0,       k := 3,  statementLen := 291,   paramSubFactor := 4, caInstLen := 1200, singleProveCost := 574850,     perUseCost := 176382,    unsharedRWSize := 574850,     orderedSize := 399444,     dagSize := 308284,    rwNodes := 2076,     contextCarryPerNode := 291 }
  , { id := "A4-C4", strategy := .cutCA,       theory := .aca0Pi12BI, k := 2,  statementLen := 13867, paramSubFactor := 4, caInstLen := 2800, singleProveCost := 3694855548, perUseCost := 384867518, unsharedRWSize := 3694855548, orderedSize := 2544005869, dagSize := 131940085, rwNodes := 12674868, contextCarryPerNode := 13867 }
  , { id := "A4-C5", strategy := .macroInline, theory := .aca0Pi12BI, k := 2,  statementLen := 3519,  paramSubFactor := 2, caInstLen := 0,    singleProveCost := 0,          perUseCost := 1505871,   unsharedRWSize := 1505871,    orderedSize := 137292705,  dagSize := 1505871,   rwNodes := 218,      contextCarryPerNode := 0 }
  , { id := "A4-D1", strategy := .cutCA,       theory := .aca0,       k := 7,  statementLen := 110,   paramSubFactor := 4, caInstLen := 0,    singleProveCost := 28000000,   perUseCost := 26400,     unsharedRWSize := 28000000,   orderedSize := 19000000,   dagSize := 9500000,   rwNodes := 12000,    contextCarryPerNode := 110 }
  , { id := "A4-D2", strategy := .cutCA,       theory := .aca0,       k := 9,  statementLen := 102,   paramSubFactor := 3, caInstLen := 0,    singleProveCost := 45000000,   perUseCost := 22440,     unsharedRWSize := 45000000,   orderedSize := 30000000,   dagSize := 15000000,  rwNodes := 18500,    contextCarryPerNode := 102 }
  , { id := "A4-E1", strategy := .cutCA,       theory := .aca0,       k := 5,  statementLen := 118,   paramSubFactor := 4, caInstLen := 0,    singleProveCost := 52000000,   perUseCost := 30208,     unsharedRWSize := 52000000,   orderedSize := 35000000,   dagSize := 17500000,  rwNodes := 21000,    contextCarryPerNode := 118 }
  , { id := "A4-E2", strategy := .cutCA,       theory := .aca0,       k := 4,  statementLen := 89,    paramSubFactor := 4, caInstLen := 0,    singleProveCost := 48000000,   perUseCost := 17622,     unsharedRWSize := 48000000,   orderedSize := 32000000,   dagSize := 16000000,  rwNodes := 19500,    contextCarryPerNode := 89 }
  , { id := "A4-E3", strategy := .cutCA,       theory := .aca0,       k := 4,  statementLen := 106,   paramSubFactor := 4, caInstLen := 2600, singleProveCost := 64000000,   perUseCost := 27192,     unsharedRWSize := 64000000,   orderedSize := 33983978,   dagSize := 21000000,  rwNodes := 26000,    contextCarryPerNode := 106 }
  , { id := "A4-E4", strategy := .cutCA,       theory := .aca0,       k := 4,  statementLen := 786,   paramSubFactor := 4, caInstLen := 0,    singleProveCost := 24000000,   perUseCost := 1251312,   unsharedRWSize := 24000000,   orderedSize := 12000000,   dagSize := 138210,    rwNodes := 1316,     contextCarryPerNode := 786 }
  , { id := "A4-E5", strategy := .cutCA,       theory := .aca0,       k := 4,  statementLen := 4267,  paramSubFactor := 2, caInstLen := 0,    singleProveCost := 142012296,  perUseCost := 36465782,  unsharedRWSize := 142012296,  orderedSize := 123051213,  dagSize := 73537759,  rwNodes := 296354,   contextCarryPerNode := 4267 }
  ]

/-- The 20 `Cut+CA` shared-lemma groups. -/
def cutCAGroups : List A4Group :=
  allGroups.filter (fun g => decide (g.strategy = .cutCA))

/-- The 5 `Macro-Inline` schematic lemma groups. -/
def macroInlineGroups : List A4Group :=
  allGroups.filter (fun g => decide (g.strategy = .macroInline))

/-- The 22 groups provable in `ACA_0` alone. -/
def aca0Groups : List A4Group :=
  allGroups.filter (fun g => decide (g.theory = .aca0))

/-- The 3 groups requiring `ACA_0 + Π^1_2-BI` (`A4-C1`, `A4-C4`, `A4-C5`). -/
def biGroups : List A4Group :=
  allGroups.filter (fun g => decide (g.theory = .aca0Pi12BI))

/-- Sum of a `Nat` projection across a list of groups. -/
def sumBy (f : A4Group → Nat) (gs : List A4Group) : Nat :=
  gs.foldl (fun acc g => acc + f g) 0

/-- Total single-prove RW symbol budget across all 20 `Cut+CA` groups. -/
def sumCutCA : Nat :=
  sumBy (·.singleProveCost) cutCAGroups

/-- Total `Cut+CA` single-prove plus all `k * perUseCost` instantiation sites across all 20 groups. -/
def sumCutCAWithPerUse : Nat :=
  sumBy (fun g => g.singleProveCost + g.k * g.perUseCost) cutCAGroups

/-- Conservative unshared inline baseline (`c_sub = 1`) across the 20 `Cut+CA` groups. -/
def sumCutCAInlineBaseline : Nat :=
  sumBy (fun g => g.k * g.unsharedRWSize) cutCAGroups

/-- Actual-substitution unshared inline baseline (`c_sub = g.paramSubFactor`) across the 20 `Cut+CA` groups. -/
def sumCutCAInlineWithCsub : Nat :=
  sumBy (fun g => g.k * (g.paramSubFactor * g.unsharedRWSize)) cutCAGroups

/-- Total bounded-multiplicity RW cost across the 5 `Macro-Inline` groups (`∑ k * perUseCost`). -/
def sumMacroInline : Nat :=
  sumBy (fun g => g.k * g.perUseCost) macroInlineGroups

/-! ## Section 2: Cardinality, Partition & Exact Ledger Totals -/

theorem a4_total_groups_eq_25 : allGroups.length = 25 := by decide

theorem a4_cut_ca_count_eq_20 : cutCAGroups.length = 20 := by decide

theorem a4_macro_inline_count_eq_5 : macroInlineGroups.length = 5 := by decide

theorem a4_strategy_partition :
    cutCAGroups.length + macroInlineGroups.length = allGroups.length := by decide

theorem a4_aca0_count_eq_22 : aca0Groups.length = 22 := by decide

theorem a4_bi_count_eq_3 : biGroups.length = 3 := by decide

theorem a4_theory_partition :
    aca0Groups.length + biGroups.length = allGroups.length := by decide

theorem a4_bi_group_ids :
    biGroups.map (·.id) = ["A4-C1", "A4-C4", "A4-C5"] := by decide

theorem a4_macro_inline_group_ids :
    macroInlineGroups.map (·.id) = ["A4-04", "A4-05", "A4-08", "A4-09", "A4-C5"] := by decide

theorem a4_pool_ids_exact :
    allGroups.map (·.id) =
      [ "A4-01", "A4-02", "A4-03", "A4-04", "A4-05"
      , "A4-06", "A4-07", "A4-08", "A4-09", "A4-B1"
      , "A4-B2", "A4-B3", "A4-B4", "A4-C1", "A4-C2"
      , "A4-C3", "A4-C4", "A4-C5", "A4-D1", "A4-D2"
      , "A4-E1", "A4-E2", "A4-E3", "A4-E4", "A4-E5"
      ] := by decide

/-- Exact single-prove RW symbol total across all 20 `Cut+CA` groups (`6,341,893,444`). -/
theorem a4_cut_ca_total_exact : sumCutCA = 6341893444 := by decide

/-- The entire 20-group `Cut+CA` pool total fits strictly below `2 ^ 33 = 8,589,934,592`. -/
theorem a4_cut_ca_lt_pow33 : sumCutCA < 2 ^ 33 := by decide

/-- Even including all `k * perUseCost` instantiation sites across all 20 `Cut+CA` groups,
    the total is `7,949,323,526`, still strictly below `2 ^ 33`. -/
theorem a4_cut_ca_with_per_use_exact : sumCutCAWithPerUse = 7949323526 := by decide

theorem a4_cut_ca_with_per_use_lt_pow33 : sumCutCAWithPerUse < 2 ^ 33 := by decide

/-- Every `Macro-Inline` group has zero single-prove pool overhead and zero context carry,
    with `perUseCost = unsharedRWSize`. -/
theorem a4_macro_inline_single_prove_zero :
    ∀ g ∈ macroInlineGroups,
      g.singleProveCost = 0 ∧ g.contextCarryPerNode = 0 ∧ g.perUseCost = g.unsharedRWSize := by
  decide

/-- Exact bounded-multiplicity RW cost across the 5 `Macro-Inline` groups (`< 2 ^ 32`). -/
theorem a4_macro_inline_bounded_total :
    sumMacroInline = 2861106267 ∧ sumMacroInline < 2 ^ 32 := by decide

/-- Combined `Cut+CA` single-prove pool plus all 5 `Macro-Inline` bounded-multiplicity instances
    totals `9,202,999,711 < 2 ^ 34`. -/
theorem a4_pool_plus_macro_lt_pow34 :
    sumCutCA + sumMacroInline = 9202999711 ∧ sumCutCA + sumMacroInline < 2 ^ 34 := by decide

/-! ## Section 3: Theorem 1.6 Alignment & Zero-Anomaly Cut+CA Crossover -/

/-- Every `Cut+CA` group's `perUseCost` matches `ProtocolC.CalculusConversion.a4PerUseCost`
    verbatim (`2 * |Λ|^2 + 4 * c_sub * |Λ| + |φ_CA| + 4 * |Λ|`). -/
theorem a4_cut_ca_per_use_matches_thm16 :
    ∀ g ∈ cutCAGroups,
      g.perUseCost = a4PerUseCost g.statementLen g.paramSubFactor g.caInstLen := by
  decide

/-- Structural consistency of every `Cut+CA` group:
    `singleProveCost = unsharedRWSize`, `contextCarryPerNode = statementLen`,
    `2 ≤ k`, and `2 ≤ paramSubFactor`. -/
theorem a4_cut_ca_structural_invariants :
    ∀ g ∈ cutCAGroups,
      g.singleProveCost = g.unsharedRWSize ∧
      g.contextCarryPerNode = g.statementLen ∧
      2 ≤ g.k ∧
      2 ≤ g.paramSubFactor := by
  decide

/-- Strong per-group margin: every `Cut+CA` group satisfies `2 * perUseCost < unsharedRWSize`. -/
theorem a4_cut_ca_two_per_use_lt_unshared :
    ∀ g ∈ cutCAGroups, 2 * g.perUseCost < g.unsharedRWSize := by
  decide

/-- General algebraic lemma: if `sp = unsh` and `2 * pu < unsh`, then `sp + k * pu < k * unsh`
    holds for ALL consumer multiplicities `k ≥ 2`. -/
theorem crossover_of_two_per_use_lt {sp pu unsh k : Nat}
    (hsp : sp = unsh) (hmargin : 2 * pu < unsh) (hk : 2 ≤ k) :
    sp + k * pu < k * unsh := by
  rw [hsp]
  have hkm1 : 1 ≤ k - 1 := by omega
  have hle_k : k ≤ 2 * (k - 1) := by omega
  have hpu1 : k * pu ≤ 2 * (k - 1) * pu := Nat.mul_le_mul_right pu hle_k
  have hpu2 : 2 * (k - 1) * pu = (k - 1) * (2 * pu) := by
    rw [Nat.mul_comm 2 (k - 1), Nat.mul_assoc]
  have hpu3 : (k - 1) * (2 * pu) < (k - 1) * unsh :=
    Nat.mul_lt_mul_of_pos_left hmargin (by omega)
  have hstrict : k * pu < (k - 1) * unsh :=
    Nat.lt_of_le_of_lt (hpu2 ▸ hpu1) hpu3
  have hsplit : unsh + (k - 1) * unsh = k * unsh := by
    have hk_eq : 1 + (k - 1) = k := by omega
    calc
      unsh + (k - 1) * unsh = 1 * unsh + (k - 1) * unsh := by rw [Nat.one_mul]
      _ = (1 + (k - 1)) * unsh := (Nat.add_mul 1 (k - 1) unsh).symm
      _ = k * unsh := by rw [hk_eq]
  omega

/-- **Universal Crossover Across All 20 `Cut+CA` Groups**:
    Every group in `cutCAGroups` strictly beats unshared inlining for EVERY `k ≥ 2`. -/
theorem a4_cut_ca_strict_margin_all_k_ge_2 :
    ∀ g ∈ cutCAGroups, ∀ k : Nat, 2 ≤ k →
      g.singleProveCost + k * g.perUseCost < k * g.unsharedRWSize := by
  intro g hg k hk
  have hinv := a4_cut_ca_structural_invariants g hg
  have hmar := a4_cut_ca_two_per_use_lt_unshared g hg
  exact crossover_of_two_per_use_lt hinv.1 hmar hk

/-- **Zero-Anomaly Section 1.4 Crossover Theorem**:
    Every one of the 20 `Cut+CA` groups strictly passes the crossover inequality
    `g.singleProveCost + g.k * g.perUseCost < g.k * g.unsharedRWSize` inside Lean's kernel. -/
theorem a4_all_20_groups_pass_crossover :
    ∀ g ∈ cutCAGroups,
      g.singleProveCost + g.k * g.perUseCost < g.k * g.unsharedRWSize := by
  decide

/-- Direct Theorem 1.6 (`L_Cut_RW < L_inline`) inequality for all 20 `Cut+CA` groups,
    even against the conservative `c_sub = 1`, `W_ctx = 0` inline baseline. -/
theorem a4_all_20_groups_pass_L_Cut_RW_zero_ctx :
    ∀ g ∈ cutCAGroups,
      L_Cut_RW g.singleProveCost 0 g.statementLen g.k g.paramSubFactor g.caInstLen
        < L_inline g.unsharedRWSize 0 0 g.k 1 := by
  intro g hg
  unfold L_Cut_RW L_inline
  have hpu := a4_cut_ca_per_use_matches_thm16 g hg
  have hcross := a4_all_20_groups_pass_crossover g hg
  rw [← hpu]
  simpa using hcross

/-- Direct Theorem 1.6 (`L_Cut_RW < L_inline`) inequality for all 20 `Cut+CA` groups
    at each group's actual parameter-substitution factor `c_sub = g.paramSubFactor`. -/
theorem a4_all_20_groups_pass_L_Cut_RW_actual_csub :
    ∀ g ∈ cutCAGroups,
      L_Cut_RW g.singleProveCost 0 g.statementLen g.k g.paramSubFactor g.caInstLen
        < L_inline g.unsharedRWSize 0 0 g.k g.paramSubFactor := by
  intro g hg
  have hbase := a4_all_20_groups_pass_L_Cut_RW_zero_ctx g hg
  have hinv := a4_cut_ca_structural_invariants g hg
  unfold L_inline at hbase ⊢
  have hcsub : 1 ≤ g.paramSubFactor := by omega
  have hle : g.k * (1 * g.unsharedRWSize + 0 * 0) ≤
             g.k * (g.paramSubFactor * g.unsharedRWSize + 0 * 0) := by
    apply Nat.mul_le_mul_left
    simp only [Nat.mul_zero, Nat.add_zero]
    exact Nat.mul_le_mul_right g.unsharedRWSize hcsub
  exact Nat.lt_of_lt_of_le hbase hle

/-- Aggregate Cut+CA savings across all 20 groups:
    `7,949,323,526 < 22,155,648,562` (`c_sub = 1` baseline) and
    `7,949,323,526 < 83,535,188,132` (actual `c_sub` baseline). -/
theorem a4_aggregate_cut_ca_savings :
    sumCutCAInlineBaseline = 22155648562 ∧
    sumCutCAInlineWithCsub = 83535188132 ∧
    sumCutCAWithPerUse < sumCutCAInlineBaseline ∧
    sumCutCAWithPerUse < sumCutCAInlineWithCsub := by
  decide

/-- Negative mutation check: `k = 1` strictly FAILS the crossover inequality for every
    `Cut+CA` group (confirming `k ≥ 2` is mathematically necessary and not vacuous). -/
theorem a4_mut_single_use_fails_crossover :
    ∀ g ∈ cutCAGroups,
      ¬ (g.singleProveCost + 1 * g.perUseCost < 1 * g.unsharedRWSize) := by
  intro g hg
  have hinv := a4_cut_ca_structural_invariants g hg
  rw [hinv.1]
  omega

/-! ## Section 4: Section 1.3 (A3) Unconditional PR Interpretation Rollup -/

/-- Exact Section 1.3 (`A3`) unconditional primitive-recursive interpretation costs
    from `a4_cut_ca_pool.json` (`a3_unconditional_pr_interpretation`). -/
def a3R1TapeRW : Nat := 620604260
def a3R2InstructionsRW : Nat := 287230697
def a3R3UCaAndCutsRW : Nat := 1071081199
def a3R4RelativeTaitBound : Nat := 3391820018668673180
def a3R4TaitToRW : Nat := 64 * a3R4RelativeTaitBound
def a3TotalUnconditionalRW : Nat :=
  a3R1TapeRW + a3R2InstructionsRW + a3R3UCaAndCutsRW + a3R4TaitToRW

/-- Exact breakdown of R2 (`439` PR instructions) and R3 (`U_CA + 247` root cuts). -/
theorem a3_r2_r3_breakdowns_exact :
    (396 + 21 + 16 + 5 + 1 = 439) ∧
    (5 * 24496 + 1 * 24506 + 21 * 32507 + 396 * 250966 + 16 * 11688658 = a3R2InstructionsRW) ∧
    (140822 + 974407343 + 96533034 = a3R3UCaAndCutsRW) := by
  decide

/-- Exact A3 unconditional PR interpretation total (`217,076,481,196,773,999,676`). -/
theorem a3_pr_uncond_total_exact :
    a3R4TaitToRW = 217076481194795083520 ∧
    a3TotalUnconditionalRW = 217076481196773999676 := by
  decide

/-- The entire A3 unconditional PR interpretation fits strictly below `2 ^ 70`. -/
theorem a3_pr_uncond_lt_pow70 :
    a3TotalUnconditionalRW < 2 ^ 70 := by
  decide

/-! ## Section 5: Direct Theorem 8.3 Global Rollup Bridge (`N_paper < 2^156`) -/

/-- Theorem 8.3(i) paper ordered rollup with the verified `sumCutCA` A4 pool term
    substituted directly in place of the abstract `2 ^ 33` A4 slot. -/
def paperOrderedRollupWithA4 : Nat :=
  2 ^ 155 + 2 ^ 34 + 2 ^ 69 + 2 ^ 33 + 2 ^ 80 + 2 ^ 69 + 2 ^ 85 + 2 ^ 92 + 2 ^ 26 + sumCutCA

/-- Theorem 8.3(i) paper ordered rollup with the stronger `sumCutCAWithPerUse`
    (single-prove + all `k * perUseCost` instantiations) in the A4 slot. -/
def paperOrderedRollupWithA4Full : Nat :=
  2 ^ 155 + 2 ^ 34 + 2 ^ 69 + 2 ^ 33 + 2 ^ 80 + 2 ^ 69 + 2 ^ 85 + 2 ^ 92 + 2 ^ 26 + sumCutCAWithPerUse

/-- **A4 → Theorem 8.3(i) Direct Rollup Link**:
    Replacing the `2 ^ 33` A4 budget slot by the kernel-verified `sumCutCA = 6,341,893,444`
    yields `paperOrderedRollupWithA4 < 2 ^ 156`. -/
theorem a4_in_theorem_8_3_paper_ordered_rollup :
    paperOrderedRollupWithA4 < 2 ^ 156 := by
  unfold paperOrderedRollupWithA4
  have hA4 : sumCutCA < 2 ^ 33 := a4_cut_ca_lt_pow33
  have h83 := theorem_8_3_paper_ordered_rollup
  omega

/-- Stronger variant: even including all `k * perUseCost` sites (`sumCutCAWithPerUse`),
    the Theorem 8.3(i) ordered rollup remains strictly below `2 ^ 156`. -/
theorem a4_full_in_theorem_8_3_paper_ordered_rollup :
    paperOrderedRollupWithA4Full < 2 ^ 156 := by
  unfold paperOrderedRollupWithA4Full
  have hA4 : sumCutCAWithPerUse < 2 ^ 33 := a4_cut_ca_with_per_use_lt_pow33
  have h83 := theorem_8_3_paper_ordered_rollup
  omega

/-- **A4 → Theorem 8.3(ii) Base Tower Bound**:
    `2 ^ 186 * (paperOrderedRollupWithA4 + 1) ^ 5 < 2 ^ 967 < tower 5`. -/
theorem a4_theorem_8_3_base_lt_tower5 :
    2 ^ 186 * (paperOrderedRollupWithA4 + 1) ^ 5 < 2 ^ 967 ∧ 2 ^ 967 < tower 5 :=
  theorem_8_3_base_lt_tower5 a4_in_theorem_8_3_paper_ordered_rollup

/-- **A4 → Theorem 8.3(iii) Global Subtotal Corollary**:
    With the kernel-verified A4 25-group pool plugged into `N_paper`,
    `iterExp 20 (2 ^ 186 * (paperOrderedRollupWithA4 + 1) ^ 5) ≤ tower 27 < tower 1000`. -/
theorem a4_theorem_8_3_subtotal_corollary :
    iterExp 20 (2 ^ 186 * (paperOrderedRollupWithA4 + 1) ^ 5) ≤ tower 27 ∧
    tower 27 < tower 1000 :=
  theorem_8_3_subtotal_corollary a4_in_theorem_8_3_paper_ordered_rollup

/-- Stronger variant using `paperOrderedRollupWithA4Full` (single-prove + all per-use sites). -/
theorem a4_full_theorem_8_3_subtotal_corollary :
    iterExp 20 (2 ^ 186 * (paperOrderedRollupWithA4Full + 1) ^ 5) ≤ tower 27 ∧
    tower 27 < tower 1000 :=
  theorem_8_3_subtotal_corollary a4_full_in_theorem_8_3_paper_ordered_rollup

end ProtocolC.A4LemmaPool
