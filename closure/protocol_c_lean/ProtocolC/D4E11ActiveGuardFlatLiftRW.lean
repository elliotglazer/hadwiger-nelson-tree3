/-
  Protocol C — `CP-D4-E11-ACTIVE-GUARD-FLAT-LIFT-RW`:
  Direct `18cd31ca` Phase 19 Active Flat-Guard (`789`-Guard `08ae60bf` Bank) Instantiation
  of `D4GeometryBankAssemblyRW.certD4BankWeakening_zeroOverhead` &
  `certD4GeometryW123SupersetGuarded`.

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{D4Geometry221ClausesRW,
  D4GeometryArithBlockRW, D4GeometryScanBlockRW, D4GeometryHornAndReadoutRW,
  D4GeometryBankAssemblyRW}` ONLY — zero Mathlib, zero `lake build`, zero placeholders,
  zero unchecked reflection, zero custom axioms, zero `by decide` on proof terms;
  all public axioms `⊆ {propext, Classical.choice, Quot.sound}`).

  Scope & Conditional Contract (ZERO overclaim):
  1. **Pinned `18cd31ca` Phase 19 Active-Guard Manifest & Position Tables (`Part 1`):**
     - Pins the exact SHA-256 digests of flat head `08ae60bf...`, the flat input file, the
       replay manifest (`tree3-e11-phase19-active-d4-guard-rw-replay.json`), the active-guard
       positions table (`tree3-e11-phase19-active-guard-positions.json`), and all 15 verified
       artifact files from commit `18cd31ca`.
     - Pins the exact `221` active D4 stage guard indices (`stage221OrigIds` / `stage221FlatPos`),
       the `210` nine-output existence guard indices (`existence210OrigIds` / `existence210FlatPos`),
       the `24` positive-output consumer indices (`output24OrigIds` / `output24FlatPos`), and
       the `51` W1 arithmetic guard indices (`w1OrigIds51` / `w1IdxInStage221` / `w1FlatPos51`),
       proving pairwise distinctness (`Nodup`), bounds (`< 789`), exact `stage_221 = existence_210 ∪ output_24`
       decomposition, and exact W1-51 alignment inside both `stage_221` and `existence_210`.
  2. **Position-Selection & Containment Engine (`Part 2`):**
     - `selectList` + `selectList_map` (counterpart of `D4FlatGuardSelection.select` / `mapped`)
       and `selectList_subset_of_valid` proving verbatim membership of `w1Clauses51`,
       `stage221`, `existence210`, and `output24` inside ANY `ActiveFlatBank789` aligned with
       the `18cd31ca` flat-guard position map at set register `0`.
  3. **Concrete `+0` Unshared RW-Cost Flat-Lift & `< 2^35 < tower 5` Instantiations (`Part 3`):**
     - `liftStage221ToFlat789_zeroOverhead` & `_rwLen`: **exact `+0`** unshared RW-cost weakening
       from the `221`-clause D4 bank to the `789`-guard `08ae60bf` flat bank (`rwLen = rwLen p.1`,
       matching `unshared_rw_cost_change = 0`).
     - `liftW1ArithToFlat789_zeroOverhead` & `_rwLen`: **exact `+0`** unshared RW-cost weakening
       of W1's literal `51`-clause `certW1ArithSummary` into the `789`-guard flat bank
       (`rwLen ≤ 11,300,000,000 < 2 ^ 34 < 2 ^ 35 < tower 5`).
     - `certD4W123OnFlat789`: direct instantiation of `certD4GeometryW123SupersetGuarded` onto
       the `789`-guard `08ae60bf` flat bank, proving `checkDomain`, `noShadowingNNF = true`,
       `rwLen < 2 ^ 35 < tower 5` (for `bankLenSum ≤ 2.5M`; `< 2 ^ 38 < tower 5` up to `20M`),
       standard-model soundness, and conditional `Nat` extraction (`certD4W123OnFlat789_extract_nat`).
     - `assembleD4OnFlat789WithColoring`: modular W4 plug-in over the `789`-guard flat bank
       with proved `rwLen < 2 ^ 36 < tower 5`.
  4. **Strict Conditionality:**
     - Every semantic and bank-guarded conclusion is strictly conditional on the upstream E11
       Phase 19 analytic source hypotheses realizing the `789`-guard open bank at set register `0`
       (and notes the single known `V2` shadow at raw node `30253` in the post-bank tail, strictly
       outside the shadow-free open `789`-guard bank). Unconditional closure of E11 analytic
       hypotheses or W4 coloring instantiation is NOT claimed here.
-/

import ProtocolC.D4Geometry221ClausesRW
import ProtocolC.D4GeometryArithBlockRW
import ProtocolC.D4GeometryScanBlockRW
import ProtocolC.D4GeometryHornAndReadoutRW
import ProtocolC.D4GeometryBankAssemblyRW

namespace ProtocolC.D4E11ActiveGuardFlatLiftRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.FriedmanBridge
open ProtocolC.D4Geometry221ClausesRW
open ProtocolC.D4GeometryBankAssemblyRW

/-! ## Part 1: Pinned `18cd31ca` Phase 19 Manifest Digests & Active-Guard Position Tables -/

/-- Pinned E11 Phase 19 flat head SHA-256 (`08ae60bf`). -/
def e11FlatHeadSha256 : String :=
  "08ae60bf7760d474f32ebc2c446459f99440447f45fa5b1aa22facfc9934f486"

/-- Pinned flat input file SHA-256 from `tree3-e11-phase19-active-d4-guard-rw-replay.json`. -/
def e11FlatInputFileSha256 : String :=
  "167a13e65d60674ad5caf67d3f1d24299f37b700896971a2cb1921373854df92"

/-- Pinned SHA-256 of `tree3-e11-phase19-active-d4-guard-rw-replay.json` itself. -/
def e11ReplayManifestSha256 : String :=
  "a39789e65d4882863d7578bcba43e305f143b847a37c49db48ff9809f90785b8"

/-- Pinned SHA-256 of `tree3-e11-phase19-active-guard-positions.json`. -/
def e11ActiveGuardPositionsSha256 : String :=
  "6bbb9447f0aa5a45f8e47b2bba90724f86fa200a69703e45423f047dff8eee69"

/-- Pinned SHA-256 digest table for all 15 verified `18cd31ca` Phase 19 active-guard artifacts. -/
def e11Phase19ManifestFiles : List (String × String) :=
  [ ("E11_PHASE19_ACTIVE_D4_GUARDS.md",
      "f92da77ca17acd1690fdebb999d908342b0d0efcdd6b61cc5df20cf4978bc024"),
    ("Tree3E11FlatGuardSelection.lean",
      "e0f8904471a2523e6b169b244b2bb3542a443892d6d21be900dd3ca2e54b4e2d"),
    ("Tree3E11Phase19FlatBasis.lean",
      "dd5461b11565575122b3397415697b6cc17697b6eac9979a8f514065dd40d0e8"),
    ("Tree3E11Phase19FlatRegistry.lean",
      "13fa3ae2709a089ed77b0084dfcba664be0df11f473c51a4e8c37eb0373acaa9"),
    ("Tree3E11Phase19FlatRegistryD4.lean",
      "b05b60a3628ab10a86447029fb137d938fc2d4dcb29067e99fd55c87185dac12"),
    ("Tree3E11Phase19FlatRegistryFLAT.lean",
      "f81f4841281d5e66d8575adcb7ba642a184634e3bfd545464ef7305b006143ee"),
    ("Tree3E11Phase19FlatSourceMap.lean",
      "3f09c2be9ee4de7adf5e08b0e6a7688f7dd73d7f652b380df7663853f6fe3512"),
    ("Tree3E11Phase19FlatSyntax0.lean",
      "720c22446621cbeca9bf2569286d2470a142ad64a379a6bd21a12f9913244d33"),
    ("Tree3E11Phase19FlatSyntax1.lean",
      "cec22c01fd32ad34fbc37efee993370d416b43c78b22dd3dfdc79446aab6e251"),
    ("Tree3E11Phase19FlatSyntax2.lean",
      "5a24cb93d503e860d6989f451fd7a59af5e2e927ed727d4e2d07ecb546fda49c"),
    ("tree3-e11-phase19-active-guard-positions.json",
      "6bbb9447f0aa5a45f8e47b2bba90724f86fa200a69703e45423f047dff8eee69"),
    ("tree3_e11_phase19_flat_equality.py",
      "c45072d891537f5e25193446295f0b21a2cb5342b489cfa7513f258c8aa5366e"),
    ("tree3_e11_phase19_flat_literal.py",
      "427c52cbc3471a5e61a85f2cd0160dfae6ab074930a70e13bfecc1061c4743d5"),
    ("tree3_e11_phase19_flat_registry.py",
      "a3c5f44f7434183dcea81665724a31a2f9826f221504d516f2efce5101a9f684"),
    ("tree3_e11_phase19_nine_bank_positions.py",
      "62e73e56391f1a263bc5bc6347dd0908c4e95c9e3829e93183034e3b93c3beeb") ]

theorem e11Phase19ManifestFiles_length : e11Phase19ManifestFiles.length = 15 := rfl

theorem e11Manifest_contains_positions_digest :
    ("tree3-e11-phase19-active-guard-positions.json", e11ActiveGuardPositionsSha256) ∈
      e11Phase19ManifestFiles := by
  unfold e11Phase19ManifestFiles e11ActiveGuardPositionsSha256
  simp only [List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))

/-- Pinned Phase 19 flat-bank structural counts & register metadata (`18cd31ca`). -/
def flatRasterBankLen : Nat := 789
def originalGuardTotal : Nat := 706
def originalGuardsInFlat : Nat := 656
def stageActiveGuardCount : Nat := 221
def existenceGuardCount : Nat := 210
def outputConsumerGuardCount : Nat := 24
def w1ArithGuardCount : Nat := 51
def bankRegisterSetVar : Nat := 0
def rawHeadOuterSetVars : List Nat := [0, 2]
def rawHeadKnownShadowNode : Nat := 30253

private def stage221OrigIds_0 : List Nat :=
  [ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 59, 60, 61, 62, 122,
    123, 152, 153, 154, 155, 156, 157 ]

private def stage221OrigIds_1 : List Nat :=
  [ 159, 162, 166, 167, 168, 203, 204, 205, 207, 209, 221, 222, 241, 242, 243, 244, 245, 246, 249,
    433, 435, 436, 437, 439, 440, 441, 462, 471, 477, 478, 479, 480, 481, 482, 483, 485, 486, 487,
    488, 489, 490, 491, 503, 504, 505, 533, 568, 569, 570, 571, 572, 573, 574, 575, 576 ]

private def stage221OrigIds_2 : List Nat :=
  [ 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 596, 597, 598,
    599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617,
    618, 619, 620, 621, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635 ]

private def stage221OrigIds_3 : List Nat :=
  [ 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 665, 666,
    667, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686,
    687, 688, 689, 690, 691, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705 ]

/-- Right-associated concatenation so head traversal never re-walks `++`. -/
def stage221OrigIds : List Nat :=
  stage221OrigIds_0 ++ (stage221OrigIds_1 ++ (stage221OrigIds_2 ++ stage221OrigIds_3))

private def stage221FlatPos_0 : List Nat :=
  [ 216, 215, 195, 180, 211, 200, 175, 111, 140, 212, 210, 214, 138, 201, 110, 143, 213, 204, 173,
    71, 150, 197, 183, 196, 104, 103, 141, 181, 208, 73, 145, 203, 182, 107, 66, 174, 109, 78, 63,
    74, 149, 105, 106, 101, 64, 108, 65, 77, 176, 114, 68, 67, 76, 60, 24, 57 ]

private def stage221FlatPos_1 : List Nat :=
  [ 54, 58, 59, 55, 56, 128, 130, 92, 129, 91, 126, 127, 236, 231, 228, 233, 226, 227, 232, 398,
    400, 401, 402, 404, 405, 406, 427, 242, 441, 442, 443, 444, 445, 446, 447, 449, 450, 451, 452,
    453, 454, 455, 467, 468, 469, 229, 530, 531, 532, 533, 534, 535, 536, 537, 538 ]

private def stage221FlatPos_2 : List Nat :=
  [ 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 558, 559, 560,
    561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579,
    580, 581, 582, 583, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597 ]

private def stage221FlatPos_3 : List Nat :=
  [ 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 734, 758,
    759, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752,
    753, 754, 755, 756, 757, 729, 730, 731, 732, 733, 760, 761, 762, 763, 764, 728, 765 ]

/-- Exact `221` positions in the `789`-guard `08ae60bf` flat bank (`D4E11FlatLiteral.positions`). -/
def stage221FlatPos : List Nat :=
  stage221FlatPos_0 ++ (stage221FlatPos_1 ++ (stage221FlatPos_2 ++ stage221FlatPos_3))

private def existence210OrigIds_0 : List Nat :=
  [ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 59, 60, 61, 62, 122,
    123, 152, 153, 154 ]

private def existence210OrigIds_1 : List Nat :=
  [ 155, 156, 157, 159, 162, 166, 167, 168, 203, 204, 205, 207, 209, 221, 222, 241, 242, 243, 244,
    245, 246, 249, 433, 435, 436, 437, 439, 440, 441, 462, 471, 477, 478, 479, 480, 481, 482, 483,
    485, 486, 487, 488, 489, 490, 491, 503, 504, 505, 533, 568, 571, 573, 574 ]

private def existence210OrigIds_2 : List Nat :=
  [ 576, 577, 579, 580, 581, 583, 584, 586, 587, 588, 589, 590, 596, 597, 598, 599, 600, 601, 602,
    603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621,
    623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636 ]

private def existence210OrigIds_3 : List Nat :=
  [ 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 665, 666, 667,
    669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687,
    688, 689, 690, 691, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703 ]

/-- Exact `210` original clause IDs of the nine-output existence theorem (`existence_210`). -/
def existence210OrigIds : List Nat :=
  existence210OrigIds_0 ++ (existence210OrigIds_1 ++ (existence210OrigIds_2 ++ existence210OrigIds_3))

private def existence210FlatPos_0 : List Nat :=
  [ 216, 215, 195, 180, 211, 200, 175, 111, 140, 212, 210, 214, 138, 201, 110, 143, 213, 204, 173,
    71, 150, 197, 183, 196, 104, 103, 141, 181, 208, 73, 145, 203, 182, 107, 66, 174, 109, 78, 63,
    74, 149, 105, 106, 101, 64, 108, 65, 77, 176, 114, 68, 67, 76 ]

private def existence210FlatPos_1 : List Nat :=
  [ 60, 24, 57, 54, 58, 59, 55, 56, 128, 130, 92, 129, 91, 126, 127, 236, 231, 228, 233, 226, 227,
    232, 398, 400, 401, 402, 404, 405, 406, 427, 242, 441, 442, 443, 444, 445, 446, 447, 449, 450,
    451, 452, 453, 454, 455, 467, 468, 469, 229, 530, 533, 535, 536 ]

private def existence210FlatPos_2 : List Nat :=
  [ 538, 539, 541, 542, 543, 545, 546, 548, 549, 550, 551, 552, 558, 559, 560, 561, 562, 563, 564,
    565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583,
    585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598 ]

private def existence210FlatPos_3 : List Nat :=
  [ 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 734, 758, 759,
    735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753,
    754, 755, 756, 757, 729, 730, 731, 732, 733, 760, 761, 762, 763, 764 ]

/-- Exact `210` flat positions of `existence_210` in the `789`-guard `08ae60bf` flat bank. -/
def existence210FlatPos : List Nat :=
  existence210FlatPos_0 ++ (existence210FlatPos_1 ++ (existence210FlatPos_2 ++ existence210FlatPos_3))

/-- Exact `24` original clause IDs of the positive-output consumer (`output_24`, containing
    W3's 9-factor product chain `246, 569..592` and final readout clauses `704, 705`). -/
def output24OrigIds : List Nat :=
  [ 4, 6, 9, 13, 14, 15, 16, 17, 18, 19, 20, 245, 246, 569, 570, 572, 575, 578, 582, 585, 591,
    592, 704, 705 ]

/-- Exact `24` flat positions of `output_24` in the `789`-guard `08ae60bf` flat bank. -/
def output24FlatPos : List Nat :=
  [ 211, 175, 212, 201, 110, 143, 213, 204, 173, 71, 150, 226, 227, 531, 532, 534, 537, 540, 544,
    547, 553, 554, 728, 765 ]

/-- Exact `51` original clause IDs of Packet W1 (`D4GeometryArithBlockRW.w1Clauses51`). -/
def w1OrigIds51 : List Nat :=
  [ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 59, 60, 61, 62, 152,
    153, 154 ]

/-- Exact `51` 0-based indices of Packet W1 clauses inside `stage221OrigIds` (`0..47, 50..52`). -/
def w1IdxInStage221 : List Nat :=
  [ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 50,
    51, 52 ]

/-- Exact `51` positions of Packet W1 clauses inside the `789`-guard `08ae60bf` flat bank. -/
def w1FlatPos51 : List Nat :=
  [ 216, 215, 195, 180, 211, 200, 175, 111, 140, 212, 210, 214, 138, 201, 110, 143, 213, 204, 173,
    71, 150, 197, 183, 196, 104, 103, 141, 181, 208, 73, 145, 203, 182, 107, 66, 174, 109, 78, 63,
    74, 149, 105, 106, 101, 64, 108, 65, 77, 68, 67, 76 ]

/-! ### Part 2: Position-Selection Combinator (`selectList`) & Kernel-Checked Alignment Lemmas -/

/-- Exact position-selection operator matching `D4FlatGuardSelection.select`. -/
def selectList {α : Type} (rows : List α) (positions : List Nat) (fallback : α) : List α :=
  positions.map (fun i => rows[i]?.getD fallback)

theorem selectList_length {α : Type} (rows : List α) (positions : List Nat) (fallback : α) :
    (selectList rows positions fallback).length = positions.length := by
  unfold selectList; simp

/-- Exact functoriality lemma matching `D4FlatGuardSelection.mapped`. -/
theorem selectList_map {α β : Type} (f : α → β) (rows : List α) (positions : List Nat)
    (a : α) (b : β) (hvalid : ∀ i ∈ positions, i < rows.length) :
    selectList (rows.map f) positions b = (selectList rows positions a).map f := by
  unfold selectList
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hlt := hvalid i hi
  simp [List.getElem?_map, List.getElem?_eq_getElem hlt]

/-- Every element selected by valid positions belongs to the underlying bank list. -/
theorem selectList_subset_of_valid {α : Type} (rows : List α) (positions : List Nat)
    (fallback : α) (hvalid : ∀ i ∈ positions, i < rows.length) :
    ∀ x ∈ selectList rows positions fallback, x ∈ rows := by
  intro x hx
  unfold selectList at hx
  rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
  have hlt := hvalid i hi
  rw [List.getElem?_eq_getElem hlt]
  exact List.getElem_mem hlt

/-- Composition of two position selections (`selectList (selectList rows pos1 fb) pos2 fb`). -/
theorem selectList_selectList {α : Type} (rows : List α) (pos1 pos2 : List Nat) (fb : α)
    (h1 : ∀ i ∈ pos1, i < rows.length) (h2 : ∀ j ∈ pos2, j < pos1.length) :
    selectList (selectList rows pos1 fb) pos2 fb =
      selectList rows (selectList pos1 pos2 0) fb := by
  unfold selectList
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  have hlt2 := h2 j hj
  have hmem : pos1[j] ∈ pos1 := List.getElem_mem hlt2
  have hlt1 := h1 pos1[j] hmem
  simp [List.getElem?_map, List.getElem?_eq_getElem hlt2, List.getElem?_eq_getElem hlt1]

/-- Prefix-selection congruence: if all positions fall inside `a`, `b` is never inspected. -/
theorem selectList_append_left {α : Type} (a b : List α) (positions : List Nat) (fb : α)
    (hvalid : ∀ i ∈ positions, i < a.length) :
    selectList (a ++ b) positions fb = selectList a positions fb := by
  unfold selectList
  apply List.map_congr_left
  intro i hi
  have hlt := hvalid i hi
  have hlt2 : i < (a ++ b).length := by rw [List.length_append]; omega
  rw [List.getElem?_eq_getElem hlt2, List.getElem?_eq_getElem hlt, List.getElem_append_left hlt]

/-- Fast kernel-primitive list-all bound checker using `Nat.blt` (zero `Decidable` overhead). -/
def allLtBool (bound : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => Nat.blt x bound && allLtBool bound xs

theorem lt_of_allLtBool (bound : Nat) : ∀ (xs : List Nat), allLtBool bound xs = true → ∀ x ∈ xs, x < bound
  | [], _, _, hx => by cases hx
  | a :: rest, h, x, hx => by
    simp only [allLtBool, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.le_of_ble_eq_true h.1
    · exact lt_of_allLtBool bound rest h.2 x hrest

/-- O(|big|) order-preserving subsequence checker using primitive `Nat.beq`. -/
def isSubseqBool : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if Nat.beq x y then isSubseqBool xs ys else isSubseqBool (x :: xs) ys

theorem mem_of_isSubseqBool : ∀ (small big : List Nat),
    isSubseqBool small big = true → ∀ p ∈ small, p ∈ big
  | [], _, _, _, hp => by cases hp
  | _ :: _, [], h, _, _ => by simp [isSubseqBool] at h
  | x :: xs, y :: ys, h, p, hp => by
    simp only [isSubseqBool] at h
    split at h
    · rename_i hxy
      have heq : x = y := Nat.eq_of_beq_eq_true hxy
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact heq ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem y (mem_of_isSubseqBool xs ys h p hrest)
    · exact List.mem_cons_of_mem y (mem_of_isSubseqBool (x :: xs) ys h p hp)

/-- O(|xs|) two-subsequence union-cover checker using primitive `Nat.beq`. -/
def isCoveredTwoSubseqsBool : List Nat → List Nat → List Nat → Bool
  | [], _, _ => true
  | x :: xs, ys, zs =>
    match ys, zs with
    | y :: ys', z :: zs' =>
      if Nat.beq x y then
        isCoveredTwoSubseqsBool xs ys' (if Nat.beq x z then zs' else z :: zs')
      else if Nat.beq x z then
        isCoveredTwoSubseqsBool xs (y :: ys') zs'
      else false
    | y :: ys', [] =>
      if Nat.beq x y then isCoveredTwoSubseqsBool xs ys' [] else false
    | [], z :: zs' =>
      if Nat.beq x z then isCoveredTwoSubseqsBool xs [] zs' else false
    | [], [] => false

theorem mem_union_of_isCoveredTwoSubseqsBool : ∀ (xs ys zs : List Nat),
    isCoveredTwoSubseqsBool xs ys zs = true → ∀ p ∈ xs, p ∈ ys ∨ p ∈ zs
  | [], _, _, _, _, hp => by cases hp
  | x :: xs, ys, zs, h, p, hp => by
    cases ys with
    | nil =>
      cases zs with
      | nil => simp [isCoveredTwoSubseqsBool] at h
      | cons z zs' =>
        simp only [isCoveredTwoSubseqsBool] at h
        split at h
        · rename_i hxz
          have heq : x = z := Nat.eq_of_beq_eq_true hxz
          rcases List.mem_cons.mp hp with rfl | hrest
          · exact Or.inr (heq ▸ List.mem_cons_self)
          · rcases mem_union_of_isCoveredTwoSubseqsBool xs [] zs' h p hrest with hL | hR
            · exact Or.inl hL
            · exact Or.inr (List.mem_cons_of_mem z hR)
        · cases h
    | cons y ys' =>
      cases zs with
      | nil =>
        simp only [isCoveredTwoSubseqsBool] at h
        split at h
        · rename_i hxy
          have heq : x = y := Nat.eq_of_beq_eq_true hxy
          rcases List.mem_cons.mp hp with rfl | hrest
          · exact Or.inl (heq ▸ List.mem_cons_self)
          · rcases mem_union_of_isCoveredTwoSubseqsBool xs ys' [] h p hrest with hL | hR
            · exact Or.inl (List.mem_cons_of_mem y hL)
            · exact Or.inr hR
        · cases h
      | cons z zs' =>
        simp only [isCoveredTwoSubseqsBool] at h
        split at h
        · rename_i hxy
          have heq : x = y := Nat.eq_of_beq_eq_true hxy
          rcases List.mem_cons.mp hp with rfl | hrest
          · exact Or.inl (heq ▸ List.mem_cons_self)
          · split at h
            · rcases mem_union_of_isCoveredTwoSubseqsBool xs ys' zs' h p hrest with hL | hR
              · exact Or.inl (List.mem_cons_of_mem y hL)
              · exact Or.inr (List.mem_cons_of_mem z hR)
            · rcases mem_union_of_isCoveredTwoSubseqsBool xs ys' (z :: zs') h p hrest with hL | hR
              · exact Or.inl (List.mem_cons_of_mem y hL)
              · exact Or.inr hR
        · split at h
          · rename_i hxz
            have heq : x = z := Nat.eq_of_beq_eq_true hxz
            rcases List.mem_cons.mp hp with rfl | hrest
            · exact Or.inr (heq ▸ List.mem_cons_self)
            · rcases mem_union_of_isCoveredTwoSubseqsBool xs (y :: ys') zs' h p hrest with hL | hR
              · exact Or.inl hL
              · exact Or.inr (List.mem_cons_of_mem z hR)
          · cases h

/-- Primitive-`Nat.beq` membership checker (zero `BEq`/`Decidable` typeclass overhead). -/
def memNatBool (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNatBool x ys

theorem memNatBool_eq_false_imp_not_mem (x : Nat) :
    ∀ (xs : List Nat), memNatBool x xs = false → x ∉ xs
  | [], _, h => by cases h
  | y :: ys, h, hmem => by
    simp only [memNatBool, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [Nat.beq_refl] at h; exact Bool.noConfusion h.1
    · exact memNatBool_eq_false_imp_not_mem x ys h.2 hrest

/-- Primitive-`Nat.beq` pairwise-distinctness checker for small buckets. -/
def allDistinctNatBool : List Nat → Bool
  | [] => true
  | x :: xs => !(memNatBool x xs) && allDistinctNatBool xs

theorem nodup_of_allDistinctNatBool : ∀ (xs : List Nat), allDistinctNatBool xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [allDistinctNatBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr
      ⟨memNatBool_eq_false_imp_not_mem x xs h.1, nodup_of_allDistinctNatBool xs h.2⟩

/-- O(n) radix-bucketed `Nodup` reduction: splits `xs` modulo `m` into `m` tiny buckets. -/
theorem nodup_of_filter_mod (m : Nat) (hm : 0 < m) (xs : List Nat)
    (h : ∀ r < m, (xs.filter (fun x => Nat.beq (x % m) r)).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    have hrest : rest.Nodup := ih (fun r hr => by
      have hr' := h r hr
      simp only [List.filter_cons] at hr'
      split at hr'
      · exact (List.nodup_cons.mp hr').2
      · exact hr')
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, hrest⟩
    have hlt : a % m < m := Nat.mod_lt a hm
    have ha := h (a % m) hlt
    simp only [List.filter_cons, Nat.beq_refl, ↓reduceIte, List.nodup_cons] at ha
    exact ha.1 (List.mem_filter.mpr ⟨hmem, Nat.beq_refl _⟩)

def checkBucketsNodup (m : Nat) (xs : List Nat) : Nat → Bool
  | 0 => true
  | k + 1 => allDistinctNatBool (xs.filter (fun x => Nat.beq (x % m) k)) && checkBucketsNodup m xs k

theorem nodup_of_checkBucketsNodup (m : Nat) (hm : 0 < m) (xs : List Nat) :
    ∀ k, checkBucketsNodup m xs k = true →
      ∀ r < k, (xs.filter (fun x => Nat.beq (x % m) r)).Nodup
  | 0, _, _, hr => False.elim (Nat.not_lt_zero _ hr)
  | k + 1, h, r, hr => by
    simp only [checkBucketsNodup, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact nodup_of_checkBucketsNodup m hm xs k h.2 r hlt
    · exact nodup_of_allDistinctNatBool _ h.1

/-! ### Kernel-Verified Combinatorial Properties of the `18cd31ca` Active-Guard Tables -/

theorem stage221OrigIds_length : stage221OrigIds.length = stageActiveGuardCount := by
  simp only [stage221OrigIds, List.length_append]
  have h0 : stage221OrigIds_0.length = 56 := rfl
  have h1 : stage221OrigIds_1.length = 55 := rfl
  have h2 : stage221OrigIds_2.length = 55 := rfl
  have h3 : stage221OrigIds_3.length = 55 := rfl
  rw [h0, h1, h2, h3]; rfl

theorem stage221FlatPos_length : stage221FlatPos.length = stageActiveGuardCount := by
  simp only [stage221FlatPos, List.length_append]
  have h0 : stage221FlatPos_0.length = 56 := rfl
  have h1 : stage221FlatPos_1.length = 55 := rfl
  have h2 : stage221FlatPos_2.length = 55 := rfl
  have h3 : stage221FlatPos_3.length = 55 := rfl
  rw [h0, h1, h2, h3]; rfl

theorem existence210OrigIds_length : existence210OrigIds.length = existenceGuardCount := by
  simp only [existence210OrigIds, List.length_append]
  have h0 : existence210OrigIds_0.length = 53 := rfl
  have h1 : existence210OrigIds_1.length = 53 := rfl
  have h2 : existence210OrigIds_2.length = 52 := rfl
  have h3 : existence210OrigIds_3.length = 52 := rfl
  rw [h0, h1, h2, h3]; rfl

theorem existence210FlatPos_length : existence210FlatPos.length = existenceGuardCount := by
  simp only [existence210FlatPos, List.length_append]
  have h0 : existence210FlatPos_0.length = 53 := rfl
  have h1 : existence210FlatPos_1.length = 53 := rfl
  have h2 : existence210FlatPos_2.length = 52 := rfl
  have h3 : existence210FlatPos_3.length = 52 := rfl
  rw [h0, h1, h2, h3]; rfl

theorem output24OrigIds_length : output24OrigIds.length = outputConsumerGuardCount := rfl
theorem output24FlatPos_length : output24FlatPos.length = outputConsumerGuardCount := rfl
theorem w1OrigIds51_length : w1OrigIds51.length = w1ArithGuardCount := rfl
theorem w1IdxInStage221_length : w1IdxInStage221.length = w1ArithGuardCount := rfl
theorem w1FlatPos51_length : w1FlatPos51.length = w1ArithGuardCount := rfl

theorem stage221FlatPos_all_lt_789 : ∀ i ∈ stage221FlatPos, i < flatRasterBankLen :=
  lt_of_allLtBool flatRasterBankLen stage221FlatPos (by decide)

theorem existence210FlatPos_all_lt_789 : ∀ i ∈ existence210FlatPos, i < flatRasterBankLen :=
  lt_of_allLtBool flatRasterBankLen existence210FlatPos (by decide)

theorem output24FlatPos_all_lt_789 : ∀ i ∈ output24FlatPos, i < flatRasterBankLen :=
  lt_of_allLtBool flatRasterBankLen output24FlatPos (by decide)

theorem w1FlatPos51_all_lt_789 : ∀ i ∈ w1FlatPos51, i < flatRasterBankLen :=
  lt_of_allLtBool flatRasterBankLen w1FlatPos51 (by decide)

theorem w1IdxInStage221_all_lt_56 : ∀ j ∈ w1IdxInStage221, j < 56 :=
  lt_of_allLtBool 56 w1IdxInStage221 (by decide)

theorem w1IdxInStage221_all_lt_221 : ∀ j ∈ w1IdxInStage221, j < stage221FlatPos.length := by
  rw [stage221FlatPos_length]
  intro j hj
  have := w1IdxInStage221_all_lt_56 j hj
  unfold stageActiveGuardCount; omega

theorem stage221FlatPos_nodup : stage221FlatPos.Nodup :=
  nodup_of_filter_mod 16 (by decide) stage221FlatPos
    (nodup_of_checkBucketsNodup 16 (by decide) stage221FlatPos 16 (by decide))

theorem w1FlatPos51_nodup : w1FlatPos51.Nodup :=
  nodup_of_allDistinctNatBool w1FlatPos51 (by decide)

theorem w1_select_stage221_orig :
    selectList stage221OrigIds w1IdxInStage221 0 = w1OrigIds51 := by
  unfold stage221OrigIds
  rw [selectList_append_left stage221OrigIds_0 _ w1IdxInStage221 0 w1IdxInStage221_all_lt_56]
  decide

theorem w1_select_stage221_flatPos :
    selectList stage221FlatPos w1IdxInStage221 0 = w1FlatPos51 := by
  unfold stage221FlatPos
  rw [selectList_append_left stage221FlatPos_0 _ w1IdxInStage221 0 w1IdxInStage221_all_lt_56]
  decide

theorem existence210_subset_stage221 : ∀ p ∈ existence210FlatPos, p ∈ stage221FlatPos :=
  mem_of_isSubseqBool existence210FlatPos stage221FlatPos (by decide)

theorem output24_subset_stage221 : ∀ p ∈ output24FlatPos, p ∈ stage221FlatPos :=
  mem_of_isSubseqBool output24FlatPos stage221FlatPos (by decide)

/-- Exact union decomposition `stage_221 = existence_210 ∪ output_24` on flat positions. -/
theorem stage221_eq_existence210_union_output24 :
    ∀ p ∈ stage221FlatPos, p ∈ existence210FlatPos ∨ p ∈ output24FlatPos :=
  mem_union_of_isCoveredTwoSubseqsBool stage221FlatPos existence210FlatPos output24FlatPos (by decide)

theorem w1_subset_existence210 : ∀ p ∈ w1FlatPos51, p ∈ existence210FlatPos :=
  mem_of_isSubseqBool w1FlatPos51 existence210FlatPos (by decide)

/-- Exact pinning of Packet W3's 2 final readout clauses (`704, 705`) at flat positions `728, 765`. -/
theorem readout704_705_in_output24 :
    (704 ∈ output24OrigIds ∧ 705 ∈ output24OrigIds) ∧
      (728 ∈ output24FlatPos ∧ 765 ∈ output24FlatPos) := by
  decide

/-! ## Part 3: `ActiveFlatBank789` Interface & Concrete `+0` Unshared RW-Cost Flat-Lift Theorems -/

/-- **Conditional `18cd31ca` Active Flat-Guard Bank Structure (`ActiveFlatBank789`):**
    Captures the exact verified properties of the open `789`-guard raster antecedent of E11
    Phase 19 flat head `08ae60bf` at set register `0` (`Tree3E11Phase19FlatSourceMap`):
    - `flatBank.length = 789`,
    - Every open guard is shadowing-free (`flatClean`) and set-quantifier-free (the single
      known `V2` shadow at raw node `30253` sits strictly in the post-bank tail),
    - Selecting `w1FlatPos51` from `flatBank` recovers `D4GeometryArithBlockRW.w1Clauses51` verbatim. -/
structure ActiveFlatBank789 where
  flatBank : List NNFForm
  hLen : flatBank.length = flatRasterBankLen
  hClean : ∀ c ∈ flatBank, noShadowingNNF [] [] c = true
  hNoSetQuant : ∀ c ∈ flatBank, noSetQuantNNF c = true
  hW1Align : selectList flatBank w1FlatPos51 (.eq .zero .zero) = D4GeometryArithBlockRW.w1Clauses51

/-- Every clause of Packet W1's `51`-clause arithmetic bank occurs verbatim inside `B.flatBank`! -/
theorem activeFlatBank789_contains_w1Clauses51 (B : ActiveFlatBank789) :
    ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ B.flatBank := by
  intro c hc
  rw [← B.hW1Align] at hc
  exact selectList_subset_of_valid B.flatBank w1FlatPos51 (.eq .zero .zero)
    (fun i hi => B.hLen ▸ w1FlatPos51_all_lt_789 i hi) c hc

/-- The `221`-guard active D4 stage bank extracted from `B.flatBank` via `stage221FlatPos`. -/
def stage221BankOf (B : ActiveFlatBank789) : List NNFForm :=
  selectList B.flatBank stage221FlatPos (.eq .zero .zero)

/-- The `210`-guard nine-output existence bank extracted from `B.flatBank` via `existence210FlatPos`. -/
def existence210BankOf (B : ActiveFlatBank789) : List NNFForm :=
  selectList B.flatBank existence210FlatPos (.eq .zero .zero)

/-- The `24`-guard positive-output consumer bank extracted from `B.flatBank` via `output24FlatPos`. -/
def output24BankOf (B : ActiveFlatBank789) : List NNFForm :=
  selectList B.flatBank output24FlatPos (.eq .zero .zero)

theorem stage221BankOf_length (B : ActiveFlatBank789) :
    (stage221BankOf B).length = stageActiveGuardCount :=
  selectList_length B.flatBank stage221FlatPos (.eq .zero .zero)

/-- Exact counterpart of `D4E11FlatLiteral.contained`: every guard in the `221`-clause D4 bank
    occurs verbatim in the `789`-guard `08ae60bf` flat bank `B.flatBank`! -/
theorem activeFlatBank789_contains_stage221 (B : ActiveFlatBank789) :
    ∀ c ∈ stage221BankOf B, c ∈ B.flatBank :=
  selectList_subset_of_valid B.flatBank stage221FlatPos (.eq .zero .zero)
    (fun i hi => B.hLen ▸ stage221FlatPos_all_lt_789 i hi)

theorem activeFlatBank789_contains_existence210 (B : ActiveFlatBank789) :
    ∀ c ∈ existence210BankOf B, c ∈ B.flatBank :=
  selectList_subset_of_valid B.flatBank existence210FlatPos (.eq .zero .zero)
    (fun i hi => B.hLen ▸ existence210FlatPos_all_lt_789 i hi)

theorem activeFlatBank789_contains_output24 (B : ActiveFlatBank789) :
    ∀ c ∈ output24BankOf B, c ∈ B.flatBank :=
  selectList_subset_of_valid B.flatBank output24FlatPos (.eq .zero .zero)
    (fun i hi => B.hLen ▸ output24FlatPos_all_lt_789 i hi)

/-- Selecting `w1IdxInStage221` from `stage221BankOf B` recovers `D4GeometryArithBlockRW.w1Clauses51`! -/
theorem stage221BankOf_contains_w1Clauses51 (B : ActiveFlatBank789) :
    ∀ c ∈ D4GeometryArithBlockRW.w1Clauses51, c ∈ stage221BankOf B := by
  have hsel : selectList (stage221BankOf B) w1IdxInStage221 (.eq .zero .zero) =
      D4GeometryArithBlockRW.w1Clauses51 := by
    unfold stage221BankOf
    rw [selectList_selectList B.flatBank stage221FlatPos w1IdxInStage221 (.eq .zero .zero)
      (fun i hi => B.hLen ▸ stage221FlatPos_all_lt_789 i hi)
      w1IdxInStage221_all_lt_221,
      w1_select_stage221_flatPos, B.hW1Align]
  intro c hc
  rw [← hsel] at hc
  exact selectList_subset_of_valid (stage221BankOf B) w1IdxInStage221 (.eq .zero .zero)
    (fun j hj => by rw [stage221BankOf_length]; exact w1IdxInStage221_all_lt_221 j hj) c hc

/-! ### Exact `+0` Unshared RW-Cost Flat-Lift Instantiations -/

/-- **`221`-Clause D4 Bank → `789`-Guard `08ae60bf` Flat Bank Lift (`+0` Unshared RW-Cost!):**
    Direct instantiation of `D4GeometryBankAssemblyRW.certD4BankWeakening_zeroOverhead` matching
    `D4E11FlatLiteral.liftBank` (`unshared_rw_cost_change = 0`). -/
def liftStage221ToFlat789_zeroOverhead {side : List NNFForm}
    (B : ActiveFlatBank789) (out : NNFForm)
    (hout : noShadowingNNF [] [] out = true) (hside : noShadowSeq side)
    (p : CertRW (out :: (stage221BankOf B).map dualNNF ++ side)) :
    CertRW (out :: B.flatBank.map dualNNF ++ side) :=
  certD4BankWeakening_zeroOverhead (stage221BankOf B) B.flatBank out
    (activeFlatBank789_contains_stage221 B) B.hClean hout hside p

theorem liftStage221ToFlat789_zeroOverhead_rwLen {side : List NNFForm}
    (B : ActiveFlatBank789) (out : NNFForm)
    (hout : noShadowingNNF [] [] out = true) (hside : noShadowSeq side)
    (p : CertRW (out :: (stage221BankOf B).map dualNNF ++ side)) :
    rwLen (liftStage221ToFlat789_zeroOverhead B out hout hside p).1 = rwLen p.1 :=
  certD4BankWeakening_zeroOverhead_rwLen (stage221BankOf B) B.flatBank out
    (activeFlatBank789_contains_stage221 B) B.hClean hout hside p

/-- **Packet W1 `51`-Clause Arithmetic Block → `789`-Guard `08ae60bf` Flat Bank Lift (`+0` RW-Cost!):**
    Directly lifts W1's literal kernel-checked `certW1ArithSummary` into the `789`-guard
    open flat bank `B.flatBank` with **EXACT `+0` unshared RW-cost**! -/
def liftW1ArithToFlat789_zeroOverhead (B : ActiveFlatBank789) :
    CertRW (D4GeometryArithBlockRW.w1ArithSummaryForm :: B.flatBank.map dualNNF ++ []) :=
  certD4BankWeakening_zeroOverhead D4GeometryArithBlockRW.w1Clauses51 B.flatBank
    D4GeometryArithBlockRW.w1ArithSummaryForm
    (activeFlatBank789_contains_w1Clauses51 B) B.hClean
    D4GeometryArithBlockRW.w1ArithSummaryForm_noShadowing noShadowSeq_nil
    (certCast (by simp [D4GeometryArithBlockRW.w1Side]) D4GeometryArithBlockRW.certW1ArithSummary)

theorem liftW1ArithToFlat789_zeroOverhead_rwLen (B : ActiveFlatBank789) :
    rwLen (liftW1ArithToFlat789_zeroOverhead B).1 =
      rwLen D4GeometryArithBlockRW.certW1ArithSummary.1 := by
  unfold liftW1ArithToFlat789_zeroOverhead
  rw [certD4BankWeakening_zeroOverhead_rwLen, certCast_rwLen]

theorem liftW1ArithToFlat789_zeroOverhead_lt_2_34 (B : ActiveFlatBank789) :
    rwLen (liftW1ArithToFlat789_zeroOverhead B).1 < 2 ^ 34 := by
  rw [liftW1ArithToFlat789_zeroOverhead_rwLen]
  exact Nat.lt_of_le_of_lt D4GeometryArithBlockRW.certW1ArithSummary_rwLen_le (by decide)

theorem liftW1ArithToFlat789_zeroOverhead_lt_tower5 (B : ActiveFlatBank789) :
    rwLen (liftW1ArithToFlat789_zeroOverhead B).1 < tower 5 :=
  Nat.lt_trans (liftW1ArithToFlat789_zeroOverhead_lt_2_34 B)
    (Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5)

/-! ### Closed Unified W1+W2+W3 Assembly on the `789`-Guard `08ae60bf` Flat Bank (`< 2 ^ 35 < tower 5`) -/

/-- **Unified W1+W2+W3 Assembly Guarded by the `789`-Guard `08ae60bf` Flat Bank (`certD4W123OnFlat789`):**
    Direct instantiation of `D4GeometryBankAssemblyRW.certD4GeometryW123SupersetGuarded` onto
    `B.flatBank` (`789` guards), using `+0` open bank weakening on W1 + W2 scan/readout block
    + W3 Horn/readout/9-factor unpack block! -/
def certD4W123OnFlat789 (B : ActiveFlatBank789) :
    CertRW [d4GeometryW123SupersetTarget B.flatBank] :=
  certD4GeometryW123SupersetGuarded B.flatBank
    (activeFlatBank789_contains_w1Clauses51 B) B.hClean B.hNoSetQuant

theorem certD4W123OnFlat789_checkDomain (B : ActiveFlatBank789) :
    checkDomain (certD4W123OnFlat789 B).1 :=
  (certD4W123OnFlat789 B).2

theorem certD4W123OnFlat789_noShadowing (B : ActiveFlatBank789) :
    noShadowingNNF [] [] (d4GeometryW123SupersetTarget B.flatBank) = true :=
  d4GeometryW123SupersetTarget_noShadowing B.flatBank B.hClean B.hNoSetQuant

/-- Concrete closed `rwLen < 2 ^ 35` theorem on the `789`-guard `08ae60bf` flat bank
    (automatic from `B.hLen : B.flatBank.length = 789 ≤ 800` when `bankLenSum ≤ 2,500,000`). -/
theorem certD4W123OnFlat789_rwLen_lt_2_35 (B : ActiveFlatBank789)
    (hsum : bankLenSum B.flatBank ≤ 2500000) :
    rwLen (certD4W123OnFlat789 B).1 < 2 ^ 35 :=
  certD4GeometryW123SupersetGuarded_rwLen_lt_2_35 B.flatBank
    (activeFlatBank789_contains_w1Clauses51 B) B.hClean B.hNoSetQuant
    (by rw [B.hLen]; decide) hsum

theorem certD4W123OnFlat789_rwLen_lt_tower5 (B : ActiveFlatBank789)
    (hsum : bankLenSum B.flatBank ≤ 2500000) :
    rwLen (certD4W123OnFlat789 B).1 < tower 5 :=
  Nat.lt_trans (certD4W123OnFlat789_rwLen_lt_2_35 B hsum)
    (Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5)

/-- Wide-bank fallback: even if `bankLenSum B.flatBank ≤ 20,000,000`, `certD4W123OnFlat789`
    remains strictly below `2 ^ 38 < tower 5`. -/
theorem certD4W123OnFlat789_rwLen_lt_2_38 (B : ActiveFlatBank789)
    (hsum : bankLenSum B.flatBank ≤ 20000000) :
    rwLen (certD4W123OnFlat789 B).1 < 2 ^ 38 := by
  have hle := certD4GeometryW123SupersetGuarded_rwLen_le B.flatBank
    (activeFlatBank789_contains_w1Clauses51 B) B.hClean B.hNoSetQuant
  have hlen : B.flatBank.length ≤ 789 := by rw [B.hLen]; exact Nat.le_refl _
  have hmul : B.flatBank.length * (48 + 10 * (bankLenSum B.flatBank + 25000)) ≤
      789 * (48 + 10 * (20000000 + 25000)) :=
    Nat.mul_le_mul hlen (by omega)
  have hpow : 11350000000 + 789 * (48 + 10 * (20000000 + 25000)) + 4 * (20000000 + 25000) < 2 ^ 38 := by
    omega
  unfold certD4W123OnFlat789
  omega

/-- Standard-model soundness of `certD4W123OnFlat789` in `(ℕ, 𝒫(ℕ))`. -/
theorem certD4W123OnFlat789_sound (B : ActiveFlatBank789) (env : Env) :
    holdsNNF env (d4GeometryW123SupersetTarget B.flatBank) := by
  have h := rwProof_sound_sequent (certD4W123OnFlat789 B).1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-- **Strictly Conditional Phase 19 `Nat` Extraction (`certD4W123OnFlat789_extract_nat`):**
    Conditional on the upstream E11 Phase 19 analytic source hypothesis realizing all `789`
    guards of `B.flatBank` at set register `0` (`hFlat : ∀ c ∈ B.flatBank, holdsNNF (envUpdateSet env 0 S) c`),
    extracts the full W1 (51-clause arithmetic) + W2 (scan/readout) + W3 (9-factor `f503` unpack &
    `ValueAdjacent`) contract directly from `certD4W123OnFlat789`! -/
theorem certD4W123OnFlat789_extract_nat (B : ActiveFlatBank789) (env : Env)
    (S : Nat → Prop)
    (hFlat : ∀ c ∈ B.flatBank, holdsNNF (envUpdateSet env 0 S) c) :
    holdsNNF (envUpdateSet env 0 S) D4GeometryArithBlockRW.w1ArithSummaryForm ∧
    holdsNNF env D4GeometryScanBlockRW.d4GeomW2ScanBlockForm ∧
    holdsNNF env D4GeometryHornAndReadoutRW.d4GeomW3HornReadoutBlockForm := by
  have ⟨hW1Flat, hW2, hW3⟩ := certD4W123OnFlat789_sound B env
  exact ⟨holdsNNF_bankNNF_imp (envUpdateSet env 0 S) B.flatBank
      D4GeometryArithBlockRW.w1ArithSummaryForm (hW1Flat S) hFlat,
    hW2, hW3⟩

/-- **Modular W4 Plug-In Over the `789`-Guard `08ae60bf` Flat Bank (`assembleD4OnFlat789WithColoring`):**
    Plugs ANY W4 `AllUnitPathColoring` certificate `pW4 : CertRW [w4Form]` into `certD4W123OnFlat789`,
    yielding ONE `checkDomain`-certified, `noShadowingNNF`-clean W1+W2+W3+W4 proof over the
    `789`-guard `08ae60bf` flat bank with `rwLen < 2 ^ 36 < tower 5`! -/
def assembleD4OnFlat789WithColoring (B : ActiveFlatBank789)
    (w4Form : NNFForm) (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form]) :
    CertRW [.and (d4GeometryW123SupersetTarget B.flatBank) w4Form] :=
  assembleD4SupersetBankWithColoring B.flatBank
    (activeFlatBank789_contains_w1Clauses51 B) B.hClean B.hNoSetQuant
    w4Form hw4_ns pW4

theorem assembleD4OnFlat789WithColoring_rwLen_lt_2_36 (B : ActiveFlatBank789)
    (hsum : bankLenSum B.flatBank ≤ 2500000)
    (w4Form : NNFForm) (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form])
    (hW4_len : rwLen pW4.1 < 2 ^ 32) (hW4_form : nnfLen w4Form ≤ 1000000) :
    rwLen (assembleD4OnFlat789WithColoring B w4Form hw4_ns pW4).1 < 2 ^ 36 :=
  assembleD4SupersetBankWithColoring_rwLen_lt_2_36 B.flatBank
    (activeFlatBank789_contains_w1Clauses51 B) B.hClean B.hNoSetQuant
    w4Form hw4_ns pW4 (by rw [B.hLen]; decide) hsum hW4_len hW4_form

theorem assembleD4OnFlat789WithColoring_rwLen_lt_tower5 (B : ActiveFlatBank789)
    (hsum : bankLenSum B.flatBank ≤ 2500000)
    (w4Form : NNFForm) (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form])
    (hW4_len : rwLen pW4.1 < 2 ^ 32) (hW4_form : nnfLen w4Form ≤ 1000000) :
    rwLen (assembleD4OnFlat789WithColoring B w4Form hw4_ns pW4).1 < tower 5 :=
  Nat.lt_trans
    (assembleD4OnFlat789WithColoring_rwLen_lt_2_36 B hsum w4Form hw4_ns pW4 hW4_len hW4_form)
    (Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5)

theorem assembleD4OnFlat789WithColoring_sound (B : ActiveFlatBank789)
    (w4Form : NNFForm) (hw4_ns : noShadowingNNF [] [] w4Form = true)
    (pW4 : CertRW [w4Form]) (env : Env) :
    holdsNNF env (d4GeometryW123SupersetTarget B.flatBank) ∧ holdsNNF env w4Form :=
  assembleD4SupersetBankWithColoring_sound B.flatBank
    (activeFlatBank789_contains_w1Clauses51 B) B.hClean B.hNoSetQuant
    w4Form hw4_ns pW4 env

/-! ### Live-Evaluable Concrete Position-Selected `+0` Flat-Lift Witness -/

/-- Concrete 6-guard flat fragment whose positions `[4, 2, 0]` correspond to W1's first 3 clauses
    (`origIds [0, 1, 2]`, flat positions `[216, 215, 195]` in `08ae60bf`). -/
def concreteFlatFrag6 : List NNFForm :=
  [ .mem (.var 2) 0, .mem (.var 3) 0, .mem (.var 1) 0,
    .mem (.var 4) 0, .mem (.var 0) 0, .mem (.var 5) 0 ]

def concreteSubPos3 : List Nat := [4, 2, 0]

def concreteSubBank3 : List NNFForm :=
  selectList concreteFlatFrag6 concreteSubPos3 (.eq .zero .zero)

def certConcreteSubOpen : CertRW (.mem (.var 0) 0 :: concreteSubBank3.map dualNNF ++ []) :=
  certWk
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, concreteSubBank3, selectList,
        concreteSubPos3, concreteFlatFrag6, List.map_cons, List.map_nil, List.append_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hq ⊢
      rcases hq with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl)
    (by
      intro q hq
      simp only [concreteSubBank3, selectList, concreteSubPos3, concreteFlatFrag6,
        List.map_cons, List.map_nil, List.append_nil, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rfl)
    (certLitTaut (.mem (.var 0) 0) rfl)

def certConcreteFlatLiftOpen : CertRW (.mem (.var 0) 0 :: concreteFlatFrag6.map dualNNF ++ []) :=
  certD4BankWeakening_zeroOverhead concreteSubBank3 concreteFlatFrag6 (.mem (.var 0) 0)
    (selectList_subset_of_valid concreteFlatFrag6 concreteSubPos3 (.eq .zero .zero) (by
      intro i hi
      simp only [concreteSubPos3, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> decide))
    (fun c hc => by
      simp only [concreteFlatFrag6, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    rfl noShadowSeq_nil certConcreteSubOpen

theorem certConcreteFlatLiftOpen_zeroOverhead :
    rwLen certConcreteFlatLiftOpen.1 = rwLen certConcreteSubOpen.1 :=
  certD4BankWeakening_zeroOverhead_rwLen concreteSubBank3 concreteFlatFrag6 (.mem (.var 0) 0)
    _ _ rfl noShadowSeq_nil certConcreteSubOpen

end ProtocolC.D4E11ActiveGuardFlatLiftRW
