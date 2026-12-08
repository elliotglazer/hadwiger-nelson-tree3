/-
  Protocol C — E11-05 Mixed-Window, Contact-Budget, Cycle-or-Forest, and 7-Site Spindle Core:
  Literal, `checkDomain`-Certified `TargetCalculus.RWProof` Constructions with
  Proved Explicit Concrete `rwLen` Upper Bounds (Zero Proxy Gap, Pure `Init` + `ProtocolC.*`):

  Compiles the pure-arithmetic and finite-combinatorial `CertRW` sub-lemmas N1, N2, and N4
  backing the Bottleneck A (`E11-05`) displaced-centre attack into ONE single closed,
  zero-shadowing `CertRW` / `RWProof` term (`certE11MixedWindowAndSpindleFull`) sharing
  `D4AndE11BudgetInequalitiesRW.ringCtx` (discharged ONCE at the top, `< 2^26` RW symbols):

    **Part A — N1 (Cleared-Denominator Contact, Mixed-Window E3, and Spindle-Escape Budgets):**
    1. `contactBudgetClearedForm` (`E11D4ContactBudget.bound`, `2^40`-cleared exact slack & `e`-scaled):
         `(5 * 34359738368 = 171798691840 ∧ (1296 * 169) * 65536 = 14353956864`
         ` ∧ (1 + 171798691840) + 14353956864 = 186152648705`
         ` ∧ 186152648705 + 913358979071 = 1099511627776)`
         `∧ (∀ e a b, 1 ≤ e → a ≤ e → b ≤ e → a + (171798691840 * e + 14353956864 * b) < 1099511627776 * e)`
    2. `contactBudgetAffordableForm` (`E11D4ContactBudget.affordable`, `7 * 2^58 < 2^62` factor):
         `(∀ m, 1 ≤ m → 7 * m < 16 * m) ∧ 7 * 262144 < 4194304`
    3. `mixedE3SelectionFubiniForm` (`E11D4MixedE3Selection` `7/8 > 1/2` Fubini & `q(n,g,e) = e + 3n + g + 22`):
         `(∀ L B, 1 ≤ L → 8 * L < 8 * B + L → 4 * L < 8 * B)`
         `∧ (∀ n g e, (e + (3 * n + (g + 21))) + (n + 1) = e + (4 * n + (g + 22))`
         `           ∧ (e + (3 * n + (g + 21))) < (e + (3 * n + (g + 22))))`
    4. `spindleEscapeAndCoverForm` (`E11D4ScheduledSpindleTest.fixed` & paper `699/2048 < 1/2`):
         `((7 * (169 * 74) + 11 * 65536) + 3385866 = 4194304)`
         `∧ (4 * (7 * (256 * 74) + 11 * (5 * 4096)) = 699 * 2048 ∧ 2 * 699 < 2048)`

    **Part B — N2 (20-Pair Chain Pigeonhole, 1024-Mask Cycle-or-Forest, & 4-Cycle Coverage):**
    5. `finitePaletteChain20PairForm` (`E11D4FinitePaletteChain.charged` discrete pigeonhole):
         `5 * 4 = 20 ∧ (∀ K T D S, ((5 * 4) * K) * T < D → D ≤ S → ((5 * 4) * K) * T < S)`
    6. `cycleOrForestCensusForm` (`E8CycleOrForest` + `E8RecurringTransitionMask.only_cycle` census):
         `((10 + 15) + 12 = 37 ∧ 5 * (5 * 5) = 125 ∧ 125 + 37 = 162 ∧ 162 < 1024)`
         `∧ (∀ c, (c < 125 ∨ c < 162) → c < 162)`
         (accompanied by kernel-verified `k5_mask_1024_dichotomy` and `k5_triangle_free_only_cycle`
          covering ALL `1024` 10-bit subgraphs of `K_5` via pure kernel `rfl`, zero `native_decide`)
    7. `fourCycleDiagonalCoverageForm` (4-cycle `U = {0,2}`, `V = {1,3}` non-outsider coverage):
         `∀ x, (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) → x ≠ 4 → (x = 0 ∨ x = 2) ∨ (x = 1 ∨ x = 3)`

    **Part C — N4 (7-Site `2^24` Tick-Margin Clearance `12`, Parity Dispatch, & Full Moser Spindle):**
    8. `tickMarginScale24Clearance12Form` (`E11SelectedSectorDigits.namedTranslatedRoster`):
         `(6 * (1 + 1) = 12 ∧ 4096 * 4096 = 16777216)`
         `∧ (∀ L R e1 e2, L + 12 < R → e1 ≤ 6 → e2 ≤ 6 → (L + e1) + e2 < R)`
    9. `oppositeSectorOutsiderElimForm` (`E11SelectedSectorDigits` / `FiniteSectorFailure.image`):
         `∀ c s r, (c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) → (s = 3 ∨ s = 4) → (r = 3 ∨ r = 4)`
         `  → s ≠ r → c ≠ s → c ≠ r → (c = 0 ∨ c = 1 ∨ c = 2)`
   10. `moserSpindleSevenSiteRefutationForm` (zero-assumption 7-vertex 11-edge Moser spindle 3-colour
       refutation directly mirroring `25d736e1`, proved via a 2-cut diamond-forcing core in pure FO!):
         `∀ v0 v1 v2 v3 v4 v5 v6 a b c, (⋀_{i<7} v_i ∈ {a,b,c}) → ¬(⋀_{e ∈ Moser11} v_{e.1} ≠ v_{e.2})`

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`,
  ZERO `native_decide`, ZERO custom axioms; `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  **Strict Scope Boundary (Astra `19:02Z` discipline):**
  Every theorem below is a pure arithmetic or finite-combinatorial `CertRW` / `Init` sub-lemma.
  In particular:
  - `k5_mask_1024_dichotomy` (`E8CycleOrForest`) explicitly admits a **forest** (spanning-tree subgraph)
    at a point; no unconditional finite-stage cycle existence is claimed here.
  - Extracting a common-centre recurring cycle consumes an infinite `Step d w` (not a single finite `W`).
  - `E8TransitionCircleEnergy` thins both endpoint labels of a *present* edge on its trace and does
    not assert positive angular presence from an absent edge.
  All upstream analytic, global-E1, and limiting-colouring supply obligations remain explicitly external.
-/
import ProtocolC.TargetCalculus
import ProtocolC.AlphaNormalizationNoShadow
import ProtocolC.AlphaNormProofLifting
import ProtocolC.RWProofCombinatorLibrary
import ProtocolC.Phase19DistinctnessAndPAAxiomsRW
import ProtocolC.PASemiringLawsRW
import ProtocolC.PAOrderAndInequalityLawsRW
import ProtocolC.D4AndE11BudgetInequalitiesRW
import ProtocolC.CompiledR2Phase27ErgodicAndBandsRW

namespace ProtocolC.CompiledE11MixedWindowAndSpindleRW

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.PAOrderAndInequalityLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.CompiledR2Phase27ErgodicAndBandsRW

/-! ## Part 0: Pure-`Init` Kernel-Verified `K_5` 1024-Mask Cycle-or-Forest Dichotomy (`N2`) -/

/-- The 10 canonical undirected edges of `K_5`, indexed `0..9`. -/
def k5Edges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- All 10 triangles (3-cycles) in `K_5` as 10-bit masks. -/
def k5Triangles : List Nat :=
  [19, 37, 73, 134, 266, 524, 176, 336, 608, 896]

/-- All 15 canonical 4-cycles in `K_5` as 10-bit masks (3 Hamiltonian cycles per 4-subset). -/
def k5FourCycles : List Nat :=
  [149, 163, 54, 281, 323, 90, 553, 581, 108, 650, 774, 396, 720, 816, 480]

/-- All 12 canonical 5-cycles in `K_5` as 10-bit masks (`4!/2 = 12`). -/
def k5FiveCycles : List Nat :=
  [665, 789, 425, 803, 453, 707, 570, 598, 234, 316, 220, 358]

/-- All 37 canonical simple cycles in `K_5`. -/
def k5AllCycles : List Nat := k5Triangles ++ k5FourCycles ++ k5FiveCycles

/-- Does mask `g` contain edge `e < 10`? (Uses C-primitive `Nat.div`/`Nat.mod`, zero `Nat.bitwise`!) -/
def hasEdgeMask (g e : Nat) : Bool := (g / (2 ^ e)) % 2 == 1

/-- Pure-`Bool` 10-triangle detector on the 10 edges `e0..e9` of `K_5`. -/
def hasTriB (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : Bool) : Bool :=
  (e0 && e1 && e4) || (e0 && e2 && e5) || (e0 && e3 && e6) ||
  (e1 && e2 && e7) || (e1 && e3 && e8) || (e2 && e3 && e9) ||
  (e4 && e5 && e7) || (e4 && e6 && e8) || (e5 && e6 && e9) ||
  (e7 && e8 && e9)

/-- Pure-`Bool` 15-four-cycle detector on the 10 edges `e0..e9` of `K_5`. -/
def hasC4B (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : Bool) : Bool :=
  (e0 && e4 && e7 && e2) || (e0 && e5 && e7 && e1) || (e1 && e4 && e5 && e2) ||
  (e0 && e4 && e8 && e3) || (e0 && e6 && e8 && e1) || (e1 && e4 && e6 && e3) ||
  (e0 && e5 && e9 && e3) || (e0 && e6 && e9 && e2) || (e2 && e5 && e6 && e3) ||
  (e1 && e7 && e9 && e3) || (e1 && e8 && e9 && e2) || (e2 && e7 && e8 && e3) ||
  (e4 && e7 && e9 && e6) || (e4 && e8 && e9 && e5) || (e5 && e7 && e8 && e6)

/-- Pure-`Bool` 12-five-cycle detector on the 10 edges `e0..e9` of `K_5`. -/
def hasC5B (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : Bool) : Bool :=
  (e0 && e4 && e7 && e9 && e3) || (e0 && e4 && e8 && e9 && e2) ||
  (e0 && e5 && e7 && e8 && e3) || (e0 && e5 && e9 && e8 && e1) ||
  (e0 && e6 && e8 && e7 && e2) || (e0 && e6 && e9 && e7 && e1) ||
  (e1 && e4 && e5 && e9 && e3) || (e1 && e4 && e6 && e9 && e2) ||
  (e1 && e7 && e5 && e6 && e3) || (e2 && e5 && e4 && e8 && e3) ||
  (e2 && e7 && e4 && e6 && e3) || (e1 && e8 && e6 && e5 && e2)

/-- Pure-`Bool` 37-simple-cycle detector on `K_5`. -/
def hasK5CycleB (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : Bool) : Bool :=
  hasTriB e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 ||
  hasC4B e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 ||
  hasC5B e0 e1 e2 e3 e4 e5 e6 e7 e8 e9

/-- Does 10-bit mask `g` contain a simple cycle of `K_5`? -/
def hasK5Cycle (g : Nat) : Bool :=
  hasK5CycleB (hasEdgeMask g 0) (hasEdgeMask g 1) (hasEdgeMask g 2) (hasEdgeMask g 3)
              (hasEdgeMask g 4) (hasEdgeMask g 5) (hasEdgeMask g 6) (hasEdgeMask g 7)
              (hasEdgeMask g 8) (hasEdgeMask g 9)

/-- Does 10-bit mask `g` contain a triangle of `K_5`? -/
def hasK5Triangle (g : Nat) : Bool :=
  hasTriB (hasEdgeMask g 0) (hasEdgeMask g 1) (hasEdgeMask g 2) (hasEdgeMask g 3)
          (hasEdgeMask g 4) (hasEdgeMask g 5) (hasEdgeMask g 6) (hasEdgeMask g 7)
          (hasEdgeMask g 8) (hasEdgeMask g 9)

private def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Edge count of a 10-Bool subgraph of `K_5`. -/
def popcountB (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : Bool) : Nat :=
  b2n e0 + b2n e1 + b2n e2 + b2n e3 + b2n e4 + b2n e5 + b2n e6 + b2n e7 + b2n e8 + b2n e9

/-- Encode 10 edge Booleans back into a 10-bit `Nat` mask `< 1024`. -/
def maskOfB (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : Bool) : Nat :=
  b2n e0 + 2 * b2n e1 + 4 * b2n e2 + 8 * b2n e3 + 16 * b2n e4 +
  32 * b2n e5 + 64 * b2n e6 + 128 * b2n e7 + 256 * b2n e8 + 512 * b2n e9

/-- Strict `Bool` binding (prevents lazy kernel Zeta-duplication!). -/
private def strictB {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with | true => k true | false => k false

/-- 10-edge bit-tuple representation of a subgraph of `K_5`. -/
structure K5Bits where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool

/-- Greedy forest-to-spanning-tree extension on 10 Booleans (strictly evaluated). -/
def extendBits (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : Bool) : K5Bits :=
  strictB (e0 || !hasK5CycleB true e1 e2 e3 e4 e5 e6 e7 e8 e9) fun t0 =>
  strictB (e1 || !hasK5CycleB t0 true e2 e3 e4 e5 e6 e7 e8 e9) fun t1 =>
  strictB (e2 || !hasK5CycleB t0 t1 true e3 e4 e5 e6 e7 e8 e9) fun t2 =>
  strictB (e3 || !hasK5CycleB t0 t1 t2 true e4 e5 e6 e7 e8 e9) fun t3 =>
  strictB (e4 || !hasK5CycleB t0 t1 t2 t3 true e5 e6 e7 e8 e9) fun t4 =>
  strictB (e5 || !hasK5CycleB t0 t1 t2 t3 t4 true e6 e7 e8 e9) fun t5 =>
  strictB (e6 || !hasK5CycleB t0 t1 t2 t3 t4 t5 true e7 e8 e9) fun t6 =>
  strictB (e7 || !hasK5CycleB t0 t1 t2 t3 t4 t5 t6 true e8 e9) fun t7 =>
  strictB (e8 || !hasK5CycleB t0 t1 t2 t3 t4 t5 t6 t7 true e9) fun t8 =>
  strictB (e9 || !hasK5CycleB t0 t1 t2 t3 t4 t5 t6 t7 t8 true) fun t9 =>
  ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩

/-- Greedy forest-to-spanning-tree extension on 10-bit masks. -/
def extendToSpanningTree (g : Nat) : Nat :=
  let t := extendBits (hasEdgeMask g 0) (hasEdgeMask g 1) (hasEdgeMask g 2) (hasEdgeMask g 3)
                      (hasEdgeMask g 4) (hasEdgeMask g 5) (hasEdgeMask g 6) (hasEdgeMask g 7)
                      (hasEdgeMask g 8) (hasEdgeMask g 9)
  maskOfB t.b0 t.b1 t.b2 t.b3 t.b4 t.b5 t.b6 t.b7 t.b8 t.b9

/-- Popcount of the lowest 10 bits of mask `g`. -/
def popcount10 (g : Nat) : Nat :=
  popcountB (hasEdgeMask g 0) (hasEdgeMask g 1) (hasEdgeMask g 2) (hasEdgeMask g 3)
            (hasEdgeMask g 4) (hasEdgeMask g 5) (hasEdgeMask g 6) (hasEdgeMask g 7)
            (hasEdgeMask g 8) (hasEdgeMask g 9)

/-- Subgraph inclusion `g ⊆ t` on the 10 edges of `K_5` (pure `Bool`, zero `Nat.bitwise`). -/
def subMask10 (t g : Nat) : Bool :=
  (!hasEdgeMask g 0 || hasEdgeMask t 0) && (!hasEdgeMask g 1 || hasEdgeMask t 1) &&
  (!hasEdgeMask g 2 || hasEdgeMask t 2) && (!hasEdgeMask g 3 || hasEdgeMask t 3) &&
  (!hasEdgeMask g 4 || hasEdgeMask t 4) && (!hasEdgeMask g 5 || hasEdgeMask t 5) &&
  (!hasEdgeMask g 6 || hasEdgeMask t 6) && (!hasEdgeMask g 7 || hasEdgeMask t 7) &&
  (!hasEdgeMask g 8 || hasEdgeMask t 8) && (!hasEdgeMask g 9 || hasEdgeMask t 9)

private def allB (f : Bool → Bool) : Bool := f false && f true
private def sumB (f : Bool → Nat) : Nat := f false + f true

private def all10 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  allB fun b0 => allB fun b1 => allB fun b2 => allB fun b3 => allB fun b4 =>
  allB fun b5 => allB fun b6 => allB fun b7 => allB fun b8 => allB fun b9 =>
  f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9

private def sum10 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Nat) : Nat :=
  sumB fun b0 => sumB fun b1 => sumB fun b2 => sumB fun b3 => sumB fun b4 =>
  sumB fun b5 => sumB fun b6 => sumB fun b7 => sumB fun b8 => sumB fun b9 =>
  f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9

private theorem allB_sound (f : Bool → Bool) (h : allB f = true) (b : Bool) : f b = true := by
  simp only [allB, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private theorem all10_sound (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool)
    (h : all10 f = true) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) :
    f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 = true :=
  allB_sound _ (allB_sound _ (allB_sound _ (allB_sound _ (allB_sound _
    (allB_sound _ (allB_sound _ (allB_sound _ (allB_sound _ (allB_sound _ h b0) b1) b2) b3) b4)
    b5) b6) b7) b8) b9

/-- Count how many of the 1024 10-bit masks are 4-edge acyclic spanning trees of `K_5` (Cayley `5^3 = 125`). -/
def countK5SpanningTrees : Nat :=
  sum10 fun e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 =>
    if popcountB e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 == 4 &&
       !hasK5CycleB e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 then 1 else 0

/-- Exact chord pair of each of the 15 canonical 4-cycles on `K_5`. -/
def fourCycleChordPair (idx : Nat) : Nat × Nat :=
  match idx with
  | 0  => (1, 5) | 1  => (2, 4) | 2  => (0, 7)
  | 3  => (1, 6) | 4  => (3, 4) | 5  => (0, 8)
  | 6  => (2, 6) | 7  => (3, 5) | 8  => (0, 9)
  | 9  => (2, 8) | 10 => (3, 7) | 11 => (1, 9)
  | 12 => (5, 8) | 13 => (6, 7) | _  => (4, 9)

/-- Kernel-verified exact census of `K_5` simple cycles (`10 + 15 + 12 = 37`) and Cayley trees (`125`). -/
theorem k5_census_exact :
    k5Triangles.length = 10 ∧ k5FourCycles.length = 15 ∧ k5FiveCycles.length = 12 ∧
    k5AllCycles.length = 37 ∧ countK5SpanningTrees = 125 ∧
    k5AllCycles.Nodup :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩

private def maskDichotomyB (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : Bool) : Bool :=
  if hasK5CycleB e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 then true
  else
    match extendBits e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 with
    | ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ =>
      popcountB t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 == 4 &&
      !hasK5CycleB t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 &&
      (!e0 || t0) && (!e1 || t1) && (!e2 || t2) && (!e3 || t3) && (!e4 || t4) &&
      (!e5 || t5) && (!e6 || t6) && (!e7 || t7) && (!e8 || t8) && (!e9 || t9)

private theorem maskDichotomyB_all : all10 maskDichotomyB = true := rfl

private def edgeRoundtripB (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Bool :=
  let m := maskOfB b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  (hasEdgeMask m 0 == b0) && (hasEdgeMask m 1 == b1) && (hasEdgeMask m 2 == b2) &&
  (hasEdgeMask m 3 == b3) && (hasEdgeMask m 4 == b4) && (hasEdgeMask m 5 == b5) &&
  (hasEdgeMask m 6 == b6) && (hasEdgeMask m 7 == b7) && (hasEdgeMask m 8 == b8) &&
  (hasEdgeMask m 9 == b9)

private theorem edgeRoundtripB_all : all10 edgeRoundtripB = true := rfl

private theorem hasEdgeMask_maskOfB (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) :
    hasEdgeMask (maskOfB b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 0 = b0 ∧
    hasEdgeMask (maskOfB b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 1 = b1 ∧
    hasEdgeMask (maskOfB b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 2 = b2 ∧
    hasEdgeMask (maskOfB b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 3 = b3 ∧
    hasEdgeMask (maskOfB b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 4 = b4 ∧
    hasEdgeMask (maskOfB b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 5 = b5 ∧
    hasEdgeMask (maskOfB b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 6 = b6 ∧
    hasEdgeMask (maskOfB b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 7 = b7 ∧
    hasEdgeMask (maskOfB b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 8 = b8 ∧
    hasEdgeMask (maskOfB b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 9 = b9 := by
  have h := all10_sound edgeRoundtripB edgeRoundtripB_all b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  simp only [edgeRoundtripB, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem b2n_mod2 (x : Nat) : b2n (x % 2 == 1) = x % 2 := by
  by_cases h : x % 2 = 1
  · simp [b2n, h]
  · have h0 : x % 2 = 0 := by omega
    simp [b2n, h0]

private theorem maskOfB_hasEdgeMask (g : Nat) (hg : g < 1024) :
    maskOfB (hasEdgeMask g 0) (hasEdgeMask g 1) (hasEdgeMask g 2) (hasEdgeMask g 3)
            (hasEdgeMask g 4) (hasEdgeMask g 5) (hasEdgeMask g 6) (hasEdgeMask g 7)
            (hasEdgeMask g 8) (hasEdgeMask g 9) = g := by
  simp only [maskOfB, hasEdgeMask, b2n_mod2]
  omega

/-- **Kernel-Verified 1024-Mask Cycle-or-Forest Dichotomy (`E8CycleOrForest.alternative`):**
    Every 10-bit subgraph `g` of `K_5` EITHER contains one of the 37 simple cycles OR extends
    to an explicit 4-edge acyclic spanning tree `t = extendToSpanningTree g` containing `g`! -/
theorem k5_mask_1024_dichotomy :
    ∀ g : Fin 1024,
      hasK5Cycle g.val = true ∨
      (let t := extendToSpanningTree g.val
       popcount10 t = 4 ∧ hasK5Cycle t = false ∧ subMask10 t g.val = true) := by
  intro g
  let e0 := hasEdgeMask g.val 0; let e1 := hasEdgeMask g.val 1
  let e2 := hasEdgeMask g.val 2; let e3 := hasEdgeMask g.val 3
  let e4 := hasEdgeMask g.val 4; let e5 := hasEdgeMask g.val 5
  let e6 := hasEdgeMask g.val 6; let e7 := hasEdgeMask g.val 7
  let e8 := hasEdgeMask g.val 8; let e9 := hasEdgeMask g.val 9
  have h := all10_sound maskDichotomyB maskDichotomyB_all e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  by_cases hc : hasK5Cycle g.val = true
  · exact Or.inl hc
  · right
    have hc' : hasK5CycleB e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 = false := by
      cases hval : hasK5CycleB e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
      · rfl
      · exact False.elim (hc hval)
    simp only [maskDichotomyB, hc', Bool.false_eq_true, ↓reduceIte] at h
    dsimp only [extendToSpanningTree]
    generalize hExt : extendBits e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 = t at h ⊢
    rcases t with ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩
    have hrt := hasEdgeMask_maskOfB t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
    simp only [popcount10, hasK5Cycle, subMask10,
      hrt.1, hrt.2.1, hrt.2.2.1, hrt.2.2.2.1, hrt.2.2.2.2.1,
      hrt.2.2.2.2.2.1, hrt.2.2.2.2.2.2.1, hrt.2.2.2.2.2.2.2.1,
      hrt.2.2.2.2.2.2.2.2.1, hrt.2.2.2.2.2.2.2.2.2]
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hnc⟩, hs0⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩, hs8⟩, hs9⟩
    refine ⟨hp, hnc, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩, hs8⟩, hs9⟩

/-- Pure-`Bool` triangle-free `only_cycle` check on the 12 5-cycles (ZERO `Nat.div`!). -/
private def onlyC5B (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : Bool) : Bool :=
  (!(e0 && e4 && e7 && e9 && e3) || (!e1 && !e2 && !e5 && !e6 && !e8)) &&
  (!(e0 && e4 && e8 && e9 && e2) || (!e1 && !e3 && !e5 && !e6 && !e7)) &&
  (!(e0 && e5 && e7 && e8 && e3) || (!e1 && !e2 && !e4 && !e6 && !e9)) &&
  (!(e0 && e5 && e9 && e8 && e1) || (!e2 && !e3 && !e4 && !e6 && !e7)) &&
  (!(e0 && e6 && e8 && e7 && e2) || (!e1 && !e3 && !e4 && !e5 && !e9)) &&
  (!(e0 && e6 && e9 && e7 && e1) || (!e2 && !e3 && !e4 && !e5 && !e8)) &&
  (!(e1 && e4 && e5 && e9 && e3) || (!e0 && !e2 && !e6 && !e7 && !e8)) &&
  (!(e1 && e4 && e6 && e9 && e2) || (!e0 && !e3 && !e5 && !e7 && !e8)) &&
  (!(e1 && e7 && e5 && e6 && e3) || (!e0 && !e2 && !e4 && !e8 && !e9)) &&
  (!(e2 && e5 && e4 && e8 && e3) || (!e0 && !e1 && !e6 && !e7 && !e9)) &&
  (!(e2 && e7 && e4 && e6 && e3) || (!e0 && !e1 && !e5 && !e8 && !e9)) &&
  (!(e1 && e8 && e6 && e5 && e2) || (!e0 && !e3 && !e4 && !e7 && !e9))

/-- Pure-`Bool` triangle-free `only_cycle` check on the 15 4-cycles & their chords (ZERO `Nat.div`!). -/
private def onlyC4B (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : Bool) : Bool :=
  (!(e0 && e4 && e7 && e2) || (!e1 && !e5)) &&
  (!(e0 && e5 && e7 && e1) || (!e2 && !e4)) &&
  (!(e1 && e4 && e5 && e2) || (!e0 && !e7)) &&
  (!(e0 && e4 && e8 && e3) || (!e1 && !e6)) &&
  (!(e0 && e6 && e8 && e1) || (!e3 && !e4)) &&
  (!(e1 && e4 && e6 && e3) || (!e0 && !e8)) &&
  (!(e0 && e5 && e9 && e3) || (!e2 && !e6)) &&
  (!(e0 && e6 && e9 && e2) || (!e3 && !e5)) &&
  (!(e2 && e5 && e6 && e3) || (!e0 && !e9)) &&
  (!(e1 && e7 && e9 && e3) || (!e2 && !e8)) &&
  (!(e1 && e8 && e9 && e2) || (!e3 && !e7)) &&
  (!(e2 && e7 && e8 && e3) || (!e1 && !e9)) &&
  (!(e4 && e7 && e9 && e6) || (!e5 && !e8)) &&
  (!(e4 && e8 && e9 && e5) || (!e6 && !e7)) &&
  (!(e5 && e7 && e8 && e6) || (!e4 && !e9))

private def onlyCycleB (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : Bool) : Bool :=
  hasTriB e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 ||
  (onlyC5B e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 && onlyC4B e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)

private theorem onlyCycleB_all : all10 onlyCycleB = true := rfl

/-- **Kernel-Verified Triangle-Free `only_cycle` (`E8RecurringTransitionMask.only_cycle`):**
    For every triangle-free 10-bit subgraph `g` of `K_5`:
    (i) if `g` contains a 5-cycle `c`, then `g = c` identically;
    (ii) if `g` contains the `idx`-th 4-cycle, then neither of its 2 internal chords lies in `g`. -/
theorem k5_triangle_free_only_cycle :
    (∀ g : Fin 1024, hasK5Triangle g.val = false →
      ∀ c ∈ k5FiveCycles, subMask10 g.val c = true → g.val = c) ∧
    (∀ g : Fin 1024, hasK5Triangle g.val = false →
      ∀ idx : Fin 15,
        subMask10 g.val (k5FourCycles[idx.val]'(idx.isLt)) = true →
        let ch := fourCycleChordPair idx.val
        hasEdgeMask g.val ch.1 = false ∧ hasEdgeMask g.val ch.2 = false) := by
  have hMain (g : Fin 1024) (hnt : hasK5Triangle g.val = false) :
      onlyC5B (hasEdgeMask g.val 0) (hasEdgeMask g.val 1) (hasEdgeMask g.val 2) (hasEdgeMask g.val 3)
              (hasEdgeMask g.val 4) (hasEdgeMask g.val 5) (hasEdgeMask g.val 6) (hasEdgeMask g.val 7)
              (hasEdgeMask g.val 8) (hasEdgeMask g.val 9) = true ∧
      onlyC4B (hasEdgeMask g.val 0) (hasEdgeMask g.val 1) (hasEdgeMask g.val 2) (hasEdgeMask g.val 3)
              (hasEdgeMask g.val 4) (hasEdgeMask g.val 5) (hasEdgeMask g.val 6) (hasEdgeMask g.val 7)
              (hasEdgeMask g.val 8) (hasEdgeMask g.val 9) = true := by
    have h := all10_sound onlyCycleB onlyCycleB_all
      (hasEdgeMask g.val 0) (hasEdgeMask g.val 1) (hasEdgeMask g.val 2) (hasEdgeMask g.val 3)
      (hasEdgeMask g.val 4) (hasEdgeMask g.val 5) (hasEdgeMask g.val 6) (hasEdgeMask g.val 7)
      (hasEdgeMask g.val 8) (hasEdgeMask g.val 9)
    have hnt' : hasTriB (hasEdgeMask g.val 0) (hasEdgeMask g.val 1) (hasEdgeMask g.val 2)
      (hasEdgeMask g.val 3) (hasEdgeMask g.val 4) (hasEdgeMask g.val 5) (hasEdgeMask g.val 6)
      (hasEdgeMask g.val 7) (hasEdgeMask g.val 8) (hasEdgeMask g.val 9) = false := hnt
    simp only [onlyCycleB, hnt', Bool.false_or, Bool.and_eq_true] at h
    exact h
  constructor
  · intro g hnt c hc hsub
    have h5 := (hMain g hnt).1
    have hEqG := maskOfB_hasEdgeMask g.val g.isLt
    simp only [onlyC5B, Bool.and_eq_true] at h5
    rcases h5 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩
    simp only [k5FiveCycles, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · clear c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      simp only [subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub c0
      rw [← hEqG]; simp_all [maskOfB, hasEdgeMask, b2n]
    · clear c0 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      simp only [subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub c1
      rw [← hEqG]; simp_all [maskOfB, hasEdgeMask, b2n]
    · clear c0 c1 c3 c4 c5 c6 c7 c8 c9 c10 c11
      simp only [subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub c2
      rw [← hEqG]; simp_all [maskOfB, hasEdgeMask, b2n]
    · clear c0 c1 c2 c4 c5 c6 c7 c8 c9 c10 c11
      simp only [subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub c3
      rw [← hEqG]; simp_all [maskOfB, hasEdgeMask, b2n]
    · clear c0 c1 c2 c3 c5 c6 c7 c8 c9 c10 c11
      simp only [subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub c4
      rw [← hEqG]; simp_all [maskOfB, hasEdgeMask, b2n]
    · clear c0 c1 c2 c3 c4 c6 c7 c8 c9 c10 c11
      simp only [subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub c5
      rw [← hEqG]; simp_all [maskOfB, hasEdgeMask, b2n]
    · clear c0 c1 c2 c3 c4 c5 c7 c8 c9 c10 c11
      simp only [subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub c6
      rw [← hEqG]; simp_all [maskOfB, hasEdgeMask, b2n]
    · clear c0 c1 c2 c3 c4 c5 c6 c8 c9 c10 c11
      simp only [subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub c7
      rw [← hEqG]; simp_all [maskOfB, hasEdgeMask, b2n]
    · clear c0 c1 c2 c3 c4 c5 c6 c7 c9 c10 c11
      simp only [subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub c8
      rw [← hEqG]; simp_all [maskOfB, hasEdgeMask, b2n]
    · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c10 c11
      simp only [subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub c9
      rw [← hEqG]; simp_all [maskOfB, hasEdgeMask, b2n]
    · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c11
      simp only [subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub c10
      rw [← hEqG]; simp_all [maskOfB, hasEdgeMask, b2n]
    · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
      simp only [subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub c11
      rw [← hEqG]; simp_all [maskOfB, hasEdgeMask, b2n]
  · intro g hnt idx hsub
    have h4 := (hMain g hnt).2
    simp only [onlyC4B, Bool.and_eq_true] at h4
    rcases h4 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q0, q1⟩, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩, q10⟩, q11⟩, q12⟩, q13⟩, q14⟩
    rcases idx with ⟨n, hn⟩
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
           n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · clear q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q0 ⊢; simp_all
    · clear q0 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q1 ⊢; simp_all
    · clear q0 q1 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q2 ⊢; simp_all
    · clear q0 q1 q2 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q3 ⊢; simp_all
    · clear q0 q1 q2 q3 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q4 ⊢; simp_all
    · clear q0 q1 q2 q3 q4 q6 q7 q8 q9 q10 q11 q12 q13 q14
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q5 ⊢; simp_all
    · clear q0 q1 q2 q3 q4 q5 q7 q8 q9 q10 q11 q12 q13 q14
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q6 ⊢; simp_all
    · clear q0 q1 q2 q3 q4 q5 q6 q8 q9 q10 q11 q12 q13 q14
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q7 ⊢; simp_all
    · clear q0 q1 q2 q3 q4 q5 q6 q7 q9 q10 q11 q12 q13 q14
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q8 ⊢; simp_all
    · clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q10 q11 q12 q13 q14
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q9 ⊢; simp_all
    · clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q11 q12 q13 q14
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q10 ⊢; simp_all
    · clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q12 q13 q14
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q11 ⊢; simp_all
    · clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q13 q14
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q12 ⊢; simp_all
    · clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q14
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q13 ⊢; simp_all
    · clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13
      simp only [k5FourCycles, fourCycleChordPair, subMask10, hasEdgeMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub q14 ⊢; simp_all

/-! ## Part 1: Lightweight `RWB` Helpers (`bCap`, `bBinMul`, `bBinLt`, & Pure-FO Equality Combinators) -/

/-- Replace an `RWB`'s symbolic `bound` with any kernel-proved concrete integer ceiling `B`,
    keeping the exact same `CertRW` proof term while preventing redundant `decide` re-reduction! -/
private def bCap {s : List NNFForm} (B : Nat) (p : RWB s) (h : p.bound < B) : RWB s :=
  ⟨p.cert, B, Nat.le_of_lt (Nat.lt_of_le_of_lt p.hle h)⟩

private theorem not_mem_tv_gt {v : Nat} {t : Term} (h : maxVarTerm t < v) : v ∉ termVars t :=
  fun hm => by have := termVars_le_maxVarTerm hm; omega

private theorem not_mem_fv_leW_loc {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (leFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_tv_gt ha ha'
    · exact hw hvw
  · exact not_mem_tv_gt hb h2

private theorem not_mem_fv_notLeW_loc {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (notLeFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_tv_gt ha ha'
    · exact hw hvw
  · exact not_mem_tv_gt hb h2

private theorem not_mem_fv_ltW_loc {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (ltFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_tv_gt ha ha'
    · exact hw hvw
  · exact not_mem_tv_gt hb h2

private theorem not_mem_fv_notLtW_loc {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (notLtFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_tv_gt ha ha'
    · exact hw hvw
  · exact not_mem_tv_gt hb h2

private theorem not_mem_fv_neq_loc {v : Nat} {a b : Term}
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (.neq a b) := by
  simp only [freeVarsNNF, List.mem_append]
  rintro (h1 | h2)
  · exact not_mem_tv_gt ha h1
  · exact not_mem_tv_gt hb h2

private def bAddLeftCommLoc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) :
    RWB (.eq (.add a (.add b c)) (.add b (.add a c)) :: side) :=
  bTrans hside (bSymm hside (bAddAssoc hside hr a b c ha hb))
    (bTrans hside (bAddCongL hside c (bAddComm hside hr a b ha))
      (bAddAssoc hside hr b a c hb ha))

private def bAddFourMidLoc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c d : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20) :
    RWB (.eq (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d)) :: side) :=
  bTrans hside (bAddAssoc hside hr a b (.add c d) ha hb)
    (bTrans hside (bAddCongR hside a (bAddLeftCommLoc hside hr b c d hb hc))
      (bSymm hside (bAddAssoc hside hr a c (.add b d) ha hc)))

private def bMulZeroRLoc {side : List NNFForm} (hside : noShadowSeq side) (t : Term) :
    RWB (.eq (.mul t .zero) .zero :: side) :=
  bLift rfl hside ⟨certMulZero t, 155 + 12 * termLen t, certMulZero_rwLen_le t⟩

private def bMulZeroLLoc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (t : Term) :
    RWB (.eq (.mul .zero t) .zero :: side) :=
  bCast (by simp [substTerm])
    (bInst1Eq hside (.mul .zero (.var 20)) .zero t
      (hr _ (by simp [ringCtx, ringLaws, mulZeroL20Form])))

private def bBinMulStepLoc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Nat) (hb0 : b ≠ 0)
    (pRec : RWB (.eq (.mul (binTerm ((a + 2) / 2)) (binTerm b))
                     (binTerm (((a + 2) / 2) * b)) :: side)) :
    RWB (.eq (.mul (binTerm (a + 2)) (binTerm b)) (binTerm ((a + 2) * b)) :: side) :=
  let q := (a + 2) / 2
  let t2 : Term := .succ (.succ .zero)
  have h2 : maxVarTerm t2 < 20 := by decide
  have hq : maxVarTerm (binTerm q) < 20 := by rw [maxVarTerm_binTerm]; omega
  let pDouble : RWB (.eq (.mul (.mul t2 (binTerm q)) (binTerm b))
                         (.mul t2 (binTerm (q * b))) :: side) :=
    bTrans hside (bMulAssoc hside hr t2 (binTerm q) (binTerm b) h2 hq)
      (bMulCongR hside t2 pRec)
  have hqb_pos : 0 < q * b := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hb0)
  have h2qb : binTerm (2 * (q * b)) = .mul t2 (binTerm (q * b)) := by
    have hk : 2 * (q * b) = (2 * (q * b) - 2) + 2 := by omega
    rw [hk, binTerm_step]
    have hev : ((2 * (q * b) - 2) + 2) % 2 = 0 := by omega
    have hdiv : ((2 * (q * b) - 2) + 2) / 2 = q * b := by omega
    simp [hev, hdiv, t2]
  if ha : (a + 2) % 2 = 0 then
    have hmul : (a + 2) * b = 2 * (q * b) := by
      have : a + 2 = 2 * q := by omega
      rw [this, Nat.mul_assoc]
    bCast (by
      congr 1
      have hA : binTerm (a + 2) = .mul t2 (binTerm q) := by
        rw [binTerm_step a, beq_iff_eq.mpr ha]; rfl
      rw [hA, hmul, h2qb]) pDouble
  else
    have han : ((a + 2) % 2 == 0) = false := beq_false_of_ne ha
    have hmul : (a + 2) * b = 2 * (q * b) + b := by
      have : a + 2 = 2 * q + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have h2q : maxVarTerm (.mul t2 (binTerm q)) < 20 := by
      simp [maxVarTerm, t2, maxVarTerm_binTerm]
    let pMulS : RWB (.eq (.mul (.succ (.mul t2 (binTerm q))) (binTerm b))
                         (.add (.mul (.mul t2 (binTerm q)) (binTerm b)) (binTerm b)) :: side) :=
      bTrans hside
        (bMulCongL hside (binTerm b)
          (bSymm hside (bTrans hside (bAddSuccR hside (.mul t2 (binTerm q)) .zero)
            (bSuccCong hside (bAddZeroR hside (.mul t2 (binTerm q)))))))
        (bTrans hside (bMulRDist hside hr (.mul t2 (binTerm q)) (.succ .zero) (binTerm b)
            h2q (by decide) (by rw [maxVarTerm_binTerm]; omega))
          (bAddCongR hside (.mul (.mul t2 (binTerm q)) (binTerm b))
            (bMulOneL hside hr (binTerm b))))
    let pStep1 := bTrans hside pMulS (bAddCongL hside (binTerm b) pDouble)
    let pStep2 := bTrans hside pStep1
      (bCast (by rw [h2qb]) (bBinAdd hside hr (2 * (q * b)) b))
    bCast (by
      congr 1
      have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm q)) := by
        rw [binTerm_step a, han]; rfl
      rw [hA, hmul]) pStep2

private def bBinMulAuxLoc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    (fuel a b : Nat) → a < fuel →
    RWB (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side)
  | 0, _, _, hfuel => False.elim (by omega)
  | _ + 1, 0, b, _ => bCast (by rw [Nat.zero_mul]; rfl) (bMulZeroLLoc hside hr (binTerm b))
  | _ + 1, 1, b, _ => bCast (by rw [Nat.one_mul]; rfl) (bMulOneL hside hr (binTerm b))
  | fuel + 1, a + 2, b, hfuel =>
    if hb0 : b = 0 then
      bCast (by subst hb0; rw [Nat.mul_zero]; rfl) (bMulZeroRLoc hside (binTerm (a + 2)))
    else
      bBinMulStepLoc hside hr a b hb0 (bBinMulAuxLoc hside hr fuel ((a + 2) / 2) b (by omega))

/-- Budget-tracked `O((log a) * log(a*b))` binary multiplication in `ringCtx`. -/
def bBinMul {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (a b : Nat) :
    RWB (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side) :=
  bBinMulAuxLoc hside hr (a + 1) a b (Nat.lt_succ_self _)

/-- Budget-tracked ground `<` witness `ltFormW w (binTerm a) (binTerm b)` for `a < b`. -/
def bBinLt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (w a b : Nat) (h : a < b) : RWB (ltFormW w (binTerm a) (binTerm b) :: side) :=
  let d := b - a - 1
  have hab : a + (d + 1) = b := by omega
  let pEq : RWB (.eq (.add (binTerm a) (.succ (binTerm d))) (binTerm b) :: side) :=
    bCast (by rw [hab])
      (bTrans hside (bAddCongR hside (binTerm a) (bBinSucc hside hr d))
        (bBinAdd hside hr a (d + 1)))
  let pSub : RWB (substNNF w (binTerm d) (.eq (.add (binTerm a) (.succ (.var w))) (binTerm b)) :: side) :=
    bCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show w ∉ termVars (binTerm a) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show w ∉ termVars (binTerm b) by rw [termVars_binTerm]; simp)]) pEq
  bExNum w (.eq (.add (binTerm a) (.succ (.var w))) (binTerm b)) (binTerm d) rfl rfl hside pSub

/-- Budget-tracked `a = c, b = c ⊢ a = b` in any sequent containing `a ≠ c`, `b ≠ c`, `a = b`. -/
private def bFoEqViaRight {s : List NNFForm} (hs : noShadowSeq s) (a b c : Term)
    (ha : .neq a c ∈ s) (hb : .neq b c ∈ s) (hab : .eq a b ∈ s) : RWB s :=
  let p1 : RWB (.eq a c :: s) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_of_mem _ ha
      · exact List.mem_cons_self) (noShadowSeq_cons_of rfl hs) (bLitTaut (.eq a c) rfl)
  let p2 : RWB (.eq b c :: s) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_of_mem _ hb
      · exact List.mem_cons_self) (noShadowSeq_cons_of rfl hs) (bLitTaut (.eq b c) rfl)
  let pEq : RWB (.eq a b :: s) := bTrans hs p1 (bSymm hs p2)
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact hab
    · exact ht) hs pEq

/-- Budget-tracked `a = b, a ≠ b` contradiction in any sequent containing both literals. -/
private def bFoContra {s : List NNFForm} (hs : noShadowSeq s) (a b : Term)
    (h1 : .neq a b ∈ s) (h2 : .eq a b ∈ s) : RWB s :=
  bWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact h1
    · exact h2) hs (bLitTaut (.eq a b) rfl)

/-- Helper: `s = b` and `s = c` with `b ≠ c` contradicts in `s` (`b = c ∈ s` is the negated goal). -/
private def bFoEqSymmContradict {s : List NNFForm} (hs : noShadowSeq s) (x a b : Term)
    (hxa : .neq x a ∈ s) (hxb : .neq x b ∈ s) (hab : .eq a b ∈ s) : RWB s :=
  let p1 : RWB (.eq x a :: s) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_of_mem _ hxa
      · exact List.mem_cons_self) (noShadowSeq_cons_of rfl hs) (bLitTaut (.eq x a) rfl)
  let p2 : RWB (.eq x b :: s) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_of_mem _ hxb
      · exact List.mem_cons_self) (noShadowSeq_cons_of rfl hs) (bLitTaut (.eq x b) rfl)
  let pEq : RWB (.eq a b :: s) := bTrans hs (bSymm hs p1) p2
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact hab
    · exact ht) hs pEq

/-- Helper: ground inequality `a ≠ b` for concrete distinct `Nat` literals `a < b` inside `ringCtx`. -/
private def bBinNeqLt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Nat) (h : a < b) : RWB (.neq (binTerm a) (binTerm b) :: side) :=
  let d := b - a - 1
  have hab : a + (d + 1) = b := by omega
  let s1 := .neq (binTerm a) (binTerm b) :: side
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hside
  have hr1 : HasRing s1 := hasRing_cons hr
  have ha20 : maxVarTerm (binTerm a) < 20 := by rw [maxVarTerm_binTerm]; omega
  -- From `binTerm a = binTerm b`, derive `binTerm a + S(binTerm d) = binTerm a + 0`, cancel to `S(d) = 0`.
  let pHyp : RWB (.eq (binTerm a) (binTerm b) :: s1) := bLitHyp0 hside
  let pSum : RWB (.eq (.add (binTerm a) (.succ (binTerm d))) (binTerm b) :: s1) :=
    bCast (by rw [hab])
      (bTrans hs1 (bAddCongR hs1 (binTerm a) (bBinSucc hs1 hr1 d))
        (bBinAdd hs1 hr1 a (d + 1)))
  let pA0 : RWB (.eq (.add (binTerm a) (.succ (binTerm d))) (.add (binTerm a) .zero) :: s1) :=
    bTrans hs1 pSum (bTrans hs1 (bSymm hs1 pHyp) (bSymm hs1 (bAddZeroR hs1 (binTerm a))))
  have hsd20 : maxVarTerm (.succ (binTerm d)) < 20 := by simp [maxVarTerm, maxVarTerm_binTerm]
  let pZero : RWB (.eq (.succ (binTerm d)) .zero :: s1) :=
    bAddCancelL hs1 hr1 hsd20 (by decide) pA0
  bSuccEqZeroElim hs1 pZero

/-! ## Part 2: N1 — Cleared-Denominator Contact, Mixed-Window E3, & Spindle-Escape Budgets -/

/-! ### Theorem 1 (`N1a`): `E11D4ContactBudget.bound` Exact `2^40` Clearance & Universal `e`-Scaling -/

/-- Exact `2^40`-cleared contact-budget identities:
    `5 * 2^35 = 171798691840`, `(1296 * 169) * 2^16 = 14353956864`,
    `(1 + 171798691840) + 14353956864 = 186152648705`,
    `186152648705 + 913358979071 = 1099511627776 (= 2^40)`. -/
def contactBudgetGroundForm : NNFForm :=
  .and (.eq (.mul (binTerm 5) (binTerm 34359738368)) (binTerm 171798691840))
    (.and (.eq (.mul (.mul (binTerm 1296) (binTerm 169)) (binTerm 65536)) (binTerm 14353956864))
      (.and (.eq (.add (.add (binTerm 1) (binTerm 171798691840)) (binTerm 14353956864))
                 (binTerm 186152648705))
            (.eq (.add (binTerm 186152648705) (binTerm 913358979071)) (binTerm 1099511627776))))

/-- Universal `e`-scaled `2^40`-cleared contact-budget inequality:
    `∀ e a b, 1 ≤ e → a ≤ e → b ≤ e → a + (171798691840 * e + 14353956864 * b) < 1099511627776 * e`. -/
def contactBudgetUnivForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (binTerm 1) (.var 0))
      (.or (notLeFormW 11 (.var 1) (.var 0))
        (.or (notLeFormW 12 (.var 2) (.var 0))
          (ltFormW 13
            (.add (.var 1) (.add (.mul (binTerm 171798691840) (.var 0))
                                 (.mul (binTerm 14353956864) (.var 2))))
            (.mul (binTerm 1099511627776) (.var 0))))))))

def contactBudgetClearedForm : NNFForm :=
  .and contactBudgetGroundForm contactBudgetUnivForm

private def bCBGroundP1 :
    RWB (.eq (.mul (binTerm 5) (binTerm 34359738368)) (binTerm 171798691840) :: ringCtx) :=
  bTrans noShadowSeq_ringCtx
    (bMulComm noShadowSeq_ringCtx hasRing_self (binTerm 5) (binTerm 34359738368) (by rw [maxVarTerm_binTerm]; omega))
    (bBinMul noShadowSeq_ringCtx hasRing_self 34359738368 5)

private def bCBGroundP2 :
    RWB (.eq (.mul (.mul (binTerm 1296) (binTerm 169)) (binTerm 65536)) (binTerm 14353956864) :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  bTrans hR (bMulCongL hR (binTerm 65536) (bBinMul hR hr 1296 169))
    (bTrans hR (bMulComm hR hr (binTerm 219024) (binTerm 65536) (by rw [maxVarTerm_binTerm]; omega))
      (bBinMul hR hr 65536 219024))

private def bCBGroundP3 :
    RWB (.eq (.add (.add (binTerm 1) (binTerm 171798691840)) (binTerm 14353956864)) (binTerm 186152648705) :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  bTrans hR (bAddCongL hR (binTerm 14353956864) (bBinAdd hR hr 1 171798691840))
    (bBinAdd hR hr 171798691841 14353956864)

private def bCBGroundP4 :
    RWB (.eq (.add (binTerm 186152648705) (binTerm 913358979071)) (binTerm 1099511627776) :: ringCtx) :=
  bBinAdd noShadowSeq_ringCtx hasRing_self 186152648705 913358979071

private theorem bCBGroundP1_bound_lt : bCBGroundP1.bound < 1200000 := by decide
private theorem bCBGroundP2_bound_lt : bCBGroundP2.bound < 2200000 := by decide
private theorem bCBGroundP3_bound_lt : bCBGroundP3.bound < 1900000 := by decide
private theorem bCBGroundP4_bound_lt : bCBGroundP4.bound < 8700000 := by decide

def bContactBudgetGroundInRing : RWB (contactBudgetGroundForm :: ringCtx) :=
  let hR := noShadowSeq_ringCtx
  let p1 := bCap 1200000 bCBGroundP1 bCBGroundP1_bound_lt
  let p2 := bCap 2200000 bCBGroundP2 bCBGroundP2_bound_lt
  let p3 := bCap 1900000 bCBGroundP3 bCBGroundP3_bound_lt
  let p4 := bCap 8700000 bCBGroundP4 bCBGroundP4_bound_lt
  bAndIntro rfl rfl hR p1 (bAndIntro rfl rfl hR p2 (bAndIntro rfl rfl hR p3 p4))

private theorem bContactBudgetGroundInRing_bound_lt : bContactBudgetGroundInRing.bound < 14100000 := by decide

private def cbUnivCtx : List NNFForm :=
  .neq (.add (.var 2) (.var 12)) (.var 0) ::
  .neq (.add (.var 1) (.var 11)) (.var 0) ::
  .neq (.add (binTerm 1) (.var 10)) (.var 0) :: ringCtx

private theorem cbUnivCtx_noShadow : noShadowSeq cbUnivCtx :=
  noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))

private def cbUnivCtx_hasRing : HasRing cbUnivCtx :=
  hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))

private def bCBUnivAdd1 :
    RWB (.eq (.add (binTerm 171798691840) (binTerm 913358979071)) (binTerm 1085157670911) :: cbUnivCtx) :=
  bBinAdd cbUnivCtx_noShadow cbUnivCtx_hasRing 171798691840 913358979071

private def bCBUnivAdd2 :
    RWB (.eq (.add (binTerm 1085157670911) (binTerm 14353956864)) (binTerm 1099511627775) :: cbUnivCtx) :=
  bBinAdd cbUnivCtx_noShadow cbUnivCtx_hasRing 1085157670911 14353956864

private def bCBUnivAdd3 :
    RWB (.eq (.add (binTerm 1) (binTerm 1099511627775)) (binTerm 1099511627776) :: cbUnivCtx) :=
  bBinAdd cbUnivCtx_noShadow cbUnivCtx_hasRing 1 1099511627775

private def bCBUnivSucc0 :
    RWB (.eq (.succ (binTerm 913358979070)) (binTerm 913358979071) :: cbUnivCtx) :=
  bBinSucc cbUnivCtx_noShadow cbUnivCtx_hasRing 913358979070

private theorem bCBUnivAdd1_bound_lt : bCBUnivAdd1.bound < 3200000 := by decide
private theorem bCBUnivAdd2_bound_lt : bCBUnivAdd2.bound < 2700000 := by decide
private theorem bCBUnivAdd3_bound_lt : bCBUnivAdd3.bound < 5400000 := by decide
private theorem bCBUnivSucc0_bound_lt : bCBUnivSucc0.bound < 50000 := by decide

def bContactBudgetUnivInRing : RWB (contactBudgetUnivForm :: ringCtx) :=
  let e : Term := .var 0; let a : Term := .var 1; let b : Term := .var 2
  let we : Term := .var 10; let wa : Term := .var 11; let wb : Term := .var 12
  let c1 := binTerm 171798691840
  let c2 := binTerm 14353956864
  let cS := binTerm 913358979071
  let cS0 := binTerm 913358979070
  let cD := binTerm 1099511627776
  let lhs := Term.add a (.add (.mul c1 e) (.mul c2 b))
  let rhs := Term.mul cD e
  -- Witness `w := wa + (c2 * wb + (cS * we + cS0))`, so `lhs + S(w) = rhs`!
  let wTerm := Term.add wa (.add (.mul c2 wb) (.add (.mul cS we) cS0))
  let h0 : NNFForm := .neq (.add (binTerm 1) we) e
  let h1 : NNFForm := .neq (.add a wa) e
  let h2 : NNFForm := .neq (.add b wb) e
  let s3 : List NNFForm := cbUnivCtx
  have hs3 : noShadowSeq s3 := cbUnivCtx_noShadow
  have hr3 : HasRing s3 := cbUnivCtx_hasRing
  have hc1 : maxVarTerm c1 < 20 := by rw [maxVarTerm_binTerm]; omega
  have hc2 : maxVarTerm c2 < 20 := by rw [maxVarTerm_binTerm]; omega
  have hcS : maxVarTerm cS < 20 := by rw [maxVarTerm_binTerm]; omega
  have hcS0 : maxVarTerm cS0 < 20 := by rw [maxVarTerm_binTerm]; omega
  have hc1e : maxVarTerm (.mul c1 e) < 20 := by simp [maxVarTerm, c1, e, maxVarTerm_binTerm]
  have hc2b : maxVarTerm (.mul c2 b) < 20 := by simp [maxVarTerm, c2, b, maxVarTerm_binTerm]
  have hc2wb : maxVarTerm (.mul c2 wb) < 20 := by simp [maxVarTerm, c2, wb, maxVarTerm_binTerm]
  have hcSwe : maxVarTerm (.mul cS we) < 20 := by simp [maxVarTerm, cS, we, maxVarTerm_binTerm]
  -- 1. `S(wTerm) = wa + (c2 * wb + cS * e)`
  let pE0 : RWB (.eq (.add (binTerm 1) we) e :: s3) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let pA0 : RWB (.eq (.add a wa) e :: s3) := bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pB0 : RWB (.eq (.add b wb) e :: s3) := bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pTail : RWB (.eq (.succ (.add (.mul cS we) cS0)) (.mul cS e) :: s3) :=
    bTrans hs3 (bSymm hs3 (bAddSuccR hs3 (.mul cS we) cS0))
      (bTrans hs3 (bAddCongR hs3 (.mul cS we) (bCap 50000 bCBUnivSucc0 bCBUnivSucc0_bound_lt))
        (bTrans hs3 (bAddCongR hs3 (.mul cS we) (bSymm hs3 (bMulOneR hs3 hr3 cS hcS)))
          (bTrans hs3 (bSymm hs3 (bMulLDist hs3 hr3 cS we (binTerm 1) hcS (by decide)))
            (bMulCongR hs3 cS
              (bTrans hs3 (bAddComm hs3 hr3 we (binTerm 1) (by decide)) pE0)))))
  let pSuccW : RWB (.eq (.succ wTerm) (.add wa (.add (.mul c2 wb) (.mul cS e))) :: s3) :=
    bTrans hs3 (bSymm hs3 (bAddSuccR hs3 wa (.add (.mul c2 wb) (.add (.mul cS we) cS0))))
      (bAddCongR hs3 wa
        (bTrans hs3 (bSymm hs3 (bAddSuccR hs3 (.mul c2 wb) (.add (.mul cS we) cS0)))
          (bAddCongR hs3 (.mul c2 wb) pTail)))
  -- 2. Group `lhs + S(wTerm)` = `(a + wa) + ((c1*e + c2*b) + (c2*wb + cS*e))`
  let pGrp1 : RWB (.eq (.add lhs (.succ wTerm))
                       (.add (.add a wa) (.add (.add (.mul c1 e) (.mul c2 b))
                                               (.add (.mul c2 wb) (.mul cS e)))) :: s3) :=
    bTrans hs3 (bAddCongR hs3 lhs pSuccW)
      (bAddFourMidLoc hs3 hr3 a (.add (.mul c1 e) (.mul c2 b)) wa (.add (.mul c2 wb) (.mul cS e))
        (by decide) (by simp [maxVarTerm, c1, c2, e, b, maxVarTerm_binTerm]) (by decide))
  -- 3. Inner 4-term regrouping
  let pInner1 : RWB (.eq (.add (.add (.mul c1 e) (.mul c2 b)) (.add (.mul c2 wb) (.mul cS e)))
                         (.add (.add (.mul c1 e) (.mul cS e)) (.add (.mul c2 b) (.mul c2 wb))) :: s3) :=
    bTrans hs3 (bAddCongR hs3 (.add (.mul c1 e) (.mul c2 b)) (bAddComm hs3 hr3 (.mul c2 wb) (.mul cS e) hc2wb))
      (bAddFourMidLoc hs3 hr3 (.mul c1 e) (.mul c2 b) (.mul cS e) (.mul c2 wb) hc1e hc2b
        (by simp [maxVarTerm, cS, e, maxVarTerm_binTerm]))
  let pC2E : RWB (.eq (.add (.mul c2 b) (.mul c2 wb)) (.mul c2 e) :: s3) :=
    bTrans hs3 (bSymm hs3 (bMulLDist hs3 hr3 c2 b wb hc2 (by decide))) (bMulCongR hs3 c2 pB0)
  let pC1S : RWB (.eq (.add (.mul c1 e) (.mul cS e)) (.mul (binTerm 1085157670911) e) :: s3) :=
    bTrans hs3 (bSymm hs3 (bMulRDist hs3 hr3 c1 cS e hc1 hcS (by decide)))
      (bMulCongL hs3 e (bCap 3200000 bCBUnivAdd1 bCBUnivAdd1_bound_lt))
  let pInner : RWB (.eq (.add (.add (.mul c1 e) (.mul c2 b)) (.add (.mul c2 wb) (.mul cS e)))
                        (.mul (binTerm 1099511627775) e) :: s3) :=
    bTrans hs3 pInner1
      (bTrans hs3 (bAddCong hs3 pC1S pC2E)
        (bTrans hs3 (bSymm hs3 (bMulRDist hs3 hr3 (binTerm 1085157670911) c2 e
            (by rw [maxVarTerm_binTerm]; omega) hc2 (by decide)))
          (bMulCongL hs3 e (bCap 2700000 bCBUnivAdd2 bCBUnivAdd2_bound_lt))))
  -- 4. Combine `e + 1099511627775 * e = 1 * e + 1099511627775 * e = 1099511627776 * e`
  let pFull : RWB (.eq (.add lhs (.succ wTerm)) rhs :: s3) :=
    bTrans hs3 pGrp1
      (bTrans hs3 (bAddCong hs3 pA0 pInner)
        (bTrans hs3 (bAddCongL hs3 (.mul (binTerm 1099511627775) e) (bSymm hs3 (bMulOneL hs3 hr3 e)))
          (bTrans hs3 (bSymm hs3 (bMulRDist hs3 hr3 (binTerm 1) (binTerm 1099511627775) e
              (by decide) (by rw [maxVarTerm_binTerm]; omega) (by decide)))
            (bMulCongL hs3 e (bCap 5400000 bCBUnivAdd3 bCBUnivAdd3_bound_lt)))))
  let pSub : RWB (substNNF 13 wTerm (.eq (.add lhs (.succ (.var 13))) rhs) :: s3) :=
    bCast (by
      simp only [substNNF, substTerm, lhs, rhs, c1, c2, cD, e, a, b, Nat.reduceBEq,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 13 ∉ termVars (binTerm 171798691840) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 13 ∉ termVars (binTerm 14353956864) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 13 ∉ termVars (binTerm 1099511627776) by rw [termVars_binTerm]; simp)]) pFull
  let pLt : RWB (ltFormW 13 lhs rhs :: s3) :=
    bExNum 13 (.eq (.add lhs (.succ (.var 13))) rhs) wTerm rfl rfl hs3 pSub
  -- Close witnesses `12, 11, 10`
  let f2 := notLeFormW 12 b e
  let f1 := notLeFormW 11 a e
  let f0 := notLeFormW 10 (binTerm 1) e
  let pW2 : RWB (f2 :: ltFormW 13 lhs rhs :: h1 :: h0 :: ringCtx) :=
    bAllNum 12 (.neq (.add b (.var 12)) e) 12 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht
        · exact not_mem_fv_ltW_loc (by decide)
            (by simp [maxVarTerm, lhs, c1, c2, e, a, b, maxVarTerm_binTerm])
            (by simp [maxVarTerm, rhs, cD, e, maxVarTerm_binTerm])
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, a, wa]) (by decide)
          · rcases List.mem_cons.mp ht2 with rfl | hring
            · exact not_mem_fv_neq_loc (by simp [maxVarTerm, we, maxVarTerm_binTerm]) (by decide)
            · exact ringCtx_freeVars_nil q hring 12)
      (by simp [freeVarsNNF]) rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pLt))
  let pOr2 : RWB (.or f2 (ltFormW 13 lhs rhs) :: h1 :: h0 :: ringCtx) :=
    bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pW2
  let pW1 : RWB (f1 :: .or f2 (ltFormW 13 lhs rhs) :: h0 :: ringCtx) :=
    bAllNum 11 (.neq (.add a (.var 11)) e) 11 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by decide),
                 not_mem_fv_ltW_loc (by decide)
                   (by simp [maxVarTerm, lhs, c1, c2, e, a, b, maxVarTerm_binTerm])
                   (by simp [maxVarTerm, rhs, cD, e, maxVarTerm_binTerm])⟩
        · rcases List.mem_cons.mp ht with rfl | hring
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, we, maxVarTerm_binTerm]) (by decide)
          · exact ringCtx_freeVars_nil q hring 11)
      (by simp [freeVarsNNF]) rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr2))
  let pOr1 : RWB (.or f1 (.or f2 (ltFormW 13 lhs rhs)) :: h0 :: ringCtx) :=
    bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pW1
  let pW0 : RWB (f0 :: .or f1 (.or f2 (ltFormW 13 lhs rhs)) :: ringCtx) :=
    bAllNum 10 (.neq (.add (binTerm 1) (.var 10)) e) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by decide),
                 ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by decide),
                  not_mem_fv_ltW_loc (by decide)
                    (by simp [maxVarTerm, lhs, c1, c2, e, a, b, maxVarTerm_binTerm])
                    (by simp [maxVarTerm, rhs, cD, e, maxVarTerm_binTerm])⟩⟩
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl
      (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pOr0 := bPackOr2 rfl rfl noShadowSeq_ringCtx pW0
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pOr0))

private theorem bContactBudgetUnivInRing_bound_lt : bContactBudgetUnivInRing.bound < 16000000 := by decide

def bContactBudgetClearedInRing : RWB (contactBudgetClearedForm :: ringCtx) :=
  bAndIntro rfl rfl noShadowSeq_ringCtx
    (bCap 14100000 bContactBudgetGroundInRing bContactBudgetGroundInRing_bound_lt)
    (bCap 16000000 bContactBudgetUnivInRing bContactBudgetUnivInRing_bound_lt)

theorem bContactBudgetClearedInRing_bound_lt : bContactBudgetClearedInRing.bound < 30200000 := by decide

/-! ### Theorem 2 (`N1b`): `E11D4ContactBudget.affordable` (`7 * m < 16 * m` & `7 * 2^18 < 2^22`) -/

def contactBudgetAffordableForm : NNFForm :=
  .and (.all 0 (.or (notLeFormW 10 (binTerm 1) (.var 0))
                    (ltFormW 11 (.mul (binTerm 7) (.var 0)) (.mul (binTerm 16) (.var 0)))))
       (ltFormW 12 (.mul (binTerm 7) (binTerm 262144)) (binTerm 4194304))

def bContactBudgetAffordableInRing : RWB (contactBudgetAffordableForm :: ringCtx) :=
  -- Part 1: `∀ m, 1 ≤ m → 7 * m < 16 * m` (witness `9 * wm + 8`, since `S(9*wm + 8) = 9*(wm + 1) = 9*m`)
  let m : Term := .var 0; let wm : Term := .var 10
  let h0 : NNFForm := .neq (.add (binTerm 1) wm) m
  let s1 : List NNFForm := h0 :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr1 : HasRing s1 := hasRing_cons hasRing_self
  let wTerm := Term.add (.mul (binTerm 9) wm) (binTerm 8)
  let pM : RWB (.eq (.add (binTerm 1) wm) m :: s1) := bLitHyp0 noShadowSeq_ringCtx
  let p9m : RWB (.eq (.succ wTerm) (.mul (binTerm 9) m) :: s1) :=
    bTrans hs1 (bSymm hs1 (bAddSuccR hs1 (.mul (binTerm 9) wm) (binTerm 8)))
      (bTrans hs1 (bAddCongR hs1 (.mul (binTerm 9) wm) (bBinSucc hs1 hr1 8))
        (bTrans hs1 (bAddCongR hs1 (.mul (binTerm 9) wm) (bSymm hs1 (bMulOneR hs1 hr1 (binTerm 9) (by decide))))
          (bTrans hs1 (bSymm hs1 (bMulLDist hs1 hr1 (binTerm 9) wm (binTerm 1) (by decide) (by decide)))
            (bMulCongR hs1 (binTerm 9) (bTrans hs1 (bAddComm hs1 hr1 wm (binTerm 1) (by decide)) pM)))))
  let pEq : RWB (.eq (.add (.mul (binTerm 7) m) (.succ wTerm)) (.mul (binTerm 16) m) :: s1) :=
    bTrans hs1 (bAddCongR hs1 (.mul (binTerm 7) m) p9m)
      (bTrans hs1 (bSymm hs1 (bMulRDist hs1 hr1 (binTerm 7) (binTerm 9) m (by decide) (by decide) (by decide)))
        (bMulCongL hs1 m (bBinAdd hs1 hr1 7 9)))
  let pSub : RWB (substNNF 11 wTerm (.eq (.add (.mul (binTerm 7) m) (.succ (.var 11))) (.mul (binTerm 16) m)) :: s1) :=
    bCast (by
      simp only [substNNF, substTerm, m, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 11 ∉ termVars (binTerm 7) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 11 ∉ termVars (binTerm 16) by rw [termVars_binTerm]; simp)]) pEq
  let pLt := bExNum 11 (.eq (.add (.mul (binTerm 7) m) (.succ (.var 11))) (.mul (binTerm 16) m)) wTerm rfl rfl hs1 pSub
  let pW0 : RWB (notLeFormW 10 (binTerm 1) m :: ltFormW 11 (.mul (binTerm 7) m) (.mul (binTerm 16) m) :: ringCtx) :=
    bAllNum 10 (.neq (.add (binTerm 1) (.var 10)) m) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · exact not_mem_fv_ltW_loc (by decide)
            (by simp [maxVarTerm, m, maxVarTerm_binTerm]) (by simp [maxVarTerm, m, maxVarTerm_binTerm])
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pLt))
  let pPart1 := bAllRing 0 rfl (bPackOr2 rfl rfl noShadowSeq_ringCtx pW0)
  -- Part 2: `7 * 262144 < 4194304` (`1835008 + S(2359295) = 4194304`)
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let pProd := bTrans hR (bMulComm hR hr (binTerm 7) (binTerm 262144) (by rw [maxVarTerm_binTerm]; omega))
    (bBinMul hR hr 262144 7)
  let pSum2 : RWB (.eq (.add (.mul (binTerm 7) (binTerm 262144)) (.succ (binTerm 2359295))) (binTerm 4194304) :: ringCtx) :=
    bTrans hR (bAddCong hR pProd (bBinSucc hR hr 2359295)) (bBinAdd hR hr 1835008 2359296)
  let pSub2 : RWB (substNNF 12 (binTerm 2359295)
      (.eq (.add (.mul (binTerm 7) (binTerm 262144)) (.succ (.var 12))) (binTerm 4194304)) :: ringCtx) :=
    bCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 7) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 262144) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 4194304) by rw [termVars_binTerm]; simp)]) pSum2
  let pPart2 := bExNum 12 (.eq (.add (.mul (binTerm 7) (binTerm 262144)) (.succ (.var 12))) (binTerm 4194304))
    (binTerm 2359295) rfl rfl hR pSub2
  bAndIntro rfl rfl hR pPart1 pPart2

theorem bContactBudgetAffordableInRing_bound_lt : bContactBudgetAffordableInRing.bound < 3900000 := by decide

/-! ### Theorem 3 (`N1c`): `E11D4MixedE3Selection` `7/8 > 1/2` Fubini & `q(n,g,e) = e + 3n + g + 22` -/

/-- Part 3a: Universal `7/8 > 1/2` Fubini clearance (`1 ≤ L ∧ 8*L < 8*B + L → 4*L < 8*B`),
    certifying `base(H₀) > (7/8) * lower n > (1/2) * lower n = 2^{-(4n+22)}`. -/
def mixedFubini78GtHalfForm : NNFForm :=
  .all 0 (.all 1
    (.or (notLeFormW 10 (binTerm 1) (.var 0))
      (.or (notLtFormW 11 (.mul (binTerm 8) (.var 0)) (.add (.mul (binTerm 8) (.var 1)) (.var 0)))
        (ltFormW 12 (.mul (binTerm 4) (.var 0)) (.mul (binTerm 8) (.var 1))))))

/-- Part 3b: Exact `vol Q`-cancellation precision exponent identity:
    `∀ n g e, (e + (3*n + (g + 21))) + (n + 1) = e + (4*n + (g + 22))`
    `         ∧ (e + (3*n + (g + 21))) < (e + (3*n + (g + 22)))`. -/
def mixedPrecisionCancelForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.and (.eq (.add (.add (.var 2) (.add (.mul (binTerm 3) (.var 0)) (.add (.var 1) (binTerm 21))))
                     (.add (.var 0) (binTerm 1)))
               (.add (.var 2) (.add (.mul (binTerm 4) (.var 0)) (.add (.var 1) (binTerm 22)))))
          (ltFormW 13
            (.add (.var 2) (.add (.mul (binTerm 3) (.var 0)) (.add (.var 1) (binTerm 21))))
            (.add (.var 2) (.add (.mul (binTerm 3) (.var 0)) (.add (.var 1) (binTerm 22))))))))

def mixedE3SelectionFubiniForm : NNFForm :=
  .and mixedFubini78GtHalfForm mixedPrecisionCancelForm

def bMixedFubini78InRing : RWB (mixedFubini78GtHalfForm :: ringCtx) :=
  let L : Term := .var 0; let B : Term := .var 1
  let wL : Term := .var 10; let w : Term := .var 11
  let h0 : NNFForm := .neq (.add (binTerm 1) wL) L
  let h1 : NNFForm := .neq (.add (.mul (binTerm 8) L) (.succ w)) (.add (.mul (binTerm 8) B) L)
  let s2 : List NNFForm := h1 :: h0 :: ringCtx
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons hasRing_self)
  -- From `8*L + S(w) = 8*B + L`, write `8*L = L + (4*L + 3*L)`, cancel `L` to get `4*L + S(3*L + w) = 8*B`!
  let pHyp : RWB (.eq (.add (.mul (binTerm 8) L) (.succ w)) (.add (.mul (binTerm 8) B) L) :: s2) :=
    bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hL : maxVarTerm L < 20 := by decide
  have h4L : maxVarTerm (.mul (binTerm 4) L) < 20 := by simp [maxVarTerm, L, maxVarTerm_binTerm]
  have h3L : maxVarTerm (.mul (binTerm 3) L) < 20 := by simp [maxVarTerm, L, maxVarTerm_binTerm]
  have h7L : maxVarTerm (.mul (binTerm 7) L) < 20 := by simp [maxVarTerm, L, maxVarTerm_binTerm]
  let p8L : RWB (.eq (.mul (binTerm 8) L) (.add L (.add (.mul (binTerm 4) L) (.mul (binTerm 3) L))) :: s2) :=
    bTrans hs2 (bMulCongL hs2 L (bSymm hs2 (bBinAdd hs2 hr2 1 7)))
      (bTrans hs2 (bMulRDist hs2 hr2 (binTerm 1) (binTerm 7) L (by decide) (by decide) hL)
        (bAddCong hs2 (bMulOneL hs2 hr2 L)
          (bTrans hs2 (bMulCongL hs2 L (bSymm hs2 (bBinAdd hs2 hr2 4 3)))
            (bMulRDist hs2 hr2 (binTerm 4) (binTerm 3) L (by decide) (by decide) hL))))
  let pLHS : RWB (.eq (.add L (.add (.mul (binTerm 4) L) (.succ (.add (.mul (binTerm 3) L) w))))
                      (.add (.mul (binTerm 8) L) (.succ w)) :: s2) :=
    bSymm hs2
      (bTrans hs2 (bAddCongL hs2 (.succ w) p8L)
        (bTrans hs2 (bAddAssoc hs2 hr2 L (.add (.mul (binTerm 4) L) (.mul (binTerm 3) L)) (.succ w)
            hL (by simp [maxVarTerm, L, maxVarTerm_binTerm]))
          (bAddCongR hs2 L
            (bTrans hs2 (bAddAssoc hs2 hr2 (.mul (binTerm 4) L) (.mul (binTerm 3) L) (.succ w) h4L h3L)
              (bAddCongR hs2 (.mul (binTerm 4) L) (bAddSuccR hs2 (.mul (binTerm 3) L) w))))))
  let pRHS : RWB (.eq (.add (.mul (binTerm 8) B) L) (.add L (.mul (binTerm 8) B)) :: s2) :=
    bAddComm hs2 hr2 (.mul (binTerm 8) B) L (by simp [maxVarTerm, B, maxVarTerm_binTerm])
  let pCancel := bAddCancelL hs2 hr2
    (by simp [maxVarTerm, L, w, maxVarTerm_binTerm])
    (by simp [maxVarTerm, B, maxVarTerm_binTerm])
    (bTrans hs2 pLHS (bTrans hs2 pHyp pRHS))
  let wTerm := Term.add (.mul (binTerm 3) L) w
  let pSub : RWB (substNNF 12 wTerm (.eq (.add (.mul (binTerm 4) L) (.succ (.var 12))) (.mul (binTerm 8) B)) :: s2) :=
    bCast (by
      simp only [substNNF, substTerm, wTerm, L, B, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 4) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 8) by rw [termVars_binTerm]; simp)]) pCancel
  let pLt := bExNum 12 (.eq (.add (.mul (binTerm 4) L) (.succ (.var 12))) (.mul (binTerm 8) B)) wTerm rfl rfl hs2 pSub
  let f1 := notLtFormW 11 (.mul (binTerm 8) L) (.add (.mul (binTerm 8) B) L)
  let f0 := notLeFormW 10 (binTerm 1) L
  let pW1 : RWB (f1 :: ltFormW 12 (.mul (binTerm 4) L) (.mul (binTerm 8) B) :: h0 :: ringCtx) :=
    bAllNum 11 (.neq (.add (.mul (binTerm 8) L) (.succ (.var 11))) (.add (.mul (binTerm 8) B) L)) 11 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht
        · exact not_mem_fv_ltW_loc (by decide)
            (by simp [maxVarTerm, L, maxVarTerm_binTerm]) (by simp [maxVarTerm, B, maxVarTerm_binTerm])
        · rcases List.mem_cons.mp ht with rfl | hring
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, wL, maxVarTerm_binTerm]) (by decide)
          · exact ringCtx_freeVars_nil q hring 11)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pLt))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pW1
  let pW0 : RWB (f0 :: .or f1 (ltFormW 12 (.mul (binTerm 4) L) (.mul (binTerm 8) B)) :: ringCtx) :=
    bAllNum 10 (.neq (.add (binTerm 1) (.var 10)) L) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLtW_loc (by decide)
                   (by simp [maxVarTerm, L, maxVarTerm_binTerm])
                   (by simp [maxVarTerm, B, L, maxVarTerm_binTerm]),
                 not_mem_fv_ltW_loc (by decide)
                   (by simp [maxVarTerm, L, maxVarTerm_binTerm]) (by simp [maxVarTerm, B, maxVarTerm_binTerm])⟩
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  bAllRing 0 rfl (bAllRing 1 rfl (bPackOr2 rfl rfl noShadowSeq_ringCtx pW0))

def bMixedPrecisionCancelInRing : RWB (mixedPrecisionCancelForm :: ringCtx) :=
  let n : Term := .var 0; let g : Term := .var 1; let e : Term := .var 2
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  have h3n : maxVarTerm (.mul (binTerm 3) n) < 20 := by simp [maxVarTerm, n, maxVarTerm_binTerm]
  have hg21 : maxVarTerm (.add g (binTerm 21)) < 20 := by simp [maxVarTerm, g, maxVarTerm_binTerm]
  -- Part A: `(e + (3*n + (g + 21))) + (n + 1) = e + (4*n + (g + 22))`
  let p1 := bAddAssoc hR hr e (.add (.mul (binTerm 3) n) (.add g (binTerm 21))) (.add n (binTerm 1))
    (by decide) (by simp [maxVarTerm, n, g, maxVarTerm_binTerm])
  let p2 := bAddFourMidLoc hR hr (.mul (binTerm 3) n) (.add g (binTerm 21)) n (binTerm 1) h3n hg21 (by decide)
  let p3n : RWB (.eq (.add (.mul (binTerm 3) n) n) (.mul (binTerm 4) n) :: ringCtx) :=
    bTrans hR (bAddCongR hR (.mul (binTerm 3) n) (bSymm hR (bMulOneL hR hr n)))
      (bTrans hR (bSymm hR (bMulRDist hR hr (binTerm 3) (binTerm 1) n (by decide) (by decide) (by decide)))
        (bMulCongL hR n (bBinAdd hR hr 3 1)))
  let pG22 : RWB (.eq (.add (.add g (binTerm 21)) (binTerm 1)) (.add g (binTerm 22)) :: ringCtx) :=
    bTrans hR (bAddAssoc hR hr g (binTerm 21) (binTerm 1) (by decide) (by decide))
      (bAddCongR hR g (bBinAdd hR hr 21 1))
  let pEq := bTrans hR p1 (bAddCongR hR e (bTrans hR p2 (bAddCong hR p3n pG22)))
  -- Part B: `e + (3*n + (g + 21)) + S(0) = e + (3*n + (g + 22))`
  let t21 := Term.add e (.add (.mul (binTerm 3) n) (.add g (binTerm 21)))
  let t22 := Term.add e (.add (.mul (binTerm 3) n) (.add g (binTerm 22)))
  let pSucc : RWB (.eq (.add t21 (.succ .zero)) t22 :: ringCtx) :=
    bTrans hR (bAddAssoc hR hr e (.add (.mul (binTerm 3) n) (.add g (binTerm 21))) (binTerm 1)
        (by decide) (by simp [maxVarTerm, n, g, maxVarTerm_binTerm]))
      (bAddCongR hR e
        (bTrans hR (bAddAssoc hR hr (.mul (binTerm 3) n) (.add g (binTerm 21)) (binTerm 1) h3n hg21)
          (bAddCongR hR (.mul (binTerm 3) n) pG22)))
  let pSub : RWB (substNNF 13 .zero (.eq (.add t21 (.succ (.var 13))) t22) :: ringCtx) :=
    bCast (by
      simp only [substNNF, substTerm, t21, t22, n, g, e, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 13 ∉ termVars (binTerm 3) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 13 ∉ termVars (binTerm 21) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 13 ∉ termVars (binTerm 22) by rw [termVars_binTerm]; simp)]) pSucc
  let pLt := bExNum 13 (.eq (.add t21 (.succ (.var 13))) t22) .zero rfl rfl hR pSub
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAndIntro rfl rfl hR pEq pLt)))

def bMixedE3SelectionFubiniInRing : RWB (mixedE3SelectionFubiniForm :: ringCtx) :=
  bAndIntro rfl rfl noShadowSeq_ringCtx bMixedFubini78InRing bMixedPrecisionCancelInRing

theorem bMixedE3SelectionFubiniInRing_bound_lt : bMixedE3SelectionFubiniInRing.bound < 1300000 := by decide

/-! ### Theorem 4 (`N1d`): `E11D4ScheduledSpindleTest` Escape (`808,438 < 2^22`) & Paper `699/2048 < 1/2` -/

def spindleEscapeAndCoverForm : NNFForm :=
  .and (.eq (.add (.add (.mul (binTerm 7) (.mul (binTerm 169) (binTerm 74)))
                        (.mul (binTerm 11) (binTerm 65536)))
                  (binTerm 3385866))
            (binTerm 4194304))
       (.and (.eq (.mul (binTerm 4)
                        (.add (.mul (binTerm 7) (.mul (binTerm 256) (binTerm 74)))
                              (.mul (binTerm 11) (.mul (binTerm 5) (binTerm 4096)))))
                  (.mul (binTerm 699) (binTerm 2048)))
             (ltFormW 14 (.mul (binTerm 2) (binTerm 699)) (binTerm 2048)))

private def bSpindlePart1 :
    RWB (.eq (.add (.add (.mul (binTerm 7) (.mul (binTerm 169) (binTerm 74)))
                         (.mul (binTerm 11) (binTerm 65536)))
                   (binTerm 3385866)) (binTerm 4194304) :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let p169x74 := bTrans hR (bMulComm hR hr (binTerm 169) (binTerm 74) (by rw [maxVarTerm_binTerm]; omega))
    (bBinMul hR hr 74 169)
  let p7x := bTrans hR (bMulCongR hR (binTerm 7) p169x74) (bBinMul hR hr 7 12506)
  let p11x := bTrans hR (bMulComm hR hr (binTerm 11) (binTerm 65536) (by rw [maxVarTerm_binTerm]; omega))
    (bBinMul hR hr 65536 11)
  let pSum := bTrans hR (bAddCong hR p7x p11x) (bBinAdd hR hr 87542 720896)
  bTrans hR (bAddCongL hR (binTerm 3385866) pSum) (bBinAdd hR hr 808438 3385866)

private def bSpindlePart2a :
    RWB (.eq (.mul (binTerm 4)
                   (.add (.mul (binTerm 7) (.mul (binTerm 256) (binTerm 74)))
                         (.mul (binTerm 11) (.mul (binTerm 5) (binTerm 4096)))))
             (.mul (binTerm 699) (binTerm 2048)) :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let p256x74 := bBinMul hR hr 256 74
  let p7x2 := bTrans hR (bMulCongR hR (binTerm 7) p256x74) (bBinMul hR hr 7 18944)
  let p5x4096 := bTrans hR (bMulComm hR hr (binTerm 5) (binTerm 4096) (by rw [maxVarTerm_binTerm]; omega))
    (bBinMul hR hr 4096 5)
  let p11x2 := bTrans hR (bMulCongR hR (binTerm 11) p5x4096) (bBinMul hR hr 11 20480)
  let pInner := bTrans hR (bAddCong hR p7x2 p11x2) (bBinAdd hR hr 132608 225280)
  let pLHS2 := bTrans hR (bMulCongR hR (binTerm 4) pInner) (bBinMul hR hr 4 357888)
  let pRHS2 := bTrans hR (bMulComm hR hr (binTerm 699) (binTerm 2048) (by rw [maxVarTerm_binTerm]; omega))
    (bBinMul hR hr 2048 699)
  bTrans hR pLHS2 (bSymm hR pRHS2)

private def bSpindlePart2b :
    RWB (ltFormW 14 (.mul (binTerm 2) (binTerm 699)) (binTerm 2048) :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let p2x699 := bBinMul hR hr 2 699
  let pLtEq : RWB (.eq (.add (.mul (binTerm 2) (binTerm 699)) (.succ (binTerm 649))) (binTerm 2048) :: ringCtx) :=
    bTrans hR (bAddCong hR p2x699 (bBinSucc hR hr 649)) (bBinAdd hR hr 1398 650)
  let pSub2 : RWB (substNNF 14 (binTerm 649)
      (.eq (.add (.mul (binTerm 2) (binTerm 699)) (.succ (.var 14))) (binTerm 2048)) :: ringCtx) :=
    bCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 14 ∉ termVars (binTerm 2) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 14 ∉ termVars (binTerm 699) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 14 ∉ termVars (binTerm 2048) by rw [termVars_binTerm]; simp)]) pLtEq
  bExNum 14 (.eq (.add (.mul (binTerm 2) (binTerm 699)) (.succ (.var 14))) (binTerm 2048))
    (binTerm 649) rfl rfl hR pSub2

private theorem bSpindlePart1_bound_lt : bSpindlePart1.bound < 9000000 := by decide
private theorem bSpindlePart2a_bound_lt : bSpindlePart2a.bound < 6500000 := by decide
private theorem bSpindlePart2b_bound_lt : bSpindlePart2b.bound < 1300000 := by decide

def bSpindleEscapeAndCoverInRing : RWB (spindleEscapeAndCoverForm :: ringCtx) :=
  let hR := noShadowSeq_ringCtx
  bAndIntro rfl rfl hR
    (bCap 9000000 bSpindlePart1 bSpindlePart1_bound_lt)
    (bAndIntro rfl rfl hR
      (bCap 6500000 bSpindlePart2a bSpindlePart2a_bound_lt)
      (bCap 1300000 bSpindlePart2b bSpindlePart2b_bound_lt))

theorem bSpindleEscapeAndCoverInRing_bound_lt : bSpindleEscapeAndCoverInRing.bound < 16900000 := by decide

/-! ## Part 3: N2 — 20-Pair Chain Pigeonhole, Cycle-or-Forest Census, & 4-Cycle Coverage -/

/-! ### Theorem 5 (`N2a`): `E11D4FinitePaletteChain.charged` 20-Pair Pigeonhole Arithmetic -/

/-- `5 * 4 = 20 ∧ (∀ K T D S, ((5 * 4) * K) * T < D → D ≤ S → ((5 * 4) * K) * T < S)`. -/
def finitePaletteChain20PairForm : NNFForm :=
  .and (.eq (.mul (binTerm 5) (binTerm 4)) (binTerm 20))
       (.all 0 (.all 1 (.all 2 (.all 3
         (.or (notLtFormW 10 (.mul (.mul (.mul (binTerm 5) (binTerm 4)) (.var 0)) (.var 1)) (.var 2))
           (.or (notLeFormW 11 (.var 2) (.var 3))
             (ltFormW 12 (.mul (.mul (.mul (binTerm 5) (binTerm 4)) (.var 0)) (.var 1)) (.var 3))))))))

def bFinitePaletteChain20PairInRing : RWB (finitePaletteChain20PairForm :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let p5x4 := bBinMul hR hr 5 4
  let K : Term := .var 0; let T : Term := .var 1; let D : Term := .var 2; let S : Term := .var 3
  let M : Term := .mul (.mul (.mul (binTerm 5) (binTerm 4)) K) T
  let w1 : Term := .var 10; let w2 : Term := .var 11
  let h0 : NNFForm := .neq (.add M (.succ w1)) D
  let h1 : NNFForm := .neq (.add D w2) S
  let s2 : List NNFForm := h1 :: h0 :: ringCtx
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons hasRing_self)
  have hM20 : maxVarTerm M < 20 := by simp [maxVarTerm, M, K, T, maxVarTerm_binTerm]
  let pH0 : RWB (.eq (.add M (.succ w1)) D :: s2) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pH1 : RWB (.eq (.add D w2) S :: s2) := bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  -- `M + S(w1 + w2) = M + (S(w1) + w2) = (M + S(w1)) + w2 = D + w2 = S`
  let pEq : RWB (.eq (.add M (.succ (.add w1 w2))) S :: s2) :=
    bTrans hs2 (bAddCongR hs2 M (bSymm hs2 (bAddSuccL hs2 hr2 w1 w2 (by decide))))
      (bTrans hs2 (bSymm hs2 (bAddAssoc hs2 hr2 M (.succ w1) w2 hM20 (by decide)))
        (bTrans hs2 (bAddCongL hs2 w2 pH0) pH1))
  let pSub : RWB (substNNF 12 (.add w1 w2) (.eq (.add M (.succ (.var 12))) S) :: s2) :=
    bCast (by
      simp only [substNNF, substTerm, M, K, T, S, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 5) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 4) by rw [termVars_binTerm]; simp)]) pEq
  let pLt := bExNum 12 (.eq (.add M (.succ (.var 12))) S) (.add w1 w2) rfl rfl hs2 pSub
  let f1 := notLeFormW 11 D S
  let f0 := notLtFormW 10 M D
  let pW1 : RWB (f1 :: ltFormW 12 M S :: h0 :: ringCtx) :=
    bAllNum 11 (.neq (.add D (.var 11)) S) 11 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht
        · exact not_mem_fv_ltW_loc (by decide)
            (by simp [maxVarTerm, M, K, T, maxVarTerm_binTerm]) (by decide)
        · rcases List.mem_cons.mp ht with rfl | hring
          · exact not_mem_fv_neq_loc
              (by simp [maxVarTerm, M, K, T, w1, maxVarTerm_binTerm]) (by decide)
          · exact ringCtx_freeVars_nil q hring 11)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pLt))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pW1
  let pW0 : RWB (f0 :: .or f1 (ltFormW 12 M S) :: ringCtx) :=
    bAllNum 10 (.neq (.add M (.succ (.var 10))) D) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by decide),
                 not_mem_fv_ltW_loc (by decide)
                   (by simp [maxVarTerm, M, K, T, maxVarTerm_binTerm]) (by decide)⟩
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pUniv := bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl
    (bPackOr2 rfl rfl noShadowSeq_ringCtx pW0))))
  bAndIntro rfl rfl hR p5x4 pUniv

theorem bFinitePaletteChain20PairInRing_bound_lt : bFinitePaletteChain20PairInRing.bound < 400000 := by decide

/-! ### Theorem 6 (`N2b`): `E8CycleOrForest` Census (`10+15+12=37`, `5^3=125`, `125+37=162 < 1024`) -/

def cycleOrForestCensusForm : NNFForm :=
  .and (.eq (.add (.add (binTerm 10) (binTerm 15)) (binTerm 12)) (binTerm 37))
    (.and (.eq (.mul (binTerm 5) (.mul (binTerm 5) (binTerm 5))) (binTerm 125))
      (.and (.eq (.add (binTerm 125) (binTerm 37)) (binTerm 162))
        (.and (ltFormW 10 (binTerm 162) (binTerm 1024))
          (.all 0 (.or (.and (notLtFormW 11 (.var 0) (binTerm 125))
                             (notLtFormW 12 (.var 0) (binTerm 162)))
                       (ltFormW 13 (.var 0) (binTerm 162)))))))

def bCycleOrForestCensusInRing : RWB (cycleOrForestCensusForm :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let p37 := bTrans hR (bAddCongL hR (binTerm 12) (bBinAdd hR hr 10 15)) (bBinAdd hR hr 25 12)
  let p125 := bTrans hR (bMulCongR hR (binTerm 5) (bBinMul hR hr 5 5)) (bBinMul hR hr 5 25)
  let p162 := bBinAdd hR hr 125 37
  let pLt1024 := bBinLt hR hr 10 162 1024 (by decide)
  -- Universal branch dispatch: `(c < 125 ∨ c < 162) → c < 162`
  let c : Term := .var 0
  let sGoal : List NNFForm := ltFormW 13 c (binTerm 162) :: ringCtx
  have hsGoal : noShadowSeq sGoal := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  -- Branch 1: from `c + S(w11) = 125`, derive `c + S(w11 + 37) = 162`
  let w11 : Term := .var 11
  let sB1 : List NNFForm := .neq (.add c (.succ w11)) (binTerm 125) :: sGoal
  have hsB1 : noShadowSeq sB1 := noShadowSeq_cons_of rfl hsGoal
  have hrB1 : HasRing sB1 := hasRing_cons (hasRing_cons hasRing_self)
  let pB1Eq : RWB (.eq (.add c (.succ (.add w11 (binTerm 37)))) (binTerm 162) :: sB1) :=
    bTrans hsB1 (bAddCongR hsB1 c (bSymm hsB1 (bAddSuccL hsB1 hrB1 w11 (binTerm 37) (by decide))))
      (bTrans hsB1 (bSymm hsB1 (bAddAssoc hsB1 hrB1 c (.succ w11) (binTerm 37) (by decide) (by decide)))
        (bTrans hsB1 (bAddCongL hsB1 (binTerm 37) (bLitHyp0 hsGoal)) (bBinAdd hsB1 hrB1 125 37)))
  let pB1Sub : RWB (substNNF 13 (.add w11 (binTerm 37)) (.eq (.add c (.succ (.var 13))) (binTerm 162)) :: sB1) :=
    bCast (by
      simp only [substNNF, substTerm, c, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 13 ∉ termVars (binTerm 162) by rw [termVars_binTerm]; simp)]) pB1Eq
  let pB1Lt : RWB (.neq (.add c (.succ w11)) (binTerm 125) :: sGoal) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hsB1
      (bExNum 13 (.eq (.add c (.succ (.var 13))) (binTerm 162)) (.add w11 (binTerm 37)) rfl rfl hsB1 pB1Sub)
  let pBranch1 : RWB (notLtFormW 11 c (binTerm 125) :: sGoal) :=
    bAllNum 11 (.neq (.add c (.succ (.var 11))) (binTerm 125)) 11 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · exact not_mem_fv_ltW_loc (by decide) (by decide) (by rw [maxVarTerm_binTerm]; omega)
        · exact ringCtx_freeVars_nil q hring 11)
      (by simp [freeVarsNNF]) rfl hsGoal (bCast (by rw [substNNF_self]) pB1Lt)
  -- Branch 2: from `c + S(w12) = 162`, witness `w12` directly
  let w12 : Term := .var 12
  let sB2 : List NNFForm := .neq (.add c (.succ w12)) (binTerm 162) :: sGoal
  have hsB2 : noShadowSeq sB2 := noShadowSeq_cons_of rfl hsGoal
  let pB2Hyp : RWB (.eq (.add c (.succ w12)) (binTerm 162) :: sB2) := bLitHyp0 hsGoal
  let pB2Sub : RWB (substNNF 13 w12 (.eq (.add c (.succ (.var 13))) (binTerm 162)) :: sB2) :=
    bCast (by
      simp only [substNNF, substTerm, c, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 13 ∉ termVars (binTerm 162) by rw [termVars_binTerm]; simp)]) pB2Hyp
  let pB2Lt : RWB (.neq (.add c (.succ w12)) (binTerm 162) :: sGoal) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hsB2
      (bExNum 13 (.eq (.add c (.succ (.var 13))) (binTerm 162)) w12 rfl rfl hsB2 pB2Sub)
  let pBranch2 : RWB (notLtFormW 12 c (binTerm 162) :: sGoal) :=
    bAllNum 12 (.neq (.add c (.succ (.var 12))) (binTerm 162)) 12 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · exact not_mem_fv_ltW_loc (by decide) (by decide) (by rw [maxVarTerm_binTerm]; omega)
        · exact ringCtx_freeVars_nil q hring 12)
      (by simp [freeVarsNNF]) rfl hsGoal (bCast (by rw [substNNF_self]) pB2Lt)
  let pUniv := bAllRing 0 rfl
    (bPackOr2 rfl rfl noShadowSeq_ringCtx (bAndIntro rfl rfl hsGoal pBranch1 pBranch2))
  bAndIntro rfl rfl hR p37
    (bAndIntro rfl rfl hR p125
      (bAndIntro rfl rfl hR p162
        (bAndIntro rfl rfl hR pLt1024 pUniv)))

theorem bCycleOrForestCensusInRing_bound_lt : bCycleOrForestCensusInRing.bound < 3800000 := by decide

/-! ### Theorem 7 (`N2c`): 4-Cycle Diagonal Coverage (`U = {0,2}`, `V = {1,3}` Cover All `x ≠ 4`) -/

/-- Dual of `x ∈ {0,1,2,3,4}` in NNF. -/
abbrev notFin5 (x : Term) : NNFForm :=
  .and (.neq x (binTerm 0))
    (.and (.neq x (binTerm 1))
      (.and (.neq x (binTerm 2))
        (.and (.neq x (binTerm 3)) (.neq x (binTerm 4)))))

/-- `∀ x, x ∈ {0,1,2,3,4} → x ≠ 4 → (x = 0 ∨ x = 2) ∨ (x = 1 ∨ x = 3)`. -/
def fourCycleDiagonalCoverageForm : NNFForm :=
  .all 0 (.or (notFin5 (.var 0))
    (.or (.eq (.var 0) (binTerm 4))
      (.or (.or (.eq (.var 0) (binTerm 0)) (.eq (.var 0) (binTerm 2)))
           (.or (.eq (.var 0) (binTerm 1)) (.eq (.var 0) (binTerm 3))))))

def bFourCycleDiagonalCoverageInRing : RWB (fourCycleDiagonalCoverageForm :: ringCtx) :=
  let x : Term := .var 0
  let fU : NNFForm := .or (.eq x (binTerm 0)) (.eq x (binTerm 2))
  let fV : NNFForm := .or (.eq x (binTerm 1)) (.eq x (binTerm 3))
  let fUV : NNFForm := .or fU fV
  let sTail : List NNFForm := .eq x (binTerm 4) :: fUV :: ringCtx
  have hsTail : noShadowSeq sTail := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let mkBranch (k : Nat) (pHit : RWB (.neq x (binTerm k) :: sTail)) := pHit
  let b0 : RWB (.neq x (binTerm 0) :: sTail) :=
    let p := bOrIntroLeft fU fV rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bOrIntroLeft (.eq x (binTerm 0)) (.eq x (binTerm 2)) rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
        (bLitHyp0 noShadowSeq_ringCtx))
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp ht with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
      (noShadowSeq_cons_of rfl hsTail) p
  let b2 : RWB (.neq x (binTerm 2) :: sTail) :=
    let p := bOrIntroLeft fU fV rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bOrIntroRight (.eq x (binTerm 0)) (.eq x (binTerm 2)) rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
        (bLitHyp0 noShadowSeq_ringCtx))
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp ht with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
      (noShadowSeq_cons_of rfl hsTail) p
  let b1 : RWB (.neq x (binTerm 1) :: sTail) :=
    let p := bOrIntroRight fU fV rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bOrIntroLeft (.eq x (binTerm 1)) (.eq x (binTerm 3)) rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
        (bLitHyp0 noShadowSeq_ringCtx))
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp ht with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
      (noShadowSeq_cons_of rfl hsTail) p
  let b3 : RWB (.neq x (binTerm 3) :: sTail) :=
    let p := bOrIntroRight fU fV rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bOrIntroRight (.eq x (binTerm 1)) (.eq x (binTerm 3)) rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
        (bLitHyp0 noShadowSeq_ringCtx))
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp ht with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
      (noShadowSeq_cons_of rfl hsTail) p
  let b4 : RWB (.neq x (binTerm 4) :: sTail) :=
    bFoContra (noShadowSeq_cons_of rfl hsTail) x (binTerm 4) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  let pAll5 : RWB (notFin5 x :: sTail) :=
    bAndIntro rfl rfl hsTail (mkBranch 0 b0)
      (bAndIntro rfl rfl hsTail (mkBranch 1 b1)
        (bAndIntro rfl rfl hsTail (mkBranch 2 b2)
          (bAndIntro rfl rfl hsTail (mkBranch 3 b3) (mkBranch 4 b4))))
  let pRot : RWB (.eq x (binTerm 4) :: fUV :: notFin5 x :: ringCtx) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | h1
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pAll5
  let pOr1 : RWB (.or (.eq x (binTerm 4)) fUV :: notFin5 x :: ringCtx) :=
    bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pRot
  let pOr0 : RWB (.or (notFin5 x) (.or (.eq x (binTerm 4)) fUV) :: ringCtx) :=
    bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1)
  bAllRing 0 rfl pOr0

theorem bFourCycleDiagonalCoverageInRing_bound_lt : bFourCycleDiagonalCoverageInRing.bound < 70000 := by decide

/-! ## Part 4: N4 — `2^24` Tick-Margin Clearance `12`, Parity Dispatch, & Full Moser Spindle -/

/-! ### Theorem 8 (`N4a`): `2^24 = 16,777,216` Tick-Margin Scale & Clearance `12` (`sector_of_bin`) -/

def tickMarginScale24Clearance12Form : NNFForm :=
  .and (.and (.eq (.mul (binTerm 6) (.add (binTerm 1) (binTerm 1))) (binTerm 12))
             (.eq (.mul (binTerm 4096) (binTerm 4096)) (binTerm 16777216)))
       (.all 0 (.all 1 (.all 2 (.all 3
         (.or (notLtFormW 10 (.add (.var 0) (binTerm 12)) (.var 1))
           (.or (notLeFormW 11 (.var 2) (binTerm 6))
             (.or (notLeFormW 12 (.var 3) (binTerm 6))
               (ltFormW 13 (.add (.add (.var 0) (.var 2)) (.var 3)) (.var 1)))))))))

def bTickMarginScale24Clearance12InRing : RWB (tickMarginScale24Clearance12Form :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let p12 := bTrans hR (bMulCongR hR (binTerm 6) (bBinAdd hR hr 1 1)) (bBinMul hR hr 6 2)
  let p24 := bBinMul hR hr 4096 4096
  let pGround := bAndIntro rfl rfl hR p12 p24
  -- Universal clearance: `L + 12 < R ∧ e1 ≤ 6 ∧ e2 ≤ 6 → (L + e1) + e2 < R`
  let L : Term := .var 0; let R : Term := .var 1; let e1 : Term := .var 2; let e2 : Term := .var 3
  let w : Term := .var 10; let w1 : Term := .var 11; let w2 : Term := .var 12
  let h0 : NNFForm := .neq (.add (.add L (binTerm 12)) (.succ w)) R
  let h1 : NNFForm := .neq (.add e1 w1) (binTerm 6)
  let h2 : NNFForm := .neq (.add e2 w2) (binTerm 6)
  let s3 : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hs3 : noShadowSeq s3 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let pH0 : RWB (.eq (.add (.add L (binTerm 12)) (.succ w)) R :: s3) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let pH1 : RWB (.eq (.add e1 w1) (binTerm 6) :: s3) := bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pH2 : RWB (.eq (.add e2 w2) (binTerm 6) :: s3) := bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  -- Witness `wTerm := (w1 + w2) + w`:
  -- `((L + e1) + e2) + S((w1 + w2) + w) = (L + ((e1 + e2) + (w1 + w2))) + S(w) = (L + 12) + S(w) = R`
  let wTerm := Term.add (.add w1 w2) w
  let pSum12 : RWB (.eq (.add (.add e1 e2) (.add w1 w2)) (binTerm 12) :: s3) :=
    bTrans hs3 (bAddFourMidLoc hs3 hr3 e1 e2 w1 w2 (by decide) (by decide) (by decide))
      (bTrans hs3 (bAddCong hs3 pH1 pH2) (bBinAdd hs3 hr3 6 6))
  let pEq : RWB (.eq (.add (.add (.add L e1) e2) (.succ wTerm)) R :: s3) :=
    bTrans hs3 (bAddCongR hs3 (.add (.add L e1) e2) (bSymm hs3 (bAddSuccR hs3 (.add w1 w2) w)))
      (bTrans hs3 (bSymm hs3 (bAddAssoc hs3 hr3 (.add (.add L e1) e2) (.add w1 w2) (.succ w)
          (by decide) (by decide)))
        (bTrans hs3 (bAddCongL hs3 (.succ w)
          (bTrans hs3 (bAddCongL hs3 (.add w1 w2) (bAddAssoc hs3 hr3 L e1 e2 (by decide) (by decide)))
            (bTrans hs3 (bAddAssoc hs3 hr3 L (.add e1 e2) (.add w1 w2) (by decide) (by decide))
              (bAddCongR hs3 L pSum12)))) pH0))
  let pSub : RWB (substNNF 13 wTerm (.eq (.add (.add (.add L e1) e2) (.succ (.var 13))) R) :: s3) :=
    bCast (by
      simp only [substNNF, substTerm, L, R, e1, e2, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]) pEq
  let pLt := bExNum 13 (.eq (.add (.add (.add L e1) e2) (.succ (.var 13))) R) wTerm rfl rfl hs3 pSub
  let f2 := notLeFormW 12 e2 (binTerm 6)
  let f1 := notLeFormW 11 e1 (binTerm 6)
  let f0 := notLtFormW 10 (.add L (binTerm 12)) R
  let pW2 : RWB (f2 :: ltFormW 13 (.add (.add L e1) e2) R :: h1 :: h0 :: ringCtx) :=
    bAllNum 12 (.neq (.add e2 (.var 12)) (binTerm 6)) 12 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht
        · exact not_mem_fv_ltW_loc (by decide) (by decide) (by decide)
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact not_mem_fv_neq_loc (by decide) (by rw [maxVarTerm_binTerm]; omega)
          · rcases List.mem_cons.mp ht2 with rfl | hring
            · exact not_mem_fv_neq_loc (by simp [maxVarTerm, L, w, maxVarTerm_binTerm]) (by decide)
            · exact ringCtx_freeVars_nil q hring 12)
      (by simp [freeVarsNNF]) rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pLt))
  let pOr2 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pW2
  let pW1 : RWB (f1 :: .or f2 (ltFormW 13 (.add (.add L e1) e2) R) :: h0 :: ringCtx) :=
    bAllNum 11 (.neq (.add e1 (.var 11)) (binTerm 6)) 11 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by rw [maxVarTerm_binTerm]; omega),
                 not_mem_fv_ltW_loc (by decide) (by decide) (by decide)⟩
        · rcases List.mem_cons.mp ht with rfl | hring
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, L, w, maxVarTerm_binTerm]) (by decide)
          · exact ringCtx_freeVars_nil q hring 11)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr2))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pW1
  let pW0 : RWB (f0 :: .or f1 (.or f2 (ltFormW 13 (.add (.add L e1) e2) R)) :: ringCtx) :=
    bAllNum 10 (.neq (.add (.add L (binTerm 12)) (.succ (.var 10))) R) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by rw [maxVarTerm_binTerm]; omega),
                 ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by rw [maxVarTerm_binTerm]; omega),
                  not_mem_fv_ltW_loc (by decide) (by decide) (by decide)⟩⟩
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pUniv := bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl
    (bPackOr2 rfl rfl noShadowSeq_ringCtx pW0))))
  bAndIntro rfl rfl hR pGround pUniv

theorem bTickMarginScale24Clearance12InRing_bound_lt : bTickMarginScale24Clearance12InRing.bound < 1200000 := by decide

/-! ### Theorem 9 (`N4b`): Opposite-Sector Parity Outsider Elimination (`c ∈ {0,1,2}`) -/

/-- Negated outsider-pair membership: `x ≠ 3 ∧ x ≠ 4`. -/
abbrev notOutsider (x : Term) : NNFForm :=
  .and (.neq x (binTerm 3)) (.neq x (binTerm 4))

/-- Insider membership: `c = 0 ∨ c = 1 ∨ c = 2`. -/
abbrev isInsider (c : Term) : NNFForm :=
  .or (.eq c (binTerm 0)) (.or (.eq c (binTerm 1)) (.eq c (binTerm 2)))

/-- Disjunction of a nonempty list of `NNFForm`s (right-associated). -/
def orList : List NNFForm → NNFForm
  | [] => .eq .zero .zero
  | [f] => f
  | f :: fs => .or f (orList fs)

private theorem noShadow_orList : ∀ (fs : List NNFForm),
    (∀ f ∈ fs, noShadowingNNF [] [] f = true) → noShadowingNNF [] [] (orList fs) = true
  | [], _ => rfl
  | [f], h => h f List.mem_cons_self
  | f :: g :: fs, h => by
    simp only [orList, noShadowingNNF, Bool.and_eq_true]
    exact ⟨h f List.mem_cons_self, noShadow_orList (g :: fs) (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

/-- Pack any `RWB (fs ++ side)` into `RWB (orList fs :: side)` with tracked budget. -/
private def bPackOrList {side : List NNFForm} (hside : noShadowSeq side) :
    (fs : List NNFForm) → (hfs : ∀ f ∈ fs, noShadowingNNF [] [] f = true) →
    RWB (fs ++ side) → RWB (orList fs :: side)
  | [], _, _ => bRefl hside .zero
  | [f], _, p => p
  | f :: g :: fs, hfs, p =>
    have hf : noShadowingNNF [] [] f = true := hfs f List.mem_cons_self
    have hrest : ∀ x ∈ g :: fs, noShadowingNNF [] [] x = true :=
      fun x hx => hfs x (List.mem_cons_of_mem _ hx)
    have hOrRest : noShadowingNNF [] [] (orList (g :: fs)) = true := noShadow_orList (g :: fs) hrest
    let pRot : RWB ((g :: fs) ++ (f :: side)) :=
      bWk (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | ht
        · exact List.mem_append.mpr (.inr List.mem_cons_self)
        · rcases List.mem_append.mp ht with hIn | hSide
          · exact List.mem_append.mpr (.inl hIn)
          · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hSide)))
        (fun x hx => by
          rcases List.mem_append.mp hx with hIn | hSide
          · exact hrest x hIn
          · rcases List.mem_cons.mp hSide with rfl | hs
            · exact hf
            · exact hside x hs) p
    let pInner : RWB (orList (g :: fs) :: f :: side) :=
      bPackOrList (noShadowSeq_cons_of hf hside) (g :: fs) hrest pRot
    bPackOr2 hf hOrRest hside (bSwap2 hOrRest hf hside pInner)

/-- Top-level 3-element rotation: `a :: b :: c :: Γ ↦ c :: a :: b :: Γ`. -/
private def bRot3Front {a b c : NNFForm} {Γ : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hc : noShadowingNNF [] [] c = true) (hΓ : noShadowSeq Γ)
    (p : RWB (a :: b :: c :: Γ)) : RWB (c :: a :: b :: Γ) :=
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)))
    (noShadowSeq_cons_of hc (noShadowSeq_cons_of ha (noShadowSeq_cons_of hb hΓ))) p

/-- Top-level inverse 3-element rotation: `c :: a :: b :: Γ ↦ a :: b :: c :: Γ`. -/
private def bRot3Back {a b c : NNFForm} {Γ : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hc : noShadowingNNF [] [] c = true) (hΓ : noShadowSeq Γ)
    (p : RWB (c :: a :: b :: Γ)) : RWB (a :: b :: c :: Γ) :=
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)))
    (noShadowSeq_cons_of ha (noShadowSeq_cons_of hb (noShadowSeq_cons_of hc hΓ))) p

/-- Top-level helper: `a :: b :: c :: d :: Γ ↦ d :: a :: b :: c :: Γ`. -/
private def bRot4Front {a b c d : NNFForm} {Γ : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hc : noShadowingNNF [] [] c = true) (hd : noShadowingNNF [] [] d = true) (hΓ : noShadowSeq Γ)
    (p : RWB (a :: b :: c :: d :: Γ)) : RWB (d :: a :: b :: c :: Γ) :=
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · rcases List.mem_cons.mp h3 with rfl | h4
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h4))))
    (noShadowSeq_cons_of hd (noShadowSeq_cons_of ha (noShadowSeq_cons_of hb (noShadowSeq_cons_of hc hΓ)))) p

/-- Top-level helper: `d :: a :: b :: c :: Γ ↦ a :: b :: c :: d :: Γ`. -/
private def bRot4Back {a b c d : NNFForm} {Γ : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hc : noShadowingNNF [] [] c = true) (hd : noShadowingNNF [] [] d = true) (hΓ : noShadowSeq Γ)
    (p : RWB (d :: a :: b :: c :: Γ)) : RWB (a :: b :: c :: d :: Γ) :=
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp h3 with rfl | h4
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h4))))
    (noShadowSeq_cons_of ha (noShadowSeq_cons_of hb (noShadowSeq_cons_of hc (noShadowSeq_cons_of hd hΓ)))) p

/-- Top-level helper: weaken `RWB [a, b]` into any `RWB Γ` containing `a` and `b`. -/
private def bWkPair {a b : NNFForm} {Γ : List NNFForm} (hΓ : noShadowSeq Γ)
    (ha : a ∈ Γ) (hb : b ∈ Γ) (p : RWB [a, b]) : RWB Γ :=
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact ha
    · rcases List.mem_cons.mp ht with rfl | hnil
      · exact hb
      · cases hnil) hΓ p

/-- `∀ c s r, c ∈ {0,1,2,3,4} → s ∈ {3,4} → r ∈ {3,4} → s ≠ r → c ≠ s → c ≠ r → c ∈ {0,1,2}`. -/
def oppositeSectorOutsiderElimForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (orList [notFin5 (.var 0), notOutsider (.var 1), notOutsider (.var 2),
             .eq (.var 1) (.var 2), .eq (.var 0) (.var 1), .eq (.var 0) (.var 2),
             isInsider (.var 0)])))

private def bOppHitInsider (k : Nat) (hk : k = 0 ∨ k = 1 ∨ k = 2) :
    RWB [isInsider (.var 0), .neq (.var 0) (binTerm k)] :=
  let c := Term.var 0
  match k with
  | 0 => bOrIntroLeft (.eq c (binTerm 0)) (.or (.eq c (binTerm 1)) (.eq c (binTerm 2))) rfl rfl
           (noShadowSeq_cons_of rfl noShadowSeq_nil) (bLitHyp0 noShadowSeq_nil)
  | 1 => bOrIntroRight (.eq c (binTerm 0)) (.or (.eq c (binTerm 1)) (.eq c (binTerm 2))) rfl rfl
           (noShadowSeq_cons_of rfl noShadowSeq_nil)
           (bOrIntroLeft (.eq c (binTerm 1)) (.eq c (binTerm 2)) rfl rfl
             (noShadowSeq_cons_of rfl noShadowSeq_nil) (bLitHyp0 noShadowSeq_nil))
  | 2 => bOrIntroRight (.eq c (binTerm 0)) (.or (.eq c (binTerm 1)) (.eq c (binTerm 2))) rfl rfl
           (noShadowSeq_cons_of rfl noShadowSeq_nil)
           (bOrIntroRight (.eq c (binTerm 1)) (.eq c (binTerm 2)) rfl rfl
             (noShadowSeq_cons_of rfl noShadowSeq_nil) (bLitHyp0 noShadowSeq_nil))
  | _ + 3 => False.elim (by omega)

/-- Clean zero-`ringCtx` 2×2 outsider elimination for `c = t3` or `c = t4`. -/
private def bOppOut3 :
    RWB [.neq (.var 0) (binTerm 3), notOutsider (.var 1), notOutsider (.var 2),
         .eq (.var 1) (.var 2), .eq (.var 0) (.var 1), .eq (.var 0) (.var 2)] :=
  let c := Term.var 0; let s := Term.var 1; let r := Term.var 2
  let t3 := binTerm 3; let t4 := binTerm 4
  let tail : List NNFForm := [.eq s r, .eq c s, .eq c r]
  have htail : noShadowSeq tail :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil))
  have h3 : noShadowSeq (.neq c t3 :: .neq s t3 :: .neq r t3 :: tail) :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))
  let l33 := bFoEqViaRight h3 s r t3 (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let l34 := bFoEqViaRight (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))) c s t3
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  let l43 := bFoEqViaRight (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))) c r t3
    List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  let l44 := bFoEqViaRight (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))) s r t4
    (List.mem_cons_of_mem _ List.mem_cons_self) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let m3 := bRot3Back rfl rfl rfl htail (bAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))
    (bRot3Front rfl rfl rfl htail l33) (bRot3Front rfl rfl rfl htail l34))
  let m4 := bRot3Back rfl rfl rfl htail (bAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))
    (bRot3Front rfl rfl rfl htail l43) (bRot3Front rfl rfl rfl htail l44))
  bSwap2 rfl rfl (noShadowSeq_cons_of rfl htail)
    (bAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))
      (bSwap2 rfl rfl (noShadowSeq_cons_of rfl htail) m3)
      (bSwap2 rfl rfl (noShadowSeq_cons_of rfl htail) m4))

private def bOppOut4 :
    RWB [.neq (.var 0) (binTerm 4), notOutsider (.var 1), notOutsider (.var 2),
         .eq (.var 1) (.var 2), .eq (.var 0) (.var 1), .eq (.var 0) (.var 2)] :=
  let c := Term.var 0; let s := Term.var 1; let r := Term.var 2
  let t3 := binTerm 3; let t4 := binTerm 4
  let tail : List NNFForm := [.eq s r, .eq c s, .eq c r]
  have htail : noShadowSeq tail :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil))
  let l33 := bFoEqViaRight (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))) s r t3
    (List.mem_cons_of_mem _ List.mem_cons_self) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let l34 := bFoEqViaRight (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))) c r t4
    List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  let l43 := bFoEqViaRight (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))) c s t4
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  let l44 := bFoEqViaRight (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))) s r t4
    (List.mem_cons_of_mem _ List.mem_cons_self) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let m3 := bRot3Back rfl rfl rfl htail (bAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))
    (bRot3Front rfl rfl rfl htail l33) (bRot3Front rfl rfl rfl htail l34))
  let m4 := bRot3Back rfl rfl rfl htail (bAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))
    (bRot3Front rfl rfl rfl htail l43) (bRot3Front rfl rfl rfl htail l44))
  bSwap2 rfl rfl (noShadowSeq_cons_of rfl htail)
    (bAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))
      (bSwap2 rfl rfl (noShadowSeq_cons_of rfl htail) m3)
      (bSwap2 rfl rfl (noShadowSeq_cons_of rfl htail) m4))

/-- Pure-FO zero-`ringCtx` core for opposite-sector outsider elimination (lifted into `ringCtx` ONCE!). -/
private def bOppSectorCore :
    RWB [notFin5 (.var 0), notOutsider (.var 1), notOutsider (.var 2),
         .eq (.var 1) (.var 2), .eq (.var 0) (.var 1), .eq (.var 0) (.var 2),
         isInsider (.var 0)] :=
  let c := Term.var 0; let s := Term.var 1; let r := Term.var 2
  let sMid : List NNFForm := [notOutsider s, notOutsider r, .eq s r, .eq c s, .eq c r, isInsider c]
  have hsMid : noShadowSeq sMid :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil)))))
  let hit (k : Nat) (hk : k = 0 ∨ k = 1 ∨ k = 2) : RWB (.neq c (binTerm k) :: sMid) :=
    bWkPair (noShadowSeq_cons_of rfl hsMid)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      List.mem_cons_self (bOppHitInsider k hk)
  let wkOut {u : Term} (p : RWB [.neq c u, notOutsider s, notOutsider r, .eq s r, .eq c s, .eq c r]) :
      RWB (.neq c u :: sMid) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | h1
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp h3 with rfl | h4
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · rcases List.mem_cons.mp h4 with rfl | h5
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              · rcases List.mem_cons.mp h5 with rfl | h6
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                · cases h6) (noShadowSeq_cons_of rfl hsMid) p
  bAndIntro rfl rfl hsMid (hit 0 (.inl rfl))
    (bAndIntro rfl rfl hsMid (hit 1 (.inr (.inl rfl)))
      (bAndIntro rfl rfl hsMid (hit 2 (.inr (.inr rfl)))
        (bAndIntro rfl rfl hsMid (wkOut bOppOut3) (wkOut bOppOut4))))

def bOppositeSectorOutsiderElimInRing : RWB (oppositeSectorOutsiderElimForm :: ringCtx) :=
  let lits : List NNFForm :=
    [notFin5 (.var 0), notOutsider (.var 1), notOutsider (.var 2),
     .eq (.var 1) (.var 2), .eq (.var 0) (.var 1), .eq (.var 0) (.var 2), isInsider (.var 0)]
  have hlits : ∀ f ∈ lits, noShadowingNNF [] [] f = true := fun f hf => by
    simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let pOr : RWB (orList lits :: []) := bPackOrList noShadowSeq_nil lits hlits bOppSectorCore
  let pInRing : RWB (orList lits :: ringCtx) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hnil
      · exact List.mem_cons_self
      · cases hnil) (noShadowSeq_cons_of (noShadow_orList lits hlits) noShadowSeq_ringCtx) pOr
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pInRing))

theorem bOppositeSectorOutsiderElimInRing_bound_lt : bOppositeSectorOutsiderElimInRing.bound < 30000 := by decide

/-! ### Theorem 10 (`N4c`): Full Zero-Assumption 7-Site 11-Edge Moser Spindle 3-Colour Refutation -/

/-- Dual of `v ∈ {a, b, c}` in NNF: `v ≠ a ∧ (v ≠ b ∧ v ≠ c)`. -/
abbrev notIn3 (v a b c : Term) : NNFForm :=
  .and (.neq v a) (.and (.neq v b) (.neq v c))

/-- Top-level 3-way conjunction merge for `notIn3 v a b c`. -/
private def bMerge3 {Γ : List NNFForm} (hΓ : noShadowSeq Γ) (v a b c : Term)
    (pa : RWB (.neq v a :: Γ)) (pb : RWB (.neq v b :: Γ)) (pc : RWB (.neq v c :: Γ)) :
    RWB (notIn3 v a b c :: Γ) :=
  bAndIntro rfl rfl hΓ pa (bAndIntro rfl rfl hΓ pb pc)

/-- Helper for `bDiamondForceEq`: given fixed `(vx, vy, vz)` with `vx = c0`, `vy = p`, `vz = q`,
    where `{c0, p, q} = {a, b, c}`, splits `w ∈ {a, b, c}` in **3 leaves** (exact `(a,b,c)` order!). -/
private def bDiamondLeafW (x y z w a b c vx vy vz : Term)
    (ha : vx = a ∨ vy = a ∨ vz = a)
    (hb : vx = b ∨ vy = b ∨ vz = b)
    (hc : vx = c ∨ vy = c ∨ vz = c) :
    RWB [.neq x vx, .neq y vy, .neq z vz, notIn3 w a b c,
         .eq x y, .eq x z, .eq y z, .eq y w, .eq z w, .eq w x] :=
  let tail : List NNFForm := [.eq x y, .eq x z, .eq y z, .eq y w, .eq z w, .eq w x]
  have htail : noShadowSeq tail :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil)))))
  let baseW := .neq x vx :: .neq y vy :: .neq z vz :: tail
  have hbaseW : noShadowSeq baseW := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))
  let hitW (u : Term) (hu : vx = u ∨ vy = u ∨ vz = u) : RWB (.neq w u :: baseW) :=
    let loc := .neq w u :: baseW
    have hloc : noShadowSeq loc := noShadowSeq_cons_of rfl hbaseW
    if h1 : vx = u then
      bFoEqViaRight hloc w x u List.mem_cons_self (by rw [← h1]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
    else if h2 : vy = u then
      bFoEqViaRight hloc y w u (by rw [← h2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    else
      have h3 : vz = u := by rcases hu with h | h | h; exact False.elim (h1 h); exact False.elim (h2 h); exact h
      bFoEqViaRight hloc z w u (by rw [← h3]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  bRot4Back rfl rfl rfl rfl htail (bMerge3 hbaseW w a b c (hitW a ha) (hitW b hb) (hitW c hc))

/-- Helper for `bDiamondForceEq`: given distinct `(vx, vy)` inside `{a, b, c}`, splits `z ∈ {a, b, c}` in **5 leaves**! -/
private def bDiamondBranchXY (x y z w a b c vx vy : Term)
    (hxy_a : vx = a ∨ vy = a ∨ True)
    (ha : vx = a ∨ vy = a ∨ (vx = b ∧ vy = c ∨ vx = c ∧ vy = b))
    (hb : vx = b ∨ vy = b ∨ (vx = a ∧ vy = c ∨ vx = c ∧ vy = a))
    (hc : vx = c ∨ vy = c ∨ (vx = a ∧ vy = b ∨ vx = b ∧ vy = a)) :
    RWB [.neq x vx, .neq y vy, notIn3 z a b c, notIn3 w a b c,
         .eq x y, .eq x z, .eq y z, .eq y w, .eq z w, .eq w x] :=
  let tail : List NNFForm := [.eq x y, .eq x z, .eq y z, .eq y w, .eq z w, .eq w x]
  have htail : noShadowSeq tail :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil)))))
  let baseZ := .neq x vx :: .neq y vy :: notIn3 w a b c :: tail
  have hbaseZ : noShadowSeq baseZ := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail))
  let hitZ (u : Term) (hu : vx = u ∨ vy = u ∨ (vx = a ∨ vy = a ∨ u = a) ∧ (vx = b ∨ vy = b ∨ u = b) ∧ (vx = c ∨ vy = c ∨ u = c)) :
      RWB (.neq z u :: baseZ) :=
    let loc := .neq z u :: baseZ
    have hloc : noShadowSeq loc := noShadowSeq_cons_of rfl hbaseZ
    if h1 : vx = u then
      bFoEqViaRight hloc x z u (by rw [← h1]; exact List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    else if h2 : vy = u then
      bFoEqViaRight hloc y z u (by rw [← h2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    else
      have hcov : (vx = a ∨ vy = a ∨ u = a) ∧ (vx = b ∨ vy = b ∨ u = b) ∧ (vx = c ∨ vy = c ∨ u = c) := by
        rcases hu with h | h | h; exact False.elim (h1 h); exact False.elim (h2 h); exact h
      bRot3Front rfl rfl rfl (noShadowSeq_cons_of rfl htail)
        (bDiamondLeafW x y z w a b c vx vy u hcov.1 hcov.2.1 hcov.2.2)
  let _ := hxy_a
  have hA : vx = a ∨ vy = a ∨ (vx = a ∨ vy = a ∨ a = a) ∧ (vx = b ∨ vy = b ∨ a = b) ∧ (vx = c ∨ vy = c ∨ a = c) := by
    rcases ha with h | h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨.inr (.inr rfl), .inl h1, .inr (.inl h2)⟩)
    · exact .inr (.inr ⟨.inr (.inr rfl), .inr (.inl h2), .inl h1⟩)
  have hB : vx = b ∨ vy = b ∨ (vx = a ∨ vy = a ∨ b = a) ∧ (vx = b ∨ vy = b ∨ b = b) ∧ (vx = c ∨ vy = c ∨ b = c) := by
    rcases hb with h | h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨.inl h1, .inr (.inr rfl), .inr (.inl h2)⟩)
    · exact .inr (.inr ⟨.inr (.inl h2), .inr (.inr rfl), .inl h1⟩)
  have hC : vx = c ∨ vy = c ∨ (vx = a ∨ vy = a ∨ c = a) ∧ (vx = b ∨ vy = b ∨ c = b) ∧ (vx = c ∨ vy = c ∨ c = c) := by
    rcases hc with h | h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨.inl h1, .inr (.inl h2), .inr (.inr rfl)⟩)
    · exact .inr (.inr ⟨.inr (.inl h2), .inl h1, .inr (.inr rfl)⟩)
  bRot3Back rfl rfl rfl (noShadowSeq_cons_of rfl htail)
    (bMerge3 hbaseZ z a b c (hitZ a hA) (hitZ b hB) (hitZ c hC))

/-- **Compact 33-Leaf 3-Colour Diamond-Forcing Core (`RWB`, ZERO `ringCtx` needed!):**
    Proves `notIn3 x a b c, notIn3 y a b c, notIn3 z a b c, notIn3 w a b c,
    x = y, x = z, y = z, y = w, z = w, w = x` (3 × 11 = 33 FO leaves, ~40K RW symbols!). -/
def bDiamondForceEq (x y z w a b c : Term) :
    RWB [notIn3 x a b c, notIn3 y a b c, notIn3 z a b c, notIn3 w a b c,
         .eq x y, .eq x z, .eq y z, .eq y w, .eq z w, .eq w x] :=
  let tail : List NNFForm := [.eq x y, .eq x z, .eq y z, .eq y w, .eq z w, .eq w x]
  have htail : noShadowSeq tail :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil)))))
  let sZW := notIn3 z a b c :: notIn3 w a b c :: tail
  have hsZW : noShadowSeq sZW := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl htail)
  let eqXY (u : Term) : RWB (.neq y u :: .neq x u :: sZW) :=
    bFoEqViaRight (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsZW)) x y u
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  let sw {vx vy : Term} (p : RWB (.neq x vx :: .neq y vy :: sZW)) : RWB (.neq y vy :: .neq x vx :: sZW) :=
    bSwap2 rfl rfl hsZW p
  let mkX (vx : Term)
      (pa : RWB (.neq y a :: .neq x vx :: sZW))
      (pb : RWB (.neq y b :: .neq x vx :: sZW))
      (pc : RWB (.neq y c :: .neq x vx :: sZW)) :
      RWB (.neq x vx :: notIn3 y a b c :: sZW) :=
    bSwap2 rfl rfl hsZW (bMerge3 (noShadowSeq_cons_of rfl hsZW) y a b c pa pb pc)
  let pXa := mkX a (eqXY a)
    (sw (bDiamondBranchXY x y z w a b c a b (.inl rfl) (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    (sw (bDiamondBranchXY x y z w a b c a c (.inl rfl) (.inl rfl) (.inr (.inr (.inl ⟨rfl, rfl⟩))) (.inr (.inl rfl))))
  let pXb := mkX b
    (sw (bDiamondBranchXY x y z w a b c b a (.inr (.inl rfl)) (.inr (.inl rfl)) (.inl rfl) (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
    (eqXY b)
    (sw (bDiamondBranchXY x y z w a b c b c (.inr (.inr trivial)) (.inr (.inr (.inl ⟨rfl, rfl⟩))) (.inl rfl) (.inr (.inl rfl))))
  let pXc := mkX c
    (sw (bDiamondBranchXY x y z w a b c c a (.inr (.inl rfl)) (.inr (.inl rfl)) (.inr (.inr (.inr ⟨rfl, rfl⟩))) (.inl rfl)))
    (sw (bDiamondBranchXY x y z w a b c c b (.inr (.inr trivial)) (.inr (.inr (.inr ⟨rfl, rfl⟩))) (.inr (.inl rfl)) (.inl rfl)))
    (eqXY c)
  bMerge3 (noShadowSeq_cons_of rfl hsZW) x a b c pXa pXb pXc

/-- The 18-literal Moser spindle refutation matrix (7 membership negations + 11 edge equalities)
    over vertices `v0..v6` (`var 0..6`) and 3 insider palette colours `a, b, c` (`var 7..9`). -/
def moserSpindleLiterals : List NNFForm :=
  let v0 := Term.var 0; let v1 := Term.var 1; let v2 := Term.var 2; let v3 := Term.var 3
  let v4 := Term.var 4; let v5 := Term.var 5; let v6 := Term.var 6
  let a := Term.var 7; let b := Term.var 8; let c := Term.var 9
  [ notIn3 v0 a b c, notIn3 v1 a b c, notIn3 v2 a b c, notIn3 v3 a b c,
    notIn3 v4 a b c, notIn3 v5 a b c, notIn3 v6 a b c,
    .eq v0 v1, .eq v0 v2, .eq v1 v2, .eq v1 v3, .eq v2 v3,
    .eq v0 v4, .eq v0 v5, .eq v4 v5, .eq v4 v6, .eq v5 v6, .eq v3 v6 ]

/-- **Full 7-Vertex 11-Edge Moser Spindle 3-Colourability Refutation (`25d736e1` in pure FO `CertRW`):**
    `∀ v0..v6 a b c, (⋀_{i<7} v_i ∈ {a,b,c}) → ¬(⋀_{e ∈ Moser11} v_{e.1} ≠ v_{e.2})`. -/
def moserSpindleSevenSiteRefutationForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] (orList moserSpindleLiterals)

private theorem moserSpindleLiterals_noShadow :
    ∀ f ∈ moserSpindleLiterals, noShadowingNNF [] [] f = true := fun f hf => by
  simp only [moserSpindleLiterals, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Pure-FO zero-`ringCtx` 2-cut Moser spindle refutation (lifted into `ringCtx` ONCE at the end!). -/
private def bMoserSpindleCore : RWB moserSpindleLiterals :=
  let v0 := Term.var 0; let v1 := Term.var 1; let v2 := Term.var 2; let v3 := Term.var 3
  let v4 := Term.var 4; let v5 := Term.var 5; let v6 := Term.var 6
  let a := Term.var 7; let b := Term.var 8; let c := Term.var 9
  have hLits := moserSpindleLiterals_noShadow
  let m0 : notIn3 v0 a b c ∈ moserSpindleLiterals := List.mem_cons_self
  let m1 : notIn3 v1 a b c ∈ moserSpindleLiterals := List.mem_cons_of_mem _ List.mem_cons_self
  let m2 : notIn3 v2 a b c ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let m3 : notIn3 v3 a b c ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let m4 : notIn3 v4 a b c ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let m5 : notIn3 v5 a b c ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  let m6 : notIn3 v6 a b c ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  let e01 : .eq v0 v1 ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  let e02 : .eq v0 v2 ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  let e12 : .eq v1 v2 ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  let e13 : .eq v1 v3 ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
  let e23 : .eq v2 v3 ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
  let e04 : .eq v0 v4 ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
  let e05 : .eq v0 v5 ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))))
  let e45 : .eq v4 v5 ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))))
  let e46 : .eq v4 v6 ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))))))
  let e56 : .eq v5 v6 ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))))))
  let e36 : .eq v3 v6 ∈ moserSpindleLiterals := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))))))))
  let pD1 : RWB (.eq v3 v0 :: moserSpindleLiterals) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ m0
      · exact List.mem_cons_of_mem _ m1
      · exact List.mem_cons_of_mem _ m2
      · exact List.mem_cons_of_mem _ m3
      · exact List.mem_cons_of_mem _ e01
      · exact List.mem_cons_of_mem _ e02
      · exact List.mem_cons_of_mem _ e12
      · exact List.mem_cons_of_mem _ e13
      · exact List.mem_cons_of_mem _ e23
      · exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl hLits) (bDiamondForceEq v0 v1 v2 v3 a b c)
  let pD2 : RWB (.eq v6 v0 :: moserSpindleLiterals) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ m0
      · exact List.mem_cons_of_mem _ m4
      · exact List.mem_cons_of_mem _ m5
      · exact List.mem_cons_of_mem _ m6
      · exact List.mem_cons_of_mem _ e04
      · exact List.mem_cons_of_mem _ e05
      · exact List.mem_cons_of_mem _ e45
      · exact List.mem_cons_of_mem _ e46
      · exact List.mem_cons_of_mem _ e56
      · exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl hLits) (bDiamondForceEq v0 v4 v5 v6 a b c)
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact e36
    · exact ht) hLits (bTrans hLits pD1 (bSymm hLits pD2))

def bMoserSpindleSevenSiteRefutationInRing : RWB (moserSpindleSevenSiteRefutationForm :: ringCtx) :=
  let pOr : RWB (orList moserSpindleLiterals :: []) :=
    bPackOrList noShadowSeq_nil moserSpindleLiterals moserSpindleLiterals_noShadow bMoserSpindleCore
  let pInRing : RWB (orList moserSpindleLiterals :: ringCtx) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hnil
      · exact List.mem_cons_self
      · cases hnil)
      (noShadowSeq_cons_of (noShadow_orList moserSpindleLiterals moserSpindleLiterals_noShadow) noShadowSeq_ringCtx) pOr
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl
    (bAllRing 5 rfl (bAllRing 6 rfl (bAllRing 7 rfl (bAllRing 8 rfl (bAllRing 9 rfl pInRing)))))))))

theorem bMoserSpindleSevenSiteRefutationInRing_bound_lt :
    bMoserSpindleSevenSiteRefutationInRing.bound < 250000 := by
  decide

/-! ## Part 5: Master Combined `CertRW` / `RWProof`, Concrete `rwLen < 2^26`, & `Nat` Extraction -/

/-- Single closed NNF sentence conjoining ALL 10 N1 + N2 + N4 theorems. -/
def e11MixedWindowAndSpindleFullForm : NNFForm :=
  .and contactBudgetClearedForm
    (.and contactBudgetAffordableForm
      (.and mixedE3SelectionFubiniForm
        (.and spindleEscapeAndCoverForm
          (.and finitePaletteChain20PairForm
            (.and cycleOrForestCensusForm
              (.and fourCycleDiagonalCoverageForm
                (.and tickMarginScale24Clearance12Form
                  (.and oppositeSectorOutsiderElimForm
                    moserSpindleSevenSiteRefutationForm))))))))

/-- Exact zero-shadowing certificate: `noShadowingNNF [] [] = true` by `rfl`! -/
theorem e11MixedWindowAndSpindleFull_noShadowing :
    noShadowingNNF [] [] e11MixedWindowAndSpindleFullForm = true := rfl

/-- All 10 theorems conjoined inside the shared `ringCtx` (discharged ONCE at the top!). -/
def bE11MixedWindowAndSpindleInRing : RWB (e11MixedWindowAndSpindleFullForm :: ringCtx) :=
  bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 30200000 bContactBudgetClearedInRing bContactBudgetClearedInRing_bound_lt)
    (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 3900000 bContactBudgetAffordableInRing bContactBudgetAffordableInRing_bound_lt)
      (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 1300000 bMixedE3SelectionFubiniInRing bMixedE3SelectionFubiniInRing_bound_lt)
        (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 16900000 bSpindleEscapeAndCoverInRing bSpindleEscapeAndCoverInRing_bound_lt)
          (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 400000 bFinitePaletteChain20PairInRing bFinitePaletteChain20PairInRing_bound_lt)
            (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 3800000 bCycleOrForestCensusInRing bCycleOrForestCensusInRing_bound_lt)
              (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 70000 bFourCycleDiagonalCoverageInRing bFourCycleDiagonalCoverageInRing_bound_lt)
                (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 1200000 bTickMarginScale24Clearance12InRing bTickMarginScale24Clearance12InRing_bound_lt)
                  (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 30000 bOppositeSectorOutsiderElimInRing bOppositeSectorOutsiderElimInRing_bound_lt)
                    (bCap 250000 bMoserSpindleSevenSiteRefutationInRing bMoserSpindleSevenSiteRefutationInRing_bound_lt)))))))))

/-- Explicit concrete `rwLen` bound inside `ringCtx`: `< 58,500,000`. -/
theorem bE11MixedWindowAndSpindleInRing_bound_lt :
    bE11MixedWindowAndSpindleInRing.bound < 58500000 := by decide

/-- **Master Literal `checkDomain`-Certified `TargetCalculus.RWProof` Term** discharging `ringCtx`
    ONCE and proving ALL 10 N1 + N2 + N4 theorems! -/
def certE11MixedWindowAndSpindleFull : CertRW [e11MixedWindowAndSpindleFullForm] :=
  certDischargeRingCtx e11MixedWindowAndSpindleFull_noShadowing bE11MixedWindowAndSpindleInRing.cert

/-- Exact `checkDomain` witness for `certE11MixedWindowAndSpindleFull`. -/
theorem certE11MixedWindowAndSpindleFull_checkDomain :
    checkDomain certE11MixedWindowAndSpindleFull.1 :=
  certE11MixedWindowAndSpindleFull.2

/-- **Proved Explicit Concrete `rwLen` Upper Bound:** `< 2 ^ 26` (`67,108,864`)! -/
theorem certE11MixedWindowAndSpindleFull_rwLen_lt_2pow26 :
    rwLen certE11MixedWindowAndSpindleFull.1 < 2 ^ 26 := by
  have hDis := certDischargeRingCtx_rwLen_le e11MixedWindowAndSpindleFull_noShadowing
    bE11MixedWindowAndSpindleInRing.cert
  have hIn := Nat.lt_of_le_of_lt bE11MixedWindowAndSpindleInRing.hle
    bE11MixedWindowAndSpindleInRing_bound_lt
  have hLen : nnfLen e11MixedWindowAndSpindleFullForm < 6000 := by decide
  change rwLen (certDischargeRingCtx e11MixedWindowAndSpindleFull_noShadowing
    bE11MixedWindowAndSpindleInRing.cert).1 < 2 ^ 26
  omega

/-- Corollary: `rwLen < 2 ^ 40`. -/
theorem certE11MixedWindowAndSpindleFull_rwLen_lt_2pow40 :
    rwLen certE11MixedWindowAndSpindleFull.1 < 2 ^ 40 :=
  Nat.lt_trans certE11MixedWindowAndSpindleFull_rwLen_lt_2pow26 (by decide)

/-- Standard-model soundness of `certE11MixedWindowAndSpindleFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certE11MixedWindowAndSpindleFull_sound (env : Env) :
    holdsNNF env e11MixedWindowAndSpindleFullForm := by
  have h := rwProof_sound_sequent certE11MixedWindowAndSpindleFull.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

private theorem updateNum_beq_loc (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

private theorem eq_of_eval_bin {env : Env} {t1 t2 : Term} {n1 n2 : Nat}
    (h1 : evalTerm env.1 t1 = n1) (h2 : evalTerm env.1 t2 = n2)
    (heq : holdsNNF env (.eq t1 t2)) : n1 = n2 := by
  rw [← h1, ← h2]; exact heq

/-- **Direct `Nat` Theorem Extraction** from the single kernel-verified `TargetCalculus.RWProof`
    term `certE11MixedWindowAndSpindleFull` (all 10 N1 + N2 + N4 theorems)! -/
theorem certE11MixedWindowAndSpindleFull_extract_nat (env : Env) :
    -- N1a: ContactBudget cleared identities + universal `e`-scaled inequality
    (((5 * 34359738368 = 171798691840) ∧ ((1296 * 169) * 65536 = 14353956864) ∧
      ((1 + 171798691840) + 14353956864 = 186152648705) ∧
      (186152648705 + 913358979071 = 1099511627776)) ∧
     (∀ e a b : Nat, 1 ≤ e → a ≤ e → b ≤ e →
       a + (171798691840 * e + 14353956864 * b) < 1099511627776 * e)) ∧
    -- N1b: ContactBudget affordable
    ((∀ m : Nat, 1 ≤ m → 7 * m < 16 * m) ∧ (7 * 262144 < 4194304)) ∧
    -- N1c: MixedE3Selection `7/8 > 1/2` Fubini & `q(n,g,e) = e + 3n + g + 22` precision arithmetic
    ((∀ L B : Nat, 1 ≤ L → 8 * L < 8 * B + L → 4 * L < 8 * B) ∧
     (∀ n g e : Nat,
       (e + (3 * n + (g + 21))) + (n + 1) = e + (4 * n + (g + 22)) ∧
       (e + (3 * n + (g + 21))) < (e + (3 * n + (g + 22))))) ∧
    -- N1d: Spindle escape & `699/2048 < 1/2` paper cover
    (((7 * (169 * 74) + 11 * 65536) + 3385866 = 4194304) ∧
     (4 * (7 * (256 * 74) + 11 * (5 * 4096)) = 699 * 2048) ∧ (2 * 699 < 2048)) ∧
    -- N2a: 20-pair chain pigeonhole
    ((5 * 4 = 20) ∧ (∀ K T D S : Nat, ((5 * 4) * K) * T < D → D ≤ S → ((5 * 4) * K) * T < S)) ∧
    -- N2b: Cycle-or-forest census
    (((10 + 15) + 12 = 37) ∧ (5 * (5 * 5) = 125) ∧ (125 + 37 = 162) ∧ (162 < 1024) ∧
     (∀ c : Nat, (c < 125 ∨ c < 162) → c < 162)) ∧
    -- N2c: 4-cycle diagonal coverage
    (∀ x : Nat, (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) → x ≠ 4 → (x = 0 ∨ x = 2) ∨ (x = 1 ∨ x = 3)) ∧
    -- N4a: Scale `2^24` tick-margin clearance `12`
    (((6 * (1 + 1) = 12) ∧ (4096 * 4096 = 16777216)) ∧
     (∀ L R e1 e2 : Nat, L + 12 < R → e1 ≤ 6 → e2 ≤ 6 → (L + e1) + e2 < R)) ∧
    -- N4b: Opposite-sector outsider elimination
    (∀ c s r : Nat, (c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) →
      (s = 3 ∨ s = 4) → (r = 3 ∨ r = 4) → s ≠ r → c ≠ s → c ≠ r → (c = 0 ∨ c = 1 ∨ c = 2)) ∧
    -- N4c: Full 7-site 11-edge Moser spindle 3-colour refutation
    (∀ v0 v1 v2 v3 v4 v5 v6 a b c : Nat,
      (v0 = a ∨ v0 = b ∨ v0 = c) → (v1 = a ∨ v1 = b ∨ v1 = c) → (v2 = a ∨ v2 = b ∨ v2 = c) →
      (v3 = a ∨ v3 = b ∨ v3 = c) → (v4 = a ∨ v4 = b ∨ v4 = c) → (v5 = a ∨ v5 = b ∨ v5 = c) →
      (v6 = a ∨ v6 = b ∨ v6 = c) →
      ¬(v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
        v0 ≠ v4 ∧ v0 ≠ v5 ∧ v4 ≠ v5 ∧ v4 ≠ v6 ∧ v5 ≠ v6 ∧ v3 ≠ v6)) := by
  have h := certE11MixedWindowAndSpindleFull_sound env
  rcases h with ⟨⟨h1g, h1u⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, ⟨h4a, h4b, h4c⟩,
                 ⟨h5a, h5b⟩, ⟨h6a, h6b, h6c, h6d, h6e⟩, h7, ⟨⟨h8a, h8b⟩, h8c⟩, h9, h10⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · -- N1a ground
    dsimp only [contactBudgetGroundForm, holdsNNF, evalTerm] at h1g
    repeat rw [evalTerm_binTerm] at h1g
    exact h1g
  · -- N1a universal
    intro e a b he ha hb
    have h' := h1u e a b
    simp only [holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hne | hna | hnb | ⟨w, hw⟩
    · exact False.elim (hne (e - 1) (by omega))
    · exact False.elim (hna (e - a) (by omega))
    · exact False.elim (hnb (e - b) (by omega))
    · omega
  · -- N1b universal
    intro m hm
    have h' := h2a m
    simp only [holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno | ⟨w, hw⟩
    · exact False.elim (hno (m - 1) (by omega))
    · omega
  · -- N1b ground
    simp only [holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, ↓reduceIte] at h2b
    rcases h2b with ⟨w, hw⟩; omega
  · -- N1c Fubini 7/8 > 1/2
    intro L B hL hlt
    have h' := h3a L B
    simp only [holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hnL | hnlt | ⟨w, hw⟩
    · exact False.elim (hnL (L - 1) (by omega))
    · exact False.elim (hnlt (8 * B + L - 8 * L - 1) (by omega))
    · omega
  · -- N1c precision cancel
    intro n g e
    have h' := h3b n g e
    simp only [holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with ⟨heq, ⟨w, hw⟩⟩
    exact ⟨heq, by omega⟩
  · -- N1d escape
    exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h4a
  · -- N1d 699/2048 identity
    exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm])
      (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) h4b
  · -- N1d 2*699 < 2048
    simp only [holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, ↓reduceIte] at h4c
    rcases h4c with ⟨w, hw⟩; omega
  · -- N2a 5*4=20
    exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h5a
  · -- N2a 20-pair pigeonhole
    intro K T D S hlt hle
    have h' := h5b K T D S
    simp only [holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hn1 | hn2 | ⟨w, hw⟩
    · exact False.elim (hn1 (D - ((5 * 4) * K) * T - 1) (by omega))
    · exact False.elim (hn2 (S - D) (by omega))
    · omega
  · -- N2b 37
    exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h6a
  · -- N2b 125
    exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h6b
  · -- N2b 162
    exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h6c
  · -- N2b 162 < 1024
    simp only [holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, ↓reduceIte] at h6d
    rcases h6d with ⟨w, hw⟩; omega
  · -- N2b branch
    intro c hc
    have h' := h6e c
    simp only [holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with ⟨hn1, hn2⟩ | ⟨w, hw⟩
    · rcases hc with h125 | h162
      · exact False.elim (hn1 (125 - c - 1) (by omega))
      · exact False.elim (hn2 (162 - c - 1) (by omega))
    · omega
  · -- N2c 4-cycle coverage
    intro x hx hne4
    have h' := h7 x
    simp only [holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, ↓reduceIte] at h'
    rcases h' with ⟨h0, h1, h2, h3, h4⟩ | heq4 | hcov
    · rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 rfl)
      · exact False.elim (h2 rfl)
      · exact False.elim (h3 rfl)
      · exact False.elim (h4 rfl)
    · exact False.elim (hne4 heq4)
    · exact hcov
  · -- N4a 6*(1+1)=12
    exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h8a
  · -- N4a 4096*4096=16777216
    exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h8b
  · -- N4a tick clearance 12
    intro L R e1 e2 hlt h1 h2
    have h' := h8c L R e1 e2
    simp only [holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hn0 | hn1 | hn2 | ⟨w, hw⟩
    · exact False.elim (hn0 (R - (L + 12) - 1) (by omega))
    · exact False.elim (hn1 (6 - e1) (by omega))
    · exact False.elim (hn2 (6 - e2) (by omega))
    · omega
  · -- N4b opposite-sector outsider elimination
    intro c s r hc hs hr hsr hcs hcr
    have h' := h9 c s r
    simp only [orList, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with ⟨h0, h1, h2, h3, h4⟩ | ⟨hs3, hs4⟩ | ⟨hr3, hr4⟩ | hEqSR | hEqCS | hEqCR | hIn
    · rcases hc with h | h | h | h | h
      · exact False.elim (h0 h)
      · exact False.elim (h1 h)
      · exact False.elim (h2 h)
      · exact False.elim (h3 h)
      · exact False.elim (h4 h)
    · rcases hs with h | h
      · exact False.elim (hs3 h)
      · exact False.elim (hs4 h)
    · rcases hr with h | h
      · exact False.elim (hr3 h)
      · exact False.elim (hr4 h)
    · exact False.elim (hsr hEqSR)
    · exact False.elim (hcs hEqCS)
    · exact False.elim (hcr hEqCR)
    · exact hIn
  · -- N4c Moser spindle 7-site 11-edge refutation
    intro v0 v1 v2 v3 v4 v5 v6 a b c hv0 hv1 hv2 hv3 hv4 hv5 hv6 hedges
    have h' := h10 v0 v1 v2 v3 v4 v5 v6 a b c
    simp only [wrapAllVars, orList, moserSpindleLiterals, notIn3, holdsNNF, evalTerm,
      envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases hedges with ⟨e01, e02, e12, e13, e23, e04, e05, e45, e46, e56, e36⟩
    rcases h' with ⟨na, nb, nc⟩ | ⟨na, nb, nc⟩ | ⟨na, nb, nc⟩ | ⟨na, nb, nc⟩ |
                   ⟨na, nb, nc⟩ | ⟨na, nb, nc⟩ | ⟨na, nb, nc⟩ |
                   h | h | h | h | h | h | h | h | h | h | h
    · rcases hv0 with h | h | h; exact na h; exact nb h; exact nc h
    · rcases hv1 with h | h | h; exact na h; exact nb h; exact nc h
    · rcases hv2 with h | h | h; exact na h; exact nb h; exact nc h
    · rcases hv3 with h | h | h; exact na h; exact nb h; exact nc h
    · rcases hv4 with h | h | h; exact na h; exact nb h; exact nc h
    · rcases hv5 with h | h | h; exact na h; exact nb h; exact nc h
    · rcases hv6 with h | h | h; exact na h; exact nb h; exact nc h
    · exact e01 h
    · exact e02 h
    · exact e12 h
    · exact e13 h
    · exact e23 h
    · exact e04 h
    · exact e05 h
    · exact e45 h
    · exact e46 h
    · exact e56 h
    · exact e36 h

end ProtocolC.CompiledE11MixedWindowAndSpindleRW
