import ProtocolC.DeGrey31VertexCoreAndHexCluster
import ProtocolC.AlgebraicUnitDistanceCertificate

/-!
# Protocol C (`PC-DE-GREY-ROTATED`): Exact Algebraic Rotation of `H_19` (`Biquad311` & `Biquad35`) & Forced Monochromatic `√3`-Pairs on the 37-Vertex Unit-Distance Graph `G_37`

Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.DeGrey31VertexCoreAndHexCluster` +
`ProtocolC.AlgebraicUnitDistanceCertificate` ONLY — zero external libraries, zero
unproven placeholders, zero compiler-trusted evaluation, zero custom axioms, zero
hardcoded paths).

Formally breaks the `parityColor4` escape hatch of `DeGrey31VertexCoreAndHexCluster` using the
exact geometric rotation mechanism behind de Grey's 2018 5-chromatic unit-distance proof:
1. **Exact `Biquad311` (`(1/12)ℤ[√3, √11]²`) Embedding of `H_19` & Moser-Angle Rotation
   (`cos θ = 5/6, sin θ = √11/6`):**
   - `eisenToBiquad311 ⟨a, b⟩ := (⟨12a + 6b, 0, 0, 0⟩, ⟨0, 6b, 0, 0⟩)` proving exact
     `Biquad311.sqDist (eisenToBiquad311 u) (eisenToBiquad311 v) = ⟨144 * eisenNorm (eisenSub u v), 0, 0, 0⟩`,
     certifying all `42` edges of `H_19` at exact squared distance `⟨144, 0, 0, 0⟩`.
   - Exact Moser-angle rotation `rotMoserBiquad` (`cos θ = 5/6, sin θ = √11/6`, scaled by `6`):
     fixes the origin, scales squared distance by `36` (so unit edges have `sqDist = ⟨5184, 0, 0, 0⟩ = 72²`),
     and connects all `6` norm-`3` (`√3`-shell) vertices of `H_19` to their rotated images by
     EXACT unit distance `⟨5184, 0, 0, 0⟩` (`|v - rot_θ(v)|² = 3 · 2(1 - 5/6) = 1`)!
2. **Exact `Biquad35` (`(1/16)ℤ[√3, √5]²`) Rotation (`cos φ = 7/8, sin φ = √15/8`) &
   37-Vertex Exact Unit-Distance Graph `G_37 = H_19 ∪ rot_φ(H_19)`:**
   - `eisenToBiquad35 ⟨a, b⟩ := (⟨16a + 8b, 0, 0, 0⟩, ⟨0, 8b, 0, 0⟩)` and
     `rotPhiBiquad35 ⟨a, b⟩ := (⟨14a + 7b, 0, -3b, 0⟩, ⟨0, 7b, 0, 2a + b⟩)`, both proving exact
     squared distance `⟨256 * eisenNorm (eisenSub u v), 0, 0, 0⟩` (unit `sqDist = ⟨256, 0, 0, 0⟩ = 16²`).
   - Exact bridge edges: all `6` norm-`4` corners `h19Vertex 13..18` satisfy
     `Biquad35.sqDist (eisenToBiquad35 v) (rotPhiBiquad35 v) = ⟨256, 0, 0, 0⟩`
     (`|v - rot_φ(v)|² = 4 · 2(1 - 7/8) = 1`).
   - Certified `ExactUnitGraph Biquad35 37` (`g37UnitGraph`): all `37` vertices pairwise distinct
     (`g37Vertex_injective`), all `90` edges (`42 + 42 + 6`) exact unit distance (`g37_all_90_edges_unit`),
     and exact chromatic number `χ(G_37) = 3` (`g37_not_2_colorable`, `g37_3_colorable`, `g37_4_colorable`).
3. **Master 4-Color Obstruction (`rotatedH19_37_every_4col_has_mono_sqrt3`):**
   - Proves that in **EVERY** proper 4-coloring `c : Fin 37 → Fin 4` of `G_37`, the `parityColor4`
     escape hatch is eliminated by the unit-distance norm-4 corner bridges, forcing:
     (a) some embedded `H_7` wheel in `G_37` to have `≥ 2` monochromatic `√3`-pairs on its rim
         (`rotatedH19_37_every_4col_has_wheel_sqrt3_density`), and
     (b) an explicit pair of vertices `u, v : Fin 37` with `c u = c v` at EXACT algebraic squared
         distance `⟨768, 0, 0, 0⟩ = 3 * 256` (`dist = √3`!).
-/

namespace ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3

open ProtocolC.E11DiscreteGridArithmetic
open ProtocolC.AlgebraicPlaneAndPolynomialArith
open ProtocolC.AlgebraicUnitDistanceCertificate
open ProtocolC.GolombAndDeGreyCores
open ProtocolC.SixChromaticObstructionsAndPairAverages
open ProtocolC.DeGreyWheelAndEisensteinColoring
open ProtocolC.DeGrey31VertexCoreAndHexCluster

/-! ## Part 1: Exact `Biquad311` Embedding of `H_19` & Moser-Angle Rotation (`cos θ = 5/6, sin θ = √11/6`) -/

/-- Exact embedding of `ℤ[ω]` into `(1/12)ℤ[√3, √11]²`:
    `a + bω ↦ ((12a + 6b)/12, (6b√3)/12)`. -/
def eisenToBiquad311 (v : Eisenstein) : Biquad311 × Biquad311 :=
  (⟨12 * v.a + 6 * v.b, 0, 0, 0⟩, ⟨0, 6 * v.b, 0, 0⟩)

/-- Exact squared-distance preservation:
    `Biquad311.sqDist (eisenToBiquad311 u) (eisenToBiquad311 v) = ⟨144 * eisenNorm (eisenSub u v), 0, 0, 0⟩`. -/
theorem eisenToBiquad311_sqDist_eq (u v : Eisenstein) :
    Biquad311.sqDist (eisenToBiquad311 u) (eisenToBiquad311 v) =
      ⟨144 * eisenNorm (eisenSub u v), 0, 0, 0⟩ := by
  cases u with
  | mk ua ub =>
    cases v with
    | mk va vb =>
      let da := ua - va
      let db := ub - vb
      have hdx : (12 * ua + 6 * ub) - (12 * va + 6 * vb) = 12 * da + 6 * db := by
        dsimp only [da, db]; omega
      have hdy : 6 * ub - 6 * vb = 6 * db := by dsimp only [db]; omega
      unfold Biquad311.sqDist Biquad311.sub Biquad311.add Biquad311.mul eisenToBiquad311 eisenNorm eisenSub
      simp only [Int.sub_zero, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
        hdx, hdy, Biquad311.mk.injEq]
      refine ⟨?_, trivial, trivial, trivial⟩
      have h1 : (12 * da + 6 * db) * (12 * da + 6 * db) =
          144 * (da * da) + 144 * (da * db) + 36 * (db * db) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have m1 : 12 * da * (12 * da) = 144 * (da * da) := by
          rw [Int.mul_assoc 12 da (12 * da), Int.mul_left_comm da 12 da, ← Int.mul_assoc]; omega
        have m2 : 12 * da * (6 * db) = 72 * (da * db) := by
          rw [Int.mul_assoc 12 da (6 * db), Int.mul_left_comm da 6 db, ← Int.mul_assoc]; omega
        have m3 : 6 * db * (12 * da) = 72 * (da * db) := by
          rw [Int.mul_assoc 6 db (12 * da), Int.mul_left_comm db 12 da, Int.mul_comm db da,
              ← Int.mul_assoc]; omega
        have m4 : 6 * db * (6 * db) = 36 * (db * db) := by
          rw [Int.mul_assoc 6 db (6 * db), Int.mul_left_comm db 6 db, ← Int.mul_assoc]; omega
        omega
      have h2 : 3 * (6 * db) * (6 * db) = 108 * (db * db) := by
        rw [Int.mul_assoc 3 (6 * db) (6 * db), Int.mul_assoc 6 db (6 * db),
            Int.mul_left_comm db 6 db, ← Int.mul_assoc 6 6 (db * db), ← Int.mul_assoc]
        omega
      dsimp only [da, db] at h1 h2 ⊢
      omega

/-- Embedded `H_19` vertices in `(1/12)ℤ[√3, √11]²`. -/
def h19Biquad (i : Fin 19) : Biquad311 × Biquad311 :=
  eisenToBiquad311 (h19Vertex i)

/-- All `42` unit edges of `H_19` have exact algebraic squared distance `⟨144, 0, 0, 0⟩` in `Biquad311`. -/
theorem h19Biquad_all_42_edges_unit :
    ∀ e ∈ h19UnitEdges,
      Biquad311.sqDist (h19Biquad e.1) (h19Biquad e.2) = ⟨144, 0, 0, 0⟩ := by
  intro e he
  unfold h19Biquad
  rw [eisenToBiquad311_sqDist_eq, h19_all_42_edges_unit e he]
  rfl

/-- Exact Moser-angle rotation (`cos θ = 5/6, sin θ = √11/6`, scaled by `6`) on `Biquad311 × Biquad311`:
    `(x, y) ↦ (5x - √11·y, √11·x + 5y)`. -/
def rotMoserBiquad (p : Biquad311 × Biquad311) : Biquad311 × Biquad311 :=
  let cθ : Biquad311 := ⟨5, 0, 0, 0⟩
  let sθ : Biquad311 := ⟨0, 0, 1, 0⟩
  (Biquad311.sub (Biquad311.mul cθ p.1) (Biquad311.mul sθ p.2),
   Biquad311.add (Biquad311.mul sθ p.1) (Biquad311.mul cθ p.2))

/-- Scaling by `6` in `Biquad311 × Biquad311` (matching `rotMoserBiquad`'s denominator `6`). -/
def scale6Biquad311 (p : Biquad311 × Biquad311) : Biquad311 × Biquad311 :=
  (Biquad311.mul ⟨6, 0, 0, 0⟩ p.1, Biquad311.mul ⟨6, 0, 0, 0⟩ p.2)

theorem rotMoserBiquad_origin :
    rotMoserBiquad (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) = (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) := rfl

/-- Exact squared-distance scaling (`× 36`) of `rotMoserBiquad` on embedded Eisenstein points:
    unit edges (`N = 1`) map to exact `sqDist = ⟨5184, 0, 0, 0⟩ = 72²`! -/
theorem rotMoserBiquad_eisen_sqDist (u v : Eisenstein) :
    Biquad311.sqDist (rotMoserBiquad (eisenToBiquad311 u)) (rotMoserBiquad (eisenToBiquad311 v)) =
      ⟨5184 * eisenNorm (eisenSub u v), 0, 0, 0⟩ := by
  cases u with
  | mk ua ub =>
    cases v with
    | mk va vb =>
      let da := ua - va
      let db := ub - vb
      unfold rotMoserBiquad eisenToBiquad311 Biquad311.sqDist Biquad311.sub Biquad311.add Biquad311.mul eisenNorm eisenSub
      simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.sub_zero,
        Int.zero_sub, Int.one_mul, Biquad311.mk.injEq]
      have h1 : 5 * (12 * ua + 6 * ub) - 5 * (12 * va + 6 * vb) = 60 * da + 30 * db := by
        dsimp only [da, db]; omega
      have h2 : -(6 * ub) - -(6 * vb) = -(6 * db) := by dsimp only [db]; omega
      have h3 : 5 * (6 * ub) - 5 * (6 * vb) = 30 * db := by dsimp only [db]; omega
      have h4 : (12 * ua + 6 * ub) - (12 * va + 6 * vb) = 12 * da + 6 * db := by
        dsimp only [da, db]; omega
      rw [h1, h2, h3, h4]
      refine ⟨?_, trivial, trivial, ?_⟩
      · have p1 : (60 * da + 30 * db) * (60 * da + 30 * db) =
            3600 * (da * da) + 3600 * (da * db) + 900 * (db * db) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          have m1 : 60 * da * (60 * da) = 3600 * (da * da) := by
            rw [Int.mul_assoc 60 da (60 * da), Int.mul_left_comm da 60 da, ← Int.mul_assoc]; omega
          have m2 : 60 * da * (30 * db) = 1800 * (da * db) := by
            rw [Int.mul_assoc 60 da (30 * db), Int.mul_left_comm da 30 db, ← Int.mul_assoc]; omega
          have m3 : 30 * db * (60 * da) = 1800 * (da * db) := by
            rw [Int.mul_assoc 30 db (60 * da), Int.mul_left_comm db 60 da, Int.mul_comm db da,
                ← Int.mul_assoc]; omega
          have m4 : 30 * db * (30 * db) = 900 * (db * db) := by
            rw [Int.mul_assoc 30 db (30 * db), Int.mul_left_comm db 30 db, ← Int.mul_assoc]; omega
          omega
        have p2 : 33 * -(6 * db) * -(6 * db) = 1188 * (db * db) := by
          rw [Int.mul_neg 33 (6 * db), Int.neg_mul_neg, Int.mul_assoc 33 (6 * db) (6 * db),
              Int.mul_assoc 6 db (6 * db), Int.mul_left_comm db 6 db,
              ← Int.mul_assoc 6 6 (db * db), ← Int.mul_assoc]
          omega
        have p3 : 3 * (30 * db) * (30 * db) = 2700 * (db * db) := by
          rw [Int.mul_assoc 3 (30 * db) (30 * db), Int.mul_assoc 30 db (30 * db),
              Int.mul_left_comm db 30 db, ← Int.mul_assoc 30 30 (db * db), ← Int.mul_assoc]
          omega
        have p4 : 11 * (12 * da + 6 * db) * (12 * da + 6 * db) =
            1584 * (da * da) + 1584 * (da * db) + 396 * (db * db) := by
          rw [Int.mul_assoc 11 (12 * da + 6 * db) (12 * da + 6 * db)]
          have sq : (12 * da + 6 * db) * (12 * da + 6 * db) =
              144 * (da * da) + 144 * (da * db) + 36 * (db * db) := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add]
            have m1 : 12 * da * (12 * da) = 144 * (da * da) := by
              rw [Int.mul_assoc 12 da (12 * da), Int.mul_left_comm da 12 da, ← Int.mul_assoc]; omega
            have m2 : 12 * da * (6 * db) = 72 * (da * db) := by
              rw [Int.mul_assoc 12 da (6 * db), Int.mul_left_comm da 6 db, ← Int.mul_assoc]; omega
            have m3 : 6 * db * (12 * da) = 72 * (da * db) := by
              rw [Int.mul_assoc 6 db (12 * da), Int.mul_left_comm db 12 da, Int.mul_comm db da,
                  ← Int.mul_assoc]; omega
            have m4 : 6 * db * (6 * db) = 36 * (db * db) := by
              rw [Int.mul_assoc 6 db (6 * db), Int.mul_left_comm db 6 db, ← Int.mul_assoc]; omega
            omega
          rw [sq, Int.mul_add, Int.mul_add,
              ← Int.mul_assoc 11 144 (da * da), ← Int.mul_assoc 11 144 (da * db),
              ← Int.mul_assoc 11 36 (db * db)]
          omega
        dsimp only [da, db] at p1 p2 p3 p4 ⊢
        omega
      · have q1 : (60 * da + 30 * db) * -(6 * db) = -(360 * (da * db)) - 180 * (db * db) := by
          rw [Int.add_mul, Int.mul_neg, Int.mul_neg]
          have m1 : 60 * da * (6 * db) = 360 * (da * db) := by
            rw [Int.mul_assoc 60 da (6 * db), Int.mul_left_comm da 6 db, ← Int.mul_assoc]; omega
          have m2 : 30 * db * (6 * db) = 180 * (db * db) := by
            rw [Int.mul_assoc 30 db (6 * db), Int.mul_left_comm db 6 db, ← Int.mul_assoc]; omega
          omega
        have q2 : -(6 * db) * (60 * da + 30 * db) = -(360 * (da * db)) - 180 * (db * db) := by
          rw [Int.mul_comm, q1]
        have q3 : (30 * db) * (12 * da + 6 * db) = 360 * (da * db) + 180 * (db * db) := by
          rw [Int.mul_add]
          have m1 : 30 * db * (12 * da) = 360 * (da * db) := by
            rw [Int.mul_assoc 30 db (12 * da), Int.mul_left_comm db 12 da, Int.mul_comm db da,
                ← Int.mul_assoc]; omega
          have m2 : 30 * db * (6 * db) = 180 * (db * db) := by
            rw [Int.mul_assoc 30 db (6 * db), Int.mul_left_comm db 6 db, ← Int.mul_assoc]; omega
          omega
        have q4 : (12 * da + 6 * db) * (30 * db) = 360 * (da * db) + 180 * (db * db) := by
          rw [Int.mul_comm, q3]
        omega

/-- **Exact Moser-Angle Unit Bridges on the `√3`-Shell (`N = 3`) of `H_19`:**
    for ALL `6` norm-`3` vertices `h19Vertex (7 + j)` (`j : Fin 6`), the Euclidean distance
    between the unrotated vertex and its `rotMoserBiquad` image (`cos θ = 5/6, sin θ = √11/6`)
    is EXACTLY `1` (`sqDist = ⟨5184, 0, 0, 0⟩ = 72²`, since `3 · 2(1 - 5/6) = 1`)! -/
theorem rotMoserBiquad_norm3_unit_bridges :
    ∀ j : Fin 6,
      Biquad311.sqDist
        (scale6Biquad311 (h19Biquad ⟨7 + j.val, by omega⟩))
        (rotMoserBiquad (h19Biquad ⟨7 + j.val, by omega⟩)) = ⟨5184, 0, 0, 0⟩ := by
  decide

/-! ## Part 2: Exact `Biquad35` (`(1/16)ℤ[√3, √5]²`) Rotation `cos φ = 7/8, sin φ = √15/8` & 37-Vertex `G_37` -/

/-- Exact squared distance in `Biquad35 × Biquad35`. -/
def biquad35SqDist (p q : Biquad35 × Biquad35) : Biquad35 :=
  let dx := Biquad35.sub p.1 q.1
  let dy := Biquad35.sub p.2 q.2
  Biquad35.add (Biquad35.mul dx dx) (Biquad35.mul dy dy)

/-- Exact unrotated embedding of `ℤ[ω]` into `(1/16)ℤ[√3, √5]²` (unit `sqDist = ⟨256, 0, 0, 0⟩ = 16²`):
    `a + bω ↦ (16a + 8b, 8b√3)`. -/
def eisenToBiquad35 (v : Eisenstein) : Biquad35 × Biquad35 :=
  (⟨16 * v.a + 8 * v.b, 0, 0, 0⟩, ⟨0, 8 * v.b, 0, 0⟩)

/-- Exact rotated embedding of `ℤ[ω]` by `cos φ = 7/8, sin φ = √15/8 = √3·√5 / 8` in `(1/16)ℤ[√3, √5]²`:
    `a + bω ↦ ((14a + 7b) - 3b√5, 7b√3 + (2a + b)√15)`. -/
def rotPhiBiquad35 (v : Eisenstein) : Biquad35 × Biquad35 :=
  (⟨14 * v.a + 7 * v.b, 0, -3 * v.b, 0⟩, ⟨0, 7 * v.b, 0, 2 * v.a + v.b⟩)

theorem eisenToBiquad35_sqDist_eq (u v : Eisenstein) :
    biquad35SqDist (eisenToBiquad35 u) (eisenToBiquad35 v) =
      ⟨256 * eisenNorm (eisenSub u v), 0, 0, 0⟩ := by
  cases u with
  | mk ua ub =>
    cases v with
    | mk va vb =>
      let da := ua - va
      let db := ub - vb
      unfold biquad35SqDist eisenToBiquad35 Biquad35.sub Biquad35.add Biquad35.mul eisenNorm eisenSub
      simp only [Int.sub_zero, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
        Biquad35.mk.injEq]
      have h1 : (16 * ua + 8 * ub) - (16 * va + 8 * vb) = 16 * da + 8 * db := by
        dsimp only [da, db]; omega
      have h2 : 8 * ub - 8 * vb = 8 * db := by dsimp only [db]; omega
      rw [h1, h2]
      refine ⟨?_, trivial, trivial, trivial⟩
      have p1 : (16 * da + 8 * db) * (16 * da + 8 * db) =
          256 * (da * da) + 256 * (da * db) + 64 * (db * db) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have m1 : 16 * da * (16 * da) = 256 * (da * da) := by
          rw [Int.mul_assoc 16 da (16 * da), Int.mul_left_comm da 16 da, ← Int.mul_assoc]; omega
        have m2 : 16 * da * (8 * db) = 128 * (da * db) := by
          rw [Int.mul_assoc 16 da (8 * db), Int.mul_left_comm da 8 db, ← Int.mul_assoc]; omega
        have m3 : 8 * db * (16 * da) = 128 * (da * db) := by
          rw [Int.mul_assoc 8 db (16 * da), Int.mul_left_comm db 16 da, Int.mul_comm db da,
              ← Int.mul_assoc]; omega
        have m4 : 8 * db * (8 * db) = 64 * (db * db) := by
          rw [Int.mul_assoc 8 db (8 * db), Int.mul_left_comm db 8 db, ← Int.mul_assoc]; omega
        omega
      have p2 : 3 * (8 * db) * (8 * db) = 192 * (db * db) := by
        rw [Int.mul_assoc 3 (8 * db) (8 * db), Int.mul_assoc 8 db (8 * db),
            Int.mul_left_comm db 8 db, ← Int.mul_assoc 8 8 (db * db), ← Int.mul_assoc]
        omega
      dsimp only [da, db] at p1 p2 ⊢
      omega

/-- Exact isometry theorem for `rotPhiBiquad35`:
    `biquad35SqDist (rotPhiBiquad35 u) (rotPhiBiquad35 v) = ⟨256 * eisenNorm (eisenSub u v), 0, 0, 0⟩`! -/
theorem rotPhiBiquad35_sqDist_eq (u v : Eisenstein) :
    biquad35SqDist (rotPhiBiquad35 u) (rotPhiBiquad35 v) =
      ⟨256 * eisenNorm (eisenSub u v), 0, 0, 0⟩ := by
  cases u with
  | mk ua ub =>
    cases v with
    | mk va vb =>
      let da := ua - va
      let db := ub - vb
      unfold biquad35SqDist rotPhiBiquad35 Biquad35.sub Biquad35.add Biquad35.mul eisenNorm eisenSub
      simp only [Int.sub_zero, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
        Biquad35.mk.injEq]
      have h1 : (14 * ua + 7 * ub) - (14 * va + 7 * vb) = 14 * da + 7 * db := by
        dsimp only [da, db]; omega
      have h2 : -3 * ub - -3 * vb = -(3 * db) := by dsimp only [db]; omega
      have h3 : 7 * ub - 7 * vb = 7 * db := by dsimp only [db]; omega
      have h4 : (2 * ua + ub) - (2 * va + vb) = 2 * da + db := by dsimp only [da, db]; omega
      rw [h1, h2, h3, h4]
      refine ⟨?_, trivial, ?_, trivial⟩
      · have p1 : (14 * da + 7 * db) * (14 * da + 7 * db) =
            196 * (da * da) + 196 * (da * db) + 49 * (db * db) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          have m1 : 14 * da * (14 * da) = 196 * (da * da) := by
            rw [Int.mul_assoc 14 da (14 * da), Int.mul_left_comm da 14 da, ← Int.mul_assoc]; omega
          have m2 : 14 * da * (7 * db) = 98 * (da * db) := by
            rw [Int.mul_assoc 14 da (7 * db), Int.mul_left_comm da 7 db, ← Int.mul_assoc]; omega
          have m3 : 7 * db * (14 * da) = 98 * (da * db) := by
            rw [Int.mul_assoc 7 db (14 * da), Int.mul_left_comm db 14 da, Int.mul_comm db da,
                ← Int.mul_assoc]; omega
          have m4 : 7 * db * (7 * db) = 49 * (db * db) := by
            rw [Int.mul_assoc 7 db (7 * db), Int.mul_left_comm db 7 db, ← Int.mul_assoc]; omega
          omega
        have p2 : 5 * -(3 * db) * -(3 * db) = 45 * (db * db) := by
          rw [Int.mul_neg 5 (3 * db), Int.neg_mul_neg, Int.mul_assoc 5 (3 * db) (3 * db),
              Int.mul_assoc 3 db (3 * db), Int.mul_left_comm db 3 db,
              ← Int.mul_assoc 3 3 (db * db), ← Int.mul_assoc]
          omega
        have p3 : 3 * (7 * db) * (7 * db) = 147 * (db * db) := by
          rw [Int.mul_assoc 3 (7 * db) (7 * db), Int.mul_assoc 7 db (7 * db),
              Int.mul_left_comm db 7 db, ← Int.mul_assoc 7 7 (db * db), ← Int.mul_assoc]
          omega
        have p4 : 15 * (2 * da + db) * (2 * da + db) =
            60 * (da * da) + 60 * (da * db) + 15 * (db * db) := by
          rw [Int.mul_assoc 15 (2 * da + db) (2 * da + db)]
          have sq : (2 * da + db) * (2 * da + db) = 4 * (da * da) + 4 * (da * db) + db * db := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add]
            have m1 : 2 * da * (2 * da) = 4 * (da * da) := by
              rw [Int.mul_assoc 2 da (2 * da), Int.mul_left_comm da 2 da, ← Int.mul_assoc]; omega
            have m2 : 2 * da * db = 2 * (da * db) := Int.mul_assoc 2 da db
            have m3 : db * (2 * da) = 2 * (da * db) := by
              rw [Int.mul_comm db (2 * da), Int.mul_assoc 2 da db]
            omega
          rw [sq, Int.mul_add, Int.mul_add,
              ← Int.mul_assoc 15 4 (da * da), ← Int.mul_assoc 15 4 (da * db)]
          omega
        dsimp only [da, db] at p1 p2 p3 p4 ⊢
        omega
      · have q1 : (14 * da + 7 * db) * -(3 * db) = -(42 * (da * db)) - 21 * (db * db) := by
          rw [Int.add_mul, Int.mul_neg, Int.mul_neg]
          have m1 : 14 * da * (3 * db) = 42 * (da * db) := by
            rw [Int.mul_assoc 14 da (3 * db), Int.mul_left_comm da 3 db, ← Int.mul_assoc]; omega
          have m2 : 7 * db * (3 * db) = 21 * (db * db) := by
            rw [Int.mul_assoc 7 db (3 * db), Int.mul_left_comm db 3 db, ← Int.mul_assoc]; omega
          omega
        have q2 : -(3 * db) * (14 * da + 7 * db) = -(42 * (da * db)) - 21 * (db * db) := by
          rw [Int.mul_comm, q1]
        have q3 : 3 * (7 * db) * (2 * da + db) = 42 * (da * db) + 21 * (db * db) := by
          rw [Int.mul_add]
          have m1 : 3 * (7 * db) * (2 * da) = 42 * (da * db) := by
            rw [← Int.mul_assoc 3 7 db, Int.mul_assoc (3 * 7) db (2 * da),
                Int.mul_left_comm db 2 da, Int.mul_comm db da, ← Int.mul_assoc]; omega
          have m2 : 3 * (7 * db) * db = 21 * (db * db) := by
            rw [← Int.mul_assoc 3 7 db, Int.mul_assoc]; omega
          omega
        have q4 : 3 * (2 * da + db) * (7 * db) = 42 * (da * db) + 21 * (db * db) := by
          rw [Int.mul_assoc 3 (2 * da + db) (7 * db), Int.mul_comm (2 * da + db) (7 * db),
              ← Int.mul_assoc 3 (7 * db) (2 * da + db), q3]
        omega

/-- **Exact Unit-Distance Bridges on All `6` Norm-`4` Corners (`h19Vertex 13..18`):**
    for every norm-4 corner `v = h19Vertex (13 + j)`, `|v - rot_φ(v)|² = 4 · 2(1 - 7/8) = 1`,
    verified at exact algebraic squared distance `⟨256, 0, 0, 0⟩`! -/
theorem rotPhiBiquad35_norm4_unit_bridges :
    ∀ j : Fin 6,
      biquad35SqDist
        (eisenToBiquad35 (h19Vertex ⟨13 + j.val, by omega⟩))
        (rotPhiBiquad35 (h19Vertex ⟨13 + j.val, by omega⟩)) = ⟨256, 0, 0, 0⟩ := by
  decide

/-- Injectivity of `eisenToBiquad35` and `rotPhiBiquad35`, and disjointness away from `⟨0, 0⟩`. -/
theorem eisenToBiquad35_inj {u v : Eisenstein}
    (h : eisenToBiquad35 u = eisenToBiquad35 v) : u = v := by
  cases u; cases v
  simp only [eisenToBiquad35, Prod.mk.injEq, Biquad35.mk.injEq] at h
  congr 1 <;> omega

theorem rotPhiBiquad35_inj {u v : Eisenstein}
    (h : rotPhiBiquad35 u = rotPhiBiquad35 v) : u = v := by
  cases u; cases v
  simp only [rotPhiBiquad35, Prod.mk.injEq, Biquad35.mk.injEq] at h
  congr 1 <;> omega

theorem eisenToBiquad35_ne_rotPhiBiquad35_of_ne_zero (u v : Eisenstein) (hv : v ≠ ⟨0, 0⟩) :
    eisenToBiquad35 u ≠ rotPhiBiquad35 v := by
  intro h
  cases u; cases v
  simp only [eisenToBiquad35, rotPhiBiquad35, Prod.mk.injEq, Biquad35.mk.injEq] at h
  apply hv
  congr 1 <;> omega

/-- Embedding of the unrotated `H_19` into `Fin 37`: `i ↦ i`. -/
def embUnrot (i : Fin 19) : Fin 37 := ⟨i.val, by omega⟩

/-- Embedding of the rotated `rot_φ(H_19)` into `Fin 37`: `0 ↦ 0`, `k > 0 ↦ 18 + k`. -/
def embRot (i : Fin 19) : Fin 37 :=
  if i.val = 0 then ⟨0, by omega⟩ else ⟨18 + i.val, by omega⟩

/-- Exact 37 vertices of `G_37 = H_19 ∪ rot_φ(H_19)` in `(1/16)ℤ[√3, √5]²`. -/
def g37Vertex (x : Fin 37) : Biquad35 × Biquad35 :=
  if h : x.val < 19 then
    eisenToBiquad35 (h19Vertex ⟨x.val, h⟩)
  else
    rotPhiBiquad35 (h19Vertex ⟨x.val - 18, by omega⟩)

theorem g37Vertex_embUnrot (i : Fin 19) :
    g37Vertex (embUnrot i) = eisenToBiquad35 (h19Vertex i) := by
  simp only [g37Vertex, embUnrot, i.isLt, ↓reduceDIte]

theorem g37Vertex_embRot (i : Fin 19) :
    g37Vertex (embRot i) = rotPhiBiquad35 (h19Vertex i) := by
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
    subst hi
    decide
  · have hge : ¬ 18 + i.val < 19 := by omega
    have hsub : (⟨18 + i.val - 18, by omega⟩ : Fin 19) = i :=
      Fin.ext (show 18 + i.val - 18 = i.val by omega)
    simp only [g37Vertex, embRot, h0, ↓reduceIte, hge, ↓reduceDIte, hsub]

/-- All `37` vertices of `G_37` are pairwise distinct in `(1/16)ℤ[√3, √5]²`! -/
theorem g37Vertex_injective : ∀ x y : Fin 37, g37Vertex x = g37Vertex y → x = y := by
  intro x y hxy
  by_cases hx : x.val < 19 <;> by_cases hy : y.val < 19
  · simp only [g37Vertex, hx, hy, ↓reduceDIte] at hxy
    have he := h19Vertex_injective _ _ (eisenToBiquad35_inj hxy)
    have hv := congrArg Fin.val he
    exact Fin.ext hv
  · simp only [g37Vertex, hx, hy, ↓reduceDIte] at hxy
    have hnz : h19Vertex ⟨y.val - 18, by omega⟩ ≠ ⟨0, 0⟩ := by
      intro h0
      have h0' : h19Vertex ⟨y.val - 18, by omega⟩ = h19Vertex ⟨0, by decide⟩ := h0
      have hidx := h19Vertex_injective ⟨y.val - 18, by omega⟩ ⟨0, by decide⟩ h0'
      have hv := congrArg Fin.val hidx
      dsimp only at hv; omega
    exact absurd hxy (eisenToBiquad35_ne_rotPhiBiquad35_of_ne_zero _ _ hnz)
  · simp only [g37Vertex, hx, hy, ↓reduceDIte] at hxy
    have hnz : h19Vertex ⟨x.val - 18, by omega⟩ ≠ ⟨0, 0⟩ := by
      intro h0
      have h0' : h19Vertex ⟨x.val - 18, by omega⟩ = h19Vertex ⟨0, by decide⟩ := h0
      have hidx := h19Vertex_injective ⟨x.val - 18, by omega⟩ ⟨0, by decide⟩ h0'
      have hv := congrArg Fin.val hidx
      dsimp only at hv; omega
    exact absurd hxy.symm (eisenToBiquad35_ne_rotPhiBiquad35_of_ne_zero _ _ hnz)
  · simp only [g37Vertex, hx, hy, ↓reduceDIte] at hxy
    have he := h19Vertex_injective _ _ (rotPhiBiquad35_inj hxy)
    have hv := congrArg Fin.val he
    dsimp only at hv
    exact Fin.ext (by omega)

/-- Exact `6` unit-distance bridge edges between the norm-`4` corners of `H_19` and `rot_φ(H_19)`. -/
def g37BridgeEdges : List (Fin 37 × Fin 37) :=
  (List.finRange 6).map fun j =>
    (embUnrot ⟨13 + j.val, by omega⟩, embRot ⟨13 + j.val, by omega⟩)

theorem g37_shared_origin : embUnrot ⟨0, by decide⟩ = embRot ⟨0, by decide⟩ := rfl

theorem g37BridgeEdges_length : g37BridgeEdges.length = 6 := by
  simp only [g37BridgeEdges, List.length_map, List.length_finRange]

theorem g37_6_bridge_edges_unit :
    ∀ e ∈ g37BridgeEdges, biquad35SqDist (g37Vertex e.1) (g37Vertex e.2) = ⟨256, 0, 0, 0⟩ := by
  intro e he
  simp only [g37BridgeEdges, List.mem_map] at he
  rcases he with ⟨j, _, rfl⟩
  rw [g37Vertex_embUnrot, g37Vertex_embRot]
  exact rotPhiBiquad35_norm4_unit_bridges j

/-- All `90` exact unit-distance edges of `G_37 = H_19 ∪ rot_φ(H_19)` (`42 + 42 + 6 = 90`). -/
def g37Edges : List (Fin 37 × Fin 37) :=
  h19UnitEdges.map (fun e => (embUnrot e.1, embUnrot e.2)) ++
  h19UnitEdges.map (fun e => (embRot e.1, embRot e.2)) ++
  g37BridgeEdges

theorem g37Edges_length : g37Edges.length = 90 := by
  simp only [g37Edges, g37BridgeEdges, List.length_append, List.length_map,
    h19UnitEdges_length, List.length_finRange]

/-- **Exact Algebraic Unit-Distance Verification of All `90` Edges of `G_37` in `(1/16)ℤ[√3, √5]²`:**
    every edge in `g37Edges` has exact squared distance `⟨256, 0, 0, 0⟩ = 16²`! -/
theorem g37_all_90_edges_unit :
    ∀ e ∈ g37Edges, biquad35SqDist (g37Vertex e.1) (g37Vertex e.2) = ⟨256, 0, 0, 0⟩ := by
  intro e he
  simp only [g37Edges, g37BridgeEdges, List.mem_append, List.mem_map] at he
  rcases he with (⟨e1, he1, rfl⟩ | ⟨e2, he2, rfl⟩) | ⟨j, _, rfl⟩
  · rw [g37Vertex_embUnrot, g37Vertex_embUnrot, eisenToBiquad35_sqDist_eq,
      h19_all_42_edges_unit e1 he1]
    rfl
  · rw [g37Vertex_embRot, g37Vertex_embRot, rotPhiBiquad35_sqDist_eq,
      h19_all_42_edges_unit e2 he2]
    rfl
  · rw [g37Vertex_embUnrot, g37Vertex_embRot]
    exact rotPhiBiquad35_norm4_unit_bridges j

theorem g37_edges_irrefl : ∀ e ∈ g37Edges, e.1 ≠ e.2 := by
  intro e he heq
  have hunit := g37_all_90_edges_unit e he
  rw [heq] at hunit
  have hzero : ∀ p : Biquad35 × Biquad35, biquad35SqDist p p = ⟨0, 0, 0, 0⟩ := by
    intro p; cases p with | mk x y => cases x; cases y; simp [biquad35SqDist, Biquad35.sub, Biquad35.mul, Biquad35.add]
  rw [hzero] at hunit
  injection hunit with ha
  omega

/-- Certified `ExactUnitGraph Biquad35 37` package for `G_37`. -/
def g37UnitGraph : ExactUnitGraph Biquad35 37 where
  sqDist := biquad35SqDist
  unitSq := ⟨256, 0, 0, 0⟩
  pos := g37Vertex
  edges := g37Edges
  edges_unit := g37_all_90_edges_unit
  edges_irrefl := g37_edges_irrefl

/-- Exact chromatic number `χ(G_37) = 3`: not 2-colorable (contains `H_19`) and explicitly
    3-colorable (swapping colors `1 ↔ 2` on `rot_φ(H_19)` respects all 6 norm-4 bridges!). -/
theorem g37_not_2_colorable : ¬ IsKColorable g37Edges 2 := by
  apply subgraph_not_colorable_pushforward (E₁ := h19UnitEdges) (f := embUnrot) _ h19_not_2_colorable
  intro e he
  left
  simp only [g37Edges, List.mem_append, List.mem_map]
  left; left
  exact ⟨e, he, rfl⟩

private def swap12Fin3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | _      => ⟨1, by decide⟩

theorem g37_3_colorable : IsKColorable g37Edges 3 := by
  let col : Fin 37 → Fin 3 := fun x =>
    if h : x.val < 19 then
      eisenColor3 (h19Vertex ⟨x.val, h⟩)
    else
      swap12Fin3 (eisenColor3 (h19Vertex ⟨x.val - 18, by omega⟩))
  have hcol_unrot : ∀ i : Fin 19, col (embUnrot i) = eisenColor3 (h19Vertex i) := by
    intro i; simp only [col, embUnrot, i.isLt, ↓reduceDIte]
  have hcol_rot : ∀ i : Fin 19, col (embRot i) = swap12Fin3 (eisenColor3 (h19Vertex i)) := by
    intro i
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
      subst hi; decide
    · have hge : ¬ 18 + i.val < 19 := by omega
      have hsub : (⟨18 + i.val - 18, by omega⟩ : Fin 19) = i :=
        Fin.ext (show 18 + i.val - 18 = i.val by omega)
      simp only [col, embRot, h0, ↓reduceIte, hge, ↓reduceDIte, hsub]
  refine ⟨col, ?_⟩
  intro e he
  simp only [g37Edges, g37BridgeEdges, List.mem_append, List.mem_map] at he
  rcases he with (⟨e1, he1, rfl⟩ | ⟨e2, he2, rfl⟩) | ⟨j, _, rfl⟩
  · rw [hcol_unrot, hcol_unrot]
    exact eisenColor3_proper _ _ (h19_all_42_edges_unit e1 he1)
  · rw [hcol_rot, hcol_rot]
    intro hsw
    have hinj : ∀ a b : Fin 3, swap12Fin3 a = swap12Fin3 b → a = b := by decide
    exact eisenColor3_proper _ _ (h19_all_42_edges_unit e2 he2) (hinj _ _ hsw)
  · rw [hcol_unrot, hcol_rot]
    revert j; decide

theorem g37_4_colorable : IsKColorable g37Edges 4 :=
  isKColorable_mono (by decide) g37_3_colorable

theorem g37_chrom_number_eq_3 : ¬ IsKColorable g37Edges 2 ∧ IsKColorable g37Edges 3 :=
  ⟨g37_not_2_colorable, g37_3_colorable⟩

/-! ## Part 3: Master 37-Vertex 4-Color Obstruction (`rotatedH19_37_every_4col_has_mono_sqrt3`) -/

/-- Exact lookup of `h19Vertex`'s index for a given Eisenstein lattice point in `H_19`
    (total fallback `0`, exact inverse on `H_19`). -/
def h19FindIdx (z : Eisenstein) : Fin 19 :=
  match (List.finRange 19).find? (fun i => decide (h19Vertex i = z)) with
  | some i => i
  | none   => ⟨0, by decide⟩

theorem h19FindIdx_h19Vertex (i : Fin 19) : h19FindIdx (h19Vertex i) = i := by
  revert i; decide

/-- Any `H_7` wheel rim inside `H_19` with `≥ 2` monochromatic `√3`-pairs yields an explicit
    monochromatic pair `(u, v)` in `Fin 19` at exact Eisenstein norm `3` (`dist = √3`). -/
private theorem exists_mono_sqrt3_in_h19_of_wheel {c : Eisenstein → Fin 4} {k : Fin 7}
    (hge : 3 * countSamePairs sqrt3RimPairs
             (fun i => c (eisenAdd (h19Vertex ⟨k.val, by omega⟩) (eisenUnit i))) ≥ 6) :
    ∃ u v : Fin 19,
      eisenNorm (eisenSub (h19Vertex u) (h19Vertex v)) = 3 ∧
      c (h19Vertex u) = c (h19Vertex v) := by
  let p := h19Vertex ⟨k.val, by omega⟩
  let r : Fin 6 → Fin 4 := fun i => c (eisenAdd p (eisenUnit i))
  have hex : ∃ a b : Fin 6, b.val = (a.val + 2) % 6 ∧ r a = r b := by
    by_cases h02 : r 0 = r 2
    · exact ⟨0, 2, rfl, h02⟩
    by_cases h24 : r 2 = r 4
    · exact ⟨2, 4, rfl, h24⟩
    by_cases h40 : r 4 = r 0
    · exact ⟨4, 0, rfl, h40⟩
    by_cases h13 : r 1 = r 3
    · exact ⟨1, 3, rfl, h13⟩
    by_cases h35 : r 3 = r 5
    · exact ⟨3, 5, rfl, h35⟩
    by_cases h51 : r 5 = r 1
    · exact ⟨5, 1, rfl, h51⟩
    exfalso
    have hzero : countSamePairs sqrt3RimPairs r = 0 := by
      simp only [countSamePairs, sqrt3RimPairs, List.foldr_cons, List.foldr_nil, sameInd,
        if_neg h02, if_neg h24, if_neg h40, if_neg h13, if_neg h35, if_neg h51]
    dsimp only [r, p] at hzero
    omega
  rcases hex with ⟨a, b, hb_val, hab⟩
  rcases h19_seven_wheels_closed k a with ⟨u, hu⟩
  rcases h19_seven_wheels_closed k b with ⟨v, hv⟩
  refine ⟨u, v, ?_, ?_⟩
  · rw [hu, hv, eisenSub_add_cancel_left]
    have hb_eq : b = ⟨(a.val + 2) % 6, Nat.mod_lt _ (by decide)⟩ := Fin.ext hb_val
    rw [hb_eq]
    exact eisenUnit_step2_norm_three a
  · rw [hu, hv]; exact hab

/-- **Wheel-Density Theorem (`rotatedH19_37_every_4col_has_wheel_sqrt3_density`):**
    In **EVERY** proper 4-coloring `c : Fin 37 → Fin 4` of `G_37`, the `6` norm-4 corner unit bridges
    break the `parityColor4` escape hatch, forcing AT LEAST ONE of the `14` embedded `H_7` wheels
    (`7` in `H_19`, `7` in `rot_φ(H_19)`) to have `≥ 2` monochromatic `√3`-pairs on its 6-rim
    (`3 * countSamePairs ≥ 6`, i.e., `≥ 1/3` rim `√3`-density)! -/
theorem rotatedH19_37_every_4col_has_wheel_sqrt3_density (c : Fin 37 → Fin 4)
    (hc : ∀ e ∈ g37Edges, c e.1 ≠ c e.2) :
    (∃ k : Fin 7,
      3 * countSamePairs sqrt3RimPairs
            (fun i => c (embUnrot (h19FindIdx (eisenAdd (h19Vertex ⟨k.val, by omega⟩) (eisenUnit i))))) ≥ 6) ∨
    (∃ k : Fin 7,
      3 * countSamePairs sqrt3RimPairs
            (fun i => c (embRot (h19FindIdx (eisenAdd (h19Vertex ⟨k.val, by omega⟩) (eisenUnit i))))) ≥ 6) := by
  let cU : Eisenstein → Fin 4 := fun z => c (embUnrot (h19FindIdx z))
  let cR : Eisenstein → Fin 4 := fun z => c (embRot (h19FindIdx z))
  have hcU_val : ∀ i : Fin 19, cU (h19Vertex i) = c (embUnrot i) := by
    intro i; simp only [cU, h19FindIdx_h19Vertex]
  have hcR_val : ∀ i : Fin 19, cR (h19Vertex i) = c (embRot i) := by
    intro i; simp only [cR, h19FindIdx_h19Vertex]
  have hpropU : ∀ e ∈ h19UnitEdges, cU (h19Vertex e.1) ≠ cU (h19Vertex e.2) := by
    intro e he
    rw [hcU_val, hcU_val]
    apply hc (embUnrot e.1, embUnrot e.2)
    simp only [g37Edges, List.mem_append, List.mem_map]
    left; left; exact ⟨e, he, rfl⟩
  have hpropR : ∀ e ∈ h19UnitEdges, cR (h19Vertex e.1) ≠ cR (h19Vertex e.2) := by
    intro e he
    rw [hcR_val, hcR_val]
    apply hc (embRot e.1, embRot e.2)
    simp only [g37Edges, List.mem_append, List.mem_map]
    left; right; exact ⟨e, he, rfl⟩
  rcases h19_4col_forces_sqrt3_or_parity_rigidity cU hpropU with ⟨k, hk⟩ | ⟨_, _, hcorU⟩
  · exact Or.inl ⟨k, hk⟩
  · rcases h19_4col_forces_sqrt3_or_parity_rigidity cR hpropR with ⟨k, hk⟩ | ⟨_, _, hcorR⟩
    · exact Or.inr ⟨k, hk⟩
    · exfalso
      have hU13 : c (embUnrot ⟨13, by decide⟩) = c ⟨0, by decide⟩ := by
        have h := hcorU ⟨0, by decide⟩
        rw [hcU_val] at h
        have h0 : cU ⟨0, 0⟩ = c ⟨0, by decide⟩ := by
          have := hcU_val ⟨0, by decide⟩
          exact this
        exact h.trans h0
      have hR13 : c (embRot ⟨13, by decide⟩) = c ⟨0, by decide⟩ := by
        have h := hcorR ⟨0, by decide⟩
        rw [hcR_val] at h
        have h0 : cR ⟨0, 0⟩ = c ⟨0, by decide⟩ := by
          have := hcR_val ⟨0, by decide⟩
          exact this
        exact h.trans h0
      have hbridge : c (embUnrot ⟨13, by decide⟩) ≠ c (embRot ⟨13, by decide⟩) := by
        apply hc (embUnrot ⟨13, by decide⟩, embRot ⟨13, by decide⟩)
        simp only [g37Edges, g37BridgeEdges, List.mem_append, List.mem_map]
        right
        exact ⟨⟨0, by decide⟩, List.mem_finRange _, rfl⟩
      exact hbridge (hU13.trans hR13.symm)

/-- **Master Theorem (`rotatedH19_37_every_4col_has_mono_sqrt3`):**
    In **EVERY** proper 4-coloring `c : Fin 37 → Fin 4` of the exact 37-vertex, 90-edge
    unit-distance graph `G_37 = H_19 ∪ rot_φ(H_19) ⊂ (1/16)ℤ[√3, √5]²`,
    there exist two vertices `u, v : Fin 37` at **EXACT algebraic squared distance
    `3 * 256 = ⟨768, 0, 0, 0⟩` (`dist = √3`!)** receiving the **EXACT SAME COLOR** (`c u = c v`)! -/
theorem rotatedH19_37_every_4col_has_mono_sqrt3 (c : Fin 37 → Fin 4)
    (hc : ∀ e ∈ g37Edges, c e.1 ≠ c e.2) :
    ∃ u v : Fin 37,
      biquad35SqDist (g37Vertex u) (g37Vertex v) = ⟨768, 0, 0, 0⟩ ∧ c u = c v := by
  let cU : Eisenstein → Fin 4 := fun z => c (embUnrot (h19FindIdx z))
  let cR : Eisenstein → Fin 4 := fun z => c (embRot (h19FindIdx z))
  have hcU_val : ∀ i : Fin 19, cU (h19Vertex i) = c (embUnrot i) := by
    intro i; simp only [cU, h19FindIdx_h19Vertex]
  have hcR_val : ∀ i : Fin 19, cR (h19Vertex i) = c (embRot i) := by
    intro i; simp only [cR, h19FindIdx_h19Vertex]
  rcases rotatedH19_37_every_4col_has_wheel_sqrt3_density c hc with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases exists_mono_sqrt3_in_h19_of_wheel (c := cU) hk with ⟨u, v, hnorm3, heq⟩
    refine ⟨embUnrot u, embUnrot v, ?_, ?_⟩
    · rw [g37Vertex_embUnrot, g37Vertex_embUnrot, eisenToBiquad35_sqDist_eq, hnorm3]; rfl
    · rw [hcU_val, hcU_val] at heq; exact heq
  · rcases exists_mono_sqrt3_in_h19_of_wheel (c := cR) hk with ⟨u, v, hnorm3, heq⟩
    refine ⟨embRot u, embRot v, ?_, ?_⟩
    · rw [g37Vertex_embRot, g37Vertex_embRot, rotPhiBiquad35_sqDist_eq, hnorm3]; rfl
    · rw [hcR_val, hcR_val] at heq; exact heq

/-- Explicit distinctness corollary: the forced monochromatic `√3`-pair in `G_37` always consists
    of two **distinct** vertices `u ≠ v` at exact squared distance `⟨768, 0, 0, 0⟩`! -/
theorem rotatedH19_37_every_4col_has_distinct_mono_sqrt3 (c : Fin 37 → Fin 4)
    (hc : ∀ e ∈ g37Edges, c e.1 ≠ c e.2) :
    ∃ u v : Fin 37,
      u ≠ v ∧ biquad35SqDist (g37Vertex u) (g37Vertex v) = ⟨768, 0, 0, 0⟩ ∧ c u = c v := by
  rcases rotatedH19_37_every_4col_has_mono_sqrt3 c hc with ⟨u, v, hdist, hcol⟩
  refine ⟨u, v, ?_, hdist, hcol⟩
  intro huv
  rw [huv] at hdist
  have hzero : ∀ p : Biquad35 × Biquad35, biquad35SqDist p p = ⟨0, 0, 0, 0⟩ := by
    intro p; cases p with | mk x y => cases x; cases y; simp [biquad35SqDist, Biquad35.sub, Biquad35.mul, Biquad35.add]
  rw [hzero] at hdist
  injection hdist with ha
  omega

end ProtocolC.DeGreyRotatedHexAndForcedMonoSqrt3
