/-!
# Protocol C Pure-Lean Module (`PC-PR-CLOSURE`):
# Kleene Primitive Recursive Function Calculus, Relational Graph Totality/Uniqueness,
# Constructive PA Arithmetic Closure & Grzegorczyk Hierarchy Growth Envelope

Self-contained pure `Init` Lean 4 (`v4.30.0-rc2`, ZERO Mathlib, ZERO external imports,
100% constructive `#print axioms ⊆ {propext, Quot.sound}`).

## Contents
1. **Kleene `PRFunc` Calculus, `prEval`, & `prRecDepth`**:
   - Inductive `PRFunc : Nat → Type` (`zero`, `succ`, `proj`, `comp`, `prec`).
   - Exact evaluator `prEval` and primitive-recursion nesting depth `prRecDepth`.
   - `prRecDepth_comp_le`, `prRecDepth_comp_zero`, `prRecDepth_prec_le`.
2. **Relational `PRGraph` Totality & Uniqueness Metatheorem (`R2` / `D4` Graph Equations)**:
   - Relational graph encoding `PRGraph : PRFunc k → (Fin k → Nat) → Nat → Prop`.
   - **`prGraph_iff_eq_prEval`**: `PRGraph f xs y ↔ y = prEval f xs`.
   - **`prGraph_total`**, **`prGraph_unique`**, **`prGraph_comp_elim`**, `prGraph_prec_iff`.
3. **Constructive PR Realization of Core PA Arithmetic & Coding Primitives**:
   - `prConst`, `prAdd`, `prMul`, `prPred`, `prMonus`, `prPow`, `prFact`,
     `prIsZero`, `prSign`, `prLeBool`, `prLtBool`, `prEqBool`, `prIfZero`,
     `prMin`, `prMax`, `prBoundedSum`, `prBoundedSearch`, `prDiv`, `prMod`,
     `prBit`, and `prCantorPair` (with exact `prEval` equations, exact `prRecDepth`
     bounds, and `prCantorPair_injective`).
4. **Universal Grzegorczyk Hierarchy Growth Envelope (Meyer–Ritchie / Grzegorczyk Theorem)**:
   - Fast-growing Grzegorczyk hierarchy `grz : Nat → Nat → Nat` (`grz 0 n = n + 1`,
     `grz (r + 1) n = iter (grz r) (n + 1) n`).
   - **`prEval_iter_grz_bound`** and **`prEval_bounded_by_recDepth`**: every `PRFunc`
     of recursion depth `r` is dominated by `grz (r + 1) (maxFin k xs + C)` with `C`
     depending only on `f`.
-/

namespace ProtocolC.PrimitiveRecursiveClosureArith

/-! ## Section 0: Finite-Tuple Vector Helpers (`Fin k → Nat`) & `maxFin` -/

/-- Empty tuple `Fin 0 → Nat`. -/
def vecNil : Fin 0 → Nat := Fin.elim0

/-- Prepend a head element onto a tuple `Fin k → Nat`. -/
def vecCons {k : Nat} (a : Nat) (xs : Fin k → Nat) : Fin (k + 1) → Nat
  | ⟨0, _⟩     => a
  | ⟨j + 1, h⟩ => xs ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- Head element of a nonempty tuple. -/
def vecHead {k : Nat} (xs : Fin (k + 1) → Nat) : Nat :=
  xs ⟨0, Nat.zero_lt_succ k⟩

/-- Tail of a nonempty tuple. -/
def vecTail {k : Nat} (xs : Fin (k + 1) → Nat) : Fin k → Nat :=
  fun j => xs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Convenience 1-, 2-, 3-tuple constructors. -/
def vec1 (a : Nat) : Fin 1 → Nat := vecCons a vecNil
def vec2 (a b : Nat) : Fin 2 → Nat := vecCons a (vec1 b)
def vec3 (a b c : Nat) : Fin 3 → Nat := vecCons a (vec2 b c)

theorem vecHead_cons {k : Nat} (a : Nat) (xs : Fin k → Nat) :
    vecHead (vecCons a xs) = a := rfl

theorem vecHead_vec1 (a : Nat) : vecHead (vec1 a) = a := rfl

theorem vecTail_cons {k : Nat} (a : Nat) (xs : Fin k → Nat) :
    vecTail (vecCons a xs) = xs := rfl

theorem vecCons_head_tail {k : Nat} (xs : Fin (k + 1) → Nat) :
    vecCons (vecHead xs) (vecTail xs) = xs := by
  funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j => rfl

/-- Maximum entry of a finite tuple `Fin k → Nat` (`0` for `k = 0`). -/
def maxFin : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _     => 0
  | k + 1, f => max (vecHead f) (maxFin k (vecTail f))

theorem maxFin_zero (f : Fin 0 → Nat) : maxFin 0 f = 0 := rfl

theorem maxFin_cons {k : Nat} (a : Nat) (xs : Fin k → Nat) :
    maxFin (k + 1) (vecCons a xs) = max a (maxFin k xs) := rfl

theorem le_maxFin (k : Nat) (f : Fin k → Nat) (i : Fin k) : f i ≤ maxFin k f := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
          simp only [maxFin]
          exact Nat.le_max_left _ _
      | succ j =>
          simp only [maxFin]
          exact Nat.le_trans (ih (vecTail f) ⟨j, Nat.lt_of_succ_lt_succ hiv⟩) (Nat.le_max_right _ _)

theorem maxFin_le (k : Nat) (f : Fin k → Nat) (B : Nat) (h : ∀ i : Fin k, f i ≤ B) :
    maxFin k f ≤ B := by
  induction k with
  | zero => exact Nat.zero_le B
  | succ m ih =>
      simp only [maxFin]
      exact Nat.max_le.mpr ⟨h ⟨0, Nat.zero_lt_succ m⟩,
        ih (vecTail f) (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)⟩

theorem maxFin_mono (k : Nat) {f g : Fin k → Nat} (h : ∀ i, f i ≤ g i) :
    maxFin k f ≤ maxFin k g :=
  maxFin_le k f (maxFin k g) (fun i => Nat.le_trans (h i) (le_maxFin k g i))

/-- Constructive uniform bound extraction over `Fin m` (ZERO `Classical.choice`). -/
theorem fin_exists_uniform_bound (m : Nat) (P : Fin m → Nat → Prop)
    (hex : ∀ j : Fin m, ∃ c : Nat, P j c)
    (hmono : ∀ (j : Fin m) (c1 c2 : Nat), c1 ≤ c2 → P j c1 → P j c2) :
    ∃ C : Nat, ∀ j : Fin m, P j C := by
  induction m with
  | zero =>
      exact ⟨0, fun j => Fin.elim0 j⟩
  | succ k ih =>
      obtain ⟨c0, hc0⟩ := hex ⟨0, Nat.zero_lt_succ k⟩
      obtain ⟨C', hC'⟩ := ih
        (fun j => P ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        (fun j => hex ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        (fun j c1 c2 hle hp => hmono ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ c1 c2 hle hp)
      refine ⟨max c0 C', ?_⟩
      intro ⟨iv, hiv⟩
      cases iv with
      | zero => exact hmono ⟨0, hiv⟩ c0 (max c0 C') (Nat.le_max_left _ _) hc0
      | succ j =>
          exact hmono ⟨j + 1, hiv⟩ C' (max c0 C') (Nat.le_max_right _ _)
            (hC' ⟨j, Nat.lt_of_succ_lt_succ hiv⟩)

/-! ## Section 1: Kleene `PRFunc` Calculus, `prEval`, & `prRecDepth` -/

/-- Exact Kleene Primitive Recursive Function calculus indexed by arity `k : Nat`. -/
inductive PRFunc : Nat → Type where
  | zero (k : Nat) : PRFunc k
  | succ : PRFunc 1
  | proj (k : Nat) (i : Fin k) : PRFunc k
  | comp (m k : Nat) (g : PRFunc m) (hs : Fin m → PRFunc k) : PRFunc k
  | prec (k : Nat) (base : PRFunc k) (step : PRFunc (k + 2)) : PRFunc (k + 1)

/-- Primitive-recursion iterator: `prIter b s 0 = b`, `prIter b s (t + 1) = s t (prIter b s t)`. -/
def prIter (baseVal : Nat) (stepFn : Nat → Nat → Nat) : Nat → Nat
  | 0     => baseVal
  | t + 1 => stepFn t (prIter baseVal stepFn t)

theorem prIter_zero (b : Nat) (s : Nat → Nat → Nat) : prIter b s 0 = b := rfl
theorem prIter_succ (b : Nat) (s : Nat → Nat → Nat) (t : Nat) :
    prIter b s (t + 1) = s t (prIter b s t) := rfl

/-- Exact functional evaluator `prEval : PRFunc k → (Fin k → Nat) → Nat`. -/
def prEval : {k : Nat} → PRFunc k → (Fin k → Nat) → Nat
  | _, .zero _        , _  => 0
  | _, .succ          , xs => vecHead xs + 1
  | _, .proj _ i      , xs => xs i
  | _, .comp _ _ g hs , xs => prEval g (fun j => prEval (hs j) xs)
  | _, .prec _ b st   , xs =>
      let rest := vecTail xs
      prIter (prEval b rest) (fun t acc => prEval st (vecCons t (vecCons acc rest))) (vecHead xs)

/-- Exact primitive-recursion nesting depth `prRecDepth : PRFunc k → Nat`:
    `0` for `zero`/`succ`/`proj`, preserved by `comp`, incremented by `1` at `prec`. -/
def prRecDepth : {k : Nat} → PRFunc k → Nat
  | _, .zero _        => 0
  | _, .succ          => 0
  | _, .proj _ _      => 0
  | _, .comp m _ g hs => max (prRecDepth g) (maxFin m (fun j => prRecDepth (hs j)))
  | _, .prec _ b st   => max (prRecDepth b) (prRecDepth st) + 1

theorem prEval_zero (k : Nat) (xs : Fin k → Nat) : prEval (.zero k) xs = 0 := rfl
theorem prEval_succ (xs : Fin 1 → Nat) : prEval .succ xs = vecHead xs + 1 := rfl
theorem prEval_proj (k : Nat) (i : Fin k) (xs : Fin k → Nat) : prEval (.proj k i) xs = xs i := rfl
theorem prEval_comp {m k : Nat} (g : PRFunc m) (hs : Fin m → PRFunc k) (xs : Fin k → Nat) :
    prEval (.comp m k g hs) xs = prEval g (fun j => prEval (hs j) xs) := rfl
theorem prEval_prec_zero {k : Nat} (b : PRFunc k) (st : PRFunc (k + 2)) (rest : Fin k → Nat) :
    prEval (.prec k b st) (vecCons 0 rest) = prEval b rest := rfl
theorem prEval_prec_succ {k : Nat} (b : PRFunc k) (st : PRFunc (k + 2)) (t : Nat) (rest : Fin k → Nat) :
    prEval (.prec k b st) (vecCons (t + 1) rest) =
      prEval st (vecCons t (vecCons (prEval (.prec k b st) (vecCons t rest)) rest)) := rfl

/-- **Pure-Composition Depth Preservation (`prRecDepth_comp_le`)**:
    Composing any family of `PRFunc`s with `prRecDepth ≤ r` NEVER exceeds depth `r`! -/
theorem prRecDepth_comp_le {m k r : Nat} (g : PRFunc m) (hs : Fin m → PRFunc k)
    (hg : prRecDepth g ≤ r) (hhs : ∀ j : Fin m, prRecDepth (hs j) ≤ r) :
    prRecDepth (.comp m k g hs) ≤ r := by
  simp only [prRecDepth]
  exact Nat.max_le.mpr ⟨hg, maxFin_le m (fun j => prRecDepth (hs j)) r hhs⟩

theorem prRecDepth_comp_zero {m k : Nat} (g : PRFunc m) (hs : Fin m → PRFunc k)
    (hg : prRecDepth g = 0) (hhs : ∀ j : Fin m, prRecDepth (hs j) = 0) :
    prRecDepth (.comp m k g hs) = 0 := by
  have hle := prRecDepth_comp_le g hs (by omega) (fun j => by rw [hhs j]; exact Nat.le_refl 0)
  omega

theorem prRecDepth_prec_le {k r : Nat} (b : PRFunc k) (st : PRFunc (k + 2))
    (hb : prRecDepth b ≤ r) (hs : prRecDepth st ≤ r) :
    prRecDepth (.prec k b st) ≤ r + 1 := by
  simp only [prRecDepth]
  have hmax : max (prRecDepth b) (prRecDepth st) ≤ r := Nat.max_le.mpr ⟨hb, hs⟩
  omega

/-! ## Section 2: Relational `PRGraph` Totality & Uniqueness Metatheorem (`R2` / `D4`) -/

/-- Relational graph-equation encoding of a primitive recursive function `PRFunc k`,
    matching the PA existential-trace graph equations used in `R2` Phases 18–19 & `D4`. -/
def PRGraph : {k : Nat} → PRFunc k → (Fin k → Nat) → Nat → Prop
  | _, .zero _        , _  , y => y = 0
  | _, .succ          , xs , y => y = vecHead xs + 1
  | _, .proj _ i      , xs , y => y = xs i
  | _, .comp m _ g hs , xs , y =>
      ∃ zs : Fin m → Nat, (∀ j : Fin m, PRGraph (hs j) xs (zs j)) ∧ PRGraph g zs y
  | _, .prec _ b st   , xs , y =>
      ∃ trace : Nat → Nat,
        PRGraph b (vecTail xs) (trace 0) ∧
        (∀ t : Nat, t < vecHead xs →
          PRGraph st (vecCons t (vecCons (trace t) (vecTail xs))) (trace (t + 1))) ∧
        y = trace (vecHead xs)

/-- **Fundamental Graph–Evaluator Equivalence (`prGraph_iff_eq_prEval`)**:
    For EVERY `PRFunc` `f`, input tuple `xs`, and output `y`,
    `PRGraph f xs y ↔ y = prEval f xs`! -/
theorem prGraph_iff_eq_prEval :
    ∀ {k : Nat} (f : PRFunc k) (xs : Fin k → Nat) (y : Nat),
      PRGraph f xs y ↔ y = prEval f xs := by
  intro k f
  induction f with
  | zero k =>
      intro xs y; exact Iff.rfl
  | succ =>
      intro xs y; exact Iff.rfl
  | proj k i =>
      intro xs y; exact Iff.rfl
  | comp m k g hs ihg ihhs =>
      intro xs y
      constructor
      · rintro ⟨zs, hzs, hgy⟩
        have hzeq : zs = fun j => prEval (hs j) xs := by
          funext j
          exact (ihhs j xs (zs j)).mp (hzs j)
        rw [hzeq] at hgy
        exact (ihg _ y).mp hgy
      · intro hy
        refine ⟨fun j => prEval (hs j) xs, ?_, ?_⟩
        · intro j; exact (ihhs j xs _).mpr rfl
        · exact (ihg _ y).mpr hy
  | prec k b st ihb ihs =>
      intro xs y
      constructor
      · rintro ⟨trace, h0, hstep, hy⟩
        have htrace : ∀ t : Nat, t ≤ vecHead xs →
            trace t = prIter (prEval b (vecTail xs))
              (fun s acc => prEval st (vecCons s (vecCons acc (vecTail xs)))) t := by
          intro t
          induction t with
          | zero =>
              intro _
              exact (ihb (vecTail xs) (trace 0)).mp h0
          | succ s ih =>
              intro hle
              have hs_lt : s < vecHead xs := by omega
              have hprev := ih (by omega)
              have hnext := (ihs (vecCons s (vecCons (trace s) (vecTail xs))) (trace (s + 1))).mp
                (hstep s hs_lt)
              rw [hnext, hprev]
              rfl
        rw [hy]
        exact htrace (vecHead xs) (Nat.le_refl _)
      · intro hy
        let tr : Nat → Nat := fun t =>
          prIter (prEval b (vecTail xs))
            (fun s acc => prEval st (vecCons s (vecCons acc (vecTail xs)))) t
        refine ⟨tr, ?_, ?_, hy⟩
        · exact (ihb (vecTail xs) (tr 0)).mpr rfl
        · intro t _
          exact (ihs (vecCons t (vecCons (tr t) (vecTail xs))) (tr (t + 1))).mpr rfl

/-- **Graph Totality (`prGraph_total`)**: every `PRFunc` graph is total on all inputs. -/
theorem prGraph_total {k : Nat} (f : PRFunc k) (xs : Fin k → Nat) :
    ∃ y : Nat, PRGraph f xs y :=
  ⟨prEval f xs, (prGraph_iff_eq_prEval f xs (prEval f xs)).mpr rfl⟩

/-- **Graph Uniqueness (`prGraph_unique`)**: every `PRFunc` graph is functional/single-valued. -/
theorem prGraph_unique {k : Nat} (f : PRFunc k) (xs : Fin k → Nat) {y1 y2 : Nat}
    (h1 : PRGraph f xs y1) (h2 : PRGraph f xs y2) : y1 = y2 := by
  rw [(prGraph_iff_eq_prEval f xs y1).mp h1, (prGraph_iff_eq_prEval f xs y2).mp h2]

/-- **Relational Composition Elimination (`prGraph_comp_elim`)**. -/
theorem prGraph_comp_elim {m k : Nat} (g : PRFunc m) (hs : Fin m → PRFunc k)
    (xs : Fin k → Nat) (zs : Fin m → Nat) (y : Nat)
    (hhs : ∀ j : Fin m, PRGraph (hs j) xs (zs j))
    (hg : PRGraph g zs y) :
    PRGraph (.comp m k g hs) xs y :=
  ⟨zs, hhs, hg⟩

/-- **Relational Composition Inversion (`prGraph_comp_eval`)**. -/
theorem prGraph_comp_eval {m k : Nat} (g : PRFunc m) (hs : Fin m → PRFunc k)
    (xs : Fin k → Nat) (y : Nat) :
    PRGraph (.comp m k g hs) xs y ↔
      PRGraph g (fun j => prEval (hs j) xs) y := by
  rw [prGraph_iff_eq_prEval, prGraph_iff_eq_prEval]
  rfl

/-- **Relational Primitive-Recursion Step Characterization (`prGraph_prec_succ_iff`)**. -/
theorem prGraph_prec_succ_iff {k : Nat} (b : PRFunc k) (st : PRFunc (k + 2))
    (t : Nat) (rest : Fin k → Nat) (y : Nat) :
    PRGraph (.prec k b st) (vecCons (t + 1) rest) y ↔
      ∃ acc : Nat, PRGraph (.prec k b st) (vecCons t rest) acc ∧
        PRGraph st (vecCons t (vecCons acc rest)) y := by
  rw [prGraph_iff_eq_prEval]
  constructor
  · intro hy
    refine ⟨prEval (.prec k b st) (vecCons t rest),
      (prGraph_iff_eq_prEval _ _ _).mpr rfl,
      (prGraph_iff_eq_prEval _ _ _).mpr hy⟩
  · rintro ⟨acc, hacc, hst⟩
    have ha := (prGraph_iff_eq_prEval _ _ _).mp hacc
    have hs := (prGraph_iff_eq_prEval _ _ _).mp hst
    rw [hs, ha]
    rfl

/-! ## Section 3: Constructive PR Realization of Core PA Arithmetic & Coding Primitives -/

/-- Small arity-specific composition helpers for clean PR definitions. -/
def vecF1 {k : Nat} (h0 : PRFunc k) : Fin 1 → PRFunc k
  | ⟨0, _⟩ => h0

def vecF2 {k : Nat} (h0 h1 : PRFunc k) : Fin 2 → PRFunc k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

def vecF3 {k : Nat} (h0 h1 h2 : PRFunc k) : Fin 3 → PRFunc k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

def comp1 {k : Nat} (g : PRFunc 1) (h0 : PRFunc k) : PRFunc k :=
  .comp 1 k g (vecF1 h0)

def comp2 {k : Nat} (g : PRFunc 2) (h0 h1 : PRFunc k) : PRFunc k :=
  .comp 2 k g (vecF2 h0 h1)

def comp3 {k : Nat} (g : PRFunc 3) (h0 h1 h2 : PRFunc k) : PRFunc k :=
  .comp 3 k g (vecF3 h0 h1 h2)

theorem prEval_comp1 {k : Nat} (g : PRFunc 1) (h0 : PRFunc k) (xs : Fin k → Nat) :
    prEval (comp1 g h0) xs = prEval g (vec1 (prEval h0 xs)) := by
  unfold comp1
  rw [prEval_comp]
  congr 1
  funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j => omega

theorem prEval_comp2 {k : Nat} (g : PRFunc 2) (h0 h1 : PRFunc k) (xs : Fin k → Nat) :
    prEval (comp2 g h0 h1) xs = prEval g (vec2 (prEval h0 xs) (prEval h1 xs)) := by
  unfold comp2
  rw [prEval_comp]
  congr 1
  funext ⟨i, hi⟩
  match i with
  | 0 => rfl
  | 1 => rfl

theorem prEval_comp3 {k : Nat} (g : PRFunc 3) (h0 h1 h2 : PRFunc k) (xs : Fin k → Nat) :
    prEval (comp3 g h0 h1 h2) xs = prEval g (vec3 (prEval h0 xs) (prEval h1 xs) (prEval h2 xs)) := by
  unfold comp3
  rw [prEval_comp]
  congr 1
  funext ⟨i, hi⟩
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- 1. Constant function `prConst k c` (`prEval = c`, `prRecDepth = 0`). -/
def prConst (k : Nat) : Nat → PRFunc k
  | 0     => .zero k
  | c + 1 => comp1 .succ (prConst k c)

theorem prEval_prConst (k c : Nat) (xs : Fin k → Nat) :
    prEval (prConst k c) xs = c := by
  induction c with
  | zero => rfl
  | succ n ih =>
      simp only [prConst, prEval_comp1, prEval_succ, vecHead_vec1, ih]

theorem prRecDepth_prConst (k c : Nat) : prRecDepth (prConst k c) = 0 := by
  induction c with
  | zero => rfl
  | succ n ih =>
      unfold prConst comp1
      apply prRecDepth_comp_zero
      · rfl
      · intro ⟨i, hi⟩
        cases i with
        | zero => exact ih
        | succ _ => omega

/-- 2. Addition `prAdd : PRFunc 2` (`a + b`, `prRecDepth = 1`). -/
def prAdd : PRFunc 2 :=
  .prec 1 (.proj 1 ⟨0, by decide⟩) (comp1 .succ (.proj 3 ⟨1, by decide⟩))

theorem prEval_prAdd (a b : Nat) : prEval prAdd (vec2 a b) = a + b := by
  induction a with
  | zero => simp [prAdd, prEval, prIter, vec2, vec1, vecHead, vecTail, vecCons]
  | succ t ih =>
      have hstep := prEval_prec_succ (.proj 1 ⟨0, by decide⟩)
        (comp1 .succ (.proj 3 ⟨1, by decide⟩)) t (vec1 b)
      change prEval prAdd (vecCons (t + 1) (vec1 b)) = t + 1 + b
      rw [show prAdd = .prec 1 (.proj 1 ⟨0, by decide⟩) (comp1 .succ (.proj 3 ⟨1, by decide⟩)) from rfl]
      rw [hstep, prEval_comp1, prEval_succ, vecHead_vec1, prEval_proj]
      change prEval prAdd (vec2 t b) + 1 = t + 1 + b
      rw [ih]
      omega

theorem prRecDepth_prAdd : prRecDepth prAdd = 1 := rfl

/-- 3. Multiplication `prMul : PRFunc 2` (`a * b`, `prRecDepth = 2`). -/
def prMul : PRFunc 2 :=
  .prec 1 (.zero 1) (comp2 prAdd (.proj 3 ⟨1, by decide⟩) (.proj 3 ⟨2, by decide⟩))

theorem prEval_prMul (a b : Nat) : prEval prMul (vec2 a b) = a * b := by
  induction a with
  | zero => simp [prMul, prEval, prIter, vec2, vec1, vecHead, vecCons]
  | succ t ih =>
      change prEval (.prec 1 (.zero 1) (comp2 prAdd (.proj 3 ⟨1, by decide⟩) (.proj 3 ⟨2, by decide⟩)))
        (vecCons (t + 1) (vec1 b)) = (t + 1) * b
      rw [prEval_prec_succ, prEval_comp2]
      change prEval prAdd (vec2 (prEval prMul (vec2 t b)) b) = (t + 1) * b
      rw [prEval_prAdd, ih, Nat.succ_mul]

theorem prRecDepth_prMul : prRecDepth prMul = 2 := rfl

/-- 4. Predecessor `prPred : PRFunc 1` (`n - 1`, `prRecDepth = 1`). -/
def prPred : PRFunc 1 :=
  .prec 0 (.zero 0) (.proj 2 ⟨0, by decide⟩)

theorem prEval_prPred (n : Nat) : prEval prPred (vec1 n) = n - 1 := by
  cases n with
  | zero => rfl
  | succ t =>
      change prEval (.prec 0 (.zero 0) (.proj 2 ⟨0, by decide⟩)) (vecCons (t + 1) vecNil) = t + 1 - 1
      rw [prEval_prec_succ, prEval_proj]
      change t = t + 1 - 1
      omega

theorem prRecDepth_prPred : prRecDepth prPred = 1 := rfl

/-- 5. Truncated subtraction `prMonus : PRFunc 2` (`a - b`, `prRecDepth = 2`). -/
def prRevMonus : PRFunc 2 :=
  .prec 1 (.proj 1 ⟨0, by decide⟩) (comp1 prPred (.proj 3 ⟨1, by decide⟩))

theorem prEval_prRevMonus (b a : Nat) : prEval prRevMonus (vec2 b a) = a - b := by
  induction b with
  | zero => simp [prRevMonus, prEval, prIter, vec2, vec1, vecHead, vecTail, vecCons]
  | succ t ih =>
      change prEval (.prec 1 (.proj 1 ⟨0, by decide⟩) (comp1 prPred (.proj 3 ⟨1, by decide⟩)))
        (vecCons (t + 1) (vec1 a)) = a - (t + 1)
      rw [prEval_prec_succ, prEval_comp1]
      change prEval prPred (vec1 (prEval prRevMonus (vec2 t a))) = a - (t + 1)
      rw [prEval_prPred, ih]
      omega

def prMonus : PRFunc 2 :=
  comp2 prRevMonus (.proj 2 ⟨1, by decide⟩) (.proj 2 ⟨0, by decide⟩)

theorem prEval_prMonus (a b : Nat) : prEval prMonus (vec2 a b) = a - b := by
  unfold prMonus
  rw [prEval_comp2]
  exact prEval_prRevMonus b a

theorem prRecDepth_prMonus : prRecDepth prMonus = 2 := rfl

/-- 6. Exponentiation `prPow : PRFunc 2` (`a ^ b`, `prRecDepth = 3`). -/
def prRevPow : PRFunc 2 :=
  .prec 1 (prConst 1 1) (comp2 prMul (.proj 3 ⟨1, by decide⟩) (.proj 3 ⟨2, by decide⟩))

theorem prEval_prRevPow (b a : Nat) : prEval prRevPow (vec2 b a) = a ^ b := by
  induction b with
  | zero => simp [prRevPow, prEval, prIter, prConst, comp1, vecF1, vec2, vec1, vecHead, vecCons]
  | succ t ih =>
      change prEval (.prec 1 (prConst 1 1) (comp2 prMul (.proj 3 ⟨1, by decide⟩) (.proj 3 ⟨2, by decide⟩)))
        (vecCons (t + 1) (vec1 a)) = a ^ (t + 1)
      rw [prEval_prec_succ, prEval_comp2]
      change prEval prMul (vec2 (prEval prRevPow (vec2 t a)) a) = a ^ (t + 1)
      rw [prEval_prMul, ih, Nat.pow_succ]

def prPow : PRFunc 2 :=
  comp2 prRevPow (.proj 2 ⟨1, by decide⟩) (.proj 2 ⟨0, by decide⟩)

theorem prEval_prPow (a b : Nat) : prEval prPow (vec2 a b) = a ^ b := by
  unfold prPow
  rw [prEval_comp2]
  exact prEval_prRevPow b a

theorem prRecDepth_prPow : prRecDepth prPow = 3 := rfl

/-- 7. Factorial `prFact : PRFunc 1` (`n!`, `prRecDepth = 3`). -/
def natFact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * natFact n

def prFact : PRFunc 1 :=
  .prec 0 (prConst 0 1) (comp2 prMul (comp1 .succ (.proj 2 ⟨0, by decide⟩)) (.proj 2 ⟨1, by decide⟩))

theorem prEval_prFact (n : Nat) : prEval prFact (vec1 n) = natFact n := by
  induction n with
  | zero => rfl
  | succ t ih =>
      change prEval (.prec 0 (prConst 0 1)
        (comp2 prMul (comp1 .succ (.proj 2 ⟨0, by decide⟩)) (.proj 2 ⟨1, by decide⟩)))
        (vecCons (t + 1) vecNil) = (t + 1) * natFact t
      rw [prEval_prec_succ, prEval_comp2, prEval_comp1, prEval_succ]
      change prEval prMul (vec2 (t + 1) (prEval prFact (vec1 t))) = (t + 1) * natFact t
      rw [prEval_prMul, ih]

theorem prRecDepth_prFact : prRecDepth prFact = 3 := rfl

/-- 8. Zero test `prIsZero : PRFunc 1` (`if n = 0 then 1 else 0`, `prRecDepth = 1`). -/
def prIsZero : PRFunc 1 :=
  .prec 0 (prConst 0 1) (.zero 2)

theorem prEval_prIsZero (n : Nat) : prEval prIsZero (vec1 n) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => rfl
  | succ t => rfl

theorem prRecDepth_prIsZero : prRecDepth prIsZero = 1 := rfl

/-- 9. Sign function `prSign : PRFunc 1` (`if n = 0 then 0 else 1`, `prRecDepth = 1`). -/
def prSign : PRFunc 1 :=
  .prec 0 (.zero 0) (prConst 2 1)

theorem prEval_prSign (n : Nat) : prEval prSign (vec1 n) = if n = 0 then 0 else 1 := by
  cases n with
  | zero => rfl
  | succ t => rfl

theorem prRecDepth_prSign : prRecDepth prSign = 1 := rfl

/-- 10. Boolean `≤` (`if a ≤ b then 1 else 0`, `prRecDepth = 2`). -/
def prLeBool : PRFunc 2 :=
  comp1 prIsZero prMonus

theorem prEval_prLeBool (a b : Nat) :
    prEval prLeBool (vec2 a b) = if a ≤ b then 1 else 0 := by
  unfold prLeBool
  rw [prEval_comp1, prEval_prMonus, prEval_prIsZero]
  cases h : decide (a ≤ b) with
  | true =>
      have hle := of_decide_eq_true h
      have hsub : a - b = 0 := by omega
      rw [if_pos hsub, if_pos hle]
  | false =>
      have hgt := of_decide_eq_false h
      have hne : a - b ≠ 0 := by omega
      rw [if_neg hne, if_neg hgt]

theorem prRecDepth_prLeBool : prRecDepth prLeBool = 2 := rfl

/-- 11. Boolean `<` (`if a < b then 1 else 0`, `prRecDepth = 2`). -/
def prLtBool : PRFunc 2 :=
  comp1 prSign (comp2 prMonus (.proj 2 ⟨1, by decide⟩) (.proj 2 ⟨0, by decide⟩))

theorem prEval_prLtBool (a b : Nat) :
    prEval prLtBool (vec2 a b) = if a < b then 1 else 0 := by
  unfold prLtBool
  rw [prEval_comp1, prEval_comp2]
  change prEval prSign (vec1 (prEval prMonus (vec2 b a))) = if a < b then 1 else 0
  rw [prEval_prMonus, prEval_prSign]
  cases h : decide (a < b) with
  | true =>
      have hlt := of_decide_eq_true h
      have hne : b - a ≠ 0 := by omega
      rw [if_neg hne, if_pos hlt]
  | false =>
      have hge := of_decide_eq_false h
      have heq : b - a = 0 := by omega
      rw [if_pos heq, if_neg hge]

theorem prRecDepth_prLtBool : prRecDepth prLtBool = 2 := rfl

/-- 12. Boolean `=` (`if a = b then 1 else 0`, `prRecDepth = 2`). -/
def prEqBool : PRFunc 2 :=
  comp2 prMul prLeBool (comp2 prLeBool (.proj 2 ⟨1, by decide⟩) (.proj 2 ⟨0, by decide⟩))

theorem prEval_prEqBool (a b : Nat) :
    prEval prEqBool (vec2 a b) = if a = b then 1 else 0 := by
  unfold prEqBool
  rw [prEval_comp2, prEval_comp2]
  change prEval prMul (vec2 (prEval prLeBool (vec2 a b)) (prEval prLeBool (vec2 b a))) =
    if a = b then 1 else 0
  rw [prEval_prMul, prEval_prLeBool, prEval_prLeBool]
  cases h : decide (a = b) with
  | true =>
      have heq := of_decide_eq_true h; subst heq
      rw [if_pos (Nat.le_refl _), if_pos rfl]
  | false =>
      have hne := of_decide_eq_false h
      rw [if_neg hne]
      cases hle : decide (a ≤ b) with
      | true =>
          have h1 := of_decide_eq_true hle
          have h2 : ¬ (b ≤ a) := by omega
          rw [if_pos h1, if_neg h2]
      | false =>
          rw [if_neg (of_decide_eq_false hle), Nat.zero_mul]

theorem prRecDepth_prEqBool : prRecDepth prEqBool = 2 := rfl

/-- 13. Conditional branching `prIfZero : PRFunc 3` (`if c = 0 then a else b`, `prRecDepth = 1`). -/
def prIfZero : PRFunc 3 :=
  .prec 2 (.proj 2 ⟨0, by decide⟩) (.proj 4 ⟨3, by decide⟩)

theorem prEval_prIfZero (c a b : Nat) :
    prEval prIfZero (vec3 c a b) = if c = 0 then a else b := by
  cases c with
  | zero => rfl
  | succ t =>
      change prEval (.prec 2 (.proj 2 ⟨0, by decide⟩) (.proj 4 ⟨3, by decide⟩))
        (vecCons (t + 1) (vec2 a b)) = if t + 1 = 0 then a else b
      rw [prEval_prec_succ, prEval_proj]
      rfl

theorem prRecDepth_prIfZero : prRecDepth prIfZero = 1 := rfl

/-- 14. Minimum `prMin : PRFunc 2` (`min a b = a - (a - b)`, `prRecDepth = 2`). -/
def prMin : PRFunc 2 :=
  comp2 prMonus (.proj 2 ⟨0, by decide⟩) prMonus

theorem prEval_prMin (a b : Nat) : prEval prMin (vec2 a b) = min a b := by
  unfold prMin
  rw [prEval_comp2, prEval_prMonus]
  change a - prEval prMonus (vec2 a b) = min a b
  rw [prEval_prMonus]
  omega

theorem prRecDepth_prMin : prRecDepth prMin = 2 := rfl

/-- 15. Maximum `prMax : PRFunc 2` (`max a b = b + (a - b)`, `prRecDepth = 2`). -/
def prMax : PRFunc 2 :=
  comp2 prAdd (.proj 2 ⟨1, by decide⟩) prMonus

theorem prEval_prMax (a b : Nat) : prEval prMax (vec2 a b) = max a b := by
  unfold prMax
  rw [prEval_comp2, prEval_prAdd]
  change b + prEval prMonus (vec2 a b) = max a b
  rw [prEval_prMonus]
  omega

theorem prRecDepth_prMax : prRecDepth prMax = 2 := rfl

/-- 16. Bounded summation `prBoundedSum k f` computing `∑_{i < n} f(i, rest)`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => sumNat f n + f n

/-- Projection vector dropping index `1` (`acc`) from `(t, acc, rest)` to yield `(t, rest)`. -/
def dropAccArgs (k : Nat) : Fin (k + 1) → PRFunc (k + 2)
  | ⟨0, _⟩     => .proj (k + 2) ⟨0, Nat.zero_lt_succ (k + 1)⟩
  | ⟨j + 1, h⟩ => .proj (k + 2) ⟨j + 2, Nat.succ_lt_succ h⟩

theorem eval_dropAccArgs (k : Nat) (t acc : Nat) (rest : Fin k → Nat) :
    (fun j => prEval (dropAccArgs k j) (vecCons t (vecCons acc rest))) = vecCons t rest := by
  funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j => rfl

def prBoundedSum (k : Nat) (f : PRFunc (k + 1)) : PRFunc (k + 1) :=
  .prec k (.zero k)
    (comp2 prAdd (.proj (k + 2) ⟨1, by omega⟩) (.comp (k + 1) (k + 2) f (dropAccArgs k)))

theorem prEval_prBoundedSum (k : Nat) (f : PRFunc (k + 1)) (n : Nat) (rest : Fin k → Nat) :
    prEval (prBoundedSum k f) (vecCons n rest) =
      sumNat (fun i => prEval f (vecCons i rest)) n := by
  induction n with
  | zero => rfl
  | succ t ih =>
      unfold prBoundedSum
      rw [prEval_prec_succ, prEval_comp2, prEval_prAdd, prEval_proj, prEval_comp]
      rw [eval_dropAccArgs]
      change prEval (prBoundedSum k f) (vecCons t rest) + prEval f (vecCons t rest) =
        sumNat (fun i => prEval f (vecCons i rest)) t + prEval f (vecCons t rest)
      rw [ih]

theorem prRecDepth_prBoundedSum_le (k : Nat) (f : PRFunc (k + 1)) :
    prRecDepth (prBoundedSum k f) ≤ max 1 (prRecDepth f) + 1 := by
  unfold prBoundedSum
  apply prRecDepth_prec_le
  · exact Nat.zero_le _
  · unfold comp2
    apply prRecDepth_comp_le
    · rw [prRecDepth_prAdd]; exact Nat.le_max_left _ _
    · intro ⟨i, hi⟩
      match i with
      | 0 => exact Nat.zero_le _
      | 1 =>
          apply prRecDepth_comp_le
          · exact Nat.le_max_right _ _
          · intro ⟨j, hj⟩
            cases j with
            | zero => exact Nat.zero_le _
            | succ _ => exact Nat.zero_le _

/-- 17. Bounded least-witness search `prBoundedSearch k P`:
    returns the least `i < n` with `P(i, rest) = 0`, or `n` if none exists. -/
def boundedSearchNat (P : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 =>
      let prev := boundedSearchNat P n
      if prev < n then prev else if P n = 0 then n else n + 1

theorem boundedSearchNat_le (P : Nat → Nat) (n : Nat) : boundedSearchNat P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
      simp only [boundedSearchNat]
      cases hlt : decide (boundedSearchNat P t < t) with
      | true => rw [if_pos (of_decide_eq_true hlt)]; omega
      | false =>
          rw [if_neg (of_decide_eq_false hlt)]
          cases hp : decide (P t = 0) with
          | true => rw [if_pos (of_decide_eq_true hp)]; omega
          | false => rw [if_neg (of_decide_eq_false hp)]; exact Nat.le_refl _

theorem boundedSearchNat_spec (P : Nat → Nat) (n : Nat) :
    boundedSearchNat P n ≤ n ∧
    (boundedSearchNat P n < n → P (boundedSearchNat P n) = 0) ∧
    (∀ i : Nat, i < boundedSearchNat P n → P i ≠ 0) := by
  induction n with
  | zero =>
      simp only [boundedSearchNat]
      exact ⟨Nat.le_refl 0, fun h => by omega, fun _ h => by omega⟩
  | succ t ih =>
      rcases ih with ⟨hle, hfound, hmin⟩
      simp only [boundedSearchNat]
      cases hlt : decide (boundedSearchNat P t < t) with
      | true =>
          have hlt' := of_decide_eq_true hlt
          rw [if_pos hlt']
          exact ⟨by omega, fun _ => hfound hlt', hmin⟩
      | false =>
          have hge := of_decide_eq_false hlt
          have heq : boundedSearchNat P t = t := by omega
          rw [if_neg hge]
          cases hp : decide (P t = 0) with
          | true =>
              have hp' := of_decide_eq_true hp
              rw [if_pos hp']
              exact ⟨by omega, fun _ => hp', fun i hi => hmin i (by omega)⟩
          | false =>
              have hp' := of_decide_eq_false hp
              rw [if_neg hp']
              refine ⟨Nat.le_refl _, fun h => by omega, fun i hi => ?_⟩
              cases hit : decide (i < t) with
              | true => exact hmin i (by have := of_decide_eq_true hit; omega)
              | false =>
                  have hieq : i = t := by have := of_decide_eq_false hit; omega
                  rw [hieq]; exact hp'

def prBoundedSearch (k : Nat) (P : PRFunc (k + 1)) : PRFunc (k + 1) :=
  .prec k (.zero k)
    (comp3 prIfZero
      (comp2 prMonus (.proj (k + 2) ⟨0, by omega⟩) (.proj (k + 2) ⟨1, by omega⟩))
      (comp3 prIfZero
        (.comp (k + 1) (k + 2) P (dropAccArgs k))
        (.proj (k + 2) ⟨0, by omega⟩)
        (comp1 .succ (.proj (k + 2) ⟨0, by omega⟩)))
      (.proj (k + 2) ⟨1, by omega⟩))

theorem prEval_prBoundedSearch (k : Nat) (P : PRFunc (k + 1)) (n : Nat) (rest : Fin k → Nat) :
    prEval (prBoundedSearch k P) (vecCons n rest) =
      boundedSearchNat (fun i => prEval P (vecCons i rest)) n := by
  induction n with
  | zero => rfl
  | succ t ih =>
      unfold prBoundedSearch
      rw [prEval_prec_succ, prEval_comp3, prEval_prIfZero]
      rw [prEval_comp2, prEval_prMonus, prEval_proj, prEval_proj]
      rw [prEval_comp3, prEval_prIfZero, prEval_comp, eval_dropAccArgs]
      rw [prEval_comp1, prEval_succ, prEval_proj, vecHead_vec1]
      change (if t - prEval (prBoundedSearch k P) (vecCons t rest) = 0 then
          if prEval P (vecCons t rest) = 0 then t else t + 1
        else prEval (prBoundedSearch k P) (vecCons t rest)) =
        boundedSearchNat (fun i => prEval P (vecCons i rest)) (t + 1)
      rw [ih]
      simp only [boundedSearchNat]
      have hle := boundedSearchNat_le (fun i => prEval P (vecCons i rest)) t
      cases hlt : decide (boundedSearchNat (fun i => prEval P (vecCons i rest)) t < t) with
      | true =>
          have hlt' := of_decide_eq_true hlt
          have hne : t - boundedSearchNat (fun i => prEval P (vecCons i rest)) t ≠ 0 := by omega
          rw [if_neg hne, if_pos hlt']
      | false =>
          have hnot := of_decide_eq_false hlt
          have heq : t - boundedSearchNat (fun i => prEval P (vecCons i rest)) t = 0 := by omega
          rw [if_pos heq, if_neg hnot]

theorem prBoundedSearch_spec (k : Nat) (P : PRFunc (k + 1)) (n : Nat) (rest : Fin k → Nat) :
    let w := prEval (prBoundedSearch k P) (vecCons n rest)
    w ≤ n ∧ (w < n → prEval P (vecCons w rest) = 0) ∧ (∀ i < w, prEval P (vecCons i rest) ≠ 0) := by
  dsimp only
  rw [prEval_prBoundedSearch]
  exact boundedSearchNat_spec (fun i => prEval P (vecCons i rest)) n

theorem prRecDepth_prBoundedSearch_le (k : Nat) (P : PRFunc (k + 1)) :
    prRecDepth (prBoundedSearch k P) ≤ max 2 (prRecDepth P) + 1 := by
  unfold prBoundedSearch
  apply prRecDepth_prec_le
  · exact Nat.zero_le _
  · unfold comp3
    apply prRecDepth_comp_le
    · rw [prRecDepth_prIfZero]; omega
    · intro ⟨i, hi⟩
      match i with
      | 0 =>
          unfold comp2
          apply prRecDepth_comp_le
          · rw [prRecDepth_prMonus]; exact Nat.le_max_left _ _
          · intro ⟨j, hj⟩; match j with | 0 => exact Nat.zero_le _ | 1 => exact Nat.zero_le _
      | 1 =>
          dsimp only [vecF3]
          apply prRecDepth_comp_le
          · rw [prRecDepth_prIfZero]; omega
          · intro ⟨j, hj⟩
            match j with
            | 0 =>
                apply prRecDepth_comp_le
                · exact Nat.le_max_right _ _
                · intro ⟨r, hr⟩
                  cases r with | zero => exact Nat.zero_le _ | succ _ => exact Nat.zero_le _
            | 1 => exact Nat.zero_le _
            | 2 =>
                unfold comp1
                apply prRecDepth_comp_le
                · exact Nat.zero_le _
                · intro ⟨r, hr⟩; cases r with | zero => exact Nat.zero_le _ | succ _ => omega
      | 2 => exact Nat.zero_le _

/-- 18. Euclidean division `prDiv : PRFunc 2` (`a / b`, `prRecDepth = 3`) &
        remainder `prMod : PRFunc 2` (`a % b`, `prRecDepth = 3`), exact for ALL `a, b : Nat`! -/
def prDiv : PRFunc 2 :=
  .prec 1 (.zero 1)
    (comp3 prIfZero
      (.proj 3 ⟨2, by decide⟩)
      (.zero 3)
      (comp3 prIfZero
        (comp2 prMonus
          (comp2 prMul (comp1 .succ (.proj 3 ⟨1, by decide⟩)) (.proj 3 ⟨2, by decide⟩))
          (comp1 .succ (.proj 3 ⟨0, by decide⟩)))
        (comp1 .succ (.proj 3 ⟨1, by decide⟩))
        (.proj 3 ⟨1, by decide⟩)))

theorem prEval_prDiv (a b : Nat) : prEval prDiv (vec2 a b) = a / b := by
  induction a with
  | zero =>
      simp [prDiv, prEval, prIter, vec2, vec1, vecHead, vecCons]
  | succ t ih =>
      change prEval prDiv (vecCons (t + 1) (vec1 b)) = (t + 1) / b
      unfold prDiv
      rw [prEval_prec_succ, prEval_comp3, prEval_prIfZero, prEval_proj, prEval_zero]
      rw [prEval_comp3, prEval_prIfZero, prEval_comp2, prEval_prMonus]
      rw [prEval_comp2, prEval_prMul, prEval_comp1, prEval_succ, prEval_proj, vecHead_vec1]
      rw [prEval_comp1, prEval_succ, prEval_proj, vecHead_vec1, prEval_proj]
      change (if b = 0 then 0 else
        if (prEval prDiv (vec2 t b) + 1) * b - (t + 1) = 0 then
          prEval prDiv (vec2 t b) + 1
        else prEval prDiv (vec2 t b)) = (t + 1) / b
      rw [ih]
      cases b with
      | zero => simp
      | succ d =>
          have hne0 : d + 1 ≠ 0 := Nat.succ_ne_zero d
          rw [if_neg hne0]
          have hdm : (d + 1) * (t / (d + 1)) + t % (d + 1) = t := Nat.div_add_mod t (d + 1)
          have hrem : t % (d + 1) < d + 1 := Nat.mod_lt t (Nat.succ_pos d)
          have hmul_comm : (t / (d + 1)) * (d + 1) = (d + 1) * (t / (d + 1)) := Nat.mul_comm _ _
          have hsucc_mul : (t / (d + 1) + 1) * (d + 1) = (t / (d + 1)) * (d + 1) + (d + 1) :=
            Nat.succ_mul _ _
          cases hcmp : decide (t % (d + 1) = d) with
          | true =>
              have hr := of_decide_eq_true hcmp
              have heq_t : t + 1 = (t / (d + 1) + 1) * (d + 1) := by omega
              have hsub0 : (t / (d + 1) + 1) * (d + 1) - (t + 1) = 0 := by omega
              rw [if_pos hsub0, heq_t, Nat.mul_div_cancel _ (Nat.succ_pos d)]
          | false =>
              have hr := of_decide_eq_false hcmp
              have hlt_t : t + 1 < (t / (d + 1) + 1) * (d + 1) := by omega
              have hsub_ne : (t / (d + 1) + 1) * (d + 1) - (t + 1) ≠ 0 := by omega
              rw [if_neg hsub_ne]
              have hdiv_eq : (t + 1) / (d + 1) = t / (d + 1) := by
                have hsplit : t + 1 = (t % (d + 1) + 1) + (d + 1) * (t / (d + 1)) := by omega
                rw [hsplit, Nat.add_mul_div_left _ _ (Nat.succ_pos d)]
                have hsmall : (t % (d + 1) + 1) / (d + 1) = 0 :=
                  Nat.div_eq_of_lt (by omega)
                rw [hsmall, Nat.zero_add]
              exact hdiv_eq.symm

theorem prRecDepth_prDiv : prRecDepth prDiv = 3 := rfl

def prMod : PRFunc 2 :=
  comp2 prMonus (.proj 2 ⟨0, by decide⟩) (comp2 prMul prDiv (.proj 2 ⟨1, by decide⟩))

theorem prEval_prMod (a b : Nat) : prEval prMod (vec2 a b) = a % b := by
  unfold prMod
  rw [prEval_comp2, prEval_prMonus, prEval_proj, prEval_comp2, prEval_prMul, prEval_prDiv, prEval_proj]
  change a - (a / b) * b = a % b
  have hdm : b * (a / b) + a % b = a := Nat.div_add_mod a b
  have hc : (a / b) * b = b * (a / b) := Nat.mul_comm _ _
  omega

theorem prRecDepth_prMod : prRecDepth prMod = 3 := rfl

/-- 19. Binary bit extraction `prBit : PRFunc 2` (`(w / 2^j) % 2`, `prRecDepth = 3`). -/
def prBit : PRFunc 2 :=
  comp2 prMod
    (comp2 prDiv (.proj 2 ⟨0, by decide⟩) (comp2 prPow (prConst 2 2) (.proj 2 ⟨1, by decide⟩)))
    (prConst 2 2)

theorem prEval_prBit (w j : Nat) : prEval prBit (vec2 w j) = (w / 2 ^ j) % 2 := by
  unfold prBit
  rw [prEval_comp2, prEval_prMod, prEval_comp2, prEval_prDiv, prEval_proj]
  rw [prEval_comp2, prEval_prPow, prEval_prConst, prEval_proj]
  rfl

theorem prRecDepth_prBit : prRecDepth prBit = 3 := rfl

/-- 20. Cantor pairing `prCantorPair : PRFunc 2` (`((a + b) * (a + b + 1)) / 2 + b`, `prRecDepth = 3`). -/
def prCantorPair : PRFunc 2 :=
  comp2 prAdd
    (comp2 prDiv
      (comp2 prMul prAdd (comp1 .succ prAdd))
      (prConst 2 2))
    (.proj 2 ⟨1, by decide⟩)

theorem prEval_prCantorPair (a b : Nat) :
    prEval prCantorPair (vec2 a b) = (a + b) * (a + b + 1) / 2 + b := by
  unfold prCantorPair
  rw [prEval_comp2, prEval_prAdd, prEval_comp2, prEval_prDiv, prEval_comp2, prEval_prMul]
  rw [prEval_comp1, prEval_succ, vecHead_vec1, prEval_prAdd, prEval_prConst, prEval_proj]
  rfl

theorem prRecDepth_prCantorPair : prRecDepth prCantorPair = 3 := rfl

theorem prCantorPair_injective {a1 b1 a2 b2 : Nat}
    (h : prEval prCantorPair (vec2 a1 b1) = prEval prCantorPair (vec2 a2 b2)) :
    a1 = a2 ∧ b1 = b2 := by
  rw [prEval_prCantorPair, prEval_prCantorPair] at h
  have htri_even : ∀ s : Nat, 2 * (s * (s + 1) / 2) = s * (s + 1) := by
    intro s
    induction s with
    | zero => rfl
    | succ k ih =>
        have hstep : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        rw [hstep, Nat.add_mul_div_left _ _ (by decide), Nat.mul_add, ih]
  have hlt_tri : ∀ s1 s2 : Nat, s1 < s2 → s1 * (s1 + 1) / 2 + s1 < s2 * (s2 + 1) / 2 := by
    intro s1 s2 hlt
    have h1 := htri_even s1
    have h2 := htri_even s2
    have hle_s : s1 + 1 ≤ s2 := hlt
    have hmul_le : (s1 + 1) * (s1 + 2) ≤ s2 * (s2 + 1) :=
      Nat.mul_le_mul hle_s (by omega)
    have hexp : (s1 + 1) * (s1 + 2) = s1 * (s1 + 1) + 2 * s1 + 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega
  have hsum_eq : a1 + b1 = a2 + b2 := by
    cases h1 : decide (a1 + b1 < a2 + b2) with
    | true =>
        have hlt := hlt_tri (a1 + b1) (a2 + b2) (of_decide_eq_true h1)
        omega
    | false =>
        cases h2 : decide (a2 + b2 < a1 + b1) with
        | true =>
            have hlt := hlt_tri (a2 + b2) (a1 + b1) (of_decide_eq_true h2)
            omega
        | false =>
            have hn1 := of_decide_eq_false h1
            have hn2 := of_decide_eq_false h2
            omega
  rw [hsum_eq] at h
  exact ⟨by omega, by omega⟩

/-! ## Section 4: Universal Grzegorczyk Hierarchy Growth Envelope (Meyer–Ritchie Theorem) -/

/-- Exact functional iteration `iter f n x = f^n(x)`. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x     => x
  | n + 1, x => f (iter f n x)

theorem iter_zero (f : Nat → Nat) (x : Nat) : iter f 0 x = x := rfl
theorem iter_succ (f : Nat → Nat) (n x : Nat) : iter f (n + 1) x = f (iter f n x) := rfl

theorem iter_add (f : Nat → Nat) (a b x : Nat) :
    iter f (a + b) x = iter f a (iter f b x) := by
  induction a with
  | zero => simp [iter]
  | succ k ih =>
      have h : k + 1 + b = (k + b) + 1 := by omega
      rw [h, iter_succ, iter_succ, ih]

theorem iter_mono_arg {f : Nat → Nat} (hmono : ∀ a b, a ≤ b → f a ≤ f b)
    (n : Nat) {a b : Nat} (hab : a ≤ b) : iter f n a ≤ iter f n b := by
  induction n with
  | zero => exact hab
  | succ k ih => exact hmono _ _ ih

theorem iter_le_of_infl {f : Nat → Nat} (hinf : ∀ x, x ≤ f x) (n x : Nat) :
    x ≤ iter f n x := by
  induction n with
  | zero => exact Nat.le_refl x
  | succ k ih => exact Nat.le_trans ih (hinf _)

theorem iter_mono_steps {f : Nat → Nat} (hinf : ∀ x, x ≤ f x)
    {m n : Nat} (hmn : m ≤ n) (x : Nat) : iter f m x ≤ iter f n x := by
  have heq : n = (n - m) + m := by omega
  rw [heq, iter_add]
  exact iter_le_of_infl hinf (n - m) (iter f m x)

theorem iter_mono_fn {f g : Nat → Nat} (hfg : ∀ x, f x ≤ g x)
    (hg_mono : ∀ a b, a ≤ b → g a ≤ g b) (n x : Nat) :
    iter f n x ≤ iter g n x := by
  induction n with
  | zero => exact Nat.le_refl x
  | succ k ih =>
      simp only [iter]
      exact Nat.le_trans (hfg _) (hg_mono _ _ ih)

/-- Fast-growing Grzegorczyk hierarchy `grz : Nat → Nat → Nat`:
    `grz 0 n = n + 1`, `grz (r + 1) n = (grz r)^(n + 1)(n)`. -/
def grz : Nat → Nat → Nat
  | 0, n     => n + 1
  | r + 1, n => iter (grz r) (n + 1) n

theorem grz_zero (n : Nat) : grz 0 n = n + 1 := rfl
theorem grz_succ (r n : Nat) : grz (r + 1) n = iter (grz r) (n + 1) n := rfl

theorem grz_gt_self (r n : Nat) : n < grz r n := by
  induction r generalizing n with
  | zero => exact Nat.lt_succ_self n
  | succ k ih =>
      rw [grz_succ, iter_succ]
      have hinf : ∀ x, x ≤ grz k x := fun x => Nat.le_of_lt (ih x)
      exact Nat.lt_of_le_of_lt (iter_le_of_infl hinf n n) (ih _)

theorem grz_le_self (r n : Nat) : n ≤ grz r n :=
  Nat.le_of_lt (grz_gt_self r n)

theorem grz_mono_arg (r : Nat) {a b : Nat} (hab : a ≤ b) : grz r a ≤ grz r b := by
  induction r generalizing a b with
  | zero => exact Nat.succ_le_succ hab
  | succ k ih =>
      rw [grz_succ, grz_succ]
      have h1 : iter (grz k) (a + 1) a ≤ iter (grz k) (a + 1) b :=
        iter_mono_arg (fun _ _ h => ih h) (a + 1) hab
      have h2 : iter (grz k) (a + 1) b ≤ iter (grz k) (b + 1) b :=
        iter_mono_steps (grz_le_self k) (Nat.succ_le_succ hab) b
      exact Nat.le_trans h1 h2

theorem grz_le_succ_level (r n : Nat) : grz r n ≤ grz (r + 1) n := by
  rw [grz_succ]
  have h1 : grz r n = iter (grz r) 1 n := rfl
  rw [h1]
  exact iter_mono_steps (grz_le_self r) (Nat.succ_le_succ (Nat.zero_le n)) n

theorem grz_mono_level {r1 r2 : Nat} (hr : r1 ≤ r2) (n : Nat) : grz r1 n ≤ grz r2 n := by
  induction hr with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (grz_le_succ_level _ n)

theorem grz_one_eq (n : Nat) : grz 1 n = 2 * n + 1 := by
  rw [grz_succ]
  have hadd : ∀ m x : Nat, iter (grz 0) m x = x + m := by
    intro m x
    induction m with
    | zero => simp [iter]
    | succ k ih => simp [iter, grz_zero, ih]; omega
  rw [hadd]
  omega

theorem grz_succ_ge_two_mul_add_one (r n : Nat) : 2 * n + 1 ≤ grz (r + 1) n := by
  rw [← grz_one_eq n]
  exact grz_mono_level (Nat.succ_le_succ (Nat.zero_le r)) n

/-- Key absorption lemma: iterating `grz (r + 1)` just `k` times exceeds `(k + 1) * x + k`! -/
theorem iter_grz_succ_ge_linear (r k x : Nat) :
    (k + 1) * x + k ≤ iter (grz (r + 1)) k x := by
  induction k with
  | zero => simp [iter]
  | succ m ih =>
      rw [iter_succ]
      have hstep := grz_succ_ge_two_mul_add_one r (iter (grz (r + 1)) m x)
      have hlin : (m + 1 + 1) * x + (m + 1) ≤ 2 * ((m + 1) * x + m) + 1 := by
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      omega

/-- Exact single-step level absorption: `iter (grz r) c x ≤ grz (r + 1) (x + c)`. -/
theorem iter_grz_le_grz_succ (r c x : Nat) :
    iter (grz r) c x ≤ grz (r + 1) (x + c) := by
  rw [grz_succ]
  have h1 : iter (grz r) c x ≤ iter (grz r) c (x + c) :=
    iter_mono_arg (fun _ _ h => grz_mono_arg r h) c (Nat.le_add_right x c)
  have h2 : iter (grz r) c (x + c) ≤ iter (grz r) (x + c + 1) (x + c) :=
    iter_mono_steps (grz_le_self r) (by omega) (x + c)
  exact Nat.le_trans h1 h2

/-- **Meyer–Ritchie / Grzegorczyk Iterated Growth Envelope (`prEval_iter_grz_bound`)**:
    For EVERY `PRFunc` `f` of recursion depth `r = prRecDepth f`, there exists a constant
    `c : Nat` depending only on `f` such that for ALL input tuples `xs`,
    `prEval f xs ≤ iter (grz (prRecDepth f)) c (maxFin k xs)`! -/
theorem prEval_iter_grz_bound :
    ∀ {k : Nat} (f : PRFunc k),
      ∃ c : Nat, ∀ xs : Fin k → Nat,
        prEval f xs ≤ iter (grz (prRecDepth f)) c (maxFin k xs) := by
  intro k f
  induction f with
  | zero k =>
      exact ⟨0, fun _ => Nat.zero_le _⟩
  | succ =>
      refine ⟨1, fun xs => ?_⟩
      simp only [prEval, prRecDepth, iter, grz_zero, maxFin]
      have hle : vecHead xs ≤ max (vecHead xs) 0 := Nat.le_max_left _ _
      omega
  | proj k i =>
      refine ⟨0, fun xs => ?_⟩
      simp only [prEval, iter]
      exact le_maxFin k xs i
  | comp m k g hs ihg ihhs =>
      let r := prRecDepth (.comp m k g hs)
      have hrg : prRecDepth g ≤ r := Nat.le_max_left _ _
      have hrhs : ∀ j : Fin m, prRecDepth (hs j) ≤ r := fun j =>
        Nat.le_trans (le_maxFin m (fun i => prRecDepth (hs i)) j) (Nat.le_max_right _ _)
      obtain ⟨cg, hcg⟩ := ihg
      have hhs_r : ∀ j : Fin m, ∃ c : Nat, ∀ xs : Fin k → Nat,
          prEval (hs j) xs ≤ iter (grz r) c (maxFin k xs) := by
        intro j
        obtain ⟨cj, hcj⟩ := ihhs j
        refine ⟨cj, fun xs => Nat.le_trans (hcj xs) ?_⟩
        exact iter_mono_fn (grz_mono_level (hrhs j)) (fun _ _ h => grz_mono_arg r h) cj _
      obtain ⟨ch, hch⟩ := fin_exists_uniform_bound m
        (fun j c => ∀ xs : Fin k → Nat, prEval (hs j) xs ≤ iter (grz r) c (maxFin k xs))
        hhs_r
        (fun j c1 c2 hle h1 xs =>
          Nat.le_trans (h1 xs) (iter_mono_steps (grz_le_self r) hle _))
      refine ⟨cg + ch, fun xs => ?_⟩
      rw [prEval_comp]
      have hg1 : prEval g (fun j => prEval (hs j) xs) ≤
          iter (grz r) cg (maxFin m (fun j => prEval (hs j) xs)) :=
        Nat.le_trans (hcg _) (iter_mono_fn (grz_mono_level hrg) (fun _ _ h => grz_mono_arg r h) cg _)
      have harg : maxFin m (fun j => prEval (hs j) xs) ≤ iter (grz r) ch (maxFin k xs) :=
        maxFin_le m _ _ (fun j => hch j xs)
      have hg2 : iter (grz r) cg (maxFin m (fun j => prEval (hs j) xs)) ≤
          iter (grz r) cg (iter (grz r) ch (maxFin k xs)) :=
        iter_mono_arg (fun _ _ h => grz_mono_arg r h) cg harg
      rw [← iter_add] at hg2
      exact Nat.le_trans hg1 hg2
  | prec k b st ihb ihs =>
      let r := max (prRecDepth b) (prRecDepth st)
      have hrb : prRecDepth b ≤ r := Nat.le_max_left _ _
      have hrs : prRecDepth st ≤ r := Nat.le_max_right _ _
      obtain ⟨cb, hcb⟩ := ihb
      obtain ⟨cs, hcs⟩ := ihs
      refine ⟨cb + cs + 2, fun xs => ?_⟩
      let M := maxFin (k + 1) xs
      have hhead : vecHead xs ≤ M := le_maxFin (k + 1) xs ⟨0, Nat.zero_lt_succ k⟩
      have htail : maxFin k (vecTail xs) ≤ M :=
        maxFin_le k (vecTail xs) M (fun j => le_maxFin (k + 1) xs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      have hloop : ∀ t : Nat, t ≤ vecHead xs →
          prIter (prEval b (vecTail xs))
            (fun s acc => prEval st (vecCons s (vecCons acc (vecTail xs)))) t ≤
          iter (grz r) (cb + t * cs) M := by
        intro t
        induction t with
        | zero =>
            intro _
            simp only [prIter, Nat.zero_mul, Nat.add_zero]
            have hb1 : prEval b (vecTail xs) ≤ iter (grz r) cb (maxFin k (vecTail xs)) :=
              Nat.le_trans (hcb _) (iter_mono_fn (grz_mono_level hrb) (fun _ _ h => grz_mono_arg r h) cb _)
            exact Nat.le_trans hb1 (iter_mono_arg (fun _ _ h => grz_mono_arg r h) cb htail)
        | succ s ih =>
            intro hsle
            simp only [prIter]
            have hprev := ih (by omega)
            have hs1 : prEval st (vecCons s (vecCons (prIter (prEval b (vecTail xs))
                (fun s' acc => prEval st (vecCons s' (vecCons acc (vecTail xs)))) s) (vecTail xs))) ≤
                iter (grz r) cs (maxFin (k + 2) (vecCons s (vecCons (prIter (prEval b (vecTail xs))
                  (fun s' acc => prEval st (vecCons s' (vecCons acc (vecTail xs)))) s) (vecTail xs)))) :=
              Nat.le_trans (hcs _) (iter_mono_fn (grz_mono_level hrs) (fun _ _ h => grz_mono_arg r h) cs _)
            have hM_le : M ≤ iter (grz r) (cb + s * cs) M :=
              iter_le_of_infl (grz_le_self r) (cb + s * cs) M
            have hmax_le : maxFin (k + 2) (vecCons s (vecCons (prIter (prEval b (vecTail xs))
                (fun s' acc => prEval st (vecCons s' (vecCons acc (vecTail xs)))) s) (vecTail xs))) ≤
                iter (grz r) (cb + s * cs) M := by
              rw [maxFin_cons, maxFin_cons]
              exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨hprev, Nat.le_trans htail hM_le⟩⟩
            have hs2 := Nat.le_trans hs1 (iter_mono_arg (fun _ _ h => grz_mono_arg r h) cs hmax_le)
            rw [← iter_add] at hs2
            have hexp : cs + (cb + s * cs) = cb + (s + 1) * cs := by
              rw [Nat.succ_mul]; omega
            rw [hexp] at hs2
            exact hs2
      have hfin := hloop (vecHead xs) (Nat.le_refl _)
      have hmul_le : cb + vecHead xs * cs ≤ cb + M * cs :=
        Nat.add_le_add_left (Nat.mul_le_mul_right cs hhead) cb
      have hfin2 := Nat.le_trans hfin (iter_mono_steps (grz_le_self r) hmul_le M)
      -- Absorb `iter (grz r) (cb + M * cs) M` into `iter (grz (r + 1)) (cb + cs + 2) M`!
      let Y := iter (grz (r + 1)) (cb + cs + 1) M
      have hY_lin : (cb + cs + 2) * M + (cb + cs + 1) ≤ Y :=
        iter_grz_succ_ge_linear r (cb + cs + 1) M
      have hY_ge_M : M ≤ Y := iter_le_of_infl (grz_le_self (r + 1)) (cb + cs + 1) M
      have hY_ge_steps : cb + M * cs ≤ Y + 1 := by
        have hmul1 : M * cs ≤ (cb + cs + 2) * M := by
          rw [Nat.mul_comm M cs]
          exact Nat.mul_le_mul_right M (by omega)
        omega
      have habs1 : iter (grz r) (cb + M * cs) M ≤ iter (grz r) (cb + M * cs) Y :=
        iter_mono_arg (fun _ _ h => grz_mono_arg r h) (cb + M * cs) hY_ge_M
      have habs2 : iter (grz r) (cb + M * cs) Y ≤ iter (grz r) (Y + 1) Y :=
        iter_mono_steps (grz_le_self r) hY_ge_steps Y
      have habs3 : iter (grz r) (Y + 1) Y = iter (grz (r + 1)) (cb + cs + 2) M := by
        rw [← grz_succ r Y, ← iter_succ (grz (r + 1)) (cb + cs + 1) M]
      exact Nat.le_trans hfin2 (Nat.le_trans habs1 (Nat.le_trans habs2 (Nat.le_of_eq habs3)))

/-- **Single-Level Grzegorczyk Dominance Corollary (`prEval_bounded_by_recDepth`)**:
    Every `PRFunc` `f` of primitive-recursion depth `r = prRecDepth f` is bounded by
    a single evaluation of `grz (r + 1)` at `maxFin k xs + C`! -/
theorem prEval_bounded_by_recDepth {k : Nat} (f : PRFunc k) :
    ∃ C : Nat, ∀ xs : Fin k → Nat,
      prEval f xs ≤ grz (prRecDepth f + 1) (maxFin k xs + C) := by
  obtain ⟨c, hc⟩ := prEval_iter_grz_bound f
  exact ⟨c, fun xs => Nat.le_trans (hc xs) (iter_grz_le_grz_succ (prRecDepth f) c (maxFin k xs))⟩

end ProtocolC.PrimitiveRecursiveClosureArith
