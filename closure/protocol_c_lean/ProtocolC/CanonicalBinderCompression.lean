/-
  Protocol C — Agent `PC-BINDER-COMP`: General Dense-Binder Unary Compression Theorem
  ====================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus,
  AlphaNormalizationNoShadow, AlphaNormProofLifting}` ONLY — ZERO Mathlib,
  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
  `#print axioms ⊆ {propext, Quot.sound}`).

  Proves mathematically WHY canonical α-normalization (`canonAlphaNormNNF`) neutralizes
  arbitrary sparse variable-ID inflation (such as huge bound variable IDs in unary-coded
  ASCII `nnfLen` — e.g. `v6034` in `P3-1c` compressing `33.7×` from `14,579 → 433`, or
  arbitrarily large `binderDed` variable IDs `v_k` compressing from `3k + 8 → 11`):

  1. **Exact Variable-Ceiling Invariants on `alphaNormAux` & `canonAlphaNormNNF`:**
     - For EVERY `φ : NNFForm` (even open):
       `maxNumVarNNF (canonAlphaNormNNF φ) ≤ maxFreeNumVarNNF φ + numBindersNNF φ`
       `maxSetVarNNF (canonAlphaNormNNF φ) ≤ maxFreeSetVarNNF φ + setBindersNNF φ`
     - For EVERY CLOSED `φ : NNFForm` (`freeVarsNNF φ = [] ∧ freeSetVarsNNF φ = []`):
       `maxFreeNumVarNNF φ = 0 ∧ maxFreeSetVarNNF φ = 0`,
       `maxNumVarNNF (canonAlphaNormNNF φ) ≤ numBindersNNF φ`,
       `maxSetVarNNF (canonAlphaNormNNF φ) ≤ setBindersNNF φ`.

  2. **Universal Variable-ID-Independent Unary `nnfLen` Upper Bounds:**
     - `termLen_le_of_var_bound`:
       `(∀ v ∈ termVars t, v ≤ M) → termLen t ≤ (M + 2) * termAstSize t`
     - `nnfLen_le_of_var_bounds`:
       `maxNumVarNNF φ ≤ M → maxSetVarNNF φ ≤ M → nnfLen φ ≤ (M + 4) * totalAstNodesNNF φ`
     - `canonAlphaNormNNF_closed_nnfLen_le_tight`:
       For EVERY closed `φ : NNFForm`,
       `nnfLen (canonAlphaNormNNF φ) ≤ (max (numBindersNNF φ) (setBindersNNF φ) + 4) * totalAstNodesNNF φ`
     - `canonAlphaNormNNF_closed_nnfLen_le_ast`:
       For EVERY closed `φ : NNFForm`,
       `nnfLen (canonAlphaNormNNF φ) ≤ (numBindersNNF φ + setBindersNNF φ + 6) * totalAstNodesNNF φ`
       — 100% independent of the original raw variable IDs in `φ`!

  3. **Neutralization of Arbitrary Binder-ID Inflation (`binderInflated k`):**
     - `binderInflated k := .all k (.eq (.var k) (.var k))` has `nnfLen = 3 * k + 8 ≥ 3 * k`
       (unbounded in `k`), YET `canonAlphaNormNNF (binderInflated k) = .all 1 (.eq (.var 1) (.var 1))`
       with EXACT constant `nnfLen = 11 ≤ 20` FOR ALL `k : Nat`, preserving `holdsNNF`,
       `dualNNF`, and `noShadowingNNF [] [] = true`!
     - Also proved for a shadowed second-order family `binderInflatedSecondOrder k`
       (`nnfLen = 7 * k + 21` → constant `nnfLen = 30` and `noShadowingNNF = true` for ALL `k`).

  4. **Concrete Kernel Compression Benchmarks (`by rfl` + symbolic `10^100`):**
     - `binderInflated 1000`: `3,008 → 11` (`273.5×` compression, `by rfl`)
     - `binderInflated 5000`: `15,008 → 11` (`1,364.4×` compression, `by rfl`)
     - `binderInflatedSecondOrder 5000`: shadowed `35,021` → shadowing-free `30` (`1,167.4×` compression, `by rfl`)
     - `binderInflated (10 ^ 100)`: `≥ 3 * 10^100 → 11` (instant symbolic corollary)
-/
import ProtocolC.TargetCalculus
import ProtocolC.AlphaNormalizationNoShadow
import ProtocolC.AlphaNormProofLifting

namespace ProtocolC.CanonicalBinderCompression

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting

/-- Alias for `nnfAstSize`: counts every formula node AND every nested arithmetic term node
    in an `NNFForm`, 100% independent of variable ID magnitudes. -/
abbrev totalAstNodesNNF : NNFForm → Nat := nnfAstSize

/-! ## Part 1: Exact Counter-Range & Max-Variable Invariants on `canonAlphaNormNNF` -/

/-- Renaming a term by a map bounded by `B` produces a term whose max variable ID is `≤ B`. -/
theorem maxVarTerm_renameTerm_le {nMap : Nat → Nat} {B : Nat} {t : Term}
    (hB : ∀ v ∈ termVars t, nMap v ≤ B) :
    maxVarTerm (renameTerm nMap t) ≤ B := by
  induction t with
  | zero => exact Nat.zero_le B
  | var x => exact hB x (List.mem_singleton.mpr rfl)
  | succ t ih => exact ih hB
  | add t1 t2 ih1 ih2 | mul t1 t2 ih1 ih2 =>
    simp only [renameTerm, maxVarTerm]
    have h1 := ih1 (fun v hv => hB v (List.mem_append_left _ hv))
    have h2 := ih2 (fun v hv => hB v (List.mem_append_right _ hv))
    omega

/-- **Exact Numeric Variable-Ceiling Invariant for `alphaNormAux`**:
    Every numeric variable (free or bound) occurring anywhere in `(alphaNormAux ... φ).1`
    is strictly bounded by `BN`, provided all free variables map to `≤ BN` and
    `nextN + numBindersNNF φ ≤ BN + 1`. -/
theorem alphaNormAux_maxNumVar_le (BN : Nat) (φ : NNFForm) :
    ∀ (nMap sMap : Nat → Nat) (nextN nextS : Nat),
      (∀ v ∈ freeVarsNNF φ, nMap v ≤ BN) →
      nextN + numBindersNNF φ ≤ BN + 1 →
      maxNumVarNNF (alphaNormAux nMap sMap nextN nextS φ).1 ≤ BN := by
  induction φ with
  | eq t1 t2 | neq t1 t2 =>
    intro nMap sMap _ _ hn _
    simp only [alphaNormAux, maxNumVarNNF]
    have h1 := maxVarTerm_renameTerm_le (B := BN) (fun v hv => hn v (List.mem_append_left _ hv))
    have h2 := maxVarTerm_renameTerm_le (B := BN) (fun v hv => hn v (List.mem_append_right _ hv))
    omega
  | mem t _ | nmem t _ =>
    intro nMap sMap _ _ hn _
    simp only [alphaNormAux, maxNumVarNNF]
    exact maxVarTerm_renameTerm_le (B := BN) hn
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    intro nMap sMap nextN nextS hn hN
    simp only [alphaNormAux, maxNumVarNNF]
    simp only [numBindersNNF] at hN
    have hc1 := alphaNormAux_counters nMap sMap nextN nextS f1
    have h1 := ih1 nMap sMap nextN nextS
      (fun v hv => hn v (List.mem_append_left _ hv)) (by omega)
    have h2 := ih2 nMap sMap
      (alphaNormAux nMap sMap nextN nextS f1).2.1
      (alphaNormAux nMap sMap nextN nextS f1).2.2
      (fun v hv => hn v (List.mem_append_right _ hv)) (by omega)
    omega
  | all x f ih | ex x f ih =>
    intro nMap sMap nextN nextS hn hN
    simp only [alphaNormAux, maxNumVarNNF]
    simp only [numBindersNNF] at hN
    have hbody := ih (updateNum nMap x nextN) sMap (nextN + 1) nextS
      (fun v hv => by
        by_cases hvx : v = x
        · subst hvx; simp only [updateNum, ↓reduceIte]; omega
        · simp only [updateNum, hvx, ↓reduceIte]
          apply hn v
          simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
          exact ⟨hv, hvx⟩)
      (by omega)
    omega
  | allSet X f ih | exSet X f ih =>
    intro nMap sMap nextN nextS hn hN
    simp only [alphaNormAux, maxNumVarNNF]
    simp only [numBindersNNF] at hN
    exact ih nMap (updateNum sMap X nextS) nextN (nextS + 1) hn hN

/-- **Exact Set Variable-Ceiling Invariant for `alphaNormAux`**:
    Every set variable (free or bound) occurring anywhere in `(alphaNormAux ... φ).1`
    is strictly bounded by `BS`, provided all free set variables map to `≤ BS` and
    `nextS + setBindersNNF φ ≤ BS + 1`. -/
theorem alphaNormAux_maxSetVar_le (BS : Nat) (φ : NNFForm) :
    ∀ (nMap sMap : Nat → Nat) (nextN nextS : Nat),
      (∀ V ∈ freeSetVarsNNF φ, sMap V ≤ BS) →
      nextS + setBindersNNF φ ≤ BS + 1 →
      maxSetVarNNF (alphaNormAux nMap sMap nextN nextS φ).1 ≤ BS := by
  induction φ with
  | eq _ _ | neq _ _ =>
    intro _ _ _ _ _ _
    simp only [alphaNormAux, maxSetVarNNF]
    exact Nat.zero_le BS
  | mem _ X | nmem _ X =>
    intro _ sMap _ _ hs _
    simp only [alphaNormAux, maxSetVarNNF]
    exact hs X (List.mem_singleton.mpr rfl)
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    intro nMap sMap nextN nextS hs hS
    simp only [alphaNormAux, maxSetVarNNF]
    simp only [setBindersNNF] at hS
    have hc1 := alphaNormAux_counters nMap sMap nextN nextS f1
    have h1 := ih1 nMap sMap nextN nextS
      (fun V hV => hs V (List.mem_append_left _ hV)) (by omega)
    have h2 := ih2 nMap sMap
      (alphaNormAux nMap sMap nextN nextS f1).2.1
      (alphaNormAux nMap sMap nextN nextS f1).2.2
      (fun V hV => hs V (List.mem_append_right _ hV)) (by omega)
    omega
  | all x f ih | ex x f ih =>
    intro nMap sMap nextN nextS hs hS
    simp only [alphaNormAux, maxSetVarNNF]
    simp only [setBindersNNF] at hS
    exact ih (updateNum nMap x nextN) sMap (nextN + 1) nextS hs hS
  | allSet X f ih | exSet X f ih =>
    intro nMap sMap nextN nextS hs hS
    simp only [alphaNormAux, maxSetVarNNF]
    simp only [setBindersNNF] at hS
    have hbody := ih nMap (updateNum sMap X nextS) nextN (nextS + 1)
      (fun V hV => by
        by_cases hVX : V = X
        · subst hVX; simp only [updateNum, ↓reduceIte]; omega
        · simp only [updateNum, hVX, ↓reduceIte]
          apply hs V
          simp only [freeSetVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
          exact ⟨hV, hVX⟩)
      (by omega)
    omega

/-- For ANY `φ : NNFForm` (open or closed), every numeric variable in `canonAlphaNormNNF φ`
    is `≤ maxFreeNumVarNNF φ + numBindersNNF φ`. -/
theorem canonAlphaNormNNF_maxNumVar_le (φ : NNFForm) :
    maxNumVarNNF (canonAlphaNormNNF φ) ≤ maxFreeNumVarNNF φ + numBindersNNF φ := by
  unfold canonAlphaNormNNF
  exact alphaNormAux_maxNumVar_le (maxFreeNumVarNNF φ + numBindersNNF φ) φ
    id id (maxFreeNumVarNNF φ + 1) (maxFreeSetVarNNF φ + 1)
    (fun v hv => by
      have := freeVarsNNF_le_maxFreeNumVarNNF hv
      dsimp only [id]; omega)
    (by omega)

/-- For ANY `φ : NNFForm` (open or closed), every set variable in `canonAlphaNormNNF φ`
    is `≤ maxFreeSetVarNNF φ + setBindersNNF φ`. -/
theorem canonAlphaNormNNF_maxSetVar_le (φ : NNFForm) :
    maxSetVarNNF (canonAlphaNormNNF φ) ≤ maxFreeSetVarNNF φ + setBindersNNF φ := by
  unfold canonAlphaNormNNF
  exact alphaNormAux_maxSetVar_le (maxFreeSetVarNNF φ + setBindersNNF φ) φ
    id id (maxFreeNumVarNNF φ + 1) (maxFreeSetVarNNF φ + 1)
    (fun V hV => by
      have := freeSetVarsNNF_le_maxFreeSetVarNNF hV
      dsimp only [id]; omega)
    (by omega)

/-- For any numerically closed `φ`, `maxFreeNumVarNNF φ = 0`. -/
theorem maxFreeNumVarNNF_eq_zero_of_closed {φ : NNFForm} (h : freeVarsNNF φ = []) :
    maxFreeNumVarNNF φ = 0 := by
  simp [maxFreeNumVarNNF, listMax, h]

/-- For any set-closed `φ`, `maxFreeSetVarNNF φ = 0`. -/
theorem maxFreeSetVarNNF_eq_zero_of_closed {φ : NNFForm} (h : freeSetVarsNNF φ = []) :
    maxFreeSetVarNNF φ = 0 := by
  simp [maxFreeSetVarNNF, listMax, h]

/-- **Exact Closed-Formula Counter-Range Theorem**:
    For ANY closed `φ : NNFForm` (`freeVarsNNF φ = [] ∧ freeSetVarsNNF φ = []`),
    `maxFreeNumVarNNF φ = 0`, `maxFreeSetVarNNF φ = 0`, EVERY numeric variable occurring anywhere
    in `canonAlphaNormNNF φ` is `≤ numBindersNNF φ`, and EVERY set variable occurring anywhere
    in `canonAlphaNormNNF φ` is `≤ setBindersNNF φ`! -/
theorem canonAlphaNormNNF_closed_var_bounds {φ : NNFForm}
    (hNum : freeVarsNNF φ = []) (hSet : freeSetVarsNNF φ = []) :
    maxFreeNumVarNNF φ = 0 ∧
    maxFreeSetVarNNF φ = 0 ∧
    maxNumVarNNF (canonAlphaNormNNF φ) ≤ numBindersNNF φ ∧
    maxSetVarNNF (canonAlphaNormNNF φ) ≤ setBindersNNF φ := by
  have hzN := maxFreeNumVarNNF_eq_zero_of_closed hNum
  have hzS := maxFreeSetVarNNF_eq_zero_of_closed hSet
  have hN := canonAlphaNormNNF_maxNumVar_le φ
  have hS := canonAlphaNormNNF_maxSetVar_le φ
  rw [hzN, Nat.zero_add] at hN
  rw [hzS, Nat.zero_add] at hS
  exact ⟨hzN, hzS, hN, hS⟩

/-! ## Part 2: Universal Variable-ID-Independent Unary `nnfLen` Upper Bounds -/

/-- **Term Unary Length Bound (`termLen_le_of_var_bound`)**:
    If every variable occurring in `t` has ID `≤ M`, then
    `termLen t ≤ (M + 2) * termAstSize t`. -/
theorem termLen_le_of_var_bound {M : Nat} {t : Term}
    (hM : ∀ v ∈ termVars t, v ≤ M) :
    termLen t ≤ (M + 2) * termAstSize t := by
  induction t with
  | zero =>
    simp only [termLen, termAstSize, Nat.mul_one]
    omega
  | var x =>
    have hx := hM x (List.mem_singleton.mpr rfl)
    simp only [termLen, termAstSize, Nat.mul_one]
    omega
  | succ t ih =>
    have h1 := ih hM
    simp only [termLen, termAstSize]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | add t1 t2 ih1 ih2 | mul t1 t2 ih1 ih2 =>
    have h1 := ih1 (fun v hv => hM v (List.mem_append_left _ hv))
    have h2 := ih2 (fun v hv => hM v (List.mem_append_right _ hv))
    simp only [termLen, termAstSize]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

/-- Corollary using `maxVarTerm t ≤ M`. -/
theorem termLen_le_of_maxVar_le {M : Nat} {t : Term} (hM : maxVarTerm t ≤ M) :
    termLen t ≤ (M + 2) * termAstSize t :=
  termLen_le_of_var_bound (fun _ hv => Nat.le_trans (termVars_le_maxVarTerm hv) hM)

/-- **General Formula Unary Length Bound (`nnfLen_le_of_var_bounds`)**:
    For ANY `φ : NNFForm` whose numeric and set variables are all bounded by `M`,
    `nnfLen φ ≤ (M + 4) * totalAstNodesNNF φ`. -/
theorem nnfLen_le_of_var_bounds {M : Nat} (φ : NNFForm)
    (hN : maxNumVarNNF φ ≤ M) (hS : maxSetVarNNF φ ≤ M) :
    nnfLen φ ≤ (M + 4) * totalAstNodesNNF φ := by
  induction φ with
  | eq t1 t2 =>
    simp only [maxNumVarNNF] at hN
    have h1 := termLen_le_of_maxVar_le (M := M) (t := t1) (by omega)
    have h2 := termLen_le_of_maxVar_le (M := M) (t := t2) (by omega)
    have h1' : (M + 2) * termAstSize t1 ≤ (M + 4) * termAstSize t1 :=
      Nat.mul_le_mul_right _ (by omega)
    have h2' : (M + 2) * termAstSize t2 ≤ (M + 4) * termAstSize t2 :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [nnfLen, totalAstNodesNNF, nnfAstSize]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  | neq t1 t2 =>
    simp only [maxNumVarNNF] at hN
    have h1 := termLen_le_of_maxVar_le (M := M) (t := t1) (by omega)
    have h2 := termLen_le_of_maxVar_le (M := M) (t := t2) (by omega)
    have h1' : (M + 2) * termAstSize t1 ≤ (M + 4) * termAstSize t1 :=
      Nat.mul_le_mul_right _ (by omega)
    have h2' : (M + 2) * termAstSize t2 ≤ (M + 4) * termAstSize t2 :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [nnfLen, totalAstNodesNNF, nnfAstSize]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  | mem t X =>
    simp only [maxNumVarNNF] at hN
    simp only [maxSetVarNNF] at hS
    have h1 := termLen_le_of_maxVar_le (M := M) (t := t) hN
    have h1' : (M + 2) * termAstSize t ≤ (M + 4) * termAstSize t :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [nnfLen, totalAstNodesNNF, nnfAstSize]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | nmem t X =>
    simp only [maxNumVarNNF] at hN
    simp only [maxSetVarNNF] at hS
    have h1 := termLen_le_of_maxVar_le (M := M) (t := t) hN
    have h1' : (M + 2) * termAstSize t ≤ (M + 4) * termAstSize t :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [nnfLen, totalAstNodesNNF, nnfAstSize]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp only [maxNumVarNNF] at hN
    simp only [maxSetVarNNF] at hS
    have h1 := ih1 (by omega) (by omega)
    have h2 := ih2 (by omega) (by omega)
    simp only [nnfLen, totalAstNodesNNF, nnfAstSize] at h1 h2 ⊢
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  | all x f ih | ex x f ih =>
    simp only [maxNumVarNNF] at hN
    simp only [maxSetVarNNF] at hS
    have h1 := ih (by omega) hS
    simp only [nnfLen, totalAstNodesNNF, nnfAstSize] at h1 ⊢
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | allSet X f ih | exSet X f ih =>
    simp only [maxNumVarNNF] at hN
    simp only [maxSetVarNNF] at hS
    have h1 := ih hN (by omega)
    simp only [nnfLen, totalAstNodesNNF, nnfAstSize] at h1 ⊢
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- **General Open-or-Closed Dense-Binder Compression Theorem**:
    For ANY `φ : NNFForm`, `nnfLen (canonAlphaNormNNF φ)` depends ONLY on its free-variable
    ceiling, binder counts, and structural AST node count — NEVER on raw bound variable IDs! -/
theorem canonAlphaNormNNF_nnfLen_le_ast (φ : NNFForm) :
    nnfLen (canonAlphaNormNNF φ) ≤
      (max (maxFreeNumVarNNF φ + numBindersNNF φ)
           (maxFreeSetVarNNF φ + setBindersNNF φ) + 4) * totalAstNodesNNF φ := by
  let M := max (maxFreeNumVarNNF φ + numBindersNNF φ) (maxFreeSetVarNNF φ + setBindersNNF φ)
  have hN : maxNumVarNNF (canonAlphaNormNNF φ) ≤ M :=
    Nat.le_trans (canonAlphaNormNNF_maxNumVar_le φ) (Nat.le_max_left _ _)
  have hS : maxSetVarNNF (canonAlphaNormNNF φ) ≤ M :=
    Nat.le_trans (canonAlphaNormNNF_maxSetVar_le φ) (Nat.le_max_right _ _)
  have hbound := nnfLen_le_of_var_bounds (M := M) (canonAlphaNormNNF φ) hN hS
  rw [show totalAstNodesNNF (canonAlphaNormNNF φ) = totalAstNodesNNF φ from
    canonAlphaNormNNF_astSize_eq φ] at hbound
  exact hbound

/-- **Tight Closed-Formula Dense-Binder Compression Theorem**:
    For EVERY closed `φ : NNFForm`,
    `nnfLen (canonAlphaNormNNF φ) ≤ (max (numBindersNNF φ) (setBindersNNF φ) + 4) * totalAstNodesNNF φ`! -/
theorem canonAlphaNormNNF_closed_nnfLen_le_tight {φ : NNFForm}
    (hNum : freeVarsNNF φ = []) (hSet : freeSetVarsNNF φ = []) :
    nnfLen (canonAlphaNormNNF φ) ≤
      (max (numBindersNNF φ) (setBindersNNF φ) + 4) * totalAstNodesNNF φ := by
  have h := canonAlphaNormNNF_nnfLen_le_ast φ
  rw [maxFreeNumVarNNF_eq_zero_of_closed hNum, maxFreeSetVarNNF_eq_zero_of_closed hSet,
      Nat.zero_add, Nat.zero_add] at h
  exact h

/-- **Main Headline Closed-Formula Compression Theorem (`canonAlphaNormNNF_closed_nnfLen_le_ast`)**:
    For EVERY closed `φ : NNFForm`,
    `nnfLen (canonAlphaNormNNF φ) ≤ (numBindersNNF φ + setBindersNNF φ + 6) * totalAstNodesNNF φ`
    — 100% independent of all raw variable IDs occurring in `φ` (even `v_{tower 1000}`!),
    and holds simultaneously on BOTH `φ` and `dualNNF φ`! -/
theorem canonAlphaNormNNF_closed_nnfLen_le_ast {φ : NNFForm}
    (hNum : freeVarsNNF φ = []) (hSet : freeSetVarsNNF φ = []) :
    nnfLen (canonAlphaNormNNF φ) ≤
      (numBindersNNF φ + setBindersNNF φ + 6) * totalAstNodesNNF φ := by
  have htight := canonAlphaNormNNF_closed_nnfLen_le_tight hNum hSet
  have hcoef : max (numBindersNNF φ) (setBindersNNF φ) + 4 ≤
      numBindersNNF φ + setBindersNNF φ + 6 := by omega
  exact Nat.le_trans htight (Nat.mul_le_mul_right _ hcoef)

/-- Exact numeric binder count invariance under `dualNNF`. -/
theorem numBindersNNF_dualNNF (φ : NNFForm) : numBindersNNF (dualNNF φ) = numBindersNNF φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, numBindersNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, numBindersNNF, ih]

/-- Exact set binder count invariance under `dualNNF`. -/
theorem setBindersNNF_dualNNF (φ : NNFForm) : setBindersNNF (dualNNF φ) = setBindersNNF φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, setBindersNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, setBindersNNF, ih]

/-- Exact dual-polarity companion: the same variable-ID-independent compression bound applies
    to `canonAlphaNormNNF (dualNNF φ) = dualNNF (canonAlphaNormNNF φ)`. -/
theorem canonAlphaNormNNF_closed_dual_nnfLen_le_ast {φ : NNFForm}
    (hNum : freeVarsNNF φ = []) (hSet : freeSetVarsNNF φ = []) :
    nnfLen (canonAlphaNormNNF (dualNNF φ)) ≤
      (numBindersNNF φ + setBindersNNF φ + 6) * totalAstNodesNNF φ := by
  have hNumD : freeVarsNNF (dualNNF φ) = [] := by rw [freeVarsNNF_dualNNF]; exact hNum
  have hSetD : freeSetVarsNNF (dualNNF φ) = [] := by rw [freeSetVarsNNF_dualNNF]; exact hSet
  have h := canonAlphaNormNNF_closed_nnfLen_le_ast hNumD hSetD
  rw [numBindersNNF_dualNNF, setBindersNNF_dualNNF,
      show totalAstNodesNNF (dualNNF φ) = totalAstNodesNNF φ from nnfAstSize_dualNNF φ] at h
  exact h

/-! ## Part 3: Neutralizing Arbitrary Binder-ID Inflation (`binderInflated k`) -/

/-- Parametric binder-inflation counterexample family: `∀ v_k, v_k = v_k`.
    Its raw unary `nnfLen` grows linearly as `3 * k + 8` without bound in `k`. -/
def binderInflated (k : Nat) : NNFForm :=
  .all k (.eq (.var k) (.var k))

/-- Exact raw unary length of `binderInflated k` is `3 * k + 8` (hence `≥ 3 * k`). -/
theorem binderInflated_nnfLen (k : Nat) :
    nnfLen (binderInflated k) = 3 * k + 8 := by
  simp only [binderInflated, nnfLen, termLen]
  omega

/-- `binderInflated k` is closed for EVERY `k : Nat`. -/
theorem binderInflated_closed (k : Nat) :
    freeVarsNNF (binderInflated k) = [] ∧ freeSetVarsNNF (binderInflated k) = [] := by
  simp [binderInflated, freeVarsNNF, freeSetVarsNNF, termVars]

/-- Exact canonical normal form of `binderInflated k`: collapses to `.all 1 (.eq (.var 1) (.var 1))`
    for EVERY `k : Nat`, completely erasing the sparse variable ID `k`! -/
theorem canonAlphaNormNNF_binderInflated_eq (k : Nat) :
    canonAlphaNormNNF (binderInflated k) = .all 1 (.eq (.var 1) (.var 1)) := by
  have hcl := binderInflated_closed k
  unfold canonAlphaNormNNF
  rw [maxFreeNumVarNNF_eq_zero_of_closed hcl.1, maxFreeSetVarNNF_eq_zero_of_closed hcl.2]
  simp [binderInflated, alphaNormAux, renameTerm, updateNum]

/-- **Main Binder-Inflation Neutralization Theorem (`canonAlphaNormNNF_neutralizes_binder_inflation`)**:
    For EVERY `k : Nat`:
    1. Raw unary length is unbounded: `nnfLen (binderInflated k) ≥ 3 * k` (`= 3 * k + 8`),
    2. Canonicalized unary length is CONSTANT: `nnfLen (canonAlphaNormNNF (binderInflated k)) = 11 ≤ 20`,
    3. Exact `(ℕ, 𝒫(ℕ))` semantics preserved (`holdsNNF`),
    4. Exact cut-polarity duality preserved (`dualNNF`),
    5. Shadowing-free (`noShadowingNNF [] [] = true`). -/
theorem canonAlphaNormNNF_neutralizes_binder_inflation (k : Nat) :
    nnfLen (binderInflated k) ≥ 3 * k ∧
    nnfLen (canonAlphaNormNNF (binderInflated k)) = 11 ∧
    nnfLen (canonAlphaNormNNF (binderInflated k)) ≤ 20 ∧
    (∀ env : Env, holdsNNF env (canonAlphaNormNNF (binderInflated k)) ↔
                  holdsNNF env (binderInflated k)) ∧
    canonAlphaNormNNF (dualNNF (binderInflated k)) =
      dualNNF (canonAlphaNormNNF (binderInflated k)) ∧
    noShadowingNNF [] [] (canonAlphaNormNNF (binderInflated k)) = true := by
  have hraw := binderInflated_nnfLen k
  have hcan := canonAlphaNormNNF_binderInflated_eq k
  have hlen : nnfLen (canonAlphaNormNNF (binderInflated k)) = 11 := by
    rw [hcan]; rfl
  exact ⟨by omega, hlen, by omega,
    fun env => canonAlphaNormNNF_holds_iff env (binderInflated k),
    canonAlphaNormNNF_dualNNF (binderInflated k),
    canonAlphaNormNNF_noShadowing (binderInflated k)⟩

/-- Second-order shadowed binder-inflation family:
    `∀ V_k ∀ v_k, (v_k ∈ V_k ∨ ∃ v_k, v_k ∉ V_k)`.
    Simultaneously exhibits `F-SHADOW-01` shadowing (`noShadowingNNF = false`) AND unbounded
    second-order + first-order unary length (`7 * k + 21`), yet `canonAlphaNormNNF` eliminates
    shadowing AND collapses `nnfLen` to the exact constant `30` for ALL `k : Nat`! -/
def binderInflatedSecondOrder (k : Nat) : NNFForm :=
  .allSet k (.all k (.or (.mem (.var k) k) (.ex k (.nmem (.var k) k))))

theorem binderInflatedSecondOrder_nnfLen (k : Nat) :
    nnfLen (binderInflatedSecondOrder k) = 7 * k + 21 := by
  simp only [binderInflatedSecondOrder, nnfLen, termLen]
  omega

theorem binderInflatedSecondOrder_shadowed (k : Nat) :
    noShadowingNNF [] [] (binderInflatedSecondOrder k) = false := by
  simp [binderInflatedSecondOrder, noShadowingNNF]

theorem binderInflatedSecondOrder_closed (k : Nat) :
    freeVarsNNF (binderInflatedSecondOrder k) = [] ∧
    freeSetVarsNNF (binderInflatedSecondOrder k) = [] := by
  simp [binderInflatedSecondOrder, freeVarsNNF, freeSetVarsNNF, termVars]

theorem canonAlphaNormNNF_binderInflatedSecondOrder_eq (k : Nat) :
    canonAlphaNormNNF (binderInflatedSecondOrder k) =
      .allSet 1 (.all 1 (.or (.mem (.var 1) 1) (.ex 2 (.nmem (.var 2) 1)))) := by
  have hcl := binderInflatedSecondOrder_closed k
  unfold canonAlphaNormNNF
  rw [maxFreeNumVarNNF_eq_zero_of_closed hcl.1, maxFreeSetVarNNF_eq_zero_of_closed hcl.2]
  simp [binderInflatedSecondOrder, alphaNormAux, renameTerm, updateNum]

theorem canonAlphaNormNNF_neutralizes_second_order_shadowed_inflation (k : Nat) :
    noShadowingNNF [] [] (binderInflatedSecondOrder k) = false ∧
    nnfLen (binderInflatedSecondOrder k) = 7 * k + 21 ∧
    noShadowingNNF [] [] (canonAlphaNormNNF (binderInflatedSecondOrder k)) = true ∧
    nnfLen (canonAlphaNormNNF (binderInflatedSecondOrder k)) = 30 ∧
    (∀ env : Env, holdsNNF env (canonAlphaNormNNF (binderInflatedSecondOrder k)) ↔
                  holdsNNF env (binderInflatedSecondOrder k)) ∧
    canonAlphaNormNNF (dualNNF (binderInflatedSecondOrder k)) =
      dualNNF (canonAlphaNormNNF (binderInflatedSecondOrder k)) := by
  have hcan := canonAlphaNormNNF_binderInflatedSecondOrder_eq k
  have hlen : nnfLen (canonAlphaNormNNF (binderInflatedSecondOrder k)) = 30 := by
    rw [hcan]; rfl
  exact ⟨binderInflatedSecondOrder_shadowed k,
    binderInflatedSecondOrder_nnfLen k,
    canonAlphaNormNNF_noShadowing (binderInflatedSecondOrder k),
    hlen,
    fun env => canonAlphaNormNNF_holds_iff env (binderInflatedSecondOrder k),
    canonAlphaNormNNF_dualNNF (binderInflatedSecondOrder k)⟩

/-! ## Part 4: Concrete Kernel Compression Benchmarks (`by rfl`) -/

/-- Concrete kernel-verified compression benchmarks (`by rfl`):
    - `binderInflated 1000`: `3,008 → 11` (`273.5×` reduction, `by rfl`)
    - `binderInflated 5000`: `15,008 → 11` (`1,364.4×` reduction, `by rfl`)
    - `binderInflatedSecondOrder 5000`: shadowed `35,021` → shadowing-free `30` (`1,167.4×` reduction, `by rfl`) -/
theorem concrete_compression_benchmarks_rfl :
    nnfLen (binderInflated 1000) = 3008 ∧
    nnfLen (canonAlphaNormNNF (binderInflated 1000)) = 11 ∧
    nnfLen (binderInflated 5000) = 15008 ∧
    nnfLen (canonAlphaNormNNF (binderInflated 5000)) = 11 ∧
    noShadowingNNF [] [] (binderInflatedSecondOrder 5000) = false ∧
    nnfLen (binderInflatedSecondOrder 5000) = 35021 ∧
    noShadowingNNF [] [] (canonAlphaNormNNF (binderInflatedSecondOrder 5000)) = true ∧
    nnfLen (canonAlphaNormNNF (binderInflatedSecondOrder 5000)) = 30 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Instant symbolic compression corollary at astronomical binder ID `k = 10 ^ 100`
    (`nnfLen ≥ 3 * 10^100` → exact constant `11`!). -/
theorem astronomical_binder_inflation_neutralized :
    nnfLen (binderInflated (10 ^ 100)) ≥ 3 * 10 ^ 100 ∧
    nnfLen (canonAlphaNormNNF (binderInflated (10 ^ 100))) = 11 :=
  ⟨(canonAlphaNormNNF_neutralizes_binder_inflation (10 ^ 100)).1,
   (canonAlphaNormNNF_neutralizes_binder_inflation (10 ^ 100)).2.1⟩

end ProtocolC.CanonicalBinderCompression
