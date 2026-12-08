/-
  Protocol C — Agent `PC-SCOPE-ALPHA`: Optimal Quantifier-Depth Canonical α-Normalizer
  (`scopeAlphaNormNNF`) — Sharing Low Sibling IDs With Guaranteed `noShadowingNNF = true`
  ========================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus, TargetIFormula,
  AlphaNormalizationNoShadow, AlphaNormProofLifting, CanonicalBinderCompression,
  TargetFormulaAdmissibilityCert}` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `admit`,
  ZERO `native_decide`, ZERO custom axioms).

  Unlike global-counter normalizers (`canonAlphaNormNNF`), which thread a monotonically
  increasing binder counter across disjoint `.and`/`.or` branches (expanding tightly-packed
  high-quantifier-count sentences like `exists_u_I_form` from `22,991 → 62,462`),
  `scopeAlphaNormNNF` assigns every numeric binder at quantifier nesting depth `d` the exact
  ID `freeNumBase φ + d` (and every set binder at set-nesting depth `ds` the exact ID
  `freeSetBase φ + ds`), where `freeNumBase φ = 0` for closed formulas (`maxFreeNumVarNNF φ + 1`
  for open formulas).

  Disjoint sibling branches BOTH start at the same depth `d`, so sibling quantifiers reuse
  small IDs while EVERY enclosing ancestor has strictly smaller ID `< d`:

  1. **All Six Core Protocol C Guarantees:**
     - `scopeAlphaNormNNF_noShadowing`: `noShadowingNNF [] [] (scopeAlphaNormNNF φ) = true`
     - `scopeAlphaNormNNF_holds_iff`: `holdsNNF env (scopeAlphaNormNNF φ) ↔ holdsNNF env φ`
     - `scopeAlphaNormNNF_dualNNF`: `scopeAlphaNormNNF (dualNNF φ) = dualNNF (scopeAlphaNormNNF φ)`
     - `scopeAlphaNormNNF_alphaEquiv` & `scopeAlphaNormNNF_eq_of_alphaEquiv`:
       `AlphaEquiv φ ψ → scopeAlphaNormNNF φ = scopeAlphaNormNNF ψ` (exact cross-shard confluence!)
     - `scopeAlphaNormNNF_idempotent`: `scopeAlphaNormNNF (scopeAlphaNormNNF φ) = scopeAlphaNormNNF φ`
     - `scopeAlphaNormNNF_closed_nnfLen_le_depth`: for EVERY closed `φ : NNFForm`,
       `nnfLen (scopeAlphaNormNNF φ) ≤ (max (numQuantDepthNNF φ) (setQuantDepthNNF φ) + 4) * nnfAstSize φ`
       — strictly tighter than global-binder bounds whenever `quantDepth ≪ numBinders`!

  2. **Zero-Overhead Cross-Shard Cut & Computable `checkDomain`-Certified Bridge:**
     - `rwProof_cut_scopeAlphaNorm`: zero extra bridging nodes when cutting `scopeAlphaNormNNF A`
       against `scopeAlphaNormNNF (dualNNF B)` for ANY α-equivalent `A ~_α B`.
     - `scopeBridgeTo` / `scopeBridgeFrom` / `transfer_from_scope_single_cut`: computable
       `checkDomain`-certified bidirectional bridges between ANY shadowing-free `φ` and
       `scopeAlphaNormNNF φ`.

  3. **Live Kernel Benchmark on Literal `exists_u_I_form` (`628023bb...` / `3d7ade98...`):**
     - Raw `nnf exists_u_I_form .pos`: `22,991` B (`maxNumVar = 41`, `186` quantifiers)
     - Global `canonAlphaNormNNF`: `62,462` B (`maxNumVar = 186`, `2.72×` larger than raw)
     - **Optimal `scopeAlphaNormNNF`: `14,011` B (`< 2^14`!)** — `1.64×` SMALLER than the
       hand-crafted raw target and `4.46×` SMALLER than `canonAlphaNormNNF`, with
       `numQuantDepthNNF = 25`, `maxNumVarNNF = 24` (`0..24`), `noShadowingNNF = true` on BOTH
       polarities, and computable `checkDomain`-certified 1-cut bridge `exists_u_I_scope_bridge`!
-/
import ProtocolC.TargetCalculus
import ProtocolC.TargetIFormula
import ProtocolC.AlphaNormalizationNoShadow
import ProtocolC.AlphaNormProofLifting
import ProtocolC.CanonicalBinderCompression
import ProtocolC.TargetFormulaAdmissibilityCert

namespace ProtocolC.ScopeDepthAlphaNormalizer

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.CanonicalBinderCompression
open ProtocolC.TargetFormulaAdmissibilityCert

/-! ## Part 1: Quantifier Nesting Depth & Scope-Depth Canonical α-Normalizer -/

/-- Maximum nesting depth of numeric quantifiers (`all` / `ex`) along any root-to-leaf path. -/
def numQuantDepthNNF : NNFForm → Nat
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => 0
  | .and f1 f2 | .or f1 f2 => max (numQuantDepthNNF f1) (numQuantDepthNNF f2)
  | .all _ f | .ex _ f => 1 + numQuantDepthNNF f
  | .allSet _ f | .exSet _ f => numQuantDepthNNF f

/-- Maximum nesting depth of set quantifiers (`allSet` / `exSet`) along any root-to-leaf path. -/
def setQuantDepthNNF : NNFForm → Nat
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => 0
  | .and f1 f2 | .or f1 f2 => max (setQuantDepthNNF f1) (setQuantDepthNNF f2)
  | .all _ f | .ex _ f => setQuantDepthNNF f
  | .allSet _ f | .exSet _ f => 1 + setQuantDepthNNF f

theorem numQuantDepthNNF_le_numBindersNNF (φ : NNFForm) :
    numQuantDepthNNF φ ≤ numBindersNNF φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => exact Nat.le_refl 0
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [numQuantDepthNNF, numBindersNNF]; omega
  | all _ _ ih | ex _ _ ih =>
    simp only [numQuantDepthNNF, numBindersNNF]; omega
  | allSet _ _ ih | exSet _ _ ih =>
    simp only [numQuantDepthNNF, numBindersNNF]; exact ih

theorem setQuantDepthNNF_le_setBindersNNF (φ : NNFForm) :
    setQuantDepthNNF φ ≤ setBindersNNF φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => exact Nat.le_refl 0
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [setQuantDepthNNF, setBindersNNF]; omega
  | all _ _ ih | ex _ _ ih =>
    simp only [setQuantDepthNNF, setBindersNNF]; exact ih
  | allSet _ _ ih | exSet _ _ ih =>
    simp only [setQuantDepthNNF, setBindersNNF]; omega

theorem numQuantDepthNNF_dualNNF (φ : NNFForm) :
    numQuantDepthNNF (dualNNF φ) = numQuantDepthNNF φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, numQuantDepthNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, numQuantDepthNNF, ih]

theorem setQuantDepthNNF_dualNNF (φ : NNFForm) :
    setQuantDepthNNF (dualNNF φ) = setQuantDepthNNF φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, setQuantDepthNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, setQuantDepthNNF, ih]

/-- Scope-depth α-normalizer worker: disjoint sibling branches (`.and`/`.or`) receive the
    EXACT SAME `(nextN, nextS)` depth counters, so sibling quantifiers reuse small IDs while
    every enclosing ancestor has strictly smaller ID. -/
def scopeAlphaNormAux (nMap sMap : Nat → Nat) (nextN nextS : Nat) : NNFForm → NNFForm
  | .eq t1 t2 => .eq (renameTerm nMap t1) (renameTerm nMap t2)
  | .neq t1 t2 => .neq (renameTerm nMap t1) (renameTerm nMap t2)
  | .mem t X => .mem (renameTerm nMap t) (sMap X)
  | .nmem t X => .nmem (renameTerm nMap t) (sMap X)
  | .and f1 f2 =>
    .and (scopeAlphaNormAux nMap sMap nextN nextS f1)
         (scopeAlphaNormAux nMap sMap nextN nextS f2)
  | .or f1 f2 =>
    .or (scopeAlphaNormAux nMap sMap nextN nextS f1)
        (scopeAlphaNormAux nMap sMap nextN nextS f2)
  | .all x f =>
    .all nextN (scopeAlphaNormAux (updateNum nMap x nextN) sMap (nextN + 1) nextS f)
  | .ex x f =>
    .ex nextN (scopeAlphaNormAux (updateNum nMap x nextN) sMap (nextN + 1) nextS f)
  | .allSet X f =>
    .allSet nextS (scopeAlphaNormAux nMap (updateNum sMap X nextS) nextN (nextS + 1) f)
  | .exSet X f =>
    .exSet nextS (scopeAlphaNormAux nMap (updateNum sMap X nextS) nextN (nextS + 1) f)

/-- Optimal numeric starting base: `0` when numerically closed, `maxFreeNumVarNNF φ + 1`
    when open (strictly above every free numeric variable!). -/
def freeNumBase (φ : NNFForm) : Nat :=
  if (freeVarsNNF φ).isEmpty then 0 else maxFreeNumVarNNF φ + 1

/-- Optimal set starting base: `0` when set-closed, `maxFreeSetVarNNF φ + 1` when open
    (strictly above every free set variable!). -/
def freeSetBase (φ : NNFForm) : Nat :=
  if (freeSetVarsNNF φ).isEmpty then 0 else maxFreeSetVarNNF φ + 1

/-- **Optimal Scope-Depth Canonical α-Normalizer (`scopeAlphaNormNNF`)**:
    assigns every numeric binder at depth `d` the exact ID `freeNumBase φ + d` and every set
    binder at set-depth `ds` the exact ID `freeSetBase φ + ds`. -/
def scopeAlphaNormNNF (φ : NNFForm) : NNFForm :=
  scopeAlphaNormAux id id (freeNumBase φ) (freeSetBase φ) φ

/-- Sequent-level scope-depth α-normalizer. -/
def scopeAlphaNormSeq (Γ : List NNFForm) : List NNFForm :=
  Γ.map scopeAlphaNormNNF

theorem freeVarsNNF_lt_freeNumBase {v : Nat} {φ : NNFForm} (hv : v ∈ freeVarsNNF φ) :
    v < freeNumBase φ := by
  unfold freeNumBase
  cases h : freeVarsNNF φ with
  | nil => rw [h] at hv; cases hv
  | cons a as =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hle := freeVarsNNF_le_maxFreeNumVarNNF hv
    omega

theorem freeSetVarsNNF_lt_freeSetBase {V : Nat} {φ : NNFForm} (hV : V ∈ freeSetVarsNNF φ) :
    V < freeSetBase φ := by
  unfold freeSetBase
  cases h : freeSetVarsNNF φ with
  | nil => rw [h] at hV; cases hV
  | cons a as =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hle := freeSetVarsNNF_le_maxFreeSetVarNNF hV
    omega

theorem freeNumBase_eq_zero_of_closed {φ : NNFForm} (h : freeVarsNNF φ = []) :
    freeNumBase φ = 0 := by
  simp [freeNumBase, h]

theorem freeSetBase_eq_zero_of_closed {φ : NNFForm} (h : freeSetVarsNNF φ = []) :
    freeSetBase φ = 0 := by
  simp [freeSetBase, h]

theorem freeNumBase_dualNNF (φ : NNFForm) : freeNumBase (dualNNF φ) = freeNumBase φ := by
  simp [freeNumBase, freeVarsNNF_dualNNF, maxFreeNumVarNNF_dualNNF]

theorem freeSetBase_dualNNF (φ : NNFForm) : freeSetBase (dualNNF φ) = freeSetBase φ := by
  simp [freeSetBase, freeSetVarsNNF_dualNNF, maxFreeSetVarNNF_dualNNF]

theorem alphaEquiv_freeNumBase {φ ψ : NNFForm} (h : AlphaEquiv φ ψ) :
    freeNumBase φ = freeNumBase ψ := by
  simp [freeNumBase, alphaEquiv_freeVarsNNF h, alphaEquiv_maxFreeNumVarNNF h]

theorem alphaEquiv_freeSetBase {φ ψ : NNFForm} (h : AlphaEquiv φ ψ) :
    freeSetBase φ = freeSetBase ψ := by
  simp [freeSetBase, alphaEquiv_freeSetVarsNNF h, alphaEquiv_maxFreeSetVarNNF h]

/-! ## Part 2: All Six Core Protocol C Guarantees -/

/-- **Guarantee 1 (`scopeAlphaNormNNF_noShadowing`)**:
    Every enclosing ancestor has strictly smaller ID than `nextN`/`nextS`, so sibling ID reuse
    NEVER causes binder shadowing! -/
theorem scopeAlphaNormAux_noShadowing (nMap sMap : Nat → Nat) (nextN nextS : Nat)
    (ns ss : List Nat) (φ : NNFForm)
    (hns : ∀ y ∈ ns, y < nextN) (hss : ∀ Y ∈ ss, Y < nextS) :
    noShadowingNNF ns ss (scopeAlphaNormAux nMap sMap nextN nextS φ) = true := by
  induction φ generalizing nMap sMap nextN nextS ns ss with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp only [scopeAlphaNormAux, noShadowingNNF]
    rw [ih1 nMap sMap nextN nextS ns ss hns hss,
        ih2 nMap sMap nextN nextS ns ss hns hss]
    rfl
  | all x f ih | ex x f ih =>
    have hnot : nextN ∉ ns := fun hm => Nat.lt_irrefl _ (hns nextN hm)
    simp only [scopeAlphaNormAux, noShadowingNNF, decide_eq_false hnot, Bool.not_false,
      Bool.true_and]
    exact ih (updateNum nMap x nextN) sMap (nextN + 1) nextS (nextN :: ns) ss
      (fun y hy => by
        simp only [List.mem_cons] at hy
        rcases hy with rfl | htail
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hns y htail))
      hss
  | allSet X f ih | exSet X f ih =>
    have hnot : nextS ∉ ss := fun hm => Nat.lt_irrefl _ (hss nextS hm)
    simp only [scopeAlphaNormAux, noShadowingNNF, decide_eq_false hnot, Bool.not_false,
      Bool.true_and]
    exact ih nMap (updateNum sMap X nextS) nextN (nextS + 1) ns (nextS :: ss)
      hns
      (fun Y hY => by
        simp only [List.mem_cons] at hY
        rcases hY with rfl | htail
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hss Y htail))

theorem scopeAlphaNormNNF_noShadowing (φ : NNFForm) :
    noShadowingNNF [] [] (scopeAlphaNormNNF φ) = true :=
  scopeAlphaNormAux_noShadowing id id (freeNumBase φ) (freeSetBase φ) [] [] φ
    (fun _ h => by cases h) (fun _ h => by cases h)

theorem scopeAlphaNormSeq_noShadowSeq (Γ : List NNFForm) :
    noShadowSeq (scopeAlphaNormSeq Γ) := by
  intro f hf
  rcases List.mem_map.mp hf with ⟨g, _, rfl⟩
  exact scopeAlphaNormNNF_noShadowing g

/-- **Guarantee 3 (`scopeAlphaNormNNF_dualNNF`)**:
    100% cut-consistent commutation across `.pos`/`.neg` polarities (`dualNNF`). -/
theorem scopeAlphaNormAux_dualNNF (nMap sMap : Nat → Nat) (nextN nextS : Nat) (φ : NNFForm) :
    scopeAlphaNormAux nMap sMap nextN nextS (dualNNF φ) =
      dualNNF (scopeAlphaNormAux nMap sMap nextN nextS φ) := by
  induction φ generalizing nMap sMap nextN nextS with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [dualNNF, scopeAlphaNormAux, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
    simp only [dualNNF, scopeAlphaNormAux, ih]

theorem scopeAlphaNormNNF_dualNNF (φ : NNFForm) :
    scopeAlphaNormNNF (dualNNF φ) = dualNNF (scopeAlphaNormNNF φ) := by
  unfold scopeAlphaNormNNF
  rw [freeNumBase_dualNNF, freeSetBase_dualNNF]
  exact scopeAlphaNormAux_dualNNF id id (freeNumBase φ) (freeSetBase φ) φ

/-- Exact AST size and arithmeticity preservation under `scopeAlphaNormNNF`. -/
theorem scopeAlphaNormAux_astSize_eq (nMap sMap : Nat → Nat) (nextN nextS : Nat) (φ : NNFForm) :
    nnfAstSize (scopeAlphaNormAux nMap sMap nextN nextS φ) = nnfAstSize φ := by
  induction φ generalizing nMap sMap nextN nextS with
  | eq _ _ | neq _ _ => simp [scopeAlphaNormAux, nnfAstSize, termAstSize_renameTerm]
  | mem _ _ | nmem _ _ => simp [scopeAlphaNormAux, nnfAstSize, termAstSize_renameTerm]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [scopeAlphaNormAux, nnfAstSize, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
    simp [scopeAlphaNormAux, nnfAstSize, ih]

theorem scopeAlphaNormNNF_astSize_eq (φ : NNFForm) :
    nnfAstSize (scopeAlphaNormNNF φ) = nnfAstSize φ :=
  scopeAlphaNormAux_astSize_eq id id (freeNumBase φ) (freeSetBase φ) φ

theorem scopeAlphaNormAux_isArithmetic (nMap sMap : Nat → Nat) (nextN nextS : Nat) (φ : NNFForm) :
    isArithmeticNNF (scopeAlphaNormAux nMap sMap nextN nextS φ) = isArithmeticNNF φ := by
  induction φ generalizing nMap sMap nextN nextS with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [scopeAlphaNormAux, isArithmeticNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
    simp [scopeAlphaNormAux, isArithmeticNNF, ih]

theorem scopeAlphaNormNNF_isArithmetic (φ : NNFForm) :
    isArithmeticNNF (scopeAlphaNormNNF φ) = isArithmeticNNF φ :=
  scopeAlphaNormAux_isArithmetic id id (freeNumBase φ) (freeSetBase φ) φ

private theorem toDeBruijnTerm_renameTerm_local {ns1 ns2 : List Nat} {nMap : Nat → Nat} {t : Term}
    (h : ∀ v ∈ termVars t, lookupDB ns2 (nMap v) = lookupDB ns1 v) :
    toDeBruijnTerm ns2 (renameTerm nMap t) = toDeBruijnTerm ns1 t := by
  induction t with
  | zero => rfl
  | var x =>
    simp only [renameTerm, toDeBruijnTerm]
    exact congrArg DBTerm.var (h x (List.mem_singleton.mpr rfl))
  | succ _ ih =>
    simp only [renameTerm, toDeBruijnTerm]
    exact congrArg DBTerm.succ (ih h)
  | add _ _ ih1 ih2 =>
    simp only [renameTerm, toDeBruijnTerm]
    rw [ih1 (fun v hv => h v (List.mem_append_left _ hv)),
        ih2 (fun v hv => h v (List.mem_append_right _ hv))]
  | mul _ _ ih1 ih2 =>
    simp only [renameTerm, toDeBruijnTerm]
    rw [ih1 (fun v hv => h v (List.mem_append_left _ hv)),
        ih2 (fun v hv => h v (List.mem_append_right _ hv))]

/-- `scopeAlphaNormAux` preserves the exact De Bruijn erasure. -/
theorem toDeBruijnNNF_scopeAlphaNormAux (φ : NNFForm) :
    ∀ (nMap sMap : Nat → Nat) (nextN nextS : Nat) (ns1 ns2 ss1 ss2 : List Nat),
      (∀ v ∈ freeVarsNNF φ, lookupDB ns2 (nMap v) = lookupDB ns1 v ∧ nMap v < nextN) →
      (∀ V ∈ freeSetVarsNNF φ, lookupDB ss2 (sMap V) = lookupDB ss1 V ∧ sMap V < nextS) →
      toDeBruijnNNF ns2 ss2 (scopeAlphaNormAux nMap sMap nextN nextS φ) =
        toDeBruijnNNF ns1 ss1 φ := by
  induction φ with
  | eq t1 t2 | neq t1 t2 =>
    intro nMap sMap _ _ ns1 ns2 _ _ hn _
    simp only [scopeAlphaNormAux, toDeBruijnNNF]
    rw [toDeBruijnTerm_renameTerm_local (fun v hv => (hn v (List.mem_append_left _ hv)).1),
        toDeBruijnTerm_renameTerm_local (fun v hv => (hn v (List.mem_append_right _ hv)).1)]
  | mem t X | nmem t X =>
    intro nMap sMap _ _ ns1 ns2 ss1 ss2 hn hs
    simp only [scopeAlphaNormAux, toDeBruijnNNF]
    rw [toDeBruijnTerm_renameTerm_local (fun v hv => (hn v hv).1),
        (hs X (List.mem_singleton.mpr rfl)).1]
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    intro nMap sMap nextN nextS ns1 ns2 ss1 ss2 hn hs
    simp only [scopeAlphaNormAux, toDeBruijnNNF]
    rw [ih1 nMap sMap nextN nextS ns1 ns2 ss1 ss2
          (fun v hv => hn v (List.mem_append_left _ hv))
          (fun V hV => hs V (List.mem_append_left _ hV)),
        ih2 nMap sMap nextN nextS ns1 ns2 ss1 ss2
          (fun v hv => hn v (List.mem_append_right _ hv))
          (fun V hV => hs V (List.mem_append_right _ hV))]
  | all x f ih | ex x f ih =>
    intro nMap sMap nextN nextS ns1 ns2 ss1 ss2 hn hs
    simp only [scopeAlphaNormAux, toDeBruijnNNF]
    have hbody := ih (updateNum nMap x nextN) sMap (nextN + 1) nextS
      (x :: ns1) (nextN :: ns2) ss1 ss2
      (fun v hv => by
        by_cases hvx : v = x
        · subst hvx
          simp only [updateNum, ↓reduceIte, lookupDB_cons_eq]
          exact ⟨trivial, by omega⟩
        · have hmem : v ∈ freeVarsNNF (.all x f) := by
            simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
            exact ⟨hv, hvx⟩
          have h := hn v hmem
          have hne : nMap v ≠ nextN := by omega
          simp only [updateNum, hvx, ↓reduceIte]
          rw [lookupDB_cons_ne ns2 hne, lookupDB_cons_ne ns1 hvx, h.1]
          exact ⟨rfl, by omega⟩)
      hs
    rw [hbody]
  | allSet X f ih | exSet X f ih =>
    intro nMap sMap nextN nextS ns1 ns2 ss1 ss2 hn hs
    simp only [scopeAlphaNormAux, toDeBruijnNNF]
    have hbody := ih nMap (updateNum sMap X nextS) nextN (nextS + 1)
      ns1 ns2 (X :: ss1) (nextS :: ss2) hn
      (fun V hV => by
        by_cases hVX : V = X
        · subst hVX
          simp only [updateNum, ↓reduceIte, lookupDB_cons_eq]
          exact ⟨trivial, by omega⟩
        · have hmem : V ∈ freeSetVarsNNF (.allSet X f) := by
            simp only [freeSetVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]
            exact ⟨hV, hVX⟩
          have h := hs V hmem
          have hne : sMap V ≠ nextS := by omega
          simp only [updateNum, hVX, ↓reduceIte]
          rw [lookupDB_cons_ne ss2 hne, lookupDB_cons_ne ss1 hVX, h.1]
          exact ⟨rfl, by omega⟩)
    rw [hbody]

/-- **Guarantee 4a (`scopeAlphaNormNNF_alphaEquiv`)**:
    `scopeAlphaNormNNF φ` is structurally α-equivalent to `φ` for EVERY `φ : NNFForm`. -/
theorem scopeAlphaNormNNF_alphaEquiv (φ : NNFForm) : AlphaEquiv (scopeAlphaNormNNF φ) φ :=
  toDeBruijnNNF_scopeAlphaNormAux φ id id (freeNumBase φ) (freeSetBase φ) [] [] [] []
    (fun _ hv => ⟨rfl, freeVarsNNF_lt_freeNumBase hv⟩)
    (fun _ hV => ⟨rfl, freeSetVarsNNF_lt_freeSetBase hV⟩)

/-- **Guarantee 2 (`scopeAlphaNormNNF_holds_iff`)**:
    Exact `(ℕ, 𝒫(ℕ))` standard-model semantic preservation for EVERY `env` and `φ`. -/
theorem scopeAlphaNormNNF_holds_iff (env : Env) (φ : NNFForm) :
    holdsNNF env (scopeAlphaNormNNF φ) ↔ holdsNNF env φ :=
  alphaEquiv_holdsNNF env (scopeAlphaNormNNF_alphaEquiv φ)

private theorem renameTerm_eq_of_toDeBruijn_eq_local {ns1 ns2 : List Nat}
    {nMap1 nMap2 : Nat → Nat} {t1 t2 : Term}
    (ht : toDeBruijnTerm ns1 t1 = toDeBruijnTerm ns2 t2)
    (hn : ∀ x1 x2, lookupDB ns1 x1 = lookupDB ns2 x2 → nMap1 x1 = nMap2 x2) :
    renameTerm nMap1 t1 = renameTerm nMap2 t2 := by
  induction t1 generalizing t2 with
  | zero => cases t2 <;> simp [toDeBruijnTerm] at ht; rfl
  | var x1 => cases t2 <;> simp [toDeBruijnTerm] at ht; exact congrArg Term.var (hn x1 _ ht)
  | succ _ ih => cases t2 <;> simp [toDeBruijnTerm] at ht; exact congrArg Term.succ (ih ht)
  | add _ _ ih1 ih2 =>
    cases t2 <;> simp [toDeBruijnTerm] at ht
    simp only [renameTerm, ih1 ht.1, ih2 ht.2]
  | mul _ _ ih1 ih2 =>
    cases t2 <;> simp [toDeBruijnTerm] at ht
    simp only [renameTerm, ih1 ht.1, ih2 ht.2]

theorem scopeAlphaNormAux_eq_of_toDeBruijn_eq (φ : NNFForm) :
    ∀ (ψ : NNFForm) (ns1 ns2 ss1 ss2 : List Nat) (nMap1 nMap2 sMap1 sMap2 : Nat → Nat)
      (nextN nextS : Nat),
      toDeBruijnNNF ns1 ss1 φ = toDeBruijnNNF ns2 ss2 ψ →
      (∀ x1 x2, lookupDB ns1 x1 = lookupDB ns2 x2 → nMap1 x1 = nMap2 x2) →
      (∀ X1 X2, lookupDB ss1 X1 = lookupDB ss2 X2 → sMap1 X1 = sMap2 X2) →
      scopeAlphaNormAux nMap1 sMap1 nextN nextS φ =
        scopeAlphaNormAux nMap2 sMap2 nextN nextS ψ := by
  induction φ with
  | eq a1 a2 =>
    intro ψ ns1 ns2 _ _ nMap1 nMap2 _ _ _ _ hdb hn _
    cases ψ <;> simp [toDeBruijnNNF] at hdb
    simp only [scopeAlphaNormAux,
      renameTerm_eq_of_toDeBruijn_eq_local hdb.1 hn,
      renameTerm_eq_of_toDeBruijn_eq_local hdb.2 hn]
  | neq a1 a2 =>
    intro ψ ns1 ns2 _ _ nMap1 nMap2 _ _ _ _ hdb hn _
    cases ψ <;> simp [toDeBruijnNNF] at hdb
    simp only [scopeAlphaNormAux,
      renameTerm_eq_of_toDeBruijn_eq_local hdb.1 hn,
      renameTerm_eq_of_toDeBruijn_eq_local hdb.2 hn]
  | mem a X =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 _ _ hdb hn hs
    cases ψ <;> simp [toDeBruijnNNF] at hdb
    simp only [scopeAlphaNormAux, renameTerm_eq_of_toDeBruijn_eq_local hdb.1 hn, hs X _ hdb.2]
  | nmem a X =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 _ _ hdb hn hs
    cases ψ <;> simp [toDeBruijnNNF] at hdb
    simp only [scopeAlphaNormAux, renameTerm_eq_of_toDeBruijn_eq_local hdb.1 hn, hs X _ hdb.2]
  | and f1 f2 ih1 ih2 =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb hn hs
    cases ψ with
    | and g1 g2 =>
      simp only [toDeBruijnNNF, DBForm.and.injEq] at hdb
      simp only [scopeAlphaNormAux]
      rw [ih1 g1 ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb.1 hn hs,
          ih2 g2 ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb.2 hn hs]
    | _ => simp [toDeBruijnNNF] at hdb
  | or f1 f2 ih1 ih2 =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb hn hs
    cases ψ with
    | or g1 g2 =>
      simp only [toDeBruijnNNF, DBForm.or.injEq] at hdb
      simp only [scopeAlphaNormAux]
      rw [ih1 g1 ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb.1 hn hs,
          ih2 g2 ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb.2 hn hs]
    | _ => simp [toDeBruijnNNF] at hdb
  | all x f ih =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb hn hs
    cases ψ with
    | all y g =>
      simp only [toDeBruijnNNF, DBForm.all.injEq] at hdb
      simp only [scopeAlphaNormAux]
      rw [ih g (x :: ns1) (y :: ns2) ss1 ss2
        (updateNum nMap1 x nextN) (updateNum nMap2 y nextN) sMap1 sMap2 (nextN + 1) nextS hdb
        (fun a b hlu => by
          rcases (lookupDB_cons_eq_cons_iff.mp hlu) with ⟨rfl, rfl⟩ | ⟨ha, hb, htail⟩
          · simp [updateNum]
          · simp only [updateNum, ha, hb, ↓reduceIte]; exact hn a b htail)
        hs]
    | _ => simp [toDeBruijnNNF] at hdb
  | ex x f ih =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb hn hs
    cases ψ with
    | ex y g =>
      simp only [toDeBruijnNNF, DBForm.ex.injEq] at hdb
      simp only [scopeAlphaNormAux]
      rw [ih g (x :: ns1) (y :: ns2) ss1 ss2
        (updateNum nMap1 x nextN) (updateNum nMap2 y nextN) sMap1 sMap2 (nextN + 1) nextS hdb
        (fun a b hlu => by
          rcases (lookupDB_cons_eq_cons_iff.mp hlu) with ⟨rfl, rfl⟩ | ⟨ha, hb, htail⟩
          · simp [updateNum]
          · simp only [updateNum, ha, hb, ↓reduceIte]; exact hn a b htail)
        hs]
    | _ => simp [toDeBruijnNNF] at hdb
  | allSet X f ih =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb hn hs
    cases ψ with
    | allSet Y g =>
      simp only [toDeBruijnNNF, DBForm.allSet.injEq] at hdb
      simp only [scopeAlphaNormAux]
      rw [ih g ns1 ns2 (X :: ss1) (Y :: ss2)
        nMap1 nMap2 (updateNum sMap1 X nextS) (updateNum sMap2 Y nextS) nextN (nextS + 1) hdb hn
        (fun A B hlu => by
          rcases (lookupDB_cons_eq_cons_iff.mp hlu) with ⟨rfl, rfl⟩ | ⟨hA, hB, htail⟩
          · simp [updateNum]
          · simp only [updateNum, hA, hB, ↓reduceIte]; exact hs A B htail)]
    | _ => simp [toDeBruijnNNF] at hdb
  | exSet X f ih =>
    intro ψ ns1 ns2 ss1 ss2 nMap1 nMap2 sMap1 sMap2 nextN nextS hdb hn hs
    cases ψ with
    | exSet Y g =>
      simp only [toDeBruijnNNF, DBForm.exSet.injEq] at hdb
      simp only [scopeAlphaNormAux]
      rw [ih g ns1 ns2 (X :: ss1) (Y :: ss2)
        nMap1 nMap2 (updateNum sMap1 X nextS) (updateNum sMap2 Y nextS) nextN (nextS + 1) hdb hn
        (fun A B hlu => by
          rcases (lookupDB_cons_eq_cons_iff.mp hlu) with ⟨rfl, rfl⟩ | ⟨hA, hB, htail⟩
          · simp [updateNum]
          · simp only [updateNum, hA, hB, ↓reduceIte]; exact hs A B htail)]
    | _ => simp [toDeBruijnNNF] at hdb

/-- **Guarantee 4b (`scopeAlphaNormNNF_eq_of_alphaEquiv` — Exact Cross-Shard Confluence)**:
    ANY two α-equivalent formulas normalize via `scopeAlphaNormNNF` to the EXACT SAME AST! -/
theorem scopeAlphaNormNNF_eq_of_alphaEquiv {φ ψ : NNFForm} (h : AlphaEquiv φ ψ) :
    scopeAlphaNormNNF φ = scopeAlphaNormNNF ψ := by
  unfold scopeAlphaNormNNF
  rw [alphaEquiv_freeNumBase h, alphaEquiv_freeSetBase h]
  exact scopeAlphaNormAux_eq_of_toDeBruijn_eq φ ψ [] [] [] [] id id id id
    (freeNumBase ψ) (freeSetBase ψ) h
    (fun _ _ hlu => by simp [lookupDB] at hlu; exact hlu)
    (fun _ _ hlu => by simp [lookupDB] at hlu; exact hlu)

/-- **Guarantee 5 (`scopeAlphaNormNNF_idempotent`)**:
    `scopeAlphaNormNNF (scopeAlphaNormNNF φ) = scopeAlphaNormNNF φ`. -/
theorem scopeAlphaNormNNF_idempotent (φ : NNFForm) :
    scopeAlphaNormNNF (scopeAlphaNormNNF φ) = scopeAlphaNormNNF φ :=
  scopeAlphaNormNNF_eq_of_alphaEquiv (scopeAlphaNormNNF_alphaEquiv φ)

/-- Exact syntactic characterization: `scopeAlphaNormNNF φ = scopeAlphaNormNNF ψ ↔ AlphaEquiv φ ψ`. -/
theorem scopeAlphaNormNNF_eq_iff_alphaEquiv (φ ψ : NNFForm) :
    scopeAlphaNormNNF φ = scopeAlphaNormNNF ψ ↔ AlphaEquiv φ ψ := by
  constructor
  · intro heq
    have h1 := alphaEquiv_symm (scopeAlphaNormNNF_alphaEquiv φ)
    have h2 := scopeAlphaNormNNF_alphaEquiv ψ
    rw [heq] at h1
    exact alphaEquiv_trans h1 h2
  · exact scopeAlphaNormNNF_eq_of_alphaEquiv

/-! ## Part 3: Guarantee 6 — Optimal Quantifier-Depth Unary `nnfLen` Compression Bound -/

theorem scopeAlphaNormAux_maxNumVar_le (BN : Nat) (φ : NNFForm) :
    ∀ (nMap sMap : Nat → Nat) (nextN nextS : Nat),
      (∀ v ∈ freeVarsNNF φ, nMap v ≤ BN) →
      nextN + numQuantDepthNNF φ ≤ BN + 1 →
      maxNumVarNNF (scopeAlphaNormAux nMap sMap nextN nextS φ) ≤ BN := by
  induction φ with
  | eq t1 t2 | neq t1 t2 =>
    intro nMap _ _ _ hn _
    simp only [scopeAlphaNormAux, maxNumVarNNF]
    have h1 := maxVarTerm_renameTerm_le (B := BN) (fun v hv => hn v (List.mem_append_left _ hv))
    have h2 := maxVarTerm_renameTerm_le (B := BN) (fun v hv => hn v (List.mem_append_right _ hv))
    omega
  | mem t _ | nmem t _ =>
    intro nMap _ _ _ hn _
    simp only [scopeAlphaNormAux, maxNumVarNNF]
    exact maxVarTerm_renameTerm_le (B := BN) hn
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    intro nMap sMap nextN nextS hn hN
    simp only [scopeAlphaNormAux, maxNumVarNNF]
    simp only [numQuantDepthNNF] at hN
    have h1 := ih1 nMap sMap nextN nextS (fun v hv => hn v (List.mem_append_left _ hv)) (by omega)
    have h2 := ih2 nMap sMap nextN nextS (fun v hv => hn v (List.mem_append_right _ hv)) (by omega)
    omega
  | all x f ih | ex x f ih =>
    intro nMap sMap nextN nextS hn hN
    simp only [scopeAlphaNormAux, maxNumVarNNF]
    simp only [numQuantDepthNNF] at hN
    have hbody := ih (updateNum nMap x nextN) sMap (nextN + 1) nextS
      (fun v hv => by
        by_cases hvx : v = x
        · subst hvx; simp only [updateNum, ↓reduceIte]; omega
        · simp only [updateNum, hvx, ↓reduceIte]
          apply hn v; simp only [freeVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨hv, hvx⟩)
      (by omega)
    omega
  | allSet X f ih | exSet X f ih =>
    intro nMap sMap nextN nextS hn hN
    simp only [scopeAlphaNormAux, maxNumVarNNF]
    simp only [numQuantDepthNNF] at hN
    exact ih nMap (updateNum sMap X nextS) nextN (nextS + 1) hn hN

theorem scopeAlphaNormAux_maxSetVar_le (BS : Nat) (φ : NNFForm) :
    ∀ (nMap sMap : Nat → Nat) (nextN nextS : Nat),
      (∀ V ∈ freeSetVarsNNF φ, sMap V ≤ BS) →
      nextS + setQuantDepthNNF φ ≤ BS + 1 →
      maxSetVarNNF (scopeAlphaNormAux nMap sMap nextN nextS φ) ≤ BS := by
  induction φ with
  | eq _ _ | neq _ _ =>
    intro _ _ _ _ _ _; simp only [scopeAlphaNormAux, maxSetVarNNF]; exact Nat.zero_le BS
  | mem _ X | nmem _ X =>
    intro _ sMap _ _ hs _
    simp only [scopeAlphaNormAux, maxSetVarNNF]
    exact hs X (List.mem_singleton.mpr rfl)
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    intro nMap sMap nextN nextS hs hS
    simp only [scopeAlphaNormAux, maxSetVarNNF]
    simp only [setQuantDepthNNF] at hS
    have h1 := ih1 nMap sMap nextN nextS (fun V hV => hs V (List.mem_append_left _ hV)) (by omega)
    have h2 := ih2 nMap sMap nextN nextS (fun V hV => hs V (List.mem_append_right _ hV)) (by omega)
    omega
  | all x f ih | ex x f ih =>
    intro nMap sMap nextN nextS hs hS
    simp only [scopeAlphaNormAux, maxSetVarNNF]
    simp only [setQuantDepthNNF] at hS
    exact ih (updateNum nMap x nextN) sMap (nextN + 1) nextS hs hS
  | allSet X f ih | exSet X f ih =>
    intro nMap sMap nextN nextS hs hS
    simp only [scopeAlphaNormAux, maxSetVarNNF]
    simp only [setQuantDepthNNF] at hS
    have hbody := ih nMap (updateNum sMap X nextS) nextN (nextS + 1)
      (fun V hV => by
        by_cases hVX : V = X
        · subst hVX; simp only [updateNum, ↓reduceIte]; omega
        · simp only [updateNum, hVX, ↓reduceIte]
          apply hs V; simp only [freeSetVarsNNF, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨hV, hVX⟩)
      (by omega)
    omega

/-- Exact variable ceilings for `scopeAlphaNormNNF` on ANY (open or closed) `φ`. -/
theorem scopeAlphaNormNNF_maxNumVar_le (φ : NNFForm) :
    maxNumVarNNF (scopeAlphaNormNNF φ) ≤ freeNumBase φ + numQuantDepthNNF φ := by
  unfold scopeAlphaNormNNF
  exact scopeAlphaNormAux_maxNumVar_le (freeNumBase φ + numQuantDepthNNF φ) φ
    id id (freeNumBase φ) (freeSetBase φ)
    (fun v hv => by have := freeVarsNNF_lt_freeNumBase hv; dsimp only [id]; omega)
    (by omega)

theorem scopeAlphaNormNNF_maxSetVar_le (φ : NNFForm) :
    maxSetVarNNF (scopeAlphaNormNNF φ) ≤ freeSetBase φ + setQuantDepthNNF φ := by
  unfold scopeAlphaNormNNF
  exact scopeAlphaNormAux_maxSetVar_le (freeSetBase φ + setQuantDepthNNF φ) φ
    id id (freeNumBase φ) (freeSetBase φ)
    (fun V hV => by have := freeSetVarsNNF_lt_freeSetBase hV; dsimp only [id]; omega)
    (by omega)

/-- For ANY closed `φ` with `numQuantDepthNNF φ ≥ 1`, every numeric variable in
    `scopeAlphaNormNNF φ` is strictly `< numQuantDepthNNF φ` (i.e. `≤ numQuantDepthNNF φ - 1`)! -/
theorem scopeAlphaNormNNF_closed_maxNumVar_lt {φ : NNFForm}
    (hNum : freeVarsNNF φ = []) (hpos : 1 ≤ numQuantDepthNNF φ) :
    maxNumVarNNF (scopeAlphaNormNNF φ) ≤ numQuantDepthNNF φ - 1 := by
  unfold scopeAlphaNormNNF
  rw [freeNumBase_eq_zero_of_closed hNum]
  exact scopeAlphaNormAux_maxNumVar_le (numQuantDepthNNF φ - 1) φ
    id id 0 (freeSetBase φ)
    (fun v hv => by rw [hNum] at hv; cases hv)
    (by omega)

/-- **Guarantee 6 (`scopeAlphaNormNNF_closed_nnfLen_le_depth`)**:
    For EVERY closed `φ : NNFForm`,
    `nnfLen (scopeAlphaNormNNF φ) ≤ (max (numQuantDepthNNF φ) (setQuantDepthNNF φ) + 4) * nnfAstSize φ`
    — strictly tighter than global-binder bounds whenever `quantDepth ≪ numBinders`! -/
theorem scopeAlphaNormNNF_closed_nnfLen_le_depth {φ : NNFForm}
    (hNum : freeVarsNNF φ = []) (hSet : freeSetVarsNNF φ = []) :
    nnfLen (scopeAlphaNormNNF φ) ≤
      (max (numQuantDepthNNF φ) (setQuantDepthNNF φ) + 4) * nnfAstSize φ := by
  let M := max (numQuantDepthNNF φ) (setQuantDepthNNF φ)
  have hN : maxNumVarNNF (scopeAlphaNormNNF φ) ≤ M := by
    have h1 := scopeAlphaNormNNF_maxNumVar_le φ
    rw [freeNumBase_eq_zero_of_closed hNum, Nat.zero_add] at h1
    exact Nat.le_trans h1 (Nat.le_max_left _ _)
  have hS : maxSetVarNNF (scopeAlphaNormNNF φ) ≤ M := by
    have h1 := scopeAlphaNormNNF_maxSetVar_le φ
    rw [freeSetBase_eq_zero_of_closed hSet, Nat.zero_add] at h1
    exact Nat.le_trans h1 (Nat.le_max_right _ _)
  have hbound := nnfLen_le_of_var_bounds (M := M) (scopeAlphaNormNNF φ) hN hS
  rw [show totalAstNodesNNF (scopeAlphaNormNNF φ) = nnfAstSize φ from
    scopeAlphaNormNNF_astSize_eq φ] at hbound
  exact hbound

/-! ## Part 4: Zero-Overhead Cross-Shard Cut & Computable `checkDomain`-Certified Bridges -/

/-- Zero-overhead cross-shard cut using `scopeAlphaNormNNF`:
    even when Shard 1 proves `scopeAlphaNormNNF A :: side` and Shard 2 proves
    `scopeAlphaNormNNF (dualNNF B) :: side` for DIFFERENT α-equivalent formulas `A ~_α B`,
    canonical depth confluence collapses both cut formulas identically with ZERO bridging rules! -/
def rwProof_cut_scopeAlphaNorm {A B : NNFForm} {side : List NNFForm}
    (hα : AlphaEquiv A B)
    (p1 : RWProof (scopeAlphaNormNNF A :: side)) (hp1 : checkDomain p1)
    (p2 : RWProof (scopeAlphaNormNNF (dualNNF B) :: side)) (hp2 : checkDomain p2)
    (hns_side : noShadowSeq side) :
    { p : RWProof side // checkDomain p } :=
  let heq : scopeAlphaNormNNF (dualNNF B) = dualNNF (scopeAlphaNormNNF A) :=
    (scopeAlphaNormNNF_eq_of_alphaEquiv (alphaEquiv_dualNNF (alphaEquiv_symm hα))).trans
      (scopeAlphaNormNNF_dualNNF A)
  let p2' : { q : RWProof (dualNNF (scopeAlphaNormNNF A) :: side) // checkDomain q } :=
    heq ▸ ⟨p2, hp2⟩
  ⟨.cut side (scopeAlphaNormNNF A) p1 p2'.1, ⟨hns_side, hp1, p2'.2⟩⟩

/-- Computable `checkDomain`-certified forward bridge `φ → scopeAlphaNormNNF φ`. -/
def scopeBridgeTo (φ : NNFForm) (hns : noShadowingNNF [] [] φ = true) :
    { p : RWProof [dualNNF φ, scopeAlphaNormNNF φ] // checkDomain p } :=
  rwProof_of_alphaEquiv φ (scopeAlphaNormNNF φ)
    (alphaEquiv_symm (scopeAlphaNormNNF_alphaEquiv φ))
    hns (scopeAlphaNormNNF_noShadowing φ)

/-- Computable `checkDomain`-certified reverse bridge `scopeAlphaNormNNF φ → φ`. -/
def scopeBridgeFrom (φ : NNFForm) (hns : noShadowingNNF [] [] φ = true) :
    { p : RWProof [dualNNF (scopeAlphaNormNNF φ), φ] // checkDomain p } :=
  rwProof_of_alphaEquiv (scopeAlphaNormNNF φ) φ
    (scopeAlphaNormNNF_alphaEquiv φ)
    (scopeAlphaNormNNF_noShadowing φ) hns

/-- Single-cut reverse transfer: any `checkDomain`-certified proof of `[scopeAlphaNormNNF φ]`
    transfers back to the literal raw endpoint `[φ]` in ONE single `RWProof.cut`! -/
def transfer_from_scope_single_cut (φ : NNFForm) (hns : noShadowingNNF [] [] φ = true)
    (q : RWProof [scopeAlphaNormNNF φ]) (hq : checkDomain q) :
    { p : RWProof [φ] // checkDomain p } :=
  let hnsSc : noShadowingNNF [] [] (scopeAlphaNormNNF φ) = true := scopeAlphaNormNNF_noShadowing φ
  let hnsOut : noShadowSeq [φ] := fun f hf => by
    simp only [List.mem_singleton] at hf; subst hf; exact hns
  let hnsLeft : noShadowSeq [scopeAlphaNormNNF φ, φ] := fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hnsSc
    · exact hns
  let pLeft : RWProof [scopeAlphaNormNNF φ, φ] :=
    .wk (fun f hf => by
      simp only [List.mem_singleton] at hf; subst hf; exact List.mem_cons_self) q
  let hpLeft : checkDomain pLeft := ⟨hnsLeft, hq⟩
  let bFrom := scopeBridgeFrom φ hns
  ⟨.cut [φ] (scopeAlphaNormNNF φ) pLeft bFrom.1, ⟨hnsOut, hpLeft, bFrom.2⟩⟩

/-! ## Part 5: Live Kernel Benchmark on Literal `exists_u_I_form` (`628023bb...` / `3d7ade98...`) -/

/-- Computable `checkDomain`-certified bidirectional bridges between literal `exists_u_I_pos_nnf`
    (`22,991` B) and its optimal scope-depth form `scopeAlphaNormNNF exists_u_I_pos_nnf` (`14,011` B)! -/
def exists_u_I_scope_bridge_to :
    { p : RWProof [dualNNF exists_u_I_pos_nnf, scopeAlphaNormNNF exists_u_I_pos_nnf] //
        checkDomain p } :=
  scopeBridgeTo exists_u_I_pos_nnf exists_u_I_pos_noShadowing

def exists_u_I_scope_bridge_from :
    { p : RWProof [dualNNF (scopeAlphaNormNNF exists_u_I_pos_nnf), exists_u_I_pos_nnf] //
        checkDomain p } :=
  scopeBridgeFrom exists_u_I_pos_nnf exists_u_I_pos_noShadowing

/-- Bundled computable bidirectional bridge for `exists_u_I_form`. -/
def exists_u_I_scope_bridge :
    { p : RWProof [dualNNF exists_u_I_pos_nnf, scopeAlphaNormNNF exists_u_I_pos_nnf] //
        checkDomain p } ×
    { p : RWProof [dualNNF (scopeAlphaNormNNF exists_u_I_pos_nnf), exists_u_I_pos_nnf] //
        checkDomain p } :=
  (exists_u_I_scope_bridge_to, exists_u_I_scope_bridge_from)

/-- Single-cut pull-back from `[scopeAlphaNormNNF exists_u_I_pos_nnf]` (`14,011` B) to literal
    `[exists_u_I_pos_nnf]` (`22,991` B, `3d7ade98...`) with `checkDomain = true`! -/
def exists_u_I_transfer_from_scope
    (q : RWProof [scopeAlphaNormNNF exists_u_I_pos_nnf]) (hq : checkDomain q) :
    { p : RWProof [exists_u_I_pos_nnf] // checkDomain p } :=
  transfer_from_scope_single_cut exists_u_I_pos_nnf exists_u_I_pos_noShadowing q hq

section ExistsUIBenchmark

set_option Elab.async false
set_option maxRecDepth 262144
set_option maxHeartbeats 1200000

/-- **Live Kernel Benchmark on Literal `exists_u_I_form` (`by rfl`):**
    Proves that `scopeAlphaNormNNF` CRUSHES EVEN THE HAND-CRAFTED RAW `22,991`-BYTE TARGET!
    - `numQuantDepthNNF exists_u_I_pos_nnf = 25` (`7.44×` smaller than `numBindersNNF = 186`!)
    - `setQuantDepthNNF exists_u_I_pos_nnf = 0`
    - `maxNumVarNNF (scopeAlphaNormNNF exists_u_I_pos_nnf) = 24` (vs `41` raw vs `186` global!)
    - **`nnfLen (scopeAlphaNormNNF exists_u_I_pos_nnf) = 14,011 < 2^14`**
      (vs `22,991` raw = **`1.64×` smaller than raw**, and vs `62,462` global `canonAlphaNormNNF` =
      **`4.46×` smaller than global**!)
    - Negative polarity: **`14,146 < 2^14`** (vs `23,126` raw)!
    - `noShadowingNNF [] [] = true` on BOTH polarities!
    - `checkDomain = true` on BOTH computable bridges `exists_u_I_scope_bridge`! -/
theorem exists_u_I_scope_benchmark :
    numQuantDepthNNF exists_u_I_pos_nnf = 25 ∧
    setQuantDepthNNF exists_u_I_pos_nnf = 0 ∧
    maxNumVarNNF (scopeAlphaNormNNF exists_u_I_pos_nnf) = 24 ∧
    nnfLen exists_u_I_pos_nnf = 22991 ∧
    nnfLen (scopeAlphaNormNNF exists_u_I_pos_nnf) = 14011 ∧
    nnfLen (dualNNF (scopeAlphaNormNNF exists_u_I_pos_nnf)) = 14146 ∧
    nnfLen (scopeAlphaNormNNF exists_u_I_pos_nnf) < 2 ^ 14 ∧
    nnfLen (scopeAlphaNormNNF exists_u_I_pos_nnf) < nnfLen exists_u_I_pos_nnf ∧
    noShadowingNNF [] [] (scopeAlphaNormNNF exists_u_I_pos_nnf) = true ∧
    noShadowingNNF [] [] (dualNNF (scopeAlphaNormNNF exists_u_I_pos_nnf)) = true ∧
    checkDomain exists_u_I_scope_bridge_to.1 ∧
    checkDomain exists_u_I_scope_bridge_from.1 := by
  have hmetrics :
      (numQuantDepthNNF exists_u_I_pos_nnf, setQuantDepthNNF exists_u_I_pos_nnf,
       maxNumVarNNF (scopeAlphaNormNNF exists_u_I_pos_nnf),
       nnfLen (scopeAlphaNormNNF exists_u_I_pos_nnf),
       nnfLen (dualNNF (scopeAlphaNormNNF exists_u_I_pos_nnf))) =
      (25, 0, 24, 14011, 14146) := by
    let sc := scopeAlphaNormNNF exists_u_I_pos_nnf
    change (numQuantDepthNNF exists_u_I_pos_nnf, setQuantDepthNNF exists_u_I_pos_nnf,
            maxNumVarNNF sc, nnfLen sc, nnfLen (dualNNF sc)) = (25, 0, 24, 14011, 14146)
    rfl
  have hdN : numQuantDepthNNF exists_u_I_pos_nnf = 25 := congrArg Prod.fst hmetrics
  have hdS : setQuantDepthNNF exists_u_I_pos_nnf = 0 := congrArg (fun t => t.2.1) hmetrics
  have hmax : maxNumVarNNF (scopeAlphaNormNNF exists_u_I_pos_nnf) = 24 :=
    congrArg (fun t => t.2.2.1) hmetrics
  have hraw : nnfLen exists_u_I_pos_nnf = 22991 := exists_u_I_pos_nnfLen
  have hsc : nnfLen (scopeAlphaNormNNF exists_u_I_pos_nnf) = 14011 :=
    congrArg (fun t => t.2.2.2.1) hmetrics
  have hscN : nnfLen (dualNNF (scopeAlphaNormNNF exists_u_I_pos_nnf)) = 14146 :=
    congrArg (fun t => t.2.2.2.2) hmetrics
  have hnsP := scopeAlphaNormNNF_noShadowing exists_u_I_pos_nnf
  have hnsN : noShadowingNNF [] [] (dualNNF (scopeAlphaNormNNF exists_u_I_pos_nnf)) = true := by
    rw [noShadowingNNF_dualNNF]; exact hnsP
  exact ⟨hdN, hdS, hmax, hraw, hsc, hscN, by omega, by omega, hnsP, hnsN,
    exists_u_I_scope_bridge_to.2, exists_u_I_scope_bridge_from.2⟩

end ExistsUIBenchmark

end ProtocolC.ScopeDepthAlphaNormalizer
