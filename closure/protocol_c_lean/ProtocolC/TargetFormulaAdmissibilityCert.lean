/-
  Protocol C — Agent `PC-TARGET-ADMISS`: Complete Kernel Admissibility Certificate
  for Literal `TargetIFormula.exists_u_I_form` (`628023bb...` / `3d7ade98...` / `41d08c9c...`)
  =============================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus, TargetIFormula,
  AlphaNormalizationNoShadow, ShardFingerprintCertificates}` ONLY — ZERO Mathlib,
  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Directly kernel-verifies EVERY admissibility precondition on the literal `22,991`-byte
  equality-language target sentence `exists_u_I_form` and its positive/negative NNF:
    1. **Zero `F-SHADOW-01` contamination (`noShadowingNNF = true`):**
       - `noShadowingNNF [] [] (nnf exists_u_I_form .pos) = true`
       - `noShadowingNNF [] [] (nnf (.neg exists_u_I_form) .pos) = true`
       - `alphaNormIfShadowed (nnf exists_u_I_form .pos) = nnf exists_u_I_form .pos`
       - `alphaNormIfShadowed (nnf (.neg exists_u_I_form) .pos) = nnf (.neg exists_u_I_form) .pos`
    2. **Complete Closedness & Pure Arithmetic `Σ⁰₁` Outer Shape:**
       - `freeVarsNNF (nnf exists_u_I_form .pos) = []` (zero free numeric vars)
       - `freeSetVarsNNF (nnf exists_u_I_form .pos) = []` (zero free set vars)
       - `isArithmeticNNF (nnf exists_u_I_form .pos) = true` (`setBindersNNF = 0`, `maxSetVarNNF = 0`)
       - `∃ body, nnf exists_u_I_form .pos = .ex 0 body` (explicit existential `∃ u, ...`)
    3. **Exact Structural Metrics & Size Headroom:**
       - `nnfLen (nnf exists_u_I_form .pos) = 22991 < 2 ^ 15`
       - `nnfLen (nnf (.neg exists_u_I_form) .pos) = 23126 < 2 ^ 15`
       - `nnfAstSize (nnf exists_u_I_form .pos) = 2895`
       - `maxNumVarNNF (nnf exists_u_I_form .pos) = 41` (`lowerLt 41` gap variable)
       - `numBindersNNF (nnf exists_u_I_form .pos) = 186`, `setBindersNNF = 0`
    4. **Unified Endpoint Admissibility Certificate (`target_endpoint_admissibility_cert`):**
       Combines all kernel-verified SHA-256 fingerprints (`628023bb...`, `3d7ade98...`,
       `41d08c9c...`, `6f73d38e...`), `noShadowingNNF`, `alphaNormIfShadowed = id`,
       closedness, pure arithmetic, structural metrics, and `holds_exists_u_I_iff`!
-/
import ProtocolC.TargetCalculus
import ProtocolC.TargetIFormula
import ProtocolC.AlphaNormalizationNoShadow
import ProtocolC.ShardFingerprintCertificates

namespace ProtocolC.TargetFormulaAdmissibilityCert

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.SHA256Cert
open ProtocolC.TargetFormulaSHA256Full
open ProtocolC.ShardFingerprintCertificates

/-- Canonical positive NNF of `exists_u_I_form` (`3d7ade98...`, `22,991` ASCII symbols). -/
abbrev exists_u_I_pos_nnf : NNFForm := nnf exists_u_I_form .pos

/-- Canonical negative NNF (`nnf (.neg exists_u_I_form) .pos = dualNNF exists_u_I_pos_nnf`). -/
abbrev exists_u_I_neg_nnf : NNFForm := nnf (.neg exists_u_I_form) .pos

theorem exists_u_I_neg_nnf_eq_dual :
    exists_u_I_neg_nnf = dualNNF exists_u_I_pos_nnf := by
  simp only [exists_u_I_neg_nnf, exists_u_I_pos_nnf, nnf, Polarity.flip, dualNNF_nnf]

section AdmissibilityChecks

set_option Elab.async false
set_option maxRecDepth 262144
set_option maxHeartbeats 1200000

/-! ## 1. Honest Kernel Verification of `noShadowingNNF` (Zero `F-SHADOW-01` Contamination) -/

/-- **Positive Target Shadowing Freedom**: literal `nnf exists_u_I_form .pos` has ZERO
    shadowed numeric or set binders (`noShadowingNNF [] [] = true` verified directly by `rfl`). -/
theorem exists_u_I_pos_noShadowing :
    noShadowingNNF [] [] exists_u_I_pos_nnf = true := by
  rfl

/-- **Negative Target Shadowing Freedom**: literal `nnf (.neg exists_u_I_form) .pos` has ZERO
    shadowed numeric or set binders (follows directly from duality + `exists_u_I_pos_noShadowing`). -/
theorem exists_u_I_neg_noShadowing :
    noShadowingNNF [] [] exists_u_I_neg_nnf = true := by
  rw [exists_u_I_neg_nnf_eq_dual, noShadowingNNF_dualNNF]
  exact exists_u_I_pos_noShadowing

/-- **`alphaNormIfShadowed` Is Literally the Identity on `exists_u_I_form` (Both Polarities)**:
    Proves ZERO `F-SHADOW-01` contamination and ZERO `nnfLen` overhead at the final endpoint! -/
theorem exists_u_I_alphaNormIfShadowed_eq_self :
    alphaNormIfShadowed exists_u_I_pos_nnf = exists_u_I_pos_nnf ∧
    alphaNormIfShadowed exists_u_I_neg_nnf = exists_u_I_neg_nnf ∧
    nnfLen (alphaNormIfShadowed exists_u_I_pos_nnf) = nnfLen exists_u_I_pos_nnf ∧
    nnfLen (alphaNormIfShadowed exists_u_I_neg_nnf) = nnfLen exists_u_I_neg_nnf :=
  ⟨alphaNormIfShadowed_eq_self_of_noShadow exists_u_I_pos_noShadowing,
   alphaNormIfShadowed_eq_self_of_noShadow exists_u_I_neg_noShadowing,
   alphaNormIfShadowed_nnfLen_eq_of_noShadow exists_u_I_pos_noShadowing,
   alphaNormIfShadowed_nnfLen_eq_of_noShadow exists_u_I_neg_noShadowing⟩

/-! ## 2. Closedness & Pure First-Order Arithmetic (`Σ⁰₁` Outer Existential) Certification -/

/-- Zero free numeric variables in `nnf exists_u_I_form .pos`. -/
theorem exists_u_I_pos_closed_num :
    freeVarsNNF exists_u_I_pos_nnf = [] := by
  rfl

/-- Zero free set variables in `nnf exists_u_I_form .pos`. -/
theorem exists_u_I_pos_closed_set :
    freeSetVarsNNF exists_u_I_pos_nnf = [] := by
  rfl

/-- Zero free numeric variables in `nnf (.neg exists_u_I_form) .pos`. -/
theorem exists_u_I_neg_closed_num :
    freeVarsNNF exists_u_I_neg_nnf = [] := by
  cases h : freeVarsNNF exists_u_I_neg_nnf with
  | nil => rfl
  | cons x xs =>
    have hmem : x ∈ freeVarsNNF exists_u_I_neg_nnf := by rw [h]; exact List.mem_cons_self
    rw [exists_u_I_neg_nnf_eq_dual, mem_freeVarsNNF_dual, exists_u_I_pos_closed_num] at hmem
    cases hmem

/-- Zero free set variables in `nnf (.neg exists_u_I_form) .pos`. -/
theorem exists_u_I_neg_closed_set :
    freeSetVarsNNF exists_u_I_neg_nnf = [] := by
  cases h : freeSetVarsNNF exists_u_I_neg_nnf with
  | nil => rfl
  | cons X Xs =>
    have hmem : X ∈ freeSetVarsNNF exists_u_I_neg_nnf := by rw [h]; exact List.mem_cons_self
    rw [exists_u_I_neg_nnf_eq_dual, mem_freeSetVarsNNF_dual, exists_u_I_pos_closed_set] at hmem
    cases hmem

/-- Pure first-order arithmetic (`isArithmeticNNF = true`, zero second-order quantifiers). -/
theorem exists_u_I_pos_isArithmetic :
    isArithmeticNNF exists_u_I_pos_nnf = true := by
  rfl

/-- Negative NNF is likewise pure first-order arithmetic (`isArithmeticNNF = true`). -/
theorem exists_u_I_neg_isArithmetic :
    isArithmeticNNF exists_u_I_neg_nnf = true := by
  rfl

/-- Raw equality-language `exists_u_I_form` is pure first-order arithmetic (`isArithmetic = true`). -/
theorem exists_u_I_form_isArithmetic :
    isArithmetic exists_u_I_form = true := by
  rfl

/-- Exact outer existential constructor: `nnf exists_u_I_form .pos = .ex 0 body` (`∃ u, ...`). -/
theorem exists_u_I_pos_outer_exists :
    ∃ body : NNFForm, exists_u_I_pos_nnf = .ex 0 body :=
  ⟨nnf (lowerLt 41 (existsBelow [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (.var 0) iBody)) .pos, rfl⟩

/-! ## 3. Exact Structural Metrics & Size Headroom Below `2 ^ 15` (≪ `tower 1000`) -/

theorem exists_u_I_pos_nnfLen :
    nnfLen exists_u_I_pos_nnf = 22991 := by
  rfl

theorem exists_u_I_neg_nnfLen :
    nnfLen exists_u_I_neg_nnf = 23126 := by
  rfl

theorem exists_u_I_pos_nnfAstSize :
    nnfAstSize exists_u_I_pos_nnf = 2895 := by
  rfl

theorem exists_u_I_pos_maxNumVar :
    maxNumVarNNF exists_u_I_pos_nnf = 41 := by
  rfl

theorem exists_u_I_pos_maxSetVar :
    maxSetVarNNF exists_u_I_pos_nnf = 0 := by
  rfl

theorem exists_u_I_pos_numBinders :
    numBindersNNF exists_u_I_pos_nnf = 186 := by
  rfl

theorem exists_u_I_pos_setBinders :
    setBindersNNF exists_u_I_pos_nnf = 0 := by
  rfl

theorem exists_u_I_pos_nnfLen_lt_pow2_15 :
    nnfLen exists_u_I_pos_nnf < 2 ^ 15 ∧
    nnfLen exists_u_I_neg_nnf < 2 ^ 15 := by
  rw [exists_u_I_pos_nnfLen, exists_u_I_neg_nnfLen]
  decide

/-! ## 4. Standard-Model NNF Semantic Bridge for `exists_u_I_pos_nnf` -/

theorem holdsNNF_exists_u_I_pos_iff (env : Env) :
    holdsNNF env exists_u_I_pos_nnf ↔ ∃ u : Nat, I_sat_arith u := by
  exact (holdsNNF_nnf_both env exists_u_I_form).1.trans (holds_exists_u_I_iff env)

/-! ## 5. Unified Headline Endpoint Admissibility Certificate -/

/-- **Unified Protocol C Target Endpoint Admissibility Certificate (`target_endpoint_admissibility_cert`):**
    Single self-contained pure-kernel theorem combining:
      1. Pure-Lean kernel SHA-256 fingerprints (`628023bb...`, `3d7ade98...`, `41d08c9c...`, `6f73d38e...`),
      2. Zero `F-SHADOW-01` contamination (`noShadowingNNF = true` & `alphaNormIfShadowed = id` on both polarities),
      3. Complete closedness (`freeVarsNNF = []`, `freeSetVarsNNF = []` on both polarities),
      4. Pure first-order arithmetic (`isArithmeticNNF = true`, `setBindersNNF = 0`, outer `.ex 0`),
      5. Exact structural metrics (`nnfLen = 22991 < 2^15`, `nnfAstSize = 2895`, `maxNumVarNNF = 41`, `numBindersNNF = 186`),
      6. Exact `(ℕ, 𝒫(ℕ))` standard-model semantics (`holds` & `holdsNNF` ↔ `∃ u : Nat, I_sat_arith u`). -/
theorem target_endpoint_admissibility_cert :
    -- (1) Kernel-verified FIPS 180-4 SHA-256 fingerprints
    (sha256Ascii (encodeForm exists_u_I_form) =
      "628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa") ∧
    (sha256Ascii (encodeNNF exists_u_I_pos_nnf) =
      "3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e") ∧
    (sha256Ascii (encodeForm (.neg exists_u_I_form)) =
      "41d08c9caf0881049fdc7e3958148e8afdad5490129e8d823acd81f6c7478fb6") ∧
    (sha256Ascii (encodeLt exists_u_I_lt) =
      "6f73d38e1d9caa5ccbcd4e9f24a03f38e90d9848925b2221c3935a4939514822") ∧
    -- (2) Zero F-SHADOW-01 contamination & identity under alphaNormIfShadowed
    (noShadowingNNF [] [] exists_u_I_pos_nnf = true) ∧
    (noShadowingNNF [] [] exists_u_I_neg_nnf = true) ∧
    (alphaNormIfShadowed exists_u_I_pos_nnf = exists_u_I_pos_nnf) ∧
    (alphaNormIfShadowed exists_u_I_neg_nnf = exists_u_I_neg_nnf) ∧
    -- (3) Complete closedness (zero free numeric or set variables)
    (freeVarsNNF exists_u_I_pos_nnf = []) ∧
    (freeSetVarsNNF exists_u_I_pos_nnf = []) ∧
    (freeVarsNNF exists_u_I_neg_nnf = []) ∧
    (freeSetVarsNNF exists_u_I_neg_nnf = []) ∧
    -- (4) Pure first-order arithmetic & explicit outer existential `∃ v0, ...`
    (isArithmeticNNF exists_u_I_pos_nnf = true) ∧
    (isArithmeticNNF exists_u_I_neg_nnf = true) ∧
    (setBindersNNF exists_u_I_pos_nnf = 0) ∧
    (∃ body : NNFForm, exists_u_I_pos_nnf = .ex 0 body) ∧
    -- (5) Exact structural metrics & size headroom below 2^15
    (nnfLen exists_u_I_pos_nnf = 22991) ∧
    (nnfLen exists_u_I_pos_nnf < 2 ^ 15) ∧
    (nnfAstSize exists_u_I_pos_nnf = 2895) ∧
    (maxNumVarNNF exists_u_I_pos_nnf = 41) ∧
    (numBindersNNF exists_u_I_pos_nnf = 186) ∧
    -- (6) Exact standard-model semantics
    (∀ env : Env, holds env exists_u_I_form ↔ ∃ u : Nat, I_sat_arith u) ∧
    (∀ env : Env, holdsNNF env exists_u_I_pos_nnf ↔ ∃ u : Nat, I_sat_arith u) :=
  ⟨exists_u_I_form_full_sha256,
   nnf_exists_u_I_form_pos_full_sha256,
   neg_exists_u_I_form_full_sha256,
   exists_u_I_lt_sha256,
   exists_u_I_pos_noShadowing,
   exists_u_I_neg_noShadowing,
   exists_u_I_alphaNormIfShadowed_eq_self.1,
   exists_u_I_alphaNormIfShadowed_eq_self.2.1,
   exists_u_I_pos_closed_num,
   exists_u_I_pos_closed_set,
   exists_u_I_neg_closed_num,
   exists_u_I_neg_closed_set,
   exists_u_I_pos_isArithmetic,
   exists_u_I_neg_isArithmetic,
   exists_u_I_pos_setBinders,
   exists_u_I_pos_outer_exists,
   exists_u_I_pos_nnfLen,
   exists_u_I_pos_nnfLen_lt_pow2_15.1,
   exists_u_I_pos_nnfAstSize,
   exists_u_I_pos_maxNumVar,
   exists_u_I_pos_numBinders,
   holds_exists_u_I_iff,
   holdsNNF_exists_u_I_pos_iff⟩

end AdmissibilityChecks

end ProtocolC.TargetFormulaAdmissibilityCert
