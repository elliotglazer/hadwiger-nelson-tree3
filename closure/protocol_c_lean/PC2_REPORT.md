# Protocol C — Agent PC-2 Report
## Verified Lean 4 Kernel & Standard-Model Soundness for the Target Proof Calculi

- **Toolchain:** Lean `4.30.0-rc2` (`Init` ONLY — **ZERO Mathlib**, **ZERO external dependencies**)
- **Owned Files:**
  - `ProtocolC/TargetCalculus.lean` (`2,531` lines, `49` public theorems, `24` private theorems, `67` definitions/inductives)
  - `ProtocolC/TargetIFormula.lean` (`1,044` lines, `22` public theorems, `52` private theorems, `41` definitions/inductives)
  - `PC2_REPORT.md`
- **Build Results:**
  - `lean -R . -o .lake/build/lib/lean/ProtocolC/TargetCalculus.olean ProtocolC/TargetCalculus.lean`: **exit code 0**, **0 errors**, **0 warnings**, **7.24s**
  - `LEAN_PATH=.lake/build/lib/lean lean -R . -o .lake/build/lib/lean/ProtocolC/TargetIFormula.olean ProtocolC/TargetIFormula.lean`: **exit code 0**, **0 errors**, **0 warnings**, **3.19s**
  - **Total cold build time:** **10.43s**
- **Kernel Trust Audit:**
  - `0` `sorry` / `admit`
  - `0` `native_decide` (`Lean.ofReduceBool`)
  - `0` custom axioms
  - `0` hardcoded filesystem paths
  - **71 / 71** public theorems audited via `#print axioms`: every single theorem depends strictly on a subset of `{propext, Classical.choice, Quot.sound}`.

---

## 1. Exact Correspondence to Reference Python Calculi (Zero Proxies)

### 1.1 Syntax, Serializer & NNF (`tree3_recurrence_proof.py` & `tree3_rw_bar.py`)
- **Two-sorted AST (`ProtocolC/TargetCalculus.lean`):**
  - `Term`: `zero`, `var Nat`, `succ Term`, `add Term Term`, `mul Term Term`.
  - `Form`: `eq`, `mem`, `neg`, `and`, `or`, `imp`, `all`, `ex`, `allSet`, `exSet` — exact mirror of `check_type` in `tree3_recurrence_proof.py`.
  - `NNFForm`: `eq`, `neq`, `mem`, `nmem`, `and`, `or`, `all`, `ex`, `allSet`, `exSet` — exact mirror of `nnf` in `tree3_rw_bar.py`.
  - `Polarity`: `pos`, `neg`.
- **Canonical prefix ASCII serializer & exact lengths:**
  - `encodeTerm`, `encodeForm`, `encodeNNF`, `termLen`, `asciiLen`, `nnfLen`, matching `tree3_recurrence_proof.encode` (`v` / `V` + unary `i^k` + `.`) and `tree3_rw_bar.counted_replay.width` bit-for-bit.
  - Formally proved `encodeTerm_length`, `encodeForm_length`, `encodeNNF_length`, `dualNNF_involutive`, `dualNNF_nnf`, `nnf_nnfToForm_pos`, and **Manuscript Lemma 1.4 (`A3`)**:
    `nnfLen_le_four_thirds : ∀ f p, 3 * nnfLen (nnf f p) ≤ 4 * asciiLen f`.
- **Capture-avoiding substitution & coincidence:**
  - `termVars`, `freeVars`, `freeSetVars`, `allVars`, `allSetVars`, `freeVarsNNF`, `freeSetVarsNNF`, `isArithmetic`, `isArithmeticNNF`.
  - Capture-avoidance checkers `freeForTerm`, `freeForSet`, `freeForTermNNF`, `freeForSetNNF` and structural substitutions `substTerm`, `substForm`, `substSetForm`, `substNNF`, `substSetNNF`, matching `tree3_recurrence_proof.sub` bit-for-bit.
  - Formally proved `evalTerm_substTerm`, `holds_coincide`, `holdsNNF_coincide`, `holds_substForm`, `holds_substSetForm`, `holdsNNF_substNNF`, `holdsNNF_substSetNNF`.

### 1.2 Standard Second-Order Model `(ℕ, 𝒫(ℕ))` Semantics
- `Env := (Nat → Nat) × (Nat → Nat → Prop)`, `evalTerm`, `holds`, `holdsNNF`, `holdsSequent` (disjunction over one-sided sequent formulas).
- Proved full classical polarity equivalence:
  - `holdsNNF_nnf_iff : ∀ env f, holdsNNF env (nnf f .pos) ↔ holds env f`
  - `holdsNNF_nnf_neg_iff : ∀ env f, holdsNNF env (nnf f .neg) ↔ ¬ holds env f`
  - `holdsNNF_dual_iff : ∀ env f, holdsNNF env (dualNNF f) ↔ ¬ holdsNNF env f`

### 1.3 Native Deduction Calculus `NatDed` (`tree3_recurrence_proof.py`)
- Formalizes all 28 rules of `Deduction.infer` in `tree3_recurrence_proof.py`:
  `hyp`, `reflex`, `barNatPi11` (matching `tree3_sequent_translation.natural_bar_instance`), `comp` (`ACA0` arithmetic comprehension), `addzero`, `addsucc`, `mulzero`, `mulsucc`, `succinj`, `succnonzero`, `specNum`/`specSet`, `genNum`/`genSet`, `intro`, `both`, `left`, `right`, `apply`, `em`, `orleft`, `orright`, `cases`, `notintro`, `explode`, `sym`, `trans`, `cong`, `subst`, `ind` (PA induction), `witnessNum`/`witnessSet`, `openNum`/`openSet`.
- **Soundness:**
  - `natDed_sound : NatDed Γ f → ∀ env, (∀ h ∈ Γ, holds env h) → holds env f`
  - `natDed_sound_closed : NatDed [] f → ∀ env, holds env f`

### 1.4 One-Sided Tait / Rathjen–Weiermann Calculus `RWProof` (`tree3_rw_bar.py` & `tree3_a2_natural_domain.py`)
- Formalizes every rule of `tree3_rw_bar.Proof.checked_end` plus finite-set structural weakening/exchange/contraction (`wk`):
  `ax1`, `ax2Subst`, `ia` (`inductionForm`), `ca` (`compForm`), `reflex`, `addzero`, `addsucc`, `mulzero`, `mulsucc`, `succinj`, `succnonzero`, `or0`, `or1`, `and`, `allNum`/`allSet`, `exNum`/`exSet`, `cut`, `wk`, and full Rathjen–Weiermann Definition 5.2 Bar Induction `bi` (`biWF`, `biCounter`, `biValue`).
- **Explicit proof-size & domain predicates:**
  - `rwLen : RWProof Γ → Nat` matching `tree3_rw_bar.Proof.counted_replay`.
  - `naturalRelation : Form → Nat → Nat → Bool` matching `tree3_a2_natural_domain.natural_relation` across all four strict-order gap bodies (`s(y+g)`, `s(g+y)`, `y+s(g)`, `s(g)+y`), with proved `naturalRelation_sound : naturalRelation rel y x = true → (holds env rel ↔ env.1 y < env.1 x)`.
  - `noShadowingNNF` and `checkDomain : RWProof Γ → Prop` enforcing natural-order BI and no binder shadowing across the entire proof tree.
- **Soundness:**
  - `rwProof_sound_sequent : RWProof Γ → ∀ env, holdsSequent env Γ`
  - `rwProof_sound : RWProof [nnf f .pos] → ∀ env, holds env f`

---

## 2. Exact `∃ u I(u)` Embedding, Bit-for-Bit SHA-256 Match & Semantic Bridge (`ProtocolC/TargetIFormula.lean`)

### 2.1 Bit-for-Bit Serialization & SHA-256 Verification
Evaluating `encodeLt exists_u_I_lt`, `encodeForm exists_u_I_form`, and `encodeNNF (nnf exists_u_I_form .pos)` directly from the compiled Lean `.olean` and comparing byte-for-byte against `tree3_independent_coordinates.sentence()`, `tree3-search-halting-induction.source_formula`, and `tree3_rw_bar.nnf`:

| Form | Lean Length (Proved) | Python Length | Exact Byte Match | SHA-256 |
| :--- | :---: | :---: | :---: | :--- |
| `exists_u_I_lt` (`<`-language) | `12,934` (`exists_u_I_lt_encode_len`) | `12,934` | **True** | `6f73d38e1d9caa5ccbcd4e9f24a03f38e90d9848925b2221c3935a4939514822` |
| `exists_u_I_form` (`=`-language, `lowerLt 41`) | `22,991` (`exists_u_I_form_encode_len`) | `22,991` | **True** | `628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa` |
| `nnf exists_u_I_form .pos` (NNF) | `22,991` (`exists_u_I_nnf_len`) | `22,991` | **True** | `3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e` |

### 2.2 Pure-Kernel Syntactic Certificates & Semantic Equivalence
- `exists_u_I_lt_closed : ∀ x, x ∉ ltFreeVars exists_u_I_lt`
- `exists_u_I_form_closed : ∀ x, x ∉ freeVars exists_u_I_form`
- `exists_u_I_form_noSetVars : freeSetVars exists_u_I_form = []`
- `exists_u_I_form_isArithmetic : isArithmetic exists_u_I_form = true`
- `exists_u_I_form_noShadow : noShadowingNNF [] [] (nnf exists_u_I_form .pos) = true`
- `exists_u_I_lt_fresh41 : 41 ∉ ltAllVars exists_u_I_lt`
- `holds_lowerLt_iff : gap ∉ ltAllVars f → (holds env (lowerLt gap f) ↔ holdsLt env f)`
- `betaRel_iff_mod : betaRel index val num stride ↔ val = num % ((index + 1) * stride + 1)`
- `holdsLt_exists_u_I_lt_iff (env : Env) : holdsLt env exists_u_I_lt ↔ ∃ u : Nat, I_sat_arith u`
- `holds_exists_u_I_iff (env : Env) : holds env exists_u_I_form ↔ ∃ u : Nat, I_sat_arith u`
- **End-to-End Calculus Soundness for `∃ u I(u)`:**
  - `rwProof_exists_u_I_implies_arith : RWProof [nnf exists_u_I_form .pos] → ∃ u : Nat, I_sat_arith u`
  - `natDed_exists_u_I_implies_arith : NatDed [] exists_u_I_form → ∃ u : Nat, I_sat_arith u`

---

## 3. Complete `#print axioms` Verification Summary (71 / 71 Public Theorems)

Every public theorem across `ProtocolC.TargetCalculus` (`49` theorems) and `ProtocolC.TargetIFormula` (`22` theorems) was checked with `#print axioms` (`exit code 0`):

- **`[propext]` only (8 theorems):** `dualNNF_involutive`, `dualNNF_nnf`, `nnf_nnfToForm_pos`, `evalTerm_coincide`, `evalTerm_updateNum_not_mem`, `evalTerm_numeral`, `exists_u_I_form_noSetVars`, `exists_u_I_form_isArithmetic`.
- **`[propext, Quot.sound]` only (32 theorems):** `termLen_pos`, `nnfLen_le_four_thirds`, `freeVars_subset_allVars`, `freeSetVars_subset_allSetVars`, `mem_freeVarsNNF_nnf`, `mem_freeSetVarsNNF_nnf`, `mem_freeVarsNNF_dual`, `mem_freeSetVarsNNF_dual`, `substTerm_of_not_mem`, `freeForTerm_var_of_not_allVars`, `updateNum_same`, `updateNum_comm`, `updateSet_same`, `updateSet_comm`, `holds_coincide`, `holds_updateNum_not_mem`, `holds_updateSet_not_mem`, `holdsNNF_coincide`, `holdsNNF_updateNum_not_mem`, `holdsNNF_updateSet_not_mem`, `holds_lowerLt_iff`, `termLen_numeral`, `ltHasVar_false_imp`, `ltFreeInSet_sound`, `exists_u_I_lt_len`, `exists_u_I_form_len`, `exists_u_I_nnf_len`, `exists_u_I_lt_fresh41`, `exists_u_I_lt_closed`, `exists_u_I_form_closed`, `exists_u_I_form_noShadow`, `betaRel_iff_mod`.
- **`[propext, Classical.choice, Quot.sound]` only (31 theorems):** `repeatI_length`, `encodeVar_length`, `encodeSetVar_length`, `encodeTerm_length`, `encodeForm_length`, `encodeNNF_length`, `substForm_of_not_mem`, `substSetForm_of_not_mem`, `substNNF_of_not_mem`, `substSetNNF_of_not_mem`, `holdsNNF_nnf_both`, `holdsNNF_nnf_iff`, `holdsNNF_nnf_neg_iff`, `holdsNNF_dual_iff`, `evalTerm_substTerm`, `holds_substForm`, `holds_substSetForm`, `holdsNNF_substNNF`, `holdsNNF_substSetNNF`, `naturalRelation_sound`, `natDed_sound`, `natDed_sound_closed`, `rwProof_sound_sequent`, `rwProof_sound`, `encodeLt_length`, `exists_u_I_lt_encode_len`, `exists_u_I_form_encode_len`, `holdsLt_exists_u_I_lt_iff`, `holds_exists_u_I_iff`, `rwProof_exists_u_I_implies_arith`, `natDed_exists_u_I_implies_arith`.

**Zero** occurrences of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
