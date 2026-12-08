# `PC-B4` Report: Pure-`Init` Lean 4 Verification of Weighted Integer Gram-Matrix PSD, Cauchy–Schwarz, $L^2$ Orthogonality, Swap-Contraction & Moment-Band Arithmetic

**Module:** [ProtocolC/B4GramPSDArithmetic.lean](ProtocolC/B4GramPSDArithmetic.lean)  
**Toolchain:** Lean `v4.30.0-rc2` (`Init` ONLY — **0 Mathlib**, **0 external packages**, **0 `sorry`**, **0 `native_decide`**, **0 `unsafe`**, **0 custom axioms**)  
**Cold Build & Memory:** **`3.18 s`**, peak RSS **`392.12 MB`** (`< 400 MB`)  
**Public Theorems Verified:** **`60 / 60`** (`#print axioms ⊆ {propext, Classical.choice, Quot.sound}` across every single theorem; **48/60** do not even use `Classical.choice`!)

---

## 1. Mathematical Scope Discharged in Pure Lean 4 (`STD-09`, `STD-13`, B4 & R2 Swap-Contraction)

This module formally discharges inside the pure-`Init` Lean 4 kernel the finite weighted integer linear-algebra, Gram-matrix PSD, orthogonality, swap-uniqueness, clipping, and moment-band foundations used across Section 4 (`B4–B6`) and `closure/r2_swap_contraction/`:

| Group | Key Verified Theorems | Exact Statement / Role | `#print axioms` |
|---|---|---|---|
| **1. Finite Sums (`Fin n`)** | `finSum_add`, `finSum_sub`, `finSum_mul_left`, `finSum_nonneg`, `finSum_eq_zero_of_nonneg`, `finSum_comm` | Self-contained finite sum algebra and double-sum Fubini swap over `Fin n` (zero Mathlib `Finset`/`BigOperators`). | $\subseteq \{\text{propext}, \text{Quot.sound}\}$ |
| **2. Weighted Inner Product & B4 Gram PSD** | `dot_symm`, `normSq_nonneg`, `normSq_eq_zero_iff`, `gram_symm`, `gram_quadratic_form_eq_norm_sq`, **`gram_psd`**, `b4_split_gram_identity`, **`b4_split_gram_nonneg`** | Defines `dot w u v := finSum fun k => (w k : Int) * u k * v k`, `gram w f i j := dot w (f i) (f j)`, proves `quadForm w f c = dot w (linComb c f) (linComb c f)` and **`0 ≤ quadForm w f c`**, plus B4's exact split-sum identity `∑ w_k (p_k^2 + q_k^2) - ∑ w_k (2 p_k q_k) = ||p - q||_w^2 ≥ 0`. | `['propext', 'Quot.sound']` |
| **3. Cauchy–Schwarz & $2 \times 2$ Gram Minor (`STD-09`)** | `cauchy_discriminant_identity`, **`weighted_cauchy_schwarz`**, **`gram_det2_nonneg`**, **`weighted_triangle_sq`** | Zero-division discriminant identity `||d·u - b·v||_w^2 = d(ad - b^2)` proving `(dot w u v)^2 ≤ dot w u u * dot w v v`, `0 ≤ G_{ii} G_{jj} - G_{ij}^2`, and cleared-denominator triangle inequality `||u + v||_w^2 ≤ (A + B)^2`. | `['propext', 'Quot.sound']` (`weighted_triangle_sq`: `+ Classical.choice`) |
| **4. Orthogonality, Parallelogram, Best-Approx & Swap Uniqueness (`STD-13`)** | **`pythagoras`**, `pythagoras_sub`, `orthogonal_decomposition`, **`orthogonal_contraction`**, **`parallelogram`**, **`minimum_norm_uniqueness`**, `orthogonal_best_approx_identity`, `orthogonal_best_approx_le`, **`orthogonal_best_approx_unique`**, `old_joining_orthogonality_sq`, **`old_joining_orthogonality_bound`**, `clip_contraction_pointwise`, **`clip_contraction_L2`** | Proves Pythagoras, `||Qv||_w^2 ≤ ||v||_w^2`, parallelogram law, cleared-denominator minimum-norm uniqueness (`||u||_w^2 = ||v||_w^2` & `4||u||_w^2 ≤ ||u+v||_w^2` $\implies$ `||u-v||_w^2 = 0` and `u = v` on `{k | w k > 0}`, discharging `swap(L_ab) = L_ba`), orthogonal best-approximation uniqueness, old joining-cell orthogonality (`<e,p>=0`, `||e||_w^2 ≤ W`, `K^2||p-f||_w^2 ≤ W` $\implies$ `K|<e,f>| ≤ W`), and `[0, S]` pointwise/$L^2$ clipping contraction. | `['propext', 'Quot.sound']` |
| **5. Registered-Ledger & Laws 0–3 Moment Bands** | `law2_registered_ledger_band`, `law2_registered_ledger_exact`, `law3_registered_ledger_band`, `law3_registered_ledger_exact`, **`registered_ledger_four_ineq_bundle`**, **`law2_ambient_five_halves_to_three`**, **`law3_ambient_1_8_1_to_ten`**, **`signed_moment_rounding_transfer`**, **`law0_two_sided_norm`**, **`law1_tag1_cap_enclosure`** | Formally proves the four-inequality implication `8K|rp - rn| ≤ 11 dr D + 8e` & `16K|mp - mn| ≤ 27 dl dr D + 16e` $\implies$ radii `3 dr D + e` and `10 dl dr D + e`, together with exact Law 0 (two-sided norm), Law 1 (tag-1 caps including equality endpoints), Law 2 (`<E, P> = 0` + `(5/2)ε ≤ 3ε`), Law 3 (`1 + 8 + 1 = 10`), and simultaneous signed-moment rounding transfer. | `['Classical.choice', 'Quot.sound', 'propext']` |

---

## 2. Reproduction & Verification Commands

From `protocol_c_lean/`:

```powershell
$env:LEAN_PATH = "$PWD\.lake\build\lib\lean"
lean --root=. -o .lake/build/lib/lean/ProtocolC/B4GramPSDArithmetic.olean ProtocolC/B4GramPSDArithmetic.lean
```

All `60 / 60` theorems compile with zero warnings and pass strict `#print axioms` allowlist verification (`⊆ {propext, Classical.choice, Quot.sound}`).
