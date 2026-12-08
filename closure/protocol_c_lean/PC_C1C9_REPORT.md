# Protocol C (`PC-C1C9`): Exact Integer & Rational Arithmetic Cores for Sections 4–6 (`B4–B6`, `C1–C9`, `D1–D4`)

## 1. Summary

`ProtocolC/C1C9ArithmeticBounds.lean` (`509` lines) formally proves the load-bearing integer and rational arithmetic inequalities underlying Sections 4–6 of the Hadwiger–Nelson / `TREE(3)` manuscript (`B4–B6`, `C1–C9`, `D1–D4`) in **pure Lean 4 (`v4.30.0-rc2`, `Init` only)**:

- **Zero Mathlib imports** (self-contained `Init`-only kernel compilation)
- **Zero `sorry` / `sorryAx`**
- **Zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`**
- **Zero custom/project axioms** (`#print axioms ⊆ {propext, Classical.choice, Quot.sound}`)
- **Standalone verification**: compiled directly via `lean -j 1` (never `lake build`) to `.lake/build/lib/lean/ProtocolC/C1C9ArithmeticBounds.olean` in `4.24 s` (`959,336` bytes, peak RSS `< 450 MB`).

## 2. Reproducible Build & Verification Command

From `protocol_c_lean/`:

```sh
LEAN_PATH=.lake/build/lib/lean lean -j 1 \
  -o .lake/build/lib/lean/ProtocolC/C1C9ArithmeticBounds.olean \
  ProtocolC/C1C9ArithmeticBounds.lean
```

Toolchain: `leanprover/lean4:v4.30.0-rc2` (`commit 3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc`).

## 3. Verified Theorem Inventory (`namespace ProtocolC.C1C9ArithmeticBounds`)

### Utility Lemmas
- `nat_pow_pos`, `int_pow2_pos`, `int_le_of_mul_le_mul_right`, `int_lt_of_mul_lt_mul_right`, `int_mul_eq_zero`

### Part 1 — Sections B4–B6 (Law, Spectral & Bernstein Cores)
| Theorem | Formal Statement Summary |
| :--- | :--- |
| `pow2_split_nat` | For `h ≤ h'`, `2^(h' - h) * 2^h = 2^h'`. |
| `b6_common_denom_scaling_iff` | G1 peer-review repair (zero `sh' ≤ sh` assumption): `p * 2^(h' - h) ≤ q ↔ p * 2^h' ≤ q * 2^h`. |
| `b6_common_denom_scaling_mono` | Order preservation under common-denominator `2^(h' - h)` scaling. |
| `b6_strict_rational_gap` | `a * T < c * B → 1 ≤ c * B - a * T` (`c/T - a/B ≥ 1/(B*T)`). |
| `b6_quarter_gap_preserves_order` | `1/(4*B*T)` accuracy on both sides preserves strict order `X < Y` with explicit margin `D ≤ 2*B*T*(Y - X)`. |
| `b6_bernstein_reserve_spending` | Spending at most `1/(2s)` of a `1/s` threshold (`D ≤ s * val`, `2*s*spend ≤ D`) leaves `D ≤ 2*s*(val - spend)` and `0 < val - spend`. |
| `b6_bernstein_row_strictly_increasing` | Under denominator-cleared step `k * b(i+1) = k * b(i) + w * d(i)` with `k, w, d(i) > 0`, `∀ m, b 0 < b (m + 1)`. |
| `b6_bernstein_zero_slope_rejection` | Corollary: descending Bernstein row strictly rejects any zero-slope plateau `b 0 ≠ b (m + 1)`. |
| `b6_fourier_gap_27_32` | `31 * δ - 4 * δ = 27 * δ` (`27/32` retained Fourier gap). |
| `b6_jensen_midpoint_excess` | `2 * (a^2 + b^2) - (a + b)^2 = (a - b)^2`. |
| `b6_three_width_chart_error` | `6 * 2^b < 2^(b + 3)` (`6 * 2^{-(b+3)} < 2^{-b}`). |
| `b5_euclidean_box_constant` | `8^2 * 2 = 128 < 144 = 12^2` (`8√2 < 12`). |
| `b4_split_error_bound` | `5 * (5^k - 1) ≤ 4 * (2 * 5^k - 1)`. |

### Part 2 — Sections C1–C9 (Gaussian Integers, Cayley SO(2), Chebyshev, Machin-π & Collision Rigidity)
| Theorem | Formal Statement Summary |
| :--- | :--- |
| `GaussInt.norm_mul` | Exact Brahmagupta–Fibonacci norm multiplicativity on `ℤ[i]`: `N(z * w) = N(z) * N(w)`. |
| `GaussInt.norm_pow` | `N(z^n) = N(z)^n`. |
| `GaussInt.norm_twoMinusI` | `N(2 - i) = 5`. |
| `GaussInt.cayley_square_eq_u34` | `(2 + i)^2 = 3 + 4i`. |
| `GaussInt.cayley_norm_345` | `N(3 + 4i) = 25` and `3^2 + 4^2 = 5^2`. |
| `GaussInt.pow_u34_mod5_invariant` | Ring-homomorphism invariant `ℤ[i] → ℤ[i]/(2-i) ≅ ℤ/5ℤ`: `((3+4i)^n.re + 2*(3+4i)^n.im) % 5 = 1`. |
| `GaussInt.pow_u34_im_ne_zero` | Infinite order of `(3/5, 4/5)` (Lemma 5.7(2)): `∀ n ≥ 1, Im((3 + 4i)^n) ≠ 0`. |
| `GaussInt.pow_u34_ne_five_pow` | Corollary: `∀ n ≥ 1, (3 + 4i)^n ≠ ⟨5^n, 0⟩ ∧ (3 + 4i)^n ≠ ⟨-5^n, 0⟩`. |
| `GaussInt.machin_gauss_identity` | Exact Gaussian Machin identity: `(5 + i)^4 * (239 - i) = ⟨114244, 114244⟩`. |
| `machin_pi_rational_bracket` | Exact integer-scaled Machin alternating-series bracket (`D = 3*5*7*5^7*239 = 1960546875`): `3.14159 < pi_lo/D < pi_hi/D < 3.14160`. |
| `chebScaled_eq_gauss_re_im` | For any Pythagorean triple `p^2 + r^2 = q^2`, `chebScaled p q n = Re((p+ir)^n)` and `chebScaledIm p r q n = Im((p+ir)^n)`. |
| `chebScaled_35_eq_gauss_re` | Specialized `(3/5, 4/5)` Chebyshev law: `5^n T_n(3/5) = Re((3 + 4i)^n)`. |
| `c1_integer_psd_cover_rejection` | Lemma 5.1(1) C1 integer PSD cover rejection: for `t ≥ 1`, `n = 32t^2`, `w = 7t`, `d = 1024t^2`, `16 * zUpper = -17 * n^2` and `zUpper < 0`. |
| `split_mass_three_atoms_exceeds_one` | `Tree3SplitMassCounterexample` 3-atom comparison: `3/2 > 21/16 > 1` (`48 > 42` and `21 > 16`). |
| `c8_cauchy_algebraic_identity` | Lemma 5.9 (C8) identity: `(s - e)^2 - (1 + s)(s - 1 - 2e) = (1 + e)^2`. |
| `c8_lost_weight_margin` | `512 * (er + kap) < D → 3 * D + 512 * (er + kap) < 4 * D` (`3/64 + 8(ε_R + κ) < 1/16`). |
| `c8_weighted_collision_contradiction` | With `M = 8*L*d` (`L, d ≥ 1`) and `16 * E < M`, `5 * M < 8 * (M - L - 2*E - L*d)` and `2 * M < 5 * M` (contradicting Fejér `< M/(4d)`). |

### Part 3 — Sections D1–D4 (Modulus, Persistent Gap & Dyadic Mask Tails)
| Theorem | Formal Statement Summary |
| :--- | :--- |
| `d1_route3a_gram_margin` | For `A ≥ 1`, `104*A + 1 ≤ 105*A < 256*A` (`(104A+1)/(128A^2) ≤ 105/(128A) < 2/A`). |
| `d1_persistent_gap_44` | Under `CLo - cLo ≤ 18`, `44 ≤ W - w` and `(w + 1 < -16 ∨ 16 < W)`. |
| `d3_child_mass_ratio` | `128 - 8 - 1 = 119` and `64 < 119` (`119/64 > 1`). |
| `d3_five_pow_lt_eight_pow` | `∀ u ≥ 1, 5^u < 2^(3*u)`. |
| `d4_obstruction_budget` | `4 + 1 + 8 = 13`, `6*13 + 178 = 256`, `6*13 < 256` (`1/64 + 1/256 + 1/32 = 13/256 < 1/6`). |
| `d4_seven_site_rounding_and_dyadic_tails` | `7*15 < 148 < 350`, `2048 < 15 * 2^29` (`2^{-29} < 15/2048`), and `22 * 2^35 < 2^40` (`22 * 2^{-40} < 2^{-35}`). |

## 4. Transitive `#print axioms` Audit

All 18 audited top-level exports in `ProtocolC/C1C9ArithmeticBounds.lean` depend strictly on a subset of `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms):

| Axioms | Audited Exports |
| :--- | :--- |
| `∅` (zero axioms) | `GaussInt.machin_gauss_identity`, `machin_pi_rational_bracket`, `split_mass_three_atoms_exceeds_one`, `d4_seven_site_rounding_and_dyadic_tails` |
| `{propext, Quot.sound}` | `b6_common_denom_scaling_iff`, `b6_bernstein_zero_slope_rejection`, `d1_persistent_gap_44`, `d3_five_pow_lt_eight_pow` |
| `{propext, Classical.choice, Quot.sound}` | `b6_quarter_gap_preserves_order`, `b6_bernstein_reserve_spending`, `b6_jensen_midpoint_excess`, `GaussInt.norm_mul`, `GaussInt.pow_u34_im_ne_zero`, `GaussInt.pow_u34_ne_five_pow`, `chebScaled_35_eq_gauss_re`, `c1_integer_psd_cover_rejection`, `c8_cauchy_algebraic_identity`, `c8_weighted_collision_contradiction` |

## 5. Hygiene & Portability Verification

- UTF-8 BOM check: `0` BOMs across `ProtocolC/C1C9ArithmeticBounds.lean` and `PC_C1C9_REPORT.md`.
- Hardcoded path check (URI links, hidden scratch directories, or absolute user paths): `0` hits across both deliverables.
- Prohibited construct scan (`sorry`, `native_decide`, `axiom `, `unsafe`, `implemented_by`, `extern`): `0` hits in `ProtocolC/C1C9ArithmeticBounds.lean`.
