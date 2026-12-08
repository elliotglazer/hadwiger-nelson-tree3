# Protocol C — Agent 1 (`PC-1`) Report: A1 Direct-Witness Decoder Soundness

## Summary

**Theorem 1.2 Part (1) (A1 Decoder Soundness)** is formally proved in Lean 4 (`leanprover/lean4:v4.30.0-rc2` + Mathlib `5450b53e5ddc75d46418fabb605edbf36bd0beb6`) in `ProtocolC/A1Decoder.lean` (namespace `ProtocolC.A1Decoder`, 1,622 lines, 50 declarations) with:

- **0 errors, 0 warnings**
- **0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms**
- **0 hardcoded paths**
- **Exact axiom footprint:** `[propext, Classical.choice, Quot.sound]`

## Build & Verification Results

| Check | Command | Result |
|---|---|---|
| Lake build | `lake build ProtocolC.A1Decoder` | `✔ [2814/2814] Built ProtocolC.A1Decoder (67s)`, exit `0` (total wall time `116.47s`, single-process Lean compile `76.63s`, peak Lean RAM `< 2,000 MB`) |
| Axioms (`a1_decoder_sound`) | `#print axioms ProtocolC.A1Decoder.a1_decoder_sound` | `[propext, Classical.choice, Quot.sound]` |
| Axioms (`a1_decoder_sound_explicit`) | `#print axioms ProtocolC.A1Decoder.a1_decoder_sound_explicit` | `[propext, Classical.choice, Quot.sound]` |

## Mathematical Faithfulness to Definition 1.1 & Theorem 1.2 Part (1)

1. **Literal Definition 1.1 Predicate (`I_sat u`):** Matches the pinned 12,934-symbol sentence $\exists u\, I(u)$ (SHA-256 `6f73d38e1d9caa5ccbcd4e9f24a03f38e90d9848925b2221c3935a4939514822`):
   - Gödel remainder coding `beta index val num stride` with modulus $1 + (\text{index} + 1)\cdot\text{stride}$.
   - Power tables `powerTable` certifying $T = (4H)^{10 m^4}$ with $128 H T < q$ and $5^n$.
   - $2n$ coordinate records with flat address map `addr m i j s = ((i * (m + 2)) + j) * 9 + s`, signed coefficients $c_j = p_j - b_j$ satisfying $|c_j| < H$, homogeneous Horner initialization $(0, 0, 1)$ at depth $m + 1$, downward recurrence $G_j = q G_{j+1}$ and $F_j = v F_{j+1} + c_j G_{j+1}$ at $v \in \{a_i, a_i + 2\}$, and strict sign change $F_0(a_i) < 0 < F_0(a_i + 2)$.
   - Universal base-5 coloring obstruction quantifier over `word < 5^n` asserting a monochromatic pair $v < w < n$ satisfying $|(a_v - a_w)^2 + (a_{n+v} - a_{n+w})^2 - q^2| < 32 H q$.
2. **Homogeneous Horner Identity (`horner_G_eq`, `horner_G_zero`, `horner_F_eq`, `horner_F_zero_eq_aeval`, `polyZ_sign_change`):** Proves $G_0 = q^{m+1}$ and $F_0(v) = q^m p_i(v / q)$, yielding $p_i(a_i / q) < 0 < p_i((a_i + 2) / q)$.
3. **IVT Root Existence (`exists_root_Ioo_of_sign_change`, `natDegree_pos_of_sign_change`, `isAlgebraic_of_int_root`):** Obtains $z_i \in (a_i/q, (a_i+2)/q)$ with `Polynomial.aeval z_i p_i = 0`, `1 ≤ p_i.natDegree ≤ m`, and `IsAlgebraic ℚ z_i` (note: non-constancy follows directly from the strict sign change, faithfully handling zero-padded lower-degree polynomials as in the witness encoding).
4. **Cauchy Root Bound over $\mathbb{C}$ (`cauchy_root_bound_complex`, `cauchy_root_bound_H_plus_one`, `cauchy_root_bound_real`):** Proves $\|w\| \le 1 + H / |\ell_i| \le H + 1$ for every complex root $w \in \mathbb{C}$ of $p_i$.
5. **Approximate Unit-Distance Error Bound (`approx_unit_distance_error`):** Proves $|e| = |(z_1 - z_2)^2 + (z_3 - z_4)^2 - 1| < 64 H / q < 1 / T$.
6. **Exact Unit Distance via Algebraic-Integer Norm Separation (`isIntegral_leadingCoeff_mul_root`, `exact_unit_distance_of_small_error`):** On $K = \mathbb{Q}(z_1) \sqcup \mathbb{Q}(z_2) \sqcup \mathbb{Q}(z_3) \sqcup \mathbb{Q}(z_4) \subseteq \mathbb{R}$ with $[K:\mathbb{Q}] \le m^4$ and $M = (\ell_1 \ell_2 \ell_3 \ell_4)^2 \le H^8$, proves $M e$ is integral over $\mathbb{Z}$, $|\operatorname{Nm}_{K/\mathbb{Q}}(M e)| \ge 1$ if $e \neq 0$, and $|\sigma(M e)| \le (4H)^{10}$ for all $[K:\mathbb{Q}]$ embeddings $\sigma : K \hookrightarrow \mathbb{C}$ via `Algebra.norm_eq_prod_embeddings`, forcing $e = 0$ identically.
7. **Primitive Minimal Polynomial Degree & Height Bounds (`poly_prod_linear_coeff_bound`, `exists_prim_minpoly_bounds`, `height_bound_lt_T`):** Constructs the unique positive-leading-coefficient primitive integer minimal polynomial $p_{\min,i} \in \mathbb{Z}[X]$ via `IsLocalization.integerNormalization` and `Polynomial.primPart`, applies Gauss's lemma (`Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast`) to prove $p_{\min,i} \mid p_i$ in $\mathbb{Z}[X]$, and uses complex root factorization (`Polynomial.Splits.eq_prod_roots`) + Cauchy's bound to prove $\deg(p_{\min,i}) = \deg(\mathrm{minpoly}\,\mathbb{Q}\,z_i) \le m < H < u$ and $\mathrm{ht}(p_{\min,i}) \le H(H+2)^m < T < q < u$.
8. **Exact 6-Chromatic Finite Unit-Distance Subgraph (`UnitDistanceGraph`, `HasProperColoring`, `base5_sum_lt`, `base5_digit_recover`, `digitSpec_eq_color`, `vertex_minimal_six_chromatic`, `a1_decoder_sound_explicit`, `a1_decoder_sound`):** Pulls back any proper 5-coloring to a base-5 word $< 5^n$ to refute 5-colorability of the decoded point set $V_0 \subset \mathbb{R}^2$, then extracts a vertex-minimal subset $V \subseteq V_0$ with $|V| \le n < u$, $\neg\,\mathrm{HasProperColoring}\,V\,5$, and $\mathrm{HasProperColoring}\,V\,6$.

## Complete Compiled Declaration List (`ProtocolC.A1Decoder`)

### Definitions (20)
1. `beta`
2. `powerTable`
3. `addr`
4. `hornerInit`
5. `hornerRec`
6. `hornerSign`
7. `coordSpec`
8. `digitSpec`
9. `nearbySpec`
10. `monoSpec`
11. `I_sat`
12. `UnitDistanceGraph`
13. `HasProperColoring`
14. `polyHeight`
15. `IsAlgebraicCoordBound`
16. `readCell`
17. `coeffZ`
18. `polyZ`
19. `hornerF`
20. `hornerG`

### Lemmas (28)
21. `beta_eq_readCell`
22. `beta_unique`
23. `powerTable_beta`
24. `powerTable_val`
25. `polyZ_coeff`
26. `polyZ_natDegree_le`
27. `horner_G_eq`
28. `horner_G_zero`
29. `horner_F_eq`
30. `horner_F_zero_eq_aeval`
31. `polyZ_coeff_abs_lt`
32. `polyZ_sign_change`
33. `exists_root_Ioo_of_sign_change`
34. `natDegree_pos_of_sign_change`
35. `isAlgebraic_of_int_root`
36. `cauchy_root_bound_complex`
37. `cauchy_root_bound_H_plus_one`
38. `cauchy_root_bound_real`
39. `approx_unit_distance_error`
40. `isIntegral_leadingCoeff_mul_root`
41. `exact_unit_distance_of_small_error`
42. `poly_prod_linear_coeff_bound`
43. `exists_prim_minpoly_bounds`
44. `height_bound_lt_T`
45. `base5_sum_lt`
46. `base5_digit_recover`
47. `digitSpec_eq_color`
48. `vertex_minimal_six_chromatic`

### Top-Level Theorems (2)
49. `a1_decoder_sound_explicit`
50. `a1_decoder_sound`
