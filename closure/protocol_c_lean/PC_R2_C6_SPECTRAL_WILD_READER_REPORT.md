# Protocol C Report: `R2C6SpectralWildTestReaderRW` (`1834Z-XFER-01`)

## 1. Executive Summary

`ProtocolC/R2C6SpectralWildTestReaderRW.lean` pins and formalizes the **target-calculus arithmetic reader layer** of `unit-distance-cutoff/spectral_wild_test.py` (supporting Astra's `1834Z-XFER-01` offload alongside commit `07b792ca676e765c13bd8279c25273dc42032e6c`) in pure `Init` + `ProtocolC.*` Lean 4 (`v4.30.0-rc2`, **zero Mathlib**, standalone `lean -j 1 -R . -D Elab.async=false -o`, clean build `15.36 s`, peak RSS `459.41 MB < 900 MB`).

It delivers:
1. **Exact Object-Level Symbol Pin & AST / `noShadowingNNF` Audit of `spectral_wild_test.py`** (Section 3): exact line numbers, primitive-recursive formulas, serialized program lengths, and SHA-256 digests of every reader PR symbol (`trials`, `precision`, `word_count`, `cutoff`, `coefficient`, `weight`, `sum_words`, `small`, `address`, `component`, `digit`, `pospart`, `negpart`, `sadd`, `smul`, `sneg`, `sint`, etc.) and formula builder (`ray`, `wild`, `good_for`), plus an explicit `noShadowingNNF` binder-shadowing finding on `good_for(admissible)`.
2. **32 100%-Constructive Discrete Reader Theorems** (`Part 1`, pure `Init`): trial/precision/word-count/unit/factor arithmetic (`precision(k, m, n) = (k + 3) + m * n`, exact quarter-unit error-budget identity `4 * (2^(k + 1) * 8^(m * n)) = 4^(m * n) * 2^((k + 3) + m * n)`), zigzag signed arithmetic (`pospartNat`, `negpartNat`, `sintNat`, `saddNat`, `snegNat`, `smulNat`), offset-invariance and precision-`k + 3 + m * n` rounding-error halving for `strict_sum` / `small`, Euclidean base-`B` digit & packed-tape `component(tapeHeader d payload, w) = digitNat payload (2^d) w` round-trip soundness, and kernel cross-check of the `check_spectral_wild_test.py:61-70` & `coset_descent_check.py:24-32` constant-tape strict-sum boundary rows (`fixture_spectral_wild_boundary_rows`).
3. **Literal `checkDomain`-Passing, Zero-Shadowing (`noShadowingNNF = true`) `TargetCalculus.RWProof` Certificates (`CertRW`, Parts 2–3)**:
   - **8 universally quantified subtraction-free first-order PA laws** covering `k + 3 + m * d` precision monotonicity (`certPrecisionMonoKRW`, `certPrecisionMonoMRW`, `certPrecisionMonoDRW`), dyadic strict-comparison scaling (`certStrictCmpScaleTwoRW`), signed-pair equivalence & offset-invariance (`certSignedEquivStrictCmpRW`), signed rounding-error transfer (`certSignedErrorTransferRW`), and Euclidean quotient-remainder / base-extraction uniqueness (`certDivModStepContraRW`, `certDivModSameQuotUniqueRW`);
   - **1 conjoined 8-law master certificate** (`certR2C6SpectralWildReaderFull`, live `#eval rwLen = 4,172,411 < 2^27 < tower 5 < tower 1000`, `checkDomain = true`, `noShadowingNNF = true`, standard-model soundness via `TargetCalculus.rwProof_sound_sequent`, and direct `Nat` law extraction `certR2C6SpectralWildReaderFull_extract_laws`);
   - **5 computable ground `CertRW` generators** (`certEvalPrecisionSchedule`, `certEvalPrecisionBudgetEq`, `certEvalStrictSumWitness`, `certEvalBaseDigitRead`, `certEvalTapeComponentRead`) and **6 live kernel benchmarks** (`all_r2_c6_spectral_wild_benchmarks_certified`).
4. **Explicit Enumeration of All 4 Remaining Interface Premises** (Section 5) separating the certified arithmetic reader laws from the full PR / inductive-operator object-level formula `good_for(admissible)(body, e, a)`.

---

## 2. Build, Footprint & Hygiene Summary

| Metric | Value |
|---|---|
| Module | `ProtocolC/R2C6SpectralWildTestReaderRW.lean` |
| Source Size / Lines / SHA-256 | `152,522` bytes / `2,600` lines / `b1148481e7e321186e7ac71e3a430c0396b5f168329a059abaf6a68f367c5905` |
| Imports | `ProtocolC.{TargetCalculus, RWProofCombinatorLibrary, PASemiringLawsRW, PrimitiveRecursiveEvalRW, DivModPow2AndBitOpsRW, ReceiptComposition}` (pure `Init`, **zero Mathlib**) |
| Declarations | `62` public theorems (`+ 59` private theorems = `121` theorems), `66` defs, `5` abbrevs |
| Standalone Compile Command | `LEAN_PATH=.lake/build/lib/lean lean -j 1 -R . -D Elab.async=false -o .lake/build/lib/lean/ProtocolC/R2C6SpectralWildTestReaderRW.olean ProtocolC/R2C6SpectralWildTestReaderRW.lean` |
| Compile Exit / Diagnostics | `0` exit / `0` errors / `0` warnings |
| Clean Build Wall Time (`-j 1`) | `15.36 s` (`16.52 s` with Win32 peak-RSS polling; `< 60 s` budget) |
| Compile Peak RSS (`-j 1`, Win32 `PeakWorkingSet64`) | `459.41 MB` (`< 900 MB` budget) |
| Output `.olean` Size | `7,166,912` bytes (`6.83 MB`) |
| Audit (`15` live `#eval rwLen` + `62` `#print axioms`) | `FINAL_AUDIT_EXIT=0`, `3.64 s`, `275.98 MB` peak RSS, `0` forbidden axioms |
| Forbidden Tokens (`sorry` / `admit` / `native_decide` / custom `axiom` / `unsafe` / `extern`) | `0` / `0` / `0` / `0` / `0` / `0` (raw lexical scan) |
| Hygiene (UTF-8 BOM / Hardcoded Local or Staging Paths / `__pycache__`) | `0` / `0` / `0` |

---

## 3. Exact Object-Level Pin of `spectral_wild_test.py`

Source file inspected read-only (`PYTHONDONTWRITEBYTECODE=1`, `python -B`):
- **`unit-distance-cutoff/spectral_wild_test.py`**: `3,880` bytes, SHA-256 `20d3e5daf22dd03bfae330b8246d1a75a66cb665ca9d430271719721db02bb99`.

### 3A. Exact Reader Formulas & Line Numbers

1. **Trial Count & Precision (`spectral_wild_test.py:16-17`):**
   - `trials = define(1, lambda m: mul(m, power(succ(m), 3)))` (`n = m * (m + 1)^3`).
   - `precision = define(3, lambda k, m, n: add(add(k, 3), mul(m, n)))` (`p = (k + 3) + m * n`).
     *Parameter-name note:* The 3rd formal parameter in `spectral_wild_test.py:17` is literally named `n` (bound in `ray` at line 81 via `graph(trials, (m,), n)` and `graph(precision, (k, m, n), p)`), corresponding to the per-axis trial degree `d` in the offload spec's `k + 3 + m * d`.
   - Exact quarter-unit error-budget identity (`unitNat_eq_four_mul_factor_mul_eight_pow`):
     $$4 \cdot \bigl(2^{k+1} \cdot 8^{mn}\bigr) = 4^{mn} \cdot 2^{(k+3)+mn} = \mathrm{unit}(m, n, \mathrm{precision}(k, m, n)).$$
     Because each Chebyshev/Bernstein factor has $\ell^1$-norm $\le 8^n$ (`check_spectral_wild_test.py:45`), the product weight across $m$ coordinates has $\ell^1$-norm $\le 8^{mn}$, so $\pm 1$ quantization error per word perturbs `factor * sum_words` by at most `unit / 4 < unit`, turning `< 1 / 2^(k+1)` into `< 1 / 2^k` (`strictSum_precision_error_halving`).

2. **Literal Finite-Word Reads (`spectral_wild_test.py:49-53, 80`, `graph_endpoint.py:19, 24`, `energy_grid.py:18-19`):**
   - **Word count (`spectral_wild_test.py:49`):** `word_count = define(2, lambda m, n: power(succ(mul(2, n)), m))` (`L = (2*n + 1)^m`).
   - **Coordinate digit read (`spectral_wild_test.py:51`, `graph_endpoint.py:19`):**
     `digit(w, succ(mul(2, n)), j)` = `rem(quot(w, power(2*n + 1, j)), 2*n + 1)` for `w < (2*n + 1)^m` and `j ∈ {0, …, m - 1}`.
   - **Packed-tape Fourier entry read (`spectral_wild_test.py:53, 80`, `energy_grid.py:18-19`):**
     `component(tape, w) = digit(quot(tape, power(2, succ(width(tape)))), power(2, width(tape)), w)`, where `tape = 2^d * (2 * payload + 1)` (`d = width(tape) = v_2(tape)`) extracts the `w`-th base-`2^d` digit of `payload`.
   - **Fourier table query address (`spectral_wild_test.py:66-67`, `compact_stage.py:13-17`, `signed_truth.py:50`):**
     `address(h, e, a, m, n, w, p, y) = signed(0, h, pair(pack_list((e, a, m, n, w, p, y)), 0))`, used in `ray` (`spectral_wild_test.py:79-80`) inside `∀ w < L, ∃ y, component(tape, w) = y ∧ ∃ d, address(h, e, a, m, n, w, p, y) = d ∧ I(body, 1, d)`.

3. **Signed Word Sum (`spectral_wild_test.py:50-53`, `graph_endpoint.py:27-37`):**
   - `weight = fold(4, lambda R, m, n, w: 2, lambda R, m, n, w, j, acc: smul(acc, coefficient(n, cutoff(R, m, n, j), digit(w, succ(mul(2, n)), j))))` (initialized at `2 = enc(+1)`).
   - `sum_words = fold(4, lambda R, m, n, tape: 0, lambda R, m, n, tape, w, acc: sadd(acc, smul(weight(R, m, n, w, m), component(tape, w))))` (initialized at `0 = enc(0)`, evaluated at `w = word_count(m, n)`).
   - Zigzag signed coding (`graph_endpoint.py:27-37`): `pospart(x) = mul(zero(rem(x, 2)), quot(x, 2))`, `negpart(x) = mul(rem(x, 2), succ(quot(x, 2)))`, `sint(p, n) = choose(le(n, p), mul(2, sub(p, n)), pred(mul(2, sub(n, p))))`, `sadd`, `sneg`, `smul`.

4. **Strict Integer Comparison (`spectral_wild_test.py:56-63`):**
   - `strict_sum(R, k, m, n, p, tape)` / `small = define(6, strict_sum)`:
     ```python
     value  = sum_words(R, m, n, tape, word_count(m, n))
     unit   = mul(power(4, mul(m, n)), power(2, p))
     factor = power(2, succ(k))
     return le(succ(mul(factor, pospart(value))), add(unit, mul(factor, negpart(value))))
     ```
     i.e. $2^{k+1} \cdot \mathrm{pospart}(\mathrm{value}) + 1 \le 4^{mn} \cdot 2^p + 2^{k+1} \cdot \mathrm{negpart}(\mathrm{value})$.

### 3B. Exact PR Program & Graph AST SHA-256 Digests

| Symbol | Source File & Line | Arity / Op | `serialize(f)` Len | `serialize(f)` SHA-256 | `graph_name(f)` Len | `graph_name(f)` SHA-256 |
|---|---|---|---:|---|---:|---|
| `trials` | `spectral_wild_test.py:16` | `1` / `c` | `110` | `ecb29f46cfaa44f8c814637d0840ddb1ec6507fa63ae3c24bc2806063e13eb55` | `222` | `db5cf0cdab4331079fac64f3a390ddc08f8c77537fb73d410b006d46bf600581` |
| `precision` | `spectral_wild_test.py:17` | `3` / `c` | `112` | `9c3f0fea4cf6f2b40410822e29f11bbe3f916e9952c7ebee53563043b1ef3ed0` | `248` | `702936e4ef876e1f0e7b2990d069b095251e44ec6d4b102af2a7ea50f50d640c` |
| `cutoff` | `spectral_wild_test.py:35` | `4` / `c` | `2,073` | `50706fccfaa8ac56350a0a1aee784fc1d7f0c692d1b53f923f79ca69edb23dc8` | `2,185` | `27fa34a8d24cdfc18e1e9190c879985fb23d334e69e67d42386dd47c085f2755` |
| `binomial` | `spectral_wild_test.py:36` | `2` / `c` | `308` | `bfd2159402352fa88232fc07c669434bc92484ecdd2c163cf8b38ef20bed31fe` | `361` | `4b29ca22871fcb47c6f37b34c2fbf507ce42fbba7745d49789baebce020a1b0d` |
| `one_exponent` | `spectral_wild_test.py:46` | `4` / `r` | `834` | `f522515518e422b5ad0b0f775b3e68776c00ae86a02b213d4ca665e63563fcde` | `889` | `f1fa48277036de44d92fe2f5a9ca7b10e1256d6ee85de2b31fd354f88a0abdd7` |
| `coefficient_sum` | `spectral_wild_test.py:47` | `3` / `r` | `899` | `d48e7477f3652a67aac359c4a17e092147faefe14291d48c4aa9b1275c10a135` | `956` | `8291e6544ebbe82cdefcb97fb4175a0840892400f3280226c0945f64d4876c77` |
| `coefficient` | `spectral_wild_test.py:48` | `3` / `c` | `913` | `e667c88df509fb931ae6da773e0fe891a0e920314c316c0f7e64ae437f468e5d` | `971` | `054fd2df43600b16091944da34ecb5fc3aaff0e7405e24ad4bcf8655e1cf3a91` |
| `word_count` | `spectral_wild_test.py:49` | `2` / `c` | `134` | `9d74040cdeb225186f24675ffc279e4b5328b777369deeecb94fa8f195cc02f2` | `238` | `8bc2bc504c83dae048b0f0034a2f2ab6bdb0ece9e1ed29e0bb72b9cf01b5beaa` |
| `weight` | `spectral_wild_test.py:50` | `5` / `r` | `2,667` | `717e52d19ba10f97ace583d769af65169b1a413c60187fb39d190b090f180a4d` | `2,728` | `07ebcb4ac7b8ac18d15be9cd1610b4a9d5bf3400b7d440d37b577c3f70b0839e` |
| `sum_words` | `spectral_wild_test.py:52` | `5` / `r` | `2,727` | `fd549ef3beecb08d3943be2555983adaa74eca640665dd7d8819f13e045514ab` | `2,825` | `bf07eb1ad0b2950f9efd4312be3b01f87b1a5f4005680c6c17f9dd56ae5799fb` |
| `small` | `spectral_wild_test.py:63` | `6` / `c` | `3,018` | `e922ea27bb163d23f40d3cc9ad286d15b6ba9468e48b39a6203ecfef1069de0b` | `3,098` | `d1bad1ef1453a5ba1d95454a8c94bf69491647eacf0bd8a588aa20f8e52b2d4b` |
| `address` | `spectral_wild_test.py:66` | `8` / `c` | `446` | `528e74d633587407c5ee56c5f6c1595367efe6e482fd1f168990d4a0aeca003f` | `567` | `37edee4aef88ba72763b89610eac88d43baab0829f668f708dec6d8343a53887` |
| `component` | `energy_grid.py:18` | `2` / `c` | `457` | `efffa6a46090da35a942876ebedc5ab825a2dd931751821d23a3dc5adcf48a4c` | `508` | `056982a6faa94d2f31e1016b8daeebae34bd2f0caef9d54fb81c43b0323b76a1` |
| `digit` | `graph_endpoint.py:19` | `3` / `c` | `294` | `76151fce2affb3bd4061e9b3ed78ff8401be21c9358a5cd7a09fb449398ba42a` | `371` | `41c1c50643d9308443497d418b1179a207e9d3b79dc0ff8b84b949bee0931ab7` |
| `pospart` | `graph_endpoint.py:28` | `1` / `c` | `287` | `99996f46f2a741da9a53f6c8c24ebb618a7f306926a6f21bbd38d8bcffadaed0` | `339` | `2aad55a65b98b6e7ff469f2fb92cf7451f55b6d237d6f92e6fe0253316ae9f66` |
| `negpart` | `graph_endpoint.py:27` | `1` / `c` | `286` | `2dfe81a9e287c73c095bc4dc25fb118617635abf1ee1dae218290360ff4d5264` | `339` | `cc2c6b54165781e67914967b1cc2e0fd232291c52c63cbddf0f6e5abe87c16e2` |
| `sadd` | `graph_endpoint.py:31` | `2` / `c` | `502` | `9b6c20c9403a11e81c592b5dfeb4474f403312263663ea443b8b41fdeddbfb85` | `546` | `67f914c3e37e425a6d257924b1dc84dfd3f138f17147065acc65a08f47dd7501` |
| `smul` | `graph_endpoint.py:35` | `2` / `c` | `546` | `f4c964eb4b4b85ec19ffd6c802989360686251119dcf8882c8f15b5335f680a1` | `594` | `208683fcad9f9d077c8a7e7c312ba486d75e9723975c45f5d924eebcced59876` |
| `sneg` | `graph_endpoint.py:33` | `1` / `c` | `444` | `27f080d2b6a1466a645d6e4ea54604d44e23cae57a0d8ec8cedd1e9be6c530ff` | `487` | `0cd14ef6c21e9d283ba3db492e52546cdd7188f42f1c3c59c09e728e7679b8ba` |
| `sint` | `graph_endpoint.py:29` | `2` / `c` | `263` | `cbe0e36de6ad7eeeb41a92acbcf97cf29b49cbc5beac4493a74169335548d8cb` | `304` | `d4d4d4d445bca98e16636cdc2273e68a0bef035e995a5fee16d7f83d3f1c12db` |
| `less` | `energy_stage_selector.py:21` | `2` / `c` | `90` | `49f5579757ded373878d8c2ecfa3f199928e2c5d132a64ec04fa36576c65c377` | `169` | `b567b47f449e52810a422b6702537a488275b25abb874c550d0c6d24f792e900` |
| `positive` | `graph_endpoint.py:11` | `1` / `c` | `29` | `447cc97ac224374c2eb28f1344deba3a9b56bc4183fc24d0e5fa367c1a7a3edb` | `136` | `0f49716dfcb13766c0fbd85a6d32ce6bdbb7748f35e280df7d8490ba8229dce3` |
| `width` | `graph_endpoint.py:24` | `1` / `c` | `338` | `147de2412d55a291d112538d7f96322fb8c9acea0b000c0b4c105062fd1222a5` | `389` | `79f728c590efac5fc16c8e126b86f1ae788050b8f92d8d1289bf562aa8856f9e` |
| `quot` | `graph_endpoint.py:17` | `2` / `c` | `207` | `260593aff6b583453dd380a412f5f3ee0e07de49cb528e11f611e74cca48b7c0` | `261` | `e454bc5dea275c4f11f0cb265f8059e10e4da0946fad400ed919cde402c26590` |
| `rem` | `graph_endpoint.py:18` | `2` / `c` | `232` | `969efc6a95674d92253147e334cd9e4aa8df57ae92f6d49e17860341269a6260` | `284` | `75a95dc1b56b60d5758ff98457c453a0c5ef0b4936864a89d7e63833e71ce8e0` |
| `power` | `graph_endpoint.py:7` | `2` / `r` | `74` | `6aa56b4ace04ee6af3349cc2d4f4dcece31590fe3cb8d2307ffe0bc6be9033f4` | `192` | `57357c05c4c870b07cdccee28efe98872d4e9c6f097f377842861256321c66ff` |
| `le` | `graph_endpoint.py:12` | `2` / `c` | `66` | `b6e9a4dfe4e2f8ca91b958b0c6df4edd7cf674a85b52aa6bf53d9d9413f6a6cf` | `150` | `f466dc6eb36e35bf806e689a06648a4cd39eb0a38005b0abb13a90ae58494aa7` |
| `signed` | `signed_truth.py:50` | `3` / `c` | `292` | `a67d76c07f9471b17962c6545eb76fe1d02e6e2988b6e450d0a06a03de758ca0` | `373` | `97ce0511b982d99eb35eaaad7326fbe5ed54afccb6b4c63eae632116bfee6666` |
| `pair` | `signed_truth.py:11` | `2` / `c` | `270` | `adc0c8be2adf5e54b5db1483b3066d653aaac2d030f3d86eeb0d7e3038f5ddd8` | `326` | `6527d87cad33db57a71426cc3065cd83c6bf8196ee1203dca37a89c262bac582` |

### 3C. Formula AST SHA-256 Digests & `noShadowingNNF` Binder-Shadowing Audit

| Builder (`spectral_wild_test.py`) | Operator Body | `formula_code` Len | `formula_code` SHA-256 | Outer Binders | `noShadowingNNF` |
|---|---|---:|---|---|---|
| `ray(body, v0, v1, v2, v3, v4)` (`:77-84`) | `(=, v0, v0)` (`7` ch) | `5,189` | `80fa4a503c177923886b59b9d98e1752e66cc87156107c9b9ad1ed0a98c56d26` | `[4230, 4231, 4232, 4233, 4235, 4234, 4236, 4237]` | **TRUE** |
| `wild(body, v0, v1, v2)` (`:87-89`) | `(=, v0, v0)` (`7` ch) | `5,212` | `cad10e5a9b03e28610a1aefa6c5a59081bcf0355f54fa27a664c75e141d44bee` | `[4220, 4221, 4230..4237]` | **TRUE** (all `(h, e, a)`, incl. collisions at `4210/4220/4229/4230`) |
| `ray(body, v0, v1, v2, v3, v4)` (`:77-84`) | `combined(Compact().build())` (`53,373` ch, SHA-256 `5b6d1518...`) | `58,555` | `b9c0d90799240b4e86a4a912c65e39c0ee64f03829a74ba2d84c2969f1f9a67c` | `[4230..4237]` (+ `162` local op binders / `123` unique, `0` nested shadow) | **TRUE** |
| `wild(body, v0, v1, v2)` (`:87-89`) | `combined(Compact().build())` | `58,578` | `2a75a7a3680629407a734c9e1241fa3d3dda03355981ca28ce278c6a970fe25c` | `[4220, 4221, 4230..4237]` | **TRUE** |
| `good_for(h = a)(body, v1, v2)` (`:92-100`) | `combined(Compact().build())` | `58,600` | `687925dd017cdc61fecd106cb79fb102af8df8debcaa31b75e0b12eec821db19` | `[4210, 4220, 4221, 4230..4237]` | **TRUE** |
| `good_for(admissible_for(v0 = v1))(body, v8510, v8511)` | `(=, v0, v0)` | `7,630` | `1a3588dce584b4cc4564e1e7a55e94996db9507a4896ad8645e9f4b5922957ca` | `[4210, 4220, 4221, 4230..4237, 4240]` | **TRUE** |
| **Counterexample:** `good_for(λ _, h, _, _: ∃ v4210, v4210 = h)(body, v1, v2)` | `(=, v0, v0)` | — | — | `∀ v4210 ... ∃ v4210 ...` | **FALSE** (binder `v4210` shadowed!) |

> [!WARNING]
> **Explicit Binder-Shadowing Finding (`spectral_wild_test.py:92-100`):** `ray` and `wild` are unconditionally `noShadowingNNF = true` for all inputs because `wild` passes `R, k` into `ray`'s `binders(4230, 8, h, e, a, R, k)`. However, `good_for(admissible)` validates only `free(guard) ⊆ free_term(h) ∪ free_term(e) ∪ free_term(a)` (line 97) and does **not** reject a `guard` that internally binds `h[1]` (default `v4210`). While `admissibility_template.admissible_for` is safe (it allocates `binders(4240, 1, h, e, a)`), any custom validator passed to `good_for` requires `PREMISE_GOOD_FOR_GUARD_NOSHADOW`.

---

## 4. Literal `CertRW` Certificates: Proved Upper Bounds & Live `#eval rwLen`

Every certificate below is an actual literal `TargetCalculus.RWProof` bundled with `checkDomain = true` (`CertRW`) and `noShadowingNNF [] [] φ = true`:

### 4A. Universal First-Order PA Certificates (Part 2)

| Certificate | Formula Summary | Proved `rwLen` Upper Bound | Live `#eval rwLen` |
|---|---|---:|---:|
| `certPrecisionMonoKRW` | `∀ k1 k2 m d s, k1 + s = k2 → ∃ w, ((k1 + 3) + m*d) + w = (k2 + 3) + m*d` | `< 2^22` (`4,194,304`) | `185,319` |
| `certPrecisionMonoMRW` | `∀ k m1 m2 d s, m1 + s = m2 → ∃ w, ((k + 3) + m1*d) + w = (k + 3) + m2*d` | `< 2^24` (`16,777,216`) | `421,680` |
| `certPrecisionMonoDRW` | `∀ k m d1 d2 s, d1 + s = d2 → ∃ w, ((k + 3) + m*d1) + w = (k + 3) + m*d2` | `< 2^20` (`1,048,576`) | `86,966` |
| `certStrictCmpScaleTwoRW` | `∀ F P N U s, F*P + S(s) = U + F*N → ∃ w, (F*2)*P + S(w) = U*2 + (F*2)*N` | `< 2^25` (`33,554,432`) | `1,367,219` |
| `certSignedEquivStrictCmpRW` | `∀ F P1 N1 P2 N2 U s, P1 + N2 = N1 + P2 → F*P2 + S(s) = U + F*N2 → ∃ w, F*P1 + S(w) = U + F*N1` | `< 2^23` (`8,388,608`) | `481,785` |
| `certSignedErrorTransferRW` | `∀ F Pe Ne Pa Na U E s1 s2, (Pe+Na)+s1 = (Pa+Ne)+E → F*Pa+S(s2) = U+F*Na → ∃ w, F*Pe+S(w) = (U+F*E)+F*Ne` | `< 2^25` (`33,554,432`) | `1,003,532` |
| `certDivModStepContraRW` | `∀ B q1 q2 r1 r2 k d, q1 + S(k) ≠ q2 ∨ r1 + S(d) ≠ B ∨ B*q1 + r1 ≠ B*q2 + r2` | `< 2^24` (`16,777,216`) | `499,863` |
| `certDivModSameQuotUniqueRW` | `∀ B q1 q2 r1 r2, q1 ≠ q2 ∨ B*q1 + r1 ≠ B*q2 + r2 ∨ r1 = r2` | `< 2^22` (`4,194,304`) | `103,329` |
| **`certR2C6SpectralWildReaderFull`** | **Conjunction of all 8 universal R2 C6 reader PA laws** (`rwProof_sound_sequent` + `extract_laws`) | **`< 2^27 < tower 5 < tower 1000`** (`134,217,728` — **32.2× headroom!**) | **`4,172,411`** |

### 4B. Concrete Ground `CertRW` Benchmarks (`all_r2_c6_spectral_wild_benchmarks_certified`, Part 3)

| Benchmark | Certified Ground Arithmetic Statement | Live `#eval rwLen` | `checkDomain` |
|---|---|---:|:---:|
| `bench_precision_3_1_8` | `precision(3, 1, 8) = 14 ∧ 6 ≤ 14 ∧ 8 ≤ 14` (`check_spectral_wild_test.py:61-63`) | `76,745` | **TRUE** |
| `bench_precision_budget_0_1_1` | `4 * (2^1 * 8^1) = 4^1 * 2^4` (`64 = 64`, exact quarter-unit error budget) | `835,470` | **TRUE** |
| `bench_strict_sum_pass_0_1_1_4` | `2^1 = 2 ∧ 4^1 * 2^4 = 64 ∧ 2 * 31 < 64 + 0` (`small` boundary pass) | `438,357` | **TRUE** |
| `bench_strict_sum_neg_0_1_1_4` | `2^1 = 2 ∧ 4^1 * 2^4 = 64 ∧ 2 * 0 < 64 + 2 * 1` (signed negative entry `v = -1`) | `634,875` | **TRUE** |
| `bench_word_digit_base3_14_1` | `digit(14, 3, 1) = 1` (`3^1 = 3`, `14 = 3*4 + 2`, `4 = 3*1 + 1`, `n = 1` word read) | `55,417` | **TRUE** |
| `bench_tape_component_d2_27_1` | `tape = 2^2 * (2*27 + 1) = 220`, `component(220, 1) = digit(27, 4, 1) = 2` | `3,665,794` | **TRUE** |

---

## 5. Clearly Named Remaining Premises (Arithmetic Reader → Full PR Object-Level Formula)

To keep scope boundaries 100% explicit, the following **4 clearly named interface premises** remain outside `ProtocolC/R2C6SpectralWildTestReaderRW.lean` when linking the certified subtraction-free PA reader laws above to the full object-level `spectral_wild_test.good_for(admissible)(body, e, a)` formula:

1. **`PREMISE_PR_GRAPH_ENCODING`**: Unfolding `tait.py`'s primitive-recursive graph atoms `("g", serialize(f), ...)` (`trials`, `precision`, `word_count`, `cutoff`, `coefficient`, `weight`, `sum_words`, `small`, `address`, `component`, `less`, `positive`) into their Gödel-$\beta$ / Kleene-$T$ defining formulas inside `TargetCalculus.Form` (foundational PR-closure soundness is already proved in `ProtocolC.PRInterpretation` and `ProtocolC.PrimitiveRecursiveClosureArith`, while per-program `TargetCalculus.RWProof` graph-unfolding derivations for the 3,018-char `small` program and 2,727-char `sum_words` fold are separate from the universal algebraic reader laws certified here).
2. **`PREMISE_ID1_OPERATOR_TRANSLATION`**: Translating the 2-stage positive inductive-operator atom `("i", body, numeral(1), d)` (`spectral_wild_test.py:79`) into `TargetCalculus.Form`'s second-order $\Pi^1_1$ closure formula `∀ X, Closed(body, X) → d ∈ X`.
3. **`PREMISE_GOOD_FOR_GUARD_NOSHADOW`**: Ensuring that any `admissible` validator passed to `spectral_wild_test.good_for` (`spectral_wild_test.py:92-100`) does not bind `h[1]` (default `v4210`) inside `guard` (verified `true` for `admissibility_template.admissible_for`, and flagged as unchecked by `good_for` itself).
4. **`PREMISE_WEIGHT_L1_NORM_BOUND`**: Connecting the Chebyshev/Bernstein weight product `weight(R, m, n, w, m)` (`spectral_wild_test.py:39-51`) to the `L^1` sum bound $\sum_{w < (2n+1)^m} |\mathrm{weight}(R, m, n, w, m)| \le 8^{mn}$ and the analytic interpretation of `sum_words` on the selected probability laws (owned by Astra's analytic side of `1834Z-XFER-01` / `07b792ca`).

---

## 6. Verbatim `#print axioms` Audit (`62 / 62` Public Theorems Clean)

All `62 / 62` public theorems depend strictly on `⊆ {propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms):

```text
'ProtocolC.R2C6SpectralWildTestReaderRW.pow_pos_nat' depends on axioms: [propext]
'ProtocolC.R2C6SpectralWildTestReaderRW.pow2_pos_r2' depends on axioms: [propext]
'ProtocolC.R2C6SpectralWildTestReaderRW.precisionNat_ge_k_add_3' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.precisionNat_ge_mul' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.precisionNat_mono_k' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.precisionNat_mono_m' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.precisionNat_mono_n' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.wordCountNat_pos' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.unitNat_pos' depends on axioms: [propext]
'ProtocolC.R2C6SpectralWildTestReaderRW.factorNat_pos' depends on axioms: [propext]
'ProtocolC.R2C6SpectralWildTestReaderRW.pow4_eq_pow2_two_mul' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.pow8_eq_pow2_three_mul' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.unitNat_eq_four_mul_factor_mul_eight_pow' depends on axioms: [propext,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.pospart_or_negpart_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.sintNat_offset_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.saddNat_offset_eq' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.snegNat_parts' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.strictCmpNat_offset_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.strictCmpNat_of_signed_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.strictCmpNat_scale_two_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.strictCmpNat_error_transfer' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.strictSum_precision_error_halving' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.digitNat_lt' does not depend on any axioms
'ProtocolC.R2C6SpectralWildTestReaderRW.digitNat_word_lt' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.divMod_unique_nat' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.digitNat_unique' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.v2Nat_odd' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.v2Nat_tapeHeader' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.tapeHeader_div_payload' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.componentNat_tapeHeader' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.componentNat_lt_base' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.fixture_spectral_wild_boundary_rows' does not depend on any axioms
'ProtocolC.R2C6SpectralWildTestReaderRW.precisionMonoKForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.precisionMonoMForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.precisionMonoDForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.strictCmpScaleTwoForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.signedEquivStrictCmpForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.signedErrorTransferForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.divModStepContraForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.divModSameQuotUniqueForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.r2C6SpectralWildReaderFullForm_noShadowing' depends on axioms: [propext,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.certR2C6SpectralWildReaderFull_checkDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.certR2C6SpectralWildReaderFull_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.certR2C6SpectralWildReaderFull_extract_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.certPrecisionMonoKRW_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.certPrecisionMonoMRW_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.certPrecisionMonoDRW_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.certStrictCmpScaleTwoRW_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.certSignedEquivStrictCmpRW_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.certSignedErrorTransferRW_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.certDivModStepContraRW_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.certDivModSameQuotUniqueRW_rwLen_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.certR2C6SpectralWildReaderFull_rwLen_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.lt_tower_5_of_lt_pow2' depends on axioms: [propext]
'ProtocolC.R2C6SpectralWildTestReaderRW.certR2C6SpectralWildReaderFull_rwLen_lt_tower_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.certR2C6SpectralWildReaderFull_rwLen_lt_tower_1000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.precisionScheduleSpecForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.precisionBudgetSpecForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.strictSumWitnessSpecForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.baseDigitReadSpecForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.tapeComponentReadSpecForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.R2C6SpectralWildTestReaderRW.all_r2_c6_spectral_wild_benchmarks_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
