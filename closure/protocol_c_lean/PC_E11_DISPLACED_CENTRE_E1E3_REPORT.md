# Protocol C (`1834Z-XFER-01`): E11 Displaced-Centre Global E1/E3 Implication on a Single Limiting Colouring — Object-Formula Consumer, Literal `CertRW` Prices & Exact First Missing Source Premise

## 1. Executive Summary

This report audits the **displaced-centre global E1/E3 implication on a single limiting colouring** across the E11 object-formula consumer pipeline (`487ca603` / `79e37ba0` / `a960a967` / `08ae60bf` / `77d06a7a`) and the Lean E11 formalizations through `37791c4d`, `09e2253e`, and `18cd31ca`..`4c3cd63f`, and formalizes the literal `TargetCalculus.RWProof` (`CertRW`) consumer & arithmetic obligations in [`ProtocolC/E11DisplacedCentreGlobalE1E3RW.lean`](ProtocolC/E11DisplacedCentreGlobalE1E3RW.lean).

1. **Exact First Missing Source Premise (`PREM-E1-GLOBAL-PROPER-RIGIDITY`):**
   The current E11 object-calculus translation **lacks global E1 off-null translation-invariant unit-distance properness on the single limiting colouring `c`** (`E2SpatialMeasure.fromMasks` / `Tree3E1SelectedProper.selectedProper`: `∃ Z₀, vol(Z₀) = 0 ∧ ∀ p ∉ Z₀, ∀ q ∉ Z₀, unitPair p q → c p ≠ c q`), instantiated along displaced 4-step unit walks `q → q+a → q+b → q+d → q+h` inside open binary side strips `S` (`Tree3E11SpatialRigidity.fixed_shift` → `Tree3E11PureSideStrips.pure_sector` → `Tree3E11SpatialEndpoint.pure_sector_to_state` → `LocalRigidity P v` → `vol(absent) = 0 ≤ 2^-35`), together with the finite-stage-to-limit bridge from `08ae60bf`/`77d06a7a` into the good-translation cover gate **`487ca603` `hyp[5]` (AST node `451`)**.
   - Even after `18cd31ca`..`4c3cd63f`'s two-centre physical mixed-window supply (`Tree3E11D4FiniteContactTransport.fixed`, `Tree3E11D4CommonSumPatch.overlap_`, `Tree3E11D4PhysicalMixedWindow.mixed`, `Tree3E11D4MixedWindowLaw.physical`, `Tree3E11D4MixedPhysicalNames.charged`) and kernel verification of all `221/221` active D4 guards inside `08ae60bf`'s `789`-guard open bank (`E11_PHASE19_ACTIVE_D4_GUARDS.md`), five independent semantic obstructions prove that no finite-stage single-crop witness, fixed-centre `Original 0 C`, or spindle-only 11-edge properness (`79e37ba0` `arm[4].rhs[2]`, AST node `1005`) can close `487ca603` `hyp[5]`.
2. **Literal `CertRW` Consumer Portfolio (`ProtocolC/E11DisplacedCentreGlobalE1E3RW.lean`):**
   - Formalizes **11** literal `checkDomain`-certified, zero-shadowing (`noShadowingNNF [] [] = true`) `TargetCalculus.RWProof` certificates (4 pure first-order consumer/pigeonhole laws + 7 shared-`ringCtx` PA arithmetic laws covering the `1/18` vs `2^-35` sector-miss contradiction, `badPairs ≤ 74/2^40`, selected-roster `< 2^-18`, finite-spindle `< 2^-18`, universal `2^40`-cleared two-centre `ContactBudget.bound`, `ContactBudget.affordable`, and universal Markov margin contradiction), conjoined into a single master certificate `certE11DisplacedCentreE1E3Full` discharging `ringCtx` **once**.
   - **Live `#eval rwLen`:** `32,121,509` (`< 2^25 = 33,554,432 < tower 5`), with `nnfLen = 2,577`, `noShadowingNNF [] [] = true`, `checkDomain` proved, `rwProof_sound_sequent` soundness + direct `Nat` extraction proved, and `certE11DisplacedCentreE1E3Full_rwLen_decomp` + `pow2_25_lt_tower5` proved algebraically.
   - **Standalone Lean 4 (`v4.30.0-rc2`, pure `Init` + `ProtocolC.{D4AndE11BudgetInequalitiesRW, ReceiptComposition}`, ZERO Mathlib):**
     - `EXIT = 0`, `0` errors, `0` warnings
     - Wall time: **`13.62 s`** (`< 60 s`)
     - Peak RSS: **`889.6 MB`** (`< 900 MB`)
     - `.olean` size: **`4,218,904` bytes** (`4.02 MB`)
     - `#print axioms`: strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`, `0` `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`, `0` custom axioms).

---

## 2. Exact Object-Formula Consumer Mapping (`487ca603` / `79e37ba0` / `a960a967` ← `08ae60bf` + `77d06a7a`)

### 2.1 Downstream Spindle-Placement Consumer Chain

| Artifact / Script | SHA-256 Prefix | Size / Structure | Exact Role in Displaced-Centre E1/E3 Consumer |
|---|---|---|---|
| `tree3-e11-same-path-placement-public.json` | `487ca603` | `1,457` AST nodes; `6` outer universal vars `[V0, V1, V12, v30, V86, V90]`; `8` hyps; concl `0 = 1`; provisional `< 2^554` (`691,789` sequents) | Top-level placement consumer. Consumes `tree3-e11-placement-literals-head.json` (`f0c9c84c`) and `cutoff-e11-good-translation` (`aca23575`, encoded at `hyp[3..6]` = AST nodes `430, 444, 451, 474`). |
| **`487ca603` `hyp[5]`** | AST node **`451`** | `¬∃ v3153. (1, v3153) ∈ V86 [data]` | **Exact active cover gate.** Encodes that the total bad-cover area on `V90 (rects)` is `< 2^-18` (`translationSquare` area), yielding a good translation avoiding all bad sectors/pairs. |
| `tree3-e11-same-path-placement-geometry.json` | `79e37ba0` | `1,022` AST nodes (root `1021`): `∀ V58 (path_law @ 43) → ∃ V13, V3, V4, V5, V6, V7, V8. (arm[0] ∧ … ∧ arm[4])` | Single surviving geometric premise of `487ca603`: `arm[0]` (node `294`, 7 `cut_pairs`), `arm[1]` (node `363`, 7 opposite-sector polarity flags on `V7 (B)`), `arm[2]` (node `633`, 28 avoidance arrows into `covered(V58, V90, 0..13)`), `arm[3]` (node `684`, 11 spindle unit edges in `V8 (L)`), `arm[4]` (node `1009`, `∀ V2. defn(V2) → presence @ 780 ∧ exclusion @ 867 ∧ proper @ 1005`). |
| `bind_79e37ba0_to_upstream_hxc.py` | `a960a967` | Eliminates `V13`, `V8`, and `∀ V2` | Comprehends `V8` to **only** the 11 Moser spindle edges, collapsing `79e37ba0` `arm[4].rhs[2]` (node `1005`) to `phys_proper_11`. |
| `tree3_e11_placement_palette_failures.py` + `tree3_e11_rescaled_palette_price.py` | `< 2^656` provisional | Comprehends `V5 (N)` and `V4 (E)` directly from `V22 (raw)` and `V7 (B)` | Makes `arm[4].rhs[0]` (`presence`, node `780`) and `arm[4].rhs[1]` (`exclusion`, node `867`) tautological and pushes **100% of the analytic E1/E3 burden** into `487ca603` `hyp[5]` (AST node `451`), which requires `vol(absent) ≤ 2^-35` and `vol(pairFailure) ≤ 10/2^40` (giving `badPairs ≤ 74/2^40`, hence `7*(2^-21 + 169*74/2^40) < 2^-18` in `Tree3E11SelectedSectorDigits.namedTranslatedRoster` and `7*169*74/2^40 + 11*2^-24 < 2^-18` in `Tree3E11D4ScheduledSpindleTest`). |

### 2.2 Upstream Finite-Stage Supplier (`08ae60bf` + `77d06a7a`, Synced Through `18cd31ca`..`4c3cd63f`)

| Artifact / Report | SHA-256 Prefix | Size / Structure | What It Supplies vs. What It Does NOT Supply |
|---|---|---|---|
| `cutoff-e11-d4-packing-residue-flat-coordinate-rows-head.json` | `08ae60bf` | `37,484` AST nodes; `789` `V0` raster guards + `578` `V3` packing clauses | Supplies finite-stage rational-lattice properness `cutoff-e11-d4-scheduled-proper` (`G(proper, (n, D, w, cells(n, D)), 1)`) and consecutive-stage discrepancy (`3d5fab9b`: `2^(n+1)*c + 1 ≤ D^2`). `4c3cd63f` (`E11_PHASE19_ACTIVE_D4_GUARDS.md`) kernel-verifies all `221/221` active D4 guards lie verbatim inside `08ae60bf`'s `789`-guard open bank at `0` unshared RW cost change via `D4E11FlatLiteral.liftBank` (noting the single known `V2` shadow at raw node `30253` in the post-bank formula). **Does NOT supply** off-null continuum unit-distance properness of a single limiting colouring `c`. |
| `cutoff-e11-first-mark-phase10-weighted-mean-tent-queries-head.json` | `77d06a7a` | `9,478` AST nodes; `55/55` `V3` clauses; `30` existentially built objects from `V31, V34` | Supplies finite-stage weighted-mean tent/sector query rows and `V31`/`V34` schedule data. **Does NOT bind** into `487ca603` `hyp[5]` (`V86`, node `451`) or discharge `vol(absent) ≤ 2^-35` on a single limiting colouring. |

---

## 3. Zero-Defensiveness Diagnosis: Exact First Missing Source Premise

### 3.1 Exact Premise Statement (`PREM-E1-GLOBAL-PROPER-RIGIDITY`)

> **First Missing Source Premise:** Global E1 off-null unit-distance properness of the **single limiting colouring `c`** (`E2SpatialMeasure.fromMasks` / `Tree3E1SelectedProper.selectedProper`: `∃ Z₀, vol(Z₀) = 0 ∧ ∀ p ∉ Z₀, ∀ q ∉ Z₀, unitPair p q → c p ≠ c q`), usable along **displaced 4-step unit walks** `q → q+a → q+b → q+d → q+h` inside open binary side strips `S` (`Tree3E11SpatialRigidity.fixed_shift` → `Tree3E11PureSideStrips.pure_sector` → `Tree3E11SpatialEndpoint.pure_sector_to_state` → `LocalRigidity P v` → `vol(absent) = 0 ≤ 2^-35`), together with its object-calculus bridge from `08ae60bf`/`77d06a7a` into **`487ca603` `hyp[5]` (AST node `451`)**.

### 3.2 Why Every Weaker Premise Fails: Five Sharp Semantic Obstructions (`37791c4d` .. `4c3cd63f`)

The Lean files through `4c3cd63f` already isolate five sharp obstructions proving that `PREM-E1-GLOBAL-PROPER-RIGIDITY` is the **exact first** missing premise — neither finite-stage properness, nor 11-edge spindle properness (`79e37ba0` `arm[4].rhs[2]`, node `1005`), nor same-centre E3/E10/edge-strip nullness, nor two-centre finite-crop contact transport can substitute for it:

1. **Exact Local-Countermodel Obstruction (`37791c4d`):**
   `Tree3E11D4ExactSectorCountermodel.exists_model` and `Tree3E11D4SelectedGuardCounterexample.{failure, improper}` exhibit a measurable 5-colouring satisfying fixed-centre `Original 0 C`, dense core `JointLeak`, **exact null** E3 `PairExclusion` (`vol E = 0`), and **exact null** E10 `adjacentWord`, which nevertheless fails `LocalRigidity` and forces `vol(absent) ≥ 1/18 >> 2^-35` for every phase/polarity. The exact violated property is **global E1 properness** (`improper`: horizontal colour-2 unit edges on `[3, 4] × [-3, -2]`).
   - *PA Consumer Check:* `certSectorMiss18VsPow35RW` proves in literal `CertRW` (`rwLen = 5,200,667` standalone; `4,539,440` in `ringCtx`) that `∀ D A, D ≤ 18 * A → 2^35 * A ≤ D → D = 0`, so `1/18` vs `2^-35` is an unconditional arithmetic contradiction on any positive turn-measure denominator `D > 0`.
2. **Universal Edge-Strip Obstruction (`37791c4d`):**
   `Tree3E11D4AnnularTriangle.exists_model` strengthens the countermodel by additionally satisfying **universal** `∀ v, EdgeStrips 0 c v` plus arbitrarily small `vol(E) < η`, yet STILL forces `vol(absent) ≥ 1/18` because global E1 properness is withheld on displaced unit chords inside open side strips `S`.
3. **Terminal-Crop Recurrence-Area Obstruction:**
   `Tree3E11D4TerminalRecurrenceNull.null` + `Tree3E11D4SectorCentreArea.area` show that any single finite terminal crop has an area-`0` E9 recurrence locus, whereas displaced-centre E3 selection requires a positive-area candidate set `C` (`(5 / 2^40) * vol(C) ≤ 2^-q`, controlled by `certMarkovMarginContraInRing`).
4. **Finite-Crop Two-Centre Diagonal-Null Obstruction (`09e2253e`, confirmed in `18cd31ca` `cutoff-e11-phase10-two-centre-physical-supply.md`):**
   `Tree3E11D4TerminalDiagonalNull.null` proves that on **any single finite terminal crop**, core palettes coincide a.e. with the single-valued `ray c x`, so by 5-colour pigeonhole (`∀ X a b : Fin 5, ∃ i, i ≠ X ∧ i ≠ a ∧ i ≠ b` — certified in literal `CertRW` by `certTwoCentreDiagonalPigeonholeRW`, `rwLen = 67,950`), the 4-label diagonal-pair event `{p ∈ Q | ∀ a ≠ X, P(p.1, a) ∨ P(p.2, a)}` has **area `0`**.
5. **Two-Centre Mixed-Window Limit Gap (`18cd31ca`..`4c3cd63f`):**
   Even with `Tree3E11D4FiniteContactTransport.fixed`, `Tree3E11D4CommonSumPatch.overlap_`, `Tree3E11D4ContactBudget.{bound, affordable}`, `Tree3E11D4PhysicalMixedWindow.mixed`, `Tree3E11D4MixedWindowLaw.physical`, and `Tree3E11D4MixedPhysicalNames.charged`, a finite word at dyadic width `n` only supplies a **2-label** mixed-window witness (`i.1 ≠ i.2` at threshold `(511/512)*2^-d` via `20*K` pigeonhole) and finite nonzero `overlap < tol j` (`Tree3E11D4PhysicalTriangleWords.words_le`) — **not** 4-label diagonal occupancy and **not** the limiting zero-error global-E1 `pure_sector` rigidity needed to cross from `vol(absent) ≥ 1/18` down to `vol(absent) ≤ 2^-35` in `487ca603` `hyp[5]`.

### 3.3 Exact Object-Calculus Translation Gap Table

| Pipeline Stage | Present in Current Object Translation? | Exact Symbol / AST Location | Status |
|---|---|---|---|
| Finite-stage rational-lattice properness & `221/221` D4 guards | **YES** | `08ae60bf` (`789` `V0` guards + `578` `V3` clauses), `E11_PHASE19_ACTIVE_D4_GUARDS.md` | Kernel-verified (`0` unshared RW delta; 1 known `V2` shadow at raw node `30253`) |
| Finite-stage weighted-mean tent queries | **YES** | `77d06a7a` (`55/55` `V3` clauses, `V31`/`V34`) | Kernel-verified |
| Displaced-centre E1/E3 algebraic & FO consumer laws (11 laws) | **YES (this module)** | `ProtocolC.E11DisplacedCentreGlobalE1E3RW.certE11DisplacedCentreE1E3Full` | Kernel-verified (`rwLen = 32,121,509 < 2^25 < tower 5`) |
| 11-edge Moser spindle properness at translated placement | **YES (via `a960a967`)** | `79e37ba0` `arm[4].rhs[2]` (AST node `1005` → `phys_proper_11`) | Reduced to 11 edges only |
| **Global E1 off-null unit-distance properness on single limiting `c` along displaced 4-step walks + bridge into `487ca603` `hyp[5]`** | **NO — FIRST MISSING PREMISE** | **Absent between `08ae60bf`/`77d06a7a` and `487ca603` `hyp[5]` (AST node `451`)** | **OPEN** (explicitly tracked in `DisplacedCentreGlobalE1E3OpenPremises`) |

---

## 4. Literal `CertRW` Consumer Module (`ProtocolC/E11DisplacedCentreGlobalE1E3RW.lean`) & Live Prices

### 4.1 Exact Live `#eval rwLen`, `nnfLen`, and `noShadowingNNF` Table

All 11 certificates and the single-`ringCtx`-discharge master certificate `certE11DisplacedCentreE1E3Full` use `O(k)` linear structural `pow2T k` / `pow2PredT k` terms (with `pow2T_eq_binTerm : pow2T k = binTerm (2^k)` proved cleanly by induction, largest `binTerm` argument `= 1296` / `2048`):

| # | Lean Certificate (`ProtocolC.E11DisplacedCentreGlobalE1E3RW`) | Mathematical / E11 Consumer Role | `nnfLen` | Live `rwLen` (`InRing`) | Live `rwLen` (Standalone Closed) | `noShadowingNNF` |
|---:|---|---|---:|---:|---:|:---:|
| 1 | `certSixTurnOrbitPeriodTwoRW` | 60-degree (`1/6`-turn) binary-colour flip orbit period-2 (`E10ActualTriangle.triangle_words` / `E11SelectedSectorDigits.boundary`) | `117` | `8,045` | `8,045` (`< 2^13`) | `true` |
| 2 | `certBinaryFourStepParityRW` | **Global E1 4-step binary-strip translation-shift invariance** (`Tree3E11SpatialRigidity.fixed_shift`: `q → q+a → q+b → q+d → q+h` gives `c0 = c4`) | `236` | `24,316` | `24,316` (`< 2^15`) | `true` |
| 3 | `certSpindleOutsiderElimRW` | Opposite-sector spindle outsider elimination (`presence` + E3 `exclusion` eliminate both `3` and `4`; `79e37ba0` `arm[4].rhs[0..1]`) | `131` | `4,987` | `4,987` (`< 2^13`) | `true` |
| 4 | `certTwoCentreDiagonalPigeonholeRW` | 5-colour pigeonhole on finite terminal crops (`Tree3E11D4TerminalDiagonalNull.null`: `∀ X a b, ⋁_{i=0}^4 (i≠X ∧ i≠a ∧ i≠b)`) | `146` | `67,950` | `67,950` (`< 2^17`) | `true` |
| 5 | `certSectorMiss18VsPow35InRing` / `...RW` | Exact cleared `1/18` vs `2^-35` sector-miss contradiction (`∀ D A, D ≤ 18*A → 2^35*A ≤ D → D = 0`) | `256` | `4,539,440` | `5,200,667` (`< 2^23`) | `true` |
| 6 | `certE11BadPairsBudget74InRing` | Bad-pairs union budget (`∀ e j, e ≤ 10 → j ≤ 32 → e + (j + j) ≤ 74`, i.e. `10/2^40 + 2/2^35 ≤ 74/2^40`) | `196` | `681,289` | shared `ringCtx` | `true` |
| 7 | `certE11SelectedRosterSquareBudgetInRing` | Selected-roster translation-square budget (`7 * (2^19 + 169 * 74) < 2^22`, i.e. `3,757,558 < 4,194,304`; `namedTranslatedRoster`) | `282` | `4,653,403` | shared `ringCtx` | `true` |
| 8 | `certE11FiniteSpindleSquareBudgetInRing` | Finite-spindle translation-square budget (`7 * (169 * 74) + 11 * 2^16 < 2^22`, i.e. `808,438 < 4,194,304`; `ScheduledSpindleTest`) | `287` | `4,695,886` | shared `ringCtx` | `true` |
| 9 | `certTwoCentreContactBudgetBoundInRing` | Universal `2^40`-cleared two-centre contact budget (`Tree3E11D4ContactBudget.bound`: `a + 5*2^35*e + (1296*169)*2^16*b < 2^40*e`) | `647` | `16,000,529` | shared `ringCtx` | `true` |
| 10 | `certTwoCentreAffordableInRing` | Universal two-centre affordability (`Tree3E11D4ContactBudget.affordable`: `0 < e5 → 7*e5 < 16*e5`) | `116` | `500,943` | shared `ringCtx` | `true` |
| 11 | `certMarkovMarginContraInRing` | Universal cleared Markov margin contradiction (`η*D ≤ S → S ≤ B → ¬(B < η*D)`; `SynchronizedMotion` / `SectorCentreArea` / `PhysicalMixedWindow`) | `153` | `164,962` | shared `ringCtx` | `true` |
| **FULL** | **`certE11DisplacedCentreE1E3Full`** | **All 11 laws conjoined, single `ringCtx` discharge (`+712,289` bytes ONCE)** | **`2,577`** | **`31,409,220`** | **`32,121,509` (`< 2^25 < tower 5`)** | **`true`** |

### 4.2 Proved Structural, Soundness & Bound Theorems

- `certE11DisplacedCentreE1E3Full_checkDomain : checkDomain certE11DisplacedCentreE1E3Full.1`
- `e11DisplacedCentreE1E3FullForm_noShadowing : noShadowingNNF [] [] e11DisplacedCentreE1E3FullForm = true`
- `certE11DisplacedCentreE1E3Full_rwLen_decomp`: proves `rwLen certE11DisplacedCentreE1E3Full.1 < (∑_{i=1}^{11} rwLen cert_i.1) + 2^24` (paying the 11-law PA semiring `ringCtx` discharge overhead once).
- `pow2_lt_tower5` and `pow2_25_lt_tower5 : 2 ^ 25 < ProtocolC.ReceiptComposition.tower 5`.
- `certE11DisplacedCentreE1E3Full_sound (env : Env) : holdsNNF env e11DisplacedCentreE1E3FullForm` (via `TargetCalculus.rwProof_sound_sequent`).
- `certE11DisplacedCentreE1E3Full_extract_nat (env : Env)`: directly extracts all 11 standard `Nat` theorems from `certE11DisplacedCentreE1E3Full_sound`.
- `displaced_centre_consumer_conditional`: explicitly packages the kernel-verified 11-law PA/FO consumer with the open upstream premises record `DisplacedCentreGlobalE1E3OpenPremises`.

---

## 5. Standalone Verification Metrics & Verbatim `#print axioms`

### 5.1 Standalone Build Metrics (Zero Mathlib, Zero `lake build`)

- **Toolchain:** Lean `v4.30.0-rc2`
- **Command:** `lean.exe -j 1 -R . -D Elab.async=false -o .lake\build\lib\lean\ProtocolC\E11DisplacedCentreGlobalE1E3RW.olean ProtocolC\E11DisplacedCentreGlobalE1E3RW.lean`
- **Imports:** `ProtocolC.D4AndE11BudgetInequalitiesRW`, `ProtocolC.ReceiptComposition` (pure `Init` transitively; zero Mathlib)
- **Exit code:** `0` (`0` errors, `0` warnings)
- **Wall time:** `13.62 s` (budget `< 60 s`)
- **Peak RSS:** `889.6 MB` (budget `< 900 MB`)
- **Compiled `.olean` size:** `4,218,904` bytes

### 5.2 Verbatim `#print axioms` Output

```text
'ProtocolC.E11DisplacedCentreGlobalE1E3RW.certSixTurnOrbitPeriodTwoRW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11DisplacedCentreGlobalE1E3RW.certBinaryFourStepParityRW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11DisplacedCentreGlobalE1E3RW.certSpindleOutsiderElimRW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11DisplacedCentreGlobalE1E3RW.certTwoCentreDiagonalPigeonholeRW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11DisplacedCentreGlobalE1E3RW.certSectorMiss18VsPow35RW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11DisplacedCentreGlobalE1E3RW.certE11DisplacedCentreE1E3Full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11DisplacedCentreGlobalE1E3RW.certE11DisplacedCentreE1E3Full_checkDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11DisplacedCentreGlobalE1E3RW.certE11DisplacedCentreE1E3Full_rwLen_decomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11DisplacedCentreGlobalE1E3RW.pow2_lt_tower5' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11DisplacedCentreGlobalE1E3RW.pow2_25_lt_tower5' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11DisplacedCentreGlobalE1E3RW.certE11DisplacedCentreE1E3Full_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11DisplacedCentreGlobalE1E3RW.certE11DisplacedCentreE1E3Full_extract_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.E11DisplacedCentreGlobalE1E3RW.displaced_centre_consumer_conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**Audit result:** `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms.

---

## 6. Explicit Scope & Open Premises (Zero Overclaiming)

`ProtocolC/E11DisplacedCentreGlobalE1E3RW.lean` unconditionally kernel-verifies the 11 literal `CertRW` first-order and PA arithmetic consumer laws (`rwLen = 32,121,509 < 2^25 < tower 5`). It does **NOT** claim to close E11 end-to-end; the three upstream analytic/object-translation premises remain explicitly open in `DisplacedCentreGlobalE1E3OpenPremises`:

1. `globalE1OffNullProperness` (**exact first missing source premise**): global E1 off-null unit-distance properness of the single limiting colouring `c` along displaced 4-step unit walks in open binary side strips `S` (not restricted to the 11 Moser spindle edges `V8` or finite-stage rational grids).
2. `finiteStageToLimitingE3Bridge`: object-calculus bridge from `08ae60bf`/`77d06a7a` (`V31`, `V34`) to the single limiting colouring `c` with its E9/E10/E3 edge strips and null pair exclusion.
3. `goodTranslationCoverDischarge`: discharge of `487ca603` `hyp[5]` (AST node `451`: `¬∃ v3153. (1, v3153) ∈ V86`) via `vol(absent) ≤ 2^-35` and `vol(pairFailure) ≤ 10/2^40`.
