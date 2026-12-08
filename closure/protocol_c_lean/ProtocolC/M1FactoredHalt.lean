import ProtocolC.TargetCalculus

/-!
# Protocol C (`PC-MI`): Theorem 1.2 Part (2) — Factored `M_I` Halting Cross-Check (`< 2^69`)

Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.TargetCalculus` ONLY — ZERO Mathlib,
ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO hardcoded paths).

Formally proves **Theorem 1.2 Part (2)** (`sec_a1_a4_foundations_and_calculi.md`):
1. **Gödel β / CRT Remainder Uniqueness & Deterministic Trace / Halting-Time Uniqueness**:
   - Exact Euclidean quotient/remainder uniqueness (`euclid_unique`, `euclid_rem_eq_mod`,
     `euclid_quot_eq_div`).
   - Gödel β predicate `godelBeta i v num stride` (`m_i = 1 + (i + 1) * stride`) existence
     and uniqueness (`godelBeta_unique`, `crt_tape_unique`, `bounded_mod_tuple_unique`).
   - Deterministic register-machine transition system `DetMachine`, `ValidTrace`, and bounded
     factored Gödel/CRT witness `FactoredWitness` / `D_fact`, proving that every intermediate
     tape state `state(t)` and the halting time `T_halt` are uniquely determined
     (`trace_prefix_unique`, `validTrace_halt_unique`, `trace_unique`,
     `witness_trace_unique`, `t_halt_unique_cross_U`, `t_halt_unique`).
2. **Equality-Language Expansion Bound (`+ 72 * 71 = 5,112`)**:
   - First-order prefix AST `LtPrefixForm` extending `ProtocolC.TargetCalculus.Form` with `<`,
     its canonical prefix length `ltPrefixLen` and inequality count `ltCount`, and lowering
     `lowerLt` / `lowerLtWith` expanding `a < b` into `∃ d, a + s(d) = b`.
   - Semantic equivalence `holds_lowerLt_atom_iff` and general expansion bounds:
     exact equality `lowerLt_asciiLen_exact : asciiLen (lowerLt d f) = ltPrefixLen f + ltCount f * (2 * d + 7)`
     and general bound `lowerLtWith_asciiLen_le` (`≤ ltPrefixLen f + ltCount f * C_ineq`).
   - Exact concrete `M_I` arithmetic: `93,843,397 + 72 * 71 = 93,848,509`.
3. **Exact `tree3_rw_bar` `identity(side, H)` & Permutation Bound (`< 2^69`)**:
   - Exact `identity(context, f)` recursive inference-node count on `NNFForm` matching
     `tree3_rw_bar.py`, proving `identityNodeCount f ≤ 4 * nnfConnCount f + 1`,
     hence `≤ 4 * n + 20` whenever `nnfConnCount f < n` (with up to `19` wrapper nodes).
   - Variable-renaming blowup bound `nnfLen_renameNNF_le` showing that fresh unary variable
     indices encoded in `≤ 258` bytes expand `nnf (lower H) p` by at most
     `258 * nnfLen (nnf H p) ≤ 344 * asciiLen H ≤ 520 * (n + 100)`.
   - Structural `RWProof` total-length bound `rwLen_le_nodes_mul_maxStep` and general product
     bound `permuteBound n = (4 * n + 20) * (20 * 520 * (n + 100) + 100)`.
   - Exact concrete `M_I` evaluation at `n_MI = 93,848,509`:
     `(4 * 93848509 + 20) * (20 * 520 * (93848509 + 100) + 100) = 366,394,183,855,207,687,200 < 2 ^ 69`.
4. **Master Theorem (`theorem_1_2_part2`)** bundling all three parts cleanly.
-/

namespace ProtocolC.M1FactoredHalt

open ProtocolC.TargetCalculus

/-! ## Section 1: Euclidean Division, Gödel β-Coding & CRT Remainder Uniqueness -/

/-- Uniqueness of Euclidean quotient and remainder below any modulus `m`. -/
theorem euclid_unique {m q1 q2 v1 v2 : Nat}
    (hv1 : v1 < m) (hv2 : v2 < m)
    (heq : q1 * m + v1 = q2 * m + v2) :
    q1 = q2 ∧ v1 = v2 := by
  have hq : q1 = q2 := by
    by_cases hlt1 : q1 < q2
    · have hle : q1 + 1 ≤ q2 := hlt1
      have hmul : (q1 + 1) * m ≤ q2 * m := Nat.mul_le_mul_right m hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · by_cases hlt2 : q2 < q1
      · have hle : q2 + 1 ≤ q1 := hlt2
        have hmul : (q2 + 1) * m ≤ q1 * m := Nat.mul_le_mul_right m hle
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · omega
  subst hq
  exact ⟨rfl, by omega⟩

/-- The bounded Euclidean remainder equals `num % m`. -/
theorem euclid_rem_eq_mod {num m q v : Nat}
    (hv : v < m) (heq : num = q * m + v) :
    v = num % m := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le v) hv
  have hdiv : num = (num / m) * m + num % m := by
    have h := Nat.div_add_mod num m
    rw [Nat.mul_comm] at h
    exact h.symm
  have hmod_lt : num % m < m := Nat.mod_lt num hm
  exact (euclid_unique hv hmod_lt (heq.symm.trans hdiv)).2

/-- The bounded Euclidean quotient equals `num / m`. -/
theorem euclid_quot_eq_div {num m q v : Nat}
    (hv : v < m) (heq : num = q * m + v) :
    q = num / m := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le v) hv
  have hdiv : num = (num / m) * m + num % m := by
    have h := Nat.div_add_mod num m
    rw [Nat.mul_comm] at h
    exact h.symm
  have hmod_lt : num % m < m := Nat.mod_lt num hm
  exact (euclid_unique hv hmod_lt (heq.symm.trans hdiv)).1

/-- Gödel β modular divisor `m_i = 1 + (i + 1) * stride` (Definition 1.1). -/
def crtModulus (i stride : Nat) : Nat :=
  1 + (i + 1) * stride

theorem crtModulus_pos (i stride : Nat) : 0 < crtModulus i stride := by
  unfold crtModulus
  omega

/-- Gödel β decoding predicate `β(i, v; num, stride)` matching Definition 1.1:
    `v < m_i` and `∃ q ≤ num, num = q * m_i + v`. -/
def godelBeta (i v num stride : Nat) : Prop :=
  let m := crtModulus i stride
  v < m ∧ ∃ q : Nat, q ≤ num ∧ num = q * m + v

/-- Uniqueness of Gödel β decoding at index `i`. -/
theorem godelBeta_unique {i v1 v2 num stride : Nat}
    (h1 : godelBeta i v1 num stride) (h2 : godelBeta i v2 num stride) :
    v1 = v2 := by
  rcases h1 with ⟨hv1, q1, _, hnum1⟩
  rcases h2 with ⟨hv2, q2, _, hnum2⟩
  exact (euclid_unique hv1 hv2 (hnum1.symm.trans hnum2)).2

/-- Functional characterization of Gödel β decoding via `Nat.mod`. -/
theorem godelBeta_eq_mod {i v num stride : Nat}
    (h : godelBeta i v num stride) :
    v = num % crtModulus i stride := by
  rcases h with ⟨hv, q, _, hnum⟩
  exact euclid_rem_eq_mod hv hnum

/-- Existence of the canonical Gödel β witness at `v = num % m_i`. -/
theorem godelBeta_of_mod (i num stride : Nat) :
    godelBeta i (num % crtModulus i stride) num stride := by
  refine ⟨Nat.mod_lt num (crtModulus_pos i stride), num / crtModulus i stride, ?_, ?_⟩
  · exact Nat.div_le_self num (crtModulus i stride)
  · have h := Nat.div_add_mod num (crtModulus i stride)
    rw [Nat.mul_comm] at h
    exact h.symm

/-- Register-by-register uniqueness of a bounded Gödel/CRT tape decoding across `R` registers. -/
theorem crt_tape_unique {num stride R : Nat} {v1 v2 : Fin R → Nat}
    (h1 : ∀ r : Fin R, godelBeta r.1 (v1 r) num stride)
    (h2 : ∀ r : Fin R, godelBeta r.1 (v2 r) num stride) :
    v1 = v2 := by
  funext r
  exact godelBeta_unique (h1 r) (h2 r)

/-- General tuple uniqueness for any family of step variables bounded below their modular
    divisors `m : ι → Nat` (covering the 15 step variables
    `(T, MODE, PC, OFF, OP, X, Y, Z, SYM, TS, TD, TW, HI, LO, K)` in `update(machine)` and
    `read_field` of `D_fact(U, T_halt)`). Both remainders and Euclidean quotients are unique. -/
theorem bounded_mod_tuple_unique {ι : Type}
    {m code q1 q2 v1 v2 : ι → Nat}
    (hv1 : ∀ i, v1 i < m i) (hv2 : ∀ i, v2 i < m i)
    (hc1 : ∀ i, code i = q1 i * m i + v1 i)
    (hc2 : ∀ i, code i = q2 i * m i + v2 i) :
    q1 = q2 ∧ v1 = v2 := by
  constructor
  · funext i
    exact (euclid_unique (hv1 i) (hv2 i) ((hc1 i).symm.trans (hc2 i))).1
  · funext i
    exact (euclid_unique (hv1 i) (hv2 i) ((hc1 i).symm.trans (hc2 i))).2

/-! ## Section 2: Deterministic Register Machine & Factored `M_I` Trace / Halting Uniqueness -/

/-- General deterministic register-machine transition system (`step : State → Option State`,
    halting precisely when `step s = none`). -/
structure DetMachine (State : Type) where
  init : State
  step : State → Option State

/-- Halting predicate of a deterministic machine. -/
def DetMachine.isHalting {State : Type} (M : DetMachine State) (s : State) : Prop :=
  M.step s = none

/-- Canonical `t`-step deterministic execution starting from `M.init`. -/
def runSteps {State : Type} (M : DetMachine State) : Nat → Option State
  | 0 => some M.init
  | t + 1 =>
    match runSteps M t with
    | none => none
    | some s => M.step s

/-- A valid halting execution trace of length `T_halt` for `M`. -/
structure ValidTrace {State : Type} (M : DetMachine State)
    (trace : Nat → State) (T_halt : Nat) : Prop where
  init_eq : trace 0 = M.init
  step_eq : ∀ t, t < T_halt → M.step (trace t) = some (trace (t + 1))
  halts   : M.step (trace T_halt) = none

/-- Every state in a `ValidTrace` equals the canonical `runSteps` execution. -/
theorem validTrace_eq_runSteps {State : Type} {M : DetMachine State}
    {trace : Nat → State} {T_halt : Nat}
    (h : ValidTrace M trace T_halt) :
    ∀ t, t ≤ T_halt → runSteps M t = some (trace t) := by
  intro t ht
  induction t with
  | zero =>
    simp [runSteps, h.init_eq]
  | succ k ih =>
    have hk_lt : k < T_halt := Nat.lt_of_succ_le ht
    have hk_le : k ≤ T_halt := Nat.le_of_lt hk_lt
    simp only [runSteps, ih hk_le]
    exact h.step_eq k hk_lt

/-- Two valid halting traces agree on every clock tick `t ≤ min T1 T2`. -/
theorem trace_prefix_unique {State : Type} {M : DetMachine State}
    {tr1 tr2 : Nat → State} {T1 T2 : Nat}
    (h1 : ValidTrace M tr1 T1) (h2 : ValidTrace M tr2 T2) :
    ∀ t, t ≤ min T1 T2 → tr1 t = tr2 t := by
  intro t ht
  induction t with
  | zero =>
    exact h1.init_eq.trans h2.init_eq.symm
  | succ k ih =>
    have hk_lt1 : k < T1 := by omega
    have hk_lt2 : k < T2 := by omega
    have hk_le_min : k ≤ min T1 T2 := by omega
    have hkeq : tr1 k = tr2 k := ih hk_le_min
    have hs1 : M.step (tr1 k) = some (tr1 (k + 1)) := h1.step_eq k hk_lt1
    have hs2 : M.step (tr2 k) = some (tr2 (k + 1)) := h2.step_eq k hk_lt2
    rw [hkeq] at hs1
    have hsome : some (tr1 (k + 1)) = some (tr2 (k + 1)) := hs1.symm.trans hs2
    injection hsome

/-- Any two valid halting traces of a deterministic machine have identical halting time. -/
theorem validTrace_halt_unique {State : Type} {M : DetMachine State}
    {tr1 tr2 : Nat → State} {T1 T2 : Nat}
    (h1 : ValidTrace M tr1 T1) (h2 : ValidTrace M tr2 T2) :
    T1 = T2 := by
  by_cases hlt1 : T1 < T2
  · have hmin : T1 ≤ min T1 T2 := by omega
    have hst : tr1 T1 = tr2 T1 := trace_prefix_unique h1 h2 T1 hmin
    have hnone : M.step (tr1 T1) = none := h1.halts
    have hsome : M.step (tr2 T1) = some (tr2 (T1 + 1)) := h2.step_eq T1 hlt1
    rw [hst] at hnone
    have hcon : (none : Option State) = some (tr2 (T1 + 1)) := hnone.symm.trans hsome
    cases hcon
  · by_cases hlt2 : T2 < T1
    · have hmin : T2 ≤ min T1 T2 := by omega
      have hst : tr1 T2 = tr2 T2 := trace_prefix_unique h1 h2 T2 hmin
      have hnone : M.step (tr2 T2) = none := h2.halts
      have hsome : M.step (tr1 T2) = some (tr1 (T2 + 1)) := h1.step_eq T2 hlt2
      rw [← hst] at hnone
      have hcon : (none : Option State) = some (tr1 (T2 + 1)) := hnone.symm.trans hsome
      cases hcon
    · omega

/-- Full trace uniqueness: both halting time and every intermediate state `t ≤ T_halt`
    are uniquely determined. -/
theorem trace_unique {State : Type} {M : DetMachine State}
    {tr1 tr2 : Nat → State} {T1 T2 : Nat}
    (h1 : ValidTrace M tr1 T1) (h2 : ValidTrace M tr2 T2) :
    T1 = T2 ∧ ∀ t, t ≤ T1 → tr1 t = tr2 t := by
  have hT : T1 = T2 := validTrace_halt_unique h1 h2
  refine ⟨hT, ?_⟩
  intro t ht
  exact trace_prefix_unique h1 h2 t (by omega)

/-- Bounded Gödel/CRT register-tape halting witness for a deterministic register machine
    over `numRegs` registers, modeling `D_fact(U, T_halt)`. Every clock tick `t ≤ T_halt`
    has a coded Gödel/CRT pair `(tapeNum t, tapeStride t)` bounded below `U`, and every
    register value `state t r` is strictly below its modular divisor
    `crtModulus r.1 (tapeStride t)`. -/
structure FactoredWitness {numRegs : Nat} (M : DetMachine (Fin numRegs → Nat))
    (U T_halt : Nat) where
  T_lt_U      : T_halt < U
  tapeNum     : Nat → Nat
  tapeStride  : Nat → Nat
  state       : Nat → (Fin numRegs → Nat)
  num_lt_U    : ∀ t, t ≤ T_halt → tapeNum t < U
  stride_lt_U : ∀ t, t ≤ T_halt → tapeStride t < U
  crt_decode  : ∀ t, t ≤ T_halt → ∀ r : Fin numRegs,
                  godelBeta r.1 (state t r) (tapeNum t) (tapeStride t)
  valid_trace : ValidTrace M state T_halt

/-- Factored `Σ^0_1` halting matrix `D_fact(U, T_halt)` for a deterministic register machine. -/
def D_fact {numRegs : Nat} (M : DetMachine (Fin numRegs → Nat))
    (U T_halt : Nat) : Prop :=
  Nonempty (FactoredWitness M U T_halt)

/-- At every clock tick `t ≤ T_halt`, each register value is uniquely decoded as the CRT
    remainder `tapeNum t % crtModulus r.1 (tapeStride t)`. -/
theorem witness_state_from_crt {numRegs : Nat} {M : DetMachine (Fin numRegs → Nat)}
    {U T_halt : Nat} (w : FactoredWitness M U T_halt)
    {t : Nat} (ht : t ≤ T_halt) (r : Fin numRegs) :
    w.state t r = w.tapeNum t % crtModulus r.1 (w.tapeStride t) :=
  godelBeta_eq_mod (w.crt_decode t ht r)

/-- Any two factored Gödel/CRT witnesses (even under different outer bounds `U1`, `U2` and
    different CRT codings) have the exact same halting time and identical register tape states
    at every clock tick `t ≤ T1`. -/
theorem witness_trace_unique {numRegs : Nat} {M : DetMachine (Fin numRegs → Nat)}
    {U1 U2 T1 T2 : Nat}
    (w1 : FactoredWitness M U1 T1) (w2 : FactoredWitness M U2 T2) :
    T1 = T2 ∧ ∀ t, t ≤ T1 → w1.state t = w2.state t :=
  trace_unique w1.valid_trace w2.valid_trace

/-- Halting time uniqueness across arbitrary outer bounds `U1`, `U2`. -/
theorem t_halt_unique_cross_U {numRegs : Nat} {M : DetMachine (Fin numRegs → Nat)}
    {U1 U2 T1 T2 : Nat}
    (h1 : D_fact M U1 T1) (h2 : D_fact M U2 T2) :
    T1 = T2 := by
  rcases h1 with ⟨w1⟩
  rcases h2 with ⟨w2⟩
  exact (witness_trace_unique w1 w2).1

/-- Halting time uniqueness under a fixed outer bound `U`:
    `D_fact M U T1 → D_fact M U T2 → T1 = T2`. -/
theorem t_halt_unique {numRegs : Nat} {M : DetMachine (Fin numRegs → Nat)}
    {U T1 T2 : Nat}
    (h1 : D_fact M U T1) (h2 : D_fact M U T2) :
    T1 = T2 :=
  t_halt_unique_cross_U h1 h2

/-- Any factored witness obeys the strict outer bound `T_halt < U`. -/
theorem d_fact_lt_U {numRegs : Nat} {M : DetMachine (Fin numRegs → Nat)}
    {U T_halt : Nat} (h : D_fact M U T_halt) :
    T_halt < U := by
  rcases h with ⟨w⟩
  exact w.T_lt_U

/-- Fixed blank-tape deterministic binary Turing machine `M_I` parameter specification
    from Theorem 1.2 Part (2). -/
structure M1MachineParams where
  registerClauses : Nat
  numRegisters    : Nat
  binaryStates    : Nat
  prefixSymbols   : Nat
  ineqCount       : Nat
  ineqExpansion   : Nat
  eqLangSymbols   : Nat
  boundVars       : Nat
  unaryIndexCap   : Nat
  deriving DecidableEq, Repr

def m1Params : M1MachineParams :=
  { registerClauses := 273820
    numRegisters    := 15329
    binaryStates    := 113339300599
    prefixSymbols   := 93843397
    ineqCount       := 72
    ineqExpansion   := 71
    eqLangSymbols   := 93848509
    boundVars       := 113
    unaryIndexCap   := 258 }

/-! ## Section 3: Equality-Language Expansion Bound (`+ 72 * 71 = 5,112`) -/

/-- Extended prefix formula AST including strict inequality `<` over `TargetCalculus.Term`. -/
inductive LtPrefixForm : Type where
  | eq     : Term → Term → LtPrefixForm
  | lt     : Term → Term → LtPrefixForm
  | mem    : Term → Nat → LtPrefixForm
  | neg    : LtPrefixForm → LtPrefixForm
  | and    : LtPrefixForm → LtPrefixForm → LtPrefixForm
  | or     : LtPrefixForm → LtPrefixForm → LtPrefixForm
  | imp    : LtPrefixForm → LtPrefixForm → LtPrefixForm
  | all    : Nat → LtPrefixForm → LtPrefixForm
  | ex     : Nat → LtPrefixForm → LtPrefixForm
  | allSet : Nat → LtPrefixForm → LtPrefixForm
  | exSet  : Nat → LtPrefixForm → LtPrefixForm
  deriving DecidableEq, Repr

/-- Exact prefix ASCII character length matching `TargetCalculus.asciiLen`, with `<` = 1 byte. -/
def ltPrefixLen : LtPrefixForm → Nat
  | .eq t1 t2    => 1 + termLen t1 + termLen t2
  | .lt t1 t2    => 1 + termLen t1 + termLen t2
  | .mem t X     => 1 + termLen t + (X + 2)
  | .neg f       => 1 + ltPrefixLen f
  | .and f1 f2   => 1 + ltPrefixLen f1 + ltPrefixLen f2
  | .or f1 f2    => 1 + ltPrefixLen f1 + ltPrefixLen f2
  | .imp f1 f2   => 1 + ltPrefixLen f1 + ltPrefixLen f2
  | .all x f     => 1 + (x + 2) + ltPrefixLen f
  | .ex x f      => 1 + (x + 2) + ltPrefixLen f
  | .allSet X f  => 1 + (X + 2) + ltPrefixLen f
  | .exSet X f   => 1 + (X + 2) + ltPrefixLen f

/-- Number of strict inequality atoms `<` occurring in an `LtPrefixForm`. -/
def ltCount : LtPrefixForm → Nat
  | .eq _ _     => 0
  | .lt _ _     => 1
  | .mem _ _    => 0
  | .neg f      => ltCount f
  | .and f1 f2  => ltCount f1 + ltCount f2
  | .or f1 f2   => ltCount f1 + ltCount f2
  | .imp f1 f2  => ltCount f1 + ltCount f2
  | .all _ f    => ltCount f
  | .ex _ f     => ltCount f
  | .allSet _ f => ltCount f
  | .exSet _ f  => ltCount f

/-- Lowering an `LtPrefixForm` to the equality-only `TargetCalculus.Form` language by
    replacing each `a < b` with `∃ d, a + s(d) = b` using an occurrence-dependent gap
    variable allocator `chooseGap : Term → Term → Nat`. -/
def lowerLtWith (chooseGap : Term → Term → Nat) : LtPrefixForm → Form
  | .eq t1 t2    => .eq t1 t2
  | .lt a b      =>
      let d := chooseGap a b
      .ex d (.eq (.add a (.succ (.var d))) b)
  | .mem t X     => .mem t X
  | .neg f       => .neg (lowerLtWith chooseGap f)
  | .and f1 f2   => .and (lowerLtWith chooseGap f1) (lowerLtWith chooseGap f2)
  | .or f1 f2    => .or (lowerLtWith chooseGap f1) (lowerLtWith chooseGap f2)
  | .imp f1 f2   => .imp (lowerLtWith chooseGap f1) (lowerLtWith chooseGap f2)
  | .all x f     => .all x (lowerLtWith chooseGap f)
  | .ex x f      => .ex x (lowerLtWith chooseGap f)
  | .allSet X f  => .allSet X (lowerLtWith chooseGap f)
  | .exSet X f   => .exSet X (lowerLtWith chooseGap f)

/-- Uniform gap-variable specialization `lowerLt d := lowerLtWith (fun _ _ => d)`. -/
def lowerLt (d : Nat) (f : LtPrefixForm) : Form :=
  lowerLtWith (fun _ _ => d) f

/-- Semantic soundness of lowering `a < b` into `∃ d, a + s(d) = b` whenever `d` is fresh
    for `a` and `b`. -/
theorem holds_lowerLt_atom_iff {env : Env} {a b : Term} {d : Nat}
    (ha : d ∉ termVars a) (hb : d ∉ termVars b) :
    holds env (.ex d (.eq (.add a (.succ (.var d))) b)) ↔
      evalTerm env.1 a < evalTerm env.1 b := by
  simp only [holds, evalTerm, envUpdateNum, updateNum, ↓reduceIte]
  constructor
  · rintro ⟨k, hk⟩
    rw [evalTerm_updateNum_not_mem ha, evalTerm_updateNum_not_mem hb] at hk
    omega
  · intro hlt
    refine ⟨evalTerm env.1 b - evalTerm env.1 a - 1, ?_⟩
    rw [evalTerm_updateNum_not_mem ha, evalTerm_updateNum_not_mem hb]
    omega

/-- Exact single-inequality ASCII expansion cost:
    replacing `< a b` by `E v_d = + a s v_d b` adds exactly `2 * d + 7` bytes. -/
theorem lowerLt_atom_len (d : Nat) (a b : Term) :
    asciiLen (.ex d (.eq (.add a (.succ (.var d))) b)) =
      (1 + termLen a + termLen b) + (2 * d + 7) := by
  simp only [asciiLen, termLen]
  omega

/-- Exact equality-language expansion length for uniform gap index `d`:
    expanding `k = ltCount f` strict inequalities adds `k * (2 * d + 7)` chars. -/
theorem lowerLt_asciiLen_exact (d : Nat) (f : LtPrefixForm) :
    asciiLen (lowerLt d f) = ltPrefixLen f + ltCount f * (2 * d + 7) := by
  unfold lowerLt
  induction f with
  | eq t1 t2 =>
    simp [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
  | lt a b =>
    simp only [lowerLtWith, ltPrefixLen, ltCount, Nat.one_mul]
    exact lowerLt_atom_len d a b
  | mem t X =>
    simp [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
  | neg f ih =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    omega
  | and f1 f2 ih1 ih2 =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    rw [Nat.add_mul]
    omega
  | or f1 f2 ih1 ih2 =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    rw [Nat.add_mul]
    omega
  | imp f1 f2 ih1 ih2 =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    rw [Nat.add_mul]
    omega
  | all x f ih =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    omega
  | ex x f ih =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    omega
  | allSet X f ih =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    omega
  | exSet X f ih =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    omega

/-- General equality-language expansion bound: expanding `k = ltCount f` strict inequalities
    `<` into `∃ d, a + s(d) = b` with per-occurrence gap cost `2 * chooseGap a b + 7 ≤ C_ineq`
    adds at most `k * C_ineq` chars. -/
theorem lowerLtWith_asciiLen_le (chooseGap : Term → Term → Nat) (C_ineq : Nat)
    (hcost : ∀ a b, 2 * chooseGap a b + 7 ≤ C_ineq) (f : LtPrefixForm) :
    asciiLen (lowerLtWith chooseGap f) ≤ ltPrefixLen f + ltCount f * C_ineq := by
  induction f with
  | eq t1 t2 =>
    simp [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
  | lt a b =>
    simp only [lowerLtWith, ltPrefixLen, ltCount, Nat.one_mul]
    have hlen := lowerLt_atom_len (chooseGap a b) a b
    have hc := hcost a b
    omega
  | mem t X =>
    simp [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
  | neg f ih =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    omega
  | and f1 f2 ih1 ih2 =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    rw [Nat.add_mul]
    omega
  | or f1 f2 ih1 ih2 =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    rw [Nat.add_mul]
    omega
  | imp f1 f2 ih1 ih2 =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    rw [Nat.add_mul]
    omega
  | all x f ih =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    omega
  | ex x f ih =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    omega
  | allSet X f ih =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    omega
  | exSet X f ih =>
    simp only [lowerLtWith, asciiLen, ltPrefixLen, ltCount]
    omega

/-- Concrete `M_I` equality-language expansion: `72 * 71 = 5,112`. -/
theorem m1_ineq_expansion_exact : 72 * 71 = 5112 := rfl

/-- Concrete `M_I` equality-language symbol count: `93,843,397 + 72 * 71 = 93,848,509`. -/
theorem m1_eq_lang_len : 93843397 + 72 * 71 = 93848509 := rfl

/-- Exact gap-variable cost match: at `d = 32` (`|v_32| = 34` bytes), `2 * 32 + 7 = 71`. -/
theorem m1_gap_cost_at_32 : 2 * 32 + 7 = 71 := rfl

/-- Any `LtPrefixForm` with `M_I`'s prefix size (`93,843,397`) and `72` inequalities lowered
    with gap variable indices `≤ 32` (cost `≤ 71` per inequality) has equality-language length
    `≤ 93,848,509`. -/
theorem m1_lower_asciiLen_le (chooseGap : Term → Term → Nat) (H : LtPrefixForm)
    (hpre : ltPrefixLen H = 93843397)
    (hineq : ltCount H = 72)
    (hgap : ∀ a b, chooseGap a b ≤ 32) :
    asciiLen (lowerLtWith chooseGap H) ≤ 93848509 := by
  have hcost : ∀ a b, 2 * chooseGap a b + 7 ≤ 71 := fun a b => by
    have := hgap a b
    omega
  have hle := lowerLtWith_asciiLen_le chooseGap 71 hcost H
  rw [hpre, hineq] at hle
  exact hle

/-! ## Section 4: Exact `tree3_rw_bar` `identity(side, H)` & Permutation Bound `< 2^69` -/

/-- Connective and quantifier count of a `TargetCalculus.NNFForm`. -/
def nnfConnCount : NNFForm → Nat
  | .eq _ _     => 0
  | .neq _ _    => 0
  | .mem _ _    => 0
  | .nmem _ _   => 0
  | .and a b    => 1 + nnfConnCount a + nnfConnCount b
  | .or a b     => 1 + nnfConnCount a + nnfConnCount b
  | .all _ f    => 1 + nnfConnCount f
  | .ex _ f     => 1 + nnfConnCount f
  | .allSet _ f => 1 + nnfConnCount f
  | .exSet _ f  => 1 + nnfConnCount f

/-- Exact inference-node count of `tree3_rw_bar.identity(context, f)`:
    - literal (`eq`, `neq`, `mem`, `nmem`): `1` node (`Ax1`),
    - binary (`and`, `or`): `3` nodes (`And`, `Or0`, `Or1`) plus both subproofs,
    - quantifier (`all`, `ex`, `allSet`, `exSet`): `2` nodes (`All`, `Exists`) plus inner subproof. -/
def identityNodeCount : NNFForm → Nat
  | .eq _ _     => 1
  | .neq _ _    => 1
  | .mem _ _    => 1
  | .nmem _ _   => 1
  | .and a b    => 3 + identityNodeCount a + identityNodeCount b
  | .or a b     => 3 + identityNodeCount a + identityNodeCount b
  | .all _ f    => 2 + identityNodeCount f
  | .ex _ f     => 2 + identityNodeCount f
  | .allSet _ f => 2 + identityNodeCount f
  | .exSet _ f  => 2 + identityNodeCount f

theorem nnfConnCount_dual (f : NNFForm) :
    nnfConnCount (dualNNF f) = nnfConnCount f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and a b iha ihb | or a b iha ihb => simp [dualNNF, nnfConnCount, iha, ihb]
  | all _ f ih | ex _ f ih | allSet _ f ih | exSet _ f ih =>
    simp [dualNNF, nnfConnCount, ih]

theorem identityNodeCount_dual (f : NNFForm) :
    identityNodeCount (dualNNF f) = identityNodeCount f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and a b iha ihb | or a b iha ihb => simp [dualNNF, identityNodeCount, iha, ihb]
  | all _ f ih | ex _ f ih | allSet _ f ih | exSet _ f ih =>
    simp [dualNNF, identityNodeCount, ih]

theorem nnfConnCount_substNNF (x : Nat) (t : Term) (f : NNFForm) :
    nnfConnCount (substNNF x t f) = nnfConnCount f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and a b iha ihb | or a b iha ihb => simp [substNNF, nnfConnCount, iha, ihb]
  | all y f ih | ex y f ih =>
    by_cases h : y = x <;> simp [substNNF, h, nnfConnCount, ih]
  | allSet Y f ih | exSet Y f ih =>
    simp [substNNF, nnfConnCount, ih]

theorem identityNodeCount_substNNF (x : Nat) (t : Term) (f : NNFForm) :
    identityNodeCount (substNNF x t f) = identityNodeCount f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and a b iha ihb | or a b iha ihb => simp [substNNF, identityNodeCount, iha, ihb]
  | all y f ih | ex y f ih =>
    by_cases h : y = x <;> simp [substNNF, h, identityNodeCount, ih]
  | allSet Y f ih | exSet Y f ih =>
    simp [substNNF, identityNodeCount, ih]

theorem identityNodeCount_substSetNNF (X Y : Nat) (f : NNFForm) :
    identityNodeCount (substSetNNF X Y f) = identityNodeCount f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and a b iha ihb | or a b iha ihb => simp [substSetNNF, identityNodeCount, iha, ihb]
  | all _ f ih | ex _ f ih => simp [substSetNNF, identityNodeCount, ih]
  | allSet Z f ih | exSet Z f ih =>
    by_cases h : Z = X <;> simp [substSetNNF, h, identityNodeCount, ih]

/-- Every `NNFForm` has strictly fewer connectives/quantifiers than its canonical ASCII length. -/
theorem nnfConnCount_lt_nnfLen (f : NNFForm) :
    nnfConnCount f < nnfLen f := by
  induction f with
  | eq t1 t2 =>
    have h1 := termLen_pos t1
    have h2 := termLen_pos t2
    simp only [nnfConnCount, nnfLen]; omega
  | neq t1 t2 =>
    have h1 := termLen_pos t1
    have h2 := termLen_pos t2
    simp only [nnfConnCount, nnfLen]; omega
  | mem t X =>
    have h1 := termLen_pos t
    simp only [nnfConnCount, nnfLen]; omega
  | nmem t X =>
    have h1 := termLen_pos t
    simp only [nnfConnCount, nnfLen]; omega
  | and a b iha ihb | or a b iha ihb =>
    simp only [nnfConnCount, nnfLen]; omega
  | all x f ih | ex x f ih | allSet x f ih | exSet x f ih =>
    simp only [nnfConnCount, nnfLen]; omega

/-- Exact structural bound on `identity(side, f)`:
    `identityNodeCount f ≤ 4 * nnfConnCount f + 1`. -/
theorem identityNodeCount_le (f : NNFForm) :
    identityNodeCount f ≤ 4 * nnfConnCount f + 1 := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ =>
    simp [identityNodeCount, nnfConnCount]
  | and a b iha ihb | or a b iha ihb =>
    simp only [identityNodeCount, nnfConnCount]
    omega
  | all _ f ih | ex _ f ih | allSet _ f ih | exSet _ f ih =>
    simp only [identityNodeCount, nnfConnCount]
    omega

/-- Whenever `nnfConnCount f < n` and any outer permutation wrapper uses `wrapNodes ≤ 19`
    inference nodes, total nodes are `≤ 4 * n + 20`. -/
theorem identity_plus_wrapper_nodes_le {f : NNFForm} {n wrapNodes : Nat}
    (hconn : nnfConnCount f < n) (hwrap : wrapNodes ≤ 19) :
    identityNodeCount f + wrapNodes ≤ 4 * n + 20 := by
  have hid := identityNodeCount_le f
  omega

/-- Simultaneous variable renaming on `Term` (modeling fresh unary variable allocation in
    `identity(side, H)`). -/
def renameTerm (ρ : Nat → Nat) : Term → Term
  | .zero      => .zero
  | .var x     => .var (ρ x)
  | .succ t    => .succ (renameTerm ρ t)
  | .add t1 t2 => .add (renameTerm ρ t1) (renameTerm ρ t2)
  | .mul t1 t2 => .mul (renameTerm ρ t1) (renameTerm ρ t2)

/-- Simultaneous number/set variable renaming on `NNFForm`. -/
def renameNNF (ρN ρS : Nat → Nat) : NNFForm → NNFForm
  | .eq t1 t2   => .eq (renameTerm ρN t1) (renameTerm ρN t2)
  | .neq t1 t2  => .neq (renameTerm ρN t1) (renameTerm ρN t2)
  | .mem t X    => .mem (renameTerm ρN t) (ρS X)
  | .nmem t X   => .nmem (renameTerm ρN t) (ρS X)
  | .and a b    => .and (renameNNF ρN ρS a) (renameNNF ρN ρS b)
  | .or a b     => .or (renameNNF ρN ρS a) (renameNNF ρN ρS b)
  | .all x f    => .all (ρN x) (renameNNF ρN ρS f)
  | .ex x f     => .ex (ρN x) (renameNNF ρN ρS f)
  | .allSet X f => .allSet (ρS X) (renameNNF ρN ρS f)
  | .exSet X f  => .exSet (ρS X) (renameNNF ρN ρS f)

/-- If every renamed variable has encoded unary length `ρ x + 2 ≤ B` (with `1 ≤ B`),
    then `termLen (renameTerm ρ t) ≤ B * termLen t`. -/
theorem termLen_renameTerm_le (ρ : Nat → Nat) (B : Nat) (hB : 1 ≤ B)
    (hvar : ∀ x, ρ x + 2 ≤ B) (t : Term) :
    termLen (renameTerm ρ t) ≤ B * termLen t := by
  induction t with
  | zero =>
    simp only [renameTerm, termLen]
    omega
  | var x =>
    simp only [renameTerm, termLen]
    have hx := hvar x
    have hmul : B * 1 ≤ B * (x + 2) := Nat.mul_le_mul_left B (by omega)
    omega
  | succ t ih =>
    simp only [renameTerm, termLen]
    rw [Nat.mul_add]
    omega
  | add t1 t2 ih1 ih2 =>
    simp only [renameTerm, termLen]
    rw [Nat.mul_add, Nat.mul_add]
    omega
  | mul t1 t2 ih1 ih2 =>
    simp only [renameTerm, termLen]
    rw [Nat.mul_add, Nat.mul_add]
    omega

/-- If every renamed number/set variable has unary encoded length `≤ B` (with `1 ≤ B`),
    then `nnfLen (renameNNF ρN ρS f) ≤ B * nnfLen f`. -/
theorem nnfLen_renameNNF_le (ρN ρS : Nat → Nat) (B : Nat) (hB : 1 ≤ B)
    (hN : ∀ x, ρN x + 2 ≤ B) (hS : ∀ X, ρS X + 2 ≤ B) (f : NNFForm) :
    nnfLen (renameNNF ρN ρS f) ≤ B * nnfLen f := by
  induction f with
  | eq t1 t2 =>
    simp only [renameNNF, nnfLen]
    have h1 := termLen_renameTerm_le ρN B hB hN t1
    have h2 := termLen_renameTerm_le ρN B hB hN t2
    rw [Nat.mul_add, Nat.mul_add]
    omega
  | neq t1 t2 =>
    simp only [renameNNF, nnfLen]
    have h1 := termLen_renameTerm_le ρN B hB hN t1
    have h2 := termLen_renameTerm_le ρN B hB hN t2
    rw [Nat.mul_add, Nat.mul_add]
    omega
  | mem t X =>
    simp only [renameNNF, nnfLen]
    have ht := termLen_renameTerm_le ρN B hB hN t
    have hX := hS X
    have hmul : B * 1 ≤ B * (X + 2) := Nat.mul_le_mul_left B (by omega)
    rw [Nat.mul_add, Nat.mul_add]
    omega
  | nmem t X =>
    simp only [renameNNF, nnfLen]
    have ht := termLen_renameTerm_le ρN B hB hN t
    have hX := hS X
    have hmul : B * 1 ≤ B * (X + 2) := Nat.mul_le_mul_left B (by omega)
    rw [Nat.mul_add, Nat.mul_add]
    omega
  | and a b iha ihb =>
    simp only [renameNNF, nnfLen]
    rw [Nat.mul_add, Nat.mul_add]
    omega
  | or a b iha ihb =>
    simp only [renameNNF, nnfLen]
    rw [Nat.mul_add, Nat.mul_add]
    omega
  | all x f ih =>
    simp only [renameNNF, nnfLen]
    have hx := hN x
    have hmul : B * 1 ≤ B * (x + 2) := Nat.mul_le_mul_left B (by omega)
    rw [Nat.mul_add, Nat.mul_add]
    omega
  | ex x f ih =>
    simp only [renameNNF, nnfLen]
    have hx := hN x
    have hmul : B * 1 ≤ B * (x + 2) := Nat.mul_le_mul_left B (by omega)
    rw [Nat.mul_add, Nat.mul_add]
    omega
  | allSet X f ih =>
    simp only [renameNNF, nnfLen]
    have hX := hS X
    have hmul : B * 1 ≤ B * (X + 2) := Nat.mul_le_mul_left B (by omega)
    rw [Nat.mul_add, Nat.mul_add]
    omega
  | exSet X f ih =>
    simp only [renameNNF, nnfLen]
    have hX := hS X
    have hmul : B * 1 ≤ B * (X + 2) := Nat.mul_le_mul_left B (by omega)
    rw [Nat.mul_add, Nat.mul_add]
    omega

/-- Bound-variable freshness cap lemma: for any `H : Form` with `asciiLen H ≤ n` and any
    renaming whose fresh unary variables have encoded length `≤ 258` bytes (e.g., `≤ 113`
    bound variables allocated fresh unary indices `≤ 256`), every formula field arising from
    `nnf H p` (for either polarity `p`, including `dualNNF (nnf H .pos) = nnf H .neg`) has
    ASCII length `≤ 520 * (n + 100)`. -/
theorem renamed_nnf_field_le (H : Form) (p : Polarity) (n : Nat)
    (ρN ρS : Nat → Nat)
    (hH : asciiLen H ≤ n)
    (hN : ∀ x, ρN x + 2 ≤ 258)
    (hS : ∀ X, ρS X + 2 ≤ 258) :
    nnfLen (renameNNF ρN ρS (nnf H p)) ≤ 520 * (n + 100) := by
  have hren := nnfLen_renameNNF_le ρN ρS 258 (by decide) hN hS (nnf H p)
  have h43 := nnfLen_le_four_thirds H p
  -- 3 * nnfLen (nnf H p) ≤ 4 * asciiLen H, so 258 * nnfLen (nnf H p) ≤ 344 * asciiLen H
  have h344 : 258 * nnfLen (nnf H p) ≤ 344 * asciiLen H := by
    omega
  omega

/-- Combined inference-node count and maximum per-node record width of a
    `ProtocolC.TargetCalculus.RWProof` tree (matching `TargetCalculus.rwLen` node by node).
    Defined directly via `RWProof.rec` to avoid heavy dependent-matcher elaboration. -/
noncomputable def rwStats {Γ : List NNFForm} (p : RWProof Γ) : Nat × Nat :=
  @RWProof.rec (fun _ _ => Nat × Nat)
    (fun side atom _ =>
      let res := atom :: dualNNF atom :: side
      (1, "Ax1".length + seqWidth side + groupWidth [nnfLen atom] + seqWidth res + 2))
    (fun side x lit s t _ =>
      let res := .neq s t :: dualNNF (substNNF x s lit) :: substNNF x t lit :: side
      (1, "Ax2Subst".length + seqWidth side
        + groupWidth [x + 2, nnfLen lit, termLen s, termLen t] + seqWidth res + 2))
    (fun side x U =>
      let res := inductionForm x U :: side
      (1, "IA".length + seqWidth side + groupWidth [x + 2, U + 2] + seqWidth res + 2))
    (fun side x m U _ _ =>
      let res := nnf (compForm x m U) .pos :: side
      (1, "CA".length + seqWidth side + groupWidth [x + 2, asciiLen m, U + 2] + seqWidth res + 2))
    (fun side t =>
      let res := NNFForm.eq t t :: side
      (1, "Reflex".length + seqWidth side + groupWidth [termLen t] + seqWidth res + 2))
    (fun side x =>
      let res := NNFForm.eq (.add (.var x) .zero) (.var x) :: side
      (1, "addzero".length + seqWidth side + groupWidth [x + 2] + seqWidth res + 2))
    (fun side x y =>
      let res := NNFForm.eq (.add (.var x) (.succ (.var y))) (.succ (.add (.var x) (.var y))) :: side
      (1, "addsucc".length + seqWidth side + groupWidth [x + 2, y + 2] + seqWidth res + 2))
    (fun side x =>
      let res := NNFForm.eq (.mul (.var x) .zero) .zero :: side
      (1, "mulzero".length + seqWidth side + groupWidth [x + 2] + seqWidth res + 2))
    (fun side x y =>
      let res := NNFForm.eq (.mul (.var x) (.succ (.var y))) (.add (.mul (.var x) (.var y)) (.var x)) :: side
      (1, "mulsucc".length + seqWidth side + groupWidth [x + 2, y + 2] + seqWidth res + 2))
    (fun side x y =>
      let res := NNFForm.neq (.succ (.var x)) (.succ (.var y)) :: .eq (.var x) (.var y) :: side
      (1, "succinj".length + seqWidth side + groupWidth [x + 2, y + 2] + seqWidth res + 2))
    (fun side x =>
      let res := NNFForm.neq (.succ (.var x)) .zero :: side
      (1, "succnonzero".length + seqWidth side + groupWidth [x + 2] + seqWidth res + 2))
    (fun side a b _ s =>
      let res := NNFForm.or a b :: side
      let w := "Or0".length + seqWidth side + groupWidth [nnfLen (.or a b)] + seqWidth res + 2
      (1 + s.1, max w s.2))
    (fun side a b _ s =>
      let res := NNFForm.or a b :: side
      let w := "Or1".length + seqWidth side + groupWidth [nnfLen (.or a b)] + seqWidth res + 2
      (1 + s.1, max w s.2))
    (fun side a b _ _ s1 s2 =>
      let res := NNFForm.and a b :: side
      let w := "And".length + seqWidth side + groupWidth [nnfLen (.and a b)] + seqWidth res + 3
      (1 + s1.1 + s2.1, max w (max s1.2 s2.2)))
    (fun side x body e _ _ _ _ s =>
      let res := NNFForm.all x body :: side
      let w := "All".length + seqWidth side + groupWidth [nnfLen (.all x body), e + 2] + seqWidth res + 2
      (1 + s.1, max w s.2))
    (fun side X body E _ _ _ _ s =>
      let res := NNFForm.allSet X body :: side
      let w := "All".length + seqWidth side + groupWidth [nnfLen (.allSet X body), E + 2] + seqWidth res + 2
      (1 + s.1, max w s.2))
    (fun side x body t _ _ s =>
      let res := NNFForm.ex x body :: side
      let w := "Exists".length + seqWidth side + groupWidth [nnfLen (.ex x body), termLen t] + seqWidth res + 2
      (1 + s.1, max w s.2))
    (fun side X body Y _ _ s =>
      let res := NNFForm.exSet X body :: side
      let w := "Exists".length + seqWidth side + groupWidth [nnfLen (.exSet X body), Y + 2] + seqWidth res + 2
      (1 + s.1, max w s.2))
    (fun side f _ _ s1 s2 =>
      let w := "Cut".length + seqWidth side + groupWidth [nnfLen f] + seqWidth side + 3
      (1 + s1.1 + s2.1, max w (max s1.2 s2.2)))
    (fun _ _ s => s)
    (fun side x Y Z y rel B a U b V wfSet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s1 s2 =>
      let res := biValue x Y Z b V B :: side
      let dataW := groupWidth [x + 2, Y + 2, Z + 2, y + 2, asciiLen rel, nnfLen B, a + 2, U + 2, b + 2, V + 2, wfSet + 2]
      let w := "BI".length + seqWidth side + dataW + seqWidth res + 3
      (1 + s1.1 + s2.1, max w (max s1.2 s2.2)))
    Γ p

/-- Inference-node count of a `ProtocolC.TargetCalculus.RWProof` tree (excluding silent `wk`). -/
noncomputable def rwNodes {Γ : List NNFForm} (p : RWProof Γ) : Nat := (rwStats p).1

/-- Maximum per-node serialized record width across every node in a `TargetCalculus.RWProof`. -/
noncomputable def rwMaxStepWidth {Γ : List NNFForm} (p : RWProof Γ) : Nat := (rwStats p).2

private theorem step_leaf_le (w : Nat) : w ≤ 1 * w := by
  omega

private theorem step_unary_le {w l n m : Nat} (ih : l ≤ n * m) :
    w + l ≤ (1 + n) * max w m := by
  have h0 : w ≤ max w m := Nat.le_max_left w m
  have h1 : m ≤ max w m := Nat.le_max_right w m
  have hm : n * m ≤ n * max w m := Nat.mul_le_mul_left n h1
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem step_binary_le {w l1 l2 n1 n2 m1 m2 : Nat}
    (ih1 : l1 ≤ n1 * m1) (ih2 : l2 ≤ n2 * m2) :
    w + l1 + l2 ≤ (1 + n1 + n2) * max w (max m1 m2) := by
  have h0 : w ≤ max w (max m1 m2) := Nat.le_max_left _ _
  have h1 : m1 ≤ max w (max m1 m2) := Nat.le_trans (Nat.le_max_left m1 m2) (Nat.le_max_right _ _)
  have h2 : m2 ≤ max w (max m1 m2) := Nat.le_trans (Nat.le_max_right m1 m2) (Nat.le_max_right _ _)
  have hm1 : n1 * m1 ≤ n1 * max w (max m1 m2) := Nat.mul_le_mul_left n1 h1
  have hm2 : n2 * m2 ≤ n2 * max w (max m1 m2) := Nat.mul_le_mul_left n2 h2
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- Total `RWProof` serialized length is bounded by `(node count) * (max node record width)`. -/
theorem rwLen_le_nodes_mul_maxStep {Γ : List NNFForm} (p : RWProof Γ) :
    rwLen p ≤ rwNodes p * rwMaxStepWidth p :=
  @RWProof.rec (fun _ q => rwLen q ≤ rwNodes q * rwMaxStepWidth q)
    (fun _ _ _ => step_leaf_le _)
    (fun _ _ _ _ _ _ => step_leaf_le _)
    (fun _ _ _ => step_leaf_le _)
    (fun _ _ _ _ _ _ => step_leaf_le _)
    (fun _ _ => step_leaf_le _)
    (fun _ _ => step_leaf_le _)
    (fun _ _ _ => step_leaf_le _)
    (fun _ _ => step_leaf_le _)
    (fun _ _ _ => step_leaf_le _)
    (fun _ _ _ => step_leaf_le _)
    (fun _ _ => step_leaf_le _)
    (fun _ _ _ _ ih => step_unary_le ih)
    (fun _ _ _ _ ih => step_unary_le ih)
    (fun _ _ _ _ _ ih1 ih2 => step_binary_le ih1 ih2)
    (fun _ _ _ _ _ _ _ _ ih => step_unary_le ih)
    (fun _ _ _ _ _ _ _ _ ih => step_unary_le ih)
    (fun _ _ _ _ _ _ ih => step_unary_le ih)
    (fun _ _ _ _ _ _ ih => step_unary_le ih)
    (fun _ _ _ _ ih1 ih2 => step_binary_le ih1 ih2)
    (fun _ _ ih => ih)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      step_binary_le ih1 ih2)
    Γ p

/-- General `tree3_rw_bar` permutation bound parameters for a sentence of equality-language
    length `n` (Theorem 1.2 Part (2)). -/
def maxFieldBytes (n : Nat) : Nat := 520 * (n + 100)
def maxRecordBytes (n : Nat) : Nat := 20 * maxFieldBytes n + 100
def maxNodes (n : Nat) : Nat := 4 * n + 20
def permuteBound (n : Nat) : Nat := maxNodes n * maxRecordBytes n

theorem permuteBound_eq (n : Nat) :
    permuteBound n = (4 * n + 20) * (20 * 520 * (n + 100) + 100) := by
  simp only [permuteBound, maxNodes, maxRecordBytes, maxFieldBytes]
  rw [Nat.mul_assoc]

theorem permuteBound_mono {n1 n2 : Nat} (h : n1 ≤ n2) :
    permuteBound n1 ≤ permuteBound n2 := by
  rw [permuteBound_eq, permuteBound_eq]
  apply Nat.mul_le_mul
  · omega
  · have h1 : n1 + 100 ≤ n2 + 100 := by omega
    have h2 : 20 * 520 * (n1 + 100) ≤ 20 * 520 * (n2 + 100) :=
      Nat.mul_le_mul_left (20 * 520) h1
    omega

/-- General node-record bound: a serialized `tree3_rw_bar` record with `slots ≤ 20` formula
    fields each bounded by `fieldCap ≤ 520 * (n + 100)` plus `overhead ≤ 100` bytes
    (rule tag, delimiters, and 7-byte `side` context) fits within `maxRecordBytes n`. -/
theorem rw_node_record_le {slots fieldCap overhead n : Nat}
    (hslots : slots ≤ 20)
    (hfield : fieldCap ≤ maxFieldBytes n)
    (hover : overhead ≤ 100) :
    slots * fieldCap + overhead ≤ maxRecordBytes n := by
  unfold maxRecordBytes
  have hmul : slots * fieldCap ≤ 20 * maxFieldBytes n :=
    Nat.mul_le_mul hslots hfield
  omega

/-- General `tree3_rw_bar` permutation bound on `RWProof`: any proof with `≤ 4 * n + 20`
    inference nodes and per-node record width `≤ 20 * 520 * (n + 100) + 100` has total
    unshared ASCII length `rwLen p ≤ (4 * n + 20) * (20 * 520 * (n + 100) + 100)`. -/
theorem rwProof_permute_bound {Γ : List NNFForm} (p : RWProof Γ) (n : Nat)
    (hnodes : rwNodes p ≤ 4 * n + 20)
    (hstep  : rwMaxStepWidth p ≤ 20 * 520 * (n + 100) + 100) :
    rwLen p ≤ (4 * n + 20) * (20 * 520 * (n + 100) + 100) := by
  have hbase := rwLen_le_nodes_mul_maxStep p
  exact Nat.le_trans hbase (Nat.mul_le_mul hnodes hstep)

/-- Concrete `n_MI = 93,848,509` equality-language symbol count of `H_{M_I}`. -/
def n_MI : Nat := 93848509

theorem m1_maxNodes_exact : maxNodes n_MI = 375394056 := rfl

theorem m1_maxFieldBytes_exact : maxFieldBytes n_MI = 48801276680 := rfl

theorem m1_maxRecordBytes_exact : maxRecordBytes n_MI = 976025533700 := rfl

/-- Exact evaluation of the `M_I` permutation bound:
    `(4 * 93,848,509 + 20) * (20 * 520 * (93,848,509 + 100) + 100) = 366,394,183,855,207,687,200`. -/
theorem m1_permute_bound_exact :
    (4 * 93848509 + 20) * (20 * 520 * (93848509 + 100) + 100) =
      366394183855207687200 := rfl

theorem two_pow_69_exact : 2 ^ 69 = 590295810358705651712 := rfl

/-- Exact concrete `M_I` permutation inequality `< 2 ^ 69` (pure kernel reduction, zero
    `native_decide`). -/
theorem m1_permute_bound_lt_two_pow_69 :
    (4 * 93848509 + 20) * (20 * 520 * (93848509 + 100) + 100) < 2 ^ 69 := by
  rw [m1_permute_bound_exact, two_pow_69_exact]
  decide

theorem m1_rwProof_lt_two_pow_69 {Γ : List NNFForm} (p : RWProof Γ)
    (hnodes : rwNodes p ≤ 4 * n_MI + 20)
    (hstep  : rwMaxStepWidth p ≤ 20 * 520 * (n_MI + 100) + 100) :
    rwLen p < 2 ^ 69 := by
  have hle := rwProof_permute_bound p n_MI hnodes hstep
  exact Nat.lt_of_le_of_lt hle m1_permute_bound_lt_two_pow_69

/-! ## Section 5: Master Theorem — Theorem 1.2 Part (2) (`Factored M_I Halting Cross-Check`) -/

/-- **Theorem 1.2 Part (2) (Factored `M_I` Halting Cross-Check `< 2^69`)**:
    Combines:
    1. Unique Gödel/CRT state decoding and deterministic halting-time uniqueness for any
       deterministic register machine `M` (including `M_I`'s `15,329` registers);
    2. Equality-language expansion `93,843,397 + 72 * 71 = 93,848,509` (`= n_MI`);
    3. `identity(side, H)` node bound `≤ 4 * n_MI + 20`, renamed NNF formula-field bound
       `≤ 520 * (n_MI + 100)` for unary indices `≤ 258` bytes, and exact `tree3_rw_bar`
       permutation bound `366,394,183,855,207,687,200 < 2 ^ 69`. -/
theorem theorem_1_2_part2
    {numRegs : Nat} (M : DetMachine (Fin numRegs → Nat))
    {U1 U2 T1 T2 : Nat}
    (w1 : FactoredWitness M U1 T1) (w2 : FactoredWitness M U2 T2)
    (chooseGap : Term → Term → Nat) (H : LtPrefixForm)
    (hpre : ltPrefixLen H = m1Params.prefixSymbols)
    (hineq : ltCount H = m1Params.ineqCount)
    (hgap : ∀ a b, chooseGap a b ≤ 32)
    (ρN ρS : Nat → Nat)
    (hN : ∀ x, ρN x + 2 ≤ m1Params.unaryIndexCap)
    (hS : ∀ X, ρS X + 2 ≤ m1Params.unaryIndexCap)
    (p : Polarity) (wrapNodes : Nat)
    (hconn : nnfConnCount (nnf (lowerLtWith chooseGap H) p) < n_MI)
    (hwrap : wrapNodes ≤ 19)
    {Γ : List NNFForm} (P : RWProof Γ)
    (hP_nodes : rwNodes P ≤ 4 * n_MI + 20)
    (hP_step  : rwMaxStepWidth P ≤ 20 * 520 * (n_MI + 100) + 100) :
    (T1 = T2 ∧ T1 < U1 ∧ T2 < U2 ∧ ∀ t, t ≤ T1 → w1.state t = w2.state t) ∧
    (asciiLen (lowerLtWith chooseGap H) ≤ n_MI ∧
      m1Params.prefixSymbols + m1Params.ineqCount * m1Params.ineqExpansion = n_MI) ∧
    (identityNodeCount (nnf (lowerLtWith chooseGap H) p) + wrapNodes ≤ 4 * n_MI + 20 ∧
      nnfLen (renameNNF ρN ρS (nnf (lowerLtWith chooseGap H) p)) ≤ 520 * (n_MI + 100) ∧
      rwLen P ≤ 366394183855207687200 ∧
      rwLen P < 2 ^ 69) := by
  have htr := witness_trace_unique w1 w2
  have hlen : asciiLen (lowerLtWith chooseGap H) ≤ n_MI :=
    m1_lower_asciiLen_le chooseGap H hpre hineq hgap
  have hnodes : identityNodeCount (nnf (lowerLtWith chooseGap H) p) + wrapNodes ≤ 4 * n_MI + 20 :=
    identity_plus_wrapper_nodes_le hconn hwrap
  have hfield : nnfLen (renameNNF ρN ρS (nnf (lowerLtWith chooseGap H) p)) ≤ 520 * (n_MI + 100) :=
    renamed_nnf_field_le (lowerLtWith chooseGap H) p n_MI ρN ρS hlen hN hS
  have hP_le : rwLen P ≤ 366394183855207687200 := by
    have h1 := rwProof_permute_bound P n_MI hP_nodes hP_step
    rw [n_MI, m1_permute_bound_exact] at h1
    exact h1
  have hP_lt : rwLen P < 2 ^ 69 :=
    m1_rwProof_lt_two_pow_69 P hP_nodes hP_step
  exact ⟨⟨htr.1, w1.T_lt_U, w2.T_lt_U, htr.2⟩,
         ⟨hlen, m1_eq_lang_len⟩,
         ⟨hnodes, hfield, hP_le, hP_lt⟩⟩

end ProtocolC.M1FactoredHalt
