# `VerifiedReplay` JSON Interchange Schema (`verified_replay_cert_v1`)

This document specifies the untrusted JSON interchange format consumed by `export_real_shards.py --from-json` to emit pure-kernel Lean 4 certificates checked by `ProtocolC.VerifiedReplay` (`Lean 4.30.0-rc2`, `Init` ONLY, ZERO Mathlib, ZERO `native_decide`, ZERO `sorry`, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

## Trust Boundary

- **Untrusted:** Any Python proof generator, JSON serializer, or `export_real_shards.py`.
- **Trusted:** Only the Lean `4.30.0-rc2` kernel executing `ProtocolC.VerifiedReplay.checkDed` / `checkCutDAG` via `by rfl` and applying the kernel-proved soundness theorems `checkDed_sound`, `checkCutDAG_sound`, and `master_assembly_cert`.
- **Zero hash-trusting:** Optional `ast_sha256` fields in JSON are purely informational metadata for human cross-referencing; Lean's `checkCutDAG` enforces **exact syntactic `Formula` AST equality** (`==`) across every cut edge.

---

## 1. Expression Encoding (Direct Compatibility with `tree3_recurrence_proof.py`)

Terms and formulas use the exact JSON-array equivalent of `tree3_recurrence_proof.py`'s nested Python tuples.

### Terms (`sort = "t"`)

| Python / JSON Form | Lean `ProtocolC.VerifiedReplay.Term` | Meaning |
|---|---|---|
| `["v", i]` (`i : int >= 0`) | `Term.var i` | First-order number variable |
| `["0"]` | `Term.zero` | `0` |
| `["s", t]` | `Term.succ t` | `t + 1` |
| `["+", a, b]` | `Term.add a b` | `a + b` |
| `["*", a, b]` | `Term.mul a b` | `a * b` |

### Set Variables (`sort = "S"`)

| Python / JSON Form | Lean Representation | Meaning |
|---|---|---|
| `["V", X]` (`X : int >= 0`) | `X : Nat` | Second-order set variable |

### Formulas (`sort = "f"`)

| Python / JSON Form | Lean `ProtocolC.VerifiedReplay.Formula` | Meaning |
|---|---|---|
| `["=", a, b]` | `Formula.eq a b` | `a = b` |
| `["m", t, ["V", X]]` | `Formula.mem t X` | `t ∈ X` |
| `["!", p]` | `Formula.not p` | `¬ p` |
| `["&", p, q]` | `Formula.and p q` | `p ∧ q` |
| `["|", p, q]` | `Formula.or p q` | `p ∨ q` |
| `[">", p, q]` | `Formula.imp p q` | `p → q` |
| `["A", ["v", x], p]` | `Formula.allN x p` | `∀ x : ℕ, p` |
| `["E", ["v", x], p]` | `Formula.exN x p` | `∃ x : ℕ, p` |
| `["A", ["V", X], p]` | `Formula.allS X p` | `∀ X ⊆ ℕ, p` |
| `["E", ["V", X], p]` | `Formula.exS X p` | `∃ X ⊆ ℕ, p` |

---

## 2. Native Deduction Line Format (`DedStep`)

A `DedDAG` is a JSON array of line objects `[step_0, step_1, ..., step_{n-1}]`. Each line object has the exact triple from `tree3_recurrence_proof.Line`:

```json
{
  "rule": "<rule_name>",
  "parents": [0, 1],
  "data": [...]
}
```

### Supported Rules (Complete 1-to-1 Match to `tree3_recurrence_proof.py`)

| `rule` | `parents` | `data` | Lean `DedStep` |
|---|---|---|---|
| `"hyp"` | `[]` | `[f]` | `.hyp f` |
| `"reflex"` | `[]` | `[t]` | `.reflex t` |
| `"barNatPi11"` | `[]` | `[["v",x], mat, ["v",y], ["v",sl], ["V",U]]` | `.barNatPi11 x mat y sl U` |
| `"comp"` | `[]` | `[["v",x], mat, ["V",U]]` | `.comp x mat U` |
| `"addzero"` | `[]` | `[]` | `.addzero` |
| `"addsucc"` | `[]` | `[]` | `.addsucc` |
| `"mulzero"` | `[]` | `[]` | `.mulzero` |
| `"mulsucc"` | `[]` | `[]` | `.mulsucc` |
| `"succinj"` | `[]` | `[]` | `.succinj` |
| `"succnonzero"` | `[]` | `[]` | `.succnonzero` |
| `"spec"` | `[p]` | `[t]` (`sort = "t"`) | `.specN p t` |
| `"spec"` | `[p]` | `[["V", Y]]` (`sort = "S"`) | `.specS p Y` |
| `"gen"` | `[p]` | `[["v", x]]` | `.genN p x` |
| `"gen"` | `[p]` | `[["V", X]]` | `.genS p X` |
| `"intro"` | `[pHyp, pBody]` | `[]` | `.intro pHyp pBody` |
| `"both"` | `[pA, pB]` | `[]` | `.both pA pB` |
| `"left"` | `[p]` | `[]` | `.left p` |
| `"right"` | `[p]` | `[]` | `.right p` |
| `"apply"` | `[pImp, pPrem]` | `[]` | `.apply pImp pPrem` |
| `"em"` | `[]` | `[f]` | `.em f` |
| `"orleft"` | `[p]` | `[other]` | `.orleft p other` |
| `"orright"` | `[p]` | `[other]` | `.orright p other` |
| `"cases"` | `[pOr, pHL, pRL, pHR, pRR]` | `[]` | `.cases pOr pHL pRL pHR pRR` |
| `"notintro"` | `[pH, pPos, pNeg]` | `[]` | `.notintro pH pPos pNeg` |
| `"explode"` | `[pPos, pNeg]` | `[f]` | `.explode pPos pNeg f` |
| `"sym"` | `[p]` | `[]` | `.sym p` |
| `"trans"` | `[pA, pB]` | `[]` | `.trans pA pB` |
| `"cong"` | `[pEq]` | `[["v", x], tmpl_t]` | `.cong pEq x tmpl_t` |
| `"subst"` | `[pEq, pPrem]` | `[["v", x], tmpl_f]` | `.subst pEq pPrem x tmpl_f` |
| `"ind"` | `[pBase, pStep]` | `[["v", x], matrix]` | `.ind pBase pStep x matrix` |
| `"witness"` | `[pFact]` | `[["v", x], matrix, t]` | `.witnessN pFact x matrix t` |
| `"witness"` | `[pFact]` | `[["V", X], matrix, ["V", Y]]` | `.witnessS pFact X matrix Y` |
| `"open"` | `[pEx, pH, pC]` | `[["v", eig]]` | `.openN pEx pH pC eig` |
| `"open"` | `[pEx, pH, pC]` | `[["V", eig]]` | `.openS pEx pH pC eig` |

**Side conditions enforced inside Lean's kernel:**
- Every parent index must satisfy `0 <= p < current_line_idx` (and `current_line_idx < 2,097,151`).
- `spec` / `subst` / `ind` / `witness` / `open` reject any variable capture (`Formula.substN` / `substS` returns `none`).
- `gen` / `ind` / `open` enforce eigenvariable freshness across all open assumptions in context.
- `comp` enforces `matrix.isArith` and `U` not in `variables(matrix)`.
- `barNatPi11` enforces pairwise-distinct `(x, y, slack)`, `matrix = ∀S W, body` with `body.isArith`, `y ∉ variables(matrix)`, `slack ∉ free(matrix)`, `U ∉ variables(matrix)`.
- The final line of `DedDAG` must have **zero open assumptions**.

---

## 3. Top-Level JSON Envelopes

### A. Standalone `DedDAG` Certificate (`kind = "ded_dag"`)

```json
{
  "schema": "verified_replay_cert_v1",
  "kind": "ded_dag",
  "name": "m1d_pow2_total_unique",
  "target": ["A", ["V", 2], ...],
  "steps": [
    {"rule": "hyp", "parents": [], "data": [...]},
    ...
  ],
  "metadata": {
    "ast_sha256": "7bba940a...",
    "pr_rank": 0,
    "source_script": "closure/r2_b6_cap_rows/prove_b6_base_v0_106_107_195_discharge.py"
  }
}
```

### B. Multi-Cut `CutDAG` Certificate (`kind = "cut_dag"`)

```json
{
  "schema": "verified_replay_cert_v1",
  "kind": "cut_dag",
  "name": "r2_b6_multi_cut_shard",
  "nodes": [
    {
      "label": "M1d_pow2_total_unique",
      "premises": [],
      "target": ["A", ...],
      "steps": [ ... ],
      "claimed_cap": 1000000
    },
    {
      "label": "downstream_consumer",
      "premises": [0],
      "target": ["A", ...],
      "steps": [ ... ],
      "claimed_cap": 5000000
    }
  ],
  "tower_pow2_exp": 25,
  "metadata": {
    "notes": "Optional human metadata (not trusted by Lean)."
  }
}
```

**Multi-cut invariants enforced by `checkCutDAG`:**
1. **Strict acyclicity:** For node `i`, every `p ∈ premises` must satisfy `p < i`.
2. **Exact syntactic cut equality:** Node `i`'s `steps` must pass `checkDed` with conclusion **syntactically equal** to `A_{p_0} → A_{p_1} → ... → A_{p_{m-1}} → node.target` (right-nested `impChain`).
3. **Certified RW length bound:** `cutChainCost premEntries node.target (dedRWCost node.dag) <= node.claimed_cap`.
4. **Closed root sentence:** The final node's `target` must satisfy `target.isClosed = true` (zero free number variables and zero free set variables).
5. **Tower bound (`<= tower 1000`):** If `claimed_cap <= 2^k` with `k <= 65536` (provided via `tower_pow2_exp` or inferred as `claimed_cap.bit_length()`), `master_assembly_cert` immediately proves `HasClosedBoundedRWProof target (tower 1000)` without unfolding `tower 5..1000`.

---

## 4. Minimal Python Producer Snippet (for Astra / External Exporters)

```python
import json

def serialize_deduction(ded) -> list[dict]:
    def to_json(x):
        return [to_json(c) for c in x] if isinstance(x, tuple) else x
    return [
        {"rule": row.rule, "parents": list(row.parents), "data": [to_json(d) for d in row.data]}
        for row in ded.lines
    ]

cert = {
    "schema": "verified_replay_cert_v1",
    "kind": "ded_dag",
    "name": "my_closed_core",
    "target": serialize_deduction(d)[-1],  # replace with to_json(d.lines[-1].formula)
    "steps": serialize_deduction(d),
}
```

## 5. Translating & Kernel-Checking Any JSON Certificate

```powershell
$env:PYTHONDONTWRITEBYTECODE = "1"
python -B export_real_shards.py --from-json path\to\cert.json --out ProtocolC\MyCert.lean --module ProtocolC.MyCert
lean -j 1 -R . -o .build\ProtocolC\MyCert.olean ProtocolC\MyCert.lean
```

**Performance & RAM Guidance (Lean `4.30.0-rc2`, `< 900 MB` Peak RSS):**
- `export_real_shards.py` automatically interns repeated `Term` and `Formula` AST subexpressions into `private def` pools (`size_threshold=80, depth_limit=16`), keeping elaboration RAM low even on `9,011`-node formulas (`N1` `a2c42d9b`).
- Pass `-j 1` to `lean` on large multi-shard files to prevent parallel WHNF caches from multiplying peak heap usage across CPU threads.
- For deductions with `N > 250` lines, include `set_option maxRecDepth 32768` (pure stack limit, adds zero axioms).
- Never use `native_decide`; always verify `checkDed` / `checkCutDAG` by `rfl` and confirm `#print axioms` prints only subsets of `{propext, Classical.choice, Quot.sound}`.

---

## 6. Shared-DAG `dedRWCost` vs. Unshared ASCII `tree3_rw_bar` Length Bridge

`ProtocolC.VerifiedReplay.dedRWCost` measures **shared-DAG linear cost** over `DedDAG` lines, whereas the target proof calculus (`tree3_rw_bar` / `ProtocolC.ReceiptComposition.oneSidedBound` / `ProtocolC.CalculusConversion` Theorem 1.5 `L_RW_A3`) measures **unshared ASCII derivation length**.

`ProtocolC/RealShardReplay.lean` formally bridges the two inside Lean's kernel (`0` `sorry`, standard axioms only):
- `dedRWCost_le_oneSidedBound`: proves `dedRWCost dag ≤ ReceiptComposition.oneSidedBound S C W` for any `1 ≤ S`, `dag.length ≤ S`, and per-step bound `stepCost s ≤ 4 * W + 32`.
- `shared_dag_unshared_rw_le_tower_1000`: proves that any closed `dag` checked by `checkDed dag = some f` with unshared sequent parameters `1 ≤ S < 2^s`, `C + 14 < 2^c`, `W + 64 < 2^w`, and `8 + 3*s + 4*max(20 + 4*w, 9 + c + w) ≤ 65536` satisfies BOTH `ValidInStandardModel f` AND `ReceiptComposition.oneSidedBound S C W ≤ tower 1000` (which in turn is bounded by `CalculusConversion` Theorem 1.5 via `oneSidedBound_le_A3_master`).

**Honesty boundary on structural topology fixtures vs. verbatim replay:**
- **Verbatim mathematical replay** (`arith_comm_assoc_cert`, `p10_1_cert`, `multi_cut_pa_bridge_cert`, `m1d_pow2_total_unique_cert`, `p3_1c_finite_grid_pigeonhole_cert`, `p9_1_row_major_and_side_match_cert`, and JSON-imported `N1` `a2c42d9b`): every line and formula AST is exported 1-to-1 from the real repository proof and verified live by `checkDed`.
- **Structural topology & RW-budget fixture** (`LiveShardChecks.f1_99_plus_r1_dag_cert`, `104` nodes / `192` edges): uses indexed `addzero` identities (`f1Term k + 0 = f1Term k`) as node heads to exercise `checkCutDAG` on the full 99-F1 + 3-pin + R1 (`< 2^980`, PR rank `87`) edge topology and RW budget ceiling — it does **not** inline the `10^7`–`10^9`-line mathematical F1 derivations.

