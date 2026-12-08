# Protocol C — Complete Shard & 99-Obligation DAG Kernel SHA-256 Certificates (`PC-SHARD-SHA`)

## 1. Executive Summary

`ProtocolC/ShardFingerprintCertificates.lean` completes **100% pure-Lean kernel cryptographic fingerprint verification** across all five canonical target artifacts, the 99-obligation dependency DAG (`ObligationDAG99`), and the two-published-axiom descriptor — **with ZERO Python `hashlib` attestation, ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, and ZERO custom axioms**:

- **Imports**: `ProtocolC.{SHA256Cert, TargetFormulaSHA256Full, TargetIFormula, ObligationDAG99}` (`Init`-only transitive closure — **0 Mathlib**)
- **Live Lean `v4.30.0-rc2` build (`lean -j 1`)**: **`EXIT=0`**, **0 errors, 0 warnings**, **`29.114s` (`< 45s`)**, **`506.4 MB` peak RSS (`< 520 MB`)**
- **`#print axioms` on ALL 7 exported theorems**: strictly `⊆ {propext, Classical.choice, Quot.sound}` (`dag99_b1_03_and_b2_03_hashes_present` uses ONLY `[propext]`; `dag99_canonical_merkle_commitment` uses ONLY `[propext, Quot.sound]`).

## 2. Kernel-Verified Certificates & Digests

| # | Exported Theorem | Verified Target / Statement | Bytes | SHA-256 Blocks | Kernel-Verified Digest / Result | `#print axioms` |
|---:|---|---|---:|---:|---|---|
| 1 | `neg_exists_u_I_form_full_sha256` | **FULL `B2-03` negated target** `encodeForm (.neg exists_u_I_form)` | `22,992` | `360` | `41d08c9caf0881049fdc7e3958148e8afdad5490129e8d823acd81f6c7478fb6` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `dag99CanonicalBytes_length` | Canonical `99 × 32`-byte big-endian binary serialization of `ObligationDAG99.allObligations` | `3,168` | `50` | `dag99CanonicalBytes.length = 3168` | `[propext, Quot.sound]` |
| 3 | `dag99_canonical_merkle_commitment` | **99-obligation DAG cryptographic root commitment** over all `99` consequent SHA-256 digests (`idx = 0..98`) | `3,168` | `50` | `a96787add6c686aaccb017d7494107b5e20466a9a3eccaae56feac7ed2f2bf81` | `[propext, Quot.sound]` |
| 4 | `dag99_b1_03_and_b2_03_hashes_present` | Explicit presence, non-zero, distinctness & internal AST-continuity edge witness `B1-03 (idx 2) → B2-03 (idx 5)` in `ObligationDAG99.internalEdges` | — | — | `B1-03 = 0x71308ec2...`, `B2-03 = 0x2c24f339...`, edge `⟨2, 5, 0x71308ec2..., 1024870⟩ ∈ internalEdges` | `[propext]` |
| 5 | `publishedAxiomsCanonDescriptor_length` | Canonical ASCII descriptor of `PA-01` (Kruskal 1960) & `PA-02-n3` (Friedman 2001) | `116` | `2` | `.length = 116` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `published_axioms_canon_sha256` | **Two-published-axiom canonical fingerprint** (zero FOM #271–#273 axioms) | `116` | `2` | `5b76048e631c20be1fccf312fb45f0e7100c1fa10adfe4484b83808217465ce2` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `all_five_canonical_target_digests_verified` | **Unified 5-target pure-kernel certificate** bundling all 5 canonical target SHA-256 digests | `69,225` total | `1,088` total | `6f73d38e...` ∧ `628023bb...` ∧ `3d7ade98...` ∧ `41d08c9c...` ∧ `9371b8c7...` | `[propext, Classical.choice, Quot.sound]` |

### Unified Five-Target Pure-Kernel Digest Table (`all_five_canonical_target_digests_verified`)

| Target | Lean Expression | Bytes | Kernel-Verified SHA-256 Digest |
|---|---|---:|---|
| `<`-language `∃ u I(u)` | `encodeLt exists_u_I_lt` | `12,934` | `6f73d38e1d9caa5ccbcd4e9f24a03f38e90d9848925b2221c3935a4939514822` |
| `=`-language `∃ u I(u)` (`B1-03` consequent) | `encodeForm exists_u_I_form` | `22,991` | `628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa` |
| RW/Tait NNF `∃ u I(u)` | `encodeNNF (nnf exists_u_I_form .pos)` | `22,991` | `3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e` |
| `B2-03` negated target `!∃ u I(u)` | `encodeForm (.neg exists_u_I_form)` | `22,992` | `41d08c9caf0881049fdc7e3958148e8afdad5490129e8d823acd81f6c7478fb6` |
| A2 Rank-28 PR Control Table | `A2LifetimeRank28.serializePRTable a2ControlTable` | `308` | `9371b8c72686d596c4847da0033f7bdeedf70e950d51755fab4d307b7eed295b` |

## 3. Build, Peak RAM & Static Audit Verification

- **Toolchain**: `leanprover/lean4:v4.30.0-rc2`
- **Command** (run from `closure/protocol_c_lean`):
  ```sh
  LEAN_PATH=.lake/build/lib/lean lean -j 1 -R . \
    -o .lake/build/lib/lean/ProtocolC/ShardFingerprintCertificates.olean \
    ProtocolC/ShardFingerprintCertificates.lean
  ```
- **Exit code**: `0` (**0 errors, 0 warnings**)
- **Wall-clock time**: **`29.114s`** (`< 45s`)
- **Peak Working Set (RSS)**: **`506.4 MB`** (`< 520 MB`)
- **Static & lexical Lean audit (`audit_lean_axioms_and_native_decide.py`)**:
  - `imports`: `['ProtocolC.SHA256Cert', 'ProtocolC.TargetFormulaSHA256Full', 'ProtocolC.TargetIFormula', 'ProtocolC.ObligationDAG99']` (`0` Mathlib)
  - `native_decide`: `0`, `sorry`: `0`, `admit`: `0`, `axiom`: `0`, `unsafe`: `0`, `implemented_by`: `0`, `extern`: `0`, `ofReduceBool`: `0`, `trustCompiler`: `0`
  - `0` UTF-8 BOMs, `0` hardcoded paths.
