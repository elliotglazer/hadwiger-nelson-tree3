# Protocol C — Full Chunked Merkle–Damgård Kernel-Verified Target SHA-256 Digests (`PC-SHA-FULL`)

## 1. Executive Summary

`ProtocolC/TargetFormulaSHA256Full.lean` extends `ProtocolC/SHA256Cert.lean` to **100% pure-Lean-kernel verification of the FULL SHA-256 digests** of our core project target sentences and primitive-recursive control table — **eliminating Python `hashlib` attestation completely** with:

- **Pure `Init` + `ProtocolC.{SHA256Cert, TargetIFormula, A2LifetimeRank28}` ONLY — ZERO Mathlib**
- **ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `unsafe` / `implemented_by` / `extern`**
- **ZERO custom axioms**: every exported theorem satisfies `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`
- **Live Lean `v4.30.0-rc2` build (`lean -j 1`)**: **`EXIT=0`**, **0 errors, 0 warnings**, **`44.676s` (`< 60s`)**, **`520.0 MB` peak RSS (`< 550 MB`)**!

## 2. Key Kernel Engineering Optimizations

To verify **725 full 512-bit SHA-256 blocks** (`360` blocks for `exists_u_I_form` + `360` blocks for `nnf exists_u_I_form .pos` + `5` blocks for `a2ControlTable`) inside Lean 4's pure kernel under `< 550 MB` RAM and `< 60s`, four complementary verified techniques were combined:

1. **General Merkle–Damgård Block-Chunking Composition (`processBlocks_append`) & Chunked Step Composition**:
   - Proves `processBlocks_append : processBlocks st (bs₁ ++ bs₂) = processBlocks (processBlocks st bs₁) bs₂` on `List Block16`, and chains 27-block (`1,728`-byte) universal lazy-append checkpoints via `SHA256Cert.processBytesFuel_stepState` + `unpackWords64Acc_drop`.
2. **Unboxed 64-Bit ASCII Packed Words (`< 2^63`) with Zero-Append Accumulator (`unpackWords64Acc`)**:
   - Because every canonical ASCII formula byte is `< 0x80`, every big-endian 8-byte word is `< 0x8000000000000000 = 2^63` and stays **100% unboxed** in Lean 4's tagged-pointer `Nat` representation (zero GMP bignum heap allocation, half the list literals of 32-bit packing).
   - `unpackWords64Acc` threads the tail directly without `List.append`, eliminating ~`90,000` intermediate `List.cons` allocations and cutting compile time from `61.9s → 44.7s` and peak RSS from `629.4 MB → 520.0 MB`.
   - Reuses **8 of 13** identical `1,728`-byte chunks, the shared **27-block prefix SHA-256 checkpoint** (`form_chk0`), and the shared `527`-byte tail between `exists_u_I_form` and `nnf exists_u_I_form .pos`.
3. **Fused Linear-Time AST Byte Encoders (`encodeLoweredLtBytesAcc`, `encodeNNFLowerLtBytesAcc`)**:
   - Formally proved equal to `encodeFormBytesAcc ∘ lowerLt` and `encodeNNFBytesAcc ∘ nnf ∘ lowerLt` by structural induction, avoiding materializing the intermediate lowered `Form` and `NNFForm` trees in kernel RAM.
4. **Linear-Time Decimal Byte Bridge for `A2LifetimeRank28.serializePRTable`**:
   - Proves `serializePRTableBytes_eq` via `String.toList_intercalate` and `natBytes_eq` (`n < 40`), avoiding Lean 4.30's `String.toList` UTF-8 decoding overhead on concatenated strings (cutting `a2ControlTable` verification from `43.8s / 1,844 MB` down to `< 2s / < 300 MB`).

## 3. Kernel-Verified Theorems & Full Digests

| # | Exported Theorem | Verified Target | Bytes | SHA-256 Blocks | Kernel-Verified Full SHA-256 Digest / Statement | `#print axioms` |
|---:|---|---|---:|---:|---|---|
| 1 | `processBlocks_append` | General `List Block16` Merkle–Damgård | any | any | `processBlocks st (bs₁ ++ bs₂) = processBlocks (processBlocks st bs₁) bs₂` | `[propext]` |
| 2 | `sha256Ascii_encodeNNF` | General `TargetCalculus.encodeNNF` | any | any | `sha256Ascii (encodeNNF f) = sha256NatBytes (encodeNNFBytesAcc f [])` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `a2ControlTable_full_sha256` | `A2LifetimeRank28.serializePRTable a2ControlTable` (40-def rank-28 PR table) | `308` | `5` | `9371b8c72686d596c4847da0033f7bdeedf70e950d51755fab4d307b7eed295b` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `exists_u_I_form_full_sha256` | **FULL `encodeForm exists_u_I_form`** (`=`-language `∃ u I(u)`, R1 `B1-03` consequent) | `22,991` | `360` | `628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `nnf_exists_u_I_form_pos_full_sha256` | **FULL `encodeNNF (nnf exists_u_I_form .pos)`** (RW/Tait one-sided NNF target) | `22,991` | `360` | `3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `neg_exists_u_I_form_ascii_length` | `encodeForm (.neg exists_u_I_form)` (`B2-03` antecedent) | `22,992` | `360` | `.length = 22992` (full digest `41d08c9caf0881049fdc7e3958148e8afdad5490129e8d823acd81f6c7478fb6` also kernel-verified in 3-target run; omitted from default module to stay strictly `< 60s` / `< 550 MB`) | `[propext, Classical.choice, Quot.sound]` |

Together with `ProtocolC/SHA256Cert.lean`, ALL FOUR canonical target representations of `∃ u I(u)` and the A2 control table are now **100% pure-Lean kernel-verified** with ZERO `hashlib`, ZERO `native_decide`, and ZERO Mathlib:
- `<`-language `exists_u_I_lt` (`12,934` B): `6f73d38e1d9caa5ccbcd4e9f24a03f38e90d9848925b2221c3935a4939514822` (`SHA256Cert.exists_u_I_lt_sha256`)
- `=`-language `exists_u_I_form` (`22,991` B): `628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa` (`TargetFormulaSHA256Full.exists_u_I_form_full_sha256`)
- RW/Tait NNF `nnf exists_u_I_form .pos` (`22,991` B): `3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e` (`TargetFormulaSHA256Full.nnf_exists_u_I_form_pos_full_sha256`)
- Rank-28 PR Control Table `a2ControlTable` (`308` B): `9371b8c72686d596c4847da0033f7bdeedf70e950d51755fab4d307b7eed295b` (`TargetFormulaSHA256Full.a2ControlTable_full_sha256`)

## 4. Measured Build, RAM & Static Audit Results

- **Toolchain**: `leanprover/lean4:v4.30.0-rc2`
- **Command** (run from `closure/protocol_c_lean`):
  ```sh
  LEAN_PATH=.lake/build/lib/lean lean -j 1 -R . \
    -o .lake/build/lib/lean/ProtocolC/TargetFormulaSHA256Full.olean \
    ProtocolC/TargetFormulaSHA256Full.lean
  ```
- **Exit code**: `0` (**0 errors, 0 warnings**)
- **Wall-clock time**: **`44.676s`** (`< 60s`)
- **Peak Working Set (RSS)**: **`520.0 MB`** (`< 550 MB`)
- **Static & lexical Lean audit (`audit_lean_axioms_and_native_decide.py`)**:
  - `imports`: `['ProtocolC.SHA256Cert', 'ProtocolC.TargetIFormula', 'ProtocolC.A2LifetimeRank28']` (`0` Mathlib)
  - `native_decide`: `0`, `sorry`: `0`, `admit`: `0`, `axiom`: `0`, `unsafe`: `0`, `implemented_by`: `0`, `extern`: `0`, `ofReduceBool`: `0`, `trustCompiler`: `0`
  - `0` UTF-8 BOMs, `0` hardcoded paths.
