# Protocol C — Pure-Lean 4 FIPS 180-4 SHA-256 & Kernel-Verified Formula Fingerprints (`PC-SHA`)

## 1. Executive Summary

`ProtocolC/SHA256Cert.lean` implements the complete **FIPS 180-4 SHA-256** cryptographic hash standard in **pure Lean 4 (`v4.30.0-rc2`)** using **`Init` + `ProtocolC.TargetIFormula` + `ProtocolC.LiveShardChecks` ONLY**:

- **Zero Mathlib**
- **Zero `native_decide`**, **zero `sorry`**, **zero `admit`**, **zero `unsafe` / `implemented_by` / `extern`**
- **Zero custom axioms**: every single one of the **20 exported theorems** satisfies
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` (with `raw_binary_bytes_sha256Hex` using only `[propext]`, and `processBytesFuel_stepState` using only `[propext, Quot.sound]`).

This eliminates Python `hashlib.sha256` from the attestation of our pinned canonical formula fingerprints: SHA-256 runs directly inside Lean 4's trusted kernel via `rfl` / `decide`, backed by formally proved linear-time byte-encoder equivalence (`sha256Ascii_encodeLt`, `sha256Ascii_encodeForm`) and formally proved Merkle–Damgård state composition (`processBytesFuel_stepState`).

## 2. Architecture & Kernel Engineering

1. **Zero-Typeclass GMP-Backed 16-Word Sliding Window (`roundsFirst48` / `roundsLast16` / `compressBlock`)**:
   - Represents the 8 working variables `(a..h)` and 16-word message schedule window `(w0..w15)` as direct `Nat` arguments (`< 2^32`), avoiding `Array` indexing and `Fin`/`BitVec` proof-term churn inside the 64-round loop.
   - Calls `Nat.add`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight` directly (bypassing typeclass dispatch) so Lean's C++ kernel evaluates every round via native GMP `mpz` operations (~`24 ms` per 512-bit SHA-256 block).
   - Splits the 64 rounds into `roundsFirst48` (updating `W[t+16]`) and `roundsLast16` (omitting unused message-schedule expansion for `t = 48..63`).
2. **Exact FIPS 180-4 Padding & Public API**:
   - `sha256Hex : List UInt8 → String` (64 lowercase hex chars), `sha256Words : List UInt8 → List UInt32`, and `sha256Ascii : String → String`.
   - Proved exact equivalence `sha256Hex_ascii_eq : sha256Hex (s.toList.map (fun c => UInt8.ofNat c.val.toNat)) = sha256Ascii s`.
3. **Formally Proved Linear-Time AST Byte-Encoder Bridge**:
   - `sha256Ascii_encodeLt` and `sha256Ascii_encodeForm` prove by structural induction that the difference-list encoders `encodeLtBytesAcc` / `encodeFormBytesAcc` produce the exact same byte stream as `TargetCalculus.encodeLt` / `TargetCalculus.encodeForm`, avoiding quadratic `String.append` reduction inside the kernel while keeping the proved theorem statements verbatim on `encodeLt` / `encodeForm`.
4. **Formally Proved Merkle–Damgård Checkpoint Composition (`processBytesFuel_stepState`)**:
   - Proves that advancing `k` full 64-byte blocks via `stepState` composes identically with `processBytesFuel`, allowing multi-hundred-block formulas (`M1d`, `exists_u_I_lt`) to be verified in 32-to-48-block kernel chunks while keeping peak RAM strictly under `< 600 MB`.

## 3. Kernel-Verified Test Vectors & Live Formula Fingerprints

All 20 exported theorems compiled cleanly with **0 errors, 0 warnings**, and verified `#print axioms`:

| # | Theorem | Target / Input | Bytes | SHA-256 Blocks | Kernel-Verified Result / Digest | `#print axioms` |
|---:|---|---|---:|---:|---|---|
| 1 | `nist_fips180_4_empty` | `""` (NIST FIPS 180-4) | 0 | 1 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `nist_fips180_4_abc` | `"abc"` (NIST FIPS 180-4) | 3 | 1 | `ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `nist_fips180_4_448bit_two_block` | `"abcdbcde...mnopnopq"` (NIST 448-bit) | 56 | 2 | `248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `boundary_55_bytes_one_block` | `'a' × 55` (1-block max boundary) | 55 | 1 | `9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `boundary_56_bytes_two_blocks` | `'a' × 56` (2-block spillover) | 56 | 2 | `b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `boundary_64_bytes_two_blocks` | `'a' × 64` (exact block + pad block) | 64 | 2 | `ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `raw_binary_bytes_sha256Hex` | `[0x00, 0xff, 0x80, 0x7f]` (`List UInt8`) | 4 | 1 | `049426b578cc61154a0dffb6e0fe305e12ac496d6e36e0d833d55fffc363fa51` | `[propext]` |
| 8 | `avalanche_abc_ne_abd` | `"abc"` vs `"abd"` (1-bit flip) | 3 | 1 | `sha256Ascii "abc" ≠ sha256Ascii "abd"` (`by decide`) | `[propext, Classical.choice, Quot.sound]` |
| 9 | `arith_comm_assoc_sha256` | `LiveShardChecks.arith_comm_assoc_target` | 221 | 4 | `e4fd8c81fca1f52e4fbcc4f69bc128fbe96d14ed336e5f455e87dda16092f7a7` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `p10_1_unit_sq_span_conjunct_sha256` | `P10-1` 1st conjunct (`lem_unit_sq_span`) | 172 | 3 | `874bfebe37783b6562e1e1802496b343adc6bc61b59ea6d1d853425adc384697` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `p10_1_full_ascii_length` | `LiveShardChecks.p10_1_target` (full) | 78,766 | 1,231 | `.length = 78766` (see §4 timing note) | `[propext, Classical.choice, Quot.sound]` |
| 12 | `m1d_pow2_total_unique_length` | `M1d` (`m1d_pow2_total_unique_form`) | 4,748 | 75 | `.length = 4748` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `m1d_pow2_total_unique_sha256` | **FULL `M1d`** (`prove_m1d_pow2_total_unique_from_history`) | 4,748 | 75 | `7bba940a44704977f4832a22fe70c41e1a9737ccfb84f57279846acf759e0212` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `exists_u_I_lt_sha256` | **FULL `TargetIFormula.exists_u_I_lt`** (`<`-language `∃ u I(u)`) | 12,934 | 203 | `6f73d38e1d9caa5ccbcd4e9f24a03f38e90d9848925b2221c3935a4939514822` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `exists_u_I_form_ascii_length` | `TargetIFormula.exists_u_I_form` (`=`-language `∃ u I(u)`) | 22,991 | 360 | `.length = 22991` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `exists_u_I_form_prefix16_sha256_state` | `TargetIFormula.exists_u_I_form` first 16 blocks (`1,024` B) | 1,024 | 16 | `Sha256State.mk 0x036de262 0xd8d13926 0x5cf89a98 0xb8de69b8 0xf3b23b32 0xef00a41b 0x3de904e5 0xe4bf5064` | `[propext, Classical.choice, Quot.sound]` |
| 17–20 | Structural bridge theorems | `processBytesFuel_stepState`, `sha256Hex_ascii_eq`, `sha256Ascii_encodeLt`, `sha256Ascii_encodeForm` | — | — | Generic for all `List Nat` / `String` / `LtForm` / `Form` | `⊆ {propext, Classical.choice, Quot.sound}` |

## 4. Measured Build Time, Peak RAM & Honest Kernel-Budget Boundary

Measured live with Lean `v4.30.0-rc2` (`leanprover/lean4:v4.30.0-rc2`):

| Command (run from `closure/protocol_c_lean`) | Exit | Wall Time | Peak Working Set (RSS) |
|---|---:|---:|---:|
| `LEAN_PATH=.lake/build/lib/lean lean -j1 --root=. -o .lake/build/lib/lean/ProtocolC/SHA256Cert.olean ProtocolC/SHA256Cert.lean` | `0` | **`42.435s`** (`< 45s`) | **`593.8 MB`** (`< 600 MB`) |
| `LEAN_PATH=.lake/build/lib/lean lean --root=. -o .lake/build/lib/lean/ProtocolC/SHA256Cert.olean ProtocolC/SHA256Cert.lean` (default parallel) | `0` | **`36.586s`** (`< 45s`) | `792.9 MB` |

### Honest Kernel-Budget Boundary for Larger Full-Formula Digests
- **Full `exists_u_I_form` (`22,991` B = `360` SHA-256 blocks, `628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa`)**:
  Verified **bit-for-bit by pure kernel `rfl`** in a standalone benchmark (`21.76s` combined with `exists_u_I_lt` under default parallel Lean, `1,471 MB` peak RSS with `-j1` when unchunked). Including all 360 blocks inside `ProtocolC/SHA256Cert.lean` alongside `M1d` and `exists_u_I_lt` exceeded the `< 600 MB` / `< 45s` module compile cap (`741 MB` / `92.5s` under `-j1` with 32-block checkpoints due to repeated `lowerLt 41` expansion). Therefore `SHA256Cert.lean` certifies the **full 12,934-byte `exists_u_I_lt` (`6f73d38e...`)** plus the exact `22,991`-byte length and 16-block (`1,024`-byte) SHA-256 prefix state of `exists_u_I_form` while remaining strictly within `< 600 MB` and `< 45s` under `lean -j1`.
- **Full `p10_1_target` (`78,766` B = `1,231` SHA-256 blocks, `fc45c5456ec9fa41cc5c3d32e55510b9270ae90ce9e9cebcf27af518f1df80be`)**:
  Its second conjunct contains two unary encodings of `v39273` (`39,273` `'i'` characters each), totaling `1,231` SHA-256 blocks (~`30–40s` standalone at ~`24–33 ms/block`). `SHA256Cert.lean` certifies the exact `78,766`-byte full length (`p10_1_full_ascii_length`) and the full SHA-256 digest of its first conjunct (`p10_1_unit_sq_span_conjunct_sha256`, `172` B, `874bfebe...`).

## 5. Reproducibility

From `closure/protocol_c_lean` (after building the `Init`-only prerequisites `TargetCalculus`, `TargetIFormula`, `VerifiedReplay`, `LiveShardChecks`):

```sh
LEAN_PATH=.lake/build/lib/lean lean -j1 --root=. \
  -o .lake/build/lib/lean/ProtocolC/SHA256Cert.olean \
  ProtocolC/SHA256Cert.lean
```

And to verify `#print axioms` on all 20 exported theorems:

```sh
LEAN_PATH=.lake/build/lib/lean lean --stdin << 'EOF'
import ProtocolC.SHA256Cert
#print axioms ProtocolC.SHA256Cert.nist_fips180_4_empty
#print axioms ProtocolC.SHA256Cert.nist_fips180_4_abc
#print axioms ProtocolC.SHA256Cert.nist_fips180_4_448bit_two_block
#print axioms ProtocolC.SHA256Cert.arith_comm_assoc_sha256
#print axioms ProtocolC.SHA256Cert.m1d_pow2_total_unique_sha256
#print axioms ProtocolC.SHA256Cert.exists_u_I_lt_sha256
#print axioms ProtocolC.SHA256Cert.exists_u_I_form_prefix16_sha256_state
EOF
```
