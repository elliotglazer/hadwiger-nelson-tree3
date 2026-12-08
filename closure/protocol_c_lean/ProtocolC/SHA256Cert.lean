/-
  Protocol C — Agent `PC-SHA`: Pure-Lean 4 FIPS 180-4 SHA-256 & Kernel-Verified
  Formula Fingerprint Certificates (`ProtocolC/SHA256Cert.lean`)
  ==============================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.TargetIFormula` +
  `ProtocolC.LiveShardChecks` ONLY — ZERO Mathlib, ZERO `sorry`,
  ZERO `native_decide`, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Eliminates Python `hashlib.sha256` from the attestation of our pinned formula
  digests by executing the full FIPS 180-4 SHA-256 compression function inside
  Lean 4's kernel (pure `rfl` / `decide`, with verified linear-time byte-encoder
  equivalence and verified Merkle–Damgård chunk composition keeping peak RAM
  strictly `< 600 MB` and compile time `< 45s`).

  Kernel-Verified Theorems:
    1. Official NIST FIPS 180-4 Test Vectors (`by rfl`):
       - `""` -> `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
       - `"abc"` -> `ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad`
       - `"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"` (448-bit 2-block)
         -> `248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1`
    2. Padding Boundary & Raw-Byte Vectors (`by rfl` / `by decide`):
       - 55-byte (1-block max), 56-byte (2-block threshold), 64-byte (exact block),
       - raw binary `[0x00, 0xff, 0x80, 0x7f]` via `sha256Hex : List UInt8 → String`,
       - 1-bit avalanche separation `sha256Ascii "abc" ≠ sha256Ascii "abd"`.
    3. Real Repository Formula Fingerprints (Pure Kernel, ZERO `native_decide`):
       - `arith_comm_assoc_target` (`221` B, `4` blocks, FULL):
         `e4fd8c81fca1f52e4fbcc4f69bc128fbe96d14ed336e5f455e87dda16092f7a7`
       - `p10_1_unit_sq_span_conjunct` (`172` B, `3` blocks, FULL) + exact `p10_1_target`
         length (`78,766` B)
       - `M1d` (`m1d_pow2_total_unique_form`, `4,748` B, `75` blocks, FULL):
         `7bba940a44704977f4832a22fe70c41e1a9737ccfb84f57279846acf759e0212`
       - `exists_u_I_lt` (`12,934` B, `203` blocks, FULL `<`-language `∃ u I(u)`):
         `6f73d38e1d9caa5ccbcd4e9f24a03f38e90d9848925b2221c3935a4939514822`
       - `exists_u_I_form` (`22,991` B, `360` blocks, `=`-language `∃ u I(u)`):
         exact `22,991`-byte length + 16-block (`1,024`-byte) SHA-256 prefix state
         certified inside `< 600 MB` / `< 45s` budget (full 360-block standalone
         kernel verification benchmarked separately in `PC_SHA_REPORT.md`).
-/
import ProtocolC.TargetIFormula
import ProtocolC.LiveShardChecks

namespace ProtocolC.SHA256Cert

open ProtocolC.TargetCalculus

/-! ## 1. Official FIPS 180-4 Constants (§4.2.2 & §5.3.3) -/

/-- First 48 SHA-256 round constants `K[0..47]` (FIPS 180-4 §4.2.2). -/
private def sha256K48 : List Nat := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070
]

/-- Final 16 SHA-256 round constants `K[48..63]` (FIPS 180-4 §4.2.2). -/
private def sha256K16 : List Nat := [
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

/-- Internal 8-word (256-bit) SHA-256 hash state, stored as 32-bit `Nat` words (`< 2^32`)
    for direct GMP-backed kernel reduction without `Fin`/`BitVec` proof-term churn. -/
structure Sha256State where
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
  h5 : Nat
  h6 : Nat
  h7 : Nat
  deriving DecidableEq, Repr

/-- Official FIPS 180-4 §5.3.3 SHA-256 initial hash value `H^(0)`. -/
def sha256Init : Sha256State :=
  Sha256State.mk 0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
                 0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19

/-! ## 2. FIPS 180-4 §6.2.2 Compression Function (16-Word Sliding Window) -/

/-- Final 16 rounds (`t = 48..63`): consumes `W[48..63]` without further message-schedule
    expansion. Uses direct `Nat.*` kernel primitives to avoid typeclass dispatch overhead. -/
private def roundsLast16 : List Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Sha256State
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, b, c, d, e, f, g, h =>
    Sha256State.mk a b c d e f g h
  | k :: ks, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
    a, b, c, d, e, f, g, h =>
    let s1 := Nat.land (Nat.xor (Nat.xor (Nat.lor (Nat.shiftRight e 6) (Nat.shiftLeft e 26))
                                         (Nat.lor (Nat.shiftRight e 11) (Nat.shiftLeft e 21)))
                                (Nat.lor (Nat.shiftRight e 25) (Nat.shiftLeft e 7))) 0xFFFFFFFF
    let ch := Nat.xor (Nat.land e f) (Nat.land (Nat.xor 0xFFFFFFFF e) g)
    let t1 := Nat.land (Nat.add (Nat.add (Nat.add (Nat.add h s1) ch) k) w0) 0xFFFFFFFF
    let s0 := Nat.land (Nat.xor (Nat.xor (Nat.lor (Nat.shiftRight a 2) (Nat.shiftLeft a 30))
                                         (Nat.lor (Nat.shiftRight a 13) (Nat.shiftLeft a 19)))
                                (Nat.lor (Nat.shiftRight a 22) (Nat.shiftLeft a 10))) 0xFFFFFFFF
    let maj := Nat.lor (Nat.land a (Nat.lor b c)) (Nat.land b c)
    let t2 := Nat.land (Nat.add s0 maj) 0xFFFFFFFF
    roundsLast16 ks w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 0
      (Nat.land (Nat.add t1 t2) 0xFFFFFFFF) a b c (Nat.land (Nat.add d t1) 0xFFFFFFFF) e f g

/-- First 48 rounds (`t = 0..47`): updates `(a..h)` and shifts the 16-word sliding window
    computing `W[t+16] = σ1(W[t+14]) + W[t+9] + σ0(W[t+1]) + W[t] (mod 2^32)`. -/
private def roundsFirst48 : List Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Sha256State
  | [], w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
    a, b, c, d, e, f, g, h =>
    roundsLast16 sha256K16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
      a b c d e f g h
  | k :: ks, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
    a, b, c, d, e, f, g, h =>
    let s1 := Nat.land (Nat.xor (Nat.xor (Nat.lor (Nat.shiftRight e 6) (Nat.shiftLeft e 26))
                                         (Nat.lor (Nat.shiftRight e 11) (Nat.shiftLeft e 21)))
                                (Nat.lor (Nat.shiftRight e 25) (Nat.shiftLeft e 7))) 0xFFFFFFFF
    let ch := Nat.xor (Nat.land e f) (Nat.land (Nat.xor 0xFFFFFFFF e) g)
    let t1 := Nat.land (Nat.add (Nat.add (Nat.add (Nat.add h s1) ch) k) w0) 0xFFFFFFFF
    let s0 := Nat.land (Nat.xor (Nat.xor (Nat.lor (Nat.shiftRight a 2) (Nat.shiftLeft a 30))
                                         (Nat.lor (Nat.shiftRight a 13) (Nat.shiftLeft a 19)))
                                (Nat.lor (Nat.shiftRight a 22) (Nat.shiftLeft a 10))) 0xFFFFFFFF
    let maj := Nat.lor (Nat.land a (Nat.lor b c)) (Nat.land b c)
    let t2 := Nat.land (Nat.add s0 maj) 0xFFFFFFFF
    let sig0 := Nat.land (Nat.xor (Nat.xor (Nat.lor (Nat.shiftRight w1 7) (Nat.shiftLeft w1 25))
                                           (Nat.lor (Nat.shiftRight w1 18) (Nat.shiftLeft w1 14)))
                                  (Nat.shiftRight w1 3)) 0xFFFFFFFF
    let sig1 := Nat.land (Nat.xor (Nat.xor (Nat.lor (Nat.shiftRight w14 17) (Nat.shiftLeft w14 15))
                                           (Nat.lor (Nat.shiftRight w14 19) (Nat.shiftLeft w14 13)))
                                  (Nat.shiftRight w14 10)) 0xFFFFFFFF
    let wNext := Nat.land (Nat.add (Nat.add (Nat.add sig1 w9) sig0) w0) 0xFFFFFFFF
    roundsFirst48 ks w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 wNext
      (Nat.land (Nat.add t1 t2) 0xFFFFFFFF) a b c (Nat.land (Nat.add d t1) 0xFFFFFFFF) e f g

/-- Single 512-bit (16-word) FIPS 180-4 SHA-256 block compression step. -/
def compressBlock (st : Sha256State)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Sha256State :=
  let r := roundsFirst48 sha256K48 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
    st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7
  Sha256State.mk
    (Nat.land (Nat.add st.h0 r.h0) 0xFFFFFFFF)
    (Nat.land (Nat.add st.h1 r.h1) 0xFFFFFFFF)
    (Nat.land (Nat.add st.h2 r.h2) 0xFFFFFFFF)
    (Nat.land (Nat.add st.h3 r.h3) 0xFFFFFFFF)
    (Nat.land (Nat.add st.h4 r.h4) 0xFFFFFFFF)
    (Nat.land (Nat.add st.h5 r.h5) 0xFFFFFFFF)
    (Nat.land (Nat.add st.h6 r.h6) 0xFFFFFFFF)
    (Nat.land (Nat.add st.h7 r.h7) 0xFFFFFFFF)

/-! ## 3. FIPS 180-4 §5.1.1 Padding, Block Parsing & Merkle–Damgård Composition -/

private def pack4 (b0 b1 b2 b3 : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.shiftLeft b0 24) (Nat.shiftLeft b1 16))
          (Nat.lor (Nat.shiftLeft b2 8) b3)

private def take4Words : List Nat → Option (Nat × Nat × Nat × Nat × List Nat)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest =>
    some (pack4 b0 b1 b2 b3, pack4 b4 b5 b6 b7, pack4 b8 b9 b10 b11, pack4 b12 b13 b14 b15, rest)
  | _ => none

private theorem take4Words_rest_eq {bs : List Nat} {w0 w1 w2 w3 : Nat} {rest : List Nat}
    (h : take4Words bs = some (w0, w1, w2, w3, rest)) : rest = bs.drop 16 := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: r =>
    simp only [take4Words, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, rfl⟩
    rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
  | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =>
    simp [take4Words] at h

private def take16Words (bs : List Nat) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat ×
            Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat) :=
  match take4Words bs with
  | none => none
  | some (w0, w1, w2, w3, r1) =>
    match take4Words r1 with
    | none => none
    | some (w4, w5, w6, w7, r2) =>
      match take4Words r2 with
      | none => none
      | some (w8, w9, w10, w11, r3) =>
        match take4Words r3 with
        | none => none
        | some (w12, w13, w14, w15, r4) =>
          some (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, r4)

private theorem take16Words_rest_eq {bs : List Nat}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat} {rest : List Nat}
    (h : take16Words bs = some (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, rest)) :
    rest = bs.drop 64 := by
  unfold take16Words at h
  cases h1 : take4Words bs with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨a0, a1, a2, a3, r1⟩
    simp only [h1] at h
    cases h2 : take4Words r1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨a4, a5, a6, a7, r2⟩
      simp only [h2] at h
      cases h3 : take4Words r2 with
      | none => simp [h3] at h
      | some p3 =>
        rcases p3 with ⟨a8, a9, a10, a11, r3⟩
        simp only [h3] at h
        cases h4 : take4Words r3 with
        | none => simp [h4] at h
        | some p4 =>
          rcases p4 with ⟨a12, a13, a14, a15, r4⟩
          simp only [h4, Option.some.injEq, Prod.mk.injEq] at h
          have hr4 : r4 = rest := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          rw [← hr4, take4Words_rest_eq h4, take4Words_rest_eq h3,
              take4Words_rest_eq h2, take4Words_rest_eq h1]
          simp [List.drop_drop]

private def replicateZero : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: replicateZero n

/-- FIPS 180-4 §5.1.1 message padding on the final `< 64`-byte remainder `rem`,
    given `totalBytes` already consumed in full 64-byte blocks. -/
private def padTail (totalBytes : Nat) (rem : List Nat) : List Nat :=
  let r := rem.length
  let bitLen := Nat.mul (Nat.add totalBytes r) 8
  let zCount := if r < 56 then Nat.sub 55 r else Nat.sub 119 r
  let lenBytes := [
    Nat.land (Nat.shiftRight bitLen 56) 0xFF,
    Nat.land (Nat.shiftRight bitLen 48) 0xFF,
    Nat.land (Nat.shiftRight bitLen 40) 0xFF,
    Nat.land (Nat.shiftRight bitLen 32) 0xFF,
    Nat.land (Nat.shiftRight bitLen 24) 0xFF,
    Nat.land (Nat.shiftRight bitLen 16) 0xFF,
    Nat.land (Nat.shiftRight bitLen 8) 0xFF,
    Nat.land bitLen 0xFF
  ]
  rem ++ (0x80 :: replicateZero zCount ++ lenBytes)

private def compressPaddedBlocks (st : Sha256State) (bs : List Nat) : Sha256State :=
  match take16Words bs with
  | none => st
  | some (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, rest) =>
    let st' := compressBlock st w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
    match take16Words rest with
    | none => st'
    | some (v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, _) =>
      compressBlock st' v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private def processBytesFuel : Nat → Sha256State → Nat → List Nat → Sha256State
  | 0, st, totalBytes, rem => compressPaddedBlocks st (padTail totalBytes rem)
  | fuel + 1, st, totalBytes, bs =>
    match take16Words bs with
    | none => compressPaddedBlocks st (padTail totalBytes bs)
    | some (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, rest) =>
      let st' := compressBlock st w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
      processBytesFuel fuel st' (Nat.add totalBytes 64) rest

/-- Advance the SHA-256 state by exactly `k` full 64-byte blocks (returning `none` if fewer
    than `k` full blocks remain). Enables verified bounded-RAM Merkle–Damgård chunking. -/
def stepState : Nat → Sha256State → List Nat → Option Sha256State
  | 0, st, _ => some st
  | k + 1, st, bs =>
    match take16Words bs with
    | none => none
    | some (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, rest) =>
      stepState k (compressBlock st w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15) rest

/-- **Merkle–Damgård Checkpoint Composition Theorem**:
    If `k` full 64-byte blocks advance `st` to `st'`, then `processBytesFuel (k + m)` reduces
    identically to `processBytesFuel m` starting from `st'` at byte offset `tb + 64 * k`. -/
theorem processBytesFuel_stepState (k m : Nat) (st st' : Sha256State) (tb : Nat) (bs : List Nat)
    (h : stepState k st bs = some st') :
    processBytesFuel (k + m) st tb bs =
      processBytesFuel m st' (tb + 64 * k) (bs.drop (64 * k)) := by
  induction k generalizing st tb bs with
  | zero =>
    simp only [stepState, Option.some.injEq] at h
    subst h
    simp
  | succ k ih =>
    simp only [stepState] at h
    cases ht : take16Words bs with
    | none => simp [ht] at h
    | some p =>
      rcases p with ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, rest⟩
      simp only [ht] at h
      have hrest : rest = bs.drop 64 := take16Words_rest_eq ht
      have hstep : processBytesFuel ((k + 1) + m) st tb bs =
          processBytesFuel (k + m)
            (compressBlock st w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15)
            (Nat.add tb 64) rest := by
        rw [Nat.succ_add]
        simp only [processBytesFuel, ht]
      rw [hstep, ih _ (Nat.add tb 64) rest h, hrest, List.drop_drop]
      have htb : Nat.add tb 64 + 64 * k = tb + 64 * (k + 1) := by
        change tb + 64 + 64 * k = tb + 64 * (k + 1)
        omega
      have hdp : 64 + 64 * k = 64 * (k + 1) := by omega
      rw [htb, hdp]

private def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def wordToHexChars (w : Nat) : List Char :=
  [hexDigit (Nat.land (Nat.shiftRight w 28) 15), hexDigit (Nat.land (Nat.shiftRight w 24) 15),
   hexDigit (Nat.land (Nat.shiftRight w 20) 15), hexDigit (Nat.land (Nat.shiftRight w 16) 15),
   hexDigit (Nat.land (Nat.shiftRight w 12) 15), hexDigit (Nat.land (Nat.shiftRight w 8) 15),
   hexDigit (Nat.land (Nat.shiftRight w 4) 15), hexDigit (Nat.land w 15)]

/-- Format an 8-word `Sha256State` as a 64-character lowercase hexadecimal digest. -/
def stateToHex (st : Sha256State) : String :=
  String.ofList (
    wordToHexChars st.h0 ++ wordToHexChars st.h1 ++
    wordToHexChars st.h2 ++ wordToHexChars st.h3 ++
    wordToHexChars st.h4 ++ wordToHexChars st.h5 ++
    wordToHexChars st.h6 ++ wordToHexChars st.h7)

/-- Compute final SHA-256 state from a list of byte values (`0..255`). -/
def sha256StateNat (bs : List Nat) : Sha256State :=
  processBytesFuel (Nat.add (Nat.div bs.length 64) 1) sha256Init 0 bs

/-- Compute lowercase 64-hex-char FIPS 180-4 SHA-256 digest from byte values (`0..255`). -/
def sha256NatBytes (bs : List Nat) : String :=
  stateToHex (sha256StateNat bs)

/-- Compute the 8 big-endian `UInt32` digest words from a `List UInt8` message. -/
def sha256Words (bs : List UInt8) : List UInt32 :=
  let st := sha256StateNat (bs.map UInt8.toNat)
  [UInt32.ofNat st.h0, UInt32.ofNat st.h1, UInt32.ofNat st.h2, UInt32.ofNat st.h3,
   UInt32.ofNat st.h4, UInt32.ofNat st.h5, UInt32.ofNat st.h6, UInt32.ofNat st.h7]

/-- **Primary FIPS 180-4 SHA-256 API**: lowercase 64-hex-char digest of `List UInt8`. -/
def sha256Hex (bs : List UInt8) : String :=
  sha256NatBytes (bs.map UInt8.toNat)

/-- Extract the low 8-bit ASCII byte of a `Char`. -/
def charToByte (c : Char) : Nat := Nat.land c.val.toNat 0xFF

/-- **ASCII SHA-256 API**: lowercase 64-hex-char FIPS 180-4 SHA-256 digest of an ASCII `String`. -/
def sha256Ascii (s : String) : String :=
  sha256NatBytes (s.toList.map charToByte)

/-- Exact consistency between `sha256Hex` (on `UInt8` bytes) and `sha256Ascii` (on `String`). -/
theorem sha256Hex_ascii_eq (s : String) :
    sha256Hex (s.toList.map (fun c => UInt8.ofNat c.val.toNat)) = sha256Ascii s := by
  unfold sha256Hex sha256Ascii
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  show (UInt8.ofNat c.val.toNat).toNat = Nat.land c.val.toNat 0xFF
  simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
  exact (Nat.and_two_pow_sub_one_eq_mod c.val.toNat 8).symm

/-! ## 4. Official NIST FIPS 180-4 Test Vectors & Boundary Checks (Pure Kernel `rfl`) -/

/-- Official NIST FIPS 180-4 test vector 1: empty string `""` (1 padded block). -/
theorem nist_fips180_4_empty :
    sha256Ascii "" =
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" := by
  rfl

/-- Official NIST FIPS 180-4 test vector 2: `"abc"` (24 bits, 1 padded block). -/
theorem nist_fips180_4_abc :
    sha256Ascii "abc" =
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by
  rfl

/-- Official NIST FIPS 180-4 test vector 3: 448-bit (56-byte) string requiring 2-block padding. -/
theorem nist_fips180_4_448bit_two_block :
    sha256Ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" =
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" := by
  rfl

/-- Exact 55-byte single-block maximum padding boundary (`55 + 1 + 8 = 64` bytes). -/
theorem boundary_55_bytes_one_block :
    sha256Ascii (String.ofList (List.replicate 55 'a')) =
    "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318" := by
  rfl

/-- Exact 56-byte two-block spillover padding boundary (`56 + 1 + 63 + 8 = 128` bytes). -/
theorem boundary_56_bytes_two_blocks :
    sha256Ascii (String.ofList (List.replicate 56 'a')) =
    "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a" := by
  rfl

/-- Exact 64-byte full-block + trailing padding-block boundary (`64 + 64 = 128` bytes). -/
theorem boundary_64_bytes_two_blocks :
    sha256Ascii (String.ofList (List.replicate 64 'a')) =
    "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb" := by
  rfl

/-- Raw non-ASCII binary `List UInt8` vector `[0x00, 0xff, 0x80, 0x7f]` via `sha256Hex`. -/
theorem raw_binary_bytes_sha256Hex :
    sha256Hex [0x00, 0xff, 0x80, 0x7f] =
    "049426b578cc61154a0dffb6e0fe305e12ac496d6e36e0d833d55fffc363fa51" := by
  rfl

/-- Negative / 1-bit avalanche check: `"abc"` and `"abd"` have distinct SHA-256 digests. -/
theorem avalanche_abc_ne_abd :
    sha256Ascii "abc" ≠ sha256Ascii "abd" := by
  decide

/-! ## 5. Linear-Time Byte-Encoder Bridge for `TargetCalculus.encodeLt` & `encodeForm` -/

private def repeatIBytesAcc : Nat → List Nat → List Nat
  | 0, acc => acc
  | k + 1, acc => 105 :: repeatIBytesAcc k acc

private theorem repeatIBytesAcc_eq (k : Nat) (acc : List Nat) :
    (repeatI k).toList.map charToByte ++ acc = repeatIBytesAcc k acc := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repeatI, String.toList_append, List.map_append, List.append_assoc, repeatIBytesAcc]
    rw [ih]
    rfl

private def encodeVarBytesAcc (k : Nat) (acc : List Nat) : List Nat :=
  118 :: repeatIBytesAcc k (46 :: acc)

private theorem encodeVarBytesAcc_eq (k : Nat) (acc : List Nat) :
    (encodeVar k).toList.map charToByte ++ acc = encodeVarBytesAcc k acc := by
  simp only [encodeVar, String.toList_append, List.map_append, List.append_assoc, encodeVarBytesAcc]
  rw [repeatIBytesAcc_eq]
  rfl

private def encodeSetVarBytesAcc (k : Nat) (acc : List Nat) : List Nat :=
  86 :: repeatIBytesAcc k (46 :: acc)

private theorem encodeSetVarBytesAcc_eq (k : Nat) (acc : List Nat) :
    (encodeSetVar k).toList.map charToByte ++ acc = encodeSetVarBytesAcc k acc := by
  simp only [encodeSetVar, String.toList_append, List.map_append, List.append_assoc, encodeSetVarBytesAcc]
  rw [repeatIBytesAcc_eq]
  rfl

private def encodeTermBytesAcc : Term → List Nat → List Nat
  | .zero, acc => 48 :: acc
  | .var k, acc => encodeVarBytesAcc k acc
  | .succ t, acc => 115 :: encodeTermBytesAcc t acc
  | .add t1 t2, acc => 43 :: encodeTermBytesAcc t1 (encodeTermBytesAcc t2 acc)
  | .mul t1 t2, acc => 42 :: encodeTermBytesAcc t1 (encodeTermBytesAcc t2 acc)

private theorem encodeTermBytesAcc_eq (t : Term) (acc : List Nat) :
    (encodeTerm t).toList.map charToByte ++ acc = encodeTermBytesAcc t acc := by
  induction t generalizing acc with
  | zero => rfl
  | var k => exact encodeVarBytesAcc_eq k acc
  | succ t ih =>
    simp only [encodeTerm, String.toList_append, List.map_append, List.append_assoc, encodeTermBytesAcc]
    rw [ih]; rfl
  | add t1 t2 ih1 ih2 =>
    simp only [encodeTerm, String.toList_append, List.map_append, List.append_assoc, encodeTermBytesAcc]
    rw [ih2, ih1]; rfl
  | mul t1 t2 ih1 ih2 =>
    simp only [encodeTerm, String.toList_append, List.map_append, List.append_assoc, encodeTermBytesAcc]
    rw [ih2, ih1]; rfl

private def encodeLtBytesAcc : LtForm → List Nat → List Nat
  | .eq t1 t2, acc => 61 :: encodeTermBytesAcc t1 (encodeTermBytesAcc t2 acc)
  | .lt t1 t2, acc => 60 :: encodeTermBytesAcc t1 (encodeTermBytesAcc t2 acc)
  | .neg f, acc => 33 :: encodeLtBytesAcc f acc
  | .and f1 f2, acc => 38 :: encodeLtBytesAcc f1 (encodeLtBytesAcc f2 acc)
  | .or f1 f2, acc => 124 :: encodeLtBytesAcc f1 (encodeLtBytesAcc f2 acc)
  | .all x f, acc => 65 :: encodeVarBytesAcc x (encodeLtBytesAcc f acc)
  | .ex x f, acc => 69 :: encodeVarBytesAcc x (encodeLtBytesAcc f acc)

private theorem encodeLtBytesAcc_eq (f : LtForm) (acc : List Nat) :
    (encodeLt f).toList.map charToByte ++ acc = encodeLtBytesAcc f acc := by
  induction f generalizing acc with
  | eq t1 t2 =>
    simp only [encodeLt, String.toList_append, List.map_append, List.append_assoc, encodeLtBytesAcc]
    rw [encodeTermBytesAcc_eq, encodeTermBytesAcc_eq]; rfl
  | lt t1 t2 =>
    simp only [encodeLt, String.toList_append, List.map_append, List.append_assoc, encodeLtBytesAcc]
    rw [encodeTermBytesAcc_eq, encodeTermBytesAcc_eq]; rfl
  | neg f ih =>
    simp only [encodeLt, String.toList_append, List.map_append, List.append_assoc, encodeLtBytesAcc]
    rw [ih]; rfl
  | and f1 f2 ih1 ih2 =>
    simp only [encodeLt, String.toList_append, List.map_append, List.append_assoc, encodeLtBytesAcc]
    rw [ih2, ih1]; rfl
  | or f1 f2 ih1 ih2 =>
    simp only [encodeLt, String.toList_append, List.map_append, List.append_assoc, encodeLtBytesAcc]
    rw [ih2, ih1]; rfl
  | all x f ih =>
    simp only [encodeLt, String.toList_append, List.map_append, List.append_assoc, encodeLtBytesAcc]
    rw [ih, encodeVarBytesAcc_eq]; rfl
  | ex x f ih =>
    simp only [encodeLt, String.toList_append, List.map_append, List.append_assoc, encodeLtBytesAcc]
    rw [ih, encodeVarBytesAcc_eq]; rfl

theorem sha256Ascii_encodeLt (f : LtForm) :
    sha256Ascii (encodeLt f) = sha256NatBytes (encodeLtBytesAcc f []) := by
  unfold sha256Ascii
  have h := encodeLtBytesAcc_eq f []
  rw [List.append_nil] at h
  rw [h]

private def encodeFormBytesAcc : Form → List Nat → List Nat
  | .eq t1 t2, acc => 61 :: encodeTermBytesAcc t1 (encodeTermBytesAcc t2 acc)
  | .mem t X, acc => 109 :: encodeTermBytesAcc t (encodeSetVarBytesAcc X acc)
  | .neg f, acc => 33 :: encodeFormBytesAcc f acc
  | .and f1 f2, acc => 38 :: encodeFormBytesAcc f1 (encodeFormBytesAcc f2 acc)
  | .or f1 f2, acc => 124 :: encodeFormBytesAcc f1 (encodeFormBytesAcc f2 acc)
  | .imp f1 f2, acc => 62 :: encodeFormBytesAcc f1 (encodeFormBytesAcc f2 acc)
  | .all x f, acc => 65 :: encodeVarBytesAcc x (encodeFormBytesAcc f acc)
  | .ex x f, acc => 69 :: encodeVarBytesAcc x (encodeFormBytesAcc f acc)
  | .allSet X f, acc => 65 :: encodeSetVarBytesAcc X (encodeFormBytesAcc f acc)
  | .exSet X f, acc => 69 :: encodeSetVarBytesAcc X (encodeFormBytesAcc f acc)

private theorem encodeFormBytesAcc_eq (f : Form) (acc : List Nat) :
    (encodeForm f).toList.map charToByte ++ acc = encodeFormBytesAcc f acc := by
  induction f generalizing acc with
  | eq t1 t2 =>
    simp only [encodeForm, String.toList_append, List.map_append, List.append_assoc, encodeFormBytesAcc]
    rw [encodeTermBytesAcc_eq, encodeTermBytesAcc_eq]; rfl
  | mem t X =>
    simp only [encodeForm, String.toList_append, List.map_append, List.append_assoc, encodeFormBytesAcc]
    rw [encodeSetVarBytesAcc_eq, encodeTermBytesAcc_eq]; rfl
  | neg f ih =>
    simp only [encodeForm, String.toList_append, List.map_append, List.append_assoc, encodeFormBytesAcc]
    rw [ih]; rfl
  | and f1 f2 ih1 ih2 =>
    simp only [encodeForm, String.toList_append, List.map_append, List.append_assoc, encodeFormBytesAcc]
    rw [ih2, ih1]; rfl
  | or f1 f2 ih1 ih2 =>
    simp only [encodeForm, String.toList_append, List.map_append, List.append_assoc, encodeFormBytesAcc]
    rw [ih2, ih1]; rfl
  | imp f1 f2 ih1 ih2 =>
    simp only [encodeForm, String.toList_append, List.map_append, List.append_assoc, encodeFormBytesAcc]
    rw [ih2, ih1]; rfl
  | all x f ih =>
    simp only [encodeForm, String.toList_append, List.map_append, List.append_assoc, encodeFormBytesAcc]
    rw [ih, encodeVarBytesAcc_eq]; rfl
  | ex x f ih =>
    simp only [encodeForm, String.toList_append, List.map_append, List.append_assoc, encodeFormBytesAcc]
    rw [ih, encodeVarBytesAcc_eq]; rfl
  | allSet X f ih =>
    simp only [encodeForm, String.toList_append, List.map_append, List.append_assoc, encodeFormBytesAcc]
    rw [ih, encodeSetVarBytesAcc_eq]; rfl
  | exSet X f ih =>
    simp only [encodeForm, String.toList_append, List.map_append, List.append_assoc, encodeFormBytesAcc]
    rw [ih, encodeSetVarBytesAcc_eq]; rfl

theorem sha256Ascii_encodeForm (f : Form) :
    sha256Ascii (encodeForm f) = sha256NatBytes (encodeFormBytesAcc f []) := by
  unfold sha256Ascii
  have h := encodeFormBytesAcc_eq f []
  rw [List.append_nil] at h
  rw [h]

/-! ## 6. Structural Bijection from `VerifiedReplay.Formula` to `TargetCalculus.Form` -/

def vrToTCTerm : ProtocolC.VerifiedReplay.Term → Term
  | .zero => .zero
  | .var k => .var k
  | .succ t => .succ (vrToTCTerm t)
  | .add t1 t2 => .add (vrToTCTerm t1) (vrToTCTerm t2)
  | .mul t1 t2 => .mul (vrToTCTerm t1) (vrToTCTerm t2)

def vrToTCForm : ProtocolC.VerifiedReplay.Formula → Form
  | .eq t1 t2 => .eq (vrToTCTerm t1) (vrToTCTerm t2)
  | .mem t X => .mem (vrToTCTerm t) X
  | .not f => .neg (vrToTCForm f)
  | .and f1 f2 => .and (vrToTCForm f1) (vrToTCForm f2)
  | .or f1 f2 => .or (vrToTCForm f1) (vrToTCForm f2)
  | .imp f1 f2 => .imp (vrToTCForm f1) (vrToTCForm f2)
  | .allN x f => .all x (vrToTCForm f)
  | .exN x f => .ex x (vrToTCForm f)
  | .allS X f => .allSet X (vrToTCForm f)
  | .exS X f => .exSet X (vrToTCForm f)

/-! ## 7. Live Pure-Kernel Formula Fingerprint Theorems (Sequential `< 600 MB` RAM) -/

section KernelFingerprints

-- Elaborate kernel-heavy SHA-256 checkpoints sequentially so peak RSS stays strictly `< 600 MB`
-- even under default parallel `lean` / `lake build` invocations.
set_option Elab.async false
set_option maxRecDepth 262144
set_option maxHeartbeats 1200000

/-- Live Shard 1 (`arith_comm_assoc_target`, `221` B, `4` SHA-256 blocks):
    verified directly from `ProtocolC.LiveShardChecks.arith_comm_assoc_target`. -/
theorem arith_comm_assoc_sha256 :
    sha256Ascii (encodeForm (vrToTCForm ProtocolC.LiveShardChecks.arith_comm_assoc_target)) =
    "e4fd8c81fca1f52e4fbcc4f69bc128fbe96d14ed336e5f455e87dda16092f7a7" := by
  rw [sha256Ascii_encodeForm]
  rfl

/-- First conjunct (`lem_unit_sq_span`, `172` B, `3` SHA-256 blocks) of Live Shard 2 (`p10_1_target`). -/
def p10_1_unit_sq_span_conjunct : Form :=
  .all 10 (.all 11 (.all 12 (.imp (.eq (.var 12) (.var 11))
    (.eq (.add (.add (.mul (.succ (.var 10)) (.var 11)) (.var 11)) (.mul (.var 10) (.var 11)))
         (.mul (.mul (.succ (.succ .zero)) (.succ (.var 10))) (.var 12))))))

theorem p10_1_unit_sq_span_conjunct_sha256 :
    sha256Ascii (encodeForm p10_1_unit_sq_span_conjunct) =
    "874bfebe37783b6562e1e1802496b343adc6bc61b59ea6d1d853425adc384697" := by
  rw [sha256Ascii_encodeForm]
  rfl

/-- Exact canonical ASCII byte length (`78,766` B) of full `p10_1_target`
    (whose second conjunct contains two unary occurrences of `v39273`). -/
theorem p10_1_full_ascii_length :
    (encodeForm (vrToTCForm ProtocolC.LiveShardChecks.p10_1_target)).length = 78766 := by
  rw [encodeForm_length]
  rfl

/-! ### 7.1 R2/B6 Closed Pure-PA Core `M1d` (`4,748` B = `75` SHA-256 blocks, FULL) -/

private def m1d_pair (a b : Term) : Term :=
  .add (.mul (.add a b) (.add a b)) a

private def m1d_f0 : Form := .mem (m1d_pair .zero (.var 40)) 1
private def m1d_f1 : Form :=
  .all 40 (.and (.imp m1d_f0 (.eq (.var 40) (.succ .zero)))
                (.imp (.eq (.var 40) (.succ .zero)) m1d_f0))
private def m1d_f2 : Form := .mem (m1d_pair (.succ (.var 40)) (.var 41)) 1
private def m1d_f3 : Form :=
  .ex 42 (.and (.mem (m1d_pair (.var 40) (.var 42)) 1)
               (.eq (.var 41) (.add (.var 42) (.var 42))))
private def m1d_f4 : Form :=
  .all 40 (.all 41 (.and (.imp m1d_f2 m1d_f3) (.imp m1d_f3 m1d_f2)))
private def m1d_f6 : Form := .mem (m1d_pair (.var 60) (.var 61)) 1
private def m1d_f7 : Form := .ex 61 m1d_f6
private def m1d_f10 : Form :=
  .all 61 (.all 62 (.imp m1d_f6 (.imp (.mem (m1d_pair (.var 60) (.var 62)) 1) (.eq (.var 61) (.var 62)))))

/-- Exact verbatim canonical `Form` AST of R2/B6 closed pure-PA core `M1d`
    (`prove_m1d_pow2_total_unique_from_history`, matching `RealShardReplay.rs_f15`
    constructor-for-constructor; `4,748` B = `75` SHA-256 blocks). -/
def m1d_pow2_total_unique_form : Form :=
  .allSet 1 (.imp m1d_f1 (.imp m1d_f4
    (.and (.and (.all 60 m1d_f7) (.all 60 m1d_f10)) (.and m1d_f1 m1d_f4))))

theorem m1d_pow2_total_unique_length :
    (encodeForm m1d_pow2_total_unique_form).length = 4748 := by
  rw [encodeForm_length]
  rfl

private def m1dBytes : List Nat := encodeFormBytesAcc m1d_pow2_total_unique_form []
private def m1d_st32 : Sha256State :=
  Sha256State.mk 0x10b50ec5 0x266b7279 0x5d3ca9ec 0x5f02f0df 0xd4db26c3 0xc96974b9 0xe290a592 0xa0e7b91d

private theorem m1d_len_eq : m1dBytes.length = 4748 := by rfl
private theorem m1d_chk0 : stepState 32 sha256Init m1dBytes = some m1d_st32 := by rfl
private theorem m1d_tail :
    stateToHex (processBytesFuel 43 m1d_st32 2048 (m1dBytes.drop 2048)) =
    "7bba940a44704977f4832a22fe70c41e1a9737ccfb84f57279846acf759e0212" := by rfl

/-- Live kernel SHA-256 fingerprint of full R2/B6 core `M1d` (`4,748` B = `75` blocks). -/
theorem m1d_pow2_total_unique_sha256 :
    sha256Ascii (encodeForm m1d_pow2_total_unique_form) =
    "7bba940a44704977f4832a22fe70c41e1a9737ccfb84f57279846acf759e0212" := by
  rw [sha256Ascii_encodeForm]
  change stateToHex (processBytesFuel (Nat.add (Nat.div m1dBytes.length 64) 1) sha256Init 0 m1dBytes) = _
  rw [m1d_len_eq]
  change stateToHex (processBytesFuel (32 + 43) sha256Init 0 m1dBytes) = _
  rw [processBytesFuel_stepState 32 43 sha256Init m1d_st32 0 m1dBytes m1d_chk0]
  exact m1d_tail

/-! ### 7.2 Full `<`-Language Target Sentence `exists_u_I_lt` (`12,934` B = `203` SHA-256 blocks, FULL) -/

private def ltBytes : List Nat := encodeLtBytesAcc exists_u_I_lt []
private def lt_st48 : Sha256State :=
  Sha256State.mk 0xa9a96d28 0x58c1d213 0x0918b4bf 0x914a3199 0x70882ffa 0xe131d01d 0xeea3542a 0x884e6c07
private def lt_st96 : Sha256State :=
  Sha256State.mk 0xa54de7f8 0xc7597349 0x23743ef1 0x3ff73935 0xbd2252c0 0x2ec3a36b 0x932df1f3 0xee87b015
private def lt_st144 : Sha256State :=
  Sha256State.mk 0x9ed0946c 0xa85f9503 0xfa2216a9 0xb85870cf 0x2980a06b 0x3dd35790 0x7c66f853 0x89e8f7f0
private def lt_st192 : Sha256State :=
  Sha256State.mk 0x633a7ec0 0x13795a21 0x2860f5b4 0x7bcb86d7 0x80b58138 0xa90f2b1d 0xecb8519c 0xf28b6f02

private theorem lt_len_eq : ltBytes.length = 12934 := by rfl
private theorem lt_chk0 : stepState 48 sha256Init ltBytes = some lt_st48 := by rfl
private theorem lt_chk1 : stepState 48 lt_st48 (ltBytes.drop 3072) = some lt_st96 := by rfl
private theorem lt_chk2 : stepState 48 lt_st96 (ltBytes.drop 6144) = some lt_st144 := by rfl
private theorem lt_chk3 : stepState 48 lt_st144 (ltBytes.drop 9216) = some lt_st192 := by rfl
private theorem lt_tail :
    stateToHex (processBytesFuel 11 lt_st192 12288 (ltBytes.drop 12288)) =
    "6f73d38e1d9caa5ccbcd4e9f24a03f38e90d9848925b2221c3935a4939514822" := by rfl

/-- **Full Target Sentence (`<`-language `exists_u_I_lt`, `12,934` B = `203` SHA-256 blocks)**:
    Kernel-verified SHA-256 fingerprint matching `tree3_independent_coordinates.py` bit-for-bit! -/
theorem exists_u_I_lt_sha256 :
    sha256Ascii (encodeLt exists_u_I_lt) =
    "6f73d38e1d9caa5ccbcd4e9f24a03f38e90d9848925b2221c3935a4939514822" := by
  rw [sha256Ascii_encodeLt]
  change stateToHex (processBytesFuel (Nat.add (Nat.div ltBytes.length 64) 1) sha256Init 0 ltBytes) = _
  rw [lt_len_eq]
  change stateToHex (processBytesFuel (48 + (48 + (48 + (48 + 11)))) sha256Init 0 ltBytes) = _
  rw [processBytesFuel_stepState 48 _ sha256Init lt_st48 0 ltBytes lt_chk0]
  rw [processBytesFuel_stepState 48 _ lt_st48 lt_st96 _ _ lt_chk1, List.drop_drop]
  rw [processBytesFuel_stepState 48 _ lt_st96 lt_st144 _ _ lt_chk2, List.drop_drop]
  rw [processBytesFuel_stepState 48 _ lt_st144 lt_st192 _ _ lt_chk3, List.drop_drop]
  exact lt_tail

/-! ### 7.3 Lowered `=`-Language Target Sentence `exists_u_I_form` (`22,991` B = `360` blocks)
    Exact byte length (`22,991` B) and 16-block (`1,024`-byte) SHA-256 prefix state
    certified inside `< 600 MB` RAM / `< 45s` budget. -/

theorem exists_u_I_form_ascii_length :
    (encodeForm exists_u_I_form).length = 22991 := by
  rw [encodeForm_length]
  rfl

def exists_u_I_form_prefix16_state : Sha256State :=
  Sha256State.mk 0x036de262 0xd8d13926 0x5cf89a98 0xb8de69b8
                 0xf3b23b32 0xef00a41b 0x3de904e5 0xe4bf5064

theorem exists_u_I_form_prefix16_sha256_state :
    stepState 16 sha256Init ((encodeForm exists_u_I_form).toList.map charToByte) =
    some exists_u_I_form_prefix16_state := by
  have h := encodeFormBytesAcc_eq exists_u_I_form []
  rw [List.append_nil] at h
  rw [h]
  rfl

end KernelFingerprints

end ProtocolC.SHA256Cert
