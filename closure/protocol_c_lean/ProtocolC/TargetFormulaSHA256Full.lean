/-
  Protocol C — Agent `PC-SHA-FULL`: Full Chunked Merkle–Damgård Kernel-Verified
  SHA-256 Digests for All Core Project Targets (`ProtocolC/TargetFormulaSHA256Full.lean`)
  ======================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.SHA256Cert` +
  `ProtocolC.TargetIFormula` + `ProtocolC.A2LifetimeRank28` ONLY — ZERO Mathlib,
  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Uses verified Merkle–Damgård chunk composition (`processBlocks_append` and
  `SHA256Cert.processBytesFuel_stepState` with unboxed 64-bit ASCII packed word chunks (`< 2^63`) of 27
  SHA-256 blocks each and shared identical chunks between `exists_u_I_form` and
  `nnf exists_u_I_form .pos`) so all full kernel-verified digests compile strictly
  under `< 600 MB` RAM and `< 60s` with ZERO external `hashlib` attestation:

    1. `processBlocks_append`: General Merkle–Damgård block-list composition theorem.
    2. `a2ControlTable_full_sha256` (`308` B, `5` blocks):
       `9371b8c72686d596c4847da0033f7bdeedf70e950d51755fab4d307b7eed295b`
    3. `exists_u_I_form_full_sha256` (`22,991` B, `360` blocks, `=`-language `∃ u I(u)`):
       `628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa`
    4. `nnf_exists_u_I_form_pos_full_sha256` (`22,991` B, `360` blocks, RW/Tait NNF):
       `3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e`
    5. `neg_exists_u_I_form_ascii_length` (`22,992` B exact `B2-03` antecedent length).
-/
import ProtocolC.SHA256Cert
import ProtocolC.TargetIFormula
import ProtocolC.A2LifetimeRank28

namespace ProtocolC.TargetFormulaSHA256Full

open ProtocolC.TargetCalculus
open ProtocolC.SHA256Cert
open ProtocolC.A2LifetimeRank28

/-! ## 1. General Merkle–Damgård Block-Chunking Composition Theorem -/

/-- A single 512-bit (16 × 32-bit word) SHA-256 message block. -/
structure Block16 where
  w0  : Nat
  w1  : Nat
  w2  : Nat
  w3  : Nat
  w4  : Nat
  w5  : Nat
  w6  : Nat
  w7  : Nat
  w8  : Nat
  w9  : Nat
  w10 : Nat
  w11 : Nat
  w12 : Nat
  w13 : Nat
  w14 : Nat
  w15 : Nat
  deriving DecidableEq, Repr

/-- Compress one `Block16` using `SHA256Cert.compressBlock`. -/
def compressBlock16 (st : Sha256State) (b : Block16) : Sha256State :=
  compressBlock st b.w0 b.w1 b.w2 b.w3 b.w4 b.w5 b.w6 b.w7
                   b.w8 b.w9 b.w10 b.w11 b.w12 b.w13 b.w14 b.w15

/-- Iterated Merkle–Damgård block compression over a list of 512-bit blocks. -/
def processBlocks : Sha256State → List Block16 → Sha256State
  | st, [] => st
  | st, b :: bs => processBlocks (compressBlock16 st b) bs

/-- **Merkle–Damgård Block-Chunking Composition Theorem**:
    Compressing concatenated block lists `bs₁ ++ bs₂` equals compressing `bs₁`
    first and continuing from the resulting intermediate `Sha256State` on `bs₂`. -/
theorem processBlocks_append (st : Sha256State) (bs₁ bs₂ : List Block16) :
    processBlocks st (bs₁ ++ bs₂) = processBlocks (processBlocks st bs₁) bs₂ := by
  induction bs₁ generalizing st with
  | nil => rfl
  | cons b bs ih => exact ih (compressBlock16 st b)

/-! ## 2. Packed-Word Unpacker & Linear-Time Byte-Encoder Bridges -/

private def unpackWords64Acc : List Nat → List Nat → List Nat
  | [], acc => acc
  | w :: ws, acc =>
    Nat.land (Nat.shiftRight w 56) 0xFF ::
    Nat.land (Nat.shiftRight w 48) 0xFF ::
    Nat.land (Nat.shiftRight w 40) 0xFF ::
    Nat.land (Nat.shiftRight w 32) 0xFF ::
    Nat.land (Nat.shiftRight w 24) 0xFF ::
    Nat.land (Nat.shiftRight w 16) 0xFF ::
    Nat.land (Nat.shiftRight w 8) 0xFF ::
    Nat.land w 0xFF :: unpackWords64Acc ws acc

private theorem unpackWords64Acc_length (ws acc : List Nat) :
    (unpackWords64Acc ws acc).length = 8 * ws.length + acc.length := by
  induction ws with
  | nil => simp [unpackWords64Acc]
  | cons w ws ih => simp only [unpackWords64Acc, List.length_cons, ih]; omega

private theorem unpackWords64Acc_drop_exact (ws acc : List Nat) :
    (unpackWords64Acc ws acc).drop (8 * ws.length) = acc := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have h : 8 * (ws.length + 1) = 8 * ws.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    simp only [unpackWords64Acc, List.length_cons, h, List.drop_succ_cons]
    exact ih

private theorem unpackWords64Acc_drop (ws acc : List Nat) {n : Nat} (hn : 8 * ws.length = n) :
    (unpackWords64Acc ws acc).drop n = acc := by
  rw [← hn]
  exact unpackWords64Acc_drop_exact ws acc

private def repeatIBytesAcc : Nat → List Nat → List Nat
  | 0, acc => acc
  | k + 1, acc => 105 :: repeatIBytesAcc k acc

private theorem repeatIBytesAcc_eq (k : Nat) (acc : List Nat) :
    (repeatI k).toList.map charToByte ++ acc = repeatIBytesAcc k acc := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repeatI, String.toList_append, List.map_append, List.append_assoc, repeatIBytesAcc]
    rw [ih]; rfl

private def encodeVarBytesAcc (k : Nat) (acc : List Nat) : List Nat :=
  118 :: repeatIBytesAcc k (46 :: acc)

private theorem encodeVarBytesAcc_eq (k : Nat) (acc : List Nat) :
    (encodeVar k).toList.map charToByte ++ acc = encodeVarBytesAcc k acc := by
  simp only [encodeVar, String.toList_append, List.map_append, List.append_assoc, encodeVarBytesAcc]
  rw [repeatIBytesAcc_eq]; rfl

private def encodeSetVarBytesAcc (k : Nat) (acc : List Nat) : List Nat :=
  86 :: repeatIBytesAcc k (46 :: acc)

private theorem encodeSetVarBytesAcc_eq (k : Nat) (acc : List Nat) :
    (encodeSetVar k).toList.map charToByte ++ acc = encodeSetVarBytesAcc k acc := by
  simp only [encodeSetVar, String.toList_append, List.map_append, List.append_assoc, encodeSetVarBytesAcc]
  rw [repeatIBytesAcc_eq]; rfl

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

private theorem sha256Ascii_encodeForm_local (f : Form) :
    sha256Ascii (encodeForm f) = sha256NatBytes (encodeFormBytesAcc f []) := by
  unfold sha256Ascii
  have h := encodeFormBytesAcc_eq f []
  rw [List.append_nil] at h
  rw [h]

private def encodeNNFBytesAcc : NNFForm → List Nat → List Nat
  | .eq t1 t2, acc => 61 :: encodeTermBytesAcc t1 (encodeTermBytesAcc t2 acc)
  | .neq t1 t2, acc => 33 :: 61 :: encodeTermBytesAcc t1 (encodeTermBytesAcc t2 acc)
  | .mem t X, acc => 109 :: encodeTermBytesAcc t (encodeSetVarBytesAcc X acc)
  | .nmem t X, acc => 33 :: 109 :: encodeTermBytesAcc t (encodeSetVarBytesAcc X acc)
  | .and f1 f2, acc => 38 :: encodeNNFBytesAcc f1 (encodeNNFBytesAcc f2 acc)
  | .or f1 f2, acc => 124 :: encodeNNFBytesAcc f1 (encodeNNFBytesAcc f2 acc)
  | .all x f, acc => 65 :: encodeVarBytesAcc x (encodeNNFBytesAcc f acc)
  | .ex x f, acc => 69 :: encodeVarBytesAcc x (encodeNNFBytesAcc f acc)
  | .allSet X f, acc => 65 :: encodeSetVarBytesAcc X (encodeNNFBytesAcc f acc)
  | .exSet X f, acc => 69 :: encodeSetVarBytesAcc X (encodeNNFBytesAcc f acc)

private theorem encodeNNFBytesAcc_eq (f : NNFForm) (acc : List Nat) :
    (encodeNNF f).toList.map charToByte ++ acc = encodeNNFBytesAcc f acc := by
  induction f generalizing acc with
  | eq t1 t2 =>
    simp only [encodeNNF, String.toList_append, List.map_append, List.append_assoc, encodeNNFBytesAcc]
    rw [encodeTermBytesAcc_eq, encodeTermBytesAcc_eq]; rfl
  | neq t1 t2 =>
    simp only [encodeNNF, String.toList_append, List.map_append, List.append_assoc, encodeNNFBytesAcc]
    rw [encodeTermBytesAcc_eq, encodeTermBytesAcc_eq]; rfl
  | mem t X =>
    simp only [encodeNNF, String.toList_append, List.map_append, List.append_assoc, encodeNNFBytesAcc]
    rw [encodeSetVarBytesAcc_eq, encodeTermBytesAcc_eq]; rfl
  | nmem t X =>
    simp only [encodeNNF, String.toList_append, List.map_append, List.append_assoc, encodeNNFBytesAcc]
    rw [encodeSetVarBytesAcc_eq, encodeTermBytesAcc_eq]; rfl
  | and f1 f2 ih1 ih2 =>
    simp only [encodeNNF, String.toList_append, List.map_append, List.append_assoc, encodeNNFBytesAcc]
    rw [ih2, ih1]; rfl
  | or f1 f2 ih1 ih2 =>
    simp only [encodeNNF, String.toList_append, List.map_append, List.append_assoc, encodeNNFBytesAcc]
    rw [ih2, ih1]; rfl
  | all x f ih =>
    simp only [encodeNNF, String.toList_append, List.map_append, List.append_assoc, encodeNNFBytesAcc]
    rw [ih, encodeVarBytesAcc_eq]; rfl
  | ex x f ih =>
    simp only [encodeNNF, String.toList_append, List.map_append, List.append_assoc, encodeNNFBytesAcc]
    rw [ih, encodeVarBytesAcc_eq]; rfl
  | allSet X f ih =>
    simp only [encodeNNF, String.toList_append, List.map_append, List.append_assoc, encodeNNFBytesAcc]
    rw [ih, encodeSetVarBytesAcc_eq]; rfl
  | exSet X f ih =>
    simp only [encodeNNF, String.toList_append, List.map_append, List.append_assoc, encodeNNFBytesAcc]
    rw [ih, encodeSetVarBytesAcc_eq]; rfl

theorem sha256Ascii_encodeNNF (f : NNFForm) :
    sha256Ascii (encodeNNF f) = sha256NatBytes (encodeNNFBytesAcc f []) := by
  unfold sha256Ascii
  have h := encodeNNFBytesAcc_eq f []
  rw [List.append_nil] at h
  rw [h]

/-- Fused `encodeForm ∘ lowerLt` byte encoder (avoids building the intermediate lowered `Form` tree). -/
private def encodeLoweredLtBytesAcc (gap : Nat) : LtForm → List Nat → List Nat
  | .eq t1 t2, acc => 61 :: encodeTermBytesAcc t1 (encodeTermBytesAcc t2 acc)
  | .lt t1 t2, acc => 69 :: encodeVarBytesAcc gap (61 :: 43 :: encodeTermBytesAcc t1 (115 :: encodeVarBytesAcc gap (encodeTermBytesAcc t2 acc)))
  | .neg f, acc => 33 :: encodeLoweredLtBytesAcc gap f acc
  | .and f1 f2, acc => 38 :: encodeLoweredLtBytesAcc gap f1 (encodeLoweredLtBytesAcc gap f2 acc)
  | .or f1 f2, acc => 124 :: encodeLoweredLtBytesAcc gap f1 (encodeLoweredLtBytesAcc gap f2 acc)
  | .all x f, acc => 65 :: encodeVarBytesAcc x (encodeLoweredLtBytesAcc gap f acc)
  | .ex x f, acc => 69 :: encodeVarBytesAcc x (encodeLoweredLtBytesAcc gap f acc)

private theorem encodeFormBytesAcc_lowerLt (gap : Nat) (f : LtForm) (acc : List Nat) :
    encodeFormBytesAcc (lowerLt gap f) acc = encodeLoweredLtBytesAcc gap f acc := by
  induction f generalizing acc with
  | eq t1 t2 => rfl
  | lt t1 t2 => rfl
  | neg f ih => simp only [lowerLt, encodeFormBytesAcc, encodeLoweredLtBytesAcc, ih]
  | and f1 f2 ih1 ih2 => simp only [lowerLt, encodeFormBytesAcc, encodeLoweredLtBytesAcc, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp only [lowerLt, encodeFormBytesAcc, encodeLoweredLtBytesAcc, ih1, ih2]
  | all x f ih => simp only [lowerLt, encodeFormBytesAcc, encodeLoweredLtBytesAcc, ih]
  | ex x f ih => simp only [lowerLt, encodeFormBytesAcc, encodeLoweredLtBytesAcc, ih]

/-- Fused `encodeNNF ∘ nnf ∘ lowerLt` byte encoder (avoids building both intermediate ASTs). -/
private def encodeNNFLowerLtBytesAcc (gap : Nat) : LtForm → Polarity → List Nat → List Nat
  | .eq t1 t2, .pos, acc => 61 :: encodeTermBytesAcc t1 (encodeTermBytesAcc t2 acc)
  | .eq t1 t2, .neg, acc => 33 :: 61 :: encodeTermBytesAcc t1 (encodeTermBytesAcc t2 acc)
  | .lt t1 t2, .pos, acc => 69 :: encodeVarBytesAcc gap (61 :: 43 :: encodeTermBytesAcc t1 (115 :: encodeVarBytesAcc gap (encodeTermBytesAcc t2 acc)))
  | .lt t1 t2, .neg, acc => 65 :: encodeVarBytesAcc gap (33 :: 61 :: 43 :: encodeTermBytesAcc t1 (115 :: encodeVarBytesAcc gap (encodeTermBytesAcc t2 acc)))
  | .neg f, p, acc => encodeNNFLowerLtBytesAcc gap f p.flip acc
  | .and f1 f2, .pos, acc => 38 :: encodeNNFLowerLtBytesAcc gap f1 .pos (encodeNNFLowerLtBytesAcc gap f2 .pos acc)
  | .and f1 f2, .neg, acc => 124 :: encodeNNFLowerLtBytesAcc gap f1 .neg (encodeNNFLowerLtBytesAcc gap f2 .neg acc)
  | .or f1 f2, .pos, acc => 124 :: encodeNNFLowerLtBytesAcc gap f1 .pos (encodeNNFLowerLtBytesAcc gap f2 .pos acc)
  | .or f1 f2, .neg, acc => 38 :: encodeNNFLowerLtBytesAcc gap f1 .neg (encodeNNFLowerLtBytesAcc gap f2 .neg acc)
  | .all x f, .pos, acc => 65 :: encodeVarBytesAcc x (encodeNNFLowerLtBytesAcc gap f .pos acc)
  | .all x f, .neg, acc => 69 :: encodeVarBytesAcc x (encodeNNFLowerLtBytesAcc gap f .neg acc)
  | .ex x f, .pos, acc => 69 :: encodeVarBytesAcc x (encodeNNFLowerLtBytesAcc gap f .pos acc)
  | .ex x f, .neg, acc => 65 :: encodeVarBytesAcc x (encodeNNFLowerLtBytesAcc gap f .neg acc)

private theorem encodeNNFBytesAcc_nnf_lowerLt (gap : Nat) (f : LtForm) (p : Polarity) (acc : List Nat) :
    encodeNNFBytesAcc (nnf (lowerLt gap f) p) acc = encodeNNFLowerLtBytesAcc gap f p acc := by
  induction f generalizing p acc with
  | eq t1 t2 => cases p <;> rfl
  | lt t1 t2 => cases p <;> rfl
  | neg f ih => simp only [lowerLt, nnf, encodeNNFLowerLtBytesAcc, ih]
  | and f1 f2 ih1 ih2 => cases p <;> simp only [lowerLt, nnf, encodeNNFBytesAcc, encodeNNFLowerLtBytesAcc, ih1, ih2]
  | or f1 f2 ih1 ih2 => cases p <;> simp only [lowerLt, nnf, encodeNNFBytesAcc, encodeNNFLowerLtBytesAcc, ih1, ih2]
  | all x f ih => cases p <;> simp only [lowerLt, nnf, encodeNNFBytesAcc, encodeNNFLowerLtBytesAcc, ih]
  | ex x f ih => cases p <;> simp only [lowerLt, nnf, encodeNNFBytesAcc, encodeNNFLowerLtBytesAcc, ih]

/-! ## 3. Full Kernel-Verified `a2ControlTable` (`308` B, `5` SHA-256 Blocks) -/

section A2TableCert

set_option Elab.async false
set_option maxRecDepth 65536

private def natBytes (n : Nat) : List Nat :=
  if n < 10 then [48 + n]
  else if n < 100 then [48 + n / 10, 48 + n % 10]
  else (toString n).toList.map charToByte

private theorem natBytes_eq (n : Nat) (h : n < 40) :
    (toString n).toList.map charToByte = natBytes n := by
  have : ∀ k : Fin 40, (toString k.val).toList.map charToByte = natBytes k.val := by decide
  exact this ⟨n, h⟩

private def dotNatBytes : List Nat → List Nat
  | [] => []
  | k :: ks => 46 :: natBytes k ++ dotNatBytes ks

private theorem string_join_toList (xs : List String) :
    (String.join xs).toList = (xs.map String.toList).flatten := by
  unfold String.join
  have haux : ∀ (acc : String) (ys : List String),
      (ys.foldl (fun a b => a ++ b) acc).toList = acc.toList ++ (ys.map String.toList).flatten := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl, List.map, List.flatten_cons]
      rw [ih (acc ++ y), String.toList_append, List.append_assoc]
  simpa using haux "" xs

private def serializePRRowBytes : PRRow → List Nat
  | .z a => 122 :: natBytes a
  | .s a => 115 :: natBytes a
  | .p a i => 112 :: natBytes a ++ (46 :: natBytes i)
  | .c a o ins => 99 :: natBytes a ++ (46 :: natBytes o ++ dotNatBytes ins)
  | .r a b st => 114 :: natBytes a ++ (46 :: natBytes b ++ (46 :: natBytes st))

private def rowSmall : PRRow → Prop
  | .z a => a < 40
  | .s a => a < 40
  | .p a i => a < 40 ∧ i < 40
  | .c a o ins => a < 40 ∧ o < 40 ∧ ∀ k ∈ ins, k < 40
  | .r a b st => a < 40 ∧ b < 40 ∧ st < 40

private theorem dotNatBytes_eq (ins : List Nat) (h : ∀ k ∈ ins, k < 40) :
    (String.join (ins.map (fun k => "." ++ toString k))).toList.map charToByte = dotNatBytes ins := by
  rw [string_join_toList]
  induction ins with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map, List.flatten_cons, List.map_append, String.toList_append, dotNatBytes]
    have hk : k < 40 := h k (by simp)
    have hks : ∀ m ∈ ks, m < 40 := fun m hm => h m (by simp [hm])
    rw [natBytes_eq k hk, ih hks]
    rfl

private theorem serializePRRowBytes_eq (row : PRRow) (h : rowSmall row) :
    (serializePRRow row).toList.map charToByte = serializePRRowBytes row := by
  cases row with
  | z a =>
    simp only [serializePRRow, String.toList_append, List.map_append, serializePRRowBytes]
    rw [natBytes_eq a h]; rfl
  | s a =>
    simp only [serializePRRow, String.toList_append, List.map_append, serializePRRowBytes]
    rw [natBytes_eq a h]; rfl
  | p a i =>
    rcases h with ⟨ha, hi⟩
    simp only [serializePRRow, String.toList_append, List.map_append, List.append_assoc, serializePRRowBytes]
    rw [natBytes_eq a ha, natBytes_eq i hi]; rfl
  | c a o ins =>
    rcases h with ⟨ha, ho, hins⟩
    simp only [serializePRRow, String.toList_append, List.map_append, List.append_assoc, serializePRRowBytes]
    rw [natBytes_eq a ha, natBytes_eq o ho, dotNatBytes_eq ins hins]; rfl
  | r a b st =>
    rcases h with ⟨ha, hb, hst⟩
    simp only [serializePRRow, String.toList_append, List.map_append, List.append_assoc, serializePRRowBytes]
    rw [natBytes_eq a ha, natBytes_eq b hb, natBytes_eq st hst]; rfl

private def serializePRTableBytes (rows : List PRRow) : List Nat :=
  [59].intercalate (rows.map serializePRRowBytes)

private theorem list_intercalate_map {α β : Type} (f : α → β) (sep : List α) (xss : List (List α)) :
    (sep.intercalate xss).map f = (sep.map f).intercalate (xss.map (List.map f)) := by
  unfold List.intercalate
  have hflat : ∀ (l : List (List α)), l.flatten.map f = (l.map (List.map f)).flatten := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp [List.map_append, ih]
  rw [hflat]
  congr 1
  cases xss with
  | nil => rfl
  | cons x xs =>
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.intersperse, List.map]
      rw [ih y]
      rfl

private theorem serializePRTableBytes_eq (rows : List PRRow) (h : ∀ r ∈ rows, rowSmall r) :
    (serializePRTable rows).toList.map charToByte = serializePRTableBytes rows := by
  unfold serializePRTable serializePRTableBytes
  rw [String.toList_intercalate, list_intercalate_map]
  have hsemi : ";".toList.map charToByte = [59] := rfl
  rw [hsemi]
  congr 1
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro row hmem
  exact serializePRRowBytes_eq row (h row hmem)

private theorem a2ControlTable_small : ∀ r ∈ a2ControlTable, rowSmall r := by
  intro r hr
  simp only [a2ControlTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [rowSmall]

/-- **Full Kernel-Verified SHA-256 of `A2LifetimeRank28.a2ControlTable`** (`308` B, `5` blocks):
    Eliminates Python `hashlib` attestation for the 40-definition rank-28 PR control table. -/
theorem a2ControlTable_full_sha256 :
    sha256Ascii (serializePRTable a2ControlTable) =
    "9371b8c72686d596c4847da0033f7bdeedf70e950d51755fab4d307b7eed295b" := by
  unfold sha256Ascii
  rw [serializePRTableBytes_eq a2ControlTable a2ControlTable_small]
  rfl

end A2TableCert

/-! ## 4. Full 360-Block Kernel-Verified `exists_u_I_form` (`22,991` B, `628023bb...`) -/

section FullTargetCerts

set_option Elab.async false
set_option maxRecDepth 262144
set_option maxHeartbeats 1200000

private def form_q0 : List Nat := [
  0x45762e4576692e26, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e3d2b7669, 0x2e73766969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e762e45, 0x7669692e26457669, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669692e73, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x69692e762e457669, 0x69692e2645766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e,
  0x3d2b766969692e73, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e762e457669, 0x6969692e26457669,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x2e73766969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e762e45, 0x7669696969692e26, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969692e3d2b7669, 0x696969692e737669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x2e762e4576696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x2e3d2b7669696969, 0x69692e7376696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e76, 0x2e45766969696969,
  0x69692e2645766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x69692e7376696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e76, 0x2e45766969696969, 0x6969692e26457669, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x696969692e737669, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e762e4576696969, 0x6969696969692e26, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969692e3d2b7669, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969692e762e45, 0x7669696969696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x2e3d2b7669696969, 0x6969696969692e73, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69692e762e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e3d2b30737669, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e76692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x2e3d2b3073766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e,
  0x7669692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669692e73, 0x7669696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e766969692e, 0x2626457669696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969692e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x692e3d2b76696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e737669696969, 0x69696969692e2645, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x69692e3d2b733073, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69692e732a733076, 0x6969696969696969, 0x69692e3d76696969, 0x6969696969692e2b, 0x2a76696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969
]
private theorem form_q0_len : form_q0.length = 216 := by rfl
private def form_q1 : List Nat := [
  0x6969696969696969, 0x69692e732a733076, 0x6969696969696969, 0x69692e7330417669, 0x6969696969696969, 0x696969692e7c2145, 0x7669696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e3d2b766969, 0x6969696969696969, 0x6969692e73766969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x2a73737373737373, 0x737373302a2a7669, 0x692e7669692e2a76, 0x69692e7669692e45, 0x7669696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e264576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969692e3d, 0x2b76696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e7376696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969692e76, 0x2e26457669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969692e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e3d2b76696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x692e737669696969, 0x69696969692e2645, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69692e3d2b766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x69692e732a737669, 0x6969696969696969, 0x696969692e766969, 0x6969696969696969, 0x2e3d766969696969, 0x696969692e2b2a76,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e732a7376696969, 0x6969696969696969, 0x69692e7669696969,
  0x6969696969692e76, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e45766969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x2e3d2b7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e737669, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x696969692e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x692e3d2b2a2a7373, 0x737330766969692e, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e732a, 0x7373766969696969, 0x6969696969696969,
  0x2e76696969696969, 0x696969692e3d7669, 0x6969696969696969, 0x2e2b2a7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969692e732a73, 0x7376696969696969, 0x696969696969692e, 0x7669696969696969, 0x6969692e2a2a7373, 0x737330766969692e, 0x7669696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x692e264576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e2645766969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e762e26,
  0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e2645766969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969692e73766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x7376696969696969, 0x6969692e26457669,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x6969696969696969, 0x6969696969696969
]
private theorem form_q1_len : form_q1.length = 216 := by rfl
private def form_q2 : List Nat := [
  0x6969696969696969, 0x6969696969696969, 0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e732a,
  0x732a737373737373, 0x73737373302a2a76, 0x69692e7669692e2a, 0x7669692e7669692e, 0x7669696969696969, 0x6969692e3d766969, 0x696969696969692e, 0x2b2a766969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e732a732a, 0x7373737373737373, 0x7373302a2a766969, 0x2e7669692e2a7669,
  0x692e7669692e7669, 0x6969696969696969, 0x692e766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e45766969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b2a, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373,
  0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373,
  0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x302a766969692e76, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x692e76696969692e, 0x2626457669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e264576, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e3d2b76696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x69696969692e7376, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e737669696969,
  0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7330737669, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e732a7330766969, 0x6969696969692e3d, 0x7669696969696969, 0x2e2b2a7669696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e732a73, 0x3076696969696969, 0x69692e7330417669, 0x6969696969696969,
  0x696969692e7c2145, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e3d2b766969, 0x6969696969696969,
  0x6969692e73766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x76692e4576696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x69696969692e2645, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69692e3d2b766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x69692e762e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x2e26457669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e3d2b, 0x7669696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69696969692e7376, 0x696969696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969692e732a73, 0x7669696969696969, 0x6969696969692e76, 0x6969696969696969, 0x2e3d766969696969, 0x69692e2b2a766969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x2a73766969696969, 0x6969696969696969, 0x2e76696969696969, 0x69692e7669696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969
]
private theorem form_q2_len : form_q2.length = 216 := by rfl
private def form_q3 : List Nat := [
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969692e737669, 0x6969696969692e26, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969692e3d2b2a73, 0x7373737330766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x7669696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e732a737376, 0x6969696969696969, 0x69696969692e7669, 0x696969696969692e, 0x3d76696969696969,
  0x692e2b2a76696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e732a, 0x7373766969696969, 0x6969696969696969,
  0x2e76696969696969, 0x69692e2a73737373, 0x7330766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e26417669, 0x6969696969696969,
  0x69692e7c21457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x696969696969692e,
  0x7376696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e2b76692e, 0x76692e4576696969, 0x6969696969696969,
  0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x6969696969696969,
  0x69692e7376696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e76, 0x2e26457669696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x692e3d2b76696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e737669696969, 0x692e264576696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969692e3d, 0x2b76696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969692e732a73, 0x2b2a2b2a76696969, 0x6969696969696969, 0x2e73737669692e30, 0x7373737373737373, 0x7330307669696969,
  0x69692e3d76696969, 0x69692e2b2a766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x2a732b2a2b2a7669,
  0x6969696969696969, 0x69692e7373766969, 0x2e30737373737373, 0x7373733030766969, 0x696969692e766969, 0x6969696969696969, 0x696969692e417669, 0x6969696969696969,
  0x6969696969692e7c, 0x2145766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969,
  0x696969696969692e, 0x7376696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e73733026, 0x2645766969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e737669,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x2e26457669696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e3d2b, 0x3073766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969692e732a73, 0x2b2a2b2a76696969, 0x6969696969696969, 0x2e73737669692e73, 0x7669692e73737373, 0x7373737373302b2b, 0x737373302a766969,
  0x6969696969696969, 0x69696969692e7373, 0x7330307669696969, 0x69692e3d76696969, 0x69692e2b2a766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969692e73, 0x2a732b2a2b2a7669, 0x6969696969696969, 0x69692e7373766969, 0x2e737669692e7373, 0x7373737373737330, 0x2b2b737373302a76,
  0x6969696969696969, 0x696969696969692e, 0x7373733030766969, 0x696969692e302645, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969
]
private theorem form_q3_len : form_q3.length = 216 := by rfl
private def form_q4 : List Nat := [
  0x6969696969696969, 0x692e264576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e3d, 0x2b76696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e7376696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969692e73, 0x7669696969692e26, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969692e3d2b3073, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e732a732b2a, 0x2b2a766969696969,
  0x6969696969692e73, 0x737669692e737669, 0x692e737373737373, 0x737373302b2b7373, 0x73302a7669696969, 0x6969696969696969, 0x6969692e73737330, 0x7330766969696969,
  0x692e3d7669696969, 0x692e2b2a76696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e732a, 0x732b2a2b2a766969,
  0x6969696969696969, 0x692e73737669692e, 0x737669692e737373, 0x737373737373302b, 0x2b737373302a7669, 0x6969696969696969, 0x6969696969692e73, 0x7373307330766969,
  0x696969692e304576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e26457669696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e3d2b, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x69696969692e2645,
  0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e3d2b733073, 0x7669696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e732a732b2a, 0x2b2a766969696969, 0x6969696969692e73, 0x737669692e737669, 0x692e737373737373,
  0x737373302b2b7373, 0x73302a7669696969, 0x6969696969696969, 0x6969692e73737330, 0x7373307669696969, 0x69692e3d76696969, 0x69692e2b2a766969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x2a732b2a2b2a7669, 0x6969696969696969, 0x69692e7373766969, 0x2e737669692e7373,
  0x7373737373737330, 0x2b2b737373302a76, 0x6969696969696969, 0x696969696969692e, 0x7373733073733076, 0x6969696969692e73, 0x3026417669696969, 0x6969696969696969,
  0x2e7c214576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e3d, 0x2b76696969696969, 0x6969696969692e73,
  0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e737669692e, 0x4576696969696969, 0x6969696969696969,
  0x6969696969692e26, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e3d2b7669, 0x6969696969696969,
  0x6969696969696969, 0x6969692e73766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x762e457669696969,
  0x6969696969696969, 0x6969696969696969, 0x692e264576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e3d,
  0x2b76696969696969, 0x6969696969696969, 0x696969696969692e, 0x7376696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969692e762e4576, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e26, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969692e3d2b7669, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x692e762e45766969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e2645, 0x7669696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e3d2b766969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e762e45766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e26,
  0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e3d2b7669, 0x6969696969696969, 0x6969696969696969
]
private theorem form_q4_len : form_q4.length = 216 := by rfl
private def form_q5 : List Nat := [
  0x696969696969692e, 0x7376696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e762e4576, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x692e264576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e3d,
  0x2b76696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e73766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969696969692e, 0x762e457669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e26, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969692e3d2b7669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e737669696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e762e, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e2645,
  0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e3d2b766969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e762e, 0x2645766969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e737669,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x2e26457669696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e3d2b, 0x7669696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e732a732b2a2b, 0x2a76696969696969, 0x69696969692e7373, 0x7669692e76696969,
  0x6969696969696969, 0x692e737373737373, 0x7373733073307669, 0x69696969692e3d76, 0x69696969692e2b2a, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x692e732a732b2a2b, 0x2a76696969696969, 0x69696969692e7373, 0x7669692e76696969, 0x6969696969696969, 0x692e737373737373,
  0x7373733073307669, 0x69696969692e7669, 0x6969696969696969, 0x6969696969696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969692e737669, 0x696969692e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x692e3d2b76696969, 0x6969696969696969, 0x6969696969696969, 0x69692e7376696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969692e73, 0x2a732b2a2b2a7669, 0x6969696969696969, 0x69692e7373766969, 0x2e76696969696969, 0x6969696969692e73, 0x7373737373737373,
  0x3073733076696969, 0x6969692e3d766969, 0x6969692e2b2a7669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e,
  0x732a732b2a2b2a76, 0x6969696969696969, 0x6969692e73737669, 0x692e766969696969, 0x696969696969692e, 0x7373737373737373, 0x7330737330766969, 0x696969692e766969,
  0x6969696969696969, 0x6969696969696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e,
  0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969692e737669, 0x696969692e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e3d2b76696969
]
private theorem form_q5_len : form_q5.length = 216 := by rfl
private def form_q6 : List Nat := [
  0x6969696969696969, 0x6969696969696969, 0x6969692e73766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e,
  0x732a732b2a2b2a76, 0x6969696969696969, 0x6969692e73737669, 0x692e766969696969, 0x696969696969692e, 0x7373737373737373, 0x73302b2b73737330, 0x2a76696969696969,
  0x6969696969696969, 0x692e737373303076, 0x6969696969692e3d, 0x7669696969692e2b, 0x2a76696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x69692e732a732b2a, 0x2b2a766969696969, 0x6969696969692e73, 0x737669692e766969, 0x6969696969696969, 0x69692e7373737373, 0x73737373302b2b73,
  0x7373302a76696969, 0x6969696969696969, 0x696969692e737373, 0x3030766969696969, 0x692e766969696969, 0x6969696969696969, 0x6969696969696969, 0x692e264576696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e2645, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x69692e3d2b766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73,
  0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e7376696969, 0x69692e2645766969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e7376696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x2a732b2a2b2a7669, 0x6969696969696969, 0x69692e7373766969,
  0x2e76696969696969, 0x6969696969692e73, 0x7373737373737373, 0x302b2b737373302a, 0x7669696969696969, 0x6969696969696969, 0x2e73737330733076, 0x6969696969692e3d,
  0x7669696969692e2b, 0x2a76696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e732a732b2a, 0x2b2a766969696969,
  0x6969696969692e73, 0x737669692e766969, 0x6969696969696969, 0x69692e7373737373, 0x73737373302b2b73, 0x7373302a76696969, 0x6969696969696969, 0x696969692e737373,
  0x3073307669696969, 0x69692e7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969692e737669, 0x696969692e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x692e3d2b76696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x692e732a732b2a2b, 0x2a76696969696969, 0x69696969692e7373, 0x7669692e76696969, 0x6969696969696969, 0x692e737373737373,
  0x737373302b2b7373, 0x73302a7669696969, 0x6969696969696969, 0x6969692e73737330, 0x7373307669696969, 0x69692e3d76696969, 0x69692e2b2a766969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x2a732b2a2b2a7669, 0x6969696969696969, 0x69692e7373766969, 0x2e76696969696969,
  0x6969696969692e73, 0x7373737373737373, 0x302b2b737373302a, 0x7669696969696969, 0x6969696969696969, 0x2e73737330737330, 0x766969696969692e, 0x7669696969696969,
  0x6969696969696969, 0x6969696969696969, 0x692e264576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e2645,
  0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e3d2b766969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69692e7376696969, 0x69692e2645766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969692e737669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969
]
private theorem form_q6_len : form_q6.length = 216 := by rfl
private def form_q7 : List Nat := [
  0x2e732a732b2a2b2a, 0x7669696969696969, 0x696969692e737376, 0x69692e7376696969, 0x6969696969696969, 0x692e737373737373, 0x737373302b2b7373, 0x73302a7669696969,
  0x6969696969696969, 0x6969692e73737330, 0x3076696969696969, 0x2e3d766969696969, 0x2e2b2a7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969692e732a73, 0x2b2a2b2a76696969, 0x6969696969696969, 0x2e73737669692e73, 0x7669696969696969, 0x69696969692e7373, 0x7373737373737330,
  0x2b2b737373302a76, 0x6969696969696969, 0x696969696969692e, 0x7373733030766969, 0x696969692e766969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e,
  0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969692e737669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x2e26457669696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e3d2b, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969692e73766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x732a732b2a2b2a76, 0x6969696969696969,
  0x6969692e73737669, 0x692e737669696969, 0x6969696969696969, 0x2e73737373737373, 0x7373302b2b737373, 0x302a766969696969, 0x6969696969696969, 0x69692e7373733073,
  0x3076696969696969, 0x2e3d766969696969, 0x2e2b2a7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e732a73,
  0x2b2a2b2a76696969, 0x6969696969696969, 0x2e73737669692e73, 0x7669696969696969, 0x69696969692e7373, 0x7373737373737330, 0x2b2b737373302a76, 0x6969696969696969,
  0x696969696969692e, 0x7373733073307669, 0x69696969692e7669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e264576696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e2645, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x69692e3d2b766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x7669696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e7376696969, 0x69692e2645766969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x7669696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e732a732b2a, 0x2b2a766969696969, 0x6969696969692e73, 0x737669692e737669,
  0x6969696969696969, 0x6969692e73737373, 0x7373737373302b2b, 0x737373302a766969, 0x6969696969696969, 0x69696969692e7373, 0x7330737330766969, 0x696969692e3d7669,
  0x696969692e2b2a76, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e732a732b2a2b2a, 0x7669696969696969,
  0x696969692e737376, 0x69692e7376696969, 0x6969696969696969, 0x692e737373737373, 0x737373302b2b7373, 0x73302a7669696969, 0x6969696969696969, 0x6969692e73737330,
  0x7373307669696969, 0x69692e7669696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969, 0x6969696969696969, 0x696969692e737669, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e766969692e2645, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x69692e3d2b766969, 0x6969696969696969, 0x6969696969696969, 0x6969692e73766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969696969692e, 0x766969692e263d76, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e2a76696969692e, 0x7669696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e2b, 0x2a2b766969696969, 0x6969696969696969
]
private theorem form_q7_len : form_q7.length = 216 := by rfl
private def form_q8 : List Nat := [
  0x692e2a7373307669, 0x6969696969696969, 0x6969696969692e76, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e2a76696969, 0x6969696969696969,
  0x6969696969696969, 0x69692e7669696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x2b76696969696969, 0x6969696969696969, 0x6969696969696969,
  0x692e2b2a2b766969, 0x6969696969696969, 0x696969692e2a7373, 0x3076696969696969, 0x6969696969696969, 0x692e766969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969692e2a7669, 0x6969696969696969, 0x6969696969696969, 0x6969692e76696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e45766969696969,
  0x6969696969696969, 0x696969696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76,
  0x6969696969696969, 0x6969696969696969, 0x696969692e737669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x2e762e4576696969, 0x6969696969696969, 0x6969696969696969, 0x69692e2645766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969692e762e26, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e2645766969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969692e73766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e,
  0x737669696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969,
  0x6969696969696969, 0x696969692e737669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e732a732b2a2b2a,
  0x7669696969696969, 0x696969692e737376, 0x69692e3073737373, 0x7373737373302b2b, 0x737373302a766969, 0x6969696969696969, 0x69696969692e7373, 0x7330307669696969,
  0x69692e3d76696969, 0x69692e2b2a766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x2a732b2a2b2a7669,
  0x6969696969696969, 0x69692e7373766969, 0x2e30737373737373, 0x737373302b2b7373, 0x73302a7669696969, 0x6969696969696969, 0x6969692e73737330, 0x3076696969696969,
  0x2e76696969696969, 0x6969696969696969, 0x6969696969692e26, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69692e2645766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e73766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969696969692e, 0x737669696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76,
  0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x692e732a732b2a2b, 0x2a76696969696969, 0x69696969692e7373, 0x7669692e30737373, 0x737373737373302b, 0x2b737373302a7669, 0x6969696969696969, 0x6969696969692e73,
  0x7373307330766969, 0x696969692e3d7669, 0x696969692e2b2a76, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x2e732a732b2a2b2a, 0x7669696969696969, 0x696969692e737376, 0x69692e3073737373, 0x7373737373302b2b, 0x737373302a766969, 0x6969696969696969, 0x69696969692e7373,
  0x7330733076696969, 0x6969692e76696969, 0x6969696969696969, 0x6969696969696969, 0x69692e7c263d7669, 0x6969696969696969, 0x6969696969692e30, 0x4576696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e3d2b7669, 0x6969696969696969, 0x6969696969696969, 0x6969692e73766969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x7669696969696969, 0x6969696969696969, 0x6969696969692e26
]
private theorem form_q8_len : form_q8.length = 216 := by rfl
private def form_q9 : List Nat := [
  0x3d76696969696969, 0x6969696969696969, 0x692e733045766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e,
  0x3d2b766969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969692e766969, 0x6969696969696969, 0x6969696969696969, 0x69692e4576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x692e264576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e3d, 0x2b76696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69692e762e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e26457669696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e3d2b, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x696969696969692e,
  0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969692e737669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x2e732a7376692e76, 0x6969696969696969, 0x2e3d766969696969, 0x69692e2b2a766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969692e73, 0x2a7376692e766969, 0x6969696969692e76, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e417669,
  0x6969696969696969, 0x696969696969692e, 0x7c21457669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e3d2b,
  0x7669696969696969, 0x6969696969696969, 0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7669,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e45766969, 0x6969696969696969, 0x696969696969692e, 0x2645766969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969, 0x6969696969696969, 0x692e737669696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7669, 0x2e45766969696969, 0x6969696969696969, 0x69696969692e2645,
  0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e3d2b766969, 0x6969696969696969, 0x6969696969696969,
  0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e76692e, 0x4576696969696969, 0x6969696969696969,
  0x69696969692e2645, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e3d2b766969, 0x6969696969696969,
  0x6969696969696969, 0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7373, 0x7373733026457669,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x6969696969696969, 0x69696969692e7376,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e766969696969, 0x6969696969696969, 0x69696969692e2645,
  0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e2645766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e737669, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e762e4576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969
]
private theorem form_q9_len : form_q9.length = 216 := by rfl
private def form_q10 : List Nat := [
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e7376696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969692e76, 0x2e45766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e26, 0x4576696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e3d2b7669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69692e7376696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e76, 0x2e26457669696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x692e3d2b76696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e737669696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e732a73766969, 0x6969696969696969, 0x696969696969692e,
  0x7669696969696969, 0x692e3d7669696969, 0x6969692e2b2a7669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e,
  0x732a737669696969, 0x6969696969696969, 0x69696969692e7669, 0x696969696969692e, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69692e2645766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69692e7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e3d76, 0x6969696969696969, 0x6969696969696969, 0x2e2b2a2b2a737373,
  0x7373307669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e76, 0x6969696969696969, 0x6969696969696969, 0x6969692e76696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e76, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e26457669696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x69696969692e3d2b, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e7376696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e76, 0x2e45766969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x69696969692e2645, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e3d2b766969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969692e762e45, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e264576, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e3d2b76696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e762e26, 0x4576696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e2645766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e73766969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x7376696969696969, 0x692e264576696969, 0x6969696969696969
]
private theorem form_q10_len : form_q10.length = 216 := by rfl
private def form_q11 : List Nat := [
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e3d, 0x2b76696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969692e73766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x732a737669696969, 0x6969696969696969,
  0x6969696969692e76, 0x6969696969696969, 0x2e3d766969696969, 0x69692e2b2a766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969692e73, 0x2a73766969696969, 0x6969696969696969, 0x69696969692e7669, 0x696969696969692e, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x69692e2645766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x69692e7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e3d76, 0x6969696969696969, 0x6969696969696969,
  0x2e2b2a2b2a737373, 0x7373307669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e76, 0x6969696969696969, 0x6969696969696969,
  0x6969692e76696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e76, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969692e45766969, 0x6969696969696969, 0x6969696969696969, 0x69692e2645766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969, 0x696969696969692e, 0x7376696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969692e762e4576, 0x6969696969696969, 0x6969696969696969, 0x69696969692e2645, 0x7669696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e3d2b766969, 0x6969696969696969, 0x6969696969696969, 0x6969692e73766969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x762e457669696969, 0x6969696969696969, 0x6969696969696969, 0x69692e2645766969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969, 0x6969696969696969,
  0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e762e, 0x4576696969696969, 0x6969696969696969,
  0x6969696969696969, 0x692e264576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e3d, 0x2b76696969696969,
  0x6969696969696969, 0x6969696969696969, 0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e762e,
  0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969692e737669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x2e26457669696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e3d2b, 0x7669696969696969, 0x6969696969696969, 0x69696969692e7376,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e732a732b2a2b, 0x2a76696969696969, 0x6969696969696969,
  0x6969692e73737669, 0x692e307373737373, 0x7373737330307669, 0x69696969692e3d76, 0x69696969692e2b2a, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x692e732a732b2a2b, 0x2a76696969696969, 0x6969696969696969, 0x6969692e73737669, 0x692e307373737373, 0x7373737330307669,
  0x69696969692e7669, 0x6969696969696969, 0x6969696969696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969
]
private theorem form_q11_len : form_q11.length = 216 := by rfl
private def form_q12 : List Nat := [
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969692e737669, 0x696969692e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x692e3d2b76696969, 0x6969696969696969, 0x6969696969696969, 0x69692e7376696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969692e73, 0x2a732b2a2b2a7669, 0x6969696969696969, 0x6969696969696969, 0x692e73737669692e, 0x3073737373737373, 0x7373303076696969, 0x6969692e3d766969,
  0x6969692e2b2a7669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x732a732b2a2b2a76, 0x6969696969696969,
  0x6969696969696969, 0x69692e7373766969, 0x2e30737373737373, 0x7373733030766969, 0x696969692e766969, 0x6969696969696969, 0x6969696969696969, 0x6969692e26457669,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e737669, 0x696969692e264576, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e3d2b76696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e73766969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x732a732b2a2b2a2b, 0x76692e7669696969, 0x6969696969696969,
  0x69696969692e7373, 0x7669692e30737373, 0x7373737373733030, 0x766969696969692e, 0x3d7669696969692e, 0x2b2a766969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969692e732a732b, 0x2a2b2a2b76692e76, 0x6969696969696969, 0x6969696969696969, 0x692e73737669692e, 0x3073737373737373,
  0x7373303076696969, 0x6969692e76696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969692e737669, 0x696969692e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x692e3d2b76696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e737669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x2e732a732b2a2b2a, 0x2b76692e76696969, 0x6969696969696969, 0x696969696969692e, 0x73737669692e3073, 0x7373737373737373,
  0x3030766969696969, 0x692e3d7669696969, 0x692e2b2a76696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e732a,
  0x732b2a2b2a2b7669, 0x2e76696969696969, 0x6969696969696969, 0x696969692e737376, 0x69692e3073737373, 0x7373737373303076, 0x6969696969692e76, 0x6969696969696969,
  0x6969696969696969, 0x696969696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b2b,
  0x2b2a766969696969, 0x6969696969696969, 0x696969696969692e, 0x7669696969696969, 0x6969696969696969, 0x69696969692e2a76, 0x6969696969696969, 0x6969696969696969,
  0x69696969692e7669, 0x6969696969696969, 0x6969696969696969, 0x696969692e2b2a76, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e76, 0x6969696969696969,
  0x6969696969696969, 0x6969696969692e2a, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e76696969696969, 0x6969696969696969, 0x6969696969696969,
  0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e2b2b, 0x2a76696969692e76, 0x696969692e2a7373,
  0x302b2a7669696969, 0x6969696969696969, 0x6969696969696969, 0x2e76696969696969, 0x6969696969696969, 0x696969696969692e, 0x2a76696969696969, 0x6969696969696969
]
private theorem form_q12_len : form_q12.length = 216 := by rfl
private def form_qTail : List Nat := [
  0x6969696969696969, 0x2e76696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e2a7373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373,
  0x737373302a766969, 0x692e76696969692e, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e3d2b2b2a,
  0x76696969692e7669, 0x6969692e2a737330, 0x2b2a766969696969, 0x6969696969696969, 0x696969696969692e, 0x7669696969696969, 0x6969696969696969, 0x6969696969692e2a,
  0x7669696969696969, 0x6969696969696969, 0x696969696969692e, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e2b2b2b, 0x2a76696969696969, 0x6969696969696969, 0x6969696969692e76, 0x6969696969696969,
  0x6969696969696969, 0x696969692e2a7669, 0x6969696969696969, 0x6969696969696969, 0x696969692e766969, 0x6969696969696969, 0x6969696969696969, 0x6969692e2b2a7669,
  0x6969696969696969, 0x6969696969696969, 0x69696969692e7669, 0x6969696969696969, 0x6969696969696969, 0x69696969692e2a76, 0x6969696969696969, 0x6969696969696969,
  0x696969696969692e, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e2a737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373,
  0x7373302a76696969
]
private def form_cTail : List Nat := unpackWords64Acc form_qTail [46, 118, 105, 105, 105, 105, 46]
private theorem form_cTail_len : form_cTail.length = 527 := by
  rw [form_cTail, unpackWords64Acc_length]; rfl
private def form_chunked : List Nat := unpackWords64Acc form_q0 (unpackWords64Acc form_q1 (unpackWords64Acc form_q2 (unpackWords64Acc form_q3 (unpackWords64Acc form_q4 (unpackWords64Acc form_q5 (unpackWords64Acc form_q6 (unpackWords64Acc form_q7 (unpackWords64Acc form_q8 (unpackWords64Acc form_q9 (unpackWords64Acc form_q10 (unpackWords64Acc form_q11 (unpackWords64Acc form_q12 (form_cTail)))))))))))))
private theorem form_chunked_len : form_chunked.length = 22991 := by
  unfold form_chunked
  simp only [unpackWords64Acc_length, form_q0_len, form_q1_len, form_q2_len, form_q3_len, form_q4_len, form_q5_len, form_q6_len, form_q7_len, form_q8_len, form_q9_len, form_q10_len, form_q11_len, form_q12_len, form_cTail_len]
private def form_st1 : Sha256State := Sha256State.mk 0x55696536 0xbdb5c4ae 0x62642c6a 0xfc8fbfd2 0xab2d2994 0x493a7e51 0xc6f39cfa 0xe122e720
private theorem form_chk0 (ys : List Nat) :
    stepState 27 sha256Init (unpackWords64Acc form_q0 ys) = some form_st1 := by rfl
private def form_st2 : Sha256State := Sha256State.mk 0x61fa2995 0xb5289a1f 0xb030cfde 0xa5605f81 0xbe42591f 0xc181e934 0xb444130c 0xb4d4d7b4
private theorem form_chk1 (ys : List Nat) :
    stepState 27 form_st1 (unpackWords64Acc form_q1 ys) = some form_st2 := by rfl
private def form_st3 : Sha256State := Sha256State.mk 0x28433d53 0xd2ef922d 0x5476a1da 0x730cff82 0xbd37d424 0x9e43c9f8 0x864fbe92 0xf1c43a0d
private theorem form_chk2 (ys : List Nat) :
    stepState 27 form_st2 (unpackWords64Acc form_q2 ys) = some form_st3 := by rfl
private def form_st4 : Sha256State := Sha256State.mk 0x54b1a135 0x812c7afa 0xde614111 0x90c9c27b 0x1e1f2c96 0xbd3f8ef4 0x6630312e 0xd6442cf6
private theorem form_chk3 (ys : List Nat) :
    stepState 27 form_st3 (unpackWords64Acc form_q3 ys) = some form_st4 := by rfl
private def form_st5 : Sha256State := Sha256State.mk 0x2318ad55 0x08c6edb2 0xe14dd289 0xc68e6aec 0x590d6736 0x4bb14cb8 0x0deae70f 0x89ced88c
private theorem form_chk4 (ys : List Nat) :
    stepState 27 form_st4 (unpackWords64Acc form_q4 ys) = some form_st5 := by rfl
private def form_st6 : Sha256State := Sha256State.mk 0xbadf25e1 0x870904ff 0xf3043f66 0x6b1f91dd 0x38135063 0x956705e3 0x36dae524 0xb9ddec41
private theorem form_chk5 (ys : List Nat) :
    stepState 27 form_st5 (unpackWords64Acc form_q5 ys) = some form_st6 := by rfl
private def form_st7 : Sha256State := Sha256State.mk 0x306f8316 0xd25875da 0x1b9c35e3 0x5d2ad4a1 0xb19febf8 0xb6635cd5 0x3b719c3a 0x2158ccce
private theorem form_chk6 (ys : List Nat) :
    stepState 27 form_st6 (unpackWords64Acc form_q6 ys) = some form_st7 := by rfl
private def form_st8 : Sha256State := Sha256State.mk 0x23358a28 0xb98be3e2 0xf5f04bcf 0x40d1e659 0xf386eff6 0xe10ca755 0x5db34dfe 0x9a40f58a
private theorem form_chk7 (ys : List Nat) :
    stepState 27 form_st7 (unpackWords64Acc form_q7 ys) = some form_st8 := by rfl
private def form_st9 : Sha256State := Sha256State.mk 0x7cd865e5 0x649341f5 0x2820344e 0xfc627e90 0x8acbbe62 0x72b5df8d 0x52998267 0x61393bbb
private theorem form_chk8 (ys : List Nat) :
    stepState 27 form_st8 (unpackWords64Acc form_q8 ys) = some form_st9 := by rfl
private def form_st10 : Sha256State := Sha256State.mk 0xf4de5b4b 0x5173f85d 0xdf541176 0x2e9fd263 0x8326e38c 0xfe068499 0xf3ea2bf4 0x746538b1
private theorem form_chk9 (ys : List Nat) :
    stepState 27 form_st9 (unpackWords64Acc form_q9 ys) = some form_st10 := by rfl
private def form_st11 : Sha256State := Sha256State.mk 0xcc0f8ae8 0x8acc7b3d 0x89cff14c 0xe951a9b1 0xfae8b681 0x239c6a21 0xa17f1092 0x8b367dca
private theorem form_chk10 (ys : List Nat) :
    stepState 27 form_st10 (unpackWords64Acc form_q10 ys) = some form_st11 := by rfl
private def form_st12 : Sha256State := Sha256State.mk 0x2c99d990 0x2e17278b 0x32eb3f22 0x67810f49 0x878f49a5 0x30ebdc05 0xcd6ff5b6 0xd6c79ccf
private theorem form_chk11 (ys : List Nat) :
    stepState 27 form_st11 (unpackWords64Acc form_q11 ys) = some form_st12 := by rfl
private def form_st13 : Sha256State := Sha256State.mk 0x8541c244 0x653fc68a 0xb8906620 0x6e33aa6e 0xbd888196 0x56c9ffed 0x1b7665f9 0x59c49d89
private theorem form_chk12 (ys : List Nat) :
    stepState 27 form_st12 (unpackWords64Acc form_q12 ys) = some form_st13 := by rfl
private theorem form_chunked_sha256 :
    sha256NatBytes form_chunked = "628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa" := by
  unfold sha256NatBytes sha256StateNat
  rw [form_chunked_len]
  unfold form_chunked
  rw [show Nat.add (Nat.div 22991 64) 1 = 27 + 333 from rfl]
  rw [processBytesFuel_stepState 27 333 sha256Init form_st1 _ _ (form_chk0 _)]
  rw [unpackWords64Acc_drop form_q0 _ (by rw [form_q0_len])]
  rw [show 333 = 27 + 306 from rfl]
  rw [processBytesFuel_stepState 27 306 form_st1 form_st2 _ _ (form_chk1 _)]
  rw [unpackWords64Acc_drop form_q1 _ (by rw [form_q1_len])]
  rw [show 306 = 27 + 279 from rfl]
  rw [processBytesFuel_stepState 27 279 form_st2 form_st3 _ _ (form_chk2 _)]
  rw [unpackWords64Acc_drop form_q2 _ (by rw [form_q2_len])]
  rw [show 279 = 27 + 252 from rfl]
  rw [processBytesFuel_stepState 27 252 form_st3 form_st4 _ _ (form_chk3 _)]
  rw [unpackWords64Acc_drop form_q3 _ (by rw [form_q3_len])]
  rw [show 252 = 27 + 225 from rfl]
  rw [processBytesFuel_stepState 27 225 form_st4 form_st5 _ _ (form_chk4 _)]
  rw [unpackWords64Acc_drop form_q4 _ (by rw [form_q4_len])]
  rw [show 225 = 27 + 198 from rfl]
  rw [processBytesFuel_stepState 27 198 form_st5 form_st6 _ _ (form_chk5 _)]
  rw [unpackWords64Acc_drop form_q5 _ (by rw [form_q5_len])]
  rw [show 198 = 27 + 171 from rfl]
  rw [processBytesFuel_stepState 27 171 form_st6 form_st7 _ _ (form_chk6 _)]
  rw [unpackWords64Acc_drop form_q6 _ (by rw [form_q6_len])]
  rw [show 171 = 27 + 144 from rfl]
  rw [processBytesFuel_stepState 27 144 form_st7 form_st8 _ _ (form_chk7 _)]
  rw [unpackWords64Acc_drop form_q7 _ (by rw [form_q7_len])]
  rw [show 144 = 27 + 117 from rfl]
  rw [processBytesFuel_stepState 27 117 form_st8 form_st9 _ _ (form_chk8 _)]
  rw [unpackWords64Acc_drop form_q8 _ (by rw [form_q8_len])]
  rw [show 117 = 27 + 90 from rfl]
  rw [processBytesFuel_stepState 27 90 form_st9 form_st10 _ _ (form_chk9 _)]
  rw [unpackWords64Acc_drop form_q9 _ (by rw [form_q9_len])]
  rw [show 90 = 27 + 63 from rfl]
  rw [processBytesFuel_stepState 27 63 form_st10 form_st11 _ _ (form_chk10 _)]
  rw [unpackWords64Acc_drop form_q10 _ (by rw [form_q10_len])]
  rw [show 63 = 27 + 36 from rfl]
  rw [processBytesFuel_stepState 27 36 form_st11 form_st12 _ _ (form_chk11 _)]
  rw [unpackWords64Acc_drop form_q11 _ (by rw [form_q11_len])]
  rw [show 36 = 27 + 9 from rfl]
  rw [processBytesFuel_stepState 27 9 form_st12 form_st13 _ _ (form_chk12 _)]
  rw [unpackWords64Acc_drop form_q12 _ (by rw [form_q12_len])]
  rfl

private theorem form_bytes_eq_chunked :
    encodeLoweredLtBytesAcc 41 exists_u_I_lt [] = form_chunked := by
  rfl

/-- **Full 360-Block Kernel-Verified SHA-256 of `exists_u_I_form`** (`22,991` B, `=`-language `∃ u I(u)`):
    Matches `tree3-search-halting-induction.py` and R1 `B1-03` consequent bit-for-bit inside Lean's kernel! -/
theorem exists_u_I_form_full_sha256 :
    sha256Ascii (encodeForm exists_u_I_form) =
    "628023bb62e3ba924311a42c7c446a17fb5f0818447ce8278f9d264608d22eaa" := by
  rw [sha256Ascii_encodeForm_local, exists_u_I_form, encodeFormBytesAcc_lowerLt, form_bytes_eq_chunked]
  exact form_chunked_sha256

/-- Exact canonical ASCII length (`22,992` B) of `B2-03` antecedent `.neg exists_u_I_form`. -/
theorem neg_exists_u_I_form_ascii_length :
    (encodeForm (.neg exists_u_I_form)).length = 22992 := by
  rw [encodeForm_length]
  rfl

/-! ## 5. Full 360-Block Kernel-Verified NNF `nnf exists_u_I_form .pos` (`22,991` B, `3d7ade98...`) -/

private def nnf_q1 : List Nat := [
  0x6969696969696969, 0x69692e732a733076, 0x6969696969696969, 0x69692e7330417669, 0x6969696969696969, 0x696969692e7c4176, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e213d2b766969, 0x6969696969696969, 0x6969692e73766969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x2a73737373737373, 0x737373302a2a7669, 0x692e7669692e2a76, 0x69692e7669692e45, 0x7669696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e264576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969692e3d, 0x2b76696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e7376696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969692e76, 0x2e26457669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969692e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e3d2b76696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x692e737669696969, 0x69696969692e2645, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69692e3d2b766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x69692e732a737669, 0x6969696969696969, 0x696969692e766969, 0x6969696969696969, 0x2e3d766969696969, 0x696969692e2b2a76,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e732a7376696969, 0x6969696969696969, 0x69692e7669696969,
  0x6969696969692e76, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e45766969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x2e3d2b7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e737669, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x696969692e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x692e3d2b2a2a7373, 0x737330766969692e, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e732a, 0x7373766969696969, 0x6969696969696969,
  0x2e76696969696969, 0x696969692e3d7669, 0x6969696969696969, 0x2e2b2a7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969692e732a73, 0x7376696969696969, 0x696969696969692e, 0x7669696969696969, 0x6969692e2a2a7373, 0x737330766969692e, 0x7669696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x692e264576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e2645766969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e762e26,
  0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e2645766969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969692e73766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x7376696969696969, 0x6969692e26457669,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x6969696969696969, 0x6969696969696969
]
private theorem nnf_q1_len : nnf_q1.length = 216 := by rfl
private def nnf_q2 : List Nat := [
  0x6969696969696969, 0x6969696969696969, 0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e732a,
  0x732a737373737373, 0x73737373302a2a76, 0x69692e7669692e2a, 0x7669692e7669692e, 0x7669696969696969, 0x6969692e3d766969, 0x696969696969692e, 0x2b2a766969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e732a732a, 0x7373737373737373, 0x7373302a2a766969, 0x2e7669692e2a7669,
  0x692e7669692e7669, 0x6969696969696969, 0x692e766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e45766969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b2a, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373,
  0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373,
  0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x7373737373737373, 0x302a766969692e76, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x692e76696969692e, 0x2626457669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e264576, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e3d2b76696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x69696969692e7376, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e737669696969,
  0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7330737669, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e732a7330766969, 0x6969696969692e3d, 0x7669696969696969, 0x2e2b2a7669696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e732a73, 0x3076696969696969, 0x69692e7330417669, 0x6969696969696969,
  0x696969692e7c4176, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e213d2b766969, 0x6969696969696969,
  0x6969692e73766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x76692e4576696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x69696969692e2645, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69692e3d2b766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x69692e762e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x2e26457669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e3d2b, 0x7669696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69696969692e7376, 0x696969696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969692e732a73, 0x7669696969696969, 0x6969696969692e76, 0x6969696969696969, 0x2e3d766969696969, 0x69692e2b2a766969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x2a73766969696969, 0x6969696969696969, 0x2e76696969696969, 0x69692e7669696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969
]
private theorem nnf_q2_len : nnf_q2.length = 216 := by rfl
private def nnf_q3 : List Nat := [
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969692e737669, 0x6969696969692e26, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969692e3d2b2a73, 0x7373737330766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x7669696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e732a737376, 0x6969696969696969, 0x69696969692e7669, 0x696969696969692e, 0x3d76696969696969,
  0x692e2b2a76696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e732a, 0x7373766969696969, 0x6969696969696969,
  0x2e76696969696969, 0x69692e2a73737373, 0x7330766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e26417669, 0x6969696969696969,
  0x69692e7c41766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x213d2b7669696969, 0x696969696969692e,
  0x7376696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e2b76692e, 0x76692e4576696969, 0x6969696969696969,
  0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x6969696969696969,
  0x69692e7376696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e76, 0x2e26457669696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x692e3d2b76696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e737669696969, 0x692e264576696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969692e3d, 0x2b76696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969692e732a73, 0x2b2a2b2a76696969, 0x6969696969696969, 0x2e73737669692e30, 0x7373737373737373, 0x7330307669696969,
  0x69692e3d76696969, 0x69692e2b2a766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x2a732b2a2b2a7669,
  0x6969696969696969, 0x69692e7373766969, 0x2e30737373737373, 0x7373733030766969, 0x696969692e766969, 0x6969696969696969, 0x696969692e417669, 0x6969696969696969,
  0x6969696969692e7c, 0x4176696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e213d2b76, 0x6969696969696969,
  0x696969696969692e, 0x7376696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e73733026, 0x2645766969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e26457669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e737669,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x2e26457669696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e3d2b, 0x3073766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969692e732a73, 0x2b2a2b2a76696969, 0x6969696969696969, 0x2e73737669692e73, 0x7669692e73737373, 0x7373737373302b2b, 0x737373302a766969,
  0x6969696969696969, 0x69696969692e7373, 0x7330307669696969, 0x69692e3d76696969, 0x69692e2b2a766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969692e73, 0x2a732b2a2b2a7669, 0x6969696969696969, 0x69692e7373766969, 0x2e737669692e7373, 0x7373737373737330, 0x2b2b737373302a76,
  0x6969696969696969, 0x696969696969692e, 0x7373733030766969, 0x696969692e302645, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969
]
private theorem nnf_q3_len : nnf_q3.length = 216 := by rfl
private def nnf_q4 : List Nat := [
  0x6969696969696969, 0x692e264576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e3d, 0x2b76696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e7376696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969692e73, 0x7669696969692e26, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969692e3d2b3073, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e732a732b2a, 0x2b2a766969696969,
  0x6969696969692e73, 0x737669692e737669, 0x692e737373737373, 0x737373302b2b7373, 0x73302a7669696969, 0x6969696969696969, 0x6969692e73737330, 0x7330766969696969,
  0x692e3d7669696969, 0x692e2b2a76696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e732a, 0x732b2a2b2a766969,
  0x6969696969696969, 0x692e73737669692e, 0x737669692e737373, 0x737373737373302b, 0x2b737373302a7669, 0x6969696969696969, 0x6969696969692e73, 0x7373307330766969,
  0x696969692e304576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e26457669696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e3d2b, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x69696969692e2645,
  0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e3d2b733073, 0x7669696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e732a732b2a, 0x2b2a766969696969, 0x6969696969692e73, 0x737669692e737669, 0x692e737373737373,
  0x737373302b2b7373, 0x73302a7669696969, 0x6969696969696969, 0x6969692e73737330, 0x7373307669696969, 0x69692e3d76696969, 0x69692e2b2a766969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x2a732b2a2b2a7669, 0x6969696969696969, 0x69692e7373766969, 0x2e737669692e7373,
  0x7373737373737330, 0x2b2b737373302a76, 0x6969696969696969, 0x696969696969692e, 0x7373733073733076, 0x6969696969692e73, 0x3026417669696969, 0x6969696969696969,
  0x2e7c417669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e213d, 0x2b76696969696969, 0x6969696969692e73,
  0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e737669692e, 0x4576696969696969, 0x6969696969696969,
  0x6969696969692e26, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e3d2b7669, 0x6969696969696969,
  0x6969696969696969, 0x6969692e73766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e, 0x762e457669696969,
  0x6969696969696969, 0x6969696969696969, 0x692e264576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e3d,
  0x2b76696969696969, 0x6969696969696969, 0x696969696969692e, 0x7376696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969692e762e4576, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e26, 0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969692e3d2b7669, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x692e762e45766969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e2645, 0x7669696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e3d2b766969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e762e45766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e26,
  0x4576696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e3d2b7669, 0x6969696969696969, 0x6969696969696969
]
private theorem nnf_q4_len : nnf_q4.length = 216 := by rfl
private def nnf_q9 : List Nat := [
  0x3d76696969696969, 0x6969696969696969, 0x692e733045766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969696969692e,
  0x3d2b766969696969, 0x6969696969696969, 0x6969696969696969, 0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969692e766969, 0x6969696969696969, 0x6969696969696969, 0x69692e4576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x692e264576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969692e3d, 0x2b76696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969692e73, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x69692e762e264576, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e26457669696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e3d2b, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7376, 0x696969696969692e,
  0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x696969692e737669, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x2e732a7376692e76, 0x6969696969696969, 0x2e3d766969696969, 0x69692e2b2a766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969692e73, 0x2a7376692e766969, 0x6969696969692e76, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e417669,
  0x6969696969696969, 0x696969696969692e, 0x7c41766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e213d2b,
  0x7669696969696969, 0x6969696969696969, 0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7669,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969692e45766969, 0x6969696969696969, 0x696969696969692e, 0x2645766969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969, 0x6969696969696969, 0x692e737669696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7669, 0x2e45766969696969, 0x6969696969696969, 0x69696969692e2645,
  0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e3d2b766969, 0x6969696969696969, 0x6969696969696969,
  0x2e73766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e76692e, 0x4576696969696969, 0x6969696969696969,
  0x69696969692e2645, 0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e3d2b766969, 0x6969696969696969,
  0x6969696969696969, 0x692e737669696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69696969692e7373, 0x7373733026457669,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e3d2b7669696969, 0x6969696969696969, 0x69696969692e7376,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x692e766969696969, 0x6969696969696969, 0x69696969692e2645,
  0x7669696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x69692e2645766969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x6969696969696969, 0x696969696969692e, 0x3d2b766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e737669, 0x6969696969696969,
  0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x2e762e4576696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969,
  0x696969696969692e, 0x2645766969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x6969696969696969, 0x696969692e3d2b76, 0x6969696969696969
]
private theorem nnf_q9_len : nnf_q9.length = 216 := by rfl
private def nnf_chunked : List Nat := unpackWords64Acc form_q0 (unpackWords64Acc nnf_q1 (unpackWords64Acc nnf_q2 (unpackWords64Acc nnf_q3 (unpackWords64Acc nnf_q4 (unpackWords64Acc form_q5 (unpackWords64Acc form_q6 (unpackWords64Acc form_q7 (unpackWords64Acc form_q8 (unpackWords64Acc nnf_q9 (unpackWords64Acc form_q10 (unpackWords64Acc form_q11 (unpackWords64Acc form_q12 (form_cTail)))))))))))))
private theorem nnf_chunked_len : nnf_chunked.length = 22991 := by
  unfold nnf_chunked
  simp only [unpackWords64Acc_length, form_q0_len, nnf_q1_len, nnf_q2_len, nnf_q3_len, nnf_q4_len, form_q5_len, form_q6_len, form_q7_len, form_q8_len, nnf_q9_len, form_q10_len, form_q11_len, form_q12_len, form_cTail_len]
private def nnf_st2 : Sha256State := Sha256State.mk 0xbd5df57c 0xe87d20dc 0x2dbee18b 0x9b99504c 0xb9f37efc 0x0fe9d67f 0x9b64c2cf 0x77802dcc
private theorem nnf_chk1 (ys : List Nat) :
    stepState 27 form_st1 (unpackWords64Acc nnf_q1 ys) = some nnf_st2 := by rfl
private def nnf_st3 : Sha256State := Sha256State.mk 0x3a979e58 0x74281629 0xfcfc7cac 0x94192f59 0x2936f9c1 0x5dbb3208 0x4661305c 0x1cc42602
private theorem nnf_chk2 (ys : List Nat) :
    stepState 27 nnf_st2 (unpackWords64Acc nnf_q2 ys) = some nnf_st3 := by rfl
private def nnf_st4 : Sha256State := Sha256State.mk 0xc1f16005 0x67ca6063 0x4fa45fd3 0x0776f6f6 0xad726a3d 0xfa0e9672 0xb367dea0 0xb0a1e57e
private theorem nnf_chk3 (ys : List Nat) :
    stepState 27 nnf_st3 (unpackWords64Acc nnf_q3 ys) = some nnf_st4 := by rfl
private def nnf_st5 : Sha256State := Sha256State.mk 0x80de6cb9 0xdc318b5e 0x4e4c80dd 0x1c0944d7 0x2f6eb30f 0x11b96414 0x8d8f4ad7 0x6c85ab9a
private theorem nnf_chk4 (ys : List Nat) :
    stepState 27 nnf_st4 (unpackWords64Acc nnf_q4 ys) = some nnf_st5 := by rfl
private def nnf_st6 : Sha256State := Sha256State.mk 0xb10133d7 0x09640dac 0x7623fa59 0x021b0d59 0xd758779a 0xdae8d2ac 0x1f645edc 0x1c434017
private theorem nnf_chk5 (ys : List Nat) :
    stepState 27 nnf_st5 (unpackWords64Acc form_q5 ys) = some nnf_st6 := by rfl
private def nnf_st7 : Sha256State := Sha256State.mk 0x3eaf6292 0x5bff3f07 0x06087a66 0xde581cdc 0x952e39f3 0x0bf15275 0x0428e93f 0xb020ebfe
private theorem nnf_chk6 (ys : List Nat) :
    stepState 27 nnf_st6 (unpackWords64Acc form_q6 ys) = some nnf_st7 := by rfl
private def nnf_st8 : Sha256State := Sha256State.mk 0x9ac0c0e8 0xfa6b4efe 0x45aee430 0x17f70c24 0xc899c8fe 0x9b042b0a 0x0c6bb53d 0x47421917
private theorem nnf_chk7 (ys : List Nat) :
    stepState 27 nnf_st7 (unpackWords64Acc form_q7 ys) = some nnf_st8 := by rfl
private def nnf_st9 : Sha256State := Sha256State.mk 0xd719ecab 0x3788bf17 0xa1193441 0x7e99e85b 0x7a3942e6 0x6bfb8063 0x2693c94e 0xd5755342
private theorem nnf_chk8 (ys : List Nat) :
    stepState 27 nnf_st8 (unpackWords64Acc form_q8 ys) = some nnf_st9 := by rfl
private def nnf_st10 : Sha256State := Sha256State.mk 0xb2516013 0xd70a5031 0x772fd895 0xbf8adbdb 0x0bb6f4ae 0xeb950f43 0xd344ba51 0x5f3d27ca
private theorem nnf_chk9 (ys : List Nat) :
    stepState 27 nnf_st9 (unpackWords64Acc nnf_q9 ys) = some nnf_st10 := by rfl
private def nnf_st11 : Sha256State := Sha256State.mk 0x823fa9d4 0x7209eb04 0x8cbef19a 0xdeda5140 0xd970e43d 0xefdf4f73 0x41cdf759 0x997bfae5
private theorem nnf_chk10 (ys : List Nat) :
    stepState 27 nnf_st10 (unpackWords64Acc form_q10 ys) = some nnf_st11 := by rfl
private def nnf_st12 : Sha256State := Sha256State.mk 0xf494b8b4 0x45afe48c 0xec65ec33 0x47c6f1de 0x4b282e47 0xc895a2f5 0x471c438e 0xff4f0347
private theorem nnf_chk11 (ys : List Nat) :
    stepState 27 nnf_st11 (unpackWords64Acc form_q11 ys) = some nnf_st12 := by rfl
private def nnf_st13 : Sha256State := Sha256State.mk 0x7af4a900 0xfa5b69da 0xd76f515c 0x3aef7208 0x6ab41812 0x2e4d402e 0x597512ef 0xabe5e1dd
private theorem nnf_chk12 (ys : List Nat) :
    stepState 27 nnf_st12 (unpackWords64Acc form_q12 ys) = some nnf_st13 := by rfl
private theorem nnf_chunked_sha256 :
    sha256NatBytes nnf_chunked = "3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e" := by
  unfold sha256NatBytes sha256StateNat
  rw [nnf_chunked_len]
  unfold nnf_chunked
  rw [show Nat.add (Nat.div 22991 64) 1 = 27 + 333 from rfl]
  rw [processBytesFuel_stepState 27 333 sha256Init form_st1 _ _ (form_chk0 _)]
  rw [unpackWords64Acc_drop form_q0 _ (by rw [form_q0_len])]
  rw [show 333 = 27 + 306 from rfl]
  rw [processBytesFuel_stepState 27 306 form_st1 nnf_st2 _ _ (nnf_chk1 _)]
  rw [unpackWords64Acc_drop nnf_q1 _ (by rw [nnf_q1_len])]
  rw [show 306 = 27 + 279 from rfl]
  rw [processBytesFuel_stepState 27 279 nnf_st2 nnf_st3 _ _ (nnf_chk2 _)]
  rw [unpackWords64Acc_drop nnf_q2 _ (by rw [nnf_q2_len])]
  rw [show 279 = 27 + 252 from rfl]
  rw [processBytesFuel_stepState 27 252 nnf_st3 nnf_st4 _ _ (nnf_chk3 _)]
  rw [unpackWords64Acc_drop nnf_q3 _ (by rw [nnf_q3_len])]
  rw [show 252 = 27 + 225 from rfl]
  rw [processBytesFuel_stepState 27 225 nnf_st4 nnf_st5 _ _ (nnf_chk4 _)]
  rw [unpackWords64Acc_drop nnf_q4 _ (by rw [nnf_q4_len])]
  rw [show 225 = 27 + 198 from rfl]
  rw [processBytesFuel_stepState 27 198 nnf_st5 nnf_st6 _ _ (nnf_chk5 _)]
  rw [unpackWords64Acc_drop form_q5 _ (by rw [form_q5_len])]
  rw [show 198 = 27 + 171 from rfl]
  rw [processBytesFuel_stepState 27 171 nnf_st6 nnf_st7 _ _ (nnf_chk6 _)]
  rw [unpackWords64Acc_drop form_q6 _ (by rw [form_q6_len])]
  rw [show 171 = 27 + 144 from rfl]
  rw [processBytesFuel_stepState 27 144 nnf_st7 nnf_st8 _ _ (nnf_chk7 _)]
  rw [unpackWords64Acc_drop form_q7 _ (by rw [form_q7_len])]
  rw [show 144 = 27 + 117 from rfl]
  rw [processBytesFuel_stepState 27 117 nnf_st8 nnf_st9 _ _ (nnf_chk8 _)]
  rw [unpackWords64Acc_drop form_q8 _ (by rw [form_q8_len])]
  rw [show 117 = 27 + 90 from rfl]
  rw [processBytesFuel_stepState 27 90 nnf_st9 nnf_st10 _ _ (nnf_chk9 _)]
  rw [unpackWords64Acc_drop nnf_q9 _ (by rw [nnf_q9_len])]
  rw [show 90 = 27 + 63 from rfl]
  rw [processBytesFuel_stepState 27 63 nnf_st10 nnf_st11 _ _ (nnf_chk10 _)]
  rw [unpackWords64Acc_drop form_q10 _ (by rw [form_q10_len])]
  rw [show 63 = 27 + 36 from rfl]
  rw [processBytesFuel_stepState 27 36 nnf_st11 nnf_st12 _ _ (nnf_chk11 _)]
  rw [unpackWords64Acc_drop form_q11 _ (by rw [form_q11_len])]
  rw [show 36 = 27 + 9 from rfl]
  rw [processBytesFuel_stepState 27 9 nnf_st12 nnf_st13 _ _ (nnf_chk12 _)]
  rw [unpackWords64Acc_drop form_q12 _ (by rw [form_q12_len])]
  rfl

private theorem nnf_bytes_eq_chunked :
    encodeNNFLowerLtBytesAcc 41 exists_u_I_lt .pos [] = nnf_chunked := by
  rfl

/-- **Full 360-Block Kernel-Verified SHA-256 of `nnf exists_u_I_form .pos`** (`22,991` B, RW/Tait NNF):
    Matches the canonical one-sided Rathjen–Weiermann NNF target bit-for-bit inside Lean's kernel! -/
theorem nnf_exists_u_I_form_pos_full_sha256 :
    sha256Ascii (encodeNNF (nnf exists_u_I_form .pos)) =
    "3d7ade9870f9e643ff425e93eb6e0e2bae2d4e077f7e220cabe5801b058da22e" := by
  rw [sha256Ascii_encodeNNF, exists_u_I_form, encodeNNFBytesAcc_nnf_lowerLt, nnf_bytes_eq_chunked]
  exact nnf_chunked_sha256

end FullTargetCerts

end ProtocolC.TargetFormulaSHA256Full
