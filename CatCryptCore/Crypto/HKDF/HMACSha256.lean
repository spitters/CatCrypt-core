/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.HKDF.HMACModel
public import CatCryptCore.Crypto.Libcrux.ConcreteInstances

/-!
# HKDF over HMAC-SHA-256 at 32-byte chaining values and 64-byte blocks

`sha256HkdfHmac f` is the `HkdfHmac` record at `K = Vector UInt8 32` and
`B = Vector UInt8 64` with the SHA-256 message padding of RFC 6234 §4.1, the
inner and outer pads `0x36` and `0x5c` of RFC 2104, and the RFC 5869 HKDF-Expand
input `T(i-1) ∥ info ∥ i` with a one-byte counter. The compression function `f`
is a parameter, so no SHA-256 specification is needed here; the arithmetic of the
layout and the padding is what the injectivity results use.

The message of HMAC is the block list compressed after the key block
(`Constructions.NMACPRF.nmac`), so the encodings pad to whole 64-byte blocks and
their length fields count the 64-byte key block: `768` bits for a 32-byte message,
`776` for `info ∥ i` and `1032` for `T(i-1) ∥ info ∥ i`.

## Main definitions

* `pad32`, `sha256Enc`, `sha256Msg` — the one-block padding, the Extract message
  of 32 bytes of input keying material, and the Expand message
* `sha256HkdfHmac` — the record
* `InfoBytes`, `padBytes`, `blocksOf`, `sha256VarMsg` — Expand contexts of at most 86
  bytes, the SHA-256 padding over byte strings, its blocks, and the Expand message over
  a variable-length context
* `sha256HkdfHmacVar` — the record at a variable-length context

## Main results

* `sha256HkdfHmac_msgInjOn` — the Expand encoding determines the context and the
  counter on the counters `1, …, n` for `n ≤ 255`; `sha256HkdfHmac_msgInjOn_one`
  and `sha256HkdfHmac_msgInjOn_two` are the instances at the counter bounds of the
  MLS key schedule and of the Signal root step
* `sha256HkdfHmac_enc_injective` — the Extract encoding is injective
* `padBytes_inj`, `blocksOf_inj`, `sha256VarMsg_msgInjOn` — the padding and its blocks
  determine a message of at most 119 bytes, and the Expand encoding over a
  variable-length context determines the context and the counter
* `sha256HkdfHmacVar_msgInjOn`, `sha256HkdfHmacVar_enc_injective` — the same for the
  record at a variable-length context

## References

* RFC 6234 §4.1, §6.1 (SHA-256 padding and initial hash value)
* RFC 2104 (HMAC)
* RFC 5869 §2.3 (HKDF-Expand)
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.HKDF.HMACSha256

open CatCrypt.Crypto
open CatCrypt.Crypto.HKDF.HMACModel
open CatCrypt.Crypto.Constructions.ECBCPRF (Msg)
open CatCrypt.Crypto.Constructions.KBKDFPRF (MsgInjOn)
open CatCrypt.Crypto.Libcrux.ConcreteInstances (vectorXor)

/-- 32-byte chaining values. -/
abbrev B32 : Type := Vector UInt8 32

/-- 64-byte blocks. -/
abbrev B64 : Type := Vector UInt8 64

/-- Componentwise XOR of byte vectors as the `XorOp` operation, the masking of a key
block by the HMAC pads. -/
instance instXorOpVectorUInt8 (n : ℕ) : XorOp (Vector UInt8 n) := ⟨vectorXor n⟩

/-- A byte vector of positive length has two elements. -/
instance instNontrivialVectorUInt8 (n : ℕ) : Nontrivial (Vector UInt8 (n + 1)) :=
  ⟨Vector.replicate (n + 1) 0, Vector.replicate (n + 1) 1, by
    intro h
    have h0 : (Vector.replicate (n + 1) (0 : UInt8))[0] =
        (Vector.replicate (n + 1) (1 : UInt8))[0] := by rw [h]
    simp at h0⟩

/-! ## The layout -/

/-- The big-endian 8-byte encoding of a message length in bits (RFC 6234 §4.1). -/
def be64 (m : ℕ) : Vector UInt8 8 :=
  Vector.ofFn fun j => (m >>> (8 * (7 - j.val))).toUInt8

/-- The padding of a 32-byte message that follows one 64-byte key block: `0x80`, 23
zero bytes and the bit length `768 = 8 * (64 + 32)`. -/
def tail32 : Vector UInt8 32 :=
  (#v[(0x80 : UInt8)] ++ Vector.replicate 23 (0 : UInt8)) ++ be64 768

/-- The padding of the Expand input `info ∥ i` after one 64-byte key block: `0x80`, 22
zero bytes and the bit length `776 = 8 * (64 + 33)`. -/
def expandTail (i : ℕ) : Vector UInt8 32 :=
  (#v[i.toUInt8, 0x80] ++ Vector.replicate 22 (0 : UInt8)) ++ be64 776

/-- The second block of the Expand input `T(i-1) ∥ info ∥ i` after one 64-byte key
block: the counter, `0x80`, 54 zero bytes and the bit length `1032 = 8 * (64 + 65)`. -/
def chainTail (i : ℕ) : B64 :=
  (#v[i.toUInt8, 0x80] ++ Vector.replicate 54 (0 : UInt8)) ++ be64 1032

/-- A 32-byte value padded into the single block of a SHA-256 message. -/
def pad32 (x : B32) : B64 := x ++ tail32

/-- The SHA-256 initial hash value `H(0)` (RFC 6234 §6.1) in big-endian bytes. -/
def sha256Iv : B32 :=
  #v[0x6a, 0x09, 0xe6, 0x67, 0xbb, 0x67, 0xae, 0x85,
     0x3c, 0x6e, 0xf3, 0x72, 0xa5, 0x4f, 0xf5, 0x3a,
     0x51, 0x0e, 0x52, 0x7f, 0x9b, 0x05, 0x68, 0x8c,
     0x1f, 0x83, 0xd9, 0xab, 0x5b, 0xe0, 0xcd, 0x19]

/-- 32 bytes of input keying material as the HMAC message of HKDF-Extract. -/
def sha256Enc (x : B32) : Msg B64 2 := ⟨[pad32 x], by simp⟩

/-- The HKDF-Expand input `T(i-1) ∥ info ∥ i` with a one-byte counter, padded for
SHA-256 (RFC 5869 §2.3): one block without the previous block, two with it. -/
def sha256Msg : Option B32 → B32 → ℕ → Msg B64 2 := fun p info i =>
  match p with
  | none => ⟨[info ++ expandTail i], by simp⟩
  | some t => ⟨[t ++ info, chainTail i], by simp⟩

/-! ## Injectivity of the layout -/

/-- A natural number below `256` is determined by its byte. -/
theorem toUInt8_inj_of_le {i i' : ℕ} (hi : i ≤ 255) (hi' : i' ≤ 255)
    (h : i.toUInt8 = i'.toUInt8) : i = i' := by
  have hn : (i.toUInt8).toNat = (i'.toUInt8).toNat := by rw [h]
  rw [Nat.toUInt8_eq, Nat.toUInt8_eq, UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at hn
  omega

/-- The one-block padding is injective. -/
theorem pad32_injective : Function.Injective pad32 := fun _ _ h => (Vector.append_inj h).1

/-- The counter below `256` is determined by the one-block Expand padding. -/
theorem expandTail_inj {i i' : ℕ} (hi : i ≤ 255) (hi' : i' ≤ 255)
    (h : expandTail i = expandTail i') : i = i' := by
  have h1 : #v[i.toUInt8, (0x80 : UInt8)] ++ Vector.replicate 22 (0 : UInt8)
      = #v[i'.toUInt8, (0x80 : UInt8)] ++ Vector.replicate 22 (0 : UInt8) :=
    (Vector.append_inj h).1
  have h2 : i.toUInt8 = i'.toUInt8 := by simpa using (Vector.append_inj h1).1
  exact toUInt8_inj_of_le hi hi' h2

/-- The counter below `256` is determined by the second Expand block. -/
theorem chainTail_inj {i i' : ℕ} (hi : i ≤ 255) (hi' : i' ≤ 255)
    (h : chainTail i = chainTail i') : i = i' := by
  have h1 : #v[i.toUInt8, (0x80 : UInt8)] ++ Vector.replicate 54 (0 : UInt8)
      = #v[i'.toUInt8, (0x80 : UInt8)] ++ Vector.replicate 54 (0 : UInt8) :=
    (Vector.append_inj h).1
  have h2 : i.toUInt8 = i'.toUInt8 := by simpa using (Vector.append_inj h1).1
  exact toUInt8_inj_of_le hi hi' h2

/-- **The Extract encoding is injective.** -/
theorem sha256Enc_injective : Function.Injective sha256Enc := by
  intro a b h
  have h' : pad32 a = pad32 b := by simpa [sha256Enc] using h
  exact pad32_injective h'

/-- **The Expand encoding determines the context and the counter** on the counters
`1, …, n` for `n ≤ 255`, the range of the one-byte counter of RFC 5869. -/
theorem sha256Msg_msgInjOn {n : ℕ} (hn : n ≤ 255) : MsgInjOn sha256Msg n := by
  intro p p' info info' i i' _ h2 _ h4 he
  have hi : i ≤ 255 := h2.trans hn
  have hi' : i' ≤ 255 := h4.trans hn
  cases p with
  | none =>
    cases p' with
    | none =>
      have h : info ++ expandTail i = info' ++ expandTail i' := by
        simpa [sha256Msg] using he
      obtain ⟨hinfo, htail⟩ := Vector.append_inj h
      exact ⟨hinfo, expandTail_inj hi hi' htail⟩
    | some t' => simp [sha256Msg] at he
  | some t =>
    cases p' with
    | none => simp [sha256Msg] at he
    | some t' =>
      have h : t ++ info = t' ++ info' ∧ chainTail i = chainTail i' := by
        simpa [sha256Msg, and_assoc] using he
      exact ⟨(Vector.append_inj h.1).2, chainTail_inj hi hi' h.2⟩

/-! ## The record -/

/-- **HKDF over HMAC-SHA-256** at 32-byte chaining values and 64-byte blocks: the
compression function `f`, the RFC 6234 padding of a chaining value and of the Extract
message, the SHA-256 initial hash value, the RFC 2104 pads `0x36` and `0x5c`, a key
padded into a block by zeros, and the RFC 5869 Expand layout `T(i-1) ∥ info ∥ i` in at
most two blocks. -/
def sha256HkdfHmac (f : B32 → B64 → B32) : HkdfHmac B32 B64 where
  f := f
  fpad := pad32
  iv := sha256Iv
  ipad := Vector.replicate 64 0x36
  opad := Vector.replicate 64 0x5c
  kpad k := k ++ Vector.replicate 32 (0 : UInt8)
  ℓ := 2
  enc := sha256Enc
  msg := sha256Msg
  fpad_injective := pad32_injective
  ipad_ne_opad := by
    intro h
    have h0 : (Vector.replicate 64 (0x36 : UInt8))[0]
        = (Vector.replicate 64 (0x5c : UInt8))[0] := by rw [h]
    simp only [Vector.getElem_replicate] at h0
    exact absurd h0 (by decide)

/-- **The Expand encoding of `sha256HkdfHmac f` is injective** in the context and the
counter on the counters `1, …, n` for `n ≤ 255`. -/
theorem sha256HkdfHmac_msgInjOn (f : B32 → B64 → B32) (n : ℕ) (hn : n ≤ 255) :
    MsgInjOn (sha256HkdfHmac f).msg n :=
  sha256Msg_msgInjOn hn

/-- The Expand encoding of `sha256HkdfHmac f` at a single block, the counter bound of
the MLS key schedule. -/
theorem sha256HkdfHmac_msgInjOn_one (f : B32 → B64 → B32) :
    MsgInjOn (sha256HkdfHmac f).msg 1 :=
  sha256HkdfHmac_msgInjOn f 1 (by norm_num)

/-- The Expand encoding of `sha256HkdfHmac f` at two blocks, the counter bound of the
Signal root step. -/
theorem sha256HkdfHmac_msgInjOn_two (f : B32 → B64 → B32) :
    MsgInjOn (sha256HkdfHmac f).msg 2 :=
  sha256HkdfHmac_msgInjOn f 2 (by norm_num)

/-- **The Extract encoding of `sha256HkdfHmac f` is injective**, the hypothesis of the
MLS confirmation-tag and epoch bounds. -/
theorem sha256HkdfHmac_enc_injective (f : B32 → B64 → B32) :
    Function.Injective (sha256HkdfHmac f).enc :=
  sha256Enc_injective


/-! ## Variable-length Expand contexts

The Expand context of a key schedule is a byte string whose length varies with the label:
the RFC 9420 `KDFLabel` with a 32-byte context is 59 bytes, the Signal info strings are 14
and 18 bytes. `InfoBytes` holds all three, and `sha256VarMsg` is the RFC 5869 Expand input
over it, padded for SHA-256.

At the positions of the Expand chain the encoding is the RFC 5869 input: the context and the
counter at the counter 1, the previous block before them at the counters from 2
(`sha256VarMsg_chain_one`, `sha256VarMsg_chain_succ`). At the two positions the chain does
not reach, the previous block is dropped at the counter 1 and a zero block stands in at the
counters from 2, so that the one-byte counter separates the two cases. A context of varying
length needs that separation: with the previous block at every counter,
`msg none (t ++ x) i = msg (some t) x i` while `t ++ x ≠ x`, and `MsgInjOn` fails.
-/

/-- Expand contexts of at most 86 bytes, the longest context whose Expand input
`T(i-1) ∥ info ∥ i` still fits two SHA-256 blocks after the key block. -/
abbrev InfoBytes : Type := {bs : List UInt8 // bs.length ≤ 86}

instance : Inhabited InfoBytes := ⟨⟨[], by simp⟩⟩

/-- A natural number below `256` is determined by its byte, as a congruence. -/
theorem toUInt8_mod_eq {m m' : ℕ} (h : m.toUInt8 = m'.toUInt8) : m % 256 = m' % 256 := by
  have hn : (m.toUInt8).toNat = (m'.toUInt8).toNat := by rw [h]
  rwa [Nat.toUInt8_eq, Nat.toUInt8_eq, UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at hn

/-- A bit length below `2 ^ 16` is determined by its big-endian encoding. -/
theorem be64_inj_of_lt {m m' : ℕ} (hm : m < 65536) (hm' : m' < 65536)
    (h : be64 m = be64 m') : m = m' := by
  have h0 : m % 256 = m' % 256 := by
    have hb := congrArg (fun v : Vector UInt8 8 => v[7]) h
    simp only [be64, Vector.getElem_ofFn] at hb
    exact toUInt8_mod_eq (by simpa using hb)
  have h1 : m / 256 % 256 = m' / 256 % 256 := by
    have hb := congrArg (fun v : Vector UInt8 8 => v[6]) h
    simp only [be64, Vector.getElem_ofFn] at hb
    have hb2 : (m >>> 8).toUInt8 = (m' >>> 8).toUInt8 := by simpa using hb
    simpa [Nat.shiftRight_eq_div_pow] using toUInt8_mod_eq hb2
  omega

/-- The number of zero bytes in the SHA-256 padding of a `c`-byte message that follows one
key block (RFC 6234 §4.1). -/
def padZeros (c : ℕ) : ℕ := (119 - c % 64) % 64

/-- A byte string padded for SHA-256 after one 64-byte key block: `0x80`, the zero bytes of
`padZeros`, and the bit length `8 * (64 + c.length)` in eight big-endian bytes. -/
def padBytes (c : List UInt8) : List UInt8 :=
  (c ++ 0x80 :: List.replicate (padZeros c.length) 0) ++ (be64 (8 * (64 + c.length))).toList

/-- The padded length of a message. -/
theorem padBytes_length (c : List UInt8) :
    (padBytes c).length = c.length + padZeros c.length + 9 := by
  simp [padBytes]
  omega

/-- The padded length is a multiple of the block length. -/
theorem padBytes_length_mod (c : List UInt8) : (padBytes c).length % 64 = 0 := by
  rw [padBytes_length, padZeros]
  omega

/-- The last eight bytes of a padded message are its bit length. -/
theorem padBytes_drop (c : List UInt8) :
    (padBytes c).drop (c.length + padZeros c.length + 1) =
      (be64 (8 * (64 + c.length))).toList := by
  rw [padBytes]
  exact List.drop_left' (by simp; omega)

/-- **A padded message determines the message** for messages of at most `119` bytes: the
length field of RFC 6234 §4.1 gives the length, and the message is the prefix. -/
theorem padBytes_inj {c c' : List UInt8} (hc : c.length ≤ 119) (hc' : c'.length ≤ 119)
    (h : padBytes c = padBytes c') : c = c' := by
  have hsum : c.length + padZeros c.length = c'.length + padZeros c'.length := by
    have hl := congrArg List.length h
    rw [padBytes_length, padBytes_length] at hl
    omega
  have hbe : (be64 (8 * (64 + c.length))).toList = (be64 (8 * (64 + c'.length))).toList := by
    rw [← padBytes_drop, ← padBytes_drop, h, hsum]
  have hn : c.length = c'.length := by
    have hv : be64 (8 * (64 + c.length)) = be64 (8 * (64 + c'.length)) :=
      Vector.toList_inj.mp hbe
    have := be64_inj_of_lt (by omega) (by omega) hv
    omega
  rw [padBytes, padBytes] at h
  have houter := (List.append_inj h (by simp [hn])).1
  exact (List.append_inj houter hn).1

/-- The 64-byte blocks of a byte string, read by position. -/
def blocksOf (bs : List UInt8) : List B64 :=
  (List.range (bs.length / 64)).map fun i =>
    Vector.ofFn fun j : Fin 64 => bs.getD (64 * i + j.val) 0

/-- The number of blocks of a byte string. -/
theorem blocksOf_length (bs : List UInt8) : (blocksOf bs).length = bs.length / 64 := by
  simp [blocksOf]

/-- **A byte string of a length divisible by 64 is determined by its blocks.** -/
theorem blocksOf_inj {bs bs' : List UInt8} (h : bs.length % 64 = 0) (h' : bs'.length % 64 = 0)
    (he : blocksOf bs = blocksOf bs') : bs = bs' := by
  have hlen : bs.length = bs'.length := by
    have hl := congrArg List.length he
    rw [blocksOf_length, blocksOf_length] at hl
    omega
  refine List.ext_getElem hlen fun k hk hk' => ?_
  have hblk : (blocksOf bs)[k / 64]? = (blocksOf bs')[k / 64]? := by rw [he]
  rw [List.getElem?_eq_getElem (by rw [blocksOf_length]; omega),
    List.getElem?_eq_getElem (by rw [blocksOf_length]; omega), Option.some_inj] at hblk
  have hj := congrArg (fun v : B64 => v[k % 64]) hblk
  simp only [blocksOf, List.getElem_map, List.getElem_range, Vector.getElem_ofFn] at hj
  rw [show 64 * (k / 64) + k % 64 = k from by omega] at hj
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at hj
  simpa using hj

/-- The Expand input `T(i-1) ∥ info ∥ i` over a variable-length context, as bytes: the
previous block at the counters from `2`, the context, and the one-byte counter. -/
def varContent (p : Option B32) (info : InfoBytes) (i : ℕ) : List UInt8 :=
  ((if i = 1 then [] else p.elim (List.replicate 32 0) Vector.toList) ++ info.val) ++
    [i.toUInt8]

/-- The prefix of the Expand input at the counters from `2` is one chaining value. -/
theorem prefix_length (p : Option B32) :
    (p.elim (List.replicate 32 (0 : UInt8)) Vector.toList).length = 32 := by
  cases p <;> simp

/-- The Expand input of a context of at most 86 bytes is at most `119` bytes. -/
theorem varContent_length_le (p : Option B32) (info : InfoBytes) (i : ℕ) :
    (varContent p info i).length ≤ 119 := by
  have hp := prefix_length p
  have hi := info.2
  rw [varContent]
  split
  · simp only [List.nil_append, List.length_append, List.length_singleton]
    omega
  · simp only [List.length_append, List.length_singleton, hp]
    omega

/-- The HKDF-Expand input of RFC 5869 §2.3 over a variable-length context, padded for
SHA-256 and split into 64-byte blocks. -/
def sha256VarMsg : Option B32 → InfoBytes → ℕ → Msg B64 2 := fun p info i =>
  ⟨blocksOf (padBytes (varContent p info i)), by
    have h := varContent_length_le p info i
    rw [blocksOf_length, padBytes_length, padZeros]
    omega⟩

/-- At the counter `1`, the first block of the Expand chain, the encoding is the RFC 5869
input `info ∥ 0x01`. -/
theorem sha256VarMsg_chain_one (p : Option B32) (info : InfoBytes) :
    (sha256VarMsg p info 1).val = blocksOf (padBytes (info.val ++ [(1 : ℕ).toUInt8])) := by
  simp [sha256VarMsg, varContent]

/-- At the counters from `2`, the later blocks of the Expand chain, the encoding is the
RFC 5869 input `T(i-1) ∥ info ∥ i`. -/
theorem sha256VarMsg_chain_succ (t : B32) (info : InfoBytes) (i : ℕ) (hi : i ≠ 1) :
    (sha256VarMsg (some t) info i).val =
      blocksOf (padBytes ((t.toList ++ info.val) ++ [i.toUInt8])) := by
  simp [sha256VarMsg, varContent, hi]

/-- **The Expand encoding over a variable-length context determines the context and the
counter** on the counters `1, …, n` for `n ≤ 255`, the range of the one-byte counter of
RFC 5869. -/
theorem sha256VarMsg_msgInjOn {n : ℕ} (hn : n ≤ 255) : MsgInjOn sha256VarMsg n := by
  intro p p' info info' i i' _ h2 _ h4 he
  have hblocks : blocksOf (padBytes (varContent p info i)) =
      blocksOf (padBytes (varContent p' info' i')) := congrArg Subtype.val he
  have hpad := blocksOf_inj (padBytes_length_mod _) (padBytes_length_mod _) hblocks
  have hc := padBytes_inj (varContent_length_le p info i) (varContent_length_le p' info' i') hpad
  rw [varContent, varContent] at hc
  have hlast := (List.append_inj' hc rfl).2
  have hi : i = i' := by
    have hb : i.toUInt8 = i'.toUInt8 := by simpa using hlast
    exact toUInt8_inj_of_le (h2.trans hn) (h4.trans hn) hb
  subst hi
  refine ⟨?_, rfl⟩
  have hpre := (List.append_inj' hc rfl).1
  have hlenpre : (if i = 1 then [] else p.elim (List.replicate 32 (0 : UInt8)) Vector.toList).length
      = (if i = 1 then [] else p'.elim (List.replicate 32 (0 : UInt8)) Vector.toList).length := by
    have hp := prefix_length p
    have hp' := prefix_length p'
    split <;> simp_all
  exact Subtype.ext (List.append_inj hpre hlenpre).2


/-- The inner and outer pads of RFC 2104 differ. -/
theorem sha256_ipad_ne_opad :
    (Vector.replicate 64 (0x36 : UInt8)) ≠ Vector.replicate 64 (0x5c : UInt8) := by
  intro h
  have h0 : (Vector.replicate 64 (0x36 : UInt8))[0]
      = (Vector.replicate 64 (0x5c : UInt8))[0] := by rw [h]
  simp only [Vector.getElem_replicate] at h0
  exact absurd h0 (by decide)

/-- **HKDF over HMAC-SHA-256 with a variable-length Expand context** at 32-byte chaining
values and 64-byte blocks: the record of `sha256HkdfHmac` with the Expand encoding
`sha256VarMsg` over contexts of at most 86 bytes, which hold the RFC 9420 `KDFLabel` with a
32-byte context and the Signal info strings. -/
def sha256HkdfHmacVar (f : B32 → B64 → B32) : HkdfHmacI B32 B64 InfoBytes where
  f := f
  fpad := pad32
  iv := sha256Iv
  ipad := Vector.replicate 64 0x36
  opad := Vector.replicate 64 0x5c
  kpad k := k ++ Vector.replicate 32 (0 : UInt8)
  ℓ := 2
  enc := sha256Enc
  msg := sha256VarMsg
  fpad_injective := pad32_injective
  ipad_ne_opad := sha256_ipad_ne_opad

/-- **The Expand encoding of `sha256HkdfHmacVar f` is injective** in the context and the
counter on the counters `1, …, n` for `n ≤ 255`. -/
theorem sha256HkdfHmacVar_msgInjOn (f : B32 → B64 → B32) (n : ℕ) (hn : n ≤ 255) :
    MsgInjOn (sha256HkdfHmacVar f).msg n :=
  sha256VarMsg_msgInjOn hn

/-- The Expand encoding of `sha256HkdfHmacVar f` at a single block, the counter bound of
the MLS key schedule. -/
theorem sha256HkdfHmacVar_msgInjOn_one (f : B32 → B64 → B32) :
    MsgInjOn (sha256HkdfHmacVar f).msg 1 :=
  sha256HkdfHmacVar_msgInjOn f 1 (by norm_num)

/-- The Expand encoding of `sha256HkdfHmacVar f` at two blocks, the counter bound of the
Signal root step. -/
theorem sha256HkdfHmacVar_msgInjOn_two (f : B32 → B64 → B32) :
    MsgInjOn (sha256HkdfHmacVar f).msg 2 :=
  sha256HkdfHmacVar_msgInjOn f 2 (by norm_num)

/-- **The Extract encoding of `sha256HkdfHmacVar f` is injective**, the hypothesis of the
MLS confirmation-tag and epoch bounds. -/
theorem sha256HkdfHmacVar_enc_injective (f : B32 → B64 → B32) :
    Function.Injective (sha256HkdfHmacVar f).enc :=
  sha256Enc_injective

end CatCrypt.Crypto.HKDF.HMACSha256
