/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HomSteps2
public import CatCryptCore.Crypto.TLS.Bertie.RecScheme

/-!
# Bertie's record layer against the record model

Bertie protects application data with `encrypt_data` and opens it with `decrypt_data`, over a
duplex cipher state that holds the write key and IV and the sequence number of each direction.
This module states the record layer of one direction at AES-128-GCM as a record scheme
`bertieRec er hd L` (`RecScheme`) and proves that it simulates the model scheme
`recModel D nce hd L`, so that its view is the real view `recRealView` of core `RecordView`.

The record encodings `BertieRecEnc` encode the write keys, the IVs, the plaintexts (of fixed
length `plen`, so that the record header is the constant `recHdr (plen + 17)`), the AEAD
ciphertexts and the header as Bertie bytes, with decoders of the plaintexts and ciphertexts.
The scheme `bertieRec` seals a plaintext by `encrypt_data` at padding `0` and returns the AEAD
ciphertext of the record (the record without its five header bytes); it opens a ciphertext by
`decrypt_data` on the record of the header `er.hd hd` and the ciphertext. Its state is the write
key and IV and Bertie's sequence number.

The hom record `BertieRecordHom D hd tk e er` states what the `BertieDeps` operations compute at
the encodings: `aead_encrypt` at the encoded key, nonce and header is the AEAD scheme `D` on the
inner plaintext (the plaintext followed by the content type `23`); `aead_decrypt` followed by
Bertie's padding and content-type check `recPayload` and the decoder of plaintexts is the
decryption of `D`; and `hkdf_expand` at the `"key"` and `"iv"` labels of an encoded secret gives
the encoded write key and IV `tk`. The write key and IV that `derive_aead_key_iv` derives from a
stored secret are then a lemma (`derive_aead_key_iv_enc`). `decrypt_data` is `aead_decrypt`
followed by `recPayload` (`decrypt_data_eq`).

The padding scan `padlen` is emitted as a `partial def`, so that no equation of it is available.
`PadlenSpec` states its value at an inner plaintext that ends in the content type `23`; under it
`recPayload` returns the bytes before that type (`recPayload_append`), and an `aead_decrypt` that
returns the inner plaintext of `D` gives the opening field (`open_of_inner`). `NonceEnc` states
that `derive_iv_ctr` computes the nonce function `nce` at the encodings.

## Main definitions

* `recHdr`: the header of a TLS 1.3 application-data record of a given length.
* `recPayload`: Bertie's check of a decrypted inner plaintext.
* `BertieRecEnc`: the record encodings.
* `BertieRecordHom`: the hom record of the AEAD and HKDF-Expand operations at the encodings.
* `bertieRec`: Bertie's record layer of one direction as a `RecScheme`.
* `bertieRecordView`: the view of a record schedule against Bertie's record layer.

## Main results

* `decrypt_data_eq`, `recPayload_append`, `open_of_inner`: opening a record.
* `derive_aead_key_iv_enc`: the record key and IV that Bertie derives from a stored secret.
* `bertieRec_sim`: Bertie's record layer simulates the model scheme.
* `bertie_record_view`: the view of Bertie's record layer is the real view `recRealView`.
-/

@[expose] public section

set_option autoImplicit false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.AKE.RecordView
open CatCrypt.Crypto.AKE.TLSSquare (TKey)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open Spec

/-! ## Encodings and the hom record -/

/-- The header of a TLS 1.3 application-data record whose AEAD ciphertext has `n` bytes: the
content type `23`, the legacy version `3,3` and the length as two big-endian bytes. -/
def recHdr (n : ℕ) : Bytes_T := #[23, 3, 3, ((n / 256 : ℕ) : Int), ((n % 256 : ℕ) : Int)]

/-- **The record encodings**: write keys `Kt`, IVs `N`, plaintexts `Pt` of length `plen`, AEAD
ciphertexts `Ct` of length `plen + 17` and headers `Hd` as Bertie bytes, with decoders of
plaintexts and ciphertexts. -/
structure BertieRecEnc (Pt Ct N Hd Kt : Type) where
  /-- Write keys. -/
  kt : Kt → Bytes_T
  /-- IVs and nonces. -/
  n : N → Bytes_T
  /-- Plaintexts. -/
  inner : Pt → Bytes_T
  /-- AEAD ciphertexts. -/
  ct : Ct → Bytes_T
  /-- Headers. -/
  hd : Hd → Bytes_T
  /-- The decoder of plaintexts. -/
  decPt : Bytes_T → Option Pt
  /-- The decoder of ciphertexts. -/
  decCt : Bytes_T → Option Ct
  /-- The length of the plaintexts. -/
  plen : ℕ
  /-- Plaintexts have length `plen`. -/
  inner_size : ∀ p, (inner p).size = plen
  /-- Ciphertexts have length `plen + 17`: the inner plaintext and the tag. -/
  ct_size : ∀ c, (ct c).size = plen + 17
  /-- A plaintext fits one record. -/
  plen_le : plen ≤ 16384
  /-- IVs have at least eight bytes. -/
  n_size : ∀ iv, 8 ≤ (n iv).size
  /-- The decoder of plaintexts inverts the encoding. -/
  decPt_inner : ∀ p, decPt (inner p) = some p
  /-- The decoder of ciphertexts inverts the encoding. -/
  decCt_ct : ∀ c, decCt (ct c) = some c

variable [BertieDeps]

/-- **Bertie's check of a decrypted inner plaintext**, as `decrypt_record_payload` and
`decrypt_data` perform it after AEAD decryption: the padding scan `padlen` gives the number of
trailing zero bytes, the byte before them must be the content type of application data, and the
bytes before that byte are the payload. -/
noncomputable def recPayload (plain : Bytes_T) : Except Int Bytes_T :=
  let padding := padlen plain (Bytes_len plain)
  match check (Hax.lt padding (Bytes_len plain)) with
  | .ok _ =>
    let payload_len := Hax.sub (Hax.sub (Bytes_len plain) padding) (1 : Int)
    match ContentType_try_from_u8 (Declassify_u8_declassify (Hax.index plain payload_len)) with
    | .ok ct =>
      match check (Hax.beq ct ContentType.ApplicationData) with
      | .ok _ => .ok (Bytes_slice_range plain (Hax.Range (0 : Int) payload_len))
      | .error r => .error r
    | .error r => .error r
  | .error r => .error r

/-- **The hom record of the record layer.** At the encodings `er`, AES-128-GCM encryption under
the encoded key at the encoded nonce and the header `er.hd hd` is the AEAD scheme `D` on the
inner plaintext (the plaintext followed by the content type `23`); AES-128-GCM decryption
followed by Bertie's check `recPayload` and the decoder of plaintexts is the decryption of `D`;
and HKDF-Expand at SHA-256 of an encoded secret at the `"key"` and `"iv"` labels gives the
encoded write key and IV `tk`. -/
structure BertieRecordHom {Pt Ct N Hd Kt S W Tr Hs VK SK Sig Sec Rng C : Type}
    [SampleableType Pt] (D : AEADDef Pt Ct (N × Hd) Kt) (hd : Hd) (tk : Sec → Kt × N)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (er : BertieRecEnc Pt Ct N Hd Kt) : Prop where
  /-- Sealing: the encoded ciphertext of `D`. -/
  «seal» : ∀ k n pt,
    aead_encrypt (er.kt k, .Aes128Gcm) (er.n n) (er.inner pt ++ #[23]) (er.hd hd) =
      .ok (er.ct (D.encrypt k pt (n, hd)))
  /-- Opening: decryption, Bertie's padding and content-type check and the decoder of
  plaintexts give the plaintext of `D`, or a rejection. -/
  open_ : ∀ k n c,
    ((aead_decrypt (er.kt k, .Aes128Gcm) (er.n n) (er.ct c) (er.hd hd)).toOption.bind
      fun b => (recPayload b).toOption).bind er.decPt = D.decrypt k c (n, hd)
  /-- The write key of a secret. -/
  key : ∀ s, hkdf_expand .SHA256 (e.sec s) (hkdfLabel 16 "key" #[]) 16 = .ok (er.kt (tk s).1)
  /-- The write IV of a secret. -/
  iv : ∀ s, hkdf_expand .SHA256 (e.sec s) (hkdfLabel 12 "iv" #[]) 12 = .ok (er.n (tk s).2)

/-- The padding scan `padlen` finds no padding in an inner plaintext that ends in the content
type `23`. -/
def PadlenSpec : Prop := ∀ p : Bytes_T, padlen (p ++ #[23]) ((p ++ #[23]).size : Int) = 0

/-- `derive_iv_ctr` computes the nonce function `nce` at the encoded IVs and the sequence
numbers below `L`. -/
def NonceEnc {Pt Ct N Hd Kt : Type} (er : BertieRecEnc Pt Ct N Hd Kt) (nce : N → ℕ → N)
    (L : ℕ) : Prop :=
  ∀ iv (i : ℕ), i < L → derive_iv_ctr (er.n iv) i = er.n (nce iv i)

/-! ## The record layer as a scheme -/

/-- The duplex cipher state at AES-128-GCM with the write key and IV `kiv` and the sequence
number `n` in both directions. -/
def duplexOf (kiv : (Bytes_T × AeadAlgorithm) × Bytes_T) (n : Int) : DuplexCipherState1_T :=
  DuplexCipherState1 .Aes128Gcm kiv n kiv n default

variable {Pt Ct N Hd Kt : Type}

/-- **Bertie's record layer** of one direction at the encodings `er`, the header `hd` and the
bound `L`: the state is a write key and IV and a sequence number; a plaintext is sealed by
`encrypt_data` at padding `0`, with the AEAD ciphertext of the record as answer; a ciphertext is
opened by `decrypt_data` on the record of the header `er.hd hd` and the ciphertext; sequence
numbers from `L` on are refused. -/
noncomputable def bertieRec (er : BertieRecEnc Pt Ct N Hd Kt) (hd : Hd) (L : ℕ) :
    RecScheme ((Bytes_T × AeadAlgorithm) × Bytes_T) (((Bytes_T × AeadAlgorithm) × Bytes_T) × Int)
      Pt Ct where
  init kiv := (kiv, 0)
  sealRec s pt :=
    if s.2 < L then
      match encrypt_data (er.inner pt) 0 (duplexOf s.1 s.2) with
      | .ok r => (er.decCt (r.1.extract 5 r.1.size)).map fun c => (c, (r.2.2.1, r.2.2.2.1))
      | .error _ => none
    else none
  openRec s c :=
    if s.2 < L then
      match decrypt_data (er.hd hd ++ er.ct c) (duplexOf s.1 s.2) with
      | .ok r => (er.decPt r.1).map fun p => (p, (r.2.2.2.2.1, r.2.2.2.2.2.1))
      | .error _ => none
    else none

/-- The encoded write key and IV at AES-128-GCM. -/
def encKiv (er : BertieRecEnc Pt Ct N Hd Kt) (kiv : Kt × N) : (Bytes_T × AeadAlgorithm) × Bytes_T :=
  ((er.kt kiv.1, .Aes128Gcm), er.n kiv.2)

/-- The relation of the states of Bertie's record layer and the model scheme: the encoded write
key and IV and the same sequence number. -/
def recRel (er : BertieRecEnc Pt Ct N Hd Kt) (s' : ((Bytes_T × AeadAlgorithm) × Bytes_T) × Int)
    (s : (Kt × N) × ℕ) : Prop :=
  s' = (encKiv er s.1, (s.2 : Int))

/-! ## Sealing and opening at the encodings -/

section ByteFacts

omit [BertieDeps]

/-- `Hax.lt` at integers in order. -/
theorem hax_lt_of (a b : Int) (h : a < b) : Hax.lt a b = true := decide_eq_true h

/-- `Hax.le` at integers in order. -/
theorem hax_le_of (a b : Int) (h : a ≤ b) : Hax.le a b = true := decide_eq_true h

/-- `Hax.ge` at integers in order. -/
theorem hax_ge_of (a b : Int) (h : b ≤ a) : Hax.ge a b = true := decide_eq_true h

/-- Bertie's `check` of a true condition. -/
theorem check_of {b : Bool} (h : b = true) : check b = .ok () := by
  subst h; rfl

/-- `Hax.gt` at integers in order. -/
theorem hax_gt_of (a b : Int) (h : b < a) : Hax.gt a b = true := decide_eq_true h

/-- The length of a record of a header and a ciphertext of `ℓ + 17` bytes. -/
theorem len_hdr_append (ℓ : ℕ) (c : Bytes_T) (hc : c.size = ℓ + 17) :
    Bytes_len (recHdr (ℓ + 17) ++ c) = ((ℓ + 22 : ℕ) : Int) := by
  simp [Bytes_len, Hax.array_len, «Bytes.0», recHdr, hc]
  omega

/-- The first five bytes of a record are its header. -/
theorem slice_hdr (n : ℕ) (c : Bytes_T) :
    Bytes_slice_range (recHdr n ++ c) (Hax.Range 0 5) = recHdr n := by
  simp [Bytes_slice_range, Hax.slice_range, Hax.Range, Hax.range, Hax.index, Hax.array_len,
    Hax.into, «Bytes.0», Hax.add, recHdr]

/-- The bytes of a record after its header are its ciphertext. -/
theorem slice_ct (ℓ : ℕ) (c : Bytes_T) (hc : c.size = ℓ + 17) :
    Bytes_slice_range (recHdr (ℓ + 17) ++ c) (Hax.Range 5 ((ℓ + 22 : ℕ) : Int)) = c := by
  have h0 : Hax.index (Hax.Range 5 ((ℓ + 22 : ℕ) : Int)) 0 = 5 := by
    simp [Hax.Range, Hax.range, Hax.index]
    omega
  have h1 : Hax.array_len (Hax.Range 5 ((ℓ + 22 : ℕ) : Int)) = ((ℓ + 17 : ℕ) : Int) := by
    simp [Hax.Range, Hax.range, Hax.array_len]
    omega
  simp only [Bytes_slice_range, h0, h1, Hax.slice_range, Hax.into, «Bytes.0», Hax.add]
  rw [show ((5 : Int) + ((ℓ + 17 : ℕ) : Int)).toNat = 5 + c.size by omega,
    show (5 : Int).toNat = 5 from rfl, Array.extract_append]
  simp [recHdr]

/-- The bytes of a record after its five header bytes. -/
theorem extract_hdr (n : ℕ) (c : Bytes_T) : (recHdr n ++ c).extract 5 = c := by
  rw [Array.extract_append]
  simp [recHdr]

/-- Bertie's comparison of a header with itself. -/
theorem check_eq_recHdr (n : ℕ) : check_eq (recHdr n) (recHdr n) = .ok () := by
  simp [check_eq, check_eq_inner, check_eq_slice, eq_slice, eq1, Bytes_as_raw, Hax.deref,
    «Bytes.0», Hax.bne, Hax.beq, Hax.array_len, Hax.foldRange, Hax.foldRange.go, recHdr,
    Hax.index, Declassify_u8_declassify]

/-- The header bytes that Bertie computes from a ciphertext length below `2^16` are `recHdr`. -/
theorem hdr_bytes (n : ℕ) (h : n < 65536) :
    (Hax.into #[23, 3, 3, Hax.index (Hax.to_be_bytes_w 16 (Hax.castVal_w 16 (n : Int))) 0,
      Hax.index (Hax.to_be_bytes_w 16 (Hax.castVal_w 16 (n : Int))) 1] : Bytes_T) =
      recHdr n := by
  have hm : Hax.castVal_w 16 (n : Int) = n := Hax.castVal_w_of_lt (by omega) (by push_cast; omega)
  rw [hm]
  simp [Hax.into, Hax.to_be_bytes_w, Hax.mod2w, Hax.index, recHdr]
  omega

end ByteFacts

/-- `encrypt_data` at padding `0` on a payload of at most `16384` bytes, at an IV of at least
eight bytes and a sequence number below `2^64 - 1`: the record of the header and the AEAD
ciphertext of the inner plaintext, and the next sequence number. -/
theorem encrypt_data_ok (key : Bytes_T × AeadAlgorithm) (ivb p : Bytes_T) (i : ℕ)
    (hiv : 8 ≤ ivb.size) (hp : p.size ≤ 16384) (hi : i < 18446744073709551615) :
    encrypt_data p 0 (duplexOf (key, ivb) i) =
      (aead_encrypt key (derive_iv_ctr ivb i) (p ++ #[23]) (recHdr (p.size + 17))).map
        fun cip => (recHdr (p.size + 17) ++ cip,
          DuplexCipherState1 .Aes128Gcm (key, ivb) ((i : Int) + 1) (key, ivb) i default) := by
  have hin : Bytes_concat (Bytes_concat (AppData_into_raw p)
      (bytes1 (Hax.castVal_w 8 ContentType.ApplicationData.discriminant))) (Bytes_zeroes 0) =
      p ++ #[23] := by
    simp [Bytes_concat, concat_inner, Bytes_extend_from_slice, Hax.extend_from_slice,
      Hax.deref, «Bytes.0», bytes1, Hax.into, Bytes_zeroes, Hax.from_elem, «Bytes.mk»,
      AppData_into_raw, «AppData.0», ContentType.discriminant, Hax.castVal_w, Hax.mod2w]
  have c1 : Hax.ge (Bytes_len ivb) 8 = true :=
    decide_eq_true (show (8 : Int) ≤ (ivb.size : Int) by omega)
  have c2 : Hax.le (Bytes_len (AppData_into_raw p)) 16384 = true :=
    decide_eq_true (show (p.size : Int) ≤ 16384 by omega)
  have c3 : Hax.le (0 : Int) 16384 = true := hax_le_of _ _ (by omega)
  have hx : Hax.add (Bytes_len (p ++ #[23])) 16 = ((p.size + 17 : ℕ) : Int) := by
    simp only [Hax.add, Bytes_len, Hax.array_len, «Bytes.0», Array.size_append,
      List.size_toArray, List.length_cons, List.length_nil]; push_cast; omega
  have c4 : Hax.le ((p.size + 17 : ℕ) : Int) 65536 = true := hax_le_of _ _ (by omega)
  have c5 : Hax.lt (i : Int) 18446744073709551615 = true := hax_lt_of _ _ (by exact_mod_cast hi)
  unfold encrypt_data encrypt_record_payload
  dsimp only
  rw [hin, show «DuplexCipherState1.1» (duplexOf (key, ivb) i) = (key, ivb) from rfl,
    show «DuplexCipherState1.2» (duplexOf (key, ivb) i) = (i : Int) from rfl,
    show «.iv» (key, ivb) = ivb from rfl, show «.key» (key, ivb) = key from rfl, hx,
    check_of c1, check_of c2, check_of c3, ite_eq_left c4, check_of c5,
    hdr_bytes _ (show p.size + 17 < 65536 by omega)]
  dsimp only
  cases aead_encrypt key (derive_iv_ctr ivb i) (p ++ #[23]) (recHdr (p.size + 17)) <;> rfl

/-- `decrypt_data` on a record whose AEAD decryption fails is an error. -/
theorem decrypt_data_error (key : Bytes_T × AeadAlgorithm) (ivb c : Bytes_T) (ℓ i : ℕ)
    (hiv : 8 ≤ ivb.size) (hc : c.size = ℓ + 17) (hℓ : ℓ ≤ 16384) (err : Int)
    (hd : aead_decrypt key (derive_iv_ctr ivb i) c (recHdr (ℓ + 17)) = .error err) :
    (decrypt_data (recHdr (ℓ + 17) ++ c) (duplexOf (key, ivb) i)).toOption = none := by
  have c1 : Hax.ge (Bytes_len ivb) 8 = true :=
    hax_ge_of _ _ (by simp only [Bytes_len, Hax.array_len, «Bytes.0»]; omega)
  have hb : Hax.band (Hax.le ((ℓ + 22 : ℕ) : Int) 65541) (Hax.gt ((ℓ + 22 : ℕ) : Int) 21) =
      true := by
    rw [hax_le_of _ _ (by omega), hax_gt_of _ _ (by omega)]; rfl
  have hs : Hax.sub ((ℓ + 22 : ℕ) : Int) 5 = ((ℓ + 17 : ℕ) : Int) := by
    simp only [Hax.sub]; omega
  unfold decrypt_data decrypt_record_payload
  dsimp -iota -proj -beta -eta only
  rw [show «DuplexCipherState1.3» (duplexOf (key, ivb) i) = (key, ivb) from rfl,
    show «DuplexCipherState1.4» (duplexOf (key, ivb) i) = (i : Int) from rfl,
    show «.iv» (key, ivb) = ivb from rfl, show «.key» (key, ivb) = key from rfl,
    check_of c1, len_hdr_append ℓ c hc, ite_eq_left hb, hs, hdr_bytes _ (by omega), slice_hdr,
    check_eq_recHdr, slice_ct ℓ c hc, hd]
  rfl

/-- `decrypt_data` on a record whose AEAD decryption gives an inner plaintext of a payload of
`ℓ` bytes and the content type `23`: the payload and the next sequence number. -/
theorem decrypt_data_ok (hpad : PadlenSpec) (key : Bytes_T × AeadAlgorithm) (ivb c p : Bytes_T)
    (ℓ i : ℕ) (hiv : 8 ≤ ivb.size) (hc : c.size = ℓ + 17) (hℓ : ℓ ≤ 16384) (hp : p.size = ℓ)
    (hi : i < 18446744073709551615)
    (hd : aead_decrypt key (derive_iv_ctr ivb i) c (recHdr (ℓ + 17)) = .ok (p ++ #[23])) :
    decrypt_data (recHdr (ℓ + 17) ++ c) (duplexOf (key, ivb) i) =
      .ok (p, DuplexCipherState1 .Aes128Gcm (key, ivb) i (key, ivb) ((i : Int) + 1) default) := by
  have c1 : Hax.ge (Bytes_len ivb) 8 = true :=
    hax_ge_of _ _ (by simp only [Bytes_len, Hax.array_len, «Bytes.0»]; omega)
  have hb : Hax.band (Hax.le ((ℓ + 22 : ℕ) : Int) 65541) (Hax.gt ((ℓ + 22 : ℕ) : Int) 21) =
      true := by
    rw [hax_le_of _ _ (by omega), hax_gt_of _ _ (by omega)]; rfl
  have hs : Hax.sub ((ℓ + 22 : ℕ) : Int) 5 = ((ℓ + 17 : ℕ) : Int) := by
    simp only [Hax.sub]; omega
  have hbl : Bytes_len (p ++ #[23]) = ((ℓ + 1 : ℕ) : Int) := by
    simp [Bytes_len, Hax.array_len, «Bytes.0», hp]
  have hp0 : padlen (p ++ #[23]) ((ℓ + 1 : ℕ) : Int) = 0 := by
    have h := hpad p
    rwa [show (((p ++ #[(23 : Int)]).size : ℕ) : Int) = ((ℓ + 1 : ℕ) : Int) by simp [hp]] at h
  have c2 : Hax.lt (0 : Int) ((ℓ + 1 : ℕ) : Int) = true := hax_lt_of _ _ (by omega)
  have hpl : Hax.sub (Hax.sub ((ℓ + 1 : ℕ) : Int) 0) 1 = (ℓ : Int) := by
    simp only [Hax.sub]; omega
  have hix : Hax.index (p ++ #[23]) (ℓ : Int) = 23 := by
    subst hp; simp [Hax.index]
  have hsl : Bytes_slice_range (p ++ #[23]) (Hax.Range 0 (ℓ : Int)) = p := by
    have h0 : Hax.index (Hax.Range 0 (ℓ : Int)) 0 = 0 := by
      simp [Hax.Range, Hax.range, Hax.index]
    have h1 : Hax.array_len (Hax.Range 0 (ℓ : Int)) = (ℓ : Int) := by
      simp [Hax.Range, Hax.range, Hax.array_len]
    simp only [Bytes_slice_range, h0, h1, Hax.slice_range, Hax.into, «Bytes.0», Hax.add]
    subst hp; simp
  have c5 : Hax.lt (i : Int) 18446744073709551615 = true := hax_lt_of _ _ (by exact_mod_cast hi)
  unfold decrypt_data decrypt_record_payload
  dsimp -iota -proj -beta -eta only
  rw [show «DuplexCipherState1.3» (duplexOf (key, ivb) i) = (key, ivb) from rfl,
    show «DuplexCipherState1.4» (duplexOf (key, ivb) i) = (i : Int) from rfl,
    show «.iv» (key, ivb) = ivb from rfl, show «.key» (key, ivb) = key from rfl,
    check_of c1, len_hdr_append ℓ c hc, ite_eq_left hb, hs, hdr_bytes _ (by omega), slice_hdr,
    check_eq_recHdr, slice_ct ℓ c hc, hd, check_of c5]
  dsimp -proj -eta only
  rw [hbl, hp0, check_of c2, hpl, hix, hsl]
  rfl

/-- **`decrypt_data` is AEAD decryption followed by Bertie's check.** On the record of the header
of a ciphertext `c` of `ℓ + 17` bytes, at an IV of at least eight bytes and a sequence number
below `2^64 - 1`, `decrypt_data` succeeds exactly when AES-128-GCM decryption and `recPayload`
succeed, with the payload of `recPayload` and the next sequence number. -/
theorem decrypt_data_eq (key : Bytes_T × AeadAlgorithm) (ivb c : Bytes_T) (ℓ i : ℕ)
    (hiv : 8 ≤ ivb.size) (hc : c.size = ℓ + 17) (hℓ : ℓ ≤ 16384)
    (hi : i < 18446744073709551615) :
    (decrypt_data (recHdr (ℓ + 17) ++ c) (duplexOf (key, ivb) i)).toOption =
      ((aead_decrypt key (derive_iv_ctr ivb i) c (recHdr (ℓ + 17))).toOption.bind
        fun b => (recPayload b).toOption).map fun q =>
          (q, DuplexCipherState1 .Aes128Gcm (key, ivb) i (key, ivb) ((i : Int) + 1) default) := by
  have c1 : Hax.ge (Bytes_len ivb) 8 = true :=
    hax_ge_of _ _ (by simp only [Bytes_len, Hax.array_len, «Bytes.0»]; omega)
  have hb : Hax.band (Hax.le ((ℓ + 22 : ℕ) : Int) 65541) (Hax.gt ((ℓ + 22 : ℕ) : Int) 21) =
      true := by
    rw [hax_le_of _ _ (by omega), hax_gt_of _ _ (by omega)]; rfl
  have hs : Hax.sub ((ℓ + 22 : ℕ) : Int) 5 = ((ℓ + 17 : ℕ) : Int) := by
    simp only [Hax.sub]; omega
  have c5 : Hax.lt (i : Int) 18446744073709551615 = true := hax_lt_of _ _ (by exact_mod_cast hi)
  unfold decrypt_data decrypt_record_payload
  dsimp -iota -proj -beta -eta only
  rw [show «DuplexCipherState1.3» (duplexOf (key, ivb) i) = (key, ivb) from rfl,
    show «DuplexCipherState1.4» (duplexOf (key, ivb) i) = (i : Int) from rfl,
    show «.iv» (key, ivb) = ivb from rfl, show «.key» (key, ivb) = key from rfl,
    check_of c1, len_hdr_append ℓ c hc, ite_eq_left hb, hs, hdr_bytes _ (by omega), slice_hdr,
    check_eq_recHdr, slice_ct ℓ c hc, check_of c5]
  cases aead_decrypt key (derive_iv_ctr ivb i) c (recHdr (ℓ + 17)) with
  | error _ => rfl
  | ok b =>
    rw [show (Except.ok b : Except Int Bytes_T).toOption = some b from rfl, Option.bind_some]
    simp only [recPayload]
    generalize padlen b (Bytes_len b) = P
    cases check (Hax.lt P (Bytes_len b)) with
    | error _ => rfl
    | ok _ =>
      dsimp only
      cases ContentType_try_from_u8
          (Declassify_u8_declassify (Hax.index b (Hax.sub (Hax.sub (Bytes_len b) P) 1))) with
      | error _ => rfl
      | ok ct =>
        dsimp only
        cases check (Hax.beq ct ContentType.ApplicationData) with
        | error _ => rfl
        | ok _ => rfl

omit [BertieDeps] in
/-- Bertie's check of an inner plaintext that ends in the content type `23`, under the padding
scan of `PadlenSpec`, returns the bytes before it. -/
theorem recPayload_append (hpad : PadlenSpec) (p : Bytes_T) :
    recPayload (p ++ #[23]) = .ok p := by
  have hbl : Bytes_len (p ++ #[23]) = ((p.size + 1 : ℕ) : Int) := by
    simp [Bytes_len, Hax.array_len, «Bytes.0»]
  have hp0 : padlen (p ++ #[23]) ((p.size + 1 : ℕ) : Int) = 0 := by
    have h := hpad p
    rwa [show (((p ++ #[(23 : Int)]).size : ℕ) : Int) = ((p.size + 1 : ℕ) : Int) by simp] at h
  have c2 : Hax.lt (0 : Int) ((p.size + 1 : ℕ) : Int) = true := hax_lt_of _ _ (by omega)
  have hpl : Hax.sub (Hax.sub ((p.size + 1 : ℕ) : Int) 0) 1 = (p.size : Int) := by
    simp only [Hax.sub]; omega
  have hix : Hax.index (p ++ #[23]) (p.size : Int) = 23 := by
    simp [Hax.index]
  have hsl : Bytes_slice_range (p ++ #[23]) (Hax.Range 0 (p.size : Int)) = p := by
    have h0 : Hax.index (Hax.Range 0 (p.size : Int)) 0 = 0 := by
      simp [Hax.Range, Hax.range, Hax.index]
    have h1 : Hax.array_len (Hax.Range 0 (p.size : Int)) = (p.size : Int) := by
      simp [Hax.Range, Hax.range, Hax.array_len]
    simp only [Bytes_slice_range, h0, h1, Hax.slice_range, Hax.into, «Bytes.0», Hax.add]
    simp
  simp only [recPayload]
  rw [hbl, hp0, check_of c2, hpl]
  simp only [Declassify_u8_declassify, hix, hsl]
  rfl

/-- **The opening field from the inner plaintext.** When AES-128-GCM decryption gives the inner
plaintext of the plaintext of `D` or a rejection, then under the padding scan of `PadlenSpec`
decryption, Bertie's check and the decoder of plaintexts give the plaintext of `D`. -/
theorem open_of_inner [SampleableType Pt] (hpad : PadlenSpec)
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {er : BertieRecEnc Pt Ct N Hd Kt}
    (h : ∀ k n c, (aead_decrypt (er.kt k, .Aes128Gcm) (er.n n) (er.ct c) (er.hd hd)).toOption =
      (D.decrypt k c (n, hd)).map fun p => er.inner p ++ #[23]) (k : Kt) (n : N) (c : Ct) :
    ((aead_decrypt (er.kt k, .Aes128Gcm) (er.n n) (er.ct c) (er.hd hd)).toOption.bind
      fun b => (recPayload b).toOption).bind er.decPt = D.decrypt k c (n, hd) := by
  rw [h]
  cases D.decrypt k c (n, hd) with
  | none => rfl
  | some p =>
    change ((recPayload (er.inner p ++ #[23])).toOption).bind er.decPt = some p
    rw [recPayload_append hpad]
    exact er.decPt_inner p

/-! ## The simulation -/

variable [SampleableType Pt] {S W Tr Hs VK SK Sig Sec Rng C : Type}

/-- **Bertie's record layer simulates the model scheme** `recModel D nce hd L` along `recRel`,
at a header that is the record header of the fixed plaintext length, a bound `L ≤ 2^64 - 1`
and the nonces of `NonceEnc`. -/
theorem bertieRec_sim {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {er : BertieRecEnc Pt Ct N Hd Kt}
    (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N) (L : ℕ)
    (hhd : er.hd hd = recHdr (er.plen + 17)) (hn : NonceEnc er nce L)
    (hL : L < 2 ^ 64) :
    (bertieRec er hd L).Sim (recModel D nce hd L) (recRel er) (encKiv er) where
  init k := rfl
  sealRec x' x pt hx := by
    subst hx
    obtain ⟨⟨k, iv⟩, j⟩ := x
    dsimp only [bertieRec, recModel, encKiv]
    by_cases hj : j < L
    · have hj' : j < 18446744073709551615 := by omega
      rw [ite_eq_left (by exact_mod_cast hj), ite_eq_left hj,
        encrypt_data_ok _ _ _ _ (er.n_size iv) (by rw [er.inner_size]; exact er.plen_le) hj',
        hn iv j hj, er.inner_size, ← hhd, hR.seal, hhd]
      simp only [Except.map, extract_hdr, er.decCt_ct, Option.map_some]
      exact Option.Rel.some ⟨rfl, by simp [recRel, encKiv, DuplexCipherState1]⟩
    · rw [ite_eq_right (by exact_mod_cast hj), ite_eq_right hj]
      exact Option.Rel.none
  openRec x' x c hx := by
    subst hx
    obtain ⟨⟨k, iv⟩, j⟩ := x
    dsimp only [bertieRec, recModel, encKiv]
    by_cases hj : j < L
    · have hj' : j < 18446744073709551615 := by omega
      rw [ite_eq_left (by exact_mod_cast hj), ite_eq_left hj, hhd]
      have ho := hR.open_ k (nce iv j) c
      rw [← hn iv j hj, hhd] at ho
      have hdd := decrypt_data_eq (er.kt k, .Aes128Gcm) (er.n iv) (er.ct c) er.plen j
        (er.n_size iv) (er.ct_size c) er.plen_le hj'
      rw [← ho]
      generalize (aead_decrypt (er.kt k, .Aes128Gcm) (derive_iv_ctr (er.n iv) j) (er.ct c)
        (recHdr (er.plen + 17))).toOption.bind (fun b => (recPayload b).toOption) = X at hdd
      cases hdec : decrypt_data (recHdr (er.plen + 17) ++ er.ct c)
          (duplexOf ((er.kt k, .Aes128Gcm), er.n iv) j) with
      | error _ =>
        rw [hdec] at hdd
        cases X with
        | none => exact Option.Rel.none
        | some q => simp [Except.toOption] at hdd
      | ok r =>
        rw [hdec] at hdd
        cases X with
        | none => simp [Except.toOption] at hdd
        | some q =>
          simp only [Except.toOption, Option.map_some, Option.some.injEq] at hdd
          subst hdd
          simp only [Option.bind_some]
          cases er.decPt q with
          | none => exact Option.Rel.none
          | some p => exact Option.Rel.some ⟨rfl, by simp [recRel, encKiv, DuplexCipherState1]⟩
    · rw [ite_eq_right (by exact_mod_cast hj), ite_eq_right hj]
      exact Option.Rel.none

/-! ## The record keys -/

omit [BertieDeps] in
/-- The key label: `"tls13 key"` is `LABEL_TLS13 ++ LABEL_KEY`. -/
theorem strBytes_key : strBytes ("tls13 " ++ "key") = LABEL_TLS13 ++ bytes LABEL_KEY := by
  simp only [strBytes, LABEL_TLS13, LABEL_KEY, bytes, Hax.into, String.reduceAppend,
    String.toUTF8_eq_toByteArray, List.append_toArray, List.cons_append, List.nil_append]
  decide +kernel

omit [BertieDeps] in
/-- The IV label: `"tls13 iv"` is `LABEL_TLS13 ++ LABEL_IV`. -/
theorem strBytes_iv : strBytes ("tls13 " ++ "iv") = LABEL_TLS13 ++ bytes LABEL_IV := by
  simp only [strBytes, LABEL_TLS13, LABEL_IV, bytes, Hax.into, String.reduceAppend,
    String.toUTF8_eq_toByteArray, List.append_toArray, List.cons_append, List.nil_append]
  decide +kernel

/-- **HKDF-Expand-Label at SHA-256 and a length below `256`.** Bertie's `hkdf_expand_label`
with the label bytes `lbl` of the string `s` and a context shorter than 256 bytes is
`hkdf_expand` at the `HkdfLabel` of RFC 8446 §7.1. -/
theorem hkdf_expand_label_short (k lbl ctx : Bytes_T) (s : String) (len : ℕ) (hlen : len < 256)
    (hs : strBytes ("tls13 " ++ s) = LABEL_TLS13 ++ lbl)
    (hls : (LABEL_TLS13 ++ lbl).size < 256) (hctx : ctx.size < 256) :
    hkdf_expand_label .SHA256 k lbl ctx (len : Int) =
      hkdf_expand .SHA256 k (hkdfLabel len s ctx) (len : Int) := by
  have hge : Hax.ge (len : Int) 65536 = false := by
    simp only [Hax.ge, decide_eq_false_iff_not, not_le]; omega
  have hc : Hax.castVal_w 16 (len : Int) = len := Hax.castVal_w_of_lt (by omega) (by omega)
  have hb : u16_as_be_bytes (U16 (Hax.castVal_w 16 (len : Int))) = #[0, (len : Int)] := by
    rw [hc]
    simp [u16_as_be_bytes, U16, U8, Hax.to_be_bytes_w, Hax.mod2w, Hax.index]
    omega
  have hl : Bytes_concat (Bytes_from_slice LABEL_TLS13) lbl = LABEL_TLS13 ++ lbl := by
    simp only [Bytes_concat, concat_inner, Bytes_extend_from_slice, Bytes_from_slice, Hax.into,
      Hax.extend_from_slice, Hax.deref, «Bytes.0»]
  simp only [hkdf_expand_label, hge, Bool.false_eq_true, ↓reduceIte, hb, hl, Bytes_as_raw,
    Hax.deref, «Bytes.0», encode_length_u8_ok _ hls, encode_length_u8_ok _ hctx]
  simp only [Bytes_prefix, Bytes_concat, concat_inner, Bytes_extend_from_slice,
    Hax.extend_from_slice, Hax.with_capacity, Hax.deref, «Bytes.0», «Bytes.mk», hkdfLabel, ← hs]
  simp [Nat.div_eq_of_lt hlen, Nat.mod_eq_of_lt hlen]

/-- **The record key and IV of a stored secret.** `derive_aead_key_iv` at SHA-256 and
AES-128-GCM, at a store that holds the encoded secret `s` under the handle of `n`, derives the
encoded write key and IV `tk s`. -/
theorem derive_aead_key_iv_enc {Sc : Type} [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C]
    {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig}
    {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd}
    {tk : Sec → Kt × N} {er : BertieRecEnc Pt Ct N Hd Kt}
    (hT : BertieHom G f Sg ks e) (hR : BertieRecordHom D hd tk e er) (m : TLSkeyscheduler_T)
    (n : TLSnames) (s : Sec) (hm : BertieDeps.get m (hdl n) = some (e.sec s)) :
    derive_aead_key_iv .SHA256 .Aes128Gcm (hdl n) m = .ok (encKiv er (tk s)) := by
  have hk := hkdf_expand_label_short (e.sec s) (bytes LABEL_KEY) Bytes_new "key" 16 (by omega)
    strBytes_key (by decide +kernel) (by decide)
  have hi := hkdf_expand_label_short (e.sec s) (bytes LABEL_IV) Bytes_new "iv" 12 (by omega)
    strBytes_iv (by decide +kernel) (by decide)
  simp only [hdl] at hm
  simp only [derive_aead_key_iv, tagkey_from_handle, get_by_handle, KeySchedule_get, «.name»,
    «Handle.alg», «.level», «.keys», hT.cloned, hm, Option.elim, TagKey, «.val»,
    AeadAlgorithm_key_len, AeadAlgorithm_iv_len]
  rw [show ((16 : ℕ) : Int) = 16 from rfl] at hk
  rw [show ((12 : ℕ) : Int) = 12 from rfl] at hi
  rw [hk, show hkdfLabel 16 "key" Bytes_new = hkdfLabel 16 "key" #[] from rfl, hR.key s, hi,
    show hkdfLabel 12 "iv" Bytes_new = hkdfLabel 12 "iv" #[] from rfl, hR.iv s]
  rfl

/-- The write key and IV that Bertie derives from the secret `s` at a store that holds it. -/
noncomputable def bertieKiv (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (s : Sec) :
    (Bytes_T × AeadAlgorithm) × Bytes_T :=
  match derive_aead_key_iv .SHA256 .Aes128Gcm (hdl .CAT)
      (HashMap_insert #[] (hdl .CAT) (e.sec s)).2 with
  | .ok kiv => kiv
  | .error _ => default

/-- **The view of Bertie's record layer** of the schedule `Sch` at the session key `k`: the
write keys and IVs of both directions are those Bertie derives from the client and the server
application traffic secrets. -/
noncomputable def bertieRecordView {V : Type} (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (er : BertieRecEnc Pt Ct N Hd Kt) (hd : Hd) (L : ℕ)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (k : TKey Sec) : SPComp V :=
  (bertieRec er hd L).view (bertieKiv e) Sch k

/-- **The view of Bertie's record layer is the real view** of core `RecordView` at the AEAD
scheme `D`, the record keys `tk`, the nonce function `nce`, the header `hd` and the bound `L`. -/
theorem bertie_record_view {Sc : Type} [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C]
    {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig}
    {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd}
    {tk : Sec → Kt × N} {er : BertieRecEnc Pt Ct N Hd Kt}
    (hT : BertieHom G f Sg ks e) (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N) (L : ℕ)
    (hhd : er.hd hd = recHdr (er.plen + 17)) (hn : NonceEnc er nce L)
    (hL : L < 2 ^ 64) {V : Type} (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (k : TKey Sec) :
    bertieRecordView e er hd L Sch k = recRealView D tk nce hd L Sch k := by
  refine recView_sim D nce hd L (bertieRec_sim hR nce L hhd hn hL) ?_ Sch k
  intro s
  simp only [bertieKiv, derive_aead_key_iv_enc hT hR _ .CAT s (hT.get_insert_self _ _ _)]

end CatCrypt.Crypto.TLS.Bertie
