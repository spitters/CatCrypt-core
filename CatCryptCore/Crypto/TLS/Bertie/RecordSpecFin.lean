/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.SurfaceDepsFin
public import CatCryptCore.Crypto.TLS.Bertie.SurfaceDeps
public import CatCryptCore.Crypto.TLS.Bertie.RecordCorrespondence
public import CatCryptCore.Crypto.Libcrux.AesGcmSpecBytes

/-!
# The Bertie record layer at the specification dependencies, at finite types

AES-128-GCM of libcrux-specs on records of `plen` plaintext bytes, with 16-byte write keys,
12-byte IVs and ciphertexts of `plen + 17` bytes as finite types, and the hom record
`BertieRecordHom` of the record layer at these types.

## Main definitions

* `BN n`: the finite type of `n`-byte arrays with entries in `[0, 256)`.
* `aesGcmRecFin`, `recEncFin`, `tkFin`, `nceFin`: the AEAD scheme, the record encodings, the
  write key and IV of a secret, and the nonce function.

## Main results

* `expandLabel_bytesN`, `derive_iv_ctr_bytes`, `padlen_trailing`: byte ranges of
  HKDF-Expand-Label and of the nonce function; the padding scan counts trailing zeros.
* `bertieRecordHomFin`: the hom record of the record layer at the finite types.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.RecordSpecFin

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.TLS.Bertie CatCrypt.Crypto.TLS.Bertie.SurfaceDeps
open CatCrypt.Crypto.TLS.Bertie.SurfaceDepsFin
open CatCrypt.Hax.ReprBridge (vecToArrayInt arrayIntToVec)
open CatCrypt.Hax.ByteRange
open Spec

/-- A byte array of `n` bytes: size `n` and every entry in `[0, 256)`. -/
def IsBytesN (n : ℕ) (a : Array Int) : Prop := a.size = n ∧ AllBytes a

/-- Byte arrays of `n` bytes. -/
abbrev BN (n : ℕ) : Type := {a : Array Int // IsBytesN n a}

/-- The byte vector of an `n`-byte array. -/
def BN.toVec {n : ℕ} (a : BN n) : Vector UInt8 n := arrayIntToVec a.1 n a.2.1

/-- An `n`-byte array is determined by its byte vector. -/
theorem BN.toVec_injective {n : ℕ} : Function.Injective (BN.toVec (n := n)) := by
  intro a b h
  apply Subtype.ext
  apply Array.ext (a.2.1.trans b.2.1.symm)
  intro i hi₁ hi₂
  have h1 := congrArg (fun v : Vector UInt8 n => v[i]'(a.2.1 ▸ hi₁)) h
  have ha := a.2.2 _ (Array.getElem_mem hi₁)
  have hb := b.2.2 _ (Array.getElem_mem hi₂)
  simp only [BN.toVec, arrayIntToVec, Vector.getElem_mk, Array.getElem_map] at h1
  have h2 := congrArg UInt8.toNat h1
  simp only [Nat.toUInt8_eq] at h2
  grind

noncomputable instance (n : ℕ) : Fintype (BN n) :=
  Fintype.ofInjective BN.toVec BN.toVec_injective

/-- The `n` zero bytes. -/
def BN.zero (n : ℕ) : BN n := ⟨Array.replicate n 0, by simp [IsBytesN, AllBytes]⟩

instance (n : ℕ) : Inhabited (BN n) := ⟨BN.zero n⟩

instance (n : ℕ) : DecidableEq (BN n) := fun a b =>
  decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

noncomputable instance (n : ℕ) : SampleableType (BN n) where

/-- The IV of at least eight bytes of a 12-byte IV. -/
def iv8 (iv : BN 12) : IV8 := ⟨iv.1, by have := iv.2.1; omega⟩

variable (plen : ℕ) (hplen : plen ≤ 16384)

/-- The ciphertext and tag of AES-128-GCM of libcrux-specs on a record at byte inputs are
`plen + 17` bytes in `[0, 256)`. -/
theorem aesGcmRec_encrypt_bytes (k : BN 16) (pt : Vector UInt8 plen) (iv : BN 12) :
    IsBytesN (plen + 17) ((aesGcmRec plen).encrypt k.1 pt (iv8 iv, ())).1 :=
  ⟨((aesGcmRec plen).encrypt k.1 pt (iv8 iv, ())).2,
    (Libcrux_specs.aes128_gcm_encrypt_append_bytes _ _ _ _).2⟩

/-- HKDF-Expand-Label of libcrux-specs at a length of at most 32 returns bytes in
`[0, 256)`. -/
theorem expandLabel_bytesN (s : Array Int) (l : String) (h : Array Int) (len : ℕ)
    (h0 : 0 < len) (h32 : len ≤ 32) : IsBytesN len (hkdfExpandLabel s l h len) := by
  refine ⟨hkdf_expand_size _ _ _ h0 h32, ?_⟩
  have hn : Hax.div (Hax.sub (Hax.add (len : Int) Libcrux_specs.HASH_LEN) 1)
      Libcrux_specs.HASH_LEN = 1 := by
    simp only [Hax.div, Hax.sub, Hax.add, Libcrux_specs.HASH_LEN]
    omega
  unfold hkdfExpandLabel Libcrux_specs.hkdf_expand
  simp only [hn, Hax.range_incl_end]
  change AllBytes _
  refine allBytes_truncate (n := (len : Int)) ?_
  refine Hax.foldRange_induct (P := fun _ (s : Array Int × Array Int) => AllBytes s.1) (by omega)
    (fun x hx => by simp [Hax.with_capacity] at hx) ?_
  intro i s _ _ hs
  exact foldPush_bytes (hmac_bytes _ _).2 _ hs _ (by norm_num [Libcrux_specs.HASH_LEN])

/-- A byte-sized array after `array_update` at a byte keeps its size and entries. -/
theorem update_step {a : Array Int} (h : a.size = 12 ∧ AllBytes a) (i v : Int)
    (hv : 0 ≤ v ∧ v < 256) :
    (Hax.array_update a i v).size = 12 ∧ AllBytes (Hax.array_update a i v) := by
  refine ⟨?_, allBytes_update h.2 i v hv⟩
  unfold Hax.array_update
  dsimp only
  split <;> simp [h.1]

/-- The bitwise exclusive or of two bytes is a byte. -/
theorem bitxor_w_byte (a b : Int) : 0 ≤ Hax.bitxor_w 8 a b ∧ Hax.bitxor_w 8 a b < 256 := by
  have h : (a.toNat % 2 ^ 8) ^^^ (b.toNat % 2 ^ 8) < 2 ^ 8 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  simp only [Hax.bitxor_w]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast h⟩

/-- `derive_iv_ctr` at a 12-byte IV and a sequence number returns 12 bytes in
`[0, 256)`. -/
theorem derive_iv_ctr_bytes (iv : BN 12) (i : ℕ) : IsBytesN 12 (derive_iv_ctr iv.1 i) := by
  have hsz := iv.2.1
  have hb := iv.2.2
  unfold derive_iv_ctr
  simp only [Bytes_len, «Bytes.0», Hax.array_len, hsz]
  have hz : (Bytes_zeroes ((12 : ℕ) : Int)).size = 12 ∧
      AllBytes (Bytes_zeroes ((12 : ℕ) : Int)) := by
    simp [Bytes_zeroes, «Bytes.mk», Hax.from_elem, U8, AllBytes]
  have h1 := Hax.foldRange_induct (P := fun _ (a : Array Int) => a.size = 12 ∧ AllBytes a)
    (lo := 0) (hi := Hax.sub (((12 : ℕ) : Int)) 8)
    (f := fun i iv_ctr => Hax.array_update iv_ctr i (Hax.index iv.1 i)) (by simp [Hax.sub])
    hz (fun j a _ _ h => update_step h _ _ (index_allBytes hb _))
  refine Hax.foldRange_induct (P := fun _ (a : Array Int) => a.size = 12 ∧ AllBytes a) (by omega)
    h1 (fun j a _ _ h => update_step h _ _ (bitxor_w_byte _ _))

/-- The padding scan of the first `k` entries counts the trailing zeros of that prefix. -/
theorem padlen_take (b : Bytes_T) (k : ℕ) (hk : k ≤ b.size) :
    padlen b (k : Int) = (((b.toList.take k).reverse.takeWhile (· == 0)).length : Int) := by
  induction k with
  | zero => rw [padlen]; simp [Hax.band, Hax.gt]
  | succ k ih =>
    have hk' : k < b.size := hk
    rw [padlen]
    have hidx : Hax.index b (Hax.sub ((k + 1 : ℕ) : Int) 1) = b[k] := by
      simp [Hax.index, Hax.sub, hk']
    have htake : b.toList.take (k + 1) = b.toList.take k ++ [b[k]] := by
      rw [List.take_add_one]; simp [hk']
    have ih' := ih hk'.le
    simp only [Hax.band, Hax.gt, Hax.beq, Declassify_u8_declassify, hidx, htake,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.takeWhile_cons]
    by_cases h0 : b[k] = 0
    · simp [Hax.add, Hax.sub, h0, ih']
      grind
    · simp [h0]

/-- Bertie's padding scan counts the trailing zeros. -/
theorem padlen_trailing : PadlenTrailing := by
  intro b
  have := padlen_take b b.size le_rfl
  have h : List.take b.size b.toList = b.toList := List.take_of_length_le (by simp)
  rw [this, trailingZeros, h]

/-- **AES-128-GCM of libcrux-specs on `plen`-byte records at finite types**: `aesGcmRec` at
16-byte keys, 12-byte IVs and ciphertexts of `plen + 17` bytes. -/
def aesGcmRecFin : AEADDef (Vector UInt8 plen) (BN (plen + 17)) (BN 12 × Unit) (BN 16) where
  encrypt k pt ad :=
    ⟨((aesGcmRec plen).encrypt k.1 pt (iv8 ad.1, ())).1, aesGcmRec_encrypt_bytes plen k pt ad.1⟩
  decrypt k c ad := (aesGcmRec plen).decrypt k.1 ⟨c.1, c.2.1⟩ (iv8 ad.1, ())

open Classical in
/-- **The record encodings at finite types**: `recEncSpec` at 16-byte keys, 12-byte IVs and
ciphertexts of `plen + 17` bytes. -/
noncomputable def recEncFin :
    BertieRecEnc (Vector UInt8 plen) (BN (plen + 17)) (BN 12) Unit (BN 16) where
  kt k := k.1
  n iv := iv.1
  inner := vecToArrayInt
  ct c := c.1
  hd _ := recHdr (plen + 17)
  decPt := decVec plen
  decCt b := if h : IsBytesN (plen + 17) b then some ⟨b, h⟩ else none
  plen := plen
  inner_size p := by simp [vecToArrayInt]
  ct_size c := c.2.1
  plen_le := hplen
  n_size iv := by have := iv.2.1; omega
  decPt_inner := decVec_vecToArrayInt
  decCt_ct c := by simp [c.2]

/-- The write key and IV of a 32-byte secret: HKDF-Expand-Label at `"key"` and `"iv"`. -/
def tkFin (s : B32) : BN 16 × BN 12 :=
  (⟨hkdfExpandLabel s.1 "key" #[] 16, expandLabel_bytesN _ _ _ 16 (by norm_num) (by norm_num)⟩,
    ⟨hkdfExpandLabel s.1 "iv" #[] 12, expandLabel_bytesN _ _ _ 12 (by norm_num) (by norm_num)⟩)

/-- The nonce of a 12-byte IV at a sequence number: Bertie's `derive_iv_ctr`. -/
noncomputable def nceFin (iv : BN 12) (i : ℕ) : BN 12 :=
  ⟨derive_iv_ctr iv.1 i, derive_iv_ctr_bytes iv i⟩

/-- `derive_iv_ctr` computes `nceFin` at the encodings. -/
theorem nonceEncFin (L : ℕ) : NonceEnc (recEncFin plen hplen) nceFin L := fun _ _ _ => rfl

/-- The entries at positions `4 ≤ j < 12` of `derive_iv_ctr` at a 12-byte IV: the IV entry
exclusive-or the entry `j - 4` of the big-endian bytes of the counter. -/
theorem derive_iv_ctr_getElem? (iv : BN 12) (i : ℕ) (j : ℕ) (hj : 4 ≤ j) (hj' : j < 12) :
    (derive_iv_ctr iv.1 i)[j]? = some (Hax.bitxor_w 8 (Hax.index iv.1 j)
      (Hax.index (Hax.to_be_bytes_w 64 i) (j - 4 : ℕ))) := by
  have hsz := iv.2.1
  unfold derive_iv_ctr
  simp only [Bytes_len, «Bytes.0», Hax.array_len, hsz]
  have h1 := Hax.foldRange_induct
    (P := fun (k : Int) (a : Array Int) => a.size = 12 ∧ ∀ m : ℕ, m < 12 →
      a[m]? = if (m : Int) < k then some (Hax.index iv.1 m) else some 0)
    (lo := 0) (hi := Hax.sub (((12 : ℕ) : Int)) 8)
    (init := Bytes_zeroes ((12 : ℕ) : Int))
    (f := fun i iv_ctr => Hax.array_update iv_ctr i (Hax.index iv.1 i)) (by simp [Hax.sub])
    (by
      refine ⟨by simp [Bytes_zeroes, «Bytes.mk», Hax.from_elem, U8], fun m hm => ?_⟩
      grind [Bytes_zeroes, «Bytes.mk», Hax.from_elem, U8])
    (fun k a _ _ h => by grind [Hax.array_update, Array.size_set])
  have h2 := Hax.foldRange_induct
    (P := fun (k : Int) (a : Array Int) => a.size = 12 ∧ ∀ m : ℕ, m < 12 →
      a[m]? = if 4 ≤ m ∧ (m : Int) < 4 + k then
        some (Hax.bitxor_w 8 (Hax.index iv.1 m) (Hax.index (Hax.to_be_bytes_w 64 i) (m - 4 : ℕ)))
        else if m < 4 then some (Hax.index iv.1 m) else some 0)
    (lo := 0) (hi := 8)
    (f := fun k iv_ctr => Hax.array_update iv_ctr (Hax.add k (Hax.sub ((12 : ℕ) : Int) 8))
      (Hax.bitxor_w 8 (Hax.index iv.1 (Hax.add k (Hax.sub ((12 : ℕ) : Int) 8)))
        (Hax.index (bytes (Hax.to_be_bytes_w 64 i)) k)))
    (init := Hax.foldRange 0 (Hax.sub (((12 : ℕ) : Int)) 8) (Bytes_zeroes ((12 : ℕ) : Int))
      fun i iv_ctr => Hax.array_update iv_ctr i (Hax.index iv.1 i))
    (by norm_num)
    (by
      refine ⟨h1.1, fun m hm => ?_⟩
      rw [h1.2 m hm]
      simp only [Hax.sub]
      grind)
    (fun k a hk0 hk8 h => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
      simp only [Hax.add, Hax.sub, bytes, Hax.into] at *
      refine ⟨by grind [Hax.array_update, Array.size_set], fun m hm => ?_⟩
      have := h.2 m hm
      grind [Hax.array_update, Array.size_set])
  have h3 := (h2.2 j hj').symm
  simp only [bytes, Hax.into, Nat.cast_ofNat] at h3 ⊢
  grind

/-- Exclusive or with a fixed byte on the left is injective on bytes. -/
theorem bitxor_w_left_cancel (a b c : Int) (hb : 0 ≤ b ∧ b < 256) (hc : 0 ≤ c ∧ c < 256)
    (h : Hax.bitxor_w 8 a b = Hax.bitxor_w 8 a c) : b = c := by
  simp only [Hax.bitxor_w] at h
  have h' := congrArg (fun x => (a.toNat % 2 ^ 8) ^^^ x) (Int.ofNat.inj h)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h'
  omega

/-- The entry `k < 8` of the 64-bit big-endian bytes of `i` is the `k`-th digit of `i mod 2^64`
in base 256. -/
theorem index_to_be_bytes64 (i k : ℕ) (hk : k < 8) :
    Hax.index (Hax.to_be_bytes_w 64 i) k = (((i % 2 ^ 64 : ℕ) : Int) / 256 ^ (7 - k)) % 256 := by
  unfold Hax.index Hax.to_be_bytes_w
  simp [Hax.mod2w, hk]

/-- The nonce function is injective in the sequence numbers below `2^64`. -/
theorem nceFin_injOn (iv : BN 12) (L : ℕ) (hL : L ≤ 2 ^ 64) :
    Set.InjOn (nceFin iv) (Set.Iio L) := by
  intro i₁ h₁ i₂ h₂ h
  have hi₁ : i₁ < 2 ^ 64 := lt_of_lt_of_le h₁ hL
  have hi₂ : i₂ < 2 ^ 64 := lt_of_lt_of_le h₂ hL
  have hd : derive_iv_ctr iv.1 i₁ = derive_iv_ctr iv.1 i₂ := congrArg Subtype.val h
  have hk : ∀ k : ℕ, k < 8 → Hax.index (Hax.to_be_bytes_w 64 i₁) k =
      Hax.index (Hax.to_be_bytes_w 64 i₂) k := by
    intro k hk
    have h4 := congrArg (fun a => a[k + 4]?) hd
    simp only [derive_iv_ctr_getElem? iv _ (k + 4) (by omega) (by omega), Option.some.injEq,
      Nat.add_sub_cancel] at h4
    exact bitxor_w_left_cancel _ _ _ (index_to_be_bytes_w_byte _ _ _)
      (index_to_be_bytes_w_byte _ _ _) h4
  have e0 := hk 0 (by omega)
  have e1 := hk 1 (by omega)
  have e2 := hk 2 (by omega)
  have e3 := hk 3 (by omega)
  have e4 := hk 4 (by omega)
  have e5 := hk 5 (by omega)
  have e6 := hk 6 (by omega)
  have e7 := hk 7 (by omega)
  simp only [index_to_be_bytes64 _ _ (by omega : 0 < 8), index_to_be_bytes64 _ _ (by omega : 1 < 8),
    index_to_be_bytes64 _ _ (by omega : 2 < 8), index_to_be_bytes64 _ _ (by omega : 3 < 8),
    index_to_be_bytes64 _ _ (by omega : 4 < 8), index_to_be_bytes64 _ _ (by omega : 5 < 8),
    index_to_be_bytes64 _ _ (by omega : 6 < 8), index_to_be_bytes64 _ _ (by omega : 7 < 8)]
    at e0 e1 e2 e3 e4 e5 e6 e7
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7
  omega

/-- **The hom record of the record layer at the finite types.** -/
theorem bertieRecordHomFin {Tr : Type} (encTr : Tr → Array Int) (hpad : PadlenTrailing) :
    BertieRecordHom (aesGcmRecFin plen) () tkFin (bertieEncFin encTr) (recEncFin plen hplen) where
  «seal» k n pt := (bertieRecordHomOf plen hplen encTr hpad).seal k.1 (iv8 n) pt
  open_ k n c := (bertieRecordHomOf plen hplen encTr hpad).open_ k.1 (iv8 n) ⟨c.1, c.2.1⟩
  key s := bertieSpec_key s.1
  iv s := bertieSpec_iv s.1

end CatCrypt.Crypto.TLS.Bertie.RecordSpecFin
