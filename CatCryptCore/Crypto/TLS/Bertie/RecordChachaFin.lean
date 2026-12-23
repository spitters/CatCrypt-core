/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.RecordSpecFin
public import CatCryptCore.Crypto.TLS.Bertie.EndToEndChain

/-!
# The TLS record-layer bound at ChaCha20-Poly1305

The record-layer bound `bertie_record_multi` is generic in the AEAD record. This module states it
at ChaCha20-Poly1305 of libcrux-specs on records of `plen` plaintext bytes, the AEAD of Bertie's
deployed suite `SHA256_Chacha20Poly1305_EcdsaSecp256r1Sha256_X25519`: 32-byte keys and 12-byte
IVs derived by HKDF-Expand-Label from 32-byte secrets, the nonces of Bertie's `derive_iv_ctr`,
and ciphertexts of `plen + 17` bytes (the inner plaintext with its content type, and a 16-byte
tag).

The statement is at the level of the record model. The correspondence with Bertie's
`aead_encrypt` and `aead_decrypt` (`BertieRecordHom`) is stated at AES-128-GCM and a 16-byte key,
so the end-to-end chain `tls_bertie_e2e_chain` is not instantiated here.

## Main results

* `chacha20_encrypt_bytes`, `poly1305_bytesN`, `chacha20_poly1305_encrypt_append_bytes`: the
  ciphertext of libcrux-specs ChaCha20-Poly1305 has the length of the plaintext, the tag has 16
  entries, and every entry is a byte.
* `chachaRecFin`: ChaCha20-Poly1305 on `plen`-byte records at finite types.
* `tkFinC`: the 32-byte write key and the 12-byte IV of a secret.
* `recBound_chacha`: the PRG and AEAD advantages that make up the record term at
  ChaCha20-Poly1305.
* `bertie_record_multi_chacha`: the record-layer bound for `q` connections at
  ChaCha20-Poly1305.
-/

set_option autoImplicit false

@[expose] public section

open CatCrypt.Hax.ReprBridge (vecToArrayInt arrayIntToVec)
open CatCrypt.Hax.ByteRange

namespace Libcrux_specs

/-- A fold that pushes one byte per trip from `0` to `m` adds `m` entries and keeps a byte
array. -/
theorem foldPush_bytesN (g : Int → Int) (hg : ∀ j, 0 ≤ g j ∧ g j < 256) (m : Int)
    (hm : 0 ≤ m) (a : Array Int) (ha : AllBytes a) :
    (Hax.foldRange 0 m a fun j o => Hax.push o (g j)).size = a.size + m.toNat ∧
      AllBytes (Hax.foldRange 0 m a fun j o => Hax.push o (g j)) := by
  refine Hax.foldRange_induct
    (P := fun i (o : Array Int) => o.size = a.size + i.toNat ∧ AllBytes o) hm ⟨by simp, ha⟩ ?_
  intro i o hi _ ho
  have ho' : o.size = a.size + i.toNat ∧ AllBytes o := ho
  show (Hax.push o (g i)).size = a.size + (i + 1).toNat ∧ AllBytes (Hax.push o (g i))
  refine ⟨?_, allBytes_push ho'.2 (hg i)⟩
  have h := ho'.1
  simp only [Hax.push, Array.size_push]
  omega

/-- The full 64-byte blocks of the ChaCha20 keystream encryption of `msg` under the block
function `blk`. -/
def ccKsOuter (msg : Array Int) (blk : Int → Array Int) : Array Int :=
  Hax.foldRange (0 : Int) (Hax.div (Hax.array_len msg) (64 : Int)) (#[] : Array Int) fun i o =>
    Hax.foldRange (0 : Int) (64 : Int) o fun j o =>
      Hax.push o (Hax.bitxor_w 8 (Hax.index msg (Hax.add (Hax.mul i (64 : Int)) j))
        (Hax.index (blk i) j))

/-- The ChaCha20 keystream encryption of `msg` under the block function `blk`: the full blocks,
then the remainder. -/
def ccKsAll (msg : Array Int) (blk : Int → Array Int) : Array Int :=
  if Hax.gt (Hax.rem (Hax.array_len msg) (64 : Int)) (0 : Int) then
    Hax.foldRange (0 : Int) (Hax.rem (Hax.array_len msg) (64 : Int)) (ccKsOuter msg blk)
      fun j o =>
        Hax.push o (Hax.bitxor_w 8
          (Hax.index msg (Hax.add (Hax.mul (Hax.div (Hax.array_len msg) (64 : Int)) (64 : Int)) j))
          (Hax.index (blk (Hax.div (Hax.array_len msg) (64 : Int))) j))
  else ccKsOuter msg blk

/-- `chacha20_encrypt` is the keystream encryption under the ChaCha20 block function at the
counters `ctr + i`. -/
theorem chacha20_encrypt_eq_ccKsAll (key nonce : Array Int) (ctr : Int) (msg : Array Int) :
    chacha20_encrypt key nonce ctr msg =
      ccKsAll msg
        (fun i => chacha20_block key nonce (Hax.wrapping_add_w 32 ctr (Hax.castVal_w 32 i))) :=
  rfl

/-- The full blocks of the keystream encryption: `64` entries per block, all bytes. -/
theorem ccKsOuter_bytes (msg : Array Int) (blk : Int → Array Int) :
    (ccKsOuter msg blk).size = 64 * (Hax.div (Hax.array_len msg) (64 : Int)).toNat ∧
      AllBytes (ccKsOuter msg blk) := by
  unfold ccKsOuter
  refine Hax.foldRange_induct (P := fun i (o : Array Int) => o.size = 64 * i.toNat ∧ AllBytes o)
    (by unfold Hax.div Hax.array_len; omega) ⟨by simp, by simp [AllBytes]⟩ ?_
  intro i o hi _ ho
  have ho' : o.size = 64 * i.toNat ∧ AllBytes o := ho
  have h := foldPush_bytesN
    (fun j => Hax.bitxor_w 8 (Hax.index msg (Hax.add (Hax.mul i (64 : Int)) j))
      (Hax.index (blk i) j))
    (fun _ => CatCrypt.Crypto.TLS.Bertie.RecordSpecFin.bitxor_w_byte _ _) 64 (by norm_num) o ho'.2
  show (Hax.foldRange 0 64 o fun j o => Hax.push o (Hax.bitxor_w 8
      (Hax.index msg (Hax.add (Hax.mul i (64 : Int)) j)) (Hax.index (blk i) j))).size =
        64 * (i + 1).toNat ∧
      AllBytes (Hax.foldRange 0 64 o fun j o => Hax.push o (Hax.bitxor_w 8
        (Hax.index msg (Hax.add (Hax.mul i (64 : Int)) j)) (Hax.index (blk i) j)))
  refine ⟨?_, h.2⟩
  have h1 := h.1
  have h2 := ho'.1
  omega

/-- The keystream encryption of `msg` has the length of `msg` and its entries are bytes. -/
theorem ccKsAll_bytes (msg : Array Int) (blk : Int → Array Int) :
    (ccKsAll msg blk).size = msg.size ∧ AllBytes (ccKsAll msg blk) := by
  obtain ⟨h1, h2⟩ := ccKsOuter_bytes msg blk
  have e1 : Hax.div (Hax.array_len msg) (64 : Int) = (msg.size : Int) / 64 := rfl
  have e2 : Hax.rem (Hax.array_len msg) (64 : Int) = (msg.size : Int) % 64 := rfl
  unfold ccKsAll
  split
  · have h := foldPush_bytesN
      (fun j => Hax.bitxor_w 8
        (Hax.index msg (Hax.add (Hax.mul (Hax.div (Hax.array_len msg) (64 : Int)) (64 : Int)) j))
        (Hax.index (blk (Hax.div (Hax.array_len msg) (64 : Int))) j))
      (fun _ => CatCrypt.Crypto.TLS.Bertie.RecordSpecFin.bitxor_w_byte _ _)
      (Hax.rem (Hax.array_len msg) (64 : Int)) (by rw [e2]; omega) (ccKsOuter msg blk) h2
    refine ⟨?_, h.2⟩
    have h3 := h.1
    omega
  · rename_i hgt
    have hR : ¬ (0 : Int) < Hax.rem (Hax.array_len msg) (64 : Int) := fun h =>
      hgt (by simpa [Hax.gt] using h)
    refine ⟨?_, h2⟩
    omega

/-- **The keystream encryption of libcrux-specs ChaCha20** returns a byte array of the length of
the message. -/
theorem chacha20_encrypt_bytes (key nonce : Array Int) (ctr : Int) (msg : Array Int) :
    (chacha20_encrypt key nonce ctr msg).size = msg.size ∧
      AllBytes (chacha20_encrypt key nonce ctr msg) := by
  rw [chacha20_encrypt_eq_ccKsAll]
  exact ccKsAll_bytes _ _

/-- A truncation to a byte is a byte. -/
theorem castVal_w8_isByte (x : Int) : 0 ≤ Hax.castVal_w 8 x ∧ Hax.castVal_w 8 x < 256 := by
  simp only [Hax.castVal_w, Hax.mod2w]
  constructor
  · exact Int.natCast_nonneg _
  · have h := Nat.mod_lt x.toNat (y := 2 ^ 8) (by norm_num)
    omega

/-- `array_update` keeps the size. -/
theorem array_update_size_eq (a : Array Int) (i v : Int) :
    (Hax.array_update a i v).size = a.size := by
  unfold Hax.array_update
  dsimp only
  split <;> simp

/-- `num_to_le_bytes` returns 16 bytes. -/
theorem num_to_le_bytes_bytesN (v : Int) :
    (num_to_le_bytes v).size = 16 ∧ AllBytes (num_to_le_bytes v) := by
  dsimp only [num_to_le_bytes]
  refine Hax.foldRange_induct (P := fun _ (o : Array Int) => o.size = 16 ∧ AllBytes o)
    (by norm_num) ⟨by simp [Hax.repeat_], by simp [AllBytes, Hax.repeat_]⟩ ?_
  intro i o _ _ ho
  have ho' : o.size = 16 ∧ AllBytes o := ho
  exact ⟨(array_update_size_eq _ _ _).trans ho'.1,
    allBytes_update ho'.2 _ _ (castVal_w8_isByte _)⟩

/-- **The Poly1305 tag of libcrux-specs** has 16 entries, all bytes. -/
theorem poly1305_bytesN (msg key : Array Int) :
    (poly1305 msg key).size = 16 ∧ AllBytes (poly1305 msg key) := by
  unfold poly1305
  exact num_to_le_bytes_bytesN _

/-- The ciphertext of `chacha20_poly1305_encrypt` is the keystream encryption at counter `1`. -/
theorem chacha20_poly1305_encrypt_fst (key nonce aad pt : Array Int) :
    (chacha20_poly1305_encrypt key nonce aad pt).1 = chacha20_encrypt key nonce 1 pt :=
  rfl

/-- The tag of `chacha20_poly1305_encrypt` is the Poly1305 tag of the MAC data. -/
theorem chacha20_poly1305_encrypt_snd (key nonce aad pt : Array Int) :
    (chacha20_poly1305_encrypt key nonce aad pt).2 =
      poly1305 (build_mac_data aad (chacha20_encrypt key nonce 1 pt))
        (poly1305_key_gen key nonce) :=
  rfl

/-- **The ciphertext of libcrux-specs ChaCha20-Poly1305 followed by its tag** is a byte array of
`pt.size + 16` entries. -/
theorem chacha20_poly1305_encrypt_append_bytes (key nonce aad pt : Array Int) :
    ((chacha20_poly1305_encrypt key nonce aad pt).1 ++
        (chacha20_poly1305_encrypt key nonce aad pt).2).size = pt.size + 16 ∧
      AllBytes ((chacha20_poly1305_encrypt key nonce aad pt).1 ++
        (chacha20_poly1305_encrypt key nonce aad pt).2) := by
  rw [chacha20_poly1305_encrypt_fst, chacha20_poly1305_encrypt_snd]
  obtain ⟨c1, c2⟩ := chacha20_encrypt_bytes key nonce 1 pt
  obtain ⟨t1, t2⟩ := poly1305_bytesN (build_mac_data aad (chacha20_encrypt key nonce 1 pt))
    (poly1305_key_gen key nonce)
  refine ⟨by simp [c1, t1], ?_⟩
  intro x hx
  rcases Array.mem_append.1 hx with h | h
  · exact c2 x h
  · exact t2 x h

end Libcrux_specs

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.RecordChachaFin

open CatCrypt.Crypto.OracleAdv (AllQ)
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.AKE.RecordView
open CatCrypt.Crypto.TLS.Bertie
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleHub CatCrypt.Crypto.TLS.Bertie.HandleBytes
open CatCrypt.Crypto.TLS.Bertie.RecordBound CatCrypt.Crypto.TLS.Bertie.RecordMulti
open CatCrypt.Crypto.TLS.Bertie.SurfaceDeps CatCrypt.Crypto.TLS.Bertie.SurfaceDepsFin
open CatCrypt.Crypto.TLS.Bertie.RecordSpecFin
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.TLS.KeySchedule (KSName sodhReps)
open CatCrypt.Crypto.KeySchedule
open Spec
open scoped ENNReal

variable (plen : ℕ)

/-- The ciphertext and tag of ChaCha20-Poly1305 of libcrux-specs on a record at byte inputs are
`plen + 17` bytes. -/
theorem chachaRec_encrypt_bytes (k : BN 32) (pt : Vector UInt8 plen) (iv : BN 12) :
    IsBytesN (plen + 17)
      ((Libcrux_specs.chacha20_poly1305_encrypt k.1 iv.1 (recHdr (plen + 17))
          (vecToArrayInt pt ++ #[23])).1 ++
        (Libcrux_specs.chacha20_poly1305_encrypt k.1 iv.1 (recHdr (plen + 17))
          (vecToArrayInt pt ++ #[23])).2) := by
  obtain ⟨h1, h2⟩ := Libcrux_specs.chacha20_poly1305_encrypt_append_bytes k.1 iv.1
    (recHdr (plen + 17)) (vecToArrayInt pt ++ #[23])
  exact ⟨h1.trans (by simp [vecToArrayInt]), h2⟩

/-- **ChaCha20-Poly1305 of libcrux-specs on `plen`-byte records at finite types.** Encryption seals
the inner plaintext (the plaintext followed by the content type `23`) under the record header and
returns the ciphertext followed by the tag; decryption splits off the 16-byte tag, opens, and
takes the payload of the inner plaintext. Keys have 32 bytes, nonces 12. -/
def chachaRecFin : AEADDef (Vector UInt8 plen) (BN (plen + 17)) (BN 12 × Unit) (BN 32) where
  encrypt k pt ad :=
    ⟨(Libcrux_specs.chacha20_poly1305_encrypt k.1 ad.1.1 (recHdr (plen + 17))
          (vecToArrayInt pt ++ #[23])).1 ++
        (Libcrux_specs.chacha20_poly1305_encrypt k.1 ad.1.1 (recHdr (plen + 17))
          (vecToArrayInt pt ++ #[23])).2,
      chachaRec_encrypt_bytes plen k pt ad.1⟩
  decrypt k c ad :=
    ((Libcrux_specs.chacha20_poly1305_decrypt k.1 ad.1.1 (recHdr (plen + 17))
        (c.1.extract 0 (c.1.size - 16)) (c.1.extract (c.1.size - 16) c.1.size)).bind
      innerPayload).bind (decVec plen)

/-- The write key and IV of a 32-byte secret at ChaCha20-Poly1305: HKDF-Expand-Label at `"key"`
with 32 bytes and at `"iv"` with 12 bytes. -/
def tkFinC (s : B32) : BN 32 × BN 12 :=
  (⟨hkdfExpandLabel s.1 "key" #[] 32, expandLabel_bytesN _ _ _ 32 (by norm_num) (by norm_num)⟩,
    ⟨hkdfExpandLabel s.1 "iv" #[] 12, expandLabel_bytesN _ _ _ 12 (by norm_num) (by norm_num)⟩)

/-- **The record term at ChaCha20-Poly1305**: the PRG advantage of the traffic-key derivation
`tkFinC` and the AEAD-CCA advantage of `chachaRecFin` against the reduction of each
direction. These two advantages are the assumptions on the AEAD and on HKDF-Expand-Label that the
bound uses. -/
theorem recBound_chacha {V : Type} (L : ℕ)
    (Sch : OracleAdv (RecQ (Vector UInt8 plen) (BN (plen + 17)))
      (RecA (Vector UInt8 plen) (BN (plen + 17))) V) (Adist : V → SPComp Bool) :
    recBound (chachaRecFin plen) tkFinC nceFin () L Sch Adist =
      PRG_Advantage (tkPRG tkFinC) (recPrgRed (chachaRecFin plen) nceFin () L Sch Adist) +
        AEAD_CCA_Advantage (chachaRecFin plen)
          (recAeadRed (chachaRecFin plen) nceFin () L Sch .c2s Adist) +
        AEAD_CCA_Advantage (chachaRecFin plen)
          (recAeadRed (chachaRecFin plen) nceFin () L Sch .s2c Adist) :=
  rfl

variable {S Sc W Tr Hs VK SK Sig Rng C V β : Type} [Field Sc] [Fintype Sc] [Nonempty Sc]
  [DecidableEq W] [DecidableEq Hs]

/-- **The record-layer bound for `q` connections at ChaCha20-Poly1305.** `bertie_record_multi` at
the AEAD record `chachaRecFin plen`, the write keys and IVs `tkFinC` of 32-byte secrets, the
nonces `nceFin` of Bertie's `derive_iv_ctr` and the constant record header; the injectivity of
the nonces on the first `L ≤ 2 ^ 64` sequence numbers is `nceFin_injOn`. -/
theorem bertie_record_multi_chacha [Fintype Hs] [Nonempty Hs] (G : DHGroup Sc W)
    (ks : TlsKS W Tr Hs B32) (e : BertieEnc S W Tr Hs VK SK Sig B32 Rng C) (zero : B32)
    (a0 : Hs) (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true) (q L : ℕ)
    (hL : L ≤ 2 ^ 64)
    (Sch : β → OracleAdv (ℕ × RecQ (Vector UInt8 plen) (BN (plen + 17)))
      (RecA (Vector UInt8 plen) (BN (plen + 17))) V) (dist : β → V → Bool)
    (X : OracleAdv (PQG ⊕ Unit) (PAG B32 ⊕ Bool) β) (hXr : AllQ rdOK X) (n : ℕ)
    (hX : X.IsQueryBound n) :
    absDiff
        ((hubNQ G ks e zero a0 (PMF.uniformFintype B32) O).accept
          (recRedQ q (chachaRecFin plen) tkFinC nceFin () L Sch dist Option.none X))
        ((hubIdealQ G ks e zero a0 (PMF.uniformFintype B32) O).accept
          (recRedQ q (chachaRecFin plen) tkFinC nceFin () L Sch dist (some q) X)) ≤
      tlsT45Bound (bertiePar G ks zero a0 (PMF.uniformFintype B32) O)
          (sodhReps G ks.ext (PMF.uniformFintype B32))
          ((nameLQ e a0).simRed
            (recRedQ q (chachaRecFin plen) tkFinC nceFin () L Sch dist Option.none X)) +
        freshTermQ B32 (n + 2 * q) +
        ∑ i ∈ Finset.range q, recBound (chachaRecFin plen) tkFinC nceFin () L
          (recSchQ q (chachaRecFin plen) tkFinC nceFin () L Sch
            (outDist (hubIdealQ G ks e zero a0 (PMF.uniformFintype B32) O) (readRedQ q X)) i)
          (recDistQ q (chachaRecFin plen) tkFinC nceFin () L Sch dist i) :=
  bertie_record_multi G ks e zero a0 O hO q (chachaRecFin plen) tkFinC nceFin () L
    (fun iv => nceFin_injOn iv L hL) Sch dist X hXr n hX

end CatCrypt.Crypto.TLS.Bertie.RecordChachaFin
