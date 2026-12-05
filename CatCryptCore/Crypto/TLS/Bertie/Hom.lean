/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.Extraction
public import CatCryptCore.Crypto.TLS.Bertie.Spec

/-!
# The Bertie operations at encodings of the specification

`BertieHom G f Sg ks e` says that the `BertieDeps` operations of the extracted Bertie handshake
compute, at the encodings `e`, the specification functions: the X25519 KEM is Diffie–Hellman in
the group `G` at the scalar `f x` of the coins `x`, the hash, HKDF-Extract, HKDF-Expand and
HMAC operations at SHA-256 are the key schedule `ks` of `Spec.TlsKS`, `sign` and `verify` at
ECDSA-P256 are the signature scheme `Sg`, and the key-schedule store operations `get` and
`HashMap_insert` form a lawful map. The fields are statements about `BertieDeps` operations
only.

The key schedule of Bertie (`XTR`, `XPD`, `derive_hk_handles`, `derive_finished_key`,
`derive_app_handles`, `derive_rms`) is crate code; its results at the encodings are lemmas.
`key_schedule_enc` composes them: the store after the handshake and application key schedules
holds the encodings of the stage values `tlsHSpec ks` of the specification. Bertie labels the
exporter master secret `"e exp master"` (`KeySchedule_labels .EAM`), so its stored value is
`ks.ds (msOf ks Z) "e exp master"` at the transcript hash.

## Main definitions

* `BertieEnc`: the encodings of shares, KEM secret keys, transcripts, transcript hashes,
  secrets, keys and signatures, and the coins an RNG state yields.
* `BertieHom`: the hom record of the `BertieDeps` operations at encodings.
* `hdl`: the key-schedule handle of a name at SHA-256 and level `0`.

## Main results

* `XTR_ok`, `XPD_ok`: one extract and one expand step of the key-schedule store.
* `hkdf_expand_label_sha256`: Bertie's `hkdf_expand_label` at SHA-256 is `hkdf_expand` at the
  `HkdfLabel` of RFC 8446 §7.1 (`Spec.hkdfLabel`).
* `derive_hk_handles_enc`, `derive_finished_key_enc`, `derive_hk_ms_enc`,
  `derive_app_handles_enc`, `derive_rms_enc`: the key-schedule functions at encodings.
* `key_schedule_enc`: the composite, at the stage values `tlsHSpec ks`.
* `client_set_params_enc`: the client step on ServerHello, at a ServerHello that parses to the
  server random and the server share.
* `server_finish_enc`, `server_finish_ok_iff`: the server step on the client Finished, which it
  accepts exactly at the HMAC of the specification.
-/

@[expose] public section

set_option autoImplicit false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie

open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.Crypto.AKE.TLSSquare (TInp TLabel)
open Spec

/-! ## Decidable equality of the key-schedule names -/

deriving instance DecidableEq for _root_.Bertie.TLSnames
deriving instance DecidableEq for _root_.Bertie.HashAlgorithm

/-! ## Encodings and the hom record -/

/-- The encodings of the specification values as Bertie data: shares and (EC)DHE values `W`,
KEM secret keys of scalars `S`, transcripts `Tr` as message buffers, transcript hashes `Hs`,
secrets `Sec`, verification keys `VK`, signing keys `SK` and raw signatures `Sig`; and, for an
RNG state of type `Rng`, the scalar its next KEM key generation and its next encapsulation draw
and the state after, and the RNG state that yields the signing coins `C`. -/
structure BertieEnc (S W Tr Hs VK SK Sig Sec Rng C : Type) where
  /-- Shares and (EC)DHE values. -/
  w : W → Bytes_T
  /-- The KEM secret key of a scalar. -/
  ksk : S → Bytes_T
  /-- Transcripts, as the handshake message buffer. -/
  tr : Tr → Bytes_T
  /-- Transcript hashes. -/
  hs : Hs → Bytes_T
  /-- Secrets. -/
  sec : Sec → Bytes_T
  /-- Verification keys. -/
  vk : VK → PublicVerificationKey
  /-- Signing keys. -/
  sk : SK → Bytes_T
  /-- Raw signatures. -/
  sig : Sig → Bytes_T
  /-- The scalar of the next KEM key generation. -/
  kgCoins : Rng → S
  /-- The RNG state after the next KEM key generation. -/
  kgNext : Rng → Rng
  /-- The scalar of the next KEM encapsulation. -/
  encCoins : Rng → S
  /-- The RNG state after the next KEM encapsulation. -/
  encNext : Rng → Rng
  /-- The RNG state that yields the signing coins. -/
  sgRng : C → Rng

variable [BertieDeps]

/-- **The hom record of the Bertie operations.** The `BertieDeps` operations compute at the
encodings `e` the group `G` (X25519 as Diffie–Hellman, at the scalar `f x` of the coins `x`), the
key schedule `ks` at SHA-256, and the signature scheme `Sg` (ECDSA-P256 on the CertificateVerify
content of the transcript hash); the key-schedule store is a lawful map. -/
structure BertieHom {S Sc W Tr Hs VK SK Sig Sec Rng C : Type} [Field Sc] [Inhabited Rng]
    [Fintype C] [Nonempty C] (G : DHGroup Sc W) (f : S → Sc) (Sg : PSigScheme Tr VK SK Sig)
    (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) : Prop where
  /-- KEM key generation: the secret key of the drawn coins and the share of their scalar. -/
  keygen : ∀ r : Rng, kem_keygen .X25519 r =
    (.ok (e.ksk (e.kgCoins r), e.w (G.pub (f (e.kgCoins r)))), e.kgNext r)
  /-- KEM encapsulation: the shared value and the share of the scalar of the drawn coins. -/
  encap : ∀ (X : W) (r : Rng), kem_encap .X25519 (e.w X) r =
    (.ok (e.w (G.exp X (f (e.encCoins r))), e.w (G.pub (f (e.encCoins r)))), e.encNext r)
  /-- KEM decapsulation: the shared value at the scalar of the coins. -/
  decap : ∀ (x : S) (Y : W), kem_decap .X25519 (e.w Y) (e.ksk x) = .ok (e.w (G.exp Y (f x)))
  /-- The hash of a transcript is its Transcript-Hash. -/
  hash : ∀ t : Tr, BertieDeps.hash .SHA256 (e.tr t) = .ok (e.hs (ks.th t))
  /-- The SHA-256 hash length. -/
  hash_len : BertieDeps.hash_len impl_hacl_Algorithm.Sha256 = 32
  /-- The hash algorithm of a ciphersuite is its first component. -/
  algs_hash : ∀ a, Algorithms_hash a = a.1
  /-- The key-schedule hash of a transcript hash is shorter than 256 bytes. -/
  ctx_size : ∀ h : Hs, (KeySchedule_hash (e.hs h)).size < 256
  /-- The early secret, HKDF-Extract of the zero key under the one-byte zero salt. -/
  es : hkdf_extract .SHA256 zeros #[0] = .ok (e.sec ks.es)
  /-- HKDF-Extract of an (EC)DHE value under a secret salt. -/
  ext : ∀ (s : Sec) (Z : W), hkdf_extract .SHA256 (e.w Z) (e.sec s) = .ok (e.sec (ks.ext s Z))
  /-- HKDF-Extract of the zero key under a secret salt. -/
  ext0 : ∀ s : Sec, hkdf_extract .SHA256 zeros (e.sec s) = .ok (e.sec (ks.ext0 s))
  /-- Derive-Secret(·, "derived", "") at the hash of the empty string. -/
  der : ∃ d, BertieDeps.hash .SHA256 #[] = .ok d ∧ (KeySchedule_hash d).size < 256 ∧
    ∀ s : Sec, hkdf_expand .SHA256 (e.sec s) (hkdfLabel hashLen "derived" (KeySchedule_hash d))
      32 = .ok (e.sec (ks.der s))
  /-- Derive-Secret at a label and the key-schedule hash of a transcript hash. -/
  expand : ∀ (s : Sec) (l : String) (h : Hs),
    hkdf_expand .SHA256 (e.sec s) (hkdfLabel hashLen l (KeySchedule_hash (e.hs h))) 32 =
      .ok (e.sec (ks.ds s l h))
  /-- The finished key. -/
  fk : ∀ s : Sec, hkdf_expand .SHA256 (e.sec s) (hkdfLabel hashLen "finished" #[]) 32 =
    .ok (e.sec (ks.fk s))
  /-- HMAC of a transcript hash. -/
  hmac : ∀ (k : Sec) (h : Hs), hmac_tag .SHA256 (e.sec k) (e.hs h) = .ok (e.sec (ks.hmac k h))
  /-- HMAC verification accepts exactly the tag of a transcript hash. -/
  hmac_verify : ∀ (k : Sec) (h : Hs) (v : Bytes_T),
    (hmac_verify .SHA256 (e.sec k) (e.hs h) v).toBool = decide (v = e.sec (ks.hmac k h))
  /-- Signing on uniform coins is the signing distribution of `Sg`. -/
  sign : ∀ (sk : SK) (t : Tr), (PMF.uniformFintype C).map (fun c =>
    (BertieDeps.sign .EcdsaSecp256r1Sha256 (e.sk sk) (tlsCVContent (e.hs (ks.th t)))
      (e.sgRng c)).1.toOption) = (Sg.sign sk t).map (fun σ => some (e.sig σ))
  /-- Verification is the verification of `Sg`. -/
  verify : ∀ (vk : VK) (t : Tr) (σ : Sig),
    (BertieDeps.verify .EcdsaSecp256r1Sha256 (e.vk vk) (tlsCVContent (e.hs (ks.th t)))
      (e.sig σ)).toBool = Sg.verify vk t σ
  /-- `cloned` is the identity. -/
  cloned : ∀ o, BertieDeps.cloned o = o
  /-- A key reads the value inserted at it. -/
  get_insert_self : ∀ m k v, BertieDeps.get (HashMap_insert m k v).2 k = some v
  /-- An insertion at another key leaves a key's value. -/
  get_insert_ne : ∀ m k k' v, k' ≠ k →
    BertieDeps.get (HashMap_insert m k v).2 k' = BertieDeps.get m k'

/-- The key-schedule handle of the name `n` at SHA-256 and level `0`. -/
abbrev hdl (n : TLSnames) : TLSnames × HashAlgorithm × Int := (n, .SHA256, 0)

/-! ## Store steps -/

section Store

variable (hcl : ∀ o, BertieDeps.cloned o = o)
include hcl

/-- One extract step of the key-schedule store: `XTR` reads the values at the handles `h1` and
`h2`, extracts, and stores the result under the handle of `name`. -/
theorem XTR_ok (m : TLSkeyscheduler_T) (l : Int) (name n1 n2 : TLSnames)
    (h1 h2 : TLSnames × HashAlgorithm × Int) (k1 k2 v : Bytes_T)
    (hn : KeySchedule_prnt_n name = (some n1, some n2))
    (hk1 : BertieDeps.get m h1 = some k1) (hk2 : BertieDeps.get m h2 = some k2)
    (hv : hkdf_extract h1.2.1 k1 k2 = .ok v) :
    XTR m l name h1 h2 = (.ok (name, h1.2.1, h1.2.2),
      (HashMap_insert m (name, h1.2.1, h1.2.2) v).2) := by
  simp only [XTR, hn, xtr_angle, Handle, Hax.clone, Option.elim, KeySchedule_get, «.keys»,
    «.name», «Handle.alg», «.level», hcl, Prod.mk.eta, hk1, hk2, xtr, xtr_alg, TagKey,
    «TagKey.alg», «.val», «.tag», hv, KeySchedule_set]

set_option linter.internalConstructors false in
/-- One expand step of the key-schedule store at a name other than `PSK` whose label is not
the binder label: `XPD` reads the value at `h1`, expands it under the label at the
key-schedule hash of `args`, and stores the result under the handle of `n`. -/
theorem XPD_ok (m : TLSkeyscheduler_T) (l : Int) (n n1 : TLSnames)
    (h1 : TLSnames × HashAlgorithm × Int) (args lbl k1 v : Bytes_T)
    (hn1 : (KeySchedule_prnt_n n).1 = some n1) (hl : KeySchedule_labels n true = .ok lbl)
    (hpsk : Hax.beq n .PSK = false)
    (hcv : Hax.beq (convert_label lbl) (some .____________) = false)
    (hk1 : BertieDeps.get m h1 = some k1)
    (hv : hkdf_expand_label h1.2.1 k1 lbl (KeySchedule_hash args)
      (HashAlgorithm_hash_len h1.2.1) = .ok v) :
    XPD m n l h1 true args = (.ok (n, h1.2.1, h1.2.2),
      (HashMap_insert m (n, h1.2.1, h1.2.2) v).2) := by
  simp only [XPD, hn1, hl, xpd_angle, Handle, Hax.clone, Option.elim, KeySchedule_get,
    «.keys», «.name», «Handle.alg», «.level», hcl, Prod.mk.eta, hk1, hpsk, Bool.false_eq_true,
    ↓reduceIte, xpd, xpd_alg, TagKey, «TagKey.alg», «.val», «.tag», hcv, hv, KeySchedule_set]

end Store

/-! ## HKDF-Expand-Label -/

omit [BertieDeps] in
/-- `Hax.mod2w` is the identity below its modulus. -/
theorem mod2w_of_lt (w : ℕ) (n : ℕ) (h : n < 2 ^ w) : Hax.mod2w w (n : Int) = n := by
  simp only [Hax.mod2w, Int.toNat_natCast, Nat.mod_eq_of_lt h]

omit [BertieDeps] in
/-- Bertie's `encode_length_u8` of a byte string shorter than 256 bytes: its length byte and the
string. -/
theorem encode_length_u8_ok (b : Array Int) (h : b.size < 256) :
    encode_length_u8 b = .ok (#[(b.size : Int)] ++ b) := by
  have h' : ¬ (256 : Int) ≤ (b.size : Int) := by omega
  have hm := mod2w_of_lt 8 b.size (by simpa using h)
  simp only [encode_length_u8, Hax.ge, Hax.array_len, decide_eq_true_eq, h', ↓reduceIte,
    Bytes_new_alloc, «Bytes.mk», Hax.with_capacity, Bytes_push, Hax.push, U8, Hax.castVal_w,
    Hax.extend_from_slice, hm]
  simp

/-- **HKDF-Expand-Label at SHA-256.** Bertie's `hkdf_expand_label` at SHA-256 with the label
bytes `lbl` of the string `s` and a context shorter than 256 bytes is `hkdf_expand` at the
`HkdfLabel` of RFC 8446 §7.1. -/
theorem hkdf_expand_label_sha256 (hlen : BertieDeps.hash_len impl_hacl_Algorithm.Sha256 = 32)
    (k lbl ctx : Bytes_T) (s : String) (hs : strBytes ("tls13 " ++ s) = LABEL_TLS13 ++ lbl)
    (hls : (LABEL_TLS13 ++ lbl).size < 256) (hctx : ctx.size < 256) :
    hkdf_expand_label .SHA256 k lbl ctx (HashAlgorithm_hash_len .SHA256) =
      hkdf_expand .SHA256 k (hkdfLabel hashLen s ctx) 32 := by
  have hlen' : HashAlgorithm_hash_len .SHA256 = 32 := by simp only [HashAlgorithm_hash_len, hlen]
  have hge : Hax.ge (32 : Int) 65536 = false := by decide
  have hb : u16_as_be_bytes (U16 (Hax.castVal_w 16 32)) = #[0, 32] := by
    simp [u16_as_be_bytes, U16, U8, Hax.castVal_w, Hax.mod2w, Hax.to_be_bytes_w, Hax.index]
  have hl : Bytes_concat (Bytes_from_slice LABEL_TLS13) lbl = LABEL_TLS13 ++ lbl := by
    simp only [Bytes_concat, concat_inner, Bytes_extend_from_slice, Bytes_from_slice, Hax.into,
      Hax.extend_from_slice, Hax.deref, «Bytes.0»]
  rw [hlen']
  simp only [hkdf_expand_label, hge, Bool.false_eq_true, ↓reduceIte, hb, hl, Bytes_as_raw,
    Hax.deref, «Bytes.0», encode_length_u8_ok _ hls, encode_length_u8_ok _ hctx]
  simp only [Bytes_prefix, Bytes_concat, concat_inner, Bytes_extend_from_slice,
    Hax.extend_from_slice, Hax.with_capacity, Hax.deref, «Bytes.0», «Bytes.mk», hkdfLabel, ← hs,
    hashLen]
  simp

/-! ## The labels of the key schedule -/

set_option linter.internalConstructors false in
/-- The facts about a Bertie label `L` of the string `s` that an expand step uses: it is not
the binder label, and `"tls13 " ++ s` is `LABEL_TLS13 ++ label_to_bytes L`, shorter than 256
bytes. -/
def LabelOf (L : Label) (s : String) : Prop :=
  Hax.beq (convert_label (label_to_bytes L)) (some .____________) = false ∧
    strBytes ("tls13 " ++ s) = LABEL_TLS13 ++ label_to_bytes L ∧
    (LABEL_TLS13 ++ label_to_bytes L).size < 256

/-- Proves `LabelOf L s` for a constant label by evaluation in the kernel. -/
local macro "labelOf_tac" : tactic => `(tactic| (
  unfold LabelOf
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  simp only [strBytes, LABEL_TLS13, label_to_bytes, Hax.into, Hax.into_vec,
    String.reduceAppend, String.toUTF8_eq_toByteArray, List.append_toArray, List.cons_append,
    List.nil_append]
  decide +kernel))

omit [BertieDeps] in
/-- `"derived"`. -/
theorem labelOf_derived : LabelOf .DERIVED_____ "derived" := by labelOf_tac

omit [BertieDeps] in
/-- `"c hs traffic"`. -/
theorem labelOf_chs : LabelOf .C_HS_TRAFFIC "c hs traffic" := by labelOf_tac

omit [BertieDeps] in
/-- `"s hs traffic"`. -/
theorem labelOf_shs : LabelOf .S_HS_TRAFFIC "s hs traffic" := by labelOf_tac

omit [BertieDeps] in
/-- `"c ap traffic"`. -/
theorem labelOf_cap : LabelOf .C_AP_TRAFFIC "c ap traffic" := by labelOf_tac

omit [BertieDeps] in
/-- `"s ap traffic"`. -/
theorem labelOf_sap : LabelOf .S_AP_TRAFFIC "s ap traffic" := by labelOf_tac

omit [BertieDeps] in
/-- `"e exp master"`, the label Bertie uses for the exporter master secret. -/
theorem labelOf_eem : LabelOf .E_EXP_MASTER "e exp master" := by labelOf_tac

omit [BertieDeps] in
/-- `"res master"`. -/
theorem labelOf_rm : LabelOf .RES_MASTER__ "res master" := by labelOf_tac

/-! ## The key schedule at encodings -/

section KeySchedule

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type} [Field Sc] [Inhabited Rng] [Fintype C]
  [Nonempty C] {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig}
  {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- The store read after an insertion. -/
theorem BertieHom.get_insert (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T)
    (k k' : TLSnames × HashAlgorithm × Int) (v : Bytes_T) :
    BertieDeps.get (HashMap_insert m k v).2 k' =
      if k' = k then some v else BertieDeps.get m k' := by
  split
  · subst k'
    exact hH.get_insert_self m k v
  · exact hH.get_insert_ne m k k' v ‹_›

/-- The SHA-256 hash length of Bertie. -/
theorem BertieHom.hashAlgLen (hH : BertieHom G f Sg ks e) :
    HashAlgorithm_hash_len .SHA256 = 32 := by
  simp only [HashAlgorithm_hash_len, hH.hash_len]

/-- The zero key of SHA-256 is `Spec.zeros`. -/
theorem BertieHom.zeroKey (hH : BertieHom G f Sg ks e) :
    Bytes_zeroes (HashAlgorithm_hash_len .SHA256) = zeros := by
  simp only [hH.hashAlgLen, Bytes_zeroes, «Bytes.mk», Hax.from_elem, zeros, hashLen, U8]
  rfl

set_option linter.internalConstructors false in
/-- One expand step at SHA-256 and level `0` under the label `L` of the string `s`: the value
`HKDF-Expand(k1, HkdfLabel(s, KeySchedule_hash args))` is stored under the handle of `n`. -/
theorem BertieHom.XPD_sha256 (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T)
    (n n1 n' : TLSnames) (L : Label) (s : String) (args k1 v : Bytes_T)
    (hn1 : (KeySchedule_prnt_n n).1 = some n1)
    (hl : KeySchedule_labels n true = .ok (label_to_bytes L))
    (hpsk : Hax.beq n .PSK = false) (hL : LabelOf L s)
    (hctx : (KeySchedule_hash args).size < 256)
    (hk1 : BertieDeps.get m (hdl n') = some k1)
    (hv : hkdf_expand .SHA256 k1 (hkdfLabel hashLen s (KeySchedule_hash args)) 32 = .ok v) :
    XPD m n 0 (hdl n') true args = (.ok (hdl n), (HashMap_insert m (hdl n) v).2) :=
  XPD_ok hH.cloned m 0 n n1 (hdl n') args _ k1 v hn1 hl hpsk hL.1 hk1
    (by rw [hkdf_expand_label_sha256 hH.hash_len _ _ _ s hL.2.1 hL.2.2 hctx, hv])

/-- **The handshake key schedule at encodings.** With the (EC)DHE value `Z` stored under the
KEM handle and no PSK, `derive_hk_handles` at the transcript hash `h` stores the client and
server handshake traffic secrets `ks.ds (hsOf ks Z) _ h` and the master secret `msOf ks Z`. -/
theorem derive_hk_handles_enc (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (Z : W)
    (h : Hs) (hZ : BertieDeps.get m (hdl .KEM) = some (e.w Z)) :
    ∃ m', derive_hk_handles .SHA256 (hdl .KEM) none (e.hs h) m =
        (.ok (hdl .CHT, hdl .SHT, hdl .AS), m') ∧
      BertieDeps.get m' (hdl .CHT) = some (e.sec (ks.ds (hsOf ks Z) "c hs traffic" h)) ∧
      BertieDeps.get m' (hdl .SHT) = some (e.sec (ks.ds (hsOf ks Z) "s hs traffic" h)) ∧
      BertieDeps.get m' (hdl .AS) = some (e.sec (msOf ks Z)) := by
  obtain ⟨d, hd, hdsz, hder⟩ := hH.der
  simp only [derive_hk_handles, no_psk, zero_salt, zero_ikm, set_by_handle, KeySchedule_set,
    Handle, «.name», «Handle.alg», «.level», «.keys», hH.zeroKey, hash_empty, Bytes_new,
    «Bytes.mk», hd]
  have hz1 : Bytes_zeroes 1 = #[0] := by
    simp only [Bytes_zeroes, «Bytes.mk», Hax.from_elem, U8]
    rfl
  rw [hz1]
  set m2 := (HashMap_insert (HashMap_insert m (hdl .PSK) zeros).2 (hdl .ZeroSalt) #[0]).2
    with hm2
  have e1 : XTR m2 0 .ES (hdl .PSK) (hdl .ZeroSalt) =
      (.ok (hdl .ES), (HashMap_insert m2 (hdl .ES) (e.sec ks.es)).2) :=
    XTR_ok hH.cloned m2 0 .ES .ZeroSalt .PSK _ _ zeros #[0] _ rfl
      (by simp [hm2, hH.get_insert]) (by simp [hm2, hH.get_insert]) hH.es
  set m3 := (HashMap_insert m2 (hdl .ES) (e.sec ks.es)).2 with hm3
  have e2 : XPD m3 .ESalt 0 (hdl .ES) true d =
      (.ok (hdl .ESalt), (HashMap_insert m3 (hdl .ESalt) (e.sec (ks.der ks.es))).2) :=
    hH.XPD_sha256 m3 .ESalt .ES .ES .DERIVED_____ "derived" d _ _ rfl rfl rfl labelOf_derived
      hdsz (by simp [hm3, hH.get_insert]) (hder _)
  set m4 := (HashMap_insert m3 (hdl .ESalt) (e.sec (ks.der ks.es))).2 with hm4
  have e3 : XTR m4 0 .HS (hdl .KEM) (hdl .ESalt) =
      (.ok (hdl .HS), (HashMap_insert m4 (hdl .HS) (e.sec (hsOf ks Z))).2) :=
    XTR_ok hH.cloned m4 0 .HS .ESalt .KEM _ _ (e.w Z) _ _ rfl
      (by simp [hm4, hm3, hm2, hH.get_insert, hZ]) (by simp [hm4, hH.get_insert])
      (hH.ext _ _)
  set m5 := (HashMap_insert m4 (hdl .HS) (e.sec (hsOf ks Z))).2 with hm5
  have e4 : XPD m5 .CHT 0 (hdl .HS) true (e.hs h) =
      (.ok (hdl .CHT), (HashMap_insert m5 (hdl .CHT)
        (e.sec (ks.ds (hsOf ks Z) "c hs traffic" h))).2) :=
    hH.XPD_sha256 m5 .CHT .HS .HS .C_HS_TRAFFIC "c hs traffic" _ _ _ rfl rfl rfl labelOf_chs
      (hH.ctx_size h) (by simp [hm5, hH.get_insert]) (hH.expand _ _ _)
  set m6 := (HashMap_insert m5 (hdl .CHT) (e.sec (ks.ds (hsOf ks Z) "c hs traffic" h))).2
    with hm6
  have e5 : XPD m6 .SHT 0 (hdl .HS) true (e.hs h) =
      (.ok (hdl .SHT), (HashMap_insert m6 (hdl .SHT)
        (e.sec (ks.ds (hsOf ks Z) "s hs traffic" h))).2) :=
    hH.XPD_sha256 m6 .SHT .HS .HS .S_HS_TRAFFIC "s hs traffic" _ _ _ rfl rfl rfl labelOf_shs
      (hH.ctx_size h) (by simp [hm6, hm5, hH.get_insert]) (hH.expand _ _ _)
  set m7 := (HashMap_insert m6 (hdl .SHT) (e.sec (ks.ds (hsOf ks Z) "s hs traffic" h))).2
    with hm7
  have e6 : XPD m7 .HSalt 0 (hdl .HS) true d =
      (.ok (hdl .HSalt), (HashMap_insert m7 (hdl .HSalt) (e.sec (ks.der (hsOf ks Z)))).2) :=
    hH.XPD_sha256 m7 .HSalt .HS .HS .DERIVED_____ "derived" d _ _ rfl rfl rfl labelOf_derived
      hdsz (by simp [hm7, hm6, hm5, hH.get_insert]) (hder _)
  set m9 := (HashMap_insert (HashMap_insert m7 (hdl .HSalt) (e.sec (ks.der (hsOf ks Z)))).2
    (hdl .ZeroIKM) zeros).2 with hm9
  have e7 : XTR m9 0 .AS (hdl .ZeroIKM) (hdl .HSalt) =
      (.ok (hdl .AS), (HashMap_insert m9 (hdl .AS) (e.sec (msOf ks Z))).2) :=
    XTR_ok hH.cloned m9 0 .AS .HSalt .ZeroIKM _ _ zeros _ _ rfl
      (by simp [hm9, hH.get_insert]) (by simp [hm9, hH.get_insert]) (hH.ext0 _)
  rw [hm9] at e7
  simp only [hdl] at e1 e2 e3 e4 e5 e6 e7
  simp only [e1, e2, e3, e4, e5, e6, e7]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp [hm7, hm6, hH.get_insert]
  · simp [hm7, hH.get_insert]
  · simp [hH.get_insert]

omit [BertieDeps] in
/-- The finished label: `"tls13 finished"` is `LABEL_TLS13 ++ LABEL_FINISHED`. -/
theorem strBytes_finished :
    strBytes ("tls13 " ++ "finished") = LABEL_TLS13 ++ bytes LABEL_FINISHED := by
  simp only [strBytes, LABEL_TLS13, LABEL_FINISHED, bytes, Hax.into, String.reduceAppend,
    String.toUTF8_eq_toByteArray, List.append_toArray, List.cons_append, List.nil_append]
  decide +kernel

/-- **The finished key at encodings.** With the secret `s` stored under the handle of `n`,
`derive_finished_key` is the finished key `ks.fk s`. -/
theorem derive_finished_key_enc (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T)
    (n : TLSnames) (s : Sec) (hk : BertieDeps.get m (hdl n) = some (e.sec s)) :
    derive_finished_key .SHA256 (hdl n) m = .ok (e.sec (ks.fk s)) := by
  have hl : (LABEL_TLS13 ++ bytes LABEL_FINISHED).size < 256 := by decide +kernel
  have hx := hkdf_expand_label_sha256 hH.hash_len (e.sec s) (bytes LABEL_FINISHED) Bytes_new
    "finished" strBytes_finished hl (by decide)
  simp only [hdl] at hk
  simp only [derive_finished_key, tagkey_from_handle, get_by_handle, KeySchedule_get, «.name»,
    «Handle.alg», «.level», «.keys», hH.cloned, hk, Option.elim, TagKey, «.val»,
    HashAlgorithm_hmac_tag_len, hx]
  exact hH.fk s

/-- **The application key schedule at encodings.** With the master secret `ms` stored under
the handle of `AS`, `derive_app_handles` at the transcript hash `h` stores the client and
server application traffic secrets and Bertie's exporter master secret (label
`"e exp master"`). -/
theorem derive_app_handles_enc (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (ms : Sec)
    (h : Hs) (hms : BertieDeps.get m (hdl .AS) = some (e.sec ms)) :
    ∃ m', derive_app_handles .SHA256 (hdl .AS) (e.hs h) m =
        (.ok (hdl .CAT, hdl .SAT, hdl .EAM), m') ∧
      BertieDeps.get m' (hdl .CAT) = some (e.sec (ks.ds ms "c ap traffic" h)) ∧
      BertieDeps.get m' (hdl .SAT) = some (e.sec (ks.ds ms "s ap traffic" h)) ∧
      BertieDeps.get m' (hdl .EAM) = some (e.sec (ks.ds ms "e exp master" h)) ∧
      BertieDeps.get m' (hdl .AS) = some (e.sec ms) := by
  have e1 := hH.XPD_sha256 m .CAT .AS .AS .C_AP_TRAFFIC "c ap traffic" (e.hs h) _ _ rfl rfl
    rfl labelOf_cap (hH.ctx_size h) hms (hH.expand _ _ _)
  set m1 := (HashMap_insert m (hdl .CAT) (e.sec (ks.ds ms "c ap traffic" h))).2 with hm1
  have e2 := hH.XPD_sha256 m1 .SAT .AS .AS .S_AP_TRAFFIC "s ap traffic" (e.hs h) (e.sec ms) _
    rfl rfl rfl labelOf_sap (hH.ctx_size h) (by simp [hm1, hH.get_insert, hms]) (hH.expand _ _ _)
  set m2 := (HashMap_insert m1 (hdl .SAT) (e.sec (ks.ds ms "s ap traffic" h))).2 with hm2
  have e3 := hH.XPD_sha256 m2 .EAM .AS .AS .E_EXP_MASTER "e exp master" (e.hs h) (e.sec ms) _
    rfl rfl rfl labelOf_eem (hH.ctx_size h) (by simp [hm2, hm1, hH.get_insert, hms])
    (hH.expand _ _ _)
  simp only [derive_app_handles, e1, e2, e3]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · simp [hm2, hm1, hH.get_insert]
  · simp [hm2, hH.get_insert]
  · simp [hH.get_insert]
  · simp [hm2, hm1, hH.get_insert, hms]

/-- **The resumption master secret at encodings.** With the master secret `ms` stored under
the handle of `AS`, `derive_rms` at the transcript hash `h` stores `ks.ds ms "res master" h`. -/
theorem derive_rms_enc (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (ms : Sec)
    (h : Hs) (hms : BertieDeps.get m (hdl .AS) = some (e.sec ms)) :
    derive_rms .SHA256 (hdl .AS) (e.hs h) m =
      (.ok (hdl .RM), (HashMap_insert m (hdl .RM) (e.sec (ks.ds ms "res master" h))).2) := by
  simp only [derive_rms]
  exact hH.XPD_sha256 m .RM .AS .AS .RES_MASTER__ "res master" (e.hs h) _ _ rfl rfl rfl
    labelOf_rm (hH.ctx_size h) hms (hH.expand _ _ _)

/-- **The key schedule at encodings, composed.** With the (EC)DHE value `Z` stored under the
KEM handle and no PSK, Bertie's key schedule at the transcript hashes of the specification
computes the encodings of the stage values `tlsHSpec ks`:
* `derive_hk_handles` at ClientHello...ServerHello `t` stores the handshake traffic secrets
  (`chs`, `shs`);
* the Finished value, HMAC under the finished key of the stored handshake traffic secret, at a
  transcript `tf` with prefix `t` is `sfin` (server) and `cfin` (client);
* `derive_app_handles` at a transcript `ta` stores the application traffic secrets (`cap`,
  `sap`);
* `derive_rms` at a transcript `tr` after it stores the resumption master secret (`res`). -/
theorem key_schedule_enc (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (Z : W) (t : Tr)
    (hZ : BertieDeps.get m (hdl .KEM) = some (e.w Z)) :
    ∃ m1, derive_hk_handles .SHA256 (hdl .KEM) none (e.hs (ks.th t)) m =
        (.ok (hdl .CHT, hdl .SHT, hdl .AS), m1) ∧
      BertieDeps.get m1 (hdl .CHT) = some (e.sec (tlsHSpec ks ⟨.chs, t, Z⟩)) ∧
      BertieDeps.get m1 (hdl .SHT) = some (e.sec (tlsHSpec ks ⟨.shs, t, Z⟩)) ∧
      (∀ tf, ks.hello tf = t →
        (derive_finished_key .SHA256 (hdl .SHT) m1 >>= fun k =>
            hmac_tag .SHA256 k (e.hs (ks.th tf))) = .ok (e.sec (tlsHSpec ks ⟨.sfin, tf, Z⟩)) ∧
        (derive_finished_key .SHA256 (hdl .CHT) m1 >>= fun k =>
            hmac_tag .SHA256 k (e.hs (ks.th tf))) = .ok (e.sec (tlsHSpec ks ⟨.cfin, tf, Z⟩))) ∧
      ∀ ta, ∃ m2, derive_app_handles .SHA256 (hdl .AS) (e.hs (ks.th ta)) m1 =
          (.ok (hdl .CAT, hdl .SAT, hdl .EAM), m2) ∧
        BertieDeps.get m2 (hdl .CAT) = some (e.sec (tlsHSpec ks ⟨.cap, ta, Z⟩)) ∧
        BertieDeps.get m2 (hdl .SAT) = some (e.sec (tlsHSpec ks ⟨.sap, ta, Z⟩)) ∧
        ∀ tr, derive_rms .SHA256 (hdl .AS) (e.hs (ks.th tr)) m2 =
          (.ok (hdl .RM), (HashMap_insert m2 (hdl .RM)
            (e.sec (tlsHSpec ks ⟨.res, tr, Z⟩))).2) := by
  obtain ⟨m1, h1, hc, hs, ha⟩ := derive_hk_handles_enc hH m Z (ks.th t) hZ
  refine ⟨m1, h1, hc, hs, fun tf htf => ⟨?_, ?_⟩, fun ta => ?_⟩
  · rw [derive_finished_key_enc hH m1 .SHT _ hs]
    simp only [tlsHSpec, htf]
    exact hH.hmac _ _
  · rw [derive_finished_key_enc hH m1 .CHT _ hc]
    simp only [tlsHSpec, htf]
    exact hH.hmac _ _
  · obtain ⟨m2, h2, hca, hsa, -, has⟩ := derive_app_handles_enc hH m1 (msOf ks Z) (ks.th ta) ha
    exact ⟨m2, h2, hca, hsa, fun tr => derive_rms_enc hH m2 _ _ has⟩

/-- **The handshake keys at encodings.** With the handshake traffic secrets `c` and `s` stored
under the handles of `CHT` and `SHT`, `derive_hk_ms` returns the record keys of the two
secrets and the finished keys `ks.fk c` and `ks.fk s`. -/
theorem derive_hk_ms_enc (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (ae : AeadAlgorithm)
    (c s : Sec) (hc : BertieDeps.get m (hdl .CHT) = some (e.sec c))
    (hs : BertieDeps.get m (hdl .SHT) = some (e.sec s)) :
    derive_hk_ms .SHA256 ae (hdl .CHT) (hdl .SHT) m =
      (do
        let ck ← derive_aead_key_iv .SHA256 ae (hdl .CHT) m
        let sk ← derive_aead_key_iv .SHA256 ae (hdl .SHT) m
        pure (ck, sk, e.sec (ks.fk c), e.sec (ks.fk s))) := by
  simp only [derive_hk_ms, derive_finished_key_enc hH m _ _ hc,
    derive_finished_key_enc hH m _ _ hs]
  cases derive_aead_key_iv .SHA256 ae (hdl .CHT) m <;>
    cases derive_aead_key_iv .SHA256 ae (hdl .SHT) m <;> rfl

end KeySchedule

/-! ## Step lemmas -/

section Steps

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type} [Field Sc] [Inhabited Rng] [Fintype C]
  [Nonempty C] {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig}
  {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- **The client receives ServerHello.** At the ciphersuite `(SHA256, ae, sa, X25519, pm, zr)`
without PSK, with the client's KEM secret key of the scalar `x`, a ServerHello `sh` that parses
to the server random `sr` and the share `Y`, and a transcript buffer that with `sh` is the
encoding of `t`, `client_set_params` stores the handshake traffic secrets and the master secret
of the (EC)DHE value `Y^x` at `t`, and returns the record keys of the handshake traffic secrets
and the client state with the finished keys. -/
theorem client_set_params_enc (hH : BertieHom G f Sg ks e) (sh : HandshakeData_T)
    (cr sr : Bytes_T) (ae : AeadAlgorithm) (sa : SignatureScheme) (pm zr : Bool)
    (si : Bytes_T × Option Bytes_T × Option PublicVerificationKey × Option Bytes_T) (x : S)
    (Y : W) (tx : HashAlgorithm × HandshakeData_T) (t : Tr) (m : TLSkeyscheduler_T)
    (hp : parse_server_hello (.SHA256, ae, sa, .X25519, pm, zr) sh = .ok (sr, e.w Y))
    (htx : Transcript_add tx sh = (.SHA256, e.tr t)) :
    ∃ m', client_set_params sh (cr, (.SHA256, ae, sa, .X25519, pm, zr), si, e.ksk x, none, tx)
        m = ((do
          let ck ← derive_aead_key_iv .SHA256 ae (hdl .CHT) m'
          let sk ← derive_aead_key_iv .SHA256 ae (hdl .SHT) m'
          pure (DuplexCipherStateH_new ck 0 sk 0,
            ClientPostServerHello cr sr (.SHA256, ae, sa, .X25519, pm, zr) si (hdl .AS)
              (e.sec (ks.fk (tlsHSpec ks ⟨.chs, t, G.exp Y (f x)⟩)))
              (e.sec (ks.fk (tlsHSpec ks ⟨.shs, t, G.exp Y (f x)⟩))) (.SHA256, e.tr t))), m') ∧
      BertieDeps.get m' (hdl .CHT) = some (e.sec (tlsHSpec ks ⟨.chs, t, G.exp Y (f x)⟩)) ∧
      BertieDeps.get m' (hdl .SHT) = some (e.sec (tlsHSpec ks ⟨.shs, t, G.exp Y (f x)⟩)) ∧
      BertieDeps.get m' (hdl .AS) = some (e.sec (msOf ks (G.exp Y (f x)))) := by
  obtain ⟨m', h1, hc, hs, ha⟩ := derive_hk_handles_enc hH
    (HashMap_insert m (hdl .KEM) (e.w (G.exp Y (f x)))).2 (G.exp Y (f x)) (ks.th t)
    (hH.get_insert_self _ _ _)
  refine ⟨m', ?_, hc, hs, ha⟩
  simp only [client_set_params, put_server_hello, «ClientPostClientHello.0»,
    «ClientPostClientHello.1», «ClientPostClientHello.2», «ClientPostClientHello.3»,
    «ClientPostClientHello.4», «ClientPostClientHello.5», hp, htx, «.kem», «.hash», «.aead»,
    hH.decap, Transcript_transcript_hash, «.hash_algorithm», «Transcript.transcript»,
    «HandshakeData.0», hH.hash, set_by_handle, KeySchedule_set, Handle, «.name», «Handle.alg»,
    «.level», «.keys»]
  have hms := derive_hk_ms_enc hH m' ae _ _ hc hs
  simp only [hdl] at h1 hms ⊢
  simp only [h1, hms]
  cases derive_aead_key_iv .SHA256 ae (TLSnames.CHT, .SHA256, 0) m' <;>
    cases derive_aead_key_iv .SHA256 ae (TLSnames.SHT, .SHA256, 0) m' <;> rfl

/-- **The server receives the client Finished.** With the client finished key `cfk`, the
transcript buffer the encoding of `tf`, a client Finished `cf` that parses to `vd` and extends
the transcript to the encoding of `tf'`, and the master secret `ms` stored under the handle of
`AS`, `server_finish` verifies `vd` against HMAC under `cfk` at the transcript hash of `tf`;
on success it stores the resumption master secret at `tf'` and returns the server state. -/
theorem server_finish_enc (hH : BertieHom G f Sg ks e) (cf : HandshakeData_T) (cr sr : Bytes_T)
    (algs : HashAlgorithm × AeadAlgorithm × SignatureScheme × KemScheme × Bool × Bool)
    (halg : algs.1 = .SHA256) (cfk ms : Sec) (tf tf' : Tr) (vd : Bytes_T)
    (m : TLSkeyscheduler_T) (hp : parse_finished cf = .ok vd)
    (htx : Transcript_add (.SHA256, e.tr tf) cf = (.SHA256, e.tr tf'))
    (hms : BertieDeps.get m (hdl .AS) = some (e.sec ms)) :
    server_finish cf (cr, sr, algs, hdl .AS, e.sec cfk, (.SHA256, e.tr tf)) m =
      match hmac_verify .SHA256 (e.sec cfk) (e.hs (ks.th tf)) vd with
      | .ok _ => (.ok (ServerPostClientFinished cr sr algs (hdl .RM) (.SHA256, e.tr tf')),
          (HashMap_insert m (hdl .RM) (e.sec (ks.ds ms "res master" (ks.th tf')))).2)
      | .error r => (.error r, m) := by
  have hr := derive_rms_enc hH m ms (ks.th tf') hms
  simp only [hdl] at hr
  simp only [server_finish, put_client_finished, «ServerPostServerFinished.0»,
    «ServerPostServerFinished.1», «ServerPostServerFinished.2», «ServerPostServerFinished.3»,
    «ServerPostServerFinished.4», «ServerPostServerFinished.5», Transcript_transcript_hash,
    «.hash_algorithm», «Transcript.transcript», «HandshakeData.0», hH.hash, hp, hH.algs_hash,
    halg, htx, hr]
  cases hmac_verify .SHA256 (e.sec cfk) (e.hs (ks.th tf)) vd <;> rfl

/-- The server accepts the client Finished value `vd` exactly when it is the HMAC under the
client finished key at the transcript hash. -/
theorem server_finish_ok_iff (hH : BertieHom G f Sg ks e) (cfk : Sec) (tf : Tr) (vd : Bytes_T) :
    (hmac_verify .SHA256 (e.sec cfk) (e.hs (ks.th tf)) vd).toBool = true ↔
      vd = e.sec (ks.hmac cfk (ks.th tf)) := by
  rw [hH.hmac_verify]
  exact decide_eq_true_iff

end Steps

end CatCrypt.Crypto.TLS.Bertie
