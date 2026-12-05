/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareGDH
public import CatCryptCore.Crypto.Libcrux.Extraction.Libcrux_specs_haxpipe

/-!
# The specification of the TLS 1.3 key schedule, transcripts and signatures

The specification side of the TLS 1.3 handshake over Bertie: the key schedule of RFC 8446 §7.1
and §4.4.4 as a record of specification functions, its composition into the key derivation of
the square of `TLSSquare`, an instance at HKDF-SHA256 and HMAC-SHA256 of libcrux-specs, a free
transcript type with injective transcript operations, and randomized ECDSA over P-256 with
SHA-256 (TLS SignatureScheme `ecdsa_secp256r1_sha256`) as a `PSigScheme`, built from the
libcrux-specs functions `ecdsa_p256_sign`, `ecdsa_p256_verify` and `ecdsa_p256_public_key`.

## Main definitions

* `TlsKS`: the key-schedule specification functions.
* `hsOf`, `msOf`: the handshake and the master secret of an (EC)DHE value.
* `tlsHSpec`: the composed key schedule, a key derivation `TInp Tr W → Sec`.
* `hkdfExpandLabel`, `hkdfKS`: HKDF-Expand-Label and the key schedule at HKDF-SHA256 of
  libcrux-specs, for byte encodings of shares and transcripts.
* `TrF`, `TrF.helloPart`, `trsFree`, `ksFree`: the free transcript type, its
  ClientHello...ServerHello prefix, its transcript operations and its key schedule.
* `tlsCVContent`, `ecdsaP256PSig`: the signed content of a server CertificateVerify and
  randomized ECDSA-P256 on transcripts.

## Main results

* `trInj_trsFree`: the transcript operations of `TrF` are injective (`TrInj`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.TLS.Bertie.Spec

open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.Crypto.AKE.TLSSquare (TrOps TInp TLabel)
open CatCrypt.Crypto.AKE.TLSSquareGDH (TrInj)

/-! ## The key schedule -/

/-- The key-schedule specification functions of RFC 8446 §7.1 and §4.4.4: shares and (EC)DHE
values `W`, transcripts `Tr`, transcript hashes `Hs`, secrets `Sec`. -/
structure TlsKS (W Tr Hs Sec : Type) where
  /-- Transcript-Hash. -/
  th : Tr → Hs
  /-- The ClientHello...ServerHello prefix of a transcript. -/
  hello : Tr → Tr
  /-- The early secret, HKDF-Extract(0, 0). -/
  es : Sec
  /-- Derive-Secret(·, "derived", ""). -/
  der : Sec → Sec
  /-- HKDF-Extract(salt, (EC)DHE). -/
  ext : Sec → W → Sec
  /-- HKDF-Extract(salt, 0). -/
  ext0 : Sec → Sec
  /-- Derive-Secret(secret, label, Transcript-Hash). -/
  ds : Sec → String → Hs → Sec
  /-- The finished key, HKDF-Expand-Label(BaseKey, "finished", "", Hash.length). -/
  fk : Sec → Sec
  /-- HMAC(finished_key, ·). -/
  hmac : Sec → Hs → Sec

variable {W Tr Hs Sec : Type}

/-- The handshake secret of the (EC)DHE value `Z`. -/
def hsOf (ks : TlsKS W Tr Hs Sec) (Z : W) : Sec := ks.ext (ks.der ks.es) Z

/-- The master secret of the (EC)DHE value `Z`. -/
def msOf (ks : TlsKS W Tr Hs Sec) (Z : W) : Sec := ks.ext0 (ks.der (hsOf ks Z))

/-- The composed key schedule of the specification: the handshake traffic secrets, the
Finished values (HMAC under the finished key of the handshake traffic secret at the
ClientHello...ServerHello prefix), and the application traffic, exporter and resumption
secrets. -/
def tlsHSpec (ks : TlsKS W Tr Hs Sec) (x : TInp Tr W) : Sec :=
  match x.lbl with
  | .chs => ks.ds (hsOf ks x.dhe) "c hs traffic" (ks.th x.tr)
  | .shs => ks.ds (hsOf ks x.dhe) "s hs traffic" (ks.th x.tr)
  | .sfin => ks.hmac (ks.fk (ks.ds (hsOf ks x.dhe) "s hs traffic" (ks.th (ks.hello x.tr))))
      (ks.th x.tr)
  | .cfin => ks.hmac (ks.fk (ks.ds (hsOf ks x.dhe) "c hs traffic" (ks.th (ks.hello x.tr))))
      (ks.th x.tr)
  | .cap => ks.ds (msOf ks x.dhe) "c ap traffic" (ks.th x.tr)
  | .sap => ks.ds (msOf ks x.dhe) "s ap traffic" (ks.th x.tr)
  | .exp => ks.ds (msOf ks x.dhe) "exp master" (ks.th x.tr)
  | .res => ks.ds (msOf ks x.dhe) "res master" (ks.th x.tr)

/-! ## The key schedule at HKDF-SHA256 of libcrux-specs -/

/-- The UTF-8 bytes of a string, as the byte arrays of the extraction. -/
def strBytes (s : String) : Array Int := s.toUTF8.data.map fun b => (b.toNat : Int)

/-- The hash length of SHA-256. -/
def hashLen : ℕ := 32

/-- The string of `hashLen` zero bytes. -/
def zeros : Array Int := Array.replicate hashLen 0

/-- The `HkdfLabel` structure of RFC 8446 §7.1: the length as two bytes, the label
`"tls13 " ++ label` and the context, each with a one-byte length prefix. -/
def hkdfLabel (len : ℕ) (label : String) (ctx : Array Int) : Array Int :=
  let l := strBytes ("tls13 " ++ label)
  #[((len / 256 : ℕ) : Int), ((len % 256 : ℕ) : Int), (l.size : Int)] ++ l ++
    #[(ctx.size : Int)] ++ ctx

/-- HKDF-Expand-Label(secret, label, context, len) of RFC 8446 §7.1 at the HKDF-SHA256 of
libcrux-specs. -/
def hkdfExpandLabel (secret : Array Int) (label : String) (ctx : Array Int) (len : ℕ) :
    Array Int :=
  Libcrux_specs.hkdf_expand secret (hkdfLabel len label ctx) len

/-- The key schedule at HKDF-SHA256 and HMAC-SHA256 of libcrux-specs, for byte encodings
`encW` of the (EC)DHE values and `encTr` of the transcripts (the message buffer) and the
ClientHello...ServerHello prefix `hello`. Transcript-Hash is SHA-256 of the encoding. -/
def hkdfKS (encW : W → Array Int) (encTr : Tr → Array Int) (hello : Tr → Tr) :
    TlsKS W Tr (Array Int) (Array Int) where
  th t := Libcrux_specs.sha256 (encTr t)
  hello := hello
  es := Libcrux_specs.hkdf_extract zeros zeros
  der s := hkdfExpandLabel s "derived" (Libcrux_specs.sha256 #[]) hashLen
  ext s Z := Libcrux_specs.hkdf_extract s (encW Z)
  ext0 s := Libcrux_specs.hkdf_extract s zeros
  ds s label h := hkdfExpandLabel s label h hashLen
  fk s := hkdfExpandLabel s "finished" #[] hashLen
  hmac k h := Libcrux_specs.hmac_sha256 k h

/-! ## Free transcripts -/

/-- The free transcript type: ClientHello...ServerHello of a session, extended by the server
Certificate, CertificateVerify and Finished and the client Finished. -/
inductive TrF (W VK Sig Sec : Type) where
  /-- ClientHello...ServerHello: session `sid`, client `c`, server `s`, shares `X`, `Y`. -/
  | init (sid : SessionId) (c s : PartyId) (X Y : W)
  /-- ...server Certificate. -/
  | cert (t : TrF W VK Sig Sec) (vk : VK)
  /-- ...server CertificateVerify. -/
  | cv (t : TrF W VK Sig Sec) (σ : Sig)
  /-- ...server Finished. -/
  | sf (t : TrF W VK Sig Sec) (f : Sec)
  /-- ...client Finished. -/
  | cf (t : TrF W VK Sig Sec) (f : Sec)

variable {VK Sig : Type}

/-- The ClientHello...ServerHello prefix of a free transcript. -/
def TrF.helloPart : TrF W VK Sig Sec → TrF W VK Sig Sec
  | .init sid c s X Y => .init sid c s X Y
  | .cert t _ => t.helloPart
  | .cv t _ => t.helloPart
  | .sf t _ => t.helloPart
  | .cf t _ => t.helloPart

/-- The transcript operations of the free transcript type: its constructors. -/
def trsFree : TrOps (TrF W VK Sig Sec) W VK Sig Sec where
  tr1 := .init
  trCert := .cert
  trCV := .cv
  trSF := .sf
  trCF := .cf

/-- The transcript operations of the free transcript type are injective. -/
theorem trInj_trsFree : TrInj (trsFree (W := W) (VK := VK) (Sig := Sig) (Sec := Sec)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [trsFree]

/-- The key schedule at HKDF-SHA256 of libcrux-specs on free transcripts with byte encoding
`encTr`, with prefix `TrF.helloPart`. -/
def ksFree (encW : W → Array Int) (encTr : TrF W VK Sig Sec → Array Int) :
    TlsKS W (TrF W VK Sig Sec) (Array Int) (Array Int) :=
  hkdfKS encW encTr TrF.helloPart

/-! ## ECDSA-P256 -/

/-- The signed content of a server CertificateVerify (RFC 8446 §4.4.3) at the transcript hash
`h`: 64 bytes `0x20`, the context string, a zero byte and `h`. -/
def tlsCVContent (h : Array Int) : Array Int :=
  Array.replicate 64 0x20 ++ strBytes "TLS 1.3, server CertificateVerify" ++ #[0] ++ h

/-- 32 bytes, the coins of key generation and of signing. -/
abbrev Coins32 : Type := Fin 32 → Fin 256

/-- The byte array of 32 coins. -/
def coinBytes (c : Coins32) : Array Int := Array.ofFn fun i => ((c i : ℕ) : Int)

/-- Randomized ECDSA over P-256 with SHA-256 on transcripts with byte encoding `encTr`, at the
libcrux-specs functions: the secret key is 32 uniform bytes and the verification key its
uncompressed point (`ecdsa_p256_public_key`); signing draws a 32-byte nonce uniformly and
signs the CertificateVerify content of SHA-256 of the transcript (`ecdsa_p256_sign`), with the
empty array where the specification refuses the nonce; verification is `ecdsa_p256_verify`. -/
noncomputable def ecdsaP256PSig {Tr : Type} (encTr : Tr → Array Int) :
    PSigScheme Tr (Array Int) (Array Int) (Array Int) where
  KR := Coins32
  keygen c := (Libcrux_specs.ecdsa_p256_public_key (coinBytes c), coinBytes c)
  sign sk t := (PMF.uniformFintype Coins32).map fun k =>
    (Libcrux_specs.ecdsa_p256_sign sk (tlsCVContent (Libcrux_specs.sha256 (encTr t)))
      (coinBytes k)).getD #[]
  verify vk t σ :=
    Libcrux_specs.ecdsa_p256_verify vk (tlsCVContent (Libcrux_specs.sha256 (encTr t))) σ

end CatCrypt.Crypto.TLS.Bertie.Spec
