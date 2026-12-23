/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors

@canonical_parametric
-/
module

public import CatCryptCore.Crypto.PKI.X509
public import CatCryptCore.Crypto.EdDSA.Security


@[expose] public section
set_option autoImplicit false

/-!
# X.509-Ed25519 verification (DER parser → validator → EdDSA verifier)

This module connects the DER/X.509 parser (`Der.lean`, `X509.lean`) to the
EdDSA verifier `eddsa_verify` (`EdDSA/Scheme.lean`) and its EUF-CMA statement
(`EdDSA/Security.lean`).

## The codec is a parameter (`@canonical_parametric`)

The abstract EdDSA scheme is stated over an arbitrary `GroupParam`. The
byte-level codec (message embedding for the `tbsCertificate` DER span, signature
decoding for the 64-octet `R || S`, and the issuer public-key point) is not part
of that structure, and is the explicit parameter `X509EdDSACodec P`. The
theorems hold for every value of the codec. `X509EdDSACodec.Lawful` states the
laws of a codec relative to a point and a scalar decoder.

## Chain

```text
  List UInt8 (DER)  ─parseCertificate─▶  Certificate
                    ─validate (isEd25519CertWellFormed)─▶  ✓
                    ─codec.toMsg(tbsDER) / toSig(signature)──▶ (msg, sig)
                    ─eddsa_verify(caPk, ·, ·)────────────────▶ Bool
```

`x509Ed25519Verify` returns `true` only when the certificate is well-formed for
Ed25519 and `eddsa_verify` accepts the recovered triple against the issuer's
public key.

## References

* RFC 5280 §4.1.1.2 (the signature covers the DER of `tbsCertificate`),
  RFC 8410 §3, RFC 8032 (Ed25519).
-/

namespace CatCrypt.Crypto.PKI.X509Verify

open CatCrypt.Crypto.PKI
open CatCrypt.Crypto.EdDSA
open CatCrypt.Crypto.EdDSA.Scheme

/-- A byte-level Ed25519 codec for X.509, parametric over the abstract
`EdDSAParams`. A concrete instantiation maps the recovered octet strings to the
abstract group/scalar/message types of `P`. -/
structure X509EdDSACodec (P : EdDSAParams) where
  /-- Recover the abstract message from the signed `tbsCertificate` DER octets
  (RFC 5280 §4.1.1.2). -/
  toMsg : List UInt8 → P.Msg
  /-- Recover the abstract signature from the 64-octet `R || S` BIT STRING
  payload. -/
  toSig : List UInt8 → EdDSASignature P
  /-- The issuer (CA) public key against which a single certificate's signature
  is checked, supplied out of band. For a self-signed certificate it is the
  subject key; the subject key of the RFC 8410 example is X25519, so the Ed25519
  verifier key is supplied separately. -/
  caPk : P.gp.G
  /-- Recover the abstract issuer (CA) public key from a recovered
  `subjectPublicKey` octet string. The chain validator uses it to pass each CA
  certificate's subject key to the link it issues (RFC 5280 §6.1.3);
  single-certificate verification uses `caPk` instead. -/
  subjectPk : List UInt8 → P.gp.G

/-- The laws of an X.509 Ed25519 codec relative to a point decoder `decPt` and a
scalar decoder `decSc` (RFC 8032 §5.1.3 and §5.1.7 at a concrete instance): the
message embedding is injective, so the signed `tbsCertificate` span determines
the message; the public-key decoder agrees with `decPt` on every input that
`decPt` accepts; and on a 64-octet `R || S` the signature decoder returns the
decoded `R` and `S` whenever both halves are accepted. -/
structure X509EdDSACodec.Lawful {P : EdDSAParams} (codec : X509EdDSACodec P)
    (decPt : List UInt8 → Option P.gp.G) (decSc : List UInt8 → Option P.gp.Scalar) :
    Prop where
  /-- The signed octets determine the message. -/
  toMsg_injective : Function.Injective codec.toMsg
  /-- The public-key decoder agrees with `decPt` where `decPt` accepts. -/
  subjectPk_eq : ∀ (b : List UInt8) (A : P.gp.G), decPt b = some A → codec.subjectPk b = A
  /-- The signature decoder splits `R || S` and agrees with both decoders. -/
  toSig_eq : ∀ (b : List UInt8) (R : P.gp.G) (S : P.gp.Scalar), b.length = 64 →
    decPt (b.take 32) = some R → decSc (b.drop 32) = some S → codec.toSig b = ⟨R, S⟩

/-- Verify a recovered certificate against an issuer Ed25519 public key with
`eddsa_verify`. The structural validator (`isEd25519CertWellFormed`)
gates the crypto check: a certificate whose `signatureAlgorithm` is not Ed25519
or whose signature is not 64 octets is rejected before any group operation. -/
def verifyCertificate (P : EdDSAParams) (codec : X509EdDSACodec P)
    (c : X509.Certificate) : Bool :=
  X509.isEd25519CertWellFormed c &&
    eddsa_verify P codec.caPk (codec.toMsg c.tbsDER) (codec.toSig c.signature)

/-- End-to-end verification of a DER-encoded certificate: parse (DER decoding and
X.509 field recovery), validate (Ed25519 OID, signature length), then verify
with `eddsa_verify`. -/
def x509Ed25519Verify (P : EdDSAParams) (codec : X509EdDSACodec P)
    (der : List UInt8) : Bool :=
  match X509.parseCertificate der with
  | some c => verifyCertificate P codec c
  | none => false

/-! ## Structural lemmas linking the chain -/

/-- If the DER certificate fails to parse, end-to-end verification rejects. -/
theorem reject_on_parse_failure (P : EdDSAParams) (codec : X509EdDSACodec P)
    (der : List UInt8) (h : X509.parseCertificate der = none) :
    x509Ed25519Verify P codec der = false := by
  simp [x509Ed25519Verify, h]

/-- If verification of a parsed certificate succeeds, the recovered certificate
was well-formed for Ed25519 (Ed25519 OID, 64-byte signature). -/
theorem accept_implies_wellformed (P : EdDSAParams) (codec : X509EdDSACodec P)
    (c : X509.Certificate) (h : verifyCertificate P codec c = true) :
    X509.isEd25519CertWellFormed c = true := by
  simp only [verifyCertificate, Bool.and_eq_true] at h
  exact h.1

/-- **Acceptance factors through EdDSA.** When a parsed and validated certificate
is accepted, `eddsa_verify` accepts the recovered triple. -/
theorem accept_factors_through_eddsa_verify (P : EdDSAParams)
    (codec : X509EdDSACodec P) (c : X509.Certificate)
    (h : verifyCertificate P codec c = true) :
    eddsa_verify P codec.caPk (codec.toMsg c.tbsDER) (codec.toSig c.signature)
      = true := by
  simp only [verifyCertificate, Bool.and_eq_true] at h
  exact h.2

end CatCrypt.Crypto.PKI.X509Verify
