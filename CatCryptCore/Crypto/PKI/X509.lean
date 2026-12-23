/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKI.Der


@[expose] public section
set_option autoImplicit false

/-!
# Minimal X.509 certificate field recovery (RFC 5280, Ed25519 profile)

This module is the X.509 counterpart to the JWS modules. On top of the DER TLV
decoder of `Der.lean` (checked by known-answer theorems) it recovers the fields
an Ed25519 signature check needs from a `Certificate`:

```text
  Certificate  ::=  SEQUENCE  {
      tbsCertificate       TBSCertificate,
      signatureAlgorithm   AlgorithmIdentifier,
      signatureValue       BIT STRING  }
```

(RFC 5280 §4.1). For the Ed25519 profile (RFC 8410):

* `signatureAlgorithm` is `AlgorithmIdentifier` with `algorithm = id-Ed25519`
  (`1.3.101.112`, DER OID contents `2b 65 70`) and no parameters;
* `signatureValue` is a 64-octet Ed25519 signature wrapped in a BIT STRING with
  `0` unused bits (RFC 8032 §5.1.6);
* the signed bytes are the DER encoding of `tbsCertificate` verbatim, i.e. its
  full TLV including the SEQUENCE tag and length (RFC 5280 §4.1.1.2). This span
  is recovered so it can be passed to `eddsa_verify`.

The parser also walks `tbsCertificate` to recover the `subjectPublicKeyInfo`
(`SPKI`). In the RFC 8410 example certificate the subject key is X25519
(`1.3.101.110`) and the signature over it is Ed25519; the end-to-end theorem
checks the Ed25519 signature, which is what `signatureAlgorithm` names.

This module handles one certificate and checks the Ed25519 signature shape;
path validation over a chain (names, validity, Basic Constraints, Key Usage,
Extended Key Usage, extension criticality) is in `X509Chain.lean` and
`ChainValidate.lean`.

## References

* RFC 5280 — Internet X.509 PKI Certificate, §4.1 (`Certificate`,
  `TBSCertificate`, `SubjectPublicKeyInfo`).
* RFC 8410 — Algorithm Identifiers for Ed25519/X25519 in X.509, §3, §10.2
  (example certificate).
* X.690 — DER encoding rules.
-/

namespace CatCrypt.Crypto.PKI.X509

open CatCrypt.Crypto.PKI.Der

/-! ## The recovered certificate -/

/-- The structurally-recovered fields of an X.509 certificate, retaining the
verbatim `tbsCertificate` DER span (the signed bytes). -/
structure Certificate where
  /-- The full DER encoding of `tbsCertificate` (SEQUENCE tag+length+contents) —
  exactly the octets covered by the signature (RFC 5280 §4.1.1.2). -/
  tbsDER : List UInt8
  /-- The `signatureAlgorithm` OID contents octets (e.g. `2b 65 70` for
  Ed25519). -/
  sigAlgOID : List UInt8
  /-- The signature octets recovered from the `signatureValue` BIT STRING
  (unused-bits prefix stripped). -/
  signature : List UInt8
  /-- The `subjectPublicKeyInfo` algorithm OID contents octets. -/
  spkiAlgOID : List UInt8
  /-- The subject public key octets (BIT STRING contents, unused-bits prefix
  stripped). -/
  subjectPublicKey : List UInt8
  deriving Repr, DecidableEq

/-! ## Helpers -/

/-- Strip the BIT STRING leading "unused bits" octet. RFC 8410 keys/signatures
use `0` unused bits, so the contents are `0x00 :: payload`; we require the
leading octet to be `0` and return the payload. -/
def bitStringPayload (content : List UInt8) : Option (List UInt8) :=
  match content with
  | 0x00 :: rest => some rest
  | _ => none

/-- Recover the OID contents from a TLV that must be an OBJECT IDENTIFIER. -/
def oidContents (t : TLV) : Option (List UInt8) :=
  if t.tag.number == tagOID && !t.tag.constructed then some t.content else none

/-- Recover the `algorithm` OID from an `AlgorithmIdentifier ::= SEQUENCE {
algorithm OBJECT IDENTIFIER, parameters ANY OPTIONAL }` TLV: the first child
must be an OID. -/
def algorithmOID (algTLV : TLV) : Option (List UInt8) := do
  let children ← decodeSeqBody algTLV.content
  match children with
  | oidTLV :: _ => oidContents oidTLV
  | [] => none

/-! ## The parser -/

/-- Parse a DER-encoded `Certificate` octet string into the recovered fields.

Steps (all through the `Der` decoder):
1. Decode the outer `Certificate` SEQUENCE; split its body into its three TLV
   children `[tbs, sigAlg, sigVal]`.
2. Re-serialise the `tbsCertificate` TLV verbatim (header ++ content) — these
   are the signed bytes.
3. Recover the `signatureAlgorithm` OID and the `signatureValue` BIT STRING
   payload (the 64-byte Ed25519 signature).
4. Dive into `tbsCertificate`, locate `SubjectPublicKeyInfo` (the field after
   version/serial/sigAlg/issuer/validity/subject), and recover its algorithm
   OID and public-key BIT STRING payload.

Returns `none` if any structural expectation is violated. -/
def parseCertificate (der : List UInt8) : Option Certificate := do
  let cert ← decodeTLV der
  -- Must be a SEQUENCE.
  if !(cert.tag.number == tagSequence && cert.tag.constructed) then none
  let topChildren ← decodeSeqBody cert.content
  match topChildren with
  | [tbs, sigAlg, sigVal] => do
    -- (2) verbatim tbs DER: re-emit its full TLV from the recovered layout.
    -- `cert.content` starts with the tbs TLV, so its first `tbs.totalLen`
    -- octets are exactly the tbsCertificate DER.
    let tbsDER := cert.content.take tbs.totalLen
    -- (3) signature algorithm + value
    let sigAlgOID ← algorithmOID sigAlg
    if !(sigVal.tag.number == tagBitString && !sigVal.tag.constructed) then none
    let signature ← bitStringPayload sigVal.content
    -- (4) dive into tbs → SubjectPublicKeyInfo
    let tbsChildren ← decodeSeqBody tbs.content
    -- version[0] serial sigAlg issuer validity subject SPKI [extensions...]
    -- SPKI is index 6 (with explicit version present, as in RFC 8410's cert).
    let spki ← tbsChildren[6]?
    if !(spki.tag.number == tagSequence && spki.tag.constructed) then none
    let spkiChildren ← decodeSeqBody spki.content
    match spkiChildren with
    | [spkiAlg, spkiKey] => do
      let spkiAlgOID ← algorithmOID spkiAlg
      if !(spkiKey.tag.number == tagBitString && !spkiKey.tag.constructed) then none
      let subjectPublicKey ← bitStringPayload spkiKey.content
      some { tbsDER := tbsDER, sigAlgOID := sigAlgOID, signature := signature,
             spkiAlgOID := spkiAlgOID, subjectPublicKey := subjectPublicKey }
    | _ => none
  | _ => none

/-! ## Ed25519 well-formedness validator -/

/-- A recovered certificate is well-formed as an Ed25519-signed certificate
when its `signatureAlgorithm` is `id-Ed25519` (`2b 65 70`) and its signature is
exactly 64 octets (RFC 8032 §5.1.6, RFC 8410 §3). This is the structural
validator in front of the signature check, as `isEdDSAWellFormed` is on the JWS
side. The subject key is not required to be Ed25519: the RFC 8410 example
carries an X25519 subject key signed by an Ed25519 CA key. -/
def isEd25519CertWellFormed (c : Certificate) : Bool :=
  (c.sigAlgOID == oidEd25519) && (c.signature.length == 64)

end CatCrypt.Crypto.PKI.X509
