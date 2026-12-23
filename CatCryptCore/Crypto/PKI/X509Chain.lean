/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKI.X509


@[expose] public section
set_option autoImplicit false

/-!
# X.509 chain field recovery (RFC 5280 §4.1, §4.2)

On top of the single-certificate field recovery (`X509.lean`) this module
recovers the fields a multi-certificate path validator needs: the issuer and
subject Distinguished Names, the validity window (`notBefore` / `notAfter`), the
list of all extensions with their criticality flags, and the three extensions
RFC 5280 path validation interprets: Basic Constraints (`cA`,
`pathLenConstraint`), Key Usage, and Extended Key Usage.

The fields are recovered through the DER TLV decoder of `Der.lean`, which has
known-answer checks and no theorems; they are read off the same
`tbsCertificate` SEQUENCE children that `X509.parseCertificate` walks. The
`tbsDER` span (the signed bytes) is shared with the single-certificate layer, so
the per-link signature check in `ChainValidate.lean` calls `eddsa_verify` on the
same octets.

## `tbsCertificate` field layout (RFC 5280 §4.1.2, explicit-version profile)

```text
  TBSCertificate ::= SEQUENCE {
    version         [0]  v3(2),                 -- child 0 (context [0])
    serialNumber         INTEGER,               -- child 1
    signature            AlgorithmIdentifier,   -- child 2
    issuer               Name,                  -- child 3
    validity             Validity,              -- child 4 (notBefore, notAfter)
    subject              Name,                  -- child 5
    subjectPublicKeyInfo SubjectPublicKeyInfo,  -- child 6
    extensions      [3]  Extensions OPTIONAL }  -- child 7 (context [3])
```

The parser requires the explicit-version profile (the one Ed25519 CAs emit, RFC
8410). DNs are kept as their verbatim `Name` SEQUENCE DER, so the issuer/subject
name-chaining check (RFC 5280 §6.1.3 (a)(4)) is a byte comparison; exact DER
equality is a conservative implementation of name matching.

## Time normalisation

`UTCTime` is normalised to a comparable `YYYYMMDDHHMMSS` decimal by the
two-digit-year rule of RFC 5280 §4.1.2.5.1 (`YY < 50 ⇒ 20YY`); `GeneralizedTime`
(4-digit year) is also accepted. The Name Constraints extension (§4.2.1.10) is
not interpreted.
-/

namespace CatCrypt.Crypto.PKI.X509Chain

open CatCrypt.Crypto.PKI.Der
open CatCrypt.Crypto.PKI.X509

/-! ## Extension OIDs (RFC 5280 §4.2) -/

/-- `id-ce-basicConstraints` `2.5.29.19` — DER OID contents `55 1d 13`. -/
def oidBasicConstraints : List UInt8 := [0x55, 0x1d, 0x13]
/-- `id-ce-keyUsage` `2.5.29.15` — DER OID contents `55 1d 0f`. -/
def oidKeyUsage : List UInt8 := [0x55, 0x1d, 0x0f]
/-- `id-ce-extKeyUsage` `2.5.29.37` — DER OID contents `55 1d 25`. -/
def oidExtKeyUsage : List UInt8 := [0x55, 0x1d, 0x25]
/-- `id-kp-serverAuth` `1.3.6.1.5.5.7.3.1` — DER OID contents
`2b 06 01 05 05 07 03 01`. -/
def oidServerAuth : List UInt8 := [0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01]

/-! ## Recovered chain-relevant fields -/

/-- The Basic Constraints extension value (RFC 5280 §4.2.1.9):
`BasicConstraints ::= SEQUENCE { cA BOOLEAN DEFAULT FALSE,
pathLenConstraint INTEGER (0..MAX) OPTIONAL }`. -/
structure BasicConstraints where
  /-- `cA`: may this certificate's subject act as a CA? -/
  isCA : Bool
  /-- `pathLenConstraint`: max number of non-self-issued intermediates that may
  follow in a valid path; `none` if absent. -/
  pathLen : Option Nat
  deriving Repr, DecidableEq

/-- One decoded `Extension ::= SEQUENCE { extnID OBJECT IDENTIFIER,
critical BOOLEAN DEFAULT FALSE, extnValue OCTET STRING }`: the OID contents, the
criticality flag and the inner DER (the OCTET STRING contents, itself a DER
value). -/
structure RawExtension where
  /-- `extnID` OID contents octets. -/
  oid : List UInt8
  /-- `critical` flag (DER `BOOLEAN`, default `false`). -/
  critical : Bool
  /-- `extnValue` OCTET STRING contents (the inner DER of the extension). -/
  value : List UInt8
  deriving Repr, DecidableEq

/-- The fields of one certificate that the chain (path) validator inspects, all
recovered through the DER decoder of `Der.lean`. The single-cert `Certificate`
(signature + tbs span + SPKI) is carried alongside so the per-link signature
check is unchanged. -/
structure ChainCert where
  /-- The single-cert recovered fields (tbs span, sigAlg OID, signature, SPKI). -/
  base : Certificate
  /-- The verbatim `issuer` `Name` SEQUENCE DER (RFC 5280 §4.1.2.4). -/
  issuerDER : List UInt8
  /-- The verbatim `subject` `Name` SEQUENCE DER (RFC 5280 §4.1.2.6). -/
  subjectDER : List UInt8
  /-- `notBefore` normalised to a comparable `YYYYMMDDHHMMSS` (RFC 5280
  §4.1.2.5). -/
  notBefore : Nat
  /-- `notAfter` normalised to a comparable `YYYYMMDDHHMMSS`. -/
  notAfter : Nat
  /-- Recovered Basic Constraints (`none` if the extension is absent: per
  RFC 5280 §4.2.1.9 an absent BC means the cert is not a CA). -/
  bc : Option BasicConstraints
  /-- Recovered Key Usage bit string contents (the `BIT STRING` value octets),
  `none` if absent. -/
  keyUsage : Option (List UInt8)
  /-- Recovered Extended Key Usage: the list of purpose-OID contents, `none` if
  the extension is absent. -/
  extKeyUsage : Option (List (List UInt8))
  /-- Every decoded extension of the certificate, in encoding order (empty if
  the `extensions` field is absent). The path validator checks criticality and
  OID uniqueness on this list (RFC 5280 §4.2). -/
  exts : List RawExtension
  deriving Repr, DecidableEq

/-! ## Time parsing (RFC 5280 §4.1.2.5) -/

/-- Decimal value of an ASCII digit octet, or `none`. -/
def asciiDigit (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b.toNat - 0x30) else none

/-- Fold a list of ASCII digit octets into a `Nat`. -/
def asciiDigits (bs : List UInt8) : Option Nat :=
  bs.foldl (fun acc b => do let n ← acc; let d ← asciiDigit b; some (n * 10 + d)) (some 0)

/-- Normalise a `Time` (RFC 5280 §4.1.2.5) to a sortable `YYYYMMDDHHMMSS`
decimal. A `UTCTime` (`tag 0x17`) is `YYMMDDHHMMSSZ` (13 octets), year expanded
by the §4.1.2.5.1 rule `YY < 50 ⇒ 20YY else 19YY`. A `GeneralizedTime`
(`tag 0x18`) is `YYYYMMDDHHMMSSZ` (15 octets). Returns `none` on any other shape. -/
def parseTime (t : TLV) : Option Nat :=
  if t.tag.number == 0x17 then
    -- UTCTime: YYMMDDHHMMSSZ
    match t.content with
    | [y1, y0, mo1, mo0, d1, d0, h1, h0, mi1, mi0, s1, s0, z] =>
      if z == 0x5a then do
        let yy ← asciiDigits [y1, y0]
        let rest ← asciiDigits [mo1, mo0, d1, d0, h1, h0, mi1, mi0, s1, s0]
        let year := if yy < 50 then 2000 + yy else 1900 + yy
        some (year * 10000000000 + rest)
      else none
    | _ => none
  else if t.tag.number == 0x18 then
    -- GeneralizedTime: YYYYMMDDHHMMSSZ
    match t.content with
    | [y3, y2, y1, y0, mo1, mo0, d1, d0, h1, h0, mi1, mi0, s1, s0, z] =>
      if z == 0x5a then do
        let yyyy ← asciiDigits [y3, y2, y1, y0]
        let rest ← asciiDigits [mo1, mo0, d1, d0, h1, h0, mi1, mi0, s1, s0]
        some (yyyy * 10000000000 + rest)
      else none
    | _ => none
  else none

/-! ## Extension recovery (RFC 5280 §4.2) -/

/-- Decode one `Extension` SEQUENCE TLV. The middle `critical` BOOLEAN is
optional: DER omits it when `false` (X.690 §11.5 forbids encoding a DEFAULT
value), and encodes `TRUE` as the single octet `0xff` (X.690 §11.1). A present
`critical` child that is not a primitive BOOLEAN with content `[0xff]` is
rejected (`none`). -/
def parseExtension (ext : TLV) : Option RawExtension := do
  let children ← decodeSeqBody ext.content
  match children with
  | [oidT, valT] =>
    let oid ← oidContents oidT
    if valT.tag.number == tagOctetString && !valT.tag.constructed then
      some { oid := oid, critical := false, value := valT.content }
    else none
  | [oidT, critT, valT] =>
    let oid ← oidContents oidT
    if critT.tag.number == tagBoolean && !critT.tag.constructed &&
        critT.content == [0xff] &&
        valT.tag.number == tagOctetString && !valT.tag.constructed then
      some { oid := oid, critical := true, value := valT.content }
    else none
  | _ => none

/-- The first extension with a given OID. The path validator rejects a
certificate in which an OID occurs twice, so on an accepted certificate this is
the unique extension with that OID. -/
def findExt (exts : List RawExtension) (oid : List UInt8) : Option RawExtension :=
  exts.find? (fun e => e.oid == oid)

/-- Parse the Basic Constraints inner DER (`SEQUENCE { cA BOOLEAN DEFAULT FALSE,
pathLenConstraint INTEGER OPTIONAL }`). An empty SEQUENCE means `cA = false`. -/
def parseBasicConstraints (inner : List UInt8) : Option BasicConstraints := do
  let bcTLV ← decodeTLV inner
  let children ← decodeSeqBody bcTLV.content
  match children with
  | [] => some { isCA := false, pathLen := none }
  | [caT] =>
    let ca := caT.tag.number == tagBoolean && caT.content == [0xff]
    some { isCA := ca, pathLen := none }
  | [caT, lenT] =>
    let ca := caT.tag.number == tagBoolean && caT.content == [0xff]
    if lenT.tag.number == tagInteger then
      some { isCA := ca, pathLen := some (lengthFromOctets lenT.content) }
    else none
  | _ => none

/-- Parse the Extended Key Usage inner DER (`SEQUENCE OF KeyPurposeId`),
returning the list of purpose-OID contents. -/
def parseExtKeyUsage (inner : List UInt8) : Option (List (List UInt8)) := do
  let ekuTLV ← decodeTLV inner
  let children ← decodeSeqBody ekuTLV.content
  children.mapM oidContents

/-- Parse the Key Usage inner DER (`BIT STRING`), returning the BIT STRING
contents octets (unused-bits prefix retained — KU semantics live in the bits). -/
def parseKeyUsageBits (inner : List UInt8) : Option (List UInt8) := do
  let kuTLV ← decodeTLV inner
  if kuTLV.tag.number == tagBitString && !kuTLV.tag.constructed then some kuTLV.content
  else none

/-! ## Verbatim DN re-emission -/

/-- Reconstruct the identifier octet from a decoded `Tag` (low-tag-number
form): class in bits 7–6, constructed bit `0x20`, number in low 5 bits. -/
def idOctetOf (t : TLV) : UInt8 :=
  (t.tag.cls <<< 6) ||| (if t.tag.constructed then 0x20 else 0) ||| t.tag.number

/-- Re-emit a TLV's verbatim DER from its recovered layout: the original
identifier octet + minimal-DER length octets + content. Sound for the
constructed-SEQUENCE `Name` values here; the length re-encoding matches X.690
minimal-length DER (the only form a DER `Name` may take). Used so the
issuer/subject name-chaining check is a byte comparison. -/
def reSeqDER (t : TLV) : List UInt8 :=
  let len := t.contentLen
  let lenOctets :=
    if len < 0x80 then [UInt8.ofNat len]
    else if len < 0x100 then [0x81, UInt8.ofNat len]
    else [0x82, UInt8.ofNat (len / 0x100), UInt8.ofNat (len % 0x100)]
  (idOctetOf t :: lenOctets) ++ t.content

/-! ## Chain-cert parser -/

/-- Parse a DER certificate into the chain-relevant fields. Reuses
`X509.parseCertificate` for the signed-span / SPKI / signature recovery, then
walks the same `tbsCertificate` children to recover issuer, subject, validity,
and the BC / KU / EKU extensions. Returns `none` on any structural violation. -/
def parseChainCert (der : List UInt8) : Option ChainCert := do
  let base ← parseCertificate der
  let cert ← decodeTLV der
  let topChildren ← decodeSeqBody cert.content
  match topChildren with
  | tbs :: _ =>
    let tbsChildren ← decodeSeqBody tbs.content
    -- explicit-version profile: issuer=3, validity=4, subject=5, ext=7
    let issuerT ← tbsChildren[3]?
    let validityT ← tbsChildren[4]?
    let subjectT ← tbsChildren[5]?
    -- verbatim DN DER (identifier + length + content), re-emitted from the
    -- recovered TLV layout so name chaining is a byte comparison.
    let issuerDER := reSeqDER issuerT
    let subjectDER := reSeqDER subjectT
    -- validity window
    let validityChildren ← decodeSeqBody validityT.content
    let (nbT, naT) ← (match validityChildren with
      | [a, b] => some (a, b)
      | _ => none)
    let notBefore ← parseTime nbT
    let notAfter ← parseTime naT
    -- extensions (optional child 7, a context [3] wrapper around a SEQUENCE OF)
    let exts : List RawExtension ←
      (match tbsChildren[7]? with
        | none => some []
        | some extWrap => do
            -- extWrap is [3] EXPLICIT; its content is the Extensions SEQUENCE
            let extSeq ← decodeTLV extWrap.content
            let extTLVs ← decodeSeqBody extSeq.content
            extTLVs.mapM parseExtension)
    let bc ← (match findExt exts oidBasicConstraints with
      | none => some none
      | some e => (parseBasicConstraints e.value).map some)
    let keyUsage : Option (List UInt8) :=
      (findExt exts oidKeyUsage).bind (fun e => parseKeyUsageBits e.value)
    let extKeyUsage : Option (List (List UInt8)) :=
      (findExt exts oidExtKeyUsage).bind (fun e => parseExtKeyUsage e.value)
    some { base := base, issuerDER := issuerDER, subjectDER := subjectDER,
           notBefore := notBefore, notAfter := notAfter,
           bc := bc, keyUsage := keyUsage, extKeyUsage := extKeyUsage, exts := exts }
  | [] => none

end CatCrypt.Crypto.PKI.X509Chain
