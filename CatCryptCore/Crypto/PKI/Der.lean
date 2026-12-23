/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Tactic.IntervalCases
public import CatCryptCore.Tactics.KatGuard

/-!
# DER / ASN.1 TLV decoder (X.690, definite-length)

DER (Distinguished Encoding Rules, ITU-T X.690) serialises ASN.1 values as a
Tag–Length–Value stream. This module defines a total TLV decoder over octet
strings (`List UInt8`) for the subset X.509 certificates use:

* single-octet identifier (tag) octets: the X.509 certificate body uses only
  low-tag-number tags (`tag < 0x1f`), so the identifier is decoded as one octet
  with its class, constructed bit and number;
* definite length: the short form `0x00 … 0x7f`, and the long form (`0x81 len`,
  `0x82 hi lo`, … up to 4 length octets) only in the minimal number of octets
  (X.690 §10.1);
* the value as the raw octet span, plus the consumed prefix length, so a parent
  SEQUENCE can be walked field by field.

Truncated input, a reserved length octet (`0xff`), a non-minimal length, or a
length that overruns the buffer yields `none`. The byte offsets are kept so the
X.509 layer can recover the `tbsCertificate` span verbatim (the bytes an Ed25519
verifier checks, including the SEQUENCE tag and length header).

The module `DerEncode` defines the matching encoder and proves that the two are
mutually inverse: decoding the encoding of a well-formed TLV returns it, and a
buffer that decodes to a TLV starts with the encoding of that TLV. Two buffers
that decode to the same TLV therefore agree on its span. The same holds for the
children of a SEQUENCE or SET body. The known-answer checks at the end of this
file evaluate the decoder on worked encodings.

## References

* ITU-T X.690 — ASN.1 encoding rules (BER/CER/DER), §8.1 (identifier, length,
  contents octets), §10 (DER restrictions: definite length, minimal length
  encoding).
* RFC 5280 — Internet X.509 PKI Certificate (the ASN.1 module decoded here).
-/

@[expose] public section
set_option autoImplicit false

namespace CatCrypt.Crypto.PKI.Der

/-! ## Tag (identifier octet) -/

/-- A decoded low-tag-number ASN.1 identifier octet (X.690 §8.1.2). -/
structure Tag where
  /-- Class bits: `0` universal, `1` application, `2` context-specific,
  `3` private (the top two bits of the identifier octet). -/
  cls : UInt8
  /-- `true` if the constructed bit (`0x20`) is set. -/
  constructed : Bool
  /-- Tag number (low 5 bits, `< 0x1f` for the single-octet form). -/
  number : UInt8
  deriving Repr, DecidableEq

/-- Decode a single identifier octet into a `Tag`. Returns `none` for the
high-tag-number form (`number = 0x1f`), which X.509 certificate bodies do not
use. -/
def decodeTag (b : UInt8) : Option Tag :=
  let number := b &&& 0x1f
  if number == 0x1f then none
  else some { cls := (b >>> 6) &&& 0x3, constructed := (b &&& 0x20) != 0, number := number }

/-- BOOLEAN; the universal tag numbers below are those X.509 certificates use
(X.690 §8, RFC 5280). -/
def tagBoolean : UInt8 := 0x01
/-- INTEGER. -/
def tagInteger : UInt8 := 0x02
/-- BIT STRING. -/
def tagBitString : UInt8 := 0x03
/-- OCTET STRING. -/
def tagOctetString : UInt8 := 0x04
/-- OBJECT IDENTIFIER. -/
def tagOID : UInt8 := 0x06
/-- SEQUENCE / SEQUENCE OF (always constructed). -/
def tagSequence : UInt8 := 0x10
/-- SET / SET OF (always constructed). -/
def tagSet : UInt8 := 0x11

/-! ## Length -/

/-- Decode the long-form length octets: `n` octets, big-endian. Folds the
already-sliced octets into a `Nat`. -/
def lengthFromOctets (os : List UInt8) : Nat :=
  os.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Decode an ASN.1 definite length starting at the head of `bs`, returning
`(length, lengthOctetsConsumed)` or `none` on a truncated, reserved or
non-minimal encoding. Short form: one octet `< 0x80`. Long form: `0x80 + k`
then `k` big-endian octets (`1 ≤ k ≤ 4`); `0x80` (indefinite) and `0xff`
(reserved) are rejected, as DER forbids both. The long form is accepted only in
the minimal number of octets (X.690 §10.1): its first octet is not `0x00`, and
the length it encodes is at least `0x80`. -/
def decodeLength (bs : List UInt8) : Option (Nat × Nat) :=
  match bs with
  | [] => none
  | l :: rest =>
    if l < 0x80 then some (l.toNat, 1)
    else
      let k := (l &&& 0x7f).toNat
      if k == 0 || k > 4 then none          -- indefinite (0x80) or too large/reserved
      else if rest.length < k then none      -- truncated length octets
      else
        let os := rest.take k
        let len := lengthFromOctets os
        -- non-minimal: a leading zero octet, or the long form for a length below 0x80
        if os.head? == some 0 || len < 0x80 then none
        else some (len, 1 + k)

/-! ## TLV -/

/-- One decoded TLV triple together with its byte layout, so a parent can walk
to the next field and so the X.509 layer can recover exact spans. -/
structure TLV where
  /-- The decoded identifier. -/
  tag : Tag
  /-- Number of header octets (identifier + length octets). -/
  headerLen : Nat
  /-- Length of the contents (value) octets. -/
  contentLen : Nat
  /-- The contents (value) octets. -/
  content : List UInt8
  deriving Repr, DecidableEq

/-- Total bytes a TLV occupies (header + contents). -/
def TLV.totalLen (t : TLV) : Nat := t.headerLen + t.contentLen

/-- Decode one TLV from the head of `bs`. Returns `none` on a high-tag-number
identifier, a malformed length, an empty buffer, or a length that overruns the
available octets. -/
def decodeTLV (bs : List UInt8) : Option TLV :=
  match bs with
  | [] => none
  | idOctet :: afterId =>
    match decodeTag idOctet with
    | none => none
    | some tag =>
      match decodeLength afterId with
      | none => none
      | some (len, lenOctets) =>
        let body := afterId.drop lenOctets
        if body.length < len then none
        else some { tag := tag, headerLen := 1 + lenOctets,
                    contentLen := len, content := body.take len }

/-- Decode the *sequence of children* of a SEQUENCE/SET body: repeatedly peel a
TLV off the front of `bs`, advancing by `totalLen`, until exhausted. `fuel`
bounds the recursion (one unit per child suffices: each child consumes ≥ 2
octets, but we pass `bs.length` to stay safely total). Returns `none` if any
child fails to decode or a child claims zero forward progress. -/
def decodeChildren : Nat → List UInt8 → Option (List TLV)
  | 0, [] => some []
  | 0, _ :: _ => none                       -- out of fuel with bytes left
  | _ + 1, [] => some []
  | fuel + 1, bs =>
    match decodeTLV bs with
    | none => none
    | some t =>
      let step := t.totalLen
      if step == 0 then none                -- no forward progress (cannot happen: header ≥ 2)
      else
        match decodeChildren fuel (bs.drop step) with
        | none => none
        | some ts => some (t :: ts)

/-- Decode all top-level children of a contents buffer (fuel = `bs.length`). -/
def decodeSeqBody (bs : List UInt8) : Option (List TLV) :=
  decodeChildren bs.length bs

/-! ## OID contents comparison

The X.509 layer recognises fixed OIDs (Ed25519, X25519, the extension OIDs)
and does not decode the dotted-decimal form; it compares the contents octets
directly.
-/

/-- Ed25519 algorithm OID `1.3.101.112` — DER contents octets `2b 65 70`
(RFC 8410 §3). -/
def oidEd25519 : List UInt8 := [0x2b, 0x65, 0x70]

/-- X25519 algorithm OID `1.3.101.110` — DER contents octets `2b 65 6e`
(RFC 8410 §3). The subject key in the RFC 8410 example cert is X25519. -/
def oidX25519 : List UInt8 := [0x2b, 0x65, 0x6e]

/-! ## Known-answer checks (X.690 worked encodings)

The short-form length `0x05` decodes to `(5, 1)`; the long-form two-octet length
`0x82 0x01 0x2c` (the outer length of the RFC 8410 example certificate) decodes
to `(300, 3)`; the indefinite length `0x80` and the non-minimal long forms
`0x81 0x05` and `0x82 0x00 0x80` are rejected. The identifier octet `0x30`
decodes as a constructed universal SEQUENCE, `0x06` as a primitive universal
OBJECT IDENTIFIER, and the high-tag-number octet `0x1f` is rejected. `INTEGER 0`
(`02 01 00`) decodes with header 2 and content `[0]`, a TLV whose length
overruns the buffer is rejected, and the body `INTEGER 0 ‖ INTEGER 1` has two
children.
-/

#kat decodeLength [0x05] == some (5, 1)
#kat decodeLength [0x82, 0x01, 0x2c] == some (300, 3)
#kat decodeLength [0x80] == none
#kat decodeLength [0x81, 0x05] == none
#kat decodeLength [0x82, 0x00, 0x80] == none
#kat decodeTag 0x30 == some { cls := 0, constructed := true, number := 0x10 }
#kat decodeTag 0x06 == some { cls := 0, constructed := false, number := 0x06 }
#kat decodeTag 0x1f == none
#kat decodeTLV [0x02, 0x01, 0x00] ==
  some { tag := { cls := 0, constructed := false, number := 0x02 },
         headerLen := 2, contentLen := 1, content := [0x00] }
#kat decodeTLV [0x02, 0x02, 0x00] == none
#kat (decodeSeqBody [0x02, 0x01, 0x00, 0x02, 0x01, 0x01]).map (·.length) == some 2

end CatCrypt.Crypto.PKI.Der
