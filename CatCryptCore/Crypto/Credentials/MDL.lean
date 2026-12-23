/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Credentials.SaltedDigest

/-!
# The mobile driving licence as a credential of salted digests

The mobile driving licence of ISO/IEC 18013-5 as an instance of the salted-digest credential
record `CatCrypt.Crypto.Credentials.SaltedDigest.BoundScheme`. An `IssuerSignedItem` is a
quadruple (`digestID`, `random`, `elementIdentifier`, `elementValue`); its `random` is the
salt and the other three fields are the salted attribute. The mobile security object (MSO) is
signed by the issuer with `COSE_Sign1` over the device key and the value digests. Device
authentication is a `deviceSignature` of the device key over the `SessionTranscript`.

The hash is a keyed family standing for the digest algorithm of the MSO, with a uniform key
given to the adversary. The CBOR encoding of an `IssuerSignedItem` and the encoding of hash
values as digests are injective parameters (a codec of the hash family); the CBOR encodings of
the MSO and of `DeviceAuthentication` are part of the two signature schemes.

## Main definitions

* `Params` — the hash family, the item and digest encodings, the issuer `COSE_Sign1` and the
  device signature
* `Params.toBoundScheme` — the salted-digest credential scheme of the mDL

## Main results

* `forgeAdvantage_le` — an accepted presentation of a data element never issued to the
  device key is an EUF-CMA forgery of the issuer signature or a collision of the value digest
* `bindAdvantage_le` — an accepted device signature on a fresh session transcript is an
  EUF-CMA forgery of the device signature scheme
* `hideGame_le` — in the random-oracle model, the digest of an undisclosed data element
  hides it up to `2 * (q / |Random|)` for `q` oracle queries

## References

* ISO/IEC 18013-5:2021, mobile driving licence, §9.1.2 (mobile security object), §9.1.3 (mdoc
  authentication)
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Credentials.MDL

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.Credentials.SaltedDigest
open scoped ENNReal

/-- The data element of an `IssuerSignedItem` without its salt: the `digestID`, the
`elementIdentifier` and the `elementValue`. -/
abbrev Element (DigestID ElemId ElemVal : Type) : Type := DigestID × ElemId × ElemVal

/-- The parameters of the mDL over `digestID` values `DigestID`, `random` values `Rand`,
element identifiers `ElemId`, element values `ElemVal`, encoded digests `Dig` and session
transcripts `Transcript`; device keys `DPK`. -/
structure Params (DigestID Rand ElemId ElemVal Dig Transcript DPK DSK DSig PK SK Sig : Type) where
  /-- The keyed hash family of the value digests. -/
  H : HashScheme
  /-- The CBOR encoding of the `IssuerSignedItem` with the given `random` and data element. -/
  item : Rand × Element DigestID ElemId ElemVal ↪ H.Input
  /-- The encoding of a hash value as a value digest of the MSO. -/
  digestEnc : H.Output ↪ Dig
  /-- The issuer `COSE_Sign1` over the MSO with the device key and the value digests. -/
  issuerSign1 : SigScheme (DPK × List Dig) PK SK Sig
  /-- The device signature over the `SessionTranscript`. -/
  deviceSig : SigScheme Transcript DPK DSK DSig

variable {DigestID Rand ElemId ElemVal Dig Transcript DPK DSK DSig PK SK Sig : Type}

/-- The salted-digest credential scheme of the mDL: salted attributes are issuer-signed items
with `random` as the salt, the issuer signs the device key with the value digests, and the
device signs the session transcript. -/
def Params.toBoundScheme
    (P : Params DigestID Rand ElemId ElemVal Dig Transcript DPK DSK DSig PK SK Sig) :
    BoundScheme Rand (Element DigestID ElemId ElemVal) Dig Transcript DPK DSK DSig PK SK Sig where
  H := P.H
  dig := ⟨P.item, P.digestEnc⟩
  issuer := P.issuerSign1
  holder := P.deviceSig

variable (P : Params DigestID Rand ElemId ElemVal Dig Transcript DPK DSK DSig PK SK Sig)
variable [DecidableEq Rand] [DecidableEq DigestID] [DecidableEq ElemId] [DecidableEq ElemVal]
  [DecidableEq Dig] [Inhabited Rand] [Inhabited DigestID] [Inhabited ElemId] [Inhabited ElemVal]

/-- **Unforgeability of the mDL.** The probability that the verifier accepts a presentation that
discloses a data element never issued to the presented device key is at most the EUF-CMA
advantage of `forgeRed` against the issuer `COSE_Sign1` plus the collision-search advantage
of `collRed` against the hash family. -/
theorem forgeAdvantage_le [DecidableEq DPK] (A : ForgeAdversary P.toBoundScheme.toScheme) :
    forgeAdvantage P.toBoundScheme.toScheme A ≤
      eufcmaAdvantage P.issuerSign1 (forgeRed P.toBoundScheme.toScheme A) +
        CR_Search_Advantage P.H (collRed P.toBoundScheme.toScheme A) :=
  SaltedDigest.forgeAdvantage_le _ A

omit [DecidableEq Rand] [DecidableEq DigestID] [DecidableEq ElemId] [DecidableEq ElemVal]
  [Inhabited Rand] [Inhabited DigestID] [Inhabited ElemId] [Inhabited ElemVal] in
/-- **Device binding of the mDL.** The probability that the verifier accepts a presentation for
the honest device whose device signature verifies on a session transcript never sent to the
device is at most the EUF-CMA advantage of `bindRed` against the device signature scheme. -/
theorem bindAdvantage_le [DecidableEq DPK] [DecidableEq Transcript]
    (A : BindAdversary P.toBoundScheme) :
    bindAdvantage P.toBoundScheme A ≤ eufcmaAdvantage P.deviceSig (bindRed P.toBoundScheme A) :=
  SaltedDigest.bindAdvantage_le _ A

omit [DecidableEq Dig] [Inhabited Rand] [Inhabited DigestID] [Inhabited ElemId]
  [Inhabited ElemVal] in
/-- **Disclosure privacy of the mDL** in the random-oracle model: for an adversary with at most
`q` oracle queries on issuer-signed items, the games that digest an undisclosed data element
`e₀` or `e₁` under a uniform `random` differ by at most `2 * (q / |Rand|)`. -/
theorem hideGame_le [Fintype Rand] [Nonempty Rand] [Fintype Dig] [Nonempty Dig]
    (A : HideAdversary Rand (Element DigestID ElemId ElemVal) Dig) (q : ℕ)
    (hA : ∀ d, (A d).IsQueryBound q) (e₀ e₁ : Element DigestID ElemId ElemVal) :
    hideGame A e₀ true ≤ hideGame A e₁ true + 2 * (q / Fintype.card Rand) :=
  SaltedDigest.hideGame_le A q hA e₀ e₁

end CatCrypt.Crypto.Credentials.MDL
