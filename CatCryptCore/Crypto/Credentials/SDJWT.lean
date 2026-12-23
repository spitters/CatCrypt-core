/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Credentials.SaltedDigest

/-!
# SD-JWT as a credential of salted digests

Selective Disclosure for JSON Web Tokens (RFC 9901) as an instance of the salted-digest
credential record `CatCrypt.Crypto.Credentials.SaltedDigest.BoundScheme`. A disclosure is a
triple (salt, claim name, claim value); its digest is the base64url encoding of the hash of the
base64url encoding of the JSON array of the triple. The issuer-signed JWT is a JWS of the issuer
over a payload that carries the holder key (`cnf`) and the array `_sd` of digests. The
key-binding JWT is a JWS of the holder over the nonce, the audience and `sd_hash`.

The hash is a keyed family standing for SHA-256, with a uniform key given to the adversary. The
encodings of disclosures and digests are injective parameters (a codec of the hash family); the
JSON encodings of the two JWT payloads are part of the two signature schemes.

## Main definitions

* `Params` — the hash family, the disclosure and digest encodings, the issuer JWS and the
  key-binding JWS
* `Params.toBoundScheme` — the salted-digest credential scheme of SD-JWT

## Main results

* `forgeAdvantage_le` — an accepted presentation of a claim never issued to the holder key
  is an EUF-CMA forgery of the issuer JWS or a collision of the disclosure digest
* `bindAdvantage_le` — an accepted key-binding JWT on a fresh (nonce, audience, `sd_hash`)
  is an EUF-CMA forgery of the holder JWS
* `hideGame_le` — in the random-oracle model, the digest of an undisclosed claim hides it up
  to `2 * (q / |Salt|)` for `q` oracle queries

## References

* RFC 9901, Selective Disclosure for JSON Web Tokens, §4.2 (disclosures and digests), §4.3
  (key binding)
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Credentials.SDJWT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.Credentials.SaltedDigest
open scoped ENNReal

/-- The parameters of SD-JWT over salts `Salt`, claim names `Name`, claim values `Val` and
encoded digests `Dig`; holder keys `HPK` and key-binding challenges (nonce `Nonce`, audience
`Aud`, `sd_hash` value `SdHash`). -/
structure Params (Salt Name Val Dig Nonce Aud SdHash HPK HSK HSig PK SK Sig : Type) where
  /-- The keyed hash family standing for SHA-256. -/
  H : HashScheme
  /-- The base64url encoding of the JSON array `[salt, name, value]` of a disclosure. -/
  disclosure : Salt × (Name × Val) ↪ H.Input
  /-- The base64url encoding of a hash value, the digest in the array `_sd`. -/
  digestEnc : H.Output ↪ Dig
  /-- The issuer JWS over the payload with the holder key `cnf` and the array `_sd`. -/
  issuerJWS : SigScheme (HPK × List Dig) PK SK Sig
  /-- The JWS of the key-binding JWT over the nonce, the audience and `sd_hash`. -/
  kbJWS : SigScheme (Nonce × Aud × SdHash) HPK HSK HSig

variable {Salt Name Val Dig Nonce Aud SdHash HPK HSK HSig PK SK Sig : Type}

/-- The salted-digest credential scheme of SD-JWT: salted attributes are disclosures, the
digest is the encoded hash of the encoded disclosure, the issuer signs the holder key with the
digest array, and the holder signs the key-binding challenge. -/
def Params.toBoundScheme (P : Params Salt Name Val Dig Nonce Aud SdHash HPK HSK HSig PK SK Sig) :
    BoundScheme Salt (Name × Val) Dig (Nonce × Aud × SdHash) HPK HSK HSig PK SK Sig where
  H := P.H
  dig := ⟨P.disclosure, P.digestEnc⟩
  issuer := P.issuerJWS
  holder := P.kbJWS

variable (P : Params Salt Name Val Dig Nonce Aud SdHash HPK HSK HSig PK SK Sig)
variable [DecidableEq Salt] [DecidableEq Name] [DecidableEq Val] [DecidableEq Dig]
  [Inhabited Salt] [Inhabited Name] [Inhabited Val]

/-- **Unforgeability of SD-JWT.** The probability that the verifier accepts a presentation that
discloses a claim never issued to the presented holder key is at most the EUF-CMA advantage of
`forgeRed` against the issuer JWS plus the collision-search advantage of `collRed` against
the hash family. -/
theorem forgeAdvantage_le [DecidableEq HPK] (A : ForgeAdversary P.toBoundScheme.toScheme) :
    forgeAdvantage P.toBoundScheme.toScheme A ≤
      eufcmaAdvantage P.issuerJWS (forgeRed P.toBoundScheme.toScheme A) +
        CR_Search_Advantage P.H (collRed P.toBoundScheme.toScheme A) :=
  SaltedDigest.forgeAdvantage_le _ A

omit [DecidableEq Salt] [DecidableEq Name] [DecidableEq Val] [Inhabited Salt] [Inhabited Name]
  [Inhabited Val] in
/-- **Key binding of SD-JWT.** The probability that the verifier accepts a presentation for the
honest holder whose key-binding JWT verifies on a challenge never sent to the holder is at most
the EUF-CMA advantage of `bindRed` against the key-binding JWS. -/
theorem bindAdvantage_le [DecidableEq HPK] [DecidableEq Nonce] [DecidableEq Aud]
    [DecidableEq SdHash] (A : BindAdversary P.toBoundScheme) :
    bindAdvantage P.toBoundScheme A ≤ eufcmaAdvantage P.kbJWS (bindRed P.toBoundScheme A) :=
  SaltedDigest.bindAdvantage_le _ A

omit [DecidableEq Dig] [Inhabited Salt] [Inhabited Name] [Inhabited Val] in
/-- **Disclosure privacy of SD-JWT** in the random-oracle model: for an adversary with at most
`q` oracle queries on disclosures, the games that digest an undisclosed claim `c₀` or `c₁`
under a uniform salt differ by at most `2 * (q / |Salt|)`. -/
theorem hideGame_le [Fintype Salt] [Nonempty Salt] [Fintype Dig] [Nonempty Dig]
    (A : HideAdversary Salt (Name × Val) Dig) (q : ℕ) (hA : ∀ d, (A d).IsQueryBound q)
    (c₀ c₁ : Name × Val) :
    hideGame A c₀ true ≤ hideGame A c₁ true + 2 * (q / Fintype.card Salt) :=
  SaltedDigest.hideGame_le A q hA c₀ c₁

end CatCrypt.Crypto.Credentials.SDJWT
