/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Credentials.SaltedDigest

/-!
# W3C verifiable credentials in JWT form as salted-digest credentials

The W3C Verifiable Credentials Data Model 2.0 secured as a JWT (VC-JOSE-COSE) with selective
disclosure (the SD-JWT VC profile) as an instance of the salted-digest credential record
`CatCrypt.Crypto.Credentials.SaltedDigest.BoundScheme`. The members of `credentialSubject` are
the claims. A disclosure is a triple (salt, claim name, claim value); its digest is the encoding
of the hash of the encoding of the disclosure. The credential is a JWS of the issuer over a
payload that carries the holder key (`cnf`) and the array `_sd` of digests. The presentation
carries a key-binding JWS of the holder over the nonce, the audience and `sd_hash`.

The hash is a keyed family standing for the digest algorithm of the credential, with a uniform
key given to the adversary. The encodings of disclosures and digests are injective parameters (a
codec of the hash family); the JSON encodings of the two JWT payloads are part of the two
signature schemes.

## Main definitions

* `Claim` — a member of `credentialSubject`, a claim name with its value
* `Params` — the hash family, the disclosure and digest encodings, the issuer JWS and the
  key-binding JWS
* `Params.toBoundScheme` — the salted-digest credential scheme of the verifiable credential

## Main results

* `forgeAdvantage_le` — an accepted presentation of a claim never issued to the holder key
  is an EUF-CMA forgery of the issuer JWS or a collision of the disclosure digest
* `bindAdvantage_le` — an accepted key-binding JWT on a fresh (nonce, audience, `sd_hash`)
  is an EUF-CMA forgery of the holder JWS
* `hideGame_le` — in the random-oracle model, the digest of an undisclosed claim hides it up
  to `2 * (q / |Salt|)` for `q` oracle queries

## References

* W3C, Verifiable Credentials Data Model v2.0, https://www.w3.org/TR/vc-data-model-2.0/
* W3C, Securing Verifiable Credentials using JOSE and COSE (VC-JOSE-COSE),
  https://www.w3.org/TR/vc-jose-cose/
* IETF, SD-JWT-based Verifiable Credentials (draft-ietf-oauth-sd-jwt-vc)
* RFC 9901, Selective Disclosure for JSON Web Tokens
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Credentials.VC

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.Credentials.SaltedDigest
open scoped ENNReal

/-- A member of `credentialSubject`: a claim name with its value. -/
abbrev Claim (Name Val : Type) : Type := Name × Val

/-- The parameters of a verifiable credential in JWT form over salts `Salt`, claim names
`Name`, claim values `Val` and encoded digests `Dig`; holder keys `HPK` and key-binding
challenges (nonce `Nonce`, audience `Aud`, `sd_hash` value `SdHash`). -/
structure Params (Salt Name Val Dig Nonce Aud SdHash HPK HSK HSig PK SK Sig : Type) where
  /-- The keyed hash family of the digest algorithm. -/
  H : HashScheme
  /-- The encoding of a disclosure `[salt, name, value]` of a `credentialSubject` claim. -/
  disclosure : Salt × Claim Name Val ↪ H.Input
  /-- The encoding of a hash value as a digest in the array `_sd`. -/
  digestEnc : H.Output ↪ Dig
  /-- The issuer JWS over the payload with the holder key `cnf` and the array `_sd`. -/
  issuerJWS : SigScheme (HPK × List Dig) PK SK Sig
  /-- The JWS of the key-binding JWT over the nonce, the audience and `sd_hash`. -/
  kbJWS : SigScheme (Nonce × Aud × SdHash) HPK HSK HSig

variable {Salt Name Val Dig Nonce Aud SdHash HPK HSK HSig PK SK Sig : Type}

/-- The salted-digest credential scheme of a verifiable credential: salted attributes are
disclosures of subject claims, the issuer signs the holder key with the digest array, and the
holder signs the key-binding challenge. -/
def Params.toBoundScheme (P : Params Salt Name Val Dig Nonce Aud SdHash HPK HSK HSig PK SK Sig) :
    BoundScheme Salt (Claim Name Val) Dig (Nonce × Aud × SdHash) HPK HSK HSig PK SK Sig where
  H := P.H
  dig := ⟨P.disclosure, P.digestEnc⟩
  issuer := P.issuerJWS
  holder := P.kbJWS

variable (P : Params Salt Name Val Dig Nonce Aud SdHash HPK HSK HSig PK SK Sig)
variable [DecidableEq Salt] [DecidableEq Name] [DecidableEq Val] [DecidableEq Dig]
  [Inhabited Salt] [Inhabited Name] [Inhabited Val]

/-- **Unforgeability of the verifiable credential.** The probability that the verifier accepts a
presentation that discloses a claim never issued to the presented holder key is at most the
EUF-CMA advantage of `forgeRed` against the issuer JWS plus the collision-search advantage of
`collRed` against the hash family. -/
theorem forgeAdvantage_le [DecidableEq HPK] (A : ForgeAdversary P.toBoundScheme.toScheme) :
    forgeAdvantage P.toBoundScheme.toScheme A ≤
      eufcmaAdvantage P.issuerJWS (forgeRed P.toBoundScheme.toScheme A) +
        CR_Search_Advantage P.H (collRed P.toBoundScheme.toScheme A) :=
  SaltedDigest.forgeAdvantage_le _ A

omit [DecidableEq Salt] [DecidableEq Name] [DecidableEq Val] [Inhabited Salt] [Inhabited Name]
  [Inhabited Val] in
/-- **Binding of the verifiable credential to its holder.** The probability that the verifier
accepts a presentation for the honest holder whose key-binding JWT verifies on a challenge never
sent to the holder is at most the EUF-CMA advantage of `bindRed` against the key-binding JWS. -/
theorem bindAdvantage_le [DecidableEq HPK] [DecidableEq Nonce] [DecidableEq Aud]
    [DecidableEq SdHash] (A : BindAdversary P.toBoundScheme) :
    bindAdvantage P.toBoundScheme A ≤ eufcmaAdvantage P.kbJWS (bindRed P.toBoundScheme A) :=
  SaltedDigest.bindAdvantage_le _ A

omit [DecidableEq Dig] [Inhabited Salt] [Inhabited Name] [Inhabited Val] in
/-- **Hiding of undisclosed claims** in the random-oracle model: for an adversary with at most
`q` oracle queries on disclosures, the games that digest an undisclosed claim `c₀` or `c₁`
under a uniform salt differ by at most `2 * (q / |Salt|)`. -/
theorem hideGame_le [Fintype Salt] [Nonempty Salt] [Fintype Dig] [Nonempty Dig]
    (A : HideAdversary Salt (Claim Name Val) Dig) (q : ℕ) (hA : ∀ d, (A d).IsQueryBound q)
    (c₀ c₁ : Claim Name Val) :
    hideGame A c₀ true ≤ hideGame A c₁ true + 2 * (q / Fintype.card Salt) :=
  SaltedDigest.hideGame_le A q hA c₀ c₁

end CatCrypt.Crypto.Credentials.VC
