/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Advantage
public import CatCryptCore.Crypto.CryptoWord

/-!
# Privacy Pass Dependencies (RFC 9576-9578)

Privacy Pass (RFC 9576-9578) enables private token issuance using
a VOPRF (Verifiable Oblivious PRF). This file defines the abstract
protocol parameters.

## Protocol Overview

1. **Issuance**: Client blinds a token, issuer evaluates with key, client unblinds.
2. **Redemption**: Client presents token, issuer verifies.
3. **Unlinkability**: Issuer cannot link redeemed tokens to issuance sessions.

## Main definitions

* `PrivacyPassParams` -- abstract protocol parameters

## References

* RFC 9576 -- The Privacy Pass Architecture
* RFC 9577 -- The Privacy Pass HTTP Authentication Scheme
* RFC 9578 -- Privacy Pass Issuance Protocols
* RFC 9497 -- Oblivious Pseudorandom Functions Using Prime-Order Groups

-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PrivacyPass

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto

/-! ## Privacy Pass Parameters -/

/-- Abstract parameters for the Privacy Pass VOPRF-based issuance mode.

    The protocol uses an Oblivious PRF:
    - Client blinds token with nonce, issuer evaluates blind token, client unblinds
    - Correctness: unblind(evaluate(blind(t))) verifies
    - Security: blinded tokens reveal nothing (OPRF property) -/
structure PrivacyPassParams where
  /-- Token type (client-side token value) -/
  Token : Type
  /-- Blinded token type (transmitted to issuer) -/
  BlindedToken : Type
  /-- Issuer key type -/
  Key : Type
  /-- Client nonce / blinding randomness -/
  Nonce : Type
  /-- Client blinds a token with a nonce -/
  blind : Nonce → Token → BlindedToken
  /-- Issuer evaluates blinded token with key -/
  evaluate : Key → BlindedToken → BlindedToken
  /-- Client unblinds evaluated token -/
  unblind : Nonce → BlindedToken → Token
  /-- Issuer verifies a redeemed token -/
  verify : Key → Token → Bool
  /-- Correctness: unblind-evaluate-blind round-trip verifies -/
  correctness : ∀ (k : Key) (n : Nonce) (t : Token),
    verify k (unblind n (evaluate k (blind n t))) = true
  /-- Type class instances -/
  [decToken : DecidableEq Token]
  [decBlindedToken : DecidableEq BlindedToken]
  [decKey : DecidableEq Key]
  [decNonce : DecidableEq Nonce]
  [inhabToken : Inhabited Token]
  [inhabKey : Inhabited Key]
  [inhabNonce : Inhabited Nonce]
  [finToken : Fintype Token]
  [finKey : Fintype Key]
  [finNonce : Fintype Nonce]
  [neToken : Nonempty Token]
  [neKey : Nonempty Key]
  [neNonce : Nonempty Nonce]

attribute [instance] PrivacyPassParams.decToken PrivacyPassParams.decBlindedToken
  PrivacyPassParams.decKey PrivacyPassParams.decNonce
  PrivacyPassParams.inhabToken PrivacyPassParams.inhabKey PrivacyPassParams.inhabNonce
  PrivacyPassParams.finToken PrivacyPassParams.finKey PrivacyPassParams.finNonce
  PrivacyPassParams.neToken PrivacyPassParams.neKey PrivacyPassParams.neNonce

end CatCrypt.Crypto.PrivacyPass
