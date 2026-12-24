/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PrivacyPass.Dependencies
public import CatCryptCore.Crypto.UC
public import CatCryptCore.Crypto.UCDSL

/-!
# Privacy Pass Issuance and Redemption Protocol

This file defines the Privacy Pass VOPRF-based issuance and redemption
protocol (RFC 9578, Type 1: private verification) and its token game.

## Protocol Flow

### Issuance
1. Client chooses nonce `n`, blinds token `t` to get `blind(n, t)`
2. Client sends `blind(n, t)` to issuer
3. Issuer computes `evaluate(k, blind(n, t))` and returns it
4. Client unblinds: `token = unblind(n, evaluate(k, blind(n, t)))`

### Redemption
1. Client sends token to origin server
2. Origin server verifies via issuer: `verify(k, token)`

## Main definitions

* `issue`, `redeem`: token issuance through the VOPRF and redemption
* `pp_game_real`: the issuance run, returning the blinded token and the issued token; the
  protocol run of the Privacy Pass choreographies

## Main results

* `issue_correct`: an issued token verifies
* `pp_game_real_isPure`: the issuance run has no heap effect

The unlinkability theorem of Privacy Pass is core
`CatCrypt.Crypto.PrivacyPass.Unlinkability.unlinkAdvantage_eq_zero`
(`CatCryptCore/Crypto/PrivacyPass/Unlinkability.lean`), at a key chosen by the adversary.

## References

* RFC 9578 -- Privacy Pass Issuance Protocols, Section 5 (Type 1)
* [Davidson et al. -- Privacy Pass: Bypassing Internet Challenges
  Anonymously, PoPETS 2018]

-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PrivacyPass.Scheme

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.PrivacyPass

/-! ## Issuance Protocol -/

/-- Privacy Pass issuance: client blinds, issuer evaluates, client unblinds.

    Returns a valid token via the VOPRF protocol. The token is
    unlinkable to the issuance session by the OPRF property. -/
noncomputable def issue (P : PrivacyPassParams)
    (k : P.Key) (n : P.Nonce) (t : P.Token) : P.Token :=
  P.unblind n (P.evaluate k (P.blind n t))

/-- Privacy Pass redemption: verify a token using the issuer key. -/
def redeem (P : PrivacyPassParams) (k : P.Key) (t : P.Token) : Bool :=
  P.verify k t

/-- Issuance correctness: issued tokens always verify.

    This follows directly from the VOPRF correctness property. -/
theorem issue_correct (P : PrivacyPassParams)
    (k : P.Key) (n : P.Nonce) (t : P.Token) :
    redeem P k (issue P k n t) = true := by
  simp [issue, redeem, P.correctness]

/-! ## Real Protocol -/

/-- Privacy Pass real game: VOPRF token correlated with issuance.

    Given (nonce, token seed):
    1. Compute blinded token: `blind(n, t)`
    2. Issue via VOPRF: `issue(k, n, t) = unblind(n, evaluate(k, blind(n, t)))`
    3. Output `(blindedToken, issuedToken)` — correlated pair -/
noncomputable def pp_game_real (P : PrivacyPassParams) (k : P.Key) :
    P.Nonce × P.Token → SPComp (P.BlindedToken × P.Token) :=
  fun ⟨n, t⟩ => SPComp.pure (P.blind n t, issue P k n t)

/-! ## IsPure Properties -/

/-- Real game is pure (no heap effects). -/
theorem pp_game_real_isPure (P : PrivacyPassParams) (k : P.Key) (x : P.Nonce × P.Token) :
    SPComp.IsPure (pp_game_real P k x) :=
  SPComp.pure_isPure _

end CatCrypt.Crypto.PrivacyPass.Scheme
