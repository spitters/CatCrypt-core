/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ACME.Scheme
public import CatCryptCore.Crypto.Advantage
public import CatCryptCore.Crypto.VerifierPair

/-!
# ACME Relying-Party Games (RFC 8555)

Fidelity: RFC 8555 issuance with account-signed requests, per-account domain
authorizations and challenge tokens that reach only the domain controller.
Certificate privacy is not modeled (certificates are public).

The security notion is unforgeability: an adversary that controls no domain
does not obtain a certificate for a `(domain, key)` that the domain controller
did not order (`Scheme.acmeForgeGame`). The relying party that accepts every
certificate verifying under the CA key (`acmeVerifyReal`) and the ideal one
that accepts only ordered certificates (`acmeVerifyIdeal`) differ only on a
forgery, so the advantage of every distinguisher on the pair is at most the
forgery advantage (`acme_verify_advantage_le`). `Reduction.lean` bounds the
forgery advantage by the EUF-CMA advantages of two explicit reductions and the
token-guessing term; `FullSecurity.lean` registers the pair through
`GameAdvBoundC` and states concrete UC security.

## References

* RFC 8555 — Automatic Certificate Management Environment (ACME)
* Bhargavan, Bichhawat, Hosseyni, Kuchta, Lipp, Maffei —
  DY* analysis of ACME, CCS 2021
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ACME.Security

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.ACME.Scheme
open scoped ENNReal

variable {D K T CPK CSK Cert APK ASK ASig : Type}
  [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq D] [DecidableEq K]

/-- **ACME relying-party games, per distinguisher**: the advantage of `D'` on
    the real and the ideal relying party is at most the forgery advantage of
    `A`, since the two decisions differ only on a forgery. -/
theorem acme_verify_advantage_le (ca : SigScheme (D × K) CPK CSK Cert)
    (acct : SigScheme (D × K) APK ASK ASig) (A : ACMEAdversary D K T CPK APK ASig Cert)
    (D' : Bool → SPComp Bool) :
    AdvantageA (acmeVerifyReal ca acct A ()) (acmeVerifyIdeal ca acct A ()) D' ≤
      acmeForgeAdvantage ca acct A :=
  VerifierPair.advantageA_le_prTrue_win _ _ _ _
    (fun r => by cases acmeCertAccept ca r <;> cases acmeIssued r <;> simp) D'

end CatCrypt.Crypto.ACME.Security
