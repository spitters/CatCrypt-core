# ACME: certificate issuance (RFC 8555)

`CatCryptCore/Crypto/ACME/` models certificate issuance of the Automatic Certificate Management
Environment, [RFC 8555](https://www.rfc-editor.org/rfc/rfc8555): requests signed with an account
key (§6.2), finalize requests under an existing authorization (§7.4) and challenge tokens that
reach only the controller of the domain. The adversary controls no domain, sees both public keys,
the account signatures and certificates of honest orders, and may send finalize requests claiming
the honest account and orders from its own accounts. Certificates are public. The namespace is
`CatCrypt.Crypto.ACME`.

## What is proved

For a CA signature scheme with heap-independent key generation, any account signature scheme and
every adversary that makes at most `q` order queries, the probability of a certificate that
verifies under the CA key for a domain and key the domain controller never ordered is at most the
EUF-CMA advantage of the explicit reduction `acmeCAReduction` against the CA scheme, plus the
EUF-CMA advantage of the explicit reduction `acmeAcctReduction` against the account scheme,
plus `q / |T|` for tokens in `T` ([`acme_end_to_end`](FullSecurity.lean),
[`acme_forge_advantage_le`](Reduction.lean)).

Every distinguisher separates the relying party that accepts every certificate verifying under
the CA key from the ideal one that accepts only ordered certificates by at most the forgery
advantage ([`acme_verify_advantage_le`](Security.lean)). Under the hypotheses of the forgery
bound and a heap-independent experiment, the real relying party UC-emulates the ideal one with
the adversary as simulator and that bound at the environment's distinguisher
([`acmeUCFromGameC`](FullSecurity.lean)).

With ECDSA P-256 and SHA-256 (ES256, which RFC 8555 §6.2 requires) as both signature schemes,
128-bit tokens and an adversary with one order query, the bound holds with remainder
`1 / 2 ^ 128` ([`acme_end_to_end_witness`](FullSecurityWitness.lean)).
