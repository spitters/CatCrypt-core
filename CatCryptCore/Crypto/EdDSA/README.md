# EdDSA signatures (RFC 8032)

`CatCryptCore/Crypto/EdDSA/` treats EdDSA,
[RFC 8032](https://www.rfc-editor.org/rfc/rfc8032) and
[Bernstein et al., 2012](https://doi.org/10.1007/s13389-012-0027-1), over a group of prime order.
The random-oracle namespace is `CatCrypt.Crypto.EdDSAROM`.

## What is proved

With both hash functions modelled as random oracles, consider an adaptive adversary with at most
`q₁` queries to the nonce hash, `q₂` queries to the challenge hash and `qS` signing queries. Let
`ε` be its EUF-CMA advantage, `P` the set of secret nonce prefixes and `ℓ` the group order, and
put `ε' = ε − q₁/|P| − qS·(q₂ + 1 + qS)/ℓ`. Then `ε'·(ε'/(q₂ + 1) − 1/ℓ)` is at most the
discrete-logarithm advantage of an explicit reduction that runs the adversary at most twice
([`eddsa_rom_eufcma`](ROMGame.lean)). The model takes the secret scalar and the nonce prefix to be
independent and uniform.

The first step replaces the derived nonces by fresh uniform ones at a cost of `q₁/|P|`
([`eufcmaAdvantage_le_nonceAdvantage`](ROMGame.lean)). The resulting game is the Schnorr
random-oracle game with the public key in the hash input
([`nonceAdvantage_eq`](ROMGame.lean)), to which the forking bound for Schnorr signatures applies.

The bound is instantiated at the prime-order subgroup of Curve25519 with 256-bit prefixes and an
adversary with one query of each kind ([`eddsa_rom_eufcma_witness`](ROMGameWitness.lean)).

Independently of any oracle model, two responses `r + e₁·sk` and `r + e₂·sk` with `e₁ ≠ e₂`
determine the secret key `sk` ([`eddsa_extract_sk`](Security.lean)).
