# SIV and counter mode

The counter-mode and synthetic-IV (SIV) files of `CatCryptCore/Crypto/Constructions/` prove the
security of these encryption and authenticated-encryption schemes over abstract pseudorandom
functions. Each computational term is the advantage of an explicit reduction. Below,
`q` bounds the number of queries and `ℓ` the number of blocks of a message.

## Counter mode

Let the IVs be uniform in `N`, let the `j`-th counter block determine the IV, and let the counter
blocks of one IV be distinct. Then CTR with a random IV is indistinguishable from uniform
ciphertexts up to the PRF advantage of the block function plus `ℓ² q (q - 1) / 2 / |N|`
([`ctr_ror_bound`](CTRINDCPA.lean)). This is the CTR bound of Bellare, Desai, Jokipii and Rogaway
(FOCS 1997). Over a permutation on blocks `B`, the PRP advantage and
`q ℓ (q ℓ - 1) / 2 / |B|` replace the PRF term
([`ctr_ror_bound_prp`](CTRINDCPA.lean)). When the counter blocks depend on a context chosen by the
adversary, and each block occurs for at most `m` IVs at a given position, the overlap term is
multiplied by `m` ([`ctr_ctx_ror_bound`](CTRINDCPA.lean)). For nonce-based CTR, where a repeated
nonce is refused, the real-or-random advantage equals the PRF advantage of the reduction
([`ctrn_ror_advantage_eq`](CTRINDCPA.lean)).

## SIV privacy under nonce misuse

SIV, after P. Rogaway and T. Shrimpton (EUROCRYPT 2006) and specified in RFC 5297, derives the IV
from the header and the message with one PRF and encrypts in counter mode under another. Against
adversaries that may repeat queries and headers, its ciphertexts are indistinguishable from uniform
ones, repeated on repeated queries, up to the two PRF advantages plus `ℓ² q (q - 1) / 2 / |N|`
([`siv_mrae_bound`](SIVMRAE.lean)), under the two counter-block hypotheses above. A form over a
permutation is proved with the switching term ([`siv_mrae_bound_prp`](SIVMRAE.lean)).

The nonce-based form with keys derived per nonce is that of AES-GCM-SIV in RFC 8452, stated over
abstract primitives. Assume an `ε`-almost-universal tag hash, counter blocks disjoint from the tag
inputs, distinct within a tag and shared by at most `m` tags at a position. The advantage is at most
the PRF advantage of the key derivation, plus that of the block function with one key per nonce,
plus `q (q - 1) / 2 · ε`, plus `m ℓ² q (q - 1) / 2 / |B|`
([`nsiv_mrae_bound`](SIVMRAENonce.lean)). A second form takes an almost-Δ-universal hash, as
POLYVAL is used in RFC 8452 ([`nsiv_mrae_bound_delta`](SIVMRAENonce.lean)).

## Ciphertext integrity

With a header built injectively from nonce and associated data, forging a ciphertext with at most
`q_d` decryption queries succeeds with advantage at most the PRF advantage of the IV function plus
`q_d / |N|` ([`siv_intctxt_bound`](SIVIntCtxt.lean)). The same holds for the encryption truncated
to a length in octets ([`siv_octet_intctxt_bound`](SIVIntCtxt.lean)).

## Concrete parameters

On 128-bit blocks, with counter blocks `s + j`, `2 ^ 40` queries and messages of at most `2 ^ 16`
blocks, the statistical terms of the SIV privacy bounds are below `1`, both over two PRFs
([`siv_mrae_bound_witness`](SIVWitness.lean)) and with a permutation for the encryption
([`siv_mrae_bound_prp_witness`](SIVWitness.lean)). The nonce-based bound holds at the identity hash
with the counter blocks kept apart from the tag inputs, with remainder `0`
([`nsiv_mrae_bound_witness`](SIVWitness.lean)), and ciphertext integrity holds with remainder
`2 ^ 40 / 2 ^ 128` for `2 ^ 40` decryption queries ([`siv_intctxt_bound_witness`](SIVWitness.lean)).
