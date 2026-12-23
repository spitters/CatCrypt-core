# The ideal permutation model: Even-Mansour, sponge and duplex

`CatCryptCore/Crypto/IdealModels/` gives the adversary forward and inverse access to a uniformly
random permutation and bounds constructions built on it. All bounds are information-theoretic. The
namespace is `CatCrypt.Crypto.IdealModels`.

## The ideal permutation

A lazily sampled permutation, which draws each new value without replacement, gives every adversary
the output distribution of a permutation sampled in advance
([`lazyPermGame_eq_idealPermGame`](IdealPermutation.lean)). The equality follows from a criterion
for lazy and eager oracles ([`run_lazy_eq_eager`](LazyEager.lean)). With at most `q` forward
queries, a random permutation and a random function on a set `B` are told apart with advantage at
most `q (q - 1) / 2 / |B|` ([`rf_idealPerm_advantage_le`](IdealPermutation.lean)).

## Even-Mansour

The single-key cipher `x ↦ π (x + k) + k` over a finite additive group `B`, after S. Even and
Y. Mansour (*A construction of a cipher from a single pseudorandom permutation*, Journal of
Cryptology 10, 1997), is indistinguishable from an independent random permutation with advantage at
most `2 q_E q_P / |B|` for `q_E` queries to the cipher and `q_P` queries to `π`
([`emAdvantage_le`](EvenMansour.lean)).

## Sponge and duplex

The sponge and duplex constructions are those of G. Bertoni, J. Daemen, M. Peeters and
G. Van Assche, over a state `R × C` of rate and capacity. Messages are nonempty lists of rate
blocks, `σ` is the total number of blocks queried to the construction and `p` the number of
permutation queries. Write `ε(σ) = σ (σ - 1) / 2 / |R × C| + σ (σ + 1) / 2 / |C|`.

A sponge over a secret random permutation is a random function on messages up to `ε(σ)`
([`spongePRF_advantage_le`](SpongePRF.lean)). When every capacity value is its own inverse, as
under XOR, and the permutation is public, the inner-keyed sponge with a capacity-sized key is a PRF
up to `2 σ p / |C| + ε(σ)` ([`iksAdvantage_le`](KeyedSponge.lean)). The keyed duplex is
indistinguishable from an ideal duplex up to the same bound, with `σ` the number of absorb calls
([`kdAdvantage_le`](KeyedDuplex.lean)).

For the unkeyed sponge hash with `p` permutation queries and messages of at most `ℓ` blocks, let
`b(k, q) = (|R| q² + |C| (q (q + 1) / 2 + k q)) / (|R × C| - q)`. A collision is found with
probability at most `b(0, p + 2ℓ)` ([`crGame_le`](SpongeCollision.lean)), and a preimage of any
given target with probability at most `b(1, p + ℓ)`
([`preGame_le`](SpongeCollision.lean)).

## Concrete parameters

Each bound is instantiated with a right-hand side below `1`. Even-Mansour is taken on 128-bit
blocks with `2 ^ 40` queries of each kind
([`emAdvantage_le_witness`](SpongeWitness.lean)). The sponge bounds are taken on the 1600-bit state
with rate 1088 and capacity 512, the parameters of SHA3-256 in FIPS 202, with `2 ^ 40` blocks or
queries: for the PRF ([`spongePRF_advantage_le_witness`](SpongeWitness.lean)), the inner-keyed
sponge ([`iksAdvantage_le_witness`](SpongeWitness.lean)), the keyed duplex
([`kdAdvantage_le_witness`](SpongeWitness.lean)), and collision and preimage resistance with
messages of at most `2 ^ 40` blocks ([`crGame_le_witness`](SpongeWitness.lean),
[`preGame_le_witness`](SpongeWitness.lean)).
