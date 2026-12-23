# Luby-Rackoff: the three-round Feistel cipher

`CatCryptCore/Crypto/LubyRackoff/` proves the theorem of M. Luby and C. Rackoff (*How to construct
pseudorandom permutations from pseudorandom functions*, SIAM Journal on Computing 17(2), 1988) that
a three-round Feistel cipher with pseudorandom round functions is a pseudorandom permutation. The
namespace is `CatCrypt.Crypto.LubyRackoff`.

## Main results

The round function is a keyed function `F` on a finite commutative group `W`, and the cipher
[`feistel3`](Basic.lean) applies the round `(a, b) ↦ (b, a + F k b)` three times on `W × W` under
independent keys. For every adversary with at most `q` adaptive forward queries, the PRP advantage
against the cipher is at most the sum of the PRF advantages against `F` of the three explicit
reductions [`B1`](Basic.lean), [`B2`](Basic.lean) and [`B3`](Basic.lean), plus
`q (q - 1) / |W|` for two collision events and `q (q - 1) / 2 / |W|²` for the switch from a random
function to a random permutation on `W × W` ([`luby_rackoff`](Basic.lean)).

The first collision event is bounded by a universal hash: for a uniform function `f` into `W`, the
values `a + f b` of `m` distinct points `(a, b)` have two equal entries with probability at most
`m (m - 1) / 2 / |W|`
([`uniform_toOuterMeasure_not_nodup_map_add_le`](UniversalHash.lean)).

## Concrete parameters

For 128-bit blocks, that is 64-bit halves under XOR, 128-bit round keys, any round function and at
most `2 ^ 24` queries, the bound holds with a statistical remainder below `1`, about `2 ^ (-16)`
([`luby_rackoff_witness`](BasicWitness.lean)). The PRF advantages of the round function remain as
terms of the bound. The birthday terms on 64-bit halves exceed `1` above about `2 ^ 32` queries.
