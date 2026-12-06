# Game-based security proofs

A security statement of CatCrypt bounds, for every adversary `A`, the advantage of `A` in a game
by the advantages of explicit reductions `B A` against the assumptions, plus terms that are
numbers. The reductions are definitions, and each carries a time certificate bounding its time
by that of `A`. The conventions of these statements and the comparison with other frameworks are
in the [concrete-security guide](ConcreteSecurity.md); time certificates are described in the
[complexity README](../Complexity/README.md).

## Games and advantage

A game is a family of two programs of the [program monad](../Core/README.md), real and ideal,
that return a bit ([`Game`](Game.lean)). The advantage between two programs is the absolute
difference of their probabilities of returning `true`, and it satisfies the triangle inequality
([`Advantage`](Advantage.lean)); the statistical distance between two families of programs is
the supremum of the advantages over all distinguishers ([`SDist`](SDist.lean)). Encryption
schemes and the IND-CPA, IND-CCA and pseudorandomness games are in
[`Encryption`](Encryption.lean) and [`SecurityDefs`](SecurityDefs.lean); for every encryption
scheme, the IND-CCA advantage is at most the IND-CPA advantage of the adversary run against an
always-rejecting decryption oracle plus the two advantages of distinguishing the real
decryption oracle from that one
([`INDCCA_reduces_to_INDCPA`](SecurityDefs.lean)). For nominal packages of the deep embedding,
the advantage is defined by linking the adversary to the game
([`NomAdvantage`](NomAdvantage.lean)).

## Hybrids and bad events

The advantage between the first and the last of a sequence of games is at most the sum of the
advantages between neighbours, and at most `n · ε` when each of the `n` steps is bounded by `ε`
([`HybridArgument`](HybridArgument.lean), after Larsen and Schürmann, CSF 2025).

Two games that are identical until a bad event differ in advantage by at most the probability of
the bad event, Shoup's fundamental lemma of game playing
([`advantage_upto_bad`](BadEvent.lean)). The same module bounds a game with `q` adaptive queries
by `q` times the one-query advantage, and proves that lazy and eager sampling of a random oracle
give the same distribution. For oracle adversaries the corresponding statements are stated over
the run of the adversary against a stateful oracle
([`OracleGameUpToBad`](OracleGameUpToBad.lean), [`OracleUpTo`](OracleUpTo.lean)).

## Forking lemmas

If an adversary with one random-oracle query is accepted with probability `acc`, running it twice
with the same coins and a fresh oracle answer produces two accepting runs with probability at
least `acc² − acc/|R|`, for `R` the set of answers (Pointcheval and Stern;
[`fork_success_ge`](ForkingLemma.lean)). For `q` queries, forking at a guessed query that
replaces that answer and keeps the others succeeds with probability at least
`acc²/q − acc/|R|`, the bound of Bellare and Neven (CCS 2006)
([`qFork_success_ge`](GeneralForkingLemma.lean)). The experiment that resamples every answer from
the forking point on is treated for adaptive oracle adversaries against stateful oracles
([`OracleForkingLemma`](OracleForkingLemma.lean)); the extractor of the Fiat–Shamir transform
built on it, with its expected cost, is in the [FiatShamirROM README](FiatShamirROM/README.md).

## Algebraic group model

An algebraic adversary returns, with each group element, its representation over the basis of
the structured reference string, and the game checks the representation ([`AGM`](AGM.lean)).
For every algebraic adversary `A` that receives the powers of the reference string in G₁ and not
the verification key in G₂, the knowledge-soundness advantage against KZG commitments is at most
`t + 1` times the advantage of the reduction `ks_to_tSDH A` in the t-SDH game
([`KZG_knowledge_sound`](../Examples/Commitments/KZG/KnowledgeSoundness.lean)). The reduction runs
in the time of `A` plus the costs of polynomial arithmetic, root finding and one exponentiation,
and `2t + 10` steps
([`ks_to_tSDH.tree.timeBound_timed`](../Examples/Commitments/KZG/KnowledgeSoundnessTimed.lean)).

## Assumptions

Each assumption is a game with its advantage: DDH, CDH, gap Diffie–Hellman, discrete logarithm, t-SDH, q-SDH, co-CDH, oracle
Diffie–Hellman, collision resistance, one-way functions, pseudorandom permutations, RSA,
authenticated encryption, message authentication and learning with errors, among others
([`Assumptions`](Assumptions/Catalog.lean)).

## Fujisaki–Okamoto transforms

The T transform of Hofheinz, Hövelmanns and Kiltz makes a public-key encryption scheme
deterministic by deriving its coins from a random oracle; its OW-PCA security reduces to the
OW-CPA security of the scheme ([`FOTransformT`](PKE/FOTransformT.lean)). The U transforms turn
an OW-PCA-secure scheme into an IND-CCA-secure KEM, with implicit or explicit rejection
([`FOTransformU`](KEM/FOTransformU.lean)). Composed, for every IND-CCA adversary `B` asking at
most `q` random-oracle queries, the advantage against the KEM with implicit rejection is at most
two OW-CPA advantages of explicit reductions, the second multiplied by `q + 1`, plus `(q + 1)·δ`
for the correctness error `δ`, plus `q/|M|` and twice the failure probability at a uniform
message ([`foNotBot_indcca`](KEM/FOTransform.lean)). The same proof carries over to the KEM of
FIPS 203 over any public-key encryption scheme, with `2q + 1` in place of `q + 1` and `q/|Z|`
for the probability of a query at the rejection seed
([`fips203_indcca`](KEM/FIPS203Security.lean)). These statements are in the classical
random-oracle model; the quantum random-oracle proof of ML-KEM is in the
[ML-KEM README](MLKEM/README.md).

## Montgomery curves

The Montgomery ladder computes `n · P` in every abelian group
([`MontgomeryLadder`](KeyAgreement/MontgomeryLadder.lean)); Montgomery curves are Weierstrass
curves ([`MontgomeryAsWeierstrass`](KeyAgreement/MontgomeryAsWeierstrass.lean)), with the x-only
differential addition and doubling of Costello and Smith
([`MontgomeryXOnly`](KeyAgreement/MontgomeryXOnly.lean)). The base point `u = 9` of Curve25519
has the prime order `ℓ`, and the ladder at it is correct for scalars below `ℓ`
([`Curve25519BasePoint`](KeyAgreement/Curve25519BasePoint.lean),
[`Curve25519`](KeyAgreement/Curve25519.lean)).

## Other parts of this directory

Universal composability and its composition laws are described in [UC.md](UC.md), and
complexity classes of distinguishers in [Complexity.md](Complexity.md). The protocol
developments of this directory (the party language, Signal, key schedules, TLS 1.3, ML-KEM,
Σ-protocols and the Fiat–Shamir transform) have their own READMEs, linked from the
[main README](../../README.md).
