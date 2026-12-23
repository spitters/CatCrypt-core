# GameLang

GameLang is a first-order game language in which the proof steps of several tools are passes with
soundness theorems. The kernel checks a whole game sequence, so the bound of a sequence is a theorem
about the games it names, and reductions are packages linked to a protocol, with time certificates.
Its terms, oracle bodies, oracle sets, packages and games ([`Syntax.lean`](Syntax.lean)) cover the
packages with imports of SSProve (Haselwarter et al., [doi:10.1145/3594735](https://doi.org/10.1145/3594735)),
the oracle calculus of CryptoVerif (Blanchet, [CryptoVerif](https://bblanche.gitlabpages.inria.fr/CryptoVerif/)),
the protocols and correspondence queries of Squirrel (Baelde et al., [Squirrel](https://squirrel-prover.github.io/)),
and the normal form and hop search of [ProofFrog](https://github.com/ProofFrog/ProofFrog). Games denote
games of [the model of CryptoVerif games](../CryptoVerif/README.md).

Two games are indistinguishable within `ε` when no environment distinguishes them with advantage above
`ε`; the relation is symmetric and transitive up to the sum of the bounds. A step is exact when its
bound is `0` and graded otherwise.

A game has two semantics. The reference denotation lowers a body to a free monad over the effects of
a body and interprets them by a memory handler; a package denotes a context over its import oracle and
a game denotes a CryptoVerif game ([`Denotation.lean`](Denotation.lean)). The interaction-tree
semantics denotes a package by an interaction tree over its effects and the events of its interface;
the game of a package and the system of its tree are exactly indistinguishable
([`Pkg.indist_treeSys`](ITreeSem.lean)). The passes are proved sound against the denotation, and
the exchange of instructions and the resolution of hybrids also through the trees
([`ITreeSemPasses.lean`](ITreeSemPasses.lean)). The package of a game is also a deep SSProve package
whose game is the reference game ([`Deep.lean`](Deep.lean)).

## Main theorem

A proof of a game hop is a list of steps, each mapping a game to a game. The input and the output of
a sequence accepted by the checker are indistinguishable within the sum of the bounds of the steps,
under the hypotheses of the steps ([`Seq.sound`](Seq.lean)). An event bound of the last game bounds
the event in the first game by the same sum, and two sequences from the games with a secret bit
`false` and `true` to one game prove the secrecy of the bit at the sum of their bounds
([`Seq.secret`](Seq.lean)). The same holds for sequences whose simplification steps carry rules sound
at well-typed instances, and every game of a checked sequence is well formed and well typed
([`SeqTyped.lean`](SeqTyped.lean)).

Games have closed first-order codes ([`Code.lean`](Code.lean)). On the code of a game the checker
returns the code of the game the steps reach, and a check that accepts the code of a game gives the
game the sequence reaches, for every coding and every step list ([`Seq.check_sound`](Check.lean)); at a
closed instance the kernel evaluates the check.

The bound of a sequence is the sum of the errors of a multiset of challenges: the reduction of each
cryptographic step against its game equivalence, the probability of each inserted event and the
statistical terms ([demand of a sequence](SeqDemand.lean)). A checked sequence is thereby a
[construction](../DSL/README.md#constructions) of its last game from its first.

## Passes

The passes are one module each under [`Pass/`](Pass/). Each transforms a package into a package or
returns no result when a side condition fails.

Exact rewrites are the removal of assignments and movement of binders into branches
([exact rewrites](Pass/Exact.lean), [below a `find`](Pass/MoveDownF.lean)), introduction and inlining
of call-local assignments ([local assignments](Pass/Local.lean)), exchange of independent instructions
and movement of draws to the eager or the lazy position ([swap](Pass/Swap.lean)), lifting of
conditionals ([`Pass/LiftIf.lean`](Pass/LiftIf.lean)), replacement by an equal term
([`Pass/Replace.lean`](Pass/Replace.lean)), change of the variable of a draw along a permutation that
keeps its distribution ([`Pass/DrawBij.lean`](Pass/DrawBij.lean)), splitting of a draw of a tuple
([`Pass/SplitDraw.lean`](Pass/SplitDraw.lean)), inlining of a stateless import
([`Pass/Inline.lean`](Pass/Inline.lean)) and rewriting by rules and facts
([`Pass/Simplify.lean`](Pass/Simplify.lean)). Normalization is ProofFrog's: it inlines assignments and
sorts the draws and assignments of each body, and two well-formed games with equal normal forms are
exactly indistinguishable ([`Pass/Normalize.lean`](Pass/Normalize.lean)). A search for one exact pass
between two concrete games is sound ([`Hop.lean`](Hop.lean)).

Collision and up-to-bad passes have a bound that is a probability. Eliminating the equality tests
between a value drawn at the first activation and a term independent of it costs the number of tests
times the collision probability of the draw, also for several collision terms and for functions of
replicated draws ([`Pass/Coll.lean`](Pass/Coll.lean), [`Pass/CollTerm.lean`](Pass/CollTerm.lean),
[`Pass/CollRep.lean`](Pass/CollRep.lean)). Replacing a branch by an event abort costs the probability
of the event, summed over the oracle instances when the bound is per instance
([`Pass/Event.lean`](Pass/Event.lean), [`Pass/EventFel.lean`](Pass/EventFel.lean)). A guess among
finitely many branches multiplies the bound of an event by the number of guesses
([`Pass/Guess.lean`](Pass/Guess.lean)). In a hybrid over a replication index, when the games at `j` and
`j + 1` are indistinguishable within `ε j`, the first and the last game are indistinguishable within the
sum of the `ε j` ([`Pass/Hybrid.lean`](Pass/Hybrid.lean)).

Eager sampling moves the leading draws of the initial oracle into the first activation exactly
([`Eagerize.lean`](Eagerize.lean)); a lazy game and its form with draws replaced by reads of a uniform
table drawn before the run are exactly indistinguishable ([`DrawToRead.lean`](DrawToRead.lean)), and
tables are expanded into assignments and a `find` over the insert sites
([`Pass/ExpandTable.lean`](Pass/ExpandTable.lean)). The passes on `find` and `get` use the uniform
choice of a satisfying index tuple: insertion of a `find` or a pattern match, removal of absorbed
branches, and merging of arrays defined at disjoint indices
([`Pass/InsertFind.lean`](Pass/InsertFind.lean), [`Pass/DropBranch.lean`](Pass/DropBranch.lean),
[`Pass/MergeArrays.lean`](Pass/MergeArrays.lean)).

## The library of equivalences

The library under [`Lib/`](Lib/) contains the equivalences of PRF, MAC with corruption, AEAD, AEAD with
nonces and keys, KEM, DDH, GDH, PRF-ODH, the random oracle and signatures with corruption. An
equivalence of side packages is a graded 2-cell whose bound is the advantage between the replications
of its sides, and a `crypto` step of a sequence applies it to a context
([`crypto_sound`](CryptoEquiv.lean)), with the key draws moved into a table when needed
([`CryptoLoc.lean`](CryptoLoc.lean)); the step keeps packages well typed
([`CryptoTyped.lean`](CryptoTyped.lean)). An equivalence is built from two one-shot games over the same
oracles, whose bound is the advantage between their replications at the cut adversary
([`Lib/Equiv.lean`](Lib/Equiv.lean)).

## Reductions by linking

A protocol `R` over an oracle exports the oracle it implements. The advantage between a keyed game
`K₀` and a keyed game `K₁`, each seen through `R`, is the advantage of the reduction that simulates
`R` for the adversary ([`KeyedGame.advantage_over`](Link.lean)). The link of protocols is associative
with the forwarding protocol as unit, and the parallel composition of packages is associative and, for
packages with disjoint names, commutative ([`LinkLaws.lean`](LinkLaws.lean), [`ParLaws.lean`](ParLaws.lean)).
In the stop form the judge outputs a fair coin at a stopped protocol state, and over a sum of keyed games
one summand is idealised at the advantage of that summand ([`LinkStop.lean`](LinkStop.lean)).

Reductions carry time certificates. The costed reduction of a package against its protocol runs in
the time of the environment plus, per activation, the node count of the package and a constant
([`Timed.lean`](Timed.lean)), and every list of steps has the certificate of its `crypto` steps
([`SeqTimed.lean`](SeqTimed.lean)). The reduction through a protocol runs in time `T + q * (t + t + 2)`
for an adversary of time `T` with at most `q` queries and a protocol whose steps run in time `t`
([`LinkTimed.lean`](LinkTimed.lean)).

The modular bound of a [key schedule](../Crypto/KeySchedule/Modular.lean), the record layer of the
[extracted Bertie handshake](../Crypto/TLS/Bertie/RecordLink.lean), PQXDH against
[harvest-now-decrypt-later adversaries](../Crypto/AKE/PQXDHHNDL.lean) and the privacy game of a
[messaging session](../Crypto/Messaging/ACD19/SessionLink.lean) over a key interface are stated as
reductions by linking.

## Further constructions

A certified pass gives the square of the graded indistinguishability level from the real game down to
the game it returns, at the bound of the pass, and a chain of passes is a vertical chain of squares
([`PassSquare.lean`](PassSquare.lean)). The squares are those of the
[refinement weakest precondition](../Refinement/README.md); the link of a protocol pastes them
horizontally at constant grades, and a hybrid over a replication index is a chain of them
([`PassSquareH.lean`](PassSquareH.lean)). A Lean `do` block of a fragment is read as an oracle body by
the elaborator `gameBody%` ([`Reflect.lean`](Reflect.lean)). Correspondence queries
`event(e₁) ==> event(e₂)` and their injective form are bounds on the probability that the log of a run
violates the query, which move along an indistinguishability step and along a sequence
([`Corr.lean`](Corr.lean)). Lockstep runs of handlers with commuting effects are sequential runs
([`LockstepOpComm.lean`](LockstepOpComm.lean), [`LockstepOpCommQuantum.lean`](LockstepOpCommQuantum.lean)).

## Example: Noise IK key secrecy

The session key of an honest Noise IK pair, with the key schedule of the Squirrel model of IK, is a game
of the language. Its secrecy is one checked `crypto` step at the PRF-ODH equivalence: the real game is
indistinguishable from the game with a uniformly drawn key within the PRF-ODH advantage of the reduction
of the environment against the context, whose call bound on the oracle `gab` is one
([`ikKey_secret`](NoiseIKKeySecrecy.lean)).
