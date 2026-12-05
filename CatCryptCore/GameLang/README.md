# GameLang

GameLang is a first-order game language in which the proof steps of several tools are passes with
soundness theorems. Its terms, oracle bodies, oracle sets, packages and games ([`Syntax.lean`](Syntax.lean))
cover the oracle calculus of CryptoVerif (Blanchet, [CryptoVerif](https://bblanche.gitlabpages.inria.fr/CryptoVerif/)),
the packages with imports of SSProve (Haselwarter et al., [doi:10.1145/3594735](https://doi.org/10.1145/3594735)),
the protocols and correspondence queries of Squirrel (Baelde et al., [Squirrel](https://squirrel-prover.github.io/)),
and the normal form and hop search of [ProofFrog](https://github.com/ProofFrog/ProofFrog).

A game has two semantics. The reference denotation lowers a body to a free monad over the effects of
a body and interprets them by the memory handler `memH`; a package denotes a context over its import
oracle and a game denotes a CryptoVerif game ([`Denotation.lean`](Denotation.lean)). The
interaction-tree semantics denotes a package by an interaction tree over its effects and the events
of its interface; the game of a package and the system of its tree realize each other at distance
`0` ([`Pkg.realizes_treeSys`](ITreeSem.lean)). The passes are proved sound against the denotation,
and `swap` and the resolution of hybrids are also proved sound through the trees
([`swap_sound_of_tree`](ITreeSemPasses.lean), [`Pkg.realizes_resolve_false_of_tree`](ITreeSem.lean)).
The package of a game is also a deep SSProve package whose game is the reference game
([`Pkg.deepGame_eq`](Deep.lean)).

## Main theorem

A proof of a game hop is a list of steps. Each step maps a game to a game, and a sequence of steps
accepted by the checker realizes its input by its output within the sum of the bounds of the steps,
under the hypotheses of the steps ([`Seq.sound`](Seq.lean)). An event bound of the last game bounds
the event in the first game by the same sum ([`Seq.event`](Seq.lean)), and two sequences from the games
with a secret bit `false` and `true` to one game prove the secrecy of the bit at the sum of their
bounds ([`Seq.secret`](Seq.lean)). The same holds for sequences whose `simplify` steps carry rules
sound at well-typed instances ([`Seq.sound_typed`](SeqTyped.lean)), and every game of a checked
sequence is well formed and well typed ([`Seq.run_wellTyped`](SeqTyped.lean)).

Games have closed first-order codes ([`Code.lean`](Code.lean)). On the code of a game the checker
returns the code of the game the steps reach ([`Seq.runCode_enc`](Check.lean)), and a check that
accepts the code of a game gives the game the sequence reaches, for every coding and every step list
([`Seq.check_sound`](Check.lean)); at a closed instance the kernel evaluates the check.

## Passes

The passes are one module each under [`Pass/`](Pass/). Each transforms a package into a package or
returns no result when a side condition fails.

Exact rewrites have bound `0`.

- `removeAssign` and `moveDown` substitute the term of an assignment for its reads and move a binder
  into the branches of a test ([`removeAssign_sound`, `moveDown_sound`](Pass/Exact.lean)).
- `moveDownF` moves an assignment below a `find`, an assignment, a test or a `let`
  ([`moveDownF_sound`](Pass/MoveDownF.lean)).
- `insertAssign`, `inlineLocal` and `useVar` introduce, inline and use call-local assignments
  ([`inlineLocal_sound`](Pass/Local.lean)).
- `swap`, `moveUp` and `lazify` exchange independent instructions and move draws to the eager or
  the lazy position ([`swap_sound`, `moveUp_sound`, `lazify_sound`](Pass/Swap.lean)).
- `liftIf` lifts a conditional out of a term ([`liftIf_sound`](Pass/LiftIf.lean)), `replace`
  substitutes an equal term ([`replace_sound`](Pass/Replace.lean)), and `drawBij` changes the variable
  of a draw along a permutation that keeps its distribution ([`drawBij_sound`](Pass/DrawBij.lean)).
- `splitDraw` replaces a draw of a tuple by the draws of its components
  ([`splitDraw_sound`](Pass/SplitDraw.lean)), and `inline` replaces a stateless import by its body
  ([`inline_sound`](Pass/Inline.lean)).
- `simplify` rewrites by rules and facts ([`simplify_sound`](Pass/Simplify.lean)).
- A game whose bodies never execute an event executes it with probability `0`
  ([`Pkg.eventBound_of_not_hasEvent`](Pass/Success.lean)).

Normalization is ProofFrog's. The pass `normalize` inlines assignments and sorts the draws and
assignments of each body; it is exact, and two well-formed games with equal normal forms are related
at bound `0` ([`normalize_sound`](Pass/Normalize.lean), [`exactHop`](Pass/Normalize.lean)). A search
for one exact pass between two concrete games is sound for the passes without hypotheses and for
those that need sized arguments ([`hopFree_sound`](Hop.lean), [`hopSized_sound`](Hop.lean)).

Collision and up-to-bad passes have a bound that is a probability.

- `simplifyColl` eliminates the equality tests between a value drawn at the first activation and a
  term independent of it, at the number of tests times the collision probability of the draw
  ([`simplifyColl_sound`](Pass/Coll.lean)); with several collision terms the bound is the sum over
  the terms ([`simplifyColls_sound`](Pass/CollTerm.lean)), and for functions of replicated draws it
  is the maximal probability of a value of the function ([`simplifyCollRep_sound`](Pass/CollRep.lean)).
- `insertEvent` replaces a branch by an event abort, at the probability of the event
  ([`insertEvent_sound`](Pass/Event.lean)); with a bound per oracle instance the bound is the sum
  over the instances ([`insertEventFel_sound`](Pass/EventFel.lean)).
- A guess of a branch among finitely many multiplies the bound of an event by the number of guesses
  ([`CvGame.eventBound_guess`](Pass/Guess.lean)).
- A hybrid over a replication index, in which the game at parameter `j` realizes the game at `j + 1`
  with bound `ε j`, realizes the last game from the first at the sum of the `ε j`
  ([`hybrid_sound`](Pass/Hybrid.lean)).

Eager sampling and tables relate draws made at the first use to draws made at the start.

- `eagerize` moves the leading draws of the initial oracle into the first activation, at distance
  `0` ([`eagerize_sound`](Eagerize.lean)).
- A uniform table drawn before a run and the slots drawn at their first call give the same output
  distribution of every run ([`run_map_fst_eq_bind_run_setTab`](EagerTable.lean)); a lazy game and its
  form with draws replaced by reads of a table realize each other at bound `0`
  ([`Pkg.realizes_drawsToRead`](DrawToRead.lean)).
- `expandTable` replaces `insert` and `get` of a table by assignments and a `find` over the insert
  sites ([`expandTable_sound`](Pass/ExpandTable.lean)).

The passes on `find` and `get` use the uniform choice of a satisfying index tuple of the denotation.
`insertFind` and `insertLet` insert a `find` or a pattern match whose branches continue with the same
body ([`insertFind_sound`, `insertLet_sound`](Pass/InsertFind.lean)), `dropBranch` drops the
branches of a `find` that another branch absorbs ([`dropBranch_sound`](Pass/DropBranch.lean)), and
`mergeArrays` merges arrays defined at disjoint indices, the inverse of the renaming of the
definitions of an array ([`mergeArrays_sound`](Pass/MergeArrays.lean), [`saRename_sound`](Pass/Erase.lean)).

## The library of equivalences

The library under [`Lib/`](Lib/) contains the equivalences of PRF ([`prfLib`](Lib/PRF.lean)), MAC with
corruption ([`macLib`](Lib/MAC.lean)), AEAD ([`aeadLib`](Lib/AEAD.lean)), AEAD with nonces and
keys ([`aeadNonceCtxtLib`](Lib/AEADNonceCtxt.lean)), KEM ([`kemCpaLib`](Lib/KEMCPA.lean)), DDH
([`ddhLib`](Lib/DDH.lean)), GDH ([`gdhLib`](Lib/GDH.lean)), PRF-ODH ([`prfOdhLib`](Lib/PRFODH.lean)), the
random oracle ([`ROM.lean`](Lib/ROM.lean)) and signatures with corruption
([`sigCorruptLib`](Lib/SigCorrupt.lean)). An equivalence of side packages is a graded 2-cell whose bound
is the advantage between the replications of its sides ([`CryptoEquiv.lean`](CryptoEquiv.lean)), and a
`crypto` step of a sequence applies it to a context ([`crypto_sound`](CryptoEquiv.lean)), with the key
draws moved into a table when needed ([`cryptoLoc_sound`](CryptoLoc.lean)). The `crypto` pass keeps
packages well typed ([`crypto_wellTyped`](CryptoTyped.lean)). An equivalence is built from two one-shot
games over the same oracles, whose bound is the advantage between their replications at the cut
adversary ([`CvEquiv.ofReuse`](Lib/Equiv.lean), [`Pkg.advantage_reuse`](Lib/Equiv.lean)).

## Reductions by linking

A protocol `R` over an oracle exports the oracle it implements. The advantage between a keyed game
`K₀` and a keyed game `K₁`, each seen through `R`, is the advantage of the reduction that simulates
`R` for the adversary ([`KeyedGame.advantage_over`](Link.lean)). The link of protocols is associative
with the forwarding protocol as unit ([`OProt.link_assoc`](LinkLaws.lean)), and the parallel
composition of packages is associative and, for packages with disjoint names, commutative
([`Pkg.den_par_assoc`](ParLaws.lean), [`Pkg.den_par_comm`](ParLaws.lean)). In the stop form the judge
outputs a fair coin at a stopped protocol state, and the hop is still one reduction
([`KeyedGame.advantage_over_stop`](LinkStop.lean)); over a sum of keyed games one summand is idealised
at the advantage of that summand ([`KeyedGame.advantage_over_sum_right`](LinkStop.lean)).

Reductions carry time certificates. The costed reduction of a package against its protocol runs in
the time of the environment plus, per activation, the node count of the package and a constant
([`Pkg.reduction_timeBound`](Timed.lean)); every list of steps has the certificate of its `crypto`
steps ([`Seq.timeCert`](SeqTimed.lean)). The reduction through a protocol runs in time `T + q * (t + t + 2)`
for an adversary of time `T` with at most `q` queries and a protocol whose steps run in time `t`
([`simRed.timeBound_timed`](LinkTimed.lean)).

Core protocols state their hops as reductions by linking: the modular bound of a key schedule
([`ks_modular_gen`](../Crypto/KeySchedule/Modular.lean)), the record layer of the extracted Bertie
handshake ([`rec_link`](../Crypto/TLS/Bertie/RecordLink.lean)), PQXDH against harvest-now-decrypt-later
adversaries ([`pqxdh_hndl_le`](../Crypto/AKE/PQXDHHNDL.lean)) and the privacy game of a messaging session
over a key interface ([`SessionLink.lean`](../Crypto/Messaging/ACD19/SessionLink.lean)).

## Passes as squares

The level of realization has the systems of an interface as programs and `Realizes R I b` as the
square of grade `b` from `R` down to `I`. A certified pass gives the square from the real game down to
the game it returns, at the bound of the pass ([`PassCert.sq`](PassSquare.lean)), and a chain of passes is
a vertical chain of squares, to which the generic graded tactics of the refinement layer apply.

## Further constructions

A Lean `do` block of a fragment is read as an oracle body by the elaborator `gameBody%`
([`Reflect.lean`](Reflect.lean)). Correspondence queries `event(e₁) ==> event(e₂)` and their
injective form are bounds on the probability that the log of a run violates the query, which move along
a realization and along a sequence ([`CvCorrBound.transport`](Corr.lean), [`Seq.corr`](Corr.lean)).
Lockstep composition of two programs interpreted by handlers whose effects commute is the sequential
run, and the interchange law holds ([`parallel_comp_interchange`](LockstepOpComm.lean)); it holds for
draws against reads and writes of a game ([`parallel_comp_interchange_sample_mem`](LockstepOpComm.lean))
and for quantum handlers on disjoint registers
([`parallel_comp_interchange_frame`](LockstepOpCommQuantum.lean)).

## The semantic model of CryptoVerif games

A CryptoVerif game is an oracle process with replicated oracles, each instance callable once, whose
calls execute events. The model is a transition system with an interface and a probabilistic call; its
system records the called instances, the executed events and the abort flag, and the environment of the
realization relation is CryptoVerif's context and distinguisher ([`Game.lean`](../CryptoVerif/Game.lean)).
Games given by probability mass functions, contexts over an oracle and a state map on an invariant over
configurations are in [`Ctx.lean`](../CryptoVerif/Ctx.lean).

The transformations that preserve probabilities are realizations at bound `0`: `remove_assign`,
`simplify_exact`, `merge_branches` and `merge_arrays`, and `success_event` and `success_secret` for an
event absent from the reachable calls and for bit secrecy of a game that does not depend on the bit
([`Exact.lean`](../CryptoVerif/Exact.lean)). Eliminating a collision test `g r = y` on a random value
`r` costs the number of tests times the collision probability
([`simplify_coll`](../CryptoVerif/Collision.lean)). Replacing a branch by an event abort costs the
probability of the event ([`insert_event`](../CryptoVerif/UpToBad.lean)). An event bound moves along a
realization step at the cost of the step at the environment that watches the event
([`prBad_eq_watch`](../CryptoVerif/Event.lean)). The uniform choice of a satisfying index, `find`, and
the table lookup `get` are in [`Find.lean`](../CryptoVerif/Find.lean). Two realization steps through an
intermediate game give bit secrecy at the sum of the bounds
([`CvSecretBit.of_chain`](../CryptoVerif/Secret.lean)).

## Example: Noise IK key secrecy

The session key of an honest Noise IK pair, with the key schedule of the Squirrel model of IK, is a game
of the language. Its secrecy is one checked `crypto` step at the PRF-ODH equivalence: the real game
realizes the game with a uniformly drawn key at the PRF-ODH advantage of the reduction of the
environment against the context ([`ikKey_secret`](NoiseIKKeySecrecy.lean)), and the context calls the
oracle `gab` once, so the bound of the step is that advantage ([`ikCtx_callBound_gab`](NoiseIKKeySecrecy.lean)).
