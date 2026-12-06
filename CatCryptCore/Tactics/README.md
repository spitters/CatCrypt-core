# Tactics for game-based proofs

`CatCryptCore/Tactics/` holds the proof automation for game-based security proofs over `SPComp`:
the goal-shape dispatcher `catcrypt_auto`, the tactics for relational and unary program logics,
the derivation of time certificates, and the tactics for reactive systems and the party language.
The tactics are in the namespace `CatCrypt.Tactics` unless a module states another. The registry
of every tactic with its module and rules is [AGENTS.md](AGENTS.md); the dispatcher is described in
[REFERENCE.md](REFERENCE.md).

## Dispatch of leaf goals

`catcrypt_auto` reads the shape of the main goal and runs, in order, the tactics registered for
that shape; `catcrypt_auto?` reports the tactic that closed the goal, to paste in its place. A
shape is a predicate on the goal built from head constants given by name, and an arm is a tactic
text attached to a shape with an order. Shapes, arms and normalisation steps are registered by
the commands `catcrypt_auto_shape`, `catcrypt_auto_arm` and `catcrypt_auto_norm`, so a library
extends the dispatcher from its own modules; the registrations for VCVio are in
[catcrypt-vcvio](https://github.com/spitters/catcrypt-vcvio/blob/lean-upgrade-4.35/CatCryptVCVio/AutoVCVio.lean).
An arm closes a goal only when the kernel accepts the proof term it assigns, and each arm runs
under a heartbeat and a wall-clock budget.

The registered shapes cover time bounds, couplings, hybrid advantages, zero advantage, triples of
the graded kernel ([`XDijkstra`](../XDijkstra/README.md)), side conditions of purity and
non-failure, equalities of games and inequalities between distances. The arm `hop_chain` proves a
distance bound by a path of hop facts for any distance registered with `@[hop_metric]`, and
`sum_atoms_le` decides inequalities between sums of atoms. The Aesop rule set `CatCryptRel` and
the `grind` set `CatCryptGrind` collect the rules for `SPComp`.

## Relational logic

The probabilistic relational Hoare logic has a tactic family. [`Sync.lean`](Sync.lean) takes
synchronous steps of two programs, [`Invariant.lean`](Invariant.lean) states heap agreement modulo
locations, [`Remember.lean`](Remember.lean) remembers and forgets heap locations,
[`WP.lean`](WP.lean) and [`SP.lean`](SP.lean) absorb tail operations into the postcondition and
head operations into the precondition, [`LazySampling.lean`](LazySampling.lean) exchanges lazy and
eager sampling, [`UpToBad.lean`](UpToBad.lean) applies identical-until-bad,
[`Triangle.lean`](Triangle.lean) chains advantages by the triangle inequality and
[`ProofFrog.lean`](ProofFrog.lean) provides the proof steps of ProofFrog, such as dead-code
elimination. `bind_vcgen` ([`BindVcgen.lean`](BindVcgen.lean)) runs equality goals of `SPComp` to
completion, and the coherence tactics [`PkgCoherence.lean`](PkgCoherence.lean) and
[`PortCoherence.lean`](PortCoherence.lean) close package-level goals.

## Query bounds and time certificates

`query_bound` proves that an adversary makes at most a given number of oracle queries, as a bound
on a cost fold of its tree. The commands `derive_timed`, `derive_reduction`, `derive_time_bound`,
`derive_hybrid_time` and `derive_simulator` certify the running time of a reduction or a
simulator: a costed form `R.timed`, an erasure theorem stating that the costed form erases to
`R`, and a time theorem bounding its time by the time of the adversary, its queries and the costs
of the primitives. `time_bound` proves a time theorem stated by hand, `link_timed` composes
certificates along linking, and `time_cert_try` turns a failed derivation into a tagged warning
([`TimeCertTry.lean`](TimeCertTry.lean)). The rule reference is the module docstring of
[`DeriveTimed.lean`](DeriveTimed.lean).

## Reactive systems and parties

`sys_step_map`, `sys_congr` and `trace_eq_chain` rewrite inside reactive systems and prove trace
equivalence of systems built by the same construction ([`SysRewrite.lean`](SysRewrite.lean)).
`transport_along` reduces a goal about the images of systems under an environment pullback to a
goal about the sources ([`TransportAlong.lean`](TransportAlong.lean)), `scott_induction` proves
properties of fixed points ([`ScottInduction.lean`](ScottInduction.lean)), and `party_derive`
proves the side conditions of party programs ([`PartyDerive.lean`](PartyDerive.lean)).

## Free theorems and runtime code

`free_theorem` and `resp_b` prove that a term of the calculus D respects a relation
([`FreeThm.lean`](../Complexity/D/FreeThm.lean)). `derive_csimp` replaces a specification by an
algorithm in compiled code through a `@[csimp]` lemma, and `#csimp_audit` lists the axioms of
such lemmas ([`DeriveCsimp.lean`](DeriveCsimp.lean), [`CsimpAudit.lean`](CsimpAudit.lean)).
