# Universal composability and the composition law

Universal composability is stated in two forms. Concrete UC emulation, in the style of EasyUC
(Canetti, Stoughton and Varia, CSF 2019), bounds the distinguishing gap of every environment by a
function of the adversary and the environment, with the simulator given by an explicit map from
adversaries to simulators; it is transitive, and subroutine and parallel composition hold with the
reductions visible in the bound ([concrete UC emulation](UCConcrete.lean)). Realization of reactive
systems bounds, for every environment, the advantage between two transition systems, each activation
a probabilistic step; the environment chooses the events, observes the outputs and runs for a number
of activations ([realization](UCTransparent.lean)). Protocols, simulators and ideal functionalities
are systems, and the [party language](Party/README.md) denotes programs of parties as such systems.

## The composition law

Realization is preserved along environment pullbacks. A pullback is a map on systems with a map on
environments in the opposite direction, such that the advantage of an environment against the images
equals the advantage of its reduced environment against the sources; it maps a realization with
bound `b` to a realization of the images with bound `b ∘ pull`
([`EnvPullback.realizes_map`](UCPullback.lean)). A context with two holes is two pullbacks and
transitivity ([`EnvPullback.realizes_twoHole`](UCPullback.lean)).

Contexts are instances: open systems (among them feedback), hybrids, multi-call hybrids (among them
parallel composition) and either side of the cascade ([instances](UCPullback.lean)). Adversary
absorption is a pullback and an action on environments up to advantage, under which the forwarding
adversary acts as the identity ([`AdvSys.adv_absorb_absorb`, `AdvSys.adv_absorb_dummy`](UCPullbackSemantics.lean)).

A change of semantics is a pullback between advantage theories
([`AdvPullback.realizes_rel`](UCPullbackSemantics.lean)). Its instances are step equivalence, with the
compilation of party diagrams ([`compilePullback_rel`](UCPullbackSemantics.lean)), the oracle-game
semantics of a protocol ([oracle games](UCPullbackSemantics.lean)), the protocol bicategory in
systems, as a rounds-graded pullback whose bound is the number of rounds times the one-shot
statistical distance and whose relation carries horizontal composition and identities
([`AdvPullbackRounds.realizes_rel`, `UCMonad.statelessPullback_rel_hcomp`](../Category/ProtBicatPullback.lean)),
and the classical lift into quantum systems, which also reflects realization
([`AdvPullback.realizes_of_rel`, `ClassicalLiftSys.cpDist_qview_liftQSys`](../Quantum/ClassicalLiftPullback.lean)).

## Composition at bounded time

Costed pullbacks carry time certificates of the reduced environments over whole runs: an environment
with given per-activation costs, activation count and distinguisher cost reduces to one whose costs
grow by constants of the pullback ([`CostedPullback.pull_envTimeBound`, `CostedPullback.realizes_twoHole`](UCPullbackCost.lean)).
The hybrid, absorption and cascade contexts are instances
([`Hybrid.Timed.reduce_timeBound`, `Strat.absorb_timeBound`](UCPullbackTimed.lean),
[`realizes_seq_timed`](UCPullbackCost.lean)). Realization against environments of bounded time is a
relation indexed by budgets, on which a context acts by a monotone affine map
([`CostedPullback.realizesTime_map`, `CostedPullback.realizes_map_comp`](UCPullbackCost.lean)).
Multi-call hybrids are costed pullbacks whose reduced environments make `fuel + 1` activations per
activation, and parallel composition holds against environments of bounded time, each component
realizing against environments whose activation cost grows by the activation cost of the other
component ([`realizes_par_timed`](UCParallelTimed.lean)).

The realization distance is non-expansive for parallel composition and feedback of classes idle at
given events ([`Cell1.dist_par_le`, `Cell1.dist_loopback_le`](UCCascadeEnrichedPar.lean)).

The time certificates of reductions and simulators, and the potential bounds of simulators in
Canetti's notion of polynomial time, are described in the
[guide to concrete security](ConcreteSecurity.md).

## Constructions with named assumptions

A construction of an ideal system from a real one consists of a simulator, a demand and the
realization behind the simulator at the bound of the demand. A demand assigns to each environment a
multiset of challenges, each an adversary against a declared assumption or a statistical term, and
its bound is the sum of their errors ([`Construction`](UCConstruction.lean)). Constructions compose
by composing simulators and adding demands ([`Construction.trans`](UCConstruction.lean)). The
command `construction` states such a claim and `#demands` prints its assumptions, reductions and
statistical terms; the [DSL](../DSL/README.md) gives the syntax, the protocols stated as
constructions and the constructions obtained from game sequences, Squirrel rules and compiled
systems. A
realization behind a simulator holds at a given bound exactly when a quantitative Diller–Nahm
condition holds ([`realizesSim_iff_iSup_rsErr_le`](UCDialecticaRealizes.lean)).

## Secure channels over a key exchange

A system that realizes the ideal key exchange, followed by a layer that keys a view with each session
key, realizes the secure-channel functionality. The bound is the bound of the key exchange at the
environment reduced through the key layer, plus the distance of the two views at the environment
reduced through the simulator ([`stack_realizes_FSC_of`](Messaging/SignalStackUC.lean)). The theorem
takes any key exchange whose simulator can be deferred; the instances are Signal and TLS 1.3
([`tls_stack_realizes_FSC₁`](AKE/TLSStackShared.lean)).

## Quantum realization

The quantum analogue has diamond distances bounded by functions of the environment
([`QEnvPullback.realizes_map`](../Quantum/QPullback.lean)). It covers the cascade with private
registers ([`QRealizesQB.cascade`](../Quantum/QPullbackCascade.lean)), parallel composition
([`QRealizesQB.par`](../Quantum/QPullbackPar.lean)), feedback
([`QRealizesQB.loopback`](../Quantum/QPullbackFeedback.lean)), simulator absorption
([`QRealizesSimB_iff_attach`](../Quantum/QPullback.lean)) and quantum adversary systems with the
dummy-adversary theorem ([`qucEmulatesSysB_of_realizes`, `QUCEmulatesSysB.realizes_dummy`](../Quantum/QPullbackAdversary.lean)).
The quantum system category and quantum UC are described in the
[quantum README](../Quantum/README.md#composition-law).
